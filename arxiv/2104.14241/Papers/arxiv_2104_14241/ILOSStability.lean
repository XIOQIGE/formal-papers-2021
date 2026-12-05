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

public import Papers.arxiv_2104_14241.ILOSDynamics
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Cross-Track Error State-Space Stability, Invariance, and Parameter Conditions

Formalizes the cross-track error state-space system, quadratic Lyapunov stability analysis, global
exponential stability (GES), steady-state velocity convergence, input-to-state stability (ISS) and
ultimate disturbance balls, forward invariance of the target straight line, and explicit
design-parameter Lyapunov conditions.

## Main declarations

- **Cross-track state-space matrices & spectral identities**: `crossTrackA`, `crossTrackH`,
  `crossTrackH_isSymm`, `crossTrackH_quadForm`, `crossTrackH_minEigenvalue`, `crossTrackB`,
  `crossTrackG`, `crossTrackDrift`, `crossTrackDrift_zero`, `crossTrackDrift_one`,
  `hasDerivAt_crossTrackState_closedLoop`, `symPartBP`, `symPartBP_isSymm`,
  `symPartBP_maxEigenvalue`.
- **Quadratic Lyapunov function & derivative bound**: `lyapunovV`, `lyapunovV_bounds`,
  `hasDerivAt_lyapunovV`, `lyapunovV_deriv_le`.
- **GES, steady-state velocity, ISS & ultimate balls**: `prop_los_ges`,
  `prop_los_steady_state_velocity`, `prop_los_steady_state_velocity_of_disturb_zero`,
  `prop_los_iss`, `prop_los_ultimate_ball_general`, `prop_los_ultimate_ball_repaired`,
  `practical_stabilization_crossTrackError`, `not_exists_posDef_repaired_ball_of_eq_gain`.
- **Straight-line path invariance**: `corr_invariance_set`, `corr_invariance_speed`,
  `corr_invariance_exists_traj`.
- **Scaled `Γ` polynomial & design-parameter sufficiency**: `gamma_eigenvalue_quadratic`,
  `exists_lyapunov_of_param_cond`, `exists_lyapunov_repaired_ball_of_param_cond`.

## Source correspondence

Corresponds to `microIFAC.tex` (`arXiv:2104.14241v1`),
Section 4.1 (`\label{subsec:los}`): `\label{eq:xCrossdyn}`, `\label{eq:xCrossdyn2}`,
`\label{prop:los}`, `\label{eq:stabCond}`, `\label{eq:Vcandid}`, `\label{eq:Vdot}`,
`\label{eq:Vdotineq}`, `\label{eq:Vdotineq2}`, `\label{eq:ssVel}`, `\label{corr:invariance}`,
`\label{eq:speedSS}`, and `\label{eq:stabCond2}`.

## Formalization notes

1. In Proposition 4.3 (`\label{prop:los}`, `microIFAC.tex` lines 885–887, 935–939), the
   disturbance cross-term `2 α_d xᵀ P d_μ^⊥` with `d_μ^⊥ = [d_μ^⊥, 0]ᵀ` involves the first
   column of `P` with factor `2 α_d` (`2 α_d √(p₁₁² + p₁₂²)`) rather than
   `α_d √(p₁₂² + p₂₂²)`. `prop_los_iss` proves ISS under the GES condition alone,
   `prop_los_ultimate_ball_general` establishes the sharp ultimate ball radius for all `γ, κ`,
   `prop_los_ultimate_ball_repaired` proves the unit-gain ball under the column-1 threshold,
   `practical_stabilization_crossTrackError` gives practical stabilization of `crossTrackError`
   via gain tuning, and `not_exists_posDef_repaired_ball_of_eq_gain` shows the unit-gain
   threshold cannot be satisfied when `κ = γ`.
2. In Section 4.1 (`microIFAC.tex` lines 960–974, `\label{eq:stabCond2}`), the scaled
   characteristic polynomial of `Γ` has linear coefficient `p₁₁ / p₁₂ + σ₀ + (k_d / γ)(p₂₂ / p₁₂)`
   and constant term containing `(k_d / γ)(p₁₁ p₂₂ / p₁₂²)`, while design-parameter sufficiency
   holds whenever `2 γ` and `2 k_d` exceed `1 / Δ_LOS` with
   `(2 γ - 1 / Δ_LOS)(2 k_d - 1 / Δ_LOS) > γ² σ₀²`. `gamma_eigenvalue_quadratic` and
   `exists_lyapunov_of_param_cond` establish the exact formulas.
   See `Papers/arxiv-2104.14241/README.md`.
-/

public section

namespace Papers.arxiv_2104_14241

open Filter Matrix Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Cross-Track State-Space Matrices and Eigenvalue Identities -/

/-- Linear Hurwitz state matrix `A(γ, σ₀, k_d) = [[-γ, -γ σ₀], [0, -k_d]]` of the cross-track error
dynamics (`γ = α_d` in the normalized state-space system and `γ = e11 * α_d` in the physical
closed-loop system). -/
def crossTrackA (γ σ₀ k_d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -γ
    | 0, 1 => -γ * σ₀
    | 1, 0 => 0
    | 1, 1 => -k_d

/-- Definitional unfolding of `crossTrackA`. -/
lemma crossTrackA_def (γ σ₀ k_d : ℝ) :
    crossTrackA γ σ₀ k_d = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -γ
      | 0, 1 => -γ * σ₀
      | 1, 0 => 0
      | 1, 1 => -k_d := by rfl

/-- Entrywise evaluation of `crossTrackA`. -/
@[simp]
lemma crossTrackA_apply (γ σ₀ k_d : ℝ) (i j : Fin 2) :
    crossTrackA γ σ₀ k_d i j =
      match i, j with
      | 0, 0 => -γ
      | 0, 1 => -γ * σ₀
      | 1, 0 => 0
      | 1, 1 => -k_d := by rfl

/-- Rank-one positive-semidefinite matrix `H(σ₀) = [[1, σ₀], [σ₀, σ₀²]]` appearing in the
nonlinear ILOS denominator `xᵀ H x + Δ_LOS²`. -/
def crossTrackH (σ₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => σ₀
    | 1, 0 => σ₀
    | 1, 1 => σ₀ ^ 2

/-- Definitional unfolding of `crossTrackH`. -/
lemma crossTrackH_def (σ₀ : ℝ) :
    crossTrackH σ₀ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => σ₀
      | 1, 0 => σ₀
      | 1, 1 => σ₀ ^ 2 := by rfl

/-- Entrywise evaluation of `crossTrackH`. -/
@[simp]
lemma crossTrackH_apply (σ₀ : ℝ) (i j : Fin 2) :
    crossTrackH σ₀ i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => σ₀
      | 1, 0 => σ₀
      | 1, 1 => σ₀ ^ 2 := by rfl

/-- Symmetry of `crossTrackH σ₀`. -/
theorem crossTrackH_isSymm (σ₀ : ℝ) : (crossTrackH σ₀).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Quadratic form identity `xᵀ H(σ₀) x = (x₀ + σ₀ x₁)²`. -/
theorem crossTrackH_quadForm (σ₀ : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x ((crossTrackH σ₀).mulVec x) = (x 0 + σ₀ * x 1) ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, crossTrackH_apply]
  ring

/-- The minimum eigenvalue of the singular rank-one matrix `crossTrackH σ₀` equals `0`. -/
theorem crossTrackH_minEigenvalue (σ₀ : ℝ) :
    (Matrix.isHermitian_iff_isSymm.mpr (crossTrackH_isSymm σ₀)).minEigenvalue = 0 := by
  rw [Matrix.minEigenvalue_fin_two_of_isSymm (crossTrackH_isSymm σ₀)]
  have htr : (crossTrackH σ₀).trace = 1 + σ₀ ^ 2 := by simp [Matrix.trace_fin_two]
  have hdet : (crossTrackH σ₀).det = 0 := by simp [Matrix.det_fin_two]; ring
  rw [htr, hdet, mul_zero, sub_zero, Real.sqrt_sq (by positivity), sub_self, zero_div]

/-- Nilpotent coupling matrix `B = [[0, 0], [1, 0]]` in the nonlinear ILOS integrator term. -/
def crossTrackB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional unfolding of `crossTrackB`. -/
lemma crossTrackB_def :
    crossTrackB = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- Entrywise evaluation of `crossTrackB`. -/
@[simp]
lemma crossTrackB_apply (i j : Fin 2) :
    crossTrackB i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- State-dependent matrix `G(x) = (Δ_LOS / (xᵀ H(σ₀) x + Δ_LOS²)) • B` of the cross-track ODE. -/
noncomputable def crossTrackG (σ₀ Δ_LOS : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Δ_LOS / (dotProduct x ((crossTrackH σ₀).mulVec x) + Δ_LOS ^ 2)) • crossTrackB

/-- Definitional unfolding of `crossTrackG`. -/
lemma crossTrackG_def (σ₀ Δ_LOS : ℝ) (x : Fin 2 → ℝ) :
    crossTrackG σ₀ Δ_LOS x =
      (Δ_LOS / (dotProduct x ((crossTrackH σ₀).mulVec x) + Δ_LOS ^ 2)) • crossTrackB := by rfl

/-- Right-hand side `A x + G(x) x + κ [d_perp, 0]ᵀ` of the parameterized cross-track error dynamics
with linear rate `γ` and disturbance gain `κ`. -/
noncomputable def crossTrackDrift (γ σ₀ Δ_LOS k_d κ : ℝ)
    (x : Fin 2 → ℝ) (d_perp : ℝ) : Fin 2 → ℝ :=
  (crossTrackA γ σ₀ k_d).mulVec x + (crossTrackG σ₀ Δ_LOS x).mulVec x +
    κ • fun i ↦ if i = 0 then d_perp else 0

/-- Definitional unfolding of `crossTrackDrift`. -/
lemma crossTrackDrift_def (γ σ₀ Δ_LOS k_d κ : ℝ) (x : Fin 2 → ℝ) (d_perp : ℝ) :
    crossTrackDrift γ σ₀ Δ_LOS k_d κ x d_perp =
      (crossTrackA γ σ₀ k_d).mulVec x + (crossTrackG σ₀ Δ_LOS x).mulVec x +
        κ • fun i ↦ if i = 0 then d_perp else 0 := by rfl

/-- First coordinate of `crossTrackDrift`. -/
@[simp]
theorem crossTrackDrift_zero (γ σ₀ Δ_LOS k_d κ : ℝ) (x : Fin 2 → ℝ) (d_perp : ℝ) :
    crossTrackDrift γ σ₀ Δ_LOS k_d κ x d_perp 0 =
      -γ * x 0 - γ * σ₀ * x 1 + κ * d_perp := by
  rw [crossTrackDrift_def, crossTrackG_def]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Second coordinate of `crossTrackDrift`, matching `ilosIntegratorDrift`. -/
@[simp]
theorem crossTrackDrift_one (γ σ₀ Δ_LOS k_d κ : ℝ) (x : Fin 2 → ℝ) (d_perp : ℝ) :
    crossTrackDrift γ σ₀ Δ_LOS k_d κ x d_perp 1 =
      ilosIntegratorDrift σ₀ Δ_LOS k_d (x 0) (x 1) := by
  rw [crossTrackDrift_def, crossTrackG_def, ilosIntegratorDrift_def]
  simp only [Pi.add_apply, Pi.smul_apply, mulVec, Matrix.smul_apply, smul_eq_mul, one_ne_zero,
    ↓reduceIte, mul_zero, add_zero]
  rw [crossTrackH_quadForm]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Along the physical closed-loop microswimmer dynamics, `crossTrackState θ_r (p t) (s t)` evolves
according to `crossTrackDrift` with `γ = e11 * α_d` and `κ = 1`. -/
theorem hasDerivAt_crossTrackState_closedLoop (θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (d_μ : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hp : HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) t)
    (hs : HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t)) (s t)) t) :
    HasDerivAt (fun τ ↦ crossTrackState θ_r (p τ) (s τ))
      (crossTrackDrift (e11 * α_d) σ₀ Δ_LOS k_d 1
        (crossTrackState θ_r (p t) (s t)) (disturbPerp θ_r (d_μ t))) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa only [Fin.zero_eta, crossTrackState_zero, crossTrackState_one, crossTrackDrift_zero,
      one_mul, neg_mul] using hasDerivAt_crossTrackError_closedLoop θ_r e11 α_d σ₀ Δ_LOS p s d_μ hp
  · simpa only [Fin.mk_one, crossTrackState_zero, crossTrackState_one, crossTrackDrift_one] using hs

/-- Symmetrized coupling matrix `Bᵀ P + P B` appearing in the Lyapunov derivative of the nonlinear
integrator term. -/
def symPartBP (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  crossTrackBᵀ * P + P * crossTrackB

/-- Definitional unfolding of `symPartBP`. -/
lemma symPartBP_def (P : Matrix (Fin 2) (Fin 2) ℝ) :
    symPartBP P = crossTrackBᵀ * P + P * crossTrackB := by rfl

/-- Symmetry of `symPartBP P` when `P` is symmetric. -/
theorem symPartBP_isSymm {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    (symPartBP P).IsSymm := by
  rw [Matrix.IsSymm, symPartBP_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hP.eq, add_comm]

/-- Exact maximum eigenvalue `P 0 1 + √(P 0 1² + P 1 1²)` of `Bᵀ P + P B` for symmetric `P`. -/
theorem symPartBP_maxEigenvalue {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) :
    (Matrix.isHermitian_iff_isSymm.mpr (symPartBP_isSymm hP)).maxEigenvalue =
      P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := by
  rw [Matrix.maxEigenvalue_fin_two_of_isSymm (symPartBP_isSymm hP)]
  have hp10 : P 1 0 = P 0 1 := hP.apply 0 1
  have htr : (symPartBP P).trace = 2 * P 0 1 := by
    rw [symPartBP_def]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp10]
    ring
  have hdet : (symPartBP P).det = -(P 1 1 ^ 2) := by
    rw [symPartBP_def]
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp10]
    ring
  have hdisc : (symPartBP P).trace ^ 2 - 4 * (symPartBP P).det =
      (2 * Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) ^ 2 := by
    rw [htr, hdet, mul_pow 2 (Real.sqrt _), Real.sq_sqrt (by positivity)]
    ring
  rw [hdisc, Real.sqrt_sq (by positivity), htr]
  ring

/-! ### 2. Quadratic Lyapunov Function and Derivative Inequality -/

/-- Quadratic Lyapunov candidate `V(x) = xᵀ P x` on `Fin 2 → ℝ`. -/
def lyapunovV (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  dotProduct x (P.mulVec x)

/-- Definitional unfolding of `lyapunovV`. -/
lemma lyapunovV_def (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    lyapunovV P x = dotProduct x (P.mulVec x) := by rfl

private lemma norm_sq_toLp_fin2 (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_toLp_fin2_eq_sqrt (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), norm_sq_toLp_fin2]
  simp [dotProduct, Fin.sum_univ_two, sq]

/-- Two-sided Rayleigh quotient bounds `λ_min(P) ‖x‖² ≤ V(x) ≤ λ_max(P) ‖x‖²` for positive-definite
`P`. -/
theorem lyapunovV_bounds {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (x : Fin 2 → ℝ) :
    hP.isHermitian.minEigenvalue * ‖WithLp.toLp 2 x‖ ^ 2 ≤ lyapunovV P x ∧
      lyapunovV P x ≤ hP.isHermitian.maxEigenvalue * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [lyapunovV_def, norm_sq_toLp_fin2]
  exact ⟨hP.isHermitian.minEigenvalue_mul_dotProduct_le x,
    hP.isHermitian.dotProduct_le_maxEigenvalue_mul x⟩

/-- Exact time derivative of `V(x(τ)) = x(τ)ᵀ P x(τ)` along a trajectory of `crossTrackDrift`. -/
theorem hasDerivAt_lyapunovV {γ σ₀ Δ_LOS k_d κ : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) {x : ℝ → Fin 2 → ℝ} {d_perp : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t) :
    HasDerivAt (fun τ ↦ lyapunovV P (x τ))
      (dotProduct (x t) (((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d).mulVec (x t)) +
        (Δ_LOS / (dotProduct (x t) ((crossTrackH σ₀).mulVec (x t)) + Δ_LOS ^ 2)) *
          dotProduct (x t) ((symPartBP P).mulVec (x t)) +
        2 * κ * dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d_perp t else 0)) t := by
  have hx_coord := hasDerivAt_pi.mp hx
  have hx0 := hx_coord 0
  have hx1 := hx_coord 1
  have hp10 : P 1 0 = P 0 1 := hP.apply 0 1
  have hfun : (fun τ ↦ lyapunovV P (x τ)) = fun τ ↦
      x τ 0 * (P 0 0 * x τ 0 + P 0 1 * x τ 1) +
        x τ 1 * (P 1 0 * x τ 0 + P 1 1 * x τ 1) := by
    ext τ
    simp [lyapunovV_def, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hfun]
  set dx := crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)
  have hlin0 : HasDerivAt (fun τ ↦ P 0 0 * x τ 0 + P 0 1 * x τ 1)
      (P 0 0 * dx 0 + P 0 1 * dx 1) t :=
    (hx0.const_mul (P 0 0)).add (hx1.const_mul (P 0 1))
  have hlin1 : HasDerivAt (fun τ ↦ P 1 0 * x τ 0 + P 1 1 * x τ 1)
      (P 1 0 * dx 0 + P 1 1 * dx 1) t :=
    (hx0.const_mul (P 1 0)).add (hx1.const_mul (P 1 1))
  refine ((hx0.mul hlin0).add (hx1.mul hlin1)).congr_deriv ?_
  set c := Δ_LOS / (dotProduct (x t) ((crossTrackH σ₀).mulVec (x t)) + Δ_LOS ^ 2)
  have hdx0 : dx 0 = -γ * x t 0 - γ * σ₀ * x t 1 + κ * d_perp t := crossTrackDrift_zero ..
  have hdx1 : dx 1 = -k_d * x t 1 + c * x t 0 := by
    change crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t) 1 = _
    rw [crossTrackDrift_one, ilosIntegratorDrift_def]
    simp only [c, crossTrackH_quadForm]
    ring
  have hr1 : dotProduct (x t)
      (((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d).mulVec (x t)) =
      -2 * γ * P 0 0 * x t 0 ^ 2 - 2 * (γ * σ₀ * P 0 0 + (γ + k_d) * P 0 1) * x t 0 * x t 1 -
        2 * (γ * σ₀ * P 0 1 + k_d * P 1 1) * x t 1 ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, crossTrackA_apply, hp10]
    ring
  have hr2 : dotProduct (x t) ((symPartBP P).mulVec (x t)) =
      2 * P 0 1 * x t 0 ^ 2 + 2 * P 1 1 * x t 0 * x t 1 := by
    simp only [symPartBP_def, dotProduct, mulVec, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, crossTrackB_apply, hp10]
    ring
  have hr3 : dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d_perp t else 0) =
      (P 0 0 * x t 0 + P 0 1 * x t 1) * d_perp t := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, hp10]
    ring
  change dx 0 * (P 0 0 * x t 0 + P 0 1 * x t 1) + x t 0 * (P 0 0 * dx 0 + P 0 1 * dx 1) +
      (dx 1 * (P 1 0 * x t 0 + P 1 1 * x t 1) + x t 1 * (P 1 0 * dx 0 + P 1 1 * dx 1)) =
    dotProduct (x t) (((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d).mulVec (x t)) +
      c * dotProduct (x t) ((symPartBP P).mulVec (x t)) +
      2 * κ * dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d_perp t else 0)
  rw [hdx0, hdx1, hr1, hr2, hr3, hp10]
  ring

/-- Upper bound on the time derivative of `lyapunovV P` along `crossTrackDrift` combining the
Lyapunov equation `Aᵀ P + P A = -Γ`, the rank-one denominator bound from `λ_min(H) = 0`, the exact
eigenvalue of `Bᵀ P + P B`, and Cauchy–Schwarz on the first column of `P`. -/
theorem lyapunovV_deriv_le {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS) (hκ : 0 ≤ κ)
    {x : ℝ → Fin 2 → ℝ} {d_perp : ℝ → ℝ} {t V' : ℝ}
    (hx : HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t)
    (hV : HasDerivAt (fun τ ↦ lyapunovV P (x τ)) V' t) :
    V' ≤
      -(hΓ.isHermitian.minEigenvalue -
          (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS) *
        ‖WithLp.toLp 2 (x t)‖ ^ 2 +
      2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) * ‖WithLp.toLp 2 (x t)‖ * |d_perp t| := by
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hV_eq := hV.unique (hasDerivAt_lyapunovV hPsymm hx)
  rw [hV_eq, hlyap]
  have hterm1 : dotProduct (x t) ((-Γ).mulVec (x t)) ≤
      -hΓ.isHermitian.minEigenvalue * ‖WithLp.toLp 2 (x t)‖ ^ 2 := by
    rw [neg_mulVec, dotProduct_neg, norm_sq_toLp_fin2, neg_mul]
    exact neg_le_neg (hΓ.isHermitian.minEigenvalue_mul_dotProduct_le (x t))
  have hBPherm := Matrix.isHermitian_iff_isSymm.mpr (symPartBP_isSymm hPsymm)
  have hBP_eig : hBPherm.maxEigenvalue =
      P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := symPartBP_maxEigenvalue hPsymm
  have hBP_quad : dotProduct (x t) ((symPartBP P).mulVec (x t)) ≤
      (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) * ‖WithLp.toLp 2 (x t)‖ ^ 2 := by
    rw [norm_sq_toLp_fin2, ← hBP_eig]
    exact hBPherm.dotProduct_le_maxEigenvalue_mul (x t)
  have hlam_nonneg : 0 ≤ P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := by
    have habs : |P 0 1| ≤ Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (P 1 1)])
    linarith [neg_abs_le (P 0 1)]
  set D := dotProduct (x t) ((crossTrackH σ₀).mulVec (x t)) + Δ_LOS ^ 2
  have hD_ge : Δ_LOS ^ 2 ≤ D := by
    simp only [D, crossTrackH_quadForm]
    linarith [sq_nonneg (x t 0 + σ₀ * x t 1)]
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hΔ) hD_ge
  have hfrac_le : Δ_LOS / D ≤ 1 / Δ_LOS := by
    calc
      Δ_LOS / D ≤ Δ_LOS / Δ_LOS ^ 2 :=
        div_le_div_of_nonneg_left hΔ.le (sq_pos_of_pos hΔ) hD_ge
      _ = 1 / Δ_LOS := by field_simp [hΔ.ne']
  have hterm2 : (Δ_LOS / D) * dotProduct (x t) ((symPartBP P).mulVec (x t)) ≤
      ((P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS) * ‖WithLp.toLp 2 (x t)‖ ^ 2 := by
    calc
      (Δ_LOS / D) * dotProduct (x t) ((symPartBP P).mulVec (x t))
          ≤ (Δ_LOS / D) * ((P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) *
              ‖WithLp.toLp 2 (x t)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hBP_quad (div_pos hΔ hD_pos).le
      _ ≤ (1 / Δ_LOS) * ((P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) *
            ‖WithLp.toLp 2 (x t)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac_le (mul_nonneg hlam_nonneg (sq_nonneg _))
      _ = ((P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS) * ‖WithLp.toLp 2 (x t)‖ ^ 2 := by
          ring
  have hcs : |x t 0 * P 0 0 + x t 1 * P 0 1| ≤
      Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) * ‖WithLp.toLp 2 (x t)‖ := by
    rw [norm_toLp_fin2_eq_sqrt, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (x t 0 * P 0 1 - x t 1 * P 0 0)]
  have hdot_d : dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d_perp t else 0) =
      (x t 0 * P 0 0 + x t 1 * P 0 1) * d_perp t := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, hPsymm.apply 0 1]
    ring
  have hterm3 : 2 * κ * dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d_perp t else 0) ≤
      2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) * ‖WithLp.toLp 2 (x t)‖ * |d_perp t| := by
    rw [hdot_d]
    calc
      2 * κ * ((x t 0 * P 0 0 + x t 1 * P 0 1) * d_perp t)
          ≤ 2 * κ * |(x t 0 * P 0 0 + x t 1 * P 0 1) * d_perp t| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = 2 * κ * (|x t 0 * P 0 0 + x t 1 * P 0 1| * |d_perp t|) := by rw [abs_mul]
      _ ≤ 2 * κ * ((Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) * ‖WithLp.toLp 2 (x t)‖) * |d_perp t|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcs (abs_nonneg _)) (by positivity)
      _ = 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) * ‖WithLp.toLp 2 (x t)‖ * |d_perp t| := by
          ring
  linarith

/-! ### 3. Global Exponential Stability, Steady-State Velocity, and Input-to-State Stability -/

private lemma tendsto_const_mul_exp_neg_atTop (C r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-r * t)) atTop (𝓝 0) := by
  have hbot : Tendsto (fun t : ℝ ↦ -r * t) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  simpa only [mul_zero] using hexp.const_mul C

private lemma tendsto_zero_of_norm_le_exp {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {C r : ℝ} (hr : 0 < r)
    (hle : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-r * t)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg (f t)) ?_
    (tendsto_const_mul_exp_neg_atTop C r hr)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hle t ht

/-- **Global exponential stability (GES)** of the disturbance-free cross-track error dynamics: when
`P, Γ` are positive definite with `Aᵀ P + P A = -Γ` and
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS < λ_min(Γ)`, every forward trajectory decays exponentially to
the origin with explicit rate `(λ_min(Γ) - (P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS) / (2 λ_max(P))`. -/
theorem prop_los_ges {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {x : ℝ → Fin 2 → ℝ}
    (hode : ∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) 0) t) :
    let c₃ := hΓ.isHermitian.minEigenvalue - (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS
    (∀ t ≥ 0, ‖WithLp.toLp 2 (x t)‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖WithLp.toLp 2 (x 0)‖ *
        Real.exp (-(c₃ / (2 * hP.isHermitian.maxEigenvalue)) * t)) ∧
      Tendsto (fun t ↦ (WithLp.toLp 2 (x t) : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 0) := by
  intro c₃
  have hc₁ : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hc₂ : 0 < hP.isHermitian.maxEigenvalue :=
    hc₁.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc₃ : 0 < c₃ := sub_pos.mpr hstab
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  let d₀ : ℝ → ℝ := fun _ ↦ 0
  have hzero_vec : (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 0) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hode0 : ∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d 0 (x t) (d₀ t)) t := by
    intro t ht
    refine (hode t ht).congr_deriv ?_
    simp only [d₀, crossTrackDrift_def, hzero_vec, smul_zero]
  let V : ℝ → ℝ := fun t ↦ lyapunovV P (x t)
  let V' : ℝ → ℝ := fun t ↦
    dotProduct (x t) (((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d).mulVec (x t)) +
      (Δ_LOS / (dotProduct (x t) ((crossTrackH σ₀).mulVec (x t)) + Δ_LOS ^ 2)) *
        dotProduct (x t) ((symPartBP P).mulVec (x t)) +
      2 * (0 : ℝ) * dotProduct (x t) (P.mulVec fun i ↦ if i = 0 then d₀ t else 0)
  have hVd_two : ∀ s ∈ Ici (0 : ℝ), HasDerivAt V (V' s) s := fun s hs ↦
    hasDerivAt_lyapunovV (d_perp := d₀) hPsymm (hode0 s hs)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦
    (hVd_two s hs).continuousAt.continuousWithinAt
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hVd_two s hs).hasDerivWithinAt
  have hdec : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -c₃ * ‖WithLp.toLp 2 (x s)‖ ^ 2 := by
    intro s hs
    calc
      V' s ≤ -c₃ * ‖WithLp.toLp 2 (x s)‖ ^ 2 +
          2 * (0 : ℝ) * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) *
            ‖WithLp.toLp 2 (x s)‖ * |d₀ s| :=
        lyapunovV_deriv_le (d_perp := d₀) hP hΓ hlyap hΔ le_rfl (hode0 s hs) (hVd_two s hs)
      _ = -c₃ * ‖WithLp.toLp 2 (x s)‖ ^ 2 := by ring
  have hexp : ∀ t ≥ 0, ‖WithLp.toLp 2 (x t)‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖WithLp.toLp 2 (x 0)‖ *
        Real.exp (-(c₃ / (2 * hP.isHermitian.maxEigenvalue)) * t) := by
    intro t ht
    have hq := (ODE.quadraticLyapunov_exp_decay
      (p := fun s ↦ WithLp.toLp 2 (x s))
      hc₁ hc₂ hc₃.le hV_cont hVd
      (fun s _ ↦ (lyapunovV_bounds hP (x s)).1)
      (fun s _ ↦ (lyapunovV_bounds hP (x s)).2) hdec ht).2
    rw [sub_zero] at hq
    exact hq
  have hrate : 0 < c₃ / (2 * hP.isHermitian.maxEigenvalue) := by positivity
  exact ⟨hexp, tendsto_zero_of_norm_le_exp
    (f := fun t ↦ (WithLp.toLp 2 (x t) : EuclideanSpace ℝ (Fin 2))) hrate hexp⟩

/-- **Steady-state velocity convergence**: along the disturbance-free physical closed-loop ILOS
microswimmer dynamics, when the Lyapunov condition holds for `γ = e11 * α_d`, the swimmer velocity
`e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)` converges to `(e11 * α_d * Δ_LOS) • pathDir θ_r`
as `t → ∞`. -/
theorem prop_los_steady_state_velocity {θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA (e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (e11 * α_d) σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ}
    (hp : ∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) t)
    (hs : ∀ t ≥ 0, HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t))
      (s t)) t) :
    Tendsto (fun t ↦ e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) atTop
      (𝓝 ((e11 * α_d * Δ_LOS) • pathDir θ_r)) := by
  have hx_ode : ∀ t ≥ 0, HasDerivAt (fun τ ↦ crossTrackState θ_r (p τ) (s τ))
      (crossTrackDrift (e11 * α_d) σ₀ Δ_LOS k_d 1 (crossTrackState θ_r (p t) (s t)) 0) t := by
    intro t ht
    have hp' : HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + 0) t := by
      simpa only [add_zero] using hp t ht
    have hd0 : disturbPerp θ_r 0 = 0 := by rw [disturbPerp_def, inner_zero_right]
    simpa only [hd0] using
      hasDerivAt_crossTrackState_closedLoop θ_r e11 α_d σ₀ Δ_LOS k_d p s (fun _ ↦ 0) hp' (hs t ht)
  have hges := (prop_los_ges hP hΓ hlyap hΔ hstab hx_ode).2
  have hε : Tendsto (fun t ↦ crossTrackError θ_r (p t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, WithLp.ofLp_toLp, crossTrackState_zero, PiLp.zero_apply] using
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto 0).comp hges
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    simpa only [Function.comp_def, WithLp.ofLp_toLp, crossTrackState_one, PiLp.zero_apply] using
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto 0).comp hges
  have hcoeff : Tendsto (fun t ↦ e11 * α_d * (-crossTrackError θ_r (p t) - σ₀ * s t))
      atTop (𝓝 0) := by
    simpa using (hε.neg.sub (hs_lim.const_mul σ₀)).const_mul (e11 * α_d)
  have hfun : (fun t ↦ e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) = fun t ↦
      (e11 * α_d * Δ_LOS) • pathDir θ_r +
        (e11 * α_d * (-crossTrackError θ_r (p t) - σ₀ * s t)) • pathDirPerp θ_r := by
    ext t i
    rw [ilosRefField_eq_decomp, smul_add, smul_smul, smul_smul, mul_assoc, mul_assoc]
  rw [hfun]
  simpa only [zero_smul, add_zero] using
    tendsto_const_nhds.add (hcoeff.smul_const (pathDirPerp θ_r))

/-- **Componentwise zero-disturbance steady-state velocity convergence**: if both the cross-track
and along-track disturbance projections `disturbPerp θ_r (d_μ t)` and `disturbPar θ_r (d_μ t)`
vanish for all `t ≥ 0`, then `d_μ t = 0` on `[0, ∞)` and the physical closed-loop velocity
`e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t` converges to
`(e11 * α_d * Δ_LOS) • pathDir θ_r` as `t → ∞`. -/
theorem prop_los_steady_state_velocity_of_disturb_zero {θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA (e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (e11 * α_d) σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS <
      hΓ.isHermitian.minEigenvalue)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ}
    {d_μ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd_perp : ∀ t ≥ 0, disturbPerp θ_r (d_μ t) = 0)
    (hd_par : ∀ t ≥ 0, disturbPar θ_r (d_μ t) = 0)
    (hp : ∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) t)
    (hs : ∀ t ≥ 0, HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t))
      (s t)) t) :
    Tendsto (fun t ↦ e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) atTop
      (𝓝 ((e11 * α_d * Δ_LOS) • pathDir θ_r)) := by
  have hd_zero : ∀ t ≥ 0, d_μ t = 0 := by
    intro t ht
    have hpar : alongTrackPos θ_r (d_μ t) = 0 := by
      rw [alongTrackPos_def, ← disturbPar_def θ_r (d_μ t)]
      exact hd_par t ht
    have hperp : crossTrackError θ_r (d_μ t) = 0 := by
      rw [crossTrackError_def, ← disturbPerp_def θ_r (d_μ t)]
      exact hd_perp t ht
    rw [position_eq_path_decomp θ_r (d_μ t), hpar, hperp, zero_smul, zero_smul, add_zero]
  have hp0 : ∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) t := by
    intro t ht
    simpa only [hd_zero t ht, add_zero] using hp t ht
  refine (prop_los_steady_state_velocity hP hΓ hlyap hΔ hstab hp0 hs).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hd_zero t ht, add_zero]

private lemma posDef_entry_zero_zero_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    0 < P 0 0 := by
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h1 : hP.isHermitian.minEigenvalue * dotProduct e₀ e₀ ≤ dotProduct e₀ (P.mulVec e₀) :=
    hP.isHermitian.minEigenvalue_mul_dotProduct_le e₀
  have he₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct]
  have hPe₀ : dotProduct e₀ (P.mulVec e₀) = P 0 0 := by simp [e₀, dotProduct, mulVec]
  rw [he₀, mul_one, hPe₀] at h1
  exact hP.minEigenvalue_pos.trans_le h1

private lemma posDef_entry_one_one_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    0 < P 1 1 := by
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have h1 : hP.isHermitian.minEigenvalue * dotProduct e₁ e₁ ≤ dotProduct e₁ (P.mulVec e₁) :=
    hP.isHermitian.minEigenvalue_mul_dotProduct_le e₁
  have he₁ : dotProduct e₁ e₁ = 1 := by simp [e₁, dotProduct]
  have hPe₁ : dotProduct e₁ (P.mulVec e₁) = P 1 1 := by simp [e₁, dotProduct, mulVec]
  rw [he₁, mul_one, hPe₁] at h1
  exact hP.minEigenvalue_pos.trans_le h1

private lemma crossTrack_norm_sq_affine_bound {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS) (hκ : 0 ≤ κ)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {x : ℝ → Fin 2 → ℝ} {d_perp : ℝ → ℝ} {d_sup : ℝ}
    (hd : ∀ t ≥ 0, |d_perp t| ≤ d_sup)
    (hode : ∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t) :
    let c₁ := hP.isHermitian.minEigenvalue
    let c₂ := hP.isHermitian.maxEigenvalue
    let c₃ := hΓ.isHermitian.minEigenvalue - (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS
    let M := 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2)
    ∀ t ≥ 0, ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
      (c₂ / c₁) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-(c₃ / (2 * c₂)) * t) +
        (c₂ / c₁) * (M / c₃) ^ 2 * d_sup ^ 2 := by
  intro c₁ c₂ c₃ M t ht
  have hc₁ : 0 < c₁ := hP.minEigenvalue_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc₃ : 0 < c₃ := sub_pos.mpr hstab
  have hM_nonneg : 0 ≤ M := by positivity
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  let V : ℝ → ℝ := fun s ↦ lyapunovV P (x s)
  let V' : ℝ → ℝ := fun s ↦
    dotProduct (x s) (((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d).mulVec (x s)) +
      (Δ_LOS / (dotProduct (x s) ((crossTrackH σ₀).mulVec (x s)) + Δ_LOS ^ 2)) *
        dotProduct (x s) ((symPartBP P).mulVec (x s)) +
      2 * κ * dotProduct (x s) (P.mulVec fun i ↦ if i = 0 then d_perp s else 0)
  have hVd_two : ∀ s ∈ Ici (0 : ℝ), HasDerivAt V (V' s) s := fun s hs ↦
    hasDerivAt_lyapunovV hPsymm (hode s hs)
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦
    (hVd_two s hs).continuousAt.continuousWithinAt
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hVd_two s hs).hasDerivWithinAt
  let μ := c₃ / (2 * c₂)
  have hμ : 0 < μ := by positivity
  let C_dist := (M ^ 2 / (2 * c₃)) * d_sup ^ 2
  have hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -μ * V s + C_dist := by
    intro s hs
    have h1 := lyapunovV_deriv_le hP hΓ hlyap hΔ hκ (hode s hs) (hVd_two s hs)
    have hds : M * ‖WithLp.toLp 2 (x s)‖ * |d_perp s| ≤ M * ‖WithLp.toLp 2 (x s)‖ * d_sup :=
      mul_le_mul_of_nonneg_left (hd s hs) (mul_nonneg hM_nonneg (norm_nonneg _))
    have hyoung : M * ‖WithLp.toLp 2 (x s)‖ * d_sup ≤
        (c₃ / 2) * ‖WithLp.toLp 2 (x s)‖ ^ 2 + C_dist := by
      have hsq : 0 ≤ (1 / (2 * c₃)) * (c₃ * ‖WithLp.toLp 2 (x s)‖ - M * d_sup) ^ 2 := by positivity
      have hid : (c₃ / 2) * ‖WithLp.toLp 2 (x s)‖ ^ 2 + C_dist -
          M * ‖WithLp.toLp 2 (x s)‖ * d_sup =
          (1 / (2 * c₃)) * (c₃ * ‖WithLp.toLp 2 (x s)‖ - M * d_sup) ^ 2 := by
        simp only [C_dist]
        field_simp [hc₃.ne']
        ring
      linarith
    have hVup : V s / c₂ ≤ ‖WithLp.toLp 2 (x s)‖ ^ 2 := by
      rw [div_le_iff₀ hc₂, mul_comm]
      exact (lyapunovV_bounds hP (x s)).2
    have hV_rate : -(c₃ / 2) * ‖WithLp.toLp 2 (x s)‖ ^ 2 ≤ -μ * V s := by
      calc
        -(c₃ / 2) * ‖WithLp.toLp 2 (x s)‖ ^ 2 ≤ -(c₃ / 2) * (V s / c₂) :=
          mul_le_mul_of_nonpos_left hVup (by linarith)
        _ = -μ * V s := by simp only [μ]; ring
    change V' s ≤ -c₃ * ‖WithLp.toLp 2 (x s)‖ ^ 2 + M * ‖WithLp.toLp 2 (x s)‖ * |d_perp s| at h1
    linarith
  have hVt := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hV_cont hVd hle ht
  have hratio : C_dist / μ = c₂ * (M / c₃) ^ 2 * d_sup ^ 2 := by
    simp only [C_dist, μ]
    field_simp [hc₂.ne', hc₃.ne']
  have hexp_pos : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
  have h1m_le : (C_dist / μ) * (1 - Real.exp (-μ * t)) ≤ c₂ * (M / c₃) ^ 2 * d_sup ^ 2 := by
    rw [hratio]
    have hpos_coeff : 0 ≤ c₂ * (M / c₃) ^ 2 * d_sup ^ 2 := by positivity
    nlinarith
  have hV0 : V 0 * Real.exp (-μ * t) ≤ c₂ * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-μ * t) :=
    mul_le_mul_of_nonneg_right (lyapunovV_bounds hP (x 0)).2 hexp_pos
  have hlow := (lyapunovV_bounds hP (x t)).1
  have hcomb : c₁ * ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
      c₂ * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-μ * t) + c₂ * (M / c₃) ^ 2 * d_sup ^ 2 := by
    change c₁ * ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤ V t at hlow
    linarith
  have hdiv := (le_div_iff₀ hc₁).mpr (by linarith :
    ‖WithLp.toLp 2 (x t)‖ ^ 2 * c₁ ≤
      c₂ * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-μ * t) + c₂ * (M / c₃) ^ 2 * d_sup ^ 2)
  calc
    ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
        (c₂ * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-μ * t) +
          c₂ * (M / c₃) ^ 2 * d_sup ^ 2) / c₁ := hdiv
    _ = (c₂ / c₁) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-(c₃ / (2 * c₂)) * t) +
          (c₂ / c₁) * (M / c₃) ^ 2 * d_sup ^ 2 := by
        simp only [μ]
        ring

/-- **Input-to-state stability (ISS)** of the cross-track error dynamics: under the Lyapunov
stability condition `(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS < λ_min(Γ)` and `0 < κ`, there exist an
explicit class-`𝓚𝓛` transient bound `β` and class-`𝓚_∞` disturbance gain `γ_gain` bounding every
trajectory driven by a uniformly bounded disturbance `|d_perp t| ≤ d_sup`. -/
theorem prop_los_iss {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS) (hκ : 0 < κ)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue) :
    ∃ β γ_gain, ODE.IsClassKL β ∧ ODE.IsClassKInf γ_gain ∧
      ∀ (x : ℝ → Fin 2 → ℝ) (d_perp : ℝ → ℝ) (d_sup : ℝ),
        0 ≤ d_sup → (∀ t ≥ 0, |d_perp t| ≤ d_sup) →
        (∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t) →
        ∀ t ≥ 0, ‖WithLp.toLp 2 (x t)‖ ≤ β ‖WithLp.toLp 2 (x 0)‖ t + γ_gain d_sup := by
  let c₁ := hP.isHermitian.minEigenvalue
  let c₂ := hP.isHermitian.maxEigenvalue
  let c₃ := hΓ.isHermitian.minEigenvalue - (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS
  let M := 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2)
  have hc₁ : 0 < c₁ := hP.minEigenvalue_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc₃ : 0 < c₃ := sub_pos.mpr hstab
  have hP00 : 0 < P 0 0 := posDef_entry_zero_zero_pos hP
  have hcol_pos : 0 < Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hP00, sq_nonneg (P 0 1)])
  have hM : 0 < M := by positivity
  let C₀ := Real.sqrt (c₂ / c₁)
  let rate := c₃ / (4 * c₂)
  let G₀ := C₀ * (M / c₃)
  have hC₀ : 0 < C₀ := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hrate : 0 < rate := by positivity
  have hG₀ : 0 < G₀ := by positivity
  refine ⟨fun r t ↦ C₀ * r * Real.exp (-rate * t), fun s ↦ G₀ * s,
    ODE.isClassKL_mul_exp hC₀ hrate, ODE.isClassKInf_mul_left hG₀, ?_⟩
  intro x d_perp d_sup hd_nonneg hd hode t ht
  have hsq := crossTrack_norm_sq_affine_bound hP hΓ hlyap hΔ hκ.le hstab hd hode t ht
  set A := C₀ * ‖WithLp.toLp 2 (x 0)‖ * Real.exp (-rate * t)
  set B := G₀ * d_sup
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  refine le_of_sq_le_sq ?_ (add_nonneg hA_nonneg hB_nonneg)
  have hA_sq : A ^ 2 = (c₂ / c₁) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 *
      Real.exp (-(c₃ / (2 * c₂)) * t) := by
    simp only [A, C₀, rate]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le, ← Real.exp_nat_mul]
    congr 2
    field_simp [hc₂.ne']
    ring
  have hB_sq : B ^ 2 = (c₂ / c₁) * (M / c₃) ^ 2 * d_sup ^ 2 := by
    simp only [B, G₀, C₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le]
  nlinarith [mul_nonneg hA_nonneg hB_nonneg]

/-- **Sharp ultimate ball under bounded disturbances**: under the Lyapunov condition
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS < λ_min(Γ)`, every trajectory enters any open ball of radius
`R > √(λ_max(P) / λ_min(P)) * (2 κ √(P 0 0² + P 0 1²) / c₃) * d_sup` in finite time. -/
theorem prop_los_ultimate_ball_general {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS) (hκ : 0 ≤ κ)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {x : ℝ → Fin 2 → ℝ} {d_perp : ℝ → ℝ} {d_sup R : ℝ}
    (hd_nonneg : 0 ≤ d_sup) (hd : ∀ t ≥ 0, |d_perp t| ≤ d_sup)
    (hode : ∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t)
    (hR : Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        (2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) /
          (hΓ.isHermitian.minEigenvalue -
            (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS)) * d_sup < R) :
    ∀ᶠ t in atTop, WithLp.toLp 2 (x t) ∈ Metric.ball 0 R := by
  let c₁ := hP.isHermitian.minEigenvalue
  let c₂ := hP.isHermitian.maxEigenvalue
  let c₃ := hΓ.isHermitian.minEigenvalue - (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS
  let M := 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2)
  have hc₁ : 0 < c₁ := hP.minEigenvalue_pos
  have hc₂ : 0 < c₂ := hc₁.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc₃ : 0 < c₃ := sub_pos.mpr hstab
  let R₀ := Real.sqrt (c₂ / c₁) * (M / c₃) * d_sup
  have hR₀_nonneg : 0 ≤ R₀ := by positivity
  have hR_pos : 0 < R := lt_of_le_of_lt hR₀_nonneg hR
  have hR₀_sq : R₀ ^ 2 = (c₂ / c₁) * (M / c₃) ^ 2 * d_sup ^ 2 := by
    simp only [R₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hc₂ hc₁).le]
  have hgap : 0 < R ^ 2 - R₀ ^ 2 := by nlinarith
  have hrate : 0 < c₃ / (2 * c₂) := by positivity
  have hexp_zero := tendsto_const_mul_exp_neg_atTop
    ((c₂ / c₁) * ‖WithLp.toLp 2 (x 0)‖ ^ 2) (c₃ / (2 * c₂)) hrate
  filter_upwards [eventually_ge_atTop (0 : ℝ), hexp_zero.eventually (gt_mem_nhds hgap)]
    with t ht hlt
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := crossTrack_norm_sq_affine_bound hP hΓ hlyap hΔ hκ hstab hd hode t ht
  have hnorm_sq_lt : ‖WithLp.toLp 2 (x t)‖ ^ 2 < R ^ 2 := by
    change ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
      (c₂ / c₁) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 * Real.exp (-(c₃ / (2 * c₂)) * t) +
        (c₂ / c₁) * (M / c₃) ^ 2 * d_sup ^ 2 at hsq
    linarith [hR₀_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x t))]

/-- **Repaired ultimate-ball convergence**: when the strengthened eigenvalue condition
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS + 2 κ √(P 0 0² + P 0 1²) < λ_min(Γ)` holds and
`|d_perp t| ≤ d_star` (`0 < d_star`), trajectories eventually enter both the sharp ball of radius
`d_star √(λ_max(P) / λ_min(P))` and the larger ball of radius `d_star (λ_max(P) / λ_min(P))`. -/
theorem prop_los_ultimate_ball_repaired {γ σ₀ Δ_LOS k_d κ : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS) (hκ : 0 ≤ κ)
    (hstab_iss : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS +
      2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) < hΓ.isHermitian.minEigenvalue)
    {x : ℝ → Fin 2 → ℝ} {d_perp : ℝ → ℝ} {d_star : ℝ}
    (hd_pos : 0 < d_star) (hd : ∀ t ≥ 0, |d_perp t| ≤ d_star)
    (hode : ∀ t ≥ 0, HasDerivAt x (crossTrackDrift γ σ₀ Δ_LOS k_d κ (x t) (d_perp t)) t) :
    (∀ᶠ t in atTop, WithLp.toLp 2 (x t) ∈
      Metric.ball 0 (d_star *
        Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue))) ∧
    (∀ᶠ t in atTop, WithLp.toLp 2 (x t) ∈
      Metric.ball 0 (d_star *
        (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue))) := by
  have hc₁ : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hle_eig : hP.isHermitian.minEigenvalue ≤ hP.isHermitian.maxEigenvalue :=
    hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc₂ : 0 < hP.isHermitian.maxEigenvalue := hc₁.trans_le hle_eig
  have hM_nonneg : 0 ≤ 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) := by positivity
  have hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS <
      hΓ.isHermitian.minEigenvalue := by linarith
  let c₃ := hΓ.isHermitian.minEigenvalue - (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS
  have hc₃ : 0 < c₃ := sub_pos.mpr hstab
  have hratio_lt : 2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) / c₃ < 1 :=
    (div_lt_one hc₃).mpr (by simp only [c₃]; linarith)
  have hsqrt_pos : 0 < Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) :=
    Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  have hR : Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
      (2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) / c₃) * d_star <
      d_star * Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) := by
    nlinarith [mul_pos hsqrt_pos hd_pos]
  have hball1 := prop_los_ultimate_ball_general hP hΓ hlyap hΔ hκ hstab hd_pos.le hd hode hR
  refine ⟨hball1, hball1.mono fun t ht ↦ ?_⟩
  have h1_le_q : 1 ≤ hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue :=
    (one_le_div hc₁).mpr hle_eig
  have hsqrt_le_q : Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) ≤
      hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue := by
    set q := hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hsqrt_le_q hd_pos.le) ht

/-- **Practical stabilization of the cross-track error**: for any positive gain `e11 > 0`,
disturbance bound `d_star ≥ 0`, and target accuracy `η > 0`, there exist fixed ILOS design gains
`(α_d, k_d, σ₀, Δ_LOS)` with positive components such that every forward closed-loop trajectory
with `‖d_μ t‖ ≤ d_star` eventually satisfies `|crossTrackError θ_r (p t)| < η`. -/
theorem practical_stabilization_crossTrackError {e11 d_star η : ℝ}
    (he11 : 0 < e11) (hd_star : 0 ≤ d_star) (hη : 0 < η) :
    ∃ α_d k_d σ₀ Δ_LOS : ℝ,
      0 < α_d ∧ 0 < k_d ∧ 0 < σ₀ ∧ 0 < Δ_LOS ∧
      ∀ (θ_r : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ)
        (d_μ : ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ≥ 0, ‖d_μ t‖ ≤ d_star) →
        (∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) + d_μ t) t) →
        (∀ t ≥ 0, HasDerivAt s
          (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t)) (s t)) t) →
        ∀ᶠ t in atTop, |crossTrackError θ_r (p t)| < η := by
  let γ : ℝ := max 1 (4 * d_star / η + 1)
  have hγ_ge1 : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ_ge1
  have hγ_gt : 4 * d_star / η < γ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨γ / e11, γ, 1 / 2, 1, by positivity, hγ_pos, by positivity, one_pos, ?_⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
    -((crossTrackA γ (1 / 2) γ)ᵀ * P + P * crossTrackA γ (1 / 2) γ)
  have hP : P.PosDef := Matrix.PosDef.one
  have hΓ_symm : Γ.IsSymm := by
    ext i j
    dsimp only [Γ, P]
    fin_cases i <;> fin_cases j <;> simp
  have hΓ_tr : Γ.trace = 4 * γ := by
    dsimp only [Γ, P]
    simp [Matrix.trace_fin_two]
    ring
  have hΓ_det : Γ.det = (15 / 4) * γ ^ 2 := by
    dsimp only [Γ, P]
    simp [Matrix.det_fin_two]
    ring
  have hΓ : Γ.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by rw [hΓ_tr]; positivity, by rw [hΓ_det]; positivity⟩
  have hlyap : (crossTrackA γ (1 / 2) γ)ᵀ * P + P * crossTrackA γ (1 / 2) γ = -Γ := by simp [Γ]
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hP_tr : P.trace = 2 := by simp [P]
  have hP_det : P.det = 1 := by simp [P]
  have hP_min : hP.isHermitian.minEigenvalue = 1 := by
    rw [show hP.isHermitian = Matrix.isHermitian_iff_isSymm.mpr hP_symm from rfl,
      Matrix.minEigenvalue_fin_two_of_isSymm hP_symm, hP_tr, hP_det]
    norm_num
  have hP_max : hP.isHermitian.maxEigenvalue = 1 := by
    rw [show hP.isHermitian = Matrix.isHermitian_iff_isSymm.mpr hP_symm from rfl,
      Matrix.maxEigenvalue_fin_two_of_isSymm hP_symm, hP_tr, hP_det]
    norm_num
  have hΓ_min : hΓ.isHermitian.minEigenvalue = (3 / 2) * γ := by
    rw [show hΓ.isHermitian = Matrix.isHermitian_iff_isSymm.mpr hΓ_symm from rfl,
      Matrix.minEigenvalue_fin_two_of_isSymm hΓ_symm, hΓ_tr, hΓ_det]
    have hdisc_sq : (4 * γ) ^ 2 - 4 * ((15 / 4) * γ ^ 2) = γ ^ 2 := by ring
    rw [hdisc_sq, Real.sqrt_sq hγ_pos.le]
    ring
  have hP00 : P 0 0 = 1 := rfl
  have hP01 : P 0 1 = 0 := rfl
  have hP11 : P 1 1 = 1 := rfl
  have hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / (1 : ℝ) <
      hΓ.isHermitian.minEigenvalue := by
    rw [hP01, hP11, hΓ_min]
    have hsqrt_one : Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) = 1 := by norm_num
    rw [hsqrt_one]
    linarith
  have hR : Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
      (2 * (1 : ℝ) * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) /
        (hΓ.isHermitian.minEigenvalue -
          (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / (1 : ℝ))) * d_star < η := by
    rw [hP_min, hP_max, hΓ_min, hP00, hP01, hP11]
    have hsqrt1 : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    have hsqrt2 : Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
    have hsqrt3 : Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) = 1 := by norm_num
    rw [hsqrt1, hsqrt2, hsqrt3]
    have hlhs : (1 : ℝ) * (2 * 1 * 1 / ((3 / 2) * γ - (0 + 1) / 1)) * d_star =
        (2 / ((3 / 2) * γ - 1)) * d_star := by ring
    rw [hlhs]
    have hden_ge : γ / 2 ≤ (3 / 2) * γ - 1 := by linarith
    have hden_pos : 0 < γ / 2 := by positivity
    have hfrac_le : 2 / ((3 / 2) * γ - 1) ≤ 4 / γ := by
      calc
        2 / ((3 / 2) * γ - 1) ≤ 2 / (γ / 2) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
        _ = 4 / γ := by ring
    have hmul_le : (2 / ((3 / 2) * γ - 1)) * d_star ≤ (4 / γ) * d_star :=
      mul_le_mul_of_nonneg_right hfrac_le hd_star
    have h4d_lt : 4 * d_star < γ * η := by
      have := mul_lt_mul_of_pos_right hγ_gt hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have hbound_lt : (4 / γ) * d_star < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hγ_pos]
      linarith
    exact hmul_le.trans_lt hbound_lt
  intro θ_r p s d_μ hd hp hs
  have he_mul : e11 * (γ / e11) = γ := mul_div_cancel₀ γ he11.ne'
  have hd_perp : ∀ t ≥ 0, |disturbPerp θ_r (d_μ t)| ≤ d_star := fun t ht ↦
    (abs_disturbPerp_le_norm θ_r (d_μ t)).trans (hd t ht)
  have hode : ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ crossTrackState θ_r (p τ) (s τ))
        (crossTrackDrift γ (1 / 2) 1 γ 1
          (crossTrackState θ_r (p t) (s t)) (disturbPerp θ_r (d_μ t))) t := by
    intro t ht
    have hd_x := hasDerivAt_crossTrackState_closedLoop θ_r e11 (γ / e11) (1 / 2) 1 γ p s d_μ
      (hp t ht) (hs t ht)
    rwa [he_mul] at hd_x
  have hball := prop_los_ultimate_ball_general hP hΓ hlyap one_pos zero_le_one hstab
    hd_star hd_perp hode hR
  refine hball.mono fun t ht ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hcoord : |crossTrackError θ_r (p t)| ≤
      ‖(WithLp.toLp 2 (crossTrackState θ_r (p t) (s t)) : EuclideanSpace ℝ (Fin 2))‖ := by
    have hle := PiLp.norm_apply_le
      (WithLp.toLp 2 (crossTrackState θ_r (p t) (s t)) : EuclideanSpace ℝ (Fin 2)) 0
    simpa only [WithLp.ofLp_toLp, crossTrackState_zero, Real.norm_eq_abs] using hle
  exact hcoord.trans_lt ht

/-- **Impossibility of unit disturbance gain dominance for `κ = γ`**: when the disturbance gain
equals the linear cross-track decay rate (`κ = γ > 0`), no positive-definite matrices `P, Γ`
satisfying `Aᵀ P + P A = -Γ` can satisfy
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS + 2 γ √(P 0 0² + P 0 1²) < λ_min(Γ)` because
`λ_min(Γ) ≤ Γ 0 0 = 2 γ P 0 0`. -/
theorem not_exists_posDef_repaired_ball_of_eq_gain {γ σ₀ Δ_LOS k_d : ℝ}
    (hγ : 0 < γ) (hΔ : 0 < Δ_LOS) :
    ¬ ∃ (P Γ : Matrix (Fin 2) (Fin 2) ℝ), P.PosDef ∧ ∃ hΓ : Γ.PosDef,
      (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ ∧
      (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS +
        2 * γ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) < hΓ.isHermitian.minEigenvalue := by
  rintro ⟨P, Γ, hP, hΓ, hlyap, hlt⟩
  have hΓ00 : Γ 0 0 = 2 * γ * P 0 0 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlyap
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    linarith
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hmin_le : hΓ.isHermitian.minEigenvalue ≤ Γ 0 0 := by
    have h1 := hΓ.isHermitian.minEigenvalue_mul_dotProduct_le e₀
    have he₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct]
    have hΓe₀ : dotProduct e₀ (Γ.mulVec e₀) = Γ 0 0 := by simp [e₀, dotProduct, mulVec]
    rw [he₀, mul_one, hΓe₀] at h1
    exact h1
  have hP00_le : P 0 0 ≤ Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) := by
    calc
      P 0 0 ≤ |P 0 0| := le_abs_self _
      _ = Real.sqrt (P 0 0 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (P 0 1)])
  have hP11_pos : 0 < P 1 1 := posDef_entry_one_one_pos hP
  have hnum_pos : 0 < P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := by
    have hstrict : |P 0 1| < Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hP11_pos])
    linarith [neg_abs_le (P 0 1)]
  have hdiv_pos : 0 < (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS := div_pos hnum_pos hΔ
  have hmul_le : 2 * γ * P 0 0 ≤ 2 * γ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) :=
    mul_le_mul_of_nonneg_left hP00_le (by positivity)
  linarith

/-! ### 4. Path Forward Invariance and Steady-State Speed -/

/-- **Forward invariance of `𝒫 × {0}`**: under the disturbance-free closed-loop ILOS dynamics and
Lyapunov stability condition for `γ = e11 * α_d`, any trajectory starting on the target straight
line `straightLine θ_r` with `s 0 = 0` remains in `straightLine θ_r × {0}` and moves with constant
velocity `(e11 * α_d * Δ_LOS) • pathDir θ_r` for all `t ≥ 0`. -/
theorem corr_invariance_set {θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA (e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (e11 * α_d) σ₀ k_d = -Γ)
    (hΔ : 0 < Δ_LOS)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ}
    (hp : ∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) t)
    (hs : ∀ t ≥ 0, HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t))
      (s t)) t)
    (hp0 : p 0 ∈ straightLine θ_r) (hs0 : s 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (p t ∈ straightLine θ_r ∧ s t = 0) ∧
      e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) = (e11 * α_d * Δ_LOS) • pathDir θ_r := by
  have hx_ode : ∀ τ ≥ 0, HasDerivAt (fun u ↦ crossTrackState θ_r (p u) (s u))
      (crossTrackDrift (e11 * α_d) σ₀ Δ_LOS k_d 1 (crossTrackState θ_r (p τ) (s τ)) 0) τ := by
    intro τ hτ
    have hp' : HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p τ) (s τ) + 0) τ := by
      simpa only [add_zero] using hp τ hτ
    have hd0 : disturbPerp θ_r 0 = 0 := by rw [disturbPerp_def, inner_zero_right]
    simpa only [hd0] using
      hasDerivAt_crossTrackState_closedLoop θ_r e11 α_d σ₀ Δ_LOS k_d p s (fun _ ↦ 0) hp' (hs τ hτ)
  have hx0 : (WithLp.toLp 2 (crossTrackState θ_r (p 0) (s 0)) : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i
    · simp [(mem_straightLine_iff θ_r (p 0)).mp hp0]
    · simp [hs0]
  have hle := (prop_los_ges hP hΓ hlyap hΔ hstab hx_ode).1 t ht
  rw [hx0, norm_zero, mul_zero, zero_mul] at hle
  have hxt_zero :
      (WithLp.toLp 2 (crossTrackState θ_r (p t) (s t)) : EuclideanSpace ℝ (Fin 2)) = 0 :=
    norm_le_zero_iff.mp hle
  have hεt : crossTrackError θ_r (p t) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxt_zero
  have hst : s t = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxt_zero
  have hpt : p t ∈ straightLine θ_r := (mem_straightLine_iff θ_r (p t)).mpr hεt
  refine ⟨⟨hpt, hst⟩, ?_⟩
  rw [hst, ilosRefField_on_path θ_r α_d σ₀ Δ_LOS hpt, smul_smul, mul_assoc]

/-- **Steady-state path-following speed**: on the invariant set `straightLine θ_r × {0}`, when
`0 < e11`, `0 < α_d`, and `0 < Δ_LOS`, the microswimmer speed along the path equals
`v⋆ = e11 * α_d * Δ_LOS`. -/
theorem corr_invariance_speed {θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ}
    {P Γ : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) (hΓ : Γ.PosDef)
    (hlyap : (crossTrackA (e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (e11 * α_d) σ₀ k_d = -Γ)
    (he11 : 0 < e11) (hα : 0 < α_d) (hΔ : 0 < Δ_LOS)
    (hstab : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ → ℝ}
    (hp : ∀ t ≥ 0, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) t)
    (hs : ∀ t ≥ 0, HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t))
      (s t)) t)
    (hp0 : p 0 ∈ straightLine θ_r) (hs0 : s 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)‖ = e11 * α_d * Δ_LOS := by
  have hvel := (corr_invariance_set hP hΓ hlyap hΔ hstab hp hs hp0 hs0 ht).2
  rw [hvel, norm_smul, norm_pathDir, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **Explicit global trajectory on `𝒫 × {0}`**: for any initial point `p₀ ∈ straightLine θ_r`,
`p t = p₀ + (e11 * α_d * Δ_LOS * t) • pathDir θ_r` and `s t = 0` satisfy the disturbance-free
closed-loop ILOS ODE for all `t : ℝ` and remain in `straightLine θ_r × {0}`. -/
theorem corr_invariance_exists_traj (θ_r e11 α_d σ₀ Δ_LOS k_d : ℝ)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ straightLine θ_r) :
    let p : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ p₀ + (e11 * α_d * Δ_LOS * t) • pathDir θ_r
    let s : ℝ → ℝ := fun _ ↦ 0
    p 0 = p₀ ∧ s 0 = 0 ∧
      (∀ t, p t ∈ straightLine θ_r ∧ s t = 0) ∧
      (∀ t, HasDerivAt p (e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t)) t) ∧
      (∀ t, HasDerivAt s (ilosIntegratorDrift σ₀ Δ_LOS k_d (crossTrackError θ_r (p t))
        (s t)) t) := by
  intro p s
  rw [straightLine_def] at hp₀
  rcases hp₀ with ⟨τ₀, rfl⟩
  have hmem : ∀ t, p t ∈ straightLine θ_r := by
    intro t
    rw [straightLine_def]
    exact ⟨τ₀ + e11 * α_d * Δ_LOS * t, by simp [p, add_smul]⟩
  refine ⟨by simp [p], rfl, fun t ↦ ⟨hmem t, rfl⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hvel : e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) (s t) =
        (e11 * α_d * Δ_LOS) • pathDir θ_r := by
      change e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p t) 0 = _
      rw [ilosRefField_on_path θ_r α_d σ₀ Δ_LOS (hmem t), smul_smul, mul_assoc]
    rw [hvel]
    have hlin : HasDerivAt (fun u : ℝ ↦ e11 * α_d * Δ_LOS * u) (e11 * α_d * Δ_LOS) t :=
      ((hasDerivAt_id' t).const_mul (e11 * α_d * Δ_LOS)).congr_deriv (mul_one _)
    exact (hlin.smul_const (pathDir θ_r)).const_add (τ₀ • pathDir θ_r)
  · have hε : crossTrackError θ_r (p t) = 0 := (mem_straightLine_iff θ_r (p t)).mp (hmem t)
    rw [hε, show s t = 0 from rfl, ilosIntegratorDrift_zero_zero]
    exact hasDerivAt_const t 0

/-! ### 5. Scaled `Γ` Eigenvalue Polynomial and Design-Parameter Sufficiency -/

/-- **Exact scaled characteristic polynomial of `Γ = -(Aᵀ P + P A)`**: for symmetric `P` with
`γ ≠ 0` and `P 0 1 ≠ 0`, `2 γ P 0 1 r` is an eigenvalue of `Γ` (`det ((2 γ P 0 1 r) • 1 - Γ) = 0`)
if and only if `r` is a root of the corrected monic quadratic polynomial in `P 0 0 / P 0 1`,
`P 1 1 / P 0 1`, `σ₀`, and `k_d / γ`. -/
theorem gamma_eigenvalue_quadratic {γ σ₀ k_d : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) (hγ : γ ≠ 0) (hp12 : P 0 1 ≠ 0) (r : ℝ) :
    let Γ := -((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d)
    Matrix.det ((2 * γ * P 0 1 * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Γ) = 0 ↔
      r ^ 2 - (P 0 0 / P 0 1 + σ₀ + (k_d / γ) * (P 1 1 / P 0 1)) * r +
        (σ₀ * P 0 0 / P 0 1 + (k_d / γ) * (P 0 0 * P 1 1) / P 0 1 ^ 2 -
          (1 / 4) * (σ₀ * P 0 0 / P 0 1 + (1 + k_d / γ)) ^ 2) = 0 := by
  intro Γ
  have hp10 : P 1 0 = P 0 1 := hP.apply 0 1
  have hdet_eq : Matrix.det ((2 * γ * P 0 1 * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Γ) =
      (2 * γ * P 0 1) ^ 2 *
        (r ^ 2 - (P 0 0 / P 0 1 + σ₀ + (k_d / γ) * (P 1 1 / P 0 1)) * r +
          (σ₀ * P 0 0 / P 0 1 + (k_d / γ) * (P 0 0 * P 1 1) / P 0 1 ^ 2 -
            (1 / 4) * (σ₀ * P 0 0 / P 0 1 + (1 + k_d / γ)) ^ 2)) := by
    dsimp only [Γ]
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hp10]
    field_simp [hγ, hp12]
    ring
  have hscale_ne : (2 * γ * P 0 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp12)
  rw [hdet_eq, mul_eq_zero, or_iff_right hscale_ne]

private lemma identity_lyapunov_minEigenvalue_gt {γ σ₀ k_d μ : ℝ}
    (hμ_nonneg : 0 ≤ μ) (hγ : μ < 2 * γ) (hk : μ < 2 * k_d)
    (hdisc : γ ^ 2 * σ₀ ^ 2 < (2 * γ - μ) * (2 * k_d - μ)) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d)
    P.PosDef ∧ ∃ hΓ : Γ.PosDef,
      (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ ∧
      μ < hΓ.isHermitian.minEigenvalue := by
  intro P Γ
  have hΓ_symm : Γ.IsSymm := by
    ext i j
    dsimp only [Γ, P]
    fin_cases i <;> fin_cases j <;> simp
  have hΓ_tr : Γ.trace = 2 * γ + 2 * k_d := by
    dsimp only [Γ, P]
    simp [Matrix.trace_fin_two]
    ring
  have hΓ_det : Γ.det = 4 * γ * k_d - γ ^ 2 * σ₀ ^ 2 := by
    dsimp only [Γ, P]
    simp [Matrix.det_fin_two]
    ring
  have htr_pos : 0 < Γ.trace := by linarith
  have hdet_pos : 0 < Γ.det := by
    have hprod_le : (2 * γ - μ) * (2 * k_d - μ) ≤ 4 * γ * k_d := by
      nlinarith [mul_nonneg hμ_nonneg (show 0 ≤ 2 * γ + 2 * k_d - μ by linarith)]
    linarith
  have hΓ_posDef : Γ.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨htr_pos, hdet_pos⟩
  refine ⟨Matrix.PosDef.one, hΓ_posDef, by simp [Γ], ?_⟩
  have hmin_eq : hΓ_posDef.isHermitian.minEigenvalue =
      (Γ.trace - Real.sqrt (Γ.trace ^ 2 - 4 * Γ.det)) / 2 := by
    rw [hΓ_posDef.isHermitian.minEigenvalue_congr rfl (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm)]
    exact Matrix.minEigenvalue_fin_two_of_isSymm hΓ_symm
  rw [hmin_eq]
  have hrad_nonneg : 0 ≤ Γ.trace ^ 2 - 4 * Γ.det := by
    rw [hΓ_tr, hΓ_det]
    nlinarith [sq_nonneg (2 * γ - 2 * k_d), sq_nonneg (γ * σ₀)]
  have hrhs_pos : 0 < Γ.trace - 2 * μ := by linarith
  have hsq_lt : Γ.trace ^ 2 - 4 * Γ.det < (Γ.trace - 2 * μ) ^ 2 := by
    have hid : (Γ.trace - 2 * μ) ^ 2 - (Γ.trace ^ 2 - 4 * Γ.det) =
        4 * ((2 * γ - μ) * (2 * k_d - μ) - γ ^ 2 * σ₀ ^ 2) := by
      rw [hΓ_tr, hΓ_det]
      ring
    linarith
  have hsqrt_lt : Real.sqrt (Γ.trace ^ 2 - 4 * Γ.det) < Γ.trace - 2 * μ := by
    rw [← Real.sqrt_sq hrhs_pos.le]
    exact Real.sqrt_lt_sqrt hrad_nonneg hsq_lt
  linarith

/-- **Explicit parameter condition for GES and ISS (`P = 1`)**: if `0 < Δ_LOS`, `1 / Δ_LOS < 2 γ`,
`1 / Δ_LOS < 2 k_d`, and `γ² σ₀² < (2 γ - 1 / Δ_LOS) (2 k_d - 1 / Δ_LOS)`, then `P = 1` and
`Γ = -(Aᵀ P + P A)` are positive definite and satisfy the Lyapunov stability inequality
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS < λ_min(Γ)`. -/
theorem exists_lyapunov_of_param_cond {γ σ₀ Δ_LOS k_d : ℝ}
    (hΔ : 0 < Δ_LOS) (hγ : 1 / Δ_LOS < 2 * γ) (hk : 1 / Δ_LOS < 2 * k_d)
    (hdisc : γ ^ 2 * σ₀ ^ 2 < (2 * γ - 1 / Δ_LOS) * (2 * k_d - 1 / Δ_LOS)) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d)
    P.PosDef ∧ ∃ hΓ : Γ.PosDef,
      (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ ∧
      (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue := by
  intro P Γ
  obtain ⟨hP, hΓ, hlyap, hgt⟩ :=
    identity_lyapunov_minEigenvalue_gt (show 0 ≤ 1 / Δ_LOS by positivity) hγ hk hdisc
  refine ⟨hP, hΓ, hlyap, ?_⟩
  have hval : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS = 1 / Δ_LOS := by
    simp [P]
  rw [hval]
  exact hgt

/-- **Explicit parameter condition for the repaired unit-gain ultimate ball (`P = 1`)**: if
`0 < Δ_LOS`, `0 ≤ κ`, `1 / Δ_LOS + 2 κ < 2 γ`, `1 / Δ_LOS + 2 κ < 2 k_d`, and
`γ² σ₀² < (2 γ - (1 / Δ_LOS + 2 κ)) (2 k_d - (1 / Δ_LOS + 2 κ))`, then `P = 1` and
`Γ = -(Aᵀ P + P A)` are positive definite and satisfy the strengthened ultimate-ball threshold
`(P 0 1 + √(P 0 1² + P 1 1²)) / Δ_LOS + 2 κ √(P 0 0² + P 0 1²) < λ_min(Γ)`. -/
theorem exists_lyapunov_repaired_ball_of_param_cond {γ σ₀ Δ_LOS k_d κ : ℝ}
    (hΔ : 0 < Δ_LOS) (hκ : 0 ≤ κ)
    (hγ : 1 / Δ_LOS + 2 * κ < 2 * γ) (hk : 1 / Δ_LOS + 2 * κ < 2 * k_d)
    (hdisc : γ ^ 2 * σ₀ ^ 2 <
      (2 * γ - (1 / Δ_LOS + 2 * κ)) * (2 * k_d - (1 / Δ_LOS + 2 * κ))) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d)
    P.PosDef ∧ ∃ hΓ : Γ.PosDef,
      (crossTrackA γ σ₀ k_d)ᵀ * P + P * crossTrackA γ σ₀ k_d = -Γ ∧
      (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS +
        2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) < hΓ.isHermitian.minEigenvalue := by
  intro P Γ
  obtain ⟨hP, hΓ, hlyap, hgt⟩ :=
    identity_lyapunov_minEigenvalue_gt (show 0 ≤ 1 / Δ_LOS + 2 * κ by positivity) hγ hk hdisc
  refine ⟨hP, hΓ, hlyap, ?_⟩
  have hval : (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS +
      2 * κ * Real.sqrt (P 0 0 ^ 2 + P 0 1 ^ 2) = 1 / Δ_LOS + 2 * κ := by
    simp [P]
  rw [hval]
  exact hgt

end Papers.arxiv_2104_14241
