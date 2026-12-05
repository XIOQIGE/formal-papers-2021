module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.LinearExample

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section VII: Two-Link Robotic Arm Closed-Loop Simulation Example

This module formalizes the 4-state nonlinear two-link robotic arm case study from Section VII
(`sec:NonlinearExample`, `eq:floatingeq`) of Omar J. Faqir and Eric C. Kerrigan,
*"Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
predictive control"* (`arXiv:2105.13799v1`), under standard Lean axioms:

1. **Quadratic stage cost, inertia denominator, and nonlinear manipulator dynamics**:
   `robotStageCost`, `robotDenom`, `robotDenom_ge` (`31 / 36 ≤ robotDenom θ`), `robotDenom_pos`,
   `robotDynamics`, and origin equilibrium `robotDynamics_zero`.
2. **Explicit local $\ell^1$ Lipschitz continuity**: `robotLipschitzConst R U`,
   `robotLipschitzConst_pos`, and `robotDynamics_local_lipschitz`.
3. **Joint-1 angular-velocity constraint set and Pontryagin tightening**:
   `robotConstraintSet` (`ω_α ∈ [-3 / 10, 3 / 10]`), `isClosed_robotConstraintSet`,
   `convex_robotConstraintSet`, `tightenedConstraintSet_robotConstraintSet`,
   `weightedSignedDist_robotConstraintSet`, and `weightedClosedBall_subset_robotConstraintSet`.
4. **Joint non-vacuity witness (`witness_section7_robotArm`)**: verifies `ConstraintAssumption`,
   `IsMeshQuasiUniform`, `IsPlantTrajectory`, `IsPiecewisePolyOnMesh`, `AbsErrorBounded`,
   `minIUTAbs_pos`, and `meshNodes_tightened_implies_actualState_box` with `Δ = 7 / 1000`, `p = 1`,
   and `M = fun _ ↦ 1` along an exact quadratic trajectory over `[0, 4]`.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section VII
`\label{sec:NonlinearExample}`, `\label{eq:floatingeq}`, `Images/TwoLinkRobotArmPlant.eps.png`,
lines 960–1036):
- Quadratic minimum-energy objective (lines 970–973): `robotStageCost`, `robotStageCost_nonneg`.
- Manipulator dynamics (`\label{eq:floatingeq}`, lines 975–984): `robotDenom`, `robotDenom_ge`,
  `robotDenom_pos`, `robotDynamics`, `robotDynamics_zero`.
- Local Lipschitz constant (line 986): `robotLipschitzConst`, `robotLipschitzConst_pos`,
  `robotDynamics_local_lipschitz`.
- Joint-1 velocity constraint set `ω_α ∈ [-0.3, 0.3]` and constraint tightening (lines 990–1025):
  `robotConstraintSet`, `isClosed_robotConstraintSet`, `convex_robotConstraintSet`,
  `tightenedConstraintSet_robotConstraintSet`, `weightedSignedDist_robotConstraintSet`,
  `weightedClosedBall_subset_robotConstraintSet`, `witness_section7_robotArm`.

## Source discrepancies

1. **Duplicate left-hand symbol `\dot\omega_\alpha` in `\label{eq:floatingeq}`**: in
   `arXiv:2105.13799v1` (Section VII, line 980), the second joint acceleration equation prints
   `\dot\omega_\alpha(t)` a second time by typographical oversight for `\dot\omega_\beta(t)`.
   `robotDynamics` formalizes coordinate `1` as `\dot\omega_\beta(t)`.
2. **Exogenous disturbance norm exponent on line 985**: in `arXiv:2105.13799v1` (Section VII,
   line 985), `\vecnorm{v(t)} \leq 5 \times 10^3` appears as a typographical oversight for
   `5 \times 10^{-3}` relative to the triggering threshold `\Delta = 7 \times 10^{-3}`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

/-! ### 1. Section VII: 4-state two-link robotic arm dynamics and Lipschitz bound -/

section TwoLinkRobotArmExample

/-- Quadratic minimum-energy stage cost `u₀² + u₁²` for the two-link robotic arm. -/
noncomputable def robotStageCost (_ : Fin 4 → ℝ) (u : Fin 2 → ℝ) (_ : ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- Definitional unfolding of `robotStageCost`. -/
lemma robotStageCost_def (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) :
    robotStageCost x u t = u 0 ^ 2 + u 1 ^ 2 := rfl

/-- Pointwise evaluation of `robotStageCost`. -/
@[simp, grind =] lemma robotStageCost_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) :
    robotStageCost x u t = u 0 ^ 2 + u 1 ^ 2 := rfl

/-- Nonnegativity of `robotStageCost`. -/
lemma robotStageCost_nonneg (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) :
    0 ≤ robotStageCost x u t := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Configuration-dependent inertia denominator `31 / 36 + 9 / 4 * (Real.sin θ) ^ 2` of the
two-link robotic arm. -/
noncomputable def robotDenom (θ : ℝ) : ℝ := 31 / 36 + 9 / 4 * (Real.sin θ) ^ 2

/-- Definitional unfolding of `robotDenom`. -/
lemma robotDenom_def (θ : ℝ) : robotDenom θ = 31 / 36 + 9 / 4 * (Real.sin θ) ^ 2 := rfl

/-- Pointwise evaluation of `robotDenom`. -/
@[simp, grind =] lemma robotDenom_apply (θ : ℝ) :
    robotDenom θ = 31 / 36 + 9 / 4 * (Real.sin θ) ^ 2 := rfl

/-- Uniform positive lower bound `31 / 36 ≤ robotDenom θ` across all joint angles `θ : ℝ`. -/
theorem robotDenom_ge (θ : ℝ) : 31 / 36 ≤ robotDenom θ := by
  rw [robotDenom_apply]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) (sq_nonneg (Real.sin θ))]

/-- Strict positivity `0 < robotDenom θ` across all joint angles `θ : ℝ`. -/
theorem robotDenom_pos (θ : ℝ) : 0 < robotDenom θ :=
  (by norm_num : (0 : ℝ) < 31 / 36).trans_le (robotDenom_ge θ)

/-- Global Lipschitz bound `|robotDenom θ₁ - robotDenom θ₂| ≤ 9 / 2 * |θ₁ - θ₂|`. -/
lemma abs_robotDenom_sub_le (θ₁ θ₂ : ℝ) : |robotDenom θ₁ - robotDenom θ₂| ≤ 9 / 2 * |θ₁ - θ₂| := by
  rw [robotDenom_apply, robotDenom_apply,
    show 31 / 36 + 9 / 4 * Real.sin θ₁ ^ 2 - (31 / 36 + 9 / 4 * Real.sin θ₂ ^ 2) =
      9 / 4 * (Real.sin θ₁ + Real.sin θ₂) * (Real.sin θ₁ - Real.sin θ₂) from by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num)]
  have hsum : |Real.sin θ₁ + Real.sin θ₂| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one θ₁, Real.abs_sin_le_one θ₂])
  calc 9 / 4 * |Real.sin θ₁ + Real.sin θ₂| * |Real.sin θ₁ - Real.sin θ₂|
      ≤ 9 / 4 * 2 * |θ₁ - θ₂| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num))
          (Real.abs_sin_sub_sin_le θ₁ θ₂) (abs_nonneg _) (by norm_num)
    _ = 9 / 2 * |θ₁ - θ₂| := by ring

/-- Nonlinear time-invariant 4-state dynamics `f(t, x, u)` of the two-link robotic arm with state
`x = ![ω_α, ω_β, θ, β]` and torque input `u = ![u₀, u₁]`. -/
noncomputable def robotDynamics (_ : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![(9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 +
      4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (x 2) * u 1) / robotDenom (x 2),
    (9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 1) ^ 2 + 7 / 2 * (x 0) ^ 2 -
      7 / 3 * u 1 + 3 / 2 * Real.cos (x 2) * (u 0 - u 1)) / robotDenom (x 2),
    x 0 - x 1, x 1]

/-- Definitional unfolding of `robotDynamics`. -/
lemma robotDynamics_def (t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    robotDynamics t x u =
      ![(9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 +
          4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (x 2) * u 1) / robotDenom (x 2),
        (9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 1) ^ 2 + 7 / 2 * (x 0) ^ 2 -
          7 / 3 * u 1 + 3 / 2 * Real.cos (x 2) * (u 0 - u 1)) / robotDenom (x 2),
        x 0 - x 1, x 1] := rfl

/-- Pointwise evaluation of `robotDynamics`. -/
@[simp, grind =] lemma robotDynamics_apply (t : ℝ) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (i : Fin 4) :
    robotDynamics t x u i =
      (![(9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 +
          4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (x 2) * u 1) / robotDenom (x 2),
        (9 / 4 * Real.sin (x 2) * Real.cos (x 2) * (x 1) ^ 2 + 7 / 2 * (x 0) ^ 2 -
          7 / 3 * u 1 + 3 / 2 * Real.cos (x 2) * (u 0 - u 1)) / robotDenom (x 2),
        x 0 - x 1, x 1] : Fin 4 → ℝ) i := rfl

/-- Origin equilibrium property `robotDynamics t 0 0 = 0` for all `t : ℝ`. -/
theorem robotDynamics_zero (t : ℝ) : robotDynamics t 0 0 = 0 := by ext i; fin_cases i <;> simp

/-- Explicit positive local $\ell^1$ state Lipschitz constant of `robotDynamics` on the box
`∀ i, |x i| ≤ R` and `∀ j, |u j| ≤ U`. -/
noncomputable def robotLipschitzConst (R U : ℝ) : ℝ :=
  2 + 36 / 31 * (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) + 5832 / 961 * (10 * R ^ 2 + 19 / 2 * U)

/-- Definitional unfolding of `robotLipschitzConst`. -/
lemma robotLipschitzConst_def (R U : ℝ) :
    robotLipschitzConst R U =
      2 + 36 / 31 * (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) +
        5832 / 961 * (10 * R ^ 2 + 19 / 2 * U) := rfl

/-- Pointwise evaluation of `robotLipschitzConst`. -/
@[simp, grind =] lemma robotLipschitzConst_apply (R U : ℝ) :
    robotLipschitzConst R U =
      2 + 36 / 31 * (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) +
        5832 / 961 * (10 * R ^ 2 + 19 / 2 * U) := rfl

/-- Strict positivity of `robotLipschitzConst R U` whenever `0 ≤ R` and `0 ≤ U`. -/
theorem robotLipschitzConst_pos {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) :
    0 < robotLipschitzConst R U := by rw [robotLipschitzConst_apply]; positivity

private lemma lpVecNorm_one_fin4 (z : Fin 4 → ℝ) :
    lpVecNorm 1 z = |z 0| + |z 1| + |z 2| + |z 3| := by
  rw [lpVecNorm_def, weightedLpNorm_def, Fin.sum_univ_four]; simp

private lemma sq_le_sq_of_abs_le {w R : ℝ} (hw : |w| ≤ R) : w ^ 2 ≤ R ^ 2 := by
  rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2

private lemma abs_trig_sq_le {R : ℝ} (θ w : ℝ) (hw : |w| ≤ R) :
    |Real.sin θ * Real.cos θ * w ^ 2| ≤ R ^ 2 := by
  rw [abs_mul, abs_mul, abs_sq]
  exact (mul_le_mul (mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
    (abs_nonneg _) zero_le_one) (sq_le_sq_of_abs_le hw) (sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 * 1)).trans_eq (by ring)

private lemma abs_trig_sq_sub_le {R : ℝ} (θ₁ θ₂ w₁ w₂ : ℝ)
    (hw₁ : |w₁| ≤ R) (hw₂ : |w₂| ≤ R) :
    |Real.sin θ₁ * Real.cos θ₁ * w₁ ^ 2 - Real.sin θ₂ * Real.cos θ₂ * w₂ ^ 2| ≤
      2 * R ^ 2 * |θ₁ - θ₂| + 2 * R * |w₁ - w₂| := by
  rw [show Real.sin θ₁ * Real.cos θ₁ * w₁ ^ 2 - Real.sin θ₂ * Real.cos θ₂ * w₂ ^ 2 =
      (Real.sin θ₁ - Real.sin θ₂) * (Real.cos θ₁ * w₁ ^ 2) +
      (Real.cos θ₁ - Real.cos θ₂) * (Real.sin θ₂ * w₁ ^ 2) +
      (Real.sin θ₂ * Real.cos θ₂) * ((w₁ + w₂) * (w₁ - w₂)) from by ring]
  have hc1 : |Real.cos θ₁ * w₁ ^ 2| ≤ R ^ 2 := by
    rw [abs_mul, abs_sq]; exact (mul_le_mul (Real.abs_cos_le_one θ₁) (sq_le_sq_of_abs_le hw₁)
      (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs2 : |Real.sin θ₂ * w₁ ^ 2| ≤ R ^ 2 := by
    rw [abs_mul, abs_sq]; exact (mul_le_mul (Real.abs_sin_le_one θ₂) (sq_le_sq_of_abs_le hw₁)
      (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsc : |Real.sin θ₂ * Real.cos θ₂| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one θ₂) (Real.abs_cos_le_one θ₂)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht1 : |(Real.sin θ₁ - Real.sin θ₂) * (Real.cos θ₁ * w₁ ^ 2)| ≤ R ^ 2 * |θ₁ - θ₂| := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_sub_sin_le θ₁ θ₂) hc1 (abs_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have ht2 : |(Real.cos θ₁ - Real.cos θ₂) * (Real.sin θ₂ * w₁ ^ 2)| ≤ R ^ 2 * |θ₁ - θ₂| := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_sub_cos_le θ₁ θ₂) hs2 (abs_nonneg _)
      (by positivity)).trans_eq (mul_comm _ _)
  have ht3 : |(Real.sin θ₂ * Real.cos θ₂) * ((w₁ + w₂) * (w₁ - w₂))| ≤ 2 * R * |w₁ - w₂| := by
    have hsum_w : |w₁ + w₂| ≤ 2 * R := (abs_add_le w₁ w₂).trans (by linarith)
    rw [abs_mul, abs_mul (w₁ + w₂)]
    calc |Real.sin θ₂ * Real.cos θ₂| * (|w₁ + w₂| * |w₁ - w₂|)
        ≤ 1 * (2 * R * |w₁ - w₂|) := mul_le_mul hsc
          (mul_le_mul_of_nonneg_right hsum_w (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 2 * R * |w₁ - w₂| := one_mul _
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

private lemma abs_sq_sub_le {R : ℝ} (w₁ w₂ : ℝ) (hw₁ : |w₁| ≤ R) (hw₂ : |w₂| ≤ R) :
    |w₁ ^ 2 - w₂ ^ 2| ≤ 2 * R * |w₁ - w₂| := by
  rw [show w₁ ^ 2 - w₂ ^ 2 = (w₁ + w₂) * (w₁ - w₂) from by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le w₁ w₂).trans (by linarith)) (abs_nonneg _)

private lemma abs_div_sub_div_le (a₁ b₁ a₂ b₂ : ℝ) (hb₁ : 31 / 36 ≤ b₁) (hb₂ : 31 / 36 ≤ b₂) :
    |a₁ / b₁ - a₂ / b₂| ≤ 36 / 31 * |a₁ - a₂| + (36 / 31) ^ 2 * |a₂| * |b₁ - b₂| := by
  have hb₁_pos : 0 < b₁ := (by norm_num : (0 : ℝ) < 31 / 36).trans_le hb₁
  have hb₂_pos : 0 < b₂ := (by norm_num : (0 : ℝ) < 31 / 36).trans_le hb₂
  have hrew : a₁ / b₁ - a₂ / b₂ = (a₁ - a₂) / b₁ + a₂ * (b₂ - b₁) / (b₁ * b₂) := by field_simp; ring
  have inv1 : b₁⁻¹ ≤ 36 / 31 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 31 / 36) hb₁
  have inv2 : b₂⁻¹ ≤ 36 / 31 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 31 / 36) hb₂
  have ht1 : |(a₁ - a₂) / b₁| ≤ 36 / 31 * |a₁ - a₂| := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hb₁_pos)]
    exact (mul_le_mul_of_nonneg_left inv1 (abs_nonneg _)).trans_eq (mul_comm _ _)
  have ht2 : |a₂ * (b₂ - b₁) / (b₁ * b₂)| ≤ (36 / 31) ^ 2 * |a₂| * |b₁ - b₂| := by
    rw [div_eq_mul_inv, mul_inv, abs_mul, abs_mul, abs_sub_comm b₂ b₁, abs_mul,
      abs_of_pos (inv_pos.mpr hb₁_pos), abs_of_pos (inv_pos.mpr hb₂_pos)]
    have hinv_mul : b₁⁻¹ * b₂⁻¹ ≤ (36 / 31) ^ 2 := by
      rw [sq]; exact mul_le_mul inv1 inv2 (inv_nonneg.mpr hb₂_pos.le) (by norm_num)
    calc |a₂| * |b₁ - b₂| * (b₁⁻¹ * b₂⁻¹) ≤ |a₂| * |b₁ - b₂| * (36 / 31) ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (36 / 31) ^ 2 * |a₂| * |b₁ - b₂| := by ring
  exact (hrew ▸ abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- Local $\ell^1$ state Lipschitz continuity of `robotDynamics` on bounded balls
`∀ i, |x i| ≤ R` and `∀ j, |u j| ≤ U` with explicit positive constant `robotLipschitzConst R U`. -/
theorem robotDynamics_local_lipschitz {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) (t : ℝ)
    (x y : Fin 4 → ℝ) (u : Fin 2 → ℝ)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hu : ∀ j, |u j| ≤ U) :
    lpVecNorm 1 (robotDynamics t x u - robotDynamics t y u) ≤
      robotLipschitzConst R U * lpVecNorm 1 (x - y) := by
  let N₀ : (Fin 4 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z v ↦
    9 / 4 * Real.sin (z 2) * Real.cos (z 2) * (z 0) ^ 2 + 2 * (z 1) ^ 2 +
      4 / 3 * v 0 - 4 / 3 * v 1 - 3 / 2 * Real.cos (z 2) * v 1
  let N₁ : (Fin 4 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z v ↦
    9 / 4 * Real.sin (z 2) * Real.cos (z 2) * (z 1) ^ 2 + 7 / 2 * (z 0) ^ 2 -
      7 / 3 * v 1 + 3 / 2 * Real.cos (z 2) * (v 0 - v 1)
  have hN₀_bnd : |N₀ y u| ≤ 17 / 4 * R ^ 2 + 25 / 6 * U := by
    dsimp only [N₀]
    rw [show 9 / 4 * Real.sin (y 2) * Real.cos (y 2) * y 0 ^ 2 + 2 * y 1 ^ 2 +
        4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (y 2) * u 1 =
        (9 / 4 * (Real.sin (y 2) * Real.cos (y 2) * y 0 ^ 2) + 2 * y 1 ^ 2) +
        (4 / 3 * u 0 + (-(4 / 3) * u 1 + -(3 / 2) * (Real.cos (y 2) * u 1))) from by ring]
    have h1 := abs_trig_sq_le (y 2) (y 0) (hy 0)
    have h2 : |y 1 ^ 2| ≤ R ^ 2 := by rw [abs_sq]; exact sq_le_sq_of_abs_le (hy 1)
    have h3 : |Real.cos (y 2) * u 1| ≤ U := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (hu 1) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1 h3 ⊢
    linarith [hu 0, hu 1]
  have hN₁_bnd : |N₁ y u| ≤ 23 / 4 * R ^ 2 + 16 / 3 * U := by
    dsimp only [N₁]
    rw [show 9 / 4 * Real.sin (y 2) * Real.cos (y 2) * y 1 ^ 2 + 7 / 2 * y 0 ^ 2 -
        7 / 3 * u 1 + 3 / 2 * Real.cos (y 2) * (u 0 - u 1) =
        (9 / 4 * (Real.sin (y 2) * Real.cos (y 2) * y 1 ^ 2) + 7 / 2 * y 0 ^ 2) +
        (-(7 / 3) * u 1 + 3 / 2 * (Real.cos (y 2) * (u 0 - u 1))) from by ring]
    have h1 := abs_trig_sq_le (y 2) (y 1) (hy 1)
    have h2 : |y 0 ^ 2| ≤ R ^ 2 := by rw [abs_sq]; exact sq_le_sq_of_abs_le (hy 0)
    have h3 : |Real.cos (y 2) * (u 0 - u 1)| ≤ 2 * U := by
      have hu01 : |u 0 - u 1| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hu 0, hu 1])
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) hu01 (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 7 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1 h3 ⊢
    linarith [hu 1]
  have hdN₀ : |N₀ x u - N₀ y u| ≤
      9 / 2 * R * |x 0 - y 0| + 4 * R * |x 1 - y 1| +
        (9 / 2 * R ^ 2 + 3 / 2 * U) * |x 2 - y 2| := by
    dsimp only [N₀]
    rw [show (9 / 4 * Real.sin (x 2) * Real.cos (x 2) * x 0 ^ 2 + 2 * x 1 ^ 2 +
        4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (x 2) * u 1) -
        (9 / 4 * Real.sin (y 2) * Real.cos (y 2) * y 0 ^ 2 + 2 * y 1 ^ 2 +
        4 / 3 * u 0 - 4 / 3 * u 1 - 3 / 2 * Real.cos (y 2) * u 1) =
        9 / 4 * (Real.sin (x 2) * Real.cos (x 2) * x 0 ^ 2 -
          Real.sin (y 2) * Real.cos (y 2) * y 0 ^ 2) +
        2 * (x 1 ^ 2 - y 1 ^ 2) + -(3 / 2) * ((Real.cos (x 2) - Real.cos (y 2)) * u 1) from by ring]
    have ht1 := abs_trig_sq_sub_le (x 2) (y 2) (x 0) (y 0) (hx 0) (hy 0)
    have ht2 := abs_sq_sub_le (x 1) (y 1) (hx 1) (hy 1)
    have ht3 : |(Real.cos (x 2) - Real.cos (y 2)) * u 1| ≤ U * |x 2 - y 2| := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_sub_cos_le (x 2) (y 2)) (hu 1) (abs_nonneg _)
        (abs_nonneg _)).trans_eq (mul_comm _ _)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ht3 ⊢
    linarith
  have hdN₁ : |N₁ x u - N₁ y u| ≤
      7 * R * |x 0 - y 0| + 9 / 2 * R * |x 1 - y 1| + (9 / 2 * R ^ 2 + 3 * U) * |x 2 - y 2| := by
    dsimp only [N₁]
    rw [show (9 / 4 * Real.sin (x 2) * Real.cos (x 2) * x 1 ^ 2 + 7 / 2 * x 0 ^ 2 -
        7 / 3 * u 1 + 3 / 2 * Real.cos (x 2) * (u 0 - u 1)) -
        (9 / 4 * Real.sin (y 2) * Real.cos (y 2) * y 1 ^ 2 + 7 / 2 * y 0 ^ 2 -
        7 / 3 * u 1 + 3 / 2 * Real.cos (y 2) * (u 0 - u 1)) =
        9 / 4 * (Real.sin (x 2) * Real.cos (x 2) * x 1 ^ 2 -
          Real.sin (y 2) * Real.cos (y 2) * y 1 ^ 2) +
        7 / 2 * (x 0 ^ 2 - y 0 ^ 2) +
        3 / 2 * ((Real.cos (x 2) - Real.cos (y 2)) * (u 0 - u 1)) from by ring]
    have ht1 := abs_trig_sq_sub_le (x 2) (y 2) (x 1) (y 1) (hx 1) (hy 1)
    have ht2 := abs_sq_sub_le (x 0) (y 0) (hx 0) (hy 0)
    have ht3 : |(Real.cos (x 2) - Real.cos (y 2)) * (u 0 - u 1)| ≤ 2 * U * |x 2 - y 2| := by
      have hu01 : |u 0 - u 1| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hu 0, hu 1])
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_sub_cos_le (x 2) (y 2)) hu01 (abs_nonneg _)
        (abs_nonneg _)).trans_eq (mul_comm _ _)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ht3 ⊢
    linarith
  have hq0 := abs_div_sub_div_le (N₀ x u) (robotDenom (x 2)) (N₀ y u) (robotDenom (y 2))
    (robotDenom_ge (x 2)) (robotDenom_ge (y 2))
  have hq1 := abs_div_sub_div_le (N₁ x u) (robotDenom (x 2)) (N₁ y u) (robotDenom (y 2))
    (robotDenom_ge (x 2)) (robotDenom_ge (y 2))
  have hden := abs_robotDenom_sub_le (x 2) (y 2)
  have hsum_num : |N₀ x u - N₀ y u| + |N₁ x u - N₁ y u| ≤
      (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) *
        (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|) := by
    have h0_le : 23 / 2 * R * |x 0 - y 0| ≤ (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) * |x 0 - y 0| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg R]) (abs_nonneg _)
    have h1_le : 17 / 2 * R * |x 1 - y 1| ≤ (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) * |x 1 - y 1| :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg R]) (abs_nonneg _)
    have h2_le : (9 * R ^ 2 + 9 / 2 * U) * |x 2 - y 2| ≤
        (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) * |x 2 - y 2| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3_le : 0 ≤ (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) * |x 3 - y 3| := by positivity
    linarith
  have hsum_den : (36 / 31) ^ 2 * (|N₀ y u| + |N₁ y u|) * |robotDenom (x 2) - robotDenom (y 2)| ≤
      5832 / 961 * (10 * R ^ 2 + 19 / 2 * U) *
        (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|) := by
    have h1 : (36 / 31) ^ 2 * (|N₀ y u| + |N₁ y u|) * |robotDenom (x 2) - robotDenom (y 2)| ≤
        (36 / 31) ^ 2 * (10 * R ^ 2 + 19 / 2 * U) * (9 / 2 * |x 2 - y 2|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hden (abs_nonneg _)
        (by positivity)
    have h2 : |x 2 - y 2| ≤ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3| := by
      linarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), abs_nonneg (x 3 - y 3)]
    calc (36 / 31) ^ 2 * (|N₀ y u| + |N₁ y u|) * |robotDenom (x 2) - robotDenom (y 2)|
        ≤ 5832 / 961 * (10 * R ^ 2 + 19 / 2 * U) * |x 2 - y 2| := by linarith
      _ ≤ 5832 / 961 * (10 * R ^ 2 + 19 / 2 * U) *
            (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hc2 : |x 0 - x 1 - (y 0 - y 1)| ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [show x 0 - x 1 - (y 0 - y 1) = (x 0 - y 0) - (x 1 - y 1) from by ring]; exact abs_sub _ _
  rw [lpVecNorm_one_fin4, lpVecNorm_one_fin4, robotLipschitzConst_apply]
  simp only [Pi.sub_apply, robotDynamics_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  change |(N₀ x u) / robotDenom (x 2) - (N₀ y u) / robotDenom (y 2)| +
      |(N₁ x u) / robotDenom (x 2) - (N₁ y u) / robotDenom (y 2)| +
      |x 0 - x 1 - (y 0 - y 1)| + |x 1 - y 1| ≤
    (2 + 36 / 31 * (23 / 2 * R + 9 * R ^ 2 + 9 / 2 * U) + 5832 / 961 * (10 * R ^ 2 + 19 / 2 * U)) *
      (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|)
  linarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 2 - y 2), abs_nonneg (x 3 - y 3)]

end TwoLinkRobotArmExample

/-! ### 2. Constraint set, signed distance, and joint Section VII witness -/

section RobotArmConstraintAndWitness

/-- Joint-1 angular-velocity constraint set `robotConstraintSet = {x | x 0 ∈ Icc (-3/10) (3/10)}`
(`ω_α ∈ [-0.3, 0.3]`). -/
def robotConstraintSet : Set (Fin 4 → ℝ) := {x | x 0 ∈ Icc (-(3 / 10)) (3 / 10)}

/-- Definitional unfolding of `robotConstraintSet`. -/
lemma robotConstraintSet_def : robotConstraintSet = {x | x 0 ∈ Icc (-(3 / 10)) (3 / 10)} := rfl

/-- Membership characterization for `robotConstraintSet`. -/
@[simp, grind =] lemma mem_robotConstraintSet (x : Fin 4 → ℝ) :
    x ∈ robotConstraintSet ↔ x 0 ∈ Icc (-(3 / 10)) (3 / 10) := Iff.rfl

/-- Closedness of `robotConstraintSet`. -/
theorem isClosed_robotConstraintSet : IsClosed robotConstraintSet :=
  isClosed_Icc.preimage (continuous_apply 0)

/-- Convexity of `robotConstraintSet`. -/
theorem convex_robotConstraintSet : Convex ℝ robotConstraintSet := by
  rw [convex_iff_add_mem]; intro x hx y hy a b ha hb hab
  simp only [mem_robotConstraintSet, mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hlo : a * (-(3 / 10) : ℝ) + b * (-(3 / 10) : ℝ) = -(3 / 10) := by
    linear_combination (-(3 / 10) : ℝ) * hab
  have hhi : a * (3 / 10 : ℝ) + b * (3 / 10 : ℝ) = 3 / 10 := by
    linear_combination (3 / 10 : ℝ) * hab
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]⟩

private lemma weightedInfDist_nonneg_rob {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine le_csInf (hS.image _) ?_; rintro r ⟨y, _, rfl⟩; exact weightedNorm_nonneg p hM _

private lemma weightedInfDist_le_of_mem_rob {n : ℕ} (p : ℝ) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {S : Set (Fin n → ℝ)} {x y : Fin n → ℝ} (hy : y ∈ S) :
    sInf ((fun z ↦ weightedNorm p M (x - z)) '' S) ≤ weightedNorm p M (x - y) :=
  csInf_le ⟨0, by rintro r ⟨z, _, rfl⟩; exact weightedNorm_nonneg p hM _⟩ ⟨y, hy, rfl⟩

private lemma weightedInfDist_zero_of_mem_rob {n : ℕ} {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S) :
    sInf ((fun y ↦ weightedNorm p M (x - y)) '' S) = 0 :=
  le_antisymm ((weightedInfDist_le_of_mem_rob p hM hx).trans_eq (by simp [hp]))
    (weightedInfDist_nonneg_rob p hM S x)

private lemma weightedNorm_one_fin4_ones (x : Fin 4 → ℝ) :
    weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) x = |x 0| + |x 1| + |x 2| + |x 3| := by
  rw [weightedNorm_def, weightedLpNorm_def, Fin.sum_univ_four]; simp

private lemma diagRootInducedNorm_one_fin4_ones :
    diagRootInducedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) = 1 := by
  rw [diagRootInducedNorm_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) (by simp)

/-- Exact characterization of the Pontryagin-tightened set
`tightenedConstraintSet robotConstraintSet 1 (fun _ ↦ 1) r` for `0 ≤ r`. -/
theorem tightenedConstraintSet_robotConstraintSet {r : ℝ} (hr : 0 ≤ r) :
    tightenedConstraintSet robotConstraintSet 1 (fun _ ↦ 1) r =
      {x : Fin 4 → ℝ | x 0 ∈ Icc (-(3 / 10) + r) (3 / 10 - r)} := by
  ext x; simp only [mem_tightenedConstraintSet, mem_weightedZeroBall, weightedNorm_one_fin4_ones,
    mem_robotConstraintSet, mem_ofPred_eq, mem_Icc, Pi.add_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ q hq ↦ ⟨?_, ?_⟩⟩
  · have hneg := h ![-r, 0, 0, 0] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hneg; linarith
  · have hpos := h ![r, 0, 0, 0] (by simp [abs_of_nonneg hr])
    simp only [Matrix.cons_val_zero] at hpos; linarith
  · have hq0 : |q 0| ≤ r := by linarith [abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 3)]
    linarith [(abs_le.mp hq0).1]
  · have hq0 : |q 0| ≤ r := by linarith [abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 3)]
    linarith [(abs_le.mp hq0).2]

private lemma weightedSignedDist_one_symmSlab {c : ℝ} (hc : 0 ≤ c) (x : Fin 4 → ℝ) :
    weightedSignedDist 1 (fun _ ↦ 1) {z : Fin 4 → ℝ | z 0 ∈ Icc (-c) c} x = |x 0| - c := by
  let S : Set (Fin 4 → ℝ) := {z | z 0 ∈ Icc (-c) c}
  by_cases hx : x ∈ S
  · have hinf1 : sInf ((fun y ↦ weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (x - y)) '' S) = 0 :=
      weightedInfDist_zero_of_mem_rob zero_lt_one (fun _ ↦ zero_le_one) hx
    have hcompl : Sᶜ.Nonempty := ⟨![c + 1, 0, 0, 0], by simp [S]⟩
    have hinf2 : sInf ((fun z ↦ weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (x - z)) '' Sᶜ) =
        c - |x 0| := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf (hcompl.image _) ?_)
      · let z₀ : Fin 4 → ℝ := ![if 0 ≤ x 0 then c + ε else -(c + ε), x 1, x 2, x 3]
        have hz₀ : z₀ ∈ Sᶜ := by
          simp only [S, mem_compl_iff, mem_ofPred_eq, mem_Icc, z₀, Matrix.cons_val_zero]
          split_ifs <;> rintro ⟨h1, h2⟩ <;> linarith
        refine (weightedInfDist_le_of_mem_rob 1 (M := fun _ : Fin 4 ↦ (1 : ℝ))
          (fun _ ↦ zero_le_one) hz₀).trans_eq ?_
        rw [weightedNorm_one_fin4_ones]
        simp only [Pi.sub_apply, z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self, abs_zero, add_zero]
        have hx0_abs : |x 0| ≤ c := abs_le.mpr hx
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hx0_abs ⊢
          rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_neg (not_le.mp h0)] at hx0_abs ⊢
          rw [abs_of_pos (by linarith)]; ring
      · rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [weightedNorm_one_fin4_ones]
        simp only [S, mem_compl_iff, mem_ofPred_eq, mem_Icc, not_and, not_le, Pi.sub_apply] at hz ⊢
        have hc_lt : c < |z 0| := by
          rcases lt_or_ge (z 0) (-c) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have hgt := hz hge; rw [abs_of_pos (by linarith)]; linarith
        have htri : |z 0| - |x 0| ≤ |x 0 - z 0| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (z 0) (x 0)
        linarith [abs_nonneg (x 1 - z 1), abs_nonneg (x 2 - z 2), abs_nonneg (x 3 - z 3)]
    rw [weightedSignedDist_def, hinf1, hinf2, zero_sub]; ring
  · have hinf2 : sInf ((fun z ↦ weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (x - z)) '' Sᶜ) = 0 :=
      weightedInfDist_zero_of_mem_rob zero_lt_one (fun _ ↦ zero_le_one) (mem_compl hx)
    have hx_gt : c < |x 0| := by
      simp only [S, mem_ofPred_eq, mem_Icc, not_and, not_le] at hx
      rcases lt_or_ge (x 0) (-c) with hlt | hge
      · rw [abs_of_neg (by linarith)]; linarith
      · have hgt := hx hge; rw [abs_of_pos (by linarith)]; linarith
    have hSne : S.Nonempty := ⟨![0, 0, 0, 0], by simp [S, hc]⟩
    have hinf1 : sInf ((fun y ↦ weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ)) (x - y)) '' S) =
        |x 0| - c := by
      refine le_antisymm ?_ (le_csInf (hSne.image _) ?_)
      · let y₀ : Fin 4 → ℝ := ![if 0 ≤ x 0 then c else -c, x 1, x 2, x 3]
        have hy₀ : y₀ ∈ S := by
          simp only [S, mem_ofPred_eq, mem_Icc, y₀, Matrix.cons_val_zero]
          split_ifs <;> exact ⟨by linarith, by linarith⟩
        refine (weightedInfDist_le_of_mem_rob 1 (M := fun _ : Fin 4 ↦ (1 : ℝ))
          (fun _ ↦ zero_le_one) hy₀).trans_eq ?_
        rw [weightedNorm_one_fin4_ones]
        simp only [Pi.sub_apply, y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self, abs_zero, add_zero]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hx_gt ⊢
          rw [abs_of_pos (by linarith)]
        · rw [abs_of_neg (not_le.mp h0)] at hx_gt ⊢
          rw [abs_of_neg (by linarith)]; ring
      · rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [weightedNorm_one_fin4_ones]
        simp only [S, mem_ofPred_eq, mem_Icc, Pi.sub_apply] at hy ⊢
        have hy_abs : |y 0| ≤ c := abs_le.mpr hy
        have htri : |x 0| - |y 0| ≤ |x 0 - y 0| := abs_sub_abs_le_abs_sub (x 0) (y 0)
        linarith [abs_nonneg (x 1 - y 1), abs_nonneg (x 2 - y 2), abs_nonneg (x 3 - y 3)]
    rw [weightedSignedDist_def, hinf1, hinf2, sub_zero]

/-- Exact weighted $\ell^1$ signed distance
`weightedSignedDist 1 (fun _ ↦ 1) robotConstraintSet x` equals `|x 0| - 3 / 10`. -/
theorem weightedSignedDist_robotConstraintSet (x : Fin 4 → ℝ) :
    weightedSignedDist 1 (fun _ ↦ 1) robotConstraintSet x = |x 0| - 3 / 10 := by
  simpa [robotConstraintSet] using
    weightedSignedDist_one_symmSlab (by norm_num : (0 : ℝ) ≤ 3 / 10) x

/-- Weighted $\ell^1$ closed-ball inclusion in `robotConstraintSet` from
`|x 0| ≤ 3 / 10 - α`. -/
theorem weightedClosedBall_subset_robotConstraintSet {x : Fin 4 → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hx : |x 0| ≤ 3 / 10 - α) :
    weightedClosedBall 1 (fun _ ↦ 1) x α ⊆ robotConstraintSet := by
  refine weightedClosedBall_subset_of_weightedSignedDist_le_neg zero_lt_one
    (fun _ ↦ zero_lt_one) isClosed_robotConstraintSet ⟨![0, 0, 0, 0], by simp; norm_num⟩ hα ?_
  rw [weightedSignedDist_robotConstraintSet]; linarith

private lemma robotDynamics_norm_le_of_box (τ : ℝ) (x_val : Fin 4 → ℝ) (u_val : Fin 2 → ℝ)
    (hx_v : ∀ i, |x_val i| ≤ 1 / 10) (hu_v : ∀ j, |u_val j| ≤ 1 / 50) :
    lpVecNorm 1 (robotDynamics τ x_val u_val) ≤ 1 := by
  have hden_pos : 0 < robotDenom (x_val 2) := robotDenom_pos (x_val 2)
  have hinv_le : (robotDenom (x_val 2))⁻¹ ≤ 36 / 31 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 31 / 36)
      (robotDenom_ge (x_val 2))
  have hs0 : |Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 0 ^ 2| ≤ 1 / 100 :=
    (abs_trig_sq_le (x_val 2) (x_val 0) (hx_v 0)).trans (by norm_num)
  have hs1 : |Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 1 ^ 2| ≤ 1 / 100 :=
    (abs_trig_sq_le (x_val 2) (x_val 1) (hx_v 1)).trans (by norm_num)
  have hsq0 : |x_val 0 ^ 2| ≤ 1 / 100 := by
    rw [abs_sq]; exact (sq_le_sq_of_abs_le (hx_v 0)).trans (by norm_num)
  have hsq1 : |x_val 1 ^ 2| ≤ 1 / 100 := by
    rw [abs_sq]; exact (sq_le_sq_of_abs_le (hx_v 1)).trans (by norm_num)
  have hcu1 : |Real.cos (x_val 2) * u_val 1| ≤ 1 / 50 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (hu_v 1) (abs_nonneg _) zero_le_one).trans
      (by linarith)
  have hcu01 : |Real.cos (x_val 2) * (u_val 0 - u_val 1)| ≤ 1 / 25 := by
    have hu01 : |u_val 0 - u_val 1| ≤ 1 / 25 :=
      (abs_sub _ _).trans (by linarith [hu_v 0, hu_v 1])
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) hu01 (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  have ha0 : |robotDynamics τ x_val u_val 0| ≤ 36 / 31 * (151 / 1200) := by
    simp only [robotDynamics_apply, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos hden_pos, div_eq_inv_mul]
    refine mul_le_mul hinv_le ?_ (abs_nonneg _) (by norm_num)
    rw [show 9 / 4 * Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 0 ^ 2 + 2 * x_val 1 ^ 2 +
        4 / 3 * u_val 0 - 4 / 3 * u_val 1 - 3 / 2 * Real.cos (x_val 2) * u_val 1 =
        (9 / 4 * (Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 0 ^ 2) + 2 * x_val 1 ^ 2) +
        (4 / 3 * u_val 0 + (-(4 / 3) * u_val 1 + -(3 / 2) * (Real.cos (x_val 2) * u_val 1)))
        from by ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hs0 hcu1 ⊢
    linarith [hu_v 0, hu_v 1]
  have ha1 : |robotDynamics τ x_val u_val 1| ≤ 36 / 31 * (197 / 1200) := by
    simp only [robotDynamics_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos hden_pos, div_eq_inv_mul]
    refine mul_le_mul hinv_le ?_ (abs_nonneg _) (by norm_num)
    rw [show 9 / 4 * Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 1 ^ 2 + 7 / 2 * x_val 0 ^ 2 -
        7 / 3 * u_val 1 + 3 / 2 * Real.cos (x_val 2) * (u_val 0 - u_val 1) =
        (9 / 4 * (Real.sin (x_val 2) * Real.cos (x_val 2) * x_val 1 ^ 2) + 7 / 2 * x_val 0 ^ 2) +
        (-(7 / 3) * u_val 1 + 3 / 2 * (Real.cos (x_val 2) * (u_val 0 - u_val 1))) from by ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 7 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hs1 hcu01 ⊢
    linarith [hu_v 1]
  have ha2 : |robotDynamics τ x_val u_val 2| ≤ 1 / 5 := by
    simp only [robotDynamics_apply, Matrix.cons_val_two]
    exact (abs_sub _ _).trans (by linarith [hx_v 0, hx_v 1])
  have ha3 : |robotDynamics τ x_val u_val 3| ≤ 1 / 10 := by
    simp only [robotDynamics_apply, Matrix.cons_val_three]; exact hx_v 1
  rw [lpVecNorm_one_fin4]; linarith

private noncomputable def robotArmMesh : Mesh 40 0 4 :=
  Mesh.uniform 40 (by omega) 0 4 (by norm_num)

private noncomputable def robotArmTraj (t : ℝ) : Fin 4 → ℝ :=
  ![1 / 100 * t, 1 / 100 * t, 0, 1 / 200 * t ^ 2]

private noncomputable def robotArmInput (t : ℝ) : Fin 2 → ℝ :=
  ![1 / 100 + 81 / 310000 * t ^ 2, 1 / 600 + 3 / 15500 * t ^ 2]

private lemma robotArm_hasDerivAt (τ : ℝ) (i : Fin 4) :
    HasDerivAt (fun s ↦ robotArmTraj s i)
      (robotDynamics τ (robotArmTraj τ) (robotArmInput τ) i) τ := by
  fin_cases i
  · refine ((hasDerivAt_id τ).const_mul (1 / 100 : ℝ)).congr_deriv ?_
    simp [robotArmTraj, robotArmInput, robotDynamics, robotDenom]; ring
  · refine ((hasDerivAt_id τ).const_mul (1 / 100 : ℝ)).congr_deriv ?_
    simp [robotArmTraj, robotArmInput, robotDynamics, robotDenom]; ring
  · simpa [robotArmTraj, robotDynamics] using hasDerivAt_const τ (0 : ℝ)
  · refine ((hasDerivAt_pow 2 τ).const_mul (1 / 200 : ℝ)).congr_deriv ?_
    simp [robotArmTraj, robotDynamics]; ring

private lemma robotArm_isPlantTrajectory :
    IsPlantTrajectory robotDynamics robotArmTraj robotArmInput 0 0 4 ∅ := by
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t _ i ↦ by simpa using robotArm_hasDerivAt t i,
    fun i ↦ ?_⟩
  · fin_cases i
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact continuousOn_const
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
  · have hfn : (fun t ↦ deriv (fun s ↦ robotArmTraj s i) t) =
        fun t ↦ robotDynamics t (robotArmTraj t) (robotArmInput t) i :=
      funext fun t ↦ (robotArm_hasDerivAt t i).deriv
    rw [hfn]; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · rw [(funext fun t ↦ by simp [robotArmTraj, robotArmInput, robotDynamics, robotDenom]; ring :
        (fun t ↦ robotDynamics t (robotArmTraj t) (robotArmInput t) ⟨0, hi⟩) = fun _ ↦ 1 / 100)]
      exact intervalIntegrable_const
    · rw [(funext fun t ↦ by simp [robotArmTraj, robotArmInput, robotDynamics, robotDenom]; ring :
        (fun t ↦ robotDynamics t (robotArmTraj t) (robotArmInput t) ⟨1, hi⟩) = fun _ ↦ 1 / 100)]
      exact intervalIntegrable_const
    · rw [(funext fun t ↦ by simp [robotArmTraj, robotDynamics] :
        (fun t ↦ robotDynamics t (robotArmTraj t) (robotArmInput t) ⟨2, hi⟩) = fun _ ↦ 0)]
      exact intervalIntegrable_const
    · rw [(funext fun t ↦ by simp [robotArmTraj, robotDynamics] :
        (fun t ↦ robotDynamics t (robotArmTraj t) (robotArmInput t) ⟨3, hi⟩) =
          fun t ↦ 1 / 100 * t)]
      exact (continuous_const.mul continuous_id).intervalIntegrable 0 4
    · omega

private lemma robotArm_isPiecewisePoly :
    IsPiecewisePolyOnMesh robotArmMesh 2 robotArmTraj := fun _ i ↦ by
  fin_cases i
  · exact ⟨Polynomial.C (1 / 100 : ℝ) * Polynomial.X,
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp), fun t _ ↦ by simp [robotArmTraj]⟩
  · exact ⟨Polynomial.C (1 / 100 : ℝ) * Polynomial.X,
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp), fun t _ ↦ by simp [robotArmTraj]⟩
  · exact ⟨0, by simp, fun t _ ↦ by simp [robotArmTraj]⟩
  · exact ⟨Polynomial.C (1 / 200 : ℝ) * Polynomial.X ^ 2,
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp), fun t _ ↦ by simp [robotArmTraj]⟩

private lemma robotArm_absErrorBounded :
    AbsErrorBounded robotArmMesh robotDynamics robotArmTraj robotArmInput
      ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000] := fun k i ↦ by
  rw [quadratureError_apply]
  have hzero : ∀ τ : ℝ, |absLocalError robotDynamics robotArmTraj robotArmInput τ i| = 0 :=
    fun τ ↦ by rw [absLocalError_apply, (robotArm_hasDerivAt τ i).deriv]; simp
  simp_rw [hzero, intervalIntegral.integral_zero]; fin_cases i <;> norm_num

private lemma robotArm_mem_constraintSet :
    ∀ t ∈ Icc (0 : ℝ) 4, robotArmTraj t ∈ robotConstraintSet := by
  have hM_pos : ∀ i : Fin 4, 0 < (fun _ : Fin 4 ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hM_nonneg : ∀ i : Fin 4, 0 ≤ (fun _ : Fin 4 ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hL_pos :=
    robotLipschitzConst_pos (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 50)
  have hX_ass : ConstraintAssumption robotConstraintSet 1 (fun _ ↦ 1) 0 (7 / 1000) := by
    refine ⟨isClosed_robotConstraintSet, convex_robotConstraintSet, ![0, 0, 0, 0], ?_⟩
    rw [diagRootInducedNorm_one_fin4_ones, mul_zero, add_zero,
      tightenedConstraintSet_robotConstraintSet (by norm_num)]; simp; norm_num
  have hx_box : ∀ t ∈ Icc (0 : ℝ) 4, ∀ i : Fin 4, |robotArmTraj t i| ≤ 1 / 10 := fun t ht i ↦ by
    have hsq : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
    fin_cases i
    · change |1 / 100 * t| ≤ 1 / 10; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · change |1 / 100 * t| ≤ 1 / 10; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp [robotArmTraj]
    · change |1 / 200 * t ^ 2| ≤ 1 / 10; exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
  have hu_box : ∀ t ∈ Icc (0 : ℝ) 4, ∀ j : Fin 2, |robotArmInput t j| ≤ 1 / 50 := fun t ht j ↦ by
    have hsq : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
    fin_cases j
    · change |1 / 100 + 81 / 310000 * t ^ 2| ≤ 1 / 50
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    · change |1 / 600 + 3 / 15500 * t ^ 2| ≤ 1 / 50
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
  refine meshNodes_tightened_implies_actualState_box robotArmMesh (by omega) le_rfl hM_pos
    (deg := 2) (nodes := ∅) (f := robotDynamics) (x := robotArmTraj) (xTilde := robotArmTraj)
    (θ := 0) (u := robotArmInput) (v := 0) (xiHat := ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000])
    (Rx := 1 / 10) (Ru := 1 / 50) (Lx := robotLipschitzConst (1 / 10) (1 / 50)) (Lf := 5 / 4)
    (thetaHat := 0) (vHat := 0) (Δ := 7 / 1000) (α := fun _ ↦ 140 / 1000)
    (by norm_num) (by norm_num) hL_pos.le le_rfl robotArm_isPlantTrajectory
    robotArm_isPiecewisePoly (by ext i; simp [measuredState_apply])
    (fun _ _ ↦ by simp [lpVecNorm_zero zero_lt_one])
    (fun _ _ ↦ by simp [lpVecNorm_zero zero_lt_one]) robotArm_absErrorBounded
    hx_box hx_box hu_box
    (fun τ _ x₁ x₂ u_val hx₁ hx₂ hu_v ↦ by
      rw [weightedNorm_one_fin4_ones, weightedNorm_one_fin4_ones]
      simpa [lpVecNorm_one_fin4] using
        robotDynamics_local_lipschitz (by norm_num) (by norm_num) τ x₁ x₂ u_val hx₁ hx₂ hu_v)
    (fun τ _ x_val u_val hx_v hu_v ↦
      (robotDynamics_norm_le_of_box τ x_val u_val hx_v hu_v).trans (by norm_num))
    (fun i ↦ by
      rw [(funext fun τ ↦ (robotArm_hasDerivAt τ i).deriv.symm :
        (fun τ ↦ robotDynamics τ (robotArmTraj τ) (robotArmInput τ) i) =
          fun τ ↦ deriv (fun s ↦ robotArmTraj s i) τ)]
      exact robotArm_isPlantTrajectory.2.2 i)
    (fun i ↦ by
      rw [(funext fun τ ↦ (robotArm_hasDerivAt τ i).deriv.symm :
        (fun τ ↦ robotDynamics τ (robotArmTraj τ) (robotArmInput τ) i) =
          fun τ ↦ deriv (fun s ↦ robotArmTraj s i) τ)]
      exact robotArm_isPlantTrajectory.2.2 i)
    hX_ass
    (fun k ↦ by
      rw [exactTighteningIncrement_apply]
      have h1 := tighteningRadius_le_cap robotArmMesh 1 (fun _ ↦ 1)
        ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
        (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000) (robotArmMesh.rightNode k - 0)
      have h2 := tighteningRadius_nonneg robotArmMesh 1 hM_nonneg
        ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
        (Lx := robotLipschitzConst (1 / 10) (1 / 50)) (thetaHat := 0) (vHat := 0) (Δ := 7 / 1000)
        le_rfl le_rfl (by norm_num) (sub_nonneg.mpr (robotArmMesh.left_le_leftNode k))
      rw [diagRootInducedNorm_one_fin4_ones, mul_zero, add_zero] at h1
      have hseg : robotArmMesh.segLen k = 1 / 10 :=
        (Mesh.uniform_segLen 40 (by omega) 0 4 (by norm_num) k).trans (by norm_num)
      have hW_eq : weightedNorm 1 (fun _ : Fin 4 ↦ (1 : ℝ))
          ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000] = 4 / 1000 := by
        rw [weightedNorm_one_fin4_ones]; norm_num
      rw [hW_eq, diagRootInducedNorm_one_fin4_ones, hseg]
      generalize tighteningRadius robotArmMesh 1 (fun _ ↦ 1)
        ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
        (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000)
        (robotArmMesh.rightNode k - 0) = rR at h1 ⊢
      generalize tighteningRadius robotArmMesh 1 (fun _ ↦ 1)
        ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
        (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000)
        (robotArmMesh.leftNode k - 0) = rL at h2 ⊢
      linarith)
    (fun k ↦ by
      have hr_nonneg : 0 ≤ tighteningRadius robotArmMesh 1 (fun _ ↦ 1)
          ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
          (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000)
          (robotArmMesh.leftNode k - 0) :=
        tighteningRadius_nonneg robotArmMesh 1 hM_nonneg
          ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
          (Lx := robotLipschitzConst (1 / 10) (1 / 50)) (thetaHat := 0) (vHat := 0) (Δ := 7 / 1000)
          le_rfl le_rfl (by norm_num) (sub_nonneg.mpr (robotArmMesh.left_le_leftNode k))
      have hr_le : tighteningRadius robotArmMesh 1 (fun _ ↦ 1)
          ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
          (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000)
          (robotArmMesh.leftNode k - 0) ≤ 7 / 1000 := by
        have hcap := tighteningRadius_le_cap robotArmMesh 1 (fun _ ↦ 1)
          ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
          (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000) (robotArmMesh.leftNode k - 0)
        rwa [diagRootInducedNorm_one_fin4_ones, mul_zero, add_zero] at hcap
      generalize tighteningRadius robotArmMesh 1 (fun _ ↦ 1)
        ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
        (robotLipschitzConst (1 / 10) (1 / 50)) 0 0 (7 / 1000)
        (robotArmMesh.leftNode k - 0) = r_k at hr_nonneg hr_le ⊢
      rw [tightenedConstraintSet_robotConstraintSet hr_nonneg]
      have hset_eq : {z : Fin 4 → ℝ | z 0 ∈ Icc (-(3 / 10) + r_k) (3 / 10 - r_k)} =
          {z : Fin 4 → ℝ | z 0 ∈ Icc (-(3 / 10 - r_k)) (3 / 10 - r_k)} := by
        ext z; simp only [mem_ofPred_eq, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset_eq, weightedSignedDist_one_symmSlab (by linarith)]
      have hk_mem := robotArmMesh.nodes_mem_Icc k.castSucc
      rw [← Mesh.leftNode_apply] at hk_mem
      have hbox0 : |robotArmTraj (robotArmMesh.leftNode k) 0| ≤ 4 / 100 := by
        change |1 / 100 * robotArmMesh.leftNode k| ≤ 4 / 100
        exact abs_le.mpr ⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩
      linarith)
    (fun t _ ↦ by
      have herr : measuredPredictionError robotArmTraj robotArmTraj 0 t = 0 := by
        ext i; simp [measuredPredictionError_apply, measuredState_apply]
      rw [herr, weightedNorm_zero zero_lt_one]; norm_num)

/-- Joint non-vacuity witness for Section VII (`sec:NonlinearExample`, `eq:floatingeq`), verifying
`ConstraintAssumption`, `minIUTAbs_pos`, and `meshNodes_tightened_implies_actualState` on
`robotConstraintSet` with `Δ = 7 / 1000`, `p = 1`, and `M = fun _ ↦ 1` along an exact quadratic
trajectory of `robotDynamics` over `[0, 4]`. -/
theorem witness_section7_robotArm :
    let M : Fin 4 → ℝ := fun _ ↦ 1
    let Δ : ℝ := 7 / 1000
    let L_rob : ℝ := robotLipschitzConst (1 / 10) (1 / 50)
    let xiHat : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 1000, 1 / 1000]
    let robotMesh : Mesh 40 0 4 := Mesh.uniform 40 (by omega) 0 4 (by norm_num)
    let x : ℝ → Fin 4 → ℝ := fun t ↦ ![1 / 100 * t, 1 / 100 * t, 0, 1 / 200 * t ^ 2]
    let u : ℝ → Fin 2 → ℝ := fun t ↦
      ![1 / 100 + 81 / 310000 * t ^ 2, 1 / 600 + 3 / 15500 * t ^ 2]
    0 < L_rob ∧
    ConstraintAssumption robotConstraintSet 1 M 0 Δ ∧
    IsMeshQuasiUniform robotMesh 1 (1 / 10) ∧
    IsPlantTrajectory robotDynamics x u 0 0 4 ∅ ∧
    IsPiecewisePolyOnMesh robotMesh 2 x ∧
    AbsErrorBounded robotMesh robotDynamics x u xiHat ∧
    0 < minIUTAbs 1 M xiHat 1 (1 / 10) L_rob 0 0 Δ ∧
    (∀ t ∈ Icc (0 : ℝ) 4, x t ∈ robotConstraintSet) := by
  intro M Δ L_rob xiHat robotMesh _ _
  have hM_pos : ∀ i : Fin 4, 0 < M i := fun _ ↦ zero_lt_one
  have hL_pos : 0 < L_rob := robotLipschitzConst_pos (by norm_num) (by norm_num)
  have hX_ass : ConstraintAssumption robotConstraintSet 1 M 0 Δ := by
    refine ⟨isClosed_robotConstraintSet, convex_robotConstraintSet, ![0, 0, 0, 0], ?_⟩
    rw [(by simp [M, diagRootInducedNorm_one_fin4_ones, Δ] :
      Δ + diagRootInducedNorm 1 M * 0 = 7 / 1000),
      tightenedConstraintSet_robotConstraintSet (by norm_num)]
    simp; norm_num
  have hqu : IsMeshQuasiUniform robotMesh 1 (1 / 10) := by
    rw [isMeshQuasiUniform_def]
    have h0 := Mesh.isQuasiUniform_uniform 40 (by omega) 0 4 (by norm_num)
    have hstep : ((4 : ℝ) - 0) / ((40 : ℕ) : ℝ) = 1 / 10 := by norm_num
    rwa [hstep] at h0
  have hminIUT : 0 < minIUTAbs 1 M xiHat 1 (1 / 10) L_rob 0 0 Δ := by
    have hW_lt : weightedNorm 1 M xiHat + 2 * diagRootInducedNorm 1 M * 0 < Δ := by
      rw [weightedNorm_one_fin4_ones, diagRootInducedNorm_one_fin4_ones]; norm_num [xiHat, Δ]
    have hnd : 0 < L_rob * Δ + 0 := by rw [add_zero]; exact mul_pos hL_pos (by norm_num [Δ])
    exact minIUTAbs_pos hM_pos xiHat zero_lt_one (by norm_num) hL_pos.le le_rfl le_rfl hW_lt
      (Or.inr hnd)
  exact ⟨hL_pos, hX_ass, hqu, robotArm_isPlantTrajectory, robotArm_isPiecewisePoly,
    robotArm_absErrorBounded, hminIUT, robotArm_mem_constraintSet⟩

end RobotArmConstraintAndWitness

end Papers.arxiv_2105_13799
