module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Christian Carrizales, Nicholas Hanlon, Zachariah Fuchs, "An Optimal Engagement Zone Avoidance
   Scenario in 2-D", arXiv:2111.05904, https://arxiv.org/abs/2111.05904. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Planar Kinematics, Engagement Zone Geometry, and Optimal Control Problem Formulations

This module formalizes the two-dimensional target kinematics, dynamic cardioid engagement zone (EZ)
geometry, hard path-constraint and soft penalty formulations, piecewise admissible trajectory
predicates, and the four optimal control objective functionals (Scenarios A, B, C, and D) studied
in Weintraub et al., *An Optimal Engagement Zone Avoidance Scenario in 2-D* (`arXiv:2111.05904`),
under standard Lean axioms.

States and costates are represented directly in the canonical two-dimensional real Hilbert space
`EuclideanSpace ℝ (Fin 2)`. We establish a complete coordinate, inner-product, norm, calculus, and
trigonometric API so downstream scenario analyses interact purely through algebraic and analytic
lemmas without unfolding definitions across modules.

## Main declarations

- `Papers.arxiv_2111_05904.vec2`: Cartesian coordinate constructor into
  `EuclideanSpace ℝ (Fin 2)`, with coordinate projections, inner-product (`inner_eq_coord`), norm
  (`norm_sq_eq_coord`, `norm_eq_sqrt_coord`), distance (`dist_eq_sqrt_coord`), non-vanishing
  (`ne_zero_iff_coord`, `coord_sq_pos_iff`), continuity (`continuousOn_euclidean2_iff`), and
  time-derivative (`hasDerivAt_euclidean2_iff`) characterizations.
- `Papers.arxiv_2111_05904.targetVelocity`, `Papers.arxiv_2111_05904.admissibleHeadingSet`,
  `Papers.arxiv_2111_05904.wrapHeading`, `Papers.arxiv_2111_05904.terminalSet`: constant-speed
  planar kinematics, admissible heading interval `(-π, π]`, periodic `2π` heading reduction, and
  the terminal target manifold.
- `Papers.arxiv_2111_05904.targetRange`, `Papers.arxiv_2111_05904.losAngle`,
  `Papers.arxiv_2111_05904.bearingAngle`, `Papers.arxiv_2111_05904.aspectAngle`,
  `Papers.arxiv_2111_05904.generalEzRange`, `Papers.arxiv_2111_05904.ezModelRange`,
  `Papers.arxiv_2111_05904.ezMaxRange`: range from the engagement zone origin, four-quadrant
  line-of-sight angle in `[-π, π)`, relative bearing and aspect angles, cardioid engagement zone
  radius, and worst-case orientation equivalence (`ezMaxRange_le_iff_forall_ezModelRange_le`).
- `Papers.arxiv_2111_05904.ezPathConstraint`, `Papers.arxiv_2111_05904.ezPenalty`,
  `Papers.arxiv_2111_05904.continuousOn_ezPenalty`: hard inequality path constraint and soft
  engagement-zone penalty function, together with global continuity away from the origin.
- `Papers.arxiv_2111_05904.IsAdmissibleTrajectory`,
  `Papers.arxiv_2111_05904.IsEzAvoidingTrajectory`,
  `Papers.arxiv_2111_05904.IsPenaltyAdmissibleTrajectory`,
  `Papers.arxiv_2111_05904.costA`, `Papers.arxiv_2111_05904.costB`,
  `Papers.arxiv_2111_05904.costC`, `Papers.arxiv_2111_05904.costD`: admissible trajectory
  predicates bridged to `Dynamics.IsPiecewiseAdmissibleProcess` and the objective functionals for
  Scenarios A–D bridged to `Dynamics.bolzaCost`.

## Source correspondence

Section III (`sec:optimal-control-problem`) and auxiliary trigonometric identities in
Section IV of `arXiv:2111.05904`:
- State vector and planar equations of motion (`eq:EOM`): `vec2`, `targetVelocity`,
  `admissibleHeadingSet`, `wrapHeading`, `hasDerivAt_targetVelocity_iff`.
- Cardioid engagement zone models and worst-case orientation (`eq:generalEZ`, `eq:EZModel`,
  `eq:EZ`): `generalEzRange`, `ezModelRange`, `ezMaxRange`, `generalEzRange_zero_min`,
  `ezModelRange_self_angle`, `ezModelRange_le_ezMaxRange`,
  `ezMaxRange_le_iff_forall_ezModelRange_le`.
- Bearing angle, aspect angle, line-of-sight angle, trigonometric laws, and Cartesian range
  (`eq:aspectAngle`, `eq:LOS`, `eq:distance`, `eq:atanLaws`, `eq:rhoEqD4`): `bearingAngle`,
  `aspectAngle`, `losAngle`, `losAngle_mem_Ico`, `losAngle_eq_arctan_of_pos`, `cos_losAngle`,
  `sin_losAngle`, `cos_bearingAngle`, `targetRange`, `ezMaxRange_bearingAngle_eq`.
- Terminal manifold (`eq:terminalManifold`): `terminalSet`, `mem_terminalSet_iff`.
- Scenario A & B minimum-time objectives and hard EZ path constraint (`eq:ObjectiveA`,
  `eq:ObjectiveB`, `eq:ineqConstr1`): `costA`, `costB`, `ezPathConstraint`,
  `IsAdmissibleTrajectory`, `IsEzAvoidingTrajectory`.
- Scenario C & D soft EZ penalty and Bolza/Lagrange objectives (`eq:penaltyFunction`,
  `eq:ObjectiveC`, `eq:ObjectiveD`, `eq:HamiltonianC3`, `tab:OCPs`): `ezPenalty`,
  `ezPenalty_eq_zero_of_nonpos`, `ezPenalty_eq_cartesian_of_nonneg`, `continuousOn_ezPenalty`,
  `IsPenaltyAdmissibleTrajectory`, `intervalIntegrable_ezPenalty_of_continuousOn_off_finset`,
  `costC`, `costD`.

## Formalization notes

None in this module; see ScenarioAB and ScenarioCD for Section IV discrepancies.
-/

public section

namespace Papers.arxiv_2111_05904

open MeasureTheory Set

/-! ### Two-dimensional Euclidean state carrier and coordinate calculus -/

/-- Construct a vector `(x, y)ᵀ` in the two-dimensional Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `vec2` in terms of `WithLp.toLp`. -/
lemma vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First Cartesian coordinate (`x`-component) of `vec2 x y`. -/
@[simp, grind =]
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second Cartesian coordinate (`y`-component) of `vec2 x y`. -/
@[simp, grind =]
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Two vectors in `EuclideanSpace ℝ (Fin 2)` are equal when their `0`- and `1`-coordinates
agree. -/
lemma ext_vec2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | n + 2 => omega

/-- Coordinate reconstruction identity for any vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma vec2_eta (v : EuclideanSpace ℝ (Fin 2)) : vec2 (v 0) (v 1) = v :=
  ext_vec2 (by simp) (by simp)

/-- The coordinate pair `(0, 0)` is the zero vector of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma vec2_zero_zero : vec2 0 0 = 0 :=
  ext_vec2 (by simp) (by simp)

/-- Coordinatewise equality characterization for `vec2`. -/
lemma vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- Addition in `EuclideanSpace ℝ (Fin 2)` acts componentwise on `vec2`. -/
lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) :=
  ext_vec2 (by simp) (by simp)

/-- Subtraction in `EuclideanSpace ℝ (Fin 2)` acts componentwise on `vec2`. -/
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) :=
  ext_vec2 (by simp) (by simp)

/-- Negation in `EuclideanSpace ℝ (Fin 2)` acts componentwise on `vec2`. -/
lemma vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) :=
  ext_vec2 (by simp) (by simp)

/-- Real scalar multiplication in `EuclideanSpace ℝ (Fin 2)` acts componentwise on `vec2`. -/
lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) :=
  ext_vec2 (by simp) (by simp)

/-- The Euclidean inner product on `EuclideanSpace ℝ (Fin 2)` equals `u 0 * v 0 + u 1 * v 1`. -/
lemma inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Inner product of two `vec2` vectors in Cartesian coordinates. -/
@[simp]
lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_coord, vec2_zero, vec2_one, vec2_zero, vec2_one]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` as the sum of squared coordinates. -/
lemma norm_sq_eq_coord (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 2)` as `√(v 0 ^ 2 + v 1 ^ 2)`. -/
lemma norm_eq_sqrt_coord (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coord]

/-- Euclidean norm of `vec2 x y` as `√(x ^ 2 + y ^ 2)`. -/
lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [norm_eq_sqrt_coord, vec2_zero, vec2_one]

/-- Euclidean distance on `EuclideanSpace ℝ (Fin 2)` in Cartesian coordinates. -/
lemma dist_eq_sqrt_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt_coord]
  rfl

/-- A vector in `EuclideanSpace ℝ (Fin 2)` is nonzero if and only if at least one coordinate is
nonzero. -/
lemma ne_zero_iff_coord {v : EuclideanSpace ℝ (Fin 2)} : v ≠ 0 ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  rw [← not_and_or, not_iff_not]
  exact ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun ⟨h0, h1⟩ ↦ ext_vec2 h0 h1⟩

/-- The sum of squared coordinates `v 0 ^ 2 + v 1 ^ 2` is strictly positive if and only if `v ≠ 0`.
-/
lemma coord_sq_pos_iff {v : EuclideanSpace ℝ (Fin 2)} : 0 < v 0 ^ 2 + v 1 ^ 2 ↔ v ≠ 0 := by
  rw [← norm_sq_eq_coord, sq_pos_iff, norm_ne_zero_iff]

private lemma basis_decomp_vec2 (u : EuclideanSpace ℝ (Fin 2)) :
    u 0 • vec2 1 0 + u 1 • vec2 0 1 = u :=
  ext_vec2 (by simp [vec2_smul, vec2_add]) (by simp [vec2_smul, vec2_add])

/-- A planar curve `x : ℝ → EuclideanSpace ℝ (Fin 2)` has derivative `v` at time `t` if and only
if its two Cartesian coordinate functions have derivatives `v 0` and `v 1` at `t`. -/
lemma hasDerivAt_euclidean2_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt x v t ↔
      HasDerivAt (fun s ↦ x s 0) (v 0) t ∧ HasDerivAt (fun s ↦ x s 1) (v 1) t := by
  constructor
  · intro h
    exact ⟨(PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t h,
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h0, h1⟩
    have hsum := (h0.smul_const (vec2 1 0)).add (h1.smul_const (vec2 0 1))
    have hfn : ((fun s ↦ x s 0 • vec2 1 0) + fun s ↦ x s 1 • vec2 0 1) = x :=
      funext fun s ↦ basis_decomp_vec2 (x s)
    rwa [hfn, basis_decomp_vec2 v] at hsum

/-- A planar curve `x : ℝ → EuclideanSpace ℝ (Fin 2)` is continuous on a set `s` if and only if
both of its Cartesian coordinate functions are continuous on `s`. -/
lemma continuousOn_euclidean2_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} :
    ContinuousOn x s ↔
      ContinuousOn (fun t ↦ x t 0) s ∧ ContinuousOn (fun t ↦ x t 1) s := by
  constructor
  · intro h
    exact ⟨(PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_continuousOn h,
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_continuousOn h⟩
  · rintro ⟨h0, h1⟩
    have hpi : ContinuousOn (fun t (i : Fin 2) ↦ x t i) s :=
      continuousOn_pi.mpr fun ⟨i, hi⟩ ↦ match i with
        | 0 => h0
        | 1 => h1
        | n + 2 => by omega
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp_continuousOn
      hpi

/-! ### Target kinematics, heading wrapping, and terminal manifold -/

/-- Instantaneous planar velocity vector `(vT cos ψT, vT sin ψT)ᵀ` of a holonomic target vehicle
moving with speed `vT` and heading angle `ψT`. -/
noncomputable def targetVelocity (vT ψT : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (vT * Real.cos ψT) (vT * Real.sin ψT)

/-- Definitional unfolding of `targetVelocity`. -/
lemma targetVelocity_def (vT ψT : ℝ) :
    targetVelocity vT ψT = vec2 (vT * Real.cos ψT) (vT * Real.sin ψT) := by rfl

/-- Horizontal (`x`) component of `targetVelocity vT ψT`. -/
@[simp, grind =]
lemma targetVelocity_zero (vT ψT : ℝ) : targetVelocity vT ψT 0 = vT * Real.cos ψT := by
  rw [targetVelocity_def, vec2_zero]

/-- Vertical (`y`) component of `targetVelocity vT ψT`. -/
@[simp, grind =]
lemma targetVelocity_one (vT ψT : ℝ) : targetVelocity vT ψT 1 = vT * Real.sin ψT := by
  rw [targetVelocity_def, vec2_one]

/-- The Euclidean norm of `targetVelocity vT ψT` equals `|vT|`. -/
@[simp]
lemma norm_targetVelocity (vT ψT : ℝ) : ‖targetVelocity vT ψT‖ = |vT| := by
  rw [targetVelocity_def, norm_vec2]
  have hsq : (vT * Real.cos ψT) ^ 2 + (vT * Real.sin ψT) ^ 2 = vT ^ 2 := by
    calc (vT * Real.cos ψT) ^ 2 + (vT * Real.sin ψT) ^ 2
        = vT ^ 2 * (Real.cos ψT ^ 2 + Real.sin ψT ^ 2) := by ring
      _ = vT ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- For nonnegative speed `0 ≤ vT`, the Euclidean norm of `targetVelocity vT ψT` equals `vT`. -/
lemma norm_targetVelocity_of_nonneg {vT : ℝ} (hv : 0 ≤ vT) (ψT : ℝ) :
    ‖targetVelocity vT ψT‖ = vT := by
  rw [norm_targetVelocity, abs_of_nonneg hv]

/-- Inner product of a costate vector `p` with `targetVelocity vT ψT` in Cartesian coordinates. -/
lemma inner_targetVelocity (p : EuclideanSpace ℝ (Fin 2)) (vT ψT : ℝ) :
    inner ℝ p (targetVelocity vT ψT) = p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT := by
  rw [inner_eq_coord, targetVelocity_zero, targetVelocity_one]
  ring

/-- A planar trajectory `x` has instantaneous velocity `targetVelocity vT ψT` at time `t` if and
only if its coordinates satisfy `ẋ = vT cos ψT` and `ẏ = vT sin ψT` at `t`. -/
lemma hasDerivAt_targetVelocity_iff {x : ℝ → EuclideanSpace ℝ (Fin 2)} {vT ψT t : ℝ} :
    HasDerivAt x (targetVelocity vT ψT) t ↔
      HasDerivAt (fun s ↦ x s 0) (vT * Real.cos ψT) t ∧
        HasDerivAt (fun s ↦ x s 1) (vT * Real.sin ψT) t := by
  rw [hasDerivAt_euclidean2_iff, targetVelocity_zero, targetVelocity_one]

/-- The admissible control set `(-π, π]` of target vehicle heading angles. -/
noncomputable def admissibleHeadingSet : Set ℝ :=
  Set.Ioc (-Real.pi) Real.pi

/-- Definitional unfolding of `admissibleHeadingSet`. -/
lemma admissibleHeadingSet_def : admissibleHeadingSet = Set.Ioc (-Real.pi) Real.pi := by rfl

/-- Membership characterization for `admissibleHeadingSet`. -/
@[simp, grind =]
lemma mem_admissibleHeadingSet_iff {ψT : ℝ} :
    ψT ∈ admissibleHeadingSet ↔ -Real.pi < ψT ∧ ψT ≤ Real.pi := by
  rw [admissibleHeadingSet_def, Set.mem_Ioc]

/-- Periodic reduction wrapping any real angle `θ` to its unique `2π`-congruent representative in
`(-π, π]`. -/
noncomputable def wrapHeading (θ : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos (-Real.pi) θ

/-- Definitional unfolding of `wrapHeading`. -/
lemma wrapHeading_def (θ : ℝ) : wrapHeading θ = toIocMod Real.two_pi_pos (-Real.pi) θ := by rfl

/-- Every wrapped angle `wrapHeading θ` belongs to `admissibleHeadingSet = (-π, π]`. -/
lemma wrapHeading_mem_admissibleHeadingSet (θ : ℝ) : wrapHeading θ ∈ admissibleHeadingSet := by
  rw [admissibleHeadingSet_def, wrapHeading_def]
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) θ
  have heq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [heq] at hmem

/-- `wrapHeading` acts as the identity on angles already in `admissibleHeadingSet`. -/
lemma wrapHeading_eq_self {θ : ℝ} (hθ : θ ∈ admissibleHeadingSet) : wrapHeading θ = θ := by
  rw [admissibleHeadingSet_def] at hθ
  rw [wrapHeading_def, toIocMod_eq_self]
  have heq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [heq]

/-- `wrapHeading` is idempotent. -/
@[simp]
lemma wrapHeading_idem (θ : ℝ) : wrapHeading (wrapHeading θ) = wrapHeading θ :=
  wrapHeading_eq_self (wrapHeading_mem_admissibleHeadingSet θ)

/-- Wrapping an angle into `(-π, π]` preserves its cosine. -/
@[simp]
lemma cos_wrapHeading (θ : ℝ) : Real.cos (wrapHeading θ) = Real.cos θ := by
  rw [wrapHeading_def]
  exact Real.cos_periodic.sub_zsmul_eq (toIocDiv Real.two_pi_pos (-Real.pi) θ)

/-- Wrapping an angle into `(-π, π]` preserves its sine. -/
@[simp]
lemma sin_wrapHeading (θ : ℝ) : Real.sin (wrapHeading θ) = Real.sin θ := by
  rw [wrapHeading_def]
  exact Real.sin_periodic.sub_zsmul_eq (toIocDiv Real.two_pi_pos (-Real.pi) θ)

/-- Wrapping the heading angle into `(-π, π]` leaves `targetVelocity` unchanged. -/
@[simp]
lemma targetVelocity_wrapHeading (vT θ : ℝ) :
    targetVelocity vT (wrapHeading θ) = targetVelocity vT θ := by
  rw [targetVelocity_def, targetVelocity_def, cos_wrapHeading, sin_wrapHeading]

/-- The terminal target set `{x | (x 0 - xf 0) ^ 2 + (x 1 - xf 1) ^ 2 = 0}` collocating the
vehicle with the desired final position `xf`. -/
def terminalSet (xf : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 - xf 0) ^ 2 + (x 1 - xf 1) ^ 2 = 0}

/-- Definitional unfolding of `terminalSet`. -/
lemma terminalSet_def (xf : EuclideanSpace ℝ (Fin 2)) :
    terminalSet xf = {x | (x 0 - xf 0) ^ 2 + (x 1 - xf 1) ^ 2 = 0} := by rfl

/-- A state `x` belongs to `terminalSet xf` if and only if `x = xf`. -/
@[simp, grind =]
lemma mem_terminalSet_iff {x xf : EuclideanSpace ℝ (Fin 2)} : x ∈ terminalSet xf ↔ x = xf := by
  rw [terminalSet_def, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 : x 0 - xf 0 = 0 := by nlinarith [sq_nonneg (x 0 - xf 0), sq_nonneg (x 1 - xf 1)]
    have h1 : x 1 - xf 1 = 0 := by nlinarith [sq_nonneg (x 0 - xf 0), sq_nonneg (x 1 - xf 1)]
    exact ext_vec2 (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)
  · rintro rfl
    ring

/-! ### Engagement zone geometry, line-of-sight angle, and worst-case orientation -/

/-- Instantaneous Euclidean range `√(x 0 ^ 2 + x 1 ^ 2)` of the target vehicle from the engagement
zone origin `(0, 0)`. -/
noncomputable def targetRange (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Definitional unfolding of `targetRange`. -/
lemma targetRange_def (x : EuclideanSpace ℝ (Fin 2)) :
    targetRange x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- `targetRange x` coincides with the Euclidean norm `‖x‖`. -/
@[simp, grind =]
lemma targetRange_eq_norm (x : EuclideanSpace ℝ (Fin 2)) : targetRange x = ‖x‖ := by
  rw [targetRange_def, norm_eq_sqrt_coord]

/-- The target range `targetRange x` is always nonnegative. -/
lemma targetRange_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ targetRange x := by
  rw [targetRange_eq_norm]
  exact norm_nonneg x

/-- At the engagement zone origin `0`, the target range vanishes. -/
lemma targetRange_zero : targetRange 0 = 0 := by simp

/-- The target range is strictly positive if and only if the target is not at the origin. -/
lemma targetRange_pos_iff {x : EuclideanSpace ℝ (Fin 2)} : 0 < targetRange x ↔ x ≠ 0 := by
  rw [targetRange_eq_norm, norm_pos_iff]

/-- Squared target range as the sum of squared Cartesian coordinates. -/
lemma targetRange_sq (x : EuclideanSpace ℝ (Fin 2)) : targetRange x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [targetRange_eq_norm, norm_sq_eq_coord]

private noncomputable def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ↑(x 0) + ↑(x 1) * Complex.I

private lemma norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = targetRange x := by
  rw [toComplex, Complex.norm_def, Complex.normSq_apply, targetRange_def]
  simp [sq]

/-- Four-quadrant line-of-sight angle `λ(x) ∈ [-π, π)` from the engagement zone origin to `x`,
agreeing with `Complex.arg (x 0 + x 1 * I)` outside the negative real ray where `-π` is chosen so
the value lies in `[-π, π)`. -/
noncomputable def losAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 < 0 ∧ x 1 = 0 then -Real.pi else Complex.arg (↑(x 0) + ↑(x 1) * Complex.I)

/-- Definitional unfolding of `losAngle`. -/
lemma losAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    losAngle x =
      if x 0 < 0 ∧ x 1 = 0 then -Real.pi else Complex.arg (↑(x 0) + ↑(x 1) * Complex.I) := by rfl

private lemma cos_losAngle_eq_cos_arg (x : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (losAngle x) = Real.cos (Complex.arg (toComplex x)) := by
  rw [losAngle_def, toComplex]
  split_ifs with h
  · have harg : Complex.arg (↑(x 0) + ↑(x 1) * Complex.I) = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      simpa using h
    rw [harg, Real.cos_neg]
  · rfl

private lemma sin_losAngle_eq_sin_arg (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (losAngle x) = Real.sin (Complex.arg (toComplex x)) := by
  rw [losAngle_def, toComplex]
  split_ifs with h
  · have harg : Complex.arg (↑(x 0) + ↑(x 1) * Complex.I) = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      simpa using h
    rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
  · rfl

/-- The line-of-sight angle `losAngle x` always lies in the half-open interval `[-π, π)`. -/
lemma losAngle_mem_Ico (x : EuclideanSpace ℝ (Fin 2)) :
    losAngle x ∈ Set.Ico (-Real.pi) Real.pi := by
  rw [losAngle_def]
  split_ifs with h
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · set z : ℂ := ↑(x 0) + ↑(x 1) * Complex.I
    have hmem := Complex.arg_mem_Ioc z
    refine ⟨hmem.1.le, hmem.2.lt_of_ne ?_⟩
    rw [Ne, Complex.arg_eq_pi_iff]
    simpa [z] using h

/-- In the open right half-plane `0 < x 0`, `losAngle x` reduces to `arctan (x 1 / x 0)`. -/
lemma losAngle_eq_arctan_of_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    losAngle x = Real.arctan (x 1 / x 0) := by
  rw [losAngle_def]
  split_ifs with h
  · linarith [h.1]
  · set z : ℂ := ↑(x 0) + ↑(x 1) * Complex.I
    have hre : 0 < z.re := by simpa [z] using hx
    have habs : |Complex.arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre)
    have htan : Real.tan (Complex.arg z) = x 1 / x 0 := by simp [z]
    exact (Real.arctan_eq_of_tan_eq htan (abs_lt.mp habs)).symm

/-- Polar-to-Cartesian horizontal recovery `targetRange x * cos (losAngle x) = x 0`, valid for
every `x` (including `x = 0`). -/
lemma targetRange_mul_cos_losAngle (x : EuclideanSpace ℝ (Fin 2)) :
    targetRange x * Real.cos (losAngle x) = x 0 := by
  rw [← norm_toComplex, cos_losAngle_eq_cos_arg, Complex.norm_mul_cos_arg]
  simp [toComplex]

/-- Polar-to-Cartesian vertical recovery `targetRange x * sin (losAngle x) = x 1`, valid for every
`x` (including `x = 0`). -/
lemma targetRange_mul_sin_losAngle (x : EuclideanSpace ℝ (Fin 2)) :
    targetRange x * Real.sin (losAngle x) = x 1 := by
  rw [← norm_toComplex, sin_losAngle_eq_sin_arg, Complex.norm_mul_sin_arg]
  simp [toComplex]

/-- For any nonzero target position `x ≠ 0`, `cos (losAngle x) = x 0 / targetRange x`. -/
lemma cos_losAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Real.cos (losAngle x) = x 0 / targetRange x := by
  rw [eq_div_iff (targetRange_pos_iff.mpr hx).ne', mul_comm, targetRange_mul_cos_losAngle]

/-- For any nonzero target position `x ≠ 0`, `sin (losAngle x) = x 1 / targetRange x`. -/
lemma sin_losAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Real.sin (losAngle x) = x 1 / targetRange x := by
  rw [eq_div_iff (targetRange_pos_iff.mpr hx).ne', mul_comm, targetRange_mul_sin_losAngle]

/-- Relative bearing angle `ξ(x, ψT) = ψT - losAngle x - π` from the target vehicle to the
engagement zone origin. -/
noncomputable def bearingAngle (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  ψT - losAngle x - Real.pi

/-- Definitional unfolding of `bearingAngle`. -/
lemma bearingAngle_def (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    bearingAngle x ψT = ψT - losAngle x - Real.pi := by rfl

/-- Pointwise evaluation of `bearingAngle`. -/
@[grind =]
lemma bearingAngle_apply (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    bearingAngle x ψT = ψT - losAngle x - Real.pi := by rfl

/-- Target aspect angle `|ξ(x, ψT)|`, defined as the absolute value of `bearingAngle x ψT`. -/
noncomputable def aspectAngle (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  |bearingAngle x ψT|

/-- Definitional unfolding of `aspectAngle`. -/
lemma aspectAngle_def (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    aspectAngle x ψT = |bearingAngle x ψT| := by rfl

/-- Simplification of `aspectAngle x ψT` to `|bearingAngle x ψT|`. -/
@[simp, grind =]
lemma aspectAngle_eq_abs (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    aspectAngle x ψT = |bearingAngle x ψT| := by rfl

/-- The aspect angle is always nonnegative. -/
lemma aspectAngle_nonneg (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : 0 ≤ aspectAngle x ψT := by
  rw [aspectAngle_def]
  exact abs_nonneg _

/-- Cosine of `aspectAngle` equals cosine of `bearingAngle`. -/
lemma cos_aspectAngle (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    Real.cos (aspectAngle x ψT) = Real.cos (bearingAngle x ψT) := by
  rw [aspectAngle_def, Real.cos_abs]

/-- For `x ≠ 0`, the cosine of `bearingAngle x ψT` equals
`-(x 0 * cos ψT + x 1 * sin ψT) / targetRange x`. -/
lemma cos_bearingAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (ψT : ℝ) :
    Real.cos (bearingAngle x ψT) = -(x 0 * Real.cos ψT + x 1 * Real.sin ψT) / targetRange x := by
  rw [bearingAngle_def, Real.cos_sub_pi, Real.cos_sub, cos_losAngle hx, sin_losAngle hx]
  ring

/-- Wrapping the heading angle into `(-π, π]` preserves `cos (bearingAngle x ψT)`. -/
@[simp]
lemma cos_bearingAngle_wrapHeading (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    Real.cos (bearingAngle x (wrapHeading ψT)) = Real.cos (bearingAngle x ψT) := by
  rw [bearingAngle_def, bearingAngle_def, Real.cos_sub_pi, Real.cos_sub_pi, Real.cos_sub,
    Real.cos_sub, cos_wrapHeading, sin_wrapHeading]

/-- Polar cardioid engagement zone radius with minimum range `Rmin`, maximum range `Rmax`, polar
angle `θ`, line-of-sight angle `lam`, and relative bearing `ξ`. -/
noncomputable def generalEzRange (Rmin Rmax θ lam ξ : ℝ) : ℝ :=
  (((Real.cos ξ + 1) / 2) * (Rmax - Rmin) + Rmin) * (1 / 2) *
    (1 + Real.sin (Real.pi / 2 - lam + θ))

/-- Definitional unfolding of `generalEzRange`. -/
lemma generalEzRange_def (Rmin Rmax θ lam ξ : ℝ) :
    generalEzRange Rmin Rmax θ lam ξ =
      (((Real.cos ξ + 1) / 2) * (Rmax - Rmin) + Rmin) * (1 / 2) *
        (1 + Real.sin (Real.pi / 2 - lam + θ)) := by rfl

/-- Pointwise evaluation of `generalEzRange`. -/
@[grind =]
lemma generalEzRange_apply (Rmin Rmax θ lam ξ : ℝ) :
    generalEzRange Rmin Rmax θ lam ξ =
      (((Real.cos ξ + 1) / 2) * (Rmax - Rmin) + Rmin) * (1 / 2) *
        (1 + Real.sin (Real.pi / 2 - lam + θ)) := by rfl

/-- Cardioid engagement zone radius specialized to zero minimum range `Rmin = 0`. -/
noncomputable def ezModelRange (Rmax θ lam ξ : ℝ) : ℝ :=
  (Rmax / 2) * ((Real.cos ξ + 1) / 2) * (1 + Real.sin (Real.pi / 2 - lam + θ))

/-- Definitional unfolding of `ezModelRange`. -/
lemma ezModelRange_def (Rmax θ lam ξ : ℝ) :
    ezModelRange Rmax θ lam ξ =
      (Rmax / 2) * ((Real.cos ξ + 1) / 2) * (1 + Real.sin (Real.pi / 2 - lam + θ)) := by rfl

/-- Pointwise evaluation of `ezModelRange`. -/
@[grind =]
lemma ezModelRange_apply (Rmax θ lam ξ : ℝ) :
    ezModelRange Rmax θ lam ξ =
      (Rmax / 2) * ((Real.cos ξ + 1) / 2) * (1 + Real.sin (Real.pi / 2 - lam + θ)) := by rfl

/-- Maximum engagement zone radius `(Rmax / 2) * (cos ξ + 1)` along the worst-case orientation
`θ = lam`. -/
noncomputable def ezMaxRange (Rmax ξ : ℝ) : ℝ :=
  (Rmax / 2) * (Real.cos ξ + 1)

/-- Definitional unfolding of `ezMaxRange`. -/
lemma ezMaxRange_def (Rmax ξ : ℝ) : ezMaxRange Rmax ξ = (Rmax / 2) * (Real.cos ξ + 1) := by rfl

/-- Pointwise evaluation of `ezMaxRange`. -/
@[grind =]
lemma ezMaxRange_apply (Rmax ξ : ℝ) : ezMaxRange Rmax ξ = (Rmax / 2) * (Real.cos ξ + 1) := by rfl

/-- Setting `Rmin = 0` in `generalEzRange` yields `ezModelRange`. -/
@[simp]
lemma generalEzRange_zero_min (Rmax θ lam ξ : ℝ) :
    generalEzRange 0 Rmax θ lam ξ = ezModelRange Rmax θ lam ξ := by
  rw [generalEzRange_def, ezModelRange_def]
  ring

/-- Along the line-of-sight ray `θ = lam`, `ezModelRange Rmax lam lam ξ` attains
`ezMaxRange Rmax ξ`. -/
@[simp]
lemma ezModelRange_self_angle (Rmax lam ξ : ℝ) :
    ezModelRange Rmax lam lam ξ = ezMaxRange Rmax ξ := by
  rw [ezModelRange_def, ezMaxRange_def, sub_add_cancel, Real.sin_pi_div_two]
  ring

/-- For `0 ≤ Rmax`, the cardioid engagement zone radius `ezModelRange Rmax θ lam ξ` is nonnegative.
-/
lemma ezModelRange_nonneg {Rmax : ℝ} (hR : 0 ≤ Rmax) (θ lam ξ : ℝ) :
    0 ≤ ezModelRange Rmax θ lam ξ := by
  rw [ezModelRange_def]
  refine mul_nonneg (mul_nonneg (by linarith) ?_) ?_
  · linarith [Real.neg_one_le_cos ξ]
  · linarith [Real.neg_one_le_sin (Real.pi / 2 - lam + θ)]

/-- For `0 ≤ Rmax`, `ezModelRange Rmax θ lam ξ` is bounded above by `ezMaxRange Rmax ξ` for every
orientation `θ`. -/
lemma ezModelRange_le_ezMaxRange {Rmax : ℝ} (hR : 0 ≤ Rmax) (θ lam ξ : ℝ) :
    ezModelRange Rmax θ lam ξ ≤ ezMaxRange Rmax ξ := by
  rw [ezModelRange_def, ezMaxRange_def]
  have h1 : 0 ≤ (Rmax / 2) * ((Real.cos ξ + 1) / 2) :=
    mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos ξ])
  have h2 : Real.sin (Real.pi / 2 - lam + θ) ≤ 1 := Real.sin_le_one _
  nlinarith

/-- For `0 ≤ Rmax`, a range `d` exceeds the worst-case radius `ezMaxRange Rmax ξ` if and only if
it exceeds `ezModelRange Rmax θ lam ξ` for every orientation `θ`. -/
lemma ezMaxRange_le_iff_forall_ezModelRange_le {Rmax d : ℝ} (hR : 0 ≤ Rmax) (lam ξ : ℝ) :
    ezMaxRange Rmax ξ ≤ d ↔ ∀ θ : ℝ, ezModelRange Rmax θ lam ξ ≤ d :=
  ⟨fun hd θ ↦ (ezModelRange_le_ezMaxRange hR θ lam ξ).trans hd,
    fun h ↦ ezModelRange_self_angle Rmax lam ξ ▸ h lam⟩

/-- For `0 ≤ Rmax`, `ezMaxRange Rmax ξ` is nonnegative. -/
lemma ezMaxRange_nonneg {Rmax : ℝ} (hR : 0 ≤ Rmax) (ξ : ℝ) : 0 ≤ ezMaxRange Rmax ξ := by
  rw [ezMaxRange_def]
  exact mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos ξ])

/-- For `0 ≤ Rmax`, `ezMaxRange Rmax ξ` never exceeds `Rmax`. -/
lemma ezMaxRange_le {Rmax : ℝ} (hR : 0 ≤ Rmax) (ξ : ℝ) : ezMaxRange Rmax ξ ≤ Rmax := by
  rw [ezMaxRange_def]
  nlinarith [Real.cos_le_one ξ]

/-- Explicit Cartesian expression for `ezMaxRange Rmax (bearingAngle x ψT)` at any `x ≠ 0`. -/
lemma ezMaxRange_bearingAngle_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (Rmax ψT : ℝ) :
    ezMaxRange Rmax (bearingAngle x ψT) =
      (Rmax / 2) * (1 - (x 0 * Real.cos ψT + x 1 * Real.sin ψT) / targetRange x) := by
  rw [ezMaxRange_def, cos_bearingAngle hx]
  ring

/-- Wrapping the heading angle into `(-π, π]` leaves `ezMaxRange Rmax (bearingAngle x ψT)`
unchanged. -/
@[simp]
lemma ezMaxRange_bearingAngle_wrapHeading (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezMaxRange Rmax (bearingAngle x (wrapHeading ψT)) = ezMaxRange Rmax (bearingAngle x ψT) := by
  rw [ezMaxRange_def, ezMaxRange_def, cos_bearingAngle_wrapHeading]

/-! ### Path constraint, soft penalty function, admissible trajectories, and cost functionals -/

/-- Engagement zone inequality path constraint `c(x, ψT) = ρ_max(ξ(x, ψT)) - d(x)`; nonpositivity
`ezPathConstraint Rmax x ψT ≤ 0` encodes remaining outside (or on the boundary of) the engagement
zone. -/
noncomputable def ezPathConstraint (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  ezMaxRange Rmax (bearingAngle x ψT) - targetRange x

/-- Definitional unfolding of `ezPathConstraint`. -/
lemma ezPathConstraint_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPathConstraint Rmax x ψT = ezMaxRange Rmax (bearingAngle x ψT) - targetRange x := by rfl

/-- Pointwise evaluation of `ezPathConstraint`. -/
@[grind =]
lemma ezPathConstraint_apply (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPathConstraint Rmax x ψT = ezMaxRange Rmax (bearingAngle x ψT) - targetRange x := by rfl

/-- Wrapping the heading angle into `(-π, π]` preserves `ezPathConstraint`. -/
@[simp]
lemma ezPathConstraint_wrapHeading (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPathConstraint Rmax x (wrapHeading ψT) = ezPathConstraint Rmax x ψT := by
  rw [ezPathConstraint_def, ezPathConstraint_def, ezMaxRange_bearingAngle_wrapHeading]

/-- Cartesian coordinate formula for `ezPathConstraint Rmax x ψT` away from the origin `x ≠ 0`. -/
lemma ezPathConstraint_eq_cartesian {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (Rmax ψT : ℝ) :
    ezPathConstraint Rmax x ψT =
      (Rmax / 2) *
          (1 - (x 0 * Real.cos ψT + x 1 * Real.sin ψT) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) -
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [ezPathConstraint_def, ezMaxRange_bearingAngle_eq hx, targetRange_def]

/-- Whenever `0 ≤ Rmax` and `Rmax < targetRange x`, the path constraint is strictly negative for
every heading `ψT`. -/
lemma ezPathConstraint_neg_of_gt_Rmax {Rmax : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hR : 0 ≤ Rmax)
    (hx : Rmax < targetRange x) (ψT : ℝ) : ezPathConstraint Rmax x ψT < 0 := by
  rw [ezPathConstraint_def]
  linarith [ezMaxRange_le hR (bearingAngle x ψT)]

/-- Soft engagement zone penalty function `g_EZ(x, ψT)`, equal to `ρ_max(ξ) / d - 1` when
`d ≤ ρ_max(ξ)` and `0` outside the engagement zone (`d > ρ_max(ξ)`). -/
noncomputable def ezPenalty (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  if targetRange x ≤ ezMaxRange Rmax (bearingAngle x ψT) then
    ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1
  else
    0

/-- Definitional unfolding of `ezPenalty`. -/
lemma ezPenalty_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPenalty Rmax x ψT =
      if targetRange x ≤ ezMaxRange Rmax (bearingAngle x ψT) then
        ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1
      else
        0 := by rfl

/-- Pointwise evaluation of `ezPenalty`. -/
@[grind =]
lemma ezPenalty_apply (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPenalty Rmax x ψT =
      if targetRange x ≤ ezMaxRange Rmax (bearingAngle x ψT) then
        ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1
      else
        0 := by rfl

/-- Wrapping the heading angle into `(-π, π]` preserves `ezPenalty`. -/
@[simp]
lemma ezPenalty_wrapHeading (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ezPenalty Rmax x (wrapHeading ψT) = ezPenalty Rmax x ψT := by
  rw [ezPenalty_def, ezPenalty_def, ezMaxRange_bearingAngle_wrapHeading]

/-- For `x ≠ 0`, `ezPenalty Rmax x ψT` coincides with `max 0 (ρ_max(ξ) / d - 1)`. -/
lemma ezPenalty_eq_max {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (Rmax ψT : ℝ) :
    ezPenalty Rmax x ψT = max 0 (ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1) := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  rw [ezPenalty_def]
  split_ifs with h
  · exact (max_eq_right (sub_nonneg.mpr ((one_le_div hd).mpr h))).symm
  · exact (max_eq_left (sub_nonpos.mpr ((div_le_one hd).mpr (le_of_not_ge h)))).symm

/-- Away from the origin (`x ≠ 0`), the engagement zone penalty `ezPenalty Rmax x ψT` is
nonnegative. -/
lemma ezPenalty_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (Rmax ψT : ℝ) :
    0 ≤ ezPenalty Rmax x ψT := by
  rw [ezPenalty_eq_max hx]
  exact le_max_left _ _

/-- Outside and on the boundary of the engagement zone (`ezPathConstraint Rmax x ψT ≤ 0`) with
`x ≠ 0`, no penalty is incurred: `ezPenalty Rmax x ψT = 0`. -/
lemma ezPenalty_eq_zero_of_nonpos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {Rmax ψT : ℝ}
    (hc : ezPathConstraint Rmax x ψT ≤ 0) : ezPenalty Rmax x ψT = 0 := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  have hle : ezMaxRange Rmax (bearingAngle x ψT) ≤ targetRange x := by
    rw [ezPathConstraint_def] at hc
    linarith
  rw [ezPenalty_eq_max hx]
  exact max_eq_left (sub_nonpos.mpr ((div_le_one hd).mpr hle))

/-- Inside or on the boundary of the engagement zone (`0 ≤ ezPathConstraint Rmax x ψT`) with
`x ≠ 0`, `ezPenalty` expands to its smooth rational-radical Cartesian formula. -/
lemma ezPenalty_eq_cartesian_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {Rmax ψT : ℝ}
    (hc : 0 ≤ ezPathConstraint Rmax x ψT) :
    ezPenalty Rmax x ψT =
      (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        1 := by
  have hd : targetRange x ≠ 0 := (targetRange_pos_iff.mpr hx).ne'
  have hle : targetRange x ≤ ezMaxRange Rmax (bearingAngle x ψT) := by
    rw [ezPathConstraint_def] at hc
    linarith
  rw [ezPenalty_def, ite_eq_left hle, ezMaxRange_bearingAngle_eq hx]
  have halg :
      (Rmax / 2) * (1 - (x 0 * Real.cos ψT + x 1 * Real.sin ψT) / targetRange x) / targetRange x -
          1 =
        (Rmax / (2 * targetRange x ^ 2)) *
            (targetRange x - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
          1 := by
    field_simp [hd]
    ring
  rw [halg, targetRange_sq, ← targetRange_def]

/-- For `x ≠ 0`, `ezPenalty Rmax x ψT` is strictly positive if and only if the target lies strictly
inside the engagement zone (`0 < ezPathConstraint Rmax x ψT`). -/
lemma ezPenalty_pos_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (Rmax ψT : ℝ) :
    0 < ezPenalty Rmax x ψT ↔ 0 < ezPathConstraint Rmax x ψT := by
  have hd : 0 < targetRange x := targetRange_pos_iff.mpr hx
  rw [ezPenalty_eq_max hx, lt_max_iff, lt_self_iff_false, false_or, sub_pos, lt_div_iff₀ hd,
    one_mul, ezPathConstraint_def, sub_pos]

/-- Global continuity of `(x, ψT) ↦ ezPenalty Rmax x ψT` on the punctured state-control space
`{p | p.1 ≠ 0}`, including across the negative horizontal axis where `losAngle` has a `2π` jump. -/
theorem continuousOn_ezPenalty (Rmax : ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ezPenalty Rmax p.1 p.2)
      {p | p.1 ≠ 0} := by
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦
    max 0 (((Rmax / 2) * (1 - (p.1 0 * Real.cos p.2 + p.1 1 * Real.sin p.2) / ‖p.1‖)) / ‖p.1‖ - 1)
  have hg : ContinuousOn g {p | p.1 ≠ 0} := by
    have hx0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0 :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp continuous_fst
    have hx1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1 :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp continuous_fst
    have hnorm : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖ :=
      continuous_norm.comp continuous_fst
    have hne : ∀ p ∈ ({p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ≠ 0} : Set _), ‖p.1‖ ≠ 0 :=
      fun _ hp ↦ norm_ne_zero_iff.mpr hp
    have hnum : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        p.1 0 * Real.cos p.2 + p.1 1 * Real.sin p.2 :=
      (hx0.mul (Real.continuous_cos.comp continuous_snd)).add
        (hx1.mul (Real.continuous_sin.comp continuous_snd))
    have hinner : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Rmax / 2) * (1 - (p.1 0 * Real.cos p.2 + p.1 1 * Real.sin p.2) / ‖p.1‖))
        {p | p.1 ≠ 0} :=
      continuousOn_const.mul
        (continuousOn_const.sub (hnum.continuousOn.div hnorm.continuousOn hne))
    exact continuous_max.comp_continuousOn
      (continuousOn_const.prodMk ((hinner.div hnorm.continuousOn hne).sub continuousOn_const))
  refine hg.congr fun p hp ↦ ?_
  rw [ezPenalty_eq_max hp, ezMaxRange_bearingAngle_eq hp, targetRange_eq_norm]

/-- A state-control pair `(x, ψT)` on `[0, tf]` is an **admissible target trajectory** from `x₀`
to `xf` at speed `vT` if `0 ≤ tf`, `x 0 = x₀`, `x tf ∈ terminalSet xf`, `x` is continuous on
`[0, tf]`, `ψT t ∈ (-π, π]` on `[0, tf]`, `t ↦ targetVelocity vT (ψT t)` is interval-integrable
on `0..tf`, and `x` satisfies `ẋ(t) = targetVelocity vT (ψT t)` outside a finite breakpoint set
in `(0, tf)`. -/
def IsAdmissibleTrajectory (vT tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ x 0 = x₀ ∧ x tf ∈ terminalSet xf ∧ ContinuousOn x (Set.Icc 0 tf) ∧
    (∀ t ∈ Set.Icc 0 tf, ψT t ∈ admissibleHeadingSet) ∧
    IntervalIntegrable (fun t ↦ targetVelocity vT (ψT t)) volume 0 tf ∧
    ∃ F : Finset ℝ, ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt x (targetVelocity vT (ψT t)) t

/-- Definitional unfolding of `IsAdmissibleTrajectory`. -/
lemma isAdmissibleTrajectory_def (vT tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    IsAdmissibleTrajectory vT tf x₀ xf x ψT =
      (0 ≤ tf ∧ x 0 = x₀ ∧ x tf ∈ terminalSet xf ∧ ContinuousOn x (Set.Icc 0 tf) ∧
        (∀ t ∈ Set.Icc 0 tf, ψT t ∈ admissibleHeadingSet) ∧
        IntervalIntegrable (fun t ↦ targetVelocity vT (ψT t)) volume 0 tf ∧
        ∃ F : Finset ℝ,
          ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
            HasDerivAt x (targetVelocity vT (ψT t)) t) := by rfl

/-- Logical equivalence unfolding `IsAdmissibleTrajectory`. -/
@[simp, grind =]
lemma isAdmissibleTrajectory_iff {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ} :
    IsAdmissibleTrajectory vT tf x₀ xf x ψT ↔
      0 ≤ tf ∧ x 0 = x₀ ∧ x tf ∈ terminalSet xf ∧ ContinuousOn x (Set.Icc 0 tf) ∧
        (∀ t ∈ Set.Icc 0 tf, ψT t ∈ admissibleHeadingSet) ∧
        IntervalIntegrable (fun t ↦ targetVelocity vT (ψT t)) volume 0 tf ∧
        ∃ F : Finset ℝ,
          ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ),
            HasDerivAt x (targetVelocity vT (ψT t)) t := by rfl

/-- Nonnegativity `0 ≤ tf` of the terminal time of an admissible trajectory. -/
lemma IsAdmissibleTrajectory.nonneg_tf {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) : 0 ≤ tf :=
  (isAdmissibleTrajectory_iff.mp h).1

/-- Initial state condition `x 0 = x₀` of an admissible trajectory. -/
lemma IsAdmissibleTrajectory.init_eq {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) : x 0 = x₀ :=
  (isAdmissibleTrajectory_iff.mp h).2.1

/-- Terminal state equality `x tf = xf` of an admissible trajectory. -/
lemma IsAdmissibleTrajectory.term_eq {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) : x tf = xf :=
  mem_terminalSet_iff.mp (isAdmissibleTrajectory_iff.mp h).2.2.1

/-- Continuity of `x` on `[0, tf]` for an admissible trajectory. -/
lemma IsAdmissibleTrajectory.continuousOn {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) : ContinuousOn x (Set.Icc 0 tf) :=
  (isAdmissibleTrajectory_iff.mp h).2.2.2.1

/-- Fundamental theorem of calculus identity `∫ t in 0..tf, targetVelocity vT (ψT t) = xf - x₀`
along any admissible trajectory. -/
lemma IsAdmissibleTrajectory.integral_targetVelocity_eq {vT tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) :
    ∫ t in (0 : ℝ)..tf, targetVelocity vT (ψT t) = xf - x₀ := by
  obtain ⟨htf, hx₀, hxf, hcont, -, hint, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp h
  rw [← hx₀, ← mem_terminalSet_iff.mp hxf]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    ((Set.uIcc_of_le htf).symm ▸ hcont) ?_ hint
  rw [min_eq_left htf, max_eq_right htf]
  exact hderiv

/-- Every `IsAdmissibleTrajectory` induces a `Dynamics.IsPiecewiseAdmissibleProcess` with zero
running Lagrangian cost. -/
lemma IsAdmissibleTrajectory.isPiecewiseAdmissibleProcess_zero {vT tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsAdmissibleTrajectory vT tf x₀ xf x ψT) :
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ _ u ↦ targetVelocity vT u) (fun _ _ _ ↦ 0)
      admissibleHeadingSet 0 tf x₀ x ψT := by
  obtain ⟨-, hx₀, -, hcont, hψ, hint, hderiv⟩ := isAdmissibleTrajectory_iff.mp h
  exact ⟨hx₀, hcont, hψ, hint, intervalIntegrable_const, hderiv⟩

/-- Any trajectory driven by an unrestricted real-valued heading schedule `ψT : ℝ → ℝ` becomes an
`IsAdmissibleTrajectory` upon wrapping `ψT` into `(-π, π]` via `wrapHeading`. -/
lemma isAdmissibleTrajectory_wrapHeading {vT tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (htf : 0 ≤ tf) (hx₀ : x 0 = x₀) (hxf : x tf ∈ terminalSet xf)
    (hx_cont : ContinuousOn x (Set.Icc 0 tf))
    (hv_int : IntervalIntegrable (fun t ↦ targetVelocity vT (ψT t)) volume 0 tf)
    (hderiv : ∃ F : Finset ℝ,
      ∀ t ∈ Set.Ioo 0 tf \ (F : Set ℝ), HasDerivAt x (targetVelocity vT (ψT t)) t) :
    IsAdmissibleTrajectory vT tf x₀ xf x (fun t ↦ wrapHeading (ψT t)) := by
  rw [isAdmissibleTrajectory_iff]
  refine ⟨htf, hx₀, hxf, hx_cont, fun t _ ↦ wrapHeading_mem_admissibleHeadingSet (ψT t), ?_, ?_⟩
  · simpa only [targetVelocity_wrapHeading] using hv_int
  · simpa only [targetVelocity_wrapHeading] using hderiv

/-- A trajectory `(x, ψT)` on `[0, tf]` **avoids the engagement zone** if it never passes through
the engagement zone origin (`x t ≠ 0`) and satisfies the hard inequality constraint
`ezPathConstraint Rmax (x t) (ψT t) ≤ 0` at every `t ∈ [0, tf]`. -/
def IsEzAvoidingTrajectory (Rmax tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧ ∀ t ∈ Set.Icc 0 tf, ezPathConstraint Rmax (x t) (ψT t) ≤ 0

/-- Definitional unfolding of `IsEzAvoidingTrajectory`. -/
lemma isEzAvoidingTrajectory_def (Rmax tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    IsEzAvoidingTrajectory Rmax tf x ψT =
      ((∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧
        ∀ t ∈ Set.Icc 0 tf, ezPathConstraint Rmax (x t) (ψT t) ≤ 0) := by rfl

/-- Logical equivalence unfolding `IsEzAvoidingTrajectory`. -/
@[simp, grind =]
lemma isEzAvoidingTrajectory_iff {Rmax tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ} :
    IsEzAvoidingTrajectory Rmax tf x ψT ↔
      (∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧
        ∀ t ∈ Set.Icc 0 tf, ezPathConstraint Rmax (x t) (ψT t) ≤ 0 := by rfl

/-- A trajectory `(x, ψT)` is **penalty-admissible** for Scenarios C and D if it is an admissible
kinematic trajectory on `[0, tf]`, avoids the engagement zone origin `0` where range division is
singular (`∀ t ∈ [0, tf], x t ≠ 0`), and has an interval-integrable penalty history
`t ↦ ezPenalty Rmax (x t) (ψT t)` on `0..tf`. -/
def IsPenaltyAdmissibleTrajectory (vT Rmax tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : Prop :=
  IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
    (∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧
    IntervalIntegrable (fun t ↦ ezPenalty Rmax (x t) (ψT t)) volume 0 tf

/-- Definitional unfolding of `IsPenaltyAdmissibleTrajectory`. -/
lemma isPenaltyAdmissibleTrajectory_def (vT Rmax tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT =
      (IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
        (∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧
        IntervalIntegrable (fun t ↦ ezPenalty Rmax (x t) (ψT t)) volume 0 tf) := by rfl

/-- Logical equivalence unfolding `IsPenaltyAdmissibleTrajectory`. -/
@[simp, grind =]
lemma isPenaltyAdmissibleTrajectory_iff {vT Rmax tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ} :
    IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT ↔
      IsAdmissibleTrajectory vT tf x₀ xf x ψT ∧
        (∀ t ∈ Set.Icc 0 tf, x t ≠ 0) ∧
        IntervalIntegrable (fun t ↦ ezPenalty Rmax (x t) (ψT t)) volume 0 tf := by rfl

/-- Every `IsPenaltyAdmissibleTrajectory` induces a `Dynamics.IsPiecewiseAdmissibleProcess` with
weighted running penalty `kEZ * ezPenalty Rmax x u`. -/
lemma IsPenaltyAdmissibleTrajectory.isPiecewiseAdmissibleProcess_bolza {vT Rmax tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT) (kEZ : ℝ) :
    Dynamics.IsPiecewiseAdmissibleProcess (fun _ _ u ↦ targetVelocity vT u)
      (fun _ x u ↦ kEZ * ezPenalty Rmax x u) admissibleHeadingSet 0 tf x₀ x ψT := by
  obtain ⟨hadm, -, hpen⟩ := isPenaltyAdmissibleTrajectory_iff.mp h
  obtain ⟨-, hx₀, -, hcont, hψ, hint, hderiv⟩ := isAdmissibleTrajectory_iff.mp hadm
  exact ⟨hx₀, hcont, hψ, hint, hpen.const_mul kEZ, hderiv⟩

/-- Any admissible trajectory that avoids the engagement zone (`IsEzAvoidingTrajectory`) has
identically zero penalty on `[0, tf]` and is therefore automatically penalty-admissible. -/
lemma IsAdmissibleTrajectory.isPenaltyAdmissibleTrajectory_of_ezAvoiding {vT Rmax tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hadm : IsAdmissibleTrajectory vT tf x₀ xf x ψT)
    (hez : IsEzAvoidingTrajectory Rmax tf x ψT) :
    IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT := by
  obtain ⟨hne, hc⟩ := isEzAvoidingTrajectory_iff.mp hez
  rw [isPenaltyAdmissibleTrajectory_iff]
  refine ⟨hadm, hne, ?_⟩
  refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
  rw [Set.uIoc_of_le hadm.nonneg_tf]
  intro t ht
  exact (ezPenalty_eq_zero_of_nonpos (hne t (Set.Ioc_subset_Icc_self ht))
    (hc t (Set.Ioc_subset_Icc_self ht))).symm

/-- If `x` is continuous and nonzero on `[0, tf]` (`0 ≤ tf`) and `ψT` is continuous outside a
finite set of switching times, then `t ↦ ezPenalty Rmax (x t) (ψT t)` is interval-integrable on
`0..tf`. -/
theorem intervalIntegrable_ezPenalty_of_continuousOn_off_finset
    {Rmax tf : ℝ} (htf : 0 ≤ tf) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 tf)) (hx_ne : ∀ t ∈ Set.Icc 0 tf, x t ≠ 0)
    (hψ_cont : ∃ F : Finset ℝ, ContinuousOn ψT (Set.Icc 0 tf \ (F : Set ℝ))) :
    IntervalIntegrable (fun t ↦ ezPenalty Rmax (x t) (ψT t)) volume 0 tf := by
  obtain ⟨F, hψF⟩ := hψ_cont
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr htf⟩ hx_cont.norm
  have hδ : 0 < ‖x t₀‖ := norm_pos_iff.mpr (hx_ne t₀ ht₀)
  let M : ℝ := max 0 (|Rmax| / ‖x t₀‖ - 1)
  refine (intervalIntegrable_const (c := M)).mono_fun' ?_ ?_
  · rw [Set.uIoc_of_le htf]
    have hcont_sub : ContinuousOn (fun t ↦ ezPenalty Rmax (x t) (ψT t))
        (Set.Ioc 0 tf \ (F : Set ℝ)) := by
      have hsub : Set.Ioc 0 tf \ (F : Set ℝ) ⊆ Set.Icc 0 tf \ (F : Set ℝ) :=
        Set.sdiff_subset_sdiff_left Set.Ioc_subset_Icc_self
      exact (continuousOn_ezPenalty Rmax).comp
        ((hx_cont.mono (hsub.trans Set.sdiff_subset)).prodMk (hψF.mono hsub))
        fun t ht ↦ hx_ne t (Set.Ioc_subset_Icc_self ht.1)
    have hae_eq : (Set.Ioc 0 tf \ (F : Set ℝ) : Set ℝ) =ᵐ[volume] Set.Ioc 0 tf := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
      · exact measure_mono_null (fun t ht ↦ by_contra fun hnot ↦ ht.2 ⟨ht.1, hnot⟩)
          (F.finite_toSet.measure_zero volume)
    rw [← Measure.restrict_congr_set hae_eq]
    exact hcont_sub.aestronglyMeasurable (measurableSet_Ioc.diff F.finite_toSet.measurableSet)
  · rw [Set.uIoc_of_le htf]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
    have htIcc : t ∈ Set.Icc 0 tf := Set.Ioc_subset_Icc_self ht
    have hxt : x t ≠ 0 := hx_ne t htIcc
    have hle_norm : ‖x t₀‖ ≤ targetRange (x t) := by
      rw [targetRange_eq_norm]
      exact hmin htIcc
    have hpen_nonneg : 0 ≤ ezPenalty Rmax (x t) (ψT t) := ezPenalty_nonneg hxt Rmax (ψT t)
    dsimp only
    rw [Real.norm_of_nonneg hpen_nonneg, ezPenalty_eq_max hxt]
    refine max_le_max le_rfl (sub_le_sub_right ?_ 1)
    have hmax_le : ezMaxRange Rmax (bearingAngle (x t) (ψT t)) ≤ |Rmax| := by
      calc ezMaxRange Rmax (bearingAngle (x t) (ψT t))
          ≤ ezMaxRange |Rmax| (bearingAngle (x t) (ψT t)) := by
            rw [ezMaxRange_def, ezMaxRange_def]
            exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self Rmax])
              (by linarith [Real.neg_one_le_cos (bearingAngle (x t) (ψT t))])
        _ ≤ |Rmax| := ezMaxRange_le (abs_nonneg Rmax) _
    exact (div_le_div_of_nonneg_left (abs_nonneg Rmax) hδ hle_norm).trans'
      (div_le_div_of_nonneg_right hmax_le (hδ.le.trans hle_norm))

/-- Scenario A objective cost functional `J_A(tf) = ∫ t in 0..tf, 1`. -/
noncomputable def costA (tf : ℝ) : ℝ :=
  ∫ _t in (0 : ℝ)..tf, (1 : ℝ)

/-- Definitional unfolding of `costA`. -/
lemma costA_def (tf : ℝ) : costA tf = ∫ _t in (0 : ℝ)..tf, (1 : ℝ) := by rfl

/-- Evaluation `costA tf = tf` of the Scenario A minimum-time objective. -/
@[simp, grind =]
lemma costA_eq (tf : ℝ) : costA tf = tf := by simp [costA_def]

/-- Scenario B objective cost functional `J_B(tf) = ∫ t in 0..tf, 1`. -/
noncomputable def costB (tf : ℝ) : ℝ :=
  ∫ _t in (0 : ℝ)..tf, (1 : ℝ)

/-- Definitional unfolding of `costB`. -/
lemma costB_def (tf : ℝ) : costB tf = ∫ _t in (0 : ℝ)..tf, (1 : ℝ) := by rfl

/-- Evaluation `costB tf = tf` of the Scenario B minimum-time objective. -/
@[simp, grind =]
lemma costB_eq (tf : ℝ) : costB tf = tf := by simp [costB_def]

/-- Scenario C mixed time-and-penalty objective cost functional
`J_C = tf + kEZ * ∫ t in 0..tf, ezPenalty Rmax (x t) (ψT t)`. -/
noncomputable def costC (Rmax kEZ tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : ℝ :=
  tf + kEZ * ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t)

/-- Definitional unfolding of `costC`. -/
lemma costC_def (Rmax kEZ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costC Rmax kEZ tf x ψT = tf + kEZ * ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t) := by rfl

/-- Pointwise evaluation of `costC`. -/
@[grind =]
lemma costC_apply (Rmax kEZ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costC Rmax kEZ tf x ψT = tf + kEZ * ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t) := by rfl

/-- Representation of `costC` via `Dynamics.bolzaCost` with running cost
`kEZ * ezPenalty Rmax x u` and terminal Mayer cost `tf`. -/
lemma costC_eq_bolzaCost (Rmax kEZ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costC Rmax kEZ tf x ψT =
      Dynamics.bolzaCost (fun _ x u ↦ kEZ * ezPenalty Rmax x u) (fun _ ↦ tf) 0 tf x ψT := by
  rw [costC_def, Dynamics.bolzaCost_apply, intervalIntegral.integral_const_mul, add_comm]

/-- At zero penalty weight `kEZ = 0`, `costC` reduces to `tf` (matching Scenario A). -/
@[simp]
lemma costC_zero_weight (Rmax tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costC Rmax 0 tf x ψT = tf := by simp [costC_def]

/-- Scenario D fixed-arrival-time penalty objective cost functional
`J_D = ∫ t in 0..tf, ezPenalty Rmax (x t) (ψT t)`. -/
noncomputable def costD (Rmax tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t)

/-- Definitional unfolding of `costD`. -/
lemma costD_def (Rmax tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costD Rmax tf x ψT = ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t) := by rfl

/-- Pointwise evaluation of `costD`. -/
@[grind =]
lemma costD_apply (Rmax tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costD Rmax tf x ψT = ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t) := by rfl

/-- Representation of `costD` via `Dynamics.bolzaCost` with running cost `ezPenalty Rmax x u` and
zero terminal cost. -/
lemma costD_eq_bolzaCost (Rmax tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costD Rmax tf x ψT =
      Dynamics.bolzaCost (fun _ x u ↦ ezPenalty Rmax x u) (fun _ ↦ 0) 0 tf x ψT := by
  rw [costD_def, Dynamics.bolzaCost_apply, add_zero]

/-- Decomposition `costC Rmax kEZ tf x ψT = tf + kEZ * costD Rmax tf x ψT`. -/
lemma costC_eq_add_mul_costD (Rmax kEZ tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ) :
    costC Rmax kEZ tf x ψT = tf + kEZ * costD Rmax tf x ψT := by
  rw [costC_def, costD_def]

/-- Along any penalty-admissible trajectory, `costD Rmax tf x ψT` is nonnegative. -/
lemma costD_nonneg_of_penaltyAdmissible {vT Rmax tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (h : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT) :
    0 ≤ costD Rmax tf x ψT := by
  obtain ⟨hadm, hne, -⟩ := isPenaltyAdmissibleTrajectory_iff.mp h
  rw [costD_def]
  exact intervalIntegral.integral_nonneg hadm.nonneg_tf
    fun t ht ↦ ezPenalty_nonneg (hne t ht) Rmax (ψT t)

/-- Along any trajectory on `[0, tf]` (`0 ≤ tf`) that avoids the engagement zone, `costD` vanishes.
-/
lemma costD_eq_zero_of_ezAvoiding {Rmax tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (htf : 0 ≤ tf) (hez : IsEzAvoidingTrajectory Rmax tf x ψT) :
    costD Rmax tf x ψT = 0 := by
  obtain ⟨hne, hc⟩ := isEzAvoidingTrajectory_iff.mp hez
  rw [costD_def]
  have hzero : ∫ t in (0 : ℝ)..tf, ezPenalty Rmax (x t) (ψT t) = ∫ _t in (0 : ℝ)..tf, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le htf] at ht
    exact ezPenalty_eq_zero_of_nonpos (hne t ht) (hc t ht)
  rw [hzero, intervalIntegral.integral_zero]

/-- Along any trajectory on `[0, tf]` (`0 ≤ tf`) that avoids the engagement zone, `costC` agrees
with the Scenario B objective `costB tf`. -/
lemma costC_eq_costB_of_ezAvoiding {Rmax kEZ tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ}
    (htf : 0 ≤ tf) (hez : IsEzAvoidingTrajectory Rmax tf x ψT) :
    costC Rmax kEZ tf x ψT = costB tf := by
  rw [costC_eq_add_mul_costD, costD_eq_zero_of_ezAvoiding htf hez, mul_zero, add_zero, costB_eq]

/-- For nonnegative penalty weight `0 ≤ kEZ`, every penalty-admissible trajectory satisfies
`tf ≤ costC Rmax kEZ tf x ψT`. -/
lemma tf_le_costC_of_penaltyAdmissible {vT Rmax kEZ tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ψT : ℝ → ℝ} (hk : 0 ≤ kEZ)
    (h : IsPenaltyAdmissibleTrajectory vT Rmax tf x₀ xf x ψT) :
    tf ≤ costC Rmax kEZ tf x ψT := by
  rw [costC_eq_add_mul_costD]
  exact le_add_of_nonneg_right (mul_nonneg hk (costD_nonneg_of_penaltyAdmissible h))

end Papers.arxiv_2111_05904
