module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2101_10060.SwarmControl
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
# Distributed Stencil Discretization and Ghost Boundaries for Swarm Control

This module formalizes Sections VI-B, VI-C, and VI-D of Denis Nikitin, Carlos Canudas-de-Wit, and
Paolo Frasca, *"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
Round Trip"* (`arXiv:2101.10060v1`, `ODE_to_PDE_paper.tex`,
lines 1236–1359), under standard Lean axioms.

## Main Definitions and Results

* `discretePosJacobian`, `discreteVelJacobian`, `discretePosMixedDeriv`, `discretePosSecondDeriv`,
  `discreteGradDetPos`, `discreteConvective`, `discreteDivVel`, `discreteDivVel_eq_trace`,
  `discreteDensity`, `discreteGradDensity`, `discreteSwarmControl`,
  `discreteSwarmControl_eq_substituted`, `velNeighborOffsets`, `posSecondDerivOffsets`,
  `velNeighborOffsets_card`, `posSecondDerivOffsets_card`: local neighbor-stencil discretizations,
  exact neighbor-set cardinalities (`2n` velocity neighbors and `2n^2` position neighbors), and
  exact algebraic equivalence between the substituted continuum feedback law and the distributed
  agent controller.
* `ghostAgentVelocity`, `discreteVelJacobian_col_ghost_left`, `boundary_density_linear_interp`,
  `boundary_spacing_eq_two_mul_iff`, `boundary_density_at_two_mul`, `ghost_position_scalar_iff`,
  `ghostAgentPosition`, `discretePosJacobian_col_ghost_left`, `discreteDensity_1d_ghost_left`,
  `windowDesiredVelocity`, `closedLoop_swarm_3d_nonvacuity`: ghost-agent velocity and
  linear-vanishing-density position boundary conditions, the 3D window-maneuver desired velocity
  field, and a genuine 3D closed-loop non-vacuity witness.

## Source Correspondence

* Section VI-B (`ODE_to_PDE_paper.tex`, lines 1236–1277): `\label{Drones_discr_G}`,
  `\label{Drones_discr_W}`, `\label{Drones_discretizations}`, second-order position stencils
  (lines 1264–1268), `2n`/`2n^2` neighbor counts (line 1269), and `\label{Drones_control}`.
* Section VI-C (`ODE_to_PDE_paper.tex`, lines 1279–1330): ghost-agent velocity (line 1283),
  `\label{FIG_boundary_drones}` (lines 1285–1319), linear density interpolation (line 1323),
  spacing equation $s = 2l$ (line 1325), and ghost-agent position formula (line 1327).
* Section VI-D (`ODE_to_PDE_paper.tex`, lines 1331–1359): 3D window-maneuver desired velocity
  field (lines 1336–1340).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix

variable {n : ℕ}

private theorem matVecApply_sub_left (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matVecApply (A - B) v = matVecApply A v - matVecApply B v := by
  ext i; simp [Matrix.sub_apply, Finset.sum_sub_distrib, sub_mul]

/-! ### Section VI-B: Distributed Stencil Discretization of the Control Law -/

/-- Discrete position Jacobian matrix `G_i` whose `j`-th column is `(x_{i+e_j} - x_{i-e_j}) / 2`. -/
noncomputable def discretePosJacobian
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j ↦ ((x (i + Pi.single j 1)).ofLp r - (x (i - Pi.single j 1)).ofLp r) / 2

theorem discretePosJacobian_def
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) :
    discretePosJacobian x i = Matrix.of fun r j ↦
      ((x (i + Pi.single j 1)).ofLp r - (x (i - Pi.single j 1)).ofLp r) / 2 := by rfl

@[simp] theorem discretePosJacobian_apply
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (r j : Fin n) :
    discretePosJacobian x i r j =
      ((x (i + Pi.single j 1)).ofLp r - (x (i - Pi.single j 1)).ofLp r) / 2 := by rfl

theorem discretePosJacobian_col
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j : Fin n) :
    WithLp.toLp 2 (fun r ↦ discretePosJacobian x i r j) =
      (2 : ℝ)⁻¹ • (x (i + Pi.single j 1) - x (i - Pi.single j 1)) := by
  ext r; simp [div_eq_inv_mul]

/-- Discrete velocity Jacobian matrix `W_i` whose `j`-th column is `(v_{i+e_j} - v_{i-e_j}) / 2`. -/
noncomputable def discreteVelJacobian
    (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j ↦ ((v (i + Pi.single j 1)).ofLp r - (v (i - Pi.single j 1)).ofLp r) / 2

theorem discreteVelJacobian_def
    (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) :
    discreteVelJacobian v i = Matrix.of fun r j ↦
      ((v (i + Pi.single j 1)).ofLp r - (v (i - Pi.single j 1)).ofLp r) / 2 := by rfl

@[simp] theorem discreteVelJacobian_apply
    (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (r j : Fin n) :
    discreteVelJacobian v i r j =
      ((v (i + Pi.single j 1)).ofLp r - (v (i - Pi.single j 1)).ofLp r) / 2 := by rfl

theorem discreteVelJacobian_col
    (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j : Fin n) :
    WithLp.toLp 2 (fun r ↦ discreteVelJacobian v i r j) =
      (2 : ℝ)⁻¹ • (v (i + Pi.single j 1) - v (i - Pi.single j 1)) := by
  ext r; simp [div_eq_inv_mul]

/-- Four-point diagonal second-derivative stencil
`(x_{i+e_j+e_k} + x_{i-e_j-e_k} - x_{i+e_j-e_k} - x_{i-e_j+e_k}) / 4`. -/
noncomputable def discretePosMixedDeriv
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (4 : ℝ)⁻¹ • (x (i + Pi.single j 1 + Pi.single k 1) +
    x (i - Pi.single j 1 - Pi.single k 1) -
    x (i + Pi.single j 1 - Pi.single k 1) -
    x (i - Pi.single j 1 + Pi.single k 1))

theorem discretePosMixedDeriv_def
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j k : Fin n) :
    discretePosMixedDeriv x i j k =
      (4 : ℝ)⁻¹ • (x (i + Pi.single j 1 + Pi.single k 1) +
        x (i - Pi.single j 1 - Pi.single k 1) -
        x (i + Pi.single j 1 - Pi.single k 1) -
        x (i - Pi.single j 1 + Pi.single k 1)) := by rfl

@[simp] theorem discretePosMixedDeriv_apply
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j k r : Fin n) :
    (discretePosMixedDeriv x i j k).ofLp r =
      ((x (i + Pi.single j 1 + Pi.single k 1)).ofLp r +
        (x (i - Pi.single j 1 - Pi.single k 1)).ofLp r -
        (x (i + Pi.single j 1 - Pi.single k 1)).ofLp r -
        (x (i - Pi.single j 1 + Pi.single k 1)).ofLp r) / 4 := by
  simp only [discretePosMixedDeriv_def, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
    smul_eq_mul]; ring

theorem discretePosMixedDeriv_comm
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j k : Fin n) :
    discretePosMixedDeriv x i j k = discretePosMixedDeriv x i k j := by
  have h1 : i + Pi.single j 1 + Pi.single k 1 = i + Pi.single k 1 + Pi.single j 1 := by abel
  have h2 : i - Pi.single j 1 - Pi.single k 1 = i - Pi.single k 1 - Pi.single j 1 := by abel
  have h3 : i + Pi.single j 1 - Pi.single k 1 = i - Pi.single k 1 + Pi.single j 1 := by abel
  have h4 : i - Pi.single j 1 + Pi.single k 1 = i + Pi.single k 1 - Pi.single j 1 := by abel
  ext r; simp only [discretePosMixedDeriv_apply, h1, h2, h3, h4]; ring

/-- Central difference of column `j` of `discretePosJacobian` along index direction `k` equals
`discretePosMixedDeriv x i j k`. -/
theorem centralDiff_discretePosJacobian_eq_mixedDeriv
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j k r : Fin n) :
    (discretePosJacobian x (i + Pi.single k 1) r j -
      discretePosJacobian x (i - Pi.single k 1) r j) / 2 =
      (discretePosMixedDeriv x i j k).ofLp r := by
  have h1 : i + Pi.single k 1 + Pi.single j 1 = i + Pi.single j 1 + Pi.single k 1 := by abel
  have h2 : i + Pi.single k 1 - Pi.single j 1 = i - Pi.single j 1 + Pi.single k 1 := by abel
  have h3 : i - Pi.single k 1 + Pi.single j 1 = i + Pi.single j 1 - Pi.single k 1 := by abel
  have h4 : i - Pi.single k 1 - Pi.single j 1 = i - Pi.single j 1 - Pi.single k 1 := by abel
  simp only [discretePosJacobian_apply, discretePosMixedDeriv_apply, h1, h2, h3, h4]; ring

/-- Three-point pure second-derivative stencil `x_{i+e_j} - 2 x_i + x_{i-e_j}`. -/
def discretePosSecondDeriv
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  x (i + Pi.single j 1) - (2 : ℝ) • x i + x (i - Pi.single j 1)

theorem discretePosSecondDeriv_def
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j : Fin n) :
    discretePosSecondDeriv x i j =
      x (i + Pi.single j 1) - (2 : ℝ) • x i + x (i - Pi.single j 1) := by rfl

@[simp] theorem discretePosSecondDeriv_apply
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) (j r : Fin n) :
    (discretePosSecondDeriv x i j).ofLp r =
      (x (i + Pi.single j 1)).ofLp r - 2 * (x i).ofLp r + (x (i - Pi.single j 1)).ofLp r := by
  simp [discretePosSecondDeriv_def]

/-- Discrete index-space gradient of `det G_i` assembled via multilinear column differentiation
from `discretePosSecondDeriv` (`j = k`) and `discretePosMixedDeriv` (`j ≠ k`). -/
noncomputable def discreteGradDetPos [DecidableEq (Fin n)]
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ ∑ j : Fin n,
    ((discretePosJacobian x i).updateCol j (fun r ↦
      (if j = k then discretePosSecondDeriv x i j else discretePosMixedDeriv x i j k).ofLp r)).det

theorem discreteGradDetPos_def [DecidableEq (Fin n)]
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) :
    discreteGradDetPos x i = WithLp.toLp 2 fun k ↦ ∑ j : Fin n,
      ((discretePosJacobian x i).updateCol j (fun r ↦
        (if j = k then discretePosSecondDeriv x i j
          else discretePosMixedDeriv x i j k).ofLp r)).det := by rfl

/-- Discrete convective acceleration `(∂_x u) u ≈ W_i G_i⁻¹ v_i`. -/
noncomputable def discreteConvective (G W : Matrix (Fin n) (Fin n) ℝ)
    (v_i : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := matVecApply (W * G⁻¹) v_i

theorem discreteConvective_def (G W : Matrix (Fin n) (Fin n) ℝ)
    (v_i : EuclideanSpace ℝ (Fin n)) : discreteConvective G W v_i = matVecApply (W * G⁻¹) v_i := by
  rfl

@[simp] theorem discreteConvective_apply (G W : Matrix (Fin n) (Fin n) ℝ)
    (v_i : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (discreteConvective G W v_i).ofLp r = (matVecApply (W * G⁻¹) v_i).ofLp r := by rfl

/-- Discrete velocity divergence `∇ · u ≈ ∑_j [W_iᵀ]_j · [G_i⁻¹]_j`. -/
noncomputable def discreteDivVel (G W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, ∑ r : Fin n, Wᵀ r j * G⁻¹ r j

theorem discreteDivVel_def (G W : Matrix (Fin n) (Fin n) ℝ) :
    discreteDivVel G W = ∑ j : Fin n, ∑ r : Fin n, Wᵀ r j * G⁻¹ r j := by rfl

/-- Column-dot-product velocity divergence `discreteDivVel G W` equals `tr(W G⁻¹)`. -/
theorem discreteDivVel_eq_trace (G W : Matrix (Fin n) (Fin n) ℝ) :
    discreteDivVel G W = (W * G⁻¹).trace := by
  rw [discreteDivVel_def, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]; rfl

/-- Discrete agent density `ρ_i ≈ (det G_i)⁻¹`. -/
noncomputable def discreteDensity (G : Matrix (Fin n) (Fin n) ℝ) : ℝ := (G.det)⁻¹

theorem discreteDensity_def (G : Matrix (Fin n) (Fin n) ℝ) : discreteDensity G = (G.det)⁻¹ := by
  rfl

@[simp] theorem discreteDensity_eq (G : Matrix (Fin n) (Fin n) ℝ) :
    discreteDensity G = (G.det)⁻¹ := by rfl

/-- Discrete spatial density gradient `∇ρ ≈ -ρ^2 G_i⁻ᵀ (∂_M det G_i)ᵀ` in column-vector form. -/
noncomputable def discreteGradDensity (G : Matrix (Fin n) (Fin n) ℝ)
    (gradDetM : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((discreteDensity G) ^ 2) • matVecApply (G⁻¹)ᵀ gradDetM

theorem discreteGradDensity_def (G : Matrix (Fin n) (Fin n) ℝ)
    (gradDetM : EuclideanSpace ℝ (Fin n)) : discreteGradDensity G gradDetM =
      -((discreteDensity G) ^ 2) • matVecApply (G⁻¹)ᵀ gradDetM := by rfl

@[simp] theorem discreteGradDensity_apply (G : Matrix (Fin n) (Fin n) ℝ)
    (gradDetM : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (discreteGradDensity G gradDetM).ofLp r =
      -((discreteDensity G) ^ 2) * (matVecApply (G⁻¹)ᵀ gradDetM).ofLp r := by
  simp [discreteGradDensity_def]

/-- Distributed agent feedback control law obtained by substituting the four stencil approximations
into `continuousSwarmControl`. -/
noncomputable def discreteSwarmControl (α β : ℝ)
    (G W : Matrix (Fin n) (Fin n) ℝ) (v_i gradDetM : EuclideanSpace ℝ (Fin n))
    (ρ_d div_ud : ℝ) (u_d grad_ρd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matVecApply (W * G⁻¹ + (discreteDivVel G W - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) v_i +
    (G.det)⁻¹ • matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd v_i v_i)
      (matVecApply (G⁻¹)ᵀ gradDetM) +
    G.det • (α • (ρ_d • u_d) +
      matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd u_d u_d) grad_ρd -
      (ρ_d * div_ud) • u_d)

theorem discreteSwarmControl_def (α β : ℝ)
    (G W : Matrix (Fin n) (Fin n) ℝ) (v_i gradDetM : EuclideanSpace ℝ (Fin n))
    (ρ_d div_ud : ℝ) (u_d grad_ρd : EuclideanSpace ℝ (Fin n)) :
    discreteSwarmControl α β G W v_i gradDetM ρ_d div_ud u_d grad_ρd =
      matVecApply (W * G⁻¹ + (discreteDivVel G W - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) v_i +
        (G.det)⁻¹ • matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd v_i v_i)
          (matVecApply (G⁻¹)ᵀ gradDetM) +
        G.det • (α • (ρ_d • u_d) +
          matVecApply (β • (1 : Matrix (Fin n) (Fin n) ℝ) - outerProd u_d u_d) grad_ρd -
          (ρ_d * div_ud) • u_d) := by rfl

/-- Exact discretization substitution theorem: when `det G ≠ 0`, substituting `discreteConvective`,
`discreteDivVel`, `discreteDensity`, `discreteGradDensity`, and the flux product rules
`∇ · (ρ u) = ⟨∇ρ, u⟩ + ρ (∇ · u)` and `∇ · (ρ_d u_d) = ⟨∇ρ_d, u_d⟩ + ρ_d (∇ · u_d)` into the
algebraic structure of `continuousSwarmControl` yields `discreteSwarmControl` identically. -/
theorem discreteSwarmControl_eq_substituted (α β : ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.det ≠ 0) (W : Matrix (Fin n) (Fin n) ℝ)
    (v_i gradDetM : EuclideanSpace ℝ (Fin n)) (ρ_d div_ud : ℝ)
    (u_d grad_ρd : EuclideanSpace ℝ (Fin n)) :
    let ρ := discreteDensity G
    let grad_ρ := discreteGradDensity G gradDetM
    let div_ρu := inner ℝ grad_ρ v_i + ρ * discreteDivVel G W
    let div_ρd_ud := inner ℝ grad_ρd u_d + ρ_d * div_ud
    discreteConvective G W v_i +
      ρ⁻¹ • (div_ρu • v_i - div_ρd_ud • u_d +
        α • (ρ_d • u_d - ρ • v_i) + β • (grad_ρd - grad_ρ)) =
      discreteSwarmControl α β G W v_i gradDetM ρ_d div_ud u_d grad_ρd := by
  intro ρ grad_ρ div_ρu div_ρd_ud
  have hinner_v : inner ℝ grad_ρ v_i =
      -((G.det)⁻¹ ^ 2) * ∑ k : Fin n, v_i.ofLp k * (matVecApply (G⁻¹)ᵀ gradDetM).ofLp k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [grad_ρ, discreteGradDensity_def, discreteDensity_def, star_trivial,
      PiLp.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner_ud : inner ℝ grad_ρd u_d = ∑ k : Fin n, u_d.ofLp k * grad_ρd.ofLp k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
  have hdiv_ρu : div_ρu =
      (-((G.det)⁻¹ ^ 2) * ∑ k : Fin n, v_i.ofLp k * (matVecApply (G⁻¹)ᵀ gradDetM).ofLp k) +
        (G.det)⁻¹ * discreteDivVel G W := by
    change inner ℝ grad_ρ v_i + (G.det)⁻¹ * discreteDivVel G W = _; rw [hinner_v]
  have hdiv_ρd : div_ρd_ud =
      (∑ k : Fin n, u_d.ofLp k * grad_ρd.ofLp k) + ρ_d * div_ud := by
    change inner ℝ grad_ρd u_d + ρ_d * div_ud = _; rw [hinner_ud]
  ext r
  rw [hdiv_ρu, hdiv_ρd]
  simp only [discreteSwarmControl_def, discreteConvective_def, grad_ρ, ρ, discreteGradDensity_def,
    discreteDensity_def, inv_inv, matVecApply_add_left, matVecApply_sub_left, matVecApply_smul_left,
    matVecApply_one, matVecApply_outerProd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hG]; ring

/-- Axial nearest-neighbor offsets `±e_j` (`j : Fin n`) in `ℤ^n`. -/
def velNeighborOffsets (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin n × Bool)).image
    fun p ↦ (if p.2 then (1 : ℤ) else -1) • Pi.single p.1 1

/-- Ordered coordinate index pairs `(j, k)` with `j < k`. -/
private def diagIndexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private def diagOffsetMap {n : ℕ} (q : (Fin n × Fin n) × (Bool × Bool)) : Fin n → ℤ :=
  (if q.2.1 then (1 : ℤ) else -1) • Pi.single q.1.1 1 +
    (if q.2.2 then (1 : ℤ) else -1) • Pi.single q.1.2 1

/-- Diagonal second-derivative stencil offsets `±e_j ± e_k` (`j < k`) in `ℤ^n`. -/
def diagNeighborOffsets (n : ℕ) : Finset (Fin n → ℤ) :=
  ((diagIndexPairs n) ×ˢ (Finset.univ : Finset (Bool × Bool))).image diagOffsetMap

/-- Complete set of nonzero neighbor offsets used by the discrete velocity Jacobian (`2n` axial
neighbors) and second-order position stencils (`2n^2` total neighbors, including diagonals). -/
def posSecondDerivOffsets (n : ℕ) : Finset (Fin n → ℤ) :=
  velNeighborOffsets n ∪ diagNeighborOffsets n

theorem zero_notMem_velNeighborOffsets (n : ℕ) : (0 : Fin n → ℤ) ∉ velNeighborOffsets n := by
  simp only [velNeighborOffsets, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro ⟨i, b⟩ h0
  have hp := congrFun h0 i
  simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, smul_eq_mul, mul_one] at hp
  cases b <;> simp at hp

/-- Each agent requires velocity values from exactly `2 n` nearest-neighbor offsets. -/
theorem velNeighborOffsets_card (n : ℕ) : (velNeighborOffsets n).card = 2 * n := by
  let f : Fin n × Bool → Fin n → ℤ := fun p ↦ (if p.2 then (1 : ℤ) else -1) • Pi.single p.1 1
  have hinj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    have h1 : i₁ = i₂ := by
      by_contra hne
      have hp := congrFun h i₁
      simp only [f, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        smul_eq_mul, mul_one] at hp
      cases b₁ <;> cases b₂ <;> simp at hp
    subst h1
    have h2 : b₁ = b₂ := by
      have hp := congrFun h i₁
      simp only [f, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hp
      cases b₁ <;> cases b₂ <;> simp_all
    subst h2; rfl
  rw [velNeighborOffsets, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma diagOffsetMap_ne_zero_iff {n : ℕ} {q : (Fin n × Fin n) × (Bool × Bool)}
    (hq : q.1.1 < q.1.2) (r : Fin n) :
    diagOffsetMap q r ≠ 0 ↔ r = q.1.1 ∨ r = q.1.2 := by
  have hne : q.1.1 ≠ q.1.2 := hq.ne
  by_cases h1 : r = q.1.1
  · subst h1
    simp only [diagOffsetMap, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, smul_eq_mul, mul_one, mul_zero, add_zero, true_or, iff_true]
    cases q.2.1 <;> decide
  · by_cases h2 : r = q.1.2
    · subst h2
      simp only [diagOffsetMap, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one,
        zero_add, or_true, iff_true]
      cases q.2.2 <;> decide
    · simp only [diagOffsetMap, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h1,
        Pi.single_eq_of_ne h2, smul_eq_mul, mul_zero, add_zero, ne_eq, not_true_eq_false, h1, h2,
        or_self]

private lemma diagOffsetMap_injOn (n : ℕ) :
    Set.InjOn (diagOffsetMap (n := n))
      (((diagIndexPairs n) ×ˢ (Finset.univ : Finset (Bool × Bool)) :
        Finset ((Fin n × Fin n) × (Bool × Bool))) :
        Set ((Fin n × Fin n) × (Bool × Bool))) := by
  intro q₁ hq₁ q₂ hq₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true,
    diagIndexPairs, Finset.mem_filter, true_and] at hq₁ hq₂
  have hmem : ∀ r : Fin n, (r = q₁.1.1 ∨ r = q₁.1.2) ↔ (r = q₂.1.1 ∨ r = q₂.1.2) := fun r ↦ by
    rw [← diagOffsetMap_ne_zero_iff hq₁ r, ← diagOffsetMap_ne_zero_iff hq₂ r, heq]
  have hp1 := (hmem q₁.1.1).mp (Or.inl rfl)
  have hp2 := (hmem q₁.1.2).mp (Or.inr rfl)
  have hq1 := (hmem q₂.1.1).mpr (Or.inl rfl)
  have hq2 := (hmem q₂.1.2).mpr (Or.inr rfl)
  have h1 : q₁.1.1 = q₂.1.1 := by
    rcases hp1 with h | h
    · exact h
    · rcases hq1 with h' | h'
      · exact h'.symm
      · exact absurd (by rw [h', ← h] at hq₂; exact hq₂) (lt_asymm hq₁)
  have h2 : q₁.1.2 = q₂.1.2 := by
    rcases hp2 with h | h
    · rcases hq2 with h' | h'
      · exact absurd (by rw [← h', h] at hq₁; exact hq₁) (lt_asymm hq₂)
      · exact h'.symm
    · exact h
  have hpair : q₁.1 = q₂.1 := Prod.ext h1 h2
  have hb1 : q₁.2.1 = q₂.2.1 := by
    have hr := congrFun heq q₁.1.1
    have hne : q₁.1.1 ≠ q₁.1.2 := hq₁.ne
    have hp_val : q₂.1.1 = q₁.1.1 := congrArg Prod.fst hpair.symm
    have hq_val : q₂.1.2 = q₁.1.2 := congrArg Prod.snd hpair.symm
    simp only [diagOffsetMap, Pi.add_apply, Pi.smul_apply, hp_val, hq_val,
      Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul, mul_one, mul_zero, add_zero] at hr
    cases hb1' : q₁.2.1 <;> cases hb2' : q₂.2.1 <;> simp_all
  have hb2 : q₁.2.2 = q₂.2.2 := by
    have hr := congrFun heq q₁.1.2
    have hne : q₁.1.2 ≠ q₁.1.1 := hq₁.ne.symm
    have hp_val : q₂.1.1 = q₁.1.1 := congrArg Prod.fst hpair.symm
    have hq_val : q₂.1.2 = q₁.1.2 := congrArg Prod.snd hpair.symm
    simp only [diagOffsetMap, Pi.add_apply, Pi.smul_apply, hp_val, hq_val,
      Pi.single_eq_of_ne hne, Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one, zero_add] at hr
    cases hb1' : q₁.2.2 <;> cases hb2' : q₂.2.2 <;> simp_all
  exact Prod.ext hpair (Prod.ext hb1 hb2)

theorem diagNeighborOffsets_card (n : ℕ) : (diagNeighborOffsets n).card = 4 * n.choose 2 := by
  have hpairs : (diagIndexPairs n).card = n.choose 2 := by
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
    simpa [diagIndexPairs, Finset.univ_product_univ] using h
  rw [diagNeighborOffsets, Finset.card_image_of_injOn (diagOffsetMap_injOn n),
    Finset.card_product, hpairs, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

private lemma disjoint_velNeighborOffsets_diagNeighborOffsets (n : ℕ) :
    Disjoint (velNeighborOffsets n) (diagNeighborOffsets n) := by
  rw [Finset.disjoint_iff_ne]
  intro v hv w hw heq
  subst heq
  simp only [velNeighborOffsets, Finset.mem_image, Finset.mem_univ, true_and] at hv
  simp only [diagNeighborOffsets, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, diagIndexPairs, Finset.mem_filter, true_and] at hw
  rcases hv with ⟨p, rfl⟩
  rcases hw with ⟨q, hq, hw_eq⟩
  have hnz1 : ((if p.2 then (1 : ℤ) else -1) • (Pi.single p.1 1 : Fin n → ℤ)) q.1.1 ≠ 0 := by
    rw [← hw_eq]; exact (diagOffsetMap_ne_zero_iff hq q.1.1).mpr (Or.inl rfl)
  have hnz2 : ((if p.2 then (1 : ℤ) else -1) • (Pi.single p.1 1 : Fin n → ℤ)) q.1.2 ≠ 0 := by
    rw [← hw_eq]; exact (diagOffsetMap_ne_zero_iff hq q.1.2).mpr (Or.inr rfl)
  have hq1 : q.1.1 = p.1 := by
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at hnz1
  have hq2 : q.1.2 = p.1 := by
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at hnz2
  exact hq.ne (hq1.trans hq2.symm)

theorem zero_notMem_posSecondDerivOffsets (n : ℕ) : (0 : Fin n → ℤ) ∉ posSecondDerivOffsets n := by
  rw [posSecondDerivOffsets, Finset.mem_union, not_or]
  refine ⟨zero_notMem_velNeighborOffsets n, ?_⟩
  simp only [diagNeighborOffsets, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, diagIndexPairs, Finset.mem_filter, true_and, not_exists, not_and]
  intro q hq h0
  exact (diagOffsetMap_ne_zero_iff hq q.1.1).mpr (Or.inl rfl) (congrFun h0 q.1.1)

/-- Each agent requires position values from its own state plus `2 n^2` nonzero neighboring
agents, including diagonal offsets `±e_j ± e_k` (`j < k`). -/
theorem posSecondDerivOffsets_card (n : ℕ) : (posSecondDerivOffsets n).card = 2 * n ^ 2 := by
  rw [posSecondDerivOffsets,
    Finset.card_union_eq_card_add_card.mpr (disjoint_velNeighborOffsets_diagNeighborOffsets n),
    velNeighborOffsets_card, diagNeighborOffsets_card]
  have hdiv : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
  have hmul : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdiv
  cases n with
  | zero => simp
  | succ m =>
    have h4 : 4 * (m + 1).choose 2 = 2 * ((m + 1) * m) := by
      have h := congrArg (2 * ·) hmul
      rw [Nat.succ_sub_one] at h; linarith
    rw [h4]; ring

/-- Every axial velocity/position stencil offset `±e_j` belongs to `velNeighborOffsets n` and
hence to `posSecondDerivOffsets n`. -/
theorem axial_offsets_mem_neighborOffsets {n : ℕ} (j : Fin n) :
    Pi.single j (1 : ℤ) ∈ velNeighborOffsets n ∧
      -Pi.single j (1 : ℤ) ∈ velNeighborOffsets n ∧
      Pi.single j (1 : ℤ) ∈ posSecondDerivOffsets n ∧
      -Pi.single j (1 : ℤ) ∈ posSecondDerivOffsets n := by
  have hpos : Pi.single j (1 : ℤ) ∈ velNeighborOffsets n :=
    Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, by simp⟩
  have hneg : -Pi.single j (1 : ℤ) ∈ velNeighborOffsets n :=
    Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, by simp⟩
  exact ⟨hpos, hneg, Finset.mem_union_left _ hpos, Finset.mem_union_left _ hneg⟩

/-- Every distinct-index diagonal offset occurring in `discretePosMixedDeriv` (used whenever
`j ≠ k` inside `discreteGradDetPos`) belongs to `posSecondDerivOffsets n`. -/
theorem mixed_offsets_mem_posSecondDerivOffsets {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    Pi.single j (1 : ℤ) + Pi.single k 1 ∈ posSecondDerivOffsets n ∧
      -Pi.single j (1 : ℤ) - Pi.single k 1 ∈ posSecondDerivOffsets n ∧
      Pi.single j (1 : ℤ) - Pi.single k 1 ∈ posSecondDerivOffsets n ∧
      -Pi.single j (1 : ℤ) + Pi.single k 1 ∈ posSecondDerivOffsets n := by
  have hmem : ∀ (a b : Fin n) (ha hb : Bool), a < b →
      (if ha then (1 : ℤ) else -1) • Pi.single a 1 +
        (if hb then (1 : ℤ) else -1) • Pi.single b 1 ∈ posSecondDerivOffsets n := by
    intro a b ha hb hab
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((a, b), (ha, hb)), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Finset.mem_univ _⟩, rfl⟩)
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hmem j k true true hlt
    · simpa [sub_eq_add_neg] using hmem j k false false hlt
    · simpa [sub_eq_add_neg] using hmem j k true false hlt
    · simpa using hmem j k false true hlt
  · exact absurd rfl hjk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [add_comm] using hmem k j true true hgt
    · simpa [sub_eq_add_neg, add_comm] using hmem k j false false hgt
    · simpa [sub_eq_add_neg, add_comm] using hmem k j false true hgt
    · simpa [add_comm] using hmem k j true false hgt

/-! ### Section VI-C: Ghost-Agent Boundary Conditions -/

/-- Ghost-agent velocity extrapolation `v_{i-e_j} = 2 v_i - v_{i+e_j}` at a left boundary. -/
def ghostAgentVelocity (v_i v_next : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • v_i - v_next

theorem ghostAgentVelocity_def (v_i v_next : EuclideanSpace ℝ (Fin n)) :
    ghostAgentVelocity v_i v_next = (2 : ℝ) • v_i - v_next := by rfl

@[simp] theorem ghostAgentVelocity_apply (v_i v_next : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (ghostAgentVelocity v_i v_next).ofLp r = 2 * v_i.ofLp r - v_next.ofLp r := by
  simp [ghostAgentVelocity_def]

/-- Substituting `ghostAgentVelocity` for `v_{i-e_j}` reduces column `j` of `discreteVelJacobian`
to the one-sided difference `v_{i+e_j} - v_i`. -/
theorem discreteVelJacobian_ghost_left
    {v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)} {i : Fin n → ℤ} {j : Fin n}
    (hghost : v (i - Pi.single j 1) = ghostAgentVelocity (v i) (v (i + Pi.single j 1)))
    (r : Fin n) : discreteVelJacobian v i r j = (v (i + Pi.single j 1) - v i).ofLp r := by
  rw [discreteVelJacobian_apply, hghost, ghostAgentVelocity_apply, PiLp.sub_apply]; ring

theorem discreteVelJacobian_col_ghost_left
    {v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)} {i : Fin n → ℤ} {j : Fin n}
    (hghost : v (i - Pi.single j 1) = ghostAgentVelocity (v i) (v (i + Pi.single j 1))) :
    WithLp.toLp 2 (fun r ↦ discreteVelJacobian v i r j) = v (i + Pi.single j 1) - v i := by
  ext r; exact discreteVelJacobian_ghost_left hghost r

/-- 1D boundary linear-density interpolation between `ρ_{i-e_j} = 0` at distance `s` and
`ρ_{i+e_j} = l⁻¹` at distance `l`: `(l · 0 + s · l⁻¹) / (l + s) = s / (l (l + s))`. -/
theorem boundary_density_linear_interp (l s : ℝ) :
    (l * (0 : ℝ) + s * l⁻¹) / (l + s) = s / (l * (l + s)) := by
  rw [mul_zero, zero_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-- Unique boundary spacing solution: equating the linear-interpolated density `s / (l (l + s))`
with the discrete compression density `2 / (l + s)` (`0 < l`, `l + s ≠ 0`) holds iff `s = 2 l`. -/
theorem boundary_spacing_eq_two_mul_iff {l s : ℝ} (hl : 0 < l) (hls : l + s ≠ 0) :
    s / (l * (l + s)) = 2 / (l + s) ↔ s = 2 * l := by
  have hl_ne : l ≠ 0 := hl.ne'
  constructor
  · intro h
    have hmul := congrArg (· * (l * (l + s))) h
    rw [div_mul_cancel₀ _ (mul_ne_zero hl_ne hls), div_eq_mul_inv] at hmul
    calc s = 2 * (l + s)⁻¹ * (l * (l + s)) := hmul
      _ = 2 * l * ((l + s)⁻¹ * (l + s)) := by ring
      _ = 2 * l := by rw [inv_mul_cancel₀ hls, mul_one]
  · rintro rfl; field_simp [hl_ne, hls]

/-- Boundary agent density `2 / (l + 2 l) = (2 / 3) l⁻¹` at the ghost spacing `s = 2 l`. -/
theorem boundary_density_at_two_mul {l : ℝ} (hl : l ≠ 0) :
    (2 : ℝ) / (l + 2 * l) = (2 / 3) * l⁻¹ := by field_simp [hl]; ring

/-- Scalar left-boundary ghost-agent position formula: `x_i - x_ghost = 2 (x_next - x_i)` iff
`x_ghost = 3 x_i - 2 x_next`. -/
theorem ghost_position_scalar_iff (x_ghost x_i x_next : ℝ) :
    x_i - x_ghost = 2 * (x_next - x_i) ↔ x_ghost = 3 * x_i - 2 * x_next := by
  constructor <;> intro h <;> linarith

/-- Ghost-agent position `x_{i-e_j} = 3 x_i - 2 x_{i+e_j}` enforcing linear density decay to zero
at the left boundary. -/
def ghostAgentPosition (x_i x_next : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (3 : ℝ) • x_i - (2 : ℝ) • x_next

theorem ghostAgentPosition_def (x_i x_next : EuclideanSpace ℝ (Fin n)) :
    ghostAgentPosition x_i x_next = (3 : ℝ) • x_i - (2 : ℝ) • x_next := by rfl

@[simp] theorem ghostAgentPosition_apply (x_i x_next : EuclideanSpace ℝ (Fin n)) (r : Fin n) :
    (ghostAgentPosition x_i x_next).ofLp r = 3 * x_i.ofLp r - 2 * x_next.ofLp r := by
  simp [ghostAgentPosition_def]

theorem ghost_position_euclid_iff (x_ghost x_i x_next : EuclideanSpace ℝ (Fin n)) :
    x_i - x_ghost = (2 : ℝ) • (x_next - x_i) ↔ x_ghost = ghostAgentPosition x_i x_next := by
  constructor
  · intro h; ext r
    have hr := congrArg (fun w ↦ w.ofLp r) h
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ghostAgentPosition_apply] at hr ⊢
    linarith
  · rintro rfl; ext r
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ghostAgentPosition_apply]; ring

/-- Substituting `ghostAgentPosition` for `x_{i-e_j}` yields `(3 / 2) (x_{i+e_j} - x_i)` in
column `j` of `discretePosJacobian`. -/
theorem discretePosJacobian_ghost_left
    {x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)} {i : Fin n → ℤ} {j : Fin n}
    (hghost : x (i - Pi.single j 1) = ghostAgentPosition (x i) (x (i + Pi.single j 1)))
    (r : Fin n) :
    discretePosJacobian x i r j = ((3 / 2 : ℝ) • (x (i + Pi.single j 1) - x i)).ofLp r := by
  rw [discretePosJacobian_apply, hghost, ghostAgentPosition_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]; ring

theorem discretePosJacobian_col_ghost_left
    {x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)} {i : Fin n → ℤ} {j : Fin n}
    (hghost : x (i - Pi.single j 1) = ghostAgentPosition (x i) (x (i + Pi.single j 1))) :
    WithLp.toLp 2 (fun r ↦ discretePosJacobian x i r j) =
      (3 / 2 : ℝ) • (x (i + Pi.single j 1) - x i) := by
  ext r; exact discretePosJacobian_ghost_left hghost r

/-- In 1D (`n = 1`), `ghostAgentPosition` at uniform interior spacing `l ≠ 0` produces discrete
boundary density `discreteDensity (discretePosJacobian x i) = (2 / 3) l⁻¹`. -/
theorem discreteDensity_1d_ghost_left
    {x : (Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1)} {i : Fin 1 → ℤ} {l : ℝ} (hl : l ≠ 0)
    (hstep : x (i + Pi.single 0 1) - x i = l • euclidBasis 0)
    (hghost : x (i - Pi.single 0 1) = ghostAgentPosition (x i) (x (i + Pi.single 0 1))) :
    discreteDensity (discretePosJacobian x i) = (2 / 3) * l⁻¹ := by
  rw [discreteDensity_def, Matrix.det_fin_one, discretePosJacobian_ghost_left hghost 0, hstep]
  simp only [PiLp.smul_apply, euclidBasis_apply, ↓reduceIte, smul_eq_mul, mul_one]
  field_simp [hl]

/-! ### Section VI-D: Window-Maneuver Desired Velocity Field and Non-Vacuity Witness -/

/-- Smooth 3D desired velocity field steering a cubic drone formation through a window centered at
`(x₀, 0, 0)`. -/
noncomputable def windowDesiredVelocity (x₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := (1 / 20 : ℝ) * Real.arctan (p.ofLp 0 - x₀) *
    Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100)
  WithLp.toLp 2 ![1, s * p.ofLp 1, s * p.ofLp 2]

theorem windowDesiredVelocity_def (x₀ : ℝ) :
    windowDesiredVelocity x₀ = fun p ↦
      let s := (1 / 20 : ℝ) * Real.arctan (p.ofLp 0 - x₀) *
        Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100)
      WithLp.toLp 2 ![1, s * p.ofLp 1, s * p.ofLp 2] := by rfl

@[simp] theorem windowDesiredVelocity_ofLp_zero (x₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (windowDesiredVelocity x₀ p).ofLp 0 = 1 := by rfl

@[simp] theorem windowDesiredVelocity_ofLp_one (x₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (windowDesiredVelocity x₀ p).ofLp 1 =
      (1 / 20 : ℝ) * Real.arctan (p.ofLp 0 - x₀) *
        Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100) * p.ofLp 1 := by rfl

@[simp] theorem windowDesiredVelocity_ofLp_two (x₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (windowDesiredVelocity x₀ p).ofLp 2 =
      (1 / 20 : ℝ) * Real.arctan (p.ofLp 0 - x₀) *
        Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100) * p.ofLp 2 := by rfl

/-- Smoothness (`C^m` for all `m`) of `windowDesiredVelocity`. -/
theorem contDiff_windowDesiredVelocity (x₀ : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (windowDesiredVelocity x₀) := by
  have hsub : ContDiff ℝ m (fun z : ℝ ↦ z - x₀) := contDiff_id.sub contDiff_const
  have harg : ContDiff ℝ m (fun z : ℝ ↦ -(z - x₀) ^ 2 / 100) := by
    rw [show (fun z : ℝ ↦ -(z - x₀) ^ 2 / 100) =
      fun z : ℝ ↦ (-((1 / 100 : ℝ))) * ((z - x₀) * (z - x₀)) from funext fun z ↦ by ring]
    exact contDiff_const.mul (hsub.mul hsub)
  have hg : ContDiff ℝ m (fun z : ℝ ↦
      (1 / 20 : ℝ) * Real.arctan (z - x₀) * Real.exp (-(z - x₀) ^ 2 / 100)) :=
    (contDiff_const.mul (Real.contDiff_arctan.comp hsub)).mul (Real.contDiff_exp.comp harg)
  have hp0 : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ p.ofLp 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hs : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 20 : ℝ) * Real.arctan (p.ofLp 0 - x₀) * Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100)) :=
    hg.comp hp0
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simpa [windowDesiredVelocity_ofLp_zero] using (contDiff_const : ContDiff ℝ m fun _ ↦ (1 : ℝ))
  · simpa [windowDesiredVelocity_ofLp_one] using hs.mul hp1
  · simpa [windowDesiredVelocity_ofLp_two] using hs.mul hp2

/-- Explicit divergence of `windowDesiredVelocity`: negative ahead of the window (`x < x₀`,
compressing the swarm) and positive past the window (`x > x₀`, restoring the formation). -/
theorem divX_windowDesiredVelocity (x₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    divX (windowDesiredVelocity x₀) p =
      (1 / 10 : ℝ) * Real.arctan (p.ofLp 0 - x₀) * Real.exp (-(p.ofLp 0 - x₀) ^ 2 / 100) := by
  have hsub : ContDiff ℝ 1 (fun z : ℝ ↦ z - x₀) := contDiff_id.sub contDiff_const
  have harg : ContDiff ℝ 1 (fun z : ℝ ↦ -(z - x₀) ^ 2 / 100) := by
    rw [show (fun z : ℝ ↦ -(z - x₀) ^ 2 / 100) =
      fun z : ℝ ↦ (-((1 / 100 : ℝ))) * ((z - x₀) * (z - x₀)) from funext fun z ↦ by ring]
    exact contDiff_const.mul (hsub.mul hsub)
  let g : ℝ → ℝ := fun z ↦ (1 / 20 : ℝ) * Real.arctan (z - x₀) * Real.exp (-(z - x₀) ^ 2 / 100)
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_const.mul (Real.contDiff_arctan.comp hsub)).mul (Real.contDiff_exp.comp harg)
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable one_ne_zero
  have hp_coord : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q.ofLp k) p :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hs_pd : ∀ k : Fin 3, k ≠ 0 →
      partialDerivX k (fun q : EuclideanSpace ℝ (Fin 3) ↦ g (q.ofLp 0)) p = 0 := fun k hk ↦ by
    rw [partialDerivX_comp_real k (hg_diff (p.ofLp 0)) (hp_coord 0), partialDerivX_coord,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, zero_smul]
  have hs_diff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ g (q.ofLp 0)) p :=
    (hg_diff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable) p
  have hc : ∀ k : Fin 3, k ≠ 0 →
      partialDerivX k (fun q : EuclideanSpace ℝ (Fin 3) ↦ g (q.ofLp 0) * q.ofLp k) p =
        g (p.ofLp 0) := fun k hk ↦ by
    rw [partialDerivX_mul k hs_diff (hp_coord k), hs_pd k hk, partialDerivX_coord,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_mul, mul_one, zero_add]
  rw [divX_def, Fin.sum_univ_three]
  rw [show (fun y ↦ (windowDesiredVelocity x₀ y).ofLp 0) = fun _ ↦ (1 : ℝ) from
      funext (windowDesiredVelocity_ofLp_zero x₀),
    show (fun y ↦ (windowDesiredVelocity x₀ y).ofLp 1) = fun y ↦ g (y.ofLp 0) * y.ofLp 1 from
      funext (windowDesiredVelocity_ofLp_one x₀),
    show (fun y ↦ (windowDesiredVelocity x₀ y).ofLp 2) = fun y ↦ g (y.ofLp 0) * y.ofLp 2 from
      funext (windowDesiredVelocity_ofLp_two x₀)]
  rw [partialDerivX_const, hc 1 (by decide), hc 2 (by decide)]
  dsimp only [g]; ring

/-- Genuine 3D non-equilibrium witness jointly satisfying all hypotheses of
`closedLoop_densityDeviation_dampedWave` with `α = 3 > 0`, `β = 100 > 0`, `ρ > 0`, `ρ ≠ ρ_d`, and
`u ≠ 0`. -/
theorem closedLoop_swarm_3d_nonvacuity :
    ∃ (ρ ρ_d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (u_d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsControlledSwarmPde ρ u (continuousSwarmControl 3 100 ρ ρ_d u u_d) ∧
      IsDesiredDensityPde ρ_d u_d ∧
      ContDiff ℝ 2 (Function.uncurry ρ) ∧ ContDiff ℝ 2 (Function.uncurry u) ∧
      ContDiff ℝ 2 (Function.uncurry ρ_d) ∧ ContDiff ℝ 2 u_d ∧
      (∀ y t, 0 < ρ y t) ∧ densityDeviation ρ ρ_d 0 0 ≠ 0 ∧ u (euclidBasis 0) 0 ≠ 0 := by
  let r : ℝ → ℝ := fun t ↦ 1 + (1 / 2 : ℝ) * Real.exp (-3 * t)
  let r' : ℝ → ℝ := fun t ↦ -(3 / 2 : ℝ) * Real.exp (-3 * t)
  have hr_pos : ∀ t, 0 < r t := fun t ↦ by dsimp [r]; positivity
  have hr_hd : ∀ t, HasDerivAt r (r' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    convert (hexp.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ) using 1; dsimp [r']; ring
  have hr'_hd : ∀ t, HasDerivAt r' (-3 * r' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    convert hexp.const_mul (-(3 / 2 : ℝ)) using 1; dsimp [r']; ring
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ r t
  let ρ_d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 1
  let u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x t ↦ (-(r' t / r t) * x.ofLp 0) • euclidBasis 0
  let u_d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  have hd0 : ∀ y : EuclideanSpace ℝ (Fin 3),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) y :=
    fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
  have hdiv_ρu : ∀ x t, divX (fun y ↦ ρ y t • u y t) x = -r' t := fun x t ↦ by
    rw [divX_def, Fin.sum_univ_three]
    have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ y t • u y t).ofLp 0) =
        fun y ↦ -r' t * y.ofLp 0 := funext fun y ↦ by
      simp only [ρ, u, PiLp.smul_apply, euclidBasis_apply, ↓reduceIte, smul_eq_mul]
      field_simp [(hr_pos t).ne']
    have h1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ y t • u y t).ofLp 1) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [ρ, u]
    have h2 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (ρ y t • u y t).ofLp 2) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [ρ, u]
    rw [h0, h1, h2, partialDerivX_const_mul 0 (-r' t) (hd0 x), partialDerivX_coord,
      partialDerivX_const, partialDerivX_const]
    simp
  have hjac_u : ∀ x t, matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) =
      ((r' t / r t) ^ 2 * x.ofLp 0) • euclidBasis 0 := fun x t ↦ by
    ext i; rw [matVecApply_apply, Fin.sum_univ_three]
    fin_cases i
    · simp only [Fin.zero_eta]
      have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (u y t).ofLp 0) =
          fun y ↦ -(r' t / r t) * y.ofLp 0 := funext fun y ↦ by simp [u]
      have hu10 : (u x t).ofLp 1 = 0 := by simp [u]
      have hu20 : (u x t).ofLp 2 = 0 := by simp [u]
      rw [hu10, hu20, mul_zero, mul_zero, add_zero, add_zero, jacobianX_apply, h0,
        partialDerivX_const_mul 0 _ (hd0 x), partialDerivX_coord,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [u, PiLp.smul_apply, euclidBasis_apply, ↓reduceIte, smul_eq_mul]; ring
    · simp only [Fin.mk_one]; simp [jacobianX_apply, u]
    · simp only [Fin.reduceFinMk]; simp [jacobianX_apply, u]
  refine ⟨ρ, ρ_d, u, u_d, ⟨fun x t ↦ ?_, fun x t i ↦ ?_⟩, isDesiredDensityPde_iff.mpr fun x t ↦ ?_,
    ?_, ?_, contDiff_const, contDiff_const, fun _ t ↦ hr_pos t, ?_, ?_⟩
  · rw [(hr_hd t).deriv, hdiv_ρu x t, neg_neg]
  · have hgrad_zero : gradX (fun y ↦ ρ_d y t - ρ y t) x = 0 := gradX_const (1 - r t) x
    have hd_fn : (fun y ↦ ρ_d y t • u_d y) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) :=
      funext fun _ ↦ by simp [ρ_d, u_d]
    have hd_zero : divX (fun y ↦ ρ_d y t • u_d y) x = 0 := by
      rw [hd_fn]; exact divX_const 0 x
    fin_cases i
    · simp only [Fin.zero_eta]
      have hu0_fn : (fun s ↦ (u x s).ofLp 0) = fun s ↦ -(r' s / r s) * x.ofLp 0 :=
        funext fun s ↦ by simp [u]
      have hu0_hd : HasDerivAt (fun s ↦ (u x s).ofLp 0)
          (((3 * r' t * r t + r' t ^ 2) / r t ^ 2) * x.ofLp 0) t := by
        rw [hu0_fn]
        convert ((hr'_hd t).div (hr_hd t) (hr_pos t).ne').neg.mul_const (x.ofLp 0) using 1; ring
      rw [hu0_hd.deriv]
      simp only [continuousSwarmControl_apply, hjac_u x t, hdiv_ρu x t, hd_zero, hgrad_zero,
        ρ, ρ_d, u, u_d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, euclidBasis_apply, ↓reduceIte, smul_eq_mul]
      field_simp [(hr_pos t).ne']; ring
    · simp only [Fin.mk_one]
      have hu1_fn : (fun s ↦ (u x s).ofLp 1) = fun _ ↦ 0 := funext fun s ↦ by simp [u]
      rw [hu1_fn, deriv_const, hjac_u x t, continuousSwarmControl_apply, hgrad_zero]
      simp [u, u_d]
    · simp only [Fin.reduceFinMk]
      have hu2_fn : (fun s ↦ (u x s).ofLp 2) = fun _ ↦ 0 := funext fun s ↦ by simp [u]
      rw [hu2_fn, deriv_const, hjac_u x t, continuousSwarmControl_apply, hgrad_zero]
      simp [u, u_d]
  · have hd_fn : (fun y ↦ ρ_d y t • u_d y) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) :=
      funext fun _ ↦ by simp [ρ_d, u_d]
    rw [show (fun s ↦ ρ_d x s) = fun _ ↦ (1 : ℝ) from rfl, deriv_const, hd_fn, divX_const,
      neg_zero]
  · exact (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).comp
      contDiff_snd
  · refine contDiff_piLp' 2 fun i ↦ ?_
    have hr_c2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ r p.2) :=
      (contDiff_const.add
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).comp
        contDiff_snd
    have hr'_c2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ r' p.2) :=
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).comp
        contDiff_snd
    have hp0_c2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1.ofLp 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).comp contDiff_fst
    have hquot : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        -(r' p.2 / r p.2) * p.1.ofLp 0) :=
      (hr'_c2.div hr_c2 fun p ↦ (hr_pos p.2).ne').neg.mul hp0_c2
    fin_cases i
    · simpa [Function.uncurry, u] using hquot
    · simpa [Function.uncurry, u] using (contDiff_const : ContDiff ℝ 2 fun _ ↦ (0 : ℝ))
    · simpa [Function.uncurry, u] using (contDiff_const : ContDiff ℝ 2 fun _ ↦ (0 : ℝ))
  · simp [densityDeviation_apply, ρ, ρ_d, r]
  · intro h0
    have h00 := congrArg (fun w ↦ w.ofLp 0) h0
    simp only [u, r, r', mul_zero, Real.exp_zero, mul_one, euclidBasis_apply, ↓reduceIte,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h00
    norm_num at h00

end Papers.arxiv_2101_10060
