module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2105_02402.Preliminaries

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Single-Integrator Dynamics and Semisimple Zero-Spectral Projections

This module formalizes the single-integrator signed-network ODE from Section III of
`arXiv:2105.02402v1` and develops the semisimple zero-eigenvalue spectral projection machinery used
to compute terminal states across quasi-strongly connected and arbitrary topologies in Lean with
standard axioms:

1. **Single-integrator protocol and global ODE uniqueness**:
   `SignedDigraph.controlInput` defines the distributed signed consensus protocol `u_i(x)`, proved
   equal to `-(G.laplacian *ᵥ x)` (`SignedDigraph.controlInput_eq_neg_laplacian_mulVec`).
   `SignedDigraph.trajectory` and `SignedDigraph.IsSystemTrajectory` formalize global solutions of
   `\dot{x}(t) = -L x(t)`, establishing existence, global uniqueness
   (`SignedDigraph.IsSystemTrajectory.eq_trajectory`), equilibrium invariance, and reindexing.
2. **Semisimple zero-eigenvalue spectral projectors (`IsZeroSpectralProjector`)**:
   A matrix `P` satisfies `IsZeroSpectralProjector L P` when `P * P = P`, `L * P = 0`,
   `P * L = 0`, and `-(L + P)` is Hurwitz stable. Every such projector yields exponential
   convergence `exp((-t) • L) *ᵥ x₀ → P *ᵥ x₀`
   (`IsZeroSpectralProjector.tendsto_exp_neg_smul_mulVec`) and is uniquely determined by `L`
   (`IsZeroSpectralProjector.unique`).
3. **Projector constructors for arbitrary topologies**:
   Zero projectors for Hurwitz-stable `-L` and empty vertex sets, the rank-1 spectral projector
   `rankOneSpectralProjector ξ η = (η ⬝ᵥ ξ)⁻¹ • ξ ηᵀ` (`isZeroSpectralProjector_rankOne`),
   two-block and finite-family `Sigma` block-diagonal direct sums
   (`IsZeroSpectralProjector.fromBlocks_diag`, `isZeroSpectralProjector_blockDiag_sigma`), and
   block lower-triangular lifting (`IsZeroSpectralProjector.fromBlocks_lower`) for follower
   subsystems driven by leader components.

## Main declarations

* `Papers.arxiv_2105_02402.SignedDigraph.controlInput`,
  `Papers.arxiv_2105_02402.SignedDigraph.controlInput_eq_neg_laplacian_mulVec`,
  `Papers.arxiv_2105_02402.SignedDigraph.trajectory`,
  `Papers.arxiv_2105_02402.SignedDigraph.IsSystemTrajectory`,
  `Papers.arxiv_2105_02402.SignedDigraph.IsSystemTrajectory.eq_trajectory`.
* `Papers.arxiv_2105_02402.IsZeroSpectralProjector`,
  `Papers.arxiv_2105_02402.IsZeroSpectralProjector.tendsto_exp_neg_smul_mulVec`,
  `Papers.arxiv_2105_02402.IsZeroSpectralProjector.unique`,
  `Papers.arxiv_2105_02402.isZeroSpectralProjector_submatrix_equiv`.
* `Papers.arxiv_2105_02402.rankOneSpectralProjector`,
  `Papers.arxiv_2105_02402.isZeroSpectralProjector_rankOne`,
  `Papers.arxiv_2105_02402.IsZeroSpectralProjector.fromBlocks_diag`,
  `Papers.arxiv_2105_02402.isZeroSpectralProjector_blockDiag_sigma`,
  `Papers.arxiv_2105_02402.IsZeroSpectralProjector.fromBlocks_lower`.

## Source correspondence

* Section III (`duwen-v11.tex`, lines 256–306, eqs. (4)–(7)): single-integrator control input
  `u_i(t)`, compact ODE `\dot{x} = -L x`, and terminal-state projection `(ξ ηᵀ / (ηᵀ ξ)) x(0)`.
* Section V (`duwen-v11.tex`, lines 517–569, eqs. (13)–(16)): block-diagonal subsystem
  decomposition and lower-triangular lifting across general directed topologies.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02402

open Filter
open scoped Matrix Topology

/-! ### Matrix exponential action bridge and ODE derivatives -/

section MatrixExpBridge

private noncomputable def mulVecCLM {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    (V → ℝ) →L[ℝ] (V → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

private lemma mulVecCLM_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → ℝ) :
    mulVecCLM A x = A *ᵥ x :=
  rfl

private lemma mulVecCLM_smul {V : Type*} [Fintype V] (c : ℝ) (A : Matrix V V ℝ) :
    mulVecCLM (c • A) = c • mulVecCLM A := by
  ext x i; simp [mulVecCLM]

private def toMatrixRingHom {V : Type*} [Fintype V] [DecidableEq V] :
    ((V → ℝ) →L[ℝ] (V → ℝ)) →+* Matrix V V ℝ where
  toFun f := LinearMap.toMatrix' (f : (V → ℝ) →ₗ[ℝ] (V → ℝ))
  map_one' := by simp
  map_mul' f g := LinearMap.toMatrix'_mul _ _
  map_zero' := by simp
  map_add' f g := by simp

private lemma toMatrixRingHom_smul {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℝ) (f : (V → ℝ) →L[ℝ] (V → ℝ)) :
    toMatrixRingHom (r • f) = r • toMatrixRingHom f := by
  ext i j
  change (r • f) (Pi.single j 1) i = r * f (Pi.single j 1) i
  simp

private lemma continuous_toMatrixRingHom {V : Type*} [Fintype V] [DecidableEq V] :
    Continuous (toMatrixRingHom (V := V)) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun f : (V → ℝ) →L[ℝ] (V → ℝ) ↦ f (Pi.single j 1) i
  exact (continuous_apply i).comp (continuous_eval_const (Pi.single j 1))

private lemma toMatrixRingHom_mulVecCLM {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : toMatrixRingHom (mulVecCLM A) = A := by
  change LinearMap.toMatrix' (Matrix.toLin' A) = A
  exact LinearMap.toMatrix'_toLin' A

private lemma exp_mulVec_eq_exp_mulVecCLM {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x : V → ℝ) :
    NormedSpace.exp A *ᵥ x = NormedSpace.exp (mulVecCLM A) x := by
  have hsumCLM : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • (mulVecCLM A) ^ n)
      (NormedSpace.exp (mulVecCLM A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (mulVecCLM A)
  have hsumMat : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ • A ^ n)
      (toMatrixRingHom (NormedSpace.exp (mulVecCLM A))) := by
    have hmap := hsumCLM.map toMatrixRingHom.toAddMonoidHom continuous_toMatrixRingHom
    refine hmap.congr_fun fun n ↦ ?_
    change (Nat.factorial n : ℝ)⁻¹ • A ^ n =
      toMatrixRingHom ((Nat.factorial n : ℝ)⁻¹ • (mulVecCLM A) ^ n)
    rw [toMatrixRingHom_smul, map_pow, toMatrixRingHom_mulVecCLM]
  have hexpMat : toMatrixRingHom (NormedSpace.exp (mulVecCLM A)) = NormedSpace.exp A := by
    have hexpA : NormedSpace.exp A = ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ • A ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) A
    rw [hexpA]
    exact hsumMat.tsum_eq.symm
  rw [← hexpMat]
  exact LinearMap.toMatrix'_mulVec _ x

private lemma hasDerivAt_exp_smul_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀) =
      fun s : ℝ ↦ NormedSpace.exp (s • mulVecCLM A) x₀ := by
    ext s i
    rw [exp_mulVec_eq_exp_mulVecCLM, mulVecCLM_smul]
  rw [heq]
  have hd := (hasDerivAt_exp_smul_const' (mulVecCLM A) t).clm_apply (hasDerivAt_const t x₀)
  refine hd.congr_deriv ?_
  rw [exp_mulVec_eq_exp_mulVecCLM, mulVecCLM_smul]
  simp [mulVecCLM_apply]

private lemma hasDerivAt_exp_neg_smul_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ x₀)
      (-(A *ᵥ (NormedSpace.exp ((-t) • A) *ᵥ x₀))) t := by
  have hd := (hasDerivAt_exp_smul_mulVec A x₀ (-t)).scomp t (hasDerivAt_neg t)
  refine hd.congr_deriv ?_
  simp

end MatrixExpBridge

/-! ### Section III single-integrator control protocol and trajectory ODE -/

namespace SignedDigraph

section SingleIntegratorProtocol

variable {V : Type*} [Fintype V]

private lemma mul_sign_eq_abs (a : ℝ) : a * Real.sign a = |a| := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]

/-- Single-integrator signed consensus control input at node `i`:
`u_i(x) = ∑ j ∈ 𝒩_i, a_{ij} * (x j - sign(a_{ij}) * x i)`. -/
noncomputable def controlInput (G : SignedDigraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.inNeighbors i, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i)

/-- Definitional unfolding of `SignedDigraph.controlInput`. -/
theorem controlInput_def (G : SignedDigraph V) (x : V → ℝ) :
    G.controlInput x = fun i ↦
      ∑ j ∈ G.inNeighbors i, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) :=
  rfl

/-- Coordinate evaluation of `SignedDigraph.controlInput`. -/
@[simp, grind =] theorem controlInput_apply (G : SignedDigraph V) (x : V → ℝ) (i : V) :
    G.controlInput x i =
      ∑ j ∈ G.inNeighbors i, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) :=
  rfl

/-- Global solution predicate for the single-integrator signed-network ODE `\dot{x} = u(x)` with
initial condition `x 0 = x₀`. -/
def IsSystemTrajectory (G : SignedDigraph V) (x₀ : V → ℝ) (x : ℝ → V → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (G.controlInput (x t)) t

/-- Definitional unfolding of `SignedDigraph.IsSystemTrajectory`. -/
theorem isSystemTrajectory_def (G : SignedDigraph V) (x₀ : V → ℝ) (x : ℝ → V → ℝ) :
    G.IsSystemTrajectory x₀ x = (x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (G.controlInput (x t)) t) :=
  rfl

/-- Characterization of `SignedDigraph.IsSystemTrajectory` in control-input form. -/
theorem isSystemTrajectory_iff (G : SignedDigraph V) (x₀ : V → ℝ) (x : ℝ → V → ℝ) :
    G.IsSystemTrajectory x₀ x ↔ x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (G.controlInput (x t)) t :=
  Iff.rfl

end SingleIntegratorProtocol

section SingleIntegratorODE

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Matrix form of the control law: `G.controlInput x = -(G.laplacian *ᵥ x)`. -/
theorem controlInput_eq_neg_laplacian_mulVec (G : SignedDigraph V) (x : V → ℝ) :
    G.controlInput x = -(G.laplacian *ᵥ x) := by
  ext i
  rw [controlInput_apply, Pi.neg_apply, Matrix.mulVec, dotProduct]
  have hsub :
      ∑ j ∈ G.inNeighbors i, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) =
        ∑ j : V, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_inNeighbors_iff, not_not] at hj
    simp [hj]
  have hsimp :
      ∑ j : V, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) =
        (∑ j : V, G.adjWeight i j * x j) - (∑ k : V, |G.adjWeight i k|) * x i := by
    have hterm : ∀ j : V, G.adjWeight i j * (x j - Real.sign (G.adjWeight i j) * x i) =
        G.adjWeight i j * x j - |G.adjWeight i j| * x i := fun j ↦ by
      rw [mul_sub, ← mul_assoc, mul_sign_eq_abs]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_mul]
  have hdiag_adj : ∑ j : V, G.adjWeight i j * x j =
      ∑ j ∈ Finset.univ.erase i, G.adjWeight i j * x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), G.adjWeight_diag i, zero_mul, zero_add]
  have hLsum : ∑ j : V, G.laplacian i j * x j =
      (∑ k : V, |G.adjWeight i k|) * x i -
        ∑ j ∈ Finset.univ.erase i, G.adjWeight i j * x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), G.laplacian_diag i]
    have hoff : ∑ j ∈ Finset.univ.erase i, G.laplacian i j * x j =
        ∑ j ∈ Finset.univ.erase i, -(G.adjWeight i j * x j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [G.laplacian_offDiag (Finset.ne_of_mem_erase hj).symm, neg_mul]
    rw [hoff, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hsub, hsimp, hdiag_adj, hLsum]
  ring

/-- Any vector in the right kernel of `G.laplacian` yields zero control input. -/
theorem controlInput_eq_zero_of_laplacian_mulVec_eq_zero {G : SignedDigraph V} {x : V → ℝ}
    (hx : G.laplacian *ᵥ x = 0) : G.controlInput x = 0 := by
  rw [G.controlInput_eq_neg_laplacian_mulVec, hx, neg_zero]

/-- Explicit matrix-exponential solution `t ↦ exp((-t) • L) *ᵥ x₀` of `\dot{x} = -L x` with
initial state `x₀`. -/
noncomputable def trajectory (G : SignedDigraph V) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  NormedSpace.exp ((-t) • G.laplacian) *ᵥ x₀

/-- Definitional unfolding of `SignedDigraph.trajectory`. -/
theorem trajectory_def (G : SignedDigraph V) (x₀ : V → ℝ) (t : ℝ) :
    G.trajectory x₀ t = NormedSpace.exp ((-t) • G.laplacian) *ᵥ x₀ :=
  rfl

/-- Coordinate evaluation of `SignedDigraph.trajectory`. -/
theorem trajectory_apply (G : SignedDigraph V) (x₀ : V → ℝ) (t : ℝ) (i : V) :
    G.trajectory x₀ t i = (NormedSpace.exp ((-t) • G.laplacian) *ᵥ x₀) i :=
  rfl

/-- At `t = 0`, `G.trajectory x₀` evaluates to the initial state `x₀`. -/
@[simp] theorem trajectory_zero (G : SignedDigraph V) (x₀ : V → ℝ) :
    G.trajectory x₀ 0 = x₀ := by
  rw [trajectory_def, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Time derivative of `G.trajectory x₀`: `(d/dt)(G.trajectory x₀ t) = -(G.laplacian *ᵥ ...)`. -/
theorem hasDerivAt_trajectory (G : SignedDigraph V) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (G.trajectory x₀) (-(G.laplacian *ᵥ G.trajectory x₀ t)) t :=
  hasDerivAt_exp_neg_smul_mulVec G.laplacian x₀ t

/-- Time derivative of `G.trajectory x₀` expressed via `G.controlInput`. -/
theorem hasDerivAt_trajectory_controlInput (G : SignedDigraph V) (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (G.trajectory x₀) (G.controlInput (G.trajectory x₀ t)) t := by
  rw [G.controlInput_eq_neg_laplacian_mulVec]
  exact G.hasDerivAt_trajectory x₀ t

/-- Characterization of `SignedDigraph.IsSystemTrajectory` in compact Laplacian form
`\dot{x}(t) = -L x(t)`. -/
@[simp, grind =] theorem isSystemTrajectory_iff_laplacian (G : SignedDigraph V)
    (x₀ : V → ℝ) (x : ℝ → V → ℝ) :
    G.IsSystemTrajectory x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (-(G.laplacian *ᵥ x t)) t := by
  simp only [isSystemTrajectory_iff, controlInput_eq_neg_laplacian_mulVec]

/-- The explicit matrix-exponential trajectory `G.trajectory x₀` solves the single-integrator ODE
with initial state `x₀`. -/
theorem isSystemTrajectory_trajectory (G : SignedDigraph V) (x₀ : V → ℝ) :
    G.IsSystemTrajectory x₀ (G.trajectory x₀) :=
  ⟨G.trajectory_zero x₀, G.hasDerivAt_trajectory_controlInput x₀⟩

/-- Global ODE uniqueness: every solution of `\dot{x} = u(x)` with `x 0 = x₀` coincides with
`G.trajectory x₀` on all of `ℝ`. -/
theorem IsSystemTrajectory.eq_trajectory {G : SignedDigraph V} {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : G.IsSystemTrajectory x₀ x) : x = G.trajectory x₀ := by
  rw [isSystemTrajectory_iff_laplacian] at hx
  ext t i
  have hderiv : ∀ s : ℝ, HasDerivAt x (mulVecCLM (-G.laplacian) (x s)) s := fun s ↦ by
    simpa [mulVecCLM_apply, Matrix.neg_mulVec] using hx.2 s
  have hsol := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ ↦ mulVecCLM (-G.laplacian))
    continuous_const hderiv t
  rw [TauCeti.dysonSeriesLeft_const, hx.1] at hsol
  have hexp : NormedSpace.exp (t • mulVecCLM (-G.laplacian)) x₀ =
      NormedSpace.exp ((-t) • G.laplacian) *ᵥ x₀ := by
    rw [exp_mulVec_eq_exp_mulVecCLM, ← mulVecCLM_smul, neg_smul, smul_neg]
  exact congrFun (hsol.trans hexp) i

/-- Every right nullvector of `G.laplacian` is a constant equilibrium trajectory. -/
theorem trajectory_eq_const_of_laplacian_mulVec_eq_zero {G : SignedDigraph V} {v : V → ℝ}
    (hv : G.laplacian *ᵥ v = 0) (t : ℝ) : G.trajectory v t = v := by
  have hconst : G.IsSystemTrajectory v (fun _ : ℝ ↦ v) := by
    rw [isSystemTrajectory_iff_laplacian]
    refine ⟨rfl, fun s ↦ ?_⟩
    simpa [hv] using hasDerivAt_const s v
  exact congrFun hconst.eq_trajectory.symm t

/-- Characterization of constant trajectories as right nullvectors of `G.laplacian`. -/
theorem trajectory_eq_const_iff_laplacian_mulVec_eq_zero {G : SignedDigraph V} {v : V → ℝ} :
    (∀ t : ℝ, G.trajectory v t = v) ↔ G.laplacian *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv t ↦ trajectory_eq_const_of_laplacian_mulVec_eq_zero hv t⟩
  have hfun : G.trajectory v = fun _ : ℝ ↦ v := funext h
  have hd := G.hasDerivAt_trajectory v 0
  rw [hfun] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) v)
  rw [neg_eq_zero] at h0
  exact h0

/-- Reindexing a signed digraph transports trajectories by precomposition with `e`. -/
theorem trajectory_reindex [Fintype W] [DecidableEq W] (G : SignedDigraph V) (e : W ≃ V)
    (x₀ : V → ℝ) (t : ℝ) :
    (G.reindex e).trajectory (x₀ ∘ e) t = G.trajectory x₀ t ∘ e := by
  let y : ℝ → W → ℝ := fun s w ↦ G.trajectory x₀ s (e w)
  have hy : (G.reindex e).IsSystemTrajectory (x₀ ∘ e) y := by
    rw [isSystemTrajectory_iff_laplacian]
    refine ⟨by ext w; simp [y], fun s ↦ ?_⟩
    rw [hasDerivAt_pi]
    intro w
    have hcoord := hasDerivAt_pi.mp (G.hasDerivAt_trajectory x₀ s) (e w)
    refine hcoord.congr_deriv ?_
    have hy_eq : y s ∘ e.symm = G.trajectory x₀ s := by ext v; simp [y]
    rw [G.laplacian_reindex e, Matrix.submatrix_mulVec_equiv, hy_eq]
    rfl
  exact congrFun hy.eq_trajectory.symm t

end SingleIntegratorODE

end SignedDigraph

/-! ### Semisimple zero-eigenvalue spectral projectors -/

section SpectralProjector

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- A real square matrix `P` is a **semisimple zero-eigenvalue spectral projector** of `L` if
`P` is idempotent (`P * P = P`), maps into the two-sided kernel (`L * P = 0` and `P * L = 0`),
and shifts all nonzero modes into the open left half-plane (`-(L + P)` is Hurwitz stable). -/
def IsZeroSpectralProjector (L P : Matrix V V ℝ) : Prop :=
  P * P = P ∧ L * P = 0 ∧ P * L = 0 ∧ (-(L + P)).IsHurwitzStable

/-- Definitional unfolding of `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_def (L P : Matrix V V ℝ) :
    IsZeroSpectralProjector L P =
      (P * P = P ∧ L * P = 0 ∧ P * L = 0 ∧ (-(L + P)).IsHurwitzStable) :=
  rfl

/-- Characterization of `IsZeroSpectralProjector`. -/
@[simp, grind =] theorem isZeroSpectralProjector_iff {L P : Matrix V V ℝ} :
    IsZeroSpectralProjector L P ↔
      P * P = P ∧ L * P = 0 ∧ P * L = 0 ∧ (-(L + P)).IsHurwitzStable :=
  Iff.rfl

namespace IsZeroSpectralProjector

section BasicProps

variable {L P : Matrix V V ℝ}

/-- Idempotence `P * P = P`. -/
theorem mul_self (h : IsZeroSpectralProjector L P) : P * P = P := h.1

/-- Left annihilation `L * P = 0`. -/
theorem left_mul_eq_zero (h : IsZeroSpectralProjector L P) : L * P = 0 := h.2.1

/-- Right annihilation `P * L = 0`. -/
theorem mul_right_eq_zero (h : IsZeroSpectralProjector L P) : P * L = 0 := h.2.2.1

/-- Hurwitz stability of `-(L + P)`. -/
theorem isHurwitzStable (h : IsZeroSpectralProjector L P) : (-(L + P)).IsHurwitzStable := h.2.2.2

/-- Vector idempotence `P *ᵥ (P *ᵥ x) = P *ᵥ x`. -/
theorem mulVec_proj (h : IsZeroSpectralProjector L P) (x : V → ℝ) : P *ᵥ (P *ᵥ x) = P *ᵥ x := by
  rw [Matrix.mulVec_mulVec, h.mul_self]

/-- Every vector in the range of `P` lies in the right kernel of `L`. -/
theorem mul_mulVec_eq_zero (h : IsZeroSpectralProjector L P) (x : V → ℝ) :
    L *ᵥ (P *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec, h.left_mul_eq_zero, Matrix.zero_mulVec]

/-- Applying `P` to any vector in the range of `L` yields `0`. -/
theorem proj_mulVec_mul_eq_zero (h : IsZeroSpectralProjector L P) (x : V → ℝ) :
    P *ᵥ (L *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec, h.mul_right_eq_zero, Matrix.zero_mulVec]

/-- Row-vector idempotence `(x ᵥ* P) ᵥ* P = x ᵥ* P`. -/
theorem vecMul_proj (h : IsZeroSpectralProjector L P) (x : V → ℝ) :
    (x ᵥ* P) ᵥ* P = x ᵥ* P := by
  rw [Matrix.vecMul_vecMul, h.mul_self]

/-- Every row vector in the left range of `P` lies in the left kernel of `L`. -/
theorem vecMul_mul_eq_zero (h : IsZeroSpectralProjector L P) (x : V → ℝ) :
    (x ᵥ* P) ᵥ* L = 0 := by
  rw [Matrix.vecMul_vecMul, h.mul_right_eq_zero, Matrix.vecMul_zero]

/-- Applying `P` on the right to any row vector in the left range of `L` yields `0`. -/
theorem proj_vecMul_mul_eq_zero (h : IsZeroSpectralProjector L P) (x : V → ℝ) :
    (x ᵥ* L) ᵥ* P = 0 := by
  rw [Matrix.vecMul_vecMul, h.left_mul_eq_zero, Matrix.vecMul_zero]

/-- Invariance of the `P`-projection along `exp((-t) • L) *ᵥ x₀`:
`P *ᵥ (exp((-t) • L) *ᵥ x₀) = P *ᵥ x₀` for all `t : ℝ`. -/
theorem proj_exp_neg_smul_mulVec (h : IsZeroSpectralProjector L P) (x₀ : V → ℝ) (t : ℝ) :
    P *ᵥ (NormedSpace.exp ((-t) • L) *ᵥ x₀) = P *ᵥ x₀ := by
  let g : ℝ → V → ℝ := fun s ↦ P *ᵥ (NormedSpace.exp ((-s) • L) *ᵥ x₀)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hd := (mulVecCLM P).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_neg_smul_mulVec L x₀ s)
    refine hd.congr_deriv ?_
    change P *ᵥ (-(L *ᵥ (NormedSpace.exp ((-s) • L) *ᵥ x₀))) = 0
    rw [Matrix.mulVec_neg, h.proj_mulVec_mul_eq_zero, neg_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simpa [g] using hconst

/-- **Exponential convergence to the zero-spectral projection**:
if `IsZeroSpectralProjector L P`, then `exp((-t) • L) *ᵥ x₀ → P *ᵥ x₀` as `t → +∞`. -/
theorem tendsto_exp_neg_smul_mulVec (h : IsZeroSpectralProjector L P) (x₀ : V → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • L) *ᵥ x₀) atTop (𝓝 (P *ᵥ x₀)) := by
  let y : ℝ → V → ℝ := fun t ↦ NormedSpace.exp ((-t) • L) *ᵥ x₀ - P *ᵥ x₀
  have hy : ∀ t : ℝ, HasDerivAt y ((-(L + P)) *ᵥ y t) t := fun t ↦ by
    have hd := (hasDerivAt_exp_neg_smul_mulVec L x₀ t).sub (hasDerivAt_const t (P *ᵥ x₀))
    refine hd.congr_deriv ?_
    have hPy : P *ᵥ y t = 0 := by
      dsimp only [y]
      rw [Matrix.mulVec_sub, h.proj_exp_neg_smul_mulVec, h.mulVec_proj, sub_self]
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, hPy, add_zero]
    dsimp only [y]
    rw [Matrix.mulVec_sub, h.mul_mulVec_eq_zero, sub_zero, sub_zero]
  have hy0 : Tendsto y atTop (𝓝 0) := h.isHurwitzStable.tendsto_atTop_zero hy
  simpa [y, sub_add_cancel] using hy0.add_const (P *ᵥ x₀)

/-- **Uniqueness of the zero-spectral projector**: at most one `P` satisfies
`IsZeroSpectralProjector L P`. -/
theorem unique {P₁ P₂ : Matrix V V ℝ} (h₁ : IsZeroSpectralProjector L P₁)
    (h₂ : IsZeroSpectralProjector L P₂) : P₁ = P₂ := by
  ext i j
  have hlim : P₁ *ᵥ (Pi.single j (1 : ℝ)) = P₂ *ᵥ (Pi.single j (1 : ℝ)) :=
    tendsto_nhds_unique (h₁.tendsto_exp_neg_smul_mulVec (Pi.single j 1))
      (h₂.tendsto_exp_neg_smul_mulVec (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hlim i

/-- Transposition preserves `IsZeroSpectralProjector`. -/
theorem transpose (h : IsZeroSpectralProjector L P) : IsZeroSpectralProjector Lᵀ Pᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, h.mul_self]
  · rw [← Matrix.transpose_mul, h.mul_right_eq_zero, Matrix.transpose_zero]
  · rw [← Matrix.transpose_mul, h.left_mul_eq_zero, Matrix.transpose_zero]
  · rw [← Matrix.transpose_add, ← Matrix.transpose_neg, Matrix.isHurwitzStable_transpose_iff]
    exact h.isHurwitzStable

end BasicProps

end IsZeroSpectralProjector

/-- Transposition invariance of `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_transpose_iff (L P : Matrix V V ℝ) :
    IsZeroSpectralProjector Lᵀ Pᵀ ↔ IsZeroSpectralProjector L P :=
  ⟨fun h ↦ by simpa using h.transpose, IsZeroSpectralProjector.transpose⟩

/-- Simultaneous row-and-column submatrix reindexing invariance of `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_submatrix_equiv [Fintype W] [DecidableEq W]
    (e : W ≃ V) (L P : Matrix V V ℝ) :
    IsZeroSpectralProjector (L.submatrix e e) (P.submatrix e e) ↔ IsZeroSpectralProjector L P := by
  have hinj : Function.Injective fun M : Matrix V V ℝ ↦ M.submatrix e e := fun A B hAB ↦ by
    simpa [Matrix.submatrix_submatrix] using congrArg (fun M ↦ M.submatrix e.symm e.symm) hAB
  have hzero : (0 : Matrix V V ℝ).submatrix e e = 0 := rfl
  have hhurw : (-(L.submatrix e e + P.submatrix e e)).IsHurwitzStable ↔
      (-(L + P)).IsHurwitzStable := by
    have heq : -(L.submatrix e e + P.submatrix e e) = Matrix.reindex e.symm e.symm (-(L + P)) := by
      ext i j; simp
    rw [heq, Matrix.isHurwitzStable_reindex_iff]
  simp only [isZeroSpectralProjector_iff, Matrix.submatrix_mul_equiv]
  exact and_congr (by rw [← hinj.eq_iff])
    (and_congr (by rw [← hzero, hinj.eq_iff]) (and_congr (by rw [← hzero, hinj.eq_iff]) hhurw))

/-- Equivalence-based reindexing preserves `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_reindex_iff [Fintype W] [DecidableEq W]
    (e : V ≃ W) (L P : Matrix V V ℝ) :
    IsZeroSpectralProjector (Matrix.reindex e e L) (Matrix.reindex e e P) ↔
      IsZeroSpectralProjector L P :=
  isZeroSpectralProjector_submatrix_equiv e.symm L P

/-- Forward submatrix transport of `IsZeroSpectralProjector`. -/
theorem IsZeroSpectralProjector.submatrix [Fintype W] [DecidableEq W] {L P : Matrix V V ℝ}
    (h : IsZeroSpectralProjector L P) (e : W ≃ V) :
    IsZeroSpectralProjector (L.submatrix e e) (P.submatrix e e) :=
  (isZeroSpectralProjector_submatrix_equiv e L P).mpr h

/-- Forward reindexing transport of `IsZeroSpectralProjector`. -/
theorem IsZeroSpectralProjector.reindex [Fintype W] [DecidableEq W] {L P : Matrix V V ℝ}
    (h : IsZeroSpectralProjector L P) (e : V ≃ W) :
    IsZeroSpectralProjector (Matrix.reindex e e L) (Matrix.reindex e e P) :=
  (isZeroSpectralProjector_reindex_iff e L P).mpr h

/-- Convergence of `SignedDigraph.trajectory` under a zero-spectral projector of `G.laplacian`. -/
theorem SignedDigraph.tendsto_trajectory_of_isZeroSpectralProjector {G : SignedDigraph V}
    {P : Matrix V V ℝ} (hP : IsZeroSpectralProjector G.laplacian P) (x₀ : V → ℝ) :
    Tendsto (G.trajectory x₀) atTop (𝓝 (P *ᵥ x₀)) :=
  hP.tendsto_exp_neg_smul_mulVec x₀

/-- Convergence of any `SignedDigraph.IsSystemTrajectory` under a zero-spectral projector. -/
theorem SignedDigraph.IsSystemTrajectory.tendsto_of_isZeroSpectralProjector
    {G : SignedDigraph V} {x₀ : V → ℝ} {x : ℝ → V → ℝ} (hx : G.IsSystemTrajectory x₀ x)
    {P : Matrix V V ℝ} (hP : IsZeroSpectralProjector G.laplacian P) :
    Tendsto x atTop (𝓝 (P *ᵥ x₀)) := by
  rw [hx.eq_trajectory]
  exact hP.tendsto_exp_neg_smul_mulVec x₀

end SpectralProjector

/-! ### Constructors for `IsZeroSpectralProjector` -/

section Constructors

section ZeroAndEmpty

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characterization of when `0` is a zero-spectral projector of `L`: `-L` is Hurwitz stable. -/
theorem isZeroSpectralProjector_zero_iff (L : Matrix V V ℝ) :
    IsZeroSpectralProjector L 0 ↔ (-L).IsHurwitzStable := by
  simp [isZeroSpectralProjector_iff]

/-- If `-L` is Hurwitz stable, then `0` is the zero-spectral projector of `L`. -/
theorem isZeroSpectralProjector_zero_of_isHurwitzStable {L : Matrix V V ℝ}
    (hL : (-L).IsHurwitzStable) : IsZeroSpectralProjector L 0 :=
  (isZeroSpectralProjector_zero_iff L).mpr hL

/-- Over an empty vertex type, `0` is the zero-spectral projector of any matrix `L`. -/
theorem isZeroSpectralProjector_of_isEmpty [IsEmpty V] (L : Matrix V V ℝ) :
    IsZeroSpectralProjector L 0 := by
  refine isZeroSpectralProjector_zero_of_isHurwitzStable ?_
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv _
  exact absurd (Subsingleton.elim v 0) hv

end ZeroAndEmpty

section RankOne

variable {V : Type*} [Fintype V]

/-- Rank-1 spectral projector `(η ⬝ᵥ ξ)⁻¹ • (ξ ηᵀ)` associated with right eigenvector `ξ` and
left eigenvector `η`. -/
noncomputable def rankOneSpectralProjector (ξ η : V → ℝ) : Matrix V V ℝ :=
  (η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η

/-- Definitional unfolding of `rankOneSpectralProjector`. -/
theorem rankOneSpectralProjector_def (ξ η : V → ℝ) :
    rankOneSpectralProjector ξ η = (η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η :=
  rfl

/-- Entrywise evaluation of `rankOneSpectralProjector`. -/
@[simp, grind =] theorem rankOneSpectralProjector_apply (ξ η : V → ℝ) (i j : V) :
    rankOneSpectralProjector ξ η i j = (η ⬝ᵥ ξ)⁻¹ * (ξ i * η j) :=
  rfl

/-- Right action of `rankOneSpectralProjector ξ η` on an arbitrary vector `x₀`:
`(rankOneSpectralProjector ξ η) *ᵥ x₀ = ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ`. -/
theorem rankOneSpectralProjector_mulVec (ξ η x₀ : V → ℝ) :
    rankOneSpectralProjector ξ η *ᵥ x₀ = ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ := by
  ext i
  simp only [Matrix.mulVec, rankOneSpectralProjector_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  change ∑ j : V, (η ⬝ᵥ ξ)⁻¹ * (ξ i * η j) * x₀ j = η ⬝ᵥ x₀ * (η ⬝ᵥ ξ)⁻¹ * ξ i
  have hterm : ∀ j : V, (η ⬝ᵥ ξ)⁻¹ * (ξ i * η j) * x₀ j =
      (η ⬝ᵥ ξ)⁻¹ * ξ i * (η j * x₀ j) := fun j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  change (η ⬝ᵥ ξ)⁻¹ * ξ i * (η ⬝ᵥ x₀) = η ⬝ᵥ x₀ * (η ⬝ᵥ ξ)⁻¹ * ξ i
  ring

/-- Left action of `rankOneSpectralProjector ξ η` on an arbitrary row vector `y`:
`y ᵥ* rankOneSpectralProjector ξ η = ((y ⬝ᵥ ξ) / (η ⬝ᵥ ξ)) • η`. -/
theorem vecMul_rankOneSpectralProjector (ξ η y : V → ℝ) :
    y ᵥ* rankOneSpectralProjector ξ η = ((y ⬝ᵥ ξ) / (η ⬝ᵥ ξ)) • η := by
  ext j
  simp only [Matrix.vecMul, rankOneSpectralProjector_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv]
  change ∑ i : V, y i * ((η ⬝ᵥ ξ)⁻¹ * (ξ i * η j)) = y ⬝ᵥ ξ * (η ⬝ᵥ ξ)⁻¹ * η j
  have hterm : ∀ i : V, y i * ((η ⬝ᵥ ξ)⁻¹ * (ξ i * η j)) =
      (y i * ξ i) * ((η ⬝ᵥ ξ)⁻¹ * η j) := fun i ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul]
  change (y ⬝ᵥ ξ) * ((η ⬝ᵥ ξ)⁻¹ * η j) = y ⬝ᵥ ξ * (η ⬝ᵥ ξ)⁻¹ * η j
  ring

/-- `ξ` is fixed on the right by `rankOneSpectralProjector ξ η` whenever `η ⬝ᵥ ξ ≠ 0`. -/
theorem rankOneSpectralProjector_mulVec_self {ξ η : V → ℝ} (hdot : η ⬝ᵥ ξ ≠ 0) :
    rankOneSpectralProjector ξ η *ᵥ ξ = ξ := by
  rw [rankOneSpectralProjector_mulVec, div_self hdot, one_smul]

/-- `η` is fixed on the left by `rankOneSpectralProjector ξ η` whenever `η ⬝ᵥ ξ ≠ 0`. -/
theorem vecMul_rankOneSpectralProjector_self {ξ η : V → ℝ} (hdot : η ⬝ᵥ ξ ≠ 0) :
    η ᵥ* rankOneSpectralProjector ξ η = η := by
  rw [vecMul_rankOneSpectralProjector, div_self hdot, one_smul]

/-- **Rank-1 semisimple zero-spectral projector constructor**: if `ξ` and `η` are right and left
zero eigenvectors of `L` with `η ⬝ᵥ ξ ≠ 0`, every nonzero complex eigenvalue of `L` has strictly
positive real part, and the complex nullspace of `L` is spanned by `ξ`, then
`rankOneSpectralProjector ξ η` is the zero-spectral projector of `L`. -/
theorem isZeroSpectralProjector_rankOne [DecidableEq V] {L : Matrix V V ℝ} {ξ η : V → ℝ}
    (hξ : L *ᵥ ξ = 0) (hη : η ᵥ* L = 0) (hdot : η ⬝ᵥ ξ ≠ 0)
    (hspec : ∀ z : ℂ, Polynomial.aeval z L.charpoly = 0 → z ≠ 0 → 0 < z.re)
    (hker : ∀ v : V → ℂ, L.map (algebraMap ℝ ℂ) *ᵥ v = 0 →
      ∃ c : ℂ, v = c • fun i ↦ (ξ i : ℂ)) :
    IsZeroSpectralProjector L (rankOneSpectralProjector ξ η) := by
  let P := rankOneSpectralProjector ξ η
  have hP_sq : P * P = P := by
    change ((η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η) * ((η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η) = P
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul, smul_smul, inv_mul_cancel_right₀ hdot]
    rfl
  have hLP : L * P = 0 := by
    change L * ((η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η) = 0
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hξ]
    ext; simp
  have hPL : P * L = 0 := by
    change ((η ⬝ᵥ ξ)⁻¹ • Matrix.vecMulVec ξ η) * L = 0
    rw [Matrix.smul_mul, Matrix.vecMulVec_mul, hη]
    ext; simp
  refine ⟨hP_sq, hLP, hPL, ?_⟩
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let ξC : V → ℂ := fun i ↦ (ξ i : ℂ)
  let ηC : V → ℂ := fun i ↦ (η i : ℂ)
  let LC : Matrix V V ℂ := L.map (algebraMap ℝ ℂ)
  let PC : Matrix V V ℂ := P.map (algebraMap ℝ ℂ)
  have hLP_eq : LC *ᵥ v + PC *ᵥ v = (-z) • v := by
    have hmap : (-(L + P)).map (algebraMap ℝ ℂ) = -(LC + PC) := by
      ext i j; simp [LC, PC]
    rw [hmap, Matrix.neg_mulVec, Matrix.add_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hmv
    exact hmv
  have hηL : ηC ᵥ* LC = 0 := by
    ext j
    have hj : (η ᵥ* L) j = 0 := congrFun hη j
    simp only [ηC, LC, Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.zero_apply] at hj ⊢
    exact_mod_cast hj
  have hdotC : ηC ⬝ᵥ ξC = ((η ⬝ᵥ ξ : ℝ) : ℂ) := by
    simp only [ηC, ξC, dotProduct]
    push_cast
    rfl
  have hdotC_ne : ηC ⬝ᵥ ξC ≠ 0 := by
    rw [hdotC]
    exact Complex.ofReal_ne_zero.mpr hdot
  have hPC_eq : PC = (ηC ⬝ᵥ ξC)⁻¹ • Matrix.vecMulVec ξC ηC := by
    ext i j
    simp only [PC, P, rankOneSpectralProjector_apply, Matrix.map_apply, Complex.coe_algebraMap,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hdotC, ηC, ξC]
    push_cast
    rfl
  have hηP : ηC ᵥ* PC = ηC := by
    rw [hPC_eq, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, smul_smul, inv_mul_cancel₀ hdotC_ne,
      one_smul]
  have hdot_eig : ηC ⬝ᵥ v = (-z) * (ηC ⬝ᵥ v) := by
    have h1 := congrArg (ηC ⬝ᵥ ·) hLP_eq
    rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, hηL, hηP,
      zero_dotProduct, zero_add, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  by_cases hηv : ηC ⬝ᵥ v = 0
  · have hPv : PC *ᵥ v = 0 := by
      rw [hPC_eq, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hηv, MulOpposite.op_zero,
        zero_smul, smul_zero]
    have hLv : LC *ᵥ v = (-z) • v := by
      simpa [hPv] using hLP_eq
    have hzne : -z ≠ 0 := by
      intro hz0
      rw [hz0, zero_smul] at hLv
      obtain ⟨c, rfl⟩ := hker v hLv
      have hc0 : c ≠ 0 := by
        intro hc
        rw [hc, zero_smul] at hv
        exact hv rfl
      rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at hηv
      exact hηv.elim hc0 hdotC_ne
    have haeval : Polynomial.aeval (-z) L.charpoly = 0 := by
      have hchar : Polynomial.aeval (-z) L.charpoly =
          (Matrix.scalar V (-z) - LC).det := by
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      rw [hchar, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv, ?_⟩
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hLv]
    have hpos := hspec (-z) haeval hzne
    simpa using hpos
  · have hnegz : -z = 1 := by
      have h1 : 1 * (ηC ⬝ᵥ v) = (-z) * (ηC ⬝ᵥ v) := by simpa using hdot_eig
      exact (mul_right_cancel₀ hηv h1).symm
    have hz : z = -1 := neg_eq_iff_eq_neg.mp hnegz
    simp [hz]

/-- Variant of `isZeroSpectralProjector_rankOne` assuming only a 1-dimensional **real** nullspace
`L *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ` (which automatically implies 1-dimensional complex nullspace). -/
theorem isZeroSpectralProjector_rankOne_of_real_ker [DecidableEq V] {L : Matrix V V ℝ}
    {ξ η : V → ℝ} (hξ : L *ᵥ ξ = 0) (hη : η ᵥ* L = 0) (hdot : η ⬝ᵥ ξ ≠ 0)
    (hspec : ∀ z : ℂ, Polynomial.aeval z L.charpoly = 0 → z ≠ 0 → 0 < z.re)
    (hker : ∀ v : V → ℝ, L *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ) :
    IsZeroSpectralProjector L (rankOneSpectralProjector ξ η) := by
  refine isZeroSpectralProjector_rankOne hξ hη hdot hspec fun w hw ↦ ?_
  let u : V → ℝ := fun i ↦ (w i).re
  let v : V → ℝ := fun i ↦ (w i).im
  have hu : L *ᵥ u = 0 := by
    ext i
    have hre := congrArg Complex.re (congrFun hw i)
    simpa [u, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.re_sum, Complex.mul_re] using hre
  have hv : L *ᵥ v = 0 := by
    ext i
    have him := congrArg Complex.im (congrFun hw i)
    simpa [v, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.im_sum, Complex.mul_im] using him
  obtain ⟨a, ha⟩ := hker u hu
  obtain ⟨b, hb⟩ := hker v hv
  refine ⟨⟨a, b⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
  · have hai : u i = a * ξ i := congrFun ha i
    simpa [u] using hai
  · have hbi : v i = b * ξ i := congrFun hb i
    simpa [v] using hbi

/-- Explicit terminal limit formula (eq. (7)): under the rank-1 hypotheses,
`exp((-t) • L) *ᵥ x₀ → ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ`. -/
theorem tendsto_exp_neg_smul_mulVec_rankOne [DecidableEq V] {L : Matrix V V ℝ} {ξ η : V → ℝ}
    (hP : IsZeroSpectralProjector L (rankOneSpectralProjector ξ η)) (x₀ : V → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • L) *ᵥ x₀) atTop
      (𝓝 (((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ)) := by
  rw [← rankOneSpectralProjector_mulVec]
  exact hP.tendsto_exp_neg_smul_mulVec x₀

end RankOne

section TwoBlockDiag

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Two-block diagonal characterization of `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_fromBlocks_diag_iff
    (L₁ P₁ : Matrix V₁ V₁ ℝ) (L₂ P₂ : Matrix V₂ V₂ ℝ) :
    IsZeroSpectralProjector (Matrix.fromBlocks L₁ 0 0 L₂) (Matrix.fromBlocks P₁ 0 0 P₂) ↔
      IsZeroSpectralProjector L₁ P₁ ∧ IsZeroSpectralProjector L₂ P₂ := by
  simp only [isZeroSpectralProjector_iff, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  have hzero : (0 : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) = Matrix.fromBlocks 0 0 0 0 :=
    Matrix.fromBlocks_zero.symm
  have hsum : -(Matrix.fromBlocks L₁ 0 0 L₂ + Matrix.fromBlocks P₁ 0 0 P₂) =
      Matrix.fromBlocks (-(L₁ + P₁)) 0 0 (-(L₂ + P₂)) := by
    simp only [Matrix.fromBlocks_add, Matrix.fromBlocks_neg, add_zero, neg_zero]
  have hhurw : (Matrix.fromBlocks (-(L₁ + P₁)) 0 0 (-(L₂ + P₂))).IsHurwitzStable ↔
      (-(L₁ + P₁)).IsHurwitzStable ∧ (-(L₂ + P₂)).IsHurwitzStable := by
    simp only [Matrix.isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero]
    exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
      fun ⟨h1, h2⟩ z hz ↦ hz.elim (h1 z) (h2 z)⟩
  rw [hzero, Matrix.fromBlocks_inj, Matrix.fromBlocks_inj, Matrix.fromBlocks_inj, hsum, hhurw]
  tauto

/-- Two-block diagonal direct sum of zero-spectral projectors. -/
theorem IsZeroSpectralProjector.fromBlocks_diag
    {L₁ P₁ : Matrix V₁ V₁ ℝ} {L₂ P₂ : Matrix V₂ V₂ ℝ}
    (h₁ : IsZeroSpectralProjector L₁ P₁) (h₂ : IsZeroSpectralProjector L₂ P₂) :
    IsZeroSpectralProjector (Matrix.fromBlocks L₁ 0 0 L₂) (Matrix.fromBlocks P₁ 0 0 P₂) :=
  (isZeroSpectralProjector_fromBlocks_diag_iff L₁ P₁ L₂ P₂).mpr ⟨h₁, h₂⟩

end TwoBlockDiag

section SigmaBlockDiag

variable {κ : Type*} {W : κ → Type*} [Fintype κ] [DecidableEq κ]
  [∀ q, Fintype (W q)] [∀ q, DecidableEq (W q)]

/-- A `Sigma`-indexed block-diagonal matrix `Matrix.blockDiagonal' M` is Hurwitz stable if and
only if every diagonal block `M q` is Hurwitz stable. -/
theorem isHurwitzStable_blockDiagonal'_iff (M : ∀ q : κ, Matrix (W q) (W q) ℝ) :
    (Matrix.blockDiagonal' M).IsHurwitzStable ↔ ∀ q : κ, (M q).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h q z w hw hMw
    let v : (Σ r : κ, W r) → ℂ := fun ⟨r, j⟩ ↦
      if hrq : r = q then w (cast (congrArg W hrq) j) else 0
    have hv : v ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      intro h0
      have hi0 : v ⟨q, i⟩ = 0 := congrFun h0 ⟨q, i⟩
      simp only [v, ↓reduceDIte] at hi0
      exact hi hi0
    have hMv : (Matrix.blockDiagonal' M).map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
      ext ⟨r, i⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply]
      by_cases hrq : r = q
      · subst hrq
        rw [Finset.sum_eq_single r]
        · have hrow := congrFun hMw i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
            Pi.smul_apply, smul_eq_mul] at hrow
          simpa [v] using hrow
        · intro s _ hsr
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [dite_eq_right (Ne.symm hsr), Complex.ofReal_zero, zero_mul]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [v, hrq, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hrx : r = x
        · subst hrx; simp [hrq]
        · rw [dite_eq_right hrx, Complex.ofReal_zero, zero_mul]
    exact h z v hv hMv
  · intro h z v hv hMv
    obtain ⟨⟨q, i⟩, hi⟩ := Function.ne_iff.mp hv
    let w : W q → ℂ := fun j ↦ v ⟨q, j⟩
    have hw : w ≠ 0 := fun h0 ↦ hi (congrFun h0 i)
    have hMw : (M q).map (algebraMap ℝ ℂ) *ᵥ w = z • w := by
      ext j
      have hcoord := congrFun hMv ⟨q, j⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply,
        Pi.smul_apply, smul_eq_mul] at hcoord ⊢
      rw [Finset.sum_eq_single q] at hcoord
      · simpa [w] using hcoord
      · intro s _ hsq
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [dite_eq_right (Ne.symm hsq), Complex.ofReal_zero, zero_mul]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    exact h q z w hw hMw

/-- Finite-family `Sigma` block-diagonal characterization of `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_blockDiag_sigma_iff
    (L P : ∀ q : κ, Matrix (W q) (W q) ℝ) :
    IsZeroSpectralProjector (Matrix.blockDiagonal' L) (Matrix.blockDiagonal' P) ↔
      ∀ q : κ, IsZeroSpectralProjector (L q) (P q) := by
  have hzero : (0 : Matrix (Σ q, W q) (Σ q, W q) ℝ) = Matrix.blockDiagonal' 0 :=
    Matrix.blockDiagonal'_zero.symm
  have hPP : Matrix.blockDiagonal' P * Matrix.blockDiagonal' P = Matrix.blockDiagonal' P ↔
      ∀ q, P q * P q = P q := by
    rw [← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_inj, funext_iff]
  have hLP : Matrix.blockDiagonal' L * Matrix.blockDiagonal' P = 0 ↔ ∀ q, L q * P q = 0 := by
    rw [← Matrix.blockDiagonal'_mul, hzero, Matrix.blockDiagonal'_inj, funext_iff]
    rfl
  have hPL : Matrix.blockDiagonal' P * Matrix.blockDiagonal' L = 0 ↔ ∀ q, P q * L q = 0 := by
    rw [← Matrix.blockDiagonal'_mul, hzero, Matrix.blockDiagonal'_inj, funext_iff]
    rfl
  have hhurw : (-(Matrix.blockDiagonal' L + Matrix.blockDiagonal' P)).IsHurwitzStable ↔
      ∀ q, (-(L q + P q)).IsHurwitzStable := by
    rw [← Matrix.blockDiagonal'_add, ← Matrix.blockDiagonal'_neg]
    exact isHurwitzStable_blockDiagonal'_iff (fun q ↦ -(L q + P q))
  simp only [isZeroSpectralProjector_iff, hPP, hLP, hPL, hhurw]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ q ↦ ⟨h1 q, h2 q, h3 q, h4 q⟩,
    fun h ↦ ⟨fun q ↦ (h q).1, fun q ↦ (h q).2.1, fun q ↦ (h q).2.2.1, fun q ↦ (h q).2.2.2⟩⟩

/-- Finite-family `Sigma` block-diagonal constructor for `IsZeroSpectralProjector`. -/
theorem isZeroSpectralProjector_blockDiag_sigma
    (L P : ∀ q : κ, Matrix (W q) (W q) ℝ)
    (h : ∀ q : κ, IsZeroSpectralProjector (L q) (P q)) :
    IsZeroSpectralProjector (Matrix.blockDiagonal' L) (Matrix.blockDiagonal' P) :=
  (isZeroSpectralProjector_blockDiag_sigma_iff L P).mpr h

end SigmaBlockDiag

section SigmaPartitionTransport

/-- Transporting a `Sigma` block-diagonal zero-spectral projector across a vertex partition
equivalence `e : (Σ q : κ, W q) ≃ V`. -/
theorem isZeroSpectralProjector_of_submatrix_eq_blockDiagonal' {V κ : Type*} {W : κ → Type*}
    [Fintype V] [DecidableEq V] [Finite κ] [DecidableEq κ]
    [∀ q, Fintype (W q)] [∀ q, DecidableEq (W q)]
    (e : (Σ q : κ, W q) ≃ V) (M : Matrix V V ℝ)
    (L P : ∀ q : κ, Matrix (W q) (W q) ℝ) (hM : M.submatrix e e = Matrix.blockDiagonal' L)
    (h : ∀ q : κ, IsZeroSpectralProjector (L q) (P q)) :
    IsZeroSpectralProjector M ((Matrix.blockDiagonal' P).submatrix e.symm e.symm) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [← isZeroSpectralProjector_submatrix_equiv e, hM]
  have hsubP : ((Matrix.blockDiagonal' P).submatrix e.symm e.symm).submatrix e e =
      Matrix.blockDiagonal' P := by
    ext x y; simp
  rw [hsubP]
  exact isZeroSpectralProjector_blockDiag_sigma L P h

end SigmaPartitionTransport

section BlockLowerTriangular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- **Block lower-triangular lifting of a zero-spectral projector**:
if `P₁` is a zero-spectral projector of `L₁` and `-M₂` is Hurwitz stable (so `M₂` is invertible),
then the block lower-triangular matrix `fromBlocks L₁ 0 (-C) M₂` admits the zero-spectral
projector `fromBlocks P₁ 0 (M₂⁻¹ * C * P₁) 0`. -/
theorem IsZeroSpectralProjector.fromBlocks_lower [DecidableEq V₁] [DecidableEq V₂]
    {L₁ P₁ : Matrix V₁ V₁ ℝ} {C : Matrix V₂ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (h₁ : IsZeroSpectralProjector L₁ P₁) (hM₂ : (-M₂).IsHurwitzStable) :
    IsZeroSpectralProjector
      (Matrix.fromBlocks L₁ 0 (-C) M₂)
      (Matrix.fromBlocks P₁ 0 (M₂⁻¹ * C * P₁) 0) := by
  have hunit : IsUnit M₂ := by simpa using hM₂.isUnit.neg
  have hdet : IsUnit M₂.det := (Matrix.isUnit_iff_isUnit_det M₂).mp hunit
  have hMM : M₂ * (M₂⁻¹ * C * P₁) = C * P₁ := by
    rw [← Matrix.mul_assoc M₂ (M₂⁻¹ * C) P₁, Matrix.mul_nonsing_inv_cancel_left (A := M₂) C hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_assoc, h₁.mul_self]
  · simp only [Matrix.fromBlocks_multiply, h₁.left_mul_eq_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, hMM, neg_add_cancel, Matrix.fromBlocks_zero]
  · simp only [Matrix.fromBlocks_multiply, h₁.mul_right_eq_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Matrix.mul_assoc (M₂⁻¹ * C) P₁ L₁, Matrix.fromBlocks_zero]
  · have hsum : -(Matrix.fromBlocks L₁ 0 (-C) M₂ + Matrix.fromBlocks P₁ 0 (M₂⁻¹ * C * P₁) 0) =
        Matrix.fromBlocks (-(L₁ + P₁)) 0 (-(-C + M₂⁻¹ * C * P₁)) (-M₂) := by
      simp only [Matrix.fromBlocks_add, Matrix.fromBlocks_neg, add_zero, neg_zero]
    rw [hsum, Matrix.isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₁₂]
    intro z hz
    rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (Matrix.isHurwitzStable_iff.mp h₁.isHurwitzStable z)
      (Matrix.isHurwitzStable_iff.mp hM₂ z)

/-- Algebraic identification of the block lower-triangular rank-1 lift with
`rankOneSpectralProjector` on `V₁ ⊕ V₂`. -/
theorem fromBlocks_rankOneSpectralProjector [DecidableEq V₂]
    (ξ₁ η₁ : V₁ → ℝ) (C : Matrix V₂ V₁ ℝ) (M₂ : Matrix V₂ V₂ ℝ) :
    Matrix.fromBlocks (rankOneSpectralProjector ξ₁ η₁) 0
        (M₂⁻¹ * C * rankOneSpectralProjector ξ₁ η₁) 0 =
      rankOneSpectralProjector (Sum.elim ξ₁ (M₂⁻¹ *ᵥ (C *ᵥ ξ₁))) (Sum.elim η₁ 0) := by
  have hdot : Sum.elim η₁ (0 : V₂ → ℝ) ⬝ᵥ Sum.elim ξ₁ (M₂⁻¹ *ᵥ (C *ᵥ ξ₁)) = η₁ ⬝ᵥ ξ₁ := by
    rw [Matrix.dotProduct_block]
    simp
  ext (i | i) (j | j)
  · simp
  · simp
  · simp only [Matrix.fromBlocks_apply₂₁, rankOneSpectralProjector_def, Matrix.mul_smul,
      Matrix.mul_vecMulVec, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Sum.elim_inr, Sum.elim_inl]
    rw [hdot, Matrix.mulVec_mulVec]
  · simp

/-- Rank-1 specialization of `IsZeroSpectralProjector.fromBlocks_lower`. -/
theorem fromBlocks_lower_rankOne [DecidableEq V₁] [DecidableEq V₂]
    {L₁ : Matrix V₁ V₁ ℝ} {ξ₁ η₁ : V₁ → ℝ} {C : Matrix V₂ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (h₁ : IsZeroSpectralProjector L₁ (rankOneSpectralProjector ξ₁ η₁))
    (hM₂ : (-M₂).IsHurwitzStable) :
    IsZeroSpectralProjector (Matrix.fromBlocks L₁ 0 (-C) M₂)
      (rankOneSpectralProjector (Sum.elim ξ₁ (M₂⁻¹ *ᵥ (C *ᵥ ξ₁))) (Sum.elim η₁ 0)) := by
  rw [← fromBlocks_rankOneSpectralProjector]
  exact h₁.fromBlocks_lower hM₂

end BlockLowerTriangular

end Constructors

/-! ### Benchmark non-vacuity witness -/

section Witnesses

/-- Three-node signed digraph with two isolated leaders `0, 1` driving follower `2` with weights
`+1, +1`, illustrating block-diagonal leader projection and lower-triangular follower lifting. -/
noncomputable def containmentWitnessDigraph : SignedDigraph (Fin 3) where
  adjWeight := Matrix.of fun i j ↦
    if i = 2 ∧ (j = 0 ∨ j = 1) then (1 : ℝ) else 0
  loopless i := by fin_cases i <;> simp

private lemma containmentWitness_laplacian :
    containmentWitnessDigraph.laplacian =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 2, 0 => (-1 : ℝ) | 2, 1 => -1 | 2, 2 => 2 | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [containmentWitnessDigraph, SignedDigraph.laplacian_diag,
      SignedDigraph.laplacian_offDiag, Fin.sum_univ_three]; norm_num

/-- Non-vacuity witness exercising block-diagonal leader projection, block lower-triangular lifting,
and asymptotic convergence on `containmentWitnessDigraph`: the trajectory from any `x₀` converges
to `![x₀ 0, x₀ 1, (x₀ 0 + x₀ 1) / 2]`. -/
theorem exists_containmentWitness_spectralProjector (x₀ : Fin 3 → ℝ) :
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
    IsZeroSpectralProjector containmentWitnessDigraph.laplacian P ∧
      Tendsto (containmentWitnessDigraph.trajectory x₀) atTop
        (𝓝 (fun i : Fin 3 ↦
          match i with
          | 0 => x₀ 0 | 1 => x₀ 1 | 2 => (x₀ 0 + x₀ 1) / 2)) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
  have h1 : IsZeroSpectralProjector (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    refine ⟨by simp, by simp, by simp, ?_⟩
    simpa using (Matrix.isHurwitzStable_neg_one (ι := Fin 1))
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hleader : IsZeroSpectralProjector L₁ P₁ := by
    let e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 :=
      { toFun := fun ⟨q, _⟩ ↦ q
        invFun := fun q ↦ ⟨q, 0⟩
        left_inv := fun ⟨_, j⟩ ↦ by fin_cases j; rfl
        right_inv := fun _ ↦ rfl }
    have hL₁ : L₁.submatrix e e =
        Matrix.blockDiagonal' (fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      ext ⟨_, _⟩ ⟨_, _⟩; simp [L₁, Matrix.blockDiagonal'_apply]
    have hP₁ : P₁ =
        (Matrix.blockDiagonal' (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))).submatrix
          e.symm e.symm := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [P₁, e]
      · simp only [P₁, Matrix.one_apply, ↓reduceIte, Matrix.submatrix_apply, e,
          Equiv.coe_fn_symm_mk, Matrix.blockDiagonal'_apply, hij, ↓reduceDIte]
    rw [hP₁]
    exact isZeroSpectralProjector_of_submatrix_eq_blockDiagonal' e L₁ _ _ hL₁ (fun _ ↦ h1)
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let M₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
  have hM₂ : (-M₂).IsHurwitzStable := by
    have hdiag : -M₂ = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [M₂]
    rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
    intro _; norm_num
  have hblk := hleader.fromBlocks_lower (C := C) (M₂ := M₂) hM₂
  let e3 : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSplitEquiv (n := 3) 2 (by decide)
  have he3_0 : e3 (Sum.inl 0) = 0 := rfl
  have he3_1 : e3 (Sum.inl 1) = 1 := rfl
  have he3_2 : e3 (Sum.inr 0) = 2 := rfl
  have hLsub : containmentWitnessDigraph.laplacian.submatrix e3 e3 =
      Matrix.fromBlocks L₁ 0 (-C) M₂ := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [containmentWitness_laplacian, he3_0, he3_1, L₁]
    · fin_cases i <;> fin_cases j <;>
        simp [containmentWitness_laplacian, he3_0, he3_1, he3_2]
    · fin_cases i; fin_cases j <;>
        simp [containmentWitness_laplacian, he3_0, he3_1, he3_2, C]
    · fin_cases i; fin_cases j;
        simp [containmentWitness_laplacian, he3_2, M₂]
  have hMinv : M₂⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [M₂, Matrix.mul_apply]
  have hPsub : P.submatrix e3 e3 = Matrix.fromBlocks P₁ 0 (M₂⁻¹ * C * P₁) 0 := by
    rw [hMinv]
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [P, P₁, he3_0, he3_1]
    · fin_cases i <;> fin_cases j <;> simp [P, he3_0, he3_1, he3_2]
    · fin_cases i; fin_cases j <;>
        simp [P, P₁, C, he3_0, he3_1, he3_2, Matrix.mul_one, Matrix.mul_apply]
    · fin_cases i; fin_cases j; simp [P, he3_2]
  have hspec : IsZeroSpectralProjector containmentWitnessDigraph.laplacian P := by
    rw [← isZeroSpectralProjector_submatrix_equiv e3, hLsub, hPsub]
    exact hblk
  refine ⟨hspec, ?_⟩
  have hPx : P *ᵥ x₀ = fun i : Fin 3 ↦
      match i with | 0 => x₀ 0 | 1 => x₀ 1 | 2 => (x₀ 0 + x₀ 1) / 2 := by
    ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [← hPx]
  exact containmentWitnessDigraph.tendsto_trajectory_of_isZeroSpectralProjector hspec x₀

end Witnesses

end Papers.arxiv_2105_02402

end
