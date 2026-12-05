module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Papers.arxiv_2104_06108.TensorTrainFeedback
public import Papers.arxiv_2104_06108.ViscosityHJB

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reaction–Diffusion Blow-Up, Allen–Cahn Control, TT Compression, and LQR CARE Benchmarks

Formalizes Section 7 (`\label{eq:num_cost}`, Test 1, Remark 8, and Test 2
`\label{subsec:burgers}`) of Oster, Sallandt, and Schneider (`arXiv:2104.06108`) under standard
Lean axioms:
* Discrete 1D finite-difference Neumann Laplacian `neumannLaplacianScaled`, actuator control
  operator `actuatorControlOp`, and Section 7 quadratic cost components `benchmarkControlWeight`,
  `benchmarkStateCost`, and `benchmarkTerminalCost`.
* Test 1 (`main.tex:1055–1140`): finite-time blow-up
  `reactionDiffusion_uncontrolled_blowup_on_Icc` for uncontrolled uniform initial data on `[0, T]`
  with `1 ≤ 2 * T * x₀ ^ 2` (and Test 1 parameters `T = 3 / 10`, `σ = 1`, `x₀ = 8 / 5`), plus
  Remark 8 tensor-train parameter compression `ttParameterCount 32 5 test1InternalRanks = 5395`,
  `6 * 5395 = 32370 < 5 ^ 32`.
* Test 2 (`main.tex:1142–1209`): dissipative drift bound and global Carathéodory trajectory
  existence `exists_admissibleControlTrajOn_allenCahn` for the discretized 1D Allen–Cahn equation,
  and the `d = 32` joint Bellman DPP, terminal HJB viscosity, equidistant backward error
  propagation, and Remark 8 TT compression theorem.
* LQR linearization around `0` (`main.tex:1043–1044`): exact Fréchet derivative
  `hasFDerivAt_allenCahnDrift_zero`, stabilizing CARE uniqueness and stage-cost completion of
  squares `lqr_care_uniqueness_and_cost`, and concrete `d = 1` and nontrivial `d = 2, m = 2`
  stabilizing CARE witnesses (`Matrix.neumannLaplacian1D 2 ≠ 0`).

## Source correspondence (`main.tex`)

* `\label{eq:num_cost}` (lines 1027–1029): `benchmarkControlWeight`, `benchmarkStateCost`,
  `benchmarkTerminalCost`.
* LQR linearization baseline (lines 1043–1044): `allenCahnLinearMatrix`,
  `hasFDerivAt_allenCahnDrift_zero`, `lqr_care_uniqueness_and_cost`,
  `exists_allenCahn_lqr_stabilizingCARE_fin_one`, `exists_allenCahn_lqr_stabilizingCARE_fin_two`.
* Test 1 and Remark 8 (lines 1055–1116): `neumannLaplacianScaled`, `actuatorControlOp`,
  `reactionDiffusionDrift`, `reactionDiffusion_uncontrolled_blowup_on_Icc`,
  `reactionDiffusion_uncontrolled_blowup_test1`, `test1InternalRanks`,
  `ttParameterCount_test1InternalRanks`, `six_mul_ttParameterCount_test1InternalRanks_lt`.
* Test 2 (`\label{subsec:burgers}`, lines 1142–1152): `allenCahnDrift`,
  `dissipative_allenCahnDrift`, `exists_admissibleControlTrajOn_allenCahn`,
  `allenCahn_d32_joint_bellman_viscosity_error_instantiation`.

## Formalization notes

None mathematically substantive in this module (in Eq. `\eqref{eq:num_cost}` at line 1028, the
terminal penalty `c \|y(T)\|^2` is printed inside the integral before `dt`, which is formalized as
the Bolza terminal cost `benchmarkTerminalCost` matching Eq. `\eqref{eq:cost}` and Test 1).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Discrete 1D Neumann Laplacian, Actuator Operator, and Benchmark Cost -/

section BenchmarkOperators

/-- Scaled 1D discrete Neumann Laplacian `-(h⁻¹ ^ 2) • L_d` acting on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def neumannLaplacianScaled (d : ℕ) (h : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (-(h⁻¹ ^ 2) • (Matrix.neumannLaplacian1D d *ᵥ z.ofLp))
      map_add' := fun z₁ z₂ ↦ by
        ext i
        simp [Matrix.mulVec_add]
        ring
      map_smul' := fun c z ↦ by
        ext i
        simp [Matrix.mulVec_smul]
        ring }

/-- Function-level unfolding of `neumannLaplacianScaled`. -/
theorem neumannLaplacianScaled_def (d : ℕ) (h : ℝ) :
    ⇑(neumannLaplacianScaled d h) =
      fun z ↦ WithLp.toLp 2 (-(h⁻¹ ^ 2) • (Matrix.neumannLaplacian1D d *ᵥ z.ofLp)) := by rfl

@[simp, grind =]
theorem neumannLaplacianScaled_apply (d : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    neumannLaplacianScaled d h z =
      WithLp.toLp 2 (-(h⁻¹ ^ 2) • (Matrix.neumannLaplacian1D d *ᵥ z.ofLp)) := by rfl

/-- Negative semidefiniteness of `neumannLaplacianScaled` via the discrete Dirichlet energy of
`Matrix.neumannLaplacian1D`. -/
theorem inner_neumannLaplacianScaled_nonpos (d : ℕ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, neumannLaplacianScaled d h z⟫_ℝ ≤ 0 := by
  rw [neumannLaplacianScaled_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, smul_dotProduct, smul_eq_mul, dotProduct_comm,
    Matrix.dotProduct_neumannLaplacian1D_mulVec]
  have hsum :
      0 ≤ ∑ i : Fin (d - 1), (z.ofLp ⟨i.1 + 1, by omega⟩ - z.ofLp ⟨i.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg h⁻¹)) hsum

/-- Constant grid vectors lie in the kernel of `neumannLaplacianScaled`. -/
theorem neumannLaplacianScaled_const_eq_zero (d : ℕ) (h α : ℝ) :
    neumannLaplacianScaled d h (WithLp.toLp 2 (Function.const (Fin d) α)) = 0 := by
  rw [neumannLaplacianScaled_apply, WithLp.ofLp_toLp,
    Matrix.neumannLaplacian1D_mulVec_const_eq_zero d α, smul_zero]
  rfl

/-- Spatial actuator control operator `u ↦ G *ᵥ u` from `EuclideanSpace ℝ (Fin m)` to
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def actuatorControlOp {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)
      map_add' := fun u₁ u₂ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Function-level unfolding of `actuatorControlOp`. -/
theorem actuatorControlOp_def {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    ⇑(actuatorControlOp G) = fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp) := by rfl

@[simp, grind =]
theorem actuatorControlOp_apply {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    actuatorControlOp G u = WithLp.toLp 2 (G *ᵥ u.ofLp) := by rfl

/-- Frobenius-norm operator bound `‖actuatorControlOp G‖ ≤ √(∑ i, ∑ j, G i j ^ 2)`. -/
theorem norm_actuatorControlOp_le {d m : ℕ} (G : Matrix (Fin d) (Fin m) ℝ) :
    ‖actuatorControlOp G‖ ≤ Real.sqrt (∑ i : Fin d, ∑ j : Fin m, G i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq : ‖actuatorControlOp G u‖ ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin m, G i j ^ 2) * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [actuatorControlOp_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Matrix.mulVec,
      dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (G i) u.ofLp
  have hG_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin m, G i j ^ 2 := by positivity
  have hmul : (Real.sqrt (∑ i : Fin d, ∑ j : Fin m, G i j ^ 2) * ‖u‖) ^ 2 =
      (∑ i : Fin d, ∑ j : Fin m, G i j ^ 2) * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG_nn]
  rw [← hmul] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Section 7 control weight operator `0.1 • id`. -/
noncomputable def benchmarkControlWeight (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))

/-- Function-level unfolding of `benchmarkControlWeight`. -/
theorem benchmarkControlWeight_def (m : ℕ) :
    benchmarkControlWeight m =
      (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by rfl

@[simp, grind =]
theorem benchmarkControlWeight_apply (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    benchmarkControlWeight m u = (1 / 10 : ℝ) • u := by rfl

/-- Symmetry of `benchmarkControlWeight`. -/
theorem benchmarkControlWeight_symm (m : ℕ) (u w : EuclideanSpace ℝ (Fin m)) :
    ⟪benchmarkControlWeight m u, w⟫_ℝ = ⟪u, benchmarkControlWeight m w⟫_ℝ := by
  simp only [benchmarkControlWeight_apply, real_inner_smul_left, real_inner_smul_right]

/-- Coercivity of `benchmarkControlWeight` with `ℓ₀ = 1 / 10 > 0`. -/
theorem benchmarkControlWeight_coercive (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    (1 / 10 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, benchmarkControlWeight m u⟫_ℝ := by
  rw [benchmarkControlWeight_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `benchmarkControlWeight`. -/
theorem benchmarkControlWeight_posSemidef (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ⟪u, benchmarkControlWeight m u⟫_ℝ :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (benchmarkControlWeight_coercive m u)

/-- Section 7 state running cost `‖z‖ ^ 2`. -/
noncomputable def benchmarkStateCost (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := ‖z‖ ^ 2

/-- Function-level unfolding of `benchmarkStateCost`. -/
theorem benchmarkStateCost_def (d : ℕ) :
    benchmarkStateCost d = fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 := by rfl

@[simp, grind =]
theorem benchmarkStateCost_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    benchmarkStateCost d z = ‖z‖ ^ 2 := by rfl

/-- Nonnegativity of `benchmarkStateCost`. -/
theorem benchmarkStateCost_nonneg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ benchmarkStateCost d z := sq_nonneg _

/-- Local Lipschitz bound for `benchmarkStateCost` on closed balls. -/
theorem locallyLipschitz_benchmarkStateCost (d : ℕ) (R₀ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |benchmarkStateCost d z₁ - benchmarkStateCost d z₂| ≤ L * ‖z₁ - z₂‖ := by
  refine ⟨2 * max R₀ 0, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : ‖z₁‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₁).trans (le_max_left _ _)
  have h2 : ‖z₂‖ ≤ max R₀ 0 := (mem_closedBall_zero_iff.mp hz₂).trans (le_max_left _ _)
  rw [benchmarkStateCost_apply, benchmarkStateCost_apply,
    show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ + ‖z₂‖) * (‖z₁‖ - ‖z₂‖) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le z₁ z₂) (abs_nonneg _) (by positivity)

/-- Section 7 terminal cost `cTerm * ‖z‖ ^ 2`. -/
noncomputable def benchmarkTerminalCost (d : ℕ) (cTerm : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cTerm * ‖z‖ ^ 2

/-- Function-level unfolding of `benchmarkTerminalCost`. -/
theorem benchmarkTerminalCost_def (d : ℕ) (cTerm : ℝ) :
    benchmarkTerminalCost d cTerm = fun z : EuclideanSpace ℝ (Fin d) ↦ cTerm * ‖z‖ ^ 2 := by rfl

@[simp, grind =]
theorem benchmarkTerminalCost_apply (d : ℕ) (cTerm : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    benchmarkTerminalCost d cTerm z = cTerm * ‖z‖ ^ 2 := by rfl

/-- Nonnegativity of `benchmarkTerminalCost` for `0 ≤ cTerm`. -/
theorem benchmarkTerminalCost_nonneg {d : ℕ} {cTerm : ℝ} (hcTerm : 0 ≤ cTerm)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ benchmarkTerminalCost d cTerm z :=
  mul_nonneg hcTerm (sq_nonneg _)

/-- Local Lipschitz bound for `benchmarkTerminalCost` on closed balls. -/
theorem locallyLipschitz_benchmarkTerminalCost (d : ℕ) (cTerm R₀ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        |benchmarkTerminalCost d cTerm z₁ - benchmarkTerminalCost d cTerm z₂| ≤
          L * ‖z₁ - z₂‖ := by
  obtain ⟨L₀, hL₀, hlip⟩ := locallyLipschitz_benchmarkStateCost d R₀
  refine ⟨|cTerm| * L₀, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [benchmarkTerminalCost_apply, benchmarkTerminalCost_apply, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip z₁ hz₁ z₂ hz₂) (abs_nonneg _)

end BenchmarkOperators

/-! ### 2. Test 1: Unstable Cubic Reaction–Diffusion Blow-Up and Remark 8 TT Counts -/

section Test1ReactionDiffusion

private lemma norm_cubic_sub_le {d : ℕ} {R₀ : ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin d)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) :
    ‖WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) - WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)‖ ≤
      (3 * max R₀ 0 ^ 2) * ‖z₁ - z₂‖ := by
  set R' := max R₀ 0
  have hR' : 0 ≤ R' := le_max_right R₀ 0
  have hcoord : ∀ i : Fin d, |z₁ i ^ 3 - z₂ i ^ 3| ≤ (3 * R' ^ 2) * |z₁ i - z₂ i| := fun i ↦ by
    have h1 : |z₁ i| ≤ R' := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z₁ i).trans
      ((mem_closedBall_zero_iff.mp hz₁).trans (le_max_left R₀ 0))
    have h2 : |z₂ i| ≤ R' := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z₂ i).trans
      ((mem_closedBall_zero_iff.mp hz₂).trans (le_max_left R₀ 0))
    have hfac : z₁ i ^ 3 - z₂ i ^ 3 = (z₁ i - z₂ i) * (z₁ i ^ 2 + z₁ i * z₂ i + z₂ i ^ 2) := by
      ring
    have hsq1 : z₁ i ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h1, hR']
    have hsq2 : z₂ i ^ 2 ≤ R' ^ 2 := by nlinarith [abs_le.mp h2, hR']
    have hprod : |z₁ i * z₂ i| ≤ R' ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul h1 h2 (abs_nonneg _) hR']
    have htri : |z₁ i ^ 2 + z₁ i * z₂ i + z₂ i ^ 2| ≤ 3 * R' ^ 2 := by
      rw [abs_le] at hprod ⊢; constructor <;> nlinarith [sq_nonneg (z₁ i), sq_nonneg (z₂ i)]
    rw [hfac, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
  have hnsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) -
      WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)‖ ^ 2 ≤ ((3 * R' ^ 2) * ‖z₁ - z₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnsq

/-- Test 1 cubic reaction–diffusion drift `σ Δ_h z + z ^ 3` (`main.tex:1058–1063`). -/
noncomputable def reactionDiffusionDrift (d : ℕ) (σ h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i ^ 3)

/-- Function-level unfolding of `reactionDiffusionDrift`. -/
theorem reactionDiffusionDrift_def (d : ℕ) (σ h : ℝ) :
    reactionDiffusionDrift d σ h =
      fun z ↦ σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i ^ 3) := by
  rfl

@[simp, grind =]
theorem reactionDiffusionDrift_apply (d : ℕ) (σ h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    reactionDiffusionDrift d σ h z =
      σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i ^ 3) := by rfl

/-- Continuity of `reactionDiffusionDrift`. -/
theorem continuous_reactionDiffusionDrift (d : ℕ) (σ h : ℝ) :
    Continuous (reactionDiffusionDrift d σ h) := by
  rw [reactionDiffusionDrift_def]
  refine ((neumannLaplacianScaled d h).continuous.const_smul σ).add ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).pow 3)

/-- Local Lipschitz regularity of `reactionDiffusionDrift` on closed balls. -/
theorem locallyLipschitz_reactionDiffusionDrift (d : ℕ) (σ h : ℝ) (R₀ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ‖reactionDiffusionDrift d σ h z₁ - reactionDiffusionDrift d σ h z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  set T_op := σ • neumannLaplacianScaled d h
  refine ⟨‖T_op‖ + 3 * max R₀ 0 ^ 2, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hsplit : reactionDiffusionDrift d σ h z₁ - reactionDiffusionDrift d σ h z₂ =
      T_op (z₁ - z₂) +
        (WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) -
          WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)) := by
    rw [map_sub]
    ext i
    simp [reactionDiffusionDrift_apply, T_op]
    ring
  rw [hsplit]
  calc ‖T_op (z₁ - z₂) +
        (WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) - WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3))‖
    _ ≤ ‖T_op (z₁ - z₂)‖ + ‖WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) -
          WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)‖ := norm_add_le _ _
    _ ≤ ‖T_op‖ * ‖z₁ - z₂‖ + (3 * max R₀ 0 ^ 2) * ‖z₁ - z₂‖ :=
        add_le_add (T_op.le_opNorm _) (norm_cubic_sub_le hz₁ hz₂)
    _ = (‖T_op‖ + 3 * max R₀ 0 ^ 2) * ‖z₁ - z₂‖ := by ring

/-- **Test 1 finite-time blow-up (`main.tex:1110`)**: for `0 < d`, `0 < T`, uniform initial data
`x = [x₀, …, x₀]` with `0 < x₀` and `1 ≤ 2 * T * x₀ ^ 2`, no uncontrolled (`u = 0`) admissible
trajectory of `reactionDiffusionDrift` exists on `[0, T]`. -/
theorem reactionDiffusion_uncontrolled_blowup_on_Icc {d m : ℕ} (hd : 0 < d)
    {σ h T x₀ : ℝ} (hx₀ : 0 < x₀) (hblow : 1 ≤ 2 * T * x₀ ^ 2)
    (g : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ¬ ∃ y : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleControlTrajOn (fun _ z ↦ reactionDiffusionDrift d σ h z) g Set.univ
        0 T (WithLp.toLp 2 (Function.const (Fin d) x₀))
        (0 : ℝ → EuclideanSpace ℝ (Fin m)) y := by
  rintro ⟨y, hy⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hx₀_sq_pos : 0 < 2 * x₀ ^ 2 := by positivity
  set δ : ℝ := min (1 / 2 : ℝ) ((x₀ / M') ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_lt_sq : δ < (x₀ / M') ^ 2 :=
    (min_le_right _ _).trans_lt (by linarith [show 0 < (x₀ / M') ^ 2 by positivity])
  set t₁ : ℝ := (1 - δ) / (2 * x₀ ^ 2)
  have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hδ_lt_one) hx₀_sq_pos
  have ht₁_le_T : t₁ ≤ T := by
    have h1 : (1 - δ) / (2 * x₀ ^ 2) ≤ 1 / (2 * x₀ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) hx₀_sq_pos.le
    have h2 : 1 / (2 * x₀ ^ 2) ≤ T := (div_le_iff₀ hx₀_sq_pos).mpr (by linarith)
    exact h1.trans h2
  let φ : ℝ → ℝ := fun s ↦ 1 - 2 * x₀ ^ 2 * s
  have hφ_pos : ∀ s ∈ Icc 0 t₁, δ ≤ φ s := fun s hs ↦ by
    have hmul : 2 * x₀ ^ 2 * s ≤ 2 * x₀ ^ 2 * t₁ :=
      mul_le_mul_of_nonneg_left hs.2 hx₀_sq_pos.le
    have ht₁_eq : 2 * x₀ ^ 2 * t₁ = 1 - δ := by
      dsimp only [t₁]; rw [mul_div_cancel₀ _ hx₀_sq_pos.ne']
    dsimp only [φ]; linarith
  let α : ℝ → ℝ := fun s ↦ x₀ * φ s ^ (-1 / 2 : ℝ)
  let onesVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.const (Fin d) (1 : ℝ))
  let y_exact : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ α s • onesVec
  have hα_deriv : ∀ s ∈ Icc 0 t₁, HasDerivAt α (α s ^ 3) s := fun s hs ↦ by
    have hφs : 0 < φ s := hδ_pos.trans_le (hφ_pos s hs)
    have hd_φ : HasDerivAt φ (-2 * x₀ ^ 2) s := by
      have h := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 * x₀ ^ 2)))
      exact h.congr_deriv (by ring)
    have hd_rpow : HasDerivAt (fun τ ↦ φ τ ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * φ s ^ ((-1 / 2 : ℝ) - 1) * (-2 * x₀ ^ 2)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hφs.ne')).comp s hd_φ
    have hcube : (φ s ^ (-1 / 2 : ℝ)) ^ 3 = φ s ^ ((-1 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_natCast (φ s ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul hφs.le]
      congr 1; norm_num
    refine (hd_rpow.const_mul x₀).congr_deriv ?_
    dsimp only [α]; rw [mul_pow, hcube]; ring
  have hα_cont : ContinuousOn α (Icc 0 t₁) :=
    continuousOn_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun s hs ↦ Or.inl (hδ_pos.trans_le (hφ_pos s hs)).ne')
  have hy_exact_cont : ContinuousOn y_exact (Icc 0 t₁) := hα_cont.smul continuousOn_const
  have hy_exact_init : y_exact 0 = WithLp.toLp 2 (Function.const (Fin d) x₀) := by
    ext i
    simp [y_exact, onesVec, α, φ]
  have hrhs_exact_int : IntegrableOn
      (fun s ↦ controlAffineRHS (fun _ z ↦ reactionDiffusionDrift d σ h z)
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)))
        s (y_exact s) ((0 : ℝ → EuclideanSpace ℝ (Fin m)) s)) (Icc 0 t₁) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    have heq : (fun s ↦ controlAffineRHS (fun _ z ↦ reactionDiffusionDrift d σ h z)
          (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)))
          s (y_exact s) ((0 : ℝ → EuclideanSpace ℝ (Fin m)) s)) =
        fun s ↦ reactionDiffusionDrift d σ h (y_exact s) := by
      ext s i; simp [controlAffineRHS_apply]
    rw [heq]
    exact (continuous_reactionDiffusionDrift d σ h).comp_continuousOn hy_exact_cont
  have hy_exact_adm : IsAdmissibleControlTrajOn (fun _ z ↦ reactionDiffusionDrift d σ h z)
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      Set.univ 0 t₁ (WithLp.toLp 2 (Function.const (Fin d) x₀))
      (0 : ℝ → EuclideanSpace ℝ (Fin m)) y_exact := by
    refine IsAdmissibleControlTrajOn.of_hasDerivAt ht₁_pos.le hy_exact_cont
      (fun _ _ ↦ mem_univ _) hy_exact_init MemLp.zero hrhs_exact_int fun s hs ↦ ?_
    have hderiv := (hα_deriv s (Ioo_subset_Icc_self hs)).smul_const onesVec
    refine hderiv.congr_deriv ?_
    have hy_eq : y_exact s = WithLp.toLp 2 (Function.const (Fin d) (α s)) := by
      ext i; simp [y_exact, onesVec]
    rw [controlAffineRHS_apply, zero_apply, add_zero, reactionDiffusionDrift_apply, hy_eq,
      neumannLaplacianScaled_const_eq_zero, smul_zero, zero_add]
    ext i; simp [onesVec]
  have hy_zero_g : IsAdmissibleControlTrajOn (fun _ z ↦ reactionDiffusionDrift d σ h z)
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)))
      Set.univ 0 t₁ (WithLp.toLp 2 (Function.const (Fin d) x₀))
      (0 : ℝ → EuclideanSpace ℝ (Fin m)) y := by
    have hr := hy.restrict_left ht₁_pos.le ht₁_le_T
    refine isAdmissibleControlTrajOn_iff.mpr ⟨hr.le, hr.continuousOn, hr.mem_domain,
      hr.memLp_control, ?_, fun t ht ↦ ?_⟩
    · simpa only [controlAffineRHS_apply, Pi.zero_apply, map_zero] using hr.integrableOn_rhs
    · simpa only [controlAffineRHS_apply, Pi.zero_apply, map_zero] using hr.eq_add_integral t ht
  have heq_on := hy_zero_g.eq_on_of_locallyLipschitz hy_exact_adm .rfl
    (fun R₀ ↦ let ⟨L, hL0, hL⟩ := locallyLipschitz_reactionDiffusionDrift d σ h R₀
      ⟨L, hL0, fun _ _ z₁ hz₁ z₂ hz₂ ↦ hL z₁ hz₁ z₂ hz₂⟩)
    (fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩)
  have heq_t₁ : y t₁ = y_exact t₁ := heq_on t₁ (right_mem_Icc.mpr ht₁_pos.le)
  have hM'_lt : M' < α t₁ := by
    have hφt₁ : φ t₁ = δ := by
      dsimp only [φ, t₁]; rw [mul_div_cancel₀ _ hx₀_sq_pos.ne']; ring
    have hsqrt_lt : Real.sqrt δ < x₀ / M' := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ x₀ / M')]
      exact Real.sqrt_lt_sqrt hδ_pos.le hδ_lt_sq
    have hα_eq : α t₁ = x₀ / Real.sqrt δ := by
      dsimp only [α]
      rw [hφt₁, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hδ_pos.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hα_eq, lt_div_iff₀ (Real.sqrt_pos.mpr hδ_pos)]
    simpa only [mul_comm] using (lt_div_iff₀ hM'_pos).mp hsqrt_lt
  have hcoord_le : α t₁ ≤ ‖y_exact t₁‖ := by
    have h0 : |y_exact t₁ ⟨0, hd⟩| ≤ ‖y_exact t₁‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y_exact t₁) ⟨0, hd⟩
    have hval : y_exact t₁ ⟨0, hd⟩ = α t₁ := by simp [y_exact, onesVec]
    rw [hval, abs_of_pos (hM'_pos.trans hM'_lt)] at h0
    exact h0
  have hy_bound : ‖y t₁‖ ≤ M' := (hM t₁ ⟨ht₁_pos.le, ht₁_le_T⟩).trans (le_max_left M 1)
  linarith [heq_t₁ ▸ hcoord_le]

/-- Specialization of `reactionDiffusion_uncontrolled_blowup_on_Icc` to the Test 1 benchmark
parameters (`σ = 1`, `T = 3 / 10`, `h = 1 / (d + 1)`, uniform `x₀ = 8 / 5 > 1.5`,
`main.tex:1056–1111`). -/
theorem reactionDiffusion_uncontrolled_blowup_test1 {d m : ℕ} (hd : 0 < d)
    (g : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ¬ ∃ y : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleControlTrajOn
        (fun _ z ↦ reactionDiffusionDrift d 1 (1 / ((d : ℝ) + 1)) z) g Set.univ
        0 (3 / 10 : ℝ) (WithLp.toLp 2 (Function.const (Fin d) (8 / 5 : ℝ)))
        (0 : ℝ → EuclideanSpace ℝ (Fin m)) y :=
  reactionDiffusion_uncontrolled_blowup_on_Icc hd (by norm_num) (by norm_num) g

/-- Remark 8 internal tensor-train bond ranks for the `d = 32` benchmarks
(`main.tex:1067, 1151`). -/
def test1InternalRanks : Fin 31 → ℕ :=
  ![3, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 3]

/-- Definitional unfolding of `test1InternalRanks`. -/
theorem test1InternalRanks_def :
    test1InternalRanks =
      ![3, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5,
        4, 3] := by rfl

@[simp, grind =]
theorem test1InternalRanks_apply (k : Fin 31) :
    test1InternalRanks k =
      (![3, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5,
        4, 3] : Fin 31 → ℕ) k := by rfl

/-- Exact Remark 8 TT parameter count (`5395` degrees of freedom in `d = 32`, `m = 5`,
`main.tex:1068`). -/
theorem ttParameterCount_test1InternalRanks :
    ttParameterCount 32 5 test1InternalRanks = 5395 := by
  rw [ttParameterCount_apply, internalRankToTTRank_def]
  decide

/-- Exact Remark 8 Monte-Carlo sample budget (`32370 = 6 * 5395`, `main.tex:1069–1071`). -/
theorem six_mul_ttParameterCount_test1InternalRanks :
    6 * ttParameterCount 32 5 test1InternalRanks = 32370 := by
  rw [ttParameterCount_test1InternalRanks]

/-- Strict curse-of-dimensionality breaking (`6 * 5395 < 5 ^ 32`, `main.tex:1071`). -/
theorem six_mul_ttParameterCount_test1InternalRanks_lt :
    6 * ttParameterCount 32 5 test1InternalRanks < 5 ^ 32 := by
  rw [six_mul_ttParameterCount_test1InternalRanks]
  norm_num

end Test1ReactionDiffusion

/-! ### 3. Test 2: Allen–Cahn Global Existence and Joint `d = 32` Instantiation -/

section Test2AllenCahn

/-- Test 2 discretized 1D Allen–Cahn drift `σ Δ_h z + (z - z ^ 3)` (`main.tex:1145`). -/
noncomputable def allenCahnDrift (d : ℕ) (σ h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i - z i ^ 3)

/-- Function-level unfolding of `allenCahnDrift`. -/
theorem allenCahnDrift_def (d : ℕ) (σ h : ℝ) :
    allenCahnDrift d σ h = fun z ↦
      σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i - z i ^ 3) := by
  rfl

@[simp, grind =]
theorem allenCahnDrift_apply (d : ℕ) (σ h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    allenCahnDrift d σ h z =
      σ • neumannLaplacianScaled d h z + WithLp.toLp 2 (fun i : Fin d ↦ z i - z i ^ 3) := by rfl

/-- Continuity of `allenCahnDrift`. -/
theorem continuous_allenCahnDrift (d : ℕ) (σ h : ℝ) : Continuous (allenCahnDrift d σ h) := by
  rw [allenCahnDrift_def]
  refine ((neumannLaplacianScaled d h).continuous.const_smul σ).add ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).sub
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).pow 3))

/-- Local Lipschitz regularity of `allenCahnDrift` on closed balls. -/
theorem locallyLipschitz_allenCahnDrift (d : ℕ) (σ h : ℝ) (R₀ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        ‖allenCahnDrift d σ h z₁ - allenCahnDrift d σ h z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  set T_op :=
    σ • neumannLaplacianScaled d h + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  refine ⟨‖T_op‖ + 3 * max R₀ 0 ^ 2, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hsplit : allenCahnDrift d σ h z₁ - allenCahnDrift d σ h z₂ =
      T_op (z₁ - z₂) -
        (WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) -
          WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)) := by
    rw [map_sub]
    ext i
    simp [allenCahnDrift_apply, T_op]
    ring
  rw [hsplit]
  calc ‖T_op (z₁ - z₂) -
        (WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) - WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3))‖
    _ ≤ ‖T_op (z₁ - z₂)‖ + ‖WithLp.toLp 2 (fun i : Fin d ↦ z₁ i ^ 3) -
          WithLp.toLp 2 (fun i : Fin d ↦ z₂ i ^ 3)‖ := norm_sub_le _ _
    _ ≤ ‖T_op‖ * ‖z₁ - z₂‖ + (3 * max R₀ 0 ^ 2) * ‖z₁ - z₂‖ :=
        add_le_add (T_op.le_opNorm _) (norm_cubic_sub_le hz₁ hz₂)
    _ = (‖T_op‖ + 3 * max R₀ 0 ^ 2) * ‖z₁ - z₂‖ := by ring

/-- One-sided dissipative growth `⟪z, allenCahnDrift d σ h z⟫_ℝ ≤ 1 * (1 + ‖z‖ ^ 2)` for
`0 ≤ σ`. -/
theorem dissipative_allenCahnDrift {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, allenCahnDrift d σ h z⟫_ℝ ≤ 1 * (1 + ‖z‖ ^ 2) := by
  rw [allenCahnDrift_apply, inner_add_right, real_inner_smul_right]
  have hdiff : σ * ⟪z, neumannLaplacianScaled d h z⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hσ (inner_neumannLaplacianScaled_nonpos d h z)
  have hreac : ⟪z, WithLp.toLp 2 (fun i : Fin d ↦ z i - z i ^ 3)⟫_ℝ ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z i ^ 2)]
  linarith

/-- Global Carathéodory trajectory existence for the discretized Allen–Cahn control system in any
dimension `d` and actuator matrix `G` (`0 ≤ σ`, `0 < h`). -/
theorem exists_admissibleControlTrajOn_allenCahn {d m : ℕ} {σ h t₀ t₁ : ℝ}
    (hσ : 0 ≤ σ) (_hh : 0 < h) (ht : t₀ ≤ t₁) (x : EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁)))
    (G : Matrix (Fin d) (Fin m) ℝ) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleControlTrajOn (fun _ z ↦ allenCahnDrift d σ h z)
        (fun _ _ ↦ actuatorControlOp G) Set.univ t₀ t₁ x u y := by
  refine exists_admissibleControlTrajOn_univ_of_dissipative (C_f := 1)
    (C_g := ‖actuatorControlOp G‖) ht x ((continuous_allenCahnDrift d σ h).comp continuous_snd)
    continuous_const ?_ ?_ ?_ ?_ hu
  · intro R₀
    obtain ⟨L, hL0, hL⟩ := locallyLipschitz_allenCahnDrift d σ h R₀
    exact ⟨L, hL0, fun _ _ z₁ hz₁ z₂ hz₂ ↦ hL z₁ hz₁ z₂ hz₂⟩
  · exact fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩
  · exact fun _ _ z ↦ dissipative_allenCahnDrift hσ h z
  · exact fun _ _ _ ↦ le_rfl

/-- **Test 2 (`d = 32`, `σ = 1 / 5`, `h = 1 / 33`, `T = 3 / 10`) joint instantiation**:
combines (a) Bellman DPP, (b) HJB viscosity solution existence for `optimalValueFun`,
(c) equidistant backward regression error propagation on `Set.univ`, and (d) Remark 8 tensor-train
parameter compression `< 5 ^ 32`. -/
theorem allenCahn_d32_joint_bellman_viscosity_error_instantiation {m L : ℕ}
    {cTerm τ δ : ℝ} (hcTerm : 0 ≤ cTerm) (hτ : 0 ≤ τ) (hLτ : (L : ℝ) * τ = (3 / 10 : ℝ))
    (G : Matrix (Fin 32) (Fin m) ℝ)
    (vHat : Fin (L + 1) → EuclideanSpace ℝ (Fin 32) → ℝ)
    (hvL : ∀ x, vHat (Fin.last L) x = benchmarkTerminalCost 32 cTerm x)
    (hstep : ∀ (k : Fin L) (x : EuclideanSpace ℝ (Fin 32)),
      |localBellmanValue (fun _ z ↦ allenCahnDrift 32 (1 / 5) (1 / 33) z)
          (fun _ _ ↦ actuatorControlOp G) Set.univ (fun _ z ↦ benchmarkStateCost 32 z)
          (fun _ ↦ benchmarkControlWeight m) (vHat k.succ) ((k.castSucc : ℝ) * τ)
          ((k.succ : ℝ) * τ) x - vHat k.castSucc x| ≤ δ) :
    let f : ℝ → EuclideanSpace ℝ (Fin 32) → EuclideanSpace ℝ (Fin 32) :=
      fun _ z ↦ allenCahnDrift 32 (1 / 5) (1 / 33) z
    let g : ℝ → EuclideanSpace ℝ (Fin 32) →
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 32)) :=
      fun _ _ ↦ actuatorControlOp G
    let c : ℝ → EuclideanSpace ℝ (Fin 32) → ℝ := fun _ z ↦ benchmarkStateCost 32 z
    let R : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      fun _ ↦ benchmarkControlWeight m
    let c_T : EuclideanSpace ℝ (Fin 32) → ℝ := benchmarkTerminalCost 32 cTerm
    (∀ {t₀ t₁ : ℝ} (x : EuclideanSpace ℝ (Fin 32)),
      0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ (3 / 10 : ℝ) →
        optimalValueFun f g Set.univ c R c_T (3 / 10 : ℝ) t₀ x =
          localBellmanValue f g Set.univ c R
            (optimalValueFun f g Set.univ c R c_T (3 / 10 : ℝ) t₁) t₀ t₁ x) ∧
    IsTerminalHJBViscositySolution f g c R c_T (3 / 10 : ℝ)
      (optimalValueFun f g Set.univ c R c_T (3 / 10 : ℝ)) ∧
    (∀ (l : ℕ), l ≤ L → ∀ x : EuclideanSpace ℝ (Fin 32),
      |vHat ⟨L - l, by omega⟩ x -
        optimalValueFun f g Set.univ c R c_T (3 / 10 : ℝ) ((3 / 10 : ℝ) - (l : ℝ) * τ) x| ≤
        (l : ℝ) * δ) ∧
    (ttParameterCount 32 5 test1InternalRanks = 5395 ∧
      ttParameterCount 32 5 test1InternalRanks < 5 ^ 32) := by
  intro f g c R c_T
  have hf_cont : Continuous (Function.uncurry f) :=
    (continuous_allenCahnDrift 32 (1 / 5) (1 / 33)).comp continuous_snd
  have hg_cont : Continuous (Function.uncurry g) := continuous_const
  have hlip_f : ∀ R₀ : ℝ, ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ),
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
          ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖ := fun R₀ ↦
    let ⟨L_f, hL0, hL⟩ := locallyLipschitz_allenCahnDrift 32 (1 / 5) (1 / 33) R₀
    ⟨L_f, hL0, fun _ _ z₁ hz₁ z₂ hz₂ ↦ hL z₁ hz₁ z₂ hz₂⟩
  have hlip_g : ∀ R₀ : ℝ, ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ),
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
          ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖ :=
    fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by dsimp only [g]; simp⟩
  have hdiss_f : ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ), ∀ z : EuclideanSpace ℝ (Fin 32),
      ⟪z, f t z⟫_ℝ ≤ 1 * (1 + ‖z‖ ^ 2) := fun _ _ z ↦
    dissipative_allenCahnDrift (by norm_num) (1 / 33) z
  have hg_lin : ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ), ∀ z : EuclideanSpace ℝ (Fin 32),
      ‖g t z‖ ≤ ‖actuatorControlOp G‖ * (1 + ‖z‖) := fun _ _ z ↦ by
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    nlinarith [norm_nonneg (actuatorControlOp G)]
  have hc_cont : Continuous (Function.uncurry c) := (continuous_norm.pow 2).comp continuous_snd
  have hR_cont : Continuous R := continuous_const
  have hlip_c : ∀ R₀ : ℝ, ∃ L_c : ℝ, 0 ≤ L_c ∧ ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ),
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
          |c t z₁ - c t z₂| ≤ L_c * ‖z₁ - z₂‖ := fun R₀ ↦
    let ⟨L_c, hL0, hL⟩ := locallyLipschitz_benchmarkStateCost 32 R₀
    ⟨L_c, hL0, fun _ _ z₁ hz₁ z₂ hz₂ ↦ hL z₁ hz₁ z₂ hz₂⟩
  have hlip_cT : ∀ R₀ : ℝ, ∃ L_T : ℝ, 0 ≤ L_T ∧
      ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 32)) R₀,
          |c_T z₁ - c_T z₂| ≤ L_T * ‖z₁ - z₂‖ :=
    locallyLipschitz_benchmarkTerminalCost 32 cTerm
  have hc_nn : ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ), ∀ z, 0 ≤ c t z := fun _ _ z ↦
    benchmarkStateCost_nonneg 32 z
  have hR_coerc : ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ), ∀ u,
      (1 / 10 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ := fun _ _ u ↦
    benchmarkControlWeight_coercive m u
  have hR_psd : ∀ t ∈ Icc (0 : ℝ) (3 / 10 : ℝ), ∀ u, 0 ≤ ⟪u, R t u⟫_ℝ := fun _ _ u ↦
    benchmarkControlWeight_posSemidef m u
  have hcT_nn : ∀ z, 0 ≤ c_T z := fun z ↦ benchmarkTerminalCost_nonneg hcTerm z
  have hcT_bdd : BddBelow (range c_T) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₀ t₁ x h0t₀ ht₀₁ ht₁T
    exact optimalValueFun_eq_localBellmanValue_univ_of_dissipative_linear_control
      ht₀₁ ht₁T x hf_cont hg_cont
      (fun R₀ ↦ let ⟨L_f, hL0, hL⟩ := hlip_f R₀
        ⟨L_f, hL0, fun t ht ↦ hL t ⟨h0t₀.trans ht.1, ht.2⟩⟩)
      (fun R₀ ↦ let ⟨L_g, hL0, hL⟩ := hlip_g R₀
        ⟨L_g, hL0, fun t ht ↦ hL t ⟨h0t₀.trans ht.1, ht.2⟩⟩)
      (fun t ht ↦ hdiss_f t ⟨h0t₀.trans ht.1, ht.2⟩)
      (fun t ht ↦ hg_lin t ⟨h0t₀.trans ht.1, ht.2⟩) hc_cont hR_cont
      (fun t ht ↦ hc_nn t ⟨h0t₀.trans ht.1, ht.2⟩)
      (fun t ht ↦ hR_psd t ⟨h0t₀.trans ht.1, ht.2⟩) hcT_bdd
  · exact isTerminalHJBViscositySolution_optimalValueFun hf_cont hg_cont hlip_f hlip_g hdiss_f
      hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn (by norm_num) hR_coerc hcT_nn
  · intro l hl x
    exact abs_sub_optimalValueFun_equidistant_le hτ hLτ hc_cont.continuousOn hR_cont.continuousOn
      (fun s hs z _ ↦ hc_nn s hs z) hR_psd (by simpa only [image_univ] using hcT_bdd)
      (fun a b _ hab _ z _ ↦ ⟨0, exists_admissibleControlTrajOn_allenCahn (by norm_num)
        (by norm_num) hab z MemLp.zero G⟩)
      (fun z _ ↦ hvL z) (fun k z _ ↦ hstep k z) l hl x (mem_univ x)
  · refine ⟨ttParameterCount_test1InternalRanks, ?_⟩
    rw [ttParameterCount_test1InternalRanks]
    norm_num

end Test2AllenCahn

/-! ### 4. LQR Linearization Around `0` and Continuous Algebraic Riccati Baseline -/

section LQRLinearizationAndCARE

/-- Linearization matrix `-(σ * h⁻¹ ^ 2) • L_d + I` of `allenCahnDrift` at `0`
(`main.tex:1043–1044`). -/
noncomputable def allenCahnLinearMatrix (d : ℕ) (σ h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (-(σ * h⁻¹ ^ 2) : ℝ) • Matrix.neumannLaplacian1D d + 1

/-- Definitional unfolding of `allenCahnLinearMatrix`. -/
theorem allenCahnLinearMatrix_def (d : ℕ) (σ h : ℝ) :
    allenCahnLinearMatrix d σ h =
      (-(σ * h⁻¹ ^ 2) : ℝ) • Matrix.neumannLaplacian1D d + 1 := by rfl

@[simp, grind =]
theorem allenCahnLinearMatrix_apply (d : ℕ) (σ h : ℝ) (i j : Fin d) :
    allenCahnLinearMatrix d σ h i j =
      ((-(σ * h⁻¹ ^ 2) : ℝ) • Matrix.neumannLaplacian1D d + 1) i j := by rfl

/-- Exact Fréchet derivative of `allenCahnDrift d σ h` at `0` equals
`(allenCahnLinearMatrix d σ h).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_allenCahnDrift_zero (d : ℕ) (σ h : ℝ) :
    HasFDerivAt (allenCahnDrift d σ h)
      ((allenCahnLinearMatrix d σ h).toEuclideanLin.toContinuousLinearMap) 0 := by
  let L_op : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (allenCahnLinearMatrix d σ h).toEuclideanLin.toContinuousLinearMap
  have hcubic : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin d ↦ -(z i ^ 3)))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hball : ∀ᶠ w : EuclideanSpace ℝ (Fin d) in 𝓝 0,
        ‖w‖ ≤ Real.sqrt (ε / (Real.sqrt d + 1)) := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
        (Real.sqrt_pos.mpr (by positivity : 0 < ε / (Real.sqrt d + 1)))] with w hw
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    filter_upwards [hball] with w hw
    have h0 :
        (WithLp.toLp 2 (fun i : Fin d ↦ -(WithLp.ofLp (0 : EuclideanSpace ℝ (Fin d)) i ^ 3))) =
          0 := by
      ext i; simp
    simp only [zero_add, h0, sub_zero, zero_apply]
    have hnorm_le : ‖WithLp.toLp 2 (fun i : Fin d ↦ -(w i ^ 3))‖ ≤ Real.sqrt d * ‖w‖ ^ 3 := by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ -(w i ^ 3))‖ ^ 2 ≤
          (Real.sqrt d * ‖w‖ ^ 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ i : Fin d, ‖-(w i ^ 3)‖ ^ 2
          _ ≤ ∑ _ : Fin d, ‖w‖ ^ 6 := Finset.sum_le_sum fun i _ ↦ by
              have hwi : |w i| ≤ ‖w‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w i
              rw [Real.norm_eq_abs, abs_neg, abs_pow, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg _) hwi 6
          _ = (d : ℝ) * (‖w‖ ^ 3) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hw_sq : ‖w‖ ^ 2 ≤ ε / (Real.sqrt d + 1) := by
      calc ‖w‖ ^ 2 ≤ Real.sqrt (ε / (Real.sqrt d + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = ε / (Real.sqrt d + 1) := Real.sq_sqrt (by positivity)
    calc ‖WithLp.toLp 2 (fun i : Fin d ↦ -(w i ^ 3))‖
      _ ≤ Real.sqrt d * ‖w‖ ^ 3 := hnorm_le
      _ = (Real.sqrt d * ‖w‖ ^ 2) * ‖w‖ := by ring
      _ ≤ (Real.sqrt d * (ε / (Real.sqrt d + 1))) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_sq (Real.sqrt_nonneg d)) (norm_nonneg w)
      _ ≤ ε * ‖w‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hε, Real.sqrt_nonneg d]
  have heq : allenCahnDrift d σ h =
      ⇑L_op + fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i : Fin d ↦ -(z i ^ 3)) := by
    ext z i
    have hL : L_op z = WithLp.toLp 2 (allenCahnLinearMatrix d σ h *ᵥ z.ofLp) :=
      Matrix.toLpLin_apply 2 2 (allenCahnLinearMatrix d σ h) z
    rw [Pi.add_apply, allenCahnDrift_apply, PiLp.add_apply, PiLp.add_apply, hL,
      allenCahnLinearMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      neumannLaplacianScaled_apply]
    simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  simpa only [add_zero] using L_op.hasFDerivAt.add hcubic

/-- **LQR CARE uniqueness, finite-horizon cost identity, and feedback optimality** for the
linearized Allen–Cahn system `A = allenCahnLinearMatrix d σ h` with Section 7 weights `Q = I`,
`R_mat = 0.1 • I`. -/
theorem lqr_care_uniqueness_and_cost {d m : ℕ} {σ h : ℝ}
    (G : Matrix (Fin d) (Fin m) ℝ) {P₁ P₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : Matrix.IsStabilizingCARE (allenCahnLinearMatrix d σ h) G
      ((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 1 P₁)
    (h₂ : Matrix.IsStabilizingCARE (allenCahnLinearMatrix d σ h) G
      ((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 1 P₂) :
    P₁ = P₂ ∧
      (∀ z : Fin d → ℝ,
        Matrix.quadAffineMinimizer G ((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
            ((2 : ℝ) • (P₁ *ᵥ z)) =
          -(Matrix.careGain G ((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) P₁ *ᵥ z)) ∧
      (∀ {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {T : ℝ},
        (∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt x (allenCahnLinearMatrix d σ h *ᵥ x t + G *ᵥ u t) t) →
        IntervalIntegrable
          (fun t ↦ x t ⬝ᵥ x t +
            u t ⬝ᵥ (((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u t)) volume 0 T →
        IntervalIntegrable
          (fun t ↦ (u t + Matrix.careGain G ((1 / 10 : ℝ) • 1) P₁ *ᵥ x t) ⬝ᵥ
            (((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
              (u t + Matrix.careGain G ((1 / 10 : ℝ) • 1) P₁ *ᵥ x t))) volume 0 T →
        (∫ t in (0 : ℝ)..T,
          (x t ⬝ᵥ x t + u t ⬝ᵥ (((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u t))) =
          x 0 ⬝ᵥ (P₁ *ᵥ x 0) - x T ⬝ᵥ (P₁ *ᵥ x T) +
            ∫ t in (0 : ℝ)..T, (u t + Matrix.careGain G ((1 / 10 : ℝ) • 1) P₁ *ᵥ x t) ⬝ᵥ
              (((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
                (u t + Matrix.careGain G ((1 / 10 : ℝ) • 1) P₁ *ᵥ x t))) := by
  let R_mat : Matrix (Fin m) (Fin m) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hR_symm : R_mat.IsSymm := Matrix.isSymm_one.smul (1 / 10 : ℝ)
  have hR_posDef : R_mat.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨Matrix.eq_of_isStabilizingCARE hR_symm h₁ h₂,
    fun z ↦ Matrix.quadAffineMinimizer_two_smul_mulVec G R_mat P₁ z, ?_⟩
  intro x u T hx hint_stage hint_res
  simpa only [Matrix.one_mulVec] using
    Matrix.integral_stageCost_eq_of_isContinuousARE h₁.1 hR_posDef hx
      (by simpa only [Matrix.one_mulVec] using hint_stage) hint_res

private lemma inv_tenth_one {m : ℕ} :
    ((1 / 10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      (10 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  norm_num

/-- Concrete `d = 1, m = 1` scalar stabilizing CARE witness for the linearized Allen–Cahn system
(`σ = 1 / 5`, `h = 1`, `G = 1`, `Q = 1`, `R_mat = (1 / 10) • 1`, `P = ((1 + √11) / 10) • 1`). -/
theorem exists_allenCahn_lqr_stabilizingCARE_fin_one :
    Matrix.IsStabilizingCARE (allenCahnLinearMatrix 1 (1 / 5) 1)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ((1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (((1 + Real.sqrt 11) / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  set p₀ : ℝ := (1 + Real.sqrt 11) / 10
  have hp₀_eq : 2 * p₀ - 10 * p₀ ^ 2 + 1 = 0 := by
    dsimp only [p₀]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
  have hA : allenCahnLinearMatrix 1 (1 / 5) 1 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [allenCahnLinearMatrix_apply, Matrix.neumannLaplacian1D_apply]
  rw [hA]
  refine ⟨⟨Matrix.isSymm_one.smul p₀, ?_⟩, ?_⟩
  · rw [Matrix.careResidual_def, inv_tenth_one, Matrix.transpose_one]
    ext i j; fin_cases i; fin_cases j; simp; linarith [hp₀_eq]
  · have hcl : Matrix.careClosedLoop (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (p₀ • 1) =
        (-Real.sqrt 11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, inv_tenth_one, Matrix.transpose_one]
      ext i j; fin_cases i; fin_cases j
      simp [p₀]
    rw [hcl, Matrix.isHurwitzStable_smul_one_iff]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))

/-- **Nontrivial `d = 2, m = 2` LQR stabilizing CARE witness**: with `σ = 1 / 5`, `h = 1`,
`Matrix.neumannLaplacian1D 2 ≠ 0`, `G = 1`, `Q = 1`, `R_mat = (1 / 10) • 1`, the exact spectral
solution `P = ((1 + √11) / 10) • U₀ + ((3 + √259) / 50) • U₁` solves `Matrix.IsStabilizingCARE`
with closed-loop eigenvalues `-√11` and `-√259 / 5`. -/
theorem exists_allenCahn_lqr_stabilizingCARE_fin_two :
    Matrix.neumannLaplacian1D 2 ≠ 0 ∧
      HasFDerivAt (allenCahnDrift 2 (1 / 5) 1)
        ((allenCahnLinearMatrix 2 (1 / 5) 1).toEuclideanLin.toContinuousLinearMap) 0 ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.IsStabilizingCARE (allenCahnLinearMatrix 2 (1 / 5) 1)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P ∧
        P = ((1 + Real.sqrt 11) / 10) • !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] +
          ((3 + Real.sqrt 259) / 50) • !![(1 / 2 : ℝ), -1 / 2; -1 / 2, 1 / 2] ∧
        (Matrix.careClosedLoop (allenCahnLinearMatrix 2 (1 / 5) 1)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P).trace =
            -(Real.sqrt 11 + Real.sqrt 259 / 5) ∧
        (Matrix.careClosedLoop (allenCahnLinearMatrix 2 (1 / 5) 1)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P).det =
            Real.sqrt 11 * Real.sqrt 259 / 5 := by
  have hL_ne : Matrix.neumannLaplacian1D 2 ≠ 0 := by
    intro h0
    have h00 := congr_fun₂ h0 0 0
    simp [Matrix.neumannLaplacian1D_apply] at h00
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), -1 / 2; -1 / 2, 1 / 2]
  have hU₀_symm : U₀ᵀ = U₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
  have hU₁_symm : U₁ᵀ = U₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [U₁]
  have hU₀_sq : U₀ * U₀ = U₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU₁_sq : U₁ * U₁ = U₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU₀₁ : U₀ * U₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, U₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU₁₀ : U₁ * U₀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, U₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU_sum : U₀ + U₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, U₁] <;> norm_num
  set p₀ : ℝ := (1 + Real.sqrt 11) / 10
  set p₁ : ℝ := (3 + Real.sqrt 259) / 50
  let P : Matrix (Fin 2) (Fin 2) ℝ := p₀ • U₀ + p₁ • U₁
  have hp₀_eq : 2 * p₀ - 10 * p₀ ^ 2 + 1 = 0 := by
    dsimp only [p₀]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
  have hp₁_eq : (6 / 5 : ℝ) * p₁ - 10 * p₁ ^ 2 + 1 = 0 := by
    dsimp only [p₁]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 259)]
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      hU₀_symm, hU₁_symm]
  have hA_eq : allenCahnLinearMatrix 2 (1 / 5) 1 = U₀ + (3 / 5 : ℝ) • U₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [allenCahnLinearMatrix_apply, Matrix.neumannLaplacian1D_apply, U₀, U₁] <;> norm_num
  have hres : Matrix.careResidual (allenCahnLinearMatrix 2 (1 / 5) 1)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
      (1 : Matrix (Fin 2) (Fin 2) ℝ) P = 0 := by
    have hAT : (U₀ + (3 / 5 : ℝ) • U₁)ᵀ = U₀ + (3 / 5 : ℝ) • U₁ := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, hU₀_symm, hU₁_symm]
    have hAP : (U₀ + (3 / 5 : ℝ) • U₁) * P = p₀ • U₀ + ((3 / 5 : ℝ) * p₁) • U₁ := by
      simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hU₀_sq, hU₁_sq, hU₀₁,
        hU₁₀, smul_zero, add_zero, zero_add, smul_smul]
      rw [mul_comm p₁]
    have hPA : P * (U₀ + (3 / 5 : ℝ) • U₁) = p₀ • U₀ + ((3 / 5 : ℝ) * p₁) • U₁ := by
      simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hU₀_sq, hU₁_sq, hU₀₁,
        hU₁₀, smul_zero, add_zero, zero_add, smul_smul]
    have hPP : P * ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P =
        (10 * p₀ ^ 2) • U₀ + (10 * p₁ ^ 2) • U₁ := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      simp only [P, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hU₀_sq, hU₁_sq, hU₀₁,
        hU₁₀, smul_zero, add_zero, zero_add, smul_smul, smul_add,
        show (10 : ℝ) * (p₀ * p₀) = 10 * p₀ ^ 2 by ring,
        show (10 : ℝ) * (p₁ * p₁) = 10 * p₁ ^ 2 by ring]
    have hcomb : (p₀ • U₀ + ((3 / 5 : ℝ) * p₁) • U₁) + (p₀ • U₀ + ((3 / 5 : ℝ) * p₁) • U₁) -
        ((10 * p₀ ^ 2) • U₀ + (10 * p₁ ^ 2) • U₁) + (U₀ + U₁) =
        (2 * p₀ - 10 * p₀ ^ 2 + 1) • U₀ + ((6 / 5 : ℝ) * p₁ - 10 * p₁ ^ 2 + 1) • U₁ := by
      module
    rw [Matrix.careResidual_def, inv_tenth_one, hA_eq, hAT, hAP, hPA]
    simp only [Matrix.transpose_one, Matrix.mul_one]
    rw [hPP, ← hU_sum, hcomb, hp₀_eq, hp₁_eq, zero_smul, zero_smul, zero_add]
  let A_cl := Matrix.careClosedLoop (allenCahnLinearMatrix 2 (1 / 5) 1)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) P
  have hcl_eq : A_cl = (-Real.sqrt 11) • U₀ + (-Real.sqrt 259 / 5) • U₁ := by
    have hlam₀ : 1 - 10 * p₀ = -Real.sqrt 11 := by dsimp only [p₀]; ring
    have hlam₁ : (3 / 5 : ℝ) - 10 * p₁ = -Real.sqrt 259 / 5 := by dsimp only [p₁]; ring
    dsimp only [A_cl]
    rw [Matrix.careClosedLoop_def, Matrix.careGain_def, inv_tenth_one, Matrix.transpose_one,
      hA_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul]
    rw [← hlam₀, ← hlam₁]
    dsimp only [P]
    module
  have htrace : A_cl.trace = -(Real.sqrt 11 + Real.sqrt 259 / 5) := by
    rw [hcl_eq, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, U₀, U₁]
    ring
  have hdet : A_cl.det = Real.sqrt 11 * Real.sqrt 259 / 5 := by
    rw [hcl_eq, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, U₀, U₁]
    ring
  have hsqrt11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt259 : 0 < Real.sqrt 259 := Real.sqrt_pos.mpr (by norm_num)
  have hstab : A_cl.IsHurwitzStable :=
    (Matrix.isHurwitzStable_fin_two_iff A_cl).mpr
      ⟨by rw [htrace]; linarith [hsqrt11, hsqrt259], by rw [hdet]; positivity⟩
  exact ⟨hL_ne, hasFDerivAt_allenCahnDrift_zero 2 (1 / 5) 1,
    P, ⟨⟨hP_symm, hres⟩, hstab⟩, rfl, htrace, hdet⟩

end LQRLinearizationAndCARE

end Papers.arxiv_2104_06108
