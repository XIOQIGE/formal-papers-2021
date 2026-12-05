module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Papers.arxiv_2111_14090.LocalEvolution

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Two-Level Weighted Operator-Difference Scheme, Unconditional Stability, and Schur Realization

Formalization under standard Lean axioms of Section 4 of Petr N. Vabishchevich, *"Numerical
solution of the heat conduction problem with memory"* (`arXiv:2111.14090v1`), over an arbitrary real
inner product / Hilbert space `H` (requiring completeness only where operator inversion and
executable rollout are constructed, with zero finite-dimensionality restriction on stability or
unique solvability).

## Main declarations

* `Papers.arxiv_2111_14090.timeGridNode`, `Papers.arxiv_2111_14090.weightedTimeNode`,
  `Papers.arxiv_2111_14090.weightedState`: uniform grid nodes $t^n = n\tau$, shifted nodes
  $t^{n+\sigma}$, and $\sigma$-weighted states $u^{n+\sigma}$, with bridges to
  `NumericalAnalysis.thetaTime` and `NumericalAnalysis.thetaWeight`, midpoint-increment identity,
  inner-product and $A$-deformed inner-product lower bounds for $\sigma \ge 1/2$, and norm bound
  $\|u^{n+\sigma}\| \le \sigma (\|u^{n+1}\| + \|u^n\|)$.
* `Papers.arxiv_2111_14090.sampledForcing`, `Papers.arxiv_2111_14090.IsTwoLevelStep`,
  `Papers.arxiv_2111_14090.IsTwoLevelSchemeSolution`: sampled forcing $\varphi^{n+\sigma} =
  f(t^{n+\sigma})$, single-step operator-difference relation, and full discrete trajectories.
* `Papers.arxiv_2111_14090.twoLevelStep_energy_identity`,
  `Papers.arxiv_2111_14090.twoLevelStep_inner_le`,
  `Papers.arxiv_2111_14090.twoLevelStep_memoryEnergyNormSq_sub_le`,
  `Papers.arxiv_2111_14090.twoLevelStep_memoryEnergyNorm_le`,
  `Papers.arxiv_2111_14090.twoLevel_scheme_unconditional_stability`,
  `Papers.arxiv_2111_14090.norm_twoLevel_le`,
  `Papers.arxiv_2111_14090.twoLevel_scheme_homogeneous_stability`: discrete energy balance,
  difference bounds, and unconditional stability in $\|y^{n+1}\|_*$ over `Finset.range (n + 1)`.
* `Papers.arxiv_2111_14090.printed_twoLevel_bound_false_on_dirichlet1D`,
  `Papers.arxiv_2111_14090.twoLevel_explicit_unstable_of_sigma_lt_half`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` with `Matrix.dirichletLaplacian1D 2 (1 / 3)` satisfying all standing
  assumptions where the `Finset.Icc 1 n` sum fails at `n = 0` and `n = 1`, and instability for every
  $\sigma \in [0, 1/2)$.
* `Papers.arxiv_2111_14090.auxHistoryCarry`, `Papers.arxiv_2111_14090.auxHistoryUpdate`,
  `Papers.arxiv_2111_14090.schurCoeffI`, `Papers.arxiv_2111_14090.schurCoeffA`,
  `Papers.arxiv_2111_14090.schurStepRHS`, `Papers.arxiv_2111_14090.schurStepOp`,
  `Papers.arxiv_2111_14090.isTwoLevelStep_iff_schur`,
  `Papers.arxiv_2111_14090.isStrictlyPositive_schurStepOp`,
  `Papers.arxiv_2111_14090.twoLevelRollout`,
  `Papers.arxiv_2111_14090.existsUnique_twoLevelSchemeSolution`: Schur-complement elimination,
  equivalence with $B u^{n+1} = \chi^n$, strict positivity of $B = b_I I + \sigma\tau b_A A$,
  executable rollout, and global unique solvability.

## Source correspondence

* Section 4 (`\label{s:4}`, `arxiv.tex` lines 278--393):
  * Grid and weights (`arxiv.tex` lines 280--288, 336, 340, 348): `timeGridNode`,
    `weightedTimeNode`, `weightedState`, `weightedTimeNode_eq_thetaTime`,
    `weightedState_eq_thetaWeight`, `two_nsmul_weightedState`, `two_smul_weightedState`,
    `inner_sub_weightedState_ge`, `inner_map_sub_weightedState_ge`, `norm_weightedState_le_mul_add`.
  * Equations `\label{4.1}`--`\label{4.4}` (`arxiv.tex` lines 289--311): `sampledForcing`,
    `IsTwoLevelStep`, `IsTwoLevelSchemeSolution`.
  * Theorem 2 `\label{t-2}` and Equations `\label{4.5}`--`\label{4.7}` (`arxiv.tex` lines 313--355):
    `twoLevelStep_energy_identity`, `twoLevelStep_inner_le`,
    `twoLevelStep_memoryEnergyNormSq_sub_le`, `twoLevelStep_memoryEnergyNorm_le`,
    `twoLevel_scheme_unconditional_stability`, `printed_twoLevel_bound_false_on_dirichlet1D`,
    `twoLevel_explicit_unstable_of_sigma_lt_half`.
  * Equations `\label{4.8}`--`\label{4.10}` (`arxiv.tex` lines 357--393): `auxHistoryCarry`,
    `auxHistoryUpdate`, `schurCoeffI`, `schurCoeffA`, `schurStepRHS`, `schurStepRHS_eq_op_form`,
    `schurStepOp`, `isTwoLevelStep_iff_schur`, `isStrictlyPositive_schurStepOp`, `twoLevelNextStep`,
    `twoLevelRollout`, `isTwoLevelSchemeSolution_twoLevelRollout`,
    `existsUnique_twoLevelSchemeSolution`.

## Formalization Notes

* Statement discrepancy in the lower summation index of Equation `(4.5)` in Theorem 2
  (`\label{t-2}`, `arXiv:2111.14090v1`, `arxiv.tex` lines 315--318): the printed right-hand side
  writes $\|u_0\| + 2\sigma \sum_{k=1}^{n} \tau \|\varphi^{k+\sigma}\|$, omitting the $k = 0$
  forcing term when telescoping $\|y^{k+1}\|_* \le \|y^k\|_* + 2\sigma\tau \|\varphi^{k+\sigma}\|$
  (`arxiv.tex` line 352) from $k = 0$ to $k = n$ with $\|y^0\|_* = \|u_0\|$. The sharp repaired
  bound sums over $k \in \{0, \dots, n\}$ (`Finset.range (n + 1)`), proved in
  `twoLevel_scheme_unconditional_stability`, and `printed_twoLevel_bound_false_on_dirichlet1D`
  refutes the `Finset.Icc 1 n` formula at both $n = 0$ and $n = 1$ under all standing assumptions.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2111_14090

/-! ### 1. Uniform Time Grid and $\sigma$-Weighted Averages -/

section TimeGridAndWeights

/-- Uniform time-grid node `t^n = n τ` at step `n : ℕ` with time step `τ : ℝ`. -/
def timeGridNode (τ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * τ

theorem timeGridNode_def (τ : ℝ) (n : ℕ) : timeGridNode τ n = (n : ℝ) * τ := rfl
@[simp, grind =] theorem timeGridNode_zero (τ : ℝ) : timeGridNode τ 0 = 0 := by
  simp [timeGridNode_def]
@[simp, grind =] theorem timeGridNode_one (τ : ℝ) : timeGridNode τ 1 = τ := by
  simp [timeGridNode_def]

theorem timeGridNode_succ (τ : ℝ) (n : ℕ) : timeGridNode τ (n + 1) = timeGridNode τ n + τ := by
  rw [timeGridNode_def, timeGridNode_def, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =] theorem timeGridNode_sub_prev (τ : ℝ) (n : ℕ) :
    timeGridNode τ (n + 1) - timeGridNode τ n = τ := by rw [timeGridNode_succ]; ring

theorem timeGridNode_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) : 0 ≤ timeGridNode τ n :=
  mul_nonneg (Nat.cast_nonneg n) hτ

theorem strictMono_timeGridNode {τ : ℝ} (hτ : 0 < τ) : StrictMono (timeGridNode τ) :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hτ

/-- Weighted intermediate time node `t^{n+σ} = σ * t^{n+1} + (1 - σ) * t^n`. -/
def weightedTimeNode (τ σ : ℝ) (n : ℕ) : ℝ :=
  σ * timeGridNode τ (n + 1) + (1 - σ) * timeGridNode τ n

theorem weightedTimeNode_def (τ σ : ℝ) (n : ℕ) :
    weightedTimeNode τ σ n = σ * timeGridNode τ (n + 1) + (1 - σ) * timeGridNode τ n := rfl

theorem weightedTimeNode_eq_add (τ σ : ℝ) (n : ℕ) :
    weightedTimeNode τ σ n = timeGridNode τ n + σ * τ := by
  rw [weightedTimeNode_def, timeGridNode_succ]; ring

theorem weightedTimeNode_eq_mul (τ σ : ℝ) (n : ℕ) :
    weightedTimeNode τ σ n = ((n : ℝ) + σ) * τ := by
  rw [weightedTimeNode_eq_add, timeGridNode_def]; ring

@[simp, grind =] theorem weightedTimeNode_zero_weight (τ : ℝ) (n : ℕ) :
    weightedTimeNode τ 0 n = timeGridNode τ n := by rw [weightedTimeNode_def]; ring
@[simp, grind =] theorem weightedTimeNode_one_weight (τ : ℝ) (n : ℕ) :
    weightedTimeNode τ 1 n = timeGridNode τ (n + 1) := by rw [weightedTimeNode_def]; ring
@[simp, grind =] theorem weightedTimeNode_half_weight (τ : ℝ) (n : ℕ) :
    weightedTimeNode τ 2⁻¹ n = timeGridNode τ n + τ / 2 := by rw [weightedTimeNode_eq_add]; ring

/-- Bridge to `NumericalAnalysis.thetaTime` under the reparameterization `θ = 2 * σ - 1`. -/
theorem weightedTimeNode_eq_thetaTime (τ σ : ℝ) (n : ℕ) :
    weightedTimeNode τ σ n = NumericalAnalysis.thetaTime 0 τ (2 * σ - 1) n := by
  rw [weightedTimeNode_eq_add, timeGridNode_def, NumericalAnalysis.thetaTime_def]; ring

/-- For `0 ≤ τ` and `σ ∈ [0, 1]`, `weightedTimeNode τ σ n` lies in `[t^n, t^{n+1}]`. -/
theorem weightedTimeNode_mem_Icc {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    weightedTimeNode τ σ n ∈ Set.Icc (timeGridNode τ n) (timeGridNode τ (n + 1)) := by
  rw [Set.mem_Icc, weightedTimeNode_eq_add, timeGridNode_succ]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hσ.1 hτ), add_le_add_right (by nlinarith [hσ.2]) _⟩

section ModuleWeights

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted two-level state `u^{n+σ} = σ • u_next + (1 - σ) • u_n` over a real module `E`. -/
def weightedState (σ : ℝ) (u_n u_next : E) : E := σ • u_next + (1 - σ) • u_n

theorem weightedState_def (σ : ℝ) (u_n u_next : E) :
    weightedState σ u_n u_next = σ • u_next + (1 - σ) • u_n := rfl
@[simp, grind =] theorem weightedState_zero_weight (u_n u_next : E) :
    weightedState 0 u_n u_next = u_n := by
  rw [weightedState_def, zero_smul, sub_zero, one_smul, zero_add]
@[simp, grind =] theorem weightedState_one_weight (u_n u_next : E) :
    weightedState 1 u_n u_next = u_next := by
  rw [weightedState_def, one_smul, sub_self, zero_smul, add_zero]
@[simp, grind =] theorem weightedState_half_weight (u_n u_next : E) :
    weightedState (2⁻¹ : ℝ) u_n u_next = (2⁻¹ : ℝ) • (u_n + u_next) := by
  rw [weightedState_def, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add, add_comm]
@[simp, grind =] theorem weightedState_self (σ : ℝ) (u : E) : weightedState σ u u = u := by
  rw [weightedState_def, ← add_smul, add_sub_cancel, one_smul]
theorem weightedState_zero_zero (σ : ℝ) : weightedState σ (0 : E) 0 = 0 :=
  weightedState_self σ 0
theorem weightedTimeNode_eq_weightedState (τ σ : ℝ) (n : ℕ) :
    weightedTimeNode τ σ n = weightedState σ (timeGridNode τ n) (timeGridNode τ (n + 1)) := rfl
theorem weightedState_add (σ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    weightedState σ (a₁ + a₂) (b₁ + b₂) = weightedState σ a₁ b₁ + weightedState σ a₂ b₂ := by
  simp only [weightedState_def, smul_add]; abel
theorem weightedState_sub (σ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    weightedState σ (a₁ - a₂) (b₁ - b₂) = weightedState σ a₁ b₁ - weightedState σ a₂ b₂ := by
  simp only [weightedState_def, smul_sub]; abel
theorem weightedState_neg (σ : ℝ) (a b : E) : weightedState σ (-a) (-b) = -weightedState σ a b := by
  simp only [weightedState_def, smul_neg]; abel
theorem weightedState_smul (σ c : ℝ) (a b : E) :
    weightedState σ (c • a) (c • b) = c • weightedState σ a b := by
  simp only [weightedState_def, smul_add, smul_comm _ c]

/-- Any `ℝ`-linear map commutes with `weightedState`. -/
theorem map_weightedState {E' F : Type*} [AddCommGroup E'] [Module ℝ E']
    [FunLike F E E'] [LinearMapClass F ℝ E E'] (f : F) (σ : ℝ) (a b : E) :
    f (weightedState σ a b) = weightedState σ (f a) (f b) := by
  simp only [weightedState_def, map_add, map_smul]

/-- Bridge between `weightedState σ` and `NumericalAnalysis.thetaWeight (2 * σ - 1)`. -/
theorem weightedState_eq_thetaWeight (σ : ℝ) (a b : E) :
    weightedState σ a b = NumericalAnalysis.thetaWeight (2 * σ - 1) a b := by
  rw [weightedState_def, NumericalAnalysis.thetaWeight_def,
    show (1 + (2 * σ - 1)) / 2 = σ by ring, show (1 - (2 * σ - 1)) / 2 = 1 - σ by ring]

/-- Algebraic midpoint-plus-increment identity with `ℕ`-scalar `2 • weightedState σ a b`. -/
theorem two_nsmul_weightedState (σ : ℝ) (a b : E) :
    2 • weightedState σ a b = (2 * σ - 1) • (b - a) + (b + a) := by
  simp only [two_nsmul, weightedState_def, smul_sub, sub_smul, one_smul]
  have h2b : (2 * σ) • b = σ • b + σ • b := by rw [← add_smul]; ring_nf
  have h2a : (2 * σ) • a = σ • a + σ • a := by rw [← add_smul]; ring_nf
  rw [h2b, h2a]; abel

/-- Algebraic midpoint-plus-increment identity with `ℝ`-scalar `(2 : ℝ) • weightedState σ a b`. -/
theorem two_smul_weightedState (σ : ℝ) (a b : E) :
    (2 : ℝ) • weightedState σ a b = (2 * σ - 1) • (b - a) + (b + a) := by
  rw [two_smul ℝ, ← two_nsmul, two_nsmul_weightedState]

end ModuleWeights

section NormedAndInnerWeights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact real inner-product identity for `weightedState`. -/
theorem inner_sub_weightedState (σ : ℝ) (a b : H) :
    ⟪b - a, weightedState σ a b⟫_ℝ =
      (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) + (σ - 1 / 2) * ‖b - a‖ ^ 2 := by
  rw [weightedState_eq_thetaWeight, NumericalAnalysis.inner_sub_thetaWeight]; ring

/-- Inner-product lower bound for `weightedState` when `1 / 2 ≤ σ`. -/
theorem inner_sub_weightedState_ge {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) (a b : H) :
    (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) ≤ ⟪b - a, weightedState σ a b⟫_ℝ := by
  rw [inner_sub_weightedState]; nlinarith [sq_nonneg ‖b - a‖]

/-- Exact `A`-weighted inner-product identity for a positive operator `A : H →L[ℝ] H`. -/
theorem inner_map_sub_weightedState {A : H →L[ℝ] H} (hA : A.IsPositive) (σ : ℝ) (a b : H) :
    ⟪A (b - a), weightedState σ a b⟫_ℝ =
      (1 / 2) * (A.deformedNorm b ^ 2 - A.deformedNorm a ^ 2) +
        (σ - 1 / 2) * A.deformedNorm (b - a) ^ 2 := by
  have h0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  have hba : ⟪A a, b⟫_ℝ = ⟪A b, a⟫_ℝ := by rw [hA.inner_left_eq_inner_right a b, real_inner_comm]
  have hsq_b : A.deformedNorm b ^ 2 = ⟪A b, b⟫_ℝ := by
    rw [A.sq_deformedNorm h0 b, RCLike.re_to_real, ← hA.inner_left_eq_inner_right]
  have hsq_a : A.deformedNorm a ^ 2 = ⟪A a, a⟫_ℝ := by
    rw [A.sq_deformedNorm h0 a, RCLike.re_to_real, ← hA.inner_left_eq_inner_right]
  have hsq_sub : A.deformedNorm (b - a) ^ 2 = ⟪A b, b⟫_ℝ - 2 * ⟪A b, a⟫_ℝ + ⟪A a, a⟫_ℝ := by
    rw [A.sq_deformedNorm h0 (b - a), RCLike.re_to_real, ← hA.inner_left_eq_inner_right,
      map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hba]; ring
  rw [weightedState_def, map_sub, inner_add_right, inner_smul_right, inner_smul_right,
    inner_sub_left, inner_sub_left, hba, hsq_b, hsq_a, hsq_sub]; ring

/-- `A`-weighted inner-product lower bound for `weightedState` when `0 ≤ A` and `1 / 2 ≤ σ`. -/
theorem inner_map_sub_weightedState_ge {A : H →L[ℝ] H} (hA : A.IsPositive)
    {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) (a b : H) :
    (1 / 2) * (A.deformedNorm b ^ 2 - A.deformedNorm a ^ 2) ≤
      ⟪A (b - a), weightedState σ a b⟫_ℝ := by
  rw [inner_map_sub_weightedState hA]; nlinarith [sq_nonneg (A.deformedNorm (b - a))]

/-- Convex norm bound `‖weightedState σ a b‖ ≤ σ * ‖b‖ + (1 - σ) * ‖a‖` for `σ ∈ [0, 1]`. -/
theorem norm_weightedState_le_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (a b : E) :
    ‖weightedState σ a b‖ ≤ σ * ‖b‖ + (1 - σ) * ‖a‖ := by
  have hθ : 2 * σ - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hle := NumericalAnalysis.norm_thetaWeight_le hθ a b
  rw [← weightedState_eq_thetaWeight] at hle
  exact hle.trans_eq (by ring)

/-- Norm upper bound `‖weightedState σ a b‖ ≤ σ * (‖b‖ + ‖a‖)` valid for every `σ ≥ 1 / 2`. -/
theorem norm_weightedState_le_mul_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) (a b : E) :
    ‖weightedState σ a b‖ ≤ σ * (‖b‖ + ‖a‖) := by
  have hσ0 : 0 ≤ σ := by linarith
  have habs : |1 - σ| ≤ σ := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖weightedState σ a b‖
      ≤ ‖σ • b‖ + ‖(1 - σ) • a‖ := norm_add_le _ _
    _ = σ * ‖b‖ + |1 - σ| * ‖a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ0, Real.norm_eq_abs]
    _ ≤ σ * ‖b‖ + σ * ‖a‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right habs (norm_nonneg a)) _
    _ = σ * (‖b‖ + ‖a‖) := by ring

end NormedAndInnerWeights

end TimeGridAndWeights

/-! ### 2. Two-Level Operator-Difference Scheme `(4.1)`--`(4.4)` -/

section SchemeDefinition

/-- Sampled right-hand side forcing `φ^{n+σ} = f(t^{n+σ})` evaluated at `weightedTimeNode τ σ n`. -/
def sampledForcing {E : Type*} (f : ℝ → E) (τ σ : ℝ) (n : ℕ) : E := f (weightedTimeNode τ σ n)

theorem sampledForcing_def {E : Type*} (f : ℝ → E) (τ σ : ℝ) (n : ℕ) :
    sampledForcing f τ σ n = f (weightedTimeNode τ σ n) := rfl
@[simp, grind =] theorem sampledForcing_zero {E : Type*} [Zero E] (τ σ : ℝ) (n : ℕ) :
    sampledForcing (0 : ℝ → E) τ σ n = 0 := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-step relation of the two-level weighted operator-difference scheme advancing
`(u_n, v_n, w_n)` to `(u_next, v_next, w_next)` with step size `τ`, weight `σ`, and discrete
forcing `φ_n`. -/
def IsTwoLevelStep {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n u_n u_next : H) (v_n v_next : Fin m → H) (w_n w_next : Fin l → H) : Prop :=
  (1 / τ) • (u_next - u_n) + (∑ j, β j) • weightedState σ u_n u_next +
      A (weightedState σ u_n u_next) -
      (∑ j, (β j * ν j) • weightedState σ (w_n j) (w_next j)) +
      (∑ i, α i • A (weightedState σ (v_n i) (v_next i))) = φ_n ∧
    (∀ i, (1 / τ) • (v_next i - v_n i) + μ i • weightedState σ (v_n i) (v_next i) -
      weightedState σ u_n u_next = 0) ∧
    ∀ j, (1 / τ) • (w_next j - w_n j) + ν j • weightedState σ (w_n j) (w_next j) -
      weightedState σ u_n u_next = 0

theorem isTwoLevelStep_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n u_n u_next : H) (v_n v_next : Fin m → H) (w_n w_next : Fin l → H) :
    IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next =
      ((1 / τ) • (u_next - u_n) + (∑ j, β j) • weightedState σ u_n u_next +
          A (weightedState σ u_n u_next) -
          (∑ j, (β j * ν j) • weightedState σ (w_n j) (w_next j)) +
          (∑ i, α i • A (weightedState σ (v_n i) (v_next i))) = φ_n ∧
        (∀ i, (1 / τ) • (v_next i - v_n i) + μ i • weightedState σ (v_n i) (v_next i) -
          weightedState σ u_n u_next = 0) ∧
        ∀ j, (1 / τ) • (w_next j - w_n j) + ν j • weightedState σ (w_n j) (w_next j) -
          weightedState σ u_n u_next = 0) := rfl

theorem isTwoLevelStep_iff {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    {τ σ : ℝ} {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H} :
    IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next ↔
      (1 / τ) • (u_next - u_n) + (∑ j, β j) • weightedState σ u_n u_next +
          A (weightedState σ u_n u_next) -
          (∑ j, (β j * ν j) • weightedState σ (w_n j) (w_next j)) +
          (∑ i, α i • A (weightedState σ (v_n i) (v_next i))) = φ_n ∧
        (∀ i, (1 / τ) • (v_next i - v_n i) + μ i • weightedState σ (v_n i) (v_next i) -
          weightedState σ u_n u_next = 0) ∧
        ∀ j, (1 / τ) • (w_next j - w_n j) + ν j • weightedState σ (w_n j) (w_next j) -
          weightedState σ u_n u_next = 0 := Iff.rfl

/-- Memoryless specialization (`m = 0, l = 0`) of `IsTwoLevelStep`. -/
theorem isTwoLevelStep_zero_modes_iff (A : H →L[ℝ] H) (α μ : Fin 0 → ℝ) (β ν : Fin 0 → ℝ)
    (τ σ : ℝ) (φ_n u_n u_next : H) (v_n v_next : Fin 0 → H) (w_n w_next : Fin 0 → H) :
    IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next ↔
      (1 / τ) • (u_next - u_n) + A (weightedState σ u_n u_next) = φ_n := by
  simp [isTwoLevelStep_iff]

namespace IsTwoLevelStep

variable {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ}

theorem eq_u {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) :
    (1 / τ) • (u_next - u_n) + (∑ j, β j) • weightedState σ u_n u_next +
      A (weightedState σ u_n u_next) -
      (∑ j, (β j * ν j) • weightedState σ (w_n j) (w_next j)) +
      (∑ i, α i • A (weightedState σ (v_n i) (v_next i))) = φ_n := h.1

theorem eq_v {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) (i : Fin m) :
    (1 / τ) • (v_next i - v_n i) + μ i • weightedState σ (v_n i) (v_next i) -
      weightedState σ u_n u_next = 0 := h.2.1 i

theorem eq_w {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) (j : Fin l) :
    (1 / τ) • (w_next j - w_n j) + ν j • weightedState σ (w_n j) (w_next j) -
      weightedState σ u_n u_next = 0 := h.2.2 j

theorem eq_u_mul_tau {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) (hτ : τ ≠ 0) :
    (u_next - u_n) + (τ * ∑ j, β j) • weightedState σ u_n u_next +
      τ • A (weightedState σ u_n u_next) -
      (∑ j, (τ * (β j * ν j)) • weightedState σ (w_n j) (w_next j)) +
      (∑ i, (τ * α i) • A (weightedState σ (v_n i) (v_next i))) = τ • φ_n := by
  simpa only [smul_add, smul_sub, Finset.smul_sum, smul_smul, mul_one_div_cancel hτ, one_smul]
    using congrArg (τ • ·) h.eq_u

theorem eq_v_mul_tau {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next)
    (hτ : τ ≠ 0) (i : Fin m) :
    (v_next i - v_n i) + (τ * μ i) • weightedState σ (v_n i) (v_next i) -
      τ • weightedState σ u_n u_next = 0 := by
  simpa only [smul_add, smul_sub, smul_zero, smul_smul, mul_one_div_cancel hτ, one_smul]
    using congrArg (τ • ·) (h.eq_v i)

theorem eq_w_mul_tau {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (h : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next)
    (hτ : τ ≠ 0) (j : Fin l) :
    (w_next j - w_n j) + (τ * ν j) • weightedState σ (w_n j) (w_next j) -
      τ • weightedState σ u_n u_next = 0 := by
  simpa only [smul_add, smul_sub, smul_zero, smul_smul, mul_one_div_cancel hτ, one_smul]
    using congrArg (τ • ·) (h.eq_w j)

theorem zero (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ : ℝ) :
    IsTwoLevelStep A α μ β ν τ σ 0 0 0 0 0 0 0 := by simp [isTwoLevelStep_iff]

/-- Linearity of `IsTwoLevelStep` under subtraction of two steps. -/
theorem sub {φ₁ φ₂ u₁ u₁' u₂ u₂' : H} {v₁ v₁' v₂ v₂' : Fin m → H} {w₁ w₁' w₂ w₂' : Fin l → H}
    (h₁ : IsTwoLevelStep A α μ β ν τ σ φ₁ u₁ u₁' v₁ v₁' w₁ w₁')
    (h₂ : IsTwoLevelStep A α μ β ν τ σ φ₂ u₂ u₂' v₂ v₂' w₂ w₂') :
    IsTwoLevelStep A α μ β ν τ σ (φ₁ - φ₂) (u₁ - u₂) (u₁' - u₂')
      (v₁ - v₂) (v₁' - v₂') (w₁ - w₂) (w₁' - w₂') := by
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.sub_apply, weightedState_sub, map_sub, smul_sub, Finset.sum_sub_distrib,
      ← h₁.eq_u, ← h₂.eq_u]; abel
  · have hsub := congrArg₂ (· - ·) (h₁.eq_v i) (h₂.eq_v i)
    simp only [Pi.sub_apply, weightedState_sub, smul_sub, sub_zero] at hsub ⊢
    exact (by abel : _ = ((1 / τ) • v₁' i - (1 / τ) • v₁ i +
      μ i • weightedState σ (v₁ i) (v₁' i) - weightedState σ u₁ u₁') -
      ((1 / τ) • v₂' i - (1 / τ) • v₂ i + μ i • weightedState σ (v₂ i) (v₂' i) -
      weightedState σ u₂ u₂')).trans hsub
  · have hsub := congrArg₂ (· - ·) (h₁.eq_w j) (h₂.eq_w j)
    simp only [Pi.sub_apply, weightedState_sub, smul_sub, sub_zero] at hsub ⊢
    exact (by abel : _ = ((1 / τ) • w₁' j - (1 / τ) • w₁ j +
      ν j • weightedState σ (w₁ j) (w₁' j) - weightedState σ u₁ u₁') -
      ((1 / τ) • w₂' j - (1 / τ) • w₂ j + ν j • weightedState σ (w₂ j) (w₂' j) -
      weightedState σ u₂ u₂')).trans hsub

end IsTwoLevelStep

/-- Full discrete trajectory `(u, v, w)` of the two-level weighted operator-difference scheme with
initial temperature `u₀`, homogeneous initial histories `v i 0 = 0` and `w j 0 = 0`, and stepwise
forcing `φ : ℕ → H`. -/
def IsTwoLevelSchemeSolution {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (u₀ : H) (φ u : ℕ → H) (v : Fin m → ℕ → H) (w : Fin l → ℕ → H) : Prop :=
  u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ (∀ j, w j 0 = 0) ∧
    ∀ n, IsTwoLevelStep A α μ β ν τ σ (φ n) (u n) (u (n + 1))
      (fun i ↦ v i n) (fun i ↦ v i (n + 1)) (fun j ↦ w j n) (fun j ↦ w j (n + 1))

theorem isTwoLevelSchemeSolution_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (u₀ : H) (φ u : ℕ → H) (v : Fin m → ℕ → H) (w : Fin l → ℕ → H) :
    IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w =
      (u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ (∀ j, w j 0 = 0) ∧
        ∀ n, IsTwoLevelStep A α μ β ν τ σ (φ n) (u n) (u (n + 1))
          (fun i ↦ v i n) (fun i ↦ v i (n + 1)) (fun j ↦ w j n) (fun j ↦ w j (n + 1))) := rfl

theorem isTwoLevelSchemeSolution_iff {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    {τ σ : ℝ} {u₀ : H} {φ u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H} :
    IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w ↔
      u 0 = u₀ ∧ (∀ i, v i 0 = 0) ∧ (∀ j, w j 0 = 0) ∧
        ∀ n, IsTwoLevelStep A α μ β ν τ σ (φ n) (u n) (u (n + 1))
          (fun i ↦ v i n) (fun i ↦ v i (n + 1)) (fun j ↦ w j n) (fun j ↦ w j (n + 1)) := Iff.rfl

namespace IsTwoLevelSchemeSolution

variable {m l : ℕ} {A : H →L[ℝ] H} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ}
  {u₀ : H} {φ u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}

theorem init_u (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) : u 0 = u₀ := h.1
theorem init_v (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (i : Fin m) :
    v i 0 = 0 := h.2.1 i
theorem init_w (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (j : Fin l) :
    w j 0 = 0 := h.2.2.1 j
theorem step (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (n : ℕ) :
    IsTwoLevelStep A α μ β ν τ σ (φ n) (u n) (u (n + 1))
      (fun i ↦ v i n) (fun i ↦ v i (n + 1)) (fun j ↦ w j n) (fun j ↦ w j (n + 1)) := h.2.2.2 n

theorem initial_memoryEnergyNormSq (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) :
    memoryEnergyNormSq A α β ν (u 0) (fun i ↦ v i 0) (fun j ↦ w j 0) = ‖u₀‖ ^ 2 := by
  have hv0 : (fun i ↦ v i 0) = 0 := funext h.init_v
  have hw0 : (fun j ↦ w j 0) = 0 := funext h.init_w
  rw [h.init_u, hv0, hw0, memoryEnergyNormSq_initial]

theorem initial_memoryEnergyNorm (h : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) :
    memoryEnergyNorm A α β ν (u 0) (fun i ↦ v i 0) (fun j ↦ w j 0) = ‖u₀‖ := by
  have hv0 : (fun i ↦ v i 0) = 0 := funext h.init_v
  have hw0 : (fun j ↦ w j 0) = 0 := funext h.init_w
  rw [h.init_u, hv0, hw0, memoryEnergyNorm_initial]

theorem zero (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ : ℝ) :
    IsTwoLevelSchemeSolution A α μ β ν τ σ 0 0 0 0 0 :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ IsTwoLevelStep.zero A α μ β ν τ σ⟩

theorem sub {u₁₀ u₂₀ : H} {φ₁ φ₂ u₁ u₂ : ℕ → H} {v₁ v₂ : Fin m → ℕ → H} {w₁ w₂ : Fin l → ℕ → H}
    (h₁ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₁₀ φ₁ u₁ v₁ w₁)
    (h₂ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₂₀ φ₂ u₂ v₂ w₂) :
    IsTwoLevelSchemeSolution A α μ β ν τ σ (u₁₀ - u₂₀) (φ₁ - φ₂) (u₁ - u₂)
      (fun i ↦ v₁ i - v₂ i) (fun j ↦ w₁ j - w₂ j) :=
  ⟨by simp [h₁.init_u, h₂.init_u], fun i ↦ by simp [h₁.init_v i, h₂.init_v i],
    fun j ↦ by simp [h₁.init_w j, h₂.init_w j], fun n ↦ (h₁.step n).sub (h₂.step n)⟩

end IsTwoLevelSchemeSolution

end SchemeDefinition

/-! ### 3. Unconditional Energy Stability (`(4.6)`--`(4.7)`, Theorem 2 `\label{t-2}`) -/

section EnergyStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact discrete inner-product energy identity**: pairing the `τ`-multiplied primary equation
with `weightedState σ u_n u_next`, the `i`-th flux-history equation with
`α i • A (weightedState σ (v_n i) (v_next i))`, and the `j`-th capacity-history equation with
`(β j * ν j) • weightedState σ (w_n j) (w_next j)` yields the exact balance retaining all three
dissipation terms. -/
theorem twoLevelStep_energy_identity {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : τ ≠ 0)
    {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (hstep : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) :
    ⟪u_next - u_n, weightedState σ u_n u_next⟫_ℝ +
        (∑ i, α i * ⟪A (v_next i - v_n i), weightedState σ (v_n i) (v_next i)⟫_ℝ) +
        (∑ j, β j * ν j * ⟪w_next j - w_n j, weightedState σ (w_n j) (w_next j)⟫_ℝ) +
        τ * A.deformedNorm (weightedState σ u_n u_next) ^ 2 +
        τ * (∑ i, α i * μ i * A.deformedNorm (weightedState σ (v_n i) (v_next i)) ^ 2) +
        τ * (∑ j, β j * ‖weightedState σ u_n u_next -
          ν j • weightedState σ (w_n j) (w_next j)‖ ^ 2) =
      τ * ⟪φ_n, weightedState σ u_n u_next⟫_ℝ := by
  have h0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  let U := weightedState σ u_n u_next
  let V : Fin m → H := fun i ↦ weightedState σ (v_n i) (v_next i)
  let W : Fin l → H := fun j ↦ weightedState σ (w_n j) (w_next j)
  have hu_pair := congrArg (⟪·, U⟫_ℝ) (hstep.eq_u_mul_tau hτ)
  simp only [inner_add_left, inner_sub_left, inner_smul_left, sum_inner,
    RCLike.conj_to_real] at hu_pair
  change ⟪u_next, U⟫_ℝ - ⟪u_n, U⟫_ℝ + (τ * ∑ j, β j) * ⟪U, U⟫_ℝ + τ * ⟪A U, U⟫_ℝ -
      (∑ j, τ * (β j * ν j) * ⟪W j, U⟫_ℝ) + (∑ i, τ * α i * ⟪A (V i), U⟫_ℝ) =
    τ * ⟪φ_n, U⟫_ℝ at hu_pair
  rw [← inner_sub_left, real_inner_self_eq_norm_sq, hA.inner_left_eq_inner_right U U,
    ← RCLike.re_to_real (x := ⟪U, A U⟫_ℝ), ← A.sq_deformedNorm h0 U] at hu_pair
  have hv_pair (i : Fin m) : ⟪A (v_next i - v_n i), V i⟫_ℝ + τ * μ i * A.deformedNorm (V i) ^ 2 -
      τ * ⟪A (V i), U⟫_ℝ = 0 := by
    have hi := congrArg (⟪·, A (V i)⟫_ℝ) (hstep.eq_v_mul_tau hτ i)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
      RCLike.conj_to_real] at hi
    change ⟪v_next i, A (V i)⟫_ℝ - ⟪v_n i, A (V i)⟫_ℝ + τ * μ i * ⟪V i, A (V i)⟫_ℝ -
      τ * ⟪U, A (V i)⟫_ℝ = 0 at hi
    rw [← inner_sub_left, ← hA.inner_left_eq_inner_right (v_next i - v_n i) (V i),
      ← RCLike.re_to_real (x := ⟪V i, A (V i)⟫_ℝ), ← A.sq_deformedNorm h0 (V i),
      real_inner_comm (A (V i)) U] at hi
    linarith
  have hv_sum : (∑ i, α i * ⟪A (v_next i - v_n i), V i⟫_ℝ) +
      τ * (∑ i, α i * μ i * A.deformedNorm (V i) ^ 2) - (∑ i, τ * α i * ⟪A (V i), U⟫_ℝ) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by linarith [congrArg (α i * ·) (hv_pair i)]
  have hw_pair (j : Fin l) :
      ⟪w_next j - w_n j, W j⟫_ℝ = τ * ⟪W j, U⟫_ℝ - τ * ν j * ‖W j‖ ^ 2 := by
    have hj := congrArg (⟪·, W j⟫_ℝ) (hstep.eq_w_mul_tau hτ j)
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_zero_left,
      RCLike.conj_to_real] at hj
    change ⟪w_next j, W j⟫_ℝ - ⟪w_n j, W j⟫_ℝ + τ * ν j * ⟪W j, W j⟫_ℝ -
      τ * ⟪U, W j⟫_ℝ = 0 at hj
    rw [← inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (W j) U] at hj
    linarith
  have hw_combine : (τ * ∑ j, β j) * ‖U‖ ^ 2 - (∑ j, τ * (β j * ν j) * ⟪W j, U⟫_ℝ) -
      (∑ j, β j * ν j * ⟪w_next j - w_n j, W j⟫_ℝ) -
      τ * (∑ j, β j * ‖U - ν j • W j‖ ^ 2) = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnorm : ‖U - ν j • W j‖ ^ 2 =
        ‖U‖ ^ 2 - 2 * ν j * ⟪W j, U⟫_ℝ + ν j ^ 2 * ‖W j‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm (W j) U]; ring
    rw [hnorm, hw_pair j]; ring
  change ⟪u_next - u_n, U⟫_ℝ + (∑ i, α i * ⟪A (v_next i - v_n i), V i⟫_ℝ) +
      (∑ j, β j * ν j * ⟪w_next j - w_n j, W j⟫_ℝ) + τ * A.deformedNorm U ^ 2 +
      τ * (∑ i, α i * μ i * A.deformedNorm (V i) ^ 2) +
      τ * (∑ j, β j * ‖U - ν j • W j‖ ^ 2) = τ * ⟪φ_n, U⟫_ℝ
  linarith

/-- **One-step inner-product inequality**: dropping the non-negative dissipation terms when `0 < τ`
and `0 ≤ α i, 0 ≤ μ i, 0 ≤ β j` gives `≤ τ * ⟪φ_n, weightedState σ u_n u_next⟫_ℝ`. -/
theorem twoLevelStep_inner_le {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j)
    {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (hstep : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) :
    ⟪u_next - u_n, weightedState σ u_n u_next⟫_ℝ +
        (∑ i, α i * ⟪A (v_next i - v_n i), weightedState σ (v_n i) (v_next i)⟫_ℝ) +
        (∑ j, β j * ν j * ⟪w_next j - w_n j, weightedState σ (w_n j) (w_next j)⟫_ℝ) ≤
      τ * ⟪φ_n, weightedState σ u_n u_next⟫_ℝ := by
  have hid := twoLevelStep_energy_identity hA hτ.ne' hstep
  have hd_u : 0 ≤ τ * A.deformedNorm (weightedState σ u_n u_next) ^ 2 :=
    mul_nonneg hτ.le (sq_nonneg _)
  have hd_v : 0 ≤ τ * ∑ i, α i * μ i * A.deformedNorm (weightedState σ (v_n i) (v_next i)) ^ 2 :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hα i) (hμ i)) (sq_nonneg _))
  have hd_w : 0 ≤ τ * ∑ j, β j * ‖weightedState σ u_n u_next -
        ν j • weightedState σ (w_n j) (w_next j)‖ ^ 2 :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j) (sq_nonneg _))
  linarith

/-- **Squared composite energy increment bound**: for positive `A`, `0 < τ`, `1 / 2 ≤ σ`, and
positive memory parameters, `‖y^{n+1}‖_*^2 - ‖y^n‖_*^2 ≤ 2 * τ * ‖φ_n‖ * ‖u^{n+σ}‖`. -/
theorem twoLevelStep_memoryEnergyNormSq_sub_le {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (hstep : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) :
    memoryEnergyNormSq A α β ν u_next v_next w_next -
        memoryEnergyNormSq A α β ν u_n v_n w_n ≤
      2 * τ * ‖φ_n‖ * ‖weightedState σ u_n u_next‖ := by
  have hin := twoLevelStep_inner_le hA hτ
    (fun i ↦ (hα i).le) (fun i ↦ (hμ i).le) (fun j ↦ (hβ j).le) hstep
  have hu_lo := inner_sub_weightedState_ge hσ u_n u_next
  have hv_lo : (1 / 2 : ℝ) *
        ((∑ i, α i * A.deformedNorm (v_next i) ^ 2) - ∑ i, α i * A.deformedNorm (v_n i) ^ 2) ≤
      ∑ i, α i * ⟪A (v_next i - v_n i), weightedState σ (v_n i) (v_next i)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [mul_le_mul_of_nonneg_left
      (inner_map_sub_weightedState_ge hA hσ (v_n i) (v_next i)) (hα i).le]
  have hw_lo : (1 / 2 : ℝ) *
        ((∑ j, β j * ν j * ‖w_next j‖ ^ 2) - ∑ j, β j * ν j * ‖w_n j‖ ^ 2) ≤
      ∑ j, β j * ν j * ⟪w_next j - w_n j, weightedState σ (w_n j) (w_next j)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    linarith [mul_le_mul_of_nonneg_left
      (inner_sub_weightedState_ge hσ (w_n j) (w_next j)) (mul_pos (hβ j) (hν j)).le]
  have hcs : τ * ⟪φ_n, weightedState σ u_n u_next⟫_ℝ ≤
      τ * (‖φ_n‖ * ‖weightedState σ u_n u_next‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hτ.le
  rw [memoryEnergyNormSq_def, memoryEnergyNormSq_def]; linarith

/-- **One-step composite energy norm bound**: `‖y^{n+1}‖_* ≤ ‖y^n‖_* + 2 * σ * τ * ‖φ_n‖`. -/
theorem twoLevelStep_memoryEnergyNorm_le {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {φ_n u_n u_next : H} {v_n v_next : Fin m → H} {w_n w_next : Fin l → H}
    (hstep : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next) :
    memoryEnergyNorm A α β ν u_next v_next w_next ≤
      memoryEnergyNorm A α β ν u_n v_n w_n + 2 * σ * τ * ‖φ_n‖ := by
  set E_next := memoryEnergyNorm A α β ν u_next v_next w_next
  set E_n := memoryEnergyNorm A α β ν u_n v_n w_n
  have hE_next_nonneg : 0 ≤ E_next := memoryEnergyNorm_nonneg A α β ν u_next v_next w_next
  have hE_n_nonneg : 0 ≤ E_n := memoryEnergyNorm_nonneg A α β ν u_n v_n w_n
  have hsq_diff : E_next ^ 2 - E_n ^ 2 ≤ 2 * τ * ‖φ_n‖ * ‖weightedState σ u_n u_next‖ := by
    rw [sq_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le),
      sq_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)]
    exact twoLevelStep_memoryEnergyNormSq_sub_le hA hτ hσ hα hμ hβ hν hstep
  have hσ0 : 0 ≤ σ := by linarith
  have hu_le : ‖weightedState σ u_n u_next‖ ≤ σ * (E_next + E_n) :=
    (norm_weightedState_le_mul_add hσ u_n u_next).trans <|
      mul_le_mul_of_nonneg_left (add_le_add
        (norm_le_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
          u_next v_next w_next)
        (norm_le_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
          u_n v_n w_n)) hσ0
  have hprod : E_next ^ 2 - E_n ^ 2 ≤ (2 * σ * τ * ‖φ_n‖) * (E_next + E_n) :=
    hsq_diff.trans <| (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq (by ring)
  have hC : 0 ≤ 2 * σ * τ * ‖φ_n‖ := by positivity
  nlinarith

/-- **Unconditional stability at arbitrary level `N`**: for positive `A`, `0 < τ`, `1 / 2 ≤ σ`,
and positive memory parameters, `‖y^N‖_* ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range N, τ * ‖φ k‖`. -/
theorem twoLevel_scheme_stability_all_levels {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {φ u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}
    (hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (N : ℕ) :
    memoryEnergyNorm A α β ν (u N) (fun i ↦ v i N) (fun j ↦ w j N) ≤
      ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range N, τ * ‖φ k‖ := by
  induction N with
  | zero =>
    rw [hsol.initial_memoryEnergyNorm, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  | succ N ih =>
    have hstep := twoLevelStep_memoryEnergyNorm_le hA hτ hσ hα hμ hβ hν (hsol.step N)
    rw [Finset.sum_range_succ, mul_add]; linarith

/-- **Unconditional stability of the two-level weighted operator-difference scheme**: under
positive `A`, `0 < τ`, `1 / 2 ≤ σ`, and strictly positive memory weights and relaxation rates,
every discrete solution `(u, v, w)` satisfies for all `n : ℕ` the sharp a priori bound
`‖y^{n+1}‖_* ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖`. -/
theorem twoLevel_scheme_unconditional_stability {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {φ u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}
    (hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (n : ℕ) :
    memoryEnergyNorm A α β ν (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1)) ≤
      ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ :=
  twoLevel_scheme_stability_all_levels hA hτ hσ hα hμ hβ hν hsol (n + 1)

/-- Primary temperature norm bound `‖u (n + 1)‖ ≤ ‖u₀‖ + 2 * σ * ∑ k < n + 1, τ * ‖φ k‖`. -/
theorem norm_twoLevel_le {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {φ u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}
    (hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) (n : ℕ) :
    ‖u (n + 1)‖ ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ :=
  (norm_le_memoryEnergyNorm A (fun i ↦ (hα i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le)
    (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1))).trans
    (twoLevel_scheme_unconditional_stability hA hτ hσ hα hμ hβ hν hsol n)

/-- Specialization of `twoLevel_scheme_unconditional_stability` to `sampledForcing f τ σ`. -/
theorem twoLevel_scheme_unconditional_stability_sampledForcing {m l : ℕ} {A : H →L[ℝ] H}
    (hA : A.IsPositive) {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {f : ℝ → H} {u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}
    (hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ (sampledForcing f τ σ) u v w) (n : ℕ) :
    memoryEnergyNorm A α β ν (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1)) ≤
      ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range (n + 1), τ * ‖f (weightedTimeNode τ σ k)‖ :=
  twoLevel_scheme_unconditional_stability hA hτ hσ hα hμ hβ hν hsol n

/-- **Homogeneous unconditional stability**: when `φ = 0` and `1 / 2 ≤ σ`, `‖y^n‖_*` is
non-increasing, bounded by `‖u₀‖`, and satisfies the `Finset.Icc 1 n` form verbatim. -/
theorem twoLevel_scheme_homogeneous_stability {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₀ : H} {u : ℕ → H} {v : Fin m → ℕ → H} {w : Fin l → ℕ → H}
    (hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ 0 u v w) (n : ℕ) :
    memoryEnergyNorm A α β ν (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1)) ≤
        memoryEnergyNorm A α β ν (u n) (fun i ↦ v i n) (fun j ↦ w j n) ∧
      memoryEnergyNorm A α β ν (u n) (fun i ↦ v i n) (fun j ↦ w j n) ≤ ‖u₀‖ ∧
      memoryEnergyNorm A α β ν (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1)) ≤
        ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 n, τ * ‖(0 : ℕ → H) k‖ := by
  have h1 := twoLevelStep_memoryEnergyNorm_le hA hτ hσ hα hμ hβ hν (hsol.step n)
  have h2 := twoLevel_scheme_stability_all_levels hA hτ hσ hα hμ hβ hν hsol n
  simp only [Pi.zero_apply, norm_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1 h2 ⊢
  exact ⟨h1, h2, h1.trans h2⟩

/-- Continuous dependence of two discrete trajectories with respect to initial data and forcing. -/
theorem twoLevel_scheme_sub_stability {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ)
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hβ : ∀ j, 0 < β j) (hν : ∀ j, 0 < ν j)
    {u₁₀ u₂₀ : H} {φ₁ φ₂ u₁ u₂ : ℕ → H} {v₁ v₂ : Fin m → ℕ → H} {w₁ w₂ : Fin l → ℕ → H}
    (h₁ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₁₀ φ₁ u₁ v₁ w₁)
    (h₂ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₂₀ φ₂ u₂ v₂ w₂) (N : ℕ) :
    memoryEnergyNorm A α β ν (u₁ N - u₂ N) (fun i ↦ v₁ i N - v₂ i N) (fun j ↦ w₁ j N - w₂ j N) ≤
      ‖u₁₀ - u₂₀‖ + 2 * σ * ∑ k ∈ Finset.range N, τ * ‖φ₁ k - φ₂ k‖ :=
  twoLevel_scheme_stability_all_levels hA hτ hσ hα hμ hβ hν (h₁.sub h₂) N

end EnergyStability

/-! ### 4. Schur-Complement Realization `(4.8)`--`(4.10)` and Unique Solvability -/

section SchurRealization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Known-level auxiliary history carry vector (`η_i^n` for rate `μ i`, `θ_j^n` for rate `ν j`). -/
def auxHistoryCarry (rate τ σ : ℝ) (u_n z_n : H) : H :=
  (1 / (1 + σ * rate * τ)) • (((1 - σ) * τ) • u_n + (1 - (1 - σ) * rate * τ) • z_n)
theorem auxHistoryCarry_def (rate τ σ : ℝ) (u_n z_n : H) :
    auxHistoryCarry rate τ σ u_n z_n =
      (1 / (1 + σ * rate * τ)) • (((1 - σ) * τ) • u_n + (1 - (1 - σ) * rate * τ) • z_n) := rfl
@[simp, grind =] theorem auxHistoryCarry_zero_state (rate τ σ : ℝ) :
    auxHistoryCarry rate τ σ (0 : H) 0 = 0 := by simp [auxHistoryCarry_def]
@[simp, grind =] theorem auxHistoryCarry_one_weight (rate τ : ℝ) (u_n z_n : H) :
    auxHistoryCarry rate τ 1 u_n z_n = (1 / (1 + rate * τ)) • z_n := by simp [auxHistoryCarry_def]

/-- Explicit post-solve auxiliary history update (`v_i^{n+1}` for `μ i`, `w_j^{n+1}` for `ν j`). -/
def auxHistoryUpdate (rate τ σ : ℝ) (u_next u_n z_n : H) : H :=
  ((σ * τ) / (1 + σ * rate * τ)) • u_next + auxHistoryCarry rate τ σ u_n z_n
theorem auxHistoryUpdate_def (rate τ σ : ℝ) (u_next u_n z_n : H) :
    auxHistoryUpdate rate τ σ u_next u_n z_n =
      ((σ * τ) / (1 + σ * rate * τ)) • u_next + auxHistoryCarry rate τ σ u_n z_n := rfl

/-- Scalar identity-part Schur coefficient `b_I = 1 + σ * τ * ∑ j, β j / (1 + σ * ν j * τ)`. -/
def schurCoeffI {l : ℕ} (β ν : Fin l → ℝ) (τ σ : ℝ) : ℝ :=
  1 + σ * τ * ∑ j, β j / (1 + σ * ν j * τ)
theorem schurCoeffI_def {l : ℕ} (β ν : Fin l → ℝ) (τ σ : ℝ) :
    schurCoeffI β ν τ σ = 1 + σ * τ * ∑ j, β j / (1 + σ * ν j * τ) := rfl
@[simp, grind =] theorem schurCoeffI_zero_modes (β ν : Fin 0 → ℝ) (τ σ : ℝ) :
    schurCoeffI β ν τ σ = 1 := by simp [schurCoeffI_def]
@[simp, grind =] theorem schurCoeffI_zero_step {l : ℕ} (β ν : Fin l → ℝ) (σ : ℝ) :
    schurCoeffI β ν 0 σ = 1 := by simp [schurCoeffI_def]
@[simp, grind =] theorem schurCoeffI_zero_weight {l : ℕ} (β ν : Fin l → ℝ) (τ : ℝ) :
    schurCoeffI β ν τ 0 = 1 := by simp [schurCoeffI_def]

theorem one_le_schurCoeffI {l : ℕ} {β ν : Fin l → ℝ} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) :
    1 ≤ schurCoeffI β ν τ σ := by
  rw [schurCoeffI_def]
  exact le_add_of_nonneg_right <| mul_nonneg (mul_nonneg hσ hτ) <|
    Finset.sum_nonneg fun j _ ↦ div_nonneg (hβ j)
      (by linarith [mul_nonneg (mul_nonneg hσ (hν j)) hτ])

/-- Scalar operator-part Schur coefficient `b_A = 1 + σ * τ * ∑ i, α i / (1 + σ * μ i * τ)`. -/
def schurCoeffA {m : ℕ} (α μ : Fin m → ℝ) (τ σ : ℝ) : ℝ :=
  1 + σ * τ * ∑ i, α i / (1 + σ * μ i * τ)
theorem schurCoeffA_def {m : ℕ} (α μ : Fin m → ℝ) (τ σ : ℝ) :
    schurCoeffA α μ τ σ = 1 + σ * τ * ∑ i, α i / (1 + σ * μ i * τ) := rfl
@[simp, grind =] theorem schurCoeffA_zero_modes (α μ : Fin 0 → ℝ) (τ σ : ℝ) :
    schurCoeffA α μ τ σ = 1 := by simp [schurCoeffA_def]
@[simp, grind =] theorem schurCoeffA_zero_step {m : ℕ} (α μ : Fin m → ℝ) (σ : ℝ) :
    schurCoeffA α μ 0 σ = 1 := by simp [schurCoeffA_def]
@[simp, grind =] theorem schurCoeffA_zero_weight {m : ℕ} (α μ : Fin m → ℝ) (τ : ℝ) :
    schurCoeffA α μ τ 0 = 1 := by simp [schurCoeffA_def]

theorem one_le_schurCoeffA {m : ℕ} {α μ : Fin m → ℝ} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) :
    1 ≤ schurCoeffA α μ τ σ := by
  rw [schurCoeffA_def]
  exact le_add_of_nonneg_right <| mul_nonneg (mul_nonneg hσ hτ) <|
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hα i)
      (by linarith [mul_nonneg (mul_nonneg hσ (hμ i)) hτ])

/-- Reduced Schur-complement right-hand side vector `χ^n` assembled from the known level. -/
def schurStepRHS {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n u_n : H) (v_n : Fin m → H) (w_n : Fin l → H) : H :=
  (1 - (1 - σ) * τ * ∑ j, β j) • u_n - ((1 - σ) * τ) • A u_n + τ • φ_n +
    τ • (∑ j, (β j * ν j) • (σ • auxHistoryCarry (ν j) τ σ u_n (w_n j) + (1 - σ) • w_n j)) -
    τ • ∑ i, α i • A (σ • auxHistoryCarry (μ i) τ σ u_n (v_n i) + (1 - σ) • v_n i)
theorem schurStepRHS_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n u_n : H) (v_n : Fin m → H) (w_n : Fin l → H) :
    schurStepRHS A α μ β ν τ σ φ_n u_n v_n w_n =
      (1 - (1 - σ) * τ * ∑ j, β j) • u_n - ((1 - σ) * τ) • A u_n + τ • φ_n +
        τ • (∑ j, (β j * ν j) • (σ • auxHistoryCarry (ν j) τ σ u_n (w_n j) + (1 - σ) • w_n j)) -
        τ • ∑ i, α i • A (σ • auxHistoryCarry (μ i) τ σ u_n (v_n i) + (1 - σ) • v_n i) := rfl

/-- Operator-factored form of `schurStepRHS` matching `(I - (1 - σ) τ (∑ β_j I + A)) u^n + ...`. -/
theorem schurStepRHS_eq_op_form {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n u_n : H) (v_n : Fin m → H) (w_n : Fin l → H) :
    schurStepRHS A α μ β ν τ σ φ_n u_n v_n w_n =
      ((1 : H →L[ℝ] H) - ((1 - σ) * τ) • ((∑ j, β j) • (1 : H →L[ℝ] H) + A)) u_n + τ • φ_n +
        τ • (∑ j, (β j * ν j) • (σ • auxHistoryCarry (ν j) τ σ u_n (w_n j) + (1 - σ) • w_n j)) -
        τ • ∑ i, α i • A (σ • auxHistoryCarry (μ i) τ σ u_n (v_n i) + (1 - σ) • v_n i) := by
  rw [schurStepRHS_def]
  have hop : ((1 : H →L[ℝ] H) - ((1 - σ) * τ) • ((∑ j, β j) • (1 : H →L[ℝ] H) + A)) u_n =
      (1 - (1 - σ) * τ * ∑ j, β j) • u_n - ((1 - σ) * τ) • A u_n := by
    change u_n - ((1 - σ) * τ) • ((∑ j, β j) • u_n + A u_n) =
      (1 - (1 - σ) * τ * ∑ j, β j) • u_n - ((1 - σ) * τ) • A u_n
    simp only [smul_add, smul_smul, sub_smul, one_smul]; abel
  rw [hop]

/-- Purely implicit (`σ = 1`) specialization of `schurStepRHS`. -/
theorem schurStepRHS_one_weight {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ : ℝ) (φ_n u_n : H) (v_n : Fin m → H) (w_n : Fin l → H) :
    schurStepRHS A α μ β ν τ 1 φ_n u_n v_n w_n =
      u_n + τ • φ_n + τ • (∑ j, ((β j * ν j) / (1 + ν j * τ)) • w_n j) -
        τ • ∑ i, (α i / (1 + μ i * τ)) • A (v_n i) := by
  rw [schurStepRHS_def]
  simp only [sub_self, zero_mul, zero_smul, sub_zero, one_smul, auxHistoryCarry_one_weight,
    add_zero, map_smul, smul_smul, mul_one_div]

/-- Reduced Schur-complement step operator `B = b_I • 1 + (σ * τ * b_A) • A`. -/
def schurStepOp {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) : H →L[ℝ] H :=
  schurCoeffI β ν τ σ • (1 : H →L[ℝ] H) + (σ * τ * schurCoeffA α μ τ σ) • A
theorem schurStepOp_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) :
    schurStepOp A α μ β ν τ σ =
      schurCoeffI β ν τ σ • (1 : H →L[ℝ] H) + (σ * τ * schurCoeffA α μ τ σ) • A := rfl
@[simp, grind =] theorem schurStepOp_apply {m l : ℕ} (A : H →L[ℝ] H)
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ : ℝ) (u : H) :
    schurStepOp A α μ β ν τ σ u =
      schurCoeffI β ν τ σ • u + (σ * τ * schurCoeffA α μ τ σ) • A u := rfl
@[simp, grind =] theorem schurStepOp_zero_modes (A : H →L[ℝ] H)
    (α μ : Fin 0 → ℝ) (β ν : Fin 0 → ℝ) (τ σ : ℝ) :
    schurStepOp A α μ β ν τ σ = (1 : H →L[ℝ] H) + (σ * τ) • A := by simp [schurStepOp_def]

private theorem aux_step_eq_zero_iff {rate τ σ : ℝ} (hτ : τ ≠ 0) (hden : 1 + σ * rate * τ ≠ 0)
    (u_n u_next z_n z_next : H) :
    (1 / τ) • (z_next - z_n) + rate • weightedState σ z_n z_next -
        weightedState σ u_n u_next = 0 ↔
      z_next = auxHistoryUpdate rate τ σ u_next u_n z_n := by
  have hid : (1 + σ * rate * τ) • (z_next - auxHistoryUpdate rate τ σ u_next u_n z_n) =
      τ • ((1 / τ) • (z_next - z_n) + rate • weightedState σ z_n z_next -
        weightedState σ u_n u_next) := by
    rw [auxHistoryUpdate_def, auxHistoryCarry_def, weightedState_def, weightedState_def]
    simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hden, mul_one_div_cancel hτ]
    rw [← mul_assoc (1 + σ * rate * τ), mul_one_div_cancel hden, one_mul,
      ← mul_assoc (1 + σ * rate * τ), mul_one_div_cancel hden, one_mul]
    simp only [add_smul, sub_smul, one_smul]
    rw [show σ * rate * τ = τ * (rate * σ) by ring, show σ * τ = τ * σ by ring,
      show (1 - σ) * τ = τ * (1 - σ) by ring,
      show (1 - σ) * rate * τ = τ * (rate * (1 - σ)) by ring]; abel
  calc (1 / τ) • (z_next - z_n) + rate • weightedState σ z_n z_next -
        weightedState σ u_n u_next = 0
      ↔ τ • ((1 / τ) • (z_next - z_n) + rate • weightedState σ z_n z_next -
          weightedState σ u_n u_next) = 0 := (smul_eq_zero_iff_right hτ).symm
    _ ↔ (1 + σ * rate * τ) • (z_next - auxHistoryUpdate rate τ σ u_next u_n z_n) = 0 := by
          rw [hid]
    _ ↔ z_next = auxHistoryUpdate rate τ σ u_next u_n z_n := by
          rw [smul_eq_zero_iff_right hden, sub_eq_zero]

private theorem weightedState_auxHistoryUpdate (rate τ σ : ℝ) (u_next u_n z_n : H) :
    weightedState σ z_n (auxHistoryUpdate rate τ σ u_next u_n z_n) =
      ((σ ^ 2 * τ) / (1 + σ * rate * τ)) • u_next +
        (σ • auxHistoryCarry rate τ σ u_n z_n + (1 - σ) • z_n) := by
  rw [weightedState_def, auxHistoryUpdate_def, smul_add, smul_smul, add_assoc]; congr 2; ring

/-- **Two-way Schur-complement equivalence**: when `τ ≠ 0` and `1 + σ * μ i * τ ≠ 0`,
`1 + σ * ν j * τ ≠ 0`, a tuple `(u_next, v_next, w_next)` satisfies `IsTwoLevelStep` if and only if
`u_next` solves `schurStepOp ... u_next = schurStepRHS ...` and `v_next`, `w_next` are given by
`auxHistoryUpdate`. -/
theorem isTwoLevelStep_iff_schur {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    {τ σ : ℝ} (hτ : τ ≠ 0) (hμ : ∀ i, 1 + σ * μ i * τ ≠ 0) (hν : ∀ j, 1 + σ * ν j * τ ≠ 0)
    (φ_n u_n u_next : H) (v_n v_next : Fin m → H) (w_n w_next : Fin l → H) :
    IsTwoLevelStep A α μ β ν τ σ φ_n u_n u_next v_n v_next w_n w_next ↔
      schurStepOp A α μ β ν τ σ u_next = schurStepRHS A α μ β ν τ σ φ_n u_n v_n w_n ∧
        (∀ i, v_next i = auxHistoryUpdate (μ i) τ σ u_next u_n (v_n i)) ∧
        ∀ j, w_next j = auxHistoryUpdate (ν j) τ σ u_next u_n (w_n j) := by
  rw [isTwoLevelStep_iff,
    forall_congr' fun i ↦ aux_step_eq_zero_iff hτ (hμ i) u_n u_next (v_n i) (v_next i),
    forall_congr' fun j ↦ aux_step_eq_zero_iff hτ (hν j) u_n u_next (w_n j) (w_next j)]
  refine ⟨fun ⟨hu, hv, hw⟩ ↦ ⟨?_, hv, hw⟩, fun ⟨hschur, hv, hw⟩ ↦ ⟨?_, hv, hw⟩⟩ <;>
  · have hbI : 1 + τ * ((∑ j, β j) * σ) -
        (∑ j, τ * (β j * ν j * (σ ^ 2 * τ / (1 + σ * ν j * τ)))) = schurCoeffI β ν τ σ := by
      rw [schurCoeffI_def, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, add_sub_assoc,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdj := hν j
      have hq : σ ^ 2 * τ / (1 + σ * ν j * τ) * (1 + σ * ν j * τ) = σ ^ 2 * τ :=
        div_mul_cancel₀ _ hdj
      have hr : β j / (1 + σ * ν j * τ) * (1 + σ * ν j * τ) = β j := div_mul_cancel₀ _ hdj
      refine mul_right_cancel₀ hdj ?_
      calc (τ * (β j * σ) - τ * (β j * ν j * (σ ^ 2 * τ / (1 + σ * ν j * τ)))) *
              (1 + σ * ν j * τ)
          = τ * β j * σ * (1 + σ * ν j * τ) -
              τ * β j * ν j * (σ ^ 2 * τ / (1 + σ * ν j * τ) * (1 + σ * ν j * τ)) := by ring
        _ = σ * τ * β j := by rw [hq]; ring
        _ = σ * τ * (β j / (1 + σ * ν j * τ) * (1 + σ * ν j * τ)) := by rw [hr]
        _ = σ * τ * (β j / (1 + σ * ν j * τ)) * (1 + σ * ν j * τ) := by ring
    have hbA : τ * σ + (∑ i, τ * (α i * (σ ^ 2 * τ / (1 + σ * μ i * τ)))) =
        σ * τ * schurCoeffA α μ τ σ := by
      rw [schurCoeffA_def, mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
      exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hdiff : schurStepOp A α μ β ν τ σ u_next -
          schurStepRHS A α μ β ν τ σ φ_n u_n v_n w_n =
        τ • ((1 / τ) • (u_next - u_n) + (∑ j, β j) • weightedState σ u_n u_next +
          A (weightedState σ u_n u_next) -
          (∑ j, (β j * ν j) • weightedState σ (w_n j) (w_next j)) +
          (∑ i, α i • A (weightedState σ (v_n i) (v_next i))) - φ_n) := by
      have hop : schurStepOp A α μ β ν τ σ u_next =
          u_next + (τ * ((∑ j, β j) * σ)) • u_next -
            (∑ j, (τ * (β j * ν j * (σ ^ 2 * τ / (1 + σ * ν j * τ)))) • u_next) +
            ((τ * σ) • A u_next +
              ∑ i, (τ * (α i * (σ ^ 2 * τ / (1 + σ * μ i * τ)))) • A u_next) := by
        rw [schurStepOp_apply, ← hbI, ← hbA, sub_smul, add_smul, add_smul, one_smul,
          Finset.sum_smul, Finset.sum_smul]
      have hrhs : schurStepRHS A α μ β ν τ σ φ_n u_n v_n w_n =
          u_n - (τ * ((∑ j, β j) * (1 - σ))) • u_n - (τ * (1 - σ)) • A u_n + τ • φ_n +
            ((∑ j, (τ * (β j * ν j * σ)) • auxHistoryCarry (ν j) τ σ u_n (w_n j)) +
              ∑ j, (τ * (β j * ν j * (1 - σ))) • w_n j) -
            ((∑ i, (τ * (α i * σ)) • A (auxHistoryCarry (μ i) τ σ u_n (v_n i))) +
              ∑ i, (τ * (α i * (1 - σ))) • A (v_n i)) := by
        rw [schurStepRHS_def, sub_smul, one_smul,
          show ((1 - σ) * τ * ∑ j, β j) = τ * ((∑ j, β j) * (1 - σ)) by ring,
          show (1 - σ) * τ = τ * (1 - σ) by ring]
        simp only [map_add, map_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul,
          mul_assoc]
      rw [hop, hrhs]
      simp only [hv, hw, weightedState_auxHistoryUpdate]
      simp only [weightedState_def, map_add, map_smul, smul_add, smul_sub, Finset.smul_sum,
        Finset.sum_add_distrib, smul_smul, mul_one_div_cancel hτ, one_smul, mul_assoc]
      abel
    first
    | exact sub_eq_zero.mp (hdiff.trans (by rw [sub_eq_zero.mpr hu, smul_zero]))
    | exact sub_eq_zero.mp ((smul_eq_zero_iff_right hτ).mp
        (hdiff.symm.trans (sub_eq_zero.mpr hschur)))

/-- Positivity (`B = B^* ≥ 0`) of `schurStepOp` for positive `A` and non-negative parameters. -/
theorem isPositive_schurStepOp {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) :
    (schurStepOp A α μ β ν τ σ).IsPositive :=
  (ContinuousLinearMap.isPositive_one.smul_of_nonneg
    (zero_le_one.trans (one_le_schurCoeffI hτ hσ hβ hν))).add
    (hA.smul_of_nonneg
      (mul_nonneg (mul_nonneg hσ hτ) (zero_le_one.trans (one_le_schurCoeffA hτ hσ hα hμ))))

/-- Uniform coercivity lower bound `schurCoeffI β ν τ σ * ‖u‖ ^ 2 ≤ ⟪schurStepOp ... u, u⟫_ℝ`. -/
theorem inner_schurStepOp_ge {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (u : H) :
    schurCoeffI β ν τ σ * ‖u‖ ^ 2 ≤ ⟪schurStepOp A α μ β ν τ σ u, u⟫_ℝ := by
  rw [schurStepOp_apply, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hA.inner_left_eq_inner_right]
  have hbA : 0 ≤ σ * τ * schurCoeffA α μ τ σ :=
    mul_nonneg (mul_nonneg hσ hτ) (zero_le_one.trans (one_le_schurCoeffA hτ hσ hα hμ))
  have hAu : 0 ≤ ⟪u, A u⟫_ℝ := by simpa using hA.re_inner_nonneg_right u
  linarith [mul_nonneg hbA hAu]

/-- Injectivity of `schurStepOp` on any real inner product space under non-negative parameters. -/
theorem injective_schurStepOp {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) :
    Function.Injective (schurStepOp A α μ β ν τ σ) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  have h1 : 1 ≤ schurCoeffI β ν τ σ := one_le_schurCoeffI hτ hσ hβ hν
  have hcoer := inner_schurStepOp_ge (β := β) (ν := ν) hA hτ hσ hα hμ u
  rw [hu, inner_zero_left] at hcoer
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
    (le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg ‖u‖)))

/-- Single-step uniqueness of `(u_next, v_next, w_next)` in `IsTwoLevelStep`. -/
theorem IsTwoLevelStep.unique_next {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    {φ_n u_n u₁ u₂ : H} {v_n v₁ v₂ : Fin m → H} {w_n w₁ w₂ : Fin l → H}
    (h₁ : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u₁ v_n v₁ w_n w₁)
    (h₂ : IsTwoLevelStep A α μ β ν τ σ φ_n u_n u₂ v_n v₂ w_n w₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have hden_μ : ∀ i, 1 + σ * μ i * τ ≠ 0 :=
    fun i ↦ by linarith [mul_nonneg (mul_nonneg hσ (hμ i)) hτ.le]
  have hden_ν : ∀ j, 1 + σ * ν j * τ ≠ 0 :=
    fun j ↦ by linarith [mul_nonneg (mul_nonneg hσ (hν j)) hτ.le]
  obtain ⟨hB₁, hv₁, hw₁⟩ := (isTwoLevelStep_iff_schur A α μ β ν hτ.ne' hden_μ hden_ν
    φ_n u_n u₁ v_n v₁ w_n w₁).mp h₁
  obtain ⟨hB₂, hv₂, hw₂⟩ := (isTwoLevelStep_iff_schur A α μ β ν hτ.ne' hden_μ hden_ν
    φ_n u_n u₂ v_n v₂ w_n w₂).mp h₂
  have hu : u₁ = u₂ := injective_schurStepOp hA hτ.le hσ hα hμ hβ hν (hB₁.trans hB₂.symm)
  subst hu
  exact ⟨rfl, funext fun i ↦ (hv₁ i).trans (hv₂ i).symm,
    funext fun j ↦ (hw₁ j).trans (hw₂ j).symm⟩

/-- **Strict positivity (`B = B^* > 0` and invertibility) of `schurStepOp`** on any complete real
Hilbert space whenever `A` is positive and `τ, σ, α i, μ i, β j, ν j` are non-negative. -/
theorem isStrictlyPositive_schurStepOp [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    (hA : A.IsPositive) {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) :
    IsStrictlyPositive (schurStepOp A α μ β ν τ σ) := by
  have hpos := isPositive_schurStepOp hA hτ hσ hα hμ hβ hν
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hpos.isSelfAdjoint, schurCoeffI β ν τ σ,
      lt_of_lt_of_le zero_lt_one (one_le_schurCoeffI hτ hσ hβ hν), fun u ↦ ?_⟩
  rw [RCLike.re_to_real, real_inner_comm]; exact inner_schurStepOp_ge hA hτ hσ hα hμ u

theorem isUnit_schurStepOp [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) :
    IsUnit (schurStepOp A α μ β ν τ σ) :=
  (isStrictlyPositive_schurStepOp hA hτ hσ hα hμ hβ hν).isUnit

theorem existsUnique_schurStepOp_eq [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    (hA : A.IsPositive) {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) (χ : H) :
    ∃! u_next : H, schurStepOp A α μ β ν τ σ u_next = χ := by
  have hunit := isUnit_schurStepOp hA hτ hσ hα hμ hβ hν
  refine ⟨Ring.inverse (schurStepOp A α μ β ν τ σ) χ,
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) χ, fun u hu ↦ ?_⟩
  have hleft := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) u
  change Ring.inverse (schurStepOp A α μ β ν τ σ) (schurStepOp A α μ β ν τ σ u) = u at hleft
  rw [hu] at hleft; exact hleft.symm

/-- One-step Schur-complement transition map `(u_n, v_n, w_n) ↦ (u_{n+1}, v_{n+1}, w_{n+1})`. -/
def twoLevelNextStep {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n : H) (s : H × (Fin m → H) × (Fin l → H)) : H × (Fin m → H) × (Fin l → H) :=
  let u_next := Ring.inverse (schurStepOp A α μ β ν τ σ)
    (schurStepRHS A α μ β ν τ σ φ_n s.1 s.2.1 s.2.2)
  (u_next, (fun i ↦ auxHistoryUpdate (μ i) τ σ u_next s.1 (s.2.1 i),
    fun j ↦ auxHistoryUpdate (ν j) τ σ u_next s.1 (s.2.2 j)))

theorem twoLevelNextStep_def {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (φ_n : H) (s : H × (Fin m → H) × (Fin l → H)) :
    twoLevelNextStep A α μ β ν τ σ φ_n s =
      let u_next := Ring.inverse (schurStepOp A α μ β ν τ σ)
        (schurStepRHS A α μ β ν τ σ φ_n s.1 s.2.1 s.2.2)
      (u_next, (fun i ↦ auxHistoryUpdate (μ i) τ σ u_next s.1 (s.2.1 i),
        fun j ↦ auxHistoryUpdate (ν j) τ σ u_next s.1 (s.2.2 j))) := rfl

/-- Executable discrete rollout `(u^n, v^n, w^n)` starting from `(u₀, 0, 0)` under `φ : ℕ → H`. -/
def twoLevelRollout {m l : ℕ} (A : H →L[ℝ] H) (α μ : Fin m → ℝ) (β ν : Fin l → ℝ)
    (τ σ : ℝ) (u₀ : H) (φ : ℕ → H) : ℕ → H × (Fin m → H) × (Fin l → H)
  | 0 => (u₀, (0, 0))
  | n + 1 => twoLevelNextStep A α μ β ν τ σ (φ n) (twoLevelRollout A α μ β ν τ σ u₀ φ n)

@[simp, grind =] theorem twoLevelRollout_zero {m l : ℕ} (A : H →L[ℝ] H)
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ : ℝ) (u₀ : H) (φ : ℕ → H) :
    twoLevelRollout A α μ β ν τ σ u₀ φ 0 = (u₀, (0, 0)) := rfl
@[simp, grind =] theorem twoLevelRollout_succ {m l : ℕ} (A : H →L[ℝ] H)
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ : ℝ) (u₀ : H) (φ : ℕ → H) (n : ℕ) :
    twoLevelRollout A α μ β ν τ σ u₀ φ (n + 1) =
      twoLevelNextStep A α μ β ν τ σ (φ n) (twoLevelRollout A α μ β ν τ σ u₀ φ n) := rfl

/-- On a complete Hilbert space with positive `A`, `0 < τ`, `0 ≤ σ`, and non-negative memory
parameters, `twoLevelRollout` solves `IsTwoLevelSchemeSolution`. -/
theorem isTwoLevelSchemeSolution_twoLevelRollout [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    (hA : A.IsPositive) {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    (u₀ : H) (φ : ℕ → H) :
    IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ
      (fun n ↦ (twoLevelRollout A α μ β ν τ σ u₀ φ n).1)
      (fun i n ↦ (twoLevelRollout A α μ β ν τ σ u₀ φ n).2.1 i)
      (fun j n ↦ (twoLevelRollout A α μ β ν τ σ u₀ φ n).2.2 j) := by
  have hunit := isUnit_schurStepOp hA hτ.le hσ hα hμ hβ hν
  have hden_μ : ∀ i, 1 + σ * μ i * τ ≠ 0 :=
    fun i ↦ by linarith [mul_nonneg (mul_nonneg hσ (hμ i)) hτ.le]
  have hden_ν : ∀ j, 1 + σ * ν j * τ ≠ 0 :=
    fun j ↦ by linarith [mul_nonneg (mul_nonneg hσ (hν j)) hτ.le]
  refine ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ ?_⟩
  rw [isTwoLevelStep_iff_schur A α μ β ν hτ.ne' hden_μ hden_ν]
  dsimp only [twoLevelRollout_succ, twoLevelNextStep_def]
  exact ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) _, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Uniqueness of trajectories of `IsTwoLevelSchemeSolution`. -/
theorem twoLevelSchemeSolution_unique {m l : ℕ} {A : H →L[ℝ] H} (hA : A.IsPositive)
    {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    {u₀ : H} {φ u₁ u₂ : ℕ → H} {v₁ v₂ : Fin m → ℕ → H} {w₁ w₂ : Fin l → ℕ → H}
    (h₁ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u₁ v₁ w₁)
    (h₂ : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u₂ v₂ w₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have hall : ∀ n, u₁ n = u₂ n ∧ (fun i ↦ v₁ i n) = (fun i ↦ v₂ i n) ∧
      (fun j ↦ w₁ j n) = (fun j ↦ w₂ j n) := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨h₁.init_u.trans h₂.init_u.symm, funext fun i ↦ (h₁.init_v i).trans (h₂.init_v i).symm,
        funext fun j ↦ (h₁.init_w j).trans (h₂.init_w j).symm⟩
    | succ n ih =>
      rcases ih with ⟨hu, hv, hw⟩
      have hs₁ := h₁.step n; rw [hu, hv, hw] at hs₁
      exact hs₁.unique_next hA hτ hσ hα hμ hβ hν (h₂.step n)
  exact ⟨funext fun n ↦ (hall n).1, funext fun i ↦ funext fun n ↦ congrFun (hall n).2.1 i,
    funext fun j ↦ funext fun n ↦ congrFun (hall n).2.2 j⟩

/-- **Global existence and uniqueness of discrete solutions of the two-level scheme** on any
complete real Hilbert space with positive `A`, `0 < τ`, `0 ≤ σ`, and non-negative parameters. -/
theorem existsUnique_twoLevelSchemeSolution [CompleteSpace H] {m l : ℕ} {A : H →L[ℝ] H}
    (hA : A.IsPositive) {α μ : Fin m → ℝ} {β ν : Fin l → ℝ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hα : ∀ i, 0 ≤ α i) (hμ : ∀ i, 0 ≤ μ i) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j)
    (u₀ : H) (φ : ℕ → H) :
    ∃! z : ℕ → H × (Fin m → H) × (Fin l → H),
      IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ
        (fun n ↦ (z n).1) (fun i n ↦ (z n).2.1 i) (fun j n ↦ (z n).2.2 j) := by
  refine ⟨twoLevelRollout A α μ β ν τ σ u₀ φ,
    isTwoLevelSchemeSolution_twoLevelRollout hA hτ hσ hα hμ hβ hν u₀ φ, fun z hz ↦ ?_⟩
  obtain ⟨hu, hv, hw⟩ := twoLevelSchemeSolution_unique hA hτ hσ hα hμ hβ hν hz
    (isTwoLevelSchemeSolution_twoLevelRollout hA hτ hσ hα hμ hβ hν u₀ φ)
  ext n : 1
  exact Prod.ext (congrFun hu n) (Prod.ext (funext fun i ↦ congrFun (congrFun hv i) n)
    (funext fun j ↦ congrFun (congrFun hw j) n))

end SchurRealization

/-! ### 5. Standing-Assumption Counterexamples on the 1D Dirichlet Laplacian & Non-Vacuity -/

section CounterexamplesAndWitnesses

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin m)` induced by a symmetric positive
definite matrix is strictly positive. -/
theorem isStrictlyPositive_toEuclideanLin_of_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) :
    IsStrictlyPositive M.toEuclideanLin.toContinuousLinearMap := by
  have hsym : M.IsSymm := hM.isHermitian.isSymm
  refine isStrictlyPositive_iff_pos_inner.mpr ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change y.ofLp ⬝ᵥ M *ᵥ x.ofLp = (M *ᵥ y.ofLp) ⬝ᵥ x.ofLp
    rw [dotProduct_comm (M *ᵥ y.ofLp) x.ofLp]
    exact hsym.dotProduct_mulVec_comm
  · cases m with
    | zero => exact (hx (Subsingleton.elim x 0)).elim
    | succ k =>
      have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
      have hxx : 0 < dotProduct x.ofLp x.ofLp := by
        simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hx_ne
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change 0 < dotProduct x.ofLp (M *ᵥ x.ofLp)
      exact lt_of_lt_of_le (mul_pos hM.isSymm_minEigenvalue_pos hxx)
        (hsym.minEigenvalue_mul_dotProduct_le x.ofLp)

/-- For any nonzero mesh width `h ≠ 0`, `Matrix.dirichletLaplacian1D m h` induces a strictly
positive operator on `EuclideanSpace ℝ (Fin m)`. -/
theorem isStrictlyPositive_dirichletLaplacian1D {m : ℕ} {h : ℝ} (hh : h ≠ 0) :
    IsStrictlyPositive (Matrix.dirichletLaplacian1D m h).toEuclideanLin.toContinuousLinearMap :=
  isStrictlyPositive_toEuclideanLin_of_posDef (Matrix.posDef_dirichletLaplacian1D m hh)

private theorem isTwoLevelStep_smul_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m l : ℕ} {A : H →L[ℝ] H} {e : H} {lam : ℝ} (he : A e = lam • e)
    (α μ : Fin m → ℝ) (β ν : Fin l → ℝ) (τ σ r_n c_n c_next : ℝ)
    (p_n p_next : Fin m → ℝ) (q_n q_next : Fin l → ℝ)
    (hu : (1 / τ) * (c_next - c_n) + (∑ j, β j) * (σ * c_next + (1 - σ) * c_n) +
      lam * (σ * c_next + (1 - σ) * c_n) -
      (∑ j, β j * ν j * (σ * q_next j + (1 - σ) * q_n j)) +
      (∑ i, α i * lam * (σ * p_next i + (1 - σ) * p_n i)) = r_n)
    (hv : ∀ i, (1 / τ) * (p_next i - p_n i) + μ i * (σ * p_next i + (1 - σ) * p_n i) -
      (σ * c_next + (1 - σ) * c_n) = 0)
    (hw : ∀ j, (1 / τ) * (q_next j - q_n j) + ν j * (σ * q_next j + (1 - σ) * q_n j) -
      (σ * c_next + (1 - σ) * c_n) = 0) :
    IsTwoLevelStep A α μ β ν τ σ (r_n • e) (c_n • e) (c_next • e)
      (fun i ↦ p_n i • e) (fun i ↦ p_next i • e) (fun j ↦ q_n j • e) (fun j ↦ q_next j • e) := by
  have hw_e (a b : ℝ) : weightedState σ (a • e) (b • e) = (σ * b + (1 - σ) * a) • e := by
    rw [weightedState_def, smul_smul, smul_smul, ← add_smul]
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [hw_e, ← sub_smul, map_smul, he, smul_smul, ← Finset.sum_smul]
    simp only [← add_smul, ← sub_smul]
    refine congrArg (· • e) ?_
    simp_rw [mul_comm _ lam]
    simpa only [mul_assoc] using hu
  · simp only [hw_e, ← sub_smul, smul_smul, ← add_smul]; rw [hv i, zero_smul]
  · simp only [hw_e, ← sub_smul, smul_smul, ← add_smul]; rw [hw j, zero_smul]

private theorem dirichletLaplacian1D_two_third_symm_mode :
    let A := (Matrix.dirichletLaplacian1D 2 (1 / 3)).toEuclideanLin.toContinuousLinearMap
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A u₀ = (9 : ℝ) • u₀ ∧ u₀ ≠ 0 ∧ ‖u₀‖ = Real.sqrt 2 ∧ ∀ c : ℝ, A ≠ c • 1 := by
  intro A u₀
  have hAu₀ : A u₀ = (9 : ℝ) • u₀ := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change (Matrix.dirichletLaplacian1D 2 (1 / 3) *ᵥ ![1, 1]) i = 9 * (![1, 1] : Fin 2 → ℝ) i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply] <;> norm_num
  have hnorm_sq : ‖u₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u₀]; norm_num
  have hnorm : ‖u₀‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg u₀), hnorm_sq]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hnonscalar : ∀ c : ℝ, A ≠ c • 1 := fun c hc ↦ by
    let e_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hAe_neg : (A e_neg).ofLp 0 = 27 := by
      change (Matrix.dirichletLaplacian1D 2 (1 / 3) *ᵥ ![1, -1]) 0 = 27
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply]; norm_num
    have hc_u₀ : (A u₀).ofLp 0 = c := by rw [hc]; simp [u₀]
    have hc_9 : (A u₀).ofLp 0 = 9 := by rw [hAu₀]; simp [u₀]
    have hc_eneg : (A e_neg).ofLp 0 = c := by rw [hc]; simp [e_neg]
    linarith
  exact ⟨hAu₀, hu₀_ne, hnorm, hnonscalar⟩

/-- **Standing-assumption counterexample to the `Finset.Icc 1 n` lower summation index**:
on `H = EuclideanSpace ℝ (Fin 2)` with the genuine 2-node 1D finite-difference Dirichlet Laplacian
`A = (Matrix.dirichletLaplacian1D 2 (1 / 3)).toEuclideanLin.toContinuousLinearMap`, positive
parameters `α = μ = β = ν = 1`, `τ = 1`, purely implicit weight `σ = 1 ∈ [1 / 2, 1]`, nonzero
initial profile `u₀ = WithLp.toLp 2 ![1, 1]`, and continuous forcing
`f(t) = max 0 (2 - t) • (1499 • u₀)`, every standing assumption of Sections 3--4 holds, a unique
discrete solution `(u, v, w)` exists, and the `Finset.Icc 1 n` bound fails at **both** `n = 0` and
`n = 1` (`Finset.Icc 1 1 = {1}` nonempty), even for the primary component norm `‖u (n + 1)‖`. -/
theorem printed_twoLevel_bound_false_on_dirichlet1D :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : H →L[ℝ] H :=
      (Matrix.dirichletLaplacian1D 2 (1 / 3)).toEuclideanLin.toContinuousLinearMap
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let ν : Fin 1 → ℝ := fun _ ↦ 1
    let τ : ℝ := 1
    let σ : ℝ := 1
    let u₀ : H := WithLp.toLp 2 ![1, 1]
    let f : ℝ → H := fun t ↦ max 0 (2 - t) • ((1499 : ℝ) • u₀)
    let φ : ℕ → H := sampledForcing f τ σ
    Module.finrank ℝ H = 2 ∧
      IsStrictlyPositive A ∧ A.IsPositive ∧ (∀ c : ℝ, A ≠ c • 1) ∧
      0 < τ ∧ σ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ u₀ ≠ 0 ∧ Continuous f ∧
      (∀ i, 0 < α i) ∧ (∀ i, 0 < μ i) ∧ (∀ j, 0 < β j) ∧ (∀ j, 0 < ν j) ∧
      (∃ u v w, IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w) ∧
      ∀ u v w, IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w →
        (¬ (memoryEnergyNorm A α β ν (u 1) (fun i ↦ v i 1) (fun j ↦ w j 1) ≤
            ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 0, τ * ‖φ k‖)) ∧
        (¬ (memoryEnergyNorm A α β ν (u 2) (fun i ↦ v i 2) (fun j ↦ w j 2) ≤
            ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 1, τ * ‖φ k‖)) ∧
        (¬ (‖u 1‖ ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 0, τ * ‖φ k‖)) ∧
        (¬ (‖u 2‖ ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 1, τ * ‖φ k‖)) := by
  intro H A α μ β ν τ σ u₀ f φ
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_dirichletLaplacian1D (by norm_num)
  have hA_pos : A.IsPositive := isPositive_of_isStrictlyPositive hA_sp
  obtain ⟨hAu₀, hu₀_ne, hnorm_u₀, hnonscalar⟩ := dirichletLaplacian1D_two_third_symm_mode
  change A u₀ = (9 : ℝ) • u₀ at hAu₀; change u₀ ≠ 0 at hu₀_ne
  change ‖u₀‖ = Real.sqrt 2 at hnorm_u₀
  have hf_cont : Continuous f :=
    (continuous_const.max (continuous_const.sub continuous_id)).smul continuous_const
  have hex : ∃ u v w, IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w :=
    ⟨_, _, _, isTwoLevelSchemeSolution_twoLevelRollout hA_pos one_pos zero_le_one
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      u₀ φ⟩
  refine ⟨finrank_euclideanSpace_fin, hA_sp, hA_pos, hnonscalar, one_pos, ⟨by norm_num, le_rfl⟩,
    hu₀_ne, hf_cont, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, hex,
    fun u v w hsol ↦ ?_⟩
  have hφ0 : φ 0 = (1499 : ℝ) • u₀ := by
    change f (weightedTimeNode 1 1 0) = (1499 : ℝ) • u₀; dsimp only [f]
    rw [weightedTimeNode_one_weight, timeGridNode_one,
      show max (0 : ℝ) (2 - 1) = 1 by norm_num, one_smul]
  have hφ1 : φ 1 = 0 := by
    change f (weightedTimeNode 1 1 1) = 0; dsimp only [f]
    rw [weightedTimeNode_one_weight, timeGridNode_def,
      show max (0 : ℝ) (2 - ((1 + 1 : ℕ) : ℝ) * 1) = 0 by norm_num, zero_smul]
  have hstep0_exact := isTwoLevelStep_smul_eigenvector hAu₀ α μ β ν τ σ 1499 1 100
    (fun _ ↦ 0) (fun _ ↦ 50) (fun _ ↦ 0) (fun _ ↦ 50) (by norm_num [α, β, ν, τ, σ])
    (fun _ ↦ by norm_num [μ, τ, σ]) (fun _ ↦ by norm_num [ν, τ, σ])
  have hstep0_sol : IsTwoLevelStep A α μ β ν τ σ ((1499 : ℝ) • u₀) ((1 : ℝ) • u₀) (u 1)
      (fun _ ↦ (0 : ℝ) • u₀) (fun i ↦ v i 1) (fun _ ↦ (0 : ℝ) • u₀) (fun j ↦ w j 1) := by
    have hs := hsol.step 0; rw [hφ0, hsol.init_u, funext hsol.init_v, funext hsol.init_w] at hs
    simpa only [one_smul, zero_smul] using hs
  obtain ⟨hu1, hv1, hw1⟩ := hstep0_sol.unique_next hA_pos one_pos zero_le_one
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    hstep0_exact
  have hstep1_exact := isTwoLevelStep_smul_eigenvector hAu₀ α μ β ν τ σ 0 100 (-20 / 3)
    (fun _ ↦ 50) (fun _ ↦ 65 / 3) (fun _ ↦ 50) (fun _ ↦ 65 / 3) (by norm_num [α, β, ν, τ, σ])
    (fun _ ↦ by norm_num [μ, τ, σ]) (fun _ ↦ by norm_num [ν, τ, σ])
  have hstep1_sol : IsTwoLevelStep A α μ β ν τ σ ((0 : ℝ) • u₀) ((100 : ℝ) • u₀) (u 2)
      (fun _ ↦ (50 : ℝ) • u₀) (fun i ↦ v i 2) (fun _ ↦ (50 : ℝ) • u₀) (fun j ↦ w j 2) := by
    have hs := hsol.step 1; rw [hφ1, hu1, hv1, hw1] at hs; simpa only [zero_smul] using hs
  obtain ⟨hu2, _, _⟩ := hstep1_sol.unique_next hA_pos one_pos zero_le_one
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    hstep1_exact
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu1_norm : ‖u 1‖ = 100 * Real.sqrt 2 := by
    rw [hu1, norm_smul, Real.norm_eq_abs, hnorm_u₀]; norm_num
  have hu2_norm : ‖u 2‖ = (20 / 3 : ℝ) * Real.sqrt 2 := by
    rw [hu2, norm_smul, Real.norm_eq_abs, hnorm_u₀]; norm_num
  have hrhs0 : ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 0, τ * ‖φ k‖ = Real.sqrt 2 := by
    rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.sum_empty, mul_zero, add_zero,
      hnorm_u₀]
  have hrhs1 : ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 1, τ * ‖φ k‖ = Real.sqrt 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton, hφ1, norm_zero, mul_zero, mul_zero, add_zero,
      hnorm_u₀]
  have hnot_u1 : ¬ (‖u 1‖ ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 0, τ * ‖φ k‖) := by
    rw [hu1_norm, hrhs0]; linarith
  have hnot_u2 : ¬ (‖u 2‖ ≤ ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.Icc 1 1, τ * ‖φ k‖) := by
    rw [hu2_norm, hrhs1]; linarith
  have hle_mem1 := norm_le_memoryEnergyNorm A (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (u 1) (fun i ↦ v i 1) (fun j ↦ w j 1)
  have hle_mem2 := norm_le_memoryEnergyNorm A (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (u 2) (fun i ↦ v i 2) (fun j ↦ w j 2)
  exact ⟨fun h ↦ hnot_u1 (hle_mem1.trans h), fun h ↦ hnot_u2 (hle_mem2.trans h), hnot_u1, hnot_u2⟩

/-- **Sharpness of `σ ≥ 1 / 2` for unconditional stability**: for every weight `σ ∈ [0, 1 / 2)`,
on the genuine 2-node 1D Dirichlet Laplacian `dirichletLaplacian1D 2 (1 / 3)` with
`α = μ = β = ν = 1` and homogeneous forcing `φ = 0`, there exist `τ > 0` and `u₀ ≠ 0` such that
the unique discrete solution amplifies strictly in a single step:
`‖u₀‖ < ‖u 1‖ ≤ memoryEnergyNorm A α β ν (u 1) (fun i ↦ v i 1) (fun j ↦ w j 1)`. -/
theorem twoLevel_explicit_unstable_of_sigma_lt_half {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : H →L[ℝ] H :=
      (Matrix.dirichletLaplacian1D 2 (1 / 3)).toEuclideanLin.toContinuousLinearMap
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let ν : Fin 1 → ℝ := fun _ ↦ 1
    ∃ (τ : ℝ) (u₀ : H) (u : ℕ → H) (v w : Fin 1 → ℕ → H),
      0 < τ ∧ u₀ ≠ 0 ∧
      IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ 0 u v w ∧
      ‖u₀‖ < ‖u 1‖ ∧
      ‖u₀‖ < memoryEnergyNorm A α β ν (u 1) (fun i ↦ v i 1) (fun j ↦ w j 1) := by
  intro H A α μ β ν
  have hA_pos : A.IsPositive :=
    isPositive_of_isStrictlyPositive (isStrictlyPositive_dirichletLaplacian1D (by norm_num))
  obtain ⟨hAu₀, hu₀_ne, _, _⟩ := dirichletLaplacian1D_two_third_symm_mode
  let u₀ : H := WithLp.toLp 2 ![1, 1]
  change A u₀ = (9 : ℝ) • u₀ at hAu₀; change u₀ ≠ 0 at hu₀_ne
  have hδ : 0 < 1 - 2 * σ := by linarith [hσ.2]
  let τ : ℝ := 2 / (1 - 2 * σ)
  have hτ : 0 < τ := div_pos two_pos hδ
  have hden1 : 0 < 1 + σ * τ := by nlinarith [hσ.1, hτ]
  have hden2 : 0 < 1 + 2 * σ * τ := by nlinarith [hσ.1, hτ]
  have hden9 : 0 < 1 + 9 * σ * τ := by nlinarith [hσ.1, hτ]
  let D : ℝ := (1 + 2 * σ * τ) * (1 + 9 * σ * τ)
  have hD_pos : 0 < D := mul_pos hden2 hden9
  let N : ℝ := 1 - (10 - 11 * σ) * τ - 18 * σ * (1 - σ) * τ ^ 2
  let c₁ : ℝ := N / D
  let u : ℕ → H := fun n ↦ (twoLevelRollout A α μ β ν τ σ u₀ 0 n).1
  let v : Fin 1 → ℕ → H := fun i n ↦ (twoLevelRollout A α μ β ν τ σ u₀ 0 n).2.1 i
  let w : Fin 1 → ℕ → H := fun j n ↦ (twoLevelRollout A α μ β ν τ σ u₀ 0 n).2.2 j
  have hsol : IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ 0 u v w :=
    isTwoLevelSchemeSolution_twoLevelRollout hA_pos hτ hσ.1
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      u₀ 0
  let q : ℝ := (1 + 2 * σ * τ) / (1 + σ * τ)
  have hq : q * (1 + σ * τ) = 1 + 2 * σ * τ := div_mul_cancel₀ _ hden1.ne'
  have hbI : schurCoeffI β ν τ σ = q := by
    rw [schurCoeffI_def, Fin.sum_univ_one]; dsimp only [β, ν, q]
    rw [mul_one, eq_div_iff hden1.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1.ne']
    ring
  have hbA : schurCoeffA α μ τ σ = q := by
    rw [schurCoeffA_def, Fin.sum_univ_one]; dsimp only [α, μ, q]
    rw [mul_one, eq_div_iff hden1.ne', add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1.ne']
    ring
  have hB_c1 : schurStepOp A α μ β ν τ σ (c₁ • u₀) = (N / (1 + σ * τ)) • u₀ := by
    rw [schurStepOp_apply, map_smul, hAu₀, hbI, hbA, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; rw [eq_div_iff hden1.ne']
    calc (q * c₁ + σ * τ * q * c₁ * 9) * (1 + σ * τ)
        = c₁ * ((q * (1 + σ * τ)) * (1 + 9 * σ * τ)) := by ring
      _ = c₁ * D := by rw [hq]
      _ = N := div_mul_cancel₀ N hD_pos.ne'
  have hRHS_0 : schurStepRHS A α μ β ν τ σ 0 u₀ 0 0 = (N / (1 + σ * τ)) • u₀ := by
    let r : ℝ := (1 / (1 + σ * τ)) * ((1 - σ) * τ)
    have hr : r * (1 + σ * τ) = (1 - σ) * τ := by
      dsimp only [r]; rw [mul_comm, ← mul_assoc, mul_one_div_cancel hden1.ne', one_mul]
    have hcarry : auxHistoryCarry 1 τ σ u₀ 0 = r • u₀ := by
      rw [auxHistoryCarry_def, mul_one, smul_zero, add_zero, smul_smul]
    rw [schurStepRHS_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp only [α, μ, β, ν, Pi.zero_apply]
    simp only [hcarry, smul_zero, add_zero, map_smul, hAu₀, mul_one, one_mul, smul_smul,
      ← sub_smul, ← add_smul]
    congr 1; rw [eq_div_iff hden1.ne']
    calc (1 - (1 - σ) * τ - (1 - σ) * τ * 9 + τ * (σ * r) - τ * (σ * r * 9)) * (1 + σ * τ)
        = (1 - 10 * (1 - σ) * τ) * (1 + σ * τ) - 8 * σ * τ * (r * (1 + σ * τ)) := by ring
      _ = (1 - 10 * (1 - σ) * τ) * (1 + σ * τ) - 8 * σ * τ * ((1 - σ) * τ) := by rw [hr]
      _ = N := by dsimp only [N]; ring
  have hden_one : ∀ _ : Fin 1, 1 + σ * (1 : ℝ) * τ ≠ 0 := fun _ ↦ by linarith [hden1]
  have hB_u1 : schurStepOp A α μ β ν τ σ (u 1) = schurStepRHS A α μ β ν τ σ 0 u₀ 0 0 := by
    have hs := hsol.step 0; rw [hsol.init_u, funext hsol.init_v, funext hsol.init_w] at hs
    exact ((isTwoLevelStep_iff_schur A α μ β ν hτ.ne' hden_one hden_one 0 u₀ (u 1) 0
      (fun i ↦ v i 1) 0 (fun j ↦ w j 1)).mp hs).1
  have hu1 : u 1 = c₁ • u₀ :=
    injective_schurStepOp hA_pos hτ.le hσ.1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (by rw [hB_u1, hRHS_0, hB_c1])
  have hτδ : τ * (1 - 2 * σ) = 2 := div_mul_cancel₀ 2 hδ.ne'
  have hND_mul : (N + D) * (1 - 2 * σ) = -(18 + 32 * σ) := by
    dsimp only [N, D]
    calc (1 - (10 - 11 * σ) * τ - 18 * σ * (1 - σ) * τ ^ 2 +
            (1 + 2 * σ * τ) * (1 + 9 * σ * τ)) * (1 - 2 * σ)
        = 2 * (1 - 2 * σ) - (10 + 14 * σ) * (τ * (1 - 2 * σ)) -
            18 * σ * τ * (1 - 2 * σ) * (τ * (1 - 2 * σ)) +
            18 * σ * τ * (1 - 2 * σ) * 2 := by ring
      _ = -(18 + 32 * σ) := by rw [hτδ]; ring
  have hND_neg : N + D < 0 := by nlinarith [hσ.1, hδ, hND_mul]
  have hc₁_gt_one : 1 < |c₁| := by
    have hc₁_lt : c₁ < -1 := by dsimp only [c₁]; rw [div_lt_iff₀ hD_pos]; linarith
    rw [abs_of_neg (by linarith)]; linarith
  have hlt_u1 : ‖u₀‖ < ‖u 1‖ := by
    rw [hu1, norm_smul, Real.norm_eq_abs]; nlinarith [norm_pos_iff.mpr hu₀_ne]
  have hle_mem := norm_le_memoryEnergyNorm A (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (u 1) (fun i ↦ v i 1) (fun j ↦ w j 1)
  exact ⟨τ, u₀, u, v, w, hτ, hu₀_ne, hsol, hlt_u1, hlt_u1.trans_le hle_mem⟩

/-- Infinite-dimensional Hilbert-space witness inhabiting `IsTwoLevelSchemeSolution`,
`isStrictlyPositive_schurStepOp`, and `twoLevel_scheme_unconditional_stability` simultaneously on
`lp (fun _ : ℕ ↦ ℝ) 2` with an infinite orthonormal basis and a non-scalar strictly positive
operator `A`. -/
theorem exists_infiniteDimensional_twoLevel_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (e : ℕ → E) (A : E →L[ℝ] E)
      (α μ : Fin 1 → ℝ) (β ν : Fin 1 → ℝ) (τ σ : ℝ)
      (u₀ : E) (φ u : ℕ → E) (v w : Fin 1 → ℕ → E),
      Orthonormal ℝ e ∧ IsStrictlyPositive A ∧ (∀ c : ℝ, A ≠ c • 1) ∧
      0 < τ ∧ (1 / 2 : ℝ) ≤ σ ∧ u₀ ≠ 0 ∧
      (∀ i, 0 < α i) ∧ (∀ i, 0 < μ i) ∧ (∀ j, 0 < β j) ∧ (∀ j, 0 < ν j) ∧
      IsStrictlyPositive (schurStepOp A α μ β ν τ σ) ∧
      IsTwoLevelSchemeSolution A α μ β ν τ σ u₀ φ u v w ∧
      ∀ n : ℕ,
        memoryEnergyNorm A α β ν (u (n + 1)) (fun i ↦ v i (n + 1)) (fun j ↦ w j (n + 1)) ≤
          ‖u₀‖ + 2 * σ * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  let P : E →L[ℝ] E := InnerProductSpace.rankOne ℝ (b 0) (b 0)
  let A : E →L[ℝ] E := (2 : ℝ) • 1 + (5 : ℝ) • P
  have hP_pos : P.IsPositive := InnerProductSpace.isPositive_rankOne_self (b 0)
  have hA_pos : A.IsPositive :=
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg (by norm_num)).add
      (hP_pos.smul_of_nonneg (by norm_num))
  have hA_sp : IsStrictlyPositive A := by
    refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨hA_pos.isSelfAdjoint, 2, by norm_num, fun x ↦ ?_⟩
    have hPx : 0 ≤ ⟪x, P x⟫_ℝ := hP_pos.inner_nonneg_right x
    have hexp : ⟪x, A x⟫_ℝ = 2 * ‖x‖ ^ 2 + 5 * ⟪x, P x⟫_ℝ := by
      change ⟪x, (2 : ℝ) • x + (5 : ℝ) • P x⟫_ℝ = _
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [RCLike.re_to_real, hexp]; linarith
  have hb00 : ⟪b 0, b 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb01 : ⟪b 0, b 1⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp b.orthonormal 0 1
  have hb11 : ⟪b 1, b 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have hnonscalar : ∀ c : ℝ, A ≠ c • 1 := fun c hc ↦ by
    have hc0 : ⟪A (b 0), b 0⟫_ℝ = c := by
      rw [hc]; change ⟪c • b 0, b 0⟫_ℝ = c; rw [inner_smul_left, RCLike.conj_to_real, hb00, mul_one]
    have hc1 : ⟪A (b 1), b 1⟫_ℝ = c := by
      rw [hc]; change ⟪c • b 1, b 1⟫_ℝ = c; rw [inner_smul_left, RCLike.conj_to_real, hb11, mul_one]
    have hAb0 : ⟪A (b 0), b 0⟫_ℝ = 7 := by
      change ⟪(2 : ℝ) • b 0 + (5 : ℝ) • P (b 0), b 0⟫_ℝ = 7
      simp only [P, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hb00]; norm_num
    have hAb1 : ⟪A (b 1), b 1⟫_ℝ = 2 := by
      change ⟪(2 : ℝ) • b 1 + (5 : ℝ) • P (b 1), b 1⟫_ℝ = 2
      simp only [P, InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hb11, hb01]; norm_num
    linarith
  let α : Fin 1 → ℝ := fun _ ↦ 3
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  let β : Fin 1 → ℝ := fun _ ↦ 2
  let ν : Fin 1 → ℝ := fun _ ↦ 4
  let τ : ℝ := 1 / 10
  let σ : ℝ := 3 / 4
  let φ : ℕ → E := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • b 1
  let u : ℕ → E := fun n ↦ (twoLevelRollout A α μ β ν τ σ (b 0) φ n).1
  let v : Fin 1 → ℕ → E := fun i n ↦ (twoLevelRollout A α μ β ν τ σ (b 0) φ n).2.1 i
  let w : Fin 1 → ℕ → E := fun j n ↦ (twoLevelRollout A α μ β ν τ σ (b 0) φ n).2.2 j
  have hα : ∀ i, 0 < α i := fun _ ↦ by norm_num [α]
  have hμ : ∀ i, 0 < μ i := fun _ ↦ by norm_num [μ]
  have hβ : ∀ j, 0 < β j := fun _ ↦ by norm_num [β]
  have hν : ∀ j, 0 < ν j := fun _ ↦ by norm_num [ν]
  have hτ : 0 < τ := by norm_num [τ]
  have hσ_half : (1 / 2 : ℝ) ≤ σ := by norm_num [σ]
  have hσ_nonneg : 0 ≤ σ := by norm_num [σ]
  have hsol := isTwoLevelSchemeSolution_twoLevelRollout hA_pos hτ hσ_nonneg
    (fun i ↦ (hα i).le) (fun i ↦ (hμ i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le) (b 0) φ
  exact ⟨E, inferInstance, inferInstance, inferInstance, b, A, α, μ, β, ν, τ, σ, b 0, φ, u, v, w,
    b.orthonormal, hA_sp, hnonscalar, hτ, hσ_half, b.orthonormal.ne_zero 0, hα, hμ, hβ, hν,
    isStrictlyPositive_schurStepOp hA_pos hτ.le hσ_nonneg
      (fun i ↦ (hα i).le) (fun i ↦ (hμ i).le) (fun j ↦ (hβ j).le) (fun j ↦ (hν j).le),
    hsol, fun n ↦ twoLevel_scheme_unconditional_stability hA_pos hτ hσ_half hα hμ hβ hν hsol n⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2111_14090
