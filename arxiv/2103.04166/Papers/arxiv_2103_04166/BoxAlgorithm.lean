module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Anh Nguyen, "Workload Balancing Among
   Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization",
   arXiv:2103.04166 (v1), https://arxiv.org/abs/2103.04166. Original paper copyright (c) 2021
   Duy Anh Nguyen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2103_04166.Algorithm
public import Papers.arxiv_2103_04166.Hyperrectangle

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Explicit Hyperrectangular Sequential Algorithm, Subproblems, and Convergence

This module formalizes the explicit summation-notation linear and mixed-binary linear
subproblems (``, ``) and Algorithm 2
(``) for hyperrectangular support sets from Section 4 (``)
of `arXiv:2103.04166v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Explicit box relaxed mixed-binary subproblem (``)**:
   - `IsBoxRelaxedLPFeasible` and `IsBoxRelaxedLPOptimal` over `(x, v, γ, τ, lam, η₁₀, η₂₀,
     η₁⁻, η₂⁻, η₁⁺, η₂⁺)` with explicit worker-pair summation notation.
   - Exact equivalence with `IsBoxCVaRReforDualFeasible` / `IsRelaxedApproxReforFeasible`,
     projection equivalence `exists_isBoxRelaxedLPFeasible_iff` onto
     `IsRelaxedAllocationFeasible (Convex.piBox l u) ...`, optimality equivalence
     `isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal`, attainment
     `exists_isBoxRelaxedLPOptimal`, and slack characterization when `0 < bigM`.
2. **Explicit box scaling linear program (``)**:
   - `IsBoxScalingLPFeasible` and `IsBoxScalingLPOptimal` over `((α, β), γ, τ, lam, η₁₀, η₂₀,
     η₁⁻, η₂⁻, η₁⁺, η₂⁺)` for fixed `x`.
   - Exact projection equivalence `exists_isBoxScalingLPFeasible_iff` onto `scalingSimplexSet J δ`,
     optimality equivalence `isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal`, attainment
     `exists_isBoxScalingLPOptimal`, and `sInf` optimal-value equality `sInf_boxScalingLP_eq`.
3. **Hyperrectangular sequential Algorithm 2 (``) and convergence**:
   - `IsHyperBoxSeqTrajectory` bundling all explicit primal and split box dual iterates solving
     `\eqref{eq:fix-alpha-beta}` and `\eqref{eq:fix-x}` at every step starting from
     `(uniformScalingMatrix J, uniformScalingMatrix J)`.
   - Bridge `toGenericSeqTrajectory` to `IsGenericSeqTrajectory (Convex.piBox l u) ...`,
     existence `exists_isHyperBoxSeqTrajectory`, monotonicity, boundedness above, convergence to
     a finite limit `g_lim`, finite-horizon stopping rule (`genericSeqStopStep`), zero-slack
     feasibility and reward lower bound on `Convex.piBox l u`, and an explicit finite-step
     intended-domain trajectory witness on `balancedFourTaskAssignment`.

## Main declarations

* `IsBoxRelaxedLPFeasible`, `IsBoxRelaxedLPOptimal`, `exists_isBoxRelaxedLPFeasible_iff`,
  `isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal`, `exists_isBoxRelaxedLPOptimal`,
  `eq_max_zero_of_isBoxRelaxedLPOptimal`
* `IsBoxScalingLPFeasible`, `IsBoxScalingLPOptimal`, `exists_isBoxScalingLPFeasible_iff`,
  `isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal`, `exists_isBoxScalingLPOptimal`,
  `sInf_boxScalingLP_eq`
* `IsHyperBoxSeqTrajectory`, `IsHyperBoxSeqTrajectory.toGenericSeqTrajectory`,
  `exists_isHyperBoxSeqTrajectory`, `monotone_seqObjVal_of_isHyperBoxSeqTrajectory`,
  `tendsto_seqObjVal_of_isHyperBoxSeqTrajectory`,
  `eventually_stopStep_lt_tol_of_isHyperBoxSeqTrajectory`,
  `isDRFairFeasible_and_le_of_isHyperBoxSeqTrajectory_zero_slack`,
  `balancedFourTask_hyperBoxSeqTrajectory_nonvacuity`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`, Section 4
  ``, lines 452–525):
  * Explicit fixed-`(α, β)` mixed-binary subproblem (``, lines 453–478):
    `IsBoxRelaxedLPFeasible`, `IsBoxRelaxedLPOptimal`, `exists_isBoxRelaxedLPFeasible_iff`,
    `isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal`, `exists_isBoxRelaxedLPOptimal`,
    `eq_max_zero_of_isBoxRelaxedLPOptimal`.
  * Explicit fixed-`x` scaling LP subproblem (``, lines 482–506):
    `IsBoxScalingLPFeasible`, `IsBoxScalingLPOptimal`, `exists_isBoxScalingLPFeasible_iff`,
    `isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal`, `exists_isBoxScalingLPOptimal`,
    `sInf_boxScalingLP_eq`.
  * Sequential algorithm for hyperrectangular support (``, lines 509–525):
    `IsHyperBoxSeqTrajectory`, `IsHyperBoxSeqTrajectory.toGenericSeqTrajectory`,
    `exists_isHyperBoxSeqTrajectory`, `monotone_seqObjVal_of_isHyperBoxSeqTrajectory`,
    `tendsto_seqObjVal_of_isHyperBoxSeqTrajectory`,
    `eventually_stopStep_lt_tol_of_isHyperBoxSeqTrajectory`,
    `isDRFairFeasible_and_le_of_isHyperBoxSeqTrajectory_zero_slack`,
    `balancedFourTask_hyperBoxSeqTrajectory_nonvacuity`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2103_04166/Errata.lean`: in
`Fair.tex:519` (`arXiv:2103.04166v1`), Algorithm 2's relative stopping test
`|g_t - g_{t-1}| / g_t < θ` requires `0 < g_t` when `g_t < 0`
(`counterexample_unguarded_stopping_ratio_nonpos`); `genericSeqStopStep` guards `0 < g_n`
explicitly.
-/

public section

namespace Papers.arxiv_2103_04166

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

private lemma sum_split_prod_eq_dotProduct {I : Type*} [Fintype I] (a b : I → ℝ) :
    (∑ i : I, (a i * b i)) = a ⬝ᵥ b := rfl

private lemma sum_sub_split_eq_dotProduct {I : Type*} [Fintype I] (u l η₁ η₂ : I → ℝ) :
    (∑ i : I, (u i * η₁ i - l i * η₂ i)) = u ⬝ᵥ η₁ - l ⬝ᵥ η₂ := by
  rw [Finset.sum_sub_distrib, dotProduct, dotProduct]

/-! ### 1. Explicit box dual bridge and fixed-`(α, β)` mixed-binary subproblem -/

section BoxRelaxedLP

private lemma isBoxCVaRReforDualFeasible_scaledWorkload_iff {I J : Type*} [Fintype I]
    {l u : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₁₀ η₂₀ (Sum.elim (fun p ↦ η₁m p.1 p.2) (fun p ↦ η₁p p.1 p.2))
        (Sum.elim (fun p ↦ η₂m p.1 p.2) (fun p ↦ η₂p p.1 p.2)) ↔
      (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
        (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
        (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        (∀ i, η₁₀ i - η₂₀ i + lam i = 0) := by
  rw [isBoxCVaRReforDualFeasible_iff]
  simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr,
    scaledWorkloadConst_inl, scaledWorkloadConst_inr]
  have hdot : ∀ a b : I → ℝ, u ⬝ᵥ a - l ⬝ᵥ b = ∑ i : I, (u i * a i - l i * b i) := fun a b ↦
    (sum_sub_split_eq_dotProduct u l a b).symm
  have hrhs₀ : γ - u ⬝ᵥ η₁₀ + l ⬝ᵥ η₂₀ = γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) := by
    rw [← hdot η₁₀ η₂₀]; ring
  have hrhs_m : ∀ j j', γ - u ⬝ᵥ η₁m j j' + l ⬝ᵥ η₂m j j' =
      γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i) := fun j j' ↦ by
    rw [← hdot (η₁m j j') (η₂m j j')]; ring
  have hrhs_p : ∀ j j', γ - u ⬝ᵥ η₁p j j' + l ⬝ᵥ η₂p j j' =
      γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i) := fun j j' ↦ by
    rw [← hdot (η₁p j j') (η₂p j j')]; ring
  have hvec_m : (∀ j j', ε • (η₁m j j' - η₂m j j' + lam) = scaledWorkloadVec α β x (.inl (j, j'))) ↔
      ∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j') := by
    refine ⟨fun h j j' i ↦ ?_, fun h j j' ↦ ?_⟩
    · have hi := congrFun (h j j') i
      simpa [Pi.smul_apply, smul_eq_mul, scaledWorkloadVec_inl_apply] using hi
    · ext i
      simpa [Pi.smul_apply, smul_eq_mul, scaledWorkloadVec_inl_apply] using h j j' i
  have hvec_p : (∀ j j', ε • (η₁p j j' - η₂p j j' + lam) = scaledWorkloadVec α β x (.inr (j, j'))) ↔
      ∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j) := by
    refine ⟨fun h j j' i ↦ ?_, fun h j j' ↦ ?_⟩
    · have hi := congrFun (h j j') i
      simpa [Pi.smul_apply, smul_eq_mul, scaledWorkloadVec_inr_apply] using hi
    · ext i
      simpa [Pi.smul_apply, smul_eq_mul, scaledWorkloadVec_inr_apply] using h j j' i
  have h0eq : η₁₀ - η₂₀ + lam = 0 ↔ ∀ i, η₁₀ i - η₂₀ i + lam i = 0 := by
    refine ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  simp only [hrhs₀, hrhs_m, hrhs_p, hvec_m, hvec_p, h0eq]
  have hsub_m : ∀ j j', -(α j j' * Δ) - (1 - ε) * τ = -(1 - ε) * τ - α j j' * Δ := fun _ _ ↦ by
    ring
  have hsub_p : ∀ j j', -(β j j' * Δ) - (1 - ε) * τ = -(1 - ε) * τ - β j j' * Δ := fun _ _ ↦ by
    ring
  simp only [hsub_m, hsub_p]
  tauto

private lemma isBoxCVaRReforDualFeasible_scaledWorkload_split_iff {I J : Type*} [Fintype I]
    {l u : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ} :
    IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      (∀ j j' i, 0 ≤ η₁ (.inl (j, j')) i) ∧ (∀ j j' i, 0 ≤ η₂ (.inl (j, j')) i) ∧
        (∀ j j' i, 0 ≤ η₁ (.inr (j, j')) i) ∧ (∀ j j' i, 0 ≤ η₂ (.inr (j, j')) i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁ (.inl (j, j')) i - l i * η₂ (.inl (j, j')) i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁ (.inr (j, j')) i - l i * η₂ (.inr (j, j')) i))) ∧
        (∀ j j' i, ε * (η₁ (.inl (j, j')) i - η₂ (.inl (j, j')) i + lam i) =
          α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁ (.inr (j, j')) i - η₂ (.inr (j, j')) i + lam i) =
          β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        (∀ i, η₁₀ i - η₂₀ i + lam i = 0) := by
  have heq₁ : Sum.elim (fun p : J × J ↦ η₁ (.inl p)) (fun p : J × J ↦ η₁ (.inr p)) = η₁ := by
    ext (⟨j, j'⟩ | ⟨j, j'⟩) i <;> rfl
  have heq₂ : Sum.elim (fun p : J × J ↦ η₂ (.inl p)) (fun p : J × J ↦ η₂ (.inr p)) = η₂ := by
    ext (⟨j, j'⟩ | ⟨j, j'⟩) i <;> rfl
  have h := isBoxCVaRReforDualFeasible_scaledWorkload_iff (l := l) (u := u) (ε := ε) (Δ := Δ)
    (α := α) (β := β) (x := x) (γ := γ) (τ := τ) (lam := lam) (η₁₀ := η₁₀) (η₂₀ := η₂₀)
    (η₁m := fun j j' ↦ η₁ (.inl (j, j'))) (η₂m := fun j j' ↦ η₂ (.inl (j, j')))
    (η₁p := fun j j' ↦ η₁ (.inr (j, j'))) (η₂p := fun j j' ↦ η₂ (.inr (j, j')))
  rwa [heq₁, heq₂] at h

/-- Feasibility predicate for the explicit summation-notation mixed-binary linear subproblem over a
hyperrectangular support set `[l, u]` at fixed scaling matrices `(α, β)`. -/
def IsBoxRelaxedLPFeasible {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
    (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
    (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
    (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
    (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
      ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
    (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
      ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
    (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
    (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
    τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
    (∀ i, η₁₀ i - η₂₀ i + lam i = 0) ∧
    γ + ∑ i : I, μ i * lam i ≤ v

/-- Definitional unfolding of `IsBoxRelaxedLPFeasible`. -/
theorem isBoxRelaxedLPFeasible_def {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) :
    IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p =
      (x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
        (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
        (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
        (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        (∀ i, η₁₀ i - η₂₀ i + lam i = 0) ∧
        γ + ∑ i : I, μ i * lam i ≤ v) := by rfl

/-- Logical equivalence expanding `IsBoxRelaxedLPFeasible`. -/
@[simp, grind =]
theorem isBoxRelaxedLPFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
        (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
        (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
        (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        (∀ i, η₁₀ i - η₂₀ i + lam i = 0) ∧
        γ + ∑ i : I, μ i * lam i ≤ v := by exact Iff.rfl

/-- Equivalence between `IsBoxRelaxedLPFeasible` and `IsRelaxedApproxReforFeasible` on
`boxConstraintMatrix I` and `boxConstraintRHS l u`. -/
theorem isBoxRelaxedLPFeasible_iff_isRelaxedApproxReforFeasible {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq I] {l u μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} {v γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsRelaxedApproxReforFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) μ ε Δ α β
        x v γ τ lam (Sum.elim η₁₀ η₂₀)
        (Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
          (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2))) := by
  have hsum_elim :
      (fun k : (J × J) ⊕ (J × J) ↦
        Sum.elim
          ((Sum.elim (fun p ↦ η₁m p.1 p.2) (fun p ↦ η₁p p.1 p.2)) k)
          ((Sum.elim (fun p ↦ η₂m p.1 p.2) (fun p ↦ η₂p p.1 p.2)) k)) =
      Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
        (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2)) := by
    ext k (i | i) <;> rcases k with ⟨j, j'⟩ | ⟨j, j'⟩ <;> rfl
  rw [isBoxRelaxedLPFeasible_iff, isRelaxedApproxReforFeasible_iff, ← hsum_elim,
    ← isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible,
    isBoxCVaRReforDualFeasible_scaledWorkload_iff, momentDualObj_def]
  simp only [sum_split_prod_eq_dotProduct, and_assoc]

/-- Optimality predicate for the explicit summation-notation mixed-binary linear subproblem at
fixed `(α, β)` maximizing `penalizedAllocationObj r bigM x v`. -/
def IsBoxRelaxedLPOptimal {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ bigM : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (v γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁m η₂m η₁p η₂p : J → J → I → ℝ) : Prop :=
  IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
    ∀ x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
      IsBoxRelaxedLPFeasible l u μ ε Δ α β x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
        penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v

/-- Definitional unfolding of `IsBoxRelaxedLPOptimal`. -/
theorem isBoxRelaxedLPOptimal_def {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ bigM : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (v γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁m η₂m η₁p η₂p : J → J → I → ℝ) :
    IsBoxRelaxedLPOptimal l u μ r ε Δ bigM α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p =
      (IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        ∀ x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
          IsBoxRelaxedLPFeasible l u μ ε Δ α β x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
            penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v) := by rfl

/-- Logical equivalence expanding `IsBoxRelaxedLPOptimal`. -/
@[simp, grind =]
theorem isBoxRelaxedLPOptimal_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ bigM : ℝ} {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} {v γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ}
    {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxRelaxedLPOptimal l u μ r ε Δ bigM α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        ∀ x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
          IsBoxRelaxedLPFeasible l u μ ε Δ α β x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
            penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v := by
  exact Iff.rfl

private lemma exists_isBoxRelaxedLPFeasible_iff_exists_isRelaxedApproxReforFeasible
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (l u μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    (∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
        IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ↔
      ∃ γ τ lam η₀ η,
        IsRelaxedApproxReforFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) μ ε Δ α β
          x v γ τ lam η₀ η := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, h⟩
    exact ⟨γ, τ, lam, Sum.elim η₁₀ η₂₀,
      Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
        (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2)),
      isBoxRelaxedLPFeasible_iff_isRelaxedApproxReforFeasible.mp h⟩
  · rintro ⟨γ, τ, lam, η₀, η, h⟩
    refine ⟨γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr,
      fun j j' ↦ η (.inl (j, j')) ∘ Sum.inl, fun j j' ↦ η (.inl (j, j')) ∘ Sum.inr,
      fun j j' ↦ η (.inr (j, j')) ∘ Sum.inl, fun j j' ↦ η (.inr (j, j')) ∘ Sum.inr,
      isBoxRelaxedLPFeasible_iff_isRelaxedApproxReforFeasible.mpr ?_⟩
    have hη₀ : Sum.elim (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) = η₀ := by ext (i | i) <;> rfl
    have hη : Sum.elim (fun p ↦ Sum.elim (η (.inl (p.1, p.2)) ∘ Sum.inl)
          (η (.inl (p.1, p.2)) ∘ Sum.inr))
        (fun p ↦ Sum.elim (η (.inr (p.1, p.2)) ∘ Sum.inl)
          (η (.inr (p.1, p.2)) ∘ Sum.inr)) = η := by
      ext (⟨j, j'⟩ | ⟨j, j'⟩) (i | i) <;> rfl
    rwa [hη₀, hη]

/-- **Exact projection equivalence for `IsBoxRelaxedLPFeasible`**: when `μ ∈ Convex.piBox l u`
and `ε ∈ Set.Ioo 0 1`, `(x, v)` admits feasible split box dual variables if and only if `(x, v)`
satisfies `IsRelaxedAllocationFeasible (Convex.piBox l u) μ ε Δ α β x v`. -/
theorem exists_isBoxRelaxedLPFeasible_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {ε Δ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    (∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
        IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ↔
      IsRelaxedAllocationFeasible (Convex.piBox l u) μ ε Δ α β x v := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [exists_isBoxRelaxedLPFeasible_iff_exists_isRelaxedApproxReforFeasible,
    exists_isRelaxedApproxReforFeasible_iff hΞ hμ' hε, matrixPolyhedron_boxConstraint_eq]

/-- **Exact optimality equivalence for `IsBoxRelaxedLPOptimal`**: when `μ ∈ Convex.piBox l u`
and `ε ∈ Set.Ioo 0 1`, optimality in the explicit box mixed-binary subproblem is equivalent to
feasibility together with `IsRelaxedAllocationOptimal (Convex.piBox l u) μ r ε Δ bigM α β x v`.
-/
theorem isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ bigM : ℝ}
    (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ}
    {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxRelaxedLPOptimal l u μ r ε Δ bigM α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsBoxRelaxedLPFeasible l u μ ε Δ α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        IsRelaxedAllocationOptimal (Convex.piBox l u) μ r ε Δ bigM α β x v := by
  rw [isBoxRelaxedLPOptimal_iff, isRelaxedAllocationOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, _, hmax⟩ ↦ ⟨hfeas, ?_⟩⟩
  · refine ⟨(exists_isBoxRelaxedLPFeasible_iff hμ hε α β x v).mp
      ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hfeas⟩, fun x' v' hfeas' ↦ ?_⟩
    obtain ⟨γ', τ', lam', η₁₀', η₂₀', η₁m', η₂m', η₁p', η₂p', hlp'⟩ :=
      (exists_isBoxRelaxedLPFeasible_iff hμ hε α β x' v').mpr hfeas'
    exact hmax x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' hlp'
  · intro x' v' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' hlp'
    exact hmax x' v' ((exists_isBoxRelaxedLPFeasible_iff hμ hε α β x' v').mp
      ⟨γ', τ', lam', η₁₀', η₂₀', η₁m', η₂m', η₁p', η₂p', hlp'⟩)

/-- **Unconditional attainment of the explicit box mixed-binary subproblem** whenever
`μ ∈ Convex.piBox l u`, `ε ∈ Set.Ioo 0 1`, and `0 ≤ bigM`. -/
theorem exists_isBoxRelaxedLPOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} (r : Matrix I J ℝ) {ε Δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) (hM : 0 ≤ bigM) (α β : Matrix J J ℝ) :
    ∃ x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
      IsBoxRelaxedLPOptimal l u μ r ε Δ bigM α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p := by
  obtain ⟨x, v, hopt⟩ :=
    exists_isRelaxedAllocationOptimal (Convex.piBox l u) μ r ε Δ hM α β
  obtain ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hfeas⟩ :=
    (exists_isBoxRelaxedLPFeasible_iff hμ hε α β x v).mpr
      (isRelaxedAllocationOptimal_iff.mp hopt).1
  exact ⟨x, v, γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p,
    (isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal hμ hε).mpr ⟨hfeas, hopt⟩⟩

/-- When `0 < bigM`, every optimal slack `v` in `IsBoxRelaxedLPOptimal` equals
`max 0 (worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x)`. -/
theorem eq_max_zero_of_isBoxRelaxedLPOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) (hM : 0 < bigM) {α β : Matrix J J ℝ} {x : Matrix I J ℝ}
    {v γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ}
    (hopt : IsBoxRelaxedLPOptimal l u μ r ε Δ bigM α β x v γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) :
    v = max 0 (worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x) :=
  eq_max_zero_of_isRelaxedAllocationOptimal hM
    ((isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal hμ hε).mp hopt).2

end BoxRelaxedLP

/-! ### 2. Explicit box fixed-`x` scaling linear program -/

section BoxScalingLP

/-- Feasibility predicate for the explicit summation-notation scaling linear program over a
hyperrectangular support set `[l, u]` at fixed allocation `x`. -/
def IsBoxScalingLPFeasible {I J : Type*} [Fintype I] [Fintype J]
    (l u : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) : Prop :=
  (α, β) ∈ scalingSimplexSet J δ ∧
    (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
    (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
    (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
    (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
      ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
    (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
      ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
    (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
    (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
    τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
    ∀ i, η₁₀ i - η₂₀ i + lam i = 0

/-- Definitional unfolding of `IsBoxScalingLPFeasible`. -/
theorem isBoxScalingLPFeasible_def {I J : Type*} [Fintype I] [Fintype J]
    (l u : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) :
    IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p =
      ((α, β) ∈ scalingSimplexSet J δ ∧
        (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
        (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
        (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        ∀ i, η₁₀ i - η₂₀ i + lam i = 0) := by rfl

/-- Logical equivalence expanding `IsBoxScalingLPFeasible`. -/
@[simp, grind =]
theorem isBoxScalingLPFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u : I → ℝ} {ε Δ δ : ℝ} {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      (α, β) ∈ scalingSimplexSet J δ ∧
        (∀ j j' i, 0 ≤ η₁m j j' i) ∧ (∀ j j' i, 0 ≤ η₂m j j' i) ∧
        (∀ j j' i, 0 ≤ η₁p j j' i) ∧ (∀ j j' i, 0 ≤ η₂p j j' i) ∧
        (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧
        (∀ j j', -(1 - ε) * τ - α j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁m j j' i - l i * η₂m j j' i))) ∧
        (∀ j j', -(1 - ε) * τ - β j j' * Δ ≤
          ε * (γ - ∑ i : I, (u i * η₁p j j' i - l i * η₂p j j' i))) ∧
        (∀ j j' i, ε * (η₁m j j' i - η₂m j j' i + lam i) = α j j' * (x i j - x i j')) ∧
        (∀ j j' i, ε * (η₁p j j' i - η₂p j j' i + lam i) = β j j' * (x i j' - x i j)) ∧
        τ ≤ γ - ∑ i : I, (u i * η₁₀ i - l i * η₂₀ i) ∧
        ∀ i, η₁₀ i - η₂₀ i + lam i = 0 := by exact Iff.rfl

/-- Equivalence between `IsBoxScalingLPFeasible` and `IsExplicitScalingLPFeasible` on
`boxConstraintMatrix I` and `boxConstraintRHS l u`. -/
theorem isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq I] {l u : I → ℝ} {ε Δ δ : ℝ} {x : Matrix I J ℝ}
    {α β : Matrix J J ℝ} {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsExplicitScalingLPFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε Δ δ
        x α β γ τ lam (Sum.elim η₁₀ η₂₀)
        (Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
          (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2))) := by
  have hsum_elim :
      (fun k : (J × J) ⊕ (J × J) ↦
        Sum.elim
          ((Sum.elim (fun p ↦ η₁m p.1 p.2) (fun p ↦ η₁p p.1 p.2)) k)
          ((Sum.elim (fun p ↦ η₂m p.1 p.2) (fun p ↦ η₂p p.1 p.2)) k)) =
      Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
        (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2)) := by
    ext k (i | i) <;> rcases k with ⟨j, j'⟩ | ⟨j, j'⟩ <;> rfl
  rw [isBoxScalingLPFeasible_iff, isExplicitScalingLPFeasible_iff, ← hsum_elim,
    ← isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible,
    isBoxCVaRReforDualFeasible_scaledWorkload_iff]

/-- Optimality predicate for the explicit summation-notation scaling linear program at fixed
allocation `x` minimizing `γ + ∑ i, μ i * lam i`. -/
def IsBoxScalingLPOptimal {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) : Prop :=
  IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
    ∀ α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
      IsBoxScalingLPFeasible l u ε Δ δ x α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
        γ + ∑ i : I, μ i * lam i ≤ γ' + ∑ i : I, μ i * lam' i

/-- Definitional unfolding of `IsBoxScalingLPOptimal`. -/
theorem isBoxScalingLPOptimal_def {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ)
    (lam η₁₀ η₂₀ : I → ℝ) (η₁m η₂m η₁p η₂p : J → J → I → ℝ) :
    IsBoxScalingLPOptimal l u μ ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p =
      (IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        ∀ α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
          IsBoxScalingLPFeasible l u ε Δ δ x α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
            γ + ∑ i : I, μ i * lam i ≤ γ' + ∑ i : I, μ i * lam' i) := by rfl

/-- Logical equivalence expanding `IsBoxScalingLPOptimal`. -/
@[simp, grind =]
theorem isBoxScalingLPOptimal_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u μ : I → ℝ} {ε Δ δ : ℝ} {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxScalingLPOptimal l u μ ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        ∀ α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
          IsBoxScalingLPFeasible l u ε Δ δ x α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' →
            γ + ∑ i : I, μ i * lam i ≤ γ' + ∑ i : I, μ i * lam' i := by exact Iff.rfl

private lemma exists_isBoxScalingLPFeasible_iff_exists_isExplicitScalingLPFeasible
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (l u : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) :
    (∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
        IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ↔
      ∃ γ τ lam η₀ η,
        IsExplicitScalingLPFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε Δ δ
          x α β γ τ lam η₀ η := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, h⟩
    exact ⟨γ, τ, lam, Sum.elim η₁₀ η₂₀,
      Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
        (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2)),
      isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible.mp h⟩
  · rintro ⟨γ, τ, lam, η₀, η, h⟩
    refine ⟨γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr,
      fun j j' ↦ η (.inl (j, j')) ∘ Sum.inl, fun j j' ↦ η (.inl (j, j')) ∘ Sum.inr,
      fun j j' ↦ η (.inr (j, j')) ∘ Sum.inl, fun j j' ↦ η (.inr (j, j')) ∘ Sum.inr,
      isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible.mpr ?_⟩
    have hη₀ : Sum.elim (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) = η₀ := by ext (i | i) <;> rfl
    have hη : Sum.elim (fun p ↦ Sum.elim (η (.inl (p.1, p.2)) ∘ Sum.inl)
          (η (.inl (p.1, p.2)) ∘ Sum.inr))
        (fun p ↦ Sum.elim (η (.inr (p.1, p.2)) ∘ Sum.inl)
          (η (.inr (p.1, p.2)) ∘ Sum.inr)) = η := by
      ext (⟨j, j'⟩ | ⟨j, j'⟩) (i | i) <;> rfl
    rwa [hη₀, hη]

/-- Projection equivalence for `IsBoxScalingLPFeasible` onto `scalingSimplexSet J δ`. -/
theorem exists_isBoxScalingLPFeasible_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {ε δ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) :
    (∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
        IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ↔
      (α, β) ∈ scalingSimplexSet J δ := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [exists_isBoxScalingLPFeasible_iff_exists_isExplicitScalingLPFeasible,
    exists_isExplicitScalingLPFeasible_iff hΞ hμ' hε]

/-- Equivalence between `IsBoxScalingLPOptimal` and `IsExplicitScalingLPOptimal` on
`boxConstraintMatrix I` and `boxConstraintRHS l u`. -/
theorem isBoxScalingLPOptimal_iff_isExplicitScalingLPOptimal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] {l u μ : I → ℝ} {ε Δ δ : ℝ} {x : Matrix I J ℝ} {α β : Matrix J J ℝ}
    {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxScalingLPOptimal l u μ ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsExplicitScalingLPOptimal (boxConstraintMatrix I) (boxConstraintRHS l u) μ ε Δ δ
        x α β γ τ lam (Sum.elim η₁₀ η₂₀)
        (Sum.elim (fun p ↦ Sum.elim (η₁m p.1 p.2) (η₂m p.1 p.2))
          (fun p ↦ Sum.elim (η₁p p.1 p.2) (η₂p p.1 p.2))) := by
  rw [isBoxScalingLPOptimal_iff, isExplicitScalingLPOptimal_iff,
    isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h α' β' γ' τ' lam' η₀' η' hfeas' ↦ ?_,
      fun h α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' hfeas' ↦ ?_⟩
  · have hη₀ : Sum.elim (η₀' ∘ Sum.inl) (η₀' ∘ Sum.inr) = η₀' := by ext (i | i) <;> rfl
    have hη : Sum.elim (fun p ↦ Sum.elim (η' (.inl (p.1, p.2)) ∘ Sum.inl)
          (η' (.inl (p.1, p.2)) ∘ Sum.inr))
        (fun p ↦ Sum.elim (η' (.inr (p.1, p.2)) ∘ Sum.inl)
          (η' (.inr (p.1, p.2)) ∘ Sum.inr)) = η' := by
      ext (⟨j, j'⟩ | ⟨j, j'⟩) (i | i) <;> rfl
    have hbox : IsBoxScalingLPFeasible l u ε Δ δ x α' β' γ' τ' lam'
        (η₀' ∘ Sum.inl) (η₀' ∘ Sum.inr)
        (fun j j' ↦ η' (.inl (j, j')) ∘ Sum.inl) (fun j j' ↦ η' (.inl (j, j')) ∘ Sum.inr)
        (fun j j' ↦ η' (.inr (j, j')) ∘ Sum.inl) (fun j j' ↦ η' (.inr (j, j')) ∘ Sum.inr) :=
      isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible.mpr (by rwa [hη₀, hη])
    simpa only [momentDualObj_def, sum_split_prod_eq_dotProduct] using
      h α' β' γ' τ' lam' (η₀' ∘ Sum.inl) (η₀' ∘ Sum.inr)
        (fun j j' ↦ η' (.inl (j, j')) ∘ Sum.inl) (fun j j' ↦ η' (.inl (j, j')) ∘ Sum.inr)
        (fun j j' ↦ η' (.inr (j, j')) ∘ Sum.inl) (fun j j' ↦ η' (.inr (j, j')) ∘ Sum.inr) hbox
  · have hexp := isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible.mp hfeas'
    simpa only [momentDualObj_def, sum_split_prod_eq_dotProduct] using
      h α' β' γ' τ' lam' (Sum.elim η₁₀' η₂₀')
        (Sum.elim (fun p ↦ Sum.elim (η₁m' p.1 p.2) (η₂m' p.1 p.2))
          (fun p ↦ Sum.elim (η₁p' p.1 p.2) (η₂p' p.1 p.2))) hexp

/-- **Exact equivalence between `IsBoxScalingLPOptimal` and `IsScalingSubproblemOptimal`** on
`Convex.piBox l u` with zero duality gap. -/
theorem isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {l u μ : I → ℝ} {ε Δ δ : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁m η₂m η₁p η₂p : J → J → I → ℝ} :
    IsBoxScalingLPOptimal l u μ ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ↔
      IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
        worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x = γ + ∑ i : I, μ i * lam i ∧
        IsScalingSubproblemOptimal (Convex.piBox l u) μ ε Δ δ x α β := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [isBoxScalingLPOptimal_iff_isExplicitScalingLPOptimal,
    isExplicitScalingLPOptimal_iff_isScalingSubproblemOptimal hΞ hμ' hε,
    ← isBoxScalingLPFeasible_iff_isExplicitScalingLPFeasible, matrixPolyhedron_boxConstraint_eq,
    momentDualObj_def, sum_split_prod_eq_dotProduct]

/-- **Attainment of the explicit box scaling linear program** when `μ ∈ Convex.piBox l u`,
`ε ∈ Set.Ioo 0 1`, and `δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹`. -/
theorem exists_isBoxScalingLPOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {ε δ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (Δ : ℝ) (x : Matrix I J ℝ) :
    ∃ α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
      IsBoxScalingLPOptimal l u μ ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p := by
  obtain ⟨α, β, hopt⟩ := exists_isScalingSubproblemOptimal (isCompact_piBox l u)
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩ hε hδ Δ x
  obtain ⟨_, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, _, hdual, _, _, hEq⟩ :=
    exists_worstCaseWorkloadCVaR_hyperrectangle_primal_max_and_lp_min hμ hε Δ α β x
  have hdual_scaled := isBoxCVaRReforDualFeasible_scaledWorkload_split_iff.mp hdual
  have hfeas : IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀
      (fun j j' ↦ η₁ (.inl (j, j'))) (fun j j' ↦ η₂ (.inl (j, j')))
      (fun j j' ↦ η₁ (.inr (j, j'))) (fun j j' ↦ η₂ (.inr (j, j'))) :=
    isBoxScalingLPFeasible_iff.mpr
      ⟨(isScalingSubproblemOptimal_iff.mp hopt).1, hdual_scaled⟩
  rw [momentDualObj_def, ← sum_split_prod_eq_dotProduct] at hEq
  exact ⟨α, β, γ, τ, lam, η₁₀, η₂₀,
    fun j j' ↦ η₁ (.inl (j, j')), fun j j' ↦ η₂ (.inl (j, j')),
    fun j j' ↦ η₁ (.inr (j, j')), fun j j' ↦ η₂ (.inr (j, j')),
    (isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal hμ hε).mpr ⟨hfeas, hEq, hopt⟩⟩

/-- **Optimal-value equality for the explicit box scaling linear program**: its infimum equals the
minimum of `worstCaseWorkloadCVaR (Convex.piBox l u) ...` over `scalingSimplexSet J δ`. -/
theorem sInf_boxScalingLP_eq {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {ε δ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (Δ : ℝ) (x : Matrix I J ℝ) :
    sInf {v : ℝ | ∃ α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
        IsBoxScalingLPFeasible l u ε Δ δ x α β γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p ∧
          v = γ + ∑ i : I, μ i * lam i} =
      sInf ((fun p : Matrix J J ℝ × Matrix J J ℝ ↦
          worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ p.1 p.2 x) ''
        scalingSimplexSet J δ) := by
  obtain ⟨α, β, γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hlp⟩ :=
    exists_isBoxScalingLPOptimal hμ hε hδ Δ x
  obtain ⟨hfeas, hEq, hsub⟩ :=
    (isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal hμ hε).mp hlp
  obtain ⟨_, hlp_min⟩ := isBoxScalingLPOptimal_iff.mp hlp
  obtain ⟨hsub_mem, hsub_min⟩ := isScalingSubproblemOptimal_iff.mp hsub
  have hL₁ : IsLeast {v : ℝ | ∃ α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p',
      IsBoxScalingLPFeasible l u ε Δ δ x α' β' γ' τ' lam' η₁₀' η₂₀' η₁m' η₂m' η₁p' η₂p' ∧
      v = γ' + ∑ i : I, μ i * lam' i} (γ + ∑ i : I, μ i * lam i) :=
    ⟨⟨α, β, γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hfeas, rfl⟩, by
      rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, hf', rfl⟩
      exact hlp_min _ _ _ _ _ _ _ _ _ _ _ hf'⟩
  have hL₂ : IsLeast ((fun p : Matrix J J ℝ × Matrix J J ℝ ↦
      worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ p.1 p.2 x) ''
      scalingSimplexSet J δ) (worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x) :=
    ⟨⟨(α, β), hsub_mem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hsub_min p hp⟩
  rw [hL₁.csInf_eq, hL₂.csInf_eq, hEq]

end BoxScalingLP

/-! ### 3. Algorithm 2 for hyperrectangular support sets and convergence -/

section HyperBoxSequentialAlgorithm

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Trajectory predicate for the alternating sequential box algorithm over a hyperrectangular
support set `[l, u]`: initialized at `(uniformScalingMatrix J, uniformScalingMatrix J)`, step `n`
solves the explicit mixed-binary box linear program `IsBoxRelaxedLPOptimal` at
`(αSeq n, βSeq n)` and updates `(αSeq (n + 1), βSeq (n + 1))` via the explicit continuous box
scaling linear program `IsBoxScalingLPOptimal` at `xSeq n`. -/
def IsHyperBoxSeqTrajectory (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ δ bigM : ℝ)
    (αSeq βSeq : ℕ → Matrix J J ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) : Prop :=
  αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
    (∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
      IsBoxRelaxedLPOptimal l u μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)
        γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ∧
    ∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
      IsBoxScalingLPOptimal l u μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))
        γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p

/-- Definitional unfolding of `IsHyperBoxSeqTrajectory`. -/
theorem isHyperBoxSeqTrajectory_def (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ δ bigM : ℝ)
    (αSeq βSeq : ℕ → Matrix J J ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) :
    IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq =
      (αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
        (∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
          IsBoxRelaxedLPOptimal l u μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)
            γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ∧
        ∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
          IsBoxScalingLPOptimal l u μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))
            γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) := by rfl

/-- Logical equivalence expanding `IsHyperBoxSeqTrajectory`. -/
@[grind =]
theorem isHyperBoxSeqTrajectory_iff {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ}
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ} :
    IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq ↔
      αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
        (∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
          IsBoxRelaxedLPOptimal l u μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)
            γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p) ∧
        ∀ n : ℕ, ∃ γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p,
          IsBoxScalingLPOptimal l u μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))
            γ τ lam η₁₀ η₂₀ η₁m η₂m η₁p η₂p := by exact Iff.rfl

variable [Nonempty J]

/-- Any hyperrectangular alternating trajectory `IsHyperBoxSeqTrajectory` induces an
`IsGenericSeqTrajectory` on `Convex.piBox l u`. -/
theorem IsHyperBoxSeqTrajectory.toGenericSeqTrajectory {l u μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    IsGenericSeqTrajectory (Convex.piBox l u) μ r ε Δ δ bigM αSeq βSeq xSeq vSeq := by
  obtain ⟨hα0, hβ0, hrel, hscale⟩ := isHyperBoxSeqTrajectory_iff.mp htraj
  refine isGenericSeqTrajectory_iff.mpr ⟨hα0, hβ0, fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hopt⟩ := hrel n
    exact ((isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal hμ hε).mp hopt).2
  · obtain ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hopt⟩ := hscale n
    exact ((isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal hμ hε).mp hopt).2.2

/-- Exact equivalence between `IsHyperBoxSeqTrajectory` and `IsGenericSeqTrajectory` on
`Convex.piBox l u` whenever `μ ∈ Convex.piBox l u` and `ε ∈ Set.Ioo 0 1`. -/
theorem isHyperBoxSeqTrajectory_iff_isGenericSeqTrajectory {l u μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ} :
    IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq ↔
      IsGenericSeqTrajectory (Convex.piBox l u) μ r ε Δ δ bigM αSeq βSeq xSeq vSeq := by
  refine ⟨fun h ↦ h.toGenericSeqTrajectory hμ hε, fun h ↦ ?_⟩
  obtain ⟨hα0, hβ0, hrel, hscale⟩ := isGenericSeqTrajectory_iff.mp h
  refine isHyperBoxSeqTrajectory_iff.mpr ⟨hα0, hβ0, fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p, hfeas⟩ :=
      (exists_isBoxRelaxedLPFeasible_iff hμ hε (αSeq n) (βSeq n) (xSeq n) (vSeq n)).mpr
        (isRelaxedAllocationOptimal_iff.mp (hrel n)).1
    exact ⟨γ, τ, lam, η₁₀, η₂₀, η₁m, η₂m, η₁p, η₂p,
      (isBoxRelaxedLPOptimal_iff_isRelaxedAllocationOptimal hμ hε).mpr ⟨hfeas, hrel n⟩⟩
  · obtain ⟨_, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, _, hdual, _, _, hEq⟩ :=
      exists_worstCaseWorkloadCVaR_hyperrectangle_primal_max_and_lp_min hμ hε Δ
        (αSeq (n + 1)) (βSeq (n + 1)) (xSeq n)
    have hdual_scaled := isBoxCVaRReforDualFeasible_scaledWorkload_split_iff.mp hdual
    have hfeas : IsBoxScalingLPFeasible l u ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))
        γ τ lam η₁₀ η₂₀ (fun j j' ↦ η₁ (.inl (j, j'))) (fun j j' ↦ η₂ (.inl (j, j')))
        (fun j j' ↦ η₁ (.inr (j, j'))) (fun j j' ↦ η₂ (.inr (j, j'))) :=
      isBoxScalingLPFeasible_iff.mpr
        ⟨(isScalingSubproblemOptimal_iff.mp (hscale n)).1, hdual_scaled⟩
    rw [momentDualObj_def, ← sum_split_prod_eq_dotProduct] at hEq
    exact ⟨γ, τ, lam, η₁₀, η₂₀,
      fun j j' ↦ η₁ (.inl (j, j')), fun j j' ↦ η₂ (.inl (j, j')),
      fun j j' ↦ η₁ (.inr (j, j')), fun j j' ↦ η₂ (.inr (j, j')),
      (isBoxScalingLPOptimal_iff_isScalingSubproblemOptimal hμ hε).mpr ⟨hfeas, hEq, hscale n⟩⟩

/-- **Existence of a hyperrectangular alternating trajectory** on `Convex.piBox l u` whenever
`μ ∈ Convex.piBox l u`, `ε ∈ Set.Ioo 0 1`, `δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹`, and
`0 ≤ bigM`. -/
theorem exists_isHyperBoxSeqTrajectory {l u μ : I → ℝ} (r : Matrix I J ℝ)
    {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (hM : 0 ≤ bigM) :
    ∃ αSeq βSeq xSeq vSeq, IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq := by
  obtain ⟨αSeq, βSeq, xSeq, vSeq, hgen⟩ :=
    exists_isGenericSeqTrajectory (I := I) (J := J) r (isCompact_piBox l u)
      ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩ hε hδ hM
  exact ⟨αSeq, βSeq, xSeq, vSeq,
    (isHyperBoxSeqTrajectory_iff_isGenericSeqTrajectory hμ hε).mpr hgen⟩

/-- **Objective monotonicity along hyperrectangular alternating trajectories**:
`seqObjVal r bigM xSeq vSeq` is monotone nondecreasing. -/
theorem monotone_seqObjVal_of_isHyperBoxSeqTrajectory {l u μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    Monotone (seqObjVal r bigM xSeq vSeq) :=
  monotone_seqObjVal_of_isGenericSeqTrajectory hδ (htraj.toGenericSeqTrajectory hμ hε)

/-- **Convergence of hyperrectangular alternating trajectories**: `seqObjVal r bigM xSeq vSeq`
converges to a finite limit `g_lim`, with consecutive differences tending to `0`. -/
theorem tendsto_seqObjVal_of_isHyperBoxSeqTrajectory {l u μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (hM : 0 ≤ bigM)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    ∃ g_lim : ℝ, Tendsto (seqObjVal r bigM xSeq vSeq) atTop (𝓝 g_lim) ∧
      (∀ n : ℕ, seqObjVal r bigM xSeq vSeq n ≤ g_lim) ∧
      Tendsto (fun n : ℕ ↦ |seqObjVal r bigM xSeq vSeq (n + 1) - seqObjVal r bigM xSeq vSeq n|)
        atTop (𝓝 0) :=
  tendsto_seqObjVal_of_isGenericSeqTrajectory hδ hM (htraj.toGenericSeqTrajectory hμ hε)

/-- **Finite-horizon stopping criterion for hyperrectangular alternating trajectories**: when
`seqObjVal` converges to `0 < g_lim`, for every tolerance `0 < θ` there exists `N ≥ 1` such that
for all iteration budgets `T > N`, `genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq)`
terminates at or before `N` with strictly positive objective value and relative gap `< θ`. -/
theorem eventually_stopStep_lt_tol_of_isHyperBoxSeqTrajectory {l u μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM θ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (hM : 0 ≤ bigM) (hθ : 0 < θ)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq)
    (hg_pos : 0 < ⨆ n, seqObjVal r bigM xSeq vSeq n) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ T : ℕ, N < T →
      1 ≤ genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq) ∧
        genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq) ≤ N ∧
        0 < seqObjVal r bigM xSeq vSeq
          (genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq)) ∧
        |seqObjVal r bigM xSeq vSeq (genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq)) -
            seqObjVal r bigM xSeq vSeq
              (genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq) - 1)| /
          seqObjVal r bigM xSeq vSeq (genericSeqStopStep T θ (seqObjVal r bigM xSeq vSeq)) < θ := by
  have htend := tendsto_atTop_ciSup (monotone_seqObjVal_of_isHyperBoxSeqTrajectory hμ hε hδ htraj)
    (bddAbove_range_seqObjVal_of_isGenericSeqTrajectory hM (htraj.toGenericSeqTrajectory hμ hε))
  exact eventually_genericSeqStopStep_lt_tol htend hg_pos hθ

/-- **Zero-slack feasibility and reward lower bound along hyperrectangular trajectories**:
whenever an iterate `n` achieves `vSeq n = 0` under `0 < δ`, `xSeq n` is feasible for the
distributionally robust problem on `Convex.piBox l u` and `seqObjVal r bigM xSeq vSeq n`
lower-bounds every optimal reward `allocationReward r x_dro`. -/
theorem isDRFairFeasible_and_le_of_isHyperBoxSeqTrajectory_zero_slack {l u μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsHyperBoxSeqTrajectory l u μ r ε Δ δ bigM αSeq βSeq xSeq vSeq)
    {n : ℕ} (hv : vSeq n = 0) :
    xSeq n ∈ taskAssignmentSet I J ∧
      xSeq n ∈ drFairAllocationSet (Convex.piBox l u) μ Δ ε ∧
      seqObjVal r bigM xSeq vSeq n = allocationReward r (xSeq n) ∧
      (∃ x_dro : Matrix I J ℝ, IsDRFairOptimal (Convex.piBox l u) μ r Δ ε x_dro) ∧
      ∀ x_dro : Matrix I J ℝ, IsDRFairOptimal (Convex.piBox l u) μ r Δ ε x_dro →
        seqObjVal r bigM xSeq vSeq n ≤ allocationReward r x_dro :=
  isDRFairFeasible_and_le_of_isGenericSeqTrajectory_zero_slack (isCompact_piBox l u)
    hε hδ_pos hδ (htraj.toGenericSeqTrajectory hμ hε) hv

/-- **Concrete multi-task/multi-worker non-vacuity of the hyperrectangular alternating algorithm**:
on the 4-task, 2-worker synthetic box `l = ![1, 1, 3, 3]`, `μ = ![2, 2, 4, 4]`, `u = ![3, 3, 5, 5]`
with `Δ = 5`, `ε = 1 / 20`, `δ = 1 / 4`, `bigM = 100`, and uniform positive reward `1`, there exists
a full convergent `IsHyperBoxSeqTrajectory` whose every iterate has zero slack `vSeq n = 0`, yields
a distributionally robust fair assignment with positive convergent limit `g_lim ≥ 4`, and terminates
within `θ = 10⁻⁴` for sufficiently large `T`. -/
theorem balancedFourTask_hyperBoxSeqTrajectory_nonvacuity :
    ∃ (αSeq βSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (xSeq : ℕ → Matrix (Fin 4) (Fin 2) ℝ)
      (vSeq : ℕ → ℝ) (g_lim : ℝ) (N : ℕ),
      IsHyperBoxSeqTrajectory ![1, 1, 3, 3] ![3, 3, 5, 5] ![2, 2, 4, 4]
        (Matrix.of fun _ _ ↦ (1 : ℝ)) (1 / 20) 5 (1 / 4) 100 αSeq βSeq xSeq vSeq ∧
      (∀ n : ℕ, vSeq n = 0 ∧ xSeq n ∈ taskAssignmentSet (Fin 4) (Fin 2) ∧
        xSeq n ∈ drFairAllocationSet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
          ![2, 2, 4, 4] 5 (1 / 20)) ∧
      Tendsto (seqObjVal (Matrix.of fun _ _ ↦ (1 : ℝ)) 100 xSeq vSeq) atTop (𝓝 g_lim) ∧
      4 ≤ g_lim ∧
      1 ≤ N ∧ ∀ T : ℕ, N < T →
        1 ≤ genericSeqStopStep T (10⁻¹ ^ 4)
            (seqObjVal (Matrix.of fun _ _ ↦ (1 : ℝ)) 100 xSeq vSeq) ∧
          genericSeqStopStep T (10⁻¹ ^ 4)
              (seqObjVal (Matrix.of fun _ _ ↦ (1 : ℝ)) 100 xSeq vSeq) ≤ N ∧
          0 < seqObjVal (Matrix.of fun _ _ ↦ (1 : ℝ)) 100 xSeq vSeq
            (genericSeqStopStep T (10⁻¹ ^ 4)
              (seqObjVal (Matrix.of fun _ _ ↦ (1 : ℝ)) 100 xSeq vSeq)) := by
  let l : Fin 4 → ℝ := ![1, 1, 3, 3]
  let u : Fin 4 → ℝ := ![3, 3, 5, 5]
  let μ : Fin 4 → ℝ := ![2, 2, 4, 4]
  let r : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hμ : μ ∈ Convex.piBox l u :=
    interior_subset (balancedFourTaskAssignment_nonvacuity r
      (isPosScaling_uniformScalingMatrix (Fin 2))).2.1
  have hε : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := by rw [Set.mem_Ioo]; norm_num
  have hδ_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hδ : (1 / 4 : ℝ) ≤ ((Fintype.card (Fin 2) : ℝ) ^ 2)⁻¹ := by
    simp only [Fintype.card_fin]; norm_num
  have hM_pos : (0 : ℝ) < 100 := by norm_num
  obtain ⟨αSeq, βSeq, xSeq, vSeq, htraj⟩ :=
    exists_isHyperBoxSeqTrajectory (I := Fin 4) (J := Fin 2) (Δ := 5) r hμ hε hδ hM_pos.le
  have hgen := htraj.toGenericSeqTrajectory hμ hε
  have hv_zero : ∀ n : ℕ, vSeq n = 0 := by
    intro n
    have hpos_n := isPosScaling_of_mem_scalingSimplexSet hδ_pos
      (mem_scalingSimplexSet_of_isGenericSeqTrajectory hδ hgen n)
    have hbal := balancedFourTaskAssignment_nonvacuity r hpos_n
    have hbal_cvar : balancedFourTaskAssignment ∈
        cvarFairAllocationSet (Convex.piBox l u) μ (1 / 20) 5 (αSeq n) (βSeq n) :=
      hbal.2.2.2.2.1
    have hbal_feas : IsRelaxedAllocationFeasible (Convex.piBox l u) μ (1 / 20) 5
        (αSeq n) (βSeq n) balancedFourTaskAssignment 0 :=
      isRelaxedAllocationFeasible_iff.mpr
        ⟨hbal.2.2.2.1, le_rfl, mem_cvarFairAllocationSet_iff.mp hbal_cvar⟩
    have hopt_n : IsRelaxedAllocationOptimal (Convex.piBox l u) μ r (1 / 20) 5 100
        (αSeq n) (βSeq n) (xSeq n) (vSeq n) :=
      (isGenericSeqTrajectory_iff.mp hgen).2.2.1 n
    have hobj_le : allocationReward r balancedFourTaskAssignment ≤
        allocationReward r (xSeq n) - 100 * vSeq n := by
      simpa [penalizedAllocationObj_apply] using
        (isRelaxedAllocationOptimal_iff.mp hopt_n).2 balancedFourTaskAssignment 0 hbal_feas
    have hrew_x : ∀ x ∈ taskAssignmentSet (Fin 4) (Fin 2), allocationReward r x = 4 := by
      intro x hx
      rw [allocationReward_apply]
      calc
        ∑ i : Fin 4, ∑ j : Fin 2, r i j * x i j
            = ∑ i : Fin 4, ∑ j : Fin 2, x i j := by simp [r]
        _ = ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hx.2 i
        _ = 4 := by norm_num
    have h1 := hrew_x balancedFourTaskAssignment hbal.2.2.2.1
    have hx_task :=
      (isRelaxedAllocationFeasible_iff.mp (isRelaxedAllocationOptimal_iff.mp hopt_n).1).1
    have h2 := hrew_x (xSeq n) hx_task
    have hv_nn :=
      (isRelaxedAllocationFeasible_iff.mp (isRelaxedAllocationOptimal_iff.mp hopt_n).1).2.1
    linarith
  have hdr_n : ∀ n : ℕ, vSeq n = 0 ∧ xSeq n ∈ taskAssignmentSet (Fin 4) (Fin 2) ∧
      xSeq n ∈ drFairAllocationSet (Convex.piBox l u) μ 5 (1 / 20) := by
    intro n
    obtain ⟨hx_task, hx_dr, _, _, _⟩ :=
      isDRFairFeasible_and_le_of_isHyperBoxSeqTrajectory_zero_slack hμ hε hδ_pos hδ htraj
        (hv_zero n)
    exact ⟨hv_zero n, hx_task, hx_dr⟩
  obtain ⟨g_lim, htend, hle_lim, _⟩ :=
    tendsto_seqObjVal_of_isHyperBoxSeqTrajectory hμ hε hδ hM_pos.le htraj
  have hg0 : seqObjVal r 100 xSeq vSeq 0 = 4 := by
    have hx0 := (hdr_n 0).2.1
    rw [seqObjVal_apply, penalizedAllocationObj_apply, hv_zero 0, mul_zero, sub_zero,
      allocationReward_apply]
    calc
      ∑ i : Fin 4, ∑ j : Fin 2, r i j * xSeq 0 i j
          = ∑ i : Fin 4, ∑ j : Fin 2, xSeq 0 i j := by simp [r]
      _ = ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hx0.2 i
      _ = 4 := by norm_num
  have hg_ge : 4 ≤ g_lim := hg0 ▸ hle_lim 0
  have hsup_eq : ⨆ n, seqObjVal r 100 xSeq vSeq n = g_lim :=
    tendsto_nhds_unique (tendsto_atTop_ciSup
      (monotone_seqObjVal_of_isHyperBoxSeqTrajectory hμ hε hδ htraj)
      (bddAbove_range_seqObjVal_of_isGenericSeqTrajectory hM_pos.le hgen)) htend
  have hsup_pos : 0 < ⨆ n, seqObjVal r 100 xSeq vSeq n := hsup_eq.symm ▸ (by linarith)
  obtain ⟨N, hN1, hN_spec⟩ := eventually_stopStep_lt_tol_of_isHyperBoxSeqTrajectory
    (θ := (10⁻¹ ^ 4 : ℝ)) hμ hε hδ hM_pos.le (by positivity) htraj hsup_pos
  exact ⟨αSeq, βSeq, xSeq, vSeq, g_lim, N, htraj, hdr_n, htend, hg_ge, hN1,
    fun T hT ↦ ⟨(hN_spec T hT).1, (hN_spec T hT).2.1, (hN_spec T hT).2.2.1⟩⟩

end HyperBoxSequentialAlgorithm

end Papers.arxiv_2103_04166
