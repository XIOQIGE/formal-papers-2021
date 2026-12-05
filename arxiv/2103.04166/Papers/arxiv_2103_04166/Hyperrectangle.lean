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

public import Papers.arxiv_2103_04166.BoxSupport
public import Papers.arxiv_2103_04166.Approximation

/-!
# Tractable CVaR Reformulations and Non-Vacuity for Hyperrectangular Support Sets

This module formalizes the explicit linear programming reformulations for hyperrectangular
service-time support sets from Section 4 (``) and the synthetic box-bound
construction and multi-task/multi-worker intended-domain non-vacuity from Section 5
(``) of `arXiv:2103.04166v1`:

1. **Hyperrectangular worst-case CVaR reformulation (Corollary 4.1)**:
   - `IsBoxCVaRReforDualFeasible` and its equivalence with `IsCVaRReforDualFeasible` on
     `(boxConstraintMatrix I, boxConstraintRHS l u)`.
   - Strong duality, simultaneous primal-dual attainment, and `sInf` LP reformulations for
     `worstCaseLinearCVaR` and `worstCaseWorkloadCVaR` (both `(J × J) ⊕ (J × J)` and
     `Fin (2 * nJ ^ 2)`-indexed, including strict-inequality and interior specializations).
2. **Conservative box mixed-binary linear program (``)**:
   - `IsBoxDRApproxReforFeasible`, `IsBoxDRApproxReforOptimal`, projection and optimality
     equivalences, attainment, and conservative feasibility and reward lower-bound guarantees.
3. **Section 5 synthetic box bounds and intended-domain joint non-vacuity**:
   - `syntheticLowerBound` and `syntheticUpperBound` with nonnegativity, containment, and
     interiority, plus explicit 4-task, 2-worker joint non-vacuity (`balancedFourTaskAssignment`).

All results are proved under standard Lean axioms.

## Main declarations

* `IsBoxCVaRReforDualFeasible`, `isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible`,
  `isCVaRReforDualFeasible_boxConstraint_iff`,
  `exists_worstCaseLinearCVaR_hyperrectangle_primal_max_and_lp_min`,
  `worstCaseLinearCVaR_hyperrectangle_eq_sInf_lp`,
  `exists_worstCaseWorkloadCVaR_hyperrectangle_primal_max_and_lp_min`,
  `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp`,
  `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_lt`,
  `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_mem_interior`,
  `worstCaseWorkloadCVaR_hyperrectangle_fin_eq_sInf_lp`
* `IsBoxDRApproxReforFeasible`, `IsBoxDRApproxReforOptimal`,
  `exists_isBoxDRApproxReforFeasible_iff`, `isBoxDRApproxReforOptimal_iff_isCVaRFairOptimal`,
  `exists_isBoxDRApproxReforOptimal`, `isDRFairFeasible_and_le_of_isBoxDRApproxReforOptimal`
* `syntheticLowerBound`, `syntheticUpperBound`, `syntheticLowerBound_nonneg`,
  `mem_piBox_synthetic`, `mem_interior_piBox_synthetic`,
  `balancedFourTaskAssignment`, `balancedFourTaskAssignment_nonvacuity`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Hyperrectangular Worst-Case CVaR Reformulation (``, Corollary 4.1,
    lines 405–434): `IsBoxCVaRReforDualFeasible`,
    `isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible`,
    `exists_worstCaseWorkloadCVaR_hyperrectangle_primal_max_and_lp_min`,
    `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp`,
    `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_lt`,
    `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_mem_interior`,
    `worstCaseWorkloadCVaR_hyperrectangle_fin_eq_sInf_lp`.
  * Conservative Box Mixed-Binary Program (``, lines 435–452):
    `IsBoxDRApproxReforFeasible`, `IsBoxDRApproxReforOptimal`,
    `exists_isBoxDRApproxReforFeasible_iff`, `isBoxDRApproxReforOptimal_iff_isCVaRFairOptimal`,
    `exists_isBoxDRApproxReforOptimal`, `isDRFairFeasible_and_le_of_isBoxDRApproxReforOptimal`.
  * Synthetic Box Setup and Multi-Worker Fairness (``, lines 543–554):
    `syntheticLowerBound`, `syntheticUpperBound`, `syntheticLowerBound_nonneg`,
    `mem_piBox_synthetic`, `mem_interior_piBox_synthetic`,
    `balancedFourTaskAssignment`, `balancedFourTaskAssignment_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Box dual feasibility and explicit LP reformulation of worst-case CVaR -/

section BoxCVaRReformulation

/-- Split-multiplier dual feasibility predicate for the linear programming reformulation of the
worst-case CVaR of `maxAffineLoss a b` over the box `Convex.piBox l u`. -/
def IsBoxCVaRReforDualFeasible {I κ : Type*} [Fintype I]
    (l u : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ)
    (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : κ → I → ℝ) : Prop :=
  (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧ (∀ k i, 0 ≤ η₁ k i) ∧ (∀ k i, 0 ≤ η₂ k i) ∧
    (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - u ⬝ᵥ η₁ k + l ⬝ᵥ η₂ k)) ∧
    (∀ k, ε • (η₁ k - η₂ k + lam) = a k) ∧
    τ ≤ γ - u ⬝ᵥ η₁₀ + l ⬝ᵥ η₂₀ ∧ η₁₀ - η₂₀ + lam = 0

/-- Definitional unfolding of `IsBoxCVaRReforDualFeasible`. -/
theorem isBoxCVaRReforDualFeasible_def {I κ : Type*} [Fintype I]
    (l u : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ)
    (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : κ → I → ℝ) :
    IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ =
      ((∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧ (∀ k i, 0 ≤ η₁ k i) ∧ (∀ k i, 0 ≤ η₂ k i) ∧
        (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - u ⬝ᵥ η₁ k + l ⬝ᵥ η₂ k)) ∧
        (∀ k, ε • (η₁ k - η₂ k + lam) = a k) ∧
        τ ≤ γ - u ⬝ᵥ η₁₀ + l ⬝ᵥ η₂₀ ∧ η₁₀ - η₂₀ + lam = 0) := by rfl

/-- Logical equivalence expanding `IsBoxCVaRReforDualFeasible`. -/
@[simp, grind =]
theorem isBoxCVaRReforDualFeasible_iff {I κ : Type*} [Fintype I]
    {l u : I → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁ η₂ : κ → I → ℝ} :
    IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) ∧ (∀ k i, 0 ≤ η₁ k i) ∧ (∀ k i, 0 ≤ η₂ k i) ∧
        (∀ k, b k - (1 - ε) * τ ≤ ε * (γ - u ⬝ᵥ η₁ k + l ⬝ᵥ η₂ k)) ∧
        (∀ k, ε • (η₁ k - η₂ k + lam) = a k) ∧
        τ ≤ γ - u ⬝ᵥ η₁₀ + l ⬝ᵥ η₂₀ ∧ η₁₀ - η₂₀ + lam = 0 := by exact Iff.rfl

/-- Split-multiplier box dual feasibility is equivalent to `IsCVaRReforDualFeasible` for
`boxConstraintMatrix I` and `boxConstraintRHS l u` with `Sum.elim`-packed multipliers. -/
theorem isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible {I κ : Type*} [Fintype I]
    [DecidableEq I] {l u : I → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ} {η₁ η₂ : κ → I → ℝ} :
    IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      IsCVaRReforDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε a b
        γ τ lam (Sum.elim η₁₀ η₂₀) (fun k ↦ Sum.elim (η₁ k) (η₂ k)) := by
  rw [isBoxCVaRReforDualFeasible_iff, isCVaRReforDualFeasible_iff]
  have h0 : (∀ m : I ⊕ I, 0 ≤ Sum.elim η₁₀ η₂₀ m) ↔ (∀ i, 0 ≤ η₁₀ i) ∧ (∀ i, 0 ≤ η₂₀ i) := by
    simp [Sum.forall]
  have hk : (∀ k, ∀ m : I ⊕ I, 0 ≤ Sum.elim (η₁ k) (η₂ k) m) ↔
      (∀ k i, 0 ≤ η₁ k i) ∧ (∀ k i, 0 ≤ η₂ k i) := by
    simp [Sum.forall, forall_and]
  have hrhs_k : ∀ k, γ - boxConstraintRHS l u ⬝ᵥ Sum.elim (η₁ k) (η₂ k) =
      γ - u ⬝ᵥ η₁ k + l ⬝ᵥ η₂ k := fun k ↦ by
    rw [boxConstraintRHS_dotProduct]; simp only [Sum.elim_inl, Sum.elim_inr]; ring
  have hrhs_0 : γ - boxConstraintRHS l u ⬝ᵥ Sum.elim η₁₀ η₂₀ = γ - u ⬝ᵥ η₁₀ + l ⬝ᵥ η₂₀ := by
    rw [boxConstraintRHS_dotProduct]; simp only [Sum.elim_inl, Sum.elim_inr]; ring
  have hmat_k : ∀ k, (boxConstraintMatrix I)ᵀ *ᵥ Sum.elim (η₁ k) (η₂ k) = η₁ k - η₂ k :=
    fun k ↦ by rw [boxConstraintMatrix_transpose_mulVec]; rfl
  have hmat_0 : (boxConstraintMatrix I)ᵀ *ᵥ Sum.elim η₁₀ η₂₀ = η₁₀ - η₂₀ := by
    rw [boxConstraintMatrix_transpose_mulVec]; rfl
  rw [h0, hk, hrhs_0, hmat_0]
  simp only [hrhs_k, hmat_k, and_assoc]

/-- Unpacking equivalence for `IsCVaRReforDualFeasible` on `boxConstraintMatrix I` and
`boxConstraintRHS l u` into left and right `I → ℝ` block multipliers. -/
theorem isCVaRReforDualFeasible_boxConstraint_iff {I κ : Type*} [Fintype I] [DecidableEq I]
    {l u : I → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {γ τ : ℝ} {lam : I → ℝ} {η₀ : I ⊕ I → ℝ} {η : κ → I ⊕ I → ℝ} :
    IsCVaRReforDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε a b
      γ τ lam η₀ η ↔
      IsBoxCVaRReforDualFeasible l u ε a b γ τ lam
        (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) (fun k ↦ η k ∘ Sum.inl) (fun k ↦ η k ∘ Sum.inr) := by
  have hη₀ : Sum.elim (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) = η₀ := by ext (i | i) <;> rfl
  have hη : (fun k ↦ Sum.elim (η k ∘ Sum.inl) (η k ∘ Sum.inr)) = η := by ext k (i | i) <;> rfl
  rw [isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible, hη₀, hη]

/-- Extracting `IsBoxCVaRReforDualFeasible` multipliers by projecting an `I ⊕ I`-indexed feasible
solution of `IsCVaRReforDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u)`. -/
theorem isBoxCVaRReforDualFeasible_of_isCVaRReforDualFeasible {I κ : Type*} [Fintype I]
    [DecidableEq I] {l u : I → ℝ} {ε : ℝ} {a : κ → I → ℝ} {b : κ → ℝ}
    {γ τ : ℝ} {lam : I → ℝ} {η₀ : I ⊕ I → ℝ} {η : κ → I ⊕ I → ℝ}
    (h : IsCVaRReforDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε a b
      γ τ lam η₀ η) :
    IsBoxCVaRReforDualFeasible l u ε a b γ τ lam
      (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) (fun k ↦ η k ∘ Sum.inl) (fun k ↦ η k ∘ Sum.inr) :=
  isCVaRReforDualFeasible_boxConstraint_iff.mp h

private lemma setOf_isBoxCVaRReforDualFeasible_obj_eq {I κ : Type*} [Fintype I] [DecidableEq I]
    (l u μ : I → ℝ) (ε : ℝ) (a : κ → I → ℝ) (b : κ → ℝ) :
    {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : κ → I → ℝ),
      IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ v = momentDualObj μ γ lam} =
    {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : I ⊕ I → ℝ) (η : κ → I ⊕ I → ℝ),
      IsCVaRReforDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) ε a b
        γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} := by
  ext v
  refine ⟨fun ⟨γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hbox, hv⟩ ↦ ?_,
    fun ⟨γ, τ, lam, η₀, η, hdual, hv⟩ ↦ ?_⟩
  · exact ⟨γ, τ, lam, Sum.elim η₁₀ η₂₀, fun k ↦ Sum.elim (η₁ k) (η₂ k),
      isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible.mp hbox, hv⟩
  · exact ⟨γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr, fun k ↦ η k ∘ Sum.inl,
      fun k ↦ η k ∘ Sum.inr, isCVaRReforDualFeasible_boxConstraint_iff.mp hdual, hv⟩

/-- **Strong duality and simultaneous primal-dual attainment for `worstCaseLinearCVaR` on a
hyperrectangle**: when `μ ∈ Convex.piBox l u` and `ε ∈ Set.Ioo 0 1`, there exist a worst-case
probability measure `Q_star` and optimal split-multiplier LP variables attaining
`worstCaseLinearCVaR (Convex.piBox l u) μ ε a b` with zero duality gap. -/
theorem exists_worstCaseLinearCVaR_hyperrectangle_primal_max_and_lp_min {I κ : Type*}
    [Fintype I] [Fintype κ] [Nonempty κ] {l u μ : I → ℝ} {ε : ℝ}
    (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (a : κ → I → ℝ) (b : κ → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : κ → I → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Convex.piBox l u) μ ∧
      IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ cvar Q ε (maxAffineLoss a b)) ''
          meanSupportAmbiguitySet (Convex.piBox l u) μ)
        (cvar Q_star ε (maxAffineLoss a b)) ∧
      IsLeast
        {v : ℝ | ∃ (γ' τ' : ℝ) (lam' η₁₀' η₂₀' : I → ℝ) (η₁' η₂' : κ → I → ℝ),
          IsBoxCVaRReforDualFeasible l u ε a b γ' τ' lam' η₁₀' η₂₀' η₁' η₂' ∧
            v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      cvar Q_star ε (maxAffineLoss a b) = momentDualObj μ γ lam := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  obtain ⟨Q_star, γ, τ, lam, η₀, η, hQ, hdual, hMax, hMin, hEq⟩ :=
    exists_worstCaseLinearCVaR_primal_max_and_lp_min hΞ hμ' hε a b
  rw [matrixPolyhedron_boxConstraint_eq] at hQ hMax
  rw [← setOf_isBoxCVaRReforDualFeasible_obj_eq] at hMin
  exact ⟨Q_star, γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr, fun k ↦ η k ∘ Sum.inl,
    fun k ↦ η k ∘ Sum.inr, hQ, isCVaRReforDualFeasible_boxConstraint_iff.mp hdual,
    hMax, hMin, hEq⟩

/-- **Explicit box LP reformulation of `worstCaseLinearCVaR`**: when `μ ∈ Convex.piBox l u`
and `ε ∈ Set.Ioo 0 1`, `worstCaseLinearCVaR (Convex.piBox l u) μ ε a b` equals the infimal
objective `momentDualObj μ γ lam` over `IsBoxCVaRReforDualFeasible`. -/
theorem worstCaseLinearCVaR_hyperrectangle_eq_sInf_lp {I κ : Type*} [Fintype I] [Fintype κ]
    [Nonempty κ] {l u μ : I → ℝ} {ε : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) (a : κ → I → ℝ) (b : κ → ℝ) :
    worstCaseLinearCVaR (Convex.piBox l u) μ ε a b =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : κ → I → ℝ),
        IsBoxCVaRReforDualFeasible l u ε a b γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
          v = momentDualObj μ γ lam} := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [← matrixPolyhedron_boxConstraint_eq l u, setOf_isBoxCVaRReforDualFeasible_obj_eq]
  exact worstCaseLinearCVaR_eq_sInf_lp hΞ hμ' hε a b

/-- **Strong duality and simultaneous primal-dual attainment for `worstCaseWorkloadCVaR` on a
hyperrectangle**: when `μ ∈ Convex.piBox l u` and `ε ∈ Set.Ioo 0 1`, there exist a worst-case
ambiguity measure `Q_star` and optimal split-multiplier LP variables attaining
`worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x` and the box LP minimum. -/
theorem exists_worstCaseWorkloadCVaR_hyperrectangle_primal_max_and_lp_min {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty J] {l u μ : I → ℝ} {ε : ℝ}
    (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
      (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Convex.piBox l u) μ ∧
      IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦
            cvar Q ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ))) ''
          meanSupportAmbiguitySet (Convex.piBox l u) μ)
        (cvar Q_star ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ))) ∧
      IsLeast
        {v : ℝ | ∃ (γ' τ' : ℝ) (lam' η₁₀' η₂₀' : I → ℝ)
          (η₁' η₂' : (J × J) ⊕ (J × J) → I → ℝ),
          IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
            γ' τ' lam' η₁₀' η₂₀' η₁' η₂' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x = momentDualObj μ γ lam := by
  obtain ⟨Q_star, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hQ, hdual, hMax, hMin, hEq⟩ :=
    exists_worstCaseLinearCVaR_hyperrectangle_primal_max_and_lp_min hμ hε
      (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
  refine ⟨Q_star, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hQ, hdual, hMax, hMin, ?_⟩
  rw [worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def, hMax.csSup_eq, hEq]

/-- **Explicit linear programming reformulation of `worstCaseWorkloadCVaR` over a hyperrectangular
support set**: for `μ ∈ Convex.piBox l u` and `ε ∈ Set.Ioo 0 1`, `worstCaseWorkloadCVaR`
equals the infimum of `momentDualObj μ γ lam` over `IsBoxCVaRReforDualFeasible`. -/
theorem worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {l u μ : I → ℝ} {ε : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
        (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ v = momentDualObj μ γ lam} := by
  rw [worstCaseWorkloadCVaR_def]
  exact worstCaseLinearCVaR_hyperrectangle_eq_sInf_lp hμ hε
    (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)

/-- **Strict coordinatewise specialization of `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp`**:
under `∀ i, l i < μ i ∧ μ i < u i` and `ε ∈ Set.Ioo 0 1`, `worstCaseWorkloadCVaR` equals the
infimal box LP objective. -/
theorem worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_lt {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty J] {l u μ : I → ℝ} {ε : ℝ}
    (hlt : ∀ i, l i < μ i ∧ μ i < u i) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
        (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ v = momentDualObj μ γ lam} :=
  worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp
    (Convex.mem_piBox_iff.mpr fun i ↦ ⟨(hlt i).1.le, (hlt i).2.le⟩) hε Δ α β x

/-- **Topological-interior specialization of `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp`**:
under `μ ∈ interior (Convex.piBox l u)` and `ε ∈ Set.Ioo 0 1`, `worstCaseWorkloadCVaR` equals
the infimal box LP objective. -/
theorem worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp_of_mem_interior {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty J] {l u μ : I → ℝ} {ε : ℝ}
    (hμ : μ ∈ interior (Convex.piBox l u)) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
        (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ v = momentDualObj μ γ lam} :=
  worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp (interior_subset hμ) hε Δ α β x

/-- **Row-major `Fin (2 * nJ ^ 2)`-indexed linear programming reformulation of
`worstCaseWorkloadCVaR` over a hyperrectangle**: for `nJ ≠ 0` workers, `worstCaseWorkloadCVaR`
equals the infimum of `momentDualObj μ γ lam` over split multipliers `η₁, η₂` indexed by
`Fin (2 * nJ ^ 2)`. -/
theorem worstCaseWorkloadCVaR_hyperrectangle_fin_eq_sInf_lp {I : Type*} [Fintype I] {nJ : ℕ}
    [NeZero nJ] {l u μ : I → ℝ} {ε : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) :
    worstCaseWorkloadCVaR (Convex.piBox l u) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
        (η₁ η₂ : Fin (2 * nJ ^ 2) → I → ℝ),
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVecFin α β x)
          (scaledWorkloadConstFin α β Δ) γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
          v = momentDualObj μ γ lam} := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [← matrixPolyhedron_boxConstraint_eq l u, setOf_isBoxCVaRReforDualFeasible_obj_eq]
  exact worstCaseWorkloadCVaR_fin_eq_sInf_lp hΞ hμ' hε Δ α β x

end BoxCVaRReformulation

/-! ### 2. Conservative mixed-binary linear program on a hyperrectangle -/

section BoxConservativeLP

/-- Feasibility predicate for the conservative mixed-binary linear program over a hyperrectangular
support set at fixed scaling matrices `(α, β)`. -/
def IsBoxDRApproxReforFeasible {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧
    IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
      γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
    momentDualObj μ γ lam ≤ 0

/-- Definitional unfolding of `IsBoxDRApproxReforFeasible`. -/
theorem isBoxDRApproxReforFeasible_def {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ) :
    IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ =
      (x ∈ taskAssignmentSet I J ∧
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ momentDualObj μ γ lam ≤ 0) := by rfl

/-- Logical equivalence expanding `IsBoxDRApproxReforFeasible`. -/
@[simp, grind =]
theorem isBoxDRApproxReforFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ} :
    IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      x ∈ taskAssignmentSet I J ∧
        IsBoxCVaRReforDualFeasible l u ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₁₀ η₂₀ η₁ η₂ ∧ momentDualObj μ γ lam ≤ 0 := by exact Iff.rfl

/-- Optimality predicate for the conservative mixed-binary linear program over a hyperrectangular
support set at fixed scaling `(α, β)`: `(x, γ, τ, lam, η₁₀, η₂₀, η₁, η₂)` is feasible and
maximizes `allocationReward r x` over all feasible tuples. -/
def IsBoxDRApproxReforOptimal {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ) : Prop :=
  IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
    ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' η₁₀' η₂₀' : I → ℝ)
      (η₁' η₂' : (J × J) ⊕ (J × J) → I → ℝ),
      IsBoxDRApproxReforFeasible l u μ ε Δ α β x' γ' τ' lam' η₁₀' η₂₀' η₁' η₂' →
        allocationReward r x' ≤ allocationReward r x

/-- Definitional unfolding of `IsBoxDRApproxReforOptimal`. -/
theorem isBoxDRApproxReforOptimal_def {I J : Type*} [Fintype I] [Fintype J]
    (l u μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
    (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ) :
    IsBoxDRApproxReforOptimal l u μ r ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ =
      (IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
        ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' η₁₀' η₂₀' : I → ℝ)
          (η₁' η₂' : (J × J) ⊕ (J × J) → I → ℝ),
          IsBoxDRApproxReforFeasible l u μ ε Δ α β x' γ' τ' lam' η₁₀' η₂₀' η₁' η₂' →
            allocationReward r x' ≤ allocationReward r x) := by rfl

/-- Logical equivalence expanding `IsBoxDRApproxReforOptimal`. -/
@[simp, grind =]
theorem isBoxDRApproxReforOptimal_iff {I J : Type*} [Fintype I] [Fintype J]
    {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ}
    {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ} :
    IsBoxDRApproxReforOptimal l u μ r ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
        ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' η₁₀' η₂₀' : I → ℝ)
          (η₁' η₂' : (J × J) ⊕ (J × J) → I → ℝ),
          IsBoxDRApproxReforFeasible l u μ ε Δ α β x' γ' τ' lam' η₁₀' η₂₀' η₁' η₂' →
            allocationReward r x' ≤ allocationReward r x := by exact Iff.rfl

private lemma isBoxDRApproxReforFeasible_iff_isDRApproxReforFeasible {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    {l u μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ}
    {lam η₁₀ η₂₀ : I → ℝ} {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ} :
    IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      IsDRApproxReforFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) μ ε Δ α β
        x γ τ lam (Sum.elim η₁₀ η₂₀) (fun k ↦ Sum.elim (η₁ k) (η₂ k)) := by
  rw [isBoxDRApproxReforFeasible_iff, isDRApproxReforFeasible_iff,
    isBoxCVaRReforDualFeasible_iff_isCVaRReforDualFeasible]

private lemma isDRApproxReforFeasible_boxConstraint_iff {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I]
    {l u μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ}
    {lam : I → ℝ} {η₀ : I ⊕ I → ℝ} {η : (J × J) ⊕ (J × J) → I ⊕ I → ℝ} :
    IsDRApproxReforFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) μ ε Δ α β
      x γ τ lam η₀ η ↔
      IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam
        (η₀ ∘ Sum.inl) (η₀ ∘ Sum.inr) (fun k ↦ η k ∘ Sum.inl) (fun k ↦ η k ∘ Sum.inr) := by
  rw [isBoxDRApproxReforFeasible_iff, isDRApproxReforFeasible_iff,
    isCVaRReforDualFeasible_boxConstraint_iff]

/-- **Exact projection equivalence of `IsBoxDRApproxReforFeasible`**: when
`μ ∈ Convex.piBox l u` and `ε ∈ Set.Ioo 0 1`, an allocation `x` admits split box dual
multipliers satisfying `IsBoxDRApproxReforFeasible` if and only if `x ∈ taskAssignmentSet I J`
and `x ∈ cvarFairAllocationSet (Convex.piBox l u) μ ε Δ α β`. -/
theorem exists_isBoxDRApproxReforFeasible_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} {ε Δ : ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    (∃ (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ) (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
        IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂) ↔
      x ∈ taskAssignmentSet I J ∧
        x ∈ cvarFairAllocationSet (Convex.piBox l u) μ ε Δ α β := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [← matrixPolyhedron_boxConstraint_eq l u,
    ← exists_isDRApproxReforFeasible_iff hΞ hμ' hε α β x]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hfeas⟩
    exact ⟨γ, τ, lam, Sum.elim η₁₀ η₂₀, fun k ↦ Sum.elim (η₁ k) (η₂ k),
      isBoxDRApproxReforFeasible_iff_isDRApproxReforFeasible.mp hfeas⟩
  · rintro ⟨γ, τ, lam, η₀, η, hfeas⟩
    exact ⟨γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr, fun k ↦ η k ∘ Sum.inl,
      fun k ↦ η k ∘ Sum.inr, isDRApproxReforFeasible_boxConstraint_iff.mp hfeas⟩

/-- Equivalence between `IsBoxDRApproxReforOptimal` on the lifted box variables and
`IsCVaRFairOptimal` on the allocation variable `x`. -/
theorem isBoxDRApproxReforOptimal_iff_isCVaRFairOptimal {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ : ℝ}
    (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ}
    {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ} :
    IsBoxDRApproxReforOptimal l u μ r ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ↔
      IsBoxDRApproxReforFeasible l u μ ε Δ α β x γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
        IsCVaRFairOptimal (Convex.piBox l u) μ r Δ ε α β x := by
  rw [isBoxDRApproxReforOptimal_iff, isCVaRFairOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, _, _, hmax⟩ ↦ ⟨hfeas, ?_⟩⟩
  · obtain ⟨hx_task, hx_cvar⟩ :=
      (exists_isBoxDRApproxReforFeasible_iff hμ hε α β x).mp
        ⟨γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hfeas⟩
    refine ⟨hx_task, hx_cvar, fun x' hx'_task hx'_cvar ↦ ?_⟩
    obtain ⟨γ', τ', lam', η₁₀', η₂₀', η₁', η₂', hfeas'⟩ :=
      (exists_isBoxDRApproxReforFeasible_iff hμ hε α β x').mpr ⟨hx'_task, hx'_cvar⟩
    exact hmax x' γ' τ' lam' η₁₀' η₂₀' η₁' η₂' hfeas'
  · intro x' γ' τ' lam' η₁₀' η₂₀' η₁' η₂' hfeas'
    obtain ⟨hx'_task, hx'_cvar⟩ :=
      (exists_isBoxDRApproxReforFeasible_iff hμ hε α β x').mp
        ⟨γ', τ', lam', η₁₀', η₂₀', η₁', η₂', hfeas'⟩
    exact hmax x' hx'_task hx'_cvar

/-- Whenever `taskAssignmentSet I J ∩ cvarFairAllocationSet (Convex.piBox l u) μ ε Δ α β` is
nonempty, the conservative box mixed-binary linear program attains an optimal solution. -/
theorem exists_isBoxDRApproxReforOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {l u μ : I → ℝ} (r : Matrix I J ℝ) {ε Δ : ℝ} (hμ : μ ∈ Convex.piBox l u)
    (hε : ε ∈ Set.Ioo 0 1) {α β : Matrix J J ℝ}
    (hfeas : (taskAssignmentSet I J ∩
      cvarFairAllocationSet (Convex.piBox l u) μ ε Δ α β).Nonempty) :
    ∃ (x_star : Matrix I J ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : I → ℝ)
      (η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ),
      IsBoxDRApproxReforOptimal l u μ r ε Δ α β x_star γ τ lam η₁₀ η₂₀ η₁ η₂ := by
  classical
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  rw [← matrixPolyhedron_boxConstraint_eq l u] at hfeas
  obtain ⟨x_star, γ, τ, lam, η₀, η, hopt⟩ := exists_isDRApproxReforOptimal r hΞ hμ' hε hfeas
  obtain ⟨hfeas_star, hcvar⟩ := (isDRApproxReforOptimal_iff_isCVaRFairOptimal hΞ hμ' hε).mp hopt
  rw [matrixPolyhedron_boxConstraint_eq] at hcvar
  exact ⟨x_star, γ, τ, lam, η₀ ∘ Sum.inl, η₀ ∘ Sum.inr, fun k ↦ η k ∘ Sum.inl,
    fun k ↦ η k ∘ Sum.inr,
    (isBoxDRApproxReforOptimal_iff_isCVaRFairOptimal hμ hε).mpr
      ⟨isDRApproxReforFeasible_boxConstraint_iff.mp hfeas_star, hcvar⟩⟩

/-- **Conservative guarantee of the box linear program**: for any strictly positive scaling
matrices `IsPosScaling α β`, every optimal solution `(x_star, γ, τ, lam, η₁₀, η₂₀, η₁, η₂)` of the
conservative box program is feasible for the exact distributionally robust problem on
`Convex.piBox l u`, an optimal solution `x_dro` of the exact problem exists, and every such
`x_dro` satisfies `allocationReward r x_star ≤ allocationReward r x_dro`. -/
theorem isDRFairFeasible_and_le_of_isBoxDRApproxReforOptimal {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty J] {l u μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ : ℝ}
    {α β : Matrix J J ℝ} (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    (hpos : IsPosScaling α β) {x_star : Matrix I J ℝ} {γ τ : ℝ} {lam η₁₀ η₂₀ : I → ℝ}
    {η₁ η₂ : (J × J) ⊕ (J × J) → I → ℝ}
    (hopt : IsBoxDRApproxReforOptimal l u μ r ε Δ α β x_star γ τ lam η₁₀ η₂₀ η₁ η₂) :
    x_star ∈ taskAssignmentSet I J ∧
      x_star ∈ drFairAllocationSet (Convex.piBox l u) μ Δ ε ∧
      (∃ x_dro : Matrix I J ℝ,
        IsDRFairOptimal (Convex.piBox l u) μ r Δ ε x_dro) ∧
      ∀ x_dro : Matrix I J ℝ,
        IsDRFairOptimal (Convex.piBox l u) μ r Δ ε x_dro →
          allocationReward r x_star ≤ allocationReward r x_dro := by
  have hΞ : IsCompact (Convex.piBox l u) := isCompact_piBox l u
  obtain ⟨_, hcvar⟩ := (isBoxDRApproxReforOptimal_iff_isCVaRFairOptimal hμ hε).mp hopt
  obtain ⟨hx_task, hx_cvar, _⟩ := isCVaRFairOptimal_iff.mp hcvar
  have hx_dr : x_star ∈ drFairAllocationSet (Convex.piBox l u) μ Δ ε :=
    cvarFairAllocationSet_subset_drFairAllocationSet hΞ hε hpos hx_cvar
  refine ⟨hx_task, hx_dr, exists_isDRFairOptimal r ⟨x_star, hx_task, hx_dr⟩, fun x_dro hdro ↦ ?_⟩
  exact (allocationReward_le_of_isCVaRFairOptimal_of_isDRFairOptimal hΞ hε hpos hcvar hdro).2

/-- Pointwise robust fairness over `Convex.piBox l u` implies safe worst-case CVaR
feasibility for every strictly positive scaling pair `IsPosScaling α β`. -/
theorem mem_cvarFairAllocationSet_hyperrectangle_of_forall_mem_workloadFairEvent
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] {l u μ : I → ℝ} {ε Δ : ℝ}
    (hμ : μ ∈ Convex.piBox l u) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} (hpos : IsPosScaling α β) {x : Matrix I J ℝ}
    (hfair : ∀ ξ ∈ Convex.piBox l u, ξ ∈ workloadFairEvent x Δ) :
    x ∈ cvarFairAllocationSet (Convex.piBox l u) μ ε Δ α β := by
  rw [mem_cvarFairAllocationSet_iff, worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def]
  have hΞ : IsCompact (Convex.piBox l u) := isCompact_piBox l u
  have hne : (meanSupportAmbiguitySet (Convex.piBox l u) μ).Nonempty :=
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  let ℓ : (I → ℝ) → ℝ :=
    maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
  have hint : Integrable ℓ Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss _ _)
  have hae : ∀ᵐ ξ ∂Q, ξ ∈ Convex.piBox l u :=
    ae_mem_of_mem_meanSupportAmbiguitySet hQ
  have hzero_ae : (fun ξ ↦ max 0 (ℓ ξ - 0)) =ᵐ[Q] 0 := by
    refine hae.mono fun ξ hξ ↦ ?_
    have hle : ℓ ξ ≤ 0 := (maxAffineLoss_scaledWorkload_nonpos_iff hpos).mpr (hfair ξ hξ)
    change max 0 (ℓ ξ - 0) = 0
    rw [sub_zero, max_eq_left hle]
  have hint_zero : ∫ ξ, max 0 (ℓ ξ - 0) ∂Q = 0 := by rw [integral_congr_ae hzero_ae]; simp
  have hobj_zero : cvarObj Q ε ℓ 0 = 0 := by rw [cvarObj_apply, hint_zero, mul_zero, add_zero]
  exact (cvar_le_cvarObj hε hint 0).trans_eq hobj_zero

end BoxConservativeLP

/-! ### 3. Synthetic box bounds and multi-task/multi-worker intended-domain non-vacuity -/

section SyntheticBoxAndNonVacuity

/-- Synthetic box lower bound vector `i ↦ μ i - min (μ i) (r' i)` truncating the half-width `r'`
by `μ` to guarantee coordinatewise nonnegativity. -/
def syntheticLowerBound {I : Type*} (μ r' : I → ℝ) (i : I) : ℝ :=
  μ i - min (μ i) (r' i)

/-- Definitional unfolding of `syntheticLowerBound`. -/
theorem syntheticLowerBound_def {I : Type*} (μ r' : I → ℝ) :
    syntheticLowerBound μ r' = fun i ↦ μ i - min (μ i) (r' i) := by rfl

@[simp, grind =]
theorem syntheticLowerBound_apply {I : Type*} (μ r' : I → ℝ) (i : I) :
    syntheticLowerBound μ r' i = μ i - min (μ i) (r' i) := by rfl

/-- Synthetic box upper bound vector `i ↦ μ i + min (μ i) (r' i)`. -/
def syntheticUpperBound {I : Type*} (μ r' : I → ℝ) (i : I) : ℝ :=
  μ i + min (μ i) (r' i)

/-- Definitional unfolding of `syntheticUpperBound`. -/
theorem syntheticUpperBound_def {I : Type*} (μ r' : I → ℝ) :
    syntheticUpperBound μ r' = fun i ↦ μ i + min (μ i) (r' i) := by rfl

@[simp, grind =]
theorem syntheticUpperBound_apply {I : Type*} (μ r' : I → ℝ) (i : I) :
    syntheticUpperBound μ r' i = μ i + min (μ i) (r' i) := by rfl

/-- Every coordinate of `syntheticLowerBound μ r'` is nonnegative. -/
theorem syntheticLowerBound_nonneg {I : Type*} (μ r' : I → ℝ) (i : I) :
    0 ≤ syntheticLowerBound μ r' i := by
  rw [syntheticLowerBound_apply]
  exact sub_nonneg.mpr (min_le_left (μ i) (r' i))

/-- When `μ` and `r'` are coordinatewise nonnegative, `μ` belongs to
`Convex.piBox (syntheticLowerBound μ r') (syntheticUpperBound μ r')`. -/
theorem mem_piBox_synthetic {I : Type*} {μ r' : I → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hr' : ∀ i, 0 ≤ r' i) :
    μ ∈ Convex.piBox (syntheticLowerBound μ r') (syntheticUpperBound μ r') := by
  rw [Convex.mem_piBox_iff]
  intro i
  have hmin : 0 ≤ min (μ i) (r' i) := le_min (hμ i) (hr' i)
  simp only [syntheticLowerBound_apply, syntheticUpperBound_apply]
  exact ⟨by linarith, by linarith⟩

/-- On a finite task set `I`, when `μ` and `r'` are coordinatewise strictly positive, `μ` lies in
the topological interior of
`Convex.piBox (syntheticLowerBound μ r') (syntheticUpperBound μ r')`. -/
theorem mem_interior_piBox_synthetic {I : Type*} [Finite I] {μ r' : I → ℝ}
    (hμ : ∀ i, 0 < μ i) (hr' : ∀ i, 0 < r' i) :
    μ ∈ interior (Convex.piBox (syntheticLowerBound μ r') (syntheticUpperBound μ r')) := by
  rw [Convex.interior_piBox]
  intro i
  have hmin : 0 < min (μ i) (r' i) := lt_min (hμ i) (hr' i)
  simp only [syntheticLowerBound_apply, syntheticUpperBound_apply]
  exact ⟨by linarith, by linarith⟩

/-- Concrete balanced binary task assignment on `Fin 4` tasks and `Fin 2` workers assigning tasks
`0, 2` to worker `0` and tasks `1, 3` to worker `1`. -/
def balancedFourTaskAssignment : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val % 2 = j.val then 1 else 0

/-- Definitional unfolding of `balancedFourTaskAssignment`. -/
theorem balancedFourTaskAssignment_def :
    balancedFourTaskAssignment =
      Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if i.val % 2 = j.val then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem balancedFourTaskAssignment_apply (i : Fin 4) (j : Fin 2) :
    balancedFourTaskAssignment i j = if i.val % 2 = j.val then 1 else 0 := by rfl

/-- `balancedFourTaskAssignment` is a valid binary one-worker-per-task assignment in
`taskAssignmentSet (Fin 4) (Fin 2)`. -/
theorem balancedFourTaskAssignment_mem_taskAssignmentSet :
    balancedFourTaskAssignment ∈ taskAssignmentSet (Fin 4) (Fin 2) := by
  rw [mem_taskAssignmentSet_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [balancedFourTaskAssignment_apply]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [Fin.sum_univ_two, balancedFourTaskAssignment_apply, balancedFourTaskAssignment_apply]
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> [norm_num; norm_num; norm_num; norm_num; omega]

private lemma fourTask_bounds_lt :
    ∀ i : Fin 4, (![1, 1, 3, 3] : Fin 4 → ℝ) i < (![2, 2, 4, 4] : Fin 4 → ℝ) i ∧
      (![2, 2, 4, 4] : Fin 4 → ℝ) i < (![3, 3, 5, 5] : Fin 4 → ℝ) i := by
  rintro ⟨_ | _ | _ | _ | m, hm⟩
  · change (1 : ℝ) < 2 ∧ (2 : ℝ) < 3; norm_num
  · change (1 : ℝ) < 2 ∧ (2 : ℝ) < 3; norm_num
  · change (3 : ℝ) < 4 ∧ (4 : ℝ) < 5; norm_num
  · change (3 : ℝ) < 4 ∧ (4 : ℝ) < 5; norm_num
  · omega

private lemma balancedFourTaskAssignment_mem_workloadFairEvent
    {ξ : Fin 4 → ℝ} (hξ : ξ ∈ Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5]) :
    ξ ∈ workloadFairEvent balancedFourTaskAssignment 5 := by
  have h0 : 1 ≤ ξ 0 ∧ ξ 0 ≤ 3 := Convex.mem_piBox_iff.mp hξ 0
  have h1 : 1 ≤ ξ 1 ∧ ξ 1 ≤ 3 := Convex.mem_piBox_iff.mp hξ 1
  have h2 : 3 ≤ ξ 2 ∧ ξ 2 ≤ 5 := Convex.mem_piBox_iff.mp hξ 2
  have h3 : 3 ≤ ξ 3 ∧ ξ 3 ≤ 5 := Convex.mem_piBox_iff.mp hξ 3
  have hw0 : workerWorkload ξ balancedFourTaskAssignment 0 = ξ 0 + ξ 2 := by
    rw [workerWorkload_apply, Fin.sum_univ_four]; simp [balancedFourTaskAssignment_apply]
  have hw1 : workerWorkload ξ balancedFourTaskAssignment 1 = ξ 1 + ξ 3 := by
    rw [workerWorkload_apply, Fin.sum_univ_four]; simp [balancedFourTaskAssignment_apply]
  rw [mem_workloadFairEvent_iff]
  intro j j'
  rw [workloadDiff_eq_sub, abs_le]
  rcases j with ⟨_ | _ | jn, hj⟩ <;> rcases j' with ⟨_ | _ | jn', hj'⟩
  · simp
  · change -5 ≤ workerWorkload ξ balancedFourTaskAssignment 0 -
        workerWorkload ξ balancedFourTaskAssignment 1 ∧
      workerWorkload ξ balancedFourTaskAssignment 0 -
        workerWorkload ξ balancedFourTaskAssignment 1 ≤ 5
    rw [hw0, hw1]; exact ⟨by linarith, by linarith⟩
  · omega
  · change -5 ≤ workerWorkload ξ balancedFourTaskAssignment 1 -
        workerWorkload ξ balancedFourTaskAssignment 0 ∧
      workerWorkload ξ balancedFourTaskAssignment 1 -
        workerWorkload ξ balancedFourTaskAssignment 0 ≤ 5
    rw [hw0, hw1]; exact ⟨by linarith, by linarith⟩
  · simp
  · omega
  · omega
  · omega
  · omega

private lemma exists_nonDirac_mem_fourTaskBoxAmbiguitySet :
    ∃ Q ∈ meanSupportAmbiguitySet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5]) ![2, 2, 4, 4],
      Q ≠ Measure.dirac ![2, 2, 4, 4] := by
  let l : Fin 4 → ℝ := ![1, 1, 3, 3]
  let μ : Fin 4 → ℝ := ![2, 2, 4, 4]
  let u : Fin 4 → ℝ := ![3, 3, 5, 5]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ξ_k : Fin 2 → Fin 4 → ℝ := ![l, u]
  have hlu : ∀ i : Fin 4, l i ≤ u i :=
    fun i ↦ ((fourTask_bounds_lt i).1.trans (fourTask_bounds_lt i).2).le
  have hp0 : ∀ k : Fin 2, 0 ≤ p k := by
    rintro ⟨_ | _ | n, hn⟩
    · change (0 : ℝ) ≤ p 0; simp [p]
    · change (0 : ℝ) ≤ p 1; simp [p]
    · omega
  have hp1 : ∑ k : Fin 2, p k = 1 := by rw [Fin.sum_univ_two]; simp [p]; norm_num
  have hξ_mem : ∀ k : Fin 2, ξ_k k ∈ Convex.piBox l u := by
    rintro ⟨_ | _ | n, hn⟩
    · exact Convex.mem_piBox_iff.mpr fun i ↦ ⟨le_rfl, hlu i⟩
    · exact Convex.mem_piBox_iff.mpr fun i ↦ ⟨hlu i, le_rfl⟩
    · omega
  have hmean : ∑ k : Fin 2, p k • ξ_k k = μ := by
    ext ⟨_ | _ | _ | _ | m, hm⟩
    · change (∑ k : Fin 2, p k • ξ_k k) 0 = μ 0
      rw [Fin.sum_univ_two]; simp [p, ξ_k, l, μ, u]; norm_num
    · change (∑ k : Fin 2, p k • ξ_k k) 1 = μ 1
      rw [Fin.sum_univ_two]; simp [p, ξ_k, l, μ, u]; norm_num
    · change (∑ k : Fin 2, p k • ξ_k k) 2 = μ 2
      rw [Fin.sum_univ_two]; simp [p, ξ_k, l, μ, u]; norm_num
    · change (∑ k : Fin 2, p k • ξ_k k) 3 = μ 3
      rw [Fin.sum_univ_two]; simp [p, ξ_k, l, μ, u]; norm_num
    · omega
  refine ⟨discreteAmbiguityMeasure p ξ_k,
    discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet hp0 hp1 hξ_mem hmean, fun hEq ↦ ?_⟩
  let g : (Fin 4 → ℝ) → ℝ := fun ξ ↦ (ξ 0 - 2) ^ 2
  have hint_Q : ∫ ξ, g ξ ∂discreteAmbiguityMeasure p ξ_k = 1 := by
    rw [integral_discreteAmbiguityMeasure hp0 ξ_k g, Fin.sum_univ_two]
    simp [g, p, ξ_k, l, u]; norm_num
  have hint_dirac : ∫ ξ, g ξ ∂Measure.dirac μ = 0 := by rw [integral_dirac]; simp [g, μ]
  rw [hEq] at hint_Q
  linarith

/-- **Intended-domain joint non-vacuity on 4 tasks and 2 workers**: for the synthetic box
`l = ![1, 1, 3, 3]`, `μ = ![2, 2, 4, 4]`, `u = ![3, 3, 5, 5]`, threshold `Δ = 5`, and risk
tolerance `ε = 1 / 20`, `μ` lies strictly in the box interior, the ambiguity set contains a
non-Dirac probability measure, `balancedFourTaskAssignment` belongs to both
`cvarFairAllocationSet` and `drFairAllocationSet` for every `IsPosScaling α β`, and both the
conservative box linear program and the exact distributionally robust problem admit optimal
solutions for every reward matrix `r`. -/
theorem balancedFourTaskAssignment_nonvacuity (r : Matrix (Fin 4) (Fin 2) ℝ)
    {α β : Matrix (Fin 2) (Fin 2) ℝ} (hpos : IsPosScaling α β) :
    (∀ i : Fin 4, (![1, 1, 3, 3] : Fin 4 → ℝ) i < (![2, 2, 4, 4] : Fin 4 → ℝ) i ∧
        (![2, 2, 4, 4] : Fin 4 → ℝ) i < (![3, 3, 5, 5] : Fin 4 → ℝ) i) ∧
      (![2, 2, 4, 4] : Fin 4 → ℝ) ∈
        interior (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5]) ∧
      (∃ Q ∈ meanSupportAmbiguitySet
          (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5]) ![2, 2, 4, 4],
        Q ≠ Measure.dirac ![2, 2, 4, 4]) ∧
      balancedFourTaskAssignment ∈ taskAssignmentSet (Fin 4) (Fin 2) ∧
      balancedFourTaskAssignment ∈
        cvarFairAllocationSet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
          ![2, 2, 4, 4] (1 / 20) 5 α β ∧
      balancedFourTaskAssignment ∈
        drFairAllocationSet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
          ![2, 2, 4, 4] 5 (1 / 20) ∧
      (∃ (x_star : Matrix (Fin 4) (Fin 2) ℝ) (γ τ : ℝ) (lam η₁₀ η₂₀ : Fin 4 → ℝ)
          (η₁ η₂ : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → Fin 4 → ℝ)
          (x_dro : Matrix (Fin 4) (Fin 2) ℝ),
        IsBoxDRApproxReforOptimal ![1, 1, 3, 3] ![3, 3, 5, 5] ![2, 2, 4, 4] r (1 / 20) 5 α β
          x_star γ τ lam η₁₀ η₂₀ η₁ η₂ ∧
        IsDRFairOptimal (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
          ![2, 2, 4, 4] r 5 (1 / 20) x_dro ∧
        allocationReward r x_star ≤ allocationReward r x_dro) := by
  have hint : (![2, 2, 4, 4] : Fin 4 → ℝ) ∈
      interior (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5]) := by
    rw [Convex.interior_piBox]; exact fourTask_bounds_lt
  have hμ : (![2, 2, 4, 4] : Fin 4 → ℝ) ∈ Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5] :=
    interior_subset hint
  have hε : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := by rw [Set.mem_Ioo]; norm_num
  have htask : balancedFourTaskAssignment ∈ taskAssignmentSet (Fin 4) (Fin 2) :=
    balancedFourTaskAssignment_mem_taskAssignmentSet
  have hcvar : balancedFourTaskAssignment ∈
      cvarFairAllocationSet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
        ![2, 2, 4, 4] (1 / 20) 5 α β :=
    mem_cvarFairAllocationSet_hyperrectangle_of_forall_mem_workloadFairEvent hμ hε hpos
      fun _ hξ ↦ balancedFourTaskAssignment_mem_workloadFairEvent hξ
  have hdr : balancedFourTaskAssignment ∈
      drFairAllocationSet (Convex.piBox ![1, 1, 3, 3] ![3, 3, 5, 5])
        ![2, 2, 4, 4] 5 (1 / 20) :=
    cvarFairAllocationSet_subset_drFairAllocationSet (isCompact_piBox _ _)
      hε hpos hcvar
  obtain ⟨x_star, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, hopt_box⟩ :=
    exists_isBoxDRApproxReforOptimal r hμ hε ⟨balancedFourTaskAssignment, htask, hcvar⟩
  obtain ⟨_, _, ⟨x_dro, hopt_dro⟩, hle⟩ :=
    isDRFairFeasible_and_le_of_isBoxDRApproxReforOptimal hμ hε hpos hopt_box
  exact ⟨fourTask_bounds_lt, hint, exists_nonDirac_mem_fourTaskBoxAmbiguitySet, htask, hcvar, hdr,
    ⟨x_star, γ, τ, lam, η₁₀, η₂₀, η₁, η₂, x_dro, hopt_box, hopt_dro, hle x_dro hopt_dro⟩⟩

end SyntheticBoxAndNonVacuity

end Papers.arxiv_2103_04166
