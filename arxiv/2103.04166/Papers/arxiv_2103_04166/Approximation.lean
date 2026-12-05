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

public import Papers.arxiv_2103_04166.Defs
public import Papers.arxiv_2103_04166.Duality
public import Papers.arxiv_2103_04166.WorstCaseCVaR

/-!
# Distributionally Robust Fair Allocation and Tractable CVaR Linear Reformulations

This module formalizes the distributionally robust fairness-constrained task allocation model and
its conservative worst-case Conditional Value-at-Risk linear programming approximations from
`arXiv:2103.04166v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Distributionally robust fair allocation set $\mathcal{X}$ and problem `\eqref{eq:dro}`**:
   - `drFairAllocationSet` and `IsDRFairOptimal` over `meanSupportAmbiguitySet Ξ μ`, together with
     the worst-case probability infimum characterization `mem_drFairAllocationSet_iff_le_sInf`,
     the `ChanceConstrained.IsDRJCCFeasible` bridge `mem_drFairAllocationSet_iff_isDRJCCFeasible`,
     distributionally robust Bonferroni sufficiency, and finite-assignment attainment.
2. **Positive scaling matrices and scaled linear fairness constraints**:
   - `IsPosScaling`, `scaledWorkloadVec`, `scaledWorkloadConst`, and the row-major
     `Fin (2 * nJ ^ 2)` counterparts `scaledWorkloadVecFin` and `scaledWorkloadConstFin`,
     linearity in `(α, β)`, and equivalence of `workloadFairEvent x Δ` with nonpositivity of
     `maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)` for strictly positive
     scaling matrices.
3. **Worst-case workload CVaR $\mathcal{R}_{\alpha,\beta}(x)$, safe CVaR set
   $\mathcal{X}^\circ(\alpha,\beta)$, and linear reformulations**:
   - `worstCaseWorkloadCVaR`, `cvarFairAllocationSet`, conservative inclusion
     `cvarFairAllocationSet_subset_drFairAllocationSet`, joint positive-scaling invariance,
     conservative approximation `IsCVaRFairOptimal`, the finite-dimensional linear programming
     reformulation of $\mathcal{R}_{\alpha,\beta}(x)$ (both general `(J × J) ⊕ (J × J)` and
     row-major `Fin (2 * nJ ^ 2)` forms with simultaneous attainment), and the conservative
     mixed-binary linear reformulation `IsDRApproxReforFeasible` / `IsDRApproxReforOptimal`.

## Main declarations

* `drFairAllocationSet`, `mem_drFairAllocationSet_iff_le_sInf`,
  `mem_drFairAllocationSet_iff_isDRJCCFeasible`,
  `mem_drFairAllocationSet_of_individual_bonferroni`, `IsDRFairOptimal`, `exists_isDRFairOptimal`
* `IsPosScaling`, `scaledWorkloadVec`, `scaledWorkloadConst`, `scaledWorkloadVecFin`,
  `scaledWorkloadConstFin`, `maxAffineLoss_scaledWorkload_nonpos_iff`,
  `setOf_maxAffineLoss_scaledWorkload_nonpos`, `mem_drFairAllocationSet_iff_maxAffineLoss`
* `worstCaseWorkloadCVaR`, `cvarFairAllocationSet`,
  `cvarFairAllocationSet_subset_drFairAllocationSet`, `worstCaseWorkloadCVaR_pos_smul`,
  `cvarFairAllocationSet_pos_smul`, `IsCVaRFairOptimal`,
  `allocationReward_le_of_isCVaRFairOptimal_of_isDRFairOptimal`
* `exists_worstCaseWorkloadCVaR_primal_max_and_lp_min`,
  `worstCaseWorkloadCVaR_eq_sInf_lp`, `worstCaseWorkloadCVaR_eq_sInf_lp_of_strict`,
  `worstCaseWorkloadCVaR_eq_sInf_lp_of_mem_interior`, `worstCaseWorkloadCVaR_fin_eq_sInf_lp`,
  `worstCaseWorkloadCVaR_minimax_eq`
* `IsDRApproxReforFeasible`, `IsDRApproxReforOptimal`, `exists_isDRApproxReforFeasible_iff`,
  `isDRApproxReforOptimal_iff_isCVaRFairOptimal`, `exists_isDRApproxReforOptimal`,
  `isDRFairFeasible_and_le_of_isDRApproxReforOptimal`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Distributionally Robust Model (``, ``, lines 146–188):
    `drFairAllocationSet`, `mem_drFairAllocationSet_iff_le_sInf`,
    `mem_drFairAllocationSet_iff_isDRJCCFeasible`,
    `mem_drFairAllocationSet_of_individual_bonferroni`, `IsDRFairOptimal`,
    `exists_isDRFairOptimal`.
  * Scaled Fairness Constraints and Safe CVaR Set (``, ``,
    ``, ``, lines 195–260):
    `IsPosScaling`, `scaledWorkloadVec`, `scaledWorkloadConst`, `scaledWorkloadVecFin`,
    `scaledWorkloadConstFin`, `setOf_maxAffineLoss_scaledWorkload_nonpos`,
    `mem_drFairAllocationSet_iff_maxAffineLoss`, `worstCaseWorkloadCVaR`,
    `cvarFairAllocationSet`, `cvarFairAllocationSet_subset_drFairAllocationSet`,
    `IsCVaRFairOptimal`, `allocationReward_le_of_isCVaRFairOptimal_of_isDRFairOptimal`.
  * Reformulation of Worst-Case CVaR and Linear Conservative Program (``,
    ``, ``, lines 261–333, 347):
    `exists_worstCaseWorkloadCVaR_primal_max_and_lp_min`, `worstCaseWorkloadCVaR_eq_sInf_lp`,
    `worstCaseWorkloadCVaR_eq_sInf_lp_of_strict`,
    `worstCaseWorkloadCVaR_eq_sInf_lp_of_mem_interior`, `worstCaseWorkloadCVaR_fin_eq_sInf_lp`,
    `worstCaseWorkloadCVaR_minimax_eq`, `worstCaseWorkloadCVaR_pos_smul`,
    `cvarFairAllocationSet_pos_smul`, `IsDRApproxReforFeasible`, `IsDRApproxReforOptimal`,
    `exists_isDRApproxReforFeasible_iff`, `isDRApproxReforOptimal_iff_isCVaRFairOptimal`,
    `isDRFairFeasible_and_le_of_isDRApproxReforOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set ChanceConstrained
open scoped BigOperators Matrix

/-! ### 1. Distributionally robust fair allocation set and exact problem -/

section DRFairness

/-- The set `𝒳` of distributionally robust fair allocations: matrices `x : Matrix I J ℝ` satisfying
`IsStochasticFairFeasible Q Δ ε x` simultaneously for every probability measure
`Q ∈ meanSupportAmbiguitySet Ξ μ`. -/
def drFairAllocationSet {I J : Type*} [Fintype I] (Ξ : Set (I → ℝ)) (μ : I → ℝ) (Δ ε : ℝ) :
    Set (Matrix I J ℝ) :=
  {x | ∀ Q ∈ meanSupportAmbiguitySet Ξ μ, IsStochasticFairFeasible Q Δ ε x}

/-- Definitional unfolding of `drFairAllocationSet`. -/
theorem drFairAllocationSet_def {I J : Type*} [Fintype I] (Ξ : Set (I → ℝ)) (μ : I → ℝ)
    (Δ ε : ℝ) :
    (drFairAllocationSet Ξ μ Δ ε : Set (Matrix I J ℝ)) =
      {x | ∀ Q ∈ meanSupportAmbiguitySet Ξ μ, IsStochasticFairFeasible Q Δ ε x} := by
  rfl

@[simp, grind =]
theorem mem_drFairAllocationSet_iff {I J : Type*} [Fintype I] {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {Δ ε : ℝ} {x : Matrix I J ℝ} :
    x ∈ drFairAllocationSet Ξ μ Δ ε ↔
      ∀ Q ∈ meanSupportAmbiguitySet Ξ μ, IsStochasticFairFeasible Q Δ ε x := by
  exact Iff.rfl

/-- When `meanSupportAmbiguitySet Ξ μ` is nonempty, membership in `drFairAllocationSet Ξ μ Δ ε` is
equivalent to the worst-case infimum bound
`1 - ε ≤ sInf ((fun Q ↦ Q.real (workloadFairEvent x Δ)) '' meanSupportAmbiguitySet Ξ μ)`. -/
theorem mem_drFairAllocationSet_iff_le_sInf {I J : Type*} [Fintype I] {Ξ : Set (I → ℝ)}
    {μ : I → ℝ} (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) {Δ ε : ℝ} {x : Matrix I J ℝ} :
    x ∈ drFairAllocationSet Ξ μ Δ ε ↔
      1 - ε ≤ sInf ((fun Q : Measure (I → ℝ) ↦ Q.real (workloadFairEvent x Δ)) ''
        meanSupportAmbiguitySet Ξ μ) := by
  have hbdd : BddBelow ((fun Q : Measure (I → ℝ) ↦ Q.real (workloadFairEvent x Δ)) ''
      meanSupportAmbiguitySet Ξ μ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, _, rfl⟩
    exact measureReal_nonneg
  rw [mem_drFairAllocationSet_iff]
  refine ⟨fun h ↦ le_csInf (hne.image _) ?_, fun h Q hQ ↦ ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact isStochasticFairFeasible_iff.mp (h Q hQ)
  · rw [isStochasticFairFeasible_iff]
    exact h.trans (csInf_le hbdd ⟨Q, hQ, rfl⟩)

/-- Over `Fin nJ` workers, `x ∈ drFairAllocationSet Ξ μ Δ ε` is equivalent to
`ChanceConstrained.IsDRJCCFeasible` for `unscaledWorkloadConstraintFin Δ`. -/
theorem mem_drFairAllocationSet_iff_isDRJCCFeasible {I : Type*} [Fintype I] {nJ : ℕ}
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (Δ ε : ℝ) (x : Matrix I (Fin nJ) ℝ) :
    x ∈ drFairAllocationSet Ξ μ Δ ε ↔
      ChanceConstrained.IsDRJCCFeasible (meanSupportAmbiguitySet Ξ μ)
        (unscaledWorkloadConstraintFin Δ) ε x := by
  simp only [mem_drFairAllocationSet_iff, ChanceConstrained.isDRJCCFeasible_iff,
    isStochasticFairFeasible_iff_isMeasureJCCFeasible]

/-- **Distributionally robust Bonferroni sufficiency**: if `∑ j, ∑ j', (ε₁ j j' + ε₂ j j') ≤ ε`
and `x` satisfies the individual pairwise chance constraints under every
`Q ∈ meanSupportAmbiguitySet Ξ μ`, then `x ∈ drFairAllocationSet Ξ μ Δ ε`. -/
theorem mem_drFairAllocationSet_of_individual_bonferroni {I J : Type*} [Fintype I] [Fintype J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {Δ ε : ℝ} {ε₁ ε₂ : Matrix J J ℝ} {x : Matrix I J ℝ}
    (hsum : ∑ j : J, ∑ j' : J, (ε₁ j j' + ε₂ j j') ≤ ε)
    (hind : ∀ Q ∈ meanSupportAmbiguitySet Ξ μ, IsIndividualFairFeasible Q Δ ε₁ ε₂ x) :
    x ∈ drFairAllocationSet Ξ μ Δ ε := by
  rw [mem_drFairAllocationSet_iff]
  intro Q hQ
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  exact isStochasticFairFeasible_of_individual_bonferroni Q hsum (hind Q hQ)

/-- Optimality predicate for the distributionally robust fairness-constrained allocation problem:
`x` is a binary task assignment in `drFairAllocationSet Ξ μ Δ ε` maximizing `allocationReward r`
over `taskAssignmentSet I J ∩ drFairAllocationSet Ξ μ Δ ε`. -/
def IsDRFairOptimal {I J : Type*} [Fintype I] [Fintype J] (Ξ : Set (I → ℝ)) (μ : I → ℝ)
    (r : Matrix I J ℝ) (Δ ε : ℝ) (x : Matrix I J ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ x ∈ drFairAllocationSet Ξ μ Δ ε ∧
    ∀ x' ∈ taskAssignmentSet I J, x' ∈ drFairAllocationSet Ξ μ Δ ε →
      allocationReward r x' ≤ allocationReward r x

/-- Definitional unfolding of `IsDRFairOptimal`. -/
theorem isDRFairOptimal_def {I J : Type*} [Fintype I] [Fintype J] (Ξ : Set (I → ℝ))
    (μ : I → ℝ) (r : Matrix I J ℝ) (Δ ε : ℝ) (x : Matrix I J ℝ) :
    IsDRFairOptimal Ξ μ r Δ ε x =
      (x ∈ taskAssignmentSet I J ∧ x ∈ drFairAllocationSet Ξ μ Δ ε ∧
        ∀ x' ∈ taskAssignmentSet I J, x' ∈ drFairAllocationSet Ξ μ Δ ε →
          allocationReward r x' ≤ allocationReward r x) := by
  rfl

@[simp, grind =]
theorem isDRFairOptimal_iff {I J : Type*} [Fintype I] [Fintype J] {Ξ : Set (I → ℝ)}
    {μ : I → ℝ} {r : Matrix I J ℝ} {Δ ε : ℝ} {x : Matrix I J ℝ} :
    IsDRFairOptimal Ξ μ r Δ ε x ↔
      x ∈ taskAssignmentSet I J ∧ x ∈ drFairAllocationSet Ξ μ Δ ε ∧
        ∀ x' ∈ taskAssignmentSet I J, x' ∈ drFairAllocationSet Ξ μ Δ ε →
          allocationReward r x' ≤ allocationReward r x := by
  exact Iff.rfl

/-- Whenever `taskAssignmentSet I J ∩ drFairAllocationSet Ξ μ Δ ε` is nonempty, the
distributionally robust fairness-constrained allocation problem attains an optimal binary
allocation `x_star`. -/
theorem exists_isDRFairOptimal {I J : Type*} [Fintype I] [Fintype J] {Ξ : Set (I → ℝ)}
    {μ : I → ℝ} (r : Matrix I J ℝ) {Δ ε : ℝ}
    (hfeas : (taskAssignmentSet I J ∩ drFairAllocationSet Ξ μ Δ ε).Nonempty) :
    ∃ x_star : Matrix I J ℝ, IsDRFairOptimal Ξ μ r Δ ε x_star := by
  classical
  have hfin : (taskAssignmentSet I J ∩ drFairAllocationSet Ξ μ Δ ε).Finite :=
    (finite_taskAssignmentSet (I := I) (J := J)).inter_of_left _
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    exact ⟨x₀, (Set.Finite.mem_toFinset hfin).mpr hx₀⟩
  obtain ⟨x_star, hx_mem, hx_max⟩ := hfin.toFinset.exists_max_image (allocationReward r) hne
  obtain ⟨hx_task, hx_dr⟩ := (Set.Finite.mem_toFinset hfin).mp hx_mem
  refine ⟨x_star, isDRFairOptimal_iff.mpr ⟨hx_task, hx_dr, fun x' hx'_task hx'_dr ↦ ?_⟩⟩
  exact hx_max x' ((Set.Finite.mem_toFinset hfin).mpr ⟨hx'_task, hx'_dr⟩)

end DRFairness

/-! ### 2. Positive scaling matrices and scaled linear fairness constraints -/

section ScaledConstraints

/-- Entrywise strict positivity `0 < α j j'` and `0 < β j j'` for all worker pairs `(j, j')`. -/
def IsPosScaling {J : Type*} (α β : Matrix J J ℝ) : Prop :=
  (∀ j j' : J, 0 < α j j') ∧ ∀ j j' : J, 0 < β j j'

/-- Definitional unfolding of `IsPosScaling`. -/
theorem isPosScaling_def {J : Type*} (α β : Matrix J J ℝ) :
    IsPosScaling α β = ((∀ j j' : J, 0 < α j j') ∧ ∀ j j' : J, 0 < β j j') := by
  rfl

@[simp, grind =]
theorem isPosScaling_iff {J : Type*} {α β : Matrix J J ℝ} :
    IsPosScaling α β ↔ (∀ j j' : J, 0 < α j j') ∧ ∀ j j' : J, 0 < β j j' := by
  exact Iff.rfl

/-- Scaling `(α, β)` by a positive scalar `t > 0` preserves `IsPosScaling`. -/
theorem IsPosScaling.pos_smul {J : Type*} {α β : Matrix J J ℝ} (h : IsPosScaling α β)
    {t : ℝ} (ht : 0 < t) :
    IsPosScaling (t • α) (t • β) :=
  ⟨fun j j' ↦ mul_pos ht (h.1 j j'), fun j j' ↦ mul_pos ht (h.2 j j')⟩

/-- Scaled linear workload-difference coefficient vectors `a_k(x) : I → ℝ` indexed by the two
signed worker-pair blocks `(J × J) ⊕ (J × J)`: `i ↦ α j j' * (x i j - x i j')` on `.inl (j, j')`
and `i ↦ β j j' * (x i j' - x i j)` on `.inr (j, j')`. -/
def scaledWorkloadVec {I J : Type*} (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    (J × J) ⊕ (J × J) → I → ℝ
  | .inl (j, j'), i => α j j' * (x i j - x i j')
  | .inr (j, j'), i => β j j' * (x i j' - x i j)

/-- Definitional unfolding of `scaledWorkloadVec`. -/
theorem scaledWorkloadVec_def {I J : Type*} (α β : Matrix J J ℝ) (x : Matrix I J ℝ)
    (k : (J × J) ⊕ (J × J)) (i : I) :
    scaledWorkloadVec α β x k i =
      match k with
      | .inl (j, j') => α j j' * (x i j - x i j')
      | .inr (j, j') => β j j' * (x i j' - x i j) := by
  cases k <;> rfl

@[simp, grind =]
theorem scaledWorkloadVec_inl_apply {I J : Type*} (α β : Matrix J J ℝ) (x : Matrix I J ℝ)
    (j j' : J) (i : I) :
    scaledWorkloadVec α β x (.inl (j, j')) i = α j j' * (x i j - x i j') := by
  rfl

@[simp, grind =]
theorem scaledWorkloadVec_inr_apply {I J : Type*} (α β : Matrix J J ℝ) (x : Matrix I J ℝ)
    (j j' : J) (i : I) :
    scaledWorkloadVec α β x (.inr (j, j')) i = β j j' * (x i j' - x i j) := by
  rfl

/-- Dot product of `scaledWorkloadVec α β x (.inl (j, j'))` with `ξ` equals
`α j j' * workloadDiff ξ x j j'`. -/
@[simp]
theorem scaledWorkloadVec_inl_dotProduct {I J : Type*} [Fintype I] (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (j j' : J) (ξ : I → ℝ) :
    scaledWorkloadVec α β x (.inl (j, j')) ⬝ᵥ ξ = α j j' * workloadDiff ξ x j j' := by
  rw [dotProduct, workloadDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledWorkloadVec_inl_apply]
  ring

/-- Dot product of `scaledWorkloadVec α β x (.inr (j, j'))` with `ξ` equals
`-(β j j' * workloadDiff ξ x j j')`. -/
@[simp]
theorem scaledWorkloadVec_inr_dotProduct {I J : Type*} [Fintype I] (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (j j' : J) (ξ : I → ℝ) :
    scaledWorkloadVec α β x (.inr (j, j')) ⬝ᵥ ξ = -(β j j' * workloadDiff ξ x j j') := by
  rw [dotProduct, workloadDiff_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledWorkloadVec_inr_apply]
  ring

/-- Additivity of `scaledWorkloadVec` in the scaling matrices `(α, β)`. -/
theorem scaledWorkloadVec_add {I J : Type*} (α₁ α₂ β₁ β₂ : Matrix J J ℝ) (x : Matrix I J ℝ) :
    scaledWorkloadVec (α₁ + α₂) (β₁ + β₂) x =
      scaledWorkloadVec α₁ β₁ x + scaledWorkloadVec α₂ β₂ x := by
  ext (⟨j, j'⟩ | ⟨j, j'⟩) i <;> simp [add_mul]

/-- Scalar homogeneity of `scaledWorkloadVec` in the scaling matrices `(α, β)`. -/
theorem scaledWorkloadVec_smul {I J : Type*} (t : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    scaledWorkloadVec (t • α) (t • β) x = t • scaledWorkloadVec α β x := by
  ext (⟨j, j'⟩ | ⟨j, j'⟩) i <;> simp [mul_assoc]

/-- Scaled threshold constants `b_k : ℝ` indexed by `(J × J) ⊕ (J × J)`: `-(α j j' * Δ)` on
`.inl (j, j')` and `-(β j j' * Δ)` on `.inr (j, j')`. -/
def scaledWorkloadConst {J : Type*} (α β : Matrix J J ℝ) (Δ : ℝ) : (J × J) ⊕ (J × J) → ℝ
  | .inl (j, j') => -(α j j' * Δ)
  | .inr (j, j') => -(β j j' * Δ)

/-- Definitional unfolding of `scaledWorkloadConst`. -/
theorem scaledWorkloadConst_def {J : Type*} (α β : Matrix J J ℝ) (Δ : ℝ)
    (k : (J × J) ⊕ (J × J)) :
    scaledWorkloadConst α β Δ k =
      match k with
      | .inl (j, j') => -(α j j' * Δ)
      | .inr (j, j') => -(β j j' * Δ) := by
  cases k <;> rfl

@[simp, grind =]
theorem scaledWorkloadConst_inl {J : Type*} (α β : Matrix J J ℝ) (Δ : ℝ) (j j' : J) :
    scaledWorkloadConst α β Δ (.inl (j, j')) = -(α j j' * Δ) := by
  rfl

@[simp, grind =]
theorem scaledWorkloadConst_inr {J : Type*} (α β : Matrix J J ℝ) (Δ : ℝ) (j j' : J) :
    scaledWorkloadConst α β Δ (.inr (j, j')) = -(β j j' * Δ) := by
  rfl

/-- Additivity of `scaledWorkloadConst` in the scaling matrices `(α, β)`. -/
theorem scaledWorkloadConst_add {J : Type*} (α₁ α₂ β₁ β₂ : Matrix J J ℝ) (Δ : ℝ) :
    scaledWorkloadConst (α₁ + α₂) (β₁ + β₂) Δ =
      scaledWorkloadConst α₁ β₁ Δ + scaledWorkloadConst α₂ β₂ Δ := by
  ext (⟨j, j'⟩ | ⟨j, j'⟩) <;> simp [add_mul, neg_add_rev, add_comm]

/-- Scalar homogeneity of `scaledWorkloadConst` in the scaling matrices `(α, β)`. -/
theorem scaledWorkloadConst_smul {J : Type*} (t : ℝ) (α β : Matrix J J ℝ) (Δ : ℝ) :
    scaledWorkloadConst (t • α) (t • β) Δ = t • scaledWorkloadConst α β Δ := by
  ext (⟨j, j'⟩ | ⟨j, j'⟩) <;> simp [mul_assoc]

/-- Row-major `Fin (2 * nJ ^ 2)`-indexed scaled workload coefficient vectors `a_k(x)` obtained via
`(finWorkloadIdxEquiv nJ).symm`. -/
def scaledWorkloadVecFin {I : Type*} {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) (k : Fin (2 * nJ ^ 2)) : I → ℝ :=
  scaledWorkloadVec α β x ((finWorkloadIdxEquiv nJ).symm k)

/-- Definitional unfolding of `scaledWorkloadVecFin`. -/
theorem scaledWorkloadVecFin_def {I : Type*} {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) (k : Fin (2 * nJ ^ 2)) :
    scaledWorkloadVecFin α β x k = scaledWorkloadVec α β x ((finWorkloadIdxEquiv nJ).symm k) := by
  rfl

@[simp, grind =]
theorem scaledWorkloadVecFin_inl_apply {I : Type*} {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) (j j' : Fin nJ) (i : I) :
    scaledWorkloadVecFin α β x (finWorkloadIdxEquiv nJ (.inl (j, j'))) i =
      α j j' * (x i j - x i j') := by
  simp [scaledWorkloadVecFin]

@[simp, grind =]
theorem scaledWorkloadVecFin_inr_apply {I : Type*} {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) (j j' : Fin nJ) (i : I) :
    scaledWorkloadVecFin α β x (finWorkloadIdxEquiv nJ (.inr (j, j'))) i =
      β j j' * (x i j' - x i j) := by
  simp [scaledWorkloadVecFin]

/-- Row-major `Fin (2 * nJ ^ 2)`-indexed scaled threshold constants `b_k` obtained via
`(finWorkloadIdxEquiv nJ).symm`. -/
def scaledWorkloadConstFin {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ) (Δ : ℝ)
    (k : Fin (2 * nJ ^ 2)) : ℝ :=
  scaledWorkloadConst α β Δ ((finWorkloadIdxEquiv nJ).symm k)

/-- Definitional unfolding of `scaledWorkloadConstFin`. -/
theorem scaledWorkloadConstFin_def {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ) (Δ : ℝ)
    (k : Fin (2 * nJ ^ 2)) :
    scaledWorkloadConstFin α β Δ k =
      scaledWorkloadConst α β Δ ((finWorkloadIdxEquiv nJ).symm k) := by
  rfl

@[simp, grind =]
theorem scaledWorkloadConstFin_inl {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ) (Δ : ℝ)
    (j j' : Fin nJ) :
    scaledWorkloadConstFin α β Δ (finWorkloadIdxEquiv nJ (.inl (j, j'))) = -(α j j' * Δ) := by
  simp [scaledWorkloadConstFin]

@[simp, grind =]
theorem scaledWorkloadConstFin_inr {nJ : ℕ} (α β : Matrix (Fin nJ) (Fin nJ) ℝ) (Δ : ℝ)
    (j j' : Fin nJ) :
    scaledWorkloadConstFin α β Δ (finWorkloadIdxEquiv nJ (.inr (j, j'))) = -(β j j' * Δ) := by
  simp [scaledWorkloadConstFin]

private instance instNonemptyFinTwoMulSq {nJ : ℕ} [NeZero nJ] : Nonempty (Fin (2 * nJ ^ 2)) :=
  ⟨⟨0, by
    have hn : 0 < nJ := NeZero.pos nJ
    positivity⟩⟩

/-- Pointwise agreement between `maxAffineLoss` over `Fin (2 * nJ ^ 2)` and `maxAffineLoss` over
`(Fin nJ × Fin nJ) ⊕ (Fin nJ × Fin nJ)`. -/
theorem maxAffineLoss_scaledWorkloadFin_eq {I : Type*} [Fintype I] {nJ : ℕ} [NeZero nJ]
    (α β : Matrix (Fin nJ) (Fin nJ) ℝ) (Δ : ℝ) (x : Matrix I (Fin nJ) ℝ) (ξ : I → ℝ) :
    maxAffineLoss (scaledWorkloadVecFin α β x) (scaledWorkloadConstFin α β Δ) ξ =
      maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ := by
  refine le_antisymm ?_ ?_
  · rw [maxAffineLoss_le_iff]
    intro k
    exact le_maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ
      ((finWorkloadIdxEquiv nJ).symm k)
  · rw [maxAffineLoss_le_iff]
    intro p
    have h := le_maxAffineLoss (scaledWorkloadVecFin α β x) (scaledWorkloadConstFin α β Δ) ξ
      (finWorkloadIdxEquiv nJ p)
    simpa [scaledWorkloadVecFin_def, scaledWorkloadConstFin_def] using h

/-- For strictly positive scaling matrices `IsPosScaling α β`, nonpositivity of
`maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ` is equivalent to
`ξ ∈ workloadFairEvent x Δ`. -/
theorem maxAffineLoss_scaledWorkload_nonpos_iff {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {α β : Matrix J J ℝ} (hpos : IsPosScaling α β) {x : Matrix I J ℝ} {Δ : ℝ}
    {ξ : I → ℝ} :
    maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ 0 ↔
      ξ ∈ workloadFairEvent x Δ := by
  rw [maxAffineLoss_le_iff, Sum.forall, Prod.forall, Prod.forall, mem_workloadFairEvent_iff_linear]
  simp only [scaledWorkloadVec_inl_dotProduct, scaledWorkloadVec_inr_dotProduct,
    scaledWorkloadConst_inl, scaledWorkloadConst_inr]
  refine ⟨fun ⟨h₁, h₂⟩ j j' ↦ ⟨?_, ?_⟩, fun h ↦ ⟨fun j j' ↦ ?_, fun j j' ↦ ?_⟩⟩
  · have hα := hpos.1 j j'
    have hle := h₁ j j'
    have hprod : α j j' * (workloadDiff ξ x j j' - Δ) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod hα
  · have hβ := hpos.2 j j'
    have hle := h₂ j j'
    have hprod : β j j' * (-workloadDiff ξ x j j' - Δ) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod hβ
  · have hmul := mul_nonpos_of_nonneg_of_nonpos (hpos.1 j j').le (h j j').1
    linarith
  · have hmul := mul_nonpos_of_nonneg_of_nonpos (hpos.2 j j').le (h j j').2
    linarith

/-- For strictly positive scaling matrices `IsPosScaling α β`, the sublevel set
`{ξ | maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ 0}` coincides with
`workloadFairEvent x Δ`. -/
theorem setOf_maxAffineLoss_scaledWorkload_nonpos {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {α β : Matrix J J ℝ} (hpos : IsPosScaling α β) (x : Matrix I J ℝ) (Δ : ℝ) :
    {ξ | maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ 0} =
      workloadFairEvent x Δ := by
  ext ξ
  exact maxAffineLoss_scaledWorkload_nonpos_iff hpos

/-- Exact scaled-constraint characterization of `drFairAllocationSet`: for any `IsPosScaling α β`,
`x ∈ drFairAllocationSet Ξ μ Δ ε` iff every `Q ∈ meanSupportAmbiguitySet Ξ μ` gives probability
at least `1 - ε` to
`{ξ | maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ 0}`. -/
theorem mem_drFairAllocationSet_iff_maxAffineLoss {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {Δ ε : ℝ} {α β : Matrix J J ℝ}
    (hpos : IsPosScaling α β) {x : Matrix I J ℝ} :
    x ∈ drFairAllocationSet Ξ μ Δ ε ↔
      ∀ Q ∈ meanSupportAmbiguitySet Ξ μ,
        1 - ε ≤ Q.real
          {ξ | maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ 0} := by
  simp only [mem_drFairAllocationSet_iff, isStochasticFairFeasible_iff,
    setOf_maxAffineLoss_scaledWorkload_nonpos hpos]

end ScaledConstraints

/-! ### 3. Worst-case workload CVaR, safe CVaR set, and linear programming reformulations -/

section WorstCaseWorkloadCVaR

/-- Worst-case Conditional Value-at-Risk `ℛ_{α, β}(x)` of the scaled piecewise-affine fairness
loss over `meanSupportAmbiguitySet Ξ μ`. -/
noncomputable def worstCaseWorkloadCVaR {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) : ℝ :=
  worstCaseLinearCVaR Ξ μ ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)

/-- Definitional unfolding of `worstCaseWorkloadCVaR`. -/
theorem worstCaseWorkloadCVaR_def {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR Ξ μ ε Δ α β x =
      worstCaseLinearCVaR Ξ μ ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) := by
  rfl

@[simp, grind =]
theorem worstCaseWorkloadCVaR_apply {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR Ξ μ ε Δ α β x =
      worstCaseLinearCVaR Ξ μ ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) := by
  rfl

/-- Agreement between `worstCaseLinearCVaR` indexed over `Fin (2 * nJ ^ 2)` and
`worstCaseWorkloadCVaR`. -/
theorem worstCaseLinearCVaR_scaledWorkloadFin_eq {I : Type*} [Fintype I] {nJ : ℕ} [NeZero nJ]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) :
    worstCaseLinearCVaR Ξ μ ε (scaledWorkloadVecFin α β x) (scaledWorkloadConstFin α β Δ) =
      worstCaseWorkloadCVaR Ξ μ ε Δ α β x := by
  have hloss : maxAffineLoss (scaledWorkloadVecFin α β x) (scaledWorkloadConstFin α β Δ) =
      maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) :=
    funext (maxAffineLoss_scaledWorkloadFin_eq α β Δ x)
  rw [worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def, worstCaseLinearCVaR_def, hloss]

/-- Safe worst-case CVaR allocation set
`𝒳^∘(α, β) := {x | worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ 0}`. -/
def cvarFairAllocationSet {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) : Set (Matrix I J ℝ) :=
  {x | worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ 0}

/-- Definitional unfolding of `cvarFairAllocationSet`. -/
theorem cvarFairAllocationSet_def {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ) :
    cvarFairAllocationSet Ξ μ ε Δ α β = {x | worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_cvarFairAllocationSet_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} :
    x ∈ cvarFairAllocationSet Ξ μ ε Δ α β ↔ worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ 0 := by
  exact Iff.rfl

/-- **Conservative CVaR approximation inclusion**: for a compact support `Ξ`, risk tolerance
`ε ∈ Set.Ioo 0 1`, and strictly positive scaling matrices `IsPosScaling α β`, every allocation in
`cvarFairAllocationSet Ξ μ ε Δ α β` belongs to `drFairAllocationSet Ξ μ Δ ε`. -/
theorem cvarFairAllocationSet_subset_drFairAllocationSet {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ}
    (hΞ : IsCompact Ξ) (hε : ε ∈ Set.Ioo 0 1) (hpos : IsPosScaling α β) :
    cvarFairAllocationSet Ξ μ ε Δ α β ⊆ drFairAllocationSet Ξ μ Δ ε := by
  intro x hx
  rw [mem_drFairAllocationSet_iff_maxAffineLoss hpos]
  intro Q hQ
  exact prob_le_zero_ge_one_sub_of_worstCaseLinearCVaR_nonpos hΞ hQ hε
    (mem_cvarFairAllocationSet_iff.mp hx)

/-- **Joint positive homogeneity of `worstCaseWorkloadCVaR`**: scaling both `α` and `β` by `t > 0`
scales `worstCaseWorkloadCVaR` by `t`. -/
theorem worstCaseWorkloadCVaR_pos_smul {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ t : ℝ} (hΞ : IsCompact Ξ)
    (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR Ξ μ ε Δ (t • α) (t • β) x =
      t * worstCaseWorkloadCVaR Ξ μ ε Δ α β x := by
  rw [worstCaseWorkloadCVaR_def, scaledWorkloadVec_smul, scaledWorkloadConst_smul,
    worstCaseLinearCVaR_pos_smul hΞ hne hε ht, ← worstCaseWorkloadCVaR_def]

/-- **Scale invariance of `cvarFairAllocationSet`**: scaling both `α` and `β` by `t > 0` leaves
`cvarFairAllocationSet Ξ μ ε Δ α β` unchanged. -/
theorem cvarFairAllocationSet_pos_smul {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ t : ℝ} (hΞ : IsCompact Ξ)
    (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) (hε : ε ∈ Set.Ioo 0 1) (ht : 0 < t)
    (α β : Matrix J J ℝ) :
    cvarFairAllocationSet Ξ μ ε Δ (t • α) (t • β) = cvarFairAllocationSet Ξ μ ε Δ α β := by
  ext x
  rw [mem_cvarFairAllocationSet_iff, mem_cvarFairAllocationSet_iff,
    worstCaseWorkloadCVaR_pos_smul hΞ hne hε ht]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h ht, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ht.le h⟩

/-- Optimality predicate for the conservative worst-case CVaR allocation problem over
`taskAssignmentSet I J ∩ cvarFairAllocationSet Ξ μ ε Δ α β`. -/
def IsCVaRFairOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ) (Δ ε : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ x ∈ cvarFairAllocationSet Ξ μ ε Δ α β ∧
    ∀ x' ∈ taskAssignmentSet I J, x' ∈ cvarFairAllocationSet Ξ μ ε Δ α β →
      allocationReward r x' ≤ allocationReward r x

/-- Definitional unfolding of `IsCVaRFairOptimal`. -/
theorem isCVaRFairOptimal_def {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ) (Δ ε : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) :
    IsCVaRFairOptimal Ξ μ r Δ ε α β x =
      (x ∈ taskAssignmentSet I J ∧ x ∈ cvarFairAllocationSet Ξ μ ε Δ α β ∧
        ∀ x' ∈ taskAssignmentSet I J, x' ∈ cvarFairAllocationSet Ξ μ ε Δ α β →
          allocationReward r x' ≤ allocationReward r x) := by
  rfl

@[simp, grind =]
theorem isCVaRFairOptimal_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {r : Matrix I J ℝ} {Δ ε : ℝ} {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} :
    IsCVaRFairOptimal Ξ μ r Δ ε α β x ↔
      x ∈ taskAssignmentSet I J ∧ x ∈ cvarFairAllocationSet Ξ μ ε Δ α β ∧
        ∀ x' ∈ taskAssignmentSet I J, x' ∈ cvarFairAllocationSet Ξ μ ε Δ α β →
          allocationReward r x' ≤ allocationReward r x := by
  exact Iff.rfl

/-- Every optimizer `x_cvar` of the conservative CVaR approximation (under `IsPosScaling α β`) is
feasible for the exact distributionally robust problem and yields a valid lower bound on every
optimal reward `allocationReward r x_dro`. -/
theorem allocationReward_le_of_isCVaRFairOptimal_of_isDRFairOptimal {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty J] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {r : Matrix I J ℝ} {Δ ε : ℝ}
    {α β : Matrix J J ℝ} (hΞ : IsCompact Ξ) (hε : ε ∈ Set.Ioo 0 1) (hpos : IsPosScaling α β)
    {x_cvar x_dro : Matrix I J ℝ} (hcvar : IsCVaRFairOptimal Ξ μ r Δ ε α β x_cvar)
    (hdro : IsDRFairOptimal Ξ μ r Δ ε x_dro) :
    (x_cvar ∈ taskAssignmentSet I J ∧ x_cvar ∈ drFairAllocationSet Ξ μ Δ ε) ∧
      allocationReward r x_cvar ≤ allocationReward r x_dro := by
  obtain ⟨hx_task, hx_cvar, _⟩ := isCVaRFairOptimal_iff.mp hcvar
  have hx_dr : x_cvar ∈ drFairAllocationSet Ξ μ Δ ε :=
    cvarFairAllocationSet_subset_drFairAllocationSet hΞ hε hpos hx_cvar
  exact ⟨⟨hx_task, hx_dr⟩, (isDRFairOptimal_iff.mp hdro).2.2 x_cvar hx_task hx_dr⟩

/-- **Strong duality and simultaneous primal-dual attainment for `worstCaseWorkloadCVaR`**:
over a compact polyhedron `Matrix.matrixPolyhedron G h` containing `μ`, for `ε ∈ Set.Ioo 0 1`,
there exist a worst-case probability measure `Q_star` and optimal LP variables
`(γ, τ, lam, η₀, η)` attaining `worstCaseWorkloadCVaR` and the LP minimum with zero gap. -/
theorem exists_worstCaseWorkloadCVaR_primal_max_and_lp_min {I J M : Type*} [Fintype I]
    [Fintype J] [Nonempty J] [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {ε : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
      (η : (J × J) ⊕ (J × J) → M → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ ∧
      IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₀ η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦
            cvar Q ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ))) ''
          meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ)
        (cvar Q_star ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ))) ∧
      IsLeast
        {v : ℝ | ∃ (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ)
          (η' : (J × J) ⊕ (J × J) → M → ℝ),
          IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
            γ' τ' lam' η₀' η' ∧ v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
        momentDualObj μ γ lam := by
  obtain ⟨Q_star, γ, τ, lam, η₀, η, hQ, hdual, hMax, hMin, hEq⟩ :=
    exists_worstCaseLinearCVaR_primal_max_and_lp_min hΞ hμ hε
      (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
  refine ⟨Q_star, γ, τ, lam, η₀, η, hQ, hdual, hMax, hMin, ?_⟩
  rw [worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def, hMax.csSup_eq, hEq]

/-- **Linear programming reformulation of `worstCaseWorkloadCVaR`**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, `worstCaseWorkloadCVaR` equals the infimal objective
`momentDualObj μ γ lam` over `IsCVaRReforDualFeasible`. -/
theorem worstCaseWorkloadCVaR_eq_sInf_lp {I J M : Type*} [Fintype I] [Fintype J] [Nonempty J]
    [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
        (η : (J × J) ⊕ (J × J) → M → ℝ),
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} :=
  worstCaseLinearCVaR_eq_sInf_lp hΞ hμ hε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)

/-- **Strict-Slater specialization of `worstCaseWorkloadCVaR_eq_sInf_lp`**: under
`∀ m, (G *ᵥ μ) m < h m`, `worstCaseWorkloadCVaR` equals the infimal LP objective. -/
theorem worstCaseWorkloadCVaR_eq_sInf_lp_of_strict {I J M : Type*} [Fintype I] [Fintype J]
    [Nonempty J] [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hlt : ∀ m : M, (G *ᵥ μ) m < h m)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
        (η : (J × J) ⊕ (J × J) → M → ℝ),
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} :=
  worstCaseWorkloadCVaR_eq_sInf_lp hΞ (mem_matrixPolyhedron_of_lt hlt) hε Δ α β x

/-- **Topological-interior specialization of `worstCaseWorkloadCVaR_eq_sInf_lp`**: under
`μ ∈ interior (Matrix.matrixPolyhedron G h)`, `worstCaseWorkloadCVaR` equals the infimal LP
objective. -/
theorem worstCaseWorkloadCVaR_eq_sInf_lp_of_mem_interior {I J M : Type*} [Fintype I]
    [Fintype J] [Nonempty J] [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {ε : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ interior (Matrix.matrixPolyhedron G h)) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
        (η : (J × J) ⊕ (J × J) → M → ℝ),
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} :=
  worstCaseWorkloadCVaR_eq_sInf_lp hΞ (interior_subset hμ) hε Δ α β x

/-- **Row-major `Fin (2 * nJ ^ 2)` linear programming reformulation of `worstCaseWorkloadCVaR`**:
for `nJ ≠ 0` workers, `worstCaseWorkloadCVaR` equals the infimal LP objective over multiplier
families indexed explicitly by `Fin (2 * nJ ^ 2)`. -/
theorem worstCaseWorkloadCVaR_fin_eq_sInf_lp {I M : Type*} [Fintype I] [Fintype M] {nJ : ℕ}
    [NeZero nJ] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix (Fin nJ) (Fin nJ) ℝ)
    (x : Matrix I (Fin nJ) ℝ) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
      sInf {v : ℝ | ∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
        (η : Fin (2 * nJ ^ 2) → M → ℝ),
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVecFin α β x)
          (scaledWorkloadConstFin α β Δ) γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} := by
  rw [← worstCaseLinearCVaR_scaledWorkloadFin_eq]
  exact worstCaseLinearCVaR_eq_sInf_lp hΞ hμ hε (scaledWorkloadVecFin α β x)
    (scaledWorkloadConstFin α β Δ)

/-- **Minimax identity for `worstCaseWorkloadCVaR`**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, the worst-case CVaR equals the infimum over `τ : ℝ`
of the worst-case expected lifted piecewise-affine loss. -/
theorem worstCaseWorkloadCVaR_minimax_eq {I J M : Type*} [Fintype I] [Fintype J] [Nonempty J]
    [Finite M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (Δ : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x =
      sInf (Set.range fun τ : ℝ ↦
        worstCaseExpectedLoss (Matrix.matrixPolyhedron G h) μ
          (cvarLiftedVec ε (scaledWorkloadVec α β x) ∘
            (optionEquivFinSucc ((J × J) ⊕ (J × J))).symm)
          (cvarLiftedConst ε (scaledWorkloadConst α β Δ) τ ∘
            (optionEquivFinSucc ((J × J) ⊕ (J × J))).symm)) :=
  worstCaseLinearCVaR_minimax_eq hΞ hμ hε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)

/-! ### 4. Conservative mixed-binary linear reformulation -/

/-- Feasibility predicate for the conservative mixed-binary linear reformulation of the
distributionally robust fairness-constrained allocation problem at fixed scaling `(α, β)`. -/
def IsDRApproxReforFeasible {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧
    IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
      γ τ lam η₀ η ∧
    momentDualObj μ γ lam ≤ 0

/-- Definitional unfolding of `IsDRApproxReforFeasible`. -/
theorem isDRApproxReforFeasible_def {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η =
      (x ∈ taskAssignmentSet I J ∧
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₀ η ∧
        momentDualObj μ γ lam ≤ 0) := by
  rfl

@[simp, grind =]
theorem isDRApproxReforFeasible_iff {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η ↔
      x ∈ taskAssignmentSet I J ∧
        IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
          γ τ lam η₀ η ∧
        momentDualObj μ γ lam ≤ 0 := by
  exact Iff.rfl

/-- Optimality predicate for the conservative mixed-binary linear reformulation at fixed `(α, β)`:
`(x, γ, τ, lam, η₀, η)` is feasible and maximizes `allocationReward r x` over all feasible
tuples. -/
def IsDRApproxReforOptimal {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η ∧
    ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ)
      (η' : (J × J) ⊕ (J × J) → M → ℝ),
      IsDRApproxReforFeasible G h μ ε Δ α β x' γ' τ' lam' η₀' η' →
        allocationReward r x' ≤ allocationReward r x

/-- Definitional unfolding of `IsDRApproxReforOptimal`. -/
theorem isDRApproxReforOptimal_def {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsDRApproxReforOptimal G h μ r ε Δ α β x γ τ lam η₀ η =
      (IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η ∧
        ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ)
          (η' : (J × J) ⊕ (J × J) → M → ℝ),
          IsDRApproxReforFeasible G h μ ε Δ α β x' γ' τ' lam' η₀' η' →
            allocationReward r x' ≤ allocationReward r x) := by
  rfl

@[simp, grind =]
theorem isDRApproxReforOptimal_iff {I J M : Type*} [Fintype I] [Fintype J] [Fintype M]
    {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ : ℝ}
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsDRApproxReforOptimal G h μ r ε Δ α β x γ τ lam η₀ η ↔
      IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η ∧
        ∀ (x' : Matrix I J ℝ) (γ' τ' : ℝ) (lam' : I → ℝ) (η₀' : M → ℝ)
          (η' : (J × J) ⊕ (J × J) → M → ℝ),
          IsDRApproxReforFeasible G h μ ε Δ α β x' γ' τ' lam' η₀' η' →
            allocationReward r x' ≤ allocationReward r x := by
  exact Iff.rfl

/-- **Exact projection equivalence of `IsDRApproxReforFeasible`**: over a compact polyhedron
`Matrix.matrixPolyhedron G h` containing `μ`, an allocation `x` admits dual multipliers satisfying
`IsDRApproxReforFeasible` if and only if `x ∈ taskAssignmentSet I J` and
`x ∈ cvarFairAllocationSet (Matrix.matrixPolyhedron G h) μ ε Δ α β`. -/
theorem exists_isDRApproxReforFeasible_iff {I J M : Type*} [Fintype I] [Fintype J] [Nonempty J]
    [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε Δ : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) :
    (∃ (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ) (η : (J × J) ⊕ (J × J) → M → ℝ),
        IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η) ↔
      x ∈ taskAssignmentSet I J ∧
        x ∈ cvarFairAllocationSet (Matrix.matrixPolyhedron G h) μ ε Δ α β := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, τ, lam, η₀, η, hx_task, hdual, hobj⟩
    refine ⟨hx_task, mem_cvarFairAllocationSet_iff.mpr ?_⟩
    rw [worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def]
    have hne : (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty :=
      ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact (cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hε hdual).trans hobj
  · rintro ⟨hx_task, hx_cvar⟩
    obtain ⟨_, γ, τ, lam, η₀, η, _, hdual, _, _, hEq⟩ :=
      exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ α β x
    refine ⟨γ, τ, lam, η₀, η, hx_task, hdual, ?_⟩
    rw [← hEq]
    exact mem_cvarFairAllocationSet_iff.mp hx_cvar

/-- Equivalence between `IsDRApproxReforOptimal` on the lifted variables and `IsCVaRFairOptimal`
on the allocation variable `x`. -/
theorem isDRApproxReforOptimal_iff_isCVaRFairOptimal {I J M : Type*} [Fintype I] [Fintype J]
    [Nonempty J] [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsDRApproxReforOptimal G h μ r ε Δ α β x γ τ lam η₀ η ↔
      IsDRApproxReforFeasible G h μ ε Δ α β x γ τ lam η₀ η ∧
        IsCVaRFairOptimal (Matrix.matrixPolyhedron G h) μ r Δ ε α β x := by
  rw [isDRApproxReforOptimal_iff, isCVaRFairOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, _, _, hmax⟩ ↦ ⟨hfeas, ?_⟩⟩
  · obtain ⟨hx_task, hx_cvar⟩ :=
      (exists_isDRApproxReforFeasible_iff hΞ hμ hε α β x).mp ⟨γ, τ, lam, η₀, η, hfeas⟩
    refine ⟨hx_task, hx_cvar, fun x' hx'_task hx'_cvar ↦ ?_⟩
    obtain ⟨γ', τ', lam', η₀', η', hfeas'⟩ :=
      (exists_isDRApproxReforFeasible_iff hΞ hμ hε α β x').mpr ⟨hx'_task, hx'_cvar⟩
    exact hmax x' γ' τ' lam' η₀' η' hfeas'
  · intro x' γ' τ' lam' η₀' η' hfeas'
    obtain ⟨hx'_task, hx'_cvar⟩ :=
      (exists_isDRApproxReforFeasible_iff hΞ hμ hε α β x').mp ⟨γ', τ', lam', η₀', η', hfeas'⟩
    exact hmax x' hx'_task hx'_cvar

/-- Whenever `taskAssignmentSet I J ∩ cvarFairAllocationSet (Matrix.matrixPolyhedron G h) μ ε Δ α β`
is nonempty, the conservative linear reformulation attains an optimal solution. -/
theorem exists_isDRApproxReforOptimal {I J M : Type*} [Fintype I] [Fintype J] [Nonempty J]
    [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} (r : Matrix I J ℝ) {ε Δ : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) {α β : Matrix J J ℝ}
    (hfeas : (taskAssignmentSet I J ∩
      cvarFairAllocationSet (Matrix.matrixPolyhedron G h) μ ε Δ α β).Nonempty) :
    ∃ (x_star : Matrix I J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
      (η : (J × J) ⊕ (J × J) → M → ℝ),
      IsDRApproxReforOptimal G h μ r ε Δ α β x_star γ τ lam η₀ η := by
  classical
  have hfin : (taskAssignmentSet I J ∩
      cvarFairAllocationSet (Matrix.matrixPolyhedron G h) μ ε Δ α β).Finite :=
    (finite_taskAssignmentSet (I := I) (J := J)).inter_of_left _
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    exact ⟨x₀, (Set.Finite.mem_toFinset hfin).mpr hx₀⟩
  obtain ⟨x_star, hx_mem, hx_max⟩ := hfin.toFinset.exists_max_image (allocationReward r) hne
  obtain ⟨hx_task, hx_cvar⟩ := (Set.Finite.mem_toFinset hfin).mp hx_mem
  obtain ⟨γ, τ, lam, η₀, η, hfeas_star⟩ :=
    (exists_isDRApproxReforFeasible_iff hΞ hμ hε α β x_star).mpr ⟨hx_task, hx_cvar⟩
  refine ⟨x_star, γ, τ, lam, η₀, η,
    (isDRApproxReforOptimal_iff_isCVaRFairOptimal hΞ hμ hε).mpr
      ⟨hfeas_star, isCVaRFairOptimal_iff.mpr ⟨hx_task, hx_cvar, fun x' hx'_task hx'_cvar ↦ ?_⟩⟩⟩
  exact hx_max x' ((Set.Finite.mem_toFinset hfin).mpr ⟨hx'_task, hx'_cvar⟩)

/-- **Conservative guarantee of the linear reformulation**: for any fixed strictly positive scaling
matrices `IsPosScaling α β`, if `(x_star, γ, τ, lam, η₀, η)` is optimal for the linear
reformulation, then `x_star` is feasible for the distributionally robust problem, an optimal
solution `x_dro` of the distributionally robust problem exists, and every such `x_dro` satisfies
`allocationReward r x_star ≤ allocationReward r x_dro`. -/
theorem isDRFairFeasible_and_le_of_isDRApproxReforOptimal {I J M : Type*} [Fintype I]
    [Fintype J] [Nonempty J] [Fintype M] {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ : ℝ} {α β : Matrix J J ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (hpos : IsPosScaling α β)
    {x_star : Matrix I J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ}
    (hopt : IsDRApproxReforOptimal G h μ r ε Δ α β x_star γ τ lam η₀ η) :
    x_star ∈ taskAssignmentSet I J ∧
      x_star ∈ drFairAllocationSet (Matrix.matrixPolyhedron G h) μ Δ ε ∧
      (∃ x_dro : Matrix I J ℝ,
        IsDRFairOptimal (Matrix.matrixPolyhedron G h) μ r Δ ε x_dro) ∧
      ∀ x_dro : Matrix I J ℝ,
        IsDRFairOptimal (Matrix.matrixPolyhedron G h) μ r Δ ε x_dro →
          allocationReward r x_star ≤ allocationReward r x_dro := by
  obtain ⟨_, hcvar⟩ := (isDRApproxReforOptimal_iff_isCVaRFairOptimal hΞ hμ hε).mp hopt
  obtain ⟨hx_task, hx_cvar, _⟩ := isCVaRFairOptimal_iff.mp hcvar
  have hx_dr : x_star ∈ drFairAllocationSet (Matrix.matrixPolyhedron G h) μ Δ ε :=
    cvarFairAllocationSet_subset_drFairAllocationSet hΞ hε hpos hx_cvar
  refine ⟨hx_task, hx_dr, exists_isDRFairOptimal r ⟨x_star, hx_task, hx_dr⟩, fun x_dro hdro ↦ ?_⟩
  exact (allocationReward_le_of_isCVaRFairOptimal_of_isDRFairOptimal hΞ hε hpos hcvar hdro).2

end WorstCaseWorkloadCVaR

end Papers.arxiv_2103_04166
