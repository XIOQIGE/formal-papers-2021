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

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2103_04166.Defs
public import Papers.arxiv_2103_04166.Duality

/-!
# Hyperrectangular Support Sets, Polyhedral Representation, and Mean-Value Benchmark

This module formalizes the hyperrectangular support geometry from Section 4
(``) and the deterministic mean-value benchmark problem from Section 5
(``) of `arXiv:2103.04166v1`:

1. **Hyperrectangular support sets (``)**:
   - Reuses the canonical hyperrectangle carrier `Convex.piBox l u` from
     `PaperLib.Analysis.PolyhedralBanach.Hyperrectangle`, adding compactness, closedness,
     Borel measurability, and convexity bridges (`isCompact_piBox`, `isClosed_piBox`,
     `measurableSet_piBox`, `convex_piBox`).
2. **Polyhedral matrix representation**:
   - `boxConstraintMatrix I := Matrix.fromRows 1 (-1)` and
     `boxConstraintRHS l u := Sum.elim u (-l)`, with evaluation lemmas
     `boxConstraintMatrix_mulVec_inl`, `boxConstraintMatrix_mulVec_inr`,
     `boxConstraintMatrix_transpose_mulVec`, and `boxConstraintRHS_dotProduct`.
   - Exact polyhedral coincidence `matrixPolyhedron_boxConstraint_eq`, strict-Slater
     equivalence `forall_boxConstraint_lt_iff`, polyhedral compactness, and strong moment duality.
3. **Section 5 mean-value benchmark (``)**:
   - `IsMeanBenchmarkFeasible`, `meanBenchmarkObj`, and `IsMeanBenchmarkOptimal`.
   - Equivalence `isMeanBenchmarkFeasible_iff_workloadSpread_le`, feasibility
     `exists_isMeanBenchmarkFeasible_of_mem_taskAssignmentSet`, and attainment
     `exists_isMeanBenchmarkOptimal` under `0 ≤ bigM`.

All results are proved under standard Lean axioms.

## Main declarations

* `isCompact_piBox`, `isClosed_piBox`, `measurableSet_piBox`, `convex_piBox`
* `boxConstraintMatrix`, `boxConstraintRHS`, `boxConstraintMatrix_mulVec_inl`,
  `boxConstraintMatrix_mulVec_inr`, `boxConstraintMatrix_transpose_mulVec`,
  `boxConstraintRHS_dotProduct`, `matrixPolyhedron_boxConstraint_eq`,
  `forall_boxConstraint_lt_iff`, `isCompact_matrixPolyhedron_boxConstraint`,
  `meanSupportAmbiguitySet_piBox_nonempty_iff`,
  `exists_primal_max_and_momentDual_min_hyperrectangle`
* `IsMeanBenchmarkFeasible`, `meanBenchmarkObj`, `IsMeanBenchmarkOptimal`,
  `isMeanBenchmarkFeasible_iff_workloadSpread_le`,
  `exists_isMeanBenchmarkFeasible_of_mem_taskAssignmentSet`, `exists_isMeanBenchmarkOptimal`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Hyperrectangular Support Set (``, ``, lines 398–434):
    `Convex.piBox`, `isCompact_piBox`, `boxConstraintMatrix`, `boxConstraintRHS`,
    `matrixPolyhedron_boxConstraint_eq`, `forall_boxConstraint_lt_iff`,
    `exists_primal_max_and_momentDual_min_hyperrectangle`.
  * Mean-Value Benchmark (``, ``, lines 532–541):
    `IsMeanBenchmarkFeasible`, `meanBenchmarkObj`, `IsMeanBenchmarkOptimal`,
    `isMeanBenchmarkFeasible_iff_workloadSpread_le`,
    `exists_isMeanBenchmarkFeasible_of_mem_taskAssignmentSet`, `exists_isMeanBenchmarkOptimal`,
    `eq_max_spread_of_isMeanBenchmarkOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Topological and convexity properties of `Convex.piBox` -/

section HyperrectangleSet

/-- Every hyperrectangle `Convex.piBox l u` in `I → ℝ` is compact in the product topology. -/
theorem isCompact_piBox {I : Type*} (l u : I → ℝ) :
    IsCompact (Convex.piBox l u) := by
  rw [Convex.piBox_eq_univ_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- Every hyperrectangle `Convex.piBox l u` in `I → ℝ` is closed in the product topology. -/
theorem isClosed_piBox {I : Type*} (l u : I → ℝ) :
    IsClosed (Convex.piBox l u) :=
  (isCompact_piBox l u).isClosed

/-- Every hyperrectangle `Convex.piBox l u` in `I → ℝ` is Borel measurable. -/
theorem measurableSet_piBox {I : Type*} [Countable I] (l u : I → ℝ) :
    MeasurableSet (Convex.piBox l u) :=
  (isClosed_piBox l u).measurableSet

/-- Every hyperrectangle `Convex.piBox l u` is convex over `ℝ`. -/
theorem convex_piBox {I : Type*} (l u : I → ℝ) :
    Convex ℝ (Convex.piBox l u) := by
  rw [Convex.piBox_eq_univ_pi]
  exact convex_pi fun i _ ↦ convex_Icc (l i) (u i)

end HyperrectangleSet

/-! ### 2. Polyhedral matrix representation of the hyperrectangle -/

section BoxPolyhedron

/-- Block constraint matrix `[1; -1]` representing the upper and lower box inequalities `ξ ≤ u`
and `-ξ ≤ -l` as `boxConstraintMatrix I *ᵥ ξ ≤ boxConstraintRHS l u`. -/
def boxConstraintMatrix (I : Type*) [DecidableEq I] : Matrix (I ⊕ I) I ℝ :=
  Matrix.fromRows 1 (-1)

/-- Definitional unfolding of `boxConstraintMatrix`. -/
theorem boxConstraintMatrix_def (I : Type*) [DecidableEq I] :
    boxConstraintMatrix I = Matrix.fromRows 1 (-1) := by rfl

/-- Block right-hand side vector `Sum.elim u (-l)` matching `boxConstraintMatrix I`. -/
def boxConstraintRHS {I : Type*} (l u : I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim u (-l)

/-- Definitional unfolding of `boxConstraintRHS`. -/
theorem boxConstraintRHS_def {I : Type*} (l u : I → ℝ) :
    boxConstraintRHS l u = Sum.elim u (-l) := by rfl

@[simp, grind =]
theorem boxConstraintRHS_apply_inl {I : Type*} (l u : I → ℝ) (i : I) :
    boxConstraintRHS l u (Sum.inl i) = u i := by rfl

@[simp, grind =]
theorem boxConstraintRHS_apply_inr {I : Type*} (l u : I → ℝ) (i : I) :
    boxConstraintRHS l u (Sum.inr i) = -(l i) := by rfl

@[simp]
theorem boxConstraintMatrix_mulVec_inl {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → ℝ) (i : I) :
    (boxConstraintMatrix I *ᵥ ξ) (Sum.inl i) = ξ i := by
  rw [boxConstraintMatrix_def, Matrix.mulVec, dotProduct]
  simp [Matrix.fromRows_apply_inl, Matrix.one_apply]

@[simp]
theorem boxConstraintMatrix_mulVec_inr {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → ℝ) (i : I) :
    (boxConstraintMatrix I *ᵥ ξ) (Sum.inr i) = -(ξ i) := by
  rw [boxConstraintMatrix_def, Matrix.mulVec, dotProduct]
  simp [Matrix.fromRows_apply_inr, Matrix.one_apply]

@[simp]
theorem boxConstraintMatrix_transpose_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (η : I ⊕ I → ℝ) :
    (boxConstraintMatrix I)ᵀ *ᵥ η = fun i ↦ η (Sum.inl i) - η (Sum.inr i) := by
  ext i
  rw [boxConstraintMatrix_def, Matrix.mulVec, dotProduct]
  simp [Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.one_apply, sub_eq_add_neg]

@[simp]
theorem boxConstraintRHS_dotProduct {I : Type*} [Fintype I] (l u : I → ℝ) (η : I ⊕ I → ℝ) :
    boxConstraintRHS l u ⬝ᵥ η =
      u ⬝ᵥ (fun i ↦ η (Sum.inl i)) - l ⬝ᵥ (fun i ↦ η (Sum.inr i)) := by
  rw [boxConstraintRHS_def, dotProduct, Fintype.sum_sum_type]
  simp [dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib]

/-- The matrix polyhedron defined by `boxConstraintMatrix I` and `boxConstraintRHS l u` coincides
with `Convex.piBox l u`. -/
theorem matrixPolyhedron_boxConstraint_eq {I : Type*} [Fintype I] [DecidableEq I]
    (l u : I → ℝ) :
    Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) =
      Convex.piBox l u := by
  ext ξ
  rw [Matrix.mem_matrixPolyhedron_iff, Convex.mem_piBox_iff, Pi.le_def]
  refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h m ↦ ?_⟩
  · have hinr := h (Sum.inr i)
    simp only [boxConstraintMatrix_mulVec_inr, boxConstraintRHS_apply_inr, neg_le_neg_iff] at hinr
    exact hinr
  · have hinl := h (Sum.inl i)
    simp only [boxConstraintMatrix_mulVec_inl, boxConstraintRHS_apply_inl] at hinl
    exact hinl
  · rcases m with i | i
    · simp only [boxConstraintMatrix_mulVec_inl, boxConstraintRHS_apply_inl]
      exact (h i).2
    · simp only [boxConstraintMatrix_mulVec_inr, boxConstraintRHS_apply_inr, neg_le_neg_iff]
      exact (h i).1

/-- Strict polyhedral feasibility for `boxConstraintMatrix I` and `boxConstraintRHS l u` is
equivalent to strict coordinatewise containment `∀ i, l i < μ i ∧ μ i < u i`. -/
theorem forall_boxConstraint_lt_iff {I : Type*} [Fintype I] [DecidableEq I]
    {l u μ : I → ℝ} :
    (∀ m, (boxConstraintMatrix I *ᵥ μ) m < boxConstraintRHS l u m) ↔
      ∀ i, l i < μ i ∧ μ i < u i := by
  refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h m ↦ ?_⟩
  · have hinr := h (Sum.inr i)
    simp only [boxConstraintMatrix_mulVec_inr, boxConstraintRHS_apply_inr, neg_lt_neg_iff] at hinr
    exact hinr
  · have hinl := h (Sum.inl i)
    simp only [boxConstraintMatrix_mulVec_inl, boxConstraintRHS_apply_inl] at hinl
    exact hinl
  · rcases m with i | i
    · simp only [boxConstraintMatrix_mulVec_inl, boxConstraintRHS_apply_inl]
      exact (h i).2
    · simp only [boxConstraintMatrix_mulVec_inr, boxConstraintRHS_apply_inr, neg_lt_neg_iff]
      exact (h i).1

/-- The polyhedral representation of `Convex.piBox l u` via `boxConstraintMatrix I` and
`boxConstraintRHS l u` is compact. -/
theorem isCompact_matrixPolyhedron_boxConstraint {I : Type*} [Fintype I] [DecidableEq I]
    (l u : I → ℝ) :
    IsCompact (Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u)) := by
  rw [matrixPolyhedron_boxConstraint_eq]
  exact isCompact_piBox l u

/-- The hyperrectangular mean-support ambiguity set
`meanSupportAmbiguitySet (Convex.piBox l u) μ` is nonempty iff `μ ∈ Convex.piBox l u`. -/
theorem meanSupportAmbiguitySet_piBox_nonempty_iff {I : Type*} [Finite I]
    (l u μ : I → ℝ) :
    (meanSupportAmbiguitySet (Convex.piBox l u) μ).Nonempty ↔ μ ∈ Convex.piBox l u := by
  let _ : Fintype I := Fintype.ofFinite I
  classical
  rw [← matrixPolyhedron_boxConstraint_eq l u]
  exact meanSupportAmbiguitySet_matrixPolyhedron_nonempty_iff
    (boxConstraintMatrix I) (boxConstraintRHS l u) μ

/-- Specialization of strong moment duality and simultaneous attainment to a hyperrectangular
support `Convex.piBox l u` containing `μ`. -/
theorem exists_primal_max_and_momentDual_min_hyperrectangle {I : Type*} [Fintype I]
    [DecidableEq I] {l u μ : I → ℝ} {K : ℕ} (hμ : μ ∈ Convex.piBox l u)
    (c : Fin (K + 1) → I → ℝ) (d : Fin (K + 1) → ℝ) :
    ∃ (Q_star : Measure (I → ℝ)) (γ : ℝ) (lam : I → ℝ) (η : Fin (K + 1) → (I ⊕ I) → ℝ),
      Q_star ∈ meanSupportAmbiguitySet (Convex.piBox l u) μ ∧
      IsMomentDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) c d γ lam η ∧
      IsGreatest
        ((fun Q : Measure (I → ℝ) ↦ ∫ ξ, piecewiseAffineLoss c d ξ ∂Q) ''
          meanSupportAmbiguitySet (Convex.piBox l u) μ)
        (∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star) ∧
      IsLeast
        {v : ℝ | ∃ (γ' : ℝ) (lam' : I → ℝ) (η' : Fin (K + 1) → (I ⊕ I) → ℝ),
          IsMomentDualFeasible (boxConstraintMatrix I) (boxConstraintRHS l u) c d γ' lam' η' ∧
            v = momentDualObj μ γ' lam'}
        (momentDualObj μ γ lam) ∧
      ∫ ξ, piecewiseAffineLoss c d ξ ∂Q_star = momentDualObj μ γ lam := by
  have hΞ := isCompact_matrixPolyhedron_boxConstraint (I := I) l u
  have hμ' : μ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix I) (boxConstraintRHS l u) := by
    rwa [matrixPolyhedron_boxConstraint_eq]
  simpa only [matrixPolyhedron_boxConstraint_eq] using
    exists_primal_max_and_momentDual_min hΞ hμ' c d

end BoxPolyhedron

/-! ### 3. Section 5 mean-value benchmark optimization problem -/

section MeanBenchmark

/-- Feasibility predicate for the deterministic mean-value benchmark problem:
`x ∈ taskAssignmentSet I J`, `0 ≤ v`, and `-Δ - v ≤ workloadDiff μ x j j' ≤ Δ + v` for all
worker pairs `(j, j')`. -/
def IsMeanBenchmarkFeasible {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → ℝ) (Δ : ℝ) (x : Matrix I J ℝ) (v : ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
    ∀ j j' : J, -Δ - v ≤ workloadDiff μ x j j' ∧ workloadDiff μ x j j' ≤ Δ + v

/-- Definitional unfolding of `IsMeanBenchmarkFeasible`. -/
theorem isMeanBenchmarkFeasible_def {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → ℝ) (Δ : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    IsMeanBenchmarkFeasible μ Δ x v =
      (x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
        ∀ j j' : J, -Δ - v ≤ workloadDiff μ x j j' ∧ workloadDiff μ x j j' ≤ Δ + v) := by rfl

@[simp, grind =]
theorem isMeanBenchmarkFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    {μ : I → ℝ} {Δ : ℝ} {x : Matrix I J ℝ} {v : ℝ} :
    IsMeanBenchmarkFeasible μ Δ x v ↔
      x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
        ∀ j j' : J, -Δ - v ≤ workloadDiff μ x j j' ∧ workloadDiff μ x j j' ≤ Δ + v := by
  exact Iff.rfl

/-- Objective function `allocationReward r x - bigM * v` of the deterministic mean-value benchmark
problem. -/
def meanBenchmarkObj {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) : ℝ :=
  allocationReward r x - bigM * v

/-- Definitional unfolding of `meanBenchmarkObj`. -/
theorem meanBenchmarkObj_def {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    meanBenchmarkObj r bigM x v = allocationReward r x - bigM * v := by rfl

@[simp, grind =]
theorem meanBenchmarkObj_apply {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    meanBenchmarkObj r bigM x v = allocationReward r x - bigM * v := by rfl

/-- Optimality predicate for the deterministic mean-value benchmark problem: `(x, v)` is feasible
and maximizes `meanBenchmarkObj r bigM` over all feasible pairs `(x', v')`. -/
def IsMeanBenchmarkOptimal {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (μ : I → ℝ) (Δ bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) : Prop :=
  IsMeanBenchmarkFeasible μ Δ x v ∧
    ∀ x' : Matrix I J ℝ, ∀ v' : ℝ, IsMeanBenchmarkFeasible μ Δ x' v' →
      meanBenchmarkObj r bigM x' v' ≤ meanBenchmarkObj r bigM x v

/-- Definitional unfolding of `IsMeanBenchmarkOptimal`. -/
theorem isMeanBenchmarkOptimal_def {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (μ : I → ℝ) (Δ bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    IsMeanBenchmarkOptimal r μ Δ bigM x v =
      (IsMeanBenchmarkFeasible μ Δ x v ∧
        ∀ x' : Matrix I J ℝ, ∀ v' : ℝ, IsMeanBenchmarkFeasible μ Δ x' v' →
          meanBenchmarkObj r bigM x' v' ≤ meanBenchmarkObj r bigM x v) := by rfl

@[simp, grind =]
theorem isMeanBenchmarkOptimal_iff {I J : Type*} [Fintype I] [Fintype J]
    {r : Matrix I J ℝ} {μ : I → ℝ} {Δ bigM : ℝ} {x : Matrix I J ℝ} {v : ℝ} :
    IsMeanBenchmarkOptimal r μ Δ bigM x v ↔
      IsMeanBenchmarkFeasible μ Δ x v ∧
        ∀ x' : Matrix I J ℝ, ∀ v' : ℝ, IsMeanBenchmarkFeasible μ Δ x' v' →
          meanBenchmarkObj r bigM x' v' ≤ meanBenchmarkObj r bigM x v := by
  exact Iff.rfl

/-- On a nonempty finite worker set `J`, mean-benchmark feasibility of `(x, v)` is equivalent to
`x ∈ taskAssignmentSet I J`, `0 ≤ v`, and `workloadSpread μ x ≤ Δ + v`. -/
theorem isMeanBenchmarkFeasible_iff_workloadSpread_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {μ : I → ℝ} {Δ : ℝ} {x : Matrix I J ℝ} {v : ℝ} :
    IsMeanBenchmarkFeasible μ Δ x v ↔
      x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧ workloadSpread μ x ≤ Δ + v := by
  rw [isMeanBenchmarkFeasible_iff, workloadSpread_le_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h j j' ↦ abs_le.mpr ⟨by linarith [(h j j').1], (h j j').2⟩, fun h j j' ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h j j')
  exact ⟨by linarith, h₂⟩

/-- Every feasible pair `(x, v)` for the mean-value benchmark satisfies
`max 0 (workloadSpread μ x - Δ) ≤ v`. -/
theorem max_spread_le_of_isMeanBenchmarkFeasible {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {μ : I → ℝ} {Δ : ℝ} {x : Matrix I J ℝ} {v : ℝ}
    (hfeas : IsMeanBenchmarkFeasible μ Δ x v) :
    max 0 (workloadSpread μ x - Δ) ≤ v := by
  obtain ⟨_, hv0, hsp⟩ := isMeanBenchmarkFeasible_iff_workloadSpread_le.mp hfeas
  exact max_le hv0 (sub_le_iff_le_add'.mpr hsp)

/-- For every `x ∈ taskAssignmentSet I J`, choosing slack `v = max 0 (workloadSpread μ x - Δ)`
satisfies `IsMeanBenchmarkFeasible μ Δ x v`. -/
theorem isMeanBenchmarkFeasible_max_spread {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (μ : I → ℝ) (Δ : ℝ) {x : Matrix I J ℝ} (hx : x ∈ taskAssignmentSet I J) :
    IsMeanBenchmarkFeasible μ Δ x (max 0 (workloadSpread μ x - Δ)) := by
  rw [isMeanBenchmarkFeasible_iff_workloadSpread_le]
  refine ⟨hx, le_max_left _ _, ?_⟩
  linarith [le_max_right (0 : ℝ) (workloadSpread μ x - Δ)]

/-- Any binary task assignment `x ∈ taskAssignmentSet I J` admits a nonnegative slack `v` making
`(x, v)` feasible for the deterministic mean-value benchmark. -/
theorem exists_isMeanBenchmarkFeasible_of_mem_taskAssignmentSet {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty J] (μ : I → ℝ) (Δ : ℝ) {x : Matrix I J ℝ}
    (hx : x ∈ taskAssignmentSet I J) :
    ∃ v : ℝ, IsMeanBenchmarkFeasible μ Δ x v :=
  ⟨max 0 (workloadSpread μ x - Δ), isMeanBenchmarkFeasible_max_spread μ Δ hx⟩

/-- Zero-slack feasibility in the mean-value benchmark is equivalent to
`x ∈ taskAssignmentSet I J` and `workloadSpread μ x ≤ Δ`. -/
theorem isMeanBenchmarkFeasible_zero_iff {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {μ : I → ℝ} {Δ : ℝ} {x : Matrix I J ℝ} :
    IsMeanBenchmarkFeasible μ Δ x 0 ↔ x ∈ taskAssignmentSet I J ∧ workloadSpread μ x ≤ Δ := by
  rw [isMeanBenchmarkFeasible_iff_workloadSpread_le]
  simp

/-- When `0 ≤ bigM`, replacing `v` by the minimal slack `max 0 (workloadSpread μ x - Δ)` never
decreases `meanBenchmarkObj r bigM x v`. -/
theorem meanBenchmarkObj_le_max_spread_of_isMeanBenchmarkFeasible {I J : Type*} [Fintype I]
    [Fintype J] [Nonempty J] {r : Matrix I J ℝ} {μ : I → ℝ} {Δ bigM : ℝ}
    (hM : 0 ≤ bigM) {x : Matrix I J ℝ} {v : ℝ} (hfeas : IsMeanBenchmarkFeasible μ Δ x v) :
    meanBenchmarkObj r bigM x v ≤
      meanBenchmarkObj r bigM x (max 0 (workloadSpread μ x - Δ)) := by
  rw [meanBenchmarkObj_apply, meanBenchmarkObj_apply]
  have hv := max_spread_le_of_isMeanBenchmarkFeasible hfeas
  linarith [mul_le_mul_of_nonneg_left hv hM]

/-- Under a nonnegative penalty `0 ≤ bigM`, the deterministic mean-value benchmark attains its
optimum at some `(x_star, max 0 (workloadSpread μ x_star - Δ))`. -/
theorem exists_isMeanBenchmarkOptimal_max_spread {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] (r : Matrix I J ℝ) (μ : I → ℝ) (Δ bigM : ℝ) (hM : 0 ≤ bigM) :
    ∃ x_star : Matrix I J ℝ,
      IsMeanBenchmarkOptimal r μ Δ bigM x_star (max 0 (workloadSpread μ x_star - Δ)) := by
  classical
  have hne : (finite_taskAssignmentSet (I := I) (J := J)).toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := taskAssignmentSet_nonempty (I := I) (J := J)
    exact ⟨x₀, (Set.Finite.mem_toFinset _).mpr hx₀⟩
  let g : Matrix I J ℝ → ℝ := fun x ↦
    meanBenchmarkObj r bigM x (max 0 (workloadSpread μ x - Δ))
  obtain ⟨x_star, hx_mem, hx_max⟩ :=
    (finite_taskAssignmentSet (I := I) (J := J)).toFinset.exists_max_image g hne
  have hx_in : x_star ∈ taskAssignmentSet I J := (Set.Finite.mem_toFinset _).mp hx_mem
  refine ⟨x_star, isMeanBenchmarkFeasible_max_spread μ Δ hx_in, fun x' v' hfeas' ↦ ?_⟩
  have hle₁ := meanBenchmarkObj_le_max_spread_of_isMeanBenchmarkFeasible (r := r) hM hfeas'
  have hx'_in : x' ∈ taskAssignmentSet I J :=
    (isMeanBenchmarkFeasible_iff_workloadSpread_le.mp hfeas').1
  have hle₂ : g x' ≤ g x_star := hx_max x' ((Set.Finite.mem_toFinset _).mpr hx'_in)
  exact hle₁.trans hle₂

/-- Under a nonnegative penalty `0 ≤ bigM`, the deterministic mean-value benchmark problem admits
an optimal solution `(x_star, v_star)`. -/
theorem exists_isMeanBenchmarkOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (r : Matrix I J ℝ) (μ : I → ℝ) (Δ bigM : ℝ) (hM : 0 ≤ bigM) :
    ∃ (x_star : Matrix I J ℝ) (v_star : ℝ),
      IsMeanBenchmarkOptimal r μ Δ bigM x_star v_star := by
  obtain ⟨x_star, hopt⟩ := exists_isMeanBenchmarkOptimal_max_spread r μ Δ bigM hM
  exact ⟨x_star, max 0 (workloadSpread μ x_star - Δ), hopt⟩

/-- When the penalty `bigM` is strictly positive, every optimal slack `v` in the mean-value
benchmark equals `max 0 (workloadSpread μ x - Δ)`. -/
theorem eq_max_spread_of_isMeanBenchmarkOptimal {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {r : Matrix I J ℝ} {μ : I → ℝ} {Δ bigM : ℝ} (hM : 0 < bigM)
    {x : Matrix I J ℝ} {v : ℝ} (hopt : IsMeanBenchmarkOptimal r μ Δ bigM x v) :
    v = max 0 (workloadSpread μ x - Δ) := by
  obtain ⟨hfeas, hmax⟩ := hopt
  have hx : x ∈ taskAssignmentSet I J :=
    (isMeanBenchmarkFeasible_iff_workloadSpread_le.mp hfeas).1
  have hge := max_spread_le_of_isMeanBenchmarkFeasible hfeas
  have hobj := hmax x (max 0 (workloadSpread μ x - Δ))
    (isMeanBenchmarkFeasible_max_spread μ Δ hx)
  rw [meanBenchmarkObj_apply, meanBenchmarkObj_apply] at hobj
  have hmul : bigM * v ≤ bigM * max 0 (workloadSpread μ x - Δ) := by linarith
  have hle : v ≤ max 0 (workloadSpread μ x - Δ) := le_of_mul_le_mul_left hmul hM
  exact le_antisymm hle hge

end MeanBenchmark

end Papers.arxiv_2103_04166
