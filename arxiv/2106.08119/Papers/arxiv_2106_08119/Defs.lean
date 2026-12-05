module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.Order

/-!
# Foundational Quadratic-System Predicates and Frobenius Orthonormal Bases

This module develops the shared quadratic-form, positive-semidefinite relaxation, and
Frobenius-orthonormal basis foundations under standard Lean axioms for Alexander Barvinok and Mark
Rudelson, *When a system of real quadratic equations has a solution*, `arXiv:2106.08119v2`
(`main.tex`).

## Main declarations

1. **Quadratic form evaluation and solvability / PSD relaxation predicates**:
   `Papers.arxiv_2106_08119.quadEval`, `Papers.arxiv_2106_08119.HasQuadSolution`,
   `Papers.arxiv_2106_08119.HasNonzeroQuadSolution`,
   `Papers.arxiv_2106_08119.HasPSDRelaxation`,
   `Papers.arxiv_2106_08119.HasNontrivialPSDRelaxation`,
   `Papers.arxiv_2106_08119.quadEval_conj_transpose`,
   `Papers.arxiv_2106_08119.HasQuadSolution.hasPSDRelaxation`,
   `Papers.arxiv_2106_08119.HasNonzeroQuadSolution.hasNontrivialPSDRelaxation`,
   `Papers.arxiv_2106_08119.hasQuadSolution_trace_congr_span`,
   `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_congr_span`.
2. **Euclidean matrix combinations and Frobenius orthonormality**:
   `Papers.arxiv_2106_08119.matrixCombo`, `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal`,
   `Papers.arxiv_2106_08119.isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormal.linearIndependent`,
   `Papers.arxiv_2106_08119.trace_sq_matrixCombo_of_isFrobeniusOrthonormal`,
   `Papers.arxiv_2106_08119.trace_sq_matrixCombo_eq_one_of_mem_sphere`,
   `Papers.arxiv_2106_08119.IsFrobeniusOrthonormalBasis`,
   `Papers.arxiv_2106_08119.exists_isFrobeniusOrthonormalBasis`,
   `Papers.arxiv_2106_08119.sum_sq_eq_of_isFrobeniusOrthonormal_span_eq`.
3. **Domain-authentic `Fin 2` witnesses**:
   `Papers.arxiv_2106_08119.exists_hasQuadSolution_fin_two`,
   `Papers.arxiv_2106_08119.exists_hasPSDRelaxation_and_not_hasQuadSolution_fin_two`,
   `Papers.arxiv_2106_08119.exists_hasNonzeroQuadSolution_fin_two`,
   `Papers.arxiv_2106_08119.exists_not_hasNonzeroQuadSolution_fin_two`,
   `Papers.arxiv_2106_08119.exists_isFrobeniusOrthonormal_fin_two`,
   `Papers.arxiv_2106_08119.exists_not_isFrobeniusOrthonormal_fin_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` (``, ``): `quadEval`, `HasQuadSolution`,
  `HasNonzeroQuadSolution`.
- `` (``–``, L112–116): `HasPSDRelaxation`,
  `HasNontrivialPSDRelaxation`, `quadEval_conj_transpose`, `HasQuadSolution.hasPSDRelaxation`,
  `exists_hasPSDRelaxation_and_not_hasQuadSolution_fin_two`.
- `` (L145–167): `IsFrobeniusOrthonormal`, `IsFrobeniusOrthonormalBasis`,
  `hasQuadSolution_trace_congr_span`, `hasNonzeroQuadSolution_congr_span`,
  `exists_isFrobeniusOrthonormalBasis`, `sum_sq_eq_of_isFrobeniusOrthonormal_span_eq`.
- `` (``, ``): `matrixCombo`,
  `trace_sq_matrixCombo_of_isFrobeniusOrthonormal`, `trace_sq_matrixCombo_eq_one_of_mem_sphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Matrix
open scoped InnerProductSpace

/-! ### 1. Quadratic form evaluation and solvability / PSD relaxation predicates -/

section QuadEval

/-- Evaluates $\langle Q x, x \rangle_{\mathbb{R}}$ at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪Q.toEuclideanLin x, x⟫_ℝ

/-- Definitional formula `quadEval Q x = ⟪Q.toEuclideanLin x, x⟫_ℝ`. -/
theorem quadEval_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadEval Q x = ⟪Q.toEuclideanLin x, x⟫_ℝ := by rfl

/-- Evaluating the zero matrix quadratic form yields `0`. -/
@[simp, grind =] theorem quadEval_zero_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by simp [quadEval]

/-- Evaluating any quadratic form at the zero vector yields `0`. -/
@[simp, grind =] theorem quadEval_zero_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadEval Q 0 = 0 := by simp [quadEval]

/-- `quadEval` is additive in the matrix argument. -/
theorem quadEval_add_left {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (Q₁ + Q₂) x = quadEval Q₁ x + quadEval Q₂ x := by simp [quadEval, inner_add_left]

/-- `quadEval` commutes with negation in the matrix argument. -/
@[simp, grind =] theorem quadEval_neg_left {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadEval (-Q) x = -quadEval Q x := by simp [quadEval]

/-- `quadEval` preserves subtraction in the matrix argument. -/
theorem quadEval_sub_left {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadEval (Q₁ - Q₂) x = quadEval Q₁ x - quadEval Q₂ x := by
  rw [sub_eq_add_neg, quadEval_add_left, quadEval_neg_left, sub_eq_add_neg]

/-- `quadEval` is homogeneous of degree `1` in the matrix argument. -/
theorem quadEval_smul_left {n : ℕ} (r : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (r • Q) x = r * quadEval Q x := by simp [quadEval, real_inner_smul_left]

/-- `quadEval` commutes with finite sums in the matrix argument. -/
theorem quadEval_sum_left {ι : Type*} {n : ℕ} (s : Finset ι)
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (∑ i ∈ s, Q i) x = ∑ i ∈ s, quadEval (Q i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, quadEval_add_left, ih, Finset.sum_insert ha]

/-- `quadEval` is homogeneous of degree `2` in the vector argument. -/
theorem quadEval_smul_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadEval Q (r • x) = r ^ 2 * quadEval Q x := by
  rw [quadEval_def, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    ← quadEval_def]

/-- `quadEval` is even in the vector argument. -/
@[simp, grind =] theorem quadEval_neg_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadEval Q (-x) = quadEval Q x := by simpa using quadEval_smul_right Q (-1) x

/-- Evaluating the identity matrix quadratic form yields `‖x‖ ^ 2`. -/
@[simp, grind =] theorem quadEval_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by simp [quadEval]

/-- Coordinate dot-product formula `quadEval Q x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)`. -/
theorem quadEval_eq_dotProduct_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadEval Q x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  rw [quadEval_def, PiLp.inner_apply]
  simp only [toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]

/-- Congruence identity `quadEval (Tᵀ * Q * T) x = quadEval Q (T.toEuclideanLin x)`. -/
theorem quadEval_conj_transpose {n : ℕ} (Q T : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadEval (Tᵀ * Q * T) x = quadEval Q (T.toEuclideanLin x) := by
  rw [quadEval_eq_dotProduct_mulVec, quadEval_eq_dotProduct_mulVec]
  simp only [toLpLin_apply, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Trace pairing of `Q` with `vecMulVec x.ofLp x.ofLp` equals `quadEval Q x`. -/
theorem trace_mul_vecMulVec_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (Q * vecMulVec x.ofLp x.ofLp).trace = quadEval Q x := by
  rw [quadEval_eq_dotProduct_mulVec]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  calc ∑ i : Fin n, ∑ j : Fin n, Q i j * (x.ofLp j * x.ofLp i)
    _ = ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * (Q i j * x.ofLp j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin n, x.ofLp i * ∑ j : Fin n, Q i j * x.ofLp j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- For every `n × n` real matrix `Q`, `x ↦ quadEval Q x` is continuous. -/
@[fun_prop]
theorem continuous_quadEval {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadEval Q) :=
  Continuous.inner (Q.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_id)
    continuous_id

/-- Solvability of the inhomogeneous quadratic system `∀ i, quadEval (Q i) x = α i`. -/
def HasQuadSolution {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) (α : ι → ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin n), ∀ i, quadEval (Q i) x = α i

/-- Definitional formula for `HasQuadSolution`. -/
theorem hasQuadSolution_def {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) (α : ι → ℝ) :
    HasQuadSolution Q α = ∃ x : EuclideanSpace ℝ (Fin n), ∀ i, quadEval (Q i) x = α i := by rfl

/-- Unpacking equivalence for `HasQuadSolution`. -/
@[simp, grind =] theorem hasQuadSolution_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} :
    HasQuadSolution Q α ↔ ∃ x : EuclideanSpace ℝ (Fin n), ∀ i, quadEval (Q i) x = α i := by rfl

/-- Existence of a nonzero solution `x ≠ 0` to `∀ i, quadEval (Q i) x = 0`. -/
def HasNonzeroQuadSolution {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ∀ i, quadEval (Q i) x = 0

/-- Definitional formula for `HasNonzeroQuadSolution`. -/
theorem hasNonzeroQuadSolution_def {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) :
    HasNonzeroQuadSolution Q =
      ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ∀ i, quadEval (Q i) x = 0 := by rfl

/-- Unpacking equivalence for `HasNonzeroQuadSolution`. -/
@[simp, grind =] theorem hasNonzeroQuadSolution_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} : HasNonzeroQuadSolution Q ↔
      ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ∀ i, quadEval (Q i) x = 0 := by rfl

/-- Feasibility of the positive semidefinite relaxation `X.PosSemidef ∧ ∀ i, (Q i * X).trace = α i`.
-/
def HasPSDRelaxation {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) (α : ι → ℝ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ ∀ i, (Q i * X).trace = α i

/-- Definitional formula for `HasPSDRelaxation`. -/
theorem hasPSDRelaxation_def {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) (α : ι → ℝ) :
    HasPSDRelaxation Q α =
      ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ ∀ i, (Q i * X).trace = α i := by rfl

/-- Unpacking equivalence for `HasPSDRelaxation`. -/
@[simp, grind =] theorem hasPSDRelaxation_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} : HasPSDRelaxation Q α ↔
      ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ ∀ i, (Q i * X).trace = α i := by rfl

/-- Existence of a nonzero PSD matrix `X ≠ 0` satisfying `∀ i, (Q i * X).trace = 0`. -/
def HasNontrivialPSDRelaxation {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ X ≠ 0 ∧ ∀ i, (Q i * X).trace = 0

/-- Definitional formula for `HasNontrivialPSDRelaxation`. -/
theorem hasNontrivialPSDRelaxation_def {ι : Type*} {n : ℕ} (Q : ι → Matrix (Fin n) (Fin n) ℝ) :
    HasNontrivialPSDRelaxation Q =
      ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ X ≠ 0 ∧ ∀ i, (Q i * X).trace = 0 := by rfl

/-- Unpacking equivalence for `HasNontrivialPSDRelaxation`. -/
@[simp, grind =] theorem hasNontrivialPSDRelaxation_iff {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} : HasNontrivialPSDRelaxation Q ↔
      ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ X ≠ 0 ∧ ∀ i, (Q i * X).trace = 0 := by rfl

/-- Every solution of `HasQuadSolution Q α` induces the rank-at-most-one PSD relaxation solution
`X = x xᵀ`. -/
theorem HasQuadSolution.hasPSDRelaxation {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {α : ι → ℝ} (h : HasQuadSolution Q α) :
    HasPSDRelaxation Q α := by
  rcases hasQuadSolution_iff.mp h with ⟨x, hx⟩
  exact hasPSDRelaxation_iff.mpr ⟨(SymmFrobenius.outerSelf x).toMatrix,
    SymmFrobenius.posSemidef_toMatrix_outerSelf x,
    fun i ↦ (trace_mul_vecMulVec_self (Q i) x).trans (hx i)⟩

/-- Every nonzero solution of `HasNonzeroQuadSolution Q` induces a nontrivial rank-one PSD
relaxation solution `X = x xᵀ ≠ 0`. -/
theorem HasNonzeroQuadSolution.hasNontrivialPSDRelaxation {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} (h : HasNonzeroQuadSolution Q) :
    HasNontrivialPSDRelaxation Q := by
  rcases hasNonzeroQuadSolution_iff.mp h with ⟨x, hx0, hx⟩
  refine hasNontrivialPSDRelaxation_iff.mpr ⟨(SymmFrobenius.outerSelf x).toMatrix,
    SymmFrobenius.posSemidef_toMatrix_outerSelf x, ?_,
    fun i ↦ (trace_mul_vecMulVec_self (Q i) x).trans (hx i)⟩
  rwa [Ne, SymmFrobenius.toMatrix_eq_zero_iff, SymmFrobenius.outerSelf_eq_zero_iff]

/-- Every nontrivial homogeneous PSD relaxation solution satisfies `HasPSDRelaxation Q 0`. -/
theorem HasNontrivialPSDRelaxation.hasPSDRelaxation {ι : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} (h : HasNontrivialPSDRelaxation Q) :
    HasPSDRelaxation Q 0 := by
  rcases hasNontrivialPSDRelaxation_iff.mp h with ⟨X, hpsd, _, htr⟩
  exact hasPSDRelaxation_iff.mpr ⟨X, hpsd, htr⟩

private lemma quadEval_eq_trace_of_mem_span {ι : Type*} {n : ℕ}
    {P : ι → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, quadEval (P i) x = (P i).trace) {M : Matrix (Fin n) (Fin n) ℝ}
    (hmem : M ∈ Submodule.span ℝ (Set.range P)) : quadEval M x = M.trace := by
  induction hmem using Submodule.span_induction with
  | mem _ hM => rcases hM with ⟨i, rfl⟩; exact hx i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [quadEval_add_left, trace_add, h₁, h₂]
  | smul _ _ _ h₁ => rw [quadEval_smul_left, trace_smul, smul_eq_mul, h₁]

/-- Solvability of the trace-matched quadratic system `∀ i, quadEval (Q i) x = (Q i).trace` depends
only on `Submodule.span ℝ (Set.range Q)`. -/
theorem hasQuadSolution_trace_congr_span {ι κ : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {A : κ → Matrix (Fin n) (Fin n) ℝ}
    (hspan : Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range A)) :
    HasQuadSolution Q (fun i ↦ (Q i).trace) ↔ HasQuadSolution A (fun j ↦ (A j).trace) := by
  rw [hasQuadSolution_iff, hasQuadSolution_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun j ↦ quadEval_eq_trace_of_mem_span hx
      (hspan.symm ▸ Submodule.subset_span (Set.mem_range_self j))⟩,
   fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ quadEval_eq_trace_of_mem_span hx
      (hspan ▸ Submodule.subset_span (Set.mem_range_self i))⟩⟩

private lemma quadEval_eq_zero_of_mem_span {ι : Type*} {n : ℕ}
    {P : ι → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i, quadEval (P i) x = 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hmem : M ∈ Submodule.span ℝ (Set.range P)) : quadEval M x = 0 := by
  induction hmem using Submodule.span_induction with
  | mem _ hM => rcases hM with ⟨i, rfl⟩; exact hx i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [quadEval_add_left, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => rw [quadEval_smul_left, h₁, mul_zero]

/-- Existence of a nonzero solution to `∀ i, quadEval (Q i) x = 0` depends only on
`Submodule.span ℝ (Set.range Q)`. -/
theorem hasNonzeroQuadSolution_congr_span {ι κ : Type*} {n : ℕ}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {A : κ → Matrix (Fin n) (Fin n) ℝ}
    (hspan : Submodule.span ℝ (Set.range Q) = Submodule.span ℝ (Set.range A)) :
    HasNonzeroQuadSolution Q ↔ HasNonzeroQuadSolution A := by
  rw [hasNonzeroQuadSolution_iff, hasNonzeroQuadSolution_iff]
  exact ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨x, hx0, fun j ↦ quadEval_eq_zero_of_mem_span hx
      (hspan.symm ▸ Submodule.subset_span (Set.mem_range_self j))⟩,
   fun ⟨x, hx0, hx⟩ ↦ ⟨x, hx0, fun i ↦ quadEval_eq_zero_of_mem_span hx
      (hspan ▸ Submodule.subset_span (Set.mem_range_self i))⟩⟩

end QuadEval

/-! ### 2. Euclidean matrix combinations and Frobenius orthonormality -/

section MatrixCombo

/-- Linear combination `∑ i : Fin m, t i • A i` weighted by `t : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def matrixCombo {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin m, t i • A i

/-- Definitional formula `matrixCombo A t = ∑ i : Fin m, t i • A i`. -/
theorem matrixCombo_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : matrixCombo A t = ∑ i : Fin m, t i • A i := by rfl

/-- Evaluating `matrixCombo` at `0` yields `0`. -/
@[simp, grind =] theorem matrixCombo_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    matrixCombo A 0 = 0 := by simp [matrixCombo]

/-- `matrixCombo` is additive in the Euclidean coefficient vector. -/
theorem matrixCombo_add {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t₁ t₂ : EuclideanSpace ℝ (Fin m)) :
    matrixCombo A (t₁ + t₂) = matrixCombo A t₁ + matrixCombo A t₂ := by
  simp only [matrixCombo, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

/-- `matrixCombo` commutes with negation of the coefficient vector. -/
@[simp, grind =] theorem matrixCombo_neg {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : matrixCombo A (-t) = -matrixCombo A t := by simp [matrixCombo]

/-- `matrixCombo` preserves subtraction of coefficient vectors. -/
theorem matrixCombo_sub {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t₁ t₂ : EuclideanSpace ℝ (Fin m)) :
    matrixCombo A (t₁ - t₂) = matrixCombo A t₁ - matrixCombo A t₂ := by
  rw [sub_eq_add_neg, matrixCombo_add, matrixCombo_neg, sub_eq_add_neg]

/-- `matrixCombo` is `ℝ`-homogeneous in the Euclidean coefficient vector. -/
theorem matrixCombo_smul {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : matrixCombo A (r • t) = r • matrixCombo A t := by
  simp only [matrixCombo, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Every `matrixCombo A t` lies in `Submodule.span ℝ (Set.range A)`. -/
theorem matrixCombo_mem_span {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : matrixCombo A t ∈ Submodule.span ℝ (Set.range A) := by
  rw [matrixCombo_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (t i) (Submodule.subset_span ⟨i, rfl⟩)

/-- A linear combination of symmetric matrices is symmetric. -/
theorem isSymm_matrixCombo {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (t : EuclideanSpace ℝ (Fin m)) : (matrixCombo A t).IsSymm := by
  rw [IsSymm, matrixCombo_def, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]

/-- A linear combination of symmetric real matrices is Hermitian. -/
theorem isHermitian_matrixCombo {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (t : EuclideanSpace ℝ (Fin m)) : (matrixCombo A t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_matrixCombo hA t)

/-- Trace of `matrixCombo A t` equals `∑ i, t i * (A i).trace`. -/
theorem trace_matrixCombo {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : (matrixCombo A t).trace = ∑ i : Fin m, t i * (A i).trace := by
  simp [matrixCombo, trace_sum]

/-- Quadratic form of `matrixCombo A t` at `x` equals `∑ i, t i * quadEval (A i) x`. -/
theorem quadEval_matrixCombo {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    quadEval (matrixCombo A t) x = ∑ i : Fin m, t i * quadEval (A i) x := by
  rw [matrixCombo_def, quadEval_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ quadEval_smul_left (t i) (A i) x

/-- `t ↦ matrixCombo A t` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_matrixCombo {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matrixCombo A) := by unfold matrixCombo; fun_prop

/-- Frobenius orthonormality: every `A i` is symmetric and `(A i * A j).trace = δ_{i,j}`. -/
def IsFrobeniusOrthonormal {ι : Type*} {n : ℕ} (A : ι → Matrix (Fin n) (Fin n) ℝ) : Prop := by
  classical
  exact (∀ i, (A i).IsSymm) ∧ ∀ i j, (A i * A j).trace = if i = j then 1 else 0

/-- Kronecker-delta characterization of `IsFrobeniusOrthonormal` when `[DecidableEq ι]`. -/
@[simp, grind =] theorem isFrobeniusOrthonormal_iff {ι : Type*} [DecidableEq ι] {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} : IsFrobeniusOrthonormal A ↔
      (∀ i, (A i).IsSymm) ∧ ∀ i j, (A i * A j).trace = if i = j then 1 else 0 := by
  unfold IsFrobeniusOrthonormal
  refine and_congr_right' <| forall₂_congr fun i j ↦ ?_
  rw [Subsingleton.elim (Classical.propDecidable (i = j)) (‹DecidableEq ι› i j)]

/-- DecidableEq-free characterization of `IsFrobeniusOrthonormal`. -/
theorem isFrobeniusOrthonormal_iff_pairwise {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} : IsFrobeniusOrthonormal A ↔
      (∀ i, (A i).IsSymm) ∧ (∀ i, (A i * A i).trace = 1) ∧
        Pairwise fun i j ↦ (A i * A j).trace = 0 := by
  classical
  rw [isFrobeniusOrthonormal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ by simpa using h i i,
    fun i j hij ↦ by simpa [hij] using h i j⟩, fun ⟨hdiag, hoff⟩ i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp [hij, hoff hij]

/-- Every matrix in a Frobenius-orthonormal family is symmetric. -/
theorem IsFrobeniusOrthonormal.isSymm {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) (i : ι) : (A i).IsSymm :=
  (isFrobeniusOrthonormal_iff_pairwise.mp hA).1 i

/-- Every matrix in a Frobenius-orthonormal family is Hermitian. -/
theorem IsFrobeniusOrthonormal.isHermitian {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) (i : ι) :
    (A i).IsHermitian := isHermitian_iff_isSymm.mpr (hA.isSymm i)

/-- Every matrix in a Frobenius-orthonormal family satisfies `(A i * A i).trace = 1`. -/
theorem IsFrobeniusOrthonormal.trace_mul_self {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) (i : ι) :
    (A i * A i).trace = 1 := (isFrobeniusOrthonormal_iff_pairwise.mp hA).2.1 i

/-- Distinct matrices in a Frobenius-orthonormal family are trace-orthogonal. -/
theorem IsFrobeniusOrthonormal.trace_mul_of_ne {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) {i j : ι} (hij : i ≠ j) :
    (A i * A j).trace = 0 := (isFrobeniusOrthonormal_iff_pairwise.mp hA).2.2 hij

/-- Kronecker-delta trace formula for a Frobenius-orthonormal family under `[DecidableEq ι]`. -/
theorem IsFrobeniusOrthonormal.trace_mul {ι : Type*} [DecidableEq ι] {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) (i j : ι) :
    (A i * A j).trace = if i = j then 1 else 0 := (isFrobeniusOrthonormal_iff.mp hA).2 i j

/-- Bridge between `IsFrobeniusOrthonormal` and `Orthonormal ℝ` in `Matrix.SymmFrobenius`. -/
theorem isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} : IsFrobeniusOrthonormal A ↔
      ∃ hA : ∀ i, (A i).IsSymm,
        Orthonormal ℝ (fun i ↦ SymmFrobenius.ofIsSymm (A i) (hA i)) := by
  classical
  rw [isFrobeniusOrthonormal_iff]
  refine ⟨fun ⟨hA, htr⟩ ↦ ⟨hA, orthonormal_iff_ite.mpr fun i j ↦ ?_⟩,
    fun ⟨hA, horth⟩ ↦ ⟨hA, fun i j ↦ ?_⟩⟩
  · rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      SymmFrobenius.toMatrix_ofIsSymm, htr i j]
  · have hij := orthonormal_iff_ite.mp horth i j
    rwa [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      SymmFrobenius.toMatrix_ofIsSymm] at hij

/-- Every Frobenius-orthonormal family of matrices is `ℝ`-linearly independent. -/
theorem IsFrobeniusOrthonormal.linearIndependent {ι : Type*} {n : ℕ}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A) :
    LinearIndependent ℝ A := by
  rcases isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius.mp hA with ⟨_, horth⟩
  exact horth.linearIndependent.map' SymmFrobenius.toMatrix
    (LinearMap.ker_eq_bot.mpr SymmFrobenius.toMatrix_injective)

/-- Parseval identity `(matrixCombo A w * matrixCombo A w).trace = ‖w‖ ^ 2`. -/
theorem trace_sq_matrixCombo_of_isFrobeniusOrthonormal {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (w : EuclideanSpace ℝ (Fin m)) : (matrixCombo A w * matrixCombo A w).trace = ‖w‖ ^ 2 := by
  have hmul : matrixCombo A w * matrixCombo A w =
      ∑ i : Fin m, ∑ j : Fin m, (w i * w j) • (A i * A j) := by
    rw [matrixCombo_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hmul, trace_sum]
  calc ∑ i : Fin m, (∑ j : Fin m, (w i * w j) • (A i * A j)).trace
    _ = ∑ i : Fin m, ∑ j : Fin m, (w i * w j) * (if i = j then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [trace_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [trace_smul, smul_eq_mul, hA.trace_mul i j]
    _ = ∑ i : Fin m, w i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    _ = ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]

/-- For `w ∈ Metric.sphere 0 1` and Frobenius-orthonormal `A`,
`(matrixCombo A w * matrixCombo A w).trace = 1`. -/
theorem trace_sq_matrixCombo_eq_one_of_mem_sphere {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (matrixCombo A w * matrixCombo A w).trace = 1 := by
  rw [trace_sq_matrixCombo_of_isFrobeniusOrthonormal hA, mem_sphere_zero_iff_norm.mp hw, one_pow]

/-- `A` is a Frobenius-orthonormal basis for `Submodule.span ℝ (Set.range Q)`. -/
def IsFrobeniusOrthonormalBasis {m n : ℕ} (Q A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFrobeniusOrthonormal A ∧ Submodule.span ℝ (Set.range A) = Submodule.span ℝ (Set.range Q)

/-- Definitional formula for `IsFrobeniusOrthonormalBasis`. -/
theorem isFrobeniusOrthonormalBasis_def {m n : ℕ} (Q A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsFrobeniusOrthonormalBasis Q A =
      (IsFrobeniusOrthonormal A ∧
        Submodule.span ℝ (Set.range A) = Submodule.span ℝ (Set.range Q)) := by rfl

/-- Unpacking equivalence for `IsFrobeniusOrthonormalBasis`. -/
@[simp, grind =] theorem isFrobeniusOrthonormalBasis_iff {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} : IsFrobeniusOrthonormalBasis Q A ↔
      IsFrobeniusOrthonormal A ∧
        Submodule.span ℝ (Set.range A) = Submodule.span ℝ (Set.range Q) := by rfl

/-- Extracts `IsFrobeniusOrthonormal A` from `IsFrobeniusOrthonormalBasis Q A`. -/
theorem IsFrobeniusOrthonormalBasis.isFrobeniusOrthonormal {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : IsFrobeniusOrthonormalBasis Q A) :
    IsFrobeniusOrthonormal A := (isFrobeniusOrthonormalBasis_iff.mp h).1

/-- Extracts the span equality from `IsFrobeniusOrthonormalBasis Q A`. -/
theorem IsFrobeniusOrthonormalBasis.span_eq {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : IsFrobeniusOrthonormalBasis Q A) :
    Submodule.span ℝ (Set.range A) = Submodule.span ℝ (Set.range Q) :=
  (isFrobeniusOrthonormalBasis_iff.mp h).2

/-- Trace-matched solvability transfers between `Q` and any Frobenius-orthonormal basis `A` of its
span. -/
theorem IsFrobeniusOrthonormalBasis.hasQuadSolution_trace_iff {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : IsFrobeniusOrthonormalBasis Q A) :
    HasQuadSolution Q (fun i ↦ (Q i).trace) ↔ HasQuadSolution A (fun i ↦ (A i).trace) :=
  hasQuadSolution_trace_congr_span h.span_eq.symm

/-- Homogeneous nonzero solvability transfers between `Q` and any Frobenius-orthonormal basis `A`
of its span. -/
theorem IsFrobeniusOrthonormalBasis.hasNonzeroQuadSolution_iff {m n : ℕ}
    {Q A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : IsFrobeniusOrthonormalBasis Q A) :
    HasNonzeroQuadSolution Q ↔ HasNonzeroQuadSolution A :=
  hasNonzeroQuadSolution_congr_span h.span_eq.symm

/-- Every `ℝ`-linearly independent `m`-tuple `Q` of symmetric `n × n` real matrices admits a
Frobenius-orthonormal basis `A : Fin m → Matrix (Fin n) (Fin n) ℝ` spanning the same subspace. -/
theorem exists_isFrobeniusOrthonormalBasis {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hli : LinearIndependent ℝ Q) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) ℝ, IsFrobeniusOrthonormalBasis Q A := by
  let q : Fin m → SymmFrobenius (Fin n) := fun i ↦ SymmFrobenius.ofIsSymm (Q i) (hQ i)
  have hqli : LinearIndependent ℝ q :=
    LinearIndependent.of_comp SymmFrobenius.toMatrix (by change LinearIndependent ℝ Q; exact hli)
  let L : Submodule ℝ (SymmFrobenius (Fin n)) := Submodule.span ℝ (Set.range q)
  have hdim : Module.finrank ℝ L = m := by rw [finrank_span_eq_card hqli, Fintype.card_fin]
  let b : OrthonormalBasis (Fin m) ℝ L :=
    (stdOrthonormalBasis ℝ L).reindex (Fintype.equivOfCardEq (by simp [hdim]))
  refine ⟨fun i ↦ (b i : SymmFrobenius (Fin n)).toMatrix, isFrobeniusOrthonormalBasis_iff.mpr
    ⟨?_, ?_⟩⟩
  · rw [isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius]
    refine ⟨fun i ↦ (b i : SymmFrobenius (Fin n)).isSymm_toMatrix, ?_⟩
    have heq : (fun i ↦ SymmFrobenius.ofIsSymm ((b i : SymmFrobenius (Fin n)).toMatrix)
        ((b i : SymmFrobenius (Fin n)).isSymm_toMatrix)) = fun i ↦ (b i : SymmFrobenius (Fin n)) :=
      funext fun i ↦ SymmFrobenius.ofIsSymm_toMatrix (b i : SymmFrobenius (Fin n))
    rw [heq]
    exact L.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  · have hspanL : Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n))) = L := by
      calc Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)))
        _ = Submodule.map L.subtype (Submodule.span ℝ (Set.range b)) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
        _ = Submodule.map L.subtype ⊤ := by rw [← b.coe_toBasis, b.toBasis.span_eq]
        _ = L := Submodule.map_subtype_top L
    calc Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)).toMatrix)
      _ = Submodule.map SymmFrobenius.toMatrix
            (Submodule.span ℝ (Set.range fun i ↦ (b i : SymmFrobenius (Fin n)))) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map SymmFrobenius.toMatrix L := by rw [hspanL]
      _ = Submodule.span ℝ (Set.range Q) := by rw [Submodule.map_span, ← Set.range_comp]; rfl

private lemma orthonormal_expand_of_mem_span {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : Fin m → E} (ha : Orthonormal ℝ a) {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range a)) :
    v = ∑ j : Fin m, ⟪a j, v⟫_ℝ • a j := by
  rcases Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hv with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [inner_sum]
  calc c j = ∑ k : Fin m, c k * (if j = k then (1 : ℝ) else 0) := by simp
    _ = ∑ k : Fin m, ⟪a j, c k • a k⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_smul_right, orthonormal_iff_ite.mp ha j k]

/-- Subspace invariance of the sum of squares `∑ i, A i ^ 2`: any two Frobenius-orthonormal
`m`-tuples spanning the same subspace satisfy `∑ i, A i ^ 2 = ∑ i, B i ^ 2`. -/
theorem sum_sq_eq_of_isFrobeniusOrthonormal_span_eq {m n : ℕ}
    {A B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) (hB : IsFrobeniusOrthonormal B)
    (hspan : Submodule.span ℝ (Set.range A) = Submodule.span ℝ (Set.range B)) :
    ∑ i : Fin m, A i ^ 2 = ∑ i : Fin m, B i ^ 2 := by
  let a : Fin m → SymmFrobenius (Fin n) := fun i ↦ SymmFrobenius.ofIsSymm (A i) (hA.isSymm i)
  let b : Fin m → SymmFrobenius (Fin n) := fun i ↦ SymmFrobenius.ofIsSymm (B i) (hB.isSymm i)
  have ha : Orthonormal ℝ a := by
    rcases isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius.mp hA with ⟨_, ho⟩; exact ho
  have hb : Orthonormal ℝ b := by
    rcases isFrobeniusOrthonormal_iff_orthonormal_symmFrobenius.mp hB with ⟨_, ho⟩; exact ho
  have hspan_ab : Submodule.span ℝ (Set.range a) = Submodule.span ℝ (Set.range b) := by
    apply Submodule.map_injective_of_injective SymmFrobenius.toMatrix_injective
    have hmapA : Submodule.map SymmFrobenius.toMatrix (Submodule.span ℝ (Set.range a)) =
        Submodule.span ℝ (Set.range A) := by rw [Submodule.map_span, ← Set.range_comp]; rfl
    have hmapB : Submodule.map SymmFrobenius.toMatrix (Submodule.span ℝ (Set.range b)) =
        Submodule.span ℝ (Set.range B) := by rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmapA, hmapB, hspan]
  have hB_exp : ∀ i : Fin m, B i = ∑ j : Fin m, ⟪a j, b i⟫_ℝ • A j := by
    intro i
    have hbi : b i ∈ Submodule.span ℝ (Set.range a) := hspan_ab ▸ Submodule.subset_span ⟨i, rfl⟩
    have hmat := congrArg SymmFrobenius.toMatrix (orthonormal_expand_of_mem_span ha hbi)
    simpa only [map_sum, map_smul, a, b, SymmFrobenius.toMatrix_ofIsSymm] using hmat
  have horth_c : ∀ j₁ j₂ : Fin m,
      ∑ i : Fin m, ⟪a j₁, b i⟫_ℝ * ⟪a j₂, b i⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have haj₁ : a j₁ ∈ Submodule.span ℝ (Set.range b) :=
      hspan_ab.symm ▸ Submodule.subset_span ⟨j₁, rfl⟩
    calc ∑ i : Fin m, ⟪a j₁, b i⟫_ℝ * ⟪a j₂, b i⟫_ℝ
      _ = ∑ i : Fin m, ⟪b i, a j₁⟫_ℝ * ⟪b i, a j₂⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_comm (a j₁) (b i), real_inner_comm (a j₂) (b i)]
      _ = ⟪∑ i : Fin m, ⟪b i, a j₁⟫_ℝ • b i, a j₂⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪a j₁, a j₂⟫_ℝ := by rw [← orthonormal_expand_of_mem_span hb haj₁]
      _ = if j₁ = j₂ then 1 else 0 := orthonormal_iff_ite.mp ha j₁ j₂
  symm
  calc ∑ i : Fin m, B i ^ 2
    _ = ∑ i : Fin m, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          (⟪a j₁, b i⟫_ℝ * ⟪a j₂, b i⟫_ℝ) • (A j₁ * A j₂) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, hB_exp i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = ∑ j₁ : Fin m, ∑ i : Fin m, ∑ j₂ : Fin m,
          (⟪a j₁, b i⟫_ℝ * ⟪a j₂, b i⟫_ℝ) • (A j₁ * A j₂) := Finset.sum_comm
    _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i : Fin m,
          (⟪a j₁, b i⟫_ℝ * ⟪a j₂, b i⟫_ℝ) • (A j₁ * A j₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, (if j₁ = j₂ then (1 : ℝ) else 0) • (A j₁ * A j₂) := by
        simp_rw [← Finset.sum_smul]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by rw [horth_c j₁ j₂]
    _ = ∑ i : Fin m, A i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [sq]

end MatrixCombo

/-! ### 3. Domain-authentic `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

/-- Positive solvability witness on `EuclideanSpace ℝ (Fin 2)` satisfying `HasQuadSolution`. -/
theorem exists_hasQuadSolution_fin_two :
    ∃ (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → ℝ),
      (∀ i, (Q i).IsSymm) ∧ HasQuadSolution Q α := by
  refine ⟨fun i ↦ (SymmFrobenius.symmSingle i i).toMatrix, fun _ ↦ 1,
    fun i ↦ (SymmFrobenius.symmSingle i i).isSymm_toMatrix,
    hasQuadSolution_iff.mpr ⟨WithLp.toLp 2 ![1, 1], fun i ↦ ?_⟩⟩
  rw [quadEval_eq_dotProduct_mulVec]
  fin_cases i <;>
    simp [SymmFrobenius.toMatrix_symmSingle_self, dotProduct, mulVec, Fin.sum_univ_two]

/-- Strict separation witness on `EuclideanSpace ℝ (Fin 2)` (`m = 3`): the symmetric quadratic
system `x₀ ^ 2 = 1`, `x₁ ^ 2 = 1`, `2 * x₀ * x₁ = 0` admits the positive semidefinite relaxation
solution `X = 1`, yet has no vector solution (`¬ HasQuadSolution Q α`). -/
theorem exists_hasPSDRelaxation_and_not_hasQuadSolution_fin_two :
    ∃ (Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 3 → ℝ),
      (∀ i, (Q i).IsSymm) ∧ HasPSDRelaxation Q α ∧ ¬ HasQuadSolution Q α := by
  let Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    match k with
    | 0 => (SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix
    | 1 => (SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix
    | 2 => (SymmFrobenius.symmSingle (0 : Fin 2) 1).toMatrix
  let α : Fin 3 → ℝ := ![1, 1, 0]
  refine ⟨Q, α, fun k ↦ by fin_cases k <;> exact (SymmFrobenius.symmSingle _ _).isSymm_toMatrix,
    hasPSDRelaxation_iff.mpr ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), PosSemidef.one, fun k ↦ ?_⟩, ?_⟩
  · fin_cases k
    · simp [Q, α, SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace]
    · simp [Q, α, SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace]
    · rw [mul_one]
      simp [Q, α, Matrix.trace, Fin.sum_univ_two,
        SymmFrobenius.toMatrix_symmSingle_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · intro hsol
    rcases hasQuadSolution_iff.mp hsol with ⟨x, hx⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    rw [quadEval_eq_dotProduct_mulVec] at hx0 hx1 hx2
    simp only [Q, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, SymmFrobenius.toMatrix_symmSingle_self,
      SymmFrobenius.toMatrix_symmSingle_of_ne (by decide : (0 : Fin 2) ≠ 1),
      dotProduct, mulVec, Fin.sum_univ_two, single_apply] at hx0 hx1 hx2
    norm_num at hx0 hx1 hx2
    have hmul : (x.ofLp 0 * x.ofLp 1) ^ 2 = 1 := by nlinarith
    nlinarith

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `HasNonzeroQuadSolution`. -/
theorem exists_hasNonzeroQuadSolution_fin_two :
    ∃ Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (Q i).IsSymm) ∧ HasNonzeroQuadSolution Q := by
  refine ⟨fun _ ↦ diagonal ![1, -1], fun _ ↦ isSymm_diagonal _,
    hasNonzeroQuadSolution_iff.mpr ⟨WithLp.toLp 2 ![1, 1], ?_, fun _ ↦ ?_⟩⟩
  · intro h0
    have h1 : (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := by rw [h0]; rfl
    norm_num at h1
  · rw [quadEval_eq_dotProduct_mulVec]; simp [Fin.sum_univ_two, dotProduct, mulVec]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` refuting `HasNonzeroQuadSolution` for `Q 0 = 1`.
-/
theorem exists_not_hasNonzeroQuadSolution_fin_two :
    ∃ Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (Q i).IsSymm) ∧ ¬ HasNonzeroQuadSolution Q := by
  refine ⟨fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ isSymm_one, fun hsol ↦ ?_⟩
  rcases hasNonzeroQuadSolution_iff.mp hsol with ⟨x, hx0, hx⟩
  have h1 := hx 0
  rw [quadEval_one, sq_eq_zero_iff, norm_eq_zero] at h1
  exact hx0 h1

/-- Positive witness on `Matrix (Fin 2) (Fin 2) ℝ` exhibiting a Frobenius-orthonormal pair. -/
theorem exists_isFrobeniusOrthonormal_fin_two :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, IsFrobeniusOrthonormal A := by
  refine ⟨fun i ↦ (SymmFrobenius.symmSingle i i).toMatrix, ?_⟩
  rw [isFrobeniusOrthonormal_iff]
  refine ⟨fun i ↦ (SymmFrobenius.symmSingle i i).isSymm_toMatrix, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace]

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℝ` refuting `IsFrobeniusOrthonormal`. -/
theorem exists_not_isFrobeniusOrthonormal_fin_two :
    ∃ A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (A i).IsSymm) ∧ ¬ IsFrobeniusOrthonormal A := by
  refine ⟨fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ isSymm_one, ?_⟩
  rw [isFrobeniusOrthonormal_iff]
  rintro ⟨_, htr⟩
  have h00 := htr 0 0
  simp [Matrix.trace] at h00

end Witnesses

end Papers.arxiv_2106_08119
