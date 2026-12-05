module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingna Li, Zhen Li, Alain Zemkoho, "Bilevel
   hyperparameter optimization for support vector classification: theoretical analysis and a
   solution method", arXiv:2110.01697 (v1), https://arxiv.org/abs/2110.01697. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bilevel Support Vector Classification Model and Lower-Level KKT Analysis

Formalizes the $T$-fold cross-validation setup, geometric classification dichotomies, lower-level
$l_1$-loss SVC primal/QP/KKT reformulations, and upper-level bilevel model from `arXiv:2110.01697v1`
under standard Lean axioms:

1. **Cross-validation folds & block-diagonal matrices**: `IsBinaryLabel`, `blockDiagMat`,
   `labeledDesignMatrix`, `otherFoldEquiv`, `trainIndexEquiv`, `CrossValidationFolds`,
   `CrossValidationFolds.ofEqualPartition`, `foldValMatrix`, `foldTrainMatrix`, `valMatrix`,
   `trainMatrix`.
2. **Geometric classification**: separating hyperplane and margin predicates,
   `training_point_{pos,neg,signed}_classification`, and
   `validation_point_{pos,neg,signed}_classification`.
3. **Lower-level $l_1$-loss SVC, slack QP & KKT**: `posPart`, `l0Norm`, `svcPrimalObj`,
   `IsSVCPrimalOpt`, `svcSlackObj`, `IsSVCSlackFeasible`, `IsSVCSlackOpt`, QP bridge to
   `Optimization.QuadraticProgram`, primal–slack equivalence, `eq_of_isSVCPrimalOpt`, `IsLowerKKT`,
   `IsReducedLowerKKT`, and exact KKT / reduced-KKT characterizations.
4. **Upper-level bilevel model**: `stackWeights`, `cvMisclassificationCount`, `cvError`,
   `cvMisclassificationCount_eq_card_misclassified`, `IsBilevelFeasible`, `IsBilevelOpt`, and
   `isBilevelFeasible_iff_exists_reducedLowerKKT`.

## Source correspondence

Anchored to `Paper03October2021.tex` (`arXiv:2110.01697v1`, Sections 2.1, 2.2.1, 2.3):
``, ``, ``, Propositions 1–2 (``,
``), ``, ``, ``, ``,
``.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2110_01697

/-! ### 1. $T$-Fold Cross-Validation Setup and Block-Diagonal Matrices -/

section SetupAndMatrices

/-- A real label `y` is binary if `y = 1` (positive) or `y = -1` (negative). -/
def IsBinaryLabel (y : ℝ) : Prop := y = 1 ∨ y = -1
@[simp, grind =] lemma isBinaryLabel_iff {y : ℝ} : IsBinaryLabel y ↔ y = 1 ∨ y = -1 := Iff.rfl
/-- Every binary label is nonzero. -/
theorem IsBinaryLabel.ne_zero {y : ℝ} (hy : IsBinaryLabel y) : y ≠ 0 := by
  rcases hy with rfl | rfl <;> norm_num
/-- Every binary label satisfies `y ^ 2 = 1`. -/
theorem IsBinaryLabel.sq_eq_one {y : ℝ} (hy : IsBinaryLabel y) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

section BlockDiag
variable {T : ℕ} {ι κ ν : Type*}
/-- Block-diagonal assembly of `T` rectangular matrices `M t : Matrix ι κ ℝ`. -/
def blockDiagMat (M : Fin T → Matrix ι κ ℝ) : Matrix (Fin T × ι) (Fin T × κ) ℝ :=
  Matrix.of fun (t₁, i) (t₂, j) ↦ if t₁ = t₂ then M t₁ i j else 0
lemma blockDiagMat_def (M : Fin T → Matrix ι κ ℝ) :
    blockDiagMat M = Matrix.of fun (t₁, i) (t₂, j) ↦ if t₁ = t₂ then M t₁ i j else 0 := rfl
@[simp, grind =] lemma blockDiagMat_apply (M : Fin T → Matrix ι κ ℝ) (t₁ t₂ : Fin T) (i : ι)
    (j : κ) : blockDiagMat M (t₁, i) (t₂, j) = if t₁ = t₂ then M t₁ i j else 0 := rfl
/-- Transposing a block-diagonal matrix transposes each diagonal block. -/
theorem blockDiagMat_transpose (M : Fin T → Matrix ι κ ℝ) :
    (blockDiagMat M)ᵀ = blockDiagMat fun t ↦ (M t)ᵀ := by
  ext ⟨t₁, j⟩ ⟨t₂, i⟩; simp only [transpose_apply, blockDiagMat_apply]
  split_ifs with h₁ h₂ h₂
  · subst h₁; rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl
/-- Product of two compatible block-diagonal matrices is block-diagonal. -/
theorem blockDiagMat_mul [Fintype κ] (A : Fin T → Matrix ι κ ℝ) (B : Fin T → Matrix κ ν ℝ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat fun t ↦ A t * B t := by
  ext ⟨t₁, i⟩ ⟨t₂, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagMat_apply, Finset.sum_eq_single t₁]
  · split_ifs with h
    · subst h; simp [Matrix.mul_apply]
    · simp [h]
  · intro s _ hst; simp [Ne.symm hst]
  · intro h; exact absurd (Finset.mem_univ t₁) h
/-- Product of a block-diagonal matrix with the transpose of another is block-diagonal. -/
theorem blockDiagMat_mul_transpose [Fintype κ] (A : Fin T → Matrix ι κ ℝ)
    (B : Fin T → Matrix ν κ ℝ) :
    blockDiagMat A * (blockDiagMat B)ᵀ = blockDiagMat fun t ↦ A t * (B t)ᵀ := by
  rw [blockDiagMat_transpose, blockDiagMat_mul]
/-- Matrix-vector multiplication by `blockDiagMat M` acts independently on each fold block. -/
theorem blockDiagMat_mulVec [Fintype κ] (M : Fin T → Matrix ι κ ℝ) (v : Fin T × κ → ℝ)
    (t : Fin T) (i : ι) : (blockDiagMat M *ᵥ v) (t, i) = (M t *ᵥ fun j ↦ v (t, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMat_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · intro h; exact absurd (Finset.mem_univ t) h
/-- Transposed matrix-vector multiplication by `blockDiagMat M` acts independently on each fold. -/
theorem blockDiagMat_transpose_mulVec [Fintype ι] (M : Fin T → Matrix ι κ ℝ) (v : Fin T × ι → ℝ)
    (t : Fin T) (j : κ) : ((blockDiagMat M)ᵀ *ᵥ v) (t, j) = ((M t)ᵀ *ᵥ fun i ↦ v (t, i)) j := by
  rw [blockDiagMat_transpose, blockDiagMat_mulVec]
end BlockDiag

section DesignMatrix
variable {ι : Type*} {n : ℕ}
/-- Labeled design matrix whose `i`-th row is `y_i • x_iᵀ` for `(x_i, y_i) = samples i`. -/
def labeledDesignMatrix (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ) : Matrix ι (Fin n) ℝ :=
  Matrix.of fun i j ↦ (samples i).2 * (samples i).1.ofLp j
lemma labeledDesignMatrix_def (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ) :
    labeledDesignMatrix samples = Matrix.of fun i j ↦ (samples i).2 * (samples i).1.ofLp j := rfl
@[simp, grind =] lemma labeledDesignMatrix_apply (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ)
    (i : ι) (j : Fin n) : labeledDesignMatrix samples i j = (samples i).2 * (samples i).1.ofLp j :=
  rfl
/-- Applying `labeledDesignMatrix samples` to `w` computes `y_i * ⟪w, x_i⟫_ℝ`. -/
theorem labeledDesignMatrix_mulVec (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : ι) :
    (labeledDesignMatrix samples *ᵥ w.ofLp) i = (samples i).2 * ⟪w, (samples i).1⟫_ℝ := by
  simp only [mulVec, dotProduct, labeledDesignMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Applying `(labeledDesignMatrix samples)ᵀ` to `α` forms `∑ i, α i * y_i * x_i`. -/
theorem labeledDesignMatrix_transpose_mulVec [Fintype ι]
    (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ) (α : ι → ℝ) (j : Fin n) :
    ((labeledDesignMatrix samples)ᵀ *ᵥ α) j =
      ∑ i : ι, α i * (samples i).2 * (samples i).1.ofLp j := by
  simp only [mulVec, dotProduct, transpose_apply, labeledDesignMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Vector form `(labeledDesignMatrix samples)ᵀ *ᵥ α = ∑ i, (α i * y_i) • x_i`. -/
theorem toLp_labeledDesignMatrix_transpose_mulVec [Fintype ι]
    (samples : ι → EuclideanSpace ℝ (Fin n) × ℝ) (α : ι → ℝ) :
    WithLp.toLp 2 ((labeledDesignMatrix samples)ᵀ *ᵥ α) =
      ∑ i : ι, (α i * (samples i).2) • (samples i).1 := by
  ext j; change ((labeledDesignMatrix samples)ᵀ *ᵥ α) j = _
  rw [labeledDesignMatrix_transpose_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
end DesignMatrix

/-- Order-preserving bijection between `Fin (T - 1)` and the folds distinct from `t : Fin T`. -/
def otherFoldEquiv {T : ℕ} (t : Fin T) : Fin (T - 1) ≃ {s : Fin T // s ≠ t} where
  toFun k := if h : k.1 < t.1 then
      ⟨⟨k.1, Nat.lt_trans h t.2⟩, fun heq ↦ Nat.ne_of_lt h (congrArg Fin.val heq)⟩
    else ⟨⟨k.1 + 1, by omega⟩, fun heq ↦ by have : k.1 + 1 = t.1 := congrArg Fin.val heq; omega⟩
  invFun s := if h : s.1.1 < t.1 then ⟨s.1.1, by omega⟩
    else ⟨s.1.1 - 1, by have : s.1.1 ≠ t.1 := fun hv ↦ s.2 (Fin.ext hv); omega⟩
  left_inv k := by
    dsimp only; split_ifs with h₁ h₂
    · ext; rfl
    · exfalso; dsimp only at h₂; omega
    · ext; dsimp only; omega
  right_inv s := by
    dsimp only; have : s.1.1 ≠ t.1 := fun hv ↦ s.2 (Fin.ext hv)
    split_ifs with h₁ h₂
    · ext; rfl
    · exfalso; dsimp only at h₂; omega
    · ext; dsimp only; omega
/-- Bijection indexing the `(T - 1) * m₁` training samples complementary to fold `t`. -/
def trainIndexEquiv {T m₁ : ℕ} (t : Fin T) :
    Fin ((T - 1) * m₁) ≃ {s : Fin T // s ≠ t} × Fin m₁ :=
  finProdFinEquiv.symm.trans ((otherFoldEquiv t).prodCongr (Equiv.refl (Fin m₁)))

/-- A `T`-fold cross-validation dataset in `EuclideanSpace ℝ (Fin n)` with `m₁` validation
samples and `m₂` training samples per fold, carrying binary labels in `{-1, +1}`. -/
@[ext]
structure CrossValidationFolds (T m₁ m₂ n : ℕ) where
  /-- Validation samples `(x, y)` in each fold `t : Fin T` (size `m₁`). -/
  valSample : Fin T → Fin m₁ → EuclideanSpace ℝ (Fin n) × ℝ
  /-- Training samples `(x, y)` in each fold `t : Fin T` (size `m₂`). -/
  trainSample : Fin T → Fin m₂ → EuclideanSpace ℝ (Fin n) × ℝ
  /-- Binary labels `y ∈ {-1, +1}` for all validation samples. -/
  valLabel_mem : ∀ t i, (valSample t i).2 = 1 ∨ (valSample t i).2 = -1
  /-- Binary labels `y ∈ {-1, +1}` for all training samples. -/
  trainLabel_mem : ∀ t i, (trainSample t i).2 = 1 ∨ (trainSample t i).2 = -1

namespace CrossValidationFolds

/-- Construct a `T`-fold cross-validation partition from `T` equal folds `Ω` of size `m₁`:
fold `t` validates on `Ω t` and trains on the complementary `(T - 1) * m₁` samples `Ω \ Ω t`. -/
def ofEqualPartition {T m₁ n : ℕ} (Ω : Fin T → Fin m₁ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hΩ : ∀ t i, (Ω t i).2 = 1 ∨ (Ω t i).2 = -1) :
    CrossValidationFolds T m₁ ((T - 1) * m₁) n where
  valSample := Ω
  trainSample t j := let p := trainIndexEquiv t j; Ω p.1.1 p.2
  valLabel_mem := hΩ
  trainLabel_mem t j := hΩ (trainIndexEquiv t j).1.1 (trainIndexEquiv t j).2
@[simp, grind =] lemma ofEqualPartition_valSample {T m₁ n : ℕ}
    (Ω : Fin T → Fin m₁ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hΩ : ∀ t i, (Ω t i).2 = 1 ∨ (Ω t i).2 = -1) : (ofEqualPartition Ω hΩ).valSample = Ω := rfl
/-- The range of `trainSample t` for an equal partition is the union of all folds `Ω s`, `s ≠ t`. -/
theorem ofEqualPartition_trainSample_range {T m₁ n : ℕ}
    (Ω : Fin T → Fin m₁ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hΩ : ∀ t i, (Ω t i).2 = 1 ∨ (Ω t i).2 = -1) (t : Fin T) :
    Set.range ((ofEqualPartition Ω hΩ).trainSample t) =
      ⋃ (s : Fin T) (_ : s ≠ t), Set.range (Ω s) := by
  ext z; simp only [Set.mem_range, Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(trainIndexEquiv t j).1.1, (trainIndexEquiv t j).1.2,
      (trainIndexEquiv t j).2, hj⟩,
    fun ⟨s, hst, i, hi⟩ ↦ ⟨(trainIndexEquiv t).symm (⟨s, hst⟩, i), by simpa [ofEqualPartition]⟩⟩

section Matrices
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Validation label predicate projection from `CrossValidationFolds`. -/
theorem valSample_isBinaryLabel (t : Fin T) (i : Fin m₁) : IsBinaryLabel (F.valSample t i).2 :=
  F.valLabel_mem t i
/-- Training label predicate projection from `CrossValidationFolds`. -/
theorem trainSample_isBinaryLabel (t : Fin T) (i : Fin m₂) : IsBinaryLabel (F.trainSample t i).2 :=
  F.trainLabel_mem t i
/-- Validation design matrix `A^t` of size `m₁ × n` for fold `t`. -/
def foldValMatrix (t : Fin T) : Matrix (Fin m₁) (Fin n) ℝ := labeledDesignMatrix (F.valSample t)
lemma foldValMatrix_def (t : Fin T) : F.foldValMatrix t = labeledDesignMatrix (F.valSample t) := rfl
/-- Training design matrix `B^t` of size `m₂ × n` for fold `t`. -/
def foldTrainMatrix (t : Fin T) : Matrix (Fin m₂) (Fin n) ℝ := labeledDesignMatrix (F.trainSample t)
lemma foldTrainMatrix_def (t : Fin T) :
    F.foldTrainMatrix t = labeledDesignMatrix (F.trainSample t) := rfl
/-- Block-diagonal validation design matrix `A` across all `T` folds. -/
def valMatrix : Matrix (Fin T × Fin m₁) (Fin T × Fin n) ℝ := blockDiagMat F.foldValMatrix
lemma valMatrix_def : F.valMatrix = blockDiagMat F.foldValMatrix := rfl
/-- Block-diagonal training design matrix `B` across all `T` folds. -/
def trainMatrix : Matrix (Fin T × Fin m₂) (Fin T × Fin n) ℝ := blockDiagMat F.foldTrainMatrix
lemma trainMatrix_def : F.trainMatrix = blockDiagMat F.foldTrainMatrix := rfl
/-- Fold validation matrix action on a weight vector `w`. -/
theorem foldValMatrix_mulVec (t : Fin T) (w : EuclideanSpace ℝ (Fin n)) (i : Fin m₁) :
    (F.foldValMatrix t *ᵥ w.ofLp) i = (F.valSample t i).2 * ⟪w, (F.valSample t i).1⟫_ℝ :=
  labeledDesignMatrix_mulVec (F.valSample t) w i
/-- Fold training matrix action on a weight vector `w`. -/
theorem foldTrainMatrix_mulVec (t : Fin T) (w : EuclideanSpace ℝ (Fin n)) (i : Fin m₂) :
    (F.foldTrainMatrix t *ᵥ w.ofLp) i = (F.trainSample t i).2 * ⟪w, (F.trainSample t i).1⟫_ℝ :=
  labeledDesignMatrix_mulVec (F.trainSample t) w i
/-- Block-diagonal product `A * Bᵀ` decomposes fold-by-fold. -/
theorem valMatrix_mul_trainMatrix_transpose :
    F.valMatrix * F.trainMatrixᵀ =
      blockDiagMat fun t ↦ F.foldValMatrix t * (F.foldTrainMatrix t)ᵀ :=
  blockDiagMat_mul_transpose F.foldValMatrix F.foldTrainMatrix
/-- Block-diagonal Gram product `B * Bᵀ` decomposes fold-by-fold. -/
theorem trainMatrix_mul_trainMatrix_transpose :
    F.trainMatrix * F.trainMatrixᵀ =
      blockDiagMat fun t ↦ F.foldTrainMatrix t * (F.foldTrainMatrix t)ᵀ :=
  blockDiagMat_mul_transpose F.foldTrainMatrix F.foldTrainMatrix
/-- Entrywise action of `A * Bᵀ` on stacked multipliers `α`. -/
theorem valMatrix_mul_trainMatrix_transpose_mulVec (α : Fin T × Fin m₂ → ℝ) (t : Fin T)
    (i : Fin m₁) : ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) (t, i) =
      ((F.foldValMatrix t * (F.foldTrainMatrix t)ᵀ) *ᵥ fun j ↦ α (t, j)) i := by
  rw [valMatrix_mul_trainMatrix_transpose, blockDiagMat_mulVec]
/-- Entrywise action of `B * Bᵀ` on stacked multipliers `α`. -/
theorem trainMatrix_mul_trainMatrix_transpose_mulVec (α : Fin T × Fin m₂ → ℝ) (t : Fin T)
    (i : Fin m₂) : ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ α) (t, i) =
      ((F.foldTrainMatrix t * (F.foldTrainMatrix t)ᵀ) *ᵥ fun j ↦ α (t, j)) i := by
  rw [trainMatrix_mul_trainMatrix_transpose, blockDiagMat_mulVec]

end Matrices
end CrossValidationFolds
end SetupAndMatrices

/-! ### 2. Geometric Classification of Training and Validation Points -/

section GeometricClassification
variable {n : ℕ}

/-- Point `x` with label `y` lies on the misclassified side of the separating hyperplane `H`. -/
def OnMisclassifiedSide (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := y * ⟪w, x⟫_ℝ < 0
/-- Point `x` lies on the separating hyperplane `H = {x | ⟪w, x⟫_ℝ = 0}`. -/
def OnSeparatingHyperplane (w x : EuclideanSpace ℝ (Fin n)) : Prop := ⟪w, x⟫_ℝ = 0
/-- Point `x` with label `y` lies strictly on the correctly classified side of `H`. -/
def OnCorrectSide (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := 0 < y * ⟪w, x⟫_ℝ
/-- Point `x` with label `y` lies strictly between `H` and its margin boundary (`H₁` or `H₂`). -/
def BetweenHyperplaneAndMargin (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop :=
  0 < y * ⟪w, x⟫_ℝ ∧ y * ⟪w, x⟫_ℝ < 1
/-- Point `x` with label `y` lies on its margin boundary (`H₁` for `y = 1`, `H₂` for `y = -1`). -/
def OnMarginBoundary (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := y * ⟪w, x⟫_ℝ = 1
/-- Point `x` with label `y` lies strictly on the correctly classified side of its margin. -/
def OnCorrectSideOfMargin (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := 1 < y * ⟪w, x⟫_ℝ
/-- Point `(x, y)` is correctly classified by `w` (including points on `H`). -/
def IsCorrectlyClassified (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := 0 ≤ y * ⟪w, x⟫_ℝ
/-- Point `(x, y)` is misclassified by `w`. -/
def IsMisclassified (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : Prop := y * ⟪w, x⟫_ℝ < 0
/-- Decidability instance for `IsMisclassified` inherited from the linear order on `ℝ`. -/
noncomputable instance instDecidableIsMisclassified (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    Decidable (IsMisclassified w x y) := inferInstanceAs (Decidable (y * ⟪w, x⟫_ℝ < 0))

section GeometricAPI
variable {w x : EuclideanSpace ℝ (Fin n)} {y : ℝ}
@[simp, grind =] lemma onMisclassifiedSide_iff : OnMisclassifiedSide w x y ↔ y * ⟪w, x⟫_ℝ < 0 :=
  Iff.rfl
@[simp, grind =] lemma onSeparatingHyperplane_iff : OnSeparatingHyperplane w x ↔ ⟪w, x⟫_ℝ = 0 :=
  Iff.rfl
@[simp, grind =] lemma onCorrectSide_iff : OnCorrectSide w x y ↔ 0 < y * ⟪w, x⟫_ℝ := Iff.rfl
@[simp, grind =] lemma betweenHyperplaneAndMargin_iff :
    BetweenHyperplaneAndMargin w x y ↔ 0 < y * ⟪w, x⟫_ℝ ∧ y * ⟪w, x⟫_ℝ < 1 := Iff.rfl
@[simp, grind =] lemma onMarginBoundary_iff : OnMarginBoundary w x y ↔ y * ⟪w, x⟫_ℝ = 1 := Iff.rfl
@[simp, grind =] lemma onCorrectSideOfMargin_iff : OnCorrectSideOfMargin w x y ↔ 1 < y * ⟪w, x⟫_ℝ :=
  Iff.rfl
@[simp, grind =] lemma isCorrectlyClassified_iff : IsCorrectlyClassified w x y ↔ 0 ≤ y * ⟪w, x⟫_ℝ :=
  Iff.rfl
@[simp, grind =] lemma isMisclassified_iff : IsMisclassified w x y ↔ y * ⟪w, x⟫_ℝ < 0 := Iff.rfl
end GeometricAPI

/-- Misclassification is the exact negation of correct classification. -/
theorem isMisclassified_iff_not_isCorrectlyClassified (w x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    IsMisclassified w x y ↔ ¬ IsCorrectlyClassified w x y := lt_iff_not_ge
/-- Five-case geometric characterization of a training point with binary label `y ∈ {-1, +1}`. -/
theorem training_point_signed_classification (w x : EuclideanSpace ℝ (Fin n)) {y : ℝ}
    (hy : IsBinaryLabel y) :
    (y * ⟪w, x⟫_ℝ < 0 ↔ OnMisclassifiedSide w x y ∧ IsMisclassified w x y) ∧
    (y * ⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x y) ∧
    (0 < y * ⟪w, x⟫_ℝ ∧ y * ⟪w, x⟫_ℝ < 1 ↔
      BetweenHyperplaneAndMargin w x y ∧ IsCorrectlyClassified w x y) ∧
    (y * ⟪w, x⟫_ℝ = 1 ↔ OnMarginBoundary w x y ∧ IsCorrectlyClassified w x y) ∧
    (1 < y * ⟪w, x⟫_ℝ ↔ OnCorrectSideOfMargin w x y ∧ IsCorrectlyClassified w x y) := by
  refine ⟨⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩, ?_, ⟨fun h ↦ ⟨h, le_of_lt h.1⟩, fun h ↦ h.1⟩,
    ⟨fun h ↦ ⟨h, by rw [isCorrectlyClassified_iff, h]; exact zero_le_one⟩, fun h ↦ h.1⟩,
    ⟨fun h ↦ ⟨h, by rw [isCorrectlyClassified_iff]; linarith⟩, fun h ↦ h.1⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [onSeparatingHyperplane_iff] at h; rw [h.1, mul_zero]⟩
  have hx : ⟪w, x⟫_ℝ = 0 := (mul_eq_zero.mp h).resolve_left hy.ne_zero
  exact ⟨hx, by rw [isCorrectlyClassified_iff, hx, mul_zero]⟩
/-- Five-case geometric characterization of a positive training point (`y = 1`). -/
theorem training_point_pos_classification (w x : EuclideanSpace ℝ (Fin n)) :
    (⟪w, x⟫_ℝ < 0 ↔ OnMisclassifiedSide w x 1 ∧ IsMisclassified w x 1) ∧
    (⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x 1) ∧
    (0 < ⟪w, x⟫_ℝ ∧ ⟪w, x⟫_ℝ < 1 ↔
      BetweenHyperplaneAndMargin w x 1 ∧ IsCorrectlyClassified w x 1) ∧
    (⟪w, x⟫_ℝ = 1 ↔ OnMarginBoundary w x 1 ∧ IsCorrectlyClassified w x 1) ∧
    (1 < ⟪w, x⟫_ℝ ↔ OnCorrectSideOfMargin w x 1 ∧ IsCorrectlyClassified w x 1) := by
  simpa only [one_mul] using training_point_signed_classification w x (Or.inl rfl)
/-- Five-case geometric characterization of a negative training point (`y = -1`). -/
theorem training_point_neg_classification (w x : EuclideanSpace ℝ (Fin n)) :
    (0 < ⟪w, x⟫_ℝ ↔ OnMisclassifiedSide w x (-1) ∧ IsMisclassified w x (-1)) ∧
    (⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x (-1)) ∧
    (-1 < ⟪w, x⟫_ℝ ∧ ⟪w, x⟫_ℝ < 0 ↔
      BetweenHyperplaneAndMargin w x (-1) ∧ IsCorrectlyClassified w x (-1)) ∧
    (⟪w, x⟫_ℝ = -1 ↔ OnMarginBoundary w x (-1) ∧ IsCorrectlyClassified w x (-1)) ∧
    (⟪w, x⟫_ℝ < -1 ↔ OnCorrectSideOfMargin w x (-1) ∧ IsCorrectlyClassified w x (-1)) := by
  have h := training_point_signed_classification w x (Or.inr rfl)
  refine ⟨by rw [← h.1]; constructor <;> intro ha <;> linarith,
    by rw [← h.2.1]; constructor <;> intro ha <;> linarith,
    by rw [← h.2.2.1]; constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith,
    by rw [← h.2.2.2.1]; constructor <;> intro ha <;> linarith,
    by rw [← h.2.2.2.2]; constructor <;> intro ha <;> linarith⟩
/-- Three-case geometric characterization of a validation point with binary label `y ∈ {-1, +1}`. -/
theorem validation_point_signed_classification (w x : EuclideanSpace ℝ (Fin n)) {y : ℝ}
    (hy : IsBinaryLabel y) :
    (y * ⟪w, x⟫_ℝ < 0 ↔ OnMisclassifiedSide w x y ∧ IsMisclassified w x y) ∧
    (y * ⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x y) ∧
    (0 < y * ⟪w, x⟫_ℝ ↔ OnCorrectSide w x y ∧ IsCorrectlyClassified w x y) := by
  have htr := training_point_signed_classification w x hy
  exact ⟨htr.1, htr.2.1, ⟨fun h ↦ ⟨h, le_of_lt h⟩, fun h ↦ h.1⟩⟩
/-- Three-case geometric characterization of a positive validation point (`y = 1`). -/
theorem validation_point_pos_classification (w x : EuclideanSpace ℝ (Fin n)) :
    (⟪w, x⟫_ℝ < 0 ↔ OnMisclassifiedSide w x 1 ∧ IsMisclassified w x 1) ∧
    (⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x 1) ∧
    (0 < ⟪w, x⟫_ℝ ↔ OnCorrectSide w x 1 ∧ IsCorrectlyClassified w x 1) := by
  simpa only [one_mul] using validation_point_signed_classification w x (Or.inl rfl)
/-- Three-case geometric characterization of a negative validation point (`y = -1`). -/
theorem validation_point_neg_classification (w x : EuclideanSpace ℝ (Fin n)) :
    (0 < ⟪w, x⟫_ℝ ↔ OnMisclassifiedSide w x (-1) ∧ IsMisclassified w x (-1)) ∧
    (⟪w, x⟫_ℝ = 0 ↔ OnSeparatingHyperplane w x ∧ IsCorrectlyClassified w x (-1)) ∧
    (⟪w, x⟫_ℝ < 0 ↔ OnCorrectSide w x (-1) ∧ IsCorrectlyClassified w x (-1)) := by
  have h := validation_point_signed_classification w x (Or.inr rfl)
  refine ⟨by rw [← h.1]; constructor <;> intro ha <;> linarith,
    by rw [← h.2.1]; constructor <;> intro ha <;> linarith,
    by rw [← h.2.2]; constructor <;> intro ha <;> linarith⟩
end GeometricClassification

/-! ### 3. Lower-Level $l_1$-Loss SVC, Slack QP, and KKT Characterizations -/

section PosPartAndL0

/-- Positive part `r₊ = max r 0`. -/
def posPart (r : ℝ) : ℝ := max r 0
lemma posPart_def (r : ℝ) : posPart r = max r 0 := rfl
@[simp, grind =] lemma posPart_zero : posPart 0 = 0 := max_self 0
/-- The positive part `posPart r` is always nonnegative. -/
theorem posPart_nonneg (r : ℝ) : 0 ≤ posPart r := le_max_right r 0
/-- Every real number is bounded above by its positive part. -/
theorem le_posPart (r : ℝ) : r ≤ posPart r := le_max_left r 0
/-- Characterization of `posPart r ≤ s`. -/
theorem posPart_le_iff {r s : ℝ} : posPart r ≤ s ↔ r ≤ s ∧ 0 ≤ s := max_le_iff
/-- Characterization of `posPart r ≠ 0`. -/
theorem posPart_ne_zero_iff {r : ℝ} : posPart r ≠ 0 ↔ 0 < r := by
  rw [posPart_def]
  exact ⟨fun h ↦ by by_contra hle; exact h (max_eq_right (le_of_not_gt hle)),
    fun h ↦ by rw [max_eq_left h.le]; exact h.ne'⟩
/-- Subadditivity of `posPart`. -/
theorem posPart_add_le (a b : ℝ) : posPart (a + b) ≤ posPart a + posPart b :=
  posPart_le_iff.mpr ⟨add_le_add (le_posPart a) (le_posPart b),
    add_nonneg (posPart_nonneg a) (posPart_nonneg b)⟩
/-- Positive homogeneity of `posPart`. -/
theorem posPart_mul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : posPart (t * r) = t * posPart r := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg r 0 ht, mul_zero]
/-- The $\ell_0$ quasi-norm `‖r‖₀`, counting the number of nonzero entries of `r`. -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ r i ≠ 0).card
lemma l0Norm_def {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    l0Norm r = (Finset.univ.filter fun i ↦ r i ≠ 0).card := rfl
@[simp, grind =] lemma l0Norm_zero {ι : Type*} [Fintype ι] : l0Norm (0 : ι → ℝ) = 0 := by
  simp [l0Norm_def]
/-- Counting nonzero entries of `posPart (r i)` equals counting strictly positive entries of `r`. -/
theorem l0Norm_posPart {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    l0Norm (fun i ↦ posPart (r i)) = (Finset.univ.filter fun i ↦ 0 < r i).card := by
  rw [l0Norm_def]; congr 1; ext i; simp [posPart_ne_zero_iff]
end PosPartAndL0

section QPPacking
variable {ι κ : Type*}
/-- Pack a weight vector `w` and slack vector `ξ` into a single QP primal vector on `κ ⊕ ι`. -/
def packSVCPrimal (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : κ ⊕ ι → ℝ := Sum.elim w.ofLp ξ
lemma packSVCPrimal_def (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) :
    packSVCPrimal w ξ = Sum.elim w.ofLp ξ := rfl
@[simp, grind =] lemma packSVCPrimal_inl (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) (j : κ) :
    packSVCPrimal w ξ (Sum.inl j) = w.ofLp j := rfl
@[simp, grind =] lemma packSVCPrimal_inr (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) (i : ι) :
    packSVCPrimal w ξ (Sum.inr i) = ξ i := rfl
/-- Block Hessian `diag(I_κ, 0)` of the slack quadratic program on `κ ⊕ ι`. -/
def svcQPHessian [DecidableEq κ] : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 0
lemma svcQPHessian_def [DecidableEq κ] :
    (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) = Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 0 := rfl
/-- Linear cost vector `(0, C·1)` of the slack quadratic program on `κ ⊕ ι`. -/
def svcQPLinear (C : ℝ) : κ ⊕ ι → ℝ := Sum.elim (0 : κ → ℝ) (fun _ : ι ↦ C)
lemma svcQPLinear_def (C : ℝ) :
    (svcQPLinear C : κ ⊕ ι → ℝ) = Sum.elim (0 : κ → ℝ) (fun _ : ι ↦ C) := rfl
/-- Constraint matrix `[-B, -I; 0, -I]` representing `-B w - ξ ≤ -1` and `-ξ ≤ 0`. -/
def svcQPConstraintMat [DecidableEq ι] (B : Matrix ι κ ℝ) : Matrix (ι ⊕ ι) (κ ⊕ ι) ℝ :=
  Matrix.fromBlocks (-B) (-1) 0 (-1)
lemma svcQPConstraintMat_def [DecidableEq ι] (B : Matrix ι κ ℝ) :
    svcQPConstraintMat B = Matrix.fromBlocks (-B) (-1) 0 (-1) := rfl
/-- Constraint right-hand side `(-1, 0)` of the slack quadratic program. -/
def svcQPConstraintRhs : ι ⊕ ι → ℝ := Sum.elim (fun _ : ι ↦ (-1 : ℝ)) (0 : ι → ℝ)
lemma svcQPConstraintRhs_def :
    (svcQPConstraintRhs : ι ⊕ ι → ℝ) = Sum.elim (fun _ : ι ↦ (-1 : ℝ)) (0 : ι → ℝ) := rfl
private lemma packSVCPrimal_surj (p : κ ⊕ ι → ℝ) :
    packSVCPrimal (WithLp.toLp 2 (p ∘ Sum.inl)) (p ∘ Sum.inr) = p := by ext x; cases x <;> rfl
/-- The block Hessian `svcQPHessian` is positive semidefinite. -/
theorem svcQPHessian_posSemidef [DecidableEq κ] :
    (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, svcQPHessian_def, fromBlocks_conjTranspose]; simp,
    fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_⟩
  rcases i with a | _ <;> rcases j with b | _
  · obtain rfl | hab := eq_or_ne a b <;> simp [svcQPHessian_def, mul_self_nonneg, *]
  all_goals simp [svcQPHessian_def]
end QPPacking

section SlackFeasible
variable {ι κ : Type*} [Fintype κ]
/-- Feasibility predicate for the slack quadratic program: `1 - ξ ≤ B w` and `0 ≤ ξ`. -/
def IsSVCSlackFeasible (B : Matrix ι κ ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : Prop :=
  (∀ i : ι, 1 - ξ i ≤ (B *ᵥ w.ofLp) i) ∧ (∀ i : ι, 0 ≤ ξ i)
@[simp, grind =] lemma isSVCSlackFeasible_iff {B : Matrix ι κ ℝ} {w : EuclideanSpace ℝ κ}
    {ξ : ι → ℝ} :
    IsSVCSlackFeasible B w ξ ↔ (∀ i : ι, 1 - ξ i ≤ (B *ᵥ w.ofLp) i) ∧ (∀ i : ι, 0 ≤ ξ i) :=
  Iff.rfl
end SlackFeasible

section LowerLevelSVC
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Primal $l_1$-loss SVC objective $\frac{1}{2}\|w\|_2^2 + C \sum_i (1 - (B w)_i)_+$. -/
noncomputable def svcPrimalObj (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, posPart (1 - (B *ᵥ w.ofLp) i)
lemma svcPrimalObj_def (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) :
    svcPrimalObj B C w = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, posPart (1 - (B *ᵥ w.ofLp) i) := rfl
/-- Expanding `svcPrimalObj` on a fold training matrix in terms of signed inner products. -/
theorem svcPrimalObj_foldTrainMatrix {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)
    (t : Fin T) (C : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    svcPrimalObj (F.foldTrainMatrix t) C w = (1 / 2 : ℝ) * ‖w‖ ^ 2 +
      C * ∑ i : Fin m₂, posPart (1 - (F.trainSample t i).2 * ⟪w, (F.trainSample t i).1⟫_ℝ) := by
  rw [svcPrimalObj_def]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [F.foldTrainMatrix_mulVec]
/-- Global optimality predicate for the primal $l_1$-loss SVC problem. -/
def IsSVCPrimalOpt (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) : Prop :=
  ∀ w' : EuclideanSpace ℝ κ, svcPrimalObj B C w ≤ svcPrimalObj B C w'
@[simp, grind =] lemma isSVCPrimalOpt_iff {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ} :
    IsSVCPrimalOpt B C w ↔ ∀ w' : EuclideanSpace ℝ κ, svcPrimalObj B C w ≤ svcPrimalObj B C w' :=
  Iff.rfl
/-- Objective $\frac{1}{2}\|w\|_2^2 + C \sum_i \xi_i$ of the slack quadratic program. -/
noncomputable def svcSlackObj (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i
lemma svcSlackObj_def (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) :
    svcSlackObj C w ξ = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i := rfl
/-- Global optimality predicate for the slack quadratic program of $l_1$-loss SVC. -/
def IsSVCSlackOpt (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : Prop :=
  IsSVCSlackFeasible B w ξ ∧
    ∀ w' ξ', IsSVCSlackFeasible B w' ξ' → svcSlackObj C w ξ ≤ svcSlackObj C w' ξ'
@[simp, grind =] lemma isSVCSlackOpt_iff {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    {ξ : ι → ℝ} : IsSVCSlackOpt B C w ξ ↔ (IsSVCSlackFeasible B w ξ ∧
      ∀ w' ξ', IsSVCSlackFeasible B w' ξ' → svcSlackObj C w ξ ≤ svcSlackObj C w' ξ') := Iff.rfl
private lemma euclidean_norm_sq_eq_dotProduct (w : EuclideanSpace ℝ κ) :
    ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
private lemma svcQPHessian_mulVec [DecidableEq κ] (u : κ → ℝ) (v : ι → ℝ) :
    (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) *ᵥ Sum.elim u v = Sum.elim u 0 := by
  rw [svcQPHessian_def, fromBlocks_mulVec]; simp

/-- Exact equality between `svcSlackObj` and `Optimization.qpObj` on packed primal vectors. -/
theorem svcSlackObj_eq_qpObj [DecidableEq κ] (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) :
    svcSlackObj C w ξ = Optimization.qpObj (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)
      (svcQPLinear C) (packSVCPrimal w ξ) := by
  rw [svcSlackObj_def, Optimization.qpObj_def, packSVCPrimal_def, svcQPLinear_def,
    svcQPHessian_mulVec, euclidean_norm_sq_eq_dotProduct]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]; ring
/-- Exact equivalence between `IsSVCSlackFeasible` and `Optimization.IsQPFeasible`. -/
theorem isSVCSlackFeasible_iff_isQPFeasible [DecidableEq ι] (B : Matrix ι κ ℝ)
    (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : IsSVCSlackFeasible B w ξ ↔
      Optimization.IsQPFeasible (svcQPConstraintMat B) svcQPConstraintRhs (packSVCPrimal w ξ) := by
  rw [isSVCSlackFeasible_iff, Optimization.isQPFeasible_iff, svcQPConstraintMat_def,
    svcQPConstraintRhs_def, packSVCPrimal_def, fromBlocks_mulVec]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, neg_mulVec, one_mulVec, zero_mulVec, Pi.neg_apply, zero_add, Pi.zero_apply]
  exact and_congr (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
/-- Exact equivalence between `IsSVCSlackOpt` and `Optimization.IsQPPrimalOpt`. -/
theorem isSVCSlackOpt_iff_isQPPrimalOpt [DecidableEq κ] [DecidableEq ι]
    (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) : IsSVCSlackOpt B C w ξ ↔
      Optimization.IsQPPrimalOpt (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)
        (svcQPLinear C) (svcQPConstraintMat B) svcQPConstraintRhs (packSVCPrimal w ξ) := by
  rw [isSVCSlackOpt_iff, Optimization.isQPPrimalOpt_iff, isSVCSlackFeasible_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h w' ξ' h' ↦ ?_⟩
  · have hq' : Optimization.IsQPFeasible (svcQPConstraintMat B) svcQPConstraintRhs
        (packSVCPrimal (WithLp.toLp 2 (q ∘ Sum.inl)) (q ∘ Sum.inr)) := by rwa [packSVCPrimal_surj]
    have hle := h (WithLp.toLp 2 (q ∘ Sum.inl)) (q ∘ Sum.inr)
      ((isSVCSlackFeasible_iff_isQPFeasible B _ _).mpr hq')
    rwa [svcSlackObj_eq_qpObj, svcSlackObj_eq_qpObj, packSVCPrimal_surj] at hle
  · have hle := h (packSVCPrimal w' ξ') ((isSVCSlackFeasible_iff_isQPFeasible B w' ξ').mp h')
    rwa [← svcSlackObj_eq_qpObj, ← svcSlackObj_eq_qpObj] at hle
private lemma svcPrimalObj_le_svcSlackObj {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    {ξ : ι → ℝ} (hC : 0 ≤ C) (hfeas : IsSVCSlackFeasible B w ξ) :
    svcPrimalObj B C w ≤ svcSlackObj C w ξ := by
  rw [svcPrimalObj_def, svcSlackObj_def]; gcongr with i _
  exact posPart_le_iff.mpr ⟨by linarith [hfeas.1 i], hfeas.2 i⟩
/-- If `w` minimizes the primal $l_1$-loss SVC objective for `0 ≤ C`, then `(w, (1 - B w)₊)`
minimizes the slack quadratic program. -/
theorem isSVCSlackOpt_of_isSVCPrimalOpt {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    (hC : 0 ≤ C) (hw : IsSVCPrimalOpt B C w) :
    IsSVCSlackOpt B C w (fun i ↦ posPart (1 - (B *ᵥ w.ofLp) i)) :=
  ⟨⟨fun i ↦ by linarith [le_posPart (1 - (B *ᵥ w.ofLp) i)], fun _ ↦ posPart_nonneg _⟩,
    fun w' _ hfeas' ↦ (hw w').trans (svcPrimalObj_le_svcSlackObj hC hfeas')⟩
/-- If `(w, ξ)` minimizes the slack QP for `0 ≤ C`, then `w` minimizes the primal SVC objective. -/
theorem IsSVCSlackOpt.isSVCPrimalOpt {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    {ξ : ι → ℝ} (hC : 0 ≤ C) (hopt : IsSVCSlackOpt B C w ξ) : IsSVCPrimalOpt B C w :=
  fun w' ↦ (svcPrimalObj_le_svcSlackObj hC hopt.1).trans
    (hopt.2 w' _ ⟨fun i ↦ by linarith [le_posPart (1 - (B *ᵥ w'.ofLp) i)],
      fun _ ↦ posPart_nonneg _⟩)
/-- Primal–slack equivalence for the lower-level $l_1$-loss SVC problem when `0 ≤ C`. -/
theorem isSVCPrimalOpt_iff_exists_isSVCSlackOpt {B : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ κ) : IsSVCPrimalOpt B C w ↔ ∃ ξ : ι → ℝ, IsSVCSlackOpt B C w ξ :=
  ⟨fun hw ↦ ⟨_, isSVCSlackOpt_of_isSVCPrimalOpt hC hw⟩, fun ⟨_, h⟩ ↦ h.isSVCPrimalOpt hC⟩
/-- Uniqueness of the optimal primal weight vector `w` for $l_1$-loss SVC when `0 ≤ C`. -/
theorem eq_of_isSVCPrimalOpt {B : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C)
    {w₁ w₂ : EuclideanSpace ℝ κ} (h₁ : IsSVCPrimalOpt B C w₁) (h₂ : IsSVCPrimalOpt B C w₂) :
    w₁ = w₂ := by
  let wm : EuclideanSpace ℝ κ := (1 / 2 : ℝ) • (w₁ + w₂)
  have hnorm : ‖wm‖ ^ 2 = (1 / 2 : ℝ) * ‖w₁‖ ^ 2 + (1 / 2 : ℝ) * ‖w₂‖ ^ 2 -
      (1 / 4 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
    have hpar := parallelogram_law_with_norm ℝ w₁ w₂
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; nlinarith
  have hsum : ∑ i : ι, posPart (1 - (B *ᵥ wm.ofLp) i) ≤
      (1 / 2 : ℝ) * ∑ i : ι, posPart (1 - (B *ᵥ w₁.ofLp) i) +
        (1 / 2 : ℝ) * ∑ i : ι, posPart (1 - (B *ᵥ w₂.ofLp) i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlin : (B *ᵥ wm.ofLp) i = (1 / 2 : ℝ) * ((B *ᵥ w₁.ofLp) i + (B *ᵥ w₂.ofLp) i) := by
      change (B *ᵥ ((1 / 2 : ℝ) • (w₁.ofLp + w₂.ofLp))) i = _; simp [mulVec_smul, mulVec_add]; ring
    rw [show 1 - (B *ᵥ wm.ofLp) i = (1 / 2 : ℝ) * (1 - (B *ᵥ w₁.ofLp) i) +
        (1 / 2 : ℝ) * (1 - (B *ᵥ w₂.ofLp) i) by linarith]
    exact (posPart_add_le _ _).trans_eq <| by
      rw [posPart_mul_of_nonneg (by norm_num), posPart_mul_of_nonneg (by norm_num)]
  have hobj_m : svcPrimalObj B C wm ≤ (1 / 2 : ℝ) * svcPrimalObj B C w₁ +
      (1 / 2 : ℝ) * svcPrimalObj B C w₂ - (1 / 8 : ℝ) * ‖w₁ - w₂‖ ^ 2 := by
    rw [svcPrimalObj_def, svcPrimalObj_def, svcPrimalObj_def, hnorm]
    linarith [mul_le_mul_of_nonneg_left hsum hC]
  have heq : svcPrimalObj B C w₁ = svcPrimalObj B C w₂ := le_antisymm (h₁ w₂) (h₂ w₁)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [h₁ wm]) (sq_nonneg _))))

/-- Full Karush–Kuhn–Tucker optimality system for the slack quadratic program of $l_1$-loss SVC. -/
def IsLowerKKT (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ α μ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ α i ∧ 0 ≤ (B *ᵥ w.ofLp) i - 1 + ξ i ∧
      α i * ((B *ᵥ w.ofLp) i - 1 + ξ i) = 0) ∧
    (∀ i : ι, 0 ≤ ξ i ∧ 0 ≤ μ i ∧ ξ i * μ i = 0) ∧
    w.ofLp = Bᵀ *ᵥ α ∧ ∀ i : ι, C - α i - μ i = 0
@[simp, grind =] lemma isLowerKKT_iff {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    {ξ α μ : ι → ℝ} : IsLowerKKT B C w ξ α μ ↔
      (∀ i : ι, 0 ≤ α i ∧ 0 ≤ (B *ᵥ w.ofLp) i - 1 + ξ i ∧
          α i * ((B *ᵥ w.ofLp) i - 1 + ξ i) = 0) ∧
        (∀ i : ι, 0 ≤ ξ i ∧ 0 ≤ μ i ∧ ξ i * μ i = 0) ∧
        w.ofLp = Bᵀ *ᵥ α ∧ ∀ i : ι, C - α i - μ i = 0 := Iff.rfl
/-- Reduced KKT optimality system obtained by eliminating `w = Bᵀ α` and `μ = C·1 - α`. -/
def IsReducedLowerKKT (B : Matrix ι κ ℝ) (C : ℝ) (α ξ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ α i ∧ 0 ≤ ((B * Bᵀ) *ᵥ α) i - 1 + ξ i ∧
      α i * (((B * Bᵀ) *ᵥ α) i - 1 + ξ i) = 0) ∧
    ∀ i : ι, 0 ≤ ξ i ∧ 0 ≤ C - α i ∧ ξ i * (C - α i) = 0
@[simp, grind =] lemma isReducedLowerKKT_iff {B : Matrix ι κ ℝ} {C : ℝ} {α ξ : ι → ℝ} :
    IsReducedLowerKKT B C α ξ ↔
      (∀ i : ι, 0 ≤ α i ∧ 0 ≤ ((B * Bᵀ) *ᵥ α) i - 1 + ξ i ∧
          α i * (((B * Bᵀ) *ᵥ α) i - 1 + ξ i) = 0) ∧
        ∀ i : ι, 0 ≤ ξ i ∧ 0 ≤ C - α i ∧ ξ i * (C - α i) = 0 := Iff.rfl
/-- When the training set is nonempty, the reduced lower-level KKT conditions imply `0 ≤ C`. -/
theorem IsReducedLowerKKT.nonneg_C [Nonempty ι] {B : Matrix ι κ ℝ} {C : ℝ} {α ξ : ι → ℝ}
    (h : IsReducedLowerKKT B C α ξ) : 0 ≤ C := by
  obtain ⟨i⟩ := ‹Nonempty ι›; linarith [(h.1 i).1, (h.2 i).2.1]
/-- Exact equivalence between `IsLowerKKT` and `Optimization.IsQPKKT` for the slack QP. -/
theorem isLowerKKT_iff_isQPKKT [DecidableEq κ] [DecidableEq ι]
    (B : Matrix ι κ ℝ) (C : ℝ) (w : EuclideanSpace ℝ κ) (ξ α μ : ι → ℝ) :
    IsLowerKKT B C w ξ α μ ↔ Optimization.IsQPKKT (svcQPHessian : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)
      (svcQPLinear C) (svcQPConstraintMat B) svcQPConstraintRhs
      (packSVCPrimal w ξ) (Sum.elim α μ) := by
  rw [isLowerKKT_iff, Optimization.isQPKKT_iff, ← isSVCSlackFeasible_iff_isQPFeasible,
    isSVCSlackFeasible_iff, svcQPConstraintMat_def, svcQPConstraintRhs_def, packSVCPrimal_def,
    svcQPLinear_def, svcQPHessian_mulVec, fromBlocks_transpose, fromBlocks_mulVec,
    fromBlocks_mulVec]
  simp only [transpose_neg, transpose_one, transpose_zero, neg_mulVec, one_mulVec, zero_mulVec,
    zero_add, add_zero, Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  have hstat : Sum.elim (0 : κ → ℝ) (fun _ : ι ↦ C) + Sum.elim w.ofLp 0 +
      Sum.elim (-(Bᵀ *ᵥ α)) (-α + -μ) = 0 ↔ w.ofLp = Bᵀ *ᵥ α ∧ ∀ i : ι, C - α i - μ i = 0 := by
    rw [funext_iff, Sum.forall]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨hw, hμ⟩ ↦ ⟨funext fun j ↦ by linarith [hw j], fun i ↦ by linarith [hμ i]⟩,
      fun ⟨hw, hμ⟩ ↦ ⟨fun j ↦ by linarith [congr_fun hw j], fun i ↦ by linarith [hμ i]⟩⟩
  rw [hstat]
  exact ⟨fun ⟨h1, h2, hw, hμ⟩ ↦ ⟨⟨fun i ↦ by linarith [(h1 i).2.1], fun i ↦ (h2 i).1⟩,
      ⟨fun i ↦ (h1 i).1, fun i ↦ (h2 i).2.1⟩,
      ⟨fun i ↦ by linarith [(h1 i).2.2], fun i ↦ by linarith [(h2 i).2.2]⟩, hw, hμ⟩,
    fun ⟨⟨hf1, hf2⟩, ⟨hα, hμnn⟩, ⟨hc1, hc2⟩, hw, hμ⟩ ↦
      ⟨fun i ↦ ⟨hα i, by linarith [hf1 i], by linarith [hc1 i]⟩,
        fun i ↦ ⟨hf2 i, hμnn i, by linarith [hc2 i]⟩, hw, hμ⟩⟩
/-- Exact KKT characterization of global optimality for the slack QP (valid for all `C : ℝ`). -/
theorem isSVCSlackOpt_iff_exists_isLowerKKT (B : Matrix ι κ ℝ) (C : ℝ)
    (w : EuclideanSpace ℝ κ) (ξ : ι → ℝ) :
    IsSVCSlackOpt B C w ξ ↔ ∃ α μ : ι → ℝ, IsLowerKKT B C w ξ α μ := by
  classical
  rw [isSVCSlackOpt_iff_isQPPrimalOpt,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT svcQPHessian_posSemidef]
  refine ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam ∘ Sum.inl, lam ∘ Sum.inr, (isLowerKKT_iff_isQPKKT B C w ξ _ _).mpr
      ?_⟩, fun ⟨α, μ, hkkt⟩ ↦ ⟨Sum.elim α μ, (isLowerKKT_iff_isQPKKT B C w ξ α μ).mp hkkt⟩⟩
  rwa [show Sum.elim (lam ∘ Sum.inl) (lam ∘ Sum.inr) = lam by ext x; cases x <;> rfl]
/-- Projecting full lower-level KKT conditions to the reduced KKT system. -/
theorem IsLowerKKT.isReducedLowerKKT {B : Matrix ι κ ℝ} {C : ℝ} {w : EuclideanSpace ℝ κ}
    {ξ α μ : ι → ℝ} (h : IsLowerKKT B C w ξ α μ) : IsReducedLowerKKT B C α ξ :=
  ⟨fun i ↦ by simpa [h.2.2.1, mulVec_mulVec] using h.1 i,
    fun i ↦ by simpa [show μ i = C - α i by linarith [h.2.2.2 i]] using h.2.1 i⟩
/-- Explicit recovery of a full lower-level KKT tuple from a reduced KKT pair `(α, ξ)`. -/
theorem IsReducedLowerKKT.toIsLowerKKT {B : Matrix ι κ ℝ} {C : ℝ} {α ξ : ι → ℝ}
    (h : IsReducedLowerKKT B C α ξ) :
    IsLowerKKT B C (WithLp.toLp 2 (Bᵀ *ᵥ α)) ξ α (fun i ↦ C - α i) :=
  ⟨fun i ↦ by
      have hBw : (B *ᵥ (WithLp.toLp 2 (Bᵀ *ᵥ α)).ofLp) i = ((B * Bᵀ) *ᵥ α) i := by
        change (B *ᵥ (Bᵀ *ᵥ α)) i = _; rw [mulVec_mulVec]
      simpa [hBw] using h.1 i,
    h.2, rfl, fun _ ↦ by ring⟩
/-- Exact equivalence between existence of `(w, μ)` solving full KKT and reduced KKT in `(α, ξ)`. -/
theorem exists_isLowerKKT_iff_isReducedLowerKKT (B : Matrix ι κ ℝ) (C : ℝ) (α ξ : ι → ℝ) :
    (∃ (w : EuclideanSpace ℝ κ) (μ : ι → ℝ), IsLowerKKT B C w ξ α μ) ↔
      IsReducedLowerKKT B C α ξ :=
  ⟨fun ⟨_, _, h⟩ ↦ h.isReducedLowerKKT, fun h ↦ ⟨_, _, h.toIsLowerKKT⟩⟩
/-- Reduced KKT characterization of global optimality for primal $l_1$-loss SVC when `0 ≤ C`. -/
theorem isSVCPrimalOpt_iff_exists_isReducedLowerKKT {B : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ κ) :
    IsSVCPrimalOpt B C w ↔ ∃ α ξ : ι → ℝ, w.ofLp = Bᵀ *ᵥ α ∧ IsReducedLowerKKT B C α ξ := by
  rw [isSVCPrimalOpt_iff_exists_isSVCSlackOpt hC]
  refine ⟨fun ⟨ξ, hopt⟩ ↦ ?_, fun ⟨α, ξ, hw, hred⟩ ↦ ⟨ξ,
    (isSVCSlackOpt_iff_exists_isLowerKKT B C w ξ).mpr ⟨α, fun i ↦ C - α i, ?_⟩⟩⟩
  · obtain ⟨α, _, hkkt⟩ := (isSVCSlackOpt_iff_exists_isLowerKKT B C w ξ).mp hopt
    exact ⟨α, ξ, hkkt.2.2.1, hkkt.isReducedLowerKKT⟩
  · rw [show w = WithLp.toLp 2 (Bᵀ *ᵥ α) by ext j; exact congr_fun hw j]; exact hred.toIsLowerKKT
end LowerLevelSVC

/-! ### 4. Upper-Level Bilevel Optimization Model -/

section StackWeights
/-- Stack fold weight vectors into a single vector in `EuclideanSpace ℝ (Fin T × Fin n)`. -/
def stackWeights {T n : ℕ} (w : Fin T → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin T × Fin n) := WithLp.toLp 2 fun p ↦ (w p.1).ofLp p.2
lemma stackWeights_def {T n : ℕ} (w : Fin T → EuclideanSpace ℝ (Fin n)) :
    stackWeights w = WithLp.toLp 2 fun p ↦ (w p.1).ofLp p.2 := rfl
@[simp, grind =] lemma stackWeights_apply {T n : ℕ} (w : Fin T → EuclideanSpace ℝ (Fin n))
    (t : Fin T) (j : Fin n) : (stackWeights w).ofLp (t, j) = (w t).ofLp j := rfl
end StackWeights

section BilevelModel
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Number of misclassified validation points in fold `t`, expressed as $\|(-A^t w^t)_+\|_0$. -/
noncomputable def cvMisclassificationCount (w : Fin T → EuclideanSpace ℝ (Fin n)) (t : Fin T) :
    ℕ := l0Norm fun i : Fin m₁ ↦ posPart (-(F.foldValMatrix t *ᵥ (w t).ofLp) i)
lemma cvMisclassificationCount_def (w : Fin T → EuclideanSpace ℝ (Fin n)) (t : Fin T) :
    cvMisclassificationCount F w t =
      l0Norm fun i : Fin m₁ ↦ posPart (-(F.foldValMatrix t *ᵥ (w t).ofLp) i) := rfl
/-- The $T$-fold cross-validation error
$\frac{1}{T} \sum_{t=1}^T \frac{1}{m_1} \|(-A^t w^t)_+\|_0$. -/
noncomputable def cvError (w : Fin T → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (m₁ : ℝ)) * (cvMisclassificationCount F w t : ℝ)
lemma cvError_def (w : Fin T → EuclideanSpace ℝ (Fin n)) :
    cvError F w =
      (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (m₁ : ℝ)) * (cvMisclassificationCount F w t : ℝ) := rfl
/-- The $\ell_0$ positive-part count $\|(-A^t w^t)_+\|_0$ equals the number of misclassified
validation samples in fold `t`. -/
theorem cvMisclassificationCount_eq_card_misclassified
    (w : Fin T → EuclideanSpace ℝ (Fin n)) (t : Fin T) :
    cvMisclassificationCount F w t =
      (Finset.univ.filter fun i : Fin m₁ ↦
        IsMisclassified (w t) (F.valSample t i).1 (F.valSample t i).2).card := by
  rw [cvMisclassificationCount_def, l0Norm_posPart]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_pos, F.foldValMatrix_mulVec,
    isMisclassified_iff]
/-- Feasibility predicate for the bilevel model: `0 ≤ C` and each `w t` solves fold `t`. -/
def IsBilevelFeasible (C : ℝ) (w : Fin T → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ C ∧ ∀ t : Fin T, IsSVCPrimalOpt (F.foldTrainMatrix t) C (w t)
@[simp, grind =] lemma isBilevelFeasible_iff {F : CrossValidationFolds T m₁ m₂ n} {C : ℝ}
    {w : Fin T → EuclideanSpace ℝ (Fin n)} : IsBilevelFeasible F C w ↔
      0 ≤ C ∧ ∀ t : Fin T, IsSVCPrimalOpt (F.foldTrainMatrix t) C (w t) := Iff.rfl
/-- Global optimality predicate for the bilevel hyperparameter selection model. -/
def IsBilevelOpt (C : ℝ) (w : Fin T → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBilevelFeasible F C w ∧ ∀ C' w', IsBilevelFeasible F C' w' → cvError F w ≤ cvError F w'
@[simp, grind =] lemma isBilevelOpt_iff {F : CrossValidationFolds T m₁ m₂ n} {C : ℝ}
    {w : Fin T → EuclideanSpace ℝ (Fin n)} : IsBilevelOpt F C w ↔
      IsBilevelFeasible F C w ∧ ∀ C' w', IsBilevelFeasible F C' w' → cvError F w ≤ cvError F w' :=
  Iff.rfl
/-- Stacked weight recovery `stackWeights w = Bᵀ α` decomposes fold-by-fold. -/
theorem stackWeights_eq_trainMatrix_transpose_mulVec_iff
    (w : Fin T → EuclideanSpace ℝ (Fin n)) (α : Fin T × Fin m₂ → ℝ) :
    (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α ↔
      ∀ t : Fin T, (w t).ofLp = (F.foldTrainMatrix t)ᵀ *ᵥ fun i ↦ α (t, i) := by
  constructor
  · intro h t; ext j
    simpa only [stackWeights_apply, CrossValidationFolds.trainMatrix_def,
      blockDiagMat_transpose_mulVec] using congr_fun h (t, j)
  · intro h; ext ⟨t, j⟩
    rw [stackWeights_apply, CrossValidationFolds.trainMatrix_def, blockDiagMat_transpose_mulVec]
    exact congr_fun (h t) j
/-- Under `stackWeights w = Bᵀ α`, validation scores equal `(A * Bᵀ *ᵥ α) (t, i)`. -/
theorem foldValMatrix_mulVec_eq_valMatrix_mul_trainMatrix_transpose
    {w : Fin T → EuclideanSpace ℝ (Fin n)} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) (t : Fin T) (i : Fin m₁) :
    (F.foldValMatrix t *ᵥ (w t).ofLp) i = ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) (t, i) := by
  rw [(stackWeights_eq_trainMatrix_transpose_mulVec_iff F w α).mp hw t, mulVec_mulVec,
    F.valMatrix_mul_trainMatrix_transpose_mulVec]
/-- Under `stackWeights w = Bᵀ α`, training scores equal `(B * Bᵀ *ᵥ α) (t, i)`. -/
theorem foldTrainMatrix_mulVec_eq_trainMatrix_mul_trainMatrix_transpose
    {w : Fin T → EuclideanSpace ℝ (Fin n)} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) (t : Fin T) (i : Fin m₂) :
    (F.foldTrainMatrix t *ᵥ (w t).ofLp) i = ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ α) (t, i) := by
  rw [(stackWeights_eq_trainMatrix_transpose_mulVec_iff F w α).mp hw t, mulVec_mulVec,
    F.trainMatrix_mul_trainMatrix_transpose_mulVec]
/-- The stacked reduced lower-level KKT system on `F.trainMatrix` decomposes fold-by-fold. -/
theorem isReducedLowerKKT_trainMatrix_iff (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    IsReducedLowerKKT F.trainMatrix C α ξ ↔
      ∀ t : Fin T, IsReducedLowerKKT (F.foldTrainMatrix t) C
        (fun i ↦ α (t, i)) (fun i ↦ ξ (t, i)) := by
  simp only [isReducedLowerKKT_iff, Prod.forall, F.trainMatrix_mul_trainMatrix_transpose_mulVec]
  exact ⟨fun ⟨h1, h2⟩ t ↦ ⟨h1 t, h2 t⟩, fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2⟩⟩
/-- Exact equivalence between bilevel feasibility and the stacked reduced lower-level KKT
conditions. -/
theorem isBilevelFeasible_iff_exists_reducedLowerKKT (C : ℝ)
    (w : Fin T → EuclideanSpace ℝ (Fin n)) :
    IsBilevelFeasible F C w ↔
      0 ≤ C ∧ ∃ α ξ : Fin T × Fin m₂ → ℝ,
        (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α ∧ IsReducedLowerKKT F.trainMatrix C α ξ := by
  rw [isBilevelFeasible_iff]
  refine and_congr_right fun hC ↦ ?_
  simp only [isSVCPrimalOpt_iff_exists_isReducedLowerKKT hC,
    stackWeights_eq_trainMatrix_transpose_mulVec_iff, isReducedLowerKKT_trainMatrix_iff]
  constructor
  · intro h; classical
    let αf : Fin T → Fin m₂ → ℝ := fun t ↦ (h t).choose
    let ξf : Fin T → Fin m₂ → ℝ := fun t ↦ (h t).choose_spec.choose
    exact ⟨Function.uncurry αf, Function.uncurry ξf,
      fun t ↦ (h t).choose_spec.choose_spec.1, fun t ↦ (h t).choose_spec.choose_spec.2⟩
  · rintro ⟨α, ξ, hw, hred⟩ t
    exact ⟨fun i ↦ α (t, i), fun i ↦ ξ (t, i), hw t, hred t⟩
/-- When `0 < T` and `0 < m₂`, `0 ≤ C` is redundant in the stacked reduced KKT characterization. -/
theorem isBilevelFeasible_iff_exists_reducedLowerKKT_of_pos (hT : 0 < T) (hm₂ : 0 < m₂)
    (C : ℝ) (w : Fin T → EuclideanSpace ℝ (Fin n)) :
    IsBilevelFeasible F C w ↔
      ∃ α ξ : Fin T × Fin m₂ → ℝ,
        (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α ∧ IsReducedLowerKKT F.trainMatrix C α ξ := by
  have : Nonempty (Fin T × Fin m₂) := ⟨(⟨0, hT⟩, ⟨0, hm₂⟩)⟩
  rw [isBilevelFeasible_iff_exists_reducedLowerKKT]
  exact ⟨fun h ↦ h.2, fun ⟨α, ξ, hw, hred⟩ ↦ ⟨hred.nonneg_C, α, ξ, hw, hred⟩⟩

end BilevelModel

end Papers.arxiv_2110_01697
