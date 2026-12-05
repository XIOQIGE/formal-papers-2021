module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Alexander, "An Optimal Constraint for
   QUBO Models", arXiv:2101.02730 (v1), https://arxiv.org/abs/2101.02730. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Shared Definitions for QUBO Cardinality Constraints (`arXiv:2101.02730v1`)

Core QUBO objectives, optimality predicates, symmetrization, diagonal reduction, Ising spin
maps, cardinality constraint matrices, and portfolio covariance carriers.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_02730

/-- Binary vector predicate $x \in \{0, 1\}^N$. -/
@[expose] def IsBinaryVec {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1
lemma isBinaryVec_def {N : ℕ} (x : Fin N → ℝ) :
    IsBinaryVec x = ∀ i, x i = 0 ∨ x i = 1 := rfl
@[simp, grind =]
lemma isBinaryVec_iff {N : ℕ} (x : Fin N → ℝ) :
    IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

lemma isBinaryVec_zero {N : ℕ} : IsBinaryVec (0 : Fin N → ℝ) :=
  fun _ ↦ Or.inl rfl

lemma IsBinaryVec.nonneg {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) (i : Fin N) :
    0 ≤ x i := by
  rcases hx i with h | h <;> linarith

lemma IsBinaryVec.le_one {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) (i : Fin N) :
    x i ≤ 1 := by
  rcases hx i with h | h <;> linarith

lemma IsBinaryVec.sq_eq {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) (i : Fin N) :
    x i ^ 2 = x i := by
  rcases hx i with h | h <;> simp [h]

lemma finite_isBinaryVec {N : ℕ} : Set.Finite {x : Fin N → ℝ | IsBinaryVec x} := by
  have hsub : {x : Fin N → ℝ | IsBinaryVec x} ⊆ Set.pi Set.univ fun _ ↦ ({0, 1} : Set ℝ) :=
    fun x hx i _ ↦ by rcases hx i with h | h <;> simp [h]
  exact (Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset hsub

/-- Inhomogeneous QUBO objective $Q(A, B)(x) = x^T A x + B \cdot x$. -/
abbrev quboObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B x : Fin N → ℝ) : ℝ :=
  Optimization.Qubo.quboObj A B 0 x
lemma quboObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    quboObjective A B x = x ⬝ᵥ A *ᵥ x + B ⬝ᵥ x := by
  rw [quboObjective, Optimization.Qubo.quboObj_apply, add_zero]
lemma quboObjective_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    quboObjective A B x = x ⬝ᵥ A *ᵥ x + B ⬝ᵥ x := quboObjective_def A B x
/-- Homogeneous single-matrix QUBO objective $x \mapsto x^T A x$ on $\mathbb{R}^N$. -/
abbrev homQuboObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x
lemma homQuboObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective A x = x ⬝ᵥ A *ᵥ x := rfl
lemma homQuboObjective_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective A x = x ⬝ᵥ A *ᵥ x := rfl
/-- Global binary optimality for $\min_{y \in \{0, 1\}^N} (y^T A y + B \cdot y)$. -/
@[expose] def IsQuboOptimal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B x : Fin N → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ y, IsBinaryVec y → quboObjective A B x ≤ quboObjective A B y
lemma isQuboOptimal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    IsQuboOptimal A B x = (IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → quboObjective A B x ≤ quboObjective A B y) := rfl
lemma isQuboOptimal_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    IsQuboOptimal A B x ↔ IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → quboObjective A B x ≤ quboObjective A B y := Iff.rfl

/-- Global binary optimality for $\min_{y \in \{0, 1\}^N} y^T A y$. -/
@[expose] def IsHomQuboOptimal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ y, IsBinaryVec y → homQuboObjective A x ≤ homQuboObjective A y
lemma isHomQuboOptimal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    IsHomQuboOptimal A x = (IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → homQuboObjective A x ≤ homQuboObjective A y) := rfl
lemma isHomQuboOptimal_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    IsHomQuboOptimal A x ↔ IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → homQuboObjective A x ≤ homQuboObjective A y := Iff.rfl

/-- Symmetrization $\frac{1}{2}(A + A^T)$ of a real $N \times N$ matrix $A$. -/
@[expose] noncomputable def symmetrizeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2⁻¹ : ℝ) • (A + Aᵀ)
lemma symmetrizeMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    symmetrizeMatrix A = (2⁻¹ : ℝ) • (A + Aᵀ) := rfl
@[simp, grind =]
lemma symmetrizeMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    symmetrizeMatrix A i j = 2⁻¹ * (A i j + A j i) := rfl

/-- Reduced single QUBO matrix $\tilde{A} = A + \mathrm{diag}(B)$. -/
@[expose] def reducedMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  A + Matrix.diagonal B
lemma reducedMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) :
    reducedMatrix A B = A + Matrix.diagonal B := rfl
@[simp, grind =]
lemma reducedMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) (i j : Fin N) :
    reducedMatrix A B i j = A i j + Matrix.diagonal B i j := rfl

/-- Affine coordinate map $z_i = 2 x_i - 1$ sending $\{0, 1\}^N$ to $\{-1, 1\}^N$. -/
@[expose] def toIsingSpin {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ 2 * x i - 1
lemma toIsingSpin_def {N : ℕ} (x : Fin N → ℝ) :
    toIsingSpin x = fun i ↦ 2 * x i - 1 := rfl
@[simp, grind =]
lemma toIsingSpin_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    toIsingSpin x i = 2 * x i - 1 := rfl

/-- Inverse affine coordinate map $x_i = (z_i + 1) / 2$ sending $\{-1, 1\}^N$ to $\{0, 1\}^N$. -/
@[expose] noncomputable def ofIsingSpin {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (z i + 1) / 2
lemma ofIsingSpin_def {N : ℕ} (z : Fin N → ℝ) :
    ofIsingSpin z = fun i ↦ (z i + 1) / 2 := rfl
@[simp, grind =]
lemma ofIsingSpin_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    ofIsingSpin z i = (z i + 1) / 2 := rfl

/-- Bundled bijection on $\mathbb{R}^N$ given by $x \mapsto 2 x - \mathbf{1}$. -/
@[expose] noncomputable def toIsingSpinEquiv (N : ℕ) : (Fin N → ℝ) ≃ (Fin N → ℝ) where
  toFun := @toIsingSpin N
  invFun := @ofIsingSpin N
  left_inv x := by ext i; simp only [ofIsingSpin_apply, toIsingSpin_apply]; ring
  right_inv z := by ext i; simp only [toIsingSpin_apply, ofIsingSpin_apply]; ring
@[simp, grind =]
lemma toIsingSpinEquiv_apply {N : ℕ} (x : Fin N → ℝ) :
    toIsingSpinEquiv N x = toIsingSpin x := rfl
@[simp, grind =]
lemma toIsingSpinEquiv_symm_apply {N : ℕ} (z : Fin N → ℝ) :
    (toIsingSpinEquiv N).symm z = ofIsingSpin z := rfl

/-- Ising spin-spin coupling matrix $J = \frac{1}{4} A$. -/
@[expose] noncomputable def isingCouplingMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (4⁻¹ : ℝ) • A
lemma isingCouplingMatrix_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    isingCouplingMatrix A = (4⁻¹ : ℝ) • A := rfl
@[simp, grind =]
lemma isingCouplingMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    isingCouplingMatrix A i j = 4⁻¹ * A i j := rfl

/-- Linear Ising field vector $C = \frac{1}{4}(A \mathbf{1} + A^T \mathbf{1})$. -/
@[expose] noncomputable def isingOffsetVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  (4⁻¹ : ℝ) • (A *ᵥ 1 + Aᵀ *ᵥ 1)
lemma isingOffsetVec_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    isingOffsetVec A = (4⁻¹ : ℝ) • (A *ᵥ 1 + Aᵀ *ᵥ 1) := rfl
@[simp, grind =]
lemma isingOffsetVec_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    isingOffsetVec A i = 4⁻¹ * ((A *ᵥ 1) i + (Aᵀ *ᵥ 1) i) := rfl

/-- Scalar constant offset $\frac{1}{4}(\mathbf{1}^T A \mathbf{1})$ in the Ising expansion. -/
@[expose] noncomputable def isingConstOffset {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (4⁻¹ : ℝ) * (1 ⬝ᵥ A *ᵥ 1)
lemma isingConstOffset_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    isingConstOffset A = (4⁻¹ : ℝ) * (1 ⬝ᵥ A *ᵥ 1) := rfl
@[simp, grind =]
lemma isingConstOffset_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    isingConstOffset A = (4⁻¹ : ℝ) * (1 ⬝ᵥ A *ᵥ 1) := rfl

/-- Canonical binary indicator vector in $\{0, 1\}^N$ selecting the first $M$ indices. -/
@[expose] def firstMVec (N M : ℕ) : Fin N → ℝ :=
  fun (i : Fin N) ↦ if i.1 < M then 1 else 0
lemma firstMVec_def (N M : ℕ) :
    firstMVec N M = fun (i : Fin N) ↦ if i.1 < M then 1 else 0 := rfl
@[simp, grind =]
lemma firstMVec_apply (N M : ℕ) (i : Fin N) :
    firstMVec N M i = if i.1 < M then 1 else 0 := rfl

/-- The $N \times N$ all-ones matrix $J_N$. -/
@[expose] def allOnesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ 1
lemma allOnesMatrix_def (N : ℕ) :
    allOnesMatrix N = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =]
lemma allOnesMatrix_apply (N : ℕ) (i j : Fin N) :
    allOnesMatrix N i j = 1 := rfl

/-- Two-parameter cardinality constraint matrix $C = \alpha J_N + \beta I_N$. -/
@[expose] def constraintMatrix (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  α • allOnesMatrix N + β • (1 : Matrix (Fin N) (Fin N) ℝ)
lemma constraintMatrix_def (N : ℕ) (α β : ℝ) :
    constraintMatrix N α β = α • allOnesMatrix N + β • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl
@[simp, grind =]
lemma constraintMatrix_apply (N : ℕ) (α β : ℝ) (i j : Fin N) :
    constraintMatrix N α β i j = α + β * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  simp [constraintMatrix_def, allOnesMatrix_apply]

/-- Single-parameter cardinality constraint matrix $C(\alpha) = \alpha (J_N - 2 M I_N)$. -/
@[expose] def singleParamConstraintMatrix (N : ℕ) (M α : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  α • (allOnesMatrix N - (2 * M) • (1 : Matrix (Fin N) (Fin N) ℝ))
lemma singleParamConstraintMatrix_def (N : ℕ) (M α : ℝ) :
    singleParamConstraintMatrix N M α =
      α • (allOnesMatrix N - (2 * M) • (1 : Matrix (Fin N) (Fin N) ℝ)) := rfl
@[simp, grind =]
lemma singleParamConstraintMatrix_apply (N : ℕ) (M α : ℝ) (i j : Fin N) :
    singleParamConstraintMatrix N M α i j =
      α * (1 - 2 * M * (1 : Matrix (Fin N) (Fin N) ℝ) i j) := by
  simp [singleParamConstraintMatrix_def, allOnesMatrix_apply]

/-- Cardinality-constrained QUBO optimality of $x \in \{0, 1\}^N$ on $\|y\|_1 = M$. -/
@[expose] def IsConstrainedQuboOptimal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (M : ℝ)
    (x : Fin N → ℝ) : Prop :=
  IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = M ∧
    ∀ y, IsBinaryVec y → ‖WithLp.toLp 1 y‖ = M →
      homQuboObjective A x ≤ homQuboObjective A y
lemma isConstrainedQuboOptimal_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (M : ℝ)
    (x : Fin N → ℝ) : IsConstrainedQuboOptimal A M x = (IsBinaryVec x ∧
      ‖WithLp.toLp 1 x‖ = M ∧ ∀ y, IsBinaryVec y →
        ‖WithLp.toLp 1 y‖ = M → homQuboObjective A x ≤ homQuboObjective A y) := rfl
@[simp, grind =]
lemma isConstrainedQuboOptimal_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (M : ℝ)
    (x : Fin N → ℝ) : IsConstrainedQuboOptimal A M x ↔ IsBinaryVec x ∧
      ‖WithLp.toLp 1 x‖ = M ∧ ∀ y, IsBinaryVec y →
        ‖WithLp.toLp 1 y‖ = M → homQuboObjective A x ≤ homQuboObjective A y := Iff.rfl

/-- Global maximization of $y \mapsto y^T A y$ over $\{0, 1\}^N$. -/
@[expose] def IsHomQuboMax {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : Prop :=
  IsBinaryVec x ∧
    ∀ y, IsBinaryVec y → homQuboObjective A y ≤ homQuboObjective A x
lemma isHomQuboMax_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    IsHomQuboMax A x = (IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → homQuboObjective A y ≤ homQuboObjective A x) := rfl
@[simp, grind =]
lemma isHomQuboMax_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    IsHomQuboMax A x ↔ IsBinaryVec x ∧
      ∀ y, IsBinaryVec y → homQuboObjective A y ≤ homQuboObjective A x := Iff.rfl

/-- Excess constraint objective $x^T C(\alpha) x - y^T C(\alpha) y$. -/
@[expose] def constraintViolationPenalty {N : ℕ} (M α : ℝ) (x y : Fin N → ℝ) : ℝ :=
  homQuboObjective (singleParamConstraintMatrix N M α) x -
    homQuboObjective (singleParamConstraintMatrix N M α) y
lemma constraintViolationPenalty_def {N : ℕ} (M α : ℝ) (x y : Fin N → ℝ) :
    constraintViolationPenalty M α x y = homQuboObjective (singleParamConstraintMatrix N M α) x -
      homQuboObjective (singleParamConstraintMatrix N M α) y := rfl
@[simp, grind =]
lemma constraintViolationPenalty_apply {N : ℕ} (M α : ℝ) (x y : Fin N → ℝ) :
    constraintViolationPenalty M α x y = homQuboObjective (singleParamConstraintMatrix N M α) x -
      homQuboObjective (singleParamConstraintMatrix N M α) y := rfl

/-- Sum of absolute matrix entries $\sum_{i, j} |A_{i j}|$. -/
@[expose] def absEntrySum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|
lemma absEntrySum_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    absEntrySum A = ∑ i, ∑ j, |A i j| := rfl
@[simp, grind =]
lemma absEntrySum_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    absEntrySum A = ∑ i, ∑ j, |A i j| := rfl

/-- Concrete $30 \times 30$ equicorrelated portfolio covariance matrix
$\Sigma = \frac{1}{10}(I_{30} + \frac{1}{10} J_{30})$. -/
@[expose] noncomputable def exampleCovariance30 : Matrix (Fin 30) (Fin 30) ℝ :=
  (10⁻¹ : ℝ) • ((1 : Matrix (Fin 30) (Fin 30) ℝ) + (10⁻¹ : ℝ) • allOnesMatrix 30)
lemma exampleCovariance30_def : exampleCovariance30 =
    (10⁻¹ : ℝ) • ((1 : Matrix (Fin 30) (Fin 30) ℝ) + (10⁻¹ : ℝ) • allOnesMatrix 30) := rfl
@[simp, grind =]
lemma exampleCovariance30_apply (i j : Fin 30) :
    exampleCovariance30 i j = 10⁻¹ * ((1 : Matrix (Fin 30) (Fin 30) ℝ) i j + 10⁻¹) := by
  simp only [exampleCovariance30_def, Matrix.smul_apply, Matrix.add_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one]

end Papers.arxiv_2101_02730
