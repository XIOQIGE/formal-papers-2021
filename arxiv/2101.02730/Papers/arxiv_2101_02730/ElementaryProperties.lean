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

public import Papers.arxiv_2101_02730.Defs

import Mathlib.Tactic.FinCases

/-!
# Elementary Properties of Quadratic Unconstrained Binary Optimization Models

Formalization under standard Lean axioms of the foundational QUBO properties, positive-semidefinite
and positive-definite unconstrained minima, matrix symmetrization and triangular normal forms,
Hermitian real-spectrum compatibility, the diagonal single-matrix reduction, the affine Ising spin
transformation, and canonical $\ell^1$/$\ell^2$ norm bridges (`l2Norm_sq_eq_l1Norm_of_isBinaryVec`)
on $\{0, 1\}^N$ from Sections 1–2 and the opening of Section 3 of Clark Alexander, *An Optimal
Constraint for QUBO Models* (`arXiv:2101.02730v1`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_02730

/-! ### 1. QUBO Objective and Binary Optimality -/

section QuboObjective

/-- `quboObjective A B x` agrees with `Optimization.Qubo.quboObj A B 0 x`. -/
theorem quboObjective_eq_quboObj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    quboObjective A B x = Optimization.Qubo.quboObj A B 0 x := rfl

/-- When $B = 0$, `quboObjective A 0 x` reduces to $x^T A x$. -/
theorem quboObjective_zero_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    quboObjective A 0 x = x ⬝ᵥ A *ᵥ x := by
  rw [quboObjective_apply, zero_dotProduct, add_zero]

/-- Evaluating `quboObjective A B` at `0` yields `0`. -/
theorem quboObjective_zero_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) :
    quboObjective A B 0 = 0 := by
  rw [quboObjective_apply, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, add_zero]

/-- `homQuboObjective A x` is the specialization of `quboObjective A B x` to $B = 0$. -/
theorem homQuboObjective_eq_quboObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective A x = quboObjective A 0 x := by
  rw [homQuboObjective_apply, quboObjective_zero_right]

/-- `homQuboObjective A x` agrees with `Optimization.Qubo.quboObj A 0 0 x`. -/
theorem homQuboObjective_eq_quboObj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective A x = Optimization.Qubo.quboObj A 0 0 x :=
  homQuboObjective_eq_quboObjective A x

/-- Evaluating `homQuboObjective A` at `0` yields `0`. -/
theorem homQuboObjective_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    homQuboObjective A 0 = 0 := by
  rw [homQuboObjective_apply, Matrix.mulVec_zero, dotProduct_zero]

/-- Evaluating `homQuboObjective` on the zero matrix yields `0`. -/
theorem homQuboObjective_zero_matrix {N : ℕ} (x : Fin N → ℝ) :
    homQuboObjective 0 x = 0 := by
  rw [homQuboObjective_apply, Matrix.zero_mulVec, dotProduct_zero]

/-- Additivity of `homQuboObjective`: $x^T (A_1 + A_2) x = x^T A_1 x + x^T A_2 x$. -/
theorem homQuboObjective_add {N : ℕ} (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (A₁ + A₂) x = homQuboObjective A₁ x + homQuboObjective A₂ x := by
  rw [homQuboObjective_def, homQuboObjective_def, homQuboObjective_def,
    Matrix.add_mulVec, dotProduct_add]

/-- Subtraction of matrices in `homQuboObjective`: $x^T (A_1 - A_2) x = x^T A_1 x - x^T A_2 x$. -/
theorem homQuboObjective_sub {N : ℕ} (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (A₁ - A₂) x = homQuboObjective A₁ x - homQuboObjective A₂ x := by
  rw [homQuboObjective_def, homQuboObjective_def, homQuboObjective_def,
    Matrix.sub_mulVec, dotProduct_sub]

/-- Scalar homogeneity of `homQuboObjective` in the matrix argument: $x^T (c A) x = c (x^T A x)$. -/
theorem homQuboObjective_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (c • A) x = c * homQuboObjective A x := by
  rw [homQuboObjective_def, homQuboObjective_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Quadratic scaling of `homQuboObjective`: $(c x)^T A (c x) = c^2 (x^T A x)$. -/
theorem homQuboObjective_smul_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (x : Fin N → ℝ) :
    homQuboObjective A (c • x) = c ^ 2 * homQuboObjective A x := by
  rw [homQuboObjective_def, homQuboObjective_def, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- `IsQuboOptimal A B x` is equivalent to `Optimization.Qubo.IsQUBOMinSol A B 0 x`. -/
theorem isQuboOptimal_iff_isQUBOMinSol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    IsQuboOptimal A B x ↔ Optimization.Qubo.IsQUBOMinSol A B 0 x := by
  rw [isQuboOptimal_iff, Optimization.Qubo.isQUBOMinSol_def]
  simp only [Optimization.Qubo.quboObj_apply, add_zero]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ imp_congr Iff.rfl Iff.rfl)

/-- Every optimal QUBO vector is binary. -/
theorem IsQuboOptimal.isBinaryVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B x : Fin N → ℝ}
    (h : IsQuboOptimal A B x) : IsBinaryVec x := h.1

/-- An optimal QUBO vector achieves objective value at most that of any binary vector. -/
theorem IsQuboOptimal.le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {B x y : Fin N → ℝ}
    (h : IsQuboOptimal A B x) (hy : IsBinaryVec y) :
    quboObjective A B x ≤ quboObjective A B y := h.2 y hy

/-- Every QUBO instance $(A, B)$ on $\{0, 1\}^N$ admits at least one global binary minimizer. -/
theorem exists_isQuboOptimal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) :
    ∃ x, IsQuboOptimal A B x := by
  have hfin : Set.Finite {x : Fin N → ℝ | IsBinaryVec x} := finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, isBinaryVec_zero⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (quboObjective A B) hne
  exact ⟨x, hfin.mem_toFinset.mp hx,
    fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

/-- `IsHomQuboOptimal A x` coincides with `IsQuboOptimal A 0 x`. -/
theorem isHomQuboOptimal_iff_isQuboOptimal_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    IsHomQuboOptimal A x ↔ IsQuboOptimal A 0 x := by
  simp_rw [isHomQuboOptimal_iff, isQuboOptimal_iff, homQuboObjective_eq_quboObjective]

/-- `IsHomQuboOptimal A x` is equivalent to `Optimization.Qubo.IsQUBOMinSol A 0 0 x`. -/
theorem isHomQuboOptimal_iff_isQUBOMinSol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    IsHomQuboOptimal A x ↔ Optimization.Qubo.IsQUBOMinSol A 0 0 x := by
  rw [isHomQuboOptimal_iff, Optimization.Qubo.isQUBOMinSol_def]
  simp only [homQuboObjective_apply, Optimization.Qubo.quboObj_apply, zero_dotProduct, add_zero]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ imp_congr Iff.rfl Iff.rfl)

/-- Every optimal homogeneous QUBO vector is binary. -/
theorem IsHomQuboOptimal.isBinaryVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ}
    (h : IsHomQuboOptimal A x) : IsBinaryVec x := h.1

/-- An optimal homogeneous QUBO vector achieves objective value at most any binary vector. -/
theorem IsHomQuboOptimal.le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (h : IsHomQuboOptimal A x) (hy : IsBinaryVec y) :
    homQuboObjective A x ≤ homQuboObjective A y :=
  ((isHomQuboOptimal_iff A x).mp h).2 y hy

/-- Every homogeneous QUBO matrix $A \in \mathbb{R}^{N \times N}$ admits a global minimizer. -/
theorem exists_isHomQuboOptimal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ x, IsHomQuboOptimal A x := by
  obtain ⟨x, hx⟩ := exists_isQuboOptimal A 0
  exact ⟨x, (isHomQuboOptimal_iff_isQuboOptimal_zero A x).mpr hx⟩

end QuboObjective

/-! ### 2. Positive-Semidefinite and Positive-Definite Unconstrained Minima -/

section PosDefMinima

/-- If $A$ is positive semidefinite, then $x^T A x \ge 0$ for all $x \in \mathbb{R}^N$. -/
theorem homQuboObjective_nonneg_of_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) (x : Fin N → ℝ) :
    0 ≤ homQuboObjective A x :=
  hA.dotProduct_mulVec_nonneg x

/-- For positive-semidefinite $A$, `0` minimizes $x^T A x$ over $\{0, 1\}^N$. -/
theorem isHomQuboOptimal_zero_of_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) :
    IsHomQuboOptimal A 0 := by
  refine (isHomQuboOptimal_iff A 0).mpr ⟨isBinaryVec_zero, fun y _ ↦ ?_⟩
  rw [homQuboObjective_zero]
  exact homQuboObjective_nonneg_of_posSemidef hA y

/-- If $A$ is positive definite, then $x^T A x > 0$ for every nonzero $x \in \mathbb{R}^N$. -/
theorem homQuboObjective_pos_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < homQuboObjective A x :=
  hA.dotProduct_mulVec_pos hx

/-- For positive-definite $A$, `0` is the unique global minimizer of $x^T A x$ on $\{0, 1\}^N$. -/
theorem isHomQuboOptimal_iff_eq_zero_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (x : Fin N → ℝ) :
    IsHomQuboOptimal A x ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    have hpos : 0 < homQuboObjective A x := homQuboObjective_pos_of_posDef hA hne
    have hle : homQuboObjective A x ≤ homQuboObjective A 0 := hx.le isBinaryVec_zero
    rw [homQuboObjective_zero] at hle
    linarith
  · rintro rfl
    exact isHomQuboOptimal_zero_of_posSemidef hA.posSemidef

end PosDefMinima

/-! ### 3. Symmetrization $(A + A^T) / 2$, Triangular Forms, and Hermitian Structure -/

section Symmetrization

/-- The symmetrized matrix $\frac{1}{2}(A + A^T)$ is always symmetric. -/
theorem isSymm_symmetrizeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (symmetrizeMatrix A).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp only [Matrix.transpose_apply, symmetrizeMatrix_apply]
  ring

/-- Symmetrizing an already symmetric matrix returns it unchanged. -/
theorem symmetrizeMatrix_eq_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    symmetrizeMatrix A = A := by
  rw [symmetrizeMatrix_def, hA.eq, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Matrix symmetrization is idempotent. -/
@[simp]
theorem symmetrizeMatrix_idem {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    symmetrizeMatrix (symmetrizeMatrix A) = symmetrizeMatrix A :=
  symmetrizeMatrix_eq_self (isSymm_symmetrizeMatrix A)

/-- Symmetrization preserves the trace: $\mathrm{tr}(\frac{1}{2}(A + A^T)) = \mathrm{tr}(A)$. -/
@[simp]
theorem trace_symmetrizeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (symmetrizeMatrix A).trace = A.trace := by
  rw [symmetrizeMatrix_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
    smul_eq_mul]
  ring

/-- Replacing $A$ by $\frac{1}{2}(A + A^T)$ preserves $x^T A x$ identically on $\mathbb{R}^N$. -/
theorem homQuboObjective_symmetrizeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    homQuboObjective (symmetrizeMatrix A) x = homQuboObjective A x := by
  have htr : x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [homQuboObjective_def, homQuboObjective_def, symmetrizeMatrix_def, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.add_mulVec, dotProduct_add, htr, smul_eq_mul]
  ring

/-- Replacing $A$ by $\frac{1}{2}(A + A^T)$ preserves $x^T A x + B \cdot x$. -/
theorem quboObjective_symmetrizeMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B x : Fin N → ℝ) :
    quboObjective (symmetrizeMatrix A) B x = quboObjective A B x := by
  rw [quboObjective_def, quboObjective_def, ← homQuboObjective_def,
    homQuboObjective_symmetrizeMatrix, homQuboObjective_def]

/-- Replacing $A$ by $\frac{1}{2}(A + A^T)$ preserves global QUBO minimizers of $(A, B)$. -/
theorem isQuboOptimal_symmetrizeMatrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B x : Fin N → ℝ) :
    IsQuboOptimal (symmetrizeMatrix A) B x ↔ IsQuboOptimal A B x := by
  simp_rw [isQuboOptimal_iff, quboObjective_symmetrizeMatrix]

/-- Replacing $A$ by $\frac{1}{2}(A + A^T)$ preserves global homogeneous QUBO minimizers. -/
theorem isHomQuboOptimal_symmetrizeMatrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    IsHomQuboOptimal (symmetrizeMatrix A) x ↔ IsHomQuboOptimal A x := by
  simp_rw [isHomQuboOptimal_iff, homQuboObjective_symmetrizeMatrix]

/-- Upper-triangular normal form doubling strictly upper entries and zeroing lower entries. -/
@[expose] def toUpperTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i < j then 2 * A i j else if i = j then A i i else 0

lemma toUpperTriangular_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    toUpperTriangular A =
      Matrix.of fun i j ↦ if i < j then 2 * A i j else if i = j then A i i else 0 := rfl

@[simp, grind =]
lemma toUpperTriangular_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    toUpperTriangular A i j = if i < j then 2 * A i j else if i = j then A i i else 0 := rfl

/-- `toUpperTriangular A` vanishes strictly below the main diagonal (`j < i`). -/
theorem toUpperTriangular_eq_zero_of_gt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {i j : Fin N} (hij : j < i) :
    toUpperTriangular A i j = 0 := by
  simp only [toUpperTriangular_apply, not_lt.mpr hij.le, hij.ne', ↓reduceIte]

/-- Lower-triangular normal form doubling strictly lower entries and zeroing upper entries. -/
@[expose] def toLowerTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j < i then 2 * A i j else if i = j then A i i else 0

lemma toLowerTriangular_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    toLowerTriangular A =
      Matrix.of fun i j ↦ if j < i then 2 * A i j else if i = j then A i i else 0 := rfl

@[simp, grind =]
lemma toLowerTriangular_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    toLowerTriangular A i j = if j < i then 2 * A i j else if i = j then A i i else 0 := rfl

/-- `toLowerTriangular A` vanishes strictly above the main diagonal (`i < j`). -/
theorem toLowerTriangular_eq_zero_of_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {i j : Fin N} (hij : i < j) :
    toLowerTriangular A i j = 0 := by
  simp only [toLowerTriangular_apply, not_lt.mpr hij.le, hij.ne, ↓reduceIte]

/-- Symmetrizing the upper-triangular normal form of a symmetric matrix $A$ recovers $A$. -/
theorem symmetrizeMatrix_toUpperTriangular {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) :
    symmetrizeMatrix (toUpperTriangular A) = A := by
  ext i j
  simp only [symmetrizeMatrix_apply, toUpperTriangular_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij, not_lt.mpr hij.le, hij.ne', ↓reduceIte]; ring
  · simp only [lt_irrefl, ↓reduceIte]; ring
  · have hsym : A j i = A i j := hA.apply i j
    simp only [hji, not_lt.mpr hji.le, hji.ne', ↓reduceIte, hsym]; ring

/-- Symmetrizing the lower-triangular normal form of a symmetric matrix $A$ recovers $A$. -/
theorem symmetrizeMatrix_toLowerTriangular {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) :
    symmetrizeMatrix (toLowerTriangular A) = A := by
  ext i j
  simp only [symmetrizeMatrix_apply, toLowerTriangular_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hsym : A j i = A i j := hA.apply i j
    simp only [hij, not_lt.mpr hij.le, hij.ne, ↓reduceIte, hsym]; ring
  · simp only [lt_irrefl, ↓reduceIte]; ring
  · simp only [hji, not_lt.mpr hji.le, hji.ne, ↓reduceIte]; ring

/-- For symmetric $A$, `toUpperTriangular A` defines the same quadratic form $x^T A x$. -/
theorem homQuboObjective_toUpperTriangular {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (x : Fin N → ℝ) :
    homQuboObjective (toUpperTriangular A) x = homQuboObjective A x := by
  rw [← homQuboObjective_symmetrizeMatrix, symmetrizeMatrix_toUpperTriangular hA]

/-- For symmetric $A$, `toLowerTriangular A` defines the same quadratic form $x^T A x$. -/
theorem homQuboObjective_toLowerTriangular {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (x : Fin N → ℝ) :
    homQuboObjective (toLowerTriangular A) x = homQuboObjective A x := by
  rw [← homQuboObjective_symmetrizeMatrix, symmetrizeMatrix_toLowerTriangular hA]

/-- `toUpperTriangular` preserves the matrix trace. -/
@[simp]
theorem trace_toUpperTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (toUpperTriangular A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, toUpperTriangular_apply]

/-- `toLowerTriangular` preserves the matrix trace. -/
@[simp]
theorem trace_toLowerTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (toLowerTriangular A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, toLowerTriangular_apply]

/-- Every real symmetric matrix $A \in \mathbb{R}^{N \times N}$ is Hermitian (`A.IsHermitian`),
ensuring real eigenvalues (`Matrix.IsHermitian.eigenvalues`) via the spectral theorem. -/
theorem isHermitian_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

end Symmetrization

/-! ### 4. Single-Matrix Diagonal Reduction $A + \mathrm{diag}(B)$ -/

section SingleMatrixReduction

/-- Diagonal entries of $\tilde{A} = A + \mathrm{diag}(B)$ equal $A_{i,i} + B_i$. -/
theorem reducedMatrix_diag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) (i : Fin N) :
    reducedMatrix A B i i = A i i + B i := by
  simp [reducedMatrix_apply]

/-- Off-diagonal entries (`i ≠ j`) of $\tilde{A} = A + \mathrm{diag}(B)$ coincide with $A_{i,j}$. -/
theorem reducedMatrix_offDiag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    reducedMatrix A B i j = A i j := by
  simp [reducedMatrix_apply, Matrix.diagonal_apply_ne B hij]

/-- If $A$ is symmetric, then $\tilde{A} = A + \mathrm{diag}(B)$ is symmetric. -/
theorem isSymm_reducedMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (B : Fin N → ℝ) :
    (reducedMatrix A B).IsSymm :=
  hA.add (Matrix.isSymm_diagonal B)

/-- The trace of $\tilde{A} = A + \mathrm{diag}(B)$ equals $\mathrm{tr}(A) + \sum_i B_i$. -/
theorem trace_reducedMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) :
    (reducedMatrix A B).trace = A.trace + ∑ i, B i := by
  rw [reducedMatrix_def, Matrix.trace_add, Matrix.trace_diagonal]

/-- On any binary vector $x \in \{0, 1\}^N$, $B \cdot x = x^T \mathrm{diag}(B) x$. -/
theorem dotProduct_eq_homQuboObjective_diagonal_of_isBinaryVec {N : ℕ}
    (B : Fin N → ℝ) {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    B ⬝ᵥ x = homQuboObjective (Matrix.diagonal B) x := by
  rw [homQuboObjective_def]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    B i * x i = B i * (x i ^ 2) := by rw [hx.sq_eq i]
    _ = x i * (B i * x i) := by ring

/-- **Single-Matrix QUBO Reduction**: for $x \in \{0, 1\}^N$,
$x^T A x + B \cdot x = x^T (A + \mathrm{diag}(B)) x$. -/
theorem quboObjective_eq_homQuboObjective_reducedMatrix {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (B : Fin N → ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    quboObjective A B x = homQuboObjective (reducedMatrix A B) x := by
  rw [quboObjective_def, dotProduct_eq_homQuboObjective_diagonal_of_isBinaryVec B hx,
    reducedMatrix_def, homQuboObjective_add, ← homQuboObjective_def]

/-- Minimizing $x^T A x + B \cdot x$ over $\{0, 1\}^N$ is equivalent to minimizing $x^T \tilde{A} x$
over $\{0, 1\}^N$ for $\tilde{A} = A + \mathrm{diag}(B)$. -/
theorem isQuboOptimal_iff_isHomQuboOptimal_reducedMatrix {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (B x : Fin N → ℝ) :
    IsQuboOptimal A B x ↔ IsHomQuboOptimal (reducedMatrix A B) x := by
  rw [isQuboOptimal_iff, isHomQuboOptimal_iff]
  refine and_congr_right fun hx ↦ forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [quboObjective_eq_homQuboObjective_reducedMatrix A B hx,
    quboObjective_eq_homQuboObjective_reducedMatrix A B hy]

/-- Nontrivial `Fin 2` witness that $\tilde{A} = A + \mathrm{diag}(B)$ need not remain traceless
when $A$ is symmetric and traceless. -/
theorem exists_traceless_symm_reducedMatrix_trace_ne_zero :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ),
      (A.IsSymm ∧ A.trace = 0) ∧ (reducedMatrix A B).trace ≠ 0 := by
  refine ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1, ![(1 : ℝ), 0], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [Matrix.trace]
  · rw [trace_reducedMatrix]; norm_num [Matrix.trace, Fin.sum_univ_two]

end SingleMatrixReduction

/-! ### 5. Ising Spin Transformation $z_i = 2 x_i - 1$ -/

section IsingTransformation

@[simp]
theorem ofIsingSpin_toIsingSpin {N : ℕ} (x : Fin N → ℝ) :
    ofIsingSpin (toIsingSpin x) = x := by
  ext i; simp only [ofIsingSpin_apply, toIsingSpin_apply]; ring

@[simp]
theorem toIsingSpin_ofIsingSpin {N : ℕ} (z : Fin N → ℝ) :
    toIsingSpin (ofIsingSpin z) = z := by
  ext i; simp only [toIsingSpin_apply, ofIsingSpin_apply]; ring

/-- `toIsingSpin x = 2x - 1` is the negation of `Optimization.Qubo.binaryToIsing x = 1 - 2x`. -/
theorem toIsingSpin_eq_neg_binaryToIsing {N : ℕ} (x : Fin N → ℝ) :
    toIsingSpin x = -Optimization.Qubo.binaryToIsing x := by
  ext i; simp only [toIsingSpin_apply, Pi.neg_apply, Optimization.Qubo.binaryToIsing_apply]; ring

/-- `toIsingSpin x` lies in $\{-1, 1\}^N$ if and only if $x$ lies in $\{0, 1\}^N$. -/
theorem isIsingSpinVec_toIsingSpin_iff {N : ℕ} (x : Fin N → ℝ) :
    Optimization.Qubo.IsIsingSpinVec (toIsingSpin x) ↔ IsBinaryVec x := by
  rw [Optimization.Qubo.isIsingSpinVec_iff, isBinaryVec_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [toIsingSpin_apply]
  constructor
  · rintro (h1 | hm1) <;> [right; left] <;> linarith
  · rintro (h0 | h1) <;> [right; left] <;> linarith

/-- `ofIsingSpin z` lies in $\{0, 1\}^N$ if and only if $z$ lies in $\{-1, 1\}^N$. -/
theorem isBinaryVec_ofIsingSpin_iff {N : ℕ} (z : Fin N → ℝ) :
    IsBinaryVec (ofIsingSpin z) ↔ Optimization.Qubo.IsIsingSpinVec z := by
  rw [← isIsingSpinVec_toIsingSpin_iff, toIsingSpin_ofIsingSpin]

/-- If $A$ is symmetric, then its Ising coupling matrix $J = \frac{1}{4} A$ is symmetric. -/
theorem isSymm_isingCouplingMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (isingCouplingMatrix A).IsSymm :=
  hA.smul (4⁻¹ : ℝ)

/-- When $A$ is symmetric, the Ising field vector simplifies to $C = \frac{1}{2} A \mathbf{1}$. -/
theorem isingOffsetVec_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    isingOffsetVec A = (2⁻¹ : ℝ) • (A *ᵥ 1) := by
  rw [isingOffsetVec_def, hA.eq, ← two_smul ℝ (A *ᵥ 1), smul_smul]
  norm_num

/-- Substituting $x = (z + \mathbf{1}) / 2$ expands $x^T A x$ into
$z^T J z + C \cdot z + \mathrm{const}$ with $J = \frac{1}{4} A$,
$C = \frac{1}{4}(A \mathbf{1} + A^T \mathbf{1})$, and
$\mathrm{const} = \frac{1}{4}(\mathbf{1}^T A \mathbf{1})$. -/
theorem homQuboObjective_ofIsingSpin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    homQuboObjective A (ofIsingSpin z) =
      homQuboObjective (isingCouplingMatrix A) z +
        isingOffsetVec A ⬝ᵥ z + isingConstOffset A := by
  have hz : ofIsingSpin z = (2⁻¹ : ℝ) • (z + 1) := by
    ext i; simp only [ofIsingSpin_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
      smul_eq_mul]; ring
  have h1Az : (1 : Fin N → ℝ) ⬝ᵥ A *ᵥ z = (Aᵀ *ᵥ 1) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hzA1 : z ⬝ᵥ A *ᵥ 1 = (A *ᵥ 1) ⬝ᵥ z := dotProduct_comm z (A *ᵥ 1)
  rw [hz, homQuboObjective_smul_vec, homQuboObjective_def, homQuboObjective_def,
    isingCouplingMatrix_def, isingOffsetVec_def, isingConstOffset_def,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, add_dotProduct,
    h1Az, hzA1, smul_eq_mul, smul_eq_mul]
  ring

/-- **QUBO-to-Ising Objective Identity**: setting $z = 2 x - \mathbf{1}$ yields
$x^T A x = z^T J z + C \cdot z + \mathrm{const}$ with $J = \frac{1}{4} A$. -/
theorem homQuboObjective_eq_ising_form {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective A x =
      homQuboObjective (isingCouplingMatrix A) (toIsingSpin x) +
        isingOffsetVec A ⬝ᵥ toIsingSpin x + isingConstOffset A := by
  simpa only [ofIsingSpin_toIsingSpin] using homQuboObjective_ofIsingSpin A (toIsingSpin x)

/-- Equivalence between homogeneous QUBO minimization on $\{0, 1\}^N$ and Ising Hamiltonian
minimization of $z^T J z + C \cdot z$ on $\{-1, 1\}^N$. -/
theorem isHomQuboOptimal_ofIsingSpin_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    IsHomQuboOptimal A (ofIsingSpin z) ↔
      Optimization.Qubo.IsIsingSpinVec z ∧
        ∀ w, Optimization.Qubo.IsIsingSpinVec w →
          homQuboObjective (isingCouplingMatrix A) z + isingOffsetVec A ⬝ᵥ z ≤
            homQuboObjective (isingCouplingMatrix A) w + isingOffsetVec A ⬝ᵥ w := by
  rw [isHomQuboOptimal_iff, isBinaryVec_ofIsingSpin_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h y hy ↦ ?_⟩
  · have hle := h (ofIsingSpin w) ((isBinaryVec_ofIsingSpin_iff w).mpr hw)
    rw [homQuboObjective_ofIsingSpin, homQuboObjective_ofIsingSpin] at hle
    linarith
  · have hle := h (toIsingSpin y) ((isIsingSpinVec_toIsingSpin_iff y).mpr hy)
    rw [homQuboObjective_ofIsingSpin, homQuboObjective_eq_ising_form A y]
    linarith

end IsingTransformation

/-! ### 6. Canonical `PiLp 1` and `EuclideanSpace` Norm Bridges on $\{0, 1\}^N$ -/

section BinaryNorms

/-- On any binary vector $x \in \{0, 1\}^N$, $\|x\|_1 = \sum_i x_i$. -/
theorem l1Norm_eq_sum_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    ‖WithLp.toLp 1 x‖ = ∑ i, x i := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hx.nonneg i)

/-- On any binary vector $x \in \{0, 1\}^N$, $\|x\|_2^2 = \sum_i x_i$. -/
theorem l2Norm_sq_eq_sum_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))‖ ^ 2 = ∑ i, x i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ hx.sq_eq i

/-- On any binary vector $x \in \{0, 1\}^N$, $\|x\|_2^2 = \|x\|_1$. -/
theorem l2Norm_sq_eq_l1Norm_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))‖ ^ 2 = ‖WithLp.toLp 1 x‖ := by
  rw [l2Norm_sq_eq_sum_of_isBinaryVec hx, l1Norm_eq_sum_of_isBinaryVec hx]

/-- For a binary vector $x \in \{0, 1\}^N$, $\|x\|_1$ counts the coordinates equal to `1`. -/
theorem l1Norm_eq_card_filter_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    ‖WithLp.toLp 1 x‖ = ((Finset.univ.filter fun i ↦ x i = 1).card : ℝ) := by
  rw [l1Norm_eq_sum_of_isBinaryVec hx, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The $\ell^1$ norm of any binary vector $x \in \{0, 1\}^N$ is a natural number $k \le N$. -/
theorem exists_nat_le_l1Norm_eq_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    ∃ k ≤ N, ‖WithLp.toLp 1 x‖ = (k : ℝ) := by
  refine ⟨(Finset.univ.filter fun i ↦ x i = 1).card, ?_, l1Norm_eq_card_filter_of_isBinaryVec hx⟩
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- `firstMVec N M` is a binary vector for all $N, M \in \mathbb{N}$. -/
theorem isBinaryVec_firstMVec (N M : ℕ) :
    IsBinaryVec (firstMVec N M) :=
  (isBinaryVec_iff _).mpr fun i ↦ by
    simp only [firstMVec_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- When $M \le N$, the $\ell^1$ norm of `firstMVec N M` equals $M$. -/
theorem l1Norm_firstMVec {N M : ℕ} (hM : M ≤ N) :
    ‖WithLp.toLp 1 (firstMVec N M)‖ = (M : ℝ) := by
  rw [l1Norm_eq_card_filter_of_isBinaryVec (isBinaryVec_firstMVec N M)]
  norm_cast
  have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
      (Finset.univ.filter fun i : Fin N ↦ firstMVec N M i = 1) = Finset.range M := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range, firstMVec_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not]
    exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hM⟩, hk, rfl⟩⟩
  have hcard := congrArg Finset.card hmap
  rwa [Finset.card_map, Finset.card_range] at hcard

/-- A binary vector $x \in \{0, 1\}^N$ with $\|x\|_1 = M$ exists if and only if $M \le N$. -/
theorem exists_isBinaryVec_l1Norm_eq_nat_iff {N M : ℕ} :
    (∃ x : Fin N → ℝ, IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ)) ↔ M ≤ N := by
  constructor
  · rintro ⟨x, hx, hnorm⟩
    obtain ⟨k, hk, hxk⟩ := exists_nat_le_l1Norm_eq_of_isBinaryVec hx
    have hkm : k = M := by exact_mod_cast hxk.symm.trans hnorm
    exact hkm ▸ hk
  · exact fun hM ↦ ⟨firstMVec N M, isBinaryVec_firstMVec N M, l1Norm_firstMVec hM⟩

end BinaryNorms

end Papers.arxiv_2101_02730
