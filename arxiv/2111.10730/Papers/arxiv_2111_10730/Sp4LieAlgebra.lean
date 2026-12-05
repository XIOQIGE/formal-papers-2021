module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Kazuyasu Shigemoto,
   Takuya Tsukioka, "Two Flows Kowalevski Top as the Full Genus Two Jacobi's Inversion Problem
   and Sp(4,$\mathbb{R}$) Lie Group Structure", arXiv:2111.10730 (v1),
   https://arxiv.org/abs/2111.10730, DOI: https://doi.org/10.1088/2399-6528/ac5161. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Lie Algebra $\mathfrak{sp}(4, \mathbb{R})$ and $\mathfrak{so}(3, 2)$ Isomorphism

This module formalizes Section 3.1 of Hayashi, Shigemoto, and Tsukioka (`arXiv:2111.10730v1`):

1. The $4 \times 4$ almost complex structure matrix $J$ of Eq. (3.3), its properties
   $J^{\mathsf{T}} = -J$ and $J^2 = -I_4$, and the canonical Lie subalgebra
   `sp4LieAlgebra := skewAdjointMatricesLieSubalgebra symplecticJ`, together with its Lie
   algebra isomorphism with Mathlib's block-form
   `skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ)`.
2. The ten basis matrices $I_1, \dots, I_{10}$ spanning $\mathfrak{sp}(4, \mathbb{R})$, the
   10-parameter matrix form of Eq. (3.11)–(3.12), linear independence, spanning, and
   `Module.finrank ℝ sp4LieAlgebra = 10`.
3. The explicit Lie algebra isomorphism $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$
   induced by the 5-dimensional exterior-square representation on
   $\Omega^\perp \subset \wedge^2 \mathbb{R}^4$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_10730

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Symplectic Matrix $J$ and Canonical Lie Subalgebra -/

/-- The $4 \times 4$ almost complex / symplectic structure matrix $J$ of Eq. (3.3). -/
def symplecticJ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 0 => -1
    | 2, 3 => 1
    | 3, 2 => -1
    | _, _ => 0

/-- Unapplied definitional equality for `symplecticJ`. -/
theorem symplecticJ_def :
    symplecticJ = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => -1
      | 2, 3 => 1
      | 3, 2 => -1
      | _, _ => 0 := by
  unfold symplecticJ; rfl

@[simp]
theorem symplecticJ_apply (i j : Fin 4) :
    symplecticJ i j = match i, j with
      | 0, 1 => 1
      | 1, 0 => -1
      | 2, 3 => 1
      | 3, 2 => -1
      | _, _ => 0 := by
  unfold symplecticJ; rfl

/-- The matrix $J$ is skew-symmetric: $J^{\mathsf{T}} = -J$. -/
theorem symplecticJ_transpose : symplecticJᵀ = -symplecticJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix $J$ satisfies $J^2 = -I_4$. -/
theorem symplecticJ_sq : symplecticJ * symplecticJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The Lie algebra $\mathfrak{sp}(4, \mathbb{R})$ of real $4 \times 4$ matrices skew-adjoint with
respect to `symplecticJ`. -/
abbrev sp4LieAlgebra : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  skewAdjointMatricesLieSubalgebra symplecticJ

/-- Membership in `sp4LieAlgebra` is characterized by $J A + A^{\mathsf{T}} J = 0$. -/
theorem mem_sp4LieAlgebra_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A ∈ sp4LieAlgebra ↔ symplecticJ * A + Aᵀ * symplecticJ = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero,
    add_comm]

/-- Index permutation identifying the block-diagonal $J$ on `Fin 4` with Mathlib's
`Matrix.J (Fin 2) ℝ` on `Fin 2 ⊕ Fin 2`. -/
def symplecticIndexEquiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun i := match i with
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inr 1
    | 3 => Sum.inl 1
  invFun x := match x with
    | Sum.inl 0 => 1
    | Sum.inl 1 => 3
    | Sum.inr 0 => 0
    | Sum.inr 1 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

/-- Reindexing `symplecticJ` along `symplecticIndexEquiv` yields Mathlib's `Matrix.J (Fin 2) ℝ`. -/
theorem reindexAlgEquiv_symplecticJ :
    Matrix.reindexAlgEquiv ℝ ℝ symplecticIndexEquiv symplecticJ = Matrix.J (Fin 2) ℝ := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.coe_reindexAlgEquiv, Matrix.J, symplecticIndexEquiv]

/-- Canonical Lie algebra isomorphism between `sp4LieAlgebra` and Mathlib's
`skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ)`. -/
def sp4LieAlgebraEquivMathlibJ :
    sp4LieAlgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ) :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose symplecticJ
    (Matrix.reindexAlgEquiv ℝ ℝ symplecticIndexEquiv) (fun _ ↦ rfl)).trans
    (LieEquiv.ofEq _ _ (by rw [reindexAlgEquiv_symplecticJ]))

/-! ### 2. Ten Basis Matrices $I_1, \dots, I_{10}$ -/

/-- Basis generator $I_1 = E_{0,1}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | _, _ => 0

/-- Basis generator $I_2 = E_{1,0}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | _, _ => 0

/-- Basis generator $I_3 = E_{0,0} - E_{1,1}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₃ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- Basis generator $I_4 = E_{0,2} - E_{3,1}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₄ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 2 => 1 | 3, 1 => -1 | _, _ => 0

/-- Basis generator $I_5 = E_{1,3} - E_{2,0}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₅ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 3 => 1 | 2, 0 => -1 | _, _ => 0

/-- Basis generator $I_6 = E_{0,3} + E_{2,1}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₆ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 3 => 1 | 2, 1 => 1 | _, _ => 0

/-- Basis generator $I_7 = E_{1,2} + E_{3,0}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₇ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 2 => 1 | 3, 0 => 1 | _, _ => 0

/-- Basis generator $I_8 = E_{2,3}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₈ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 2, 3 => 1 | _, _ => 0

/-- Basis generator $I_9 = E_{3,2}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₉ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 3, 2 => 1 | _, _ => 0

/-- Basis generator $I_{10} = E_{2,2} - E_{3,3}$ of $\mathfrak{sp}(4, \mathbb{R})$. -/
def sp4I₁₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0

@[simp]
theorem sp4I₁_apply (i j : Fin 4) :
    sp4I₁ i j = match i, j with | 0, 1 => 1 | _, _ => 0 := by
  unfold sp4I₁; rfl

@[simp]
theorem sp4I₂_apply (i j : Fin 4) :
    sp4I₂ i j = match i, j with | 1, 0 => 1 | _, _ => 0 := by
  unfold sp4I₂; rfl

@[simp]
theorem sp4I₃_apply (i j : Fin 4) :
    sp4I₃ i j = match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0 := by
  unfold sp4I₃; rfl

@[simp]
theorem sp4I₄_apply (i j : Fin 4) :
    sp4I₄ i j = match i, j with | 0, 2 => 1 | 3, 1 => -1 | _, _ => 0 := by
  unfold sp4I₄; rfl

@[simp]
theorem sp4I₅_apply (i j : Fin 4) :
    sp4I₅ i j = match i, j with | 1, 3 => 1 | 2, 0 => -1 | _, _ => 0 := by
  unfold sp4I₅; rfl

@[simp]
theorem sp4I₆_apply (i j : Fin 4) :
    sp4I₆ i j = match i, j with | 0, 3 => 1 | 2, 1 => 1 | _, _ => 0 := by
  unfold sp4I₆; rfl

@[simp]
theorem sp4I₇_apply (i j : Fin 4) :
    sp4I₇ i j = match i, j with | 1, 2 => 1 | 3, 0 => 1 | _, _ => 0 := by
  unfold sp4I₇; rfl

@[simp]
theorem sp4I₈_apply (i j : Fin 4) :
    sp4I₈ i j = match i, j with | 2, 3 => 1 | _, _ => 0 := by
  unfold sp4I₈; rfl

@[simp]
theorem sp4I₉_apply (i j : Fin 4) :
    sp4I₉ i j = match i, j with | 3, 2 => 1 | _, _ => 0 := by
  unfold sp4I₉; rfl

@[simp]
theorem sp4I₁₀_apply (i j : Fin 4) :
    sp4I₁₀ i j = match i, j with | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0 := by
  unfold sp4I₁₀; rfl

/-- Indexed family of the ten basis matrices $I_1, \dots, I_{10}$ of $\mathfrak{sp}(4, \mathbb{R})$.
-/
def sp4Gen (k : Fin 10) : Matrix (Fin 4) (Fin 4) ℝ :=
  match k with
  | 0 => sp4I₁
  | 1 => sp4I₂
  | 2 => sp4I₃
  | 3 => sp4I₄
  | 4 => sp4I₅
  | 5 => sp4I₆
  | 6 => sp4I₇
  | 7 => sp4I₈
  | 8 => sp4I₉
  | 9 => sp4I₁₀

/-- Unapplied definitional equality for `sp4Gen`. -/
theorem sp4Gen_def :
    sp4Gen = fun k : Fin 10 ↦ match k with
      | 0 => sp4I₁ | 1 => sp4I₂ | 2 => sp4I₃ | 3 => sp4I₄ | 4 => sp4I₅
      | 5 => sp4I₆ | 6 => sp4I₇ | 7 => sp4I₈ | 8 => sp4I₉ | 9 => sp4I₁₀ := by
  unfold sp4Gen; rfl

@[simp] theorem sp4Gen_zero : sp4Gen 0 = sp4I₁ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_one : sp4Gen 1 = sp4I₂ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_two : sp4Gen 2 = sp4I₃ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_three : sp4Gen 3 = sp4I₄ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_four : sp4Gen 4 = sp4I₅ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_five : sp4Gen 5 = sp4I₆ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_six : sp4Gen 6 = sp4I₇ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_seven : sp4Gen 7 = sp4I₈ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_eight : sp4Gen 8 = sp4I₉ := by unfold sp4Gen; rfl
@[simp] theorem sp4Gen_nine : sp4Gen 9 = sp4I₁₀ := by unfold sp4Gen; rfl

/-- Each generator `sp4Gen k` belongs to `sp4LieAlgebra`. -/
theorem sp4Gen_mem (k : Fin 10) : sp4Gen k ∈ sp4LieAlgebra := by
  rw [mem_sp4LieAlgebra_iff]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem sp4I₁_mem : sp4I₁ ∈ sp4LieAlgebra := sp4Gen_mem 0
theorem sp4I₂_mem : sp4I₂ ∈ sp4LieAlgebra := sp4Gen_mem 1
theorem sp4I₃_mem : sp4I₃ ∈ sp4LieAlgebra := sp4Gen_mem 2
theorem sp4I₄_mem : sp4I₄ ∈ sp4LieAlgebra := sp4Gen_mem 3
theorem sp4I₅_mem : sp4I₅ ∈ sp4LieAlgebra := sp4Gen_mem 4
theorem sp4I₆_mem : sp4I₆ ∈ sp4LieAlgebra := sp4Gen_mem 5
theorem sp4I₇_mem : sp4I₇ ∈ sp4LieAlgebra := sp4Gen_mem 6
theorem sp4I₈_mem : sp4I₈ ∈ sp4LieAlgebra := sp4Gen_mem 7
theorem sp4I₉_mem : sp4I₉ ∈ sp4LieAlgebra := sp4Gen_mem 8
theorem sp4I₁₀_mem : sp4I₁₀ ∈ sp4LieAlgebra := sp4Gen_mem 9

/-- The ten basis elements $I_1, \dots, I_{10}$ viewed as elements of `sp4LieAlgebra`. -/
def sp4BasisElement (k : Fin 10) : sp4LieAlgebra :=
  ⟨sp4Gen k, sp4Gen_mem k⟩

@[simp]
theorem coe_sp4BasisElement (k : Fin 10) :
    (sp4BasisElement k : Matrix (Fin 4) (Fin 4) ℝ) = sp4Gen k := by
  unfold sp4BasisElement; rfl

/-! ### 3. Coordinate Parameterization (Eqs. 3.11–3.12) and Ten-Dimensional Basis -/

/-- The general 10-parameter matrix $B_1$ of Eq. (3.11). -/
def sp4ParamMatrix (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a₁₁
    | 0, 1 => a₁₂
    | 0, 2 => a₁₃
    | 0, 3 => a₁₄
    | 1, 0 => a₂₁
    | 1, 1 => -a₁₁
    | 1, 2 => a₂₃
    | 1, 3 => a₂₄
    | 2, 0 => -a₂₄
    | 2, 1 => a₁₄
    | 2, 2 => a₃₃
    | 2, 3 => a₃₄
    | 3, 0 => a₂₃
    | 3, 1 => -a₁₃
    | 3, 2 => a₄₃
    | 3, 3 => -a₃₃

@[simp]
theorem sp4ParamMatrix_apply (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) (i j : Fin 4) :
    sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ i j =
      match i, j with
      | 0, 0 => a₁₁ | 0, 1 => a₁₂ | 0, 2 => a₁₃ | 0, 3 => a₁₄
      | 1, 0 => a₂₁ | 1, 1 => -a₁₁ | 1, 2 => a₂₃ | 1, 3 => a₂₄
      | 2, 0 => -a₂₄ | 2, 1 => a₁₄ | 2, 2 => a₃₃ | 2, 3 => a₃₄
      | 3, 0 => a₂₃ | 3, 1 => -a₁₃ | 3, 2 => a₄₃ | 3, 3 => -a₃₃ := by
  unfold sp4ParamMatrix; rfl

/-- Expansion of `sp4ParamMatrix` in the basis $I_1, \dots, I_{10}$ matching Eq. (3.12). -/
theorem sp4ParamMatrix_eq_sum (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ =
      a₁₁ • sp4I₃ + a₁₂ • sp4I₁ + a₁₃ • sp4I₄ + a₁₄ • sp4I₆ + a₂₁ • sp4I₂ +
      a₂₃ • sp4I₇ + a₂₄ • sp4I₅ + a₃₃ • sp4I₁₀ + a₃₄ • sp4I₈ + a₄₃ • sp4I₉ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every matrix of the form `sp4ParamMatrix` lies in `sp4LieAlgebra`. -/
theorem sp4ParamMatrix_mem (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ ∈ sp4LieAlgebra := by
  rw [sp4ParamMatrix_eq_sum]
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ sp4I₃_mem) (Submodule.smul_mem _ _ sp4I₁_mem))
    (Submodule.smul_mem _ _ sp4I₄_mem)) (Submodule.smul_mem _ _ sp4I₆_mem))
    (Submodule.smul_mem _ _ sp4I₂_mem)) (Submodule.smul_mem _ _ sp4I₇_mem))
    (Submodule.smul_mem _ _ sp4I₅_mem)) (Submodule.smul_mem _ _ sp4I₁₀_mem))
    (Submodule.smul_mem _ _ sp4I₈_mem)) (Submodule.smul_mem _ _ sp4I₉_mem)

/-- An element of `sp4LieAlgebra` parameterized by its ten independent matrix entries. -/
def sp4Param (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) : sp4LieAlgebra :=
  ⟨sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
    sp4ParamMatrix_mem a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃⟩

@[simp]
theorem coe_sp4Param (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    (sp4Param a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : Matrix (Fin 4) (Fin 4) ℝ) =
      sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ := by
  unfold sp4Param; rfl

/-- Any matrix $A \in \mathfrak{sp}(4, \mathbb{R})$ equals `sp4ParamMatrix` evaluated at its ten
independent entries. -/
theorem eq_sp4ParamMatrix_of_mem {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ sp4LieAlgebra) :
    A = sp4ParamMatrix (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 1 0)
      (A 1 2) (A 1 3) (A 2 2) (A 2 3) (A 3 2) := by
  rw [mem_sp4LieAlgebra_iff] at hA
  have h00 := congr_fun (congr_fun hA 1) 0
  have h02 := congr_fun (congr_fun hA 1) 2
  have h03 := congr_fun (congr_fun hA 1) 3
  have h12 := congr_fun (congr_fun hA 0) 2
  have h13 := congr_fun (congr_fun hA 0) 3
  have h22 := congr_fun (congr_fun hA 3) 2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fin.sum_univ_four, symplecticJ_apply] at h00 h02 h03 h12 h13 h22
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The 10-parameter parameterization `sp4ParamMatrix` is injective: `sp4ParamMatrix ... = 0`
implies all ten parameters vanish. -/
theorem sp4ParamMatrix_eq_zero_iff (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ : ℝ) :
    sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ = 0 ↔
      a₁₁ = 0 ∧ a₁₂ = 0 ∧ a₁₃ = 0 ∧ a₁₄ = 0 ∧ a₂₁ = 0 ∧
      a₂₃ = 0 ∧ a₂₄ = 0 ∧ a₃₃ = 0 ∧ a₃₄ = 0 ∧ a₄₃ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congr_fun (congr_fun h 0) 0
    · simpa using congr_fun (congr_fun h 0) 1
    · simpa using congr_fun (congr_fun h 0) 2
    · simpa using congr_fun (congr_fun h 0) 3
    · simpa using congr_fun (congr_fun h 1) 0
    · simpa using congr_fun (congr_fun h 1) 2
    · simpa using congr_fun (congr_fun h 1) 3
    · simpa using congr_fun (congr_fun h 2) 2
    · simpa using congr_fun (congr_fun h 2) 3
    · simpa using congr_fun (congr_fun h 3) 2
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Membership in `sp4LieAlgebra` is equivalent to admitting the 10-parameter representation of
Eq. (3.11). -/
theorem mem_sp4LieAlgebra_iff_exists_params (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A ∈ sp4LieAlgebra ↔
      ∃ a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
        A = sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃ := by
  constructor
  · intro hA
    exact ⟨A 0 0, A 0 1, A 0 2, A 0 3, A 1 0, A 1 2, A 1 3, A 2 2, A 2 3, A 3 2,
      eq_sp4ParamMatrix_of_mem hA⟩
  · rintro ⟨a₁₁, a₁₂, a₁₃, a₁₄, a₂₁, a₂₃, a₂₄, a₃₃, a₃₄, a₄₃, rfl⟩
    exact sp4ParamMatrix_mem a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃

/-- The ten basis elements `sp4BasisElement 0`, ..., `sp4BasisElement 9` are linearly independent
over `ℝ`. -/
theorem linearIndependent_sp4BasisElement : LinearIndependent ℝ sp4BasisElement := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmat : (∑ k : Fin 10, c k • sp4Gen k) = 0 := by
    simpa [sp4BasisElement] using congr_arg Subtype.val hc
  have h01 : c 0 = 0 := by
    have := congr_fun (congr_fun hmat 0) 1
    simpa [Fin.sum_univ_eight, Fin.sum_univ_succ] using this
  have h10 : c 1 = 0 := by
    have := congr_fun (congr_fun hmat 1) 0
    simpa [Fin.sum_univ_succ] using this
  have h00 : c 2 = 0 := by
    have := congr_fun (congr_fun hmat 0) 0
    simpa [Fin.sum_univ_succ] using this
  have h02 : c 3 = 0 := by
    have := congr_fun (congr_fun hmat 0) 2
    simpa [Fin.sum_univ_succ] using this
  have h13 : c 4 = 0 := by
    have := congr_fun (congr_fun hmat 1) 3
    simpa [Fin.sum_univ_succ] using this
  have h03 : c 5 = 0 := by
    have := congr_fun (congr_fun hmat 0) 3
    simpa [Fin.sum_univ_succ] using this
  have h12 : c 6 = 0 := by
    have := congr_fun (congr_fun hmat 1) 2
    simpa [Fin.sum_univ_succ] using this
  have h23 : c 7 = 0 := by
    have := congr_fun (congr_fun hmat 2) 3
    simpa [Fin.sum_univ_succ] using this
  have h32 : c 8 = 0 := by
    have := congr_fun (congr_fun hmat 3) 2
    simpa [Fin.sum_univ_succ] using this
  have h22 : c 9 = 0 := by
    have := congr_fun (congr_fun hmat 2) 2
    simpa [Fin.sum_univ_succ] using this
  intro k
  fin_cases k <;> assumption

/-- The ten basis elements $I_1, \dots, I_{10}$ span `sp4LieAlgebra`. -/
theorem span_sp4BasisElement_eq_top :
    Submodule.span ℝ (Set.range sp4BasisElement) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hA : (x : Matrix (Fin 4) (Fin 4) ℝ) =
      sp4ParamMatrix (x.1 0 0) (x.1 0 1) (x.1 0 2) (x.1 0 3) (x.1 1 0)
        (x.1 1 2) (x.1 1 3) (x.1 2 2) (x.1 2 3) (x.1 3 2) :=
    eq_sp4ParamMatrix_of_mem x.2
  have hx : x =
      x.1 0 0 • sp4BasisElement 2 + x.1 0 1 • sp4BasisElement 0 +
      x.1 0 2 • sp4BasisElement 3 + x.1 0 3 • sp4BasisElement 5 +
      x.1 1 0 • sp4BasisElement 1 + x.1 1 2 • sp4BasisElement 6 +
      x.1 1 3 • sp4BasisElement 4 + x.1 2 2 • sp4BasisElement 9 +
      x.1 2 3 • sp4BasisElement 7 + x.1 3 2 • sp4BasisElement 8 := by
    ext i j
    have hij := congr_fun (congr_fun (hA.trans (sp4ParamMatrix_eq_sum _ _ _ _ _ _ _ _ _ _)) i) j
    simpa [sp4BasisElement] using hij
  rw [hx]
  have hmem (k : Fin 10) (r : ℝ) : r • sp4BasisElement k ∈
      Submodule.span ℝ (Set.range sp4BasisElement) :=
    Submodule.smul_mem _ r (Submodule.subset_span ⟨k, rfl⟩)
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (hmem 2 _) (hmem 0 _)) (hmem 3 _)) (hmem 5 _)) (hmem 1 _))
    (hmem 6 _)) (hmem 4 _)) (hmem 9 _)) (hmem 7 _)) (hmem 8 _)

/-- The 10-element `Module.Basis` of `sp4LieAlgebra` formed by $I_1, \dots, I_{10}$. -/
noncomputable def sp4ModuleBasis : Module.Basis (Fin 10) ℝ sp4LieAlgebra :=
  Module.Basis.mk linearIndependent_sp4BasisElement (le_of_eq span_sp4BasisElement_eq_top.symm)

@[simp]
theorem sp4ModuleBasis_apply (k : Fin 10) : sp4ModuleBasis k = sp4BasisElement k := by
  simp [sp4ModuleBasis]

/-- The Lie algebra $\mathfrak{sp}(4, \mathbb{R})$ is 10-dimensional over $\mathbb{R}$. -/
theorem finrank_sp4LieAlgebra : Module.finrank ℝ sp4LieAlgebra = 10 := by
  rw [Module.finrank_eq_card_basis sp4ModuleBasis, Fintype.card_fin]

/-! ### 4. Lie Algebra Isomorphism $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$ -/

/-- The Lorentzian metric $\eta = \mathrm{diag}(1, 1, 1, -1, -1)$ of signature $(3, 2)$. -/
def eta32 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1, -1]

/-- Unapplied definitional equality for `eta32`. -/
theorem eta32_def : eta32 = Matrix.diagonal ![1, 1, 1, -1, -1] := by
  simp [eta32]

@[simp]
theorem eta32_apply (i j : Fin 5) :
    eta32 i j = Matrix.diagonal (![1, 1, 1, -1, -1] : Fin 5 → ℝ) i j := by
  simp [eta32]

/-- The Lie algebra $\mathfrak{so}(3, 2)$ of real $5 \times 5$ matrices skew-adjoint with respect
to `eta32`. -/
abbrev so32LieAlgebra : LieSubalgebra ℝ (Matrix (Fin 5) (Fin 5) ℝ) :=
  skewAdjointMatricesLieSubalgebra eta32

/-- Membership in `so32LieAlgebra` is characterized by $\eta X + X^{\mathsf{T}} \eta = 0$. -/
theorem mem_so32LieAlgebra_iff (X : Matrix (Fin 5) (Fin 5) ℝ) :
    X ∈ so32LieAlgebra ↔ eta32 * X + Xᵀ * eta32 = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero,
    add_comm]

/-- The 5-dimensional exterior-square representation $\mathfrak{sp}(4, \mathbb{R}) \to
\mathfrak{so}(3, 2)$ acting on the $\omega$-orthogonal complement $\Omega^\perp \subset
\wedge^2 \mathbb{R}^4$. -/
noncomputable def sp4ToSo32Matrix (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let a₁₁ := A 0 0
  let a₁₂ := A 0 1
  let a₁₃ := A 0 2
  let a₁₄ := A 0 3
  let a₂₁ := A 1 0
  let a₂₃ := A 1 2
  let a₂₄ := A 1 3
  let a₃₃ := A 2 2
  let a₃₄ := A 2 3
  let a₄₃ := A 3 2
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -(a₁₄ - a₂₃)
    | 0, 2 => a₁₃ + a₂₄
    | 0, 3 => a₁₄ + a₂₃
    | 0, 4 => -(a₁₃ - a₂₄)
    | 1, 0 => a₁₄ - a₂₃
    | 1, 1 => 0
    | 1, 2 => -(a₁₂ + a₄₃ - a₂₁ - a₃₄) / 2
    | 1, 3 => a₁₁ + a₃₃
    | 1, 4 => (a₁₂ + a₃₄ + a₂₁ + a₄₃) / 2
    | 2, 0 => -(a₁₃ + a₂₄)
    | 2, 1 => (a₁₂ + a₄₃ - a₂₁ - a₃₄) / 2
    | 2, 2 => 0
    | 2, 3 => -(a₁₂ - a₄₃ + a₂₁ - a₃₄) / 2
    | 2, 4 => a₁₁ - a₃₃
    | 3, 0 => a₁₄ + a₂₃
    | 3, 1 => a₁₁ + a₃₃
    | 3, 2 => -(a₁₂ - a₃₄ + a₂₁ - a₄₃) / 2
    | 3, 3 => 0
    | 3, 4 => (a₁₂ + a₃₄ - a₂₁ - a₄₃) / 2
    | 4, 0 => -(a₁₃ - a₂₄)
    | 4, 1 => (a₁₂ + a₄₃ + a₂₁ + a₃₄) / 2
    | 4, 2 => a₁₁ - a₃₃
    | 4, 3 => -(a₁₂ - a₄₃ - a₂₁ + a₃₄) / 2
    | 4, 4 => 0

/-- Inverse map $\mathfrak{so}(3, 2) \to \mathfrak{sp}(4, \mathbb{R})$ recovering the ten
symplectic parameters from a $5 \times 5$ Lorentzian skew-adjoint matrix. -/
noncomputable def so32ToSp4Matrix (X : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  sp4ParamMatrix
    ((X 3 1 + X 4 2) / 2)
    ((X 4 1 + X 2 1 - X 3 2 - X 4 3) / 2)
    ((X 0 2 - X 0 4) / 2)
    ((X 3 0 + X 1 0) / 2)
    ((X 4 1 - X 2 1 - X 3 2 + X 4 3) / 2)
    ((X 3 0 - X 1 0) / 2)
    ((X 0 2 + X 0 4) / 2)
    ((X 3 1 - X 4 2) / 2)
    ((X 4 1 - X 2 1 + X 3 2 - X 4 3) / 2)
    ((X 4 1 + X 2 1 + X 3 2 + X 4 3) / 2)

/-- The image of any matrix under `sp4ToSo32Matrix` lies in `so32LieAlgebra`. -/
theorem sp4ToSo32Matrix_mem (A : Matrix (Fin 4) (Fin 4) ℝ) :
    sp4ToSo32Matrix A ∈ so32LieAlgebra := by
  rw [mem_so32LieAlgebra_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp4ToSo32Matrix, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- The image of any matrix under `so32ToSp4Matrix` lies in `sp4LieAlgebra`. -/
theorem so32ToSp4Matrix_mem (X : Matrix (Fin 5) (Fin 5) ℝ) :
    so32ToSp4Matrix X ∈ sp4LieAlgebra :=
  sp4ParamMatrix_mem _ _ _ _ _ _ _ _ _ _

/-- `sp4ToSo32Matrix` is linear over `ℝ`. -/
theorem sp4ToSo32Matrix_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    sp4ToSo32Matrix (A + B) = sp4ToSo32Matrix A + sp4ToSo32Matrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sp4ToSo32Matrix] <;> ring

/-- `sp4ToSo32Matrix` respects scalar multiplication over `ℝ`. -/
theorem sp4ToSo32Matrix_smul (r : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    sp4ToSo32Matrix (r • A) = r • sp4ToSo32Matrix A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sp4ToSo32Matrix] <;> ring

private theorem sp4ToSo32Matrix_bracket_row0 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃
    b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃ : ℝ) (j : Fin 5) :
    sp4ToSo32Matrix ⁅sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
      sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃⁆ 0 j =
    ⁅sp4ToSo32Matrix (sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃),
      sp4ToSo32Matrix (sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃)⁆ 0 j := by
  fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, sp4ToSo32Matrix, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

private theorem sp4ToSo32Matrix_bracket_row1 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃
    b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃ : ℝ) (j : Fin 5) :
    sp4ToSo32Matrix ⁅sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
      sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃⁆ 1 j =
    ⁅sp4ToSo32Matrix (sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃),
      sp4ToSo32Matrix (sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃)⁆ 1 j := by
  fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, sp4ToSo32Matrix, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

private theorem sp4ToSo32Matrix_bracket_row2 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃
    b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃ : ℝ) (j : Fin 5) :
    sp4ToSo32Matrix ⁅sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
      sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃⁆ 2 j =
    ⁅sp4ToSo32Matrix (sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃),
      sp4ToSo32Matrix (sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃)⁆ 2 j := by
  fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, sp4ToSo32Matrix, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

private theorem sp4ToSo32Matrix_bracket_row3 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃
    b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃ : ℝ) (j : Fin 5) :
    sp4ToSo32Matrix ⁅sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
      sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃⁆ 3 j =
    ⁅sp4ToSo32Matrix (sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃),
      sp4ToSo32Matrix (sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃)⁆ 3 j := by
  fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, sp4ToSo32Matrix, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

private theorem sp4ToSo32Matrix_bracket_row4 (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃
    b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃ : ℝ) (j : Fin 5) :
    sp4ToSo32Matrix ⁅sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃,
      sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃⁆ 4 j =
    ⁅sp4ToSo32Matrix (sp4ParamMatrix a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₃ a₂₄ a₃₃ a₃₄ a₄₃),
      sp4ToSo32Matrix (sp4ParamMatrix b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₃ b₂₄ b₃₃ b₃₄ b₄₃)⁆ 4 j := by
  fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, sp4ToSo32Matrix, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

/-- `sp4ToSo32Matrix` preserves the Lie bracket on `sp4LieAlgebra`. -/
theorem sp4ToSo32Matrix_bracket {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ sp4LieAlgebra) (hB : B ∈ sp4LieAlgebra) :
    sp4ToSo32Matrix ⁅A, B⁆ = ⁅sp4ToSo32Matrix A, sp4ToSo32Matrix B⁆ := by
  rw [eq_sp4ParamMatrix_of_mem hA, eq_sp4ParamMatrix_of_mem hB]
  ext i j
  fin_cases i
  · exact sp4ToSo32Matrix_bracket_row0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j
  · exact sp4ToSo32Matrix_bracket_row1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j
  · exact sp4ToSo32Matrix_bracket_row2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j
  · exact sp4ToSo32Matrix_bracket_row3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j
  · exact sp4ToSo32Matrix_bracket_row4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j

/-- Left inverse property `so32ToSp4Matrix (sp4ToSo32Matrix A) = A` on `sp4LieAlgebra`. -/
theorem so32ToSp4Matrix_sp4ToSo32Matrix {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ sp4LieAlgebra) :
    so32ToSp4Matrix (sp4ToSo32Matrix A) = A := by
  rw [eq_sp4ParamMatrix_of_mem hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so32ToSp4Matrix, sp4ToSo32Matrix] <;> ring

/-- Right inverse property `sp4ToSo32Matrix (so32ToSp4Matrix X) = X` on `so32LieAlgebra`. -/
theorem sp4ToSo32Matrix_so32ToSp4Matrix {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : X ∈ so32LieAlgebra) :
    sp4ToSo32Matrix (so32ToSp4Matrix X) = X := by
  rw [mem_so32LieAlgebra_iff] at hX
  have h00 := congr_fun (congr_fun hX 0) 0
  have h11 := congr_fun (congr_fun hX 1) 1
  have h22 := congr_fun (congr_fun hX 2) 2
  have h33 := congr_fun (congr_fun hX 3) 3
  have h44 := congr_fun (congr_fun hX 4) 4
  have h01 := congr_fun (congr_fun hX 0) 1
  have h02 := congr_fun (congr_fun hX 0) 2
  have h03 := congr_fun (congr_fun hX 0) 3
  have h04 := congr_fun (congr_fun hX 0) 4
  have h12 := congr_fun (congr_fun hX 1) 2
  have h13 := congr_fun (congr_fun hX 1) 3
  have h14 := congr_fun (congr_fun hX 1) 4
  have h23 := congr_fun (congr_fun hX 2) 3
  have h24 := congr_fun (congr_fun hX 2) 4
  have h34 := congr_fun (congr_fun hX 3) 4
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fin.sum_univ_five, eta32_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.vecHead, Matrix.vecTail]
    at h00 h11 h22 h33 h44 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  norm_num at h00 h11 h22 h33 h44 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so32ToSp4Matrix, sp4ToSo32Matrix] <;> linarith

/-- Explicit Lie algebra isomorphism $\mathfrak{sp}(4, \mathbb{R}) \simeq \mathfrak{so}(3, 2)$. -/
noncomputable def sp4LieEquivSo32 : sp4LieAlgebra ≃ₗ⁅ℝ⁆ so32LieAlgebra where
  toFun A := ⟨sp4ToSo32Matrix A.1, sp4ToSo32Matrix_mem A.1⟩
  invFun X := ⟨so32ToSp4Matrix X.1, so32ToSp4Matrix_mem X.1⟩
  left_inv A := Subtype.ext (so32ToSp4Matrix_sp4ToSo32Matrix A.2)
  right_inv X := Subtype.ext (sp4ToSo32Matrix_so32ToSp4Matrix X.2)
  map_add' A B := Subtype.ext (sp4ToSo32Matrix_add A.1 B.1)
  map_smul' r A := Subtype.ext (sp4ToSo32Matrix_smul r A.1)
  map_lie' {A B} := Subtype.ext (sp4ToSo32Matrix_bracket A.2 B.2)

@[simp]
theorem coe_sp4LieEquivSo32_apply (A : sp4LieAlgebra) :
    (sp4LieEquivSo32 A : Matrix (Fin 5) (Fin 5) ℝ) = sp4ToSo32Matrix A.1 := by
  unfold sp4LieEquivSo32; rfl

@[simp]
theorem coe_sp4LieEquivSo32_symm_apply (X : so32LieAlgebra) :
    (sp4LieEquivSo32.symm X : Matrix (Fin 4) (Fin 4) ℝ) = so32ToSp4Matrix X.1 := by
  unfold sp4LieEquivSo32; rfl

end Papers.arxiv_2111_10730
