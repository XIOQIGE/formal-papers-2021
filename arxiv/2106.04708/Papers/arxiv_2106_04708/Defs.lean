module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc P. Truong, Erik Skau, Derek Desantis,
   Boian Alexandrov, "Boolean Matrix Factorization via Nonnegative Auxiliary Optimization",
   arXiv:2106.04708 (v1), https://arxiv.org/abs/2106.04708, DOI:
   https://doi.org/10.1109/ACCESS.2021.3107189. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BinaryRank
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Matrix.Normed

/-!
# Boolean Matrix Factorization and Nonnegative Auxiliary Optimization

This file formalizes the problem formulations and exact-solution equivalence theorems from
Section 1 and Section 3.1 of Duc P. Truong, Erik Skau, Derek Desantis, and Boian Alexandrov,
*Boolean Matrix Factorization via Nonnegative Auxiliary Optimization* (`arXiv:2106.04708v1`),
verified under standard Lean axioms.

Boolean matrices $\mathbb{B}^{m \times n}$ ($\mathbb{B} = \{0, 1\} \subset \mathbb{R}$) are
represented via the canonical predicate `Matrix.IsZeroOne`, and entrywise nonnegative matrices
$\mathbb{R}_+^{m \times n}$ are represented via `Matrix.IsEntrywiseNonneg`.

## Main declarations

- `Papers.arxiv_2106_04708.boolToRealMatrix`: embedding of a `Bool`-valued matrix into
  $\mathbb{B}^{m \times n} \subset \mathbb{R}^{m \times n}$.
- `Papers.arxiv_2106_04708.matrixSupport`: the support $\{(i, j) \mid X_{ij} = 1\}$ of a matrix.
- `Papers.arxiv_2106_04708.booleanMatrixMul`: the Boolean matrix product
  $(W \otimes_B H)_{ij} = \bigvee_{l=1}^k (W_{il} \land H_{lj})$ in $\{0, 1\} \subset \mathbb{R}$.
- `Papers.arxiv_2106_04708.IsBMFFeasible`: feasibility predicate for Boolean matrix
  factorization.
- `Papers.arxiv_2106_04708.bmfObjective`: Frobenius-norm objective $\|X - W \otimes_B H\|_F$
  of Boolean matrix factorization.
- `Papers.arxiv_2106_04708.IsExactBMFSolution`: exact decomposition solution $(W, H)$ of the BMF
  problem satisfying $W \in \mathbb{B}^{m \times \kappa}$, $H \in \mathbb{B}^{\kappa \times n}$,
  and $X = W \otimes_B H$.
- `Papers.arxiv_2106_04708.IsAuxiliaryFeasible`: auxiliary matrix constraints
  $1 \le Y_{ij} \le k$ if $X_{ij} = 1$ and $Y_{ij} = 0$ if $X_{ij} = 0$.
- `Papers.arxiv_2106_04708.IsNAOFeasible`: full feasibility predicate for $(Y, W, H)$ in the
  nonnegative auxiliary optimization problem.
- `Papers.arxiv_2106_04708.naoObjective`: Frobenius-norm objective $\|Y - W H\|_F$ of the
  nonnegative auxiliary optimization problem.
- `Papers.arxiv_2106_04708.IsExactNAOSolution`: exact decomposition solution $(Y, W, H)$
  satisfying the NAO constraints and $Y = W H$.
- `Papers.arxiv_2106_04708.thresholdMatrix`: the entrywise Booleanization operator
  $\hat{C}^\delta$ with threshold $\delta$.
- `Papers.arxiv_2106_04708.isExactNAOSolution_mul_of_isExactBMFSolution` and
  `Papers.arxiv_2106_04708.exists_isExactNAOSolution_of_isExactBMFSolution`: every exact BMF
  solution $(W, H)$ yields an exact NAO solution $(Y, W, H)$ with
  $Y = W H \in \mathbb{R}_+^{m \times n}$.
- `Papers.arxiv_2106_04708.isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution`:
  Booleanizing an exact NAO solution $(Y, W, H)$ at threshold $\delta = 0$ yields an exact BMF
  solution $(\hat{W}, \hat{H})$ with $X = \hat{W} \otimes_B \hat{H}$.
- `Papers.arxiv_2106_04708.exists_isExactBMFSolution_iff_exists_isExactNAOSolution`: equivalence
  between the existence of an exact rank-$k$ BMF decomposition and an exact rank-$k$ NAO
  decomposition.

## Source correspondence

- Equation `\label{boolean_nmf}` (`main_text.tex:33-42`): `booleanMatrixMul`, `bmfObjective`,
  `IsBMFFeasible`, `IsExactBMFSolution`.
- Equation `\label{prob:NAO}` (`main_text.tex:49-59`): `IsAuxiliaryFeasible`, `IsNAOFeasible`,
  `naoObjective`, `IsExactNAOSolution`.
- Equation `\label{eqn:Booleanization}` (`main_text.tex:62-70`): `thresholdMatrix`.
- Theorem 1 (`\label{theorem:bmf to mc}`, `main_text.tex:76-96`):
  `isEntrywiseNonneg_of_isZeroOne`, `mul_apply_eq_zero_of_isExactBMFSolution`,
  `one_le_and_le_card_mul_apply_of_isExactBMFSolution`,
  `isExactNAOSolution_mul_of_isExactBMFSolution`,
  `exists_isExactNAOSolution_of_isExactBMFSolution`.
- Theorem 2 (`\label{theorem:mc to bmf}`, `main_text.tex:100-130`):
  `booleanMatrixMul_thresholdMatrix_zero_apply`,
  `apply_eq_of_isExactNAOSolution`,
  `isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution`,
  `exists_isExactBMFSolution_iff_exists_isExactNAOSolution`.
-/

public section

namespace Papers.arxiv_2106_04708

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

variable {m n κ : Type*}

/-! ### Boolean and nonnegative matrix bridges -/

/-- Embedding of a `Bool`-valued matrix into
$\mathbb{B}^{m \times n} \subset \mathbb{R}^{m \times n}$, mapping `false` to `0` and `true`
to `1`. -/
def boolToRealMatrix (B : Matrix m n Bool) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if B i j then 1 else 0

theorem boolToRealMatrix_def (B : Matrix m n Bool) :
    boolToRealMatrix B = Matrix.of fun i j ↦ if B i j then 1 else 0 := by
  rfl

@[simp]
theorem boolToRealMatrix_apply (B : Matrix m n Bool) (i : m) (j : n) :
    boolToRealMatrix B i j = if B i j then 1 else 0 := by
  rfl

/-- Every embedded `Bool` matrix is a `{0, 1}`-matrix (`Matrix.IsZeroOne`). -/
theorem isZeroOne_boolToRealMatrix (B : Matrix m n Bool) :
    (boolToRealMatrix B).IsZeroOne := by
  intro i j
  rw [boolToRealMatrix_apply]
  by_cases h : B i j <;> simp [h]

/-- The support $\mathrm{support}(X) = \{(i, j) \mid X_{ij} = 1\}$ of a matrix $X$. -/
def matrixSupport (X : Matrix m n ℝ) : Set (m × n) :=
  {p | X p.1 p.2 = 1}

theorem matrixSupport_def (X : Matrix m n ℝ) :
    matrixSupport X = {p | X p.1 p.2 = 1} := by
  rfl

@[simp]
theorem mem_matrixSupport_iff (X : Matrix m n ℝ) (p : m × n) :
    p ∈ matrixSupport X ↔ X p.1 p.2 = 1 :=
  Iff.rfl

/-- Every `{0, 1}`-matrix over `ℝ` is entrywise nonnegative
($A \in \mathbb{B}^{m \times n} \Rightarrow A \in \mathbb{R}_+^{m \times n}$). -/
theorem isEntrywiseNonneg_of_isZeroOne {A : Matrix m n ℝ} (hA : A.IsZeroOne) :
    A.IsEntrywiseNonneg :=
  fun i j ↦ hA.nonneg i j

/-- For a `{0, 1}`-matrix `A`, an entry is strictly positive if and only if it equals `1`. -/
theorem isZeroOne_apply_pos_iff_eq_one {A : Matrix m n ℝ} (hA : A.IsZeroOne)
    (i : m) (j : n) : 0 < A i j ↔ A i j = 1 := by
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a `{0, 1}`-matrix `A`, an entry is not in the support if and only if it equals `0`. -/
theorem not_mem_matrixSupport_iff_of_isZeroOne {A : Matrix m n ℝ} (hA : A.IsZeroOne)
    (i : m) (j : n) : (i, j) ∉ matrixSupport A ↔ A i j = 0 := by
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A real matrix `A` is Boolean (`Matrix.IsZeroOne`) if and only if every entry satisfies
$A_{ij}^2 - A_{ij} = 0$. -/
theorem isZeroOne_iff_sq_sub_self_eq_zero (A : Matrix m n ℝ) :
    A.IsZeroOne ↔ ∀ i j, A i j ^ 2 - A i j = 0 := by
  constructor
  · intro hA i j
    rcases hA i j with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro h i j
    have hfac : A i j * (A i j - 1) = 0 := by
      calc
        A i j * (A i j - 1) = A i j ^ 2 - A i j := by ring
        _ = 0 := h i j
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)

/-! ### Boolean matrix product and BMF optimization problem -/

/-- The Boolean matrix product
$(W \otimes_B H)_{ij} = \bigvee_{l \in \kappa} (W_{il} \land H_{lj})$, taking value `1` when there
exists an index `l` with $W_{il} = 1$ and $H_{lj} = 1$, and `0` otherwise. -/
noncomputable def booleanMatrixMul (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Matrix m n ℝ := by
  classical exact Matrix.of fun i j ↦ if ∃ l : κ, W i l = 1 ∧ H l j = 1 then 1 else 0

theorem booleanMatrixMul_def (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    booleanMatrixMul W H =
      (by classical exact Matrix.of fun i j ↦ if ∃ l : κ, W i l = 1 ∧ H l j = 1 then 1 else 0) := by
  rfl

theorem booleanMatrixMul_apply (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (j : n)
    [Decidable (∃ l : κ, W i l = 1 ∧ H l j = 1)] :
    booleanMatrixMul W H i j = if ∃ l : κ, W i l = 1 ∧ H l j = 1 then 1 else 0 := by
  classical
  dsimp [booleanMatrixMul]
  split_ifs <;> simp

/-- The Boolean matrix product of any two matrices is a `{0, 1}`-matrix. -/
theorem isZeroOne_booleanMatrixMul (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    (booleanMatrixMul W H).IsZeroOne := by
  classical
  intro i j
  rw [booleanMatrixMul_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp]
theorem booleanMatrixMul_apply_eq_one_iff (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (j : n) :
    booleanMatrixMul W H i j = 1 ↔ ∃ l : κ, W i l = 1 ∧ H l j = 1 := by
  classical
  rw [booleanMatrixMul_apply]
  split_ifs with h <;> simp [h]

@[simp]
theorem booleanMatrixMul_apply_eq_zero_iff (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) (i : m) (j : n) :
    booleanMatrixMul W H i j = 0 ↔ ∀ l : κ, ¬(W i l = 1 ∧ H l j = 1) := by
  classical
  rw [booleanMatrixMul_apply]
  split_ifs with h
  · simp [h]
  · simp only [true_iff]
    intro l hl
    exact h ⟨l, hl⟩

/-- On embedded `Bool` matrices, `booleanMatrixMul` agrees with the Boolean disjunction-conjunction
$\bigvee_l (W_{il} \land H_{lj})$. -/
theorem booleanMatrixMul_boolToRealMatrix [Fintype κ] (W : Matrix m κ Bool) (H : Matrix κ n Bool) :
    booleanMatrixMul (boolToRealMatrix W) (boolToRealMatrix H) =
      boolToRealMatrix (Matrix.of fun i j ↦ decide (∃ l : κ, W i l = true ∧ H l j = true)) := by
  classical
  ext i j
  have heq :
      (∃ l : κ, (if W i l = true then (1 : ℝ) else 0) = 1 ∧
        (if H l j = true then (1 : ℝ) else 0) = 1) ↔
        ∃ l : κ, W i l = true ∧ H l j = true := by
    refine exists_congr fun l ↦ ?_
    by_cases hW : W i l <;> by_cases hH : H l j <;> simp [hW, hH]
  rw [booleanMatrixMul_apply, boolToRealMatrix_apply]
  simp only [boolToRealMatrix_apply, Matrix.of_apply, heq, decide_eq_true_eq]

/-- The transpose of a Boolean matrix product satisfies $(W \otimes_B H)^T = H^T \otimes_B W^T$. -/
theorem booleanMatrixMul_transpose (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    (booleanMatrixMul W H)ᵀ = booleanMatrixMul Hᵀ Wᵀ := by
  ext i j
  rw [transpose_apply]
  by_cases h : ∃ l : κ, W j l = 1 ∧ H l i = 1
  · have h' : ∃ l : κ, Hᵀ i l = 1 ∧ Wᵀ l j = 1 := by
      obtain ⟨l, hW, hH⟩ := h
      exact ⟨l, hH, hW⟩
    rw [(booleanMatrixMul_apply_eq_one_iff W H j i).mpr h,
      (booleanMatrixMul_apply_eq_one_iff Hᵀ Wᵀ i j).mpr h']
  · have h' : ∀ l : κ, ¬(Hᵀ i l = 1 ∧ Wᵀ l j = 1) := by
      intro l ⟨hH, hW⟩
      exact h ⟨l, hW, hH⟩
    have h0 : ∀ l : κ, ¬(W j l = 1 ∧ H l i = 1) := fun l hl ↦ h ⟨l, hl⟩
    rw [(booleanMatrixMul_apply_eq_zero_iff W H j i).mpr h0,
      (booleanMatrixMul_apply_eq_zero_iff Hᵀ Wᵀ i j).mpr h']

/-- Multiplying any `{0, 1}`-matrix on the right by the identity matrix under the Boolean product
recovers the matrix unchanged. -/
theorem booleanMatrixMul_one [DecidableEq n] {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    booleanMatrixMul X (1 : Matrix n n ℝ) = X := by
  ext i j
  rcases hX i j with h0 | h1
  · rw [h0, booleanMatrixMul_apply_eq_zero_iff]
    intro l ⟨hXl, h1l⟩
    by_cases hlj : l = j
    · subst hlj; simp [h0] at hXl
    · simp [one_apply_ne hlj] at h1l
  · rw [h1, booleanMatrixMul_apply_eq_one_iff]
    exact ⟨j, h1, one_apply_eq j⟩

/-- Multiplying any `{0, 1}`-matrix on the left by the identity matrix under the Boolean product
recovers the matrix unchanged. -/
theorem one_booleanMatrixMul [DecidableEq m] {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    booleanMatrixMul (1 : Matrix m m ℝ) X = X := by
  ext i j
  rcases hX i j with h0 | h1
  · rw [h0, booleanMatrixMul_apply_eq_zero_iff]
    intro l ⟨h1l, hXl⟩
    by_cases hil : i = l
    · subst hil; simp [h0] at hXl
    · simp [one_apply_ne hil] at h1l
  · rw [h1, booleanMatrixMul_apply_eq_one_iff]
    exact ⟨i, one_apply_eq i, h1⟩

/-- Feasibility predicate for Boolean matrix factorization: both factor matrices
$W \in \mathbb{B}^{m \times \kappa}$ and $H \in \mathbb{B}^{\kappa \times n}$ are
`{0, 1}`-matrices. -/
def IsBMFFeasible (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Prop :=
  W.IsZeroOne ∧ H.IsZeroOne

theorem isBMFFeasible_def (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsBMFFeasible W H ↔ W.IsZeroOne ∧ H.IsZeroOne :=
  Iff.rfl

@[simp]
theorem isBMFFeasible_iff (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsBMFFeasible W H ↔ W.IsZeroOne ∧ H.IsZeroOne :=
  Iff.rfl

/-- Frobenius-norm objective $\|X - W \otimes_B H\|_F$ of Boolean matrix factorization. -/
noncomputable def bmfObjective [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : ℝ :=
  ‖X - booleanMatrixMul W H‖

theorem bmfObjective_def [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    bmfObjective X W H = ‖X - booleanMatrixMul W H‖ := by
  rfl

/-- The BMF objective $\|X - W \otimes_B H\|_F$ is always nonnegative. -/
theorem bmfObjective_nonneg [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    0 ≤ bmfObjective X W H :=
  norm_nonneg _

/-- Exact Boolean matrix factorization decomposition $(W, H)$ of $X$:
$W \in \mathbb{B}^{m \times \kappa}$, $H \in \mathbb{B}^{\kappa \times n}$, and
$X = W \otimes_B H$. -/
def IsExactBMFSolution (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Prop :=
  IsBMFFeasible W H ∧ X = booleanMatrixMul W H

theorem isExactBMFSolution_def (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactBMFSolution X W H ↔ IsBMFFeasible W H ∧ X = booleanMatrixMul W H :=
  Iff.rfl

@[simp]
theorem isExactBMFSolution_iff {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} :
    IsExactBMFSolution X W H ↔ IsBMFFeasible W H ∧ X = booleanMatrixMul W H :=
  Iff.rfl

/-- Any matrix `X` admitting an exact BMF decomposition is itself a `{0, 1}`-matrix. -/
theorem isZeroOne_of_isExactBMFSolution {X : Matrix m n ℝ} {W : Matrix m κ ℝ}
    {H : Matrix κ n ℝ} (h : IsExactBMFSolution X W H) :
    X.IsZeroOne := by
  rw [h.2]
  exact isZeroOne_booleanMatrixMul W H

/-- A pair $(W, H)$ is an exact BMF solution if and only if it is BMF-feasible and achieves
zero Frobenius objective $\|X - W \otimes_B H\|_F = 0$. -/
theorem isExactBMFSolution_iff_bmfObjective_eq_zero [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactBMFSolution X W H ↔ IsBMFFeasible W H ∧ bmfObjective X W H = 0 := by
  rw [isExactBMFSolution_def, bmfObjective_def, norm_eq_zero, sub_eq_zero]

/-- Any exact BMF solution globally minimizes `bmfObjective` over all pairs $(W', H')$. -/
theorem bmfObjective_le_of_isExactBMFSolution [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactBMFSolution X W H) {κ' : Type*} (W' : Matrix m κ' ℝ) (H' : Matrix κ' n ℝ) :
    bmfObjective X W H ≤ bmfObjective X W' H' := by
  have h0 : bmfObjective X W H = 0 :=
    ((isExactBMFSolution_iff_bmfObjective_eq_zero X W H).mp h).2
  rw [h0]
  exact bmfObjective_nonneg X W' H'

/-! ### Nonnegative auxiliary optimization problem and thresholding -/

/-- Auxiliary matrix constraints relative to $X$ and upper bound $k$:
$1 \le Y_{ij} \le k$ whenever $X_{ij} = 1$, and $Y_{ij} = 0$ whenever $X_{ij} = 0$. -/
def IsAuxiliaryFeasible (X : Matrix m n ℝ) (k : ℝ) (Y : Matrix m n ℝ) : Prop :=
  (∀ i j, X i j = 1 → 1 ≤ Y i j ∧ Y i j ≤ k) ∧
    (∀ i j, X i j = 0 → Y i j = 0)

theorem isAuxiliaryFeasible_def (X : Matrix m n ℝ) (k : ℝ) (Y : Matrix m n ℝ) :
    IsAuxiliaryFeasible X k Y ↔
      (∀ i j, X i j = 1 → 1 ≤ Y i j ∧ Y i j ≤ k) ∧
        (∀ i j, X i j = 0 → Y i j = 0) :=
  Iff.rfl

@[simp]
theorem isAuxiliaryFeasible_iff {X : Matrix m n ℝ} {k : ℝ} {Y : Matrix m n ℝ} :
    IsAuxiliaryFeasible X k Y ↔
      (∀ i j, X i j = 1 → 1 ≤ Y i j ∧ Y i j ≤ k) ∧
        (∀ i j, X i j = 0 → Y i j = 0) :=
  Iff.rfl

/-- For a `{0, 1}`-matrix `X`, any matrix `Y` satisfying `IsAuxiliaryFeasible X k Y` is
automatically entrywise nonnegative. -/
theorem isEntrywiseNonneg_of_isAuxiliaryFeasible {X Y : Matrix m n ℝ} {k : ℝ}
    (hX : X.IsZeroOne) (hY : IsAuxiliaryFeasible X k Y) :
    Y.IsEntrywiseNonneg := by
  intro i j
  rcases hX i j with h0 | h1
  · rw [hY.2 i j h0]
  · exact le_trans zero_le_one (hY.1 i j h1).1

/-- Full feasibility predicate for $(Y, W, H)$ in nonnegative auxiliary optimization (NAO / BANMF):
`Y` satisfies the auxiliary bounds with $k = |\kappa|$ and both `W` and `H` are entrywise
nonnegative. -/
def IsNAOFeasible [Fintype κ] (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Prop :=
  IsAuxiliaryFeasible X (Fintype.card κ) Y ∧ W.IsEntrywiseNonneg ∧ H.IsEntrywiseNonneg

theorem isNAOFeasible_def [Fintype κ] (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsNAOFeasible X Y W H ↔
      IsAuxiliaryFeasible X (Fintype.card κ) Y ∧ W.IsEntrywiseNonneg ∧ H.IsEntrywiseNonneg :=
  Iff.rfl

@[simp]
theorem isNAOFeasible_iff [Fintype κ] {X Y : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} :
    IsNAOFeasible X Y W H ↔
      IsAuxiliaryFeasible X (Fintype.card κ) Y ∧ W.IsEntrywiseNonneg ∧ H.IsEntrywiseNonneg :=
  Iff.rfl

/-- Frobenius-norm objective $\|Y - W H\|_F$ of nonnegative auxiliary optimization. -/
noncomputable def naoObjective [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : ℝ :=
  ‖Y - W * H‖

theorem naoObjective_def [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    naoObjective Y W H = ‖Y - W * H‖ := by
  rfl

/-- The NAO objective $\|Y - W H\|_F$ is always nonnegative. -/
theorem naoObjective_nonneg [Fintype m] [Fintype n] [Fintype κ]
    (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    0 ≤ naoObjective Y W H :=
  norm_nonneg _

/-- Exact decomposition solution $(Y, W, H)$ to the nonnegative auxiliary optimization problem:
$(Y, W, H)$ is NAO-feasible for $X$ and $Y = W H$. -/
def IsExactNAOSolution [Fintype κ] (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) : Prop :=
  IsNAOFeasible X Y W H ∧ Y = W * H

theorem isExactNAOSolution_def [Fintype κ] (X : Matrix m n ℝ) (Y : Matrix m n ℝ)
    (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactNAOSolution X Y W H ↔ IsNAOFeasible X Y W H ∧ Y = W * H :=
  Iff.rfl

@[simp]
theorem isExactNAOSolution_iff [Fintype κ] {X Y : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} :
    IsExactNAOSolution X Y W H ↔ IsNAOFeasible X Y W H ∧ Y = W * H :=
  Iff.rfl

/-- A triple $(Y, W, H)$ is an exact NAO solution if and only if it is NAO-feasible and achieves
zero Frobenius objective $\|Y - W H\|_F = 0$. -/
theorem isExactNAOSolution_iff_naoObjective_eq_zero [Fintype m] [Fintype n] [Fintype κ]
    (X : Matrix m n ℝ) (Y : Matrix m n ℝ) (W : Matrix m κ ℝ) (H : Matrix κ n ℝ) :
    IsExactNAOSolution X Y W H ↔ IsNAOFeasible X Y W H ∧ naoObjective Y W H = 0 := by
  rw [isExactNAOSolution_def, naoObjective_def, norm_eq_zero, sub_eq_zero]

/-- Any exact NAO solution globally minimizes `naoObjective` over all triples $(Y', W', H')$. -/
theorem naoObjective_le_of_isExactNAOSolution [Fintype m] [Fintype n] [Fintype κ]
    {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (h : IsExactNAOSolution X Y W H) (Y' : Matrix m n ℝ) (W' : Matrix m κ ℝ) (H' : Matrix κ n ℝ) :
    naoObjective Y W H ≤ naoObjective Y' W' H' := by
  have h0 : naoObjective Y W H = 0 :=
    ((isExactNAOSolution_iff_naoObjective_eq_zero X Y W H).mp h).2
  rw [h0]
  exact naoObjective_nonneg Y' W' H'

/-- Entrywise Booleanization (thresholding) operator $\hat{C}^\delta$:
$\hat{C}_{ij} = 1$ if $C_{ij} > \delta$, and $0$ if $C_{ij} \le \delta$. -/
noncomputable def thresholdMatrix (δ : ℝ) (C : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if δ < C i j then 1 else 0

theorem thresholdMatrix_def (δ : ℝ) (C : Matrix m n ℝ) :
    thresholdMatrix δ C = Matrix.of fun i j ↦ if δ < C i j then 1 else 0 := by
  rfl

theorem thresholdMatrix_apply (δ : ℝ) (C : Matrix m n ℝ) (i : m) (j : n) :
    thresholdMatrix δ C i j = if δ < C i j then 1 else 0 := by
  rfl

/-- Every thresholded matrix is a `{0, 1}`-matrix. -/
theorem isZeroOne_thresholdMatrix (δ : ℝ) (C : Matrix m n ℝ) :
    (thresholdMatrix δ C).IsZeroOne := by
  classical
  intro i j
  rw [thresholdMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every thresholded matrix is entrywise nonnegative. -/
theorem isEntrywiseNonneg_thresholdMatrix (δ : ℝ) (C : Matrix m n ℝ) :
    (thresholdMatrix δ C).IsEntrywiseNonneg :=
  isEntrywiseNonneg_of_isZeroOne (isZeroOne_thresholdMatrix δ C)

@[simp]
theorem thresholdMatrix_apply_eq_one_iff (δ : ℝ) (C : Matrix m n ℝ) (i : m) (j : n) :
    thresholdMatrix δ C i j = 1 ↔ δ < C i j := by
  classical
  rw [thresholdMatrix_apply]
  split_ifs with h <;> simp [h]

@[simp]
theorem thresholdMatrix_apply_eq_zero_iff (δ : ℝ) (C : Matrix m n ℝ) (i : m) (j : n) :
    thresholdMatrix δ C i j = 0 ↔ C i j ≤ δ := by
  classical
  rw [thresholdMatrix_apply]
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Thresholding a `{0, 1}`-matrix at any threshold $\delta \in [0, 1)$ recovers the matrix
unchanged. -/
theorem thresholdMatrix_eq_self_of_isZeroOne {C : Matrix m n ℝ} (hC : C.IsZeroOne)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    thresholdMatrix δ C = C := by
  classical
  ext i j
  rw [thresholdMatrix_apply]
  rcases hC i j with h0 | h1
  · simp [h0, not_lt.mpr hδ0]
  · simp [h1, hδ1]

/-! ### Exact BMF solutions yield exact NAO solutions -/

/-- If $(W, H)$ is an exact BMF decomposition of $X$ and $X_{ij} = 0$, then the real matrix product
entry $(W H)_{ij}$ vanishes. -/
theorem mul_apply_eq_zero_of_isExactBMFSolution [Fintype κ] {X : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} (h : IsExactBMFSolution X W H)
    {i : m} {j : n} (hij : X i j = 0) :
    (W * H) i j = 0 := by
  rcases h with ⟨⟨hW, hH⟩, rfl⟩
  have hno : ∀ l : κ, ¬(W i l = 1 ∧ H l j = 1) :=
    (booleanMatrixMul_apply_eq_zero_iff W H i j).mp hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases hW i l with hW0 | hW1
  · simp [hW0]
  · rcases hH l j with hH0 | hH1
    · simp [hH0]
    · exact False.elim (hno l ⟨hW1, hH1⟩)

/-- If $(W, H)$ is an exact BMF decomposition of $X$ over a finite inner index $\kappa$ and
$X_{ij} = 1$, then $1 \le (W H)_{ij} \le |\kappa|$. -/
theorem one_le_and_le_card_mul_apply_of_isExactBMFSolution [Fintype κ] {X : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} (h : IsExactBMFSolution X W H)
    {i : m} {j : n} (hij : X i j = 1) :
    1 ≤ (W * H) i j ∧ (W * H) i j ≤ Fintype.card κ := by
  classical
  rcases h with ⟨⟨hW, hH⟩, rfl⟩
  obtain ⟨l₀, hWl₀, hHl₀⟩ := (booleanMatrixMul_apply_eq_one_iff W H i j).mp hij
  rw [Matrix.mul_apply]
  constructor
  · have hterm : (1 : ℝ) ≤ W i l₀ * H l₀ j := by simp [hWl₀, hHl₀]
    have hle : W i l₀ * H l₀ j ≤ ∑ l : κ, W i l * H l j :=
      Finset.single_le_sum (fun l _ ↦ mul_nonneg (hW.nonneg i l) (hH.nonneg l j))
        (Finset.mem_univ l₀)
    exact le_trans hterm hle
  · calc
      ∑ l : κ, W i l * H l j ≤ ∑ _l : κ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        calc
          W i l * H l j ≤ 1 * 1 :=
            mul_le_mul (hW.le_one i l) (hH.le_one l j) (hH.nonneg l j) zero_le_one
          _ = 1 := mul_one 1
      _ = Fintype.card κ := by simp

/-- Given an exact BMF decomposition $(W, H)$ of $X$ over a finite inner index $\kappa$, the
entrywise nonnegative product matrix $Y = W H$ makes $(Y, W, H)$ an exact NAO solution for $X$. -/
theorem isExactNAOSolution_mul_of_isExactBMFSolution [Fintype κ] {X : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} (h : IsExactBMFSolution X W H) :
    (W * H).IsEntrywiseNonneg ∧ IsExactNAOSolution X (W * H) W H := by
  have hW : W.IsEntrywiseNonneg := isEntrywiseNonneg_of_isZeroOne h.1.1
  have hH : H.IsEntrywiseNonneg := isEntrywiseNonneg_of_isZeroOne h.1.2
  refine ⟨hW.mul hH, ⟨⟨?_, ?_⟩, hW, hH⟩, rfl⟩
  · intro i j hij
    exact one_le_and_le_card_mul_apply_of_isExactBMFSolution h hij
  · intro i j hij
    exact mul_apply_eq_zero_of_isExactBMFSolution h hij

/-- Given an exact BMF decomposition $(W, H)$ of $X$ over a finite inner index $\kappa$, there
exists an entrywise nonnegative matrix $Y$ such that $(Y, W, H)$ is an exact NAO solution for
$X$. -/
theorem exists_isExactNAOSolution_of_isExactBMFSolution [Fintype κ] {X : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} (h : IsExactBMFSolution X W H) :
    ∃ Y : Matrix m n ℝ, Y.IsEntrywiseNonneg ∧ IsExactNAOSolution X Y W H :=
  ⟨W * H, isExactNAOSolution_mul_of_isExactBMFSolution h⟩

/-! ### Booleanizing exact NAO solutions yields exact BMF solutions -/

/-- For entrywise nonnegative matrices `W` and `H`, an entry $(W H)_{ij}$ is strictly positive if
and only if there exists $l \in \kappa$ with $W_{il} > 0$ and $H_{lj} > 0$. -/
theorem mul_apply_pos_iff_of_isEntrywiseNonneg [Fintype κ] {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg) (i : m) (j : n) :
    0 < (W * H) i j ↔ ∃ l : κ, 0 < W i l ∧ 0 < H l j := by
  rw [Matrix.mul_apply]
  have hsum_nonneg : ∀ l ∈ (Finset.univ : Finset κ), 0 ≤ W i l * H l j :=
    fun l _ ↦ mul_nonneg (hW i l) (hH l j)
  rw [Finset.sum_pos_iff_of_nonneg hsum_nonneg]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun l ↦ ?_
  constructor
  · intro hpos
    have hWl : W i l ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have hHl : H l j ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    exact ⟨lt_of_le_of_ne (hW i l) (Ne.symm hWl), lt_of_le_of_ne (hH l j) (Ne.symm hHl)⟩
  · rintro ⟨hWl, hHl⟩
    exact mul_pos hWl hHl

/-- For entrywise nonnegative matrices $W, H$ and their $\delta = 0$ Booleanizations
$\hat{W} = \mathrm{thresholdMatrix}\ 0\ W$ and $\hat{H} = \mathrm{thresholdMatrix}\ 0\ H$, the
$(i, j)$-entry of $\hat{W} \otimes_B \hat{H}$ equals `1` if $(W H)_{ij} > 0$ and `0` otherwise. -/
theorem booleanMatrixMul_thresholdMatrix_zero_apply [Fintype κ]
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ} (hW : W.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg)
    (i : m) (j : n) :
    booleanMatrixMul (thresholdMatrix 0 W) (thresholdMatrix 0 H) i j =
      if 0 < (W * H) i j then 1 else 0 := by
  classical
  rw [booleanMatrixMul_apply]
  simp only [thresholdMatrix_apply_eq_one_iff,
    ← mul_apply_pos_iff_of_isEntrywiseNonneg hW hH i j]

/-- For a `{0, 1}`-matrix $X$ and an exact NAO solution $(Y, W, H)$ with $Y = W H$, every entry
$X_{ij}$ equals `1` if $(W H)_{ij} > 0$ and `0` otherwise. -/
theorem apply_eq_of_isExactNAOSolution [Fintype κ] {X Y : Matrix m n ℝ}
    {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hX : X.IsZeroOne) (h : IsExactNAOSolution X Y W H) (i : m) (j : n) :
    X i j = if 0 < (W * H) i j then 1 else 0 := by
  rcases h with ⟨⟨hY, _hW, _hH⟩, rfl⟩
  rcases hX i j with h0 | h1
  · have hWH0 : (W * H) i j = 0 := hY.2 i j h0
    simp [h0, hWH0]
  · have hWH1 : 1 ≤ (W * H) i j := (hY.1 i j h1).1
    have hpos : 0 < (W * H) i j := lt_of_lt_of_le zero_lt_one hWH1
    simp [h1, hpos]

/-- Given a `{0, 1}`-matrix $X$ and an exact NAO solution $(Y, W, H)$ for $X$, thresholding $W$ and
$H$ at $\delta = 0$ yields an exact BMF solution $(\hat{W}, \hat{H})$ satisfying
$X = \hat{W} \otimes_B \hat{H}$. -/
theorem isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution [Fintype κ]
    {X Y : Matrix m n ℝ} {W : Matrix m κ ℝ} {H : Matrix κ n ℝ}
    (hX : X.IsZeroOne) (h : IsExactNAOSolution X Y W H) :
    IsExactBMFSolution X (thresholdMatrix 0 W) (thresholdMatrix 0 H) := by
  refine ⟨⟨isZeroOne_thresholdMatrix 0 W, isZeroOne_thresholdMatrix 0 H⟩, ?_⟩
  ext i j
  rw [apply_eq_of_isExactNAOSolution hX h i j,
    booleanMatrixMul_thresholdMatrix_zero_apply h.1.2.1 h.1.2.2 i j]

/-- A `{0, 1}`-matrix $X$ admits an exact BMF decomposition over a finite inner index $\kappa$ if
and only if it admits an exact NAO decomposition over $\kappa$. -/
theorem exists_isExactBMFSolution_iff_exists_isExactNAOSolution [Fintype κ]
    {X : Matrix m n ℝ} (hX : X.IsZeroOne) :
    (∃ W : Matrix m κ ℝ, ∃ H : Matrix κ n ℝ, IsExactBMFSolution X W H) ↔
      (∃ Y : Matrix m n ℝ, ∃ W : Matrix m κ ℝ, ∃ H : Matrix κ n ℝ,
        IsExactNAOSolution X Y W H) := by
  constructor
  · rintro ⟨W, H, hBMF⟩
    exact ⟨W * H, W, H, (isExactNAOSolution_mul_of_isExactBMFSolution hBMF).2⟩
  · rintro ⟨Y, W, H, hNAO⟩
    exact ⟨thresholdMatrix 0 W, thresholdMatrix 0 H,
      isExactBMFSolution_thresholdMatrix_of_isExactNAOSolution hX hNAO⟩

end Papers.arxiv_2106_04708
