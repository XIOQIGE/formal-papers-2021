module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samah Karim, Edgar Solomonik, "Efficient
   Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy",
   arXiv:2104.12916, https://arxiv.org/abs/2104.12916, DOI: https://doi.org/10.1137/21m1416552.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.NormalEquations

/-!
# Basic Sparse Matrix Kernel Flop Models for Interior Point Methods

Formalization of the leading-order sparse matrix kernel flop models and common per-iteration RHS
cost from Section 5 of:

> Samah Karim and Edgar Solomonik,
> *Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy*,
> `arXiv:2104.12916`, *SIAM Journal on Matrix Analysis and Applications* (2022), under standard
> Lean axioms.

Building directly on the shared matrix sparsity carriers `Matrix.nnz`, `Matrix.colNnz`,
`Matrix.rowNnz`, `Matrix.colSupport`, and `Matrix.rowSupport` from
`PaperLib.Optimization.LinearProgramming.NormalEquations`:

1. **Five sparse matrix computational kernels and common RHS cost**: exact `ℕ`-valued leading-order
   flop models for Cholesky/$LDL^\top$ factorization (`costFact`), triangular solve (`costTrsv`),
   sparse matrix--vector product (`costSpmv`), sparse matrix--matrix products
   $\mathcal{B}^\top \mathcal{D}_1 \mathcal{B}$ (`costSpmmTransLeft`) and
   $\mathcal{B} \mathcal{D}_2 \mathcal{B}^\top$ (`costSpmmTransRight`), Frobenius norm
   (`costNorm`), and the common per-iteration RHS residual evaluation cost (`costRhs`).
2. **Structural properties and simple-bound (`C = 1`) specializations**: transpose identities,
   nonzero-count lower bounds, dimension upper bounds, and closed-form evaluations on the identity
   matrix `1 : Matrix n n α`.
3. **Concrete `[Nontrivial]` witnesses**: `Fin 2` lower-triangular and `Fin 3` asymmetric-sparsity
   matrix witnesses separating `costSpmmTransLeft` and `costSpmmTransRight`.

## Main declarations

- `Papers.arxiv_2104_12916.costFact`, `Papers.arxiv_2104_12916.costTrsv`,
  `Papers.arxiv_2104_12916.costSpmv`, `Papers.arxiv_2104_12916.costSpmmTransLeft`,
  `Papers.arxiv_2104_12916.costSpmmTransRight`, `Papers.arxiv_2104_12916.costNorm`,
  `Papers.arxiv_2104_12916.costRhs`.
- `Papers.arxiv_2104_12916.costSpmv_transpose`,
  `Papers.arxiv_2104_12916.costSpmmTransLeft_transpose`,
  `Papers.arxiv_2104_12916.costSpmmTransRight_transpose`,
  `Papers.arxiv_2104_12916.nnz_le_costFact`,
  `Papers.arxiv_2104_12916.costFact_le_card_cube`,
  `Papers.arxiv_2104_12916.costSpmmTransLeft_le`,
  `Papers.arxiv_2104_12916.costSpmmTransRight_le`,
  `Papers.arxiv_2104_12916.costSpmv_one`,
  `Papers.arxiv_2104_12916.costSpmmTransLeft_one`,
  `Papers.arxiv_2104_12916.costSpmmTransRight_one`,
  `Papers.arxiv_2104_12916.costFact_diagonal_one`,
  `Papers.arxiv_2104_12916.costRhs_one_bounds`.
- `Papers.arxiv_2104_12916.exists_kernel_costs_witness_fin2`,
  `Papers.arxiv_2104_12916.exists_kernel_costs_witness_fin3`.

## Source correspondence

Corresponds to `performance-analysis.tex`
(``):
- Sparse kernel flop definitions (`c_fact`, `c_trsv`, `c_spmv`, `c_spmm`, `c_norm`, lines 58--76):
  `costFact`, `costTrsv`, `costSpmv`, `costSpmmTransLeft`, `costSpmmTransRight`, `costNorm`.
- Common RHS residual cost ``: `costRhs`, `costRhs_one_bounds`.
- Simple-bound sparsity remark (`C = I`, line 249): `costSpmv_one`, `costSpmmTransLeft_one`,
  `costSpmmTransRight_one`, `costFact_diagonal_one`.

## Formalization Notes

None in the definitions formalized in this module.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_12916

/-! ### 1. Basic Sparse Matrix Kernel Flop Counts -/

section SparseKernelCosts
variable {m n m₁ m₂ α : Type*}

/-- Leading-order flop count of a sparse Cholesky or symmetric indefinite $LDL^\top$ factorization
with lower-triangular factor `L : Matrix n n α`, defined as `∑ j : n, (L.colNnz j) ^ 2`. -/
noncomputable def costFact [Fintype n] [Zero α] (L : Matrix n n α) : ℕ :=
  ∑ j : n, (L.colNnz j) ^ 2

/-- Definitional unfolding of `costFact`. -/
theorem costFact_def [Fintype n] [Zero α] (L : Matrix n n α) :
    costFact L = ∑ j : n, (L.colNnz j) ^ 2 := by rfl

/-- Leading-order flop count of a sparse triangular solve (forward or backward substitution) with
triangular factor `L : Matrix n n α`, defined as `2 * L.nnz`. -/
noncomputable def costTrsv [Zero α] (L : Matrix n n α) : ℕ :=
  2 * L.nnz

/-- Definitional unfolding of `costTrsv`. -/
theorem costTrsv_def [Zero α] (L : Matrix n n α) :
    costTrsv L = 2 * L.nnz := by rfl

/-- Leading-order flop count of a sparse matrix--vector multiplication with `B : Matrix m n α`,
defined as `2 * B.nnz`. -/
noncomputable def costSpmv [Zero α] (B : Matrix m n α) : ℕ :=
  2 * B.nnz

/-- Definitional unfolding of `costSpmv`. -/
theorem costSpmv_def [Zero α] (B : Matrix m n α) :
    costSpmv B = 2 * B.nnz := by rfl

/-- Leading-order flop count of forming the sparse matrix--matrix product
$\mathcal{B}^\top \mathcal{D}_1 \mathcal{B}$ for `B : Matrix m n α` and a diagonal matrix
$\mathcal{D}_1$, defined as `∑ i : m, (B.rowNnz i) ^ 2`. -/
noncomputable def costSpmmTransLeft [Fintype m] [Zero α] (B : Matrix m n α) : ℕ :=
  ∑ i : m, (B.rowNnz i) ^ 2

/-- Definitional unfolding of `costSpmmTransLeft`. -/
theorem costSpmmTransLeft_def [Fintype m] [Zero α] (B : Matrix m n α) :
    costSpmmTransLeft B = ∑ i : m, (B.rowNnz i) ^ 2 := by rfl

/-- Leading-order flop count of forming the sparse matrix--matrix product
$\mathcal{B} \mathcal{D}_2 \mathcal{B}^\top$ for `B : Matrix m n α` and a diagonal matrix
$\mathcal{D}_2$, defined as `∑ j : n, (B.colNnz j) ^ 2`. -/
noncomputable def costSpmmTransRight [Fintype n] [Zero α] (B : Matrix m n α) : ℕ :=
  ∑ j : n, (B.colNnz j) ^ 2

/-- Definitional unfolding of `costSpmmTransRight`. -/
theorem costSpmmTransRight_def [Fintype n] [Zero α] (B : Matrix m n α) :
    costSpmmTransRight B = ∑ j : n, (B.colNnz j) ^ 2 := by rfl

/-- Leading-order flop count of computing the Frobenius norm of a sparse square matrix
`A : Matrix n n α`, defined as `A.nnz`. -/
noncomputable def costNorm [Zero α] (A : Matrix n n α) : ℕ :=
  A.nnz

/-- Definitional unfolding of `costNorm`. -/
theorem costNorm_def [Zero α] (A : Matrix n n α) :
    costNorm A = A.nnz := by rfl

/-- Common right-hand-side residual computation cost over `N_I` IPM iterations for a QP with
Hessian `H : Matrix n n α`, equality constraint matrix `A : Matrix m₁ n α`, and inequality
constraint matrix `C : Matrix m₂ n α`:
`N_I * (costSpmv H + 2 * costSpmv A + 2 * costSpmv C)`. -/
noncomputable def costRhs [Zero α] (N_I : ℕ) (H : Matrix n n α) (A : Matrix m₁ n α)
    (C : Matrix m₂ n α) : ℕ :=
  N_I * (costSpmv H + 2 * costSpmv A + 2 * costSpmv C)

/-- Definitional unfolding of `costRhs`. -/
theorem costRhs_def [Zero α] (N_I : ℕ) (H : Matrix n n α) (A : Matrix m₁ n α)
    (C : Matrix m₂ n α) :
    costRhs N_I H A C = N_I * (costSpmv H + 2 * costSpmv A + 2 * costSpmv C) := by rfl

section ZeroAPIs
variable [Zero α]

@[simp, grind =] theorem costFact_zero [Fintype n] :
    costFact (0 : Matrix n n α) = 0 := by simp [costFact_def]

@[simp, grind =] theorem costTrsv_zero :
    costTrsv (0 : Matrix n n α) = 0 := by simp [costTrsv_def]

@[simp, grind =] theorem costSpmv_zero :
    costSpmv (0 : Matrix m n α) = 0 := by simp [costSpmv_def]

@[simp, grind =] theorem costSpmmTransLeft_zero [Fintype m] :
    costSpmmTransLeft (0 : Matrix m n α) = 0 := by simp [costSpmmTransLeft_def]

@[simp, grind =] theorem costSpmmTransRight_zero [Fintype n] :
    costSpmmTransRight (0 : Matrix m n α) = 0 := by simp [costSpmmTransRight_def]

@[simp, grind =] theorem costNorm_zero :
    costNorm (0 : Matrix n n α) = 0 := by simp [costNorm_def]

@[simp, grind =] theorem costRhs_zero_iter (H : Matrix n n α) (A : Matrix m₁ n α)
    (C : Matrix m₂ n α) : costRhs 0 H A C = 0 := by simp [costRhs_def]

/-- Sparse triangular solve cost numerically equals sparse matrix--vector product cost. -/
theorem costTrsv_eq_costSpmv (L : Matrix n n α) :
    costTrsv L = costSpmv L := by rfl

/-- Sparse factorization cost of `L` numerically equals the column-squared SpMM cost of `L`. -/
theorem costFact_eq_costSpmmTransRight [Fintype n] (L : Matrix n n α) :
    costFact L = costSpmmTransRight L := by rfl

/-- Sparse matrix--vector product cost is invariant under transposition. -/
@[simp, grind =] theorem costSpmv_transpose (B : Matrix m n α) :
    costSpmv Bᵀ = costSpmv B := by simp [costSpmv_def]

/-- Triangular solve cost is invariant under transposition. -/
@[simp, grind =] theorem costTrsv_transpose (L : Matrix n n α) :
    costTrsv Lᵀ = costTrsv L := by simp [costTrsv_def]

/-- Frobenius norm cost is invariant under transposition. -/
@[simp, grind =] theorem costNorm_transpose (A : Matrix n n α) :
    costNorm Aᵀ = costNorm A := by simp [costNorm_def]

/-- Transposing `B` converts the cost of `Bᵀ D₁ B` into the cost of `B D₂ Bᵀ`. -/
@[simp, grind =] theorem costSpmmTransLeft_transpose [Fintype n] (B : Matrix m n α) :
    costSpmmTransLeft Bᵀ = costSpmmTransRight B := by
  simp [costSpmmTransLeft_def, costSpmmTransRight_def]

/-- Transposing `B` converts the cost of `B D₂ Bᵀ` into the cost of `Bᵀ D₁ B`. -/
@[simp, grind =] theorem costSpmmTransRight_transpose [Fintype m] (B : Matrix m n α) :
    costSpmmTransRight Bᵀ = costSpmmTransLeft B := by
  simp [costSpmmTransLeft_def, costSpmmTransRight_def]

/-- Lower bound comparing sparse factorization cost to the total nonzero count of `L`:
since `k ≤ k ^ 2` for every `k : ℕ`, `L.nnz ≤ costFact L`. -/
theorem nnz_le_costFact [Fintype n] (L : Matrix n n α) :
    L.nnz ≤ costFact L := by
  rw [← Matrix.sum_colNnz_eq_nnz L, costFact_def]
  exact Finset.sum_le_sum fun j _ ↦ by simpa [sq] using Nat.le_mul_self (L.colNnz j)

/-- Lower bound `B.nnz ≤ costSpmmTransLeft B` via double counting by rows. -/
theorem nnz_le_costSpmmTransLeft [Fintype m] [Finite n] (B : Matrix m n α) :
    B.nnz ≤ costSpmmTransLeft B := by
  rw [← Matrix.sum_rowNnz_eq_nnz B, costSpmmTransLeft_def]
  exact Finset.sum_le_sum fun i _ ↦ by simpa [sq] using Nat.le_mul_self (B.rowNnz i)

/-- Lower bound `B.nnz ≤ costSpmmTransRight B` via double counting by columns. -/
theorem nnz_le_costSpmmTransRight [Finite m] [Fintype n] (B : Matrix m n α) :
    B.nnz ≤ costSpmmTransRight B := by
  rw [← Matrix.sum_colNnz_eq_nnz B, costSpmmTransRight_def]
  exact Finset.sum_le_sum fun j _ ↦ by simpa [sq] using Nat.le_mul_self (B.colNnz j)

/-- Upper bound on sparse factorization cost: `costFact L ≤ (Fintype.card n) ^ 3`. -/
theorem costFact_le_card_cube [Fintype n] (L : Matrix n n α) :
    costFact L ≤ (Fintype.card n) ^ 3 := by
  rw [costFact_def]
  calc
    ∑ j : n, (L.colNnz j) ^ 2 ≤ ∑ _j : n, (Fintype.card n) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (L.colNnz_le_card j) 2
    _ = Fintype.card n * (Fintype.card n) ^ 2 := by simp
    _ = (Fintype.card n) ^ 3 := by ring

/-- Upper bound on `costSpmmTransLeft B`: `costSpmmTransLeft B ≤ card m * (card n) ^ 2`. -/
theorem costSpmmTransLeft_le [Fintype m] [Fintype n] (B : Matrix m n α) :
    costSpmmTransLeft B ≤ Fintype.card m * (Fintype.card n) ^ 2 := by
  rw [costSpmmTransLeft_def]
  calc
    ∑ i : m, (B.rowNnz i) ^ 2 ≤ ∑ _i : m, (Fintype.card n) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (B.rowNnz_le_card i) 2
    _ = Fintype.card m * (Fintype.card n) ^ 2 := by simp

/-- Upper bound on `costSpmmTransRight B`: `costSpmmTransRight B ≤ card n * (card m) ^ 2`. -/
theorem costSpmmTransRight_le [Fintype m] [Fintype n] (B : Matrix m n α) :
    costSpmmTransRight B ≤ Fintype.card n * (Fintype.card m) ^ 2 := by
  rw [costSpmmTransRight_def]
  calc
    ∑ j : n, (B.colNnz j) ^ 2 ≤ ∑ _j : n, (Fintype.card m) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (B.colNnz_le_card j) 2
    _ = Fintype.card n * (Fintype.card m) ^ 2 := by simp

/-- Upper bound on sparse triangular solve cost: `costTrsv L ≤ 2 * (Fintype.card n) ^ 2`. -/
theorem costTrsv_le [Fintype n] (L : Matrix n n α) :
    costTrsv L ≤ 2 * (Fintype.card n) ^ 2 := by
  rw [costTrsv_def, sq]
  exact Nat.mul_le_mul_left 2 (Matrix.nnz_le_card_mul L)

/-- Upper bound on sparse matrix--vector product cost:
`costSpmv B ≤ 2 * (Fintype.card m * Fintype.card n)`. -/
theorem costSpmv_le [Fintype m] [Fintype n] (B : Matrix m n α) :
    costSpmv B ≤ 2 * (Fintype.card m * Fintype.card n) := by
  rw [costSpmv_def]
  exact Nat.mul_le_mul_left 2 (Matrix.nnz_le_card_mul B)

/-- Upper bound on sparse Frobenius norm cost: `costNorm A ≤ (Fintype.card n) ^ 2`. -/
theorem costNorm_le [Fintype n] (A : Matrix n n α) :
    costNorm A ≤ (Fintype.card n) ^ 2 := by
  rw [costNorm_def, sq]
  exact Matrix.nnz_le_card_mul A

end ZeroAPIs

section SimpleBoundsOne
variable [DecidableEq n] [Zero α] [One α] [NeZero (1 : α)]

private theorem colSupport_one (j : n) :
    (1 : Matrix n n α).colSupport j = {j} := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem rowSupport_one (i : n) :
    (1 : Matrix n n α).rowSupport i = {i} := by
  ext j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, eq_comm]

private theorem colNnz_one (j : n) :
    (1 : Matrix n n α).colNnz j = 1 := by
  rw [Matrix.colNnz_def, colSupport_one, Set.ncard_singleton]

private theorem rowNnz_one (i : n) :
    (1 : Matrix n n α).rowNnz i = 1 := by
  rw [Matrix.rowNnz_def, rowSupport_one, Set.ncard_singleton]

private theorem nnz_one [Fintype n] :
    (1 : Matrix n n α).nnz = Fintype.card n := by
  rw [← Matrix.sum_colNnz_eq_nnz (1 : Matrix n n α)]
  simp [colNnz_one]

/-- For simple-bound inequality constraints `C = 1`, the sparse matrix--vector product cost is
`2 * Fintype.card n`. -/
@[simp, grind =] theorem costSpmv_one [Fintype n] :
    costSpmv (1 : Matrix n n α) = 2 * Fintype.card n := by
  rw [costSpmv_def, nnz_one]

/-- For a unit-diagonal factor `L = 1`, the triangular solve cost is `2 * Fintype.card n`. -/
@[simp, grind =] theorem costTrsv_one [Fintype n] :
    costTrsv (1 : Matrix n n α) = 2 * Fintype.card n := by
  rw [costTrsv_def, nnz_one]

/-- For simple-bound constraints `C = 1`, the sparse product $C^\top D_1 C$ has cost
`Fintype.card n`. -/
@[simp, grind =] theorem costSpmmTransLeft_one [Fintype n] :
    costSpmmTransLeft (1 : Matrix n n α) = Fintype.card n := by
  rw [costSpmmTransLeft_def]
  simp [rowNnz_one]

/-- For simple-bound constraints `C = 1`, the sparse product $C D_2 C^\top$ has cost
`Fintype.card n`. -/
@[simp, grind =] theorem costSpmmTransRight_one [Fintype n] :
    costSpmmTransRight (1 : Matrix n n α) = Fintype.card n := by
  rw [costSpmmTransRight_def]
  simp [colNnz_one]

/-- For a diagonal unit triangular factor `L = 1`, the factorization cost is `Fintype.card n`. -/
@[simp, grind =] theorem costFact_diagonal_one [Fintype n] :
    costFact (1 : Matrix n n α) = Fintype.card n := by
  rw [costFact_def]
  simp [colNnz_one]

/-- For the identity matrix `1`, the Frobenius norm cost is `Fintype.card n`. -/
@[simp, grind =] theorem costNorm_one [Fintype n] :
    costNorm (1 : Matrix n n α) = Fintype.card n := by
  rw [costNorm_def, nnz_one]

/-- Specialization of `costRhs` when the inequality constraints are simple bounds `C = 1`. -/
theorem costRhs_one_bounds [Fintype n] (N_I : ℕ) (H : Matrix n n α) (A : Matrix m₁ n α) :
    costRhs N_I H A (1 : Matrix n n α) =
      N_I * (costSpmv H + 2 * costSpmv A + 4 * Fintype.card n) := by
  rw [costRhs_def, costSpmv_one]
  ring

end SimpleBoundsOne

end SparseKernelCosts

/-! ### 2. Concrete `[Nontrivial]` Sparse Kernel Witnesses -/

section ConcreteWitnesses

/-- Concrete `Fin 2` lower-triangular matrix witness:
`L = [[1, 0], [1, 1]]` over `ℝ` satisfies `L.nnz = 3`, column counts `(2, 1)`, row counts `(1, 2)`,
`costFact L = 5`, `costTrsv L = 6`, `costSpmv L = 6`, `costSpmmTransLeft L = 5`,
`costSpmmTransRight L = 5`, and `costNorm L = 3`. -/
theorem exists_kernel_costs_witness_fin2 :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      L.nnz = 3 ∧
      L.colNnz 0 = 2 ∧ L.colNnz 1 = 1 ∧
      L.rowNnz 0 = 1 ∧ L.rowNnz 1 = 2 ∧
      costFact L = 5 ∧
      costTrsv L = 6 ∧
      costSpmv L = 6 ∧
      costSpmmTransLeft L = 5 ∧
      costSpmmTransRight L = 5 ∧
      costNorm L = 3 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  have hcol0 : L.colSupport 0 = Set.univ := by ext i; fin_cases i <;> simp [L]
  have hcol1 : L.colSupport 1 = {1} := by ext i; fin_cases i <;> simp [L]
  have hrow0 : L.rowSupport 0 = {0} := by ext j; fin_cases j <;> simp [L]
  have hrow1 : L.rowSupport 1 = Set.univ := by ext j; fin_cases j <;> simp [L]
  have hc0 : L.colNnz 0 = 2 := by
    rw [Matrix.colNnz_def, hcol0, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc1 : L.colNnz 1 = 1 := by rw [Matrix.colNnz_def, hcol1, Set.ncard_singleton]
  have hr0 : L.rowNnz 0 = 1 := by rw [Matrix.rowNnz_def, hrow0, Set.ncard_singleton]
  have hr1 : L.rowNnz 1 = 2 := by
    rw [Matrix.rowNnz_def, hrow1, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnnz : L.nnz = 3 := by rw [← Matrix.sum_colNnz_eq_nnz L, Fin.sum_univ_two, hc0, hc1]
  refine ⟨L, hnnz, hc0, hc1, hr0, hr1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [costFact_def, Fin.sum_univ_two, hc0, hc1]; norm_num
  · rw [costTrsv_def, hnnz]
  · rw [costSpmv_def, hnnz]
  · rw [costSpmmTransLeft_def, Fin.sum_univ_two, hr0, hr1]; norm_num
  · rw [costSpmmTransRight_def, Fin.sum_univ_two, hc0, hc1]; norm_num
  · rw [costNorm_def, hnnz]

/-- Concrete `Fin 3` sparse matrix witness where `costSpmmTransLeft B ≠ costSpmmTransRight B`:
a `Fin 3 × Fin 3` matrix with a single dense column (`colNnz = (3, 1, 0)`) and sparse rows
(`rowNnz = (2, 1, 1)`) has `B.nnz = 4`, `costSpmv B = 8`, `costSpmmTransLeft B = 6`, and
`costSpmmTransRight B = 10` (`costSpmmTransLeft B < costSpmmTransRight B`). -/
theorem exists_kernel_costs_witness_fin3 :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      B.nnz = 4 ∧
      costSpmv B = 8 ∧
      costSpmmTransLeft B = 6 ∧
      costSpmmTransRight B = 10 ∧
      costSpmmTransLeft B < costSpmmTransRight B := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j = 0 ∨ (i = 0 ∧ j = 1) then 1 else 0
  have hc0 : B.colNnz 0 = 3 := by
    have hs : B.colSupport 0 = Set.univ := by ext i; fin_cases i <;> simp [B]
    rw [Matrix.colNnz_def, hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc1 : B.colNnz 1 = 1 := by
    have hs : B.colSupport 1 = {0} := by ext i; fin_cases i <;> simp [B]
    rw [Matrix.colNnz_def, hs, Set.ncard_singleton]
  have hc2 : B.colNnz 2 = 0 := by
    rw [Matrix.colNnz_eq_zero_iff]; intro i; fin_cases i <;> simp [B]
  have hr0 : B.rowNnz 0 = 2 := by
    have hs : B.rowSupport 0 = ({0, 1} : Set (Fin 3)) := by ext j; fin_cases j <;> simp [B]
    rw [Matrix.rowNnz_def, hs, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hr1 : B.rowNnz 1 = 1 := by
    have hs : B.rowSupport 1 = {0} := by ext j; fin_cases j <;> simp [B]
    rw [Matrix.rowNnz_def, hs, Set.ncard_singleton]
  have hr2 : B.rowNnz 2 = 1 := by
    have hs : B.rowSupport 2 = {0} := by ext j; fin_cases j <;> simp [B]
    rw [Matrix.rowNnz_def, hs, Set.ncard_singleton]
  have hnnz : B.nnz = 4 := by
    rw [← Matrix.sum_colNnz_eq_nnz B, Fin.sum_univ_three, hc0, hc1, hc2]
  have hleft : costSpmmTransLeft B = 6 := by
    rw [costSpmmTransLeft_def, Fin.sum_univ_three, hr0, hr1, hr2]; norm_num
  have hright : costSpmmTransRight B = 10 := by
    rw [costSpmmTransRight_def, Fin.sum_univ_three, hc0, hc1, hc2]; norm_num
  exact ⟨B, hnnz, by rw [costSpmv_def, hnnz], hleft, hright, by omega⟩

end ConcreteWitnesses

end Papers.arxiv_2104_12916
