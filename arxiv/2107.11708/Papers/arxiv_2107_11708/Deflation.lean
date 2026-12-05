module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11708.FSDA

/-!
# Deflation of Low-Rank Factors and Kernels in FSDA (`k = 2`)

Column-merge invariance, uniform-block matrix helpers, concrete `k = 2` deflation for the
low-rank factors and kernels of the factorized structure-preserving doubling algorithm (FSDA),
and direct equivalence with `fsdaStep (fsdaStepOne init)` and `sdaSeq` inside
`namespace Papers.«arxiv-2107.11708»`. General `k ≥ 3` deflation is developed in
`Papers/arxiv-2107.11708/DeflationGen.lean`.

## Main declarations

* General merge invariance: `colMergeMatrix`, `colMergeMatrix_def`, `colMergeMatrix_apply`,
  `colMergeMatrix_comp`, `eq_mul_colMergeMatrix_transpose_iff`, `reconstruct_eq_of_colMerge`,
  `reconstruct_asym_eq_of_colMerge`, `colMergeMatrix_kernel_apply`,
  `colMergeMatrix_symm_kernel_apply`.
* Partitioned-column and uniform-block helpers: `hcat2`, `hcat3`, `hcat4`, `vcat2`,
  `matrixFromBlocks`, `blockCols`, `colBlock`, `appendBlockCols`, `liftBlockMap`, `blockSub`,
  `ofBlocks`, `blockSub_colMerge_liftBlockMap`.
* Concrete `k = 2` deflation and `FSDA` bridge: `rawL2G`, `rawL12A`, `rawL2H`, `rawL22A`,
  `deflateBlockMap2G`, `deflateMap2G`, `deflateBlockMap2A`, `deflateMap2A`, `deflateL2G`,
  `deflateL12A`, `deflateL2H`, `deflateL22A`, `deflateK2G`, `deflateK2H`, `deflateK2A`,
  `mkKernel2G`, `mkKernel2H`, `mkKernel2A`, `equivTwoMul`, `equivFourMul`,
  `step2_deflation_eq_fsdaStep_and_sdaSeq`.
* Non-degenerate witness: `finFourStep2Witness`.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 3 and
Appendix A:
* Remark 5.1 (2) (line 1291): `colMergeMatrix_kernel_apply` (zero-flop kernel overlay).
* Section 3 `k = 2` (lines 576--716, Fig. 3.1--3.2) and Appendix A (lines 1451--1578):
  `deflateMap2G`, `deflateMap2A`, `deflateL2G`, `deflateL12A`, `deflateL2H`, `deflateL22A`,
  `deflateK2G`, `deflateK2H`, `deflateK2A`, `mkKernel2G`, `mkKernel2H`, `mkKernel2A`,
  `step2_deflation_eq_fsdaStep_and_sdaSeq`.

## Formalization notes

* In `HrGH.tex` Appendix A (lines 1467, 1483, 1498, 1511), the middle factor of
  `D_1^{AGHG} L_1^H` is misprinted as `D_1^{AGHG} D_0^{A^\top GHG} L_{10}^A` rather than
  `D_1^{AGHG} D_0^{A^\top HGH} L_{10}^A`; similarly in `L_{22}^A` (lines 1557, 1572), the last
  block is misprinted as `D_1^{A^\top HG} D_0^{A^\top HG} L_{10}^A` or
  `D_1^{AGH} D_0^{AGH} L_{10}^A` instead of `D_1^{A^\top HG} D_0^{A^\top HG} L_{20}^A`.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. General Block-Factor Deflation and Column-Merge Invariance -/

section ColMergeInvariance

private theorem mul_transpose_eq_iff {r m m' : Type*} [Fintype m'] (L : Matrix r m ℝ)
    (L' : Matrix r m' ℝ) (P : Matrix m m' ℝ) : L = L' * Pᵀ ↔ Lᵀ = P * L'ᵀ := by
  constructor
  · intro h; rw [h, Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro h
    calc L = (Lᵀ)ᵀ := (Matrix.transpose_transpose L).symm
      _ = (P * L'ᵀ)ᵀ := by rw [h]
      _ = L' * Pᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem reconstruct_eq_of_colMerge_matrix {r m m' : Type*} [Fintype m] [Fintype m']
    {L : Matrix r m ℝ} {L' : Matrix r m' ℝ} {P : Matrix m m' ℝ} (hL : L = L' * Pᵀ)
    (K : Matrix m m ℝ) : L * K * Lᵀ = L' * (Pᵀ * K * P) * L'ᵀ := by
  rw [hL, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]

private theorem reconstruct_eq_of_transpose_merge_matrix {r m m' : Type*} [Fintype m] [Fintype m']
    {L : Matrix r m ℝ} {L' : Matrix r m' ℝ} {P : Matrix m m' ℝ} (hL : Lᵀ = P * L'ᵀ)
    (K : Matrix m m ℝ) : L * K * Lᵀ = L' * (Pᵀ * K * P) * L'ᵀ :=
  reconstruct_eq_of_colMerge_matrix ((mul_transpose_eq_iff L L' P).mpr hL) K

private theorem reconstruct_asym_eq_of_colMerge_matrix {r m₁ m₁' m₂ m₂' : Type*} [Fintype m₁]
    [Fintype m₁'] [Fintype m₂] [Fintype m₂'] {L₁ : Matrix r m₁ ℝ} {L₁' : Matrix r m₁' ℝ}
    {P₁ : Matrix m₁ m₁' ℝ} {L₂ : Matrix r m₂ ℝ} {L₂' : Matrix r m₂' ℝ} {P₂ : Matrix m₂ m₂' ℝ}
    (hL₁ : L₁ = L₁' * P₁ᵀ) (hL₂ : L₂ = L₂' * P₂ᵀ) (K : Matrix m₁ m₂ ℝ) :
    L₁ * K * L₂ᵀ = L₁' * (P₁ᵀ * K * P₂) * L₂'ᵀ := by
  rw [hL₁, hL₂, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]

private theorem isSymm_colMerge_kernel {m m' : Type*} [Fintype m] (P : Matrix m m' ℝ)
    {K : Matrix m m ℝ} (hK : K.IsSymm) : (Pᵀ * K * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hK.eq, Matrix.mul_assoc]

private theorem posSemidef_colMerge_kernel {m m' : Type*} [Fintype m] [Finite m']
    (P : Matrix m m' ℝ) {K : Matrix m m ℝ} (hK : K.PosSemidef) : (Pᵀ * K * P).PosSemidef := by
  have : Fintype m' := Fintype.ofFinite m'
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same P

/-- Column-merge projection matrix associated to an index map `φ : m → m'`. -/
def colMergeMatrix {m m' : Type*} [DecidableEq m'] (φ : m → m') : Matrix m m' ℝ :=
  Matrix.of fun i j ↦ if φ i = j then 1 else 0
/-- Definitional unfolding of `colMergeMatrix`. -/
theorem colMergeMatrix_def {m m' : Type*} [DecidableEq m'] (φ : m → m') :
    colMergeMatrix φ = Matrix.of fun i j ↦ if φ i = j then 1 else 0 := rfl
/-- Entrywise evaluation of `colMergeMatrix`. -/
@[simp, grind =] theorem colMergeMatrix_apply {m m' : Type*} [DecidableEq m'] (φ : m → m')
    (i : m) (j : m') : colMergeMatrix φ i j = if φ i = j then 1 else 0 := rfl
/-- The column-merge matrix of the identity map is the identity matrix. -/
@[simp] theorem colMergeMatrix_id (m : Type*) [DecidableEq m] :
    colMergeMatrix (id : m → m) = 1 := by ext i j; simp [Matrix.one_apply]
/-- Composition of column-merge index maps corresponds to matrix multiplication. -/
theorem colMergeMatrix_comp {m₁ m₂ m₃ : Type*} [Fintype m₂] [DecidableEq m₂] [DecidableEq m₃]
    (φ : m₁ → m₂) (ψ : m₂ → m₃) : colMergeMatrix φ * colMergeMatrix ψ = colMergeMatrix (ψ ∘ φ) := by
  ext i j; simp only [Matrix.mul_apply, colMergeMatrix_apply, Function.comp_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Right-multiplying `L'` by `(colMergeMatrix φ)ᵀ` replicates column `φ i` into column `i`. -/
@[simp] theorem mul_colMergeMatrix_transpose_apply {r m m' : Type*} [Fintype m'] [DecidableEq m']
    (L' : Matrix r m' ℝ) (φ : m → m') (x : r) (i : m) :
    (L' * (colMergeMatrix φ)ᵀ) x i = L' x (φ i) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colMergeMatrix_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Characterization of `L = L' * (colMergeMatrix φ)ᵀ` as columnwise agreement. -/
theorem eq_mul_colMergeMatrix_transpose_iff {r m m' : Type*} [Fintype m'] [DecidableEq m']
    (L : Matrix r m ℝ) (L' : Matrix r m' ℝ) (φ : m → m') :
    L = L' * (colMergeMatrix φ)ᵀ ↔ ∀ x i, L x i = L' x (φ i) :=
  ⟨fun h x i ↦ by rw [h, mul_colMergeMatrix_transpose_apply],
   fun h ↦ by ext x i; rw [mul_colMergeMatrix_transpose_apply, h]⟩

/-- Symmetric reconstruction invariance under an index map `φ : m → m'`. -/
theorem reconstruct_eq_of_colMerge {r m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m']
    {L : Matrix r m ℝ} {L' : Matrix r m' ℝ} {φ : m → m'} (hL : ∀ x i, L x i = L' x (φ i))
    (K : Matrix m m ℝ) : L * K * Lᵀ = L' * ((colMergeMatrix φ)ᵀ * K * colMergeMatrix φ) * L'ᵀ :=
  reconstruct_eq_of_colMerge_matrix ((eq_mul_colMergeMatrix_transpose_iff L L' φ).mpr hL) K

/-- Asymmetric reconstruction invariance under index maps `φ₁ : m₁ → m₁'` and `φ₂ : m₂ → m₂'`. -/
theorem reconstruct_asym_eq_of_colMerge {r m₁ m₁' m₂ m₂' : Type*} [Fintype m₁] [Fintype m₁']
    [Fintype m₂] [Fintype m₂'] [DecidableEq m₁'] [DecidableEq m₂']
    {L₁ : Matrix r m₁ ℝ} {L₁' : Matrix r m₁' ℝ} {φ₁ : m₁ → m₁'}
    {L₂ : Matrix r m₂ ℝ} {L₂' : Matrix r m₂' ℝ} {φ₂ : m₂ → m₂'}
    (hL₁ : ∀ x i, L₁ x i = L₁' x (φ₁ i)) (hL₂ : ∀ x j, L₂ x j = L₂' x (φ₂ j))
    (K : Matrix m₁ m₂ ℝ) :
    L₁ * K * L₂ᵀ = L₁' * ((colMergeMatrix φ₁)ᵀ * K * colMergeMatrix φ₂) * L₂'ᵀ :=
  reconstruct_asym_eq_of_colMerge_matrix
    ((eq_mul_colMergeMatrix_transpose_iff L₁ L₁' φ₁).mpr hL₁)
    ((eq_mul_colMergeMatrix_transpose_iff L₂ L₂' φ₂).mpr hL₂) K

/-- Zero-flop kernel overlay formula: `(colMergeMatrix φ)ᵀ * K * colMergeMatrix ψ` sums `K i j`
over preimages `φ i = a` and `ψ j = b`. -/
theorem colMergeMatrix_kernel_apply {m₁ m₁' m₂ m₂' : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁'] [DecidableEq m₂'] (φ : m₁ → m₁') (ψ : m₂ → m₂')
    (K : Matrix m₁ m₂ ℝ) (a : m₁') (b : m₂') :
    ((colMergeMatrix φ)ᵀ * K * colMergeMatrix ψ) a b =
      ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ ψ j = b), K i j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colMergeMatrix_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_comm

/-- Symmetric specialization of the zero-flop kernel overlay formula. -/
theorem colMergeMatrix_symm_kernel_apply {m m' : Type*} [Fintype m] [DecidableEq m']
    (φ : m → m') (K : Matrix m m ℝ) (a b : m') :
    ((colMergeMatrix φ)ᵀ * K * colMergeMatrix φ) a b =
      ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = a),
        ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = b), K i j :=
  colMergeMatrix_kernel_apply φ φ K a b

end ColMergeInvariance

/-! ### 2. Horizontal Concatenation and Uniform-Block Matrix APIs -/

section BlockHelpers

/-- Horizontal concatenation `[A, B]` of two `Fin`-column matrices. -/
def hcat2 {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin N) (Fin (m + n)) ℝ := Matrix.of fun r ↦ Fin.append (A r) (B r)

/-- Definitional unfolding of `hcat2`. -/
theorem hcat2_def {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    hcat2 A B = Matrix.of fun r ↦ Fin.append (A r) (B r) := rfl
@[simp, grind =] theorem hcat2_castAdd {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (r : Fin N) (j : Fin m) :
    hcat2 A B r (Fin.castAdd n j) = A r j := Fin.append_left (A r) (B r) j
@[simp, grind =] theorem hcat2_natAdd {N m n : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (r : Fin N) (j : Fin n) :
    hcat2 A B r (Fin.natAdd m j) = B r j := Fin.append_right (A r) (B r) j
@[simp] theorem mul_hcat2 {M N m n : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    D * hcat2 A B = hcat2 (D * A) (D * B) := by
  ext r c; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c <;> simp [Matrix.mul_apply]

/-- Left-associated horizontal concatenation `[A, B, C]`. -/
def hcat3 {N a b c : ℕ} (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) : Matrix (Fin N) (Fin (a + b + c)) ℝ := hcat2 (hcat2 A B) C

/-- Definitional unfolding of `hcat3`. -/
theorem hcat3_def {N a b c : ℕ} (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) : hcat3 A B C = hcat2 (hcat2 A B) C := rfl
@[simp] theorem mul_hcat3 {M N a b c : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) : D * hcat3 A B C = hcat3 (D * A) (D * B) (D * C) := by
  simp [hcat3]

/-- Left-associated horizontal concatenation `[A, B, C, E]`. -/
def hcat4 {N a b c d : ℕ} (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) (E : Matrix (Fin N) (Fin d) ℝ) :
    Matrix (Fin N) (Fin (a + b + c + d)) ℝ := hcat2 (hcat3 A B C) E

/-- Definitional unfolding of `hcat4`. -/
theorem hcat4_def {N a b c d : ℕ} (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) (E : Matrix (Fin N) (Fin d) ℝ) :
    hcat4 A B C E = hcat2 (hcat3 A B C) E := rfl
@[simp] theorem mul_hcat4 {M N a b c d : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin a) ℝ) (B : Matrix (Fin N) (Fin b) ℝ)
    (C : Matrix (Fin N) (Fin c) ℝ) (E : Matrix (Fin N) (Fin d) ℝ) :
    D * hcat4 A B C E = hcat4 (D * A) (D * B) (D * C) (D * E) := by simp [hcat4]

/-- Vertical concatenation `[A; B]` of two `Fin`-row matrices. -/
def vcat2 {m₁ m₂ N : ℕ} (A : Matrix (Fin m₁) (Fin N) ℝ) (B : Matrix (Fin m₂) (Fin N) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

/-- Definitional unfolding of `vcat2`. -/
theorem vcat2_def {m₁ m₂ N : ℕ} (A : Matrix (Fin m₁) (Fin N) ℝ) (B : Matrix (Fin m₂) (Fin N) ℝ) :
    vcat2 A B = Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i := rfl
@[simp, grind =] theorem vcat2_castAdd {m₁ m₂ N : ℕ} (A : Matrix (Fin m₁) (Fin N) ℝ)
    (B : Matrix (Fin m₂) (Fin N) ℝ) (i : Fin m₁) (j : Fin N) :
    vcat2 A B (Fin.castAdd m₂ i) j = A i j := by simp [vcat2]
@[simp, grind =] theorem vcat2_natAdd {m₁ m₂ N : ℕ} (A : Matrix (Fin m₁) (Fin N) ℝ)
    (B : Matrix (Fin m₂) (Fin N) ℝ) (i : Fin m₂) (j : Fin N) :
    vcat2 A B (Fin.natAdd m₁ i) j = B i j := by simp [vcat2]
@[simp] theorem vcat2_transpose {m₁ m₂ N : ℕ} (A : Matrix (Fin m₁) (Fin N) ℝ)
    (B : Matrix (Fin m₂) (Fin N) ℝ) : (vcat2 A B)ᵀ = hcat2 Aᵀ Bᵀ := by
  ext r c; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) c <;> simp [vcat2, hcat2]
@[simp] theorem hcat2_transpose {N m₁ m₂ : ℕ} (A : Matrix (Fin N) (Fin m₁) ℝ)
    (B : Matrix (Fin N) (Fin m₂) ℝ) : (hcat2 A B)ᵀ = vcat2 Aᵀ Bᵀ := by
  ext r c; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) r <;> simp [vcat2, hcat2]

/-- Build a `Fin`-indexed `2 × 2` block matrix `[[A, B], [C, D]]`. -/
def matrixFromBlocks {N₁ N₂ M₁ M₂ : ℕ} (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B : Matrix (Fin N₁) (Fin M₂) ℝ) (C : Matrix (Fin N₂) (Fin M₁) ℝ)
    (D : Matrix (Fin N₂) (Fin M₂) ℝ) : Matrix (Fin (N₁ + N₂)) (Fin (M₁ + M₂)) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases (fun i₁ ↦ Fin.addCases (A i₁) (B i₁) j)
      (fun i₂ ↦ Fin.addCases (C i₂) (D i₂) j) i

/-- Definitional unfolding of `matrixFromBlocks`. -/
theorem matrixFromBlocks_def {N₁ N₂ M₁ M₂ : ℕ} (A : Matrix (Fin N₁) (Fin M₁) ℝ)
    (B : Matrix (Fin N₁) (Fin M₂) ℝ) (C : Matrix (Fin N₂) (Fin M₁) ℝ)
    (D : Matrix (Fin N₂) (Fin M₂) ℝ) :
    matrixFromBlocks A B C D = Matrix.of fun i j ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (A i₁) (B i₁) j)
        (fun i₂ ↦ Fin.addCases (C i₂) (D i₂) j) i := rfl

@[simp, grind =] theorem matrixFromBlocks_castAdd_castAdd {N₁ N₂ M₁ M₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₁) (Fin M₂) ℝ)
    (C : Matrix (Fin N₂) (Fin M₁) ℝ) (D : Matrix (Fin N₂) (Fin M₂) ℝ)
    (i : Fin N₁) (j : Fin M₁) :
    matrixFromBlocks A B C D (Fin.castAdd N₂ i) (Fin.castAdd M₂ j) = A i j := by
  simp [matrixFromBlocks]
@[simp, grind =] theorem matrixFromBlocks_castAdd_natAdd {N₁ N₂ M₁ M₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₁) (Fin M₂) ℝ)
    (C : Matrix (Fin N₂) (Fin M₁) ℝ) (D : Matrix (Fin N₂) (Fin M₂) ℝ)
    (i : Fin N₁) (j : Fin M₂) :
    matrixFromBlocks A B C D (Fin.castAdd N₂ i) (Fin.natAdd M₁ j) = B i j := by
  simp [matrixFromBlocks]
@[simp, grind =] theorem matrixFromBlocks_natAdd_castAdd {N₁ N₂ M₁ M₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₁) (Fin M₂) ℝ)
    (C : Matrix (Fin N₂) (Fin M₁) ℝ) (D : Matrix (Fin N₂) (Fin M₂) ℝ)
    (i : Fin N₂) (j : Fin M₁) :
    matrixFromBlocks A B C D (Fin.natAdd N₁ i) (Fin.castAdd M₂ j) = C i j := by
  simp [matrixFromBlocks]
@[simp, grind =] theorem matrixFromBlocks_natAdd_natAdd {N₁ N₂ M₁ M₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₁) (Fin M₂) ℝ)
    (C : Matrix (Fin N₂) (Fin M₁) ℝ) (D : Matrix (Fin N₂) (Fin M₂) ℝ)
    (i : Fin N₂) (j : Fin M₂) :
    matrixFromBlocks A B C D (Fin.natAdd N₁ i) (Fin.natAdd M₁ j) = D i j := by
  simp [matrixFromBlocks]
@[simp] theorem matrixFromBlocks_transpose {N₁ N₂ M₁ M₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin M₁) ℝ) (B : Matrix (Fin N₁) (Fin M₂) ℝ)
    (C : Matrix (Fin N₂) (Fin M₁) ℝ) (D : Matrix (Fin N₂) (Fin M₂) ℝ) :
    (matrixFromBlocks A B C D)ᵀ = matrixFromBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp

/-- Assemble `b` uniform `N × ma` column blocks into an `N × (b * ma)` matrix. -/
def blockCols {N b ma : ℕ} (B : Fin b → Matrix (Fin N) (Fin ma) ℝ) :
    Matrix (Fin N) (Fin (b * ma)) ℝ :=
  Matrix.of fun r c ↦ let p := finProdFinEquiv.symm c; B p.1 r p.2
/-- Extract the `k`-th `N × ma` column block from an `N × (b * ma)` matrix. -/
def colBlock {N b ma : ℕ} (M : Matrix (Fin N) (Fin (b * ma)) ℝ) (k : Fin b) :
    Matrix (Fin N) (Fin ma) ℝ := M.submatrix id fun j ↦ finProdFinEquiv (k, j)
@[simp, grind =] theorem blockCols_apply {N b ma : ℕ} (B : Fin b → Matrix (Fin N) (Fin ma) ℝ)
    (r : Fin N) (k : Fin b) (j : Fin ma) :
    blockCols B r (finProdFinEquiv (k, j)) = B k r j := by
  dsimp only [blockCols, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
@[simp] theorem colBlock_blockCols {N b ma : ℕ} (B : Fin b → Matrix (Fin N) (Fin ma) ℝ)
    (k : Fin b) : colBlock (blockCols B) k = B k := by ext r j; simp [colBlock]
@[simp] theorem blockCols_colBlock {N b ma : ℕ} (M : Matrix (Fin N) (Fin (b * ma)) ℝ) :
    blockCols (colBlock M) = M := by
  ext r c; dsimp only [blockCols, colBlock, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  rw [Equiv.apply_symm_apply]
@[simp] theorem mul_blockCols {M N b ma : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (B : Fin b → Matrix (Fin N) (Fin ma) ℝ) : D * blockCols B = blockCols fun k ↦ D * B k := by
  ext r c; rw [← finProdFinEquiv.apply_symm_apply c]; simp [Matrix.mul_apply]
@[simp] theorem colBlock_mul {M N b ma : ℕ} (D : Matrix (Fin M) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin (b * ma)) ℝ) (k : Fin b) :
    colBlock (D * A) k = D * colBlock A k := by ext r j; simp [colBlock, Matrix.mul_apply]

/-- Concatenate two uniform-block column matrices `[A, B]` of `b₁` and `b₂` blocks of width `ma`. -/
def appendBlockCols {N b₁ b₂ ma : ℕ} (A : Matrix (Fin N) (Fin (b₁ * ma)) ℝ)
    (B : Matrix (Fin N) (Fin (b₂ * ma)) ℝ) : Matrix (Fin N) (Fin ((b₁ + b₂) * ma)) ℝ :=
  blockCols fun k ↦ if h : k.1 < b₁ then colBlock A ⟨k.1, h⟩ else colBlock B ⟨k.1 - b₁, by omega⟩

/-- Lift a block-index map `f : Fin b → Fin b'` to column indices `Fin (b * ma) → Fin (b' * ma)`. -/
def liftBlockMap {b b' ma : ℕ} (f : Fin b → Fin b') : Fin (b * ma) → Fin (b' * ma) :=
  fun c ↦ finProdFinEquiv (f (finProdFinEquiv.symm c).1, (finProdFinEquiv.symm c).2)
@[simp, grind =] theorem liftBlockMap_apply {b b' ma : ℕ} (f : Fin b → Fin b') (k : Fin b)
    (j : Fin ma) : liftBlockMap f (finProdFinEquiv (k, j)) = finProdFinEquiv (f k, j) := by
  dsimp only [liftBlockMap]; rw [Equiv.symm_apply_apply]

/-- Columnwise equality for `blockCols` under a block-index map `f : Fin b → Fin b'`. -/
theorem blockCols_eq_comp_liftBlockMap {N b b' ma : ℕ}
    {B : Fin b → Matrix (Fin N) (Fin ma) ℝ} {B' : Fin b' → Matrix (Fin N) (Fin ma) ℝ}
    {f : Fin b → Fin b'} (h : ∀ k, B k = B' (f k)) (r : Fin N) (c : Fin (b * ma)) :
    blockCols B r c = blockCols B' r (liftBlockMap f c) := by
  rw [← finProdFinEquiv.apply_symm_apply c, blockCols_apply, liftBlockMap_apply,
    blockCols_apply, h]

/-- Extract the `(p, q)` uniform `ma × ma` block of a `(b₁ * ma) × (b₂ * ma)` matrix. -/
def blockSub {b₁ b₂ ma : ℕ} (K : Matrix (Fin (b₁ * ma)) (Fin (b₂ * ma)) ℝ)
    (p : Fin b₁) (q : Fin b₂) : Matrix (Fin ma) (Fin ma) ℝ :=
  Matrix.of fun i j ↦ K (finProdFinEquiv (p, i)) (finProdFinEquiv (q, j))
/-- Assemble a `b₁ × b₂` grid of `ma × ma` blocks into a `(b₁ * ma) × (b₂ * ma)` matrix. -/
def ofBlocks {b₁ b₂ ma : ℕ} (B : Fin b₁ → Fin b₂ → Matrix (Fin ma) (Fin ma) ℝ) :
    Matrix (Fin (b₁ * ma)) (Fin (b₂ * ma)) ℝ :=
  Matrix.of fun i j ↦
    let pi := finProdFinEquiv.symm i; let pj := finProdFinEquiv.symm j; B pi.1 pj.1 pi.2 pj.2
@[simp] theorem blockSub_ofBlocks {b₁ b₂ ma : ℕ}
    (B : Fin b₁ → Fin b₂ → Matrix (Fin ma) (Fin ma) ℝ) (p : Fin b₁) (q : Fin b₂) :
    blockSub (ofBlocks B) p q = B p q := by
  ext i j; dsimp only [blockSub, ofBlocks, Matrix.of_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
@[simp] theorem blockSub_transpose {b₁ b₂ ma : ℕ} (K : Matrix (Fin (b₁ * ma)) (Fin (b₂ * ma)) ℝ)
    (p : Fin b₂) (q : Fin b₁) : blockSub Kᵀ p q = (blockSub K q p)ᵀ := rfl
@[simp] theorem blockSub_neg {b₁ b₂ ma : ℕ} (K : Matrix (Fin (b₁ * ma)) (Fin (b₂ * ma)) ℝ)
    (p : Fin b₁) (q : Fin b₂) : blockSub (-K) p q = -(blockSub K p q) := rfl

/-- Blockwise characterization of symmetry for `(b * ma) × (b * ma)` matrices. -/
theorem isSymm_iff_blockSub {b ma : ℕ} (K : Matrix (Fin (b * ma)) (Fin (b * ma)) ℝ) :
    K.IsSymm ↔ ∀ p q : Fin b, (blockSub K p q)ᵀ = blockSub K q p := by
  constructor
  · intro h p q; rw [← blockSub_transpose, h.eq]
  · intro h; rw [Matrix.IsSymm]; ext i j
    rw [← finProdFinEquiv.apply_symm_apply i, ← finProdFinEquiv.apply_symm_apply j]
    have hpq := congrFun (congrFun (h (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
    simpa [blockSub, Matrix.transpose_apply] using hpq

private theorem filter_liftBlockMap_eq {b b' ma : ℕ} (f : Fin b → Fin b') (a : Fin b')
    (i : Fin ma) :
    (Finset.univ.filter fun x : Fin (b * ma) ↦ liftBlockMap f x = finProdFinEquiv (a, i)) =
    (Finset.univ.filter fun p : Fin b ↦ f p = a).map
      ⟨fun p ↦ finProdFinEquiv (p, i), fun _ _ h ↦
        (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1⟩ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hx; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (finProdFinEquiv.injective hx)
    refine ⟨(finProdFinEquiv.symm x).1, h1, ?_⟩
    calc finProdFinEquiv ((finProdFinEquiv.symm x).1, i)
        = finProdFinEquiv ((finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2) := by rw [h2]
      _ = x := finProdFinEquiv.apply_symm_apply x
  · rintro ⟨p, hp, rfl⟩
    change liftBlockMap f (finProdFinEquiv (p, i)) = finProdFinEquiv (a, i)
    rw [liftBlockMap_apply, hp]

/-- Block-level overlay formula for `liftBlockMap`. -/
theorem blockSub_colMerge_liftBlockMap {b₁ b₁' b₂ b₂' ma : ℕ} (f₁ : Fin b₁ → Fin b₁')
    (f₂ : Fin b₂ → Fin b₂') (K : Matrix (Fin (b₁ * ma)) (Fin (b₂ * ma)) ℝ)
    (a : Fin b₁') (b : Fin b₂') :
    blockSub ((colMergeMatrix (liftBlockMap f₁))ᵀ * K * colMergeMatrix (liftBlockMap f₂)) a b =
      ∑ p ∈ Finset.univ.filter (fun p ↦ f₁ p = a),
        ∑ q ∈ Finset.univ.filter (fun q ↦ f₂ q = b), blockSub K p q := by
  ext i j
  simp only [blockSub, Matrix.of_apply, colMergeMatrix_kernel_apply, Matrix.sum_apply,
    filter_liftBlockMap_eq, Finset.sum_map]
  rfl

end BlockHelpers

/-! ### 3. Concrete `k = 2` Deflation -/

section Step2Deflation

variable {N ma : ℕ}

/-- Step-1 `G` low-rank factor `L_1^G = [L_{10}^A, D_0^{AGHG} L_{20}^A]`. -/
def step1LG (d0_AGHG : Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    Matrix (Fin N) (Fin (2 * ma)) ℝ := blockCols ![l10, d0_AGHG * l20]

/-- Step-1 `H` low-rank factor `L_1^H = [L_{20}^A, D_0^{A^\top HGH} L_{10}^A]`. -/
def step1LH (d0_AT_HGH : Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    Matrix (Fin N) (Fin (2 * ma)) ℝ := blockCols ![l20, d0_AT_HGH * l10]

/-- Step-1 left `A` low-rank factor `L_{11}^A = [L_{10}^A, D_0^{AGH} L_{10}^A]`. -/
def step1L1A (d0_AGH : Matrix (Fin N) (Fin N) ℝ) (l10 : Matrix (Fin N) (Fin ma) ℝ) :
    Matrix (Fin N) (Fin (2 * ma)) ℝ := blockCols ![l10, d0_AGH * l10]

/-- Step-1 right `A` low-rank factor `L_{21}^A = [L_{20}^A, D_0^{A^\top HG} L_{20}^A]`. -/
def step1L2A (d0_AT_HG : Matrix (Fin N) (Fin N) ℝ) (l20 : Matrix (Fin N) (Fin ma) ℝ) :
    Matrix (Fin N) (Fin (2 * ma)) ℝ := blockCols ![l20, d0_AT_HG * l20]

/-- Un-deflated step-2 `G` low-rank factor `L_2^G` of width `10 * ma`. -/
def rawL2G (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (10 * ma)) ℝ :=
  blockCols ![l10, d0_AGHG * l20, l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20),
    d1_AGHG * l20, d1_AGHG * (d0_AT_HGH * l10), d1_AGHG * l20, d1_AGHG * (d0_AT_HG * l20)]

/-- Un-deflated step-2 left `A` low-rank factor `L_{12}^A` of width `8 * ma`. -/
def rawL12A (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  blockCols ![l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20), d1_AGHG * l20,
    d1_AGHG * (d0_AT_HGH * l10), d1_AGH * l10, d1_AGH * (d0_AGH * l10)]

/-- Un-deflated step-2 `H` low-rank factor `L_2^H` of width `10 * ma`. -/
def rawL2H (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (10 * ma)) ℝ :=
  rawL2G d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10

/-- Un-deflated step-2 right `A` low-rank factor `L_{22}^A` of width `8 * ma`. -/
def rawL22A (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  rawL12A d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10

/-- Equivalence of `rawL2G` with `[L_1^G, L_{11}^A, D_1^{AGH} L_1^G, D_1^{AGHG} L_1^H,
D_1^{AGHG} L_{21}^A]`. -/
theorem rawL2G_eq_append
    (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (appendBlockCols (step1LG d0_AGHG l10 l20) (step1L1A d0_AGH l10))
            (d1_AGH * step1LG d0_AGHG l10 l20))
          (d1_AGHG * step1LH d0_AT_HGH l10 l20))
        (d1_AGHG * step1L2A d0_AT_HG l20) := by
  rw [rawL2G, ← blockCols_colBlock (appendBlockCols _ _)]
  apply congrArg blockCols; ext k r j
  fin_cases k <;> simp [appendBlockCols, step1LG, step1L1A, step1LH, step1L2A]

/-- Equivalence of `rawL12A` with `[L_{11}^A, D_1^{AGH} L_1^G, D_1^{AGHG} L_1^H,
D_1^{AGH} L_{11}^A]`. -/
theorem rawL12A_eq_append (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (step1L1A d0_AGH l10) (d1_AGH * step1LG d0_AGHG l10 l20))
          (d1_AGHG * step1LH d0_AT_HGH l10 l20))
        (d1_AGH * step1L1A d0_AGH l10) := by
  rw [rawL12A, ← blockCols_colBlock (appendBlockCols _ _)]
  apply congrArg blockCols; ext k r j
  fin_cases k <;> simp [appendBlockCols, step1LG, step1L1A, step1LH]

/-- Equivalence of `rawL2H` with `[L_1^H, L_{21}^A, D_1^{A^\top HG} L_1^H,
D_1^{A^\top HGH} L_1^G, D_1^{A^\top HGH} L_{11}^A]`. -/
theorem rawL2H_eq_append (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (appendBlockCols (step1LH d0_AT_HGH l10 l20) (step1L2A d0_AT_HG l20))
            (d1_AT_HG * step1LH d0_AT_HGH l10 l20))
          (d1_AT_HGH * step1LG d0_AGHG l10 l20))
        (d1_AT_HGH * step1L1A d0_AGH l10) :=
  rawL2G_eq_append d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10

/-- Equivalence of `rawL22A` with `[L_{21}^A, D_1^{A^\top HG} L_1^H,
D_1^{A^\top HGH} L_1^G, D_1^{A^\top HG} L_{21}^A]`. -/
theorem rawL22A_eq_append (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (step1L2A d0_AT_HG l20) (d1_AT_HG * step1LH d0_AT_HGH l10 l20))
          (d1_AT_HGH * step1LG d0_AGHG l10 l20))
        (d1_AT_HG * step1L2A d0_AT_HG l20) :=
  rawL12A_eq_append d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10

/-- Block-level deflation map `Fin 10 → Fin 8` for `L_2^G` and `L_2^H`. -/
def deflateBlockMap2G : Fin 10 → Fin 8 := ![1, 0, 1, 2, 3, 4, 5, 6, 5, 7]
/-- Column-index deflation map `Fin (10 * ma) → Fin (8 * ma)` for `L_2^G` and `L_2^H`. -/
def deflateMap2G (ma : ℕ) : Fin (10 * ma) → Fin (8 * ma) := liftBlockMap deflateBlockMap2G
/-- Definitional unfolding of `deflateMap2G`. -/
theorem deflateMap2G_def (ma : ℕ) : deflateMap2G ma = liftBlockMap deflateBlockMap2G := rfl
@[simp, grind =] theorem deflateMap2G_apply (ma : ℕ) (k : Fin 10) (j : Fin ma) :
    deflateMap2G ma (finProdFinEquiv (k, j)) = finProdFinEquiv (deflateBlockMap2G k, j) := by
  rw [deflateMap2G, liftBlockMap_apply]

/-- Block-level deflation map `Fin 8 → Fin 7` for `L_{12}^A` and `L_{22}^A`. -/
def deflateBlockMap2A : Fin 8 → Fin 7 := ![0, 1, 2, 3, 4, 5, 2, 6]
/-- Column-index deflation map `Fin (8 * ma) → Fin (7 * ma)` for `L_{12}^A` and `L_{22}^A`. -/
def deflateMap2A (ma : ℕ) : Fin (8 * ma) → Fin (7 * ma) := liftBlockMap deflateBlockMap2A
/-- Definitional unfolding of `deflateMap2A`. -/
theorem deflateMap2A_def (ma : ℕ) : deflateMap2A ma = liftBlockMap deflateBlockMap2A := rfl
@[simp, grind =] theorem deflateMap2A_apply (ma : ℕ) (k : Fin 8) (j : Fin ma) :
    deflateMap2A ma (finProdFinEquiv (k, j)) = finProdFinEquiv (deflateBlockMap2A k, j) := by
  rw [deflateMap2A, liftBlockMap_apply]

/-- Deflated step-2 `G` low-rank factor `L_2^{Gd}` of width `8 * ma`. -/
def deflateL2G (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  blockCols ![d0_AGHG * l20, l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20),
    d1_AGHG * l20, d1_AGHG * (d0_AT_HGH * l10), d1_AGHG * (d0_AT_HG * l20)]

/-- Definitional unfolding of `deflateL2G`. -/
theorem deflateL2G_def (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 =
      blockCols ![d0_AGHG * l20, l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20),
        d1_AGHG * l20, d1_AGHG * (d0_AT_HGH * l10), d1_AGHG * (d0_AT_HG * l20)] := rfl

/-- Deflated step-2 left `A` low-rank factor `L_{12}^{Ad}` of width `7 * ma`. -/
def deflateL12A (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (7 * ma)) ℝ :=
  blockCols ![l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20), d1_AGHG * l20,
    d1_AGHG * (d0_AT_HGH * l10), d1_AGH * (d0_AGH * l10)]

/-- Definitional unfolding of `deflateL12A`. -/
theorem deflateL12A_def (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 =
      blockCols ![l10, d0_AGH * l10, d1_AGH * l10, d1_AGH * (d0_AGHG * l20), d1_AGHG * l20,
        d1_AGHG * (d0_AT_HGH * l10), d1_AGH * (d0_AGH * l10)] := rfl

/-- Deflated step-2 `H` low-rank factor `L_2^{Hd}` of width `8 * ma`. -/
def deflateL2H (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (8 * ma)) ℝ :=
  deflateL2G d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10

/-- Definitional unfolding of `deflateL2H`. -/
theorem deflateL2H_def (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      deflateL2G d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10 := rfl

/-- Deflated step-2 right `A` low-rank factor `L_{22}^{Ad}` of width `7 * ma`. -/
def deflateL22A (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) : Matrix (Fin N) (Fin (7 * ma)) ℝ :=
  deflateL12A d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10

/-- Definitional unfolding of `deflateL22A`. -/
theorem deflateL22A_def (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      deflateL12A d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10 := rfl

/-- Column-merge identity `L_2^G = L_2^{Gd} * (colMergeMatrix (deflateMap2G ma))ᵀ`. -/
theorem rawL2G_eq_deflateL2G_mul_merge (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 =
      deflateL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 *
        (colMergeMatrix (deflateMap2G ma))ᵀ := by
  rw [eq_mul_colMergeMatrix_transpose_iff]; intro r c
  refine blockCols_eq_comp_liftBlockMap (fun k ↦ ?_) r c; fin_cases k <;> rfl

/-- Column-merge identity `L_2^H = L_2^{Hd} * (colMergeMatrix (deflateMap2G ma))ᵀ`. -/
theorem rawL2H_eq_deflateL2H_mul_merge (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      deflateL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 *
        (colMergeMatrix (deflateMap2G ma))ᵀ :=
  rawL2G_eq_deflateL2G_mul_merge d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10
/-- Column-merge identity `L_{12}^A = L_{12}^{Ad} * (colMergeMatrix (deflateMap2A ma))ᵀ`. -/
theorem rawL12A_eq_deflateL12A_mul_merge (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 =
      deflateL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 *
        (colMergeMatrix (deflateMap2A ma))ᵀ := by
  rw [eq_mul_colMergeMatrix_transpose_iff]; intro r c
  refine blockCols_eq_comp_liftBlockMap (fun k ↦ ?_) r c; fin_cases k <;> rfl
/-- Column-merge identity `L_{22}^A = L_{22}^{Ad} * (colMergeMatrix (deflateMap2A ma))ᵀ`. -/
theorem rawL22A_eq_deflateL22A_mul_merge (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      deflateL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 *
        (colMergeMatrix (deflateMap2A ma))ᵀ :=
  rawL12A_eq_deflateL12A_mul_merge d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10
/-- Deflated step-2 `G` kernel `K_2^{Gd} = P_Gᵀ * K_2^G * P_G`. -/
def deflateK2G (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) :
    Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ :=
  (colMergeMatrix (deflateMap2G ma))ᵀ * K * colMergeMatrix (deflateMap2G ma)
/-- Definitional unfolding of `deflateK2G`. -/
theorem deflateK2G_def (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) : deflateK2G K =
    (colMergeMatrix (deflateMap2G ma))ᵀ * K * colMergeMatrix (deflateMap2G ma) := rfl
@[simp, grind =] theorem deflateK2G_apply (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ)
    (i j : Fin (8 * ma)) : deflateK2G K i j =
      ((colMergeMatrix (deflateMap2G ma))ᵀ * K * colMergeMatrix (deflateMap2G ma)) i j := rfl
/-- Deflated step-2 `H` kernel `K_2^{Hd} = P_Gᵀ * K_2^H * P_G`. -/
def deflateK2H (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) :
    Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ := deflateK2G K
/-- Definitional unfolding of `deflateK2H`. -/
theorem deflateK2H_def (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) : deflateK2H K =
    (colMergeMatrix (deflateMap2G ma))ᵀ * K * colMergeMatrix (deflateMap2G ma) := rfl
@[simp, grind =] theorem deflateK2H_apply (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ)
    (i j : Fin (8 * ma)) : deflateK2H K i j =
      ((colMergeMatrix (deflateMap2G ma))ᵀ * K * colMergeMatrix (deflateMap2G ma)) i j := rfl

/-- Deflated step-2 `A` kernel `K_2^{Ad} = P_Aᵀ * K_2^A * P_A`. -/
def deflateK2A (K : Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ) :
    Matrix (Fin (7 * ma)) (Fin (7 * ma)) ℝ :=
  (colMergeMatrix (deflateMap2A ma))ᵀ * K * colMergeMatrix (deflateMap2A ma)
/-- Definitional unfolding of `deflateK2A`. -/
theorem deflateK2A_def (K : Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ) : deflateK2A K =
    (colMergeMatrix (deflateMap2A ma))ᵀ * K * colMergeMatrix (deflateMap2A ma) := rfl
@[simp, grind =] theorem deflateK2A_apply (K : Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ)
    (i j : Fin (7 * ma)) : deflateK2A K i j =
      ((colMergeMatrix (deflateMap2A ma))ᵀ * K * colMergeMatrix (deflateMap2A ma)) i j := rfl

/-- Exact step-2 `G` reconstruction invariance. -/
theorem deflateK2G_reconstruct (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ)
    (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) :
    rawL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 * K *
        (rawL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20)ᵀ =
      deflateL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 * deflateK2G K *
        (deflateL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20)ᵀ :=
  reconstruct_eq_of_colMerge_matrix
    (rawL2G_eq_deflateL2G_mul_merge d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20) K

/-- Exact step-2 `H` reconstruction invariance. -/
theorem deflateK2H_reconstruct (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ)
    (K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ) :
    rawL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 * K *
        (rawL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20)ᵀ =
      deflateL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 * deflateK2H K *
        (deflateL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20)ᵀ :=
  deflateK2G_reconstruct d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10 K

/-- Exact step-2 `A` reconstruction invariance. -/
theorem deflateK2A_reconstruct (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG d1_AT_HG
    d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ)
    (K : Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ) :
    rawL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 * K *
        (rawL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20)ᵀ =
      deflateL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 * deflateK2A K *
        (deflateL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20)ᵀ :=
  reconstruct_asym_eq_of_colMerge_matrix
    (rawL12A_eq_deflateL12A_mul_merge d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20)
    (rawL22A_eq_deflateL22A_mul_merge d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20) K

/-- Step-2 deflation preserves symmetry of `K_2^G`. -/
theorem deflateK2G_isSymm {K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ} (hK : K.IsSymm) :
    (deflateK2G K).IsSymm := isSymm_colMerge_kernel (colMergeMatrix (deflateMap2G ma)) hK

/-- Step-2 deflation preserves symmetry of `K_2^H`. -/
theorem deflateK2H_isSymm {K : Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ} (hK : K.IsSymm) :
    (deflateK2H K).IsSymm := deflateK2G_isSymm hK

/-- Three-part decomposition of `L_2^{Gd}`: `[L_2^{Gd}(1), L_2^{Gd}(2), L_2^{Gd}(3)]`. -/
theorem deflateL2G_threeParts (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL2G d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AGH d1_AGHG l10 l20 =
      appendBlockCols
        (appendBlockCols (blockCols ![d0_AGHG * l20])
          (appendBlockCols
            (appendBlockCols (step1L1A d0_AGH l10) (d1_AGH * step1LG d0_AGHG l10 l20))
            (d1_AGHG * step1LH d0_AT_HGH l10 l20)))
        (blockCols ![d1_AGHG * (d0_AT_HG * l20)]) := by
  rw [deflateL2G, ← blockCols_colBlock (appendBlockCols _ _)]
  apply congrArg blockCols; ext k r j
  fin_cases k <;> simp [appendBlockCols, step1L1A, step1LG, step1LH]

/-- Two-part decomposition of `L_{12}^{Ad}` sharing `L_2^{Gd}(2)`. -/
theorem deflateL12A_twoParts (d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL12A d0_AGH d0_AGHG d0_AT_HGH d1_AGH d1_AGHG l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (step1L1A d0_AGH l10) (d1_AGH * step1LG d0_AGHG l10 l20))
          (d1_AGHG * step1LH d0_AT_HGH l10 l20))
        (blockCols ![d1_AGH * (d0_AGH * l10)]) := by
  rw [deflateL12A, ← blockCols_colBlock (appendBlockCols _ _)]
  apply congrArg blockCols; ext k r j
  fin_cases k <;> simp [appendBlockCols, step1L1A, step1LG, step1LH]

/-- Three-part decomposition of `L_2^{Hd}`: `[L_2^{Hd}(1), L_2^{Hd}(2), L_2^{Hd}(3)]`. -/
theorem deflateL2H_threeParts (d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH :
    Matrix (Fin N) (Fin N) ℝ) (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL2H d0_AGH d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      appendBlockCols
        (appendBlockCols (blockCols ![d0_AT_HGH * l10])
          (appendBlockCols
            (appendBlockCols (step1L2A d0_AT_HG l20) (d1_AT_HG * step1LH d0_AT_HGH l10 l20))
            (d1_AT_HGH * step1LG d0_AGHG l10 l20)))
        (blockCols ![d1_AT_HGH * (d0_AGH * l10)]) :=
  deflateL2G_threeParts d0_AT_HG d0_AT_HGH d0_AGHG d0_AGH d1_AT_HG d1_AT_HGH l20 l10

/-- Two-part decomposition of `L_{22}^{Ad}` sharing `L_2^{Hd}(2)`. -/
theorem deflateL22A_twoParts
    (d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    deflateL22A d0_AGHG d0_AT_HGH d0_AT_HG d1_AT_HG d1_AT_HGH l10 l20 =
      appendBlockCols
        (appendBlockCols
          (appendBlockCols (step1L2A d0_AT_HG l20) (d1_AT_HG * step1LH d0_AT_HGH l10 l20))
          (d1_AT_HGH * step1LG d0_AGHG l10 l20))
        (blockCols ![d1_AT_HG * (d0_AT_HG * l20)]) :=
  deflateL12A_twoParts d0_AT_HG d0_AT_HGH d0_AGHG d1_AT_HG d1_AT_HGH l20 l10

/-- Partition of `Fin 10` into the four block groups `(2, 2, 4, 2)` of `K_2^G` and `K_2^H`. -/
def split10 : Fin 10 → (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 2)
  | ⟨0, _⟩ => .inl (.inl 0) | ⟨1, _⟩ => .inl (.inl 1)
  | ⟨2, _⟩ => .inl (.inr 0) | ⟨3, _⟩ => .inl (.inr 1)
  | ⟨4, _⟩ => .inr (.inl 0) | ⟨5, _⟩ => .inr (.inl 1)
  | ⟨6, _⟩ => .inr (.inl 2) | ⟨7, _⟩ => .inr (.inl 3)
  | ⟨8, _⟩ => .inr (.inr 0) | ⟨9, _⟩ => .inr (.inr 1)

/-- Partition of `Fin 8` into the three block groups `(2, 4, 2)` of `K_2^A`. -/
def split8 : Fin 8 → Fin 2 ⊕ (Fin 4 ⊕ Fin 2)
  | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 1
  | ⟨2, _⟩ => .inr (.inl 0) | ⟨3, _⟩ => .inr (.inl 1)
  | ⟨4, _⟩ => .inr (.inl 2) | ⟨5, _⟩ => .inr (.inl 3)
  | ⟨6, _⟩ => .inr (.inr 0) | ⟨7, _⟩ => .inr (.inr 1)

/-- Concrete `10 × 10`-block kernel `K_2^G`. -/
def mkKernel2G (k1G k1AGHGAT : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGHG : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1GHG : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ :=
  ofBlocks fun p q ↦ match split10 p, split10 q with
    | .inl (.inl a), .inl (.inl b) => blockSub k1G a b
    | .inl (.inr a), .inl (.inr b) => blockSub k1AGHGAT a b
    | .inl (.inr a), .inr (.inl b) => blockSub k1AGHG a b
    | .inl (.inr a), .inr (.inr b) => blockSub k1A a b
    | .inr (.inl a), .inl (.inr b) => blockSub k1AGHGᵀ a b
    | .inr (.inl a), .inr (.inl b) => blockSub (-k1GHG) a b
    | .inr (.inr a), .inl (.inr b) => blockSub k1Aᵀ a b
    | _, _ => 0

/-- Symmetry of `mkKernel2G` when `K_1^G`, `K_1^{AGHGA^\top}`, and `K_1^{GHG}` are symmetric. -/
theorem mkKernel2G_isSymm {k1G k1AGHGAT : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ}
    (k1AGHG : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    {k1GHG : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ}
    (hk1G : k1G.IsSymm) (hk1AGHGAT : k1AGHGAT.IsSymm) (hk1GHG : k1GHG.IsSymm) :
    (mkKernel2G k1G k1AGHGAT k1AGHG k1A k1GHG).IsSymm := by
  rw [isSymm_iff_blockSub]; intro p q; simp only [mkKernel2G, blockSub_ofBlocks]
  rcases split10 p with (a | a) | (a | a) <;> rcases split10 q with (b | b) | (b | b) <;>
    dsimp only <;>
    try simp only [Matrix.transpose_zero, blockSub_transpose, Matrix.transpose_transpose]
  · exact (isSymm_iff_blockSub k1G).mp hk1G a b
  · exact (isSymm_iff_blockSub k1AGHGAT).mp hk1AGHGAT a b
  · exact (isSymm_iff_blockSub (-k1GHG)).mp hk1GHG.neg a b

/-- Concrete `10 × 10`-block kernel `K_2^H`. -/
def mkKernel2H (k1H k1AT_HGHA : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AT_HGH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ)
    (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1HGH : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    Matrix (Fin (10 * ma)) (Fin (10 * ma)) ℝ := mkKernel2G k1H k1AT_HGHA k1AT_HGH k1Aᵀ k1HGH

/-- Symmetry of `mkKernel2H`. -/
theorem mkKernel2H_isSymm {k1H k1AT_HGHA : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ}
    (k1AT_HGH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ)
    (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    {k1HGH : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ}
    (hk1H : k1H.IsSymm) (hk1AT_HGHA : k1AT_HGHA.IsSymm) (hk1HGH : k1HGH.IsSymm) :
    (mkKernel2H k1H k1AT_HGHA k1AT_HGH k1A k1HGH).IsSymm :=
  mkKernel2G_isSymm k1AT_HGH k1Aᵀ hk1H hk1AT_HGHA hk1HGH

/-- Concrete `8 × 8`-block kernel `K_2^A`. -/
def mkKernel2A (k1AGHA : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AT_GH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ)
    (k1GH : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) : Matrix (Fin (8 * ma)) (Fin (8 * ma)) ℝ :=
  ofBlocks fun p q ↦ match split8 p, split8 q with
    | .inl a, .inl b => blockSub k1AGHA a b
    | .inl a, .inr (.inl b) => blockSub k1AGH a b
    | .inl a, .inr (.inr b) => blockSub k1A a b
    | .inr (.inl a), .inl b => blockSub k1AT_GHᵀ a b
    | .inr (.inl a), .inr (.inl b) => blockSub (-k1GH) a b
    | .inr (.inr a), .inl b => blockSub k1A a b
    | _, _ => 0

private theorem sum_filter_pair {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    {p : α → Prop} [DecidablePred p] (f : α → M) {a b : α}
    (h : Finset.univ.filter p = {a, b}) (hne : a ≠ b) :
    ∑ x ∈ Finset.univ.filter p, f x = f a + f b := by rw [h, Finset.sum_pair hne]

private theorem sum_filter_single {α M : Type*} [Fintype α] [AddCommMonoid M]
    {p : α → Prop} [DecidablePred p] (f : α → M) {a : α} (h : Finset.univ.filter p = {a}) :
    ∑ x ∈ Finset.univ.filter p, f x = f a := by rw [h, Finset.sum_singleton]

/-- Overlay identity in block `(1, 1)` of `deflateK2G (mkKernel2G ...)`. -/
theorem deflateK2G_mkKernel2G_block11 (k1G k1AGHGAT : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGHG : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1GHG : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    blockSub (deflateK2G (mkKernel2G k1G k1AGHGAT k1AGHG k1A k1GHG)) 1 1 =
      blockSub k1G 0 0 + blockSub k1AGHGAT 0 0 := by
  rw [deflateK2G_def, deflateMap2G_def, blockSub_colMerge_liftBlockMap]
  have hf : (Finset.univ.filter fun p : Fin 10 ↦ deflateBlockMap2G p = 1) = {0, 2} := by decide
  rw [sum_filter_pair _ hf (by decide), sum_filter_pair _ hf (by decide),
    sum_filter_pair _ hf (by decide)]
  simp [mkKernel2G, split10]

/-- Overlay identity in block `(1, 5)` of `deflateK2G (mkKernel2G ...)`. -/
theorem deflateK2G_mkKernel2G_block15 (k1G k1AGHGAT : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGHG : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1GHG : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    blockSub (deflateK2G (mkKernel2G k1G k1AGHGAT k1AGHG k1A k1GHG)) 1 5 =
      blockSub k1AGHG 0 2 + blockSub k1A 0 0 := by
  rw [deflateK2G_def, deflateMap2G_def, blockSub_colMerge_liftBlockMap]
  have hf1 : (Finset.univ.filter fun p : Fin 10 ↦ deflateBlockMap2G p = 1) = {0, 2} := by decide
  have hf5 : (Finset.univ.filter fun q : Fin 10 ↦ deflateBlockMap2G q = 5) = {6, 8} := by decide
  rw [sum_filter_pair _ hf1 (by decide), sum_filter_pair _ hf5 (by decide),
    sum_filter_pair _ hf5 (by decide)]
  simp [mkKernel2G, split10]

/-- Overlay identity in block `(2, 5)` of `deflateK2G (mkKernel2G ...)`. -/
theorem deflateK2G_mkKernel2G_block25 (k1G k1AGHGAT : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGHG : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1GHG : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    blockSub (deflateK2G (mkKernel2G k1G k1AGHGAT k1AGHG k1A k1GHG)) 2 5 =
      blockSub k1AGHG 1 2 + blockSub k1A 1 0 := by
  rw [deflateK2G_def, deflateMap2G_def, blockSub_colMerge_liftBlockMap]
  have hf2 : (Finset.univ.filter fun p : Fin 10 ↦ deflateBlockMap2G p = 2) = {3} := by decide
  have hf5 : (Finset.univ.filter fun q : Fin 10 ↦ deflateBlockMap2G q = 5) = {6, 8} := by decide
  rw [sum_filter_single _ hf2, sum_filter_pair _ hf5 (by decide)]
  simp [mkKernel2G, split10]

/-- Overlay identity in column block `2` of `deflateK2A (mkKernel2A ...)`. -/
theorem deflateK2A_mkKernel2A_blockCol2 (a : Fin 2)
    (k1AGHA : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AT_GH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ)
    (k1GH : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    blockSub (deflateK2A (mkKernel2A k1AGHA k1AGH k1A k1AT_GH k1GH)) ⟨a.1, by omega⟩ 2 =
      blockSub k1AGH a 0 + blockSub k1A a 0 := by
  rw [deflateK2A_def, deflateMap2A_def, blockSub_colMerge_liftBlockMap]
  have hf2 : (Finset.univ.filter fun q : Fin 8 ↦ deflateBlockMap2A q = 2) = {2, 6} := by decide
  rcases a with ⟨_ | _ | a, ha⟩
  · have hf0 : (Finset.univ.filter fun p : Fin 8 ↦ deflateBlockMap2A p = 0) = {0} := by decide
    have hl : (⟨(⟨0, ha⟩ : Fin 2).1, by omega⟩ : Fin 7) = 0 := rfl
    have hr : (⟨0, ha⟩ : Fin 2) = 0 := rfl
    rw [hl, hr, sum_filter_single _ hf0, sum_filter_pair _ hf2 (by decide)]
    simp [mkKernel2A, split8]
  · have hf1 : (Finset.univ.filter fun p : Fin 8 ↦ deflateBlockMap2A p = 1) = {1} := by decide
    have hl : (⟨(⟨0 + 1, ha⟩ : Fin 2).1, by omega⟩ : Fin 7) = 1 := rfl
    have hr : (⟨0 + 1, ha⟩ : Fin 2) = 1 := rfl
    rw [hl, hr, sum_filter_single _ hf1, sum_filter_pair _ hf2 (by decide)]
    simp [mkKernel2A, split8]
  · omega

/-- Overlay identity in row block `2` of `deflateK2A (mkKernel2A ...)`. -/
theorem deflateK2A_mkKernel2A_blockRow2 (b : Fin 2)
    (k1AGHA : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AGH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ) (k1A : Matrix (Fin (2 * ma)) (Fin (2 * ma)) ℝ)
    (k1AT_GH : Matrix (Fin (2 * ma)) (Fin (4 * ma)) ℝ)
    (k1GH : Matrix (Fin (4 * ma)) (Fin (4 * ma)) ℝ) :
    blockSub (deflateK2A (mkKernel2A k1AGHA k1AGH k1A k1AT_GH k1GH)) 2 ⟨b.1, by omega⟩ =
      blockSub k1AT_GHᵀ 0 b + blockSub k1A 0 b := by
  rw [deflateK2A_def, deflateMap2A_def, blockSub_colMerge_liftBlockMap]
  have hf2 : (Finset.univ.filter fun p : Fin 8 ↦ deflateBlockMap2A p = 2) = {2, 6} := by decide
  rcases b with ⟨_ | _ | b, hb⟩
  · have hf0 : (Finset.univ.filter fun q : Fin 8 ↦ deflateBlockMap2A q = 0) = {0} := by decide
    have hl : (⟨(⟨0, hb⟩ : Fin 2).1, by omega⟩ : Fin 7) = 0 := rfl
    have hr : (⟨0, hb⟩ : Fin 2) = 0 := rfl
    rw [hl, hr, sum_filter_pair _ hf2 (by decide)]
    simp only [hf0, Finset.sum_singleton]; simp [mkKernel2A, split8]
  · have hf1 : (Finset.univ.filter fun q : Fin 8 ↦ deflateBlockMap2A q = 1) = {1} := by decide
    have hl : (⟨(⟨0 + 1, hb⟩ : Fin 2).1, by omega⟩ : Fin 7) = 1 := rfl
    have hr : (⟨0 + 1, hb⟩ : Fin 2) = 1 := rfl
    rw [hl, hr, sum_filter_pair _ hf2 (by decide)]
    simp only [hf1, Finset.sum_singleton]; simp [mkKernel2A, split8]
  · omega

/-- Canonical block-preserving bijection `Fin (2 * ma) ≃ Fin (ma + ma)` sending
`finProdFinEquiv (0, r)` to `finSumFinEquiv (Sum.inl r)` and `finProdFinEquiv (1, r)` to
`finSumFinEquiv (Sum.inr r)`. -/
def equivTwoMul (ma : ℕ) : Fin (2 * ma) ≃ Fin (ma + ma) :=
  finProdFinEquiv.symm.trans <|
    ({ toFun := fun p ↦ if p.1 = 0 then .inl p.2 else .inr p.2
       invFun := fun | .inl a => (0, a) | .inr a => (1, a)
       left_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> rfl
       right_inv := fun s ↦ by cases s <;> rfl } :
      Fin 2 × Fin ma ≃ Fin ma ⊕ Fin ma).trans finSumFinEquiv

/-- Action of `equivTwoMul` on uniform block `0`. -/
theorem equivTwoMul_zero (ma : ℕ) (r : Fin ma) :
    equivTwoMul ma (finProdFinEquiv (0, r)) = finSumFinEquiv (Sum.inl r) := by simp [equivTwoMul]

/-- Action of `equivTwoMul` on uniform block `1`. -/
theorem equivTwoMul_one (ma : ℕ) (r : Fin ma) :
    equivTwoMul ma (finProdFinEquiv (1, r)) = finSumFinEquiv (Sum.inr r) := by simp [equivTwoMul]

/-- Canonical block-preserving bijection `Fin (4 * ma) ≃ Fin ((ma + ma) + (ma + ma))`
sending uniform `ma`-blocks `0, 1` to the left `Fin (ma + ma)` and `2, 3` to the right
`Fin (ma + ma)` via `equivTwoMul ma`. -/
def equivFourMul (ma : ℕ) : Fin (4 * ma) ≃ Fin ((ma + ma) + (ma + ma)) :=
  finProdFinEquiv.symm.trans <|
    ({ toFun := fun
         | (⟨0, _⟩, r) => .inl (finProdFinEquiv (0, r))
         | (⟨1, _⟩, r) => .inl (finProdFinEquiv (1, r))
         | (⟨2, _⟩, r) => .inr (finProdFinEquiv (0, r))
         | (⟨3, _⟩, r) => .inr (finProdFinEquiv (1, r))
       invFun := fun
         | .inl x => let p := finProdFinEquiv.symm x; (⟨p.1, by omega⟩, p.2)
         | .inr x => let p := finProdFinEquiv.symm x; (⟨p.1 + 2, by omega⟩, p.2)
       left_inv := fun ⟨k, _⟩ ↦ by fin_cases k <;> simp
       right_inv := fun s ↦ by
         rcases s with x | x <;> rcases finProdFinEquiv.surjective x with ⟨⟨k, _⟩, rfl⟩ <;>
           (fin_cases k <;> simp) } :
      Fin 4 × Fin ma ≃ Fin (2 * ma) ⊕ Fin (2 * ma)).trans <|
    (Equiv.sumCongr (equivTwoMul ma) (equivTwoMul ma)).trans finSumFinEquiv

/-- Action of `equivFourMul` on uniform block `0`. -/
theorem equivFourMul_zero (ma : ℕ) (r : Fin ma) :
    equivFourMul ma (finProdFinEquiv (0, r)) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inl r))) := by simp [equivFourMul, equivTwoMul]

/-- Action of `equivFourMul` on uniform block `1`. -/
theorem equivFourMul_one (ma : ℕ) (r : Fin ma) :
    equivFourMul ma (finProdFinEquiv (1, r)) =
      finSumFinEquiv (.inl (finSumFinEquiv (.inr r))) := by simp [equivFourMul, equivTwoMul]

/-- Action of `equivFourMul` on uniform block `2`. -/
theorem equivFourMul_two (ma : ℕ) (r : Fin ma) :
    equivFourMul ma (finProdFinEquiv (2, r)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inl r))) := by simp [equivFourMul, equivTwoMul]

/-- Action of `equivFourMul` on uniform block `3`. -/
theorem equivFourMul_three (ma : ℕ) (r : Fin ma) :
    equivFourMul ma (finProdFinEquiv (3, r)) =
      finSumFinEquiv (.inr (finSumFinEquiv (.inr r))) := by simp [equivFourMul, equivTwoMul]

private def sumProdEquiv (α β γ : Type*) : (α ⊕ β) × γ ≃ (α × γ) ⊕ (β × γ) where
  toFun | (.inl a, c) => .inl (a, c) | (.inr b, c) => .inr (b, c)
  invFun | .inl (a, c) => (.inl a, c) | .inr (b, c) => (.inr b, c)
  left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private def split10Assoc : Fin 10 ≃ (((Fin 2 ⊕ Fin 2) ⊕ Fin 4) ⊕ Fin 2) where
  toFun
    | ⟨0, _⟩ => .inl (.inl (.inl 0)) | ⟨1, _⟩ => .inl (.inl (.inl 1))
    | ⟨2, _⟩ => .inl (.inl (.inr 0)) | ⟨3, _⟩ => .inl (.inl (.inr 1))
    | ⟨4, _⟩ => .inl (.inr 0) | ⟨5, _⟩ => .inl (.inr 1)
    | ⟨6, _⟩ => .inl (.inr 2) | ⟨7, _⟩ => .inl (.inr 3)
    | ⟨8, _⟩ => .inr 0 | ⟨9, _⟩ => .inr 1
  invFun
    | .inl (.inl (.inl ⟨0, _⟩)) => 0 | .inl (.inl (.inl ⟨1, _⟩)) => 1
    | .inl (.inl (.inr ⟨0, _⟩)) => 2 | .inl (.inl (.inr ⟨1, _⟩)) => 3
    | .inl (.inr ⟨0, _⟩) => 4 | .inl (.inr ⟨1, _⟩) => 5
    | .inl (.inr ⟨2, _⟩) => 6 | .inl (.inr ⟨3, _⟩) => 7
    | .inr ⟨0, _⟩ => 8 | .inr ⟨1, _⟩ => 9
  left_inv k := by fin_cases k <;> rfl
  right_inv s := by rcases s with ((k | k) | k) | k <;> fin_cases k <;> rfl

private def split8Assoc : Fin 8 ≃ ((Fin 2 ⊕ Fin 4) ⊕ Fin 2) where
  toFun
    | ⟨0, _⟩ => .inl (.inl 0) | ⟨1, _⟩ => .inl (.inl 1)
    | ⟨2, _⟩ => .inl (.inr 0) | ⟨3, _⟩ => .inl (.inr 1)
    | ⟨4, _⟩ => .inl (.inr 2) | ⟨5, _⟩ => .inl (.inr 3)
    | ⟨6, _⟩ => .inr 0 | ⟨7, _⟩ => .inr 1
  invFun
    | .inl (.inl ⟨0, _⟩) => 0 | .inl (.inl ⟨1, _⟩) => 1
    | .inl (.inr ⟨0, _⟩) => 2 | .inl (.inr ⟨1, _⟩) => 3
    | .inl (.inr ⟨2, _⟩) => 4 | .inl (.inr ⟨3, _⟩) => 5
    | .inr ⟨0, _⟩ => 6 | .inr ⟨1, _⟩ => 7
  left_inv k := by fin_cases k <;> rfl
  right_inv s := by rcases s with (k | k) | k <;> fin_cases k <;> rfl

private def equivTenMul (ma : ℕ) :
    Fin (10 * ma) ≃ Fin ((ma + ma) + (ma + ma) + ((ma + ma) + (ma + ma)) + (ma + ma)) :=
  let e2 := finProdFinEquiv.trans (equivTwoMul ma)
  let e4 := finProdFinEquiv.trans (equivFourMul ma)
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongrLeft fun _ ↦ split10Assoc).trans <| (sumProdEquiv _ _ _).trans <|
    (Equiv.sumCongr ((sumProdEquiv _ _ _).trans <|
      (Equiv.sumCongr ((sumProdEquiv _ _ _).trans <|
        (Equiv.sumCongr e2 e2).trans finSumFinEquiv) e4).trans finSumFinEquiv) e2).trans
      finSumFinEquiv

private def equivEightMul (ma : ℕ) :
    Fin (8 * ma) ≃ Fin ((ma + ma) + ((ma + ma) + (ma + ma)) + (ma + ma)) :=
  let e2 := finProdFinEquiv.trans (equivTwoMul ma)
  let e4 := finProdFinEquiv.trans (equivFourMul ma)
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongrLeft fun _ ↦ split8Assoc).trans <| (sumProdEquiv _ _ _).trans <|
    (Equiv.sumCongr ((sumProdEquiv _ _ _).trans <|
      (Equiv.sumCongr e2 e4).trans finSumFinEquiv) e2).trans finSumFinEquiv

private theorem finFromCols_inl {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (i : Fin r) (j : Fin c₁) :
    finFromCols A B i (finSumFinEquiv (.inl j)) = A i j := by rw [finFromCols_def]; simp
private theorem finFromCols_inr {r c₁ c₂ : ℕ} (A : Matrix (Fin r) (Fin c₁) ℝ)
    (B : Matrix (Fin r) (Fin c₂) ℝ) (i : Fin r) (j : Fin c₂) :
    finFromCols A B i (finSumFinEquiv (.inr j)) = B i j := by rw [finFromCols_def]; simp
private theorem finFromRows_inl {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) (i : Fin r₁) (j : Fin c) :
    finFromRows A B (finSumFinEquiv (.inl i)) j = A i j := by rw [finFromRows_def]; simp
private theorem finFromRows_inr {r₁ r₂ c : ℕ} (A : Matrix (Fin r₁) (Fin c) ℝ)
    (B : Matrix (Fin r₂) (Fin c) ℝ) (i : Fin r₂) (j : Fin c) :
    finFromRows A B (finSumFinEquiv (.inr i)) j = B i j := by rw [finFromRows_def]; simp
private theorem finFromBlocks_inl_inl {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) (i : Fin r₁) (j : Fin c₁) :
    finFromBlocks A B C D (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = A i j := by
  rw [finFromBlocks_def]; simp
private theorem finFromBlocks_inl_inr {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) (i : Fin r₁) (j : Fin c₂) :
    finFromBlocks A B C D (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = B i j := by
  rw [finFromBlocks_def]; simp
private theorem finFromBlocks_inr_inl {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) (i : Fin r₂) (j : Fin c₁) :
    finFromBlocks A B C D (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = C i j := by
  rw [finFromBlocks_def]; simp
private theorem finFromBlocks_inr_inr {r₁ r₂ c₁ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₁) (Fin c₂) ℝ) (C : Matrix (Fin r₂) (Fin c₁) ℝ)
    (D : Matrix (Fin r₂) (Fin c₂) ℝ) (i : Fin r₂) (j : Fin c₂) :
    finFromBlocks A B C D (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) = D i j := by
  rw [finFromBlocks_def]; simp

private theorem split10_cases (p : Fin 10) :
    (∃ a : Fin 2, split10 p = .inl (.inl a) ∧ ∀ r : Fin ma,
      equivTenMul ma (finProdFinEquiv (p, r)) = finSumFinEquiv (.inl (finSumFinEquiv
        (.inl (finSumFinEquiv (.inl (equivTwoMul ma (finProdFinEquiv (a, r))))))))) ∨
    (∃ a : Fin 2, split10 p = .inl (.inr a) ∧ ∀ r : Fin ma,
      equivTenMul ma (finProdFinEquiv (p, r)) = finSumFinEquiv (.inl (finSumFinEquiv
        (.inl (finSumFinEquiv (.inr (equivTwoMul ma (finProdFinEquiv (a, r))))))))) ∨
    (∃ a : Fin 4, split10 p = .inr (.inl a) ∧ ∀ r : Fin ma,
      equivTenMul ma (finProdFinEquiv (p, r)) = finSumFinEquiv (.inl (finSumFinEquiv
        (.inr (equivFourMul ma (finProdFinEquiv (a, r))))))) ∨
    (∃ a : Fin 2, split10 p = .inr (.inr a) ∧ ∀ r : Fin ma,
      equivTenMul ma (finProdFinEquiv (p, r)) =
        finSumFinEquiv (.inr (equivTwoMul ma (finProdFinEquiv (a, r))))) := by
  fin_cases p <;>
    first
    | exact Or.inl ⟨_, rfl, fun _ ↦ by simp [equivTenMul, split10Assoc, sumProdEquiv]⟩
    | exact Or.inr (Or.inl ⟨_, rfl, fun _ ↦ by simp [equivTenMul, split10Assoc, sumProdEquiv]⟩)
    | exact Or.inr (Or.inr (Or.inl
        ⟨_, rfl, fun _ ↦ by simp [equivTenMul, split10Assoc, sumProdEquiv]⟩))
    | exact Or.inr (Or.inr (Or.inr
        ⟨_, rfl, fun _ ↦ by simp [equivTenMul, split10Assoc, sumProdEquiv]⟩))

private theorem split8_cases (p : Fin 8) :
    (∃ a : Fin 2, split8 p = .inl a ∧ ∀ r : Fin ma,
      equivEightMul ma (finProdFinEquiv (p, r)) = finSumFinEquiv (.inl (finSumFinEquiv
        (.inl (equivTwoMul ma (finProdFinEquiv (a, r))))))) ∨
    (∃ a : Fin 4, split8 p = .inr (.inl a) ∧ ∀ r : Fin ma,
      equivEightMul ma (finProdFinEquiv (p, r)) = finSumFinEquiv (.inl (finSumFinEquiv
        (.inr (equivFourMul ma (finProdFinEquiv (a, r))))))) ∨
    (∃ a : Fin 2, split8 p = .inr (.inr a) ∧ ∀ r : Fin ma,
      equivEightMul ma (finProdFinEquiv (p, r)) =
        finSumFinEquiv (.inr (equivTwoMul ma (finProdFinEquiv (a, r))))) := by
  fin_cases p <;>
    first
    | exact Or.inl ⟨_, rfl, fun _ ↦ by simp [equivEightMul, split8Assoc, sumProdEquiv]⟩
    | exact Or.inr (Or.inl ⟨_, rfl, fun _ ↦ by simp [equivEightMul, split8Assoc, sumProdEquiv]⟩)
    | exact Or.inr (Or.inr ⟨_, rfl, fun _ ↦ by simp [equivEightMul, split8Assoc, sumProdEquiv]⟩)

private theorem mkKernel2G_reindex_eq
    (K1G K1AGHGAT : Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ)
    (K1AGHG : Matrix (Fin (ma + ma)) (Fin ((ma + ma) + (ma + ma))) ℝ)
    (K1A : Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ)
    (K1GHG : Matrix (Fin ((ma + ma) + (ma + ma))) (Fin ((ma + ma) + (ma + ma))) ℝ) :
    let e2 := (equivTwoMul ma).symm
    let e4 := (equivFourMul ma).symm
    let e10 := (equivTenMul ma).symm
    mkKernel2G (Matrix.reindex e2 e2 K1G) (Matrix.reindex e2 e2 K1AGHGAT)
      (Matrix.reindex e2 e4 K1AGHG) (Matrix.reindex e2 e2 K1A) (Matrix.reindex e4 e4 K1GHG) =
    Matrix.reindex e10 e10
      (finFromBlocks
        (finFromBlocks (finFromBlocks K1G 0 0 K1AGHGAT)
          (finFromRows 0 K1AGHG) (finFromCols 0 K1AGHGᵀ) (-K1GHG))
        (finFromRows (finFromRows 0 K1A) 0)
        (finFromCols (finFromCols 0 K1Aᵀ) 0) 0) := by
  intro e2 e4 e10; dsimp only [e2, e4, e10]; ext x y
  rcases finProdFinEquiv.surjective x with ⟨⟨p, i⟩, rfl⟩
  rcases finProdFinEquiv.surjective y with ⟨⟨q, j⟩, rfl⟩
  change blockSub (mkKernel2G _ _ _ _ _) p q i j = _
  rw [mkKernel2G, blockSub_ofBlocks]
  (rcases split10_cases (ma := ma) p with
      ⟨a, hp, hpe⟩ | ⟨a, hp, hpe⟩ | ⟨a, hp, hpe⟩ | ⟨a, hp, hpe⟩ <;>
    rcases split10_cases (ma := ma) q with
      ⟨b, hq, hqe⟩ | ⟨b, hq, hqe⟩ | ⟨b, hq, hqe⟩ | ⟨b, hq, hqe⟩ <;>
    (rw [hp, hq]; dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        blockSub, Matrix.of_apply]; rw [hpe, hqe]
     repeat first
       | rw [finFromBlocks_inl_inl] | rw [finFromBlocks_inl_inr]
       | rw [finFromBlocks_inr_inl] | rw [finFromBlocks_inr_inr]
       | rw [finFromRows_inl] | rw [finFromRows_inr]
       | rw [finFromCols_inl] | rw [finFromCols_inr])) <;>
    simp only [Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.submatrix_apply]

private theorem mkKernel2A_reindex_eq
    (K1AGHA : Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ)
    (K1AGH : Matrix (Fin (ma + ma)) (Fin ((ma + ma) + (ma + ma))) ℝ)
    (K1A : Matrix (Fin (ma + ma)) (Fin (ma + ma)) ℝ)
    (K1ATGH : Matrix (Fin (ma + ma)) (Fin ((ma + ma) + (ma + ma))) ℝ)
    (K1GH : Matrix (Fin ((ma + ma) + (ma + ma))) (Fin ((ma + ma) + (ma + ma))) ℝ) :
    let e2 := (equivTwoMul ma).symm; let e4 := (equivFourMul ma).symm
    let e8 := (equivEightMul ma).symm
    mkKernel2A (Matrix.reindex e2 e2 K1AGHA) (Matrix.reindex e2 e4 K1AGH)
      (Matrix.reindex e2 e2 K1A) (Matrix.reindex e2 e4 K1ATGH) (Matrix.reindex e4 e4 K1GH) =
    Matrix.reindex e8 e8 (finFromBlocks (finFromBlocks K1AGHA K1AGH K1ATGHᵀ (-K1GH))
      (finFromRows K1A 0) (finFromCols K1A 0) 0) := by
  intro e2 e4 e8; dsimp only [e2, e4, e8]; ext x y
  rcases finProdFinEquiv.surjective x with ⟨⟨p, i⟩, rfl⟩
  rcases finProdFinEquiv.surjective y with ⟨⟨q, j⟩, rfl⟩
  change blockSub (mkKernel2A _ _ _ _ _) p q i j = _
  rw [mkKernel2A, blockSub_ofBlocks]
  (rcases split8_cases (ma := ma) p with ⟨a, hp, hpe⟩ | ⟨a, hp, hpe⟩ | ⟨a, hp, hpe⟩ <;>
    rcases split8_cases (ma := ma) q with ⟨b, hq, hqe⟩ | ⟨b, hq, hqe⟩ | ⟨b, hq, hqe⟩ <;>
    (rw [hp, hq]; dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        blockSub, Matrix.of_apply]; rw [hpe, hqe]
     repeat first
       | rw [finFromBlocks_inl_inl] | rw [finFromBlocks_inl_inr]
       | rw [finFromBlocks_inr_inl] | rw [finFromBlocks_inr_inr]
       | rw [finFromRows_inl] | rw [finFromRows_inr]
       | rw [finFromCols_inl] | rw [finFromCols_inr])) <;>
    simp only [Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.submatrix_apply]

private theorem rawL2G_reindex_eq
    (d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL2G d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG l10 l20 =
      Matrix.reindex (Equiv.refl (Fin N)) (equivTenMul ma).symm
        (finFromCols (finFromCols
            (finFromCols (finFromCols l10 (d0AGHG * l20)) (finFromCols l10 (d0AGH * l10)))
            (finFromCols (d1AGH * finFromCols l10 (d0AGHG * l20))
              (d1AGHG * finFromCols l20 (d0ATHGH * l10))))
          (d1AGHG * finFromCols l20 (d0ATHG * l20))) := by
  simp only [mul_finFromCols]; ext r c
  rcases finProdFinEquiv.surjective c with ⟨⟨k, j⟩, rfl⟩; rw [rawL2G, blockCols_apply]
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm]
  rcases split10_cases (ma := ma) k with
      ⟨a, hk, hke⟩ | ⟨a, hk, hke⟩ | ⟨a, hk, hke⟩ | ⟨a, hk, hke⟩ <;>
    { rw [hke]; fin_cases k <;> dsimp only [split10] at hk <;> cases hk <;>
        (repeat first
          | rw [equivTwoMul_zero] | rw [equivTwoMul_one]
          | rw [equivFourMul_zero] | rw [equivFourMul_one]
          | rw [equivFourMul_two] | rw [equivFourMul_three]
          | rw [finFromCols_inl] | rw [finFromCols_inr]) <;> rfl }

private theorem rawL12A_reindex_eq
    (d0AGH d0AGHG d0ATHGH d1AGH d1AGHG : Matrix (Fin N) (Fin N) ℝ)
    (l10 l20 : Matrix (Fin N) (Fin ma) ℝ) :
    rawL12A d0AGH d0AGHG d0ATHGH d1AGH d1AGHG l10 l20 =
      Matrix.reindex (Equiv.refl (Fin N)) (equivEightMul ma).symm
        (finFromCols (finFromCols (finFromCols l10 (d0AGH * l10))
            (finFromCols (d1AGH * finFromCols l10 (d0AGHG * l20))
              (d1AGHG * finFromCols l20 (d0ATHGH * l10))))
          (d1AGH * finFromCols l10 (d0AGH * l10))) := by
  simp only [mul_finFromCols]; ext r c
  rcases finProdFinEquiv.surjective c with ⟨⟨k, j⟩, rfl⟩; rw [rawL12A, blockCols_apply]
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm]
  rcases split8_cases (ma := ma) k with ⟨a, hk, hke⟩ | ⟨a, hk, hke⟩ | ⟨a, hk, hke⟩ <;>
    { rw [hke]; fin_cases k <;> dsimp only [split8] at hk <;> cases hk <;>
        (repeat first
          | rw [equivTwoMul_zero] | rw [equivTwoMul_one]
          | rw [equivFourMul_zero] | rw [equivFourMul_one]
          | rw [equivFourMul_two] | rw [equivFourMul_three]
          | rw [finFromCols_inl] | rw [finFromCols_inr]) <;> rfl }

private theorem reindex_quad_eq {r m m' n n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (L₁ : Matrix r m' ℝ) (K : Matrix m' n' ℝ) (L₂ : Matrix r n' ℝ) :
    Matrix.reindex (Equiv.refl r) e₁.symm L₁ * Matrix.reindex e₁.symm e₂.symm K *
      (Matrix.reindex (Equiv.refl r) e₂.symm L₂)ᵀ = L₁ * K * L₂ᵀ := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Equiv.refl_symm,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]; rfl

/-- Exact step-2 bridge connecting deflated low-rank factors and reindexed FSDA capacitance
kernels to `fsdaStep (fsdaStepOne init)` and `sdaSeq init.toA init.toG init.toH 2`. -/
theorem step2_deflation_eq_fsdaStep_and_sdaSeq {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) :
    let s1 := fsdaStepOne init; let s2 := fsdaStep s1
    let sda2 := sdaSeq init.toA init.toG init.toH 2
    let d0AGH := fsdaDAGH init.dA0 init.dG0 init.dH0
    let d0AGHG := fsdaDAGHG init.dA0 init.dG0 init.dH0
    let d0ATHG := fsdaDAtHG init.dA0 init.dG0 init.dH0
    let d0ATHGH := fsdaDAtHGH init.dA0 init.dG0 init.dH0
    let d1AGH := fsdaDAGH s1.dA s1.dG s1.dH; let d1AGHG := fsdaDAGHG s1.dA s1.dG s1.dH
    let d1ATHG := fsdaDAtHG s1.dA s1.dG s1.dH; let d1ATHGH := fsdaDAtHGH s1.dA s1.dG s1.dH
    let lG2d := deflateL2G d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20
    let lH2d := deflateL2H d0AGH d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20
    let lA12d := deflateL12A d0AGH d0AGHG d0ATHGH d1AGH d1AGHG init.l10 init.l20
    let lA22d := deflateL22A d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20
    let e2 := (equivTwoMul ma).symm; let e4 := (equivFourMul ma).symm
    let k2G := mkKernel2G (Matrix.reindex e2 e2 s1.kG)
      (Matrix.reindex e2 e2 (fsdaKAGHGAT s1)) (Matrix.reindex e2 e4 (fsdaKAGHG s1))
      (Matrix.reindex e2 e2 s1.kA) (Matrix.reindex e4 e4 (fsdaKGHG s1))
    let k2H := mkKernel2H (Matrix.reindex e2 e2 s1.kH)
      (Matrix.reindex e2 e2 (fsdaKATHGHA s1)) (Matrix.reindex e2 e4 (fsdaKATHGH s1))
      (Matrix.reindex e2 e2 s1.kA) (Matrix.reindex e4 e4 (fsdaKHGH s1))
    let k2A := mkKernel2A (Matrix.reindex e2 e2 (fsdaKAGHA s1))
      (Matrix.reindex e2 e4 (fsdaKAGH s1)) (Matrix.reindex e2 e2 s1.kA)
      (Matrix.reindex e2 e4 (fsdaKATGH s1)) (Matrix.reindex e4 e4 (fsdaKGH s1))
    s2.dG + lG2d * deflateK2G k2G * lG2dᵀ = s2.toG ∧
      s2.dG + lG2d * deflateK2G k2G * lG2dᵀ = sda2.2.1 ∧
      s2.dH + lH2d * deflateK2H k2H * lH2dᵀ = s2.toH ∧
      s2.dH + lH2d * deflateK2H k2H * lH2dᵀ = sda2.2.2 ∧
      s2.dA + lA12d * deflateK2A k2A * lA22dᵀ = s2.toA ∧
      s2.dA + lA12d * deflateK2A k2A * lA22dᵀ = sda2.1 ∧
      (deflateK2G k2G).IsSymm ∧ (deflateK2H k2H).IsSymm := by
  intro s1 s2 sda2 d0AGH d0AGHG d0ATHG d0ATHGH d1AGH d1AGHG d1ATHG d1ATHGH
    lG2d lH2d lA12d lA22d e2 e4 k2G k2H k2A
  rcases fsdaStateSeq_eq_sdaSeq_of_posSemidef (init := init) hdG hdH 2 with
    ⟨hA2, hG2, hH2, _, _, _, hSymm2, _⟩
  have hs2_eq : fsdaStateSeq init 2 = s2 := rfl
  rw [hs2_eq] at hA2 hG2 hH2 hSymm2
  have hlG := rawL2G_reindex_eq d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20
  have hlH := rawL2G_reindex_eq d0ATHG d0ATHGH d0AGHG d0AGH d1ATHG d1ATHGH init.l20 init.l10
  have hlA1 := rawL12A_reindex_eq d0AGH d0AGHG d0ATHGH d1AGH d1AGHG init.l10 init.l20
  have hlA2 := rawL12A_reindex_eq d0ATHG d0ATHGH d0AGHG d1ATHG d1ATHGH init.l20 init.l10
  have hkG : k2G = Matrix.reindex (equivTenMul ma).symm (equivTenMul ma).symm s2.kG :=
    mkKernel2G_reindex_eq s1.kG (fsdaKAGHGAT s1) (fsdaKAGHG s1) s1.kA (fsdaKGHG s1)
  have hkH : k2H = Matrix.reindex (equivTenMul ma).symm (equivTenMul ma).symm s2.kH := by
    have htr : (Matrix.reindex e2 e2 s1.kA)ᵀ = Matrix.reindex e2 e2 s1.kAᵀ :=
      Matrix.transpose_reindex e2 e2 s1.kA
    dsimp only [k2H]; rw [mkKernel2H, htr]; dsimp only [e2, e4]
    have h := mkKernel2G_reindex_eq s1.kH (fsdaKATHGHA s1) (fsdaKATHGH s1) s1.kAᵀ (fsdaKHGH s1)
    dsimp only at h; rw [Matrix.transpose_transpose] at h; exact h
  have hkA : k2A = Matrix.reindex (equivEightMul ma).symm (equivEightMul ma).symm s2.kA :=
    mkKernel2A_reindex_eq (fsdaKAGHA s1) (fsdaKAGH s1) s1.kA (fsdaKATGH s1) (fsdaKGH s1)
  have hrecG : s2.dG + lG2d * deflateK2G k2G * lG2dᵀ = s2.toG := by
    rw [← deflateK2G_reconstruct d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20 k2G,
      hlG, hkG, reindex_quad_eq (equivTenMul ma) (equivTenMul ma), BandedLRState.toG_apply]; rfl
  have hrecH : s2.dH + lH2d * deflateK2H k2H * lH2dᵀ = s2.toH := by
    rw [← deflateK2H_reconstruct d0AGH d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20 k2H]
    change s2.dH + rawL2G d0ATHG d0ATHGH d0AGHG d0AGH d1ATHG d1ATHGH init.l20 init.l10 * _ *
      (rawL2G d0ATHG d0ATHGH d0AGHG d0AGH d1ATHG d1ATHGH init.l20 init.l10)ᵀ = _
    rw [hlH, hkH, reindex_quad_eq (equivTenMul ma) (equivTenMul ma), BandedLRState.toH_apply]; rfl
  have hrecA : s2.dA + lA12d * deflateK2A k2A * lA22dᵀ = s2.toA := by
    rw [← deflateK2A_reconstruct d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG d1ATHG d1ATHGH
        init.l10 init.l20 k2A]
    change s2.dA + rawL12A d0AGH d0AGHG d0ATHGH d1AGH d1AGHG init.l10 init.l20 * _ *
      (rawL12A d0ATHG d0ATHGH d0AGHG d1ATHG d1ATHGH init.l20 init.l10)ᵀ = _
    rw [hlA1, hlA2, hkA, reindex_quad_eq (equivEightMul ma) (equivEightMul ma),
      BandedLRState.toA_apply]; rfl
  have hk2G_symm : k2G.IsSymm := by
    rw [hkG, Matrix.IsSymm, Matrix.transpose_reindex]; exact congrArg _ hSymm2.2.2.1.eq
  have hk2H_symm : k2H.IsSymm := by
    rw [hkH, Matrix.IsSymm, Matrix.transpose_reindex]; exact congrArg _ hSymm2.2.2.2.eq
  exact ⟨hrecG, hrecG.trans hG2, hrecH, hrecH.trans hH2, hrecA, hrecA.trans hA2,
    deflateK2G_isSymm hk2G_symm, deflateK2H_isSymm hk2H_symm⟩

end Step2Deflation

/-! ### 4. Non-Degenerate Intended-Domain Witness and Sanity Checks -/

section Witnesses

private theorem finFour_l10_ne_zero : finFourWitnessInit.l10 ≠ 0 := by
  intro hl; apply finFourWitnessInit_nondegenerate.2.2.2.2.2
  rw [BandedLRInit.toA_apply, hl, Matrix.zero_mul, add_zero]

/-- Concrete `k = 2` witness built on `finFourWitnessInit` (`N = 4, ma = 2`) using the genuine
step-1 `FSDA` capacitance kernels from `fsdaStepOne finFourWitnessInit`. -/
theorem finFourStep2Witness :
    let init := finFourWitnessInit; let s1 := fsdaStepOne init; let s2 := fsdaStep s1
    let sda2 := sdaSeq init.toA init.toG init.toH 2
    let d0AGH := fsdaDAGH init.dA0 init.dG0 init.dH0
    let d0AGHG := fsdaDAGHG init.dA0 init.dG0 init.dH0
    let d0ATHG := fsdaDAtHG init.dA0 init.dG0 init.dH0
    let d0ATHGH := fsdaDAtHGH init.dA0 init.dG0 init.dH0
    let d1AGH := fsdaDAGH s1.dA s1.dG s1.dH; let d1AGHG := fsdaDAGHG s1.dA s1.dG s1.dH
    let d1ATHG := fsdaDAtHG s1.dA s1.dG s1.dH; let d1ATHGH := fsdaDAtHGH s1.dA s1.dG s1.dH
    let lG2 := rawL2G d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20
    let lG2d := deflateL2G d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20
    let lH2d := deflateL2H d0AGH d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20
    let lA12 := rawL12A d0AGH d0AGHG d0ATHGH d1AGH d1AGHG init.l10 init.l20
    let lA12d := deflateL12A d0AGH d0AGHG d0ATHGH d1AGH d1AGHG init.l10 init.l20
    let lA22 := rawL22A d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20
    let lA22d := deflateL22A d0AGHG d0ATHGH d0ATHG d1ATHG d1ATHGH init.l10 init.l20
    let e2 := (equivTwoMul 2).symm; let e4 := (equivFourMul 2).symm
    let k1G := Matrix.reindex e2 e2 s1.kG
    let k1AGHGAT := Matrix.reindex e2 e2 (fsdaKAGHGAT s1)
    let k1AGHG := Matrix.reindex e2 e4 (fsdaKAGHG s1)
    let k1A := Matrix.reindex e2 e2 s1.kA
    let k1GHG := Matrix.reindex e4 e4 (fsdaKGHG s1)
    let k2G := mkKernel2G k1G k1AGHGAT k1AGHG k1A k1GHG
    let k2H := mkKernel2H (Matrix.reindex e2 e2 s1.kH)
      (Matrix.reindex e2 e2 (fsdaKATHGHA s1)) (Matrix.reindex e2 e4 (fsdaKATHGH s1))
      k1A (Matrix.reindex e4 e4 (fsdaKHGH s1))
    let k2A := mkKernel2A (Matrix.reindex e2 e2 (fsdaKAGHA s1))
      (Matrix.reindex e2 e4 (fsdaKAGH s1)) k1A
      (Matrix.reindex e2 e4 (fsdaKATGH s1)) (Matrix.reindex e4 e4 (fsdaKGH s1))
    lG2 ≠ 0 ∧ lG2d ≠ 0 ∧ lA12 ≠ 0 ∧ lA12d ≠ 0 ∧
      deflateMap2G 2 (finProdFinEquiv (0, 0)) = finProdFinEquiv (1, 0) ∧
      deflateMap2G 2 (finProdFinEquiv (8, 0)) = finProdFinEquiv (5, 0) ∧
      lG2 * k2G * lG2ᵀ = lG2d * deflateK2G k2G * lG2dᵀ ∧
      lA12 * k2A * lA22ᵀ = lA12d * deflateK2A k2A * lA22dᵀ ∧
      s2.dG + lG2d * deflateK2G k2G * lG2dᵀ = s2.toG ∧
      s2.dG + lG2d * deflateK2G k2G * lG2dᵀ = sda2.2.1 ∧
      s2.dH + lH2d * deflateK2H k2H * lH2dᵀ = sda2.2.2 ∧
      s2.dA + lA12d * deflateK2A k2A * lA22dᵀ = sda2.1 ∧
      (deflateK2G k2G).IsSymm ∧ (deflateK2H k2H).IsSymm ∧
      blockSub (deflateK2G k2G) 1 1 = blockSub k1G 0 0 + blockSub k1AGHGAT 0 0 ∧
      blockSub (deflateK2G k2G) 1 5 = blockSub k1AGHG 0 2 + blockSub k1A 0 0 := by
  intro init s1 s2 sda2 d0AGH d0AGHG d0ATHG d0ATHGH d1AGH d1AGHG d1ATHG d1ATHGH
    lG2 lG2d lH2d lA12 lA12d lA22 lA22d e2 e4 k1G k1AGHGAT k1AGHG k1A k1GHG k2G k2H k2A
  have hdG : init.dG0.PosSemidef := by
    rw [← BandedLRInit.toG_apply]; exact finFourWitnessInit_nondegenerate.2.1.posSemidef
  have hdH : init.dH0.PosSemidef := by
    rw [← BandedLRInit.toH_apply]; exact finFourWitnessInit_nondegenerate.2.2.1.posSemidef
  rcases step2_deflation_eq_fsdaStep_and_sdaSeq hdG hdH with
    ⟨hGs2, hGsda, _, hHsda, _, hAsda, hSymG, hSymH⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGs2, hGsda, hHsda, hAsda, hSymG, hSymH, ?_, ?_⟩
  · intro h0; apply finFour_l10_ne_zero; have hcb : colBlock lG2 0 = 0 := by rw [h0]; rfl
    simpa [lG2, rawL2G] using hcb
  · intro h0; apply finFour_l10_ne_zero; have hcb : colBlock lG2d 1 = 0 := by rw [h0]; rfl
    simpa [lG2d, deflateL2G] using hcb
  · intro h0; apply finFour_l10_ne_zero; have hcb : colBlock lA12 0 = 0 := by rw [h0]; rfl
    simpa [lA12, rawL12A] using hcb
  · intro h0; apply finFour_l10_ne_zero; have hcb : colBlock lA12d 0 = 0 := by rw [h0]; rfl
    simpa [lA12d, deflateL12A] using hcb
  · rw [deflateMap2G_apply]; rfl
  · rw [deflateMap2G_apply]; rfl
  · exact deflateK2G_reconstruct d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG init.l10 init.l20 k2G
  · exact deflateK2A_reconstruct d0AGH d0AGHG d0ATHGH d0ATHG d1AGH d1AGHG d1ATHG d1ATHGH
      init.l10 init.l20 k2A
  · exact deflateK2G_mkKernel2G_block11 k1G k1AGHGAT k1AGHG k1A k1GHG
  · exact deflateK2G_mkKernel2G_block15 k1G k1AGHGAT k1AGHG k1A k1GHG

end Witnesses

end Papers.arxiv_2107_11708

end
