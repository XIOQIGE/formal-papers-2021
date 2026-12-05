module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Higham, Matthew C. Lettington,
   Karl Michael Schmidt, "Integer matrix factorisations, superalgebras and the quadratic form
   obstruction", arXiv:2103.04149, https://arxiv.org/abs/2103.04149, DOI:
   https://doi.org/10.1016/j.laa.2021.03.028. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The S + V Superalgebra Decomposition of Square Matrices

This module formalizes the `S + V` matrix superalgebra decomposition, matrix weight, explicit
projection formulas, spectral and rank properties, and the Wilson matrix benchmark example under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_04149.onesVec`, `Papers.arxiv_2103_04149.onesOrtho`,
  `Papers.arxiv_2103_04149.onesMatrix`: the all-ones vector `1_n`, `{1_n}^⊥`, and `E_n`.
* `Papers.arxiv_2103_04149.HasConstantSumWith`, `Papers.arxiv_2103_04149.IsTypeS`,
  `Papers.arxiv_2103_04149.typeSSubspace`, `Papers.arxiv_2103_04149.typeSSubalgebra`:
  type `S` matrices with constant row and column sums `n w`.
* `Papers.arxiv_2103_04149.HasVertexCrossSum`, `Papers.arxiv_2103_04149.IsTypeV`,
  `Papers.arxiv_2103_04149.typeVSubspace`,
  `Papers.arxiv_2103_04149.mem_typeVSubspace_iff_exists_vecMulVec`: type `V` matrices and their
  unique `a 1_n^T + 1_n b^T` representation, rank bound, dimensions, and characteristic polynomial.
* `Papers.arxiv_2103_04149.isCompl_typeSSubspace_typeVSubspace`,
  `Papers.arxiv_2103_04149.svGrading`, `Papers.arxiv_2103_04149.instGradedAlgebraSVGrading`,
  `Papers.arxiv_2103_04149.frobeniusInner_eq_zero_of_typeS_of_typeV`: `ZMod 2` superalgebra
  direct sum `K^{n × n} = S_n ⊕ V_n` and Frobenius orthogonality.
* `Papers.arxiv_2103_04149.matrixWeight`, `Papers.arxiv_2103_04149.svRowVec`,
  `Papers.arxiv_2103_04149.svColVec`, `Papers.arxiv_2103_04149.svPartV`,
  `Papers.arxiv_2103_04149.svPartS`, `Papers.arxiv_2103_04149.svPartSZero`,
  `Papers.arxiv_2103_04149.eq_svPartV_add_svPartSZero_add_matrixWeight`,
  `Papers.arxiv_2103_04149.sv_decomposition_unique`: canonical three-term decomposition and
  integrality of `n^2 a` and `n^2 b` for integer matrices.
* `Papers.arxiv_2103_04149.wilsonMatrix`, `Papers.arxiv_2103_04149.wilsonFactorZ`: the `4 × 4`
  Wilson matrix `W`, unimodular factor `Z`, four-squares quadratic form, and `S + V` decompositions.

## Source correspondence

* Section 1 (``, ``, ``): `wilsonMatrix`,
  `wilsonFactorZ`, `wilsonFactorZ_transpose_mul_self`, `posDef_wilsonMatrix`,
  `dotProduct_wilsonMatrix_mulVec`, `exists_int_vec_wilsonMatrix_quadratic_eq`.
* Section 2 (``, `(S)`, `(V)`, ``):
  `mem_typeSSubspace_iff_ortho`, `mem_typeVSubspace_iff_ortho`.
* Section 2 (``, ``, ``, ``):
  `isCompl_typeSSubspace_typeVSubspace`, `instGradedAlgebraSVGrading`,
  `mem_typeVSubspace_iff_exists_vecMulVec`, `charpoly_vecMulVec_onesVec_add`,
  `frobeniusInner_eq_zero_of_typeS_of_typeV`, `eq_svPartV_add_svPartSZero_add_matrixWeight`,
  `sv_decomposition_unique`, `exists_int_smul_svRowVec_and_svColVec`.
* Section 2 Example (``, ``): `wilsonMatrix_sa2_eq`,
  `wilsonFactorZ_sa3_eq`, `wilsonFactorZ_sa3_transposed_ne`.

## Formalization Notes

* In Section 2 Example (``), the first two rank-one terms in the displayed
  decomposition of `16 Z` are written as `1_4 (17, 1, -7, -11)^T + (-7, -3, 5, 5) 1_4^T`, which
  transposes `a 1_4^T + 1_4 b^T` relative to `16 a = (17, 1, -7, -11)^T` and
  `16 b = (-7, -3, 5, 5)^T` from ``. The untransposed formula holds
  (`wilsonFactorZ_sa3_eq`), whereas the printed transposed sum differs from `16 Z`
  (`wilsonFactorZ_sa3_transposed_ne`).
-/

public section

namespace Papers.arxiv_2103_04149

open scoped Matrix

/-! ### All-ones vector, orthogonal complement, and all-ones matrix -/

/-- The all-ones vector `1_n` of length `n` with entries equal to `1`. -/
def onesVec (n : ℕ) (R : Type*) [One R] : Fin n → R := fun _ ↦ 1
theorem onesVec_def (n : ℕ) (R : Type*) [One R] : onesVec n R = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem onesVec_apply (n : ℕ) (R : Type*) [One R] (i : Fin n) :
    onesVec n R i = 1 := by rfl

/-- Self dot product `1_n ⬝ᵥ 1_n = n` of the all-ones vector. -/
theorem onesVec_dotProduct_self (n : ℕ) (R : Type*) [Semiring R] :
    onesVec n R ⬝ᵥ onesVec n R = (n : R) := by simp [dotProduct]
@[simp] theorem dotProduct_onesVec {R : Type*} {n : ℕ} [Semiring R] (u : Fin n → R) :
    u ⬝ᵥ onesVec n R = ∑ i : Fin n, u i := by simp [dotProduct]
@[simp] theorem onesVec_dotProduct {R : Type*} {n : ℕ} [Semiring R] (u : Fin n → R) :
    onesVec n R ⬝ᵥ u = ∑ i : Fin n, u i := by simp [dotProduct]

/-- The all-ones vector `1_n` is nonzero over any nontrivial ring when `0 < n`. -/
theorem onesVec_ne_zero {n : ℕ} (hn : 0 < n) (R : Type*) [MulZeroOneClass R] [Nontrivial R] :
    onesVec n R ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩)

/-- The submodule `{1_n}^⊥ = {u : Fin n → R | u ⬝ᵥ 1_n = 0}` of vectors whose entries sum to `0`. -/
def onesOrtho (R : Type*) (n : ℕ) [CommSemiring R] : Submodule R (Fin n → R) where
  carrier := {u : Fin n → R | u ⬝ᵥ onesVec n R = 0}
  add_mem' ha hb := by change (_ + _) ⬝ᵥ onesVec n R = 0; rw [add_dotProduct, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c _ hu := by change (c • _) ⬝ᵥ onesVec n R = 0; rw [smul_dotProduct, hu, smul_zero]
theorem onesOrtho_def (R : Type*) (n : ℕ) [CommSemiring R] :
    (onesOrtho R n : Set (Fin n → R)) = {u : Fin n → R | u ⬝ᵥ onesVec n R = 0} := by rfl
@[simp, grind =] theorem mem_onesOrtho_iff {R : Type*} {n : ℕ} [CommSemiring R] {u : Fin n → R} :
    u ∈ onesOrtho R n ↔ u ⬝ᵥ onesVec n R = 0 := by rfl
/-- Membership in `{1_n}^⊥` is equivalent to the entry sum vanishing. -/
theorem mem_onesOrtho_iff_sum_eq_zero {R : Type*} {n : ℕ} [CommSemiring R] {u : Fin n → R} :
    u ∈ onesOrtho R n ↔ ∑ i : Fin n, u i = 0 := by rw [mem_onesOrtho_iff, dotProduct_onesVec]
/-- Every difference `e_i - e_k` of standard basis vectors belongs to `{1_n}^⊥`. -/
theorem sub_single_mem_onesOrtho {R : Type*} {n : ℕ} [CommRing R] (i k : Fin n) :
    Pi.single i (1 : R) - Pi.single k (1 : R) ∈ onesOrtho R n := by simp

/-- Over a field `K`, `{1_n}^⊥` has dimension `n - 1` when `0 < n`. -/
theorem finrank_onesOrtho {K : Type*} {n : ℕ} [Field K] (hn : 0 < n) :
    Module.finrank K (onesOrtho K n) = n - 1 := by
  let f : (Fin n → K) →ₗ[K] K :=
    { toFun := fun u ↦ ∑ i : Fin n, u i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hker : onesOrtho K n = LinearMap.ker f := by ext u; simp [f]
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦ ⟨Pi.single ⟨0, hn⟩ c, by simp [f]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, ← hker, Module.finrank_fin_fun] at hrn; omega

/-- The `n × n` all-ones matrix `E_n` with every entry equal to `1`. -/
def onesMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ ↦ 1
theorem onesMatrix_def (n : ℕ) (R : Type*) [One R] :
    onesMatrix n R = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem onesMatrix_apply (n : ℕ) (R : Type*) [One R] (i j : Fin n) :
    onesMatrix n R i j = 1 := by rfl
/-- Outer product representation `1_n 1_n^T = E_n` of the all-ones matrix. -/
theorem vecMulVec_onesVec (n : ℕ) (R : Type*) [MulOneClass R] :
    Matrix.vecMulVec (onesVec n R) (onesVec n R) = onesMatrix n R := by
  ext i j; simp [Matrix.vecMulVec_apply]
@[simp] theorem transpose_onesMatrix (n : ℕ) (R : Type*) [One R] :
    (onesMatrix n R)ᵀ = onesMatrix n R := by ext i j; simp

section OnesSemiring
variable {R : Type*} {n : ℕ} [Semiring R]

@[simp] theorem onesMatrix_mulVec (u : Fin n → R) (i : Fin n) :
    (onesMatrix n R *ᵥ u) i = ∑ j : Fin n, u j := by simp [Matrix.mulVec, dotProduct]
@[simp] theorem vecMul_onesMatrix (u : Fin n → R) (j : Fin n) :
    (u ᵥ* onesMatrix n R) j = ∑ i : Fin n, u i := by simp [Matrix.vecMul, dotProduct]
/-- Multiplying `E_n` on the right by `u` scales `1_n` by the entry sum of `u`. -/
theorem mulVec_onesMatrix_eq_sum_smul (u : Fin n → R) :
    onesMatrix n R *ᵥ u = (∑ j : Fin n, u j) • onesVec n R := by ext i; simp
/-- Multiplying `E_n` on the left by `u` scales `1_n` by the entry sum of `u`. -/
theorem vecMul_onesMatrix_eq_sum_smul (u : Fin n → R) :
    u ᵥ* onesMatrix n R = (∑ i : Fin n, u i) • onesVec n R := by ext j; simp
/-- Bilinear form `1_n^T M 1_n` equals the sum of all entries of `M`. -/
theorem onesVec_dotProduct_mulVec_onesVec (M : Matrix (Fin n) (Fin n) R) :
    onesVec n R ⬝ᵥ (M *ᵥ onesVec n R) = ∑ i : Fin n, ∑ j : Fin n, M i j := by simp [Matrix.mulVec]
end OnesSemiring

/-- Action `E_n 1_n = n • 1_n` of the all-ones matrix on the all-ones vector. -/
theorem onesMatrix_mulVec_onesVec (n : ℕ) (R : Type*) [Semiring R] :
    onesMatrix n R *ᵥ onesVec n R = (n : R) • onesVec n R := by
  rw [mulVec_onesMatrix_eq_sum_smul]; simp
/-- Multiplicative identity `E_n * E_n = n • E_n` for the all-ones matrix. -/
theorem onesMatrix_mul_onesMatrix (n : ℕ) (R : Type*) [Semiring R] :
    onesMatrix n R * onesMatrix n R = (n : R) • onesMatrix n R := by
  ext i j; simp [Matrix.mul_apply]

section OnesCommSemiring
variable {R : Type*} {n : ℕ} [CommSemiring R]

/-- The all-ones matrix `E_n` annihilates every vector in `{1_n}^⊥`. -/
theorem onesMatrix_mulVec_of_mem_onesOrtho {u : Fin n → R} (hu : u ∈ onesOrtho R n) :
    onesMatrix n R *ᵥ u = 0 := by
  rw [mulVec_onesMatrix_eq_sum_smul, mem_onesOrtho_iff_sum_eq_zero.mp hu, zero_smul]
private theorem vecMulVec_mulVec (a b u : Fin n → R) :
    Matrix.vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
private theorem vecMulVec_mul_vecMulVec (a b c d : Fin n → R) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem mul_vecMulVec (M : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem vecMulVec_mul (a b : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.vecMulVec a b * M = Matrix.vecMulVec a (Mᵀ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end OnesCommSemiring

/-! ### Type S matrices (constant row and column sum) and subalgebra -/

section TypeSSemiring
variable {R : Type*} {n : ℕ} [Semiring R]

/-- A square matrix `M` has constant row and column sum with weight `w` if every row sum and
every column sum equals `n * w`. -/
def HasConstantSumWith (M : Matrix (Fin n) (Fin n) R) (w : R) : Prop :=
  ∀ i : Fin n, (∑ j : Fin n, M i j = (n : R) * w) ∧ (∑ j : Fin n, M j i = (n : R) * w)
theorem hasConstantSumWith_def (M : Matrix (Fin n) (Fin n) R) (w : R) :
    HasConstantSumWith M w =
      ∀ i : Fin n, (∑ j : Fin n, M i j = (n : R) * w) ∧ (∑ j : Fin n, M j i = (n : R) * w) := by
  rfl
@[simp, grind =] theorem hasConstantSumWith_iff {M : Matrix (Fin n) (Fin n) R} {w : R} :
    HasConstantSumWith M w ↔
      ∀ i : Fin n, (∑ j : Fin n, M i j = (n : R) * w) ∧ (∑ j : Fin n, M j i = (n : R) * w) := by
  rfl

/-- Constant row sum `∑_j M_{i, j} = n * w` of a matrix with weight `w`. -/
theorem HasConstantSumWith.row_sum {M : Matrix (Fin n) (Fin n) R} {w : R}
    (h : HasConstantSumWith M w) (i : Fin n) : ∑ j : Fin n, M i j = (n : R) * w := (h i).1
/-- Constant column sum `∑_j M_{j, i} = n * w` of a matrix with weight `w`. -/
theorem HasConstantSumWith.col_sum {M : Matrix (Fin n) (Fin n) R} {w : R}
    (h : HasConstantSumWith M w) (i : Fin n) : ∑ j : Fin n, M j i = (n : R) * w := (h i).2
/-- Action `M 1_n = (n * w) • 1_n` of a constant-sum matrix on `1_n`. -/
theorem HasConstantSumWith.mulVec_onesVec {M : Matrix (Fin n) (Fin n) R} {w : R}
    (h : HasConstantSumWith M w) : M *ᵥ onesVec n R = ((n : R) * w) • onesVec n R := by
  ext i; simpa [Matrix.mulVec] using h.row_sum i
/-- Transposing preserves constant row and column sums with the same weight `w`. -/
theorem HasConstantSumWith.transpose {M : Matrix (Fin n) (Fin n) R} {w : R}
    (h : HasConstantSumWith M w) : HasConstantSumWith Mᵀ w := fun i ↦ ⟨h.col_sum i, h.row_sum i⟩
/-- Action `M^T 1_n = (n * w) • 1_n` of the transpose of a constant-sum matrix on `1_n`. -/
theorem HasConstantSumWith.transpose_mulVec_onesVec {M : Matrix (Fin n) (Fin n) R} {w : R}
    (h : HasConstantSumWith M w) : Mᵀ *ᵥ onesVec n R = ((n : R) * w) • onesVec n R :=
  h.transpose.mulVec_onesVec
/-- The zero matrix has constant row and column sum with weight `0`. -/
theorem HasConstantSumWith.zero : HasConstantSumWith (0 : Matrix (Fin n) (Fin n) R) 0 := by simp
/-- Adding constant-sum matrices adds their weights. -/
theorem HasConstantSumWith.add {M N : Matrix (Fin n) (Fin n) R} {w₁ w₂ : R}
    (h₁ : HasConstantSumWith M w₁) (h₂ : HasConstantSumWith N w₂) :
    HasConstantSumWith (M + N) (w₁ + w₂) := fun i ↦ by
  simp [Finset.sum_add_distrib, h₁.row_sum i, h₂.row_sum i, h₁.col_sum i, h₂.col_sum i, mul_add]
/-- Multiplying constant-sum matrices with weights `w₁, w₂` gives weight `n * w₁ * w₂`. -/
theorem HasConstantSumWith.mul {M N : Matrix (Fin n) (Fin n) R} {w₁ w₂ : R}
    (h₁ : HasConstantSumWith M w₁) (h₂ : HasConstantSumWith N w₂) :
    HasConstantSumWith (M * N) ((n : R) * w₁ * w₂) := by
  intro i
  have hc : ((n : R) * w₁) * ((n : R) * w₂) = (n : R) * ((n : R) * w₁ * w₂) := by
    rw [mul_assoc, ← mul_assoc w₁, (Nat.cast_commute n w₁).symm.eq, mul_assoc]
  refine ⟨?_, ?_⟩
  · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h₂.row_sum, ← Finset.sum_mul, h₁.row_sum i, hc]
  · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h₁.col_sum, ← Finset.mul_sum, h₂.col_sum i, hc]

/-- A square matrix is of type `S` if it has constant row and column sums with some weight `w`. -/
def IsTypeS (M : Matrix (Fin n) (Fin n) R) : Prop := ∃ w : R, HasConstantSumWith M w
theorem isTypeS_def (M : Matrix (Fin n) (Fin n) R) :
    IsTypeS M = ∃ w : R, HasConstantSumWith M w := by rfl
@[simp, grind =] theorem isTypeS_iff {M : Matrix (Fin n) (Fin n) R} :
    IsTypeS M ↔ ∃ w : R, HasConstantSumWith M w := by rfl
/-- Transposing preserves the type-`S` property. -/
theorem IsTypeS.transpose {M : Matrix (Fin n) (Fin n) R} (h : IsTypeS M) : IsTypeS Mᵀ :=
  let ⟨w, hw⟩ := h; ⟨w, hw.transpose⟩
end TypeSSemiring

/-- The all-ones matrix `E_n` has constant row and column sum with weight `1`. -/
theorem hasConstantSumWith_onesMatrix (n : ℕ) (R : Type*) [Semiring R] :
    HasConstantSumWith (onesMatrix n R) 1 := fun _ ↦ by simp
/-- For `0 < n`, the identity matrix has constant row and column sum with weight `n⁻¹`. -/
theorem hasConstantSumWith_one {K : Type*} {n : ℕ} [DivisionSemiring K] [CharZero K]
    (hn : 0 < n) : HasConstantSumWith (1 : Matrix (Fin n) (Fin n) K) (n : K)⁻¹ := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro i; simp [Matrix.one_apply, hn0]
/-- Negating a constant-sum matrix negates its weight. -/
theorem HasConstantSumWith.neg {R : Type*} {n : ℕ} [Ring R]
    {M : Matrix (Fin n) (Fin n) R} {w : R} (h : HasConstantSumWith M w) :
    HasConstantSumWith (-M) (-w) := fun i ↦ by simp [h.row_sum i, h.col_sum i]
/-- Subtracting constant-sum matrices subtracts their weights. -/
theorem HasConstantSumWith.sub {R : Type*} {n : ℕ} [Ring R]
    {M N : Matrix (Fin n) (Fin n) R} {w₁ w₂ : R}
    (h₁ : HasConstantSumWith M w₁) (h₂ : HasConstantSumWith N w₂) :
    HasConstantSumWith (M - N) (w₁ - w₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg
/-- Scaling a constant-sum matrix by `c` scales its weight by `c`. -/
theorem HasConstantSumWith.smul {R : Type*} {n : ℕ} [CommSemiring R]
    {M : Matrix (Fin n) (Fin n) R} {w : R} (c : R) (h : HasConstantSumWith M w) :
    HasConstantSumWith (c • M) (c * w) := fun i ↦ by
  simp [← Finset.mul_sum, h.row_sum i, h.col_sum i, mul_left_comm]
/-- Every constant-sum matrix maps `{1_n}^⊥` into itself. -/
theorem HasConstantSumWith.mulVec_mem_onesOrtho {R : Type*} {n : ℕ} [CommSemiring R]
    {M : Matrix (Fin n) (Fin n) R} {w : R} (hM : HasConstantSumWith M w)
    {u : Fin n → R} (hu : u ∈ onesOrtho R n) : M *ᵥ u ∈ onesOrtho R n := by
  rw [mem_onesOrtho_iff, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hM.transpose_mulVec_onesVec, smul_dotProduct, onesVec_dotProduct,
    mem_onesOrtho_iff_sum_eq_zero.mp hu, smul_zero]

/-- The submodule `S_n` of `n × n` matrices having the constant row and column sum property. -/
def typeSSubspace (R : Type*) (n : ℕ) [CommRing R] : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | IsTypeS M}
  add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, h₁.add h₂⟩
  zero_mem' := ⟨0, HasConstantSumWith.zero⟩
  smul_mem' := fun c _ ⟨w, hw⟩ ↦ ⟨c * w, hw.smul c⟩
theorem typeSSubspace_def (R : Type*) (n : ℕ) [CommRing R] :
    (typeSSubspace R n : Set (Matrix (Fin n) (Fin n) R)) = {M | IsTypeS M} := by rfl
@[simp, grind =] theorem mem_typeSSubspace_iff {R : Type*} {n : ℕ} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} : M ∈ typeSSubspace R n ↔ IsTypeS M := by rfl

/-- Over a characteristic-zero field `K`, `S_n` is a unital `K`-subalgebra of
`Matrix (Fin n) (Fin n) K`. -/
def typeSSubalgebra (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | IsTypeS M}
  mul_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨(n : K) * w₁ * w₂, h₁.mul h₂⟩
  one_mem' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ i.elim0⟩
    · exact ⟨(n : K)⁻¹, hasConstantSumWith_one hn⟩
  add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, h₁.add h₂⟩
  zero_mem' := ⟨0, HasConstantSumWith.zero⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ i.elim0⟩
    · exact ⟨r * (n : K)⁻¹, (hasConstantSumWith_one hn).smul r⟩
theorem typeSSubalgebra_def (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    (typeSSubalgebra K n : Set (Matrix (Fin n) (Fin n) K)) = {M | IsTypeS M} := by rfl
@[simp, grind =] theorem mem_typeSSubalgebra_iff {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {M : Matrix (Fin n) (Fin n) K} : M ∈ typeSSubalgebra K n ↔ IsTypeS M := by rfl
@[simp] theorem toSubmodule_typeSSubalgebra (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    (typeSSubalgebra K n).toSubmodule = typeSSubspace K n := by rfl

/-- Orthogonality characterization of `S_n`: `M ∈ S_n` if and only if `1_n^T M u = 0` and
`u^T M 1_n = 0` for all `u ∈ {1_n}^⊥`. -/
theorem mem_typeSSubspace_iff_ortho {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {M : Matrix (Fin n) (Fin n) K} :
    M ∈ typeSSubspace K n ↔
      ∀ u ∈ onesOrtho K n, onesVec n K ⬝ᵥ (M *ᵥ u) = 0 ∧ u ⬝ᵥ (M *ᵥ onesVec n K) = 0 := by
  constructor
  · rintro ⟨w, hw⟩ u hu
    exact ⟨by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw.transpose_mulVec_onesVec,
        smul_dotProduct, onesVec_dotProduct, mem_onesOrtho_iff_sum_eq_zero.mp hu, smul_zero],
      by rw [hw.mulVec_onesVec, dotProduct_smul, mem_onesOrtho_iff.mp hu, smul_zero]⟩
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ i.elim0⟩
    · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      let i₀ : Fin n := ⟨0, hn⟩
      have hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = ∑ j : Fin n, M i₀ j := fun i ↦ by
        simpa [sub_dotProduct, single_dotProduct, Matrix.mulVec, sub_eq_zero] using
          (h (Pi.single i 1 - Pi.single i₀ 1) (sub_single_mem_onesOrtho i i₀)).2
      have hcol : ∀ i : Fin n, ∑ j : Fin n, M j i = ∑ j : Fin n, M j i₀ := fun i ↦ by
        simpa [Matrix.mulVec_sub, Matrix.mulVec_single_one, Finset.sum_sub_distrib, sub_eq_zero]
          using (h (Pi.single i 1 - Pi.single i₀ 1) (sub_single_mem_onesOrtho i i₀)).1
      have hrc : ∑ j : Fin n, M i₀ j = ∑ j : Fin n, M j i₀ := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, M i j = (n : K) * ∑ j : Fin n, M i₀ j := by simp [hrow]
        have h2 : ∑ j : Fin n, ∑ i : Fin n, M i j = (n : K) * ∑ j : Fin n, M j i₀ := by simp [hcol]
        rw [Finset.sum_comm] at h2; exact mul_left_cancel₀ hn0 (h1.symm.trans h2)
      have hmul : (n : K) * ((∑ j : Fin n, M i₀ j) / (n : K)) = ∑ j : Fin n, M i₀ j :=
        mul_div_cancel₀ _ hn0
      exact ⟨(∑ j : Fin n, M i₀ j) / (n : K), fun i ↦
        ⟨(hrow i).trans hmul.symm, (hcol i).trans (hrc.symm.trans hmul.symm)⟩⟩

/-- Real specialization of the orthogonality characterization of `S_n`. -/
theorem mem_typeSSubspace_real_iff_ortho {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ typeSSubspace ℝ n ↔
      ∀ u ∈ onesOrtho ℝ n, onesVec n ℝ ⬝ᵥ (M *ᵥ u) = 0 ∧ u ⬝ᵥ (M *ᵥ onesVec n ℝ) = 0 :=
  mem_typeSSubspace_iff_ortho

/-! ### Type V matrices (vertex cross sum property) -/

section TypeVAddCommMonoid
variable {R : Type*} {n : ℕ} [AddCommMonoid R]

/-- A square matrix `M` satisfies the vertex cross sum identity if
`M i j + M k l = M i l + M k j` for all indices `i, j, k, l`. -/
def HasVertexCrossSum (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k l : Fin n, M i j + M k l = M i l + M k j
theorem hasVertexCrossSum_def (M : Matrix (Fin n) (Fin n) R) :
    HasVertexCrossSum M = ∀ i j k l : Fin n, M i j + M k l = M i l + M k j := by rfl
@[simp, grind =] theorem hasVertexCrossSum_iff {M : Matrix (Fin n) (Fin n) R} :
    HasVertexCrossSum M ↔ ∀ i j k l : Fin n, M i j + M k l = M i l + M k j := by rfl
/-- Transposing preserves the vertex cross sum identity. -/
theorem HasVertexCrossSum.transpose {M : Matrix (Fin n) (Fin n) R} (h : HasVertexCrossSum M) :
    HasVertexCrossSum Mᵀ := fun i j k l ↦ by simpa [add_comm] using h j i l k

/-- A square matrix is of type `V` if it satisfies the vertex cross sum identity and its entries
sum to `0`. -/
def IsTypeV (M : Matrix (Fin n) (Fin n) R) : Prop :=
  HasVertexCrossSum M ∧ ∑ i : Fin n, ∑ j : Fin n, M i j = 0
theorem isTypeV_def (M : Matrix (Fin n) (Fin n) R) :
    IsTypeV M = (HasVertexCrossSum M ∧ ∑ i : Fin n, ∑ j : Fin n, M i j = 0) := by rfl
@[simp, grind =] theorem isTypeV_iff {M : Matrix (Fin n) (Fin n) R} :
    IsTypeV M ↔ HasVertexCrossSum M ∧ ∑ i : Fin n, ∑ j : Fin n, M i j = 0 := by rfl
/-- Transposing preserves the type-`V` property. -/
theorem IsTypeV.transpose {M : Matrix (Fin n) (Fin n) R} (h : IsTypeV M) : IsTypeV Mᵀ :=
  ⟨h.1.transpose, by simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact h.2⟩
end TypeVAddCommMonoid

/-- The submodule `V_n` of `n × n` matrices of type `V`. -/
def typeVSubspace (R : Type*) (n : ℕ) [CommRing R] : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | IsTypeV M}
  add_mem' {A B} ha hb := ⟨fun i j k l ↦ by
    dsimp
    calc (A i j + B i j) + (A k l + B k l) = (A i j + A k l) + (B i j + B k l) := by abel
      _ = (A i l + A k j) + (B i l + B k j) := by rw [ha.1 i j k l, hb.1 i j k l]
      _ = (A i l + B i l) + (A k j + B k j) := by abel,
    by simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ by simp, by simp⟩
  smul_mem' c M hM := ⟨fun i j k l ↦ by dsimp; rw [← mul_add, hM.1 i j k l, mul_add],
    by simp [← Finset.mul_sum, hM.2]⟩
theorem typeVSubspace_def (R : Type*) (n : ℕ) [CommRing R] :
    (typeVSubspace R n : Set (Matrix (Fin n) (Fin n) R)) = {M | IsTypeV M} := by rfl
@[simp, grind =] theorem mem_typeVSubspace_iff {R : Type*} {n : ℕ} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} : M ∈ typeVSubspace R n ↔ IsTypeV M := by rfl

/-- Orthogonality characterization of `V_n`: `M ∈ V_n` if and only if `u^T M v = 0` for all
`u, v ∈ {1_n}^⊥` and `1_n^T M 1_n = 0`. -/
theorem mem_typeVSubspace_iff_ortho {R : Type*} {n : ℕ} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ typeVSubspace R n ↔
      (∀ u ∈ onesOrtho R n, ∀ v ∈ onesOrtho R n, u ⬝ᵥ (M *ᵥ v) = 0) ∧
        onesVec n R ⬝ᵥ (M *ᵥ onesVec n R) = 0 := by
  constructor
  · rintro ⟨hcross, hsum⟩
    refine ⟨fun u hu v hv ↦ ?_, by rwa [onesVec_dotProduct_mulVec_onesVec]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dotProduct]
    · let i₀ : Fin n := ⟨0, hn⟩
      have hentry : ∀ i j : Fin n, M i j = M i i₀ + M i₀ j - M i₀ i₀ := fun i j ↦
        eq_sub_of_add_eq (hcross i j i₀ i₀)
      have hu0 : ∑ i : Fin n, u i = 0 := mem_onesOrtho_iff_sum_eq_zero.mp hu
      have hv0 : ∑ j : Fin n, v j = 0 := mem_onesOrtho_iff_sum_eq_zero.mp hv
      calc
        u ⬝ᵥ (M *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, u i * ((M i i₀ + M i₀ j - M i₀ i₀) * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ((u i * M i i₀) * v j + u i * (M i₀ j * v j) - (M i₀ i₀ * u i) * v j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : Fin n, u i * M i i₀) * (∑ j : Fin n, v j) +
              (∑ i : Fin n, u i) * (∑ j : Fin n, M i₀ j * v j) -
              (M i₀ i₀ * ∑ i : Fin n, u i) * (∑ j : Fin n, v j) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
        _ = 0 := by simp [hu0, hv0]
  · rintro ⟨hortho, hsum⟩
    refine ⟨fun i j k l ↦ ?_, by rwa [← onesVec_dotProduct_mulVec_onesVec]⟩
    have h0 := hortho (Pi.single i 1 - Pi.single k 1) (sub_single_mem_onesOrtho i k)
      (Pi.single j 1 - Pi.single l 1) (sub_single_mem_onesOrtho j l)
    simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct,
      single_dotProduct, one_mul, Pi.sub_apply, Matrix.col_apply] at h0
    calc M i j + M k l = ((M i j - M i l) - (M k j - M k l)) + (M i l + M k j) := by abel
      _ = M i l + M k j := by rw [h0, zero_add]

/-! ### Rank-two representation, dimensions, and spectral properties of `V_n` -/

section TypeVCommRing
variable {R : Type*} {n : ℕ} [CommRing R]

/-- Every matrix `a 1_n^T + 1_n b^T` with `a, b ∈ {1_n}^⊥` belongs to `V_n`. -/
theorem vecMulVec_onesVec_add_mem_typeVSubspace {a b : Fin n → R}
    (ha : a ∈ onesOrtho R n) (hb : b ∈ onesOrtho R n) :
    Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b ∈ typeVSubspace R n :=
  ⟨fun _ _ _ _ ↦ by
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, onesVec_apply, mul_one, one_mul]; abel,
   by simp [Matrix.vecMulVec_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      mem_onesOrtho_iff_sum_eq_zero.mp ha, mem_onesOrtho_iff_sum_eq_zero.mp hb]⟩

/-- Action `(a 1_n^T + 1_n b^T) 1_n = n • a` when `b ∈ {1_n}^⊥`. -/
theorem vecMulVec_onesVec_add_mulVec_onesVec {a b : Fin n → R} (hb : b ∈ onesOrtho R n) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b) *ᵥ onesVec n R =
      (n : R) • a := by
  rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, onesVec_dotProduct_self,
    dotProduct_onesVec, mem_onesOrtho_iff_sum_eq_zero.mp hb, zero_smul, add_zero]

/-- Transposing `a 1_n^T + 1_n b^T` swaps `a` and `b`. -/
theorem transpose_vecMulVec_onesVec_add (a b : Fin n → R) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b)ᵀ =
      Matrix.vecMulVec b (onesVec n R) + Matrix.vecMulVec (onesVec n R) a := by
  rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]

private theorem vecMulVec_onesVec_add_eq_mul_fin_two (a b : Fin n → R) :
    Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b =
      Matrix.of (fun i (p : Fin 2) ↦ if p = 0 then a i else 1) *
        Matrix.of (fun (p : Fin 2) j ↦ if p = 0 then 1 else b j) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]

/-- Characteristic polynomial of an element `a 1_n^T + 1_n b^T ∈ V_n` for `n ≥ 2`:
`χ_M(X) = X^{n - 2} (X^2 - n (b ⬝ᵥ a))`. -/
theorem charpoly_vecMulVec_onesVec_add (hn : 2 ≤ n) {a b : Fin n → R}
    (ha : a ∈ onesOrtho R n) (hb : b ∈ onesOrtho R n) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b).charpoly =
      Polynomial.X ^ (n - 2) * (Polynomial.X ^ 2 - Polynomial.C ((n : R) * (b ⬝ᵥ a))) := by
  let A : Matrix (Fin n) (Fin 2) R := Matrix.of fun i p ↦ if p = 0 then a i else 1
  let B : Matrix (Fin 2) (Fin n) R := Matrix.of fun p j ↦ if p = 0 then 1 else b j
  have hBA : B * A = Matrix.of ![![0, (n : R)], ![b ⬝ᵥ a, 0]] := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [A, B, Matrix.mul_apply, dotProduct,
        mem_onesOrtho_iff_sum_eq_zero.mp ha, mem_onesOrtho_iff_sum_eq_zero.mp hb]
  rw [vecMulVec_onesVec_add_eq_mul_fin_two,
    Matrix.charpoly_mul_comm_of_le A B (by simpa using hn), hBA]
  simp only [Fintype.card_fin]; congr 1
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
    Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, sub_zero, zero_sub, map_mul, map_natCast, mul_neg, neg_mul,
    sub_neg_eq_add]
  ring

/-- Action of `a 1_n^T + 1_n b^T` on the two-dimensional span `α • a + β • 1_n`. -/
theorem mulVec_vecMulVec_onesVec_add_span {a b : Fin n → R}
    (ha : a ∈ onesOrtho R n) (hb : b ∈ onesOrtho R n) (α β : R) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b) *ᵥ
        (α • a + β • onesVec n R) =
      ((n : R) * β) • a + (α * (b ⬝ᵥ a)) • onesVec n R := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    vecMulVec_onesVec_add_mulVec_onesVec hb, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    onesVec_dotProduct, mem_onesOrtho_iff_sum_eq_zero.mp ha, zero_smul, zero_add,
    smul_smul, smul_smul, add_comm, mul_comm β]

/-- The constant-sum submodule `S_n` is closed under matrix multiplication. -/
theorem mul_mem_typeSSubspace {S S' : Matrix (Fin n) (Fin n) R}
    (hS : S ∈ typeSSubspace R n) (hS' : S' ∈ typeSSubspace R n) : S * S' ∈ typeSSubspace R n :=
  let ⟨w₁, hw₁⟩ := hS; let ⟨w₂, hw₂⟩ := hS'; ⟨(n : R) * w₁ * w₂, hw₁.mul hw₂⟩

/-- Left multiplication by an element of `S_n` preserves `V_n`. -/
theorem mul_mem_typeVSubspace_of_left {S V : Matrix (Fin n) (Fin n) R}
    (hS : S ∈ typeSSubspace R n) (hV : V ∈ typeVSubspace R n) : S * V ∈ typeVSubspace R n := by
  obtain ⟨w, hw⟩ := hS; obtain ⟨hVortho, hVsum⟩ := mem_typeVSubspace_iff_ortho.mp hV
  refine mem_typeVSubspace_iff_ortho.mpr ⟨fun u hu v hv ↦ ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact hVortho (Sᵀ *ᵥ u) (hw.transpose.mulVec_mem_onesOrtho hu) v hv
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hw.transpose_mulVec_onesVec, smul_dotProduct, hVsum, smul_zero]

/-- Right multiplication by an element of `S_n` preserves `V_n`. -/
theorem mul_mem_typeVSubspace_of_right {V S : Matrix (Fin n) (Fin n) R}
    (hV : V ∈ typeVSubspace R n) (hS : S ∈ typeSSubspace R n) : V * S ∈ typeVSubspace R n := by
  obtain ⟨w, hw⟩ := hS; obtain ⟨hVortho, hVsum⟩ := mem_typeVSubspace_iff_ortho.mp hV
  refine mem_typeVSubspace_iff_ortho.mpr ⟨fun u hu v hv ↦ ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec]; exact hVortho u hu (S *ᵥ v) (hw.mulVec_mem_onesOrtho hv)
  · rw [← Matrix.mulVec_mulVec, hw.mulVec_onesVec, Matrix.mulVec_smul, dotProduct_smul,
      hVsum, smul_zero]

/-- Explicit formula for left multiplication of `a 1_n^T + 1_n b^T` by `S ∈ S_n` of weight `w`. -/
theorem mul_vecMulVec_onesVec_add_of_hasConstantSumWith {S : Matrix (Fin n) (Fin n) R} {w : R}
    (hS : HasConstantSumWith S w) (a b : Fin n → R) :
    S * (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b) =
      Matrix.vecMulVec (S *ᵥ a) (onesVec n R) +
        ((n : R) * w) • Matrix.vecMulVec (onesVec n R) b := by
  rw [mul_add, mul_vecMulVec, mul_vecMulVec, hS.mulVec_onesVec, Matrix.smul_vecMulVec]

/-- Explicit formula for right multiplication of `a 1_n^T + 1_n b^T` by `S ∈ S_n` of weight `w`. -/
theorem vecMulVec_onesVec_add_mul_of_hasConstantSumWith {S : Matrix (Fin n) (Fin n) R} {w : R}
    (hS : HasConstantSumWith S w) (a b : Fin n → R) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b) * S =
      ((n : R) * w) • Matrix.vecMulVec a (onesVec n R) +
        Matrix.vecMulVec (onesVec n R) (Sᵀ *ᵥ b) := by
  rw [add_mul, vecMulVec_mul, vecMulVec_mul, hS.transpose_mulVec_onesVec, Matrix.vecMulVec_smul]

/-- Explicit product formula for two elements of `V_n`:
`(a 1_n^T + 1_n b^T) (c 1_n^T + 1_n d^T) = (b ⬝ᵥ c) E_n + n (a d^T)` for `b, c ∈ {1_n}^⊥`. -/
theorem vecMulVec_onesVec_add_mul_vecMulVec_onesVec_add {a b c d : Fin n → R}
    (hb : b ∈ onesOrtho R n) (hc : c ∈ onesOrtho R n) :
    (Matrix.vecMulVec a (onesVec n R) + Matrix.vecMulVec (onesVec n R) b) *
        (Matrix.vecMulVec c (onesVec n R) + Matrix.vecMulVec (onesVec n R) d) =
      (b ⬝ᵥ c) • onesMatrix n R + (n : R) • Matrix.vecMulVec a d := by
  rw [add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, onesVec_dotProduct,
    mem_onesOrtho_iff_sum_eq_zero.mp hc, zero_smul, zero_add, onesVec_dotProduct_self,
    vecMulVec_onesVec, dotProduct_onesVec, mem_onesOrtho_iff_sum_eq_zero.mp hb, zero_smul,
    add_zero, add_comm]

/-- For `a, d ∈ {1_n}^⊥`, the outer product `a d^T` has constant row and column sum `0`. -/
theorem hasConstantSumWith_vecMulVec_of_mem_onesOrtho {a d : Fin n → R}
    (ha : a ∈ onesOrtho R n) (hd : d ∈ onesOrtho R n) :
    HasConstantSumWith (Matrix.vecMulVec a d) 0 := fun i ↦ by
  simp [Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul,
    mem_onesOrtho_iff_sum_eq_zero.mp ha, mem_onesOrtho_iff_sum_eq_zero.mp hd]
end TypeVCommRing

section TypeVFieldCharZero
variable {K : Type*} {n : ℕ} [Field K] [CharZero K]

/-- Uniqueness of `(a, b) ∈ {1_n}^⊥ × {1_n}^⊥` in the representation `a 1_n^T + 1_n b^T`. -/
theorem vecMulVec_onesVec_add_eq_iff {a a' b b' : Fin n → K}
    (ha : a ∈ onesOrtho K n) (ha' : a' ∈ onesOrtho K n)
    (hb : b ∈ onesOrtho K n) (hb' : b' ∈ onesOrtho K n) :
    Matrix.vecMulVec a (onesVec n K) + Matrix.vecMulVec (onesVec n K) b =
        Matrix.vecMulVec a' (onesVec n K) + Matrix.vecMulVec (onesVec n K) b' ↔
      a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Subsingleton.elim a a', Subsingleton.elim b b'⟩
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 := congrArg (fun M ↦ M *ᵥ onesVec n K) h
    rw [vecMulVec_onesVec_add_mulVec_onesVec hb, vecMulVec_onesVec_add_mulVec_onesVec hb'] at h1
    have h2 := congrArg (fun M ↦ Mᵀ *ᵥ onesVec n K) h
    rw [transpose_vecMulVec_onesVec_add, transpose_vecMulVec_onesVec_add,
      vecMulVec_onesVec_add_mulVec_onesVec ha, vecMulVec_onesVec_add_mulVec_onesVec ha'] at h2
    exact ⟨smul_right_injective _ hn0 h1, smul_right_injective _ hn0 h2⟩

/-- Characterization of `V_n`: a matrix `M` lies in `V_n` if and only if `M = a 1_n^T + 1_n b^T`
for vectors `a, b ∈ {1_n}^⊥`. -/
theorem mem_typeVSubspace_iff_exists_vecMulVec {M : Matrix (Fin n) (Fin n) K} :
    M ∈ typeVSubspace K n ↔
      ∃ a ∈ onesOrtho K n, ∃ b ∈ onesOrtho K n,
        M = Matrix.vecMulVec a (onesVec n K) + Matrix.vecMulVec (onesVec n K) b := by
  refine ⟨fun ⟨hcross, hsum⟩ ↦ ?_, fun ⟨a, ha, b, hb, hM⟩ ↦
    hM ▸ vecMulVec_onesVec_add_mem_typeVSubspace ha hb⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, (onesOrtho K 0).zero_mem, 0, (onesOrtho K 0).zero_mem, Matrix.ext fun i ↦ i.elim0⟩
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let a : Fin n → K := fun i ↦ (∑ l : Fin n, M i l) / (n : K)
    let b : Fin n → K := fun j ↦ (∑ k : Fin n, M k j) / (n : K)
    have ha : a ∈ onesOrtho K n := by
      rw [mem_onesOrtho_iff_sum_eq_zero]; simp only [a, ← Finset.sum_div, hsum, zero_div]
    have hb : b ∈ onesOrtho K n := by
      rw [mem_onesOrtho_iff_sum_eq_zero]; simp only [b, ← Finset.sum_div]
      rw [Finset.sum_comm, hsum, zero_div]
    refine ⟨a, ha, b, hb, Matrix.ext fun i j ↦ ?_⟩
    have hcs : ∑ k : Fin n, ∑ l : Fin n, (M i j + M k l) =
        ∑ k : Fin n, ∑ l : Fin n, (M i l + M k j) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hcross i j k l
    have hlhs : ∑ k : Fin n, ∑ l : Fin n, (M i j + M k l) = (n : K) ^ 2 * M i j := by
      simp [Finset.sum_add_distrib, hsum, sq, mul_assoc]
    have hrhs : ∑ k : Fin n, ∑ l : Fin n, (M i l + M k j) =
        (n : K) * (∑ l : Fin n, M i l) + (n : K) * (∑ k : Fin n, M k j) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hij : (n : K) ^ 2 * M i j = (n : K) ^ 2 * (a i + b j) := by
      rw [← hlhs, hcs, hrhs]; dsimp [a, b]; field_simp [hn0]
    simpa [Matrix.vecMulVec_apply] using mul_left_cancel₀ (pow_ne_zero 2 hn0) hij

/-- Unique existence of `(a, b) ∈ {1_n}^⊥ × {1_n}^⊥` with `M = a 1_n^T + 1_n b^T` for `M ∈ V_n`. -/
theorem existsUnique_vecMulVec_of_mem_typeVSubspace {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ typeVSubspace K n) :
    ∃! p : onesOrtho K n × onesOrtho K n,
      M = Matrix.vecMulVec (p.1 : Fin n → K) (onesVec n K) +
        Matrix.vecMulVec (onesVec n K) (p.2 : Fin n → K) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hM
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hEq ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (vecMulVec_onesVec_add_eq_iff ha ha' hb hb').mp hEq; rfl

/-- An element `a 1_n^T + 1_n b^T ∈ V_n` with `a, b ∈ {1_n}^⊥` is symmetric iff `a = b`. -/
theorem isSymm_vecMulVec_onesVec_add_iff {a b : Fin n → K}
    (ha : a ∈ onesOrtho K n) (hb : b ∈ onesOrtho K n) :
    (Matrix.vecMulVec a (onesVec n K) + Matrix.vecMulVec (onesVec n K) b).IsSymm ↔ a = b := by
  rw [Matrix.IsSymm, transpose_vecMulVec_onesVec_add, vecMulVec_onesVec_add_eq_iff hb ha ha hb]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- Every matrix in `V_n` has rank at most `2`. -/
theorem rank_le_two_of_mem_typeVSubspace {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ typeVSubspace K n) : M.rank ≤ 2 := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hM
  rw [vecMulVec_onesVec_add_eq_mul_fin_two]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- The product of any two matrices in `V_n` belongs to `S_n`. -/
theorem mul_mem_typeSSubspace_of_typeV {V V' : Matrix (Fin n) (Fin n) K}
    (hV : V ∈ typeVSubspace K n) (hV' : V' ∈ typeVSubspace K n) : V * V' ∈ typeSSubspace K n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hV
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hV'
  rw [vecMulVec_onesVec_add_mul_vecMulVec_onesVec_add hb hc]
  refine ⟨b ⬝ᵥ c, ?_⟩
  simpa using ((hasConstantSumWith_onesMatrix n K).smul (b ⬝ᵥ c)).add
    ((hasConstantSumWith_vecMulVec_of_mem_onesOrtho ha hd).smul (n : K))
end TypeVFieldCharZero

/-- Real specialization of `M ∈ V_n ↔ ∃ a b ∈ {1_n}^⊥, M = a 1_n^T + 1_n b^T`. -/
theorem mem_typeVSubspace_real_iff_exists_vecMulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ typeVSubspace ℝ n ↔
      ∃ a ∈ onesOrtho ℝ n, ∃ b ∈ onesOrtho ℝ n,
        M = Matrix.vecMulVec a (onesVec n ℝ) + Matrix.vecMulVec (onesVec n ℝ) b :=
  mem_typeVSubspace_iff_exists_vecMulVec

/-- Canonical linear equivalence `{1_n}^⊥ × {1_n}^⊥ ≃ₗ[K] V_n` sending `(a, b)` to
`a 1_n^T + 1_n b^T`. -/
noncomputable def typeVLinearEquiv (K : Type*) (n : ℕ) [Field K] [CharZero K] :
    (onesOrtho K n × onesOrtho K n) ≃ₗ[K] typeVSubspace K n :=
  let toV : (onesOrtho K n × onesOrtho K n) →ₗ[K] typeVSubspace K n :=
    { toFun := fun p ↦ ⟨Matrix.vecMulVec (p.1 : Fin n → K) (onesVec n K) +
          Matrix.vecMulVec (onesVec n K) (p.2 : Fin n → K),
        vecMulVec_onesVec_add_mem_typeVSubspace p.1.2 p.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ by
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Prod.fst_add, Prod.snd_add,
          Submodule.coe_add, Pi.add_apply, onesVec_apply]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun _ _ ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, Matrix.smul_apply, Matrix.add_apply,
          Matrix.vecMulVec_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          onesVec_apply]; ring }
  LinearEquiv.ofBijective toV
    ⟨fun p q h ↦ by
      obtain ⟨ha, hb⟩ := (vecMulVec_onesVec_add_eq_iff p.1.2 q.1.2 p.2.2 q.2.2).mp
        (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb),
     fun ⟨M, hM⟩ ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hM
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
theorem typeVLinearEquiv_def (K : Type*) (n : ℕ) [Field K] [CharZero K]
    (p : onesOrtho K n × onesOrtho K n) :
    (typeVLinearEquiv K n p : Matrix (Fin n) (Fin n) K) =
      Matrix.vecMulVec (p.1 : Fin n → K) (onesVec n K) +
        Matrix.vecMulVec (onesVec n K) (p.2 : Fin n → K) := by rfl
@[simp, grind =] theorem coe_typeVLinearEquiv_apply (K : Type*) (n : ℕ) [Field K] [CharZero K]
    (p : onesOrtho K n × onesOrtho K n) :
    (typeVLinearEquiv K n p : Matrix (Fin n) (Fin n) K) =
      Matrix.vecMulVec (p.1 : Fin n → K) (onesVec n K) +
        Matrix.vecMulVec (onesVec n K) (p.2 : Fin n → K) := by rfl
/-- Over a characteristic-zero field `K`, `V_n` has dimension `2 * n - 2` when `0 < n`. -/
theorem finrank_typeVSubspace {K : Type*} {n : ℕ} [Field K] [CharZero K] (hn : 0 < n) :
    Module.finrank K (typeVSubspace K n) = 2 * n - 2 := by
  rw [← (typeVLinearEquiv K n).finrank_eq, Module.finrank_prod, finrank_onesOrtho hn]; omega

/-! ### Matrix weight and explicit `S + V` projection components -/

section WeightDivisionSemiring
variable {K : Type*} {n : ℕ} [DivisionSemiring K]

/-- Matrix weight `wt M = (1 / n^2) ∑_{i, j} M_{i, j}`, defined as the mean of all entries. -/
def matrixWeight (M : Matrix (Fin n) (Fin n) K) : K :=
  (∑ i : Fin n, ∑ j : Fin n, M i j) / ((n : K) ^ 2)
theorem matrixWeight_def (M : Matrix (Fin n) (Fin n) K) :
    matrixWeight M = (∑ i : Fin n, ∑ j : Fin n, M i j) / ((n : K) ^ 2) := by rfl
@[simp, grind =] theorem matrixWeight_zero : matrixWeight (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  simp [matrixWeight_def]
@[simp, grind =] theorem matrixWeight_transpose (M : Matrix (Fin n) (Fin n) K) :
    matrixWeight Mᵀ = matrixWeight M := by
  rw [matrixWeight_def, matrixWeight_def]; simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]
/-- Matrix weight is additive: `wt (M + N) = wt M + wt N`. -/
theorem matrixWeight_add (M N : Matrix (Fin n) (Fin n) K) :
    matrixWeight (M + N) = matrixWeight M + matrixWeight N := by
  simp [matrixWeight_def, Finset.sum_add_distrib, add_div]
end WeightDivisionSemiring

/-- For `0 < n`, the all-ones matrix `E_n` has matrix weight `1`. -/
theorem matrixWeight_onesMatrix {K : Type*} {n : ℕ} [DivisionSemiring K] [CharZero K]
    (hn : 0 < n) : matrixWeight (onesMatrix n K) = 1 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [matrixWeight_def, sq, hn0]

section SVComponentsDivisionRing
variable {K : Type*} {n : ℕ} [DivisionRing K] (M N : Matrix (Fin n) (Fin n) K)

/-- Matrix weight commutes with negation: `wt (-M) = -wt M`. -/
theorem matrixWeight_neg : matrixWeight (-M) = -matrixWeight M := by
  simp [matrixWeight_def, neg_div]
/-- Matrix weight commutes with subtraction: `wt (M - N) = wt M - wt N`. -/
theorem matrixWeight_sub : matrixWeight (M - N) = matrixWeight M - matrixWeight N := by
  simp [sub_eq_add_neg, matrixWeight_add, matrixWeight_neg]

/-- Row-mean deviation vector `a_M` of `M`, with entries `a_i = (1 / n) ∑_j M_{i, j} - wt M`. -/
def svRowVec : Fin n → K := fun i ↦ (∑ j : Fin n, M i j) / (n : K) - matrixWeight M
theorem svRowVec_def : svRowVec M = fun i ↦ (∑ j : Fin n, M i j) / (n : K) - matrixWeight M := by
  rfl
@[simp, grind =] theorem svRowVec_apply (i : Fin n) :
    svRowVec M i = (∑ j : Fin n, M i j) / (n : K) - matrixWeight M := by rfl

/-- Column-mean deviation vector `b_M` of `M`, with entries `b_j = (1 / n) ∑_i M_{i, j} - wt M`. -/
def svColVec : Fin n → K := fun j ↦ (∑ i : Fin n, M i j) / (n : K) - matrixWeight M
theorem svColVec_def : svColVec M = fun j ↦ (∑ i : Fin n, M i j) / (n : K) - matrixWeight M := by
  rfl
@[simp, grind =] theorem svColVec_apply (j : Fin n) :
    svColVec M j = (∑ i : Fin n, M i j) / (n : K) - matrixWeight M := by rfl

/-- Row-deviation vector of `M^T` equals the column-deviation vector of `M`. -/
theorem svRowVec_transpose : svRowVec Mᵀ = svColVec M := by ext i; simp
/-- Column-deviation vector of `M^T` equals the row-deviation vector of `M`. -/
theorem svColVec_transpose : svColVec Mᵀ = svRowVec M := by ext j; simp
/-- For a symmetric matrix `M`, the column- and row-deviation vectors coincide. -/
theorem IsSymm.svColVec_eq_svRowVec {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) :
    svColVec M = svRowVec M := by rw [← svRowVec_transpose, hM.eq]
/-- Symmetric matrices satisfy `svColVec M = svRowVec M`. -/
theorem svColVec_eq_svRowVec_of_isSymm {M : Matrix (Fin n) (Fin n) K} (hM : M.IsSymm) :
    svColVec M = svRowVec M := IsSymm.svColVec_eq_svRowVec hM

/-- The `V_n`-component `M_V = a_M 1_n^T + 1_n b_M^T` of `M`. -/
def svPartV : Matrix (Fin n) (Fin n) K :=
  Matrix.vecMulVec (svRowVec M) (onesVec n K) + Matrix.vecMulVec (onesVec n K) (svColVec M)
theorem svPartV_def : svPartV M =
    Matrix.vecMulVec (svRowVec M) (onesVec n K) + Matrix.vecMulVec (onesVec n K) (svColVec M) := by
  rfl
@[simp, grind =] theorem svPartV_apply (i j : Fin n) :
    svPartV M i j = svRowVec M i + svColVec M j := by simp [svPartV_def, Matrix.vecMulVec_apply]

/-- The `S_n`-component `M_S = M - M_V` of `M`. -/
def svPartS : Matrix (Fin n) (Fin n) K := M - svPartV M
theorem svPartS_def : svPartS M = M - svPartV M := by rfl
@[simp, grind =] theorem svPartS_apply (i j : Fin n) : svPartS M i j = M i j - svPartV M i j := by
  rfl

/-- The weight-zero `S_n`-component `M_0 = M - M_V - (wt M) E_n` of `M`. -/
def svPartSZero : Matrix (Fin n) (Fin n) K := M - svPartV M - matrixWeight M • onesMatrix n K
theorem svPartSZero_def : svPartSZero M = M - svPartV M - matrixWeight M • onesMatrix n K := by rfl
@[simp, grind =] theorem svPartSZero_apply (i j : Fin n) :
    svPartSZero M i j = M i j - svPartV M i j - matrixWeight M := by simp [svPartSZero_def]
/-- Decomposition `M_S = M_0 + (wt M) E_n` of the `S_n`-component. -/
theorem svPartS_eq_svPartSZero_add : svPartS M = svPartSZero M + matrixWeight M • onesMatrix n K :=
  by simp [svPartS_def, svPartSZero_def]

/-- Canonical three-term decomposition `M = M_V + M_0 + (wt M) E_n`. -/
theorem eq_svPartV_add_svPartSZero_add_matrixWeight :
    M = svPartV M + svPartSZero M + matrixWeight M • onesMatrix n K := by
  rw [svPartSZero_def]; abel
end SVComponentsDivisionRing

/-- Real specialization of the canonical decomposition `M = M_V + M_0 + (wt M) E_n`. -/
theorem eq_svPartV_add_svPartSZero_add_matrixWeight_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = svPartV M + svPartSZero M + matrixWeight M • onesMatrix n ℝ :=
  eq_svPartV_add_svPartSZero_add_matrixWeight M

section SVComponentsField
variable {K : Type*} {n : ℕ} [Field K]

/-- Matrix weight is homogeneous under scalar multiplication: `wt (c • M) = c * wt M`. -/
theorem matrixWeight_smul (c : K) (M : Matrix (Fin n) (Fin n) K) :
    matrixWeight (c • M) = c * matrixWeight M := by
  simp [matrixWeight_def, ← Finset.mul_sum, mul_div_assoc]
/-- Every matrix in `V_n` has matrix weight `0`. -/
theorem matrixWeight_eq_zero_of_mem_typeVSubspace {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ typeVSubspace K n) : matrixWeight M = 0 := by rw [matrixWeight_def, hM.2, zero_div]
/-- The `V_n`-projection commutes with matrix transposition. -/
theorem svPartV_transpose (M : Matrix (Fin n) (Fin n) K) : (svPartV M)ᵀ = svPartV Mᵀ := by
  rw [svPartV_def, transpose_vecMulVec_onesVec_add, svPartV_def, svRowVec_transpose,
    svColVec_transpose]
/-- The weight-zero `S_n`-projection commutes with matrix transposition. -/
theorem svPartSZero_transpose (M : Matrix (Fin n) (Fin n) K) :
    (svPartSZero M)ᵀ = svPartSZero Mᵀ := by
  simp [svPartSZero_def, Matrix.transpose_sub, svPartV_transpose, Matrix.transpose_smul]
/-- The `S_n`-projection commutes with matrix transposition. -/
theorem svPartS_transpose (M : Matrix (Fin n) (Fin n) K) : (svPartS M)ᵀ = svPartS Mᵀ := by
  simp [svPartS_def, Matrix.transpose_sub, svPartV_transpose]
end SVComponentsField

section SVComponentsFieldCharZero
variable {K : Type*} {n : ℕ} [Field K] [CharZero K]

/-- If `M` has constant row and column sum with weight `w` and `0 < n`, then `wt M = w`. -/
theorem HasConstantSumWith.matrixWeight_eq {M : Matrix (Fin n) (Fin n) K} {w : K}
    (hn : 0 < n) (h : HasConstantSumWith M w) : matrixWeight M = w := by
  have hnsq : (n : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')
  have hsum : ∑ i : Fin n, ∑ j : Fin n, M i j = (n : K) ^ 2 * w := by
    simp [h.row_sum, sq, mul_assoc]
  rw [matrixWeight_def, hsum, mul_div_cancel_left₀ _ hnsq]

/-- For `0 < n`, any `M ∈ S_n` has constant row and column sum with weight `wt M`. -/
theorem hasConstantSumWith_matrixWeight_of_mem_typeSSubspace (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) K} (hM : M ∈ typeSSubspace K n) :
    HasConstantSumWith M (matrixWeight M) := by obtain ⟨w, hw⟩ := hM; rwa [hw.matrixWeight_eq hn]

/-- Identity `1_n^T M 1_n = n^2 * wt M` over any characteristic-zero field. -/
theorem onesVec_dotProduct_mulVec_onesVec_eq_sq_mul_matrixWeight (M : Matrix (Fin n) (Fin n) K) :
    onesVec n K ⬝ᵥ (M *ᵥ onesVec n K) = (n : K) ^ 2 * matrixWeight M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  · rw [onesVec_dotProduct_mulVec_onesVec, matrixWeight_def,
      mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))]

/-- The row-deviation vector `svRowVec M` lies in `{1_n}^⊥`. -/
theorem svRowVec_mem_onesOrtho (M : Matrix (Fin n) (Fin n) K) : svRowVec M ∈ onesOrtho K n := by
  rw [mem_onesOrtho_iff_sum_eq_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [svRowVec_apply, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, matrixWeight_def]
    field_simp [hn0]; ring
/-- The column-deviation vector `svColVec M` lies in `{1_n}^⊥`. -/
theorem svColVec_mem_onesOrtho (M : Matrix (Fin n) (Fin n) K) : svColVec M ∈ onesOrtho K n := by
  rw [← svRowVec_transpose]; exact svRowVec_mem_onesOrtho Mᵀ
/-- The `V`-component `svPartV M` belongs to `V_n`. -/
theorem svPartV_mem_typeVSubspace (M : Matrix (Fin n) (Fin n) K) :
    svPartV M ∈ typeVSubspace K n :=
  vecMulVec_onesVec_add_mem_typeVSubspace (svRowVec_mem_onesOrtho M) (svColVec_mem_onesOrtho M)
/-- The `V`-component `svPartV M` has matrix weight `0`. -/
theorem matrixWeight_svPartV (M : Matrix (Fin n) (Fin n) K) : matrixWeight (svPartV M) = 0 :=
  matrixWeight_eq_zero_of_mem_typeVSubspace (svPartV_mem_typeVSubspace M)

/-- The weight-zero `S_n`-component `M_0` has constant row and column sum `0`. -/
theorem hasConstantSumWith_svPartSZero_zero (M : Matrix (Fin n) (Fin n) K) :
    HasConstantSumWith (svPartSZero M) 0 := by
  intro i
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  have ha0 := mem_onesOrtho_iff_sum_eq_zero.mp (svRowVec_mem_onesOrtho M)
  have hb0 := mem_onesOrtho_iff_sum_eq_zero.mp (svColVec_mem_onesOrtho M)
  constructor
  · simp only [svPartSZero_apply, svPartV_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb0, add_zero, mul_zero]
    rw [svRowVec_apply]; field_simp [hn0]; ring
  · simp only [svPartSZero_apply, svPartV_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha0, zero_add, mul_zero]
    rw [svColVec_apply]; field_simp [hn0]; ring

/-- The component `svPartSZero M` belongs to `S_n`. -/
theorem svPartSZero_mem_typeSSubspace (M : Matrix (Fin n) (Fin n) K) :
    svPartSZero M ∈ typeSSubspace K n := ⟨0, hasConstantSumWith_svPartSZero_zero M⟩
/-- The component `svPartSZero M` has matrix weight `0`. -/
theorem matrixWeight_svPartSZero (M : Matrix (Fin n) (Fin n) K) :
    matrixWeight (svPartSZero M) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [matrixWeight_def]
  · exact (hasConstantSumWith_svPartSZero_zero M).matrixWeight_eq hn
/-- Right annihilation `M_0 1_n = 0` of the all-ones vector by `M_0`. -/
theorem svPartSZero_mulVec_onesVec (M : Matrix (Fin n) (Fin n) K) :
    svPartSZero M *ᵥ onesVec n K = 0 := by
  simpa using (hasConstantSumWith_svPartSZero_zero M).mulVec_onesVec
/-- Right annihilation `M_0^T 1_n = 0` of the all-ones vector by `M_0^T`. -/
theorem svPartSZero_transpose_mulVec_onesVec (M : Matrix (Fin n) (Fin n) K) :
    (svPartSZero M)ᵀ *ᵥ onesVec n K = 0 := by
  simpa using (hasConstantSumWith_svPartSZero_zero M).transpose_mulVec_onesVec
/-- Right annihilation `M_0 E_n = 0` of the all-ones matrix by `M_0`. -/
theorem svPartSZero_mul_onesMatrix (M : Matrix (Fin n) (Fin n) K) :
    svPartSZero M * onesMatrix n K = 0 := by
  rw [← vecMulVec_onesVec, mul_vecMulVec, svPartSZero_mulVec_onesVec, Matrix.zero_vecMulVec]
/-- Left annihilation `E_n M_0 = 0` of `M_0` by the all-ones matrix. -/
theorem onesMatrix_mul_svPartSZero (M : Matrix (Fin n) (Fin n) K) :
    onesMatrix n K * svPartSZero M = 0 := by
  rw [← vecMulVec_onesVec, vecMulVec_mul, svPartSZero_transpose_mulVec_onesVec,
    Matrix.vecMulVec_zero]

/-- The `S`-component `M_S` has constant row and column sum with weight `wt M`. -/
theorem hasConstantSumWith_svPartS (M : Matrix (Fin n) (Fin n) K) :
    HasConstantSumWith (svPartS M) (matrixWeight M) := by
  rw [svPartS_eq_svPartSZero_add]
  simpa using (hasConstantSumWith_svPartSZero_zero M).add
    ((hasConstantSumWith_onesMatrix n K).smul (matrixWeight M))
/-- The `S`-component `svPartS M` belongs to `S_n`. -/
theorem svPartS_mem_typeSSubspace (M : Matrix (Fin n) (Fin n) K) :
    svPartS M ∈ typeSSubspace K n := ⟨matrixWeight M, hasConstantSumWith_svPartS M⟩
/-- The `S`-component `svPartS M` has the same matrix weight as `M`. -/
theorem matrixWeight_svPartS (M : Matrix (Fin n) (Fin n) K) :
    matrixWeight (svPartS M) = matrixWeight M := by
  rw [svPartS_def, matrixWeight_sub, matrixWeight_svPartV, sub_zero]

/-- Direct sum decomposition `K^{n × n} = S_n ⊕ V_n`. -/
theorem isCompl_typeSSubspace_typeVSubspace :
    IsCompl (typeSSubspace K n) (typeVSubspace K n) := by
  refine IsCompl.of_eq ?_ ?_
  · ext M; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hS, hV⟩ ↦ ?_, fun h ↦ h ▸ ⟨(typeSSubspace K n).zero_mem,
      (typeVSubspace K n).zero_mem⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Matrix.ext fun i ↦ i.elim0
    · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hM0 : HasConstantSumWith M 0 := by
        have h1 := hasConstantSumWith_matrixWeight_of_mem_typeSSubspace hn hS
        rwa [matrixWeight_eq_zero_of_mem_typeVSubspace hV] at h1
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hV
      have ha0 : a = 0 := by
        have h1 := hM0.mulVec_onesVec
        rw [mul_zero, zero_smul, vecMulVec_onesVec_add_mulVec_onesVec hb] at h1
        exact smul_right_injective _ hn0 (h1.trans (smul_zero (n : K)).symm)
      have hb0 : b = 0 := by
        have h2 := hM0.transpose_mulVec_onesVec
        rw [mul_zero, zero_smul, transpose_vecMulVec_onesVec_add,
          vecMulVec_onesVec_add_mulVec_onesVec ha] at h2
        exact smul_right_injective _ hn0 (h2.trans (smul_zero (n : K)).symm)
      simp [ha0, hb0]
  · ext M; simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    exact ⟨svPartS M, svPartS_mem_typeSSubspace M, svPartV M, svPartV_mem_typeVSubspace M,
      by simp [svPartS_def]⟩

/-- Dimension `dim_K S_n = (n - 1)^2 + 1` of the constant-sum space when `0 < n`. -/
theorem finrank_typeSSubspace (hn : 0 < n) :
    Module.finrank K (typeSSubspace K n) = (n - 1) ^ 2 + 1 := by
  have hcompl := Submodule.finrank_add_eq_of_isCompl
    (isCompl_typeSSubspace_typeVSubspace (K := K) (n := n))
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    finrank_typeVSubspace hn] at hcompl
  rcases n with _ | m
  · exact (hn.ne' rfl).elim
  · change Module.finrank K (typeSSubspace K (m + 1)) = m ^ 2 + 1
    have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
    have hsq : (m ^ 2 + 1) + 2 * m = (m + 1) * (m + 1) := by ring
    omega
/-- Expanded dimension formula `dim_K S_n = n^2 + 2 - 2 * n` when `0 < n`. -/
theorem finrank_typeSSubspace_eq (hn : 0 < n) :
    Module.finrank K (typeSSubspace K n) = n ^ 2 + 2 - 2 * n := by
  rw [finrank_typeSSubspace hn]
  rcases n with _ | m
  · exact (hn.ne' rfl).elim
  · change m ^ 2 + 1 = (m + 1) ^ 2 + 2 - 2 * (m + 1)
    have hexp : (m + 1) ^ 2 + 2 = (m ^ 2 + 1) + 2 * (m + 1) := by ring
    omega
/-- Dimension formula `dim_K S_n = n^2 - 2 * n + 2` in natural arithmetic for `n ≥ 2`. -/
theorem finrank_typeSSubspace_of_two_le (hn : 2 ≤ n) :
    Module.finrank K (typeSSubspace K n) = n ^ 2 - 2 * n + 2 := by
  rw [finrank_typeSSubspace (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 + m - 1 = m + 1 := by omega
  have hle : 2 * (2 + m) ≤ (2 + m) ^ 2 := by nlinarith
  have hexp : (m + 1) ^ 2 + 1 + 2 * (2 + m) = (2 + m) ^ 2 + 2 := by ring
  rw [h1]; omega

/-- Uniqueness of the decomposition `M = M_V + M_0 + w E_n` with `M_V ∈ V_n`, `M_0 ∈ S_n`, and
`wt M_0 = 0` when `0 < n`. -/
theorem sv_decomposition_unique (hn : 0 < n) {M MV M0 : Matrix (Fin n) (Fin n) K} {w : K}
    (hMV : MV ∈ typeVSubspace K n) (hM0 : M0 ∈ typeSSubspace K n) (hw0 : matrixWeight M0 = 0)
    (hM : M = MV + M0 + w • onesMatrix n K) :
    MV = svPartV M ∧ M0 = svPartSZero M ∧ w = matrixWeight M := by
  have hw : w = matrixWeight M := by
    have hwt := congrArg matrixWeight hM
    rw [matrixWeight_add, matrixWeight_add, matrixWeight_eq_zero_of_mem_typeVSubspace hMV, hw0,
      matrixWeight_smul, matrixWeight_onesMatrix hn] at hwt; simpa using hwt.symm
  have hS_cand : M0 + w • onesMatrix n K ∈ typeSSubspace K n :=
    (typeSSubspace K n).add_mem hM0
      ((typeSSubspace K n).smul_mem w ⟨1, hasConstantSumWith_onesMatrix n K⟩)
  have hdiff_eq : MV - svPartV M = svPartS M - (M0 + w • onesMatrix n K) := by
    rw [svPartS_def, hM]; abel
  have hbot : MV - svPartV M ∈ typeSSubspace K n ⊓ typeVSubspace K n :=
    ⟨hdiff_eq ▸ (typeSSubspace K n).sub_mem (svPartS_mem_typeSSubspace M) hS_cand,
     (typeVSubspace K n).sub_mem hMV (svPartV_mem_typeVSubspace M)⟩
  rw [isCompl_typeSSubspace_typeVSubspace.inf_eq_bot, Submodule.mem_bot] at hbot
  have hMV_eq : MV = svPartV M := sub_eq_zero.mp hbot
  refine ⟨hMV_eq, ?_, hw⟩; rw [svPartSZero_def, ← hw, ← hMV_eq, hM]; abel

/-- Vector-level uniqueness of `M = a 1_n^T + 1_n b^T + M_0 + w E_n` when `0 < n`. -/
theorem sv_decomposition_vec_unique (hn : 0 < n) {M M0 : Matrix (Fin n) (Fin n) K}
    {a b : Fin n → K} {w : K} (ha : a ∈ onesOrtho K n) (hb : b ∈ onesOrtho K n)
    (hM0 : M0 ∈ typeSSubspace K n) (hw0 : matrixWeight M0 = 0)
    (hM : M = Matrix.vecMulVec a (onesVec n K) + Matrix.vecMulVec (onesVec n K) b +
      M0 + w • onesMatrix n K) :
    a = svRowVec M ∧ b = svColVec M ∧ M0 = svPartSZero M ∧ w = matrixWeight M := by
  obtain ⟨hMV_eq, hM0_eq, hw_eq⟩ := sv_decomposition_unique hn
    (vecMulVec_onesVec_add_mem_typeVSubspace ha hb) hM0 hw0 hM
  rw [svPartV_def] at hMV_eq
  obtain ⟨ha_eq, hb_eq⟩ :=
    (vecMulVec_onesVec_add_eq_iff ha (svRowVec_mem_onesOrtho M) hb (svColVec_mem_onesOrtho M)).mp
      hMV_eq
  exact ⟨ha_eq, hb_eq, hM0_eq, hw_eq⟩

/-- Explicit integer formula for `n^2 * svRowVec M i` when `M` has integer entries. -/
theorem nsq_mul_svRowVec_map_intCast (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    (n : K) ^ 2 * svRowVec (M.map Int.cast) i =
      (((n : ℤ) * ∑ j : Fin n, M i j) - ∑ k : Fin n, ∑ j : Fin n, M k j : ℤ) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  rw [svRowVec_apply, matrixWeight_def]
  simp only [Matrix.map_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  field_simp [hn0]

/-- Explicit integer formula for `n^2 * svColVec M j` when `M` has integer entries. -/
theorem nsq_mul_svColVec_map_intCast (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    (n : K) ^ 2 * svColVec (M.map Int.cast) j =
      (((n : ℤ) * ∑ i : Fin n, M i j) - ∑ k : Fin n, ∑ l : Fin n, M k l : ℤ) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j.isLt).ne'
  rw [svColVec_apply, matrixWeight_def]
  simp only [Matrix.map_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  field_simp [hn0]

/-- If `M` is an `n × n` integer matrix, then `n^2 a` and `n^2 b` have integer entries. -/
theorem exists_int_smul_svRowVec_and_svColVec (M : Matrix (Fin n) (Fin n) ℤ) :
    (∀ i : Fin n, ∃ z : ℤ, (n : K) ^ 2 * svRowVec (M.map Int.cast) i = z) ∧
      (∀ j : Fin n, ∃ z : ℤ, (n : K) ^ 2 * svColVec (M.map Int.cast) j = z) :=
  ⟨fun i ↦ ⟨_, nsq_mul_svRowVec_map_intCast M i⟩, fun j ↦ ⟨_, nsq_mul_svColVec_map_intCast M j⟩⟩
end SVComponentsFieldCharZero

/-- Real specialization of the direct sum decomposition `ℝ^{n × n} = S_n ⊕ V_n`. -/
theorem isCompl_typeSSubspace_typeVSubspace_real {n : ℕ} :
    IsCompl (typeSSubspace ℝ n) (typeVSubspace ℝ n) := isCompl_typeSSubspace_typeVSubspace

/-! ### `ZMod 2` superalgebra grading and Frobenius inner product -/

private theorem zmod_two_cases : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide

/-- The `ZMod 2`-graded superalgebra family `0 ↦ S_n`, `1 ↦ V_n` on `Matrix (Fin n) (Fin n) R`. -/
def svGrading (R : Type*) (n : ℕ) [CommRing R] : ZMod 2 → Submodule R (Matrix (Fin n) (Fin n) R) :=
  fun p ↦ if p = 0 then typeSSubspace R n else typeVSubspace R n
theorem svGrading_def (R : Type*) (n : ℕ) [CommRing R] (p : ZMod 2) :
    svGrading R n p = if p = 0 then typeSSubspace R n else typeVSubspace R n := by rfl
@[simp, grind =] theorem svGrading_zero (R : Type*) (n : ℕ) [CommRing R] :
    svGrading R n 0 = typeSSubspace R n := by rfl
@[simp, grind =] theorem svGrading_one (R : Type*) (n : ℕ) [CommRing R] :
    svGrading R n 1 = typeVSubspace R n := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [svGrading_def, ite_eq_right h10]

section SVGradingSection
variable (K : Type*) (n : ℕ) [Field K] [CharZero K]

/-- Multiplicative `ZMod 2`-grading on `Matrix (Fin n) (Fin n) K` given by `S_n` and `V_n`. -/
instance instGradedMonoidSVGrading : SetLike.GradedMonoid (svGrading K n) where
  one_mem := by rw [svGrading_zero]; exact (typeSSubalgebra K n).one_mem
  mul_mem i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [zero_add, svGrading_zero]; rw [svGrading_zero] at hx hy
      exact mul_mem_typeSSubspace hx hy
    · rw [zero_add, svGrading_one]; rw [svGrading_zero] at hx; rw [svGrading_one] at hy
      exact mul_mem_typeVSubspace_of_left hx hy
    · rw [add_zero, svGrading_one]; rw [svGrading_one] at hx; rw [svGrading_zero] at hy
      exact mul_mem_typeVSubspace_of_right hx hy
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, svGrading_zero]; rw [svGrading_one] at hx hy
      exact mul_mem_typeSSubspace_of_typeV hx hy

/-- The `S + V` grading `0 ↦ S_n`, `1 ↦ V_n` forms an internal direct sum over `K`. -/
theorem isInternal_svGrading : DirectSum.IsInternal (svGrading K n) := by
  have huniv : (Set.univ : Set (ZMod 2)) = {0, 1} := by ext p; simpa using zmod_two_cases p
  rw [DirectSum.isInternal_submodule_iff_isCompl (svGrading K n)
    (i := (0 : ZMod 2)) (j := (1 : ZMod 2)) (by decide) huniv, svGrading_zero, svGrading_one]
  exact isCompl_typeSSubspace_typeVSubspace

/-- Internally `ZMod 2`-graded `K`-superalgebra structure `Matrix (Fin n) (Fin n) K = S_n ⊕ V_n`. -/
noncomputable instance instGradedAlgebraSVGrading : GradedAlgebra (svGrading K n) :=
  (isInternal_svGrading K n).gradedAlgebra
end SVGradingSection

/-- The Frobenius inner product `⟨A, B⟩ = tr (A^T B)` of `n × n` matrices. -/
def frobeniusInner {R : Type*} {n : ℕ} [Semiring R] (A B : Matrix (Fin n) (Fin n) R) : R :=
  (Aᵀ * B).trace
theorem frobeniusInner_def {R : Type*} {n : ℕ} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) : frobeniusInner A B = (Aᵀ * B).trace := by rfl
/-- Entrywise formula `⟨A, B⟩ = ∑_{i, j} A_{i, j} * B_{i, j}` for the Frobenius inner product. -/
theorem frobeniusInner_apply {R : Type*} {n : ℕ} [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    frobeniusInner A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm
/-- Symmetry `⟨A, B⟩ = ⟨B, A⟩` of the Frobenius inner product over a commutative semiring. -/
theorem frobeniusInner_comm {R : Type*} {n : ℕ} [CommSemiring R] (A B : Matrix (Fin n) (Fin n) R) :
    frobeniusInner A B = frobeniusInner B A := by simp [frobeniusInner_apply, mul_comm]

/-- Orthogonality of `S_n` and `V_n` with respect to the Frobenius inner product. -/
theorem frobeniusInner_eq_zero_of_typeS_of_typeV {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {S V : Matrix (Fin n) (Fin n) K}
    (hS : S ∈ typeSSubspace K n) (hV : V ∈ typeVSubspace K n) : frobeniusInner S V = 0 := by
  obtain ⟨w, hw⟩ := hS; obtain ⟨a, ha, b, hb, rfl⟩ := mem_typeVSubspace_iff_exists_vecMulVec.mp hV
  have htr : ∀ u v : Fin n → K, (Matrix.vecMulVec u v).trace = u ⬝ᵥ v := fun u v ↦ by
    simp [Matrix.trace, dotProduct, Matrix.vecMulVec_apply]
  rw [frobeniusInner_def, mul_add, Matrix.trace_add, mul_vecMulVec, mul_vecMulVec, htr, htr,
    dotProduct_comm _ (onesVec n K), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, hw.mulVec_onesVec, hw.transpose_mulVec_onesVec, smul_dotProduct,
    smul_dotProduct, onesVec_dotProduct, onesVec_dotProduct,
    mem_onesOrtho_iff_sum_eq_zero.mp ha, mem_onesOrtho_iff_sum_eq_zero.mp hb, smul_zero, add_zero]

/-- Symmetric Frobenius orthogonality `⟨V, S⟩ = 0` for `V ∈ V_n` and `S ∈ S_n`. -/
theorem frobeniusInner_eq_zero_of_typeV_of_typeS {K : Type*} {n : ℕ} [Field K] [CharZero K]
    {V S : Matrix (Fin n) (Fin n) K}
    (hV : V ∈ typeVSubspace K n) (hS : S ∈ typeSSubspace K n) : frobeniusInner V S = 0 := by
  rw [frobeniusInner_comm]; exact frobeniusInner_eq_zero_of_typeS_of_typeV hS hV

/-! ### The Wilson matrix, integer factor `Z`, quadratic form, and Section 2 example -/

/-- The classical `4 × 4` Wilson matrix `W`. -/
def wilsonMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![5, 7, 6, 5], ![7, 10, 8, 7], ![6, 8, 10, 9], ![5, 7, 9, 10]]
theorem wilsonMatrix_def :
    wilsonMatrix = Matrix.of ![![5, 7, 6, 5], ![7, 10, 8, 7], ![6, 8, 10, 9], ![5, 7, 9, 10]] := by
  rfl

/-- Higham's nonnegative unimodular integer factor `Z` satisfying `Z^T Z = W`. -/
def wilsonFactorZ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![2, 3, 2, 2], ![1, 1, 2, 1], ![0, 0, 1, 2], ![0, 0, 1, 1]]
theorem wilsonFactorZ_def :
    wilsonFactorZ = Matrix.of ![![2, 3, 2, 2], ![1, 1, 2, 1], ![0, 0, 1, 2], ![0, 0, 1, 1]] := by
  rfl

/-- Symmetry of the `4 × 4` Wilson matrix `W`. -/
theorem wilsonMatrix_isSymm : wilsonMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Integer Cholesky-type factorization `Z^T Z = W` of the Wilson matrix. -/
theorem wilsonFactorZ_transpose_mul_self : wilsonFactorZᵀ * wilsonFactorZ = wilsonMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Determinant `det Z = 1` of the integer Wilson factor `Z`. -/
theorem det_wilsonFactorZ : wilsonFactorZ.det = 1 := by decide
/-- Determinant `det W = 1` of the Wilson matrix `W`. -/
theorem det_wilsonMatrix : wilsonMatrix.det = 1 := by
  rw [← wilsonFactorZ_transpose_mul_self, Matrix.det_mul, Matrix.det_transpose, det_wilsonFactorZ,
    one_mul]
/-- Unimodularity of `Z` in `Matrix (Fin 4) (Fin 4) ℤ`. -/
theorem isUnit_wilsonFactorZ : IsUnit wilsonFactorZ := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wilsonFactorZ]; exact isUnit_one
/-- Unimodularity of `W` in `Matrix (Fin 4) (Fin 4) ℤ`. -/
theorem isUnit_wilsonMatrix : IsUnit wilsonMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wilsonMatrix]; exact isUnit_one

/-- Sum-of-four-squares representation of the quadratic form `q(x) = x^T W x` over `ℤ`. -/
theorem dotProduct_wilsonMatrix_mulVec (x : Fin 4 → ℤ) :
    x ⬝ᵥ (wilsonMatrix *ᵥ x) =
      (x 2 + x 3) ^ 2 + (x 2 + 2 * x 3) ^ 2 + (x 0 + x 1 + 2 * x 2 + x 3) ^ 2 +
        (2 * x 0 + 3 * x 1 + 2 * x 2 + 2 * x 3) ^ 2 := by
  rw [← wilsonFactorZ_transpose_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec, wilsonFactorZ_def,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Sum-of-four-squares representation of the quadratic form `x^T W x` over `ℝ`. -/
theorem dotProduct_wilsonMatrix_real_mulVec (x : Fin 4 → ℝ) :
    x ⬝ᵥ ((wilsonMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x) =
      (x 2 + x 3) ^ 2 + (x 2 + 2 * x 3) ^ 2 + (x 0 + x 1 + 2 * x 2 + x 3) ^ 2 +
        (2 * x 0 + 3 * x 1 + 2 * x 2 + 2 * x 3) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec, wilsonMatrix_def,
    Matrix.map_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_ofNat]
  ring

/-- Positive definiteness of the real Wilson matrix `W`. -/
theorem posDef_wilsonMatrix : (wilsonMatrix.map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [wilsonMatrix_def]
  · change 0 < x ⬝ᵥ ((wilsonMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x)
    rw [dotProduct_wilsonMatrix_real_mulVec]
    by_contra hle; push Not at hle
    have s1 := sq_nonneg (x 2 + x 3); have s2 := sq_nonneg (x 2 + 2 * x 3)
    have s3 := sq_nonneg (x 0 + x 1 + 2 * x 2 + x 3)
    have s4 := sq_nonneg (2 * x 0 + 3 * x 1 + 2 * x 2 + 2 * x 3)
    have h1 : x 2 + x 3 = 0 := by nlinarith
    have h2 : x 2 + 2 * x 3 = 0 := by nlinarith
    have h3 : x 0 + x 1 + 2 * x 2 + x 3 = 0 := by nlinarith
    have h4 : 2 * x 0 + 3 * x 1 + 2 * x 2 + 2 * x 3 = 0 := by nlinarith
    exact hx (funext fun i ↦ by fin_cases i <;> dsimp <;> linarith)

/-- Universality of the Wilson quadratic form: every nonnegative integer is represented by
`x^T W x` for some `x ∈ ℤ^4`. -/
theorem exists_int_vec_wilsonMatrix_quadratic_eq (m : ℕ) :
    ∃ x : Fin 4 → ℤ, x ⬝ᵥ (wilsonMatrix *ᵥ x) = (m : ℤ) := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares m
  obtain ⟨u, hu⟩ := isUnit_wilsonFactorZ
  let y : Fin 4 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]
  refine ⟨(↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ y, ?_⟩
  have hZy : wilsonFactorZ *ᵥ ((↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
  rw [← wilsonFactorZ_transpose_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hZy]
  simp [y, dotProduct, Fin.sum_univ_four, sq]

/-- Matrix weight `wt W = 119 / 16` of the real Wilson matrix. -/
theorem matrixWeight_wilsonMatrix_real :
    matrixWeight (wilsonMatrix.map (Int.cast : ℤ → ℝ)) = 119 / 16 := by
  norm_num [matrixWeight_def, wilsonMatrix_def, Fin.sum_univ_four]
/-- Matrix weight `wt W = 119 / 16` of the rational Wilson matrix. -/
theorem matrixWeight_wilsonMatrix_rat :
    matrixWeight (wilsonMatrix.map (Int.cast : ℤ → ℚ)) = 119 / 16 := by
  norm_num [matrixWeight_def, wilsonMatrix_def, Fin.sum_univ_four]
/-- Matrix weight `wt Z = 19 / 16` of the real Wilson factor `Z`. -/
theorem matrixWeight_wilsonFactorZ_real :
    matrixWeight (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) = 19 / 16 := by
  norm_num [matrixWeight_def, wilsonFactorZ_def, Fin.sum_univ_four]
/-- Matrix weight `wt Z = 19 / 16` of the rational Wilson factor `Z`. -/
theorem matrixWeight_wilsonFactorZ_rat :
    matrixWeight (wilsonFactorZ.map (Int.cast : ℤ → ℚ)) = 19 / 16 := by
  norm_num [matrixWeight_def, wilsonFactorZ_def, Fin.sum_univ_four]

/-- Scaled row-deviation vector `16 a_W = ![-27, 9, 13, 5]` of the Wilson matrix. -/
theorem sixteen_smul_svRowVec_wilsonMatrix :
    (16 : ℝ) • svRowVec (wilsonMatrix.map (Int.cast : ℤ → ℝ)) = ![-27, 9, 13, 5] := by
  ext i; simp only [Pi.smul_apply, svRowVec_apply, matrixWeight_wilsonMatrix_real]
  fin_cases i <;> norm_num [wilsonMatrix_def, Fin.sum_univ_four]
/-- Scaled column-deviation vector `16 b_W = ![-27, 9, 13, 5]` of the Wilson matrix. -/
theorem sixteen_smul_svColVec_wilsonMatrix :
    (16 : ℝ) • svColVec (wilsonMatrix.map (Int.cast : ℤ → ℝ)) = ![-27, 9, 13, 5] := by
  ext j; simp only [Pi.smul_apply, svColVec_apply, matrixWeight_wilsonMatrix_real]
  fin_cases j <;> norm_num [wilsonMatrix_def, Fin.sum_univ_four]
/-- Scaled weight-zero `S_4`-component `16 W_0` of the Wilson matrix. -/
theorem sixteen_smul_svPartSZero_wilsonMatrix :
    (16 : ℝ) • svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ)) =
      Matrix.of ![![15, 11, -9, -17], ![11, 23, -13, -21],
        ![-9, -13, 15, 7], ![-17, -21, 7, 31]] := by
  ext i j
  simp only [Matrix.smul_apply, svPartSZero_apply, svPartV_apply, svRowVec_apply, svColVec_apply,
    matrixWeight_wilsonMatrix_real]
  fin_cases i <;> fin_cases j <;> norm_num [wilsonMatrix_def, Fin.sum_univ_four]

/-- Explicit `S + V` decomposition of `16 W` for the Wilson matrix `W`. -/
theorem wilsonMatrix_sa2_eq :
    (16 : ℝ) • (wilsonMatrix.map (Int.cast : ℤ → ℝ)) =
      Matrix.vecMulVec (onesVec 4 ℝ) ![-27, 9, 13, 5] +
        Matrix.vecMulVec ![-27, 9, 13, 5] (onesVec 4 ℝ) +
        Matrix.of ![![15, 11, -9, -17], ![11, 23, -13, -21],
          ![-9, -13, 15, 7], ![-17, -21, 7, 31]] +
        (119 : ℝ) • onesMatrix 4 ℝ := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [wilsonMatrix_def]

/-- Scaled row-deviation vector `16 a_Z = ![17, 1, -7, -11]` of the Wilson factor `Z`. -/
theorem sixteen_smul_svRowVec_wilsonFactorZ :
    (16 : ℝ) • svRowVec (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) = ![17, 1, -7, -11] := by
  ext i; simp only [Pi.smul_apply, svRowVec_apply, matrixWeight_wilsonFactorZ_real]
  fin_cases i <;> norm_num [wilsonFactorZ_def, Fin.sum_univ_four]
/-- Scaled column-deviation vector `16 b_Z = ![-7, -3, 5, 5]` of the Wilson factor `Z`. -/
theorem sixteen_smul_svColVec_wilsonFactorZ :
    (16 : ℝ) • svColVec (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) = ![-7, -3, 5, 5] := by
  ext j; simp only [Pi.smul_apply, svColVec_apply, matrixWeight_wilsonFactorZ_real]
  fin_cases j <;> norm_num [wilsonFactorZ_def, Fin.sum_univ_four]
/-- Scaled weight-zero `S_4`-component `16 Z_0` of the Wilson factor `Z`. -/
theorem sixteen_smul_svPartSZero_wilsonFactorZ :
    (16 : ℝ) • svPartSZero (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) =
      Matrix.of ![![3, 15, -9, -9], ![3, -1, 7, -9],
        ![-5, -9, -1, 15], ![-1, -5, 3, 3]] := by
  ext i j
  simp only [Matrix.smul_apply, svPartSZero_apply, svPartV_apply, svRowVec_apply, svColVec_apply,
    matrixWeight_wilsonFactorZ_real]
  fin_cases i <;> fin_cases j <;> norm_num [wilsonFactorZ_def, Fin.sum_univ_four]

/-- Repaired explicit `S + V` decomposition of `16 Z` for the integer Wilson factor `Z`, using
`a_Z 1_4^T + 1_4 b_Z^T` with `16 a_Z = ![17, 1, -7, -11]` and `16 b_Z = ![-7, -3, 5, 5]`. -/
theorem wilsonFactorZ_sa3_eq :
    (16 : ℝ) • (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) =
      Matrix.vecMulVec ![17, 1, -7, -11] (onesVec 4 ℝ) +
        Matrix.vecMulVec (onesVec 4 ℝ) ![-7, -3, 5, 5] +
        Matrix.of ![![3, 15, -9, -9], ![3, -1, 7, -9],
          ![-5, -9, -1, 15], ![-1, -5, 3, 3]] +
        (19 : ℝ) • onesMatrix 4 ℝ := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [wilsonFactorZ_def]

/-- Counterexample witness confirming that transposing the first two rank-one terms as printed in
`1_4 (17, 1, -7, -11)^T + (-7, -3, 5, 5) 1_4^T` does not equal `16 Z` (differing at `(0, 1)`, where
`28 ≠ 48`). -/
theorem wilsonFactorZ_sa3_transposed_ne :
    Matrix.vecMulVec (onesVec 4 ℝ) ![17, 1, -7, -11] +
        Matrix.vecMulVec ![-7, -3, 5, 5] (onesVec 4 ℝ) +
        Matrix.of ![![3, 15, -9, -9], ![3, -1, 7, -9],
          ![-5, -9, -1, 15], ![-1, -5, 3, 3]] +
        (19 : ℝ) • onesMatrix 4 ℝ ≠
      (16 : ℝ) • (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply] at h01
  norm_num [wilsonFactorZ_def] at h01

end Papers.arxiv_2103_04149
