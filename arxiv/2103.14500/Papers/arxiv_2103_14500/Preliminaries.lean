module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Vectorization, Kronecker Block Extraction, and Hadamard Summation Identities

This module formalizes the preliminary vectorization, Kronecker, Hadamard, trace inner product,
and canonical-shuffle identities of ter Horst and Naudé, *Hill representations for `*`-linear
matrix maps* (`arXiv:2103.14500v1`, Section 2), under standard Lean axioms.

Under Mathlib's column-stacking convention `Matrix.vec : Matrix n q R → (q × n → R)` and Kronecker
product `(A ⊗ₖ B) : Matrix (p × n) (r × q) R` for `A : Matrix p r R` and `B : Matrix n q R`:
* pure vector tensors `z ⊗ x` for `z : q → R` and `x : n → R` are represented by
  `kroneckerVec z x : q × n → R := fun lk ↦ z lk.1 * x lk.2`, so `(vecMulVec x z).vec =
  kroneckerVec z x`;
* a block matrix `S : Matrix (p × n) (r × q) R` has `(i, j)`-block
  `kroneckerBlock S i j : Matrix n q R` given by `(k, l) ↦ S (i, k) (j, l)`;
* the block-compression operators `z ⊗ I_n`, `I_r ⊗ x`, and `1_m ⊗ I_r` are represented by
  `vecKroneckerId`, `idKroneckerVec`, and `oneVecKroneckerId`.

## Main declarations

* `Papers.arxiv_2103_14500.kroneckerVec`: pure tensor vector `z ⊗ x` aligned with `Matrix.vec`,
  with bilinearity, `star`, rank-one outer-product, standard-basis, and canonical-shuffle APIs.
* `Papers.arxiv_2103_14500.kroneckerBlock`: extraction of the `(i, j)`-block `S_{ij}` of a
  Kronecker-indexed block matrix `S : Matrix (p × n) (r × q) R`, with algebraic and Kronecker-sum
  decomposition lemmas.
* `Papers.arxiv_2103_14500.vecKroneckerId`, `Papers.arxiv_2103_14500.idKroneckerVec`,
  `Papers.arxiv_2103_14500.oneVecKroneckerId`: operator matrices `z ⊗ I_n`, `I_r ⊗ x`, and
  `1_m ⊗ I_r`, bridged to Kronecker products with `Matrix.replicateCol Unit` and applied to
  inverse vectorization and Hadamard block-summation identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 2
(`\label{S:Pre}`):
* `\label{vecinv}`: `sum_vecKroneckerId_single_mulVec`,
  `transpose_vecKroneckerId_single_mulVec`, `vecLinearEquiv_symm_eq_sum_vecMulVec`,
  `not_injective_sum_transpose_vecKroneckerId_single_mulVec`.
* `\label{traceinner}`: `trace_mul_conjTranspose_eq_vec_dotProduct_star`.
* `\label{VectForm1}`: `kroneckerVec_dotProduct_vec`.
* `\label{UnitVectId1}`: `vec_vecMulVec`, `kroneckerVec_single_single`,
  `kroneckerVec_single_one_single_one`, `vec_single_eq_kroneckerVec`.
* `\label{HadTens}`: `kronecker_hadamard_kronecker`.
* `\label{TraceInn}`: `trace_mul_conjTranspose_eq_one_vecMul_hadamard`,
  `trace_mul_conjTranspose_eq_star_one_vecMul_hadamard`.
* `\label{SumCirc}`: `vecKroneckerId`, `idKroneckerVec`, `oneVecKroneckerId`,
  `vecKroneckerId_eq_kronecker_submatrix`, `idKroneckerVec_eq_kronecker_submatrix`,
  `oneVecKroneckerId_eq_kronecker_submatrix`,
  `transpose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId`,
  `conjTranspose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId`,
  `transpose_oneVecKroneckerId_mul_hadamard_right_mul_oneVecKroneckerId`,
  `sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard`,
  `sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard`,
  `sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard_sq`,
  `sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard_sq`.
* Canonical shuffle `\fC_n` (lines 459–463): `kroneckerComm_mulVec_kroneckerVec`,
  `isHermitian_kroneckerComm`, `kroneckerComm_mul_conjTranspose_self`,
  `conjTranspose_kroneckerComm_mul_self`.

## Formalization Notes

* **Typographical omission in `\label{vecinv}` (`main.tex` line
  411).** Equation `(2.1)` writes `\mathrm{vec}_{n \times m}^{-1}(x) = \sum_{j=1}^m (e_j^{(m)T}
  \otimes I_n) x` for `x ∈ 𝔽^{nm}`. Because `(e_j^{(m)T} \otimes I_n) x ∈ 𝔽^n` extracts the `j`-th
  column of `\mathrm{vec}_{n \times m}^{-1}(x)` (`transpose_vecKroneckerId_single_mulVec`), summing
  without the right row-unit factor `e_j^{(m)T}` produces the column sum in `𝔽^n` rather than an
  `n × m` matrix and is non-injective already for `n = 1, m = 2`
  (`not_injective_sum_transpose_vecKroneckerId_single_mulVec`). Restoring the right outer-product
  factor `e_j^{(m)T}` yields the exact inverse formula `vecLinearEquiv_symm_eq_sum_vecMulVec`.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. Pure tensor vectors, vectorization identities, and the canonical shuffle -/

/-- Pure tensor product `z ⊗ x` of coordinate vectors `z : q → R` and `x : n → R`, indexed by
`q × n` via `lk ↦ z lk.1 * x lk.2` to align with column-stacking vectorization `Matrix.vec`. -/
def kroneckerVec {q n R : Type*} [Mul R] (z : q → R) (x : n → R) : q × n → R :=
  fun lk ↦ z lk.1 * x lk.2

section KroneckerVecBasic

/-- Definitional expansion of `kroneckerVec`. -/
theorem kroneckerVec_def {q n R : Type*} [Mul R] (z : q → R) (x : n → R) :
    kroneckerVec z x = fun lk ↦ z lk.1 * x lk.2 := by rfl

@[simp, grind =] theorem kroneckerVec_apply {q n R : Type*} [Mul R]
    (z : q → R) (x : n → R) (lk : q × n) : kroneckerVec z x lk = z lk.1 * x lk.2 := by rfl

@[simp, grind =] theorem zero_kroneckerVec {q n R : Type*} [MulZeroClass R] (x : n → R) :
    kroneckerVec (0 : q → R) x = 0 := by ext lk; exact zero_mul (x lk.2)

@[simp, grind =] theorem kroneckerVec_zero {q n R : Type*} [MulZeroClass R] (z : q → R) :
    kroneckerVec z (0 : n → R) = 0 := by ext lk; exact mul_zero (z lk.1)

/-- Left distributivity of `kroneckerVec` over vector addition. -/
theorem add_kroneckerVec {q n R : Type*} [Distrib R] (z₁ z₂ : q → R) (x : n → R) :
    kroneckerVec (z₁ + z₂) x = kroneckerVec z₁ x + kroneckerVec z₂ x := by
  ext lk; exact add_mul (z₁ lk.1) (z₂ lk.1) (x lk.2)

/-- Right distributivity of `kroneckerVec` over vector addition. -/
theorem kroneckerVec_add {q n R : Type*} [Distrib R] (z : q → R) (x₁ x₂ : n → R) :
    kroneckerVec z (x₁ + x₂) = kroneckerVec z x₁ + kroneckerVec z x₂ := by
  ext lk; exact mul_add (z lk.1) (x₁ lk.2) (x₂ lk.2)

@[simp, grind =] theorem smul_kroneckerVec {S q n R : Type*} [Mul R] [SMul S R]
    [IsScalarTower S R R] (c : S) (z : q → R) (x : n → R) :
    kroneckerVec (c • z) x = c • kroneckerVec z x := by
  ext lk; exact smul_mul_assoc c (z lk.1) (x lk.2)

@[simp, grind =] theorem kroneckerVec_smul {S q n R : Type*} [Mul R] [SMul S R]
    [SMulCommClass S R R] (c : S) (z : q → R) (x : n → R) :
    kroneckerVec z (c • x) = c • kroneckerVec z x := by
  ext lk; exact mul_smul_comm c (z lk.1) (x lk.2)

@[simp, grind =] theorem star_kroneckerVec {q n R : Type*} [CommMagma R] [StarMul R]
    (z : q → R) (x : n → R) : star (kroneckerVec z x) = kroneckerVec (star z) (star x) := by
  ext lk; simp [star_mul, mul_comm]

/-- Column-stacking vectorization of the rank-one outer product `vecMulVec x z` over a commutative
magma equals `kroneckerVec z x`. -/
@[scoped simp, scoped grind =]
theorem vec_vecMulVec {q n R : Type*} [CommMagma R] (x : n → R) (z : q → R) :
    (vecMulVec x z).vec = kroneckerVec z x := by ext ⟨k, l⟩; exact mul_comm (x l) (z k)

/-- Pure tensor product of single-entry coordinate vectors `Pi.single k a` and `Pi.single l b`. -/
theorem kroneckerVec_single_single {q n R : Type*} [MulZeroClass R]
    [DecidableEq q] [DecidableEq n] (k : q) (l : n) (a b : R) :
    kroneckerVec (Pi.single k a) (Pi.single l b) = Pi.single (k, l) (a * b) := by
  ext ⟨k', l'⟩
  obtain rfl | hk := eq_or_ne k' k
  · obtain rfl | hl := eq_or_ne l' l <;> simp [*]
  · simp [hk]

/-- Pure tensor product of standard basis vectors `Pi.single k 1` and `Pi.single l 1` equals
`Pi.single (k, l) 1`. -/
@[simp, grind =]
theorem kroneckerVec_single_one_single_one {q n R : Type*} [MulZeroOneClass R]
    [DecidableEq q] [DecidableEq n] (k : q) (l : n) :
    kroneckerVec (Pi.single k (1 : R)) (Pi.single l (1 : R)) = Pi.single (k, l) 1 := by
  rw [kroneckerVec_single_single, mul_one]

/-- Vectorizing the matrix unit `Matrix.single l k 1` yields the pure tensor of standard basis
vectors `kroneckerVec (Pi.single k 1) (Pi.single l 1)`. -/
theorem vec_single_eq_kroneckerVec {n q R : Type*} [MulZeroOneClass R]
    [DecidableEq n] [DecidableEq q] (l : n) (k : q) :
    (Matrix.single l k (1 : R)).vec = kroneckerVec (Pi.single k 1) (Pi.single l 1) := by
  rw [vec_single, kroneckerVec_single_one_single_one]

end KroneckerVecBasic

section KroneckerVecLinear
variable {R p r n q : Type*} [CommSemiring R]

/-- Action of a Kronecker product `A ⊗ₖ B` on a pure tensor vector `kroneckerVec z x`. -/
@[simp, grind =]
theorem kronecker_mulVec_kroneckerVec [Fintype r] [Fintype q]
    (A : Matrix p r R) (B : Matrix n q R) (z : r → R) (x : q → R) :
    (A ⊗ₖ B) *ᵥ kroneckerVec z x = kroneckerVec (A *ᵥ z) (B *ᵥ x) := by
  rw [kroneckerVec_def, kronecker_mulVec_mul, ← kroneckerVec_def]

/-- Dot product of `kroneckerVec z x` with the vectorization `W.vec` equals the bilinear form
`x ⬝ᵥ (W *ᵥ z)`. -/
theorem kroneckerVec_dotProduct_vec [Fintype n] [Fintype q]
    (W : Matrix n q R) (z : q → R) (x : n → R) :
    kroneckerVec z x ⬝ᵥ W.vec = x ⬝ᵥ (W *ᵥ z) := by
  simp only [dotProduct, mulVec, kroneckerVec_apply, vec, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Kronecker commutation matrix `kroneckerComm R m n` swaps the factors of a pure tensor
vector `kroneckerVec z x`. -/
@[simp, grind =]
theorem kroneckerComm_mulVec_kroneckerVec {m : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (z : n → R) (x : m → R) :
    kroneckerComm R m n *ᵥ kroneckerVec z x = kroneckerVec x z := by
  rw [mulVec_kroneckerComm]
  ext ⟨i, j⟩
  exact mul_comm (z j) (x i)

end KroneckerVecLinear

section KroneckerCommUnitary
variable {R m n : Type*} [Semiring R] [StarRing R] [DecidableEq m] [DecidableEq n]

/-- The square canonical shuffle matrix `kroneckerComm R n n` is Hermitian. -/
theorem isHermitian_kroneckerComm : (kroneckerComm R n n).IsHermitian :=
  conjTranspose_kroneckerComm

/-- `kroneckerComm R m n` is co-isometric: `kroneckerComm R m n * (kroneckerComm R m n)ᴴ = 1`. -/
theorem kroneckerComm_mul_conjTranspose_self [Fintype m] [Fintype n] :
    kroneckerComm R m n * (kroneckerComm R m n)ᴴ = 1 := by
  rw [conjTranspose_kroneckerComm, kroneckerComm_mul_self_swap]

/-- `kroneckerComm R m n` is isometric: `(kroneckerComm R m n)ᴴ * kroneckerComm R m n = 1`. -/
theorem conjTranspose_kroneckerComm_mul_self [Fintype m] [Fintype n] :
    (kroneckerComm R m n)ᴴ * kroneckerComm R m n = 1 := by
  rw [conjTranspose_kroneckerComm, kroneckerComm_mul_self_swap]

end KroneckerCommUnitary

/-! ### 2. Block extraction `kroneckerBlock` -/

/-- The `(i, j)`-block `S_{ij} : Matrix n q R` of a Kronecker-indexed block matrix
`S : Matrix (p × n) (r × q) R`, defined entrywise by `(k, l) ↦ S (i, k) (j, l)`. -/
def kroneckerBlock {p n r q R : Type*} (S : Matrix (p × n) (r × q) R) (i : p) (j : r) :
    Matrix n q R :=
  Matrix.of fun k l ↦ S (i, k) (j, l)

section KroneckerBlock
variable {p n r q R S₀ : Type*}

/-- Definitional expansion of `kroneckerBlock`. -/
theorem kroneckerBlock_def (S : Matrix (p × n) (r × q) R) (i : p) (j : r) :
    kroneckerBlock S i j = Matrix.of fun k l ↦ S (i, k) (j, l) := by rfl

@[simp, grind =]
theorem kroneckerBlock_apply (S : Matrix (p × n) (r × q) R) (i : p) (j : r) (k : n) (l : q) :
    kroneckerBlock S i j k l = S (i, k) (j, l) := by rfl

/-- Two Kronecker-indexed block matrices are equal when all of their `(i, j)`-blocks coincide. -/
theorem ext_kroneckerBlock {S₁ S₂ : Matrix (p × n) (r × q) R}
    (h : ∀ i j, kroneckerBlock S₁ i j = kroneckerBlock S₂ i j) : S₁ = S₂ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  exact congr_fun₂ (h i j) k l

/-- Blockwise equality characterization for `kroneckerBlock`. -/
theorem kroneckerBlock_inj {S₁ S₂ : Matrix (p × n) (r × q) R} :
    (∀ i j, kroneckerBlock S₁ i j = kroneckerBlock S₂ i j) ↔ S₁ = S₂ :=
  ⟨ext_kroneckerBlock, fun h _ _ ↦ h ▸ rfl⟩

@[simp, grind =] theorem kroneckerBlock_zero [Zero R] (i : p) (j : r) :
    kroneckerBlock (0 : Matrix (p × n) (r × q) R) i j = 0 := by ext k l; rfl

@[simp, grind =] theorem kroneckerBlock_add [Add R] (S₁ S₂ : Matrix (p × n) (r × q) R)
    (i : p) (j : r) :
    kroneckerBlock (S₁ + S₂) i j = kroneckerBlock S₁ i j + kroneckerBlock S₂ i j := by
  ext k l; rfl

@[simp, grind =] theorem kroneckerBlock_sub [Sub R] (S₁ S₂ : Matrix (p × n) (r × q) R)
    (i : p) (j : r) :
    kroneckerBlock (S₁ - S₂) i j = kroneckerBlock S₁ i j - kroneckerBlock S₂ i j := by
  ext k l; rfl

@[simp, grind =] theorem kroneckerBlock_neg [Neg R] (S : Matrix (p × n) (r × q) R) (i : p) (j : r) :
    kroneckerBlock (-S) i j = -kroneckerBlock S i j := by ext k l; rfl

@[simp, grind =] theorem kroneckerBlock_smul [SMul S₀ R] (c : S₀) (S : Matrix (p × n) (r × q) R)
    (i : p) (j : r) : kroneckerBlock (c • S) i j = c • kroneckerBlock S i j := by ext k l; rfl

/-- `kroneckerBlock` commutes with finite sums. -/
theorem kroneckerBlock_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (p × n) (r × q) R) (i : p) (j : r) :
    kroneckerBlock (∑ a ∈ s, f a) i j = ∑ a ∈ s, kroneckerBlock (f a) i j := by
  ext k l; simp [Matrix.sum_apply]

/-- `kroneckerBlock` commutes with entrywise `Matrix.map`. -/
theorem kroneckerBlock_map (S : Matrix (p × n) (r × q) R) (f : R → S₀) (i : p) (j : r) :
    kroneckerBlock (S.map f) i j = (kroneckerBlock S i j).map f := by ext k l; rfl

@[simp, grind =] theorem transpose_kroneckerBlock (S : Matrix (p × n) (r × q) R) (i : p) (j : r) :
    (kroneckerBlock S i j)ᵀ = kroneckerBlock Sᵀ j i := by ext l k; rfl

@[simp, grind =] theorem conjTranspose_kroneckerBlock [Star R] (S : Matrix (p × n) (r × q) R)
    (i : p) (j : r) : (kroneckerBlock S i j)ᴴ = kroneckerBlock Sᴴ j i := by ext l k; rfl

/-- The `(i, j)`-block of `A ⊗ₖ B` is `A i j • B`. -/
@[simp, grind =] theorem kroneckerBlock_kronecker [Mul R] (A : Matrix p r R) (B : Matrix n q R)
    (i : p) (j : r) : kroneckerBlock (A ⊗ₖ B) i j = A i j • B := by ext k l; rfl

/-- Decomposition of a block matrix `S : Matrix (p × n) (r × q) R` as the sum of Kronecker products
`Matrix.single i j 1 ⊗ₖ kroneckerBlock S i j`. -/
theorem sum_single_kronecker_kroneckerBlock [NonAssocSemiring R]
    [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    (S : Matrix (p × n) (r × q) R) :
    (∑ i : p, ∑ j : r, Matrix.single i j (1 : R) ⊗ₖ kroneckerBlock S i j) = S := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sum_apply, single, ite_and]

end KroneckerBlock

/-! ### 3. Trace inner product, Hadamard bilinear identities, and `z ⊗ I_n` / `I_r ⊗ x` blocks -/

section TraceHadamard

/-- Mixed-product identity `(A ⊗ₖ B) ⊙ (C ⊗ₖ D) = (A ⊙ C) ⊗ₖ (B ⊙ D)` between the Kronecker and
Hadamard products over a commutative semigroup. -/
theorem kronecker_hadamard_kronecker {p r n q R : Type*} [CommSemigroup R]
    (A C : Matrix p r R) (B D : Matrix n q R) :
    (A ⊗ₖ B) ⊙ (C ⊗ₖ D) = (A ⊙ C) ⊗ₖ (B ⊙ D) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [hadamard_apply, kronecker_apply]
  exact mul_mul_mul_comm (A i j) (B k l) (C i j) (D k l)

/-- The trace inner product `(A * Bᴴ).trace` equals the Euclidean inner product
`A.vec ⬝ᵥ star B.vec` of column-stacked vectorizations. -/
theorem trace_mul_conjTranspose_eq_vec_dotProduct_star {n m R : Type*}
    [AddCommMonoid R] [Mul R] [Star R] [Fintype n] [Fintype m]
    (A B : Matrix n m R) :
    (A * Bᴴ).trace = A.vec ⬝ᵥ star B.vec := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, dotProduct, vec, Pi.star_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Hadamard-product representation `(A * Bᴴ).trace = 1 ᵥ* (A ⊙ B.map star) ⬝ᵥ 1` of the trace
inner product. -/
theorem trace_mul_conjTranspose_eq_one_vecMul_hadamard {n m R : Type*}
    [Semiring R] [Star R] [Fintype n] [Fintype m]
    (A B : Matrix n m R) :
    (A * Bᴴ).trace = (1 : n → R) ᵥ* (A ⊙ B.map star) ⬝ᵥ (1 : m → R) := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, dotProduct, vecMul,
    hadamard_apply, map_apply, Pi.one_apply, one_mul, mul_one]
  exact Finset.sum_comm

/-- Conjugate-transpose all-ones Hadamard representation
`(A * Bᴴ).trace = star 1 ᵥ* (A ⊙ B.map star) ⬝ᵥ 1` of the trace inner product. -/
theorem trace_mul_conjTranspose_eq_star_one_vecMul_hadamard {n m R : Type*}
    [Semiring R] [StarRing R] [Fintype n] [Fintype m]
    (A B : Matrix n m R) :
    (A * Bᴴ).trace = star (1 : n → R) ᵥ* (A ⊙ B.map star) ⬝ᵥ (1 : m → R) := by
  rw [star_one, trace_mul_conjTranspose_eq_one_vecMul_hadamard]

end TraceHadamard

/-- Operator matrix `z ⊗ I_n` of size `(q × n) × n` associated to a coordinate vector `z : q → R`,
defined entrywise by `lk, k' ↦ if lk.2 = k' then z lk.1 else 0`. -/
def vecKroneckerId {q R : Type*} (n : Type*) [Zero R] [DecidableEq n] (z : q → R) :
    Matrix (q × n) n R :=
  Matrix.of fun lk k' ↦ if lk.2 = k' then z lk.1 else 0

/-- Operator matrix `I_r ⊗ x` of size `(r × p) × r` associated to a coordinate vector `x : p → R`,
defined entrywise by `ji, j' ↦ if ji.1 = j' then x ji.2 else 0`. -/
def idKroneckerVec {p R : Type*} (r : Type*) [Zero R] [DecidableEq r] (x : p → R) :
    Matrix (r × p) r R :=
  Matrix.of fun ji j' ↦ if ji.1 = j' then x ji.2 else 0

/-- All-ones block-summation matrix `1_m ⊗ I_r` of size `(m × r) × r`, equal to
`vecKroneckerId r (1 : m → R)`. -/
def oneVecKroneckerId (R m r : Type*) [Zero R] [One R] [DecidableEq r] : Matrix (m × r) r R :=
  vecKroneckerId r (1 : m → R)

section KroneckerIdBridges

/-- Definitional expansion of `vecKroneckerId`. -/
theorem vecKroneckerId_def {q R : Type*} (n : Type*) [Zero R] [DecidableEq n] (z : q → R) :
    vecKroneckerId n z = Matrix.of fun lk k' ↦ if lk.2 = k' then z lk.1 else 0 := by rfl

@[simp, grind =] theorem vecKroneckerId_apply {q R : Type*} (n : Type*) [Zero R] [DecidableEq n]
    (z : q → R) (lk : q × n) (k' : n) :
    vecKroneckerId n z lk k' = if lk.2 = k' then z lk.1 else 0 := by rfl

/-- Definitional expansion of `idKroneckerVec`. -/
theorem idKroneckerVec_def {p R : Type*} (r : Type*) [Zero R] [DecidableEq r] (x : p → R) :
    idKroneckerVec r x = Matrix.of fun ji j' ↦ if ji.1 = j' then x ji.2 else 0 := by rfl

@[simp, grind =] theorem idKroneckerVec_apply {p R : Type*} (r : Type*) [Zero R] [DecidableEq r]
    (x : p → R) (ji : r × p) (j' : r) :
    idKroneckerVec r x ji j' = if ji.1 = j' then x ji.2 else 0 := by rfl

/-- Definitional expansion of `oneVecKroneckerId`. -/
theorem oneVecKroneckerId_def (R m r : Type*) [Zero R] [One R] [DecidableEq r] :
    oneVecKroneckerId R m r = vecKroneckerId r (1 : m → R) := by rfl

@[simp, grind =] theorem oneVecKroneckerId_apply (R m r : Type*) [Zero R] [One R] [DecidableEq r]
    (lk : m × r) (k' : r) : oneVecKroneckerId R m r lk k' = if lk.2 = k' then 1 else 0 := by rfl

@[simp, grind =] theorem conjTranspose_vecKroneckerId {q n R : Type*} [AddMonoid R]
    [StarAddMonoid R] [DecidableEq n] (z : q → R) :
    (vecKroneckerId n z)ᴴ = (vecKroneckerId n (star z))ᵀ := by ext k' lk; simp [apply_ite star]

@[simp, grind =] theorem conjTranspose_idKroneckerVec {p r R : Type*} [AddMonoid R]
    [StarAddMonoid R] [DecidableEq r] (x : p → R) :
    (idKroneckerVec r x)ᴴ = (idKroneckerVec r (star x))ᵀ := by ext j' ji; simp [apply_ite star]

@[simp, grind =] theorem conjTranspose_oneVecKroneckerId (R m r : Type*) [NonAssocSemiring R]
    [StarRing R] [DecidableEq r] : (oneVecKroneckerId R m r)ᴴ = (oneVecKroneckerId R m r)ᵀ := by
  rw [oneVecKroneckerId_def, conjTranspose_vecKroneckerId, star_one]

/-- Bridge identifying `vecKroneckerId n z` with the Kronecker product `z ⊗ I_n` realized via
`Matrix.replicateCol Unit z ⊗ₖ (1 : Matrix n n R)`. -/
theorem vecKroneckerId_eq_kronecker_submatrix {q n R : Type*} [MulZeroOneClass R] [DecidableEq n]
    (z : q → R) :
    vecKroneckerId n z =
      (Matrix.replicateCol Unit z ⊗ₖ (1 : Matrix n n R)).submatrix id (Equiv.punitProd n).symm := by
  ext ⟨l, k⟩ k'; simp [Matrix.one_apply]

/-- Bridge identifying `idKroneckerVec r x` with the Kronecker product `I_r ⊗ x` realized via
`(1 : Matrix r r R) ⊗ₖ Matrix.replicateCol Unit x`. -/
theorem idKroneckerVec_eq_kronecker_submatrix {p r R : Type*} [MulZeroOneClass R] [DecidableEq r]
    (x : p → R) :
    idKroneckerVec r x =
      ((1 : Matrix r r R) ⊗ₖ Matrix.replicateCol Unit x).submatrix id (Equiv.prodPUnit r).symm := by
  ext ⟨j, i⟩ j'; simp [Matrix.one_apply]

/-- Bridge identifying `oneVecKroneckerId R m r` with `1_m ⊗ I_r` realized via
`Matrix.replicateCol Unit (1 : m → R) ⊗ₖ (1 : Matrix r r R)`. -/
theorem oneVecKroneckerId_eq_kronecker_submatrix (R m r : Type*) [MulZeroOneClass R]
    [DecidableEq r] :
    oneVecKroneckerId R m r =
      (Matrix.replicateCol Unit (1 : m → R) ⊗ₖ (1 : Matrix r r R)).submatrix
        id (Equiv.punitProd r).symm := by
  rw [oneVecKroneckerId_def, vecKroneckerId_eq_kronecker_submatrix]

/-- Multiplying `x : n → R` by `vecKroneckerId n z` produces `kroneckerVec z x`. -/
@[simp, grind =]
theorem vecKroneckerId_mulVec {q n R : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype n] [DecidableEq n] (z : q → R) (x : n → R) :
    vecKroneckerId n z *ᵥ x = kroneckerVec z x := by
  ext ⟨l, k⟩; simp [mulVec, dotProduct]

/-- Multiplying `z : r → R` by `idKroneckerVec r x` over a commutative semiring produces
`kroneckerVec z x`. -/
@[simp, grind =]
theorem idKroneckerVec_mulVec {p r R : Type*} [CommSemiring R]
    [Fintype r] [DecidableEq r] (x : p → R) (z : r → R) :
    idKroneckerVec r x *ᵥ z = kroneckerVec z x := by
  ext ⟨j, i⟩; simp [mulVec, dotProduct, mul_comm]

/-- Column-by-column expansion `T.vec = ∑ j, (e_j ⊗ I_n) (T *ᵥ e_j)` of matrix vectorization. -/
theorem sum_vecKroneckerId_single_mulVec {n m R : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (T : Matrix n m R) :
    (∑ j : m, vecKroneckerId n (Pi.single j (1 : R)) *ᵥ (T *ᵥ Pi.single j 1)) = T.vec := by
  ext ⟨k, i⟩
  simp [Finset.sum_apply, Pi.single_apply]

/-- Acting by `(e_j ⊗ I_n)ᵀ` on `v : m × n → R` extracts the `j`-th column of
`(vecLinearEquiv R n m).symm v`. -/
theorem transpose_vecKroneckerId_single_mulVec {n m R : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (v : m × n → R) (j : m) :
    (vecKroneckerId n (Pi.single j (1 : R)))ᵀ *ᵥ v = fun i ↦ (vecLinearEquiv R n m).symm v i j := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply]

/-- Inverse vectorization formula reconstructing `(vecLinearEquiv R n m).symm v` as the sum of
column outer products `∑ j, ((e_j ⊗ I_n)ᵀ *ᵥ v) e_jᵀ`. -/
theorem vecLinearEquiv_symm_eq_sum_vecMulVec {n m R : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (v : m × n → R) :
    (vecLinearEquiv R n m).symm v =
      ∑ j : m, vecMulVec ((vecKroneckerId n (Pi.single j (1 : R)))ᵀ *ᵥ v) (Pi.single j 1) := by
  ext i k
  simp [Matrix.sum_apply, transpose_vecKroneckerId_single_mulVec, vecMulVec_apply, Pi.single_apply]

/-- Over any nontrivial ring `R` (in particular `ℝ` and `ℂ`), the un-postmultiplied column sum
`v ↦ ∑ j : Fin 2, (vecKroneckerId (Fin 1) (Pi.single j 1))ᵀ *ᵥ v` in the literal display of
`\label{vecinv}` sends a nonzero vector `T.vec` (`T ∈ R^{1 × 2}`) to `0`, and is therefore not
injective. -/
theorem not_injective_sum_transpose_vecKroneckerId_single_mulVec
    (R : Type*) [Ring R] [Nontrivial R] :
    ∃ T : Matrix (Fin 1) (Fin 2) R, T ≠ 0 ∧ T.vec ≠ 0 ∧
      (∑ j : Fin 2, (vecKroneckerId (Fin 1) (Pi.single j (1 : R)))ᵀ *ᵥ T.vec) = 0 ∧
      ¬ Function.Injective
        (fun v : Fin 2 × Fin 1 → R ↦
          ∑ j : Fin 2, (vecKroneckerId (Fin 1) (Pi.single j (1 : R)))ᵀ *ᵥ v) := by
  let T : Matrix (Fin 1) (Fin 2) R := Matrix.single 0 0 1 - Matrix.single 0 1 1
  have hT00 : T 0 0 = 1 := by simp [T]
  have hT : T ≠ 0 := fun h ↦ one_ne_zero (hT00.symm.trans (by simp [h]))
  have hTvec : T.vec ≠ 0 := fun h ↦ hT (by rw [← vecLinearEquiv_symm_vec (R := R) T, h, map_zero])
  have hsum : (∑ j : Fin 2, (vecKroneckerId (Fin 1) (Pi.single j (1 : R)))ᵀ *ᵥ T.vec) = 0 := by
    ext i
    fin_cases i
    simp [transpose_vecKroneckerId_single_mulVec, Fin.sum_univ_two, T]
  refine ⟨T, hT, hTvec, hsum, fun hinj ↦ hTvec (hinj ?_)⟩
  exact hsum.trans (by simp only [mulVec_zero, Finset.sum_const_zero])

end KroneckerIdBridges

section BlockSumAndSumCirc

private lemma transpose_vecKroneckerId_mul_mul_vecKroneckerId_apply
    {R p n r q : Type*} [Semiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (S : Matrix (p × n) (r × q) R) (x : p → R) (z : r → R) (k : n) (l : q) :
    ((vecKroneckerId n x)ᵀ * S * vecKroneckerId q z) k l =
      ∑ i : p, ∑ j : r, x i * S (i, k) (j, l) * z j := by
  simp only [Matrix.mul_apply, transpose_apply, vecKroneckerId_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Compressing `S : Matrix (p × n) (r × q) R` on the left by `(x ⊗ I_n)ᵀ` and on the right by
`z ⊗ I_q` over a commutative semiring forms the linear combination of blocks
`∑ i, ∑ j, (x i * z j) • kroneckerBlock S i j`. -/
theorem transpose_vecKroneckerId_mul_mul_vecKroneckerId
    {R p n r q : Type*} [CommSemiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (S : Matrix (p × n) (r × q) R) (x : p → R) (z : r → R) :
    (vecKroneckerId n x)ᵀ * S * vecKroneckerId q z =
      ∑ i : p, ∑ j : r, (x i * z j) • kroneckerBlock S i j := by
  ext k l
  rw [transpose_vecKroneckerId_mul_mul_vecKroneckerId_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerBlock_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Compressing `S : Matrix (p × n) (r × q) R` by `(1_p ⊗ I_n)ᵀ` and `1_r ⊗ I_q` sums all `(i, j)`
blocks of `S`. -/
theorem transpose_oneVecKroneckerId_mul_mul_oneVecKroneckerId
    {R p n r q : Type*} [Semiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q] (S : Matrix (p × n) (r × q) R) :
    (oneVecKroneckerId R p n)ᵀ * S * oneVecKroneckerId R r q =
      ∑ i : p, ∑ j : r, kroneckerBlock S i j := by
  ext k l
  rw [oneVecKroneckerId_def, oneVecKroneckerId_def,
    transpose_vecKroneckerId_mul_mul_vecKroneckerId_apply]
  simp [Matrix.sum_apply]

/-- Companion Hadamard block-combination formula (transpose form): compressing
`(B ⊗ₖ Matrix.of 1) ⊙ S` between `(1_p ⊗ I_n)ᵀ` and `1_r ⊗ I_q` produces
`∑ i, ∑ j, B i j • kroneckerBlock S i j`. -/
theorem transpose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId
    {R p n r q : Type*} [Semiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (B : Matrix p r R) (S : Matrix (p × n) (r × q) R) :
    (oneVecKroneckerId R p n)ᵀ * ((B ⊗ₖ Matrix.of (1 : n → q → R)) ⊙ S) *
        oneVecKroneckerId R r q =
      ∑ i : p, ∑ j : r, B i j • kroneckerBlock S i j := by
  rw [transpose_oneVecKroneckerId_mul_mul_oneVecKroneckerId]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext k l
  simp [smul_eq_mul]

/-- Companion Hadamard block-combination formula (conjugate-transpose form): compressing
`(B ⊗ₖ Matrix.of 1) ⊙ S` between `(1_p ⊗ I_n)ᴴ` and `1_r ⊗ I_q` produces
`∑ i, ∑ j, B i j • kroneckerBlock S i j`. -/
theorem conjTranspose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId
    {R p n r q : Type*} [Semiring R] [StarRing R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (B : Matrix p r R) (S : Matrix (p × n) (r × q) R) :
    (oneVecKroneckerId R p n)ᴴ * ((B ⊗ₖ Matrix.of (1 : n → q → R)) ⊙ S) *
        oneVecKroneckerId R r q =
      ∑ i : p, ∑ j : r, B i j • kroneckerBlock S i j := by
  rw [conjTranspose_oneVecKroneckerId,
    transpose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId]

/-- Right-Hadamard block-combination formula over a commutative semiring: compressing
`S ⊙ (B ⊗ₖ Matrix.of 1)` between `(1_p ⊗ I_n)ᵀ` and `1_r ⊗ I_q` produces
`∑ i, ∑ j, B i j • kroneckerBlock S i j`. -/
theorem transpose_oneVecKroneckerId_mul_hadamard_right_mul_oneVecKroneckerId
    {R p n r q : Type*} [CommSemiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (S : Matrix (p × n) (r × q) R) (B : Matrix p r R) :
    (oneVecKroneckerId R p n)ᵀ * (S ⊙ (B ⊗ₖ Matrix.of (1 : n → q → R))) *
        oneVecKroneckerId R r q =
      ∑ i : p, ∑ j : r, B i j • kroneckerBlock S i j := by
  rw [hadamard_comm, transpose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId]

/-- Rectangular Hadamard block-sum identity (transpose form): any scalar-weighted sum of matrices
`∑ i, ∑ j, C i j • V i j` factors through `(1_m ⊗ I_r)ᵀ`, `(C ⊗ₖ Matrix.of 1) ⊙ [V i j]`, and
`1_{m'} ⊗ I_{r'}`. -/
theorem sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard
    {R m m' r r' : Type*} [Semiring R] [Fintype m] [Fintype m'] [Fintype r] [Fintype r']
    [DecidableEq r] [DecidableEq r']
    (C : Matrix m m' R) (V : m → m' → Matrix r r' R) :
    (∑ i : m, ∑ j : m', C i j • V i j) =
      (oneVecKroneckerId R m r)ᵀ *
        ((C ⊗ₖ Matrix.of (1 : r → r' → R)) ⊙ Matrix.of fun (i, a) (j, b) ↦ V i j a b) *
        oneVecKroneckerId R m' r' := by
  symm
  refine (transpose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId C _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext a b
  simp

/-- Rectangular Hadamard block-sum identity (conjugate-transpose form): any scalar-weighted sum of
matrices `∑ i, ∑ j, C i j • V i j` factors through `(1_m ⊗ I_r)ᴴ`,
`(C ⊗ₖ Matrix.of 1) ⊙ [V i j]`, and `1_{m'} ⊗ I_{r'}`. -/
theorem sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard
    {R m m' r r' : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype m'] [Fintype r] [Fintype r'] [DecidableEq r] [DecidableEq r']
    (C : Matrix m m' R) (V : m → m' → Matrix r r' R) :
    (∑ i : m, ∑ j : m', C i j • V i j) =
      (oneVecKroneckerId R m r)ᴴ *
        ((C ⊗ₖ Matrix.of (1 : r → r' → R)) ⊙ Matrix.of fun (i, a) (j, b) ↦ V i j a b) *
        oneVecKroneckerId R m' r' := by
  rw [conjTranspose_oneVecKroneckerId, ← sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard]

/-- Square Hadamard block-sum identity (transpose form) for `C : Matrix m m R` and blocks
`V : m → m → Matrix r r R`. -/
theorem sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard_sq
    {R m r : Type*} [Semiring R] [Fintype m] [Fintype r] [DecidableEq r]
    (C : Matrix m m R) (V : m → m → Matrix r r R) :
    (∑ i : m, ∑ j : m, C i j • V i j) =
      (oneVecKroneckerId R m r)ᵀ *
        ((C ⊗ₖ Matrix.of (1 : r → r → R)) ⊙ Matrix.of fun (i, a) (j, b) ↦ V i j a b) *
        oneVecKroneckerId R m r :=
  sum_smul_eq_transpose_oneVecKroneckerId_mul_hadamard C V

/-- Square Hadamard block-sum identity (conjugate-transpose form) for `C : Matrix m m R` and blocks
`V : m → m → Matrix r r R`. -/
theorem sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard_sq
    {R m r : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype r] [DecidableEq r]
    (C : Matrix m m R) (V : m → m → Matrix r r R) :
    (∑ i : m, ∑ j : m, C i j • V i j) =
      (oneVecKroneckerId R m r)ᴴ *
        ((C ⊗ₖ Matrix.of (1 : r → r → R)) ⊙ Matrix.of fun (i, a) (j, b) ↦ V i j a b) *
        oneVecKroneckerId R m r :=
  sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard C V

end BlockSumAndSumCirc

end Papers.arxiv_2103_14500
