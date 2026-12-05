module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cohen, Guillaume Thiran, Homa
   Esfahanizadeh, Muriel Médard, "Stream Distributed Coded Computing", arXiv:2103.01921 (v1),
   https://arxiv.org/abs/2103.01921. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PolyDot Coded Distributed Matrix Multiplication

Formalization of the PolyDot coded distributed matrix multiplication scheme, exact polynomial
expansion, degree bound, target block coefficient recovery, Lagrange interpolation decoding over
arbitrary fields, code-parameter specialization, and a compiled-source indexing witness, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_01921.assembleBlockMatrixProd`,
  `Papers.arxiv_2103_01921.assembleBlockMatrix`, `Papers.arxiv_2103_01921.extractBlock`,
  `Papers.arxiv_2103_01921.assembleBlockMatrix_mul`,
  `Papers.arxiv_2103_01921.extractBlock_assembleBlockMatrix_mul`: block-matrix assembly,
  extraction, and block-wise multiplication over any commutative ring.
- `Papers.arxiv_2103_01921.evalMatrixPoly`, `Papers.arxiv_2103_01921.coeffMatrixPoly`,
  `Papers.arxiv_2103_01921.polyDotA`, `Papers.arxiv_2103_01921.polyDotB`,
  `Papers.arxiv_2103_01921.polyDotC`: entrywise matrix polynomials for the PolyDot code and
  their polynomial evaluation and coefficient maps.
- `Papers.arxiv_2103_01921.evalMatrixPoly_polyDotC`,
  `Papers.arxiv_2103_01921.polyDotC_eq_sum`, `Papers.arxiv_2103_01921.polyDotC_degree_lt`,
  `Papers.arxiv_2103_01921.polyDotC_natDegree_lt`,
  `Papers.arxiv_2103_01921.polyDotC_natDegree_eq_of_top_block_ne_zero`,
  `Papers.arxiv_2103_01921.coeffMatrixPoly_polyDotC_target`: exact expansion, sharp degree bound,
  and block coefficient recovery.
- `Papers.arxiv_2103_01921.lagrangeInterpolateMatrix`,
  `Papers.arxiv_2103_01921.polyDotLagrangeDecode`,
  `Papers.arxiv_2103_01921.polyDotDecodeBlock`, `Papers.arxiv_2103_01921.polyDotDecode`,
  `Papers.arxiv_2103_01921.polyDotLagrangeDecode_eq_polyDotC`,
  `Papers.arxiv_2103_01921.polyDotDecode_eq_mul`: Lagrange interpolation decoding from
  `K = t^2 * (2 * s - 1)` distinct worker evaluations (and from any `K`-element subset of worker
  nodes) over any field.
- `Papers.arxiv_2103_01921.polyDotCriticalTasks`, `Papers.arxiv_2103_01921.polyDotCodePairs`,
  `Papers.arxiv_2103_01921.polyDotInputSize`, `Papers.arxiv_2103_01921.polyDotOutputSize`,
  `Papers.arxiv_2103_01921.polyDotOutputSizePurged`,
  `Papers.arxiv_2103_01921.polyDotComplexity`, `Papers.arxiv_2103_01921.polyDotEncTime`,
  `Papers.arxiv_2103_01921.polyDotDecTime`: PolyDot code parameter formulas and algebraic
  identities.
- `Papers.arxiv_2103_01921.polyDotLine793IntExp`,
  `Papers.arxiv_2103_01921.polyDotLine793IntExp_neg_at_zero`,
  `Papers.arxiv_2103_01921.polyDotLine793_mismatch_witness`: concrete discrepancy witnesses for
  the shifted exponent in Appendix A.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01921v1`):
- Example `` (lines 523–537): `polyDotCodePairs`, `polyDotCriticalTasks`,
  `polyDotInputSize`, `polyDotOutputSize`, `polyDotOutputSizePurged`, `polyDotComplexity`,
  `polyDotEncTime`, `polyDotDecTime`, and their algebraic/positivity/divisibility lemmas.
- Appendix `` (lines 740–799): block decomposition and product
  (`assembleBlockMatrix`, `extractBlock`, `assembleBlockMatrix_mul`), coded polynomials
  (`polyDotA`, `polyDotB`, `polyDotC`), evaluation compatibility (`evalMatrixPoly_polyDotC`),
  expansion (`polyDotC_eq_sum`), degree bound (`polyDotC_degree_lt`, `polyDotC_natDegree_lt`),
  block recovery (`coeffMatrixPoly_polyDotC_target`), and Lagrange decoding
  (`polyDotDecode_eq_mul`).

## Formalization Notes

- Appendix `` (`main.tex`, line 793,
  `arXiv:2103.01921v1`) states that the fusion node identifies the coefficient of
  `x^{t(2s-1)(l-1)+t(s-1)+i-1}` in `\mathcal{P}_{\mathbf{C}}(x)` for `i, l ∈ {0, ..., t - 1}`.
  With `0`-based indexing `i, l ∈ {0, ..., t - 1}`, the expansion on line 795 at `j - k = 0` has
  exponent `t(2s-1)l + t(s-1) + i` (`polyDotTargetExp s t i l`). The line-793 exponent
  (`polyDotLine793IntExp s t i l`) becomes strictly negative at `(i, l) = (0, 0)` for all
  `1 ≤ s, 1 ≤ t` (e.g., `-5` at `s = 2, t = 2`, proved in `polyDotLine793IntExp_neg_at_zero`),
  and at `(i, l) = (1, 1)` for `s = 2, t = 2` gives `2`, extracting block `(0, 0)` instead of
  block `(1, 1)` (proved over `ℚ` in `polyDotLine793_mismatch_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01921

open Polynomial

/-! ### Block Matrix Assembly and Multiplication -/

section BlockMatrices

variable {R : Type*}

/-- Assemble a `Fin m × Fin n` grid of `Fin d₁ × Fin d₂` matrices into a matrix indexed by
`(Fin m × Fin d₁) × (Fin n × Fin d₂)`. -/
def assembleBlockMatrixProd {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R) :
    Matrix (Fin m × Fin d₁) (Fin n × Fin d₂) R :=
  Matrix.of fun p q => M p.1 q.1 p.2 q.2

theorem assembleBlockMatrixProd_def {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R) :
    assembleBlockMatrixProd M = Matrix.of (fun p q => M p.1 q.1 p.2 q.2) :=
  rfl

@[simp, grind =]
theorem assembleBlockMatrixProd_apply {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R)
    (i : Fin m) (r : Fin d₁) (j : Fin n) (c : Fin d₂) :
    assembleBlockMatrixProd M (i, r) (j, c) = M i j r c :=
  rfl

/-- Assemble a `Fin m × Fin n` grid of `Fin d₁ × Fin d₂` matrices into a full matrix of size
`(m * d₁) × (n * d₂)` using row-major block coordinates. -/
def assembleBlockMatrix {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R) :
    Matrix (Fin (m * d₁)) (Fin (n * d₂)) R :=
  (assembleBlockMatrixProd M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem assembleBlockMatrix_def {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R) :
    assembleBlockMatrix M =
      (assembleBlockMatrixProd M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

@[simp, grind =]
theorem assembleBlockMatrix_apply_finProdFinEquiv {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R)
    (i : Fin m) (r : Fin d₁) (j : Fin n) (c : Fin d₂) :
    assembleBlockMatrix M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) = M i j r c := by
  simp [assembleBlockMatrix]

/-- Extract the `(i, j)`-th `Fin d₁ × Fin d₂` block from a full `(m * d₁) × (n * d₂)` matrix. -/
def extractBlock {m n d₁ d₂ : ℕ} (C : Matrix (Fin (m * d₁)) (Fin (n * d₂)) R)
    (i : Fin m) (j : Fin n) : Matrix (Fin d₁) (Fin d₂) R :=
  Matrix.of fun r c => C (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c))

theorem extractBlock_def {m n d₁ d₂ : ℕ} (C : Matrix (Fin (m * d₁)) (Fin (n * d₂)) R)
    (i : Fin m) (j : Fin n) :
    extractBlock C i j =
      Matrix.of (fun r c => C (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c))) :=
  rfl

@[simp, grind =]
theorem extractBlock_apply {m n d₁ d₂ : ℕ} (C : Matrix (Fin (m * d₁)) (Fin (n * d₂)) R)
    (i : Fin m) (j : Fin n) (r : Fin d₁) (c : Fin d₂) :
    extractBlock C i j r c = C (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) :=
  rfl

@[simp]
theorem extractBlock_assembleBlockMatrix {m n d₁ d₂ : ℕ}
    (M : Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R) (i : Fin m) (j : Fin n) :
    extractBlock (assembleBlockMatrix M) i j = M i j := by
  ext r c
  simp

@[simp]
theorem assembleBlockMatrix_extractBlock {m n d₁ d₂ : ℕ}
    (C : Matrix (Fin (m * d₁)) (Fin (n * d₂)) R) :
    assembleBlockMatrix (extractBlock C) = C := by
  ext p q
  dsimp [assembleBlockMatrix, assembleBlockMatrixProd, extractBlock]
  rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

section Mul

variable [Ring R]

/-- Block-matrix multiplication on product-indexed matrices. -/
theorem assembleBlockMatrixProd_mul {t s d₁ d₂ d₃ : ℕ}
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    assembleBlockMatrixProd A * assembleBlockMatrixProd B =
      assembleBlockMatrixProd (fun i l => ∑ k : Fin s, A i k * B k l) := by
  ext ⟨i, r⟩ ⟨l, c⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Block-matrix multiplication on full `(t * d₁) × (s * d₂)` and `(s * d₂) × (t * d₃)`
matrices. -/
theorem assembleBlockMatrix_mul {t s d₁ d₂ d₃ : ℕ}
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    assembleBlockMatrix A * assembleBlockMatrix B =
      assembleBlockMatrix (fun i l => ∑ k : Fin s, A i k * B k l) := by
  ext p q
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨l, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.mul_apply]
  calc
    ∑ k : Fin (s * d₂),
        assembleBlockMatrix A (finProdFinEquiv (i, r)) k *
          assembleBlockMatrix B k (finProdFinEquiv (l, c))
      = ∑ u : Fin s × Fin d₂,
          assembleBlockMatrix A (finProdFinEquiv (i, r)) (finProdFinEquiv u) *
            assembleBlockMatrix B (finProdFinEquiv u) (finProdFinEquiv (l, c)) :=
          (Equiv.sum_comp finProdFinEquiv _).symm
    _ = ∑ k : Fin s, ∑ u : Fin d₂, A i k r u * B k l u c := by
          simp [Fintype.sum_prod_type]
    _ = (∑ k : Fin s, A i k * B k l) r c := by
          simp [Matrix.sum_apply, Matrix.mul_apply]
    _ = assembleBlockMatrix (fun i l => ∑ k : Fin s, A i k * B k l)
          (finProdFinEquiv (i, r)) (finProdFinEquiv (l, c)) := by
          simp

/-- Extracting block `(i, l)` of the full matrix product `assembleBlockMatrix A *
assembleBlockMatrix B` gives `∑ k : Fin s, A i k * B k l`. -/
theorem extractBlock_assembleBlockMatrix_mul {t s d₁ d₂ d₃ : ℕ}
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) (i l : Fin t) :
    extractBlock (assembleBlockMatrix A * assembleBlockMatrix B) i l =
      ∑ k : Fin s, A i k * B k l := by
  rw [assembleBlockMatrix_mul, extractBlock_assembleBlockMatrix]

end Mul

end BlockMatrices

/-! ### Entrywise Matrix Polynomials -/

section MatrixPolynomials

variable {R : Type*} [CommRing R]

/-- Evaluate each polynomial entry of a matrix over `R[X]` at `x : R`. -/
noncomputable def evalMatrixPoly {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (x : R) : Matrix (Fin m) (Fin n) R :=
  M.map (Polynomial.eval x)

theorem evalMatrixPoly_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (x : R) :
    evalMatrixPoly M x = M.map (Polynomial.eval x) :=
  rfl

@[simp, grind =]
theorem evalMatrixPoly_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (x : R) (r : Fin m) (c : Fin n) :
    evalMatrixPoly M x r c = (M r c).eval x :=
  rfl

@[simp]
theorem evalMatrixPoly_zero {m n : ℕ} (x : R) :
    evalMatrixPoly (0 : Matrix (Fin m) (Fin n) R[X]) x = 0 := by
  ext r c
  simp

@[simp]
theorem evalMatrixPoly_add {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) R[X]) (x : R) :
    evalMatrixPoly (M + N) x = evalMatrixPoly M x + evalMatrixPoly N x := by
  ext r c
  simp

@[simp]
theorem evalMatrixPoly_sum {ι : Type*} {m n : ℕ} (S : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) R[X]) (x : R) :
    evalMatrixPoly (∑ i ∈ S, f i) x = ∑ i ∈ S, evalMatrixPoly (f i) x := by
  ext r c
  simp [Matrix.sum_apply, Polynomial.eval_finsetSum]

@[simp]
theorem evalMatrixPoly_smul {m n : ℕ}
    (p : R[X]) (M : Matrix (Fin m) (Fin n) R[X]) (x : R) :
    evalMatrixPoly (p • M) x = p.eval x • evalMatrixPoly M x := by
  ext r c
  simp

@[simp]
theorem evalMatrixPoly_map_C {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (x : R) :
    evalMatrixPoly (M.map Polynomial.C) x = M := by
  ext r c
  simp

@[simp]
theorem evalMatrixPoly_mul {d₁ d₂ d₃ : ℕ}
    (P : Matrix (Fin d₁) (Fin d₂) R[X])
    (Q : Matrix (Fin d₂) (Fin d₃) R[X]) (x : R) :
    evalMatrixPoly (P * Q) x = evalMatrixPoly P x * evalMatrixPoly Q x := by
  simpa [evalMatrixPoly_def] using
    (Matrix.map_mul (L := P) (M := Q) (f := Polynomial.evalRingHom x))

/-- Extract the degree-`e` coefficient matrix from a matrix over `R[X]`. -/
def coeffMatrixPoly {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (e : ℕ) : Matrix (Fin m) (Fin n) R :=
  M.map (fun p => p.coeff e)

theorem coeffMatrixPoly_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (e : ℕ) :
    coeffMatrixPoly M e = M.map (fun p => p.coeff e) :=
  rfl

@[simp, grind =]
theorem coeffMatrixPoly_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R[X]) (e : ℕ) (r : Fin m) (c : Fin n) :
    coeffMatrixPoly M e r c = (M r c).coeff e :=
  rfl

@[simp]
theorem coeffMatrixPoly_zero {m n : ℕ} (e : ℕ) :
    coeffMatrixPoly (0 : Matrix (Fin m) (Fin n) R[X]) e = 0 := by
  ext r c
  simp

@[simp]
theorem coeffMatrixPoly_add {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) R[X]) (e : ℕ) :
    coeffMatrixPoly (M + N) e = coeffMatrixPoly M e + coeffMatrixPoly N e := by
  ext r c
  simp

@[simp]
theorem coeffMatrixPoly_sum {ι : Type*} {m n : ℕ} (S : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) R[X]) (e : ℕ) :
    coeffMatrixPoly (∑ i ∈ S, f i) e = ∑ i ∈ S, coeffMatrixPoly (f i) e := by
  ext r c
  simp [Matrix.sum_apply]

@[simp]
theorem coeffMatrixPoly_X_pow_smul_map_C {m n : ℕ} (d e : ℕ)
    (M : Matrix (Fin m) (Fin n) R) :
    coeffMatrixPoly ((Polynomial.X ^ d : R[X]) • M.map Polynomial.C) e =
      if e = d then M else 0 := by
  ext r c
  simp only [coeffMatrixPoly_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

end MatrixPolynomials

/-! ### PolyDot Encoding Polynomials and Exact Recovery -/

section PolyDotCore

variable {R : Type*} [CommRing R]

/-- PolyDot encoded matrix polynomial for the left operand `A`. -/
noncomputable def polyDotA {d₁ d₂ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R) :
    Matrix (Fin d₁) (Fin d₂) R[X] :=
  ∑ i : Fin t, ∑ j : Fin s,
    (Polynomial.X ^ (t * j.1 + i.1) : R[X]) • (A i j).map Polynomial.C

theorem polyDotA_def {d₁ d₂ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R) :
    polyDotA s t A =
      ∑ i : Fin t, ∑ j : Fin s,
        (Polynomial.X ^ (t * j.1 + i.1) : R[X]) • (A i j).map Polynomial.C :=
  rfl

@[simp, grind =]
theorem polyDotA_apply {d₁ d₂ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R) (r : Fin d₁) (c : Fin d₂) :
    polyDotA s t A r c =
      ∑ i : Fin t, ∑ j : Fin s, Polynomial.C (A i j r c) * Polynomial.X ^ (t * j.1 + i.1) := by
  simp only [polyDotA, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- PolyDot encoded matrix polynomial for the right operand `B`. -/
noncomputable def polyDotB {d₂ d₃ : ℕ} (s t : ℕ)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    Matrix (Fin d₂) (Fin d₃) R[X] :=
  ∑ k : Fin s, ∑ l : Fin t,
    (Polynomial.X ^ (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1)) : R[X]) •
      (B k l).map Polynomial.C

theorem polyDotB_def {d₂ d₃ : ℕ} (s t : ℕ)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    polyDotB s t B =
      ∑ k : Fin s, ∑ l : Fin t,
        (Polynomial.X ^ (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1)) : R[X]) •
          (B k l).map Polynomial.C :=
  rfl

@[simp, grind =]
theorem polyDotB_apply {d₂ d₃ : ℕ} (s t : ℕ)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) (r : Fin d₂) (c : Fin d₃) :
    polyDotB s t B r c =
      ∑ k : Fin s, ∑ l : Fin t,
        Polynomial.C (B k l r c) *
          Polynomial.X ^ (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1)) := by
  simp only [polyDotB, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

/-- PolyDot product matrix polynomial `polyDotA * polyDotB`. -/
noncomputable def polyDotC {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    Matrix (Fin d₁) (Fin d₃) R[X] :=
  polyDotA s t A * polyDotB s t B

theorem polyDotC_def {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    polyDotC s t A B = polyDotA s t A * polyDotB s t B :=
  rfl

@[simp]
theorem evalMatrixPoly_polyDotA {d₁ d₂ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R) (x : R) :
    evalMatrixPoly (polyDotA s t A) x =
      ∑ i : Fin t, ∑ j : Fin s, x ^ (t * j.1 + i.1) • A i j := by
  simp [polyDotA]

@[simp]
theorem evalMatrixPoly_polyDotB {d₂ d₃ : ℕ} (s t : ℕ)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) (x : R) :
    evalMatrixPoly (polyDotB s t B) x =
      ∑ k : Fin s, ∑ l : Fin t,
        x ^ (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1)) • B k l := by
  simp [polyDotB]

/-- Evaluating the product matrix polynomial `polyDotC` at `x` equals multiplying the evaluated
worker matrices `evalMatrixPoly (polyDotA s t A) x` and `evalMatrixPoly (polyDotB s t B) x`. -/
theorem evalMatrixPoly_polyDotC {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) (x : R) :
    evalMatrixPoly (polyDotC s t A B) x =
      evalMatrixPoly (polyDotA s t A) x * evalMatrixPoly (polyDotB s t B) x := by
  simp [polyDotC]

/-- Exponent `t * (2 * s - 1) * l + t * (s - 1 + j - k) + i` of the `(i, j, k, l)` term in the
expanded PolyDot product polynomial. -/
def polyDotProductExp (s t : ℕ) (i l : Fin t) (j k : Fin s) : ℕ :=
  t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) + i.1

theorem polyDotProductExp_def (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    polyDotProductExp s t i l j k =
      t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) + i.1 :=
  rfl

/-- Target exponent `t * (2 * s - 1) * l + t * (s - 1) + i` carrying block `(i, l)` of `A * B`. -/
def polyDotTargetExp (s t : ℕ) (i l : Fin t) : ℕ :=
  t * (2 * s - 1) * l.1 + t * (s - 1) + i.1

theorem polyDotTargetExp_def (s t : ℕ) (i l : Fin t) :
    polyDotTargetExp s t i l = t * (2 * s - 1) * l.1 + t * (s - 1) + i.1 :=
  rfl

@[simp]
theorem polyDotProductExp_diag (s t : ℕ) (i l : Fin t) (k : Fin s) :
    polyDotProductExp s t i l k k = polyDotTargetExp s t i l := by
  simp [polyDotProductExp, polyDotTargetExp]

theorem polyDotProductExp_eq_add (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    (t * j.1 + i.1) + (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1)) =
      polyDotProductExp s t i l j k := by
  have hk : k.1 < s := k.isLt
  have hsub : s - 1 - k.1 + j.1 = s - 1 + j.1 - k.1 := by omega
  calc
    (t * j.1 + i.1) + (t * (2 * s - 1) * l.1 + t * (s - 1 - k.1))
      = t * (2 * s - 1) * l.1 + t * (s - 1 - k.1 + j.1) + i.1 := by ring
    _ = t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) + i.1 := by rw [hsub]

theorem polyDotProductExp_intCast (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    (polyDotProductExp s t i l j k : ℤ) =
      (t : ℤ) * (2 * (s : ℤ) - 1) * (l.1 : ℤ) +
        (t : ℤ) * ((s : ℤ) - 1 + (j.1 : ℤ) - (k.1 : ℤ)) + (i.1 : ℤ) := by
  have hk : k.1 < s := k.isLt
  have h1 : 1 ≤ s := by omega
  have h2 : k.1 ≤ s - 1 + j.1 := by omega
  have h3 : 1 ≤ 2 * s := by omega
  simp only [polyDotProductExp]
  push_cast [h1, h2, h3]
  ring

private lemma polyDotProductExp_le_add_one (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    polyDotProductExp s t i l j k + 1 ≤ t ^ 2 * (2 * s - 1) := by
  have hi : i.1 + 1 ≤ t := i.isLt
  have hl : l.1 ≤ t - 1 := Nat.le_pred_of_lt l.isLt
  have hj : j.1 < s := j.isLt
  have hk : k.1 < s := k.isLt
  have hs : 1 ≤ s := by omega
  have ht : 1 ≤ t := by omega
  have hjk : s - 1 + j.1 - k.1 ≤ 2 * s - 2 := by omega
  have hs_split : 2 * s - 2 + 1 = 2 * s - 1 := by omega
  have ht_split : t - 1 + 1 = t := Nat.sub_add_cancel ht
  calc
    polyDotProductExp s t i l j k + 1
      = t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) + (i.1 + 1) := by
          simp [polyDotProductExp, add_assoc]
    _ ≤ t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + t := by
          gcongr
    _ = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2 + 1) := by
          ring
    _ = t * (2 * s - 1) * (t - 1 + 1) := by
          rw [hs_split]
          ring
    _ = t ^ 2 * (2 * s - 1) := by
          rw [ht_split]
          ring

theorem polyDotProductExp_lt (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    polyDotProductExp s t i l j k < t ^ 2 * (2 * s - 1) :=
  Nat.lt_of_succ_le (polyDotProductExp_le_add_one s t i l j k)

private lemma nat_mul_add_eq_iff {m q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m) :
    m * q₁ + r₁ = m * q₂ + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  constructor
  · intro h
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hr₁
    have hmod : (r₁ + m * q₁) % m = (r₂ + m * q₂) % m := by
      simpa [add_comm] using congrArg (· % m) h
    have hdiv : (r₁ + m * q₁) / m = (r₂ + m * q₂) / m := by
      simpa [add_comm] using congrArg (· / m) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
    rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at hdiv
    exact ⟨hdiv, hmod⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem polyDotProductExp_eq_target_iff (s t : ℕ) (i i₀ l l₀ : Fin t) (j k : Fin s) :
    polyDotProductExp s t i l j k = polyDotTargetExp s t i₀ l₀ ↔
      i = i₀ ∧ l = l₀ ∧ j = k := by
  constructor
  · intro h
    have h1 :
        t * ((2 * s - 1) * l.1 + (s - 1 + j.1 - k.1)) + i.1 =
          t * ((2 * s - 1) * l₀.1 + (s - 1)) + i₀.1 := by
      simpa [polyDotProductExp, polyDotTargetExp, mul_add, mul_assoc, add_assoc] using h
    obtain ⟨hq, hi⟩ := (nat_mul_add_eq_iff i.isLt i₀.isLt).mp h1
    have hj : j.1 < s := j.isLt
    have hk : k.1 < s := k.isLt
    have hrem₁ : s - 1 + j.1 - k.1 < 2 * s - 1 := by omega
    have hrem₂ : s - 1 < 2 * s - 1 := by omega
    obtain ⟨hl, hjk⟩ := (nat_mul_add_eq_iff hrem₁ hrem₂).mp hq
    refine ⟨Fin.ext hi, Fin.ext hl, Fin.ext ?_⟩
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    simp

private lemma polyDotProductExp_eq_max_iff (s t : ℕ) (i l : Fin t) (j k : Fin s) :
    polyDotProductExp s t i l j k = t ^ 2 * (2 * s - 1) - 1 ↔
      i.1 = t - 1 ∧ l.1 = t - 1 ∧ j.1 = s - 1 ∧ k.1 = 0 := by
  have hlt := polyDotProductExp_lt s t i l j k
  have hpos : 0 < t ^ 2 * (2 * s - 1) := lt_of_le_of_lt (Nat.zero_le _) hlt
  constructor
  · intro h
    have hsum : polyDotProductExp s t i l j k + 1 = t ^ 2 * (2 * s - 1) := by omega
    have hi : i.1 < t := i.isLt
    have hl : l.1 < t := l.isLt
    have hj : j.1 < s := j.isLt
    have hk : k.1 < s := k.isLt
    have hs : 1 ≤ s := by omega
    have ht : 1 ≤ t := by omega
    have hi_eq : i.1 = t - 1 := by
      by_contra hne
      have hi' : i.1 + 1 ≤ t - 1 := by omega
      have hjk : s - 1 + j.1 - k.1 ≤ 2 * s - 2 := by omega
      have hbad : polyDotProductExp s t i l j k + 1 < t ^ 2 * (2 * s - 1) := by
        calc
          polyDotProductExp s t i l j k + 1
            = t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) + (i.1 + 1) := by
                simp [polyDotProductExp, add_assoc]
          _ ≤ t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + (t - 1) := by
                gcongr
                exact Nat.le_pred_of_lt hl
          _ < t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + t := by omega
          _ = t ^ 2 * (2 * s - 1) := by
                have hs_split : 2 * s - 2 + 1 = 2 * s - 1 := by omega
                have ht_split : t - 1 + 1 = t := Nat.sub_add_cancel ht
                calc
                  t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + t
                    = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2 + 1) := by ring
                  _ = t * (2 * s - 1) * (t - 1 + 1) := by rw [hs_split]; ring
                  _ = t ^ 2 * (2 * s - 1) := by rw [ht_split]; ring
      omega
    have hrem : t * (2 * s - 1) * l.1 + t * (s - 1 + j.1 - k.1) =
        t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) := by
      have hs_split : 2 * s - 2 + 1 = 2 * s - 1 := by omega
      have ht_split : t - 1 + 1 = t := Nat.sub_add_cancel ht
      have hrhs : t ^ 2 * (2 * s - 1) =
          t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + t := by
        calc
          t ^ 2 * (2 * s - 1)
            = t * (2 * s - 1) * (t - 1 + 1) := by rw [ht_split]; ring
          _ = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2 + 1) := by rw [hs_split]; ring
          _ = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + t := by ring
      simp only [polyDotProductExp] at hsum
      omega
    have hq : (2 * s - 1) * l.1 + (s - 1 + j.1 - k.1) =
        (2 * s - 1) * (t - 1) + (2 * s - 2) := by
      have hfactor : t * ((2 * s - 1) * l.1 + (s - 1 + j.1 - k.1)) =
          t * ((2 * s - 1) * (t - 1) + (2 * s - 2)) := by
        linarith
      exact Nat.mul_left_cancel ht hfactor
    have hrem₁ : s - 1 + j.1 - k.1 < 2 * s - 1 := by omega
    have hrem₂ : 2 * s - 2 < 2 * s - 1 := by omega
    obtain ⟨hl_eq, hjk_eq⟩ := (nat_mul_add_eq_iff hrem₁ hrem₂).mp hq
    refine ⟨hi_eq, hl_eq, ?_, ?_⟩ <;> omega
  · rintro ⟨hi, hl, hj, hk⟩
    have h1 : 1 ≤ s := by have := j.isLt; omega
    have h2 : 1 ≤ t := by have := i.isLt; omega
    have hs_split : 2 * s - 2 + 1 = 2 * s - 1 := by omega
    have ht_split : t - 1 + 1 = t := Nat.sub_add_cancel h2
    have hjk : s - 1 + j.1 - k.1 = 2 * s - 2 := by omega
    have hlhs : polyDotProductExp s t i l j k + 1 = t ^ 2 * (2 * s - 1) := by
      calc
        polyDotProductExp s t i l j k + 1
          = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2) + (t - 1 + 1) := by
              simp [polyDotProductExp, hi, hl, hjk, add_assoc]
        _ = t * (2 * s - 1) * (t - 1) + t * (2 * s - 2 + 1) := by
              rw [ht_split]; ring
        _ = t * (2 * s - 1) * (t - 1 + 1) := by
              rw [hs_split]; ring
        _ = t ^ 2 * (2 * s - 1) := by
              rw [ht_split]; ring
    omega

/-- Exact expansion of the PolyDot product matrix polynomial `polyDotC`. -/
theorem polyDotC_eq_sum {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R) :
    polyDotC s t A B =
      ∑ i : Fin t, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin t,
        (Polynomial.X ^ polyDotProductExp s t i l j k : R[X]) •
          ((A i j * B k l).map Polynomial.C) := by
  rw [polyDotC, polyDotA, polyDotB, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, polyDotProductExp_eq_add]
  congr 1
  simp

theorem polyDotC_apply {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    polyDotC s t A B r c =
      ∑ i : Fin t, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin t,
        Polynomial.C ((A i j * B k l) r c) *
          Polynomial.X ^ polyDotProductExp s t i l j k := by
  rw [polyDotC_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

/-- Every entry of `polyDotC s t A B` has degree strictly less than `t ^ 2 * (2 * s - 1)`. -/
theorem polyDotC_degree_lt {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    (polyDotC s t A B r c).degree < ((t ^ 2 * (2 * s - 1) : ℕ) : WithBot ℕ) := by
  rw [polyDotC_apply]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j _
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro k _
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro l _
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
    (WithBot.coe_lt_coe.mpr (polyDotProductExp_lt s t i l j k))

/-- Every entry of `polyDotC s t A B` belongs to the submodule of polynomials of degree strictly
less than `t ^ 2 * (2 * s - 1)`. -/
theorem polyDotC_mem_degreeLT {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    polyDotC s t A B r c ∈ Polynomial.degreeLT R (t ^ 2 * (2 * s - 1)) :=
  Polynomial.mem_degreeLT.mpr (polyDotC_degree_lt s t A B r c)

/-- For `1 ≤ s` and `1 ≤ t`, every entry of `polyDotC s t A B` has `natDegree` strictly less than
`t ^ 2 * (2 * s - 1)`. -/
theorem polyDotC_natDegree_lt {d₁ d₂ d₃ : ℕ} {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    (polyDotC s t A B r c).natDegree < t ^ 2 * (2 * s - 1) := by
  by_cases h0 : polyDotC s t A B r c = 0
  · rw [h0, Polynomial.natDegree_zero]
    have hs' : 0 < 2 * s - 1 := by omega
    have ht' : 0 < t ^ 2 := sq_pos_of_pos ht
    exact Nat.mul_pos ht' hs'
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (polyDotC_degree_lt s t A B r c)

/-- Sharpness of the PolyDot degree bound: when `(A ⟨t - 1, _⟩ ⟨s - 1, _⟩ * B ⟨0, _⟩ ⟨t - 1, _⟩)
r c ≠ 0`, the `(r, c)` entry of `polyDotC` attains exact `natDegree = t ^ 2 * (2 * s - 1) - 1`. -/
theorem polyDotC_natDegree_eq_of_top_block_ne_zero {d₁ d₂ d₃ : ℕ} {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃)
    (hne : (A ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ *
      B ⟨0, hs⟩ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩) r c ≠ 0) :
    (polyDotC s t A B r c).natDegree = t ^ 2 * (2 * s - 1) - 1 := by
  let i₀ : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  let l₀ : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  let j₀ : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  let k₀ : Fin s := ⟨0, hs⟩
  have hdeg : (polyDotC s t A B r c).natDegree ≤ t ^ 2 * (2 * s - 1) - 1 :=
    Nat.le_pred_of_lt (polyDotC_natDegree_lt hs ht A B r c)
  have hcoeff :
      (polyDotC s t A B r c).coeff (t ^ 2 * (2 * s - 1) - 1) =
        (A i₀ j₀ * B k₀ l₀) r c := by
    rw [polyDotC_apply]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single l₀]
          · have hmax : polyDotProductExp s t i₀ l₀ j₀ k₀ = t ^ 2 * (2 * s - 1) - 1 :=
              (polyDotProductExp_eq_max_iff s t i₀ l₀ j₀ k₀).mpr ⟨rfl, rfl, rfl, rfl⟩
            simp [hmax]
          · intro l _ hl
            have hne' : t ^ 2 * (2 * s - 1) - 1 ≠ polyDotProductExp s t i₀ l j₀ k₀ := by
              intro heq
              apply hl
              have hcond := (polyDotProductExp_eq_max_iff s t i₀ l j₀ k₀).mp heq.symm
              exact Fin.ext hcond.2.1
            simp [hne']
          · intro hl₀
            exact False.elim (hl₀ (Finset.mem_univ _))
        · intro k _ hk
          refine Finset.sum_eq_zero fun l _ => ?_
          have hne' : t ^ 2 * (2 * s - 1) - 1 ≠ polyDotProductExp s t i₀ l j₀ k := by
            intro heq
            apply hk
            have hcond := (polyDotProductExp_eq_max_iff s t i₀ l j₀ k).mp heq.symm
            exact Fin.ext hcond.2.2.2
          simp [hne']
        · intro hk₀
          exact False.elim (hk₀ (Finset.mem_univ _))
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        have hne' : t ^ 2 * (2 * s - 1) - 1 ≠ polyDotProductExp s t i₀ l j k := by
          intro heq
          apply hj
          have hcond := (polyDotProductExp_eq_max_iff s t i₀ l j k).mp heq.symm
          exact Fin.ext hcond.2.2.1
        simp [hne']
      · intro hj₀
        exact False.elim (hj₀ (Finset.mem_univ _))
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      have hne' : t ^ 2 * (2 * s - 1) - 1 ≠ polyDotProductExp s t i l j k := by
        intro heq
        apply hi
        have hcond := (polyDotProductExp_eq_max_iff s t i l j k).mp heq.symm
        exact Fin.ext hcond.1
      simp [hne']
    · intro hi₀
      exact False.elim (hi₀ (Finset.mem_univ _))
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (hcoeff.symm ▸ hne)

/-- Exact coefficient recovery for every block `(i₀, l₀)` of `A * B` from the coefficient matrix
of `polyDotC` at `polyDotTargetExp s t i₀ l₀`. -/
theorem coeffMatrixPoly_polyDotC_target {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (i₀ l₀ : Fin t) :
    coeffMatrixPoly (polyDotC s t A B) (polyDotTargetExp s t i₀ l₀) =
      ∑ k : Fin s, A i₀ k * B k l₀ := by
  rw [polyDotC_eq_sum]
  simp only [coeffMatrixPoly_sum, coeffMatrixPoly_X_pow_smul_map_C]
  rw [Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l₀]
      · simp
      · intro l _ hl
        have hne : polyDotTargetExp s t i₀ l₀ ≠ polyDotProductExp s t i₀ l j j := by
          intro heq
          exact hl ((polyDotProductExp_eq_target_iff s t i₀ i₀ l l₀ j j).mp heq.symm).2.1
        rw [ite_eq_right hne]
      · intro hl₀
        exact False.elim (hl₀ (Finset.mem_univ _))
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : polyDotTargetExp s t i₀ l₀ ≠ polyDotProductExp s t i₀ l j k := by
        intro heq
        exact hk ((polyDotProductExp_eq_target_iff s t i₀ i₀ l l₀ j k).mp heq.symm).2.2.symm
      rw [ite_eq_right hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    have hne : polyDotTargetExp s t i₀ l₀ ≠ polyDotProductExp s t i l j k := by
      intro heq
      exact hi ((polyDotProductExp_eq_target_iff s t i i₀ l l₀ j k).mp heq.symm).1
    rw [ite_eq_right hne]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ _))

/-- Entrywise form of `coeffMatrixPoly_polyDotC_target`. -/
theorem polyDotC_coeff_target {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (i₀ l₀ : Fin t) (r : Fin d₁) (c : Fin d₃) :
    (polyDotC s t A B r c).coeff (polyDotTargetExp s t i₀ l₀) =
      (∑ k : Fin s, A i₀ k * B k l₀) r c := by
  simpa using congrArg (fun M => M r c) (coeffMatrixPoly_polyDotC_target s t A B i₀ l₀)

/-- Direct identification of the target coefficient matrix of `polyDotC` with block `(i₀, l₀)`
of the full matrix product `assembleBlockMatrix A * assembleBlockMatrix B`. -/
theorem coeffMatrixPoly_polyDotC_target_eq_extractBlock {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (i₀ l₀ : Fin t) :
    coeffMatrixPoly (polyDotC s t A B) (polyDotTargetExp s t i₀ l₀) =
      extractBlock (assembleBlockMatrix A * assembleBlockMatrix B) i₀ l₀ := by
  rw [coeffMatrixPoly_polyDotC_target, extractBlock_assembleBlockMatrix_mul]

end PolyDotCore

/-! ### PolyDot Parameters (`exam:PolyDot`) and Lagrange Decoding -/

section PolyDotParameters

/-- Number of critical tasks `K = t^2 * (2 * s - 1)` for PolyDot with parameters `(s, t)`. -/
def polyDotCriticalTasks (s t : ℕ) : ℕ :=
  t ^ 2 * (2 * s - 1)

theorem polyDotCriticalTasks_def (s t : ℕ) :
    polyDotCriticalTasks s t = t ^ 2 * (2 * s - 1) :=
  rfl

theorem polyDotCriticalTasks_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < polyDotCriticalTasks s t := by
  have hs' : 0 < 2 * s - 1 := by omega
  have ht' : 0 < t ^ 2 := sq_pos_of_pos ht
  exact Nat.mul_pos ht' hs'

@[simp]
theorem polyDotCriticalTasks_one_left (t : ℕ) :
    polyDotCriticalTasks 1 t = t ^ 2 := by
  simp [polyDotCriticalTasks]

theorem polyDotCriticalTasks_one_right (s : ℕ) :
    polyDotCriticalTasks s 1 = 2 * s - 1 := by
  simp [polyDotCriticalTasks]

/-- Set of admissible PolyDot hyperparameter pairs `(s, t)` factoring `m = s * t` with
`1 ≤ s, t ≤ m`. -/
def polyDotCodePairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter (fun p => p.1 * p.2 = m)

theorem polyDotCodePairs_def (m : ℕ) :
    polyDotCodePairs m =
      ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter (fun p => p.1 * p.2 = m) :=
  rfl

@[simp]
theorem mem_polyDotCodePairs {m s t : ℕ} :
    (s, t) ∈ polyDotCodePairs m ↔ 1 ≤ s ∧ s ≤ m ∧ 1 ≤ t ∧ t ≤ m ∧ s * t = m := by
  simp [polyDotCodePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

theorem mem_polyDotCodePairs_of_mul {m s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : s * t = m) :
    (s, t) ∈ polyDotCodePairs m := by
  refine mem_polyDotCodePairs.mpr ⟨hs, ?_, ht, ?_, hm⟩
  · simpa [hm] using Nat.le_mul_of_pos_right s ht
  · simpa [hm] using Nat.le_mul_of_pos_left t hs

@[simp]
theorem polyDotCodePairs_zero : polyDotCodePairs 0 = ∅ := by
  ext ⟨s, t⟩
  simp only [mem_polyDotCodePairs, Finset.notMem_empty, iff_false, not_and]
  intro hs _ ht _ hst
  exact (Nat.mul_pos hs ht).ne' hst

theorem polyDotCodePairs_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (polyDotCodePairs m).Nonempty :=
  ⟨(1, m), mem_polyDotCodePairs_of_mul le_rfl hm (one_mul m)⟩

theorem dvd_of_mem_polyDotCodePairs {m s t : ℕ} (h : (s, t) ∈ polyDotCodePairs m) :
    s ∣ m ∧ t ∣ m := by
  obtain ⟨_, _, _, _, hst⟩ := mem_polyDotCodePairs.mp h
  exact ⟨⟨t, hst.symm⟩, ⟨s, by rw [mul_comm, hst]⟩⟩

theorem block_dims_of_mem_polyDotCodePairs {m N s t : ℕ}
    (h : (s, t) ∈ polyDotCodePairs m) (hm : m ∣ N) :
    s * (N / s) = N ∧ t * (N / t) = N := by
  obtain ⟨hs, ht⟩ := dvd_of_mem_polyDotCodePairs h
  exact ⟨Nat.mul_div_cancel' (hs.trans hm), Nat.mul_div_cancel' (ht.trans hm)⟩

private lemma polyDotCriticalTasks_cast {F : Type*} [Field F] {s t : ℕ} (hs : 1 ≤ s) :
    (polyDotCriticalTasks s t : F) = (t : F) ^ 2 * (2 * (s : F) - 1) := by
  have h1 : 1 ≤ 2 * s := by omega
  simp only [polyDotCriticalTasks]
  push_cast [h1]
  ring

section FieldParameters

variable {F : Type*} [Field F]

/-- Input communication size per job `I_in = 2 * K * Ω * N^2 / (s * t)` for PolyDot. -/
def polyDotInputSize (s t N : ℕ) (Ω : F) : F :=
  2 * (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / ((s : F) * (t : F))

/-- Output communication size per job `I_out = K * Ω * N^2 / t^2` (without purging). -/
def polyDotOutputSize (s t N : ℕ) (Ω : F) : F :=
  (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / (t : F) ^ 2

/-- Computational complexity per job `C = K * Ω * N^3 / (s * t^2)` for PolyDot. -/
def polyDotComplexity (s t N : ℕ) (Ω : F) : F :=
  (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 3 / ((s : F) * (t : F) ^ 2)

/-- Average encoding time `E[T_enc] = K * Ω * N^2 / μ_enc` at master computational rate `μ_enc`. -/
def polyDotEncTime (s t N : ℕ) (Ω μEnc : F) : F :=
  (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / μEnc

/-- Average decoding time `E[T_dec] = (N^2 * K + K^3) / μ_dec` at fusion rate `μ_dec`. -/
def polyDotDecTime (s t N : ℕ) (μDec : F) : F :=
  ((N : F) ^ 2 * (polyDotCriticalTasks s t : F) + (polyDotCriticalTasks s t : F) ^ 3) / μDec

theorem polyDotInputSize_def (s t N : ℕ) (Ω : F) :
    polyDotInputSize s t N Ω =
      2 * (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / ((s : F) * (t : F)) :=
  rfl

theorem polyDotOutputSize_def (s t N : ℕ) (Ω : F) :
    polyDotOutputSize s t N Ω =
      (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / (t : F) ^ 2 :=
  rfl

theorem polyDotComplexity_def (s t N : ℕ) (Ω : F) :
    polyDotComplexity s t N Ω =
      (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 3 / ((s : F) * (t : F) ^ 2) :=
  rfl

theorem polyDotEncTime_def (s t N : ℕ) (Ω μEnc : F) :
    polyDotEncTime s t N Ω μEnc =
      (polyDotCriticalTasks s t : F) * Ω * (N : F) ^ 2 / μEnc :=
  rfl

theorem polyDotDecTime_def (s t N : ℕ) (μDec : F) :
    polyDotDecTime s t N μDec =
      ((N : F) ^ 2 * (polyDotCriticalTasks s t : F) + (polyDotCriticalTasks s t : F) ^ 3) /
        μDec :=
  rfl

theorem polyDotInputSize_eq [CharZero F] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (N : ℕ) (Ω : F) :
    polyDotInputSize s t N Ω =
      2 * (t : F) * (2 * (s : F) - 1) * Ω * (N : F) ^ 2 / (s : F) := by
  have hs0 : (s : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have ht0 : (t : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [polyDotInputSize, polyDotCriticalTasks_cast hs]
  field_simp

theorem polyDotOutputSize_eq [CharZero F] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (N : ℕ) (Ω : F) :
    polyDotOutputSize s t N Ω = (2 * (s : F) - 1) * Ω * (N : F) ^ 2 := by
  have ht0 : (t : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [polyDotOutputSize, polyDotCriticalTasks_cast hs]
  field_simp

theorem polyDotComplexity_eq [CharZero F] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (N : ℕ) (Ω : F) :
    polyDotComplexity s t N Ω = (2 * (s : F) - 1) * Ω * (N : F) ^ 3 / (s : F) := by
  have hs0 : (s : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have ht0 : (t : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [polyDotComplexity, polyDotCriticalTasks_cast hs]
  field_simp

section OrderedField

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem polyDotInputSize_pos {s t N : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N)
    {Ω : F} (hΩ : 0 < Ω) : 0 < polyDotInputSize s t N Ω := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotInputSize
  positivity

theorem polyDotOutputSize_pos {s t N : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N)
    {Ω : F} (hΩ : 0 < Ω) : 0 < polyDotOutputSize s t N Ω := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotOutputSize
  positivity

theorem polyDotComplexity_pos {s t N : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N)
    {Ω : F} (hΩ : 0 < Ω) : 0 < polyDotComplexity s t N Ω := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotComplexity
  positivity

theorem polyDotEncTime_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {N : ℕ} (hN : 0 < N)
    {Ω μEnc : F} (hΩ : 0 < Ω) (hμ : 0 < μEnc) :
    0 < polyDotEncTime s t N Ω μEnc := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotEncTime
  positivity

theorem polyDotDecTime_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (N : ℕ)
    {μDec : F} (hμ : 0 < μDec) :
    0 < polyDotDecTime s t N μDec := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotDecTime
  positivity

end OrderedField

end FieldParameters

/-- Output communication size per job `I_out = K * N^2 / t^2` with task purging. -/
def polyDotOutputSizePurged (F : Type*) [Field F] (s t N : ℕ) : F :=
  (polyDotCriticalTasks s t : F) * (N : F) ^ 2 / (t : F) ^ 2

theorem polyDotOutputSizePurged_def (F : Type*) [Field F] (s t N : ℕ) :
    polyDotOutputSizePurged F s t N =
      (polyDotCriticalTasks s t : F) * (N : F) ^ 2 / (t : F) ^ 2 :=
  rfl

theorem polyDotOutputSizePurged_eq (F : Type*) [Field F] [CharZero F] {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (N : ℕ) :
    polyDotOutputSizePurged F s t N = (2 * (s : F) - 1) * (N : F) ^ 2 := by
  have ht0 : (t : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [polyDotOutputSizePurged, polyDotCriticalTasks_cast hs]
  field_simp

theorem polyDotOutputSizePurged_pos (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {s t N : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N) :
    0 < polyDotOutputSizePurged F s t N := by
  have hK : 0 < polyDotCriticalTasks s t := polyDotCriticalTasks_pos hs ht
  unfold polyDotOutputSizePurged
  positivity

end PolyDotParameters

/-! ### Lagrange Interpolation Decoding over Any Field -/

section LagrangeDecoding

variable {F : Type*} [Field F]

/-- Entrywise Lagrange interpolation of matrix evaluations on `S : Finset ι` at nodes `x : ι → F`.
-/
noncomputable def lagrangeInterpolateMatrix {ι d₁ d₃ : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → F) (Y : ι → Matrix d₁ d₃ F) : Matrix d₁ d₃ F[X] :=
  Matrix.of fun r c => Lagrange.interpolate S x (fun idx => Y idx r c)

theorem lagrangeInterpolateMatrix_def {ι d₁ d₃ : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → F) (Y : ι → Matrix d₁ d₃ F) :
    lagrangeInterpolateMatrix S x Y =
      Matrix.of (fun r c => Lagrange.interpolate S x (fun idx => Y idx r c)) :=
  rfl

@[simp, grind =]
theorem lagrangeInterpolateMatrix_apply {ι d₁ d₃ : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → F) (Y : ι → Matrix d₁ d₃ F) (r : d₁) (c : d₃) :
    lagrangeInterpolateMatrix S x Y r c = Lagrange.interpolate S x (fun idx => Y idx r c) :=
  rfl

/-- Decode `polyDotC` from any `K = polyDotCriticalTasks s t` distinct worker nodes in `S`. -/
theorem lagrangeInterpolateMatrix_polyDotC_on {ι : Type*} [DecidableEq ι] {d₁ d₂ d₃ : ℕ}
    (s t : ℕ) (S : Finset ι) (hcard : S.card = polyDotCriticalTasks s t)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) F)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) F)
    (x : ι → F) (hx : Set.InjOn x S) :
    lagrangeInterpolateMatrix S x
        (fun idx => evalMatrixPoly (polyDotA s t A) (x idx) *
          evalMatrixPoly (polyDotB s t B) (x idx)) =
      polyDotC s t A B := by
  refine Matrix.ext fun r c => ?_
  rw [lagrangeInterpolateMatrix_apply]
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ hx ?_ ?_
  · rw [hcard]
    exact polyDotC_degree_lt s t A B r c
  · intro idx _
    rw [← evalMatrixPoly_apply, ← evalMatrixPoly_polyDotC]

/-- Lagrange interpolant reconstructed by the fusion node from `K = t^2 * (2 * s - 1)` task
outputs. -/
noncomputable def polyDotLagrangeDecode {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F) :
    Matrix (Fin d₁) (Fin d₃) F[X] :=
  lagrangeInterpolateMatrix Finset.univ x Y

theorem polyDotLagrangeDecode_def {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F) :
    polyDotLagrangeDecode s t x Y = lagrangeInterpolateMatrix Finset.univ x Y :=
  rfl

/-- Decode block `(i, l)` of the product matrix from `K` worker responses at nodes `x`. -/
noncomputable def polyDotDecodeBlock {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F)
    (i l : Fin t) : Matrix (Fin d₁) (Fin d₃) F :=
  coeffMatrixPoly (polyDotLagrangeDecode s t x Y) (polyDotTargetExp s t i l)

theorem polyDotDecodeBlock_def {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F)
    (i l : Fin t) :
    polyDotDecodeBlock s t x Y i l =
      coeffMatrixPoly (polyDotLagrangeDecode s t x Y) (polyDotTargetExp s t i l) :=
  rfl

/-- Reassemble the full `(t * d₁) × (t * d₃)` product matrix decoded from `K` worker responses. -/
noncomputable def polyDotDecode {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F) :
    Matrix (Fin (t * d₁)) (Fin (t * d₃)) F :=
  assembleBlockMatrix (polyDotDecodeBlock s t x Y)

theorem polyDotDecode_def {d₁ d₃ : ℕ} (s t : ℕ)
    (x : Fin (polyDotCriticalTasks s t) → F)
    (Y : Fin (polyDotCriticalTasks s t) → Matrix (Fin d₁) (Fin d₃) F) :
    polyDotDecode s t x Y = assembleBlockMatrix (polyDotDecodeBlock s t x Y) :=
  rfl

/-- Exact reconstruction of `polyDotC` by entrywise Lagrange interpolation over `K = t^2 * (2 * s
- 1)` distinct worker evaluation points `x : Fin K → F`. -/
theorem polyDotLagrangeDecode_eq_polyDotC {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) F)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) F)
    (x : Fin (polyDotCriticalTasks s t) → F) (hx : Function.Injective x) :
    polyDotLagrangeDecode s t x
        (fun idx => evalMatrixPoly (polyDotA s t A) (x idx) *
          evalMatrixPoly (polyDotB s t B) (x idx)) =
      polyDotC s t A B :=
  lagrangeInterpolateMatrix_polyDotC_on s t Finset.univ (Finset.card_fin _) A B x hx.injOn

/-- Exact block `(i, l)` recovery of `∑ k : Fin s, A i k * B k l` from `K` worker responses via
Lagrange interpolation. -/
theorem polyDotDecodeBlock_eq {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) F)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) F)
    (x : Fin (polyDotCriticalTasks s t) → F) (hx : Function.Injective x)
    (i l : Fin t) :
    polyDotDecodeBlock s t x
        (fun idx => evalMatrixPoly (polyDotA s t A) (x idx) *
          evalMatrixPoly (polyDotB s t B) (x idx)) i l =
      ∑ k : Fin s, A i k * B k l := by
  rw [polyDotDecodeBlock, polyDotLagrangeDecode_eq_polyDotC s t A B x hx,
    coeffMatrixPoly_polyDotC_target]

/-- Exact recovery of the full assembled matrix product `assembleBlockMatrix A *
assembleBlockMatrix B` from `K = t^2 * (2 * s - 1)` worker matrix evaluations. -/
theorem polyDotDecode_eq_mul {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) F)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) F)
    (x : Fin (polyDotCriticalTasks s t) → F) (hx : Function.Injective x) :
    polyDotDecode s t x
        (fun idx => evalMatrixPoly (polyDotA s t A) (x idx) *
          evalMatrixPoly (polyDotB s t B) (x idx)) =
      assembleBlockMatrix A * assembleBlockMatrix B := by
  rw [polyDotDecode, assembleBlockMatrix_mul]
  congr 1
  ext i l r c
  exact congrArg (fun M => M r c) (polyDotDecodeBlock_eq s t A B x hx i l)

/-- Exact recovery of the full matrix product from any `K`-element subset `S` of distinct worker
evaluation points (straggler-tolerant decoding). -/
theorem polyDotDecode_on_eq_mul {ι : Type*} [DecidableEq ι] {d₁ d₂ d₃ : ℕ}
    (s t : ℕ) (S : Finset ι) (hcard : S.card = polyDotCriticalTasks s t)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) F)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) F)
    (x : ι → F) (hx : Set.InjOn x S) :
    assembleBlockMatrix (fun i l => coeffMatrixPoly
        (lagrangeInterpolateMatrix S x
          (fun idx => evalMatrixPoly (polyDotA s t A) (x idx) *
            evalMatrixPoly (polyDotB s t B) (x idx)))
        (polyDotTargetExp s t i l)) =
      assembleBlockMatrix A * assembleBlockMatrix B := by
  rw [lagrangeInterpolateMatrix_polyDotC_on s t S hcard A B x hx, assembleBlockMatrix_mul]
  congr 1
  ext i l r c
  exact congrArg (fun M => M r c) (coeffMatrixPoly_polyDotC_target s t A B i l)

/-- Degree bound phrased directly in terms of `polyDotCriticalTasks s t`. -/
theorem polyDotC_degree_lt_criticalTasks {R : Type*} [CommRing R] {d₁ d₂ d₃ : ℕ} (s t : ℕ)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    (polyDotC s t A B r c).degree < (polyDotCriticalTasks s t : WithBot ℕ) :=
  polyDotC_degree_lt s t A B r c

/-- `natDegree` bound phrased directly in terms of `polyDotCriticalTasks s t`. -/
theorem polyDotC_natDegree_lt_criticalTasks {R : Type*} [CommRing R] {d₁ d₂ d₃ : ℕ}
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (A : Fin t → Fin s → Matrix (Fin d₁) (Fin d₂) R)
    (B : Fin s → Fin t → Matrix (Fin d₂) (Fin d₃) R)
    (r : Fin d₁) (c : Fin d₃) :
    (polyDotC s t A B r c).natDegree < polyDotCriticalTasks s t :=
  polyDotC_natDegree_lt hs ht A B r c

/-- Partition an `N × N` matrix into an `m × n` grid of `d₁ × d₂` blocks when `m * d₁ = N` and
`n * d₂ = N`. -/
def splitSquareMatrix {R : Type*} {m n d₁ d₂ N : ℕ}
    (hm : m * d₁ = N) (hn : n * d₂ = N) (M : Matrix (Fin N) (Fin N) R) :
    Fin m → Fin n → Matrix (Fin d₁) (Fin d₂) R :=
  extractBlock (M.submatrix (finCongr hm) (finCongr hn))

theorem splitSquareMatrix_def {R : Type*} {m n d₁ d₂ N : ℕ}
    (hm : m * d₁ = N) (hn : n * d₂ = N) (M : Matrix (Fin N) (Fin N) R) :
    splitSquareMatrix hm hn M =
      extractBlock (M.submatrix (finCongr hm) (finCongr hn)) :=
  rfl

/-- Exact PolyDot recovery of an `N × N` matrix product `A * B` after partitioning `A` into
`t × s` blocks of size `d₁ × d₂` and `B` into `s × t` blocks of size `d₂ × d₁`. -/
theorem polyDotDecode_square_eq_mul {s t d₁ d₂ N : ℕ}
    (ht : t * d₁ = N) (hs : s * d₂ = N)
    (A B : Matrix (Fin N) (Fin N) F)
    (x : Fin (polyDotCriticalTasks s t) → F) (hx : Function.Injective x) :
    (polyDotDecode s t x
        (fun idx =>
          evalMatrixPoly (polyDotA s t (splitSquareMatrix ht hs A)) (x idx) *
            evalMatrixPoly (polyDotB s t (splitSquareMatrix hs ht B)) (x idx))).submatrix
        (finCongr ht.symm) (finCongr ht.symm) =
      A * B := by
  rw [polyDotDecode_eq_mul]
  · simp only [splitSquareMatrix, assembleBlockMatrix_extractBlock]
    ext p q
    have hp : finCongr ht (finCongr ht.symm p) = p := Fin.ext rfl
    have hq : finCongr ht (finCongr ht.symm q) = q := Fin.ext rfl
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, hp, hq]
    exact Equiv.sum_comp (finCongr hs) (fun k => A p k * B k q)
  · exact hx

end LagrangeDecoding

/-! ### Compiled-Source Discrepancy Witness for Appendix A -/

section Line793Discrepancy

/-- Integer exponent `t * (2 * s - 1) * (l - 1) + t * (s - 1) + i - 1` stated in Appendix A of
the source preprint for `i, l ∈ {0, ..., t - 1}`. -/
def polyDotLine793IntExp (s t i l : ℕ) : ℤ :=
  (t : ℤ) * (2 * (s : ℤ) - 1) * ((l : ℤ) - 1) + (t : ℤ) * ((s : ℤ) - 1) + (i : ℤ) - 1

theorem polyDotLine793IntExp_def (s t i l : ℕ) :
    polyDotLine793IntExp s t i l =
      (t : ℤ) * (2 * (s : ℤ) - 1) * ((l : ℤ) - 1) + (t : ℤ) * ((s : ℤ) - 1) + (i : ℤ) - 1 :=
  rfl

/-- At `i = 0, l = 0`, the integer exponent of Appendix A is strictly negative for all `1 ≤ s`
and `1 ≤ t`, and specifically equals `-5` when `s = 2, t = 2`. -/
theorem polyDotLine793IntExp_neg_at_zero {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    polyDotLine793IntExp s t 0 0 < 0 := by
  have hval : polyDotLine793IntExp s t 0 0 = -((t : ℤ) * (s : ℤ) + 1) := by
    simp [polyDotLine793IntExp]
    ring
  rw [hval]
  have hts : (1 : ℤ) ≤ (t : ℤ) * (s : ℤ) := by
    have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  omega

theorem polyDotLine793IntExp_two_two_zero_zero :
    polyDotLine793IntExp 2 2 0 0 = -5 ∧ polyDotLine793IntExp 2 2 0 0 < 0 := by
  refine ⟨?_, polyDotLine793IntExp_neg_at_zero (by decide) (by decide)⟩
  norm_num [polyDotLine793IntExp]

private def witnessA : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℚ
  | 0, 0 => Matrix.of (fun _ _ => 1)
  | 0, 1 => Matrix.of (fun _ _ => 0)
  | 1, 0 => Matrix.of (fun _ _ => 0)
  | 1, 1 => Matrix.of (fun _ _ => 1)

private def witnessB : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℚ
  | 0, 0 => Matrix.of (fun _ _ => 1)
  | 0, 1 => Matrix.of (fun _ _ => 0)
  | 1, 0 => Matrix.of (fun _ _ => 0)
  | 1, 1 => Matrix.of (fun _ _ => 2)

/-- Concrete `ℚ` counterexample with `s = 2, t = 2` and `1 × 1` blocks showing that at
`(i, l) = (1, 1)`, the shifted Appendix A exponent evaluates to `2`, extracting block `(0, 0)`
(`1`) rather than block `(1, 1)` (`2`), whereas the unshifted exponent `9` recovers block `(1, 1)`.
-/
theorem polyDotLine793_mismatch_witness :
    ∃ (A : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℚ)
      (B : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℚ),
      polyDotLine793IntExp 2 2 1 1 = 2 ∧
      (polyDotC 2 2 A B 0 0).coeff 2 = 1 ∧
      (∑ k : Fin 2, A 1 k * B k 1) 0 0 = 2 ∧
      coeffMatrixPoly (polyDotC 2 2 A B) 2 ≠ ∑ k : Fin 2, A 1 k * B k 1 ∧
      polyDotTargetExp 2 2 1 1 = 9 ∧
      coeffMatrixPoly (polyDotC 2 2 A B) 9 = ∑ k : Fin 2, A 1 k * B k 1 := by
  refine ⟨witnessA, witnessB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [polyDotLine793IntExp]
  · have htarget2 : polyDotTargetExp 2 2 0 0 = 2 := by norm_num [polyDotTargetExp]
    have hcoeff2 := polyDotC_coeff_target (R := ℚ) 2 2 witnessA witnessB 0 0 0 0
    rw [htarget2] at hcoeff2
    rw [hcoeff2]
    norm_num [witnessA, witnessB, Matrix.sum_apply, Matrix.mul_apply]
  · norm_num [witnessA, witnessB, Matrix.sum_apply, Matrix.mul_apply]
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    have htarget2 : polyDotTargetExp 2 2 0 0 = 2 := by norm_num [polyDotTargetExp]
    have hcoeff2 := polyDotC_coeff_target (R := ℚ) 2 2 witnessA witnessB 0 0 0 0
    rw [htarget2] at hcoeff2
    simp only [coeffMatrixPoly_apply] at h00
    rw [hcoeff2] at h00
    norm_num [witnessA, witnessB, Matrix.sum_apply, Matrix.mul_apply] at h00
  · norm_num [polyDotTargetExp]
  · have htarget9 : polyDotTargetExp 2 2 1 1 = 9 := by norm_num [polyDotTargetExp]
    simpa [htarget9] using
      coeffMatrixPoly_polyDotC_target (R := ℚ) 2 2 witnessA witnessB 1 1

end Line793Discrepancy

end Papers.arxiv_2103_01921
