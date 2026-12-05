module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tubal Matrices: Core Definitions

Core definitions for tubal scalars, real-preserving and doubly real-preserving transformations,
tubal vectors, tubal matrices, s-diagonal tubal matrices, T-SVD singular tubal matrices,
tubal rank, B-rank, and tail energies from Qi and Luo (`arXiv:2105.00793`).

## Main declarations

- `IsRealPreserving`, `IsDoublyRealPreserving`, `IsDoublyRealPreservingUnitary`: transform
  properties for invertible matrices `L : Matrix (Fin p) (Fin p) ℂ`.
- `tubalMul`, `tubalOne`, `tubalNorm`, `tubalTranspose`, `IsSymmetricTubal`, `IsPsdTubal`:
  operations and predicates on tubal scalars `Fin p → ℝ`.
- `TubalVec`, `TubalMatrix`, `tubalMatMul`, `tubalMatTranspose`, `IsOrthogonalTubalMatrix`,
  `IsSDiagTubalMatrix`: tubal vector and tubal matrix operations.
- `sliceTransform`, `bldgTransform`, `tsvdSingularTubal`, `tSingularValue`, `tubalRank`,
  `tubalTailEnergy`, `bSingularValue`, `bRank`, `bTailEnergy`: transform-domain representations,
  T-SVD singular values, tubal rank, B-rank, and tail energies.

## Source correspondence

Definitions follow Sections 2.1–2.5 and 3.1–3.3 of `main.tex`
(`arXiv:2105.00793`).

## Formalization notes

See `Papers/arxiv_2105_00793/README.md` (`## Formalization Notes`) for notes on hypothesis
refinements in Propositions 2.2 and 2.6 (`p2.4a`) and Theorem 3.6 (`t3.5`).
-/

@[expose] public section

namespace Papers.arxiv_2105_00793

open scoped ComplexOrder Matrix.Norms.Frobenius

/-- Embed a real `p`-vector into `Fin p → ℂ`. -/
def ofRealVec {p : ℕ} (a : Fin p → ℝ) : Fin p → ℂ :=
  fun k ↦ (a k : ℂ)

/-- Entrywise real part of a complex `p`-vector. -/
def reVec {p : ℕ} (v : Fin p → ℂ) : Fin p → ℝ :=
  fun k ↦ (v k).re

/-- Predicate asserting that every entry of a complex `p`-vector has zero imaginary part. -/
def IsRealVec {p : ℕ} (v : Fin p → ℂ) : Prop :=
  ∀ k : Fin p, (v k).im = 0

/-- Forward linear transform `φ_L(a) = L a` on tubal scalars `a : Fin p → ℝ`. -/
def phiMap {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) : Fin p → ℂ :=
  L.mulVec (ofRealVec a)

/-- Complex inverse transform `L⁻¹ c` on `c : Fin p → ℂ`. -/
noncomputable def phiInvComplex {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) :
    Fin p → ℂ :=
  L⁻¹.mulVec c

/-- Real-valued inverse transform `Re(L⁻¹ c)` on `c : Fin p → ℂ`. -/
noncomputable def phiInvMap {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) : Fin p → ℝ :=
  reVec (phiInvComplex L c)

/-- Componentwise (Hadamard) product of complex `p`-vectors. -/
def hadamardVec {p : ℕ} (u v : Fin p → ℂ) : Fin p → ℂ :=
  fun k ↦ u k * v k

/-- Complex tubal product `L⁻¹ ((L a) ∘ (L b))` prior to taking real parts. -/
noncomputable def tubalMulComplex {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) :
    Fin p → ℂ :=
  phiInvComplex L (hadamardVec (phiMap L a) (phiMap L b))

/-- Tubal scalar product `a ⊙_L b = φ_L⁻¹(φ_L(a) ∘ φ_L(b))` on `Fin p → ℝ`. -/
noncomputable def tubalMul {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) : Fin p → ℝ :=
  reVec (tubalMulComplex L a b)

/-- A matrix `L : Matrix (Fin p) (Fin p) ℂ` is real-preserving if `L` is invertible and
`a ⊙_L b` stays real for all `a, b : Fin p → ℝ`. -/
def IsRealPreserving {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) : Prop :=
  IsUnit L ∧ ∀ a b : Fin p → ℝ, IsRealVec (tubalMulComplex L a b)

/-- The unnormalized `p × p` Discrete Fourier Transform matrix `F_{ij} = exp(-2π i j / p)`. -/
noncomputable def unnormDftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p ↦
    Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (p : ℂ))

/-- The normalized `p × p` Discrete Fourier Transform matrix `p⁻¹/² F`. -/
noncomputable def normDftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.dftMatrix p

/-- Unit tubal scalar `e_L = φ_L⁻¹(1)`. -/
noncomputable def tubalOne {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) : Fin p → ℝ :=
  phiInvMap L (fun _ ↦ 1)

/-- Euclidean modulus `|a| = √(∑ k, a(k)²)` of a tubal scalar `a : Fin p → ℝ`. -/
noncomputable def tubalNorm {p : ℕ} (a : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin p, a k ^ 2)

/-- Entrywise complex conjugation on `Fin p → ℂ`. -/
def conjVec {p : ℕ} (v : Fin p → ℂ) : Fin p → ℂ :=
  fun k ↦ star (v k)

/-- Complex conjugation transform `L⁻¹ (conj (L a))` prior to taking real parts. -/
noncomputable def psiComplex {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) : Fin p → ℂ :=
  phiInvComplex L (conjVec (phiMap L a))

/-- Transpose `aᵀ = ψ_L(a) = φ_L⁻¹(conj(φ_L(a)))` of a tubal scalar `a : Fin p → ℝ`. -/
noncomputable def tubalTranspose {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) :
    Fin p → ℝ :=
  reVec (psiComplex L a)

/-- A matrix `L : Matrix (Fin p) (Fin p) ℂ` is doubly real-preserving if it is real-preserving
and `ψ_L(a)` stays real for all `a : Fin p → ℝ`. -/
def IsDoublyRealPreserving {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) : Prop :=
  IsRealPreserving L ∧ ∀ a : Fin p → ℝ, IsRealVec (psiComplex L a)

/-- A tubal scalar `a : Fin p → ℝ` is symmetric under `L` if `aᵀ = a`. -/
def IsSymmetricTubal {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) : Prop :=
  tubalTranspose L a = a

/-- A tubal scalar `a : Fin p → ℝ` is positive semi-definite under `L` if it is symmetric and
`Re(φ_L(a)(k)) ≥ 0` for all `k : Fin p`. -/
def IsPsdTubal {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) : Prop :=
  IsSymmetricTubal L a ∧ ∀ k : Fin p, 0 ≤ (phiMap L a k).re

/-- An `n`-dimensional column tubal vector with `p`-dimensional tubal scalar entries. -/
abbrev TubalVec (p n : ℕ) :=
  Fin n → Fin p → ℝ

/-- Tubal inner product `Xᵀ *_L Y = ∑ i, x_iᵀ ⊙_L y_i` of two tubal vectors. -/
noncomputable def tubalVecInner {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (X Y : TubalVec p n) :
    Fin p → ℝ :=
  fun k ↦ ∑ i : Fin n, tubalMul L (tubalTranspose L (X i)) (Y i) k

/-- A tubal vector `X` is normalized if `Xᵀ *_L X = e_L`. -/
def IsNormalizedTubalVec {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (X : TubalVec p n) : Prop :=
  tubalVecInner L X X = tubalOne L

/-- Two tubal vectors `X` and `Y` are orthogonal if `Xᵀ *_L Y = 0`. -/
def IsOrthogonalTubalVec {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (X Y : TubalVec p n) : Prop :=
  tubalVecInner L X Y = 0

/-- Unfold an `n`-dimensional tubal vector in `𝕂_p^n` into a vector indexed by `Fin p × Fin n`. -/
def unfoldTubalVec {p n : ℕ} (X : TubalVec p n) : Fin p × Fin n → ℝ :=
  fun ij ↦ X ij.2 ij.1

/-- Fold a vector indexed by `Fin p × Fin n` back into an `n`-dimensional tubal vector. -/
def foldTubalVec {p n : ℕ} (x : Fin p × Fin n → ℝ) : TubalVec p n :=
  fun i k ↦ x (k, i)

/-- An `m × n` tubal matrix with `p`-dimensional tubal scalar entries. -/
abbrev TubalMatrix (p m n : ℕ) :=
  Matrix (Fin m) (Fin n) (Fin p → ℝ)

/-- Multiplication `A *_L X` of an `m × n` tubal matrix by an `n`-dimensional tubal vector. -/
noncomputable def tubalMatMulVec {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n)
    (X : TubalVec p n) : TubalVec p m :=
  fun i k ↦ ∑ j : Fin n, tubalMul L (A i j) (X j) k

/-- Multiplication `A *_L B` of `m × s` and `s × n` tubal matrices. -/
noncomputable def tubalMatMul {p m s n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m s)
    (B : TubalMatrix p s n) : TubalMatrix p m n :=
  Matrix.of fun i j k ↦ ∑ l : Fin s, tubalMul L (A i l) (B l j) k

/-- A tubal matrix is diagonal if all off-diagonal tubal entries vanish. -/
def IsDiagTubalMatrix {p m n : ℕ} (A : TubalMatrix p m n) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → A i j = 0

/-- Construct an `m × n` diagonal tubal matrix from `min m n` diagonal tubal scalars. -/
def diagTubalMatrix {p m n : ℕ} (d : Fin (min m n) → Fin p → ℝ) : TubalMatrix p m n :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then
      if hi : (i : ℕ) < min m n then d ⟨i, hi⟩ else 0
    else 0

/-- The `n × n` identity tubal matrix `I_n(L)` with `e_L` on the diagonal. -/
noncomputable def eyeTubalMatrix {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) : TubalMatrix p n n :=
  Matrix.of fun i j ↦ if i = j then tubalOne L else 0

/-- Transpose `Aᵀ` of an `m × n` tubal matrix, defined by `(Aᵀ)_{ij} = A_{ji}ᵀ`. -/
noncomputable def tubalMatTranspose {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) : TubalMatrix p n m :=
  Matrix.of fun i j ↦ tubalTranspose L (A j i)

/-- An `n × n` tubal matrix `A` is orthogonal if `A *_L Aᵀ = I_n` and `Aᵀ *_L A = I_n`. -/
def IsOrthogonalTubalMatrix {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p n n) : Prop :=
  tubalMatMul L A (tubalMatTranspose L A) = eyeTubalMatrix L ∧
    tubalMatMul L (tubalMatTranspose L A) A = eyeTubalMatrix L

/-- An `n × n` tubal matrix `A` is symmetric if `Aᵀ = A`. -/
def IsSymmetricTubalMatrix {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p n n) : Prop :=
  tubalMatTranspose L A = A

/-- Helper extracting the `i`-th diagonal entry of an `m × n` tubal matrix
for `i : Fin (min m n)`. -/
def tubalDiagEntry {p m n : ℕ} (A : TubalMatrix p m n) (i : Fin (min m n)) : Fin p → ℝ :=
  A ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
    ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩

/-- An `m × n` tubal matrix `S` is s-diagonal under `L` if it is diagonal, its diagonal entries
are symmetric and positive semi-definite, and `Re(φ_L(s_{ii})(k))` is nonincreasing in `i`. -/
def IsSDiagTubalMatrix {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (S : TubalMatrix p m n) : Prop :=
  IsDiagTubalMatrix S ∧
    (∀ i : Fin (min m n), IsSymmetricTubal L (tubalDiagEntry S i)) ∧
    (∀ i : Fin (min m n), IsPsdTubal L (tubalDiagEntry S i)) ∧
    (∀ i j : Fin (min m n), i ≤ j → ∀ k : Fin p,
      (phiMap L (tubalDiagEntry S j) k).re ≤ (phiMap L (tubalDiagEntry S i) k).re)

/-- The `k`-th transform-domain frontal slice `Φ_L(A)(k) = (φ_L(a_{ij})(k)) ∈ ℂ^{m × n}`. -/
def sliceTransform {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n)
    (k : Fin p) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ phiMap L (A i j) k

/-- The block-diagonal matrix `Bldg(Φ_L(A)) = diag(Φ_L(A)(0), ..., Φ_L(A)(p - 1))`. -/
def bldgTransform {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n) :
    Matrix (Fin m × Fin p) (Fin n × Fin p) ℂ :=
  Matrix.blockDiagonal (sliceTransform L A)

/-- Frobenius norm `‖A‖_F = √(∑ i, ∑ j, |a_{ij}|²)` of a tubal matrix `A`. -/
noncomputable def tubalFrobNorm {p m n : ℕ} (A : TubalMatrix p m n) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, tubalNorm (A i j) ^ 2)

/-- Two `m × n` tubal matrices `A` and `B` are orthogonally equivalent if `A = Y *_L B *_L Zᵀ`
for orthogonal tubal matrices `Y` and `Z`. -/
def AreOrthogonallyEquiv {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A B : TubalMatrix p m n) : Prop :=
  ∃ (Y : TubalMatrix p m m) (Z : TubalMatrix p n n),
    IsOrthogonalTubalMatrix L Y ∧ IsOrthogonalTubalMatrix L Z ∧
      A = tubalMatMul L (tubalMatMul L Y B) (tubalMatTranspose L Z)

/-- A matrix `L : Matrix (Fin p) (Fin p) ℂ` is a doubly real-preserving unitary transformation
if it is both doubly real-preserving and unitary. -/
def IsDoublyRealPreservingUnitary {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) : Prop :=
  IsDoublyRealPreserving L ∧ L ∈ Matrix.unitaryGroup (Fin p) ℂ

/-- Canonical s-diagonal factor `G(A)` obtained from the sorted slice singular values of `A`. -/
noncomputable def tsvdSingularTubal {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) : TubalMatrix p m n :=
  diagTubalMatrix fun l ↦
    phiInvMap L fun k ↦ ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (l : ℕ) : ℂ)

/-- The `i`-th T-singular value `σ_i = |s_{ii}|` of `A` where `S = G(A)`. -/
noncomputable def tSingularValue {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (i : Fin (min m n)) : ℝ :=
  tubalNorm (tubalDiagEntry (tsvdSingularTubal L A) i)

/-- The tubal rank `Rank_t(A)`, equal to the number of nonzero T-singular values of `A`. -/
noncomputable def tubalRank {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) : ℕ :=
  (Finset.univ.filter fun i : Fin (min m n) ↦ tSingularValue L A i ≠ 0).card

/-- The `i`-th tubal tail energy `τ_i = √(∑_{j ≥ i} σ_j²)` (0-indexed cutoff `i`). -/
noncomputable def tubalTailEnergy {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (i : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ i ≤ (j : ℕ)),
    tSingularValue L A j ^ 2)

/-- The `j`-th B-singular value `μ_j` of `A` (0-indexed), equal to the `j`-th singular value of
`Bldg(Φ_L(A))`. -/
noncomputable def bSingularValue {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (j : ℕ) : ℝ :=
  (Matrix.toEuclideanLin (bldgTransform L A)).singularValues j

/-- The B-rank `Rank_b(A)` of `A`, equal to `rank(Bldg(Φ_L(A)))`. -/
noncomputable def bRank {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n) : ℕ :=
  (bldgTransform L A).rank

/-- The `j`-th B-tail energy `ν_j = √(∑_{l ≥ j} μ_l²)` (0-indexed cutoff `j`). -/
noncomputable def bTailEnergy {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (j : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.univ.filter (fun l : Fin (p * min m n) ↦ j ≤ (l : ℕ)),
    bSingularValue L A l ^ 2)

@[simp]
theorem ofRealVec_apply {p : ℕ} (a : Fin p → ℝ) (k : Fin p) :
    ofRealVec a k = (a k : ℂ) := rfl

@[simp]
theorem reVec_apply {p : ℕ} (v : Fin p → ℂ) (k : Fin p) :
    reVec v k = (v k).re := rfl

@[simp]
theorem reVec_ofRealVec {p : ℕ} (a : Fin p → ℝ) :
    reVec (ofRealVec a) = a := by
  ext k; simp

theorem ofRealVec_reVec {p : ℕ} {v : Fin p → ℂ} (hv : IsRealVec v) :
    ofRealVec (reVec v) = v := by
  ext k
  exact Complex.ext rfl (hv k).symm

theorem isRealVec_ofRealVec {p : ℕ} (a : Fin p → ℝ) :
    IsRealVec (ofRealVec a) := by
  intro k; simp

theorem phiMap_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) :
    phiMap L a = L.mulVec (ofRealVec a) := rfl

@[simp]
theorem phiMap_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) (k : Fin p) :
    phiMap L a k = ∑ i : Fin p, L k i * (a i : ℂ) := by
  simp [phiMap, Matrix.mulVec, dotProduct]

theorem phiInvComplex_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) :
    phiInvComplex L c = L⁻¹.mulVec c := rfl

@[simp]
theorem phiInvComplex_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) (k : Fin p) :
    phiInvComplex L c k = ∑ j : Fin p, L⁻¹ k j * c j := by
  simp [phiInvComplex, Matrix.mulVec, dotProduct]

theorem phiInvMap_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) :
    phiInvMap L c = reVec (phiInvComplex L c) := rfl

@[simp]
theorem phiInvMap_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (c : Fin p → ℂ) (k : Fin p) :
    phiInvMap L c k = (∑ j : Fin p, L⁻¹ k j * c j).re := by
  simp [phiInvMap]

@[simp]
theorem hadamardVec_apply {p : ℕ} (u v : Fin p → ℂ) (k : Fin p) :
    hadamardVec u v k = u k * v k := rfl

theorem tubalMulComplex_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) :
    tubalMulComplex L a b = phiInvComplex L (hadamardVec (phiMap L a) (phiMap L b)) := rfl

@[simp]
theorem tubalMulComplex_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) (k : Fin p) :
    tubalMulComplex L a b k = ∑ j : Fin p, L⁻¹ k j * (phiMap L a j * phiMap L b j) := by
  simp [tubalMulComplex]

theorem tubalMul_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) :
    tubalMul L a b = reVec (tubalMulComplex L a b) := rfl

@[simp]
theorem tubalMul_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a b : Fin p → ℝ) (k : Fin p) :
    tubalMul L a b k = (tubalMulComplex L a b k).re := rfl

@[simp]
theorem conjVec_apply {p : ℕ} (v : Fin p → ℂ) (k : Fin p) :
    conjVec v k = star (v k) := rfl

theorem psiComplex_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) :
    psiComplex L a = phiInvComplex L (conjVec (phiMap L a)) := rfl

@[simp]
theorem psiComplex_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) (k : Fin p) :
    psiComplex L a k = ∑ j : Fin p, L⁻¹ k j * star (phiMap L a j) := by
  simp [psiComplex]

theorem tubalTranspose_def {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) :
    tubalTranspose L a = reVec (psiComplex L a) := rfl

@[simp]
theorem tubalTranspose_apply {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℝ) (k : Fin p) :
    tubalTranspose L a k = (psiComplex L a k).re := rfl

theorem tubalNorm_def {p : ℕ} (a : Fin p → ℝ) :
    tubalNorm a = Real.sqrt (∑ k : Fin p, a k ^ 2) := rfl

theorem tubalNorm_sq {p : ℕ} (a : Fin p → ℝ) :
    tubalNorm a ^ 2 = ∑ k : Fin p, a k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem tubalNorm_nonneg {p : ℕ} (a : Fin p → ℝ) : 0 ≤ tubalNorm a :=
  Real.sqrt_nonneg _

@[simp]
theorem tubalNorm_zero {p : ℕ} : tubalNorm (0 : Fin p → ℝ) = 0 := by
  simp [tubalNorm]

@[simp]
theorem tubalNorm_eq_zero {p : ℕ} (a : Fin p → ℝ) : tubalNorm a = 0 ↔ a = 0 := by
  rw [tubalNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

@[simp]
theorem unfoldTubalVec_apply {p n : ℕ} (X : TubalVec p n) (k : Fin p) (i : Fin n) :
    unfoldTubalVec X (k, i) = X i k := rfl

@[simp]
theorem foldTubalVec_apply {p n : ℕ} (x : Fin p × Fin n → ℝ) (i : Fin n) (k : Fin p) :
    foldTubalVec x i k = x (k, i) := rfl

@[simp]
theorem tubalMatMul_apply {p m s n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m s)
    (B : TubalMatrix p s n) (i : Fin m) (j : Fin n) (k : Fin p) :
    tubalMatMul L A B i j k = ∑ l : Fin s, tubalMul L (A i l) (B l j) k := rfl

@[simp]
theorem eyeTubalMatrix_apply {p n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (i j : Fin n) :
    eyeTubalMatrix L i j = if i = j then tubalOne L else 0 := rfl

@[simp]
theorem tubalMatTranspose_apply {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n)
    (i : Fin n) (j : Fin m) :
    tubalMatTranspose L A i j = tubalTranspose L (A j i) := rfl

@[simp]
theorem diagTubalMatrix_apply {p m n : ℕ} (d : Fin (min m n) → Fin p → ℝ) (i : Fin m) (j : Fin n) :
    diagTubalMatrix d i j =
      if (i : ℕ) = (j : ℕ) then
        if hi : (i : ℕ) < min m n then d ⟨i, hi⟩ else 0
      else 0 := rfl

@[simp]
theorem tubalDiagEntry_apply {p m n : ℕ} (A : TubalMatrix p m n) (i : Fin (min m n)) :
    tubalDiagEntry A i =
      A ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
        ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ := rfl

@[simp]
theorem sliceTransform_apply {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n)
    (k : Fin p) (i : Fin m) (j : Fin n) :
    sliceTransform L A k i j = phiMap L (A i j) k := rfl

theorem bldgTransform_def {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) (A : TubalMatrix p m n) :
    bldgTransform L A = Matrix.blockDiagonal (sliceTransform L A) := rfl

theorem tubalFrobNorm_def {p m n : ℕ} (A : TubalMatrix p m n) :
    tubalFrobNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, tubalNorm (A i j) ^ 2) := rfl

theorem tubalFrobNorm_sq {p m n : ℕ} (A : TubalMatrix p m n) :
    tubalFrobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, tubalNorm (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem tubalFrobNorm_nonneg {p m n : ℕ} (A : TubalMatrix p m n) : 0 ≤ tubalFrobNorm A :=
  Real.sqrt_nonneg _

end Papers.arxiv_2105_00793
