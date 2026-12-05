module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "An analogue of the relationship
   between SVD and pseudoinverse over double-complex matrices", arXiv:2105.10455,
   https://arxiv.org/abs/2105.10455. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Double-Complex Matrices, Families, Involutions, and Naive Double-Complex SVD

This module formalizes Sections 2, 3, and 4 of Ran Gutin,
*"An analogue of the relationship between SVD and pseudoinverse over double-complex matrices"*
(`arXiv:2105.10455`).

## Main definitions and results

- `DoubleNumber`, `DoubleComplex`: the algebras `SplitComplex ℝ` and `SplitComplex ℂ` of double
  numbers and double-complex numbers with split-imaginary unit $j = \omega$ satisfying $j^2 = 1$
  and conjugation $(w + z j)^* = w - z j$.
- `eIdem`, `eIdemStar`: the orthogonal idempotents $e = \frac{1+j}{2}$ and
  $e^* = \frac{1-j}{2}$.
- `doubleMatrix`, `fstMat`, `sndMat`: the representation
  $[A, B] = A \frac{1+j}{2} + B^T \frac{1-j}{2}$
  of matrices over `SplitComplex K` as pairs of matrices over $K$, together with the componentwise
  addition, twisted multiplication $[A, B][C, D] = [AC, DB]$, and conjugate-transpose
  $[A, B]^* = [B, A]$ identities.
- Section 2.3 matrix families:
  - Hermitian matrices: `M.IsHermitian ↔ M = [A, A]` (`isHermitian_doubleMatrix_iff`).
  - Unitary matrices: `IsDoubleUnitary M` ($M^* M = I$) characterized by $M = [A, A^{-1}]$
    (`isDoubleUnitary_doubleMatrix_iff`, `isDoubleUnitary_iff_exists_isUnit`).
  - Lower triangular (`IsDoubleLowerTriangular`), upper triangular (`IsDoubleUpperTriangular`),
    diagonal (`IsDoubleDiagonal`), and scalar/complex (`IsEmbeddedBaseMatrix`, characterized by
    $M = [A, A^T]$ in `isEmbeddedBaseMatrix_doubleMatrix_iff`).
- Section 3 role of involutions: the conjugate-transpose variant $[A, B]_{\mathrm{conj}} =
  A \frac{1+j}{2} + B^* \frac{1-j}{2}$ (`doubleMatrixConj`) satisfying the same three identities
  while identifying complex matrices with $[A, A^*]_{\mathrm{conj}}$, and the embeddings of
  complex symmetric ($A = A^T$) and complex orthogonal ($A^T A = I$) matrices into Hermitian and
  unitary double-complex matrices.
- Section 4 naive double-complex SVD:
  `IsNaiveDoubleSVD`, `doubleMatrix_eq_naive_svd_iff`, and its reduction to the simultaneous
  decompositions $A = P D Q^{-1}$, $B = Q D P^{-1}$ and eigendecompositions $A B = P D^2 P^{-1}$,
  $B A = Q D^2 Q^{-1}$.
-/

public section

namespace Papers.arxiv_2105_10455

open Matrix QuadraticAlgebra

/-! ### Section 2.1 & 2.2: Double numbers, double-complex numbers, and `[A, B]` matrices -/

/-- The algebra of double numbers (split-complex numbers) $\mathbb{R}[j]/(j^2 - 1)$
(Section 2.1). -/
abbrev DoubleNumber : Type := SplitComplex ℝ

/-- The algebra of double-complex numbers (tessarines) $\mathbb{C}[j]/(j^2 - 1)$
(Section 2.2). -/
abbrev DoubleComplex : Type := SplitComplex ℂ

section SplitUnit

variable {K : Type*} [Field K]

/-- The split-imaginary unit $j \in \mathrm{SplitComplex}\,K$ satisfying $j^2 = 1$. -/
def splitUnitJ : SplitComplex K := QuadraticAlgebra.omega

theorem splitUnitJ_def : (splitUnitJ : SplitComplex K) = QuadraticAlgebra.omega := by rfl

@[simp]
theorem splitUnitJ_re : (splitUnitJ : SplitComplex K).re = 0 := by rfl

@[simp]
theorem splitUnitJ_im : (splitUnitJ : SplitComplex K).im = 1 := by rfl

@[simp]
theorem splitUnitJ_sq : (splitUnitJ : SplitComplex K) ^ 2 = 1 :=
  SplitComplex.omega_sq

@[simp]
theorem splitUnitJ_mul_self : (splitUnitJ : SplitComplex K) * splitUnitJ = 1 :=
  SplitComplex.omega_mul_omega

@[simp]
theorem star_splitUnitJ : star (splitUnitJ : SplitComplex K) = -splitUnitJ := by
  ext <;> simp [splitUnitJ]

/-- The idempotent basis element $e = \frac{1 + j}{2} \in \mathrm{SplitComplex}\,K$
(Section 2.1). -/
def eIdem : SplitComplex K := ⟨1 / 2, 1 / 2⟩

/-- The conjugate idempotent basis element $e^* = \frac{1 - j}{2} \in \mathrm{SplitComplex}\,K$
(Section 2.1). -/
def eIdemStar : SplitComplex K := ⟨1 / 2, -1 / 2⟩

theorem eIdem_def : (eIdem : SplitComplex K) = ⟨1 / 2, 1 / 2⟩ := by rfl

theorem eIdemStar_def : (eIdemStar : SplitComplex K) = ⟨1 / 2, -1 / 2⟩ := by rfl

@[simp]
theorem star_eIdem : star (eIdem : SplitComplex K) = eIdemStar := by
  ext <;> simp [eIdem, eIdemStar, neg_div]

@[simp]
theorem star_eIdemStar : star (eIdemStar : SplitComplex K) = eIdem := by
  ext <;> simp [eIdem, eIdemStar, neg_div]

end SplitUnit

section DoubleMatrix

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {m n p : Type*}

theorem toNullCoordsFieldAlgEquiv_eIdem :
    SplitComplex.toNullCoordsFieldAlgEquiv (eIdem : SplitComplex K) = (0, 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext <;> dsimp [eIdem] <;> field_simp [h2] <;> ring

theorem toNullCoordsFieldAlgEquiv_eIdemStar :
    SplitComplex.toNullCoordsFieldAlgEquiv (eIdemStar : SplitComplex K) = (1, 0) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext <;> dsimp [eIdemStar] <;> field_simp [h2] <;> ring

@[simp]
theorem eIdem_mul_self : (eIdem : SplitComplex K) * eIdem = eIdem := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_mul, toNullCoordsFieldAlgEquiv_eIdem]
  ext <;> simp

@[simp]
theorem eIdem_sq : (eIdem : SplitComplex K) ^ 2 = eIdem := by
  rw [sq, eIdem_mul_self]

@[simp]
theorem eIdemStar_mul_self : (eIdemStar : SplitComplex K) * eIdemStar = eIdemStar := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_mul, toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp

@[simp]
theorem eIdemStar_sq : (eIdemStar : SplitComplex K) ^ 2 = eIdemStar := by
  rw [sq, eIdemStar_mul_self]

@[simp]
theorem eIdem_mul_eIdemStar : (eIdem : SplitComplex K) * eIdemStar = 0 := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_mul, map_zero, toNullCoordsFieldAlgEquiv_eIdem, toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp

@[simp]
theorem eIdemStar_mul_eIdem : (eIdemStar : SplitComplex K) * eIdem = 0 := by
  rw [mul_comm, eIdem_mul_eIdemStar]

@[simp]
theorem eIdem_add_eIdemStar : (eIdem : SplitComplex K) + eIdemStar = 1 := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [map_add, map_one, toNullCoordsFieldAlgEquiv_eIdem, toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp

/-- Componentwise multiplication in the $(e, e^*)$ basis (Section 2.1, L201):
$(a e + b e^*)(c e + d e^*) = (ac) e + (bd) e^*$. -/
theorem smul_eIdem_add_smul_eIdemStar_mul (a b c d : K) :
    (a • (eIdem : SplitComplex K) + b • eIdemStar) *
      (c • (eIdem : SplitComplex K) + d • eIdemStar) =
    (a * c) • (eIdem : SplitComplex K) + (b * d) • eIdemStar := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  simp only [map_mul, map_add, map_smul, toNullCoordsFieldAlgEquiv_eIdem,
    toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp

/-- Conjugation swaps the $(e, e^*)$ coefficients (Section 2.1, L206):
$(a e + b e^*)^* = b e + a e^*$. -/
theorem star_smul_eIdem_add_smul_eIdemStar (a b : K) :
    star (a • (eIdem : SplitComplex K) + b • eIdemStar) =
      b • (eIdem : SplitComplex K) + a • eIdemStar := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [SplitComplex.toNullCoordsFieldAlgEquiv_star]
  simp only [map_add, map_smul, toNullCoordsFieldAlgEquiv_eIdem,
    toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp

/-- The double / double-complex matrix $[A, B] = A \frac{1+j}{2} + B^T \frac{1-j}{2}$ associated to
$A \in M_{m \times n}(K)$ and $B \in M_{n \times m}(K)$ (Sections 2.1 and 2.2). -/
def doubleMatrix (A : Matrix m n K) (B : Matrix n m K) : Matrix m n (SplitComplex K) :=
  Matrix.of fun i k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (B k i, A i k)

theorem doubleMatrix_def (A : Matrix m n K) (B : Matrix n m K) :
    doubleMatrix A B =
      Matrix.of fun i k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (B k i, A i k) := by rfl

theorem doubleMatrix_apply (A : Matrix m n K) (B : Matrix n m K) (i : m) (k : n) :
    doubleMatrix A B i k = SplitComplex.toNullCoordsFieldAlgEquiv.symm (B k i, A i k) := by rfl

theorem toNullCoordsFieldAlgEquiv_doubleMatrix_apply
    (A : Matrix m n K) (B : Matrix n m K) (i : m) (k : n) :
    SplitComplex.toNullCoordsFieldAlgEquiv (doubleMatrix A B i k) = (B k i, A i k) :=
  SplitComplex.toNullCoordsFieldAlgEquiv.apply_symm_apply (B k i, A i k)

/-- Entrywise expansion $[A, B]_{ik} = A_{ik} e + (B^T)_{ik} e^*$ matching
$A \frac{1+j}{2} + B^T \frac{1-j}{2}$ (Sections 2.1 and 2.2). -/
theorem doubleMatrix_apply_eq_smul_eIdem_add (A : Matrix m n K) (B : Matrix n m K) (i : m) (k : n) :
    doubleMatrix A B i k =
      A i k • (eIdem : SplitComplex K) + Bᵀ i k • eIdemStar := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_add, map_smul, map_smul,
    toNullCoordsFieldAlgEquiv_eIdem, toNullCoordsFieldAlgEquiv_eIdemStar]
  ext <;> simp [transpose_apply]

/-- The first component matrix $A$ of a double / double-complex matrix $M = [A, B]$. -/
def fstMat (M : Matrix m n (SplitComplex K)) : Matrix m n K :=
  Matrix.of fun i k ↦ (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).2

/-- The second component matrix $B$ of a double / double-complex matrix $M = [A, B]$. -/
def sndMat (M : Matrix m n (SplitComplex K)) : Matrix n m K :=
  Matrix.of fun k i ↦ (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).1

theorem fstMat_def (M : Matrix m n (SplitComplex K)) :
    fstMat M = Matrix.of fun i k ↦ (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).2 := by rfl

theorem sndMat_def (M : Matrix m n (SplitComplex K)) :
    sndMat M = Matrix.of fun k i ↦ (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).1 := by rfl

@[simp]
theorem fstMat_apply (M : Matrix m n (SplitComplex K)) (i : m) (k : n) :
    fstMat M i k = (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).2 := by rfl

@[simp]
theorem sndMat_apply (M : Matrix m n (SplitComplex K)) (k : n) (i : m) :
    sndMat M k i = (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).1 := by rfl

@[simp]
theorem fstMat_doubleMatrix (A : Matrix m n K) (B : Matrix n m K) :
    fstMat (doubleMatrix A B) = A := by
  ext i k
  rw [fstMat_apply, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]

@[simp]
theorem sndMat_doubleMatrix (A : Matrix m n K) (B : Matrix n m K) :
    sndMat (doubleMatrix A B) = B := by
  ext k i
  rw [sndMat_apply, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]

private theorem matrix_ext_of_nullCoords {M N : Matrix m n (SplitComplex K)}
    (h : ∀ i k,
      SplitComplex.toNullCoordsFieldAlgEquiv (M i k) =
        SplitComplex.toNullCoordsFieldAlgEquiv (N i k)) :
    M = N :=
  Matrix.ext fun i k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.injective (h i k)

@[simp]
theorem doubleMatrix_fstMat_sndMat (M : Matrix m n (SplitComplex K)) :
    doubleMatrix (fstMat M) (sndMat M) = M := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, fstMat_apply, sndMat_apply, Prod.mk.eta]

/-- Every double / double-complex matrix can be written uniquely in the form $[A, B]$
(Section 2.2, L236). -/
@[simp]
theorem doubleMatrix_inj {A C : Matrix m n K} {B D : Matrix n m K} :
    doubleMatrix A B = doubleMatrix C D ↔ A = C ∧ B = D := by
  constructor
  · intro h
    exact ⟨by rw [← fstMat_doubleMatrix A B, h, fstMat_doubleMatrix],
      by rw [← sndMat_doubleMatrix A B, h, sndMat_doubleMatrix]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem doubleMatrix_zero :
    doubleMatrix (0 : Matrix m n K) (0 : Matrix n m K) = 0 := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, Matrix.zero_apply, Matrix.zero_apply,
    Matrix.zero_apply, map_zero]
  rfl

@[simp]
theorem fstMat_zero : fstMat (0 : Matrix m n (SplitComplex K)) = 0 := by
  rw [← doubleMatrix_zero (K := K), fstMat_doubleMatrix]

@[simp]
theorem sndMat_zero : sndMat (0 : Matrix m n (SplitComplex K)) = 0 := by
  rw [← doubleMatrix_zero (K := K), sndMat_doubleMatrix]

@[simp]
theorem doubleMatrix_eq_zero_iff {A : Matrix m n K} {B : Matrix n m K} :
    doubleMatrix A B = 0 ↔ A = 0 ∧ B = 0 := by
  rw [← doubleMatrix_zero, doubleMatrix_inj]

/-- First fundamental identity (`\label{basic-operations}`, L214 & L244):
$[A, B] + [C, D] = [A + C, B + D]$. -/
@[simp]
theorem doubleMatrix_add (A C : Matrix m n K) (B D : Matrix n m K) :
    doubleMatrix A B + doubleMatrix C D = doubleMatrix (A + C) (B + D) := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [Matrix.add_apply, map_add, toNullCoordsFieldAlgEquiv_doubleMatrix_apply,
    toNullCoordsFieldAlgEquiv_doubleMatrix_apply, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

@[simp]
theorem fstMat_add (M N : Matrix m n (SplitComplex K)) :
    fstMat (M + N) = fstMat M + fstMat N := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, ← doubleMatrix_fstMat_sndMat N,
    doubleMatrix_add, fstMat_doubleMatrix]

@[simp]
theorem sndMat_add (M N : Matrix m n (SplitComplex K)) :
    sndMat (M + N) = sndMat M + sndMat N := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, ← doubleMatrix_fstMat_sndMat N,
    doubleMatrix_add, sndMat_doubleMatrix]

@[simp]
theorem doubleMatrix_neg (A : Matrix m n K) (B : Matrix n m K) :
    -doubleMatrix A B = doubleMatrix (-A) (-B) := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [Matrix.neg_apply, map_neg, toNullCoordsFieldAlgEquiv_doubleMatrix_apply,
    toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

@[simp]
theorem doubleMatrix_sub (A C : Matrix m n K) (B D : Matrix n m K) :
    doubleMatrix A B - doubleMatrix C D = doubleMatrix (A - C) (B - D) := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [Matrix.sub_apply, map_sub, toNullCoordsFieldAlgEquiv_doubleMatrix_apply,
    toNullCoordsFieldAlgEquiv_doubleMatrix_apply, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

@[simp]
theorem doubleMatrix_smul (c : K) (A : Matrix m n K) (B : Matrix n m K) :
    c • doubleMatrix A B = doubleMatrix (c • A) (c • B) := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [Matrix.smul_apply, map_smul, toNullCoordsFieldAlgEquiv_doubleMatrix_apply,
    toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

/-- Second fundamental identity (`\label{basic-operations}`, L215 & L245):
$[A, B] \times [C, D] = [AC, DB]$. -/
@[simp]
theorem doubleMatrix_mul [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) (C : Matrix n p K) (D : Matrix p n K) :
    doubleMatrix A B * doubleMatrix C D = doubleMatrix (A * C) (D * B) := by
  refine matrix_ext_of_nullCoords fun i l ↦ ?_
  rw [Matrix.mul_apply, map_sum, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  simp_rw [map_mul, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  ext
  · simp only [Prod.fst_sum, Prod.mk_mul_mk, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm (B k i) (D l k)
  · simp only [Prod.snd_sum, Prod.mk_mul_mk, Matrix.mul_apply]

@[simp]
theorem fstMat_mul [Fintype n]
    (M : Matrix m n (SplitComplex K)) (N : Matrix n p (SplitComplex K)) :
    fstMat (M * N) = fstMat M * fstMat N := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, ← doubleMatrix_fstMat_sndMat N]
  rw [doubleMatrix_mul, fstMat_doubleMatrix]

@[simp]
theorem sndMat_mul [Fintype n]
    (M : Matrix m n (SplitComplex K)) (N : Matrix n p (SplitComplex K)) :
    sndMat (M * N) = sndMat N * sndMat M := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, ← doubleMatrix_fstMat_sndMat N]
  rw [doubleMatrix_mul, sndMat_doubleMatrix]

/-- Third fundamental identity (`\label{basic-operations}`, L216 & L246):
$[A, B]^* = [B, A]$, where $(\cdot)^*$ is the conjugate-transpose `Matrix.conjTranspose`. -/
@[simp]
theorem doubleMatrix_conjTranspose (A : Matrix m n K) (B : Matrix n m K) :
    (doubleMatrix A B)ᴴ = doubleMatrix B A := by
  refine matrix_ext_of_nullCoords fun k i ↦ ?_
  rw [conjTranspose_apply, SplitComplex.toNullCoordsFieldAlgEquiv_star,
    toNullCoordsFieldAlgEquiv_doubleMatrix_apply, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

@[simp]
theorem fstMat_conjTranspose (M : Matrix m n (SplitComplex K)) :
    fstMat Mᴴ = sndMat M := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, doubleMatrix_conjTranspose, fstMat_doubleMatrix]

@[simp]
theorem sndMat_conjTranspose (M : Matrix m n (SplitComplex K)) :
    sndMat Mᴴ = fstMat M := by
  conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, doubleMatrix_conjTranspose, sndMat_doubleMatrix]

@[simp]
theorem doubleMatrix_one [DecidableEq n] :
    doubleMatrix (1 : Matrix n n K) (1 : Matrix n n K) = 1 := by
  refine matrix_ext_of_nullCoords fun i k ↦ ?_
  rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  by_cases h : i = k
  · subst h; simp
  · have h' : k ≠ i := Ne.symm h
    simp [h, h']

@[simp]
theorem fstMat_one [DecidableEq n] :
    fstMat (1 : Matrix n n (SplitComplex K)) = 1 := by
  rw [← doubleMatrix_one (K := K), fstMat_doubleMatrix]

@[simp]
theorem sndMat_one [DecidableEq n] :
    sndMat (1 : Matrix n n (SplitComplex K)) = 1 := by
  rw [← doubleMatrix_one (K := K), sndMat_doubleMatrix]

@[simp]
theorem doubleMatrix_pow [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) (k : ℕ) :
    (doubleMatrix A B) ^ k = doubleMatrix (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, doubleMatrix_mul, ← pow_succ, ← pow_succ']

/-- Matrix-vector multiplication by $[A, B]$ in null coordinates:
if $v_k = (w_k, u_k)$ in null coordinates, then $([A, B] v)_i = ((B^T w)_i, (A u)_i)$. -/
theorem toNullCoordsFieldAlgEquiv_doubleMatrix_mulVec [Fintype n]
    (A : Matrix m n K) (B : Matrix n m K) (u w : n → K) (i : m) :
    SplitComplex.toNullCoordsFieldAlgEquiv
      ((doubleMatrix A B *ᵥ fun k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (w k, u k)) i) =
      ((Bᵀ *ᵥ w) i, (A *ᵥ u) i) := by
  simp only [mulVec, dotProduct, map_sum, map_mul, toNullCoordsFieldAlgEquiv_doubleMatrix_apply,
    AlgEquiv.apply_symm_apply]
  ext
  · simp [Prod.fst_sum, transpose_apply]
  · simp [Prod.snd_sum]

/-! ### Section 2.3: Families of double-complex matrices -/

/-- A double-complex matrix $M = [A, B]$ is Hermitian ($M^* = M$, i.e. `Matrix.IsHermitian M`)
if and only if $A = B$ (Section 2.3, L253–255). -/
@[simp]
theorem isHermitian_doubleMatrix_iff (A B : Matrix n n K) :
    (doubleMatrix A B).IsHermitian ↔ A = B := by
  rw [Matrix.IsHermitian, doubleMatrix_conjTranspose, doubleMatrix_inj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- A double-complex matrix $M$ is Hermitian if and only if it is of the form $[A, A]$
(Section 2.3, L254–255). -/
theorem isHermitian_iff_exists_eq_doubleMatrix (M : Matrix n n (SplitComplex K)) :
    M.IsHermitian ↔ ∃ A : Matrix n n K, M = doubleMatrix A A := by
  constructor
  · intro hM
    refine ⟨fstMat M, ?_⟩
    have hEq : fstMat M = sndMat M := by
      have hM' : (doubleMatrix (fstMat M) (sndMat M)).IsHermitian := by
        rwa [doubleMatrix_fstMat_sndMat]
      exact (isHermitian_doubleMatrix_iff _ _).mp hM'
    conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, ← hEq]
  · rintro ⟨A, rfl⟩
    rw [isHermitian_doubleMatrix_iff]

end DoubleMatrix

section UnitaryAndEmbedded

variable {K : Type*} [Field K]
variable {n : Type*}

/-- A double / double-complex matrix $M$ is unitary if $M^* M = I$ (Section 2.3, L257–258). -/
def IsDoubleUnitary [Fintype n] [DecidableEq n] (M : Matrix n n (SplitComplex K)) : Prop :=
  Mᴴ * M = 1

theorem isDoubleUnitary_def [Fintype n] [DecidableEq n] (M : Matrix n n (SplitComplex K)) :
    IsDoubleUnitary M = (Mᴴ * M = 1) := by rfl

theorem isDoubleUnitary_iff [Fintype n] [DecidableEq n] {M : Matrix n n (SplitComplex K)} :
    IsDoubleUnitary M ↔ Mᴴ * M = 1 := Iff.rfl

theorem IsDoubleUnitary.mul_conjTranspose_self [Fintype n] [DecidableEq n]
    {M : Matrix n n (SplitComplex K)} (hM : IsDoubleUnitary M) :
    M * Mᴴ = 1 :=
  mul_eq_one_comm.mp hM

theorem IsDoubleUnitary.conjTranspose [Fintype n] [DecidableEq n]
    {M : Matrix n n (SplitComplex K)} (hM : IsDoubleUnitary M) :
    IsDoubleUnitary Mᴴ := by
  rw [IsDoubleUnitary, conjTranspose_conjTranspose]
  exact hM.mul_conjTranspose_self

theorem IsDoubleUnitary.mul [Fintype n] [DecidableEq n]
    {U V : Matrix n n (SplitComplex K)} (hU : IsDoubleUnitary U) (hV : IsDoubleUnitary V) :
    IsDoubleUnitary (U * V) := by
  rw [IsDoubleUnitary, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V,
    hU, Matrix.one_mul, hV]

@[simp]
theorem isDoubleUnitary_one [Fintype n] [DecidableEq n] :
    IsDoubleUnitary (1 : Matrix n n (SplitComplex K)) := by
  simp [IsDoubleUnitary]

/-- For $M = [A, B]$, $M$ is unitary ($M^* M = I$) if and only if $B A = I$, which for finite
square matrices over a field is equivalent to `IsUnit A` and $B = A^{-1}$
(Section 2.3, L258–259). -/
@[simp]
theorem isDoubleUnitary_doubleMatrix_iff [NeZero (2 : K)] [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) :
    IsDoubleUnitary (doubleMatrix A B) ↔ B * A = 1 := by
  rw [IsDoubleUnitary, doubleMatrix_conjTranspose, doubleMatrix_mul, ← doubleMatrix_one,
    doubleMatrix_inj, and_self]

theorem isDoubleUnitary_doubleMatrix_inv [NeZero (2 : K)] [Fintype n] [DecidableEq n]
    {A : Matrix n n K} (hA : IsUnit A) :
    IsDoubleUnitary (doubleMatrix A A⁻¹) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [isDoubleUnitary_doubleMatrix_iff, A.nonsing_inv_mul hdet]

/-- A double / double-complex matrix $M$ is unitary if and only if it is of the form
$[A, A^{-1}]$ for an invertible matrix $A$ (Section 2.3, L258–259). -/
theorem isDoubleUnitary_iff_exists_isUnit [NeZero (2 : K)] [Fintype n] [DecidableEq n]
    (M : Matrix n n (SplitComplex K)) :
    IsDoubleUnitary M ↔ ∃ A : Matrix n n K, IsUnit A ∧ M = doubleMatrix A A⁻¹ := by
  constructor
  · intro hM
    have hM' : (sndMat M) * (fstMat M) = 1 := by
      have h1 : IsDoubleUnitary (doubleMatrix (fstMat M) (sndMat M)) := by
        rwa [doubleMatrix_fstMat_sndMat]
      exact (isDoubleUnitary_doubleMatrix_iff _ _).mp h1
    have hAB : fstMat M * sndMat M = 1 := mul_eq_one_comm.mp hM'
    have hUnit : IsUnit (fstMat M) := isUnit_iff_exists.mpr ⟨sndMat M, hAB, hM'⟩
    have hInv : sndMat M = (fstMat M)⁻¹ := (inv_eq_left_inv hM').symm
    refine ⟨fstMat M, hUnit, ?_⟩
    conv_lhs => rw [← doubleMatrix_fstMat_sndMat M, hInv]
  · rintro ⟨A, hA, rfl⟩
    exact isDoubleUnitary_doubleMatrix_inv hA

/-- A double-complex matrix is lower triangular in the sense of Section 2.3 (L261–263) if it is of
the form $[L, U]$ where $L$ is a lower triangular real matrix and $U$ is an upper triangular real
matrix. -/
def IsDoubleLowerTriangular [LinearOrder n] (M : Matrix n n DoubleComplex) : Prop :=
  ∃ L U : Matrix n n ℝ,
    L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
      M = doubleMatrix (L.map Complex.ofReal) (U.map Complex.ofReal)

theorem isDoubleLowerTriangular_def [LinearOrder n] (M : Matrix n n DoubleComplex) :
    IsDoubleLowerTriangular M =
      ∃ L U : Matrix n n ℝ,
        L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
          M = doubleMatrix (L.map Complex.ofReal) (U.map Complex.ofReal) := by rfl

@[simp]
theorem isDoubleLowerTriangular_iff [LinearOrder n] {M : Matrix n n DoubleComplex} :
    IsDoubleLowerTriangular M ↔
      ∃ L U : Matrix n n ℝ,
        L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
          M = doubleMatrix (L.map Complex.ofReal) (U.map Complex.ofReal) := Iff.rfl

/-- A double-complex matrix is upper triangular in the sense of Section 2.3 (L263–264) if it is of
the form $[U, L]$ where $U$ is an upper triangular real matrix and $L$ is a lower triangular real
matrix. -/
def IsDoubleUpperTriangular [LinearOrder n] (M : Matrix n n DoubleComplex) : Prop :=
  ∃ U L : Matrix n n ℝ,
    U.IsUpperTriangular ∧ L.IsLowerTriangular ∧
      M = doubleMatrix (U.map Complex.ofReal) (L.map Complex.ofReal)

theorem isDoubleUpperTriangular_def [LinearOrder n] (M : Matrix n n DoubleComplex) :
    IsDoubleUpperTriangular M =
      ∃ U L : Matrix n n ℝ,
        U.IsUpperTriangular ∧ L.IsLowerTriangular ∧
          M = doubleMatrix (U.map Complex.ofReal) (L.map Complex.ofReal) := by rfl

@[simp]
theorem isDoubleUpperTriangular_iff [LinearOrder n] {M : Matrix n n DoubleComplex} :
    IsDoubleUpperTriangular M ↔
      ∃ U L : Matrix n n ℝ,
        U.IsUpperTriangular ∧ L.IsLowerTriangular ∧
          M = doubleMatrix (U.map Complex.ofReal) (L.map Complex.ofReal) := Iff.rfl

/-- A double-complex matrix is diagonal in the sense of Section 2.3 (L266–267) if it is of the form
$[D, E]$ where $D$ and $E$ are diagonal real matrices. -/
def IsDoubleDiagonal [DecidableEq n] (M : Matrix n n DoubleComplex) : Prop :=
  ∃ d e : n → ℝ,
    M = doubleMatrix ((diagonal d).map Complex.ofReal) ((diagonal e).map Complex.ofReal)

theorem isDoubleDiagonal_def [DecidableEq n] (M : Matrix n n DoubleComplex) :
    IsDoubleDiagonal M =
      ∃ d e : n → ℝ,
        M = doubleMatrix ((diagonal d).map Complex.ofReal) ((diagonal e).map Complex.ofReal) := by
  rfl

@[simp]
theorem isDoubleDiagonal_iff [DecidableEq n] {M : Matrix n n DoubleComplex} :
    IsDoubleDiagonal M ↔
      ∃ d e : n → ℝ,
        M = doubleMatrix ((diagonal d).map Complex.ofReal) ((diagonal e).map Complex.ofReal) :=
  Iff.rfl

/-- Entrywise characterization of lower triangular matrices over `SplitComplex K` (Section 2.3,
L261–263): $[A, B]$ is lower triangular if and only if $A$ is lower triangular and $B$ is upper
triangular. -/
theorem isLowerTriangular_doubleMatrix_iff [NeZero (2 : K)] [LT n] (A B : Matrix n n K) :
    (doubleMatrix A B).IsLowerTriangular ↔ A.IsLowerTriangular ∧ B.IsUpperTriangular := by
  constructor
  · intro h
    refine ⟨fun i k hik ↦ ?_, fun k i hik ↦ ?_⟩
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).2) (h hik)
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).1)
        (h (i := i) (j := k) hik)
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
  · rintro ⟨hA, hB⟩ i k hik
    apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero, hA hik, hB (i := k) (j := i) hik]
    rfl

/-- Entrywise characterization of upper triangular matrices over `SplitComplex K` (Section 2.3,
L263–264): $[A, B]$ is upper triangular if and only if $A$ is upper triangular and $B$ is lower
triangular. -/
theorem isUpperTriangular_doubleMatrix_iff [NeZero (2 : K)] [LT n] (A B : Matrix n n K) :
    (doubleMatrix A B).IsUpperTriangular ↔ A.IsUpperTriangular ∧ B.IsLowerTriangular := by
  constructor
  · intro h
    refine ⟨fun i k hki ↦ ?_, fun k i hki ↦ ?_⟩
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).2) (h hki)
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).1)
        (h (i := i) (j := k) hki)
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
  · rintro ⟨hA, hB⟩ i k hki
    apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero, hA hki, hB (i := k) (j := i) hki]
    rfl

/-- Entrywise characterization of diagonal matrices over `SplitComplex K` (Section 2.3, L266–267):
$[A, B]$ is diagonal if and only if both $A$ and $B$ are diagonal. -/
theorem isDiagonal_doubleMatrix_iff [NeZero (2 : K)] (A B : Matrix n n K) :
    (∀ i k, i ≠ k → doubleMatrix A B i k = 0) ↔
      (∀ i k, i ≠ k → A i k = 0) ∧ (∀ i k, i ≠ k → B i k = 0) := by
  constructor
  · intro h
    refine ⟨fun i k hik ↦ ?_, fun k i hki ↦ ?_⟩
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).2) (h i k hik)
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
    · have h0 := congrArg (fun z ↦ (SplitComplex.toNullCoordsFieldAlgEquiv z).1)
        (h i k (Ne.symm hki))
      rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero] at h0
      exact h0
  · rintro ⟨hA, hB⟩ i k hik
    apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply, map_zero, hA i k hik, hB k i (Ne.symm hik)]
    rfl

/-- A matrix over `SplitComplex K` is a base ($K$-valued / complex) matrix if all of its entries
have zero $j$-component (Section 2.3, L269–270). -/
def IsEmbeddedBaseMatrix (M : Matrix n n (SplitComplex K)) : Prop :=
  ∀ i k, (M i k).im = 0

theorem isEmbeddedBaseMatrix_def (M : Matrix n n (SplitComplex K)) :
    IsEmbeddedBaseMatrix M = ∀ i k, (M i k).im = 0 := by rfl

theorem isEmbeddedBaseMatrix_iff {M : Matrix n n (SplitComplex K)} :
    IsEmbeddedBaseMatrix M ↔ ∀ i k, (M i k).im = 0 := Iff.rfl

/-- A double-complex matrix $[A, B]$ is a complex matrix (zero $j$-component in every entry)
if and only if $B = A^T$, i.e. $[A, B] = [A, A^T]$ (Section 2.3, L269–270). -/
@[simp]
theorem isEmbeddedBaseMatrix_doubleMatrix_iff [NeZero (2 : K)] (A B : Matrix n n K) :
    IsEmbeddedBaseMatrix (doubleMatrix A B) ↔ B = Aᵀ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [IsEmbeddedBaseMatrix]
  constructor
  · intro h
    ext k i
    have hik : (A i k - B k i) / 2 = 0 := h i k
    have hsub : A i k - B k i = 0 := (div_eq_zero_iff.mp hik).resolve_right h2
    rw [transpose_apply, ← sub_eq_zero, ← neg_sub, hsub, neg_zero]
  · rintro rfl i k
    change (A i k - Aᵀ k i) / 2 = 0
    simp

end UnitaryAndEmbedded

/-! ### Section 3: The role of involutions -/

section Involutions

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {m n p : Type*}

/-- The alternative pairing $(A, B) \mapsto [A, B]_{\mathrm{conj}} =
A \frac{1+j}{2} + \overline{B}^T \frac{1-j}{2}$ corresponding to the involution
$(w, z) \mapsto (\overline{z}, \overline{w})$ (Section 3, L314). -/
noncomputable def doubleMatrixConj (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    Matrix m n DoubleComplex :=
  doubleMatrix A (B.map star)

theorem doubleMatrixConj_def (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    doubleMatrixConj A B = doubleMatrix A (B.map star) := by rfl

@[simp]
theorem doubleMatrixConj_add (A C : Matrix m n ℂ) (B D : Matrix n m ℂ) :
    doubleMatrixConj A B + doubleMatrixConj C D = doubleMatrixConj (A + C) (B + D) := by
  simp [doubleMatrixConj, Matrix.map_add]

@[simp]
theorem doubleMatrixConj_mul [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) (C : Matrix n p ℂ) (D : Matrix p n ℂ) :
    doubleMatrixConj A B * doubleMatrixConj C D = doubleMatrixConj (A * C) (D * B) := by
  simp [doubleMatrixConj, Matrix.map_mul]

/-- With the entrywise complex-conjugate involution $(w, z) \mapsto (\overline{z}, \overline{w})$,
conjugate-transposition still swaps the components of $[A, B]_{\mathrm{conj}}$
(Section 3, L314). -/
noncomputable def starConjTranspose (M : Matrix m n DoubleComplex) : Matrix n m DoubleComplex :=
  doubleMatrix ((sndMat M).map star) ((fstMat M).map star)

theorem starConjTranspose_def (M : Matrix m n DoubleComplex) :
    starConjTranspose M = doubleMatrix ((sndMat M).map star) ((fstMat M).map star) := by rfl

@[simp]
theorem starConjTranspose_doubleMatrixConj (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    starConjTranspose (doubleMatrixConj A B) = doubleMatrixConj B A := by
  rw [starConjTranspose, doubleMatrixConj, fstMat_doubleMatrix, sndMat_doubleMatrix,
    doubleMatrixConj]
  congr 1
  ext i k
  simp

/-- Entrywise verification that `starConjTranspose M` applies the involution
$(w, z) \mapsto (\overline{z}, \overline{w})$ to the transpose of $M$ (Section 3, L306 & L314). -/
theorem toNullCoordsFieldAlgEquiv_starConjTranspose_apply
    (M : Matrix m n DoubleComplex) (k : n) (i : m) :
    SplitComplex.toNullCoordsFieldAlgEquiv (starConjTranspose M k i) =
      (star (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).2,
        star (SplitComplex.toNullCoordsFieldAlgEquiv (M i k)).1) := by
  rw [starConjTranspose, toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  rfl

/-- Under the alternative pairing $[A, B]_{\mathrm{conj}}$ and involution
$(w, z) \mapsto (\overline{z}, \overline{w})$, a matrix is Hermitian if and only if $A = B$
(Section 3, L318). -/
theorem starConjTranspose_doubleMatrixConj_eq_self_iff (A B : Matrix n n ℂ) :
    starConjTranspose (doubleMatrixConj A B) = doubleMatrixConj A B ↔ A = B := by
  rw [starConjTranspose_doubleMatrixConj, doubleMatrixConj, doubleMatrixConj, doubleMatrix_inj]
  constructor
  · exact fun h ↦ h.1.symm
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- Under the alternative pairing $[A, B]_{\mathrm{conj}}$, complex matrices are precisely those
of the form $[A, A^*]_{\mathrm{conj}}$ (Section 3, L316). -/
@[simp]
theorem isEmbeddedBaseMatrix_doubleMatrixConj_iff (A B : Matrix n n ℂ) :
    IsEmbeddedBaseMatrix (doubleMatrixConj A B) ↔ B = Aᴴ := by
  rw [doubleMatrixConj, isEmbeddedBaseMatrix_doubleMatrix_iff]
  constructor
  · intro h
    ext k i
    have hki := congr_fun (congr_fun h k) i
    simpa [conjTranspose_apply] using congr_arg star hki
  · rintro rfl
    ext k i
    simp [conjTranspose_apply]

/-- Complex symmetric matrices ($A^T = A$) embed as Hermitian double-complex matrices
$[A, A^T] = [A, A]$ (Section 3, L322). -/
theorem isHermitian_doubleMatrix_of_isSymm {A : Matrix n n K} (hA : A.IsSymm) :
    (doubleMatrix A Aᵀ).IsHermitian := by
  rw [isHermitian_doubleMatrix_iff, hA.eq]

/-- Complex orthogonal matrices ($A^T A = I$) embed as unitary double-complex matrices
$[A, A^T]$ (Section 3, L322). -/
theorem isDoubleUnitary_doubleMatrix_of_transpose_mul_self [Fintype n] [DecidableEq n]
    {A : Matrix n n K} (hA : Aᵀ * A = 1) :
    IsDoubleUnitary (doubleMatrix A Aᵀ) := by
  rw [isDoubleUnitary_doubleMatrix_iff, hA]

/-! ### Section 4: Singular Value Decomposition over double-complex matrices -/

/-- A naive double-complex SVD of $M$ is a factorisation $M = U S V^*$ where $U, V$ are unitary
double-complex matrices and $S = [D, D]$ is diagonal and Hermitian (Section 4, L331–334). -/
def IsNaiveDoubleSVD [Fintype n] [DecidableEq n]
    (M U : Matrix n n (SplitComplex K)) (d : n → K) (V : Matrix n n (SplitComplex K)) : Prop :=
  IsDoubleUnitary U ∧ IsDoubleUnitary V ∧ M = U * doubleMatrix (diagonal d) (diagonal d) * Vᴴ

theorem isNaiveDoubleSVD_def [Fintype n] [DecidableEq n]
    (M U : Matrix n n (SplitComplex K)) (d : n → K) (V : Matrix n n (SplitComplex K)) :
    IsNaiveDoubleSVD M U d V =
      (IsDoubleUnitary U ∧ IsDoubleUnitary V ∧
        M = U * doubleMatrix (diagonal d) (diagonal d) * Vᴴ) := by rfl

@[simp]
theorem isNaiveDoubleSVD_iff [Fintype n] [DecidableEq n]
    {M U : Matrix n n (SplitComplex K)} {d : n → K} {V : Matrix n n (SplitComplex K)} :
    IsNaiveDoubleSVD M U d V ↔
      IsDoubleUnitary U ∧ IsDoubleUnitary V ∧
        M = U * doubleMatrix (diagonal d) (diagonal d) * Vᴴ := Iff.rfl

/-- Componentwise expansion of the naive double-complex SVD (Section 4, L334–337):
$[A, B] = [P, P^{-1}][D, D][Q, Q^{-1}]^*$ holds if and only if $A = P D Q^{-1}$ and
$B = Q D P^{-1}$, which implies the eigendecompositions $A B = P D^2 P^{-1}$ and
$B A = Q D^2 Q^{-1}$. -/
theorem doubleMatrix_eq_naive_svd_iff [Fintype n] [DecidableEq n]
    (A B P Q : Matrix n n K) (d : n → K) :
    doubleMatrix A B =
      doubleMatrix P P⁻¹ * doubleMatrix (diagonal d) (diagonal d) * (doubleMatrix Q Q⁻¹)ᴴ ↔
      A = P * diagonal d * Q⁻¹ ∧ B = Q * diagonal d * P⁻¹ := by
  rw [doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_mul, doubleMatrix_inj,
    ← Matrix.mul_assoc]

omit [NeZero (2 : K)] in
theorem mul_eq_eigendecomposition_of_naive_svd [Fintype n] [DecidableEq n]
    {A B P Q : Matrix n n K} {d : n → K} (hP : IsUnit P) (hQ : IsUnit Q)
    (hA : A = P * diagonal d * Q⁻¹) (hB : B = Q * diagonal d * P⁻¹) :
    A * B = P * (diagonal d) ^ 2 * P⁻¹ ∧ B * A = Q * (diagonal d) ^ 2 * Q⁻¹ := by
  have hQinv : Q⁻¹ * Q = 1 := Q.nonsing_inv_mul ((isUnit_iff_isUnit_det Q).mp hQ)
  have hPinv : P⁻¹ * P = 1 := P.nonsing_inv_mul ((isUnit_iff_isUnit_det P).mp hP)
  constructor
  · calc
      A * B = P * diagonal d * (Q⁻¹ * Q) * diagonal d * P⁻¹ := by
        rw [hA, hB]; simp only [Matrix.mul_assoc]
      _ = P * (diagonal d) ^ 2 * P⁻¹ := by
        rw [hQinv, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
  · calc
      B * A = Q * diagonal d * (P⁻¹ * P) * diagonal d * Q⁻¹ := by
        rw [hA, hB]; simp only [Matrix.mul_assoc]
      _ = Q * (diagonal d) ^ 2 * Q⁻¹ := by
        rw [hPinv, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]

end Involutions

end Papers.arxiv_2105_10455
