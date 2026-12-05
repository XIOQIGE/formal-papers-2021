module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2112_10247.Defs

/-!
# Equivalence Relations and Quotient Matrix Monoids (`arXiv:2112.10247`, §2)

This module formalizes the unitary-equivalence, unitary-similarity, and similarity relations and
their quotient abelian monoids from Section 2 of Ran Gutin,
*"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex`):

1. **Unitary matrices and equivalence relations (`svds_via_monoids.tex:102-104, 226-243`)**:
   - `IsUnitaryMatrix U`: `U * Uᴴ = 1 ∧ Uᴴ * U = 1`.
   - `Mat.UnitaryEquiv` (`∼_UE`): `A = U B V^*` for unitary `U, V`.
   - `Herm.UnitarySim` (`∼_US`): `A = V B V^*` for unitary `V`.
   - `Sq.Similar` (`∼_S`): `A = P B P⁻¹` for invertible `P`.
2. **Quotient abelian monoids (`svds_via_monoids.tex:244-258`)**:
   - `MatBar R := Mat R / ∼_UE`, `HermBar R := Herm R / ∼_US`, `SqBar R := Sq R / ∼_S`, each
     equipped with its canonical `AddCommMonoid` structure (commutativity of `⊕` modulo equivalence
     via block-swap permutation matrices) and dimension homomorphisms.

## Main declarations

- `Papers.arxiv_2112_10247.IsUnitaryMatrix`
- `Papers.arxiv_2112_10247.permMatrix`, `Papers.arxiv_2112_10247.blockSwapEquiv`
- `Papers.arxiv_2112_10247.Mat.UnitaryEquiv`, `Papers.arxiv_2112_10247.Herm.UnitarySim`,
  `Papers.arxiv_2112_10247.Sq.Similar`
- `Papers.arxiv_2112_10247.MatBar`, `Papers.arxiv_2112_10247.HermBar`,
  `Papers.arxiv_2112_10247.SqBar`
- `Papers.arxiv_2112_10247.SqBar.dimHom`, `Papers.arxiv_2112_10247.HermBar.dimHom`,
  `Papers.arxiv_2112_10247.MatBar.dimsHom`

## Source correspondence

- §2 (`svds_via_monoids.tex:226-258`): `Mat.UnitaryEquiv`, `Herm.UnitarySim`, `Sq.Similar`,
  `MatBar`, `HermBar`, `SqBar`, `instAddCommMonoidMatBar`, `instAddCommMonoidHermBar`,
  `instAddCommMonoidSqBar`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix

universe u v w

/-! ### 1. Unitary Matrices and the Equivalence Relations `∼_UE`, `∼_US`, `∼_S` -/

/-- An `n × n` matrix `U` over a `*-ring` `R` is unitary if `U * Uᴴ = 1 ∧ Uᴴ * U = 1`. -/
@[expose]
def IsUnitaryMatrix {R : Type u} [Semiring R] [Star R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

theorem isUnitaryMatrix_iff {R : Type u} [Semiring R] [Star R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) :
    IsUnitaryMatrix U ↔ U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
  Iff.rfl

/-- Equivalence between `IsUnitaryMatrix` and membership in `Matrix.unitaryGroup`. -/
theorem isUnitaryMatrix_iff_mem_unitaryGroup {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) :
    IsUnitaryMatrix U ↔ U ∈ Matrix.unitaryGroup (Fin n) R := by
  constructor
  · intro h
    exact Matrix.mem_unitaryGroup_iff.mpr h.1
  · intro h
    exact ⟨Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩

@[simp]
theorem isUnitaryMatrix_one {R : Type u} [Semiring R] [StarRing R] (n : ℕ) :
    IsUnitaryMatrix (1 : Matrix (Fin n) (Fin n) R) := by
  simp [IsUnitaryMatrix]

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem IsUnitaryMatrix.conjTranspose {R : Type u} [Semiring R] [InvolutiveStar R] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) R} (hU : IsUnitaryMatrix U) :
    IsUnitaryMatrix Uᴴ := by
  rw [IsUnitaryMatrix, Matrix.conjTranspose_conjTranspose]
  exact ⟨hU.2, hU.1⟩

/-- The product of two unitary matrices over a `*-ring` is unitary. -/
theorem IsUnitaryMatrix.mul {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) R} (hU : IsUnitaryMatrix U) (hV : IsUnitaryMatrix V) :
    IsUnitaryMatrix (U * V) := by
  refine ⟨?_, ?_⟩
  · calc
      (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV.1, Matrix.mul_one, hU.1]
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU.2, Matrix.mul_one, hV.2]

/-- The block direct sum of two unitary matrices is unitary. -/
theorem IsUnitaryMatrix.blockDiagMat {R : Type u} [Semiring R] [StarAddMonoid R]
    {n₁ n₂ : ℕ} {U₁ : Matrix (Fin n₁) (Fin n₁) R} {U₂ : Matrix (Fin n₂) (Fin n₂) R}
    (hU₁ : IsUnitaryMatrix U₁) (hU₂ : IsUnitaryMatrix U₂) :
    IsUnitaryMatrix (blockDiagMat U₁ U₂) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagMat_conjTranspose, blockDiagMat_mul, hU₁.1, hU₂.1, blockDiagMat_one]
  · rw [blockDiagMat_conjTranspose, blockDiagMat_mul, hU₁.2, hU₂.2, blockDiagMat_one]

/-- Permutation matrix associated to an equivalence `e : Fin n ≃ Fin n`, with `1` at `(i, e i)`
and `0` elsewhere. -/
@[expose]
def permMatrix (R : Type u) [Zero R] [One R] {n : ℕ} (e : Fin n ≃ Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

@[simp]
theorem permMatrix_apply (R : Type u) [Zero R] [One R] {n : ℕ} (e : Fin n ≃ Fin n)
    (i j : Fin n) :
    permMatrix R e i j = if e i = j then 1 else 0 := rfl

/-- The conjugate transpose of a permutation matrix is the permutation matrix of the inverse
permutation. -/
theorem permMatrix_conjTranspose (R : Type u) [Semiring R] [StarRing R] {n : ℕ}
    (e : Fin n ≃ Fin n) :
    (permMatrix R e)ᴴ = permMatrix R e.symm := by
  ext i j
  simp only [conjTranspose_apply, permMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · exact star_one R
  · exfalso
    exact h₂ (e.symm_apply_eq.mpr h₁.symm)
  · exfalso
    exact h₁ (e.symm_apply_eq.mp h₂).symm
  · exact star_zero R

/-- The transpose of a permutation matrix is the permutation matrix of the inverse permutation. -/
theorem permMatrix_transpose (R : Type u) [Zero R] [One R] {n : ℕ}
    (e : Fin n ≃ Fin n) :
    (permMatrix R e)ᵀ = permMatrix R e.symm := by
  ext i j
  simp only [transpose_apply, permMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso
    exact h₂ (e.symm_apply_eq.mpr h₁.symm)
  · exfalso
    exact h₁ (e.symm_apply_eq.mp h₂).symm
  · rfl

/-- Multiplication of permutation matrices corresponds to composition of permutations. -/
theorem permMatrix_mul (R : Type u) [Semiring R] {n : ℕ}
    (e₁ e₂ : Fin n ≃ Fin n) :
    permMatrix R e₁ * permMatrix R e₂ = permMatrix R (e₁.trans e₂) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (e₁ i)]
  · simp
    rfl
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

@[simp]
theorem permMatrix_refl (R : Type u) [Zero R] [One R] (n : ℕ) :
    permMatrix R (Equiv.refl (Fin n)) = 1 := by
  ext i j
  simp [permMatrix_apply, Matrix.one_apply]
  rfl

/-- Every permutation matrix over a `*-ring` is unitary. -/
theorem isUnitaryMatrix_permMatrix (R : Type u) [Semiring R] [StarRing R] {n : ℕ}
    (e : Fin n ≃ Fin n) :
    IsUnitaryMatrix (permMatrix R e) := by
  refine ⟨?_, ?_⟩
  · rw [permMatrix_conjTranspose, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
  · rw [permMatrix_conjTranspose, permMatrix_mul, Equiv.symm_trans_self, permMatrix_refl]

/-- Invertible-matrix unit associated to a permutation `e : Fin n ≃ Fin n`. -/
@[expose]
def permMatrixUnit (R : Type u) [Semiring R] {n : ℕ} (e : Fin n ≃ Fin n) :
    (Matrix (Fin n) (Fin n) R)ˣ where
  val := permMatrix R e
  inv := permMatrix R e.symm
  val_inv := by rw [permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
  inv_val := by rw [permMatrix_mul, Equiv.symm_trans_self, permMatrix_refl]

/-- Multiplying on the left and right by permutation matrices reindexes a matrix. -/
theorem permMatrix_mul_matrix_mul_symm {R : Type u} [Semiring R] {m n : ℕ}
    (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n) (A : Matrix (Fin m) (Fin n) R) :
    permMatrix R e₁ * A * permMatrix R e₂.symm = A.submatrix e₁ e₂ := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e₂ j)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e₁ i)]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro b _ hb
    have hne : e₂.symm b ≠ j := fun h ↦ hb (e₂.symm_apply_eq.mp h)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The block-swap permutation `Fin (a + b) ≃ Fin (a + b)` exchanging the first `a` indices with
the last `b` indices. -/
@[expose]
def blockSwapEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (a + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm b a))))

/-- Block-swapping `blockDiagMat A B` via `permMatrix` produces `blockDiagMat B A`. -/
theorem blockSwap_blockDiagMat {R : Type u} [Semiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    permMatrix R (blockSwapEquiv m₂ m₁) *
      castMatrix (Nat.add_comm m₁ m₂) (Nat.add_comm n₁ n₂) (blockDiagMat A B) *
      permMatrix R (blockSwapEquiv n₂ n₁).symm = blockDiagMat B A := by
  rw [permMatrix_mul_matrix_mul_symm]
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j, rfl⟩
  cases i <;> cases j <;>
    simp [blockSwapEquiv, blockDiagMat, castMatrix_apply, finCongr]

/-- Unitary equivalence `A ∼_UE B` on `Mat(R, *)`: there exist unitary matrices `U` and `V` such
that `A = U B V^*`. -/
@[expose]
def Mat.UnitaryEquiv {R : Type u} [Semiring R] [Star R] (A B : Mat R) : Prop :=
  ∃ (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (U : Matrix (Fin A.rows) (Fin A.rows) R) (V : Matrix (Fin A.cols) (Fin A.cols) R),
    IsUnitaryMatrix U ∧ IsUnitaryMatrix V ∧
      A.matrix = U * castMatrix hr.symm hc.symm B.matrix * Vᴴ

/-- Reflexivity of unitary equivalence `∼_UE`. -/
theorem Mat.UnitaryEquiv.refl {R : Type u} [Semiring R] [StarRing R] (A : Mat R) :
    Mat.UnitaryEquiv A A :=
  ⟨rfl, rfl, 1, 1, isUnitaryMatrix_one _, isUnitaryMatrix_one _, by simp⟩

/-- Symmetry of unitary equivalence `∼_UE`. -/
theorem Mat.UnitaryEquiv.symm {R : Type u} [Semiring R] [StarRing R] {A B : Mat R}
    (h : Mat.UnitaryEquiv A B) : Mat.UnitaryEquiv B A := by
  rcases h with ⟨hr, hc, U, V, hU, hV, hmat⟩
  cases A with | mk A_rows A_cols A_matrix =>
  cases B with | mk B_rows B_cols B_matrix =>
  dsimp at hr hc U V hU hV hmat
  subst hr hc
  simp only [castMatrix_rfl] at hmat
  refine ⟨rfl, rfl, Uᴴ, Vᴴ, IsUnitaryMatrix.conjTranspose hU,
    IsUnitaryMatrix.conjTranspose hV, ?_⟩
  rw [castMatrix_rfl, Matrix.conjTranspose_conjTranspose, hmat]
  calc
    B_matrix = (Uᴴ * U) * B_matrix * (Vᴴ * V) := by
      rw [hU.2, hV.2, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * B_matrix * Vᴴ) * V := by
      simp only [Matrix.mul_assoc]

/-- Transitivity of unitary equivalence `∼_UE`. -/
theorem Mat.UnitaryEquiv.trans {R : Type u} [Semiring R] [StarRing R] {A B C : Mat R}
    (h₁ : Mat.UnitaryEquiv A B) (h₂ : Mat.UnitaryEquiv B C) :
    Mat.UnitaryEquiv A C := by
  rcases h₁ with ⟨hr₁, hc₁, U₁, V₁, hU₁, hV₁, hmat₁⟩
  rcases h₂ with ⟨hr₂, hc₂, U₂, V₂, hU₂, hV₂, hmat₂⟩
  cases A with | mk A_rows A_cols A_matrix =>
  cases B with | mk B_rows B_cols B_matrix =>
  cases C with | mk C_rows C_cols C_matrix =>
  dsimp at hr₁ hc₁ hr₂ hc₂ U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂ hmat₁ hmat₂
  subst hr₁ hc₁ hr₂ hc₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, rfl, U₁ * U₂, V₁ * V₂, hU₁.mul hU₂, hV₁.mul hV₂, ?_⟩
  rw [castMatrix_rfl, hmat₁, hmat₂, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Setoid of unitary equivalence `∼_UE` on `Mat(R, *)`. -/
@[expose]
def Mat.unitaryEquivSetoid (R : Type u) [Semiring R] [StarRing R] : Setoid (Mat R) where
  r := Mat.UnitaryEquiv
  iseqv := ⟨Mat.UnitaryEquiv.refl, Mat.UnitaryEquiv.symm, Mat.UnitaryEquiv.trans⟩

/-- Unitary equivalence `∼_UE` is a congruence with respect to block direct sum. -/
theorem Mat.UnitaryEquiv.add {R : Type u} [Semiring R] [StarRing R]
    {A₁ B₁ A₂ B₂ : Mat R}
    (h₁ : Mat.UnitaryEquiv A₁ B₁) (h₂ : Mat.UnitaryEquiv A₂ B₂) :
    Mat.UnitaryEquiv (A₁ + A₂) (B₁ + B₂) := by
  rcases h₁ with ⟨hr₁, hc₁, U₁, V₁, hU₁, hV₁, hmat₁⟩
  rcases h₂ with ⟨hr₂, hc₂, U₂, V₂, hU₂, hV₂, hmat₂⟩
  cases A₁ with | mk A₁_rows A₁_cols A₁_matrix =>
  cases B₁ with | mk B₁_rows B₁_cols B₁_matrix =>
  cases A₂ with | mk A₂_rows A₂_cols A₂_matrix =>
  cases B₂ with | mk B₂_rows B₂_cols B₂_matrix =>
  dsimp at hr₁ hc₁ hr₂ hc₂ U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂ hmat₁ hmat₂
  subst hr₁ hc₁ hr₂ hc₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, rfl, blockDiagMat U₁ U₂, blockDiagMat V₁ V₂,
    hU₁.blockDiagMat hU₂, hV₁.blockDiagMat hV₂, ?_⟩
  change blockDiagMat A₁_matrix A₂_matrix =
    blockDiagMat U₁ U₂ * castMatrix rfl rfl (blockDiagMat B₁_matrix B₂_matrix) *
      (blockDiagMat V₁ V₂)ᴴ
  rw [castMatrix_rfl, blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul,
    ← hmat₁, ← hmat₂]

/-- Direct sum in `Mat(R, *)` is commutative up to unitary equivalence `∼_UE`. -/
theorem Mat.add_comm_unitaryEquiv {R : Type u} [Semiring R] [StarRing R] (A B : Mat R) :
    Mat.UnitaryEquiv (A + B) (B + A) := by
  refine ⟨Nat.add_comm A.rows B.rows, Nat.add_comm A.cols B.cols,
    permMatrix R (blockSwapEquiv A.rows B.rows),
    permMatrix R (blockSwapEquiv A.cols B.cols),
    isUnitaryMatrix_permMatrix R _, isUnitaryMatrix_permMatrix R _, ?_⟩
  change blockDiagMat A.matrix B.matrix =
    permMatrix R (blockSwapEquiv A.rows B.rows) *
      castMatrix (Nat.add_comm A.rows B.rows).symm (Nat.add_comm A.cols B.cols).symm
        (blockDiagMat B.matrix A.matrix) *
      (permMatrix R (blockSwapEquiv A.cols B.cols))ᴴ
  rw [permMatrix_conjTranspose]
  exact (blockSwap_blockDiagMat B.matrix A.matrix).symm

/-- Unitary similarity `A ∼_US B` on `Herm(R, *)`: there exists a unitary matrix `V` such that
`A = V B V^*`. -/
@[expose]
def Herm.UnitarySim {R : Type u} [Semiring R] [Star R] (A B : Herm R) : Prop :=
  ∃ (h : A.dim = B.dim) (V : Matrix (Fin A.dim) (Fin A.dim) R),
    IsUnitaryMatrix V ∧ A.matrix = V * castMatrix h.symm h.symm B.matrix * Vᴴ

/-- Reflexivity of unitary similarity `∼_US`. -/
theorem Herm.UnitarySim.refl {R : Type u} [Semiring R] [StarRing R] (A : Herm R) :
    Herm.UnitarySim A A :=
  ⟨rfl, 1, isUnitaryMatrix_one _, by simp⟩

/-- Symmetry of unitary similarity `∼_US`. -/
theorem Herm.UnitarySim.symm {R : Type u} [Semiring R] [StarRing R] {A B : Herm R}
    (h : Herm.UnitarySim A B) : Herm.UnitarySim B A := by
  rcases h with ⟨hd, V, hV, hmat⟩
  cases A with | mk A hA =>
  cases B with | mk B hB =>
  cases A with | mk A_dim A_matrix =>
  cases B with | mk B_dim B_matrix =>
  dsimp at hd V hV hmat
  subst hd
  simp only [castMatrix_rfl] at hmat
  refine ⟨rfl, Vᴴ, IsUnitaryMatrix.conjTranspose hV, ?_⟩
  change B_matrix = Vᴴ * castMatrix rfl rfl A_matrix * (Vᴴ)ᴴ
  rw [castMatrix_rfl, Matrix.conjTranspose_conjTranspose, hmat]
  calc
    B_matrix = (Vᴴ * V) * B_matrix * (Vᴴ * V) := by
      rw [hV.2, Matrix.one_mul, Matrix.mul_one]
    _ = Vᴴ * (V * B_matrix * Vᴴ) * V := by
      simp only [Matrix.mul_assoc]

/-- Transitivity of unitary similarity `∼_US`. -/
theorem Herm.UnitarySim.trans {R : Type u} [Semiring R] [StarRing R] {A B C : Herm R}
    (h₁ : Herm.UnitarySim A B) (h₂ : Herm.UnitarySim B C) :
    Herm.UnitarySim A C := by
  rcases h₁ with ⟨hd₁, V₁, hV₁, hmat₁⟩
  rcases h₂ with ⟨hd₂, V₂, hV₂, hmat₂⟩
  cases A with | mk A hA =>
  cases B with | mk B hB =>
  cases C with | mk C hC =>
  cases A with | mk A_dim A_matrix =>
  cases B with | mk B_dim B_matrix =>
  cases C with | mk C_dim C_matrix =>
  dsimp at hd₁ hd₂ V₁ V₂ hV₁ hV₂ hmat₁ hmat₂
  subst hd₁ hd₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, V₁ * V₂, hV₁.mul hV₂, ?_⟩
  change A_matrix = (V₁ * V₂) * castMatrix rfl rfl C_matrix * (V₁ * V₂)ᴴ
  rw [castMatrix_rfl, hmat₁, hmat₂, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Setoid of unitary similarity `∼_US` on `Herm(R, *)`. -/
@[expose]
def Herm.unitarySimSetoid (R : Type u) [Semiring R] [StarRing R] : Setoid (Herm R) where
  r := Herm.UnitarySim
  iseqv := ⟨Herm.UnitarySim.refl, Herm.UnitarySim.symm, Herm.UnitarySim.trans⟩

/-- Unitary similarity `∼_US` is a congruence with respect to block direct sum. -/
theorem Herm.UnitarySim.add {R : Type u} [Semiring R] [StarRing R]
    {A₁ B₁ A₂ B₂ : Herm R}
    (h₁ : Herm.UnitarySim A₁ B₁) (h₂ : Herm.UnitarySim A₂ B₂) :
    Herm.UnitarySim (A₁ + A₂) (B₁ + B₂) := by
  rcases h₁ with ⟨hd₁, V₁, hV₁, hmat₁⟩
  rcases h₂ with ⟨hd₂, V₂, hV₂, hmat₂⟩
  cases A₁ with | mk A₁ hA₁ =>
  cases B₁ with | mk B₁ hB₁ =>
  cases A₂ with | mk A₂ hA₂ =>
  cases B₂ with | mk B₂ hB₂ =>
  cases A₁ with | mk A₁_dim A₁_matrix =>
  cases B₁ with | mk B₁_dim B₁_matrix =>
  cases A₂ with | mk A₂_dim A₂_matrix =>
  cases B₂ with | mk B₂_dim B₂_matrix =>
  dsimp at hd₁ hd₂ V₁ V₂ hV₁ hV₂ hmat₁ hmat₂
  subst hd₁ hd₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, blockDiagMat V₁ V₂, hV₁.blockDiagMat hV₂, ?_⟩
  change blockDiagMat A₁_matrix A₂_matrix =
    blockDiagMat V₁ V₂ * castMatrix rfl rfl (blockDiagMat B₁_matrix B₂_matrix) *
      (blockDiagMat V₁ V₂)ᴴ
  rw [castMatrix_rfl, blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul,
    ← hmat₁, ← hmat₂]

/-- Direct sum in `Herm(R, *)` is commutative up to unitary similarity `∼_US`. -/
theorem Herm.add_comm_unitarySim {R : Type u} [Semiring R] [StarRing R] (A B : Herm R) :
    Herm.UnitarySim (A + B) (B + A) := by
  refine ⟨Nat.add_comm A.dim B.dim,
    permMatrix R (blockSwapEquiv A.dim B.dim),
    isUnitaryMatrix_permMatrix R _, ?_⟩
  change blockDiagMat A.matrix B.matrix =
    permMatrix R (blockSwapEquiv A.dim B.dim) *
      castMatrix (Nat.add_comm A.dim B.dim).symm (Nat.add_comm A.dim B.dim).symm
        (blockDiagMat B.matrix A.matrix) *
      (permMatrix R (blockSwapEquiv A.dim B.dim))ᴴ
  rw [permMatrix_conjTranspose]
  exact (blockSwap_blockDiagMat B.matrix A.matrix).symm

/-- Matrix similarity `A ∼_S B` on `Sq(R)`: there exists an invertible matrix `P` such that
`A = P B P⁻¹`. -/
@[expose]
def Sq.Similar {R : Type u} [Semiring R] (A B : Sq R) : Prop :=
  ∃ (h : A.dim = B.dim) (P : (Matrix (Fin A.dim) (Fin A.dim) R)ˣ),
    A.matrix = P.val * castMatrix h.symm h.symm B.matrix * P.inv

/-- Reflexivity of matrix similarity `∼_S`. -/
theorem Sq.Similar.refl {R : Type u} [Semiring R] (A : Sq R) :
    Sq.Similar A A :=
  ⟨rfl, 1, by simp⟩

/-- Symmetry of matrix similarity `∼_S`. -/
theorem Sq.Similar.symm {R : Type u} [Semiring R] {A B : Sq R}
    (h : Sq.Similar A B) : Sq.Similar B A := by
  rcases h with ⟨hd, P, hmat⟩
  cases A with | mk A_dim A_matrix =>
  cases B with | mk B_dim B_matrix =>
  dsimp at hd P hmat
  subst hd
  simp only [castMatrix_rfl] at hmat
  refine ⟨rfl, P⁻¹, ?_⟩
  change B_matrix = P.inv * castMatrix rfl rfl A_matrix * P.val
  rw [castMatrix_rfl, hmat]
  calc
    B_matrix = (P.inv * P.val) * B_matrix * (P.inv * P.val) := by
      rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]
    _ = P.inv * (P.val * B_matrix * P.inv) * P.val := by
      simp only [Matrix.mul_assoc]

/-- Transitivity of matrix similarity `∼_S`. -/
theorem Sq.Similar.trans {R : Type u} [Semiring R] {A B C : Sq R}
    (h₁ : Sq.Similar A B) (h₂ : Sq.Similar B C) :
    Sq.Similar A C := by
  rcases h₁ with ⟨hd₁, P₁, hmat₁⟩
  rcases h₂ with ⟨hd₂, P₂, hmat₂⟩
  cases A with | mk A_dim A_matrix =>
  cases B with | mk B_dim B_matrix =>
  cases C with | mk C_dim C_matrix =>
  dsimp at hd₁ hd₂ P₁ P₂ hmat₁ hmat₂
  subst hd₁ hd₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, P₁ * P₂, ?_⟩
  change A_matrix = (P₁.val * P₂.val) * castMatrix rfl rfl C_matrix * (P₂.inv * P₁.inv)
  rw [castMatrix_rfl, hmat₁, hmat₂]
  simp only [Matrix.mul_assoc]
  rfl

/-- Setoid of matrix similarity `∼_S` on `Sq(R)`. -/
@[expose]
def Sq.similarSetoid (R : Type u) [Semiring R] : Setoid (Sq R) where
  r := Sq.Similar
  iseqv := ⟨Sq.Similar.refl, Sq.Similar.symm, Sq.Similar.trans⟩

/-- Block direct sum of two invertible matrices. -/
@[expose]
def blockDiagUnits {R : Type u} [Semiring R] {n₁ n₂ : ℕ}
    (P₁ : (Matrix (Fin n₁) (Fin n₁) R)ˣ) (P₂ : (Matrix (Fin n₂) (Fin n₂) R)ˣ) :
    (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R)ˣ where
  val := blockDiagMat P₁.val P₂.val
  inv := blockDiagMat P₁.inv P₂.inv
  val_inv := by rw [blockDiagMat_mul, P₁.val_inv, P₂.val_inv, blockDiagMat_one]
  inv_val := by rw [blockDiagMat_mul, P₁.inv_val, P₂.inv_val, blockDiagMat_one]

/-- Matrix similarity `∼_S` is a congruence with respect to block direct sum. -/
theorem Sq.Similar.add {R : Type u} [Semiring R] {A₁ B₁ A₂ B₂ : Sq R}
    (h₁ : Sq.Similar A₁ B₁) (h₂ : Sq.Similar A₂ B₂) :
    Sq.Similar (A₁ + A₂) (B₁ + B₂) := by
  rcases h₁ with ⟨hd₁, P₁, hmat₁⟩
  rcases h₂ with ⟨hd₂, P₂, hmat₂⟩
  cases A₁ with | mk A₁_dim A₁_matrix =>
  cases B₁ with | mk B₁_dim B₁_matrix =>
  cases A₂ with | mk A₂_dim A₂_matrix =>
  cases B₂ with | mk B₂_dim B₂_matrix =>
  dsimp at hd₁ hd₂ P₁ P₂ hmat₁ hmat₂
  subst hd₁ hd₂
  simp only [castMatrix_rfl] at hmat₁ hmat₂
  refine ⟨rfl, blockDiagUnits P₁ P₂, ?_⟩
  change blockDiagMat A₁_matrix A₂_matrix =
    blockDiagMat P₁.val P₂.val * castMatrix rfl rfl (blockDiagMat B₁_matrix B₂_matrix) *
      blockDiagMat P₁.inv P₂.inv
  rw [castMatrix_rfl, blockDiagMat_mul, blockDiagMat_mul]
  exact congrArg₂ blockDiagMat hmat₁ hmat₂

/-- Direct sum in `Sq(R)` is commutative up to matrix similarity `∼_S`. -/
theorem Sq.add_comm_similar {R : Type u} [Semiring R] (A B : Sq R) :
    Sq.Similar (A + B) (B + A) := by
  refine ⟨Nat.add_comm A.dim B.dim,
    permMatrixUnit R (blockSwapEquiv A.dim B.dim), ?_⟩
  change blockDiagMat A.matrix B.matrix =
    permMatrix R (blockSwapEquiv A.dim B.dim) *
      castMatrix (Nat.add_comm A.dim B.dim).symm (Nat.add_comm A.dim B.dim).symm
        (blockDiagMat B.matrix A.matrix) *
      permMatrix R (blockSwapEquiv A.dim B.dim).symm
  exact (blockSwap_blockDiagMat B.matrix A.matrix).symm

/-! ### 2. The Quotient Abelian Monoids `MatBar(R, *)`, `HermBar(R, *)`, `SqBar(R)` -/

/-- Quotient monoid `MatBar(R, *) := Mat(R, *) / ∼_UE` of matrices modulo unitary equivalence. -/
@[expose]
def MatBar (R : Type u) [Semiring R] [StarRing R] : Type u :=
  Quotient (Mat.unitaryEquivSetoid R)

/-- Quotient monoid `HermBar(R, *) := Herm(R, *) / ∼_US` of self-adjoint matrices modulo unitary
similarity. -/
@[expose]
def HermBar (R : Type u) [Semiring R] [StarRing R] : Type u :=
  Quotient (Herm.unitarySimSetoid R)

/-- Quotient monoid `SqBar(R) := Sq(R) / ∼_S` of square matrices modulo similarity. -/
@[expose]
def SqBar (R : Type u) [Semiring R] : Type u :=
  Quotient (Sq.similarSetoid R)

/-- Quotient projection `Mat(R, *) → MatBar(R, *)`. -/
@[expose]
def Mat.toBar {R : Type u} [Semiring R] [StarRing R] (A : Mat R) : MatBar R :=
  Quotient.mk (Mat.unitaryEquivSetoid R) A

/-- Quotient projection `Herm(R, *) → HermBar(R, *)`. -/
@[expose]
def Herm.toBar {R : Type u} [Semiring R] [StarRing R] (A : Herm R) : HermBar R :=
  Quotient.mk (Herm.unitarySimSetoid R) A

/-- Quotient projection `Sq(R) → SqBar(R)`. -/
@[expose]
def Sq.toBar {R : Type u} [Semiring R] (A : Sq R) : SqBar R :=
  Quotient.mk (Sq.similarSetoid R) A

theorem Mat.toBar_eq_iff {R : Type u} [Semiring R] [StarRing R] {A B : Mat R} :
    A.toBar = B.toBar ↔ Mat.UnitaryEquiv A B :=
  Quotient.eq (r := Mat.unitaryEquivSetoid R)

theorem Herm.toBar_eq_iff {R : Type u} [Semiring R] [StarRing R] {A B : Herm R} :
    A.toBar = B.toBar ↔ Herm.UnitarySim A B :=
  Quotient.eq (r := Herm.unitarySimSetoid R)

theorem Sq.toBar_eq_iff {R : Type u} [Semiring R] {A B : Sq R} :
    A.toBar = B.toBar ↔ Sq.Similar A B :=
  Quotient.eq (r := Sq.similarSetoid R)

/-- Zero instance on `MatBar(R, *)`. -/
instance instZeroMatBar {R : Type u} [Semiring R] [StarRing R] : Zero (MatBar R) :=
  ⟨Mat.toBar 0⟩

/-- Addition instance on `MatBar(R, *)` induced by direct sum. -/
instance instAddMatBar {R : Type u} [Semiring R] [StarRing R] : Add (MatBar R) :=
  ⟨Quotient.map₂ (sa := Mat.unitaryEquivSetoid R) (sb := Mat.unitaryEquivSetoid R)
    (sc := Mat.unitaryEquivSetoid R) (· + ·)
    (fun _ _ h₁ _ _ h₂ ↦ Mat.UnitaryEquiv.add h₁ h₂)⟩

@[simp]
theorem Mat.toBar_zero (R : Type u) [Semiring R] [StarRing R] :
    (0 : Mat R).toBar = 0 := rfl

@[simp]
theorem Mat.toBar_add {R : Type u} [Semiring R] [StarRing R] (A B : Mat R) :
    (A + B).toBar = A.toBar + B.toBar := rfl

/-- `MatBar(R, *)` is an abelian monoid under direct sum. -/
instance instAddCommMonoidMatBar {R : Type u} [Semiring R] [StarRing R] :
    AddCommMonoid (MatBar R) where
  zero := 0
  add := (· + ·)
  add_assoc a b c :=
    Quotient.inductionOn₃ (s₁ := Mat.unitaryEquivSetoid R)
      (s₂ := Mat.unitaryEquivSetoid R) (s₃ := Mat.unitaryEquivSetoid R) a b c fun A B C ↦ by
        change (A + B + C).toBar = (A + (B + C)).toBar
        rw [add_assoc]
  zero_add a :=
    Quotient.inductionOn (s := Mat.unitaryEquivSetoid R) a fun A ↦ by
      change (0 + A).toBar = A.toBar
      rw [zero_add]
  add_zero a :=
    Quotient.inductionOn (s := Mat.unitaryEquivSetoid R) a fun A ↦ by
      change (A + 0).toBar = A.toBar
      rw [add_zero]
  add_comm a b :=
    Quotient.inductionOn₂ (s₁ := Mat.unitaryEquivSetoid R)
      (s₂ := Mat.unitaryEquivSetoid R) a b fun A B ↦
        Quotient.sound (s := Mat.unitaryEquivSetoid R) (Mat.add_comm_unitaryEquiv A B)
  nsmul := nsmulRec

/-- Zero instance on `HermBar(R, *)`. -/
instance instZeroHermBar {R : Type u} [Semiring R] [StarRing R] : Zero (HermBar R) :=
  ⟨Herm.toBar 0⟩

/-- Addition instance on `HermBar(R, *)` induced by direct sum. -/
instance instAddHermBar {R : Type u} [Semiring R] [StarRing R] : Add (HermBar R) :=
  ⟨Quotient.map₂ (sa := Herm.unitarySimSetoid R) (sb := Herm.unitarySimSetoid R)
    (sc := Herm.unitarySimSetoid R) (· + ·)
    (fun _ _ h₁ _ _ h₂ ↦ Herm.UnitarySim.add h₁ h₂)⟩

@[simp]
theorem Herm.toBar_zero (R : Type u) [Semiring R] [StarRing R] :
    (0 : Herm R).toBar = 0 := rfl

@[simp]
theorem Herm.toBar_add {R : Type u} [Semiring R] [StarRing R] (A B : Herm R) :
    (A + B).toBar = A.toBar + B.toBar := rfl

/-- `HermBar(R, *)` is an abelian monoid under direct sum. -/
instance instAddCommMonoidHermBar {R : Type u} [Semiring R] [StarRing R] :
    AddCommMonoid (HermBar R) where
  zero := 0
  add := (· + ·)
  add_assoc a b c :=
    Quotient.inductionOn₃ (s₁ := Herm.unitarySimSetoid R)
      (s₂ := Herm.unitarySimSetoid R) (s₃ := Herm.unitarySimSetoid R) a b c fun A B C ↦ by
        change (A + B + C).toBar = (A + (B + C)).toBar
        rw [add_assoc]
  zero_add a :=
    Quotient.inductionOn (s := Herm.unitarySimSetoid R) a fun A ↦ by
      change (0 + A).toBar = A.toBar
      rw [zero_add]
  add_zero a :=
    Quotient.inductionOn (s := Herm.unitarySimSetoid R) a fun A ↦ by
      change (A + 0).toBar = A.toBar
      rw [add_zero]
  add_comm a b :=
    Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid R)
      (s₂ := Herm.unitarySimSetoid R) a b fun A B ↦
        Quotient.sound (s := Herm.unitarySimSetoid R) (Herm.add_comm_unitarySim A B)
  nsmul := nsmulRec

/-- Zero instance on `SqBar(R)`. -/
instance instZeroSqBar {R : Type u} [Semiring R] : Zero (SqBar R) :=
  ⟨Sq.toBar 0⟩

/-- Addition instance on `SqBar(R)` induced by direct sum. -/
instance instAddSqBar {R : Type u} [Semiring R] : Add (SqBar R) :=
  ⟨Quotient.map₂ (sa := Sq.similarSetoid R) (sb := Sq.similarSetoid R)
    (sc := Sq.similarSetoid R) (· + ·)
    (fun _ _ h₁ _ _ h₂ ↦ Sq.Similar.add h₁ h₂)⟩

@[simp]
theorem Sq.toBar_zero (R : Type u) [Semiring R] :
    (0 : Sq R).toBar = 0 := rfl

@[simp]
theorem Sq.toBar_add {R : Type u} [Semiring R] (A B : Sq R) :
    (A + B).toBar = A.toBar + B.toBar := rfl

/-- `SqBar(R)` is an abelian monoid under direct sum. -/
instance instAddCommMonoidSqBar {R : Type u} [Semiring R] :
    AddCommMonoid (SqBar R) where
  zero := 0
  add := (· + ·)
  add_assoc a b c :=
    Quotient.inductionOn₃ (s₁ := Sq.similarSetoid R)
      (s₂ := Sq.similarSetoid R) (s₃ := Sq.similarSetoid R) a b c fun A B C ↦ by
        change (A + B + C).toBar = (A + (B + C)).toBar
        rw [add_assoc]
  zero_add a :=
    Quotient.inductionOn (s := Sq.similarSetoid R) a fun A ↦ by
      change (0 + A).toBar = A.toBar
      rw [zero_add]
  add_zero a :=
    Quotient.inductionOn (s := Sq.similarSetoid R) a fun A ↦ by
      change (A + 0).toBar = A.toBar
      rw [add_zero]
  add_comm a b :=
    Quotient.inductionOn₂ (s₁ := Sq.similarSetoid R)
      (s₂ := Sq.similarSetoid R) a b fun A B ↦
        Quotient.sound (s := Sq.similarSetoid R) (Sq.add_comm_similar A B)
  nsmul := nsmulRec

/-- Dimension homomorphism `SqBar.dimHom : SqBar R →+ ℕ`. -/
@[expose]
def SqBar.dimHom (R : Type u) [Semiring R] : SqBar R →+ ℕ where
  toFun := Quotient.lift (s := Sq.similarSetoid R) Sq.dim (fun _ _ ⟨h, _⟩ ↦ h)
  map_zero' := rfl
  map_add' a b :=
    Quotient.inductionOn₂ (s₁ := Sq.similarSetoid R) (s₂ := Sq.similarSetoid R) a b
      fun _ _ ↦ rfl

@[simp]
theorem SqBar.dimHom_toBar {R : Type u} [Semiring R] (A : Sq R) :
    SqBar.dimHom R A.toBar = A.dim := rfl

/-- Dimension homomorphism `HermBar.dimHom : HermBar R →+ ℕ`. -/
@[expose]
def HermBar.dimHom (R : Type u) [Semiring R] [StarRing R] : HermBar R →+ ℕ where
  toFun := Quotient.lift (s := Herm.unitarySimSetoid R) (fun A : Herm R ↦ A.dim)
    (fun _ _ ⟨h, _⟩ ↦ h)
  map_zero' := rfl
  map_add' a b :=
    Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid R) (s₂ := Herm.unitarySimSetoid R) a b
      fun _ _ ↦ rfl

@[simp]
theorem HermBar.dimHom_toBar {R : Type u} [Semiring R] [StarRing R] (A : Herm R) :
    HermBar.dimHom R A.toBar = A.dim := rfl

/-- Dimension homomorphism `MatBar.dimsHom : MatBar R →+ ℕ × ℕ` sending `[A] ↦ (A.rows, A.cols)`. -/
@[expose]
def MatBar.dimsHom (R : Type u) [Semiring R] [StarRing R] : MatBar R →+ ℕ × ℕ where
  toFun := Quotient.lift (s := Mat.unitaryEquivSetoid R) (fun A : Mat R ↦ (A.rows, A.cols))
    (fun _ _ ⟨hr, hc, _⟩ ↦ Prod.ext hr hc)
  map_zero' := rfl
  map_add' a b :=
    Quotient.inductionOn₂ (s₁ := Mat.unitaryEquivSetoid R) (s₂ := Mat.unitaryEquivSetoid R) a b
      fun _ _ ↦ rfl

@[simp]
theorem MatBar.dimsHom_toBar {R : Type u} [Semiring R] [StarRing R] (A : Mat R) :
    MatBar.dimsHom R A.toBar = (A.rows, A.cols) := rfl

end Papers.arxiv_2112_10247
