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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2105_10455.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Jordan SVD, Polar Decomposition, and Necessary Conditions

This module formalizes Section 5 (and the Section 8 pair characterization) of Ran Gutin,
*"An analogue of the relationship between SVD and pseudoinverse over double-complex matrices"*
(`arXiv:2105.10455`).

## Main definitions and results

- `IsComplexJordanMatrix`: complex Jordan matrices $J \in M_d(\mathbb{C})$ assembled as block
  diagonals of positive-size upper Jordan blocks (`Matrix.jordanNormalMatrix`), together with
  `exists_complexJordanDecomposition` establishing $A = P J P^{-1}$ for every complex square matrix.
- **Definition 5.1 (`IsJordanSVD`, `HasJordanSVD`)**: the Jordan SVD $M = U [J, J] V^*$ of a
  double-complex matrix $M$, where $U, V$ are unitary double-complex matrices and $J$ is a complex
  Jordan matrix.
- **Section 8 pair characterization (`hasJordanSVD_doubleMatrix_iff`)**: $[A, B]$ has a Jordan SVD
  if and only if there exist invertible complex matrices $P, Q$ and a complex Jordan matrix $J$
  such that $A = P J Q^{-1}$ and $B = Q J P^{-1}$.
- **Invertible double-complex matrices (`hasJordanSVD_of_isUnit`)**: every invertible
  double-complex matrix $M = [A, B]$ has a Jordan SVD (Section 5, L358).
- **Necessary conditions and $2 \times 2$ counterexample (Section 5, L363–384)**:
  1. `rank_fst_eq_rank_snd_of_hasJordanSVD`: $\mathrm{rank}(A) = \mathrm{rank}(B)$.
  2. `exists_sq_eq_mul_of_hasJordanSVD`: $\sqrt{A B}$ exists ($\exists R,\, R^2 = A B$).
  3. `exists_sq_eq_snd_mul_fst_of_hasJordanSVD`: $\sqrt{B A}$ exists ($\exists R,\, R^2 = B A$).
  4. `noJordanSVDWitnessA`, `noJordanSVDWitnessB`: the explicit $2 \times 2$ pair satisfying
     conditions 1 and 2 but violating condition 3 and hence having no Jordan SVD.
- **Subsection 5.1 (`IsDoublePolarDecomposition`, `HasDoublePolarDecomposition`, Theorem 5.1)**:
  - `hasJordanSVD_doubleMatrix_self`: the Jordan SVD of $[A, A]$ from the Jordan decomposition of
    $A$.
  - `hasJordanSVD_iff_hasDoublePolarDecomposition` (**Theorem 5.1**): a double-complex matrix has a
    Jordan SVD if and only if it has a polar decomposition $M = U P$ with $U$ unitary and $P$
    Hermitian.
  - `isDoublePolarDecomposition_doubleMatrix_of_algebraicPolar`: connection with the Algebraic
    Polar Decomposition $A = U P$ ($U U^T = I$, $P^T = P$).
- **Subsection 5.2 (Definition 5.3, `IsDoubleNumberJordanSVD`, `HasDoubleNumberJordanSVD`)**:
  real Jordan blocks (`realJordanBlock1`, `realJordanBlock2`), `IsRealJordanMatrix`, and the
  double-number Jordan SVD over `DoubleNumber = SplitComplex ℝ`.
-/

public section

namespace Papers.arxiv_2105_10455

open Matrix
open scoped Polynomial

/-! ### Complex Jordan matrices and Jordan decomposition -/

/-- A $d \times d$ complex matrix $J$ is a complex Jordan matrix if it is a block-diagonal Jordan
normal matrix `Matrix.jordanNormalMatrix r μ hsum` with positive block sizes $r_i > 0$. -/
def IsComplexJordanMatrix {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
    (∀ i, 0 < r i) ∧ J = Matrix.jordanNormalMatrix r μ hsum

theorem isComplexJordanMatrix_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) :
    IsComplexJordanMatrix J =
      ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
        (∀ i, 0 < r i) ∧ J = Matrix.jordanNormalMatrix r μ hsum := by rfl

@[simp]
theorem isComplexJordanMatrix_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    IsComplexJordanMatrix J ↔
      ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
        (∀ i, 0 < r i) ∧ J = Matrix.jordanNormalMatrix r μ hsum := Iff.rfl

private theorem units_inv_eq_nonsing_inv {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (P : (Matrix n n K)ˣ) : (P.val)⁻¹ = P.inv :=
  inv_eq_left_inv P.inv_val

/-- Matrix similarity `Matrix.IsSimilar B A` over a field is equivalent to the existence of an
invertible matrix $P$ such that $A = P B P^{-1}$. -/
theorem isSimilar_iff_exists_isUnit_conj {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) :
    Matrix.IsSimilar B A ↔ ∃ P : Matrix n n K, IsUnit P ∧ A = P * B * P⁻¹ := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.val, P.isUnit, by rw [units_inv_eq_nonsing_inv P, hP]⟩
  · rintro ⟨P, hP, rfl⟩
    have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
    exact ⟨⟨P, P⁻¹, P.mul_nonsing_inv hdet, P.nonsing_inv_mul hdet⟩, rfl⟩

/-- Every $d \times d$ complex matrix $A$ admits a Jordan decomposition $A = P J P^{-1}$ with $P$
invertible and $J$ a complex Jordan matrix. -/
theorem exists_complexJordanDecomposition {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ P J : Matrix (Fin d) (Fin d) ℂ, IsUnit P ∧ IsComplexJordanMatrix J ∧ A = P * J * P⁻¹ := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨P, hP, hA⟩ := (isSimilar_iff_exists_isUnit_conj A _).mp hsim.symm
  exact ⟨P, Matrix.jordanNormalMatrix r μ hsum, hP, ⟨p, r, μ, hsum, hr, rfl⟩, hA⟩

/-! ### Definition 5.1: The Jordan SVD and Section 8 pair characterization -/

/-- **Definition 5.1 (Jordan SVD, L354–356)**: The Jordan SVD of a double-complex matrix $M$ is a
factorisation of the form $M = U [J, J] V^*$ where $J$ is a complex Jordan matrix and $U, V$ are
unitary double-complex matrices. -/
def IsJordanSVD {d : ℕ} (M U : Matrix (Fin d) (Fin d) DoubleComplex)
    (J : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) DoubleComplex) : Prop :=
  IsDoubleUnitary U ∧ IsDoubleUnitary V ∧ IsComplexJordanMatrix J ∧
    M = U * doubleMatrix J J * Vᴴ

theorem isJordanSVD_def {d : ℕ} (M U : Matrix (Fin d) (Fin d) DoubleComplex)
    (J : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) DoubleComplex) :
    IsJordanSVD M U J V = (IsDoubleUnitary U ∧ IsDoubleUnitary V ∧ IsComplexJordanMatrix J ∧
      M = U * doubleMatrix J J * Vᴴ) := by rfl

@[simp]
theorem isJordanSVD_iff {d : ℕ} {M U : Matrix (Fin d) (Fin d) DoubleComplex}
    {J : Matrix (Fin d) (Fin d) ℂ} {V : Matrix (Fin d) (Fin d) DoubleComplex} :
    IsJordanSVD M U J V ↔ IsDoubleUnitary U ∧ IsDoubleUnitary V ∧ IsComplexJordanMatrix J ∧
      M = U * doubleMatrix J J * Vᴴ := Iff.rfl

/-- A double-complex matrix $M$ has a Jordan SVD if there exist unitary double-complex matrices
$U, V$ and a complex Jordan matrix $J$ such that $M = U [J, J] V^*$ (Definition 5.1, L354–356). -/
def HasJordanSVD {d : ℕ} (M : Matrix (Fin d) (Fin d) DoubleComplex) : Prop :=
  ∃ U J V, IsJordanSVD M U J V

theorem hasJordanSVD_def {d : ℕ} (M : Matrix (Fin d) (Fin d) DoubleComplex) :
    HasJordanSVD M = ∃ U J V, IsJordanSVD M U J V := by rfl

@[simp]
theorem hasJordanSVD_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) DoubleComplex} :
    HasJordanSVD M ↔ ∃ U J V, IsJordanSVD M U J V := Iff.rfl

/-- Componentwise expansion of $M = [P, P^{-1}] [J, J] [Q, Q^{-1}]^*$:
$[A, B] = [P, P^{-1}] [J, J] [Q, Q^{-1}]^*$ if and only if $A = P J Q^{-1}$ and
$B = Q J P^{-1}$ (Section 8, L817–828). -/
theorem doubleMatrix_eq_jordan_svd_iff {d : ℕ} (A B P Q J : Matrix (Fin d) (Fin d) ℂ) :
    doubleMatrix A B =
      doubleMatrix P P⁻¹ * doubleMatrix J J * (doubleMatrix Q Q⁻¹)ᴴ ↔
      A = P * J * Q⁻¹ ∧ B = Q * J * P⁻¹ := by
  rw [doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_mul, doubleMatrix_inj,
    ← Matrix.mul_assoc]

/-- **Section 8 pair characterization of the Jordan SVD (L817–828)**:
A double-complex matrix $[A, B]$ has a Jordan SVD if and only if there exist invertible complex
matrices $P, Q$ and a complex Jordan matrix $J$ such that $A = P J Q^{-1}$ and $B = Q J P^{-1}$. -/
theorem hasJordanSVD_doubleMatrix_iff {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    HasJordanSVD (doubleMatrix A B) ↔
      ∃ P Q J : Matrix (Fin d) (Fin d) ℂ,
        IsUnit P ∧ IsUnit Q ∧ IsComplexJordanMatrix J ∧ A = P * J * Q⁻¹ ∧ B = Q * J * P⁻¹ := by
  constructor
  · rintro ⟨U, J, V, hU, hV, hJ, hM⟩
    obtain ⟨P, hP, rfl⟩ := (isDoubleUnitary_iff_exists_isUnit U).mp hU
    obtain ⟨Q, hQ, rfl⟩ := (isDoubleUnitary_iff_exists_isUnit V).mp hV
    obtain ⟨hA, hB⟩ := (doubleMatrix_eq_jordan_svd_iff A B P Q J).mp hM
    exact ⟨P, Q, J, hP, hQ, hJ, hA, hB⟩
  · rintro ⟨P, Q, J, hP, hQ, hJ, hA, hB⟩
    exact ⟨doubleMatrix P P⁻¹, J, doubleMatrix Q Q⁻¹, isDoubleUnitary_doubleMatrix_inv hP,
      isDoubleUnitary_doubleMatrix_inv hQ, hJ,
      (doubleMatrix_eq_jordan_svd_iff A B P Q J).mpr ⟨hA, hB⟩⟩

/-! ### Subsection 5.1: Generalization of Jordan decomposition and Polar decomposition -/

/-- If $A = P J P^{-1}$ is a Jordan decomposition of a complex matrix $A$, then
$[A, A] = U [J, J] V^*$ with $U = V = [P, P^{-1}]$ is a Jordan SVD of the Hermitian double-complex
matrix $[A, A]$ (Section 5.1, L392). -/
theorem isJordanSVD_doubleMatrix_self_of_jordanDecomposition {d : ℕ}
    {A P J : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsUnit P) (hJ : IsComplexJordanMatrix J) (hA : A = P * J * P⁻¹) :
    IsJordanSVD (doubleMatrix A A) (doubleMatrix P P⁻¹) J (doubleMatrix P P⁻¹) :=
  ⟨isDoubleUnitary_doubleMatrix_inv hP, isDoubleUnitary_doubleMatrix_inv hP, hJ,
    (doubleMatrix_eq_jordan_svd_iff A A P P J).mpr ⟨hA, hA⟩⟩

/-- Every Hermitian double-complex matrix $[A, A]$ has a Jordan SVD, generalizing the complex
Jordan decomposition (Section 5.1, L392). -/
theorem hasJordanSVD_doubleMatrix_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasJordanSVD (doubleMatrix A A) := by
  obtain ⟨P, J, hP, hJ, hA⟩ := exists_complexJordanDecomposition A
  exact ⟨doubleMatrix P P⁻¹, J, doubleMatrix P P⁻¹,
    isJordanSVD_doubleMatrix_self_of_jordanDecomposition hP hJ hA⟩

/-- A diagonal complex matrix `Matrix.diagonal s` is a complex Jordan matrix with $d$ blocks of
size $1 \times 1$. -/
theorem isComplexJordanMatrix_diagonal {d : ℕ} (s : Fin d → ℂ) :
    IsComplexJordanMatrix (Matrix.diagonal s) := by
  let r : Fin d → ℕ := fun _ ↦ 1
  have hsum : ∑ i : Fin d, r i = d := by simp [r]
  refine ⟨d, r, s, hsum, fun _ ↦ Nat.zero_lt_one, ?_⟩
  have hcast (k : Fin d) : Fin.cast hsum (finSigmaFinEquiv ⟨k, (0 : Fin (r k))⟩) = k :=
    Fin.ext (by simp [r, finSigmaFinEquiv_apply])
  ext a b
  conv_lhs => rw [← hcast a, ← hcast b]
  conv_rhs => rw [← hcast a, ← hcast b]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.jordanNormalMatrix_apply_same, hcast a, Matrix.diagonal_apply_eq,
      Matrix.upperJordanBlock_apply_diag]
  · rw [Matrix.jordanNormalMatrix_apply_ne r s hsum hab, hcast a, hcast b,
      Matrix.diagonal_apply_ne _ hab]

/-- The Jordan SVD generalizes the ordinary SVD of a complex matrix $A = U D V^*$ with complex
unitary $U, V$ ($U^* U = I$, $V^* V = I$) and real diagonal $D$: a Jordan SVD of $[A, A^*]$ is
$[U, U^*] [D, D] [V, V^*]^*$ (Section 5.1, L394). -/
theorem isJordanSVD_doubleMatrix_conjTranspose_of_complexSVD {d : ℕ}
    {A U V : Matrix (Fin d) (Fin d) ℂ} (s : Fin d → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hA : A = U * (Matrix.diagonal s).map Complex.ofReal * Vᴴ) :
    let D : Matrix (Fin d) (Fin d) ℂ := (Matrix.diagonal s).map Complex.ofReal
    IsJordanSVD (doubleMatrix A Aᴴ) (doubleMatrix U Uᴴ) D (doubleMatrix V Vᴴ) := by
  intro D
  have hD_diag : D = Matrix.diagonal (fun i ↦ (s i : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [D, h]
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases h : i = j <;> simp [hD_diag, Matrix.conjTranspose_apply, h, eq_comm]
  refine ⟨(isDoubleUnitary_doubleMatrix_iff U Uᴴ).mpr hU,
    (isDoubleUnitary_doubleMatrix_iff V Vᴴ).mpr hV,
    hD_diag ▸ isComplexJordanMatrix_diagonal (fun i ↦ (s i : ℂ)), ?_⟩
  rw [doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_mul, doubleMatrix_inj]
  refine ⟨hA, ?_⟩
  calc
    Aᴴ = (U * D * Vᴴ)ᴴ := by rw [hA]
    _ = V * (Dᴴ * Uᴴ) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = V * (D * Uᴴ) := by rw [hD_herm]

/-- **Definition 5.2 (Polar decomposition, L396)**: The polar decomposition of a double-complex
matrix $M$ is a factorisation of the form $M = U P$ where $U$ is unitary and $P$ is Hermitian. -/
def IsDoublePolarDecomposition {d : ℕ}
    (M U P : Matrix (Fin d) (Fin d) DoubleComplex) : Prop :=
  IsDoubleUnitary U ∧ P.IsHermitian ∧ M = U * P

theorem isDoublePolarDecomposition_def {d : ℕ}
    (M U P : Matrix (Fin d) (Fin d) DoubleComplex) :
    IsDoublePolarDecomposition M U P = (IsDoubleUnitary U ∧ P.IsHermitian ∧ M = U * P) := by rfl

@[simp]
theorem isDoublePolarDecomposition_iff {d : ℕ}
    {M U P : Matrix (Fin d) (Fin d) DoubleComplex} :
    IsDoublePolarDecomposition M U P ↔ IsDoubleUnitary U ∧ P.IsHermitian ∧ M = U * P := Iff.rfl

/-- A double-complex matrix $M$ has a polar decomposition if there exist a unitary double-complex
matrix $U$ and a Hermitian double-complex matrix $P$ such that $M = U P$
(Definition 5.2, L396). -/
def HasDoublePolarDecomposition {d : ℕ} (M : Matrix (Fin d) (Fin d) DoubleComplex) : Prop :=
  ∃ U P, IsDoublePolarDecomposition M U P

theorem hasDoublePolarDecomposition_def {d : ℕ}
    (M : Matrix (Fin d) (Fin d) DoubleComplex) :
    HasDoublePolarDecomposition M = ∃ U P, IsDoublePolarDecomposition M U P := by rfl

@[simp]
theorem hasDoublePolarDecomposition_iff {d : ℕ}
    {M : Matrix (Fin d) (Fin d) DoubleComplex} :
    HasDoublePolarDecomposition M ↔ ∃ U P, IsDoublePolarDecomposition M U P := Iff.rfl

/-- **Theorem 5.1 (L398–403)**: A double-complex matrix $M$ has a Jordan SVD if and only if it has
a polar decomposition. -/
theorem hasJordanSVD_iff_hasDoublePolarDecomposition {d : ℕ}
    (M : Matrix (Fin d) (Fin d) DoubleComplex) :
    HasJordanSVD M ↔ HasDoublePolarDecomposition M := by
  constructor
  · rintro ⟨W, J, V, hW, hV, _hJ, rfl⟩
    refine ⟨W * Vᴴ, V * doubleMatrix J J * Vᴴ, hW.mul hV.conjTranspose,
      by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc], ?_⟩
    calc
      W * doubleMatrix J J * Vᴴ = W * (Vᴴ * V) * doubleMatrix J J * Vᴴ := by
        rw [isDoubleUnitary_iff.mp hV, Matrix.mul_one]
      _ = (W * Vᴴ) * (V * doubleMatrix J J * Vᴴ) := by simp only [Matrix.mul_assoc]
  · rintro ⟨U, P, hU, hP, rfl⟩
    obtain ⟨A, rfl⟩ := (isHermitian_iff_exists_eq_doubleMatrix P).mp hP
    obtain ⟨Q, J, hQ, hJ, hA⟩ := exists_complexJordanDecomposition A
    have hV : IsDoubleUnitary (doubleMatrix Q Q⁻¹) := isDoubleUnitary_doubleMatrix_inv hQ
    have hAA := (isJordanSVD_doubleMatrix_self_of_jordanDecomposition hQ hJ hA).2.2.2
    refine ⟨U * doubleMatrix Q Q⁻¹, J, doubleMatrix Q Q⁻¹, hU.mul hV, hV, hJ, ?_⟩
    rw [hAA, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The double-complex polar decomposition generalizes the Algebraic Polar Decomposition
$A = U P$ ($U U^T = I$, $P = P^T$) of a complex matrix $A$: for $M = [A, A^T]$, a polar
decomposition is $[A, A^T] = [U, U^T] [P, P]$ (Section 5.1, L405). -/
theorem isDoublePolarDecomposition_doubleMatrix_of_algebraicPolar {d : ℕ}
    {A U P : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᵀ = 1) (hP : P.IsSymm) (hA : A = U * P) :
    IsDoublePolarDecomposition
      (doubleMatrix A Aᵀ) (doubleMatrix U Uᵀ) (doubleMatrix P P) := by
  refine ⟨(isDoubleUnitary_doubleMatrix_iff U Uᵀ).mpr (mul_eq_one_comm.mp hU),
    (isHermitian_doubleMatrix_iff P P).mpr rfl, ?_⟩
  rw [doubleMatrix_mul, doubleMatrix_inj]
  exact ⟨hA, by rw [hA, Matrix.transpose_mul, hP.eq]⟩

/-! ### Invertible double-complex matrices have a Jordan SVD (Section 5, L358) -/

/-- A double / double-complex matrix $[A, B]$ is invertible if and only if both $A$ and $B$ are
invertible. -/
@[simp]
theorem isUnit_doubleMatrix_iff {K n : Type*} [Field K] [NeZero (2 : K)]
    [Fintype n] [DecidableEq n] (A B : Matrix n n K) :
    IsUnit (doubleMatrix A B) ↔ IsUnit A ∧ IsUnit B := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : doubleMatrix A B * u.inv = 1 := hu ▸ u.val_inv
    have h2 : u.inv * doubleMatrix A B = 1 := hu ▸ u.inv_val
    exact ⟨isUnit_iff_exists.mpr ⟨fstMat u.inv,
        by simpa using congrArg fstMat h1, by simpa using congrArg fstMat h2⟩,
      isUnit_iff_exists.mpr ⟨sndMat u.inv,
        by simpa using congrArg sndMat h2, by simpa using congrArg sndMat h1⟩⟩
  · rintro ⟨hA, hB⟩
    have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
    have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
    refine isUnit_iff_exists.mpr ⟨doubleMatrix A⁻¹ B⁻¹, ?_, ?_⟩
    · rw [doubleMatrix_mul, A.mul_nonsing_inv hdetA, B.nonsing_inv_mul hdetB, doubleMatrix_one]
    · rw [doubleMatrix_mul, A.nonsing_inv_mul hdetA, B.mul_nonsing_inv hdetB, doubleMatrix_one]

private theorem eigenvalue_ne_zero_of_isUnit_jordanNormalMatrix {p d : ℕ}
    {r : Fin p → ℕ} {μ : Fin p → ℂ} (hsum : ∑ i, r i = d) (hr : ∀ i, 0 < r i)
    (hJ : IsUnit (Matrix.jordanNormalMatrix r μ hsum)) (i : Fin p) :
    μ i ≠ 0 := by
  intro hμ
  have hdet : IsUnit (Matrix.jordanNormalMatrix r μ hsum).det := (isUnit_iff_isUnit_det _).mp hJ
  have hzero : (Matrix.jordanNormalMatrix r μ hsum).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
    let a : Fin d := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    change Matrix.jordanNormalMatrix r μ hsum
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)) = 0
    rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag, hμ]
  exact not_isUnit_zero (hzero ▸ hdet)

private theorem isSimilar_upperJordanBlock_sq {r : ℕ} {ν : ℂ} (hν : ν ≠ 0) :
    Matrix.IsSimilar ((Matrix.upperJordanBlock r ν) ^ 2)
      (Matrix.upperJordanBlock r (ν ^ 2)) := by
  let p : ℂ[X] := Polynomial.X ^ 2
  have haeval : Polynomial.aeval (Matrix.upperJordanBlock r ν) p =
      (Matrix.upperJordanBlock r ν) ^ 2 := by simp [p]
  have htri : ((Matrix.upperJordanBlock r ν) ^ 2).IsUpperTriangular := by
    rw [← haeval]; exact Matrix.aeval_upperJordanBlock_isUpperTriangular r ν p
  have hdiag (k : Fin r) : ((Matrix.upperJordanBlock r ν) ^ 2) k k = ν ^ 2 := by
    rw [← haeval, Matrix.aeval_upperJordanBlock_diag]; simp [p]
  have hsuper (k l : Fin r) (hkl : (l : ℕ) = (k : ℕ) + 1) :
      ((Matrix.upperJordanBlock r ν) ^ 2) k l = 2 * ν := by
    rw [← haeval, Matrix.aeval_upperJordanBlock_superdiag r ν p hkl]
    simp [p, Polynomial.derivative_pow]
  exact Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero
    ((Matrix.upperJordanBlock r ν) ^ 2) htri (ν ^ 2) (2 * ν) hdiag hsuper
    (mul_ne_zero two_ne_zero hν)

/-- Every invertible complex matrix $C$ is similar to the square $J^2$ of an invertible complex
Jordan matrix $J$. -/
theorem exists_complexJordanMatrix_isSimilar_sq_of_isUnit {d : ℕ}
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : IsUnit C) :
    ∃ J : Matrix (Fin d) (Fin d) ℂ,
      IsComplexJordanMatrix J ∧ IsUnit J ∧ Matrix.IsSimilar (J ^ 2) C := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix C
  have hJ₀_unit : IsUnit (Matrix.jordanNormalMatrix r μ hsum) := hsim.isUnit_iff.mp hC
  have hμ_ne (i : Fin p) : μ i ≠ 0 :=
    eigenvalue_ne_zero_of_isUnit_jordanNormalMatrix hsum hr hJ₀_unit i
  choose ν hν using fun i : Fin p ↦ IsAlgClosed.exists_pow_nat_eq (μ i) (by decide : 0 < 2)
  have hν_ne (i : Fin p) : ν i ≠ 0 := fun h0 ↦
    hμ_ne i (by rw [← hν i, h0, zero_pow (by decide)])
  let J : Matrix (Fin d) (Fin d) ℂ := Matrix.jordanNormalMatrix r ν hsum
  have hJ_sq_sim : Matrix.IsSimilar (J ^ 2) (Matrix.jordanNormalMatrix r μ hsum) := by
    change Matrix.IsSimilar
      ((Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (ν i))) ^ 2)
      (Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (μ i)))
    rw [← Matrix.sigmaBlockDiag_pow]
    exact Matrix.isSimilar_sigmaBlockDiag r hsum fun i ↦
      hν i ▸ isSimilar_upperJordanBlock_sq (hν_ne i)
  have hJC : Matrix.IsSimilar (J ^ 2) C := hJ_sq_sim.trans hsim.symm
  have hJ2_unit : IsUnit (J ^ 2) := hJC.isUnit_iff.mpr hC
  exact ⟨J, ⟨p, r, ν, hsum, hr, rfl⟩,
    isUnit_of_mul_isUnit_left (sq J ▸ hJ2_unit), hJC⟩

/-- If $A$ and $B$ are invertible $d \times d$ complex matrices, then $[A, B]$ has a Jordan SVD
(Section 5, L358). -/
theorem hasJordanSVD_doubleMatrix_of_isUnit {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    HasJordanSVD (doubleMatrix A B) := by
  obtain ⟨J, hJ_jordan, hJ_unit, ⟨uP, huP⟩⟩ :=
    exists_complexJordanMatrix_isSimilar_sq_of_isUnit (hA.mul hB)
  let uA : (Matrix (Fin d) (Fin d) ℂ)ˣ := hA.unit
  let uJ : (Matrix (Fin d) (Fin d) ℂ)ˣ := hJ_unit.unit
  let uQ : (Matrix (Fin d) (Fin d) ℂ)ˣ := uA⁻¹ * uP * uJ
  refine (hasJordanSVD_doubleMatrix_iff A B).mpr
    ⟨uP.val, uQ.val, J, uP.isUnit, uQ.isUnit, hJ_jordan, ?_, ?_⟩
  · rw [units_inv_eq_nonsing_inv uQ]
    have hQinv : uQ.inv = uJ.inv * uP.inv * uA.val := by
      change (uQ⁻¹).val = _
      dsimp only [uQ]
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
      exact (Matrix.mul_assoc _ _ _).symm
    rw [hQinv]
    symm
    calc
      uP.val * J * (uJ.inv * uP.inv * uA.val) =
          uP.val * (uJ.val * uJ.inv) * uP.inv * uA.val := by
        change uP.val * uJ.val * (uJ.inv * uP.inv * uA.val) = _
        simp only [Matrix.mul_assoc]
      _ = (uP.val * uP.inv) * uA.val := by rw [uJ.val_inv, Matrix.mul_one]
      _ = A := by rw [uP.val_inv, Matrix.one_mul]; rfl
  · rw [units_inv_eq_nonsing_inv uP]
    have hQval : uQ.val = uA.inv * uP.val * J := rfl
    rw [hQval]
    symm
    calc
      uA.inv * uP.val * J * J * uP.inv = uA.inv * (uP.val * J ^ 2 * uP.inv) := by
        rw [sq]; simp only [Matrix.mul_assoc]
      _ = uA.inv * (uA.val * B) := by rw [huP]; rfl
      _ = B := by rw [← Matrix.mul_assoc, uA.inv_val, Matrix.one_mul]

/-- All non-singular double-complex matrices have a Jordan SVD (Section 5, L358). -/
theorem hasJordanSVD_of_isUnit {d : ℕ}
    {M : Matrix (Fin d) (Fin d) DoubleComplex} (hM : IsUnit M) :
    HasJordanSVD M := by
  have hM' : IsUnit (doubleMatrix (fstMat M) (sndMat M)) := by rwa [doubleMatrix_fstMat_sndMat]
  obtain ⟨hA, hB⟩ := (isUnit_doubleMatrix_iff (fstMat M) (sndMat M)).mp hM'
  rw [← doubleMatrix_fstMat_sndMat M]
  exact hasJordanSVD_doubleMatrix_of_isUnit hA hB

/-! ### Three necessary conditions for a Jordan SVD and the $2 \times 2$ counterexample -/

/-- **Necessary condition 1 for Jordan SVD (Section 5, L370)**:
If $[A, B]$ has a Jordan SVD, then $\mathrm{rank}(A) = \mathrm{rank}(B)$. -/
theorem rank_fst_eq_rank_snd_of_hasJordanSVD {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : HasJordanSVD (doubleMatrix A B)) :
    A.rank = B.rank := by
  obtain ⟨P, Q, J, hP, hQ, _hJ, rfl, rfl⟩ := (hasJordanSVD_doubleMatrix_iff A B).mp h
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hPinv : IsUnit P⁻¹.det := (isUnit_iff_isUnit_det P⁻¹).mp
    (isUnit_iff_exists.mpr ⟨P, P.nonsing_inv_mul hPdet, P.mul_nonsing_inv hPdet⟩)
  have hQinv : IsUnit Q⁻¹.det := (isUnit_iff_isUnit_det Q⁻¹).mp
    (isUnit_iff_exists.mpr ⟨Q, Q.nonsing_inv_mul hQdet, Q.mul_nonsing_inv hQdet⟩)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q⁻¹ (P * J) hQinv,
    Matrix.rank_mul_eq_right_of_isUnit_det P J hPdet,
    Matrix.rank_mul_eq_left_of_isUnit_det P⁻¹ (Q * J) hPinv,
    Matrix.rank_mul_eq_right_of_isUnit_det Q J hQdet]

/-- **Necessary condition 2 for Jordan SVD (Section 5, L372)**:
If $[A, B]$ has a Jordan SVD, then $\sqrt{A B}$ exists (there is a matrix $R$ with $R^2 = A B$). -/
theorem exists_sq_eq_mul_of_hasJordanSVD {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : HasJordanSVD (doubleMatrix A B)) :
    ∃ R : Matrix (Fin d) (Fin d) ℂ, R ^ 2 = A * B := by
  obtain ⟨P, Q, J, hP, hQ, _hJ, rfl, rfl⟩ := (hasJordanSVD_doubleMatrix_iff A B).mp h
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨P * J * P⁻¹, ?_⟩
  calc
    (P * J * P⁻¹) ^ 2 = P * J * (P⁻¹ * P) * J * P⁻¹ := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = P * J * (Q⁻¹ * Q) * J * P⁻¹ := by
      rw [P.nonsing_inv_mul hPdet, Q.nonsing_inv_mul hQdet]
    _ = (P * J * Q⁻¹) * (Q * J * P⁻¹) := by simp only [Matrix.mul_assoc]

/-- **Necessary condition 3 for Jordan SVD (Section 5, L374)**:
If $[A, B]$ has a Jordan SVD, then $\sqrt{B A}$ exists (there is a matrix $R$ with $R^2 = B A$). -/
theorem exists_sq_eq_snd_mul_fst_of_hasJordanSVD {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : HasJordanSVD (doubleMatrix A B)) :
    ∃ R : Matrix (Fin d) (Fin d) ℂ, R ^ 2 = B * A := by
  obtain ⟨P, Q, J, hP, hQ, _hJ, rfl, rfl⟩ := (hasJordanSVD_doubleMatrix_iff A B).mp h
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨Q * J * Q⁻¹, ?_⟩
  calc
    (Q * J * Q⁻¹) ^ 2 = Q * J * (Q⁻¹ * Q) * J * Q⁻¹ := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = Q * J * (P⁻¹ * P) * J * Q⁻¹ := by
      rw [Q.nonsing_inv_mul hQdet, P.nonsing_inv_mul hPdet]
    _ = (Q * J * P⁻¹) * (P * J * Q⁻¹) := by simp only [Matrix.mul_assoc]

/-- The matrix $A = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ in the counterexample showing
that conditions 1 and 2 do not imply condition 3 or the existence of a Jordan SVD
(Section 5, L380). -/
def noJordanSVDWitnessA : Matrix (Fin 2) (Fin 2) ℂ := ![![(0 : ℂ), 0], ![0, 1]]

/-- The matrix $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ in the counterexample showing
that conditions 1 and 2 do not imply condition 3 or the existence of a Jordan SVD
(Section 5, L381). -/
def noJordanSVDWitnessB : Matrix (Fin 2) (Fin 2) ℂ := ![![(0 : ℂ), 1], ![0, 0]]

theorem noJordanSVDWitnessA_def : noJordanSVDWitnessA = ![![(0 : ℂ), 0], ![0, 1]] := by rfl

theorem noJordanSVDWitnessB_def : noJordanSVDWitnessB = ![![(0 : ℂ), 1], ![0, 0]] := by rfl

/-- The counterexample pair $(A, B)$ satisfies necessary condition 1:
$\mathrm{rank}(A) = \mathrm{rank}(B)$ (Section 5, L382). -/
theorem rank_noJordanSVDWitnessA_eq_rank_B :
    noJordanSVDWitnessA.rank = noJordanSVDWitnessB.rank := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := ![![(0 : ℂ), 1], ![1, 0]]
  have hSB : S * noJordanSVDWitnessA = noJordanSVDWitnessB := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, noJordanSVDWitnessA, noJordanSVDWitnessB]
  have hSdet : IsUnit S.det := by
    have hdet : S.det = -1 := by rw [Matrix.det_fin_two]; simp [S]
    exact hdet ▸ isUnit_one.neg
  rw [← hSB, Matrix.rank_mul_eq_right_of_isUnit_det S noJordanSVDWitnessA hSdet]

/-- The counterexample pair $(A, B)$ satisfies necessary condition 2:
$\sqrt{A B}$ exists since $A B = 0 = 0^2$ (Section 5, L382). -/
theorem exists_sq_eq_noJordanSVDWitnessA_mul_B :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R ^ 2 = noJordanSVDWitnessA * noJordanSVDWitnessB := by
  refine ⟨0, ?_⟩
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [noJordanSVDWitnessA, noJordanSVDWitnessB]

/-- The counterexample pair $(A, B)$ violates necessary condition 3:
$B A = B$ is a $2 \times 2$ nilpotent Jordan block of order $2$ and has no matrix square root
(Section 5, L382–383). -/
theorem not_exists_sq_eq_noJordanSVDWitnessB_mul_A :
    ¬ ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R ^ 2 = noJordanSVDWitnessB * noJordanSVDWitnessA := by
  rintro ⟨R, hR⟩
  have hBA : noJordanSVDWitnessB * noJordanSVDWitnessA = noJordanSVDWitnessB := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [noJordanSVDWitnessA, noJordanSVDWitnessB]
  rw [sq, hBA] at hR
  have hentry (i j : Fin 2) :
      R i 0 * R 0 j + R i 1 * R 1 j = noJordanSVDWitnessB i j := by
    have h := congr_fun (congr_fun hR i) j
    rwa [Matrix.mul_apply, Fin.sum_univ_two] at h
  have h00 : R 0 0 * R 0 0 + R 0 1 * R 1 0 = 0 := by simpa [noJordanSVDWitnessB] using hentry 0 0
  have h01 : R 0 0 * R 0 1 + R 0 1 * R 1 1 = 1 := by simpa [noJordanSVDWitnessB] using hentry 0 1
  have h10 : R 1 0 * R 0 0 + R 1 1 * R 1 0 = 0 := by simpa [noJordanSVDWitnessB] using hentry 1 0
  have h11 : R 1 0 * R 0 1 + R 1 1 * R 1 1 = 0 := by simpa [noJordanSVDWitnessB] using hentry 1 1
  have hc : R 1 0 = 0 := by
    have hrel : R 1 0 * (R 0 0 * R 0 1 + R 0 1 * R 1 1) =
        R 0 1 * (R 1 0 * R 0 0 + R 1 1 * R 1 0) := by ring
    rw [h01, h10, mul_one, mul_zero] at hrel
    exact hrel
  have ha : R 0 0 = 0 := mul_self_eq_zero.mp (by rw [hc, mul_zero, add_zero] at h00; exact h00)
  have hd : R 1 1 = 0 := mul_self_eq_zero.mp (by rw [hc, zero_mul, zero_add] at h11; exact h11)
  rw [ha, hd, zero_mul, mul_zero, add_zero] at h01
  exact zero_ne_one h01

/-- Consequently, $[A, B]$ for `noJordanSVDWitnessA` and `noJordanSVDWitnessB` does not have a
Jordan SVD despite satisfying conditions 1 and 2 (Section 5, L379–384). -/
theorem not_hasJordanSVD_noJordanSVDWitness :
    ¬ HasJordanSVD (doubleMatrix noJordanSVDWitnessA noJordanSVDWitnessB) :=
  fun h ↦ not_exists_sq_eq_noJordanSVDWitnessB_mul_A
    (exists_sq_eq_snd_mul_fst_of_hasJordanSVD h)

/-! ### Subsection 5.2: Double-number Jordan SVD (Definition 5.3, L411–423) -/

/-- A real Jordan block of the first kind `realJordanBlock1 r a` of size $r \times r$ for a real
eigenvalue $a \in \mathbb{R}$, equal to `Matrix.upperJordanBlock r a` (Section 5.2, L411–419). -/
def realJordanBlock1 (r : ℕ) (a : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.upperJordanBlock r a

theorem realJordanBlock1_def (r : ℕ) (a : ℝ) :
    realJordanBlock1 r a = Matrix.upperJordanBlock r a := by rfl

@[simp]
theorem realJordanBlock1_apply (r : ℕ) (a : ℝ) (i j : Fin r) :
    realJordanBlock1 r a i j =
      if i = j then a else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
  Matrix.upperJordanBlock_apply r a i j

/-- A real Jordan block of the second kind `realJordanBlock2 r a b` of size $2r \times 2r$ for a
conjugate pair of complex eigenvalues $a \pm b i$, having $2 \times 2$ blocks
$\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$ on the main block diagonal and $I_2$ on the first
block superdiagonal (Section 5.2, L411–419). -/
def realJordanBlock2 (r : ℕ) (a b : ℝ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  Matrix.of fun (i j : Fin (2 * r)) ↦
    if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if i = j then a else if (i : ℕ) % 2 = 0 then -b else b
    else if (j : ℕ) = (i : ℕ) + 2 then 1 else 0

theorem realJordanBlock2_def (r : ℕ) (a b : ℝ) :
    realJordanBlock2 r a b =
      Matrix.of fun (i j : Fin (2 * r)) ↦
        if (i : ℕ) / 2 = (j : ℕ) / 2 then
          if i = j then a else if (i : ℕ) % 2 = 0 then -b else b
        else if (j : ℕ) = (i : ℕ) + 2 then 1 else 0 := by rfl

@[simp]
theorem realJordanBlock2_apply (r : ℕ) (a b : ℝ) (i j : Fin (2 * r)) :
    realJordanBlock2 r a b i j =
      if (i : ℕ) / 2 = (j : ℕ) / 2 then
        if i = j then a else if (i : ℕ) % 2 = 0 then -b else b
      else if (j : ℕ) = (i : ℕ) + 2 then 1 else 0 := by rfl

/-- For $r = 1$, `realJordanBlock2 1 a b` is the $2 \times 2$ real rotation-scaling block
$\begin{bmatrix} a & -b \\ b & a \end{bmatrix}$ displayed in Section 5.2 (L414). -/
@[simp]
theorem realJordanBlock2_one (a b : ℝ) :
    realJordanBlock2 1 a b = ![![a, -b], ![b, a]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- An $m \times m$ real matrix $B$ is an elementary real Jordan block if $m > 0$ and either $B$ is
a real Jordan block `realJordanBlock1 m a` for a real eigenvalue $a \in \mathbb{R}$, or $m = 2 r$
and $B$ is a real Jordan block `realJordanBlock2 r a b` ($b \neq 0$) for a non-real conjugate pair
$a \pm b i$ (Section 5.2, L411–419). -/
def IsRealJordanBlock {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  0 < m ∧ ((∃ a : ℝ, B = realJordanBlock1 m a) ∨
    ∃ (r : ℕ) (a b : ℝ) (hm : 2 * r = m),
      b ≠ 0 ∧ B = (realJordanBlock2 r a b).reindex (finCongr hm) (finCongr hm))

theorem isRealJordanBlock_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    IsRealJordanBlock B = (0 < m ∧ ((∃ a : ℝ, B = realJordanBlock1 m a) ∨
      ∃ (r : ℕ) (a b : ℝ) (hm : 2 * r = m),
        b ≠ 0 ∧ B = (realJordanBlock2 r a b).reindex (finCongr hm) (finCongr hm))) := by rfl

@[simp]
theorem isRealJordanBlock_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} :
    IsRealJordanBlock B ↔ 0 < m ∧ ((∃ a : ℝ, B = realJordanBlock1 m a) ∨
      ∃ (r : ℕ) (a b : ℝ) (hm : 2 * r = m),
        b ≠ 0 ∧ B = (realJordanBlock2 r a b).reindex (finCongr hm) (finCongr hm)) := Iff.rfl

/-- A $d \times d$ real matrix $J$ is a real Jordan matrix if it is a block-diagonal direct sum
(`Matrix.sigmaBlockDiag`) of elementary real Jordan blocks (Section 5.2, L411–423). -/
def IsRealJordanMatrix {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ),
    (∀ i, IsRealJordanBlock (B i)) ∧ J = Matrix.sigmaBlockDiag r hsum B

theorem isRealJordanMatrix_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    IsRealJordanMatrix J =
      ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
        (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ),
        (∀ i, IsRealJordanBlock (B i)) ∧ J = Matrix.sigmaBlockDiag r hsum B := by rfl

@[simp]
theorem isRealJordanMatrix_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} :
    IsRealJordanMatrix J ↔
      ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = d)
        (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ),
        (∀ i, IsRealJordanBlock (B i)) ∧ J = Matrix.sigmaBlockDiag r hsum B := Iff.rfl

/-- Every split real Jordan normal matrix `Matrix.jordanNormalMatrix r μ hsum` with positive block
sizes is a real Jordan matrix. -/
theorem isRealJordanMatrix_jordanNormalMatrix {p d : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℝ) (hsum : ∑ i, r i = d) (hr : ∀ i, 0 < r i) :
    IsRealJordanMatrix (Matrix.jordanNormalMatrix r μ hsum) :=
  ⟨p, r, hsum, fun i ↦ realJordanBlock1 (r i) (μ i),
    fun i ↦ ⟨hr i, Or.inl ⟨μ i, rfl⟩⟩, rfl⟩

/-- **Definition 5.3 (Double-number Jordan SVD, L421–423)**: The double-number Jordan SVD of a
double matrix $M \in M_d(\mathrm{DoubleNumber})$ is a factorisation of the form
$M = U [J, J] V^*$ where $J$ is a real Jordan matrix and $U, V$ are unitary double matrices. -/
def IsDoubleNumberJordanSVD {d : ℕ} (M U : Matrix (Fin d) (Fin d) DoubleNumber)
    (J : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) DoubleNumber) : Prop :=
  IsDoubleUnitary U ∧ IsDoubleUnitary V ∧ IsRealJordanMatrix J ∧
    M = U * doubleMatrix J J * Vᴴ

theorem isDoubleNumberJordanSVD_def {d : ℕ} (M U : Matrix (Fin d) (Fin d) DoubleNumber)
    (J : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin d) DoubleNumber) :
    IsDoubleNumberJordanSVD M U J V = (IsDoubleUnitary U ∧ IsDoubleUnitary V ∧
      IsRealJordanMatrix J ∧ M = U * doubleMatrix J J * Vᴴ) := by rfl

@[simp]
theorem isDoubleNumberJordanSVD_iff {d : ℕ} {M U : Matrix (Fin d) (Fin d) DoubleNumber}
    {J : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin d) DoubleNumber} :
    IsDoubleNumberJordanSVD M U J V ↔ IsDoubleUnitary U ∧ IsDoubleUnitary V ∧
      IsRealJordanMatrix J ∧ M = U * doubleMatrix J J * Vᴴ := Iff.rfl

/-- A double matrix $M \in M_d(\mathrm{DoubleNumber})$ has a double-number Jordan SVD if there
exist unitary double matrices $U, V$ and a real Jordan matrix $J$ such that $M = U [J, J] V^*$
(Definition 5.3, L421–423). -/
def HasDoubleNumberJordanSVD {d : ℕ} (M : Matrix (Fin d) (Fin d) DoubleNumber) : Prop :=
  ∃ U J V, IsDoubleNumberJordanSVD M U J V

theorem hasDoubleNumberJordanSVD_def {d : ℕ} (M : Matrix (Fin d) (Fin d) DoubleNumber) :
    HasDoubleNumberJordanSVD M = ∃ U J V, IsDoubleNumberJordanSVD M U J V := by rfl

@[simp]
theorem hasDoubleNumberJordanSVD_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) DoubleNumber} :
    HasDoubleNumberJordanSVD M ↔ ∃ U J V, IsDoubleNumberJordanSVD M U J V := Iff.rfl

/-- Componentwise pair characterization of the double-number Jordan SVD of $[A, B]$:
$[A, B]$ has a double-number Jordan SVD if and only if there exist invertible real matrices $P, Q$
and a real Jordan matrix $J$ such that $A = P J Q^{-1}$ and $B = Q J P^{-1}$
(Section 5.2, Definition 5.3 & Section 8). -/
theorem hasDoubleNumberJordanSVD_doubleMatrix_iff {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    HasDoubleNumberJordanSVD (doubleMatrix A B) ↔
      ∃ P Q J : Matrix (Fin d) (Fin d) ℝ,
        IsUnit P ∧ IsUnit Q ∧ IsRealJordanMatrix J ∧ A = P * J * Q⁻¹ ∧ B = Q * J * P⁻¹ := by
  constructor
  · rintro ⟨U, J, V, hU, hV, hJ, hM⟩
    obtain ⟨P, hP, rfl⟩ := (isDoubleUnitary_iff_exists_isUnit U).mp hU
    obtain ⟨Q, hQ, rfl⟩ := (isDoubleUnitary_iff_exists_isUnit V).mp hV
    rw [doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_mul, doubleMatrix_inj,
      ← Matrix.mul_assoc] at hM
    exact ⟨P, Q, J, hP, hQ, hJ, hM.1, hM.2⟩
  · rintro ⟨P, Q, J, hP, hQ, hJ, hA, hB⟩
    refine ⟨doubleMatrix P P⁻¹, J, doubleMatrix Q Q⁻¹,
      isDoubleUnitary_doubleMatrix_inv hP, isDoubleUnitary_doubleMatrix_inv hQ, hJ, ?_⟩
    rw [doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_mul, doubleMatrix_inj,
      ← Matrix.mul_assoc]
    exact ⟨hA, hB⟩

end Papers.arxiv_2105_10455
