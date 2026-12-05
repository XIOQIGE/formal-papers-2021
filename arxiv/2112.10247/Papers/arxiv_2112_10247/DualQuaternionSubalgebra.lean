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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_10247.FreeMonoids
public import Papers.arxiv_2112_10247.StarRings

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Dual-Quaternion Subalgebra `span_ℝ(1, i, εj, εk)` (`arXiv:2112.10247`, §4)

Formalization of **Theorem 3 Row 8** and **Theorem 4 Row 8** literal disproofs and **Theorem 4
Row 8** sharp repair of Ran Gutin, *"Towards a Singular Value Decomposition and spectral theory for
all rings"* (`arXiv:2112.10247v1`, `svds_via_monoids.tex`), over `Row8Ring ≅ span_ℝ(1, i, εj, εk)`
under standard Lean axioms. The repaired **Theorem 3 Row 8** proof lives in
`Papers.arxiv_2112_10247.DualQuaternionSubalgebraSVD`.

## Source correspondence & formalization notes

- §4, Theorem 3 Row 8 (`svds_via_monoids.tex:374-380, 429`): `δ ^ 2 = 0` allows `δ = 0`, placing
  the non-atom `[1] ⊕ [1]` in the generating set (`theorem_3_row8_disproof`). Repaired in
  `DualQuaternionSubalgebraSVD.lean`.
- §4, Theorem 4 Row 8 (`svds_via_monoids.tex:454-457, 484`): literal set includes `δ = 0`
  (non-atom) and restricts to `x > 0` (`theorem_4_row8_disproof`). Repaired to `x ∈ ℝ, δ ≠ 0`
  (equivalently `δ = yεj, y > 0`) in `theorem_4_row8_repaired` and `theorem_4_row8_repaired_canon`.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix Polynomial

/-! ### 1. Public Block Constructors and `Row8Ring` Matrix Algebra -/

/-- The pure-dual element `y · εj` in `Row8Ring`. -/
@[expose] def row8EpsJ (y : ℝ) : Row8Ring := ⟨0, (y : ℂ)⟩

@[simp] theorem row8EpsJ_fst (y : ℝ) : (row8EpsJ y).fst = 0 := by rfl
@[simp] theorem row8EpsJ_snd (y : ℝ) : (row8EpsJ y).snd = (y : ℂ) := by rfl

/-- `row8EpsJ y` equals `Row8Ring.ofReal y * Row8Ring.epsJ`. -/
theorem row8EpsJ_eq (y : ℝ) : row8EpsJ y = Row8Ring.ofReal y * Row8Ring.epsJ := by
  apply Row8Ring.ext <;> simp [row8EpsJ]

/-- Every `row8EpsJ y` has square zero. -/
theorem row8EpsJ_sq (y : ℝ) : (row8EpsJ y) ^ 2 = 0 :=
  (Row8Ring.sq_eq_zero_iff _).mpr rfl

/-- The `2 × 2` matrix `[[x, -δ], [δ, x]]` over `Row8Ring`. -/
@[expose] def row8Block2 (x : ℝ) (δ : Row8Ring) : Mat Row8Ring :=
  ⟨2, 2, Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]]⟩

@[simp] theorem row8Block2_rows (x : ℝ) (δ : Row8Ring) : (row8Block2 x δ).rows = 2 := by rfl
@[simp] theorem row8Block2_cols (x : ℝ) (δ : Row8Ring) : (row8Block2 x δ).cols = 2 := by rfl

/-- Underlying matrix of `row8Block2 x δ`. -/
theorem row8Block2_matrix (x : ℝ) (δ : Row8Ring) :
    (row8Block2 x δ).matrix = Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]] :=
  rfl

/-- The `2 × 2` self-adjoint matrix `[[x, -δ], [δ, x]]` in `Herm Row8Ring` for `δ ^ 2 = 0`. -/
@[expose] def row8HermBlock2 (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0) : Herm Row8Ring where
  dim := 2
  matrix := Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]]
  isHermitian := by
    have hstar : star δ = -δ :=
      Row8Ring.ext (by simp [(Row8Ring.sq_eq_zero_iff δ).mp hδ]) (by simp)
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hstar]

@[simp] theorem row8HermBlock2_dim (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0) :
    (row8HermBlock2 x δ hδ).dim = 2 := by rfl

/-- Underlying matrix of `row8HermBlock2 x δ hδ`. -/
theorem row8HermBlock2_matrix (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0) :
    (row8HermBlock2 x δ hδ).matrix =
      Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]] := rfl

private def fstHom : Row8Ring →+ ℂ := ⟨⟨Row8Ring.fst, rfl⟩, fun _ _ ↦ rfl⟩
private def sndHom : Row8Ring →+ ℂ := ⟨⟨Row8Ring.snd, rfl⟩, fun _ _ ↦ rfl⟩

/-- Entrywise characterization of `blockDiagMat`. -/
theorem row8BlockDiagMat_apply_split {R : Type*} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin (m₁ + m₂)) (j : Fin (n₁ + n₂)) :
    blockDiagMat A B i j =
      if hi : i.val < m₁ then
        if hj : j.val < n₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < n₁ then 0 else B ⟨i.val - m₁, by omega⟩ ⟨j.val - n₁, by omega⟩ := by
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp

private lemma blockDiagMat_sub {R : Type*} [AddGroup R] {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin n₁) R) (A₂ B₂ : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiagMat A₁ A₂ - blockDiagMat B₁ B₂ = blockDiagMat (A₁ - B₁) (A₂ - B₂) := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp

/-- Entrywise first complex component of a `Row8Ring` matrix. -/
@[expose] def matFst {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) : Matrix (Fin m) (Fin n) ℂ :=
  M.map Row8Ring.fst

/-- Entrywise second (dual-quaternion) complex component of a `Row8Ring` matrix. -/
@[expose] def matSnd {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) : Matrix (Fin m) (Fin n) ℂ :=
  M.map Row8Ring.snd

/-- Construct a `Row8Ring` matrix from its two complex component matrices `A` and `B`. -/
@[expose] def mkRMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) Row8Ring :=
  Matrix.of fun i j ↦ ⟨A i j, B i j⟩

@[simp] theorem matFst_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring)
    (i : Fin m) (j : Fin n) : matFst M i j = (M i j).fst := rfl
@[simp] theorem matSnd_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring)
    (i : Fin m) (j : Fin n) : matSnd M i j = (M i j).snd := rfl
@[simp] theorem mkRMat_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : mkRMat A B i j = ⟨A i j, B i j⟩ := rfl

@[simp] theorem matFst_mkRMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matFst (mkRMat A B) = A := by ext i j; simp
@[simp] theorem matSnd_mkRMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    matSnd (mkRMat A B) = B := by ext i j; simp

/-- Reconstructing a `Row8Ring` matrix from `matFst` and `matSnd`. -/
theorem mkRMat_eta {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) :
    mkRMat (matFst M) (matSnd M) = M := by ext i j <;> simp

private lemma mkRMat_one (n : ℕ) : mkRMat (1 : Matrix (Fin n) (Fin n) ℂ) 0 = 1 := by
  ext i j <;> (by_cases h : i = j <;> simp [h, Matrix.one_apply])

/-- Conjugate transpose of `mkRMat A B` is `mkRMat Aᴴ (-Bᵀ)`. -/
theorem mkRMat_conjTranspose {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (mkRMat A B)ᴴ = mkRMat Aᴴ (-Bᵀ) := by ext i j <;> simp

/-- `blockDiagMat` commutes with `mkRMat`. -/
theorem mkRMat_blockDiagMat {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (A₂ B₂ : Matrix (Fin m₂) (Fin n₂) ℂ) :
    blockDiagMat (mkRMat A₁ B₁) (mkRMat A₂ B₂) =
      mkRMat (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) := by
  ext i j <;> (rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp)

/-- `castMatrix` commutes with `mkRMat`. -/
theorem castMatrix_mkRMat {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A B : Matrix (Fin m₁) (Fin n₁) ℂ) :
    castMatrix hm hn (mkRMat A B) = mkRMat (castMatrix hm hn A) (castMatrix hm hn B) := by
  subst hm hn; rfl

private lemma blockDiagMat_scalar_one_C (x : ℂ) (n₁ n₂ : ℕ) :
    blockDiagMat (x • (1 : Matrix (Fin n₁) (Fin n₁) ℂ))
      (x • (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) = x • (1 : Matrix (Fin (n₁ + n₂)) _ ℂ) := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;>
    simp [Matrix.one_apply, Fin.ext_iff] <;> omega

/-- Multiplication formula for `mkRMat` over `Row8Ring`. -/
theorem mkRMat_mul {m k n : ℕ}
    (A₁ B₁ : Matrix (Fin m) (Fin k) ℂ) (A₂ B₂ : Matrix (Fin k) (Fin n) ℂ) :
    mkRMat A₁ B₁ * mkRMat A₂ B₂ = mkRMat (A₁ * A₂) (A₁ * B₂ + B₁ * A₂.map star) := by
  ext i j
  · change fstHom (∑ x, ⟨A₁ i x, B₁ i x⟩ * ⟨A₂ x j, B₂ x j⟩) = (A₁ * A₂) i j
    simp [map_sum, fstHom, Matrix.mul_apply]
  · change sndHom (∑ x, ⟨A₁ i x, B₁ i x⟩ * ⟨A₂ x j, B₂ x j⟩) =
      (A₁ * B₂ + B₁ * A₂.map star) i j
    simp [map_sum, sndHom, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma matFst_mul {m k n : ℕ} (M₁ : Matrix (Fin m) (Fin k) Row8Ring)
    (M₂ : Matrix (Fin k) (Fin n) Row8Ring) : matFst (M₁ * M₂) = matFst M₁ * matFst M₂ := by
  conv_lhs => rw [← mkRMat_eta M₁, ← mkRMat_eta M₂, mkRMat_mul, matFst_mkRMat]
private lemma matSnd_mul {m k n : ℕ} (M₁ : Matrix (Fin m) (Fin k) Row8Ring)
    (M₂ : Matrix (Fin k) (Fin n) Row8Ring) :
    matSnd (M₁ * M₂) = matFst M₁ * matSnd M₂ + matSnd M₁ * (matFst M₂).map star := by
  conv_lhs => rw [← mkRMat_eta M₁, ← mkRMat_eta M₂, mkRMat_mul, matSnd_mkRMat]
private lemma matFst_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) :
    matFst Mᴴ = (matFst M)ᴴ := by
  conv_lhs => rw [← mkRMat_eta M, mkRMat_conjTranspose, matFst_mkRMat]
private lemma matSnd_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) :
    matSnd Mᴴ = -(matSnd M)ᵀ := by
  conv_lhs => rw [← mkRMat_eta M, mkRMat_conjTranspose, matSnd_mkRMat]

private lemma conjTranspose_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Aᴴ.map star = Aᵀ := by ext i j; simp
private lemma map_star_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

/-- Hermitian characterization for `Row8Ring` matrices in terms of `matFst` and `matSnd`. -/
theorem isHermitian_row8_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) Row8Ring) :
    M.IsHermitian ↔ (matFst M).IsHermitian ∧ (matSnd M)ᵀ = -(matSnd M) := by
  constructor
  · intro h; exact ⟨by rw [Matrix.IsHermitian, ← matFst_conjTranspose, h.eq],
      by rw [← neg_inj, neg_neg, ← matSnd_conjTranspose, h.eq]⟩
  · rintro ⟨h1, h2⟩
    rw [Matrix.IsHermitian, ← mkRMat_eta M, mkRMat_conjTranspose, h1.eq, h2, neg_neg]

private lemma unitary_mul_ct {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Q * Qᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hQ
private lemma unitary_ct_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Qᴴ * Q = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hQ
private lemma unitary_conjTranspose_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Qᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact unitary_ct_mul hQ)

private lemma spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rw [show (fun i ↦ (hA.eigenvalues i : ℂ)) = Complex.ofReal ∘ hA.eigenvalues from rfl]
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma unitary_transpose_mul_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Qᵀ * Q.map star = 1 := by
  have h := congrArg Matrix.transpose (unitary_ct_mul hQ)
  rwa [Matrix.transpose_mul, Matrix.transpose_one,
    show Qᴴᵀ = Q.map star from by ext i j; simp] at h

private lemma unitary_conj_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Q.map star * Qᵀ = 1 := by
  have h := congrArg Matrix.transpose (unitary_mul_ct hQ)
  rwa [Matrix.transpose_mul, Matrix.transpose_one,
    show Qᴴᵀ = Q.map star from by ext i j; simp] at h

/-- First-order unitary lifting `mkRMat Q (Q * S)` is unitary over `Row8Ring` for symmetric `S`. -/
theorem isUnitary_mkRMat_unitary_symm {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) (hS : Sᵀ = S) :
    IsUnitaryMatrix (mkRMat Q (Q * S)) := by
  have hQ1 := unitary_mul_ct hQ; have hQ2 := unitary_ct_mul hQ
  have hQtc := unitary_transpose_mul_conj hQ
  refine ⟨?_, ?_⟩
  · rw [mkRMat_conjTranspose, mkRMat_mul, conjTranspose_map_star, Matrix.transpose_mul, hS, hQ1,
      show Q * -(S * Qᵀ) + Q * S * Qᵀ = 0 by rw [Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel],
      mkRMat_one]
  · rw [mkRMat_conjTranspose, mkRMat_mul, Matrix.transpose_mul, hS, hQ2,
      show Qᴴ * (Q * S) + -(S * Qᵀ) * Q.map star = 0 by
        rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, hQtc,
          Matrix.mul_one, add_neg_cancel], mkRMat_one]

/-- Lifting a complex unitary matrix `Q` to `mkRMat Q 0` gives a unitary matrix over `Row8Ring`. -/
theorem isUnitary_mkRMat_unitary {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : IsUnitaryMatrix (mkRMat Q 0) := by
  simpa using isUnitary_mkRMat_unitary_symm Q 0 hQ Matrix.transpose_zero

private lemma row8Unitary_decomp {n : ℕ} {U : Matrix (Fin n) (Fin n) Row8Ring}
    (hU : IsUnitaryMatrix U) :
    matFst U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ((matFst U)ᴴ * matSnd U)ᵀ = (matFst U)ᴴ * matSnd U ∧
      matSnd U = matFst U * ((matFst U)ᴴ * matSnd U) := by
  have hQ1 : matFst U * (matFst U)ᴴ = 1 := by
    have h := congrArg matFst hU.1; rwa [matFst_mul, matFst_conjTranspose, ← mkRMat_one n,
      matFst_mkRMat] at h
  have hQ : matFst U ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff.mpr hQ1
  have hQ2 := unitary_ct_mul hQ; have hQtc := unitary_transpose_mul_conj hQ
  have h1 : matFst U * -(matSnd U)ᵀ + matSnd U * (matFst U)ᵀ = 0 := by
    have h := congrArg matSnd hU.1; rwa [matSnd_mul, matFst_conjTranspose, matSnd_conjTranspose,
      conjTranspose_map_star, ← mkRMat_one n, matSnd_mkRMat] at h
  have hS_symm : ((matFst U)ᴴ * matSnd U)ᵀ = (matFst U)ᴴ * matSnd U := by
    have hL : (matFst U)ᴴ * (matFst U * -(matSnd U)ᵀ + matSnd U * (matFst U)ᵀ) *
        (matFst U).map star = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.neg_mul,
      show (matFst U)ᴴ * (matSnd U * (matFst U)ᵀ) * (matFst U).map star =
        (matFst U)ᴴ * matSnd U by simp only [Matrix.mul_assoc, hQtc, Matrix.mul_one],
      show (matSnd U)ᵀ * (matFst U).map star = ((matFst U)ᴴ * matSnd U)ᵀ by
        rw [Matrix.transpose_mul, show (matFst U)ᴴᵀ = (matFst U).map star from by ext i j; simp]]
      at hL
    exact neg_add_eq_zero.mp hL
  exact ⟨hQ, hS_symm, by rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]⟩

private lemma row8Mat_conj_unitary_symm {n : ℕ} (Q S A B : Matrix (Fin n) (Fin n) ℂ)
    (hS : Sᵀ = S) :
    mkRMat Q (Q * S) * mkRMat A B * (mkRMat Q (Q * S))ᴴ =
      mkRMat (Q * A * Qᴴ) (Q * (B + S * A.map star - A * S) * Qᵀ) := by
  rw [mkRMat_conjTranspose, mkRMat_mul, mkRMat_mul, conjTranspose_map_star,
    Matrix.transpose_mul, hS]
  congr 1; simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_assoc]; abel

/-! ### 2. Phase Equivalence and Literal Disproofs of Theorems 3 and 4, Row 8 -/

private lemma exists_unit_sq_eq (z : ℂ) :
    ∃ u : ℂ, u * star u = 1 ∧ (‖z‖ : ℂ) * u ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; exact ⟨1, by simp, by simp⟩
  · refine ⟨Complex.exp (((z.arg / 2 : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
    · rw [RCLike.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero]
    · rw [sq, ← Complex.exp_add, show ((z.arg / 2 : ℝ) : ℂ) * Complex.I +
          ((z.arg / 2 : ℝ) : ℂ) * Complex.I = (z.arg : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_mul_exp_arg_mul_I]

/-- Phase equivalence for `2 × 2` Hermitian blocks over `Row8Ring`: any square-zero `δ` in
`row8HermBlock2 x δ hδ` is unitarily similar to `row8HermBlock2 x (row8EpsJ ‖δ.snd‖)`. -/
theorem row8HermBlock2_toBar_eq_epsJ (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0) :
    (row8HermBlock2 x δ hδ).toBar =
      (row8HermBlock2 x (row8EpsJ ‖δ.snd‖) (row8EpsJ_sq _)).toBar := by
  have hfst : δ.fst = 0 := (Row8Ring.sq_eq_zero_iff δ).mp hδ
  obtain ⟨u, hu1, hu2⟩ := exists_unit_sq_eq δ.snd
  let Q : Matrix (Fin 2) (Fin 2) ℂ := u • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hQ : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]; simp only [Q, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm (star u) u,
      hu1, one_smul])
  apply Quotient.sound (s := Herm.unitarySimSetoid _)
  refine ⟨rfl, mkRMat Q 0, isUnitary_mkRMat_unitary Q hQ, ?_⟩
  change Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]] =
    mkRMat Q 0 * castMatrix rfl rfl (Matrix.of ![![Row8Ring.ofReal x, -row8EpsJ ‖δ.snd‖],
      ![row8EpsJ ‖δ.snd‖, Row8Ring.ofReal x]]) * (mkRMat Q 0)ᴴ
  rw [castMatrix_rfl]
  have hL : Matrix.of ![![Row8Ring.ofReal x, -δ], ![δ, Row8Ring.ofReal x]] =
      mkRMat ((x : ℂ) • 1) (Matrix.of ![![0, -δ.snd], ![δ.snd, 0]]) := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      apply Row8Ring.ext <;> simp [mkRMat, hfst]
  have hR : Matrix.of ![![Row8Ring.ofReal x, -row8EpsJ ‖δ.snd‖],
        ![row8EpsJ ‖δ.snd‖, Row8Ring.ofReal x]] =
      mkRMat ((x : ℂ) • 1) (Matrix.of ![![0, -(‖δ.snd‖ : ℂ)], ![(‖δ.snd‖ : ℂ), 0]]) := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      apply Row8Ring.ext <;> simp [mkRMat, row8EpsJ]
  rw [hL, hR, show mkRMat Q 0 = mkRMat Q (Q * 0) by simp only [Matrix.mul_zero],
    row8Mat_conj_unitary_symm Q 0 _ _ Matrix.transpose_zero]
  simp only [Matrix.mul_zero, zero_mul, add_zero, sub_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, unitary_mul_ct hQ]
  congr 1; simp only [Q, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [mul_comm, hu2]

/-- Phase equivalence for `2 × 2` blocks in `MatBar Row8Ring`: any square-zero `δ` in
`row8Block2 x δ` is unitarily equivalent to `row8Block2 x (row8EpsJ ‖δ.snd‖)`. -/
theorem row8Block2_toBar_eq_epsJ (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0) :
    (row8Block2 x δ).toBar = (row8Block2 x (row8EpsJ ‖δ.snd‖)).toBar := by
  rcases Herm.toBar_eq_iff.mp (row8HermBlock2_toBar_eq_epsJ x δ hδ) with ⟨hd, V, hV, hmat⟩
  exact Quotient.sound (s := Mat.unitaryEquivSetoid _) ⟨hd, hd, V, V, hV, hV, hmat⟩

private lemma zero_block2_mat_eq :
    castMatrix (rfl : (2 : ℕ) = 1 + 1) (rfl : (2 : ℕ) = 1 + 1)
      (Matrix.of ![![Row8Ring.ofReal 1, -(0 : Row8Ring)], ![0, Row8Ring.ofReal 1]]) =
      blockDiagMat (Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal 1)
        (Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal 1) := by
  rw [castMatrix_rfl]; refine Matrix.ext fun i j ↦ ?_; rw [row8BlockDiagMat_apply_split]
  fin_cases i <;> fin_cases j <;> simp

/-- Disproof of the literal statement of Theorem 3, Row 8 (`svds_via_monoids.tex:374-380`):
the condition `δ ^ 2 = 0` allows `δ = 0`, placing the non-atom `[1] ⊕ [1]` in the generating set. -/
theorem theorem_3_row8_disproof :
    ¬ IsFreelyGeneratedBy (MatBar Row8Ring)
      ({a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (Row8Ring.ofReal x)).toBar} ∪
       {a | ∃ (x : ℝ) (δ : Row8Ring), 0 < x ∧ δ ^ 2 = 0 ∧
           a = (row8Block2 x δ).toBar} ∪
       {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (row8EpsJ y)).toBar} ∪
       {(Mat.zeroOneZero Row8Ring).toBar, (Mat.zeroZeroOne Row8Ring).toBar}) := by
  intro hfree
  have hatom : IsAtom (row8Block2 1 0).toBar := (mem_atoms_iff _).mp
    ((eq_atoms_of_isFreelyGeneratedBy hfree) ▸ Or.inl (Or.inl (Or.inr ⟨1, 0, zero_lt_one, by simp,
      rfl⟩)))
  have hsplit : (row8Block2 1 0).toBar =
      (Mat.singleton (Row8Ring.ofReal 1)).toBar + (Mat.singleton (Row8Ring.ofReal 1)).toBar := by
    rw [← Mat.toBar_add]; congr 1; exact Mat.ext rfl rfl zero_block2_mat_eq
  have hdim := congrArg (fun a ↦ (MatBar.dimsHom Row8Ring a).1) ((hatom.2 _ _ hsplit).elim id id)
  simp at hdim

/-- Disproof of the literal statement of Theorem 4, Row 8 (`svds_via_monoids.tex:454-457`):
the condition `δ ^ 2 = 0` allows `δ = 0`, placing the non-atom `[1] ⊕ [1]` in the generating set
(in addition to omitting `x < 0` and `x = 0, δ ≠ 0`). -/
theorem theorem_4_row8_disproof :
    ¬ IsFreelyGeneratedBy (HermBar Row8Ring)
      ({a | ∃ x : ℝ, 0 < x ∧
          a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
       {a | ∃ (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0), 0 < x ∧
          a = (row8HermBlock2 x δ hδ).toBar} ∪
       {(Herm.singleton (0 : Row8Ring) (star_zero _)).toBar}) := by
  intro hfree
  have hatom : IsAtom (row8HermBlock2 1 0 (by simp)).toBar := (mem_atoms_iff _).mp
    ((eq_atoms_of_isFreelyGeneratedBy hfree) ▸ Or.inl (Or.inr ⟨1, 0, by simp, zero_lt_one, rfl⟩))
  have hsplit : (row8HermBlock2 1 0 (by simp)).toBar =
      (Herm.singleton (Row8Ring.ofReal 1) (Row8Ring.star_ofReal 1)).toBar +
        (Herm.singleton (Row8Ring.ofReal 1) (Row8Ring.star_ofReal 1)).toBar := by
    rw [← Herm.toBar_add]; congr 1; exact Herm.ext rfl zero_block2_mat_eq
  have hdim := congrArg (HermBar.dimHom Row8Ring) ((hatom.2 _ _ hsplit).elim id id)
  change (1 : ℕ) = 0 at hdim; exact absurd hdim (by decide)

/-! ### 3. Orthonormal Extension and Complex Youla Normal Form Peel-Off -/

private lemma complex_skew_dot_self {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (hK : Kᵀ = -K)
    (v : Fin n → ℂ) : v ⬝ᵥ (K *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) := by
    calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
      _ = (Kᵀ *ᵥ v) ⬝ᵥ v := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [hK, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact (mul_eq_zero.mp (show (2 : ℂ) * (v ⬝ᵥ (K *ᵥ v)) = 0 by linear_combination h1)).resolve_left
    two_ne_zero

private lemma rows_orthonormal_mem_unitaryGroup {n : ℕ}
    (u : Fin n → EuclideanSpace ℂ (Fin n)) (hu : Orthonormal ℂ u) :
    Matrix.of (fun i j : Fin n ↦ (u i).ofLp j) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have hdot : (∑ k : Fin n, (u i).ofLp k * star ((u j).ofLp k)) = inner ℂ (u j) (u i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [hdot, orthonormal_iff_ite.mp hu j i]; by_cases h : i = j <;> simp [h, eq_comm]

/-- Extend an orthonormal `k`-tuple in `EuclideanSpace ℂ (Fin n)` to an orthonormal basis. -/
theorem extend_orthonormal_prefix {n k : ℕ} (w : Fin k → EuclideanSpace ℂ (Fin n))
    (hw : Orthonormal ℂ w) :
    ∃ (hkn : k ≤ n) (u : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))),
      ∀ i : Fin k, u ⟨i.1, by omega⟩ = w i := by
  have hkn : k ≤ n := by
    simpa [finrank_euclideanSpace_fin] using hw.linearIndependent.fintype_card_le_finrank
  let s : Set (Fin n) := {i : Fin n | i.1 < k}
  let u₀ : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ if hi : i.1 < k then w ⟨i.1, hi⟩ else 0
  have hu₀ : Orthonormal ℂ (s.domRestrict u₀) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    have hhi : i.1 < k := hi; have hhj : j.1 < k := hj
    change inner ℂ (if hi' : i.1 < k then w ⟨i.1, hi'⟩ else 0)
        (if hj' : j.1 < k then w ⟨j.1, hj'⟩ else 0) = _
    simp only [hhi, hhj, ↓reduceDIte, orthonormal_iff_ite.mp hw]
    split_ifs with h1 h2 h2 <;> simp_all [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨u, hu⟩ := hu₀.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨hkn, u, fun i ↦ by simpa [u₀, i.2] using hu ⟨i.1, by omega⟩ i.2⟩

private lemma conj_rows_transpose_apply {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Matrix.of (fun a b ↦ (u a).ofLp b) * K *
      (Matrix.of (fun a b ↦ (u a).ofLp b))ᵀ) i j = (u i).ofLp ⬝ᵥ (K *ᵥ (u j).ofLp) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    star (A *ᵥ v) = A.map star *ᵥ star v := by ext i; simp [Matrix.mulVec, dotProduct]

private lemma complex_skew_peel_step {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Kᵀ = -K) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℂ) (K' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ),
      Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ K'ᵀ = -K' ∧
        Q * K * Qᵀ = castMatrix (by omega) (by omega)
          (blockDiagMat (0 : Matrix (Fin 1) (Fin 1) ℂ) K')) ∨
    (∃ (h2 : 2 ≤ n) (y : ℝ) (_ : 0 < y)
        (Q : Matrix (Fin n) (Fin n) ℂ) (K' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ),
      Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ K'ᵀ = -K' ∧
        Q * K * Qᵀ = castMatrix (by omega) (by omega)
          (blockDiagMat (Matrix.of ![![0, -(y : ℂ)], ![(y : ℂ), 0]]) K')) := by
  let G : Matrix (Fin n) (Fin n) ℂ := Kᴴ * K
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self K
  let e := hG.eigenvectorBasis; let i₀ : Fin n := ⟨0, hn⟩
  let v := e i₀; let lam := hG.eigenvalues i₀
  have hv_eig : G *ᵥ v.ofLp = (lam : ℂ) • v.ofLp := by
    simpa [v, lam, e] using hG.mulVec_eigenvectorBasis i₀
  have hv_dot : v.ofLp ⬝ᵥ star v.ofLp = 1 := by
    rw [← EuclideanSpace.inner_eq_star_dotProduct]; simp [v]
  have hKv_dot : (K *ᵥ v.ofLp) ⬝ᵥ star (K *ᵥ v.ofLp) = (lam : ℂ) := by
    calc (K *ᵥ v.ofLp) ⬝ᵥ star (K *ᵥ v.ofLp)
        = (star v.ofLp ᵥ* Kᴴ) ⬝ᵥ (K *ᵥ v.ofLp) := by
            rw [dotProduct_comm]; congr 1; ext j
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      _ = star v.ofLp ⬝ᵥ (G *ᵥ v.ofLp) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (lam : ℂ) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, dotProduct_comm, hv_dot, mul_one]
  have hlam_nonneg : 0 ≤ lam := Matrix.eigenvalues_conjTranspose_mul_self_nonneg K i₀
  have hQKT_of : ∀ Q : Matrix (Fin n) (Fin n) ℂ, (Q * K * Qᵀ)ᵀ = -(Q * K * Qᵀ) := fun Q ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · left
    have hKv0 : K *ᵥ v.ofLp = 0 := by
      have hre := congrArg Complex.re (hKv_dot.trans (by rw [← hlam0, Complex.ofReal_zero]))
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re, RCLike.star_def,
        Complex.mul_conj, Complex.ofReal_re] at hre
      ext i; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Complex.normSq_nonneg _).mp hre i (Finset.mem_univ i))
    let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (e i).ofLp j
    have hcol0 : ∀ i : Fin n, (Q * K * Qᵀ) i i₀ = 0 := fun i ↦ by
      rw [conj_rows_transpose_apply, hKv0, dotProduct_zero]
    have hrow0 : ∀ j : Fin n, (Q * K * Qᵀ) i₀ j = 0 := fun j ↦ by
      have h := congrFun (congrFun (hQKT_of Q) j) i₀; simpa [hcol0 j] using h
    let K' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
      Matrix.of fun i j ↦ (Q * K * Qᵀ) ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
    have hK' : K'ᵀ = -K' := by
      ext i j; simpa [K'] using congrFun (congrFun (hQKT_of Q) ⟨i.1 + 1, by omega⟩) ⟨j.1 +
        1, by omega⟩
    refine ⟨Q, K', rows_orthonormal_mem_unitaryGroup e e.orthonormal, hK', ?_⟩
    ext i j; simp only [castMatrix_apply, row8BlockDiagMat_apply_split, Fin.val_cast]
    split_ifs with hi hj hj
    · change (Q * K * Qᵀ) i j = 0; rw [show i = i₀ from Fin.ext (by dsimp [i₀]; omega), hrow0]
    · rw [show i = i₀ from Fin.ext (by dsimp [i₀]; omega), hrow0]
    · rw [show j = i₀ from Fin.ext (by dsimp [i₀]; omega), hcol0]
    · exact congrArg₂ (Q * K * Qᵀ) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · right
    let y := Real.sqrt lam; have hy : 0 < y := Real.sqrt_pos.mpr hlam_pos
    have hy2 : y * y = lam := Real.mul_self_sqrt hlam_nonneg
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp))
    have hKv_eq : K *ᵥ v.ofLp = (y : ℂ) • star w.ofLp := by
      change K *ᵥ v.ofLp = (y : ℂ) • star (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp))
      rw [star_smul, star_star, RCLike.star_def, Complex.conj_ofReal, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hy.ne', Complex.ofReal_one, one_smul]
    have hKw_eq : K *ᵥ w.ofLp = (-(y : ℂ)) • star v.ofLp := by
      have hKconj : K.map star = -Kᴴ := by
        ext i j; have h := congrFun (congrFun hK j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; simp [Matrix.conjTranspose_apply,
          h]
      have hKKh : (K * Kᴴ) *ᵥ star v.ofLp = (lam : ℂ) • star v.ofLp := by
        rw [show K * Kᴴ = G.map star by rw [show G = Kᴴ * K from rfl, map_star_mul,
            conjTranspose_map_star, hK, hKconj, Matrix.neg_mul, Matrix.mul_neg, neg_neg],
          ← star_mulVec_eq, hv_eig, star_smul, RCLike.star_def, Complex.conj_ofReal]
      change K *ᵥ (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp)) = (-(y : ℂ)) • star v.ofLp
      rw [Matrix.mulVec_smul, star_mulVec_eq, hKconj, Matrix.mulVec_mulVec, Matrix.mul_neg,
        Matrix.neg_mulVec, hKKh, smul_neg, smul_smul, ← neg_smul, ← Complex.ofReal_mul,
        show y⁻¹ * lam = y from by rw [← hy2, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]]
    have hvw : inner ℂ v w = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp)) ⬝ᵥ star v.ofLp = 0
      rw [smul_dotProduct, smul_eq_mul,
        show star (K *ᵥ v.ofLp) ⬝ᵥ star v.ofLp = star (v.ofLp ⬝ᵥ (K *ᵥ v.ofLp)) from by
          simp [dotProduct, mul_comm], complex_skew_dot_self K hK, star_zero, mul_zero]
    have hw_inner : inner ℂ w w = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp)) ⬝ᵥ
        star (((y⁻¹ : ℝ) : ℂ) • star (K *ᵥ v.ofLp)) = 1
      rw [star_smul, star_star, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct,
        dotProduct_smul, dotProduct_comm, hKv_dot, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show y⁻¹ * y⁻¹ * lam = 1 from by rw [← hy2]; field_simp [hy.ne']]; simp
    have hu2 : Orthonormal ℂ (![v, w] : Fin 2 → EuclideanSpace ℂ (Fin n)) := by
      rw [orthonormal_iff_ite]; intro a b; fin_cases a <;> fin_cases b
      · simp [v]
      · simpa using hvw
      · change inner ℂ w v = 0; rw [← inner_conj_symm, hvw, map_zero]
      · simpa using hw_inner
    obtain ⟨h2, u, hu_eq⟩ := extend_orthonormal_prefix ![v, w] hu2
    have hu0 : u ⟨0, by omega⟩ = v := by simpa using hu_eq 0
    have hu1 : u ⟨1, by omega⟩ = w := by simpa using hu_eq 1
    let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (u i).ofLp j
    have hcol0 : ∀ i : Fin n, (Q * K * Qᵀ) i ⟨0, by omega⟩ = if i.1 = 1 then (y : ℂ) else 0 :=
      fun i ↦ by
        rw [conj_rows_transpose_apply, hu0, hKv_eq, dotProduct_smul, smul_eq_mul,
          show (u i).ofLp ⬝ᵥ star w.ofLp = inner ℂ (u ⟨1, by omega⟩) (u i) by
            rw [hu1, EuclideanSpace.inner_eq_star_dotProduct], orthonormal_iff_ite.mp u.orthonormal]
        by_cases hi : i.1 = 1 <;> simp [hi, Fin.ext_iff, eq_comm]
    have hcol1 : ∀ i : Fin n, (Q * K * Qᵀ) i ⟨1, by omega⟩ = if i.1 = 0 then -(y : ℂ) else 0 :=
      fun i ↦ by
        rw [conj_rows_transpose_apply, hu1, hKw_eq, dotProduct_smul, smul_eq_mul,
          show (u i).ofLp ⬝ᵥ star v.ofLp = inner ℂ (u ⟨0, by omega⟩) (u i) by
            rw [hu0, EuclideanSpace.inner_eq_star_dotProduct], orthonormal_iff_ite.mp u.orthonormal]
        by_cases hi : i.1 = 0 <;> simp [hi, Fin.ext_iff, eq_comm]
    have hrow0 : ∀ j : Fin n, (Q * K * Qᵀ) ⟨0, by omega⟩ j = if j.1 = 1 then -(y : ℂ) else 0 :=
      fun j ↦ by
        have h := congrFun (congrFun (hQKT_of Q) j) ⟨0, by omega⟩
        simp only [Matrix.transpose_apply, Matrix.neg_apply,
          hcol0 j] at h; split_ifs at h ⊢ <;> simp [h]
    have hrow1 : ∀ j : Fin n, (Q * K * Qᵀ) ⟨1, by omega⟩ j = if j.1 = 0 then (y : ℂ) else 0 :=
      fun j ↦ by
        have h := congrFun (congrFun (hQKT_of Q) j) ⟨1, by omega⟩
        simp only [Matrix.transpose_apply, Matrix.neg_apply,
          hcol1 j] at h; split_ifs at h ⊢ <;> simp [h]
    let K' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ :=
      Matrix.of fun i j ↦ (Q * K * Qᵀ) ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
    have hK' : K'ᵀ = -K' := by
      ext i j; simpa [K'] using congrFun (congrFun (hQKT_of Q) ⟨i.1 + 2, by omega⟩) ⟨j.1 +
        2, by omega⟩
    refine ⟨h2, y, hy, Q, K', rows_orthonormal_mem_unitaryGroup u u.orthonormal, hK', ?_⟩
    ext i j; simp only [castMatrix_apply, row8BlockDiagMat_apply_split, Fin.val_cast]
    split_ifs with hi hj hj
    · rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩; dsimp at hi hj ⊢
      interval_cases i <;> [rw [hrow0]; rw [hrow1]] <;> interval_cases j <;> simp
    · rcases i with ⟨i, _⟩; dsimp at hi ⊢
      interval_cases i <;> [rw [hrow0]; rw [hrow1]] <;> simp [show j.1 ≠ 0 ∧ j.1 ≠ 1 by omega]
    · rcases j with ⟨j, _⟩; dsimp at hj ⊢
      interval_cases j <;> [rw [hcol0]; rw [hcol1]] <;> simp [show i.1 ≠ 0 ∧ i.1 ≠ 1 by omega]
    · exact congrArg₂ (Q * K * Qᵀ) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-! ### 4. Theorem 4 Row 8 Repaired: Existence -/

/-- Generating subset of `HermBar Row8Ring` supported on eigenvalues in `S`. -/
def hermGenSetOn (S : Set ℝ) : Set (HermBar Row8Ring) :=
  {a | ∃ x ∈ S, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
  {a | ∃ x ∈ S, ∃ y : ℝ, 0 < y ∧ a = (row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar}

/-- Membership characterization for `hermGenSetOn`. -/
theorem mem_hermGenSetOn_iff (S : Set ℝ) (a : HermBar Row8Ring) :
    a ∈ hermGenSetOn S ↔
      (∃ x ∈ S, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar) ∨
      (∃ x ∈ S, ∃ y : ℝ, 0 < y ∧
        a = (row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar) :=
  Iff.rfl

private abbrev hermGenSetCanon : Set (HermBar Row8Ring) :=
  {a | ∃ x : ℝ, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
  {a | ∃ (x y : ℝ), 0 < y ∧ a = (row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar}

/-- Closure of the free abelian evaluation image under addition. -/
theorem mem_range_freeAbelianEval_add {M : Type*} [AddCommMonoid M] {P : Set M}
    {a b : M} (ha : a ∈ Set.range (freeAbelianEval P)) (hb : b ∈ Set.range (freeAbelianEval P)) :
    a + b ∈ Set.range (freeAbelianEval P) := by
  rcases ha with ⟨s, rfl⟩; rcases hb with ⟨t, rfl⟩; exact ⟨s + t, map_add _ s t⟩

/-- Every element of `P` lies in the free abelian evaluation image of `P`. -/
theorem mem_range_freeAbelianEval_of_mem {M : Type*} [AddCommMonoid M] {P : Set M}
    {a : M} (ha : a ∈ P) : a ∈ Set.range (freeAbelianEval P) := ⟨{⟨a, ha⟩}, by simp⟩

private lemma isHermitian_scalar_real (x : ℝ) (n : ℕ) :
    ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    RCLike.star_def, Complex.conj_ofReal]

private def mkHermScalar {n : ℕ} (x : ℝ) (K : Matrix (Fin n) (Fin n) ℂ) (hK : Kᵀ = -K) :
    Herm Row8Ring where
  dim := n
  matrix := mkRMat ((x : ℂ) • 1) K
  isHermitian := (isHermitian_row8_iff _).mpr
    ⟨by rw [matFst_mkRMat]; exact isHermitian_scalar_real x n, by rw [matSnd_mkRMat]; exact hK⟩

private lemma herm_scalar_peel_toBar {n k : ℕ} (hk : k ≤ n) (x : ℝ)
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : Kᵀ = -K)
    (B₀ : Matrix (Fin k) (Fin k) ℂ) (K' : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (hB₀ : B₀ᵀ = -B₀) (hK' : K'ᵀ = -K')
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hQK : Q * K * Qᵀ = castMatrix (by omega) (by omega) (blockDiagMat B₀ K')) :
    (mkHermScalar x K hK).toBar =
      (mkHermScalar x B₀ hB₀).toBar + (mkHermScalar x K' hK').toBar := by
  rw [← Herm.toBar_add]; apply Quotient.sound (s := Herm.unitarySimSetoid _)
  have hQ2 := unitary_ct_mul hQ; have hQtc := unitary_transpose_mul_conj hQ
  have hdim : n = k + (n - k) := by omega
  refine ⟨hdim, mkRMat Qᴴ 0, isUnitary_mkRMat_unitary Qᴴ (unitary_conjTranspose_mem hQ), ?_⟩
  have hblk : castMatrix hdim.symm hdim.symm
      (blockDiagMat (mkRMat ((x : ℂ) • 1) B₀) (mkRMat ((x : ℂ) • 1) K')) =
      mkRMat ((x : ℂ) • 1) (Q * K * Qᵀ) := by
    rw [mkRMat_blockDiagMat, blockDiagMat_scalar_one_C, castMatrix_mkRMat, ← hQK]
    congr 1; ext i j; simp [castMatrix_apply, Matrix.one_apply]
  change mkRMat ((x : ℂ) • 1) K = mkRMat Qᴴ 0 * castMatrix hdim.symm hdim.symm
    (blockDiagMat (mkRMat ((x : ℂ) • 1) B₀) (mkRMat ((x : ℂ) • 1) K')) * (mkRMat Qᴴ 0)ᴴ
  rw [hblk, mkRMat_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.transpose_zero,
    neg_zero, mkRMat_mul, mkRMat_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hQ2]
  congr 1
  calc K = (Qᴴ * Q) * K * (Qᵀ * Q.map star) := by rw [hQ2, hQtc, Matrix.one_mul, Matrix.mul_one]
    _ = Qᴴ * (Q * K * Qᵀ) * Q.map star := by simp only [Matrix.mul_assoc]

private lemma herm_scalar_skew_mem_range (S : Set ℝ) (x : ℝ) (hx : x ∈ S) :
    ∀ n : ℕ, ∀ (K : Matrix (Fin n) (Fin n) ℂ) (hK : Kᵀ = -K),
      (mkHermScalar x K hK).toBar ∈ Set.range (freeAbelianEval (hermGenSetOn S)) := by
  intro n; exact Nat.strong_induction_on n fun n ih K hK ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Herm Row8Ring).toBar = _
      congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
    · rcases complex_skew_peel_step hn K hK with
        ⟨Q, K', hQ, hK', hQK⟩ | ⟨h2, y, hy, Q, K', hQ, hK', hQK⟩
      · rw [herm_scalar_peel_toBar (k := 1) (by omega) x K hK 0 K' (by simp) hK' Q hQ hQK]
        rw [show mkHermScalar x (0 : Matrix (Fin 1) (Fin 1) ℂ) (by simp) =
            Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x) from by
          refine Herm.ext rfl ?_
          change castMatrix rfl rfl (mkRMat ((x : ℂ) • 1) 0) = fun _ _ : Fin 1 ↦ Row8Ring.ofReal x
          rw [castMatrix_rfl]; ext i j <;> fin_cases i <;> fin_cases j <;> simp [mkRMat]]
        exact mem_range_freeAbelianEval_add
          (mem_range_freeAbelianEval_of_mem (Or.inl ⟨x, hx, rfl⟩)) (ih (n - 1) (by omega) K' hK')
      · rw [herm_scalar_peel_toBar (k := 2) h2 x K hK
          (Matrix.of ![![0, -(y : ℂ)], ![(y : ℂ), 0]]) K'
          (by ext i j; fin_cases i <;> fin_cases j <;> simp) hK' Q hQ hQK]
        rw [show mkHermScalar x (Matrix.of ![![0, -(y : ℂ)], ![(y : ℂ), 0]])
              (by ext i j; fin_cases i <;> fin_cases j <;> simp) =
              row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y) from
          Herm.ext rfl (by ext i j <;> fin_cases i <;> fin_cases j <;>
            simp [row8HermBlock2, row8EpsJ, mkHermScalar, mkRMat])]
        exact mem_range_freeAbelianEval_add
          (mem_range_freeAbelianEval_of_mem (Or.inr ⟨x, hx, y, hy, rfl⟩))
          (ih (n - 2) (by omega) K' hK')

private lemma herm_kill_off_block {n : ℕ} (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : Bᵀ = -B) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, Sᵀ = S ∧
      ∀ i j, d i ≠ d j →
        (B + S * Matrix.diagonal (fun k ↦ (d k : ℂ)) -
          Matrix.diagonal (fun k ↦ (d k : ℂ)) * S) i j = 0 := by
  classical
  let S : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ if d i = d j then 0 else B i j / ((d i - d j : ℝ) : ℂ)
  refine ⟨S, ?_, fun i j hij ↦ ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, S, Matrix.of_apply]
    by_cases h : d j = d i
    · simp only [h, ↓reduceIte]
    · have hBij : B j i = -B i j := by simpa using congrFun (congrFun hB i) j
      simp only [h, Ne.symm h, ↓reduceIte, hBij]
      rw [show ((d j - d i : ℝ) : ℂ) = -((d i - d j : ℝ) : ℂ) by push_cast; ring, neg_div_neg_eq]
  · have hne : ((d i - d j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hij)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      S, Matrix.of_apply, hij, ↓reduceIte]
    rw [Complex.ofReal_sub] at hne ⊢; field_simp [hne]; ring

private lemma split_diag_block_perm {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : Bᵀ = -B) (hBoff : ∀ i j, d i ≠ d j → B i j = 0) :
    ∃ (n1 n2 : ℕ) (hn_eq : n = n1 + n2) (_ : 0 < n1) (e' : Fin n ≃ Fin n)
      (B1 : Matrix (Fin n1) (Fin n1) ℂ) (d2 : Fin n2 → ℝ) (B2 : Matrix (Fin n2) (Fin n2) ℂ),
      B1ᵀ = -B1 ∧ B2ᵀ = -B2 ∧ (∀ i j, d2 i ≠ d2 j → B2 i j = 0) ∧ (∀ k, ∃ j, d2 k = d j) ∧
      mkRMat (Matrix.diagonal (fun k ↦ (d k : ℂ))) B =
        permMatrix Row8Ring e'.symm * castMatrix hn_eq.symm hn_eq.symm
          (blockDiagMat (mkRMat ((d ⟨0, hn⟩ : ℂ) • 1) B1)
            (mkRMat (Matrix.diagonal (fun k ↦ (d2 k : ℂ))) B2)) *
        (permMatrix Row8Ring e'.symm)ᴴ := by
  classical
  let x : ℝ := d ⟨0, hn⟩
  let S1 := {i : Fin n // d i = x}; let S2 := {i : Fin n // ¬ d i = x}
  let n1 := Fintype.card S1; let n2 := Fintype.card S2
  let e1 : Fin n1 ≃ S1 := (Fintype.equivFin S1).symm
  let e2 : Fin n2 ≃ S2 := (Fintype.equivFin S2).symm
  let e : Fin (n1 + n2) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun i ↦ d i = x)))
  have hn_eq : n = n1 + n2 := by simpa [Fintype.card_fin] using Fintype.card_congr e.symm
  let B1 : Matrix (Fin n1) (Fin n1) ℂ := Matrix.of fun i j ↦ B (e1 i).1 (e1 j).1
  let d2 : Fin n2 → ℝ := fun i ↦ d (e2 i).1
  let B2 : Matrix (Fin n2) (Fin n2) ℂ := Matrix.of fun i j ↦ B (e2 i).1 (e2 j).1
  let e' : Fin n ≃ Fin n := (finCongr hn_eq).trans e
  refine ⟨n1, n2, hn_eq, Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn⟩, rfl⟩⟩, e', B1, d2, B2,
    by ext i j; simpa [B1] using congrFun (congrFun hB (e1 i).1) (e1 j).1,
    by ext i j; simpa [B2] using congrFun (congrFun hB (e2 i).1) (e2 j).1,
    fun i j hij ↦ hBoff _ _ hij, fun k ↦ ⟨(e2 k).1, rfl⟩, ?_⟩
  rw [permMatrix_conjTranspose]
  change mkRMat (Matrix.diagonal (fun k ↦ (d k : ℂ))) B =
    permMatrix Row8Ring e'.symm *
      (blockDiagMat (mkRMat ((x : ℂ) • 1) B1)
        (mkRMat (Matrix.diagonal (fun k ↦ (d2 k : ℂ))) B2)).submatrix
        (Fin.cast hn_eq) (Fin.cast hn_eq) * permMatrix Row8Ring e'.symm.symm
  rw [permMatrix_mul_matrix_mul_symm]
  have he_sub : ∀ k : Fin n, Fin.cast hn_eq (e'.symm k) = e.symm k := fun k ↦ by simp [e', finCongr]
  have he1 : ∀ k k', finSumFinEquiv (Sum.inl k') = e.symm k → k = (e1 k').1 := fun k k' h ↦ by
    have := congrArg e h.symm; rw [Equiv.apply_symm_apply] at this
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply] at this
    exact this
  have he2 : ∀ k k', finSumFinEquiv (Sum.inr k') = e.symm k → k = (e2 k').1 := fun k k' h ↦ by
    have := congrArg e h.symm; rw [Equiv.apply_symm_apply] at this
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply] at this
    exact this
  refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.submatrix_apply, he_sub]
  rcases finSumFinEquiv.surjective (e.symm i) with ⟨i' | i', hi'⟩ <;>
    rcases finSumFinEquiv.surjective (e.symm j) with ⟨j' | j', hj'⟩
  · rw [← hi', ← hj', finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      blockDiagMat_apply_castAdd_castAdd, he1 i i' hi', he1 j j' hj']
    apply Row8Ring.ext <;> simp only [mkRMat, Matrix.of_apply]
    · by_cases h : i' = j'
      · subst h; simp [(e1 i').2]
      · simp [h, show (e1 i').1 ≠ (e1 j').1 from fun hc ↦ h (e1.injective (Subtype.ext hc))]
    · simp [B1]
  · rw [← hi', ← hj', finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDiagMat_apply_castAdd_natAdd, he1 i i' hi', he2 j j' hj']
    have hne : d (e1 i').1 ≠ d (e2 j').1 := by rw [(e1 i').2]; exact Ne.symm (e2 j').2
    apply Row8Ring.ext <;>
      simp [show (e1 i').1 ≠ (e2 j').1 from fun h ↦ hne (h ▸ rfl), hBoff _ _ hne]
  · rw [← hi', ← hj', finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      blockDiagMat_apply_natAdd_castAdd, he2 i i' hi', he1 j j' hj']
    have hne : d (e2 i').1 ≠ d (e1 j').1 := by rw [(e1 j').2]; exact (e2 i').2
    apply Row8Ring.ext <;>
      simp [show (e2 i').1 ≠ (e1 j').1 from fun h ↦ hne (h ▸ rfl), hBoff _ _ hne]
  · rw [← hi', ← hj', finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
      blockDiagMat_apply_natAdd_natAdd, he2 i i' hi', he2 j j' hj']
    apply Row8Ring.ext <;> simp only [mkRMat, Matrix.of_apply]
    · by_cases h : i' = j'
      · subst h; simp [d2]
      · simp [h, show (e2 i').1 ≠ (e2 j').1 from fun hc ↦ h (e2.injective (Subtype.ext hc))]
    · simp [B2]

private lemma isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal (fun k ↦ (d k : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

/-- Every block-diagonal Hermitian `Row8Ring` matrix with eigenvalues in `S` lies in the free
abelian evaluation image of `hermGenSetOn S`. -/
theorem herm_block_diag_mem_range (S : Set ℝ) :
    ∀ n : ℕ, ∀ (d : Fin n → ℝ) (_ : ∀ k, d k ∈ S) (B : Matrix (Fin n) (Fin n) ℂ)
      (_ : Bᵀ = -B), (∀ i j, d i ≠ d j → B i j = 0) →
      ∀ (hM : (mkRMat (Matrix.diagonal (fun k ↦ (d k : ℂ))) B).IsHermitian),
      (⟨⟨n, mkRMat (Matrix.diagonal (fun k ↦ (d k : ℂ))) B⟩, hM⟩ : Herm Row8Ring).toBar ∈
        Set.range (freeAbelianEval (hermGenSetOn S)) := by
  intro n; exact Nat.strong_induction_on n fun n ih d hd B hB hBoff hM ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Herm Row8Ring).toBar = _
      congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
    · obtain ⟨n1, n2, hn_eq, hn1_pos, e', B1, d2, B2, hB1, hB2, hB2off, hd2, hmat⟩ :=
        split_diag_block_perm hn d B hB hBoff
      let M : Herm Row8Ring := ⟨⟨n, mkRMat (Matrix.diagonal (fun k ↦ (d k : ℂ))) B⟩, hM⟩
      let M1 : Herm Row8Ring := mkHermScalar (d ⟨0, hn⟩) B1 hB1
      let hM2 : (mkRMat (Matrix.diagonal (fun k ↦ (d2 k : ℂ))) B2).IsHermitian :=
        (isHermitian_row8_iff _).mpr ⟨by rw [matFst_mkRMat]; exact isHermitian_diagonal_real d2,
          by rw [matSnd_mkRMat]; exact hB2⟩
      let M2 : Herm Row8Ring := ⟨⟨n2, mkRMat (Matrix.diagonal (fun k ↦ (d2 k : ℂ))) B2⟩, hM2⟩
      rw [show M.toBar = M1.toBar + M2.toBar by
        rw [← Herm.toBar_add]; exact Herm.toBar_eq_iff.mpr
          ⟨hn_eq, permMatrix Row8Ring e'.symm, isUnitaryMatrix_permMatrix Row8Ring e'.symm, hmat⟩]
      exact mem_range_freeAbelianEval_add
        (herm_scalar_skew_mem_range S _ (hd ⟨0, hn⟩) n1 B1 hB1)
        (ih n2 (by omega) d2 (fun k ↦ by obtain ⟨j, hj⟩ := hd2 k; rw [hj]; exact hd j)
          B2 hB2 hB2off hM2)

private lemma hermBar_exists_decomp (a : HermBar Row8Ring) :
    a ∈ Set.range (freeAbelianEval hermGenSetCanon) := by
  rw [show hermGenSetCanon = hermGenSetOn Set.univ by ext x; simp [hermGenSetOn, hermGenSetCanon]]
  refine Quotient.inductionOn (s := Herm.unitarySimSetoid _) a fun M ↦ ?_
  cases M with | mk s hM => cases s with | mk n mat =>
  obtain ⟨hA_herm, hB_skew⟩ := (isHermitian_row8_iff mat).mp hM
  let U0 : Matrix (Fin n) (Fin n) ℂ := (hA_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin n) ℂ := hA_herm.eigenvectorUnitary.2
  let d := hA_herm.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ (d k : ℂ))
  have hDreal : D.map star = D := by ext i j; by_cases h : i = j <;> simp [D, h]
  let B1 := U0ᴴ * matSnd mat * U0.map star
  have hB1_skew : B1ᵀ = -B1 := by
    dsimp only [B1]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hB_skew, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc, show (U0.map star)ᵀ = U0ᴴ from by ext i j; simp,
      show U0ᴴᵀ = U0.map star from by ext i j; simp]
  obtain ⟨S0, hS_symm, hS_kill⟩ := herm_kill_off_block d B1 hB1_skew
  let B2 := B1 + S0 * D - D * S0
  have hB2_skew : B2ᵀ = -B2 := by
    simp only [B2, D, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hB1_skew, hS_symm]; abel
  let hM2 : (mkRMat D B2).IsHermitian :=
    (isHermitian_row8_iff _).mpr ⟨by rw [matFst_mkRMat]; exact isHermitian_diagonal_real d,
      by rw [matSnd_mkRMat]; exact hB2_skew⟩
  let M2 : Herm Row8Ring := ⟨⟨n, mkRMat D B2⟩, hM2⟩
  have hsim : Herm.UnitarySim ⟨⟨n, mat⟩, hM⟩ M2 := by
    refine ⟨rfl, mkRMat U0 (U0 * (-S0)), isUnitary_mkRMat_unitary_symm U0 (-S0) hU0
      (by rw [Matrix.transpose_neg, hS_symm]), ?_⟩
    rw [castMatrix_rfl]
    change mat = mkRMat U0 (U0 * (-S0)) * mkRMat D B2 * (mkRMat U0 (U0 * (-S0)))ᴴ
    rw [row8Mat_conj_unitary_symm U0 (-S0) D B2 (by rw [Matrix.transpose_neg, hS_symm]), hDreal,
      show B2 + (-S0) * D - D * (-S0) = B1 by simp only [B2, Matrix.neg_mul, Matrix.mul_neg]; abel,
      show U0 * B1 * U0ᵀ = matSnd mat by
        calc U0 * (U0ᴴ * matSnd mat * U0.map star) * U0ᵀ
            = (U0 * U0ᴴ) * matSnd mat * (U0.map star * U0ᵀ) := by simp only [Matrix.mul_assoc]
          _ = matSnd mat := by
            rw [unitary_mul_ct hU0, unitary_conj_mul_transpose hU0, Matrix.one_mul, Matrix.mul_one],
      ← spectral_eq hA_herm, mkRMat_eta]
  change (⟨⟨n, mat⟩, hM⟩ : Herm Row8Ring).toBar ∈ _
  rw [Herm.toBar_eq_iff.mpr hsim]
  exact herm_block_diag_mem_range Set.univ n d (fun _ ↦ trivial) B2 hB2_skew hS_kill hM2

/-! ### 5. Theorem 4 Row 8 Repaired: Uniqueness via Eigenprojection Gram Polynomials -/

private noncomputable def eigProj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) : Matrix (Fin n) (Fin n) ℂ := by
  classical
  exact (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0) *
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ

private lemma eigProj_conjTranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) : (eigProj hA x)ᴴ = eigProj hA x := by
  classical
  dsimp only [eigProj]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j; by_cases h : i = j <;> simp [h]

private lemma mul_eigProj_eq_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) : A * eigProj hA x = (x : ℂ) • eigProj hA x := by
  classical
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU2 := unitary_ct_mul hA.eigenvectorUnitary.2; dsimp only [eigProj]
  calc A * (U * Matrix.diagonal (fun i ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0) * Uᴴ)
      = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0)) * Uᴴ := by
            conv_lhs => arg 1; rw [spectral_eq hA]
            simp only [U, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    _ = U * ((x : ℂ) • Matrix.diagonal (fun i ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0)) *
          Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; by_cases h : i = j <;> simp [h]; split_ifs with hx <;> simp [hx]
    _ = (x : ℂ) • _ := by rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma eigProj_mul_eq_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) : eigProj hA x * A = (x : ℂ) • eigProj hA x := by
  have h := congrArg Matrix.conjTranspose (mul_eigProj_eq_smul hA x)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, eigProj_conjTranspose, hA.eq,
    RCLike.star_def, Complex.conj_ofReal] at h

private lemma eigProj_mul_eq_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) {M : Matrix (Fin n) (Fin k) ℂ}
    (hM : A * M = (x : ℂ) • M) : eigProj hA x * M = M := by
  classical
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU1 := unitary_mul_ct hA.eigenvectorUnitary.2
  have hU2 := unitary_ct_mul hA.eigenvectorUnitary.2
  have hDM' : Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (Uᴴ * M) = (x : ℂ) • (Uᴴ * M) := by
    calc Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (Uᴴ * M)
        = Uᴴ * (A * M) := by
            conv_rhs => arg 2; arg 1; rw [spectral_eq hA]
            simp only [U, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
      _ = (x : ℂ) • (Uᴴ * M) := by rw [hM, Matrix.mul_smul]
  have hDxM' : Matrix.diagonal (fun i ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0) * (Uᴴ * M) =
      Uᴴ * M := by
    ext i j; simp only [Matrix.diagonal_mul]; split_ifs with h
    · simp
    · have hij := congrFun (congrFun hDM' i) j
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hij
      have hne : ((hA.eigenvalues i : ℂ) - (x : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
      simp [(mul_eq_zero.mp (show ((hA.eigenvalues i : ℂ) - (x : ℂ)) * (Uᴴ * M) i j = 0 by
        linear_combination hij)).resolve_left hne]
  dsimp only [eigProj]; simp only [Matrix.mul_assoc]
  rw [hDxM', ← Matrix.mul_assoc, hU1, Matrix.one_mul]

private lemma eigProj_eq_of_spec {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : ℝ) (hRh : Rᴴ = R) (hAR : A * R = (x : ℂ) • R)
    (hRP : R * eigProj hA x = eigProj hA x) : eigProj hA x = R := by
  have h := congrArg Matrix.conjTranspose (eigProj_mul_eq_self hA x hAR)
  rwa [Matrix.conjTranspose_mul, eigProj_conjTranspose, hRh, hRP] at h

private lemma eigProj_conj {n : ℕ} {A₁ A₂ Q : Matrix (Fin n) (Fin n) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hrel : A₁ = Q * A₂ * Qᴴ) (x : ℝ) : eigProj hA₁ x = Q * eigProj hA₂ x * Qᴴ := by
  have hQ1 := unitary_mul_ct hQ; have hQ2 := unitary_ct_mul hQ
  refine eigProj_eq_of_spec hA₁ x
    (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        eigProj_conjTranspose, Matrix.mul_assoc])
    (by rw [hrel]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ2, Matrix.one_mul,
        ← Matrix.mul_assoc A₂, mul_eigProj_eq_smul, Matrix.mul_smul, Matrix.smul_mul]) ?_
  have h := eigProj_mul_eq_self hA₂ x (M := Qᴴ * eigProj hA₁ x * Q) (by
    calc A₂ * (Qᴴ * eigProj hA₁ x * Q) = Qᴴ * (Q * A₂ * Qᴴ * eigProj hA₁ x) * Q := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ2, Matrix.one_mul]
      _ = (x : ℂ) • (Qᴴ * eigProj hA₁ x * Q) := by
            rw [← hrel, mul_eigProj_eq_smul, Matrix.mul_smul, Matrix.smul_mul])
  rw [show Q * eigProj hA₂ x * Qᴴ * eigProj hA₁ x =
      Q * (eigProj hA₂ x * (Qᴴ * eigProj hA₁ x * Q)) * Qᴴ from by
        conv_lhs => rw [← Matrix.mul_one (Q * eigProj hA₂ x * Qᴴ * eigProj hA₁ x), ← hQ1]
        simp only [Matrix.mul_assoc],
    h]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᴴ, hQ1, Matrix.one_mul, Matrix.mul_one]

private lemma eigProj_blockDiagMat {n₁ n₂ : ℕ} {A₁ : Matrix (Fin n₁) (Fin n₁) ℂ}
    {A₂ : Matrix (Fin n₂) (Fin n₂) ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hA : (blockDiagMat A₁ A₂).IsHermitian) (x : ℝ) :
    eigProj hA x = blockDiagMat (eigProj hA₁ x) (eigProj hA₂ x) := by
  let P := eigProj hA x
  refine eigProj_eq_of_spec hA x
    (by rw [blockDiagMat_conjTranspose, eigProj_conjTranspose, eigProj_conjTranspose])
    (by rw [blockDiagMat_mul, mul_eigProj_eq_smul, mul_eigProj_eq_smul]
        ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
          rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp) ?_
  have hAP := mul_eigProj_eq_smul hA x
  have hPtop := eigProj_mul_eq_self hA₁ x (M := Matrix.of fun i j ↦ P (Fin.castAdd n₂ i) j) (by
    ext i j; have h := congrFun (congrFun hAP (Fin.castAdd n₂ i)) j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, blockDiagMat_apply_castAdd_castAdd,
      blockDiagMat_apply_castAdd_natAdd, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.smul_apply, smul_eq_mul] at h; simpa [Matrix.mul_apply] using h)
  have hPbot := eigProj_mul_eq_self hA₂ x (M := Matrix.of fun i j ↦ P (Fin.natAdd n₁ i) j) (by
    ext i j; have h := congrFun (congrFun hAP (Fin.natAdd n₁ i)) j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, blockDiagMat_apply_natAdd_castAdd,
      blockDiagMat_apply_natAdd_natAdd, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h; simpa [Matrix.mul_apply] using h)
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_add] using congrFun (congrFun hPtop i₁) j
  · simpa [Matrix.mul_apply, Fin.sum_univ_add] using congrFun (congrFun hPbot i₂) j

private noncomputable def eigGramMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let P := eigProj hA x; let T := P * B * P.map star; T * Tᴴ - (1 - P)

private noncomputable def hermEigGramCharpoly (x : ℝ) : HermBar Row8Ring → ℂ[X] :=
  Quotient.lift (s := Herm.unitarySimSetoid Row8Ring)
    (fun M ↦ (eigGramMat ((isHermitian_row8_iff M.matrix).mp M.isHermitian).1
      (matSnd M.matrix) x).charpoly)
    fun M₁ M₂ ⟨hdim, V, hV, hmat⟩ ↦ by
      cases M₁ with | mk s₁ h₁ => cases M₂ with | mk s₂ h₂ =>
      cases s₁ with | mk n₁ m₁ => cases s₂ with | mk n₂ m₂ =>
      dsimp at hdim V hV hmat; subst hdim; simp only [castMatrix_rfl] at hmat
      obtain ⟨hQ, hS_symm, hVsnd⟩ := row8Unitary_decomp hV
      let Q := matFst V; let S := (matFst V)ᴴ * matSnd V
      have hQ1 := unitary_mul_ct hQ; have hQ2 := unitary_ct_mul hQ
      have hQc2 := unitary_transpose_mul_conj hQ
      let A₁ := matFst m₁; let B₁ := matSnd m₁; let A₂ := matFst m₂; let B₂ := matSnd m₂
      have hA₁ : A₁.IsHermitian := ((isHermitian_row8_iff m₁).mp h₁).1
      have hA₂ : A₂.IsHermitian := ((isHermitian_row8_iff m₂).mp h₂).1
      have hconj_eq : V * m₂ * Vᴴ =
          mkRMat (Q * A₂ * Qᴴ) (Q * (B₂ + S * A₂.map star - A₂ * S) * Qᵀ) := by
        have hV_eta : V = mkRMat Q (Q * S) := by conv_lhs => rw [← mkRMat_eta V]; rw [hVsnd]
        conv_lhs => rw [hV_eta, (mkRMat_eta m₂).symm]
        exact row8Mat_conj_unitary_symm Q S A₂ B₂ hS_symm
      have hA_rel : A₁ = Q * A₂ * Qᴴ := by
        have h := congrArg matFst hmat; rwa [hconj_eq, matFst_mkRMat] at h
      have hB_rel : B₁ = Q * (B₂ + S * A₂.map star - A₂ * S) * Qᵀ := by
        have h := congrArg matSnd hmat; rwa [hconj_eq, matSnd_mkRMat] at h
      let P₁ := eigProj hA₁ x; let P₂ := eigProj hA₂ x
      have hP : P₁ = Q * P₂ * Qᴴ := eigProj_conj hA₁ hA₂ hQ hA_rel x
      have hPc : P₁.map star = Q.map star * P₂.map star * Qᵀ := by
        rw [hP, map_star_mul, map_star_mul, conjTranspose_map_star]
      have hcomm : P₂ * (S * A₂.map star - A₂ * S) * P₂.map star = 0 := by
        have hAPc : A₂.map star * P₂.map star = (x : ℂ) • P₂.map star := by
          dsimp only [P₂]; rw [← map_star_mul, mul_eigProj_eq_smul]; ext i j; simp
        rw [Matrix.mul_sub, Matrix.sub_mul]
        calc P₂ * (S * A₂.map star) * P₂.map star - P₂ * (A₂ * S) * P₂.map star
            = P₂ * S * (A₂.map star * P₂.map star) - (P₂ * A₂) * S * P₂.map star := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by
                rw [hAPc, show P₂ * A₂ = (x : ℂ) • P₂ from eigProj_mul_eq_smul hA₂ x]
                simp only [Matrix.mul_smul, Matrix.smul_mul, sub_self]
      have hT : P₁ * B₁ * P₁.map star = Q * (P₂ * B₂ * P₂.map star) * Qᵀ := by
        calc P₁ * B₁ * P₁.map star
            = (Q * P₂) * (Qᴴ * Q) * ((B₂ + (S * A₂.map star - A₂ * S)) * (Qᵀ * Q.map star)) *
                (P₂.map star * Qᵀ) := by
                  rw [hPc, hP, hB_rel, add_sub_assoc]; simp only [Matrix.mul_assoc]
          _ = Q * (P₂ * (B₂ + (S * A₂.map star - A₂ * S)) * P₂.map star) * Qᵀ := by
                rw [hQ2, hQc2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * (P₂ * B₂ * P₂.map star) * Qᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, hcomm, add_zero]
      have hG : eigGramMat hA₁ B₁ x = Q * eigGramMat hA₂ B₂ x * Qᴴ := by
        change P₁ * B₁ * P₁.map star * (P₁ * B₁ * P₁.map star)ᴴ - (1 - P₁) =
          Q * (P₂ * B₂ * P₂.map star * (P₂ * B₂ * P₂.map star)ᴴ - (1 - P₂)) * Qᴴ
        rw [hT, hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          show Qᵀᴴ = Q.map star from by ext i j; simp, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ1]
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᵀ, hQc2, Matrix.one_mul]
      change (eigGramMat hA₁ B₁ x).charpoly = (eigGramMat hA₂ B₂ x).charpoly
      rw [hG, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]

private lemma hermEigGramCharpoly_zero (x : ℝ) : hermEigGramCharpoly x 0 = 1 := by
  change (eigGramMat _ _ x).charpoly = 1
  have : IsEmpty (Fin (0 : Herm Row8Ring).dim) := ⟨Fin.elim0⟩; exact Matrix.charpoly_isEmpty

private lemma hermEigGramCharpoly_add (x : ℝ) (a b : HermBar Row8Ring) :
    hermEigGramCharpoly x (a + b) = hermEigGramCharpoly x a * hermEigGramCharpoly x b :=
  Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid _) (s₂ := Herm.unitarySimSetoid _) a b
    fun M₁ M₂ ↦ by
      cases M₁ with | mk s₁ h₁ => cases M₂ with | mk s₂ h₂ =>
      cases s₁ with | mk n₁ m₁ => cases s₂ with | mk n₂ m₂ =>
      have hf : matFst (blockDiagMat m₁ m₂) = blockDiagMat (matFst m₁) (matFst m₂) := by
        ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
          rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp [matFst, blockDiagMat_def]
      have hs : matSnd (blockDiagMat m₁ m₂) = blockDiagMat (matSnd m₁) (matSnd m₂) := by
        ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
          rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp [matSnd, blockDiagMat_def]
      have hA₁ := ((isHermitian_row8_iff _).mp h₁).1; have hA₂ := ((isHermitian_row8_iff _).mp h₂).1
      have hM12 : (blockDiagMat m₁ m₂).IsHermitian := by
        simp [Matrix.IsHermitian, blockDiagMat_conjTranspose, h₁.eq, h₂.eq]
      have hA : (blockDiagMat (matFst m₁) (matFst m₂)).IsHermitian := by
        rw [← hf]; exact ((isHermitian_row8_iff _).mp hM12).1
      have hG : eigGramMat hA (blockDiagMat (matSnd m₁) (matSnd m₂)) x =
          blockDiagMat (eigGramMat hA₁ (matSnd m₁) x) (eigGramMat hA₂ (matSnd m₂) x) := by
        dsimp only [eigGramMat]; rw [eigProj_blockDiagMat hA₁ hA₂ hA x,
          show (blockDiagMat (eigProj hA₁ x) (eigProj hA₂ x)).map star =
            blockDiagMat ((eigProj hA₁ x).map star) ((eigProj hA₂ x).map star) from by
              ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
                rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp,
          blockDiagMat_mul, blockDiagMat_mul, blockDiagMat_conjTranspose, blockDiagMat_mul,
          ← blockDiagMat_one n₁ n₂, blockDiagMat_sub, blockDiagMat_sub]
      have hcongr : ∀ {A A' B B' : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ}
          (h1 : A.IsHermitian) (h2 : A'.IsHermitian), A = A' → B = B' →
          eigGramMat h1 B x = eigGramMat h2 B' x := fun _ _ hAe hBe ↦ by subst hAe hBe; rfl
      change (eigGramMat ((isHermitian_row8_iff (blockDiagMat m₁ m₂)).mp hM12).1
        (matSnd (blockDiagMat m₁ m₂)) x).charpoly = _
      rw [hcongr _ hA hf hs, hG, blockDiagMat_def, Matrix.charpoly_reindex,
        Matrix.charpoly_fromBlocks_zero₁₂]; rfl

private lemma hermEigGramCharpoly_of_scalar {n : ℕ} (mat : Matrix (Fin n) (Fin n) Row8Ring)
    (hM : mat.IsHermitian) (u : ℝ) (hf : matFst mat = (u : ℂ) • 1) (x : ℝ) :
    hermEigGramCharpoly x (⟨⟨n, mat⟩, hM⟩ : Herm Row8Ring).toBar =
      if u = x then (matSnd mat * (matSnd mat)ᴴ).charpoly else (X + 1) ^ n := by
  change (eigGramMat ((isHermitian_row8_iff mat).mp hM).1 (matSnd mat) x).charpoly = _
  have hA : (matFst mat).IsHermitian := ((isHermitian_row8_iff mat).mp hM).1
  by_cases hux : u = x
  · subst hux; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hP : eigProj hA u = 1 := by
      simpa using eigProj_mul_eq_self hA u (M := (1 : Matrix (Fin n) (Fin n) ℂ)) (by rw [hf]; simp)
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    dsimp only [eigGramMat]; rw [hP, h1, Matrix.one_mul, Matrix.mul_one, sub_self, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hux]
    have hP : eigProj hA x = 0 := by
      have h := mul_eigProj_eq_smul hA x; conv_lhs at h => arg 1; rw [hf]
      rw [Matrix.smul_mul, Matrix.one_mul] at h; ext i j; have hij := congrFun (congrFun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have hne : ((u : ℂ) - (x : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hux)
      exact (mul_eq_zero.mp (show ((u : ℂ) - (x : ℂ)) * eigProj hA x i j = 0 by
        linear_combination hij)).resolve_left hne
    dsimp only [eigGramMat]; rw [hP]; simp only [Matrix.zero_mul, sub_zero, zero_sub]
    rw [← Matrix.diagonal_one, Matrix.diagonal_neg, Matrix.charpoly_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [sub_neg_eq_add]

private lemma hermEigGramCharpoly_singleton (u x : ℝ) :
    hermEigGramCharpoly x (Herm.singleton (Row8Ring.ofReal u) (Row8Ring.star_ofReal u)).toBar =
      if u = x then X else X + 1 := by
  have h := hermEigGramCharpoly_of_scalar (n := 1)
    (Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal u)
    (Herm.singleton (Row8Ring.ofReal u) (Row8Ring.star_ofReal u)).isHermitian u
    (by ext i j; fin_cases i; fin_cases j; simp [matFst, Matrix.map_apply]) x
  have heq : Herm.singleton (Row8Ring.ofReal u) (Row8Ring.star_ofReal u) =
      ⟨⟨1, Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal u⟩,
        (Herm.singleton (Row8Ring.ofReal u) (Row8Ring.star_ofReal u)).isHermitian⟩ := rfl
  rw [heq, h]; split_ifs
  · rw [show matSnd (Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal u) *
        (matSnd (Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal u))ᴴ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) from by
          ext i j; fin_cases i; fin_cases j; simp [matSnd, Matrix.map_apply, Matrix.mul_apply],
      Matrix.charpoly_diagonal]; simp
  · simp

private lemma hermEigGramCharpoly_block2 (u y x : ℝ) :
    hermEigGramCharpoly x (row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y)).toBar =
      if u = x then (X - C ((y ^ 2 : ℝ) : ℂ)) ^ 2 else (X + 1) ^ 2 := by
  have h := hermEigGramCharpoly_of_scalar (n := 2)
    (Matrix.of ![![Row8Ring.ofReal u, -row8EpsJ y], ![row8EpsJ y, Row8Ring.ofReal u]])
    (row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y)).isHermitian u
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [matFst, row8EpsJ, Matrix.map_apply]) x
  have heq : row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y) =
      ⟨⟨2, Matrix.of ![![Row8Ring.ofReal u, -row8EpsJ y], ![row8EpsJ y, Row8Ring.ofReal u]]⟩,
        (row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y)).isHermitian⟩ := rfl
  rw [heq, h]; split_ifs
  · rw [show matSnd (Matrix.of ![![Row8Ring.ofReal u, -row8EpsJ y],
          ![row8EpsJ y, Row8Ring.ofReal u]]) *
        (matSnd (Matrix.of ![![Row8Ring.ofReal u, -row8EpsJ y],
          ![row8EpsJ y, Row8Ring.ofReal u]]))ᴴ =
        Matrix.diagonal (fun _ : Fin 2 ↦ ((y ^ 2 : ℝ) : ℂ)) from by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matSnd, row8EpsJ, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, sq],
      Matrix.charpoly_diagonal, Fin.prod_univ_two, ← sq]
  · rfl

private lemma hermEigGramCharpoly_freeAbelianEval (x : ℝ)
    (P : Set (HermBar Row8Ring)) (s : Multiset P) :
    hermEigGramCharpoly x (freeAbelianEval P s) =
      (s.map fun p ↦ hermEigGramCharpoly x p.val).prod := by
  refine Multiset.induction_on s (by simp [hermEigGramCharpoly_zero]) fun p t ih ↦ ?_
  rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton, hermEigGramCharpoly_add, ih]
  simp

private lemma rootMultiplicity_prod_C {s : Multiset ℂ[X]} (hs : ∀ p ∈ s, p.Monic) (c : ℂ) :
    s.prod.rootMultiplicity c = (s.map fun p ↦ p.rootMultiplicity c).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p t ih =>
    have ht : ∀ q ∈ t, q.Monic := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have htm : t.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic t id fun q hq ↦ ht q hq
    rw [Multiset.prod_cons, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (hs p (Multiset.mem_cons_self _ _)).ne_zero htm.ne_zero), Multiset.map_cons,
      Multiset.sum_cons, ih ht]

private lemma rootMult_X_sub_C_sq (a c : ℂ) :
    ((X - C a) ^ 2).rootMultiplicity c = if c = a then 2 else 0 := by
  rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
    (Polynomial.X_sub_C_ne_zero a)), Polynomial.rootMultiplicity_X_sub_C]
  by_cases h : c = a <;> simp [h]

private lemma ofReal_ne_neg_one {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ≠ (-1 : ℂ) := fun h ↦ by
  have : r = -1 := Complex.ofReal_injective (by simpa using h); linarith

private lemma hermEigGramCharpoly_rootMult_singleton (u x r : ℝ) (hr : 0 ≤ r) :
    (hermEigGramCharpoly x
      (Herm.singleton (Row8Ring.ofReal u) (Row8Ring.star_ofReal u)).toBar).rootMultiplicity
        (r : ℂ) = if u = x ∧ r = 0 then 1 else 0 := by
  rw [hermEigGramCharpoly_singleton]; by_cases hux : u = x
  · subst hux; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show (X : ℂ[X]) = X - C (0 : ℂ) by simp, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hr0 : r = 0 <;> simp [hr0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hux, show (X + 1 : ℂ[X]) = X - C (-1 : ℂ) by
      simp [sub_neg_eq_add], Polynomial.rootMultiplicity_X_sub_C]; simp [hux, ofReal_ne_neg_one hr]

private lemma hermEigGramCharpoly_rootMult_block2 (u y x r : ℝ) (hr : 0 ≤ r) :
    (hermEigGramCharpoly x (row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y)).toBar).rootMultiplicity
        (r : ℂ) = if u = x ∧ r = y ^ 2 then 2 else 0 := by
  rw [hermEigGramCharpoly_block2]; by_cases hux : u = x
  · subst hux; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, rootMult_X_sub_C_sq]
    by_cases hry : r = y ^ 2
    · subst hry; simp
    · simp [hry, show (r : ℂ) ≠ (y : ℂ) ^ 2 from by
        rw [← Complex.ofReal_pow]; exact fun h ↦ hry (Complex.ofReal_injective h)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hux, show (X + 1 : ℂ[X]) = X - C (-1 : ℂ) by
      simp [sub_neg_eq_add], rootMult_X_sub_C_sq]; simp [hux, ofReal_ne_neg_one hr]

/-- Injectivity of `1 × 1` real singletons in `HermBar Row8Ring`. -/
theorem hermGen_singleton_inj {x₁ x₂ : ℝ}
    (h : (Herm.singleton (Row8Ring.ofReal x₁) (Row8Ring.star_ofReal x₁)).toBar =
      (Herm.singleton (Row8Ring.ofReal x₂) (Row8Ring.star_ofReal x₂)).toBar) : x₁ = x₂ := by
  have hm := congrArg (fun a ↦ (hermEigGramCharpoly x₁ a).rootMultiplicity ((0 : ℝ) : ℂ)) h
  rw [hermEigGramCharpoly_rootMult_singleton _ _ 0 le_rfl,
    hermEigGramCharpoly_rootMult_singleton _ _ 0 le_rfl] at hm
  by_contra hne; simp [Ne.symm hne] at hm

/-- Injectivity of `2 × 2` blocks `(x, y)` (`y > 0`) in `HermBar Row8Ring`. -/
theorem hermGen_block2_inj {x₁ y₁ x₂ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h : (row8HermBlock2 x₁ (row8EpsJ y₁) (row8EpsJ_sq y₁)).toBar =
      (row8HermBlock2 x₂ (row8EpsJ y₂) (row8EpsJ_sq y₂)).toBar) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hm := congrArg (fun a ↦ (hermEigGramCharpoly x₁ a).rootMultiplicity ((y₁ ^ 2 : ℝ) : ℂ)) h
  rw [hermEigGramCharpoly_rootMult_block2 _ _ _ _ (sq_nonneg y₁),
    hermEigGramCharpoly_rootMult_block2 _ _ _ _ (sq_nonneg y₁)] at hm
  by_cases hcond : x₂ = x₁ ∧ y₁ ^ 2 = y₂ ^ 2
  · exact ⟨hcond.1.symm, by nlinarith⟩
  · simp [hcond] at hm

/-- Singletons and `2 × 2` blocks in `HermBar Row8Ring` are distinct. -/
theorem hermGen_singleton_ne_block2 (x u y : ℝ) :
    (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar ≠
      (row8HermBlock2 u (row8EpsJ y) (row8EpsJ_sq y)).toBar := fun h ↦ by
  have := congrArg (HermBar.dimHom Row8Ring) h
  change (1 : ℕ) = 2 at this; exact absurd this (by decide)

/-- Sum of indicator `k` over a multiset equals `k * count`. -/
theorem multiset_sum_ite_eq_mul_count {α : Type*} [DecidableEq α] (k : ℕ) (p : α)
    (u : Multiset α) : (u.map fun q ↦ if q = p then k else 0).sum = k * Multiset.count p u := by
  refine Multiset.induction_on u (by simp) fun a s ih ↦ ?_
  rw [Multiset.map_cons, Multiset.sum_cons, ih]
  by_cases h : a = p
  · subst h; simp [Multiset.count_cons_self]; ring
  · simp [h, Multiset.count_cons_of_ne (Ne.symm h)]

/-- Theorem 4, Row 8 (repaired, canonical `y > 0` form; `svds_via_monoids.tex:454-457, 484`):
`HermBar Row8Ring` is freely generated by
`{[x] : x ∈ ℝ} ∪ {row8HermBlock2 x (row8EpsJ y) : x ∈ ℝ, y > 0}`. -/
theorem theorem_4_row8_repaired_canon :
    IsFreelyGeneratedBy (HermBar Row8Ring)
      ({a | ∃ x : ℝ, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
       {a | ∃ (x y : ℝ), 0 < y ∧ a = (row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar}) := by
  classical
  change IsFreelyGeneratedBy (HermBar Row8Ring) hermGenSetCanon
  refine ⟨fun s t hst ↦ ?_, hermBar_exists_decomp⟩
  rw [Multiset.ext]; intro p
  have hcount : ∀ (x : ℝ) (c : ℂ) (u : Multiset hermGenSetCanon),
      (hermEigGramCharpoly x (freeAbelianEval hermGenSetCanon u)).rootMultiplicity c =
        (u.map fun q ↦ (hermEigGramCharpoly x q.val).rootMultiplicity c).sum := fun x c u ↦ by
    have hm1 : (X + 1 : ℂ[X]).Monic := by
      simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-1 : ℂ)
    rw [hermEigGramCharpoly_freeAbelianEval, rootMultiplicity_prod_C (fun q hq ↦ by
      rcases Multiset.mem_map.mp hq with ⟨r, _, rfl⟩
      rcases r.property with ⟨u, hr⟩ | ⟨u, y, _, hr⟩
      · rw [hr, hermEigGramCharpoly_singleton]; split_ifs <;> [exact Polynomial.monic_X; exact hm1]
      · rw [hr, hermEigGramCharpoly_block2]
        split_ifs <;> [exact (Polynomial.monic_X_sub_C _).pow 2; exact hm1.pow 2]),
      Multiset.map_map]; rfl
  rcases p.property with ⟨x, hp⟩ | ⟨x, y, hy, hp⟩
  · have hsum : ∀ u : Multiset hermGenSetCanon,
        (u.map fun q ↦ (hermEigGramCharpoly x q.val).rootMultiplicity ((0 : ℝ) : ℂ)).sum =
          1 * Multiset.count p u := fun u ↦ by
      rw [← multiset_sum_ite_eq_mul_count]; congr 1; refine Multiset.map_congr rfl fun q _ ↦ ?_
      rcases q.property with ⟨u', hq⟩ | ⟨u', y', _, hq⟩
      · rw [hq, hermEigGramCharpoly_rootMult_singleton _ _ 0 le_rfl]
        by_cases hux : u' = x
        · subst hux; simp [show q = p from Subtype.ext (hq.trans hp.symm)]
        · simp [hux, show q ≠ p from fun hc ↦ hux (hermGen_singleton_inj
            (hq.symm.trans ((congrArg Subtype.val hc).trans hp)))]
      · rw [hq, hermEigGramCharpoly_rootMult_block2 _ _ _ 0 le_rfl]
        simp [show (0 : ℝ) ≠ y' ^ 2 by positivity, show q ≠ p from fun hc ↦
          hermGen_singleton_ne_block2 x u' y'
            (hp.symm.trans ((congrArg Subtype.val hc).symm.trans hq))]
    have h1 := congrArg (fun a ↦ (hermEigGramCharpoly x a).rootMultiplicity ((0 : ℝ) : ℂ)) hst
    rw [hcount x ((0 : ℝ) : ℂ) s, hcount x ((0 : ℝ) : ℂ) t, hsum s, hsum t] at h1; omega
  · have hsum : ∀ u : Multiset hermGenSetCanon,
        (u.map fun q ↦ (hermEigGramCharpoly x q.val).rootMultiplicity ((y ^ 2 : ℝ) : ℂ)).sum =
          2 * Multiset.count p u := fun u ↦ by
      rw [← multiset_sum_ite_eq_mul_count]; congr 1; refine Multiset.map_congr rfl fun q _ ↦ ?_
      rcases q.property with ⟨u', hq⟩ | ⟨u', y', hy', hq⟩
      · rw [hq, hermEigGramCharpoly_rootMult_singleton _ _ _ (sq_nonneg y)]
        simp [hy.ne', show q ≠ p from fun hc ↦ hermGen_singleton_ne_block2 u' x y
          (hq.symm.trans ((congrArg Subtype.val hc).trans hp))]
      · rw [hq, hermEigGramCharpoly_rootMult_block2 _ _ _ _ (sq_nonneg y)]
        by_cases hcond : u' = x ∧ y ^ 2 = y' ^ 2
        · have hyy : y' = y := by nlinarith
          subst hyy; rcases hcond with ⟨rfl, _⟩
          simp [show q = p from Subtype.ext (hq.trans hp.symm)]
        · have hqp : q ≠ p := fun hc ↦ by
            have := hermGen_block2_inj hy' hy (hq.symm.trans ((congrArg Subtype.val hc).trans hp))
            exact hcond ⟨this.1, by rw [this.2]⟩
          simp [hcond, hqp]
    have h1 := congrArg (fun a ↦ (hermEigGramCharpoly x a).rootMultiplicity ((y ^ 2 : ℝ) : ℂ)) hst
    rw [hcount x ((y ^ 2 : ℝ) : ℂ) s, hcount x ((y ^ 2 : ℝ) : ℂ) t, hsum s, hsum t] at h1; omega

/-- Theorem 4, Row 8 (repaired, general `δ ≠ 0` form; `svds_via_monoids.tex:454-457, 484`):
`HermBar Row8Ring` is freely generated by
`{[x] : x ∈ ℝ} ∪ {row8HermBlock2 x δ hδ : x ∈ ℝ, δ ^ 2 = 0, δ ≠ 0}`. -/
theorem theorem_4_row8_repaired :
    IsFreelyGeneratedBy (HermBar Row8Ring)
      ({a | ∃ x : ℝ, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
       {a | ∃ (x : ℝ) (δ : Row8Ring) (hδ : δ ^ 2 = 0), δ ≠ 0 ∧
         a = (row8HermBlock2 x δ hδ).toBar}) := by
  convert theorem_4_row8_repaired_canon using 1
  ext a; constructor
  · rintro (h | ⟨x, δ, hδ, hne, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, ‖δ.snd‖, norm_pos_iff.mpr fun h0 ↦
        hne (Row8Ring.ext ((Row8Ring.sq_eq_zero_iff δ).mp hδ) h0),
        row8HermBlock2_toBar_eq_epsJ x δ hδ⟩
  · rintro (h | ⟨x, y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, row8EpsJ y, row8EpsJ_sq y,
        fun h0 ↦ hy.ne' (Complex.ofReal_eq_zero.mp (congrArg Row8Ring.snd h0)), rfl⟩

end Papers.arxiv_2112_10247
