module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Matrix Tensor Product, Matrix Balls, and Shilov Boundary

Foundational matrix tensor product, complex matrix balls, operator-norm characterizations, and
Shilov boundary results from Yu. A. Neretin, *Inner functions of matrix argument and conjugacy
classes in unitary groups* (`arXiv:2109.09168v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09168.neretinProdEquiv`, `Papers.arxiv_2109_09168.neretinTensor`,
  `Papers.arxiv_2109_09168.l2_opNorm_kronecker_one_le`,
  `Papers.arxiv_2109_09168.l2_opNorm_kronecker_one_eq`,
  `Papers.arxiv_2109_09168.l2_opNorm_kronecker_le`,
  `Papers.arxiv_2109_09168.l2_opNorm_neretinTensor_le`: colexicographic tensor product and
  operator norm bounds.
* `Papers.arxiv_2109_09168.matrixBall`, `Papers.arxiv_2109_09168.closedMatrixBall`,
  `Papers.arxiv_2109_09168.matrixBallBoundary`,
  `Papers.arxiv_2109_09168.l2_opNorm_unitary_mul`,
  `Papers.arxiv_2109_09168.l2_opNorm_mul_unitary`,
  `Papers.arxiv_2109_09168.isUnit_one_sub_of_norm_lt_one`,
  `Papers.arxiv_2109_09168.exists_mem_unitaryGroup_norm_le`,
  `Papers.arxiv_2109_09168.unitaryGroup_subset_of_forall_exists_norm_le`: matrix balls and
  Shilov boundary.

## Source correspondence

* Subsection 1.1: `neretinProdEquiv`, `neretinTensor`, `neretinTensor_mul`,
  `neretinTensor_conjTranspose`, `neretinTensor_mem_unitaryGroup`, `l2_opNorm_neretinTensor_le`.
* Subsection 1.2: `matrixBall`, `closedMatrixBall`, `matrixBallBoundary`,
  `eigenvalues_conjTranspose_mul_self_le_norm_sq`,
  `exists_eigenvalues_conjTranspose_mul_self_eq_norm_sq`,
  `mem_matrixBall_iff_posDef_one_sub_conjTranspose_mul_self`,
  `exists_mem_unitaryGroup_norm_le`, `unitaryGroup_subset_of_forall_exists_norm_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09168

open Filter Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator
open scoped Topology

/-! ### 1. Neretin's colexicographic matrix tensor product -/
section NeretinTensor

/-- Index equivalence `Fin q × Fin p ≃ Fin (p * q)` with outer index `ν : Fin q` and inner index
`μ : Fin p`, matching $e_1 \otimes f_1, \dots, e_p \otimes f_1, \dots, e_p \otimes f_q$. -/
def neretinProdEquiv (p q : ℕ) : Fin q × Fin p ≃ Fin (p * q) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm q p))

/-- Definitional unfolding of `neretinProdEquiv`. -/
lemma neretinProdEquiv_def (p q : ℕ) :
    neretinProdEquiv p q = finProdFinEquiv.trans (finCongr (Nat.mul_comm q p)) := by rfl

/-- Neretin's colexicographic matrix tensor product $A \otimes B \in \mathrm{Mat}(p q, \mathbb{C})$
of $A \in \mathrm{Mat}(p, \mathbb{C})$ and $B \in \mathrm{Mat}(q, \mathbb{C})$. -/
def neretinTensor {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin (p * q)) (Fin (p * q)) ℂ :=
  (B ⊗ₖ A).submatrix (neretinProdEquiv p q).symm (neretinProdEquiv p q).symm

section NeretinTensorAlg
variable {p q : ℕ} (A A₁ A₂ : Matrix (Fin p) (Fin p) ℂ) (B B₁ B₂ : Matrix (Fin q) (Fin q) ℂ)

/-- Definitional unfolding of `neretinTensor`. -/
lemma neretinTensor_def : neretinTensor A B =
    (B ⊗ₖ A).submatrix (neretinProdEquiv p q).symm (neretinProdEquiv p q).symm := by rfl

/-- Matrix entries of `neretinTensor` in colexicographic coordinates. -/
@[simp, grind =] lemma neretinTensor_apply (i j : Fin (p * q)) : neretinTensor A B i j =
    B ((neretinProdEquiv p q).symm i).1 ((neretinProdEquiv p q).symm j).1 *
      A ((neretinProdEquiv p q).symm i).2 ((neretinProdEquiv p q).symm j).2 := by rfl

/-- Multiplicativity: $(A_1 A_2) \otimes (B_1 B_2) = (A_1 \otimes B_1)(A_2 \otimes B_2)$. -/
theorem neretinTensor_mul :
    neretinTensor (A₁ * A₂) (B₁ * B₂) = neretinTensor A₁ B₁ * neretinTensor A₂ B₂ := by
  rw [neretinTensor, neretinTensor, neretinTensor,
    ← submatrix_mul _ _ _ _ _ (neretinProdEquiv p q).symm.bijective, ← mul_kronecker_mul]

/-- Conjugate transpose of `neretinTensor`: $(A \otimes B)^* = A^* \otimes B^*$. -/
theorem neretinTensor_conjTranspose : (neretinTensor A B)ᴴ = neretinTensor Aᴴ Bᴴ := by
  rw [neretinTensor, neretinTensor, conjTranspose_submatrix, conjTranspose_kronecker]

/-- Factorization $(1_p \otimes B)(A \otimes 1_q) = A \otimes B$. -/
theorem one_neretinTensor_mul_neretinTensor_one :
    neretinTensor 1 B * neretinTensor A 1 = neretinTensor A B := by
  rw [← neretinTensor_mul, one_mul, mul_one]

/-- Commuted factorization $(A \otimes 1_q)(1_p \otimes B) = A \otimes B$. -/
theorem neretinTensor_one_mul_one_neretinTensor :
    neretinTensor A 1 * neretinTensor 1 B = neretinTensor A B := by
  rw [← neretinTensor_mul, mul_one, one_mul]
end NeretinTensorAlg

/-- Tensor product of identity matrices in `neretinTensor` is the identity matrix. -/
@[simp] lemma neretinTensor_one_one (p q : ℕ) :
    neretinTensor (1 : Matrix (Fin p) (Fin p) ℂ) (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  rw [neretinTensor, one_kronecker_one, submatrix_one_equiv]

/-- If $A \in \mathrm{U}(p)$ and $B \in \mathrm{U}(q)$, then `neretinTensor A B` lies in
$\mathrm{U}(p q)$. -/
theorem neretinTensor_mem_unitaryGroup {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    {B : Matrix (Fin q) (Fin q) ℂ} (hA : A ∈ unitaryGroup (Fin p) ℂ)
    (hB : B ∈ unitaryGroup (Fin q) ℂ) : neretinTensor A B ∈ unitaryGroup (Fin (p * q)) ℂ := by
  rw [mem_unitaryGroup_iff] at hA hB ⊢
  rw [star_eq_conjTranspose, neretinTensor_conjTranspose, ← neretinTensor_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hA, hB, neretinTensor_one_one]

/-- Simultaneous row-and-column reindexing preserves the Euclidean operator norm. -/
theorem l2_opNorm_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) : ‖A.submatrix e e‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.bijective]
  let hH := isHermitian_conjTranspose_mul_self A
  conv_lhs => rw [hH.spectral_theorem]
  conv_rhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  let U' : unitaryGroup m ℂ :=
    ⟨(hH.eigenvectorUnitary : Matrix n n ℂ).submatrix e e,
      submatrix_equiv_mem_unitary.mpr hH.eigenvectorUnitary.2⟩
  have hsub : ((hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ)).submatrix e e =
      (U' : Matrix m m ℂ) * diagonal (fun i ↦ RCLike.ofReal (K := ℂ) (hH.eigenvalues (e i))) *
        star (U' : Matrix m m ℂ) := by
    rw [submatrix_mul _ _ _ _ _ e.bijective, submatrix_mul _ _ _ _ _ e.bijective,
      submatrix_diagonal_equiv]; rfl
  rw [hsub, ← Unitary.coe_star, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    norm_le_pi_norm (RCLike.ofReal ∘ hH.eigenvalues : n → ℂ) (e i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_)
  simpa only [Function.comp_apply, e.apply_symm_apply] using
    norm_le_pi_norm (fun i : m ↦ RCLike.ofReal (K := ℂ) (hH.eigenvalues (e i))) (e.symm j)

private lemma l2_opNorm_sq_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ^ 2 =
      ‖fun ik : m × n ↦ ((isHermitian_conjTranspose_mul_self A).eigenvalues ik.1 : ℂ)‖ := by
  let hH := isHermitian_conjTranspose_mul_self A
  let φ := kroneckerOneStarAlgHom ℂ (α := ℂ) (m := m) n
  let U' : unitaryGroup (m × n) ℂ := ⟨φ hH.eigenvectorUnitary,
    Unitary.map_mem φ hH.eigenvectorUnitary.2⟩
  have hdiag : φ (diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
      diagonal (fun ik : m × n ↦ (hH.eigenvalues ik.1 : ℂ)) := by
    ext ⟨i, k⟩ ⟨i', k'⟩; by_cases hi : i = i' <;> by_cases hk : k = k' <;>
      simp [φ, kroneckerOneStarAlgHom_apply, kroneckerMap_apply, hi, hk]
  have hφ_eq : (Aᴴ * A) ⊗ₖ (1 : Matrix n n ℂ) = φ (Aᴴ * A) :=
    (kroneckerOneStarAlgHom_apply (Aᴴ * A)).symm
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_kronecker,
    ← mul_kronecker_mul, conjTranspose_one, mul_one, hφ_eq]
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul, map_star, hdiag]
  change ‖(U' : Matrix (m × n) (m × n) ℂ) * diagonal (fun ik : m × n ↦ (hH.eigenvalues ik.1 : ℂ)) *
    star (U' : Matrix (m × n) (m × n) ℂ)‖ = _
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]

private lemma l2_opNorm_sq_eq_eigen {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖A‖ ^ 2 = ‖fun i : m ↦ ((isHermitian_conjTranspose_mul_self A).eigenvalues i : ℂ)‖ := by
  let hH := isHermitian_conjTranspose_mul_self A
  rw [sq, ← l2_opNorm_conjTranspose_mul_self]
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]; rfl

/-- Tensoring a square matrix on the right by `1` does not increase the Euclidean operator norm. -/
theorem l2_opNorm_kronecker_one_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [l2_opNorm_sq_kronecker_one, l2_opNorm_sq_eq_eigen]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ik ↦
    norm_le_pi_norm (fun i : m ↦ ((isHermitian_conjTranspose_mul_self A).eigenvalues i : ℂ)) ik.1

/-- When `0 < j`, tensoring on the right by `1 : Matrix (Fin j) (Fin j) ℂ` preserves the norm. -/
theorem l2_opNorm_kronecker_one_eq {p j : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (hj : 0 < j) :
    ‖A ⊗ₖ (1 : Matrix (Fin j) (Fin j) ℂ)‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_kronecker_one_le A)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [l2_opNorm_sq_kronecker_one, l2_opNorm_sq_eq_eigen]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm
    (fun ik : Fin p × Fin j ↦ ((isHermitian_conjTranspose_mul_self A).eigenvalues ik.1 : ℂ))
    (i, ⟨0, hj⟩)

/-- Submultiplicativity of the Euclidean operator norm under Kronecker products:
`‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have hswap : (1 : Matrix m m ℂ) ⊗ₖ B =
      (B ⊗ₖ (1 : Matrix m m ℂ)).submatrix (Equiv.prodComm m n) (Equiv.prodComm m n) := by
    ext ⟨i, k⟩ ⟨i', k'⟩; simp [kroneckerMap_apply, mul_comm]
  have h1B : ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [hswap, l2_opNorm_submatrix_equiv]; exact l2_opNorm_kronecker_one_le B
  exact (hfac ▸ l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_kronecker_one_le A) h1B (norm_nonneg _) (norm_nonneg _))

/-- Euclidean operator norm bound for `neretinTensor`: `‖neretinTensor A B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_neretinTensor_le {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
    (B : Matrix (Fin q) (Fin q) ℂ) : ‖neretinTensor A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [neretinTensor, l2_opNorm_submatrix_equiv, mul_comm]; exact l2_opNorm_kronecker_le B A

end NeretinTensor

/-! ### 2. Matrix balls, operator norm characterizations, and Shilov boundary -/
section MatrixBall

/-- Open matrix ball $\mathrm{B}_n = \{z \in \mathrm{Mat}(n, \mathbb{C}) \mid \|z\| < 1\}$. -/
def matrixBall (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {z | ‖z‖ < 1}

/-- Closed matrix ball
$\overline{\mathrm{B}}_n = \{z \in \mathrm{Mat}(n, \mathbb{C}) \mid \|z\| \le 1\}$. -/
def closedMatrixBall (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {z | ‖z‖ ≤ 1}

/-- Norm-$1$ boundary sphere $\{z \in \mathrm{Mat}(n, \mathbb{C}) \mid \|z\| = 1\}$. -/
def matrixBallBoundary (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := {z | ‖z‖ = 1}

/-- Definitional unfolding of `matrixBall`. -/
lemma matrixBall_def (n : ℕ) : matrixBall n = {z : Matrix (Fin n) (Fin n) ℂ | ‖z‖ < 1} := by rfl
/-- Definitional unfolding of `closedMatrixBall`. -/
lemma closedMatrixBall_def (n : ℕ) :
    closedMatrixBall n = {z : Matrix (Fin n) (Fin n) ℂ | ‖z‖ ≤ 1} := by rfl
/-- Definitional unfolding of `matrixBallBoundary`. -/
lemma matrixBallBoundary_def (n : ℕ) :
    matrixBallBoundary n = {z : Matrix (Fin n) (Fin n) ℂ | ‖z‖ = 1} := by rfl
/-- Membership in `matrixBall n` is strict contraction `‖z‖ < 1`. -/
@[simp, grind =] lemma mem_matrixBall_iff {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ} :
    z ∈ matrixBall n ↔ ‖z‖ < 1 := by rfl
/-- Membership in `closedMatrixBall n` is contraction `‖z‖ ≤ 1`. -/
@[simp, grind =] lemma mem_closedMatrixBall_iff {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ} :
    z ∈ closedMatrixBall n ↔ ‖z‖ ≤ 1 := by rfl
/-- Membership in `matrixBallBoundary n` is unit operator norm `‖z‖ = 1`. -/
@[simp, grind =] lemma mem_matrixBallBoundary_iff {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ} :
    z ∈ matrixBallBoundary n ↔ ‖z‖ = 1 := by rfl
/-- `matrixBall n` coincides with `Metric.ball 0 1` in the Euclidean operator norm. -/
theorem matrixBall_eq_ball (n : ℕ) :
    matrixBall n = Metric.ball (0 : Matrix (Fin n) (Fin n) ℂ) 1 := by ext z; simp
/-- `closedMatrixBall n` coincides with `Metric.closedBall 0 1` in the Euclidean operator norm. -/
theorem closedMatrixBall_eq_closedBall (n : ℕ) :
    closedMatrixBall n = Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) 1 := by ext z; simp
/-- `matrixBallBoundary n` coincides with `Metric.sphere 0 1` in the Euclidean operator norm. -/
theorem matrixBallBoundary_eq_sphere (n : ℕ) :
    matrixBallBoundary n = Metric.sphere (0 : Matrix (Fin n) (Fin n) ℂ) 1 := by ext z; simp
/-- The zero matrix lies in `matrixBall n`. -/
lemma zero_mem_matrixBall (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ matrixBall n := by
  simp
/-- The zero matrix lies in `closedMatrixBall n`. -/
lemma zero_mem_closedMatrixBall (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℂ) ∈ closedMatrixBall n := by simp

/-- The open matrix ball is contained in the closed matrix ball. -/
theorem matrixBall_subset_closedMatrixBall (n : ℕ) : matrixBall n ⊆ closedMatrixBall n :=
  fun _ hz ↦ mem_closedMatrixBall_iff.mpr (mem_matrixBall_iff.mp hz).le

/-- `matrixBall n` is an open subset of `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isOpen_matrixBall (n : ℕ) : IsOpen (matrixBall n) := by
  rw [matrixBall_eq_ball]; exact isOpen_ball

/-- `closedMatrixBall n` is compact. -/
theorem isCompact_closedMatrixBall (n : ℕ) : IsCompact (closedMatrixBall n) := by
  let : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := NormedSpace.complexToReal
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := inferInstance
  rw [closedMatrixBall_eq_closedBall]; exact isCompact_closedBall 0 1

/-- `matrixBall n` is connected. -/
theorem isConnected_matrixBall (n : ℕ) : IsConnected (matrixBall n) := by
  let : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := NormedSpace.complexToReal
  exact ⟨⟨0, zero_mem_matrixBall n⟩,
    matrixBall_eq_ball n ▸ (convex_ball (0 : Matrix (Fin n) (Fin n) ℂ) 1).isPreconnected⟩

/-- The topological closure of `matrixBall n` is `closedMatrixBall n`. -/
theorem closure_matrixBall_eq_closedMatrixBall (n : ℕ) :
    closure (matrixBall n) = closedMatrixBall n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h₁ : matrixBall 0 = univ :=
      eq_univ_of_forall fun z ↦ Subsingleton.elim z 0 ▸ zero_mem_matrixBall 0
    have h₂ : closedMatrixBall 0 = univ :=
      eq_univ_of_forall fun z ↦ Subsingleton.elim z 0 ▸ zero_mem_closedMatrixBall 0
    rw [h₁, h₂, closure_univ]
  · have : NeZero n := ⟨hn⟩; have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
    rw [matrixBall_eq_ball, closedMatrixBall_eq_closedBall]; exact closure_ball 0 one_ne_zero

/-- For `n ≠ 0`, the topological frontier of `matrixBall n` is `matrixBallBoundary n`. -/
theorem frontier_matrixBall_eq_matrixBallBoundary (n : ℕ) [NeZero n] :
    frontier (matrixBall n) = matrixBallBoundary n := by
  let : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := NormedSpace.complexToReal
  have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
  rw [matrixBall_eq_ball, matrixBallBoundary_eq_sphere]; exact frontier_ball 0 one_ne_zero

/-- Left multiplication by a unitary matrix preserves the Euclidean operator norm. -/
theorem l2_opNorm_unitary_mul {m n : ℕ} {u : Matrix (Fin m) (Fin m) ℂ}
    (hu : u ∈ unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin n) ℂ) : ‖u * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ u A,
    ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hu, Matrix.one_mul]

/-- Right multiplication by a unitary matrix preserves the Euclidean operator norm. -/
theorem l2_opNorm_mul_unitary {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ unitaryGroup (Fin n) ℂ) : ‖A * u‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose (A * u), conjTranspose_mul, ← star_eq_conjTranspose u,
    l2_opNorm_unitary_mul (Unitary.star_mem hu), l2_opNorm_conjTranspose]

/-- Every unitary matrix lies in `closedMatrixBall n`. -/
theorem unitaryGroup_subset_closedMatrixBall (n : ℕ) :
    (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ closedMatrixBall n :=
  fun u hu ↦ mem_closedMatrixBall_iff.mpr <| by
    simpa only [mul_one] using
      (l2_opNorm_unitary_mul hu (1 : Matrix (Fin n) (Fin n) ℂ)).trans_le l2_opNorm_one_le

/-- For `n ≠ 0`, every unitary matrix lies in `matrixBallBoundary n`. -/
theorem unitaryGroup_subset_matrixBallBoundary (n : ℕ) [NeZero n] :
    (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ matrixBallBoundary n := by
  intro u hu; have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := inferInstance
  exact CStarRing.norm_of_mem_unitary hu

/-- The unitary group $\mathrm{U}(n)$ is a closed subset of `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isClosed_unitaryGroup (n : ℕ) :
    IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  rw [show (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
    {u | star u * u = 1 ∧ u * star u = 1} from Set.ext fun _ ↦ Unitary.mem_iff]
  exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_star) continuous_const)

/-- The unitary group $\mathrm{U}(n)$ is a compact subset of `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isCompact_unitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  (isCompact_closedMatrixBall n).of_isClosed_subset (isClosed_unitaryGroup n)
    (unitaryGroup_subset_closedMatrixBall n)

/-- Every eigenvalue of `zᴴ * z` is bounded above by `‖z‖ ^ 2`. -/
theorem eigenvalues_conjTranspose_mul_self_le_norm_sq {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : (isHermitian_conjTranspose_mul_self z).eigenvalues i ≤ ‖z‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨i⟩
  refine (isGreatest_spectrum_conjTranspose_mul_self z).2 ?_
  rw [(isHermitian_conjTranspose_mul_self z).spectrum_real_eq_range_eigenvalues]
  exact mem_range_self i

/-- For `n ≠ 0`, `‖z‖ ^ 2` is attained as an eigenvalue of `zᴴ * z`. -/
theorem exists_eigenvalues_conjTranspose_mul_self_eq_norm_sq {n : ℕ} [NeZero n]
    (z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ i : Fin n, (isHermitian_conjTranspose_mul_self z).eigenvalues i = ‖z‖ ^ 2 := by
  have hmem := (isGreatest_spectrum_conjTranspose_mul_self z).1
  rwa [(isHermitian_conjTranspose_mul_self z).spectrum_real_eq_range_eigenvalues, mem_range] at hmem

private lemma star_dotProduct_one_sub_conjTranspose_mul_self_mulVec {n : ℕ}
    (z : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : star x ⬝ᵥ (1 - zᴴ * z) *ᵥ x =
      ((‖WithLp.toLp 2 x‖ ^ 2 -
        ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z (WithLp.toLp 2 x)‖ ^ 2 : ℝ) : ℂ) := by
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hv : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', v]
  have hzv : star (z *ᵥ x) ⬝ᵥ (z *ᵥ x) =
      ((‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      ofLp_toEuclideanCLM, v]
  rw [sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_star, hv, hzv, Complex.ofReal_sub]

section LoewnerAndUnits
variable {n : ℕ} {z M : Matrix (Fin n) (Fin n) ℂ}

/-- Loewner characterization of `matrixBall n`: `z ∈ matrixBall n` iff `(1 - zᴴ * z).PosDef`. -/
theorem mem_matrixBall_iff_posDef_one_sub_conjTranspose_mul_self :
    z ∈ matrixBall n ↔ (1 - zᴴ * z).PosDef := by
  rw [mem_matrixBall_iff, posDef_iff_dotProduct_mulVec]
  refine ⟨fun hz ↦ ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self z), fun x hx ↦ ?_⟩,
    fun h ↦ ?_⟩
  · rw [star_dotProduct_one_sub_conjTranspose_mul_self_mulVec]
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
    have hlt : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z v‖ < ‖v‖ :=
      ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z).le_opNorm v).trans_lt
        (by rw [l2_opNorm_toEuclideanCLM]; exact mul_lt_of_lt_one_left hv_pos hz)
    exact RCLike.ofReal_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero))
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Subsingleton.elim z 0, norm_zero]; exact zero_lt_one
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨v, hv1, -, hv_norm⟩ := exists_unit_eigenvector_conjTranspose_mul_self z
      have hv_ne : v.ofLp ≠ 0 := fun hv0 ↦ by
        have : v = 0 := WithLp.ofLp_injective 2 hv0; simp [this] at hv1
      have h0 := (RCLike.pos_iff.mp (h.2 hv_ne)).1
      rw [star_dotProduct_one_sub_conjTranspose_mul_self_mulVec, WithLp.toLp_ofLp,
        toEuclideanCLM_apply, hv_norm, hv1, one_pow, RCLike.re_to_complex, Complex.ofReal_re,
        sub_pos] at h0
      exact (sq_lt_one_iff₀ (norm_nonneg z)).mp h0

/-- Dual Loewner characterization: `z ∈ matrixBall n` iff `(1 - z * zᴴ).PosDef`. -/
theorem mem_matrixBall_iff_posDef_one_sub_mul_conjTranspose_self :
    z ∈ matrixBall n ↔ (1 - z * zᴴ).PosDef := by
  have hz : z ∈ matrixBall n ↔ zᴴ ∈ matrixBall n := by simp [l2_opNorm_conjTranspose]
  rw [hz, mem_matrixBall_iff_posDef_one_sub_conjTranspose_mul_self, conjTranspose_conjTranspose]

/-- Loewner characterization: `z ∈ closedMatrixBall n` iff `(1 - zᴴ * z).PosSemidef`. -/
theorem mem_closedMatrixBall_iff_posSemidef_one_sub_conjTranspose_mul_self :
    z ∈ closedMatrixBall n ↔ (1 - zᴴ * z).PosSemidef := by
  rw [mem_closedMatrixBall_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hz ↦ ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self z), fun x ↦ ?_⟩,
    fun h ↦ ?_⟩
  · rw [star_dotProduct_one_sub_conjTranspose_mul_self_mulVec]
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
    have hle : ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z v‖ ≤ ‖v‖ :=
      ((toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z).le_opNorm v).trans
        (by rw [l2_opNorm_toEuclideanCLM]; exact mul_le_of_le_one_left (norm_nonneg v) hz)
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2))
  · rw [← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) z).opNorm_le_bound zero_le_one fun v ↦ ?_
    have h0 := (RCLike.nonneg_iff.mp (h.2 v.ofLp)).1
    rw [star_dotProduct_one_sub_conjTranspose_mul_self_mulVec, WithLp.toLp_ofLp,
      RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg] at h0
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h0

/-- Dual Loewner characterization: `z ∈ closedMatrixBall n` iff `(1 - z * zᴴ).PosSemidef`. -/
theorem mem_closedMatrixBall_iff_posSemidef_one_sub_mul_conjTranspose_self :
    z ∈ closedMatrixBall n ↔ (1 - z * zᴴ).PosSemidef := by
  have hz : z ∈ closedMatrixBall n ↔ zᴴ ∈ closedMatrixBall n := by simp [l2_opNorm_conjTranspose]
  rw [hz, mem_closedMatrixBall_iff_posSemidef_one_sub_conjTranspose_mul_self,
    conjTranspose_conjTranspose]

/-- If `‖M‖ < 1`, then `1 - M` is a unit in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isUnit_one_sub_of_norm_lt_one (hM : ‖M‖ < 1) : IsUnit (1 - M) := by
  let : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := NormedSpace.complexToReal
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := inferInstance
  exact (Units.oneSub M hM).isUnit

/-- If `‖M‖ < 1`, then `(1 - M).det` is a unit in `ℂ`. -/
theorem isUnit_det_one_sub_of_norm_lt_one (hM : ‖M‖ < 1) : IsUnit (1 - M).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hM)

/-- If `‖M‖ < 1`, then `(1 - M).det ≠ 0`. -/
theorem det_one_sub_ne_zero_of_norm_lt_one (hM : ‖M‖ < 1) : (1 - M).det ≠ 0 :=
  (isUnit_det_one_sub_of_norm_lt_one hM).ne_zero

end LoewnerAndUnits

/-! #### Differentiability helpers and Shilov boundary theorem -/

private noncomputable def entryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun z ↦ by
      change ‖z i j‖ ≤ 1 * ‖z‖; simpa only [one_mul] using norm_apply_le_l2_opNorm z i j

/-- Matrix entry evaluation `z ↦ z i j` is complex differentiable. -/
theorem differentiable_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Differentiable ℂ (fun z : Matrix (Fin m) (Fin n) ℂ ↦ z i j) := (entryCLM i j).differentiable

/-- A matrix-valued map is complex differentiable at `x` whenever each entry is. -/
theorem differentiableAt_matrix_of_entries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m n : ℕ} {G : E → Matrix (Fin m) (Fin n) ℂ} {x : E}
    (hG : ∀ (i : Fin m) (j : Fin n), DifferentiableAt ℂ (fun y ↦ G y i j) x) :
    DifferentiableAt ℂ G x := by
  have heq : G = fun y ↦ ∑ i : Fin m, ∑ j : Fin n, G y i j • Matrix.single i j (1 : ℂ) := by
    funext y; refine (matrix_eq_sum_single (G y)).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ext; simp [single_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hG i j).smul_const _

private lemma torus_push_coords {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : ∀ (w : Fin n → ℂ), (∀ j, ‖w j‖ ≤ 1) → ∀ (i : Fin n) (ξ : ℂ), ‖ξ‖ ≤ 1 →
      DifferentiableAt ℂ (fun ζ ↦ g (Function.update w i ζ)) ξ) :
    ∀ (s : Finset (Fin n)) (w : Fin n → ℂ), (∀ j, ‖w j‖ ≤ 1) →
      ∃ w' : Fin n → ℂ, (∀ j, ‖w' j‖ ≤ 1) ∧ (∀ j ∉ s, w' j = w j) ∧
        (∀ j ∈ s, ‖w' j‖ = 1) ∧ ‖g w‖ ≤ ‖g w'‖ := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty =>
    exact fun w hw ↦ ⟨w, hw, fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (Finset.notMem_empty _), le_rfl⟩
  | @insert i s hi ih =>
    intro w hw; let ψ : ℂ → ℂ := fun ζ ↦ g (Function.update w i ζ)
    have hψ : ∀ ξ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ ψ ξ := fun ξ hξ ↦
      hg w hw i ξ (mem_closedBall_zero_iff.mp hξ)
    have hψ_dc : DiffContOnCl ℂ ψ (ball (0 : ℂ) 1) :=
      ⟨fun ξ hξ ↦ (hψ ξ (ball_subset_closedBall hξ)).differentiableWithinAt,
        fun ξ hξ ↦ (hψ ξ (closure_ball_subset_closedBall hξ)).continuousAt.continuousWithinAt⟩
    obtain ⟨ξ₀, hξ₀_fr, hξ₀_max⟩ :=
      Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩ hψ_dc
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hξ₀_fr
    have hw_le : ‖ψ (w i)‖ ≤ ‖ψ ξ₀‖ := hξ₀_max <| by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hw i
    let w₁ : Fin n → ℂ := Function.update w i ξ₀
    have hw₁ : ∀ j, ‖w₁ j‖ ≤ 1 := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp [w₁, hξ₀_fr]
      · simp [w₁, hj, hw j]
    obtain ⟨w', hw'_le, hw'_out, hw'_in, hw₁_le⟩ := ih w₁ hw₁
    refine ⟨w', hw'_le, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hj; rw [hw'_out j hj.2]
      exact Function.update_of_ne hj.1 _ _
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [hw'_out j hi]; simp [w₁, hξ₀_fr]
      · exact hw'_in j hjs
    · simpa only [ψ, Function.update_eq_self] using hw_le.trans hw₁_le

/-- **Maximum modulus principle on the Shilov boundary $\mathrm{U}(n)$**: every function continuous
on `closedMatrixBall n` and complex differentiable on `matrixBall n` attains an upper bound for its
modulus on `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_mem_unitaryGroup_norm_le {n : ℕ} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hf_cont : ContinuousOn f (closedMatrixBall n))
    (hf_diff : DifferentiableOn ℂ f (matrixBall n))
    {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ closedMatrixBall n) :
    ∃ u ∈ Matrix.unitaryGroup (Fin n) ℂ, ‖f z‖ ≤ ‖f u‖ := by
  obtain ⟨U, V, hz_svd⟩ := exists_unitary_mul_diagonal_mul_unitary z
  let w₀ : Fin n → ℂ := fun i ↦ ((toEuclideanLin z).singularValues i : ℂ)
  let Φ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ (U : Matrix (Fin n) (Fin n) ℂ) * diagonal w * (V : Matrix (Fin n) (Fin n) ℂ)
  have hΦw₀ : Φ w₀ = z := hz_svd.symm
  have hΦ_norm : ∀ w : Fin n → ℂ, ‖Φ w‖ = ‖w‖ := fun w ↦ by
    simp only [Φ]; rw [l2_opNorm_mul_unitary _ V.2, l2_opNorm_unitary_mul U.2, l2_opNorm_diagonal]
  have hw₀ : ∀ i : Fin n, ‖w₀ i‖ ≤ 1 := fun i ↦ (norm_le_pi_norm w₀ i).trans <| by
    rw [← hΦ_norm w₀, hΦw₀]; exact mem_closedMatrixBall_iff.mp hz
  have hΦ_unit : ∀ w : Fin n → ℂ, (∀ i, ‖w i‖ = 1) → Φ w ∈ unitaryGroup (Fin n) ℂ :=
    fun w hw ↦ mul_mem (mul_mem U.2 (diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ by
      rw [Unitary.mem_iff_star_mul_self, Complex.star_def, Complex.conj_mul', hw i]; norm_num))) V.2
  set r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hseq : ∀ m : ℕ, ∃ u ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ‖f ((r m : ℂ) • z)‖ ≤ ‖f ((r m : ℂ) • u)‖ := fun m ↦ by
    have hr_pos : 0 < r m := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have hr_lt : r m < 1 := sub_lt_self 1 (by positivity)
    let g : (Fin n → ℂ) → ℂ := fun w ↦ f ((r m : ℂ) • Φ w)
    have hg : ∀ (w : Fin n → ℂ), (∀ j, ‖w j‖ ≤ 1) → ∀ (i : Fin n) (ξ : ℂ), ‖ξ‖ ≤ 1 →
        DifferentiableAt ℂ (fun ζ ↦ g (Function.update w i ζ)) ξ := fun w hw i ξ hξ ↦ by
      have hγ_diff : DifferentiableAt ℂ (fun ζ ↦ (r m : ℂ) • Φ (Function.update w i ζ)) ξ := by
        refine differentiableAt_matrix_of_entries fun a b ↦ ?_
        have hent : (fun ζ : ℂ ↦ ((r m : ℂ) • Φ (Function.update w i ζ)) a b) = fun ζ ↦
            (r m : ℂ) * ∑ k : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) a k *
              Function.update w i ζ k * (V : Matrix (Fin n) (Fin n) ℂ) k b := by
          funext ζ; rw [Matrix.smul_apply, smul_eq_mul]; congr 1; dsimp only [Φ]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Matrix.mul_diagonal (Function.update w i ζ) (U : Matrix (Fin n) (Fin n) ℂ) a k]
        rw [hent]; refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).const_mul _
        rcases eq_or_ne k i with rfl | hki
        · simp only [Function.update_self]
          exact ((differentiableAt_const _).fun_mul differentiableAt_id).mul_const _
        · simp only [Function.update_of_ne hki]; exact differentiableAt_const _
      have hγ_mem : (r m : ℂ) • Φ (Function.update w i ξ) ∈ matrixBall n := by
        rw [mem_matrixBall_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos, hΦ_norm]
        have hupd : ‖Function.update w i ξ‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
            rcases eq_or_ne j i with rfl | hj
            · simpa using hξ
            · simpa [hj] using hw j
        exact (mul_le_of_le_one_right hr_pos.le hupd).trans_lt hr_lt
      exact (hf_diff.differentiableAt ((isOpen_matrixBall n).mem_nhds hγ_mem)).comp ξ hγ_diff
    obtain ⟨w', -, -, hw'_unit, hg_le⟩ := torus_push_coords hg Finset.univ w₀ hw₀
    exact ⟨Φ w', hΦ_unit w' fun i ↦ hw'_unit i (Finset.mem_univ i),
      by simpa only [g, hΦw₀] using hg_le⟩
  choose u hu_mem hu_le using hseq
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_unitaryGroup n).tendsto_subseq hu_mem
  have hr_lim : Tendsto (fun k ↦ (r (φ k) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hreal : Tendsto r atTop (𝓝 (1 : ℝ)) := by
      simpa [r, add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact (Complex.continuous_ofReal.tendsto 1).comp (hreal.comp hφ_mono.tendsto_atTop)
  have hlim_norm : ∀ {X : ℕ → Matrix (Fin n) (Fin n) ℂ} {M : Matrix (Fin n) (Fin n) ℂ},
      M ∈ closedMatrixBall n → (∀ k, X k ∈ closedMatrixBall n) → Tendsto X atTop (𝓝 M) →
      Tendsto (fun k ↦ ‖f ((r (φ k) : ℂ) • X k)‖) atTop (𝓝 ‖f M‖) := fun {X M} hM hX hXL ↦ by
    have hsmul : Tendsto (fun k ↦ (r (φ k) : ℂ) • X k) atTop (𝓝 M) := by
      have h1 := hr_lim.smul hXL; rwa [one_smul] at h1
    have hmem : ∀ k, (r (φ k) : ℂ) • X k ∈ closedMatrixBall n := fun k ↦ by
      have hr0 : 0 ≤ r (φ k) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [mem_closedMatrixBall_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_closedMatrixBall_iff.mp (hX k))).trans
        (sub_le_self 1 (by positivity))
    exact ((hf_cont M hM).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsmul
        (Eventually.of_forall hmem))).norm
  exact ⟨u₀, hu₀_mem, le_of_tendsto_of_tendsto
    (hlim_norm hz (fun _ ↦ hz) tendsto_const_nhds)
    (hlim_norm (unitaryGroup_subset_closedMatrixBall n hu₀_mem)
      (fun k ↦ unitaryGroup_subset_closedMatrixBall n (hu_mem (φ k))) hφ_lim)
    (Eventually.of_forall fun k ↦ hu_le (φ k))⟩

private noncomputable def unitaryPeakPoly {n : ℕ} (u₀ z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (((n : ℂ)⁻¹ * (u₀ᴴ * z).trace) + 1) / 2

private lemma differentiable_unitaryPeakPoly {n : ℕ} (u₀ : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ (unitaryPeakPoly u₀) := by
  intro z
  rw [show unitaryPeakPoly u₀ = fun w ↦ (((n : ℂ)⁻¹ * (u₀ᴴ * w).trace) + 1) * (2⁻¹ : ℂ) by
    funext w; unfold unitaryPeakPoly; rw [div_eq_mul_inv]]
  refine ((DifferentiableAt.const_mul ?_ _).add_const (1 : ℂ)).mul_const (2⁻¹ : ℂ)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ (differentiable_entry k i z).const_mul _

private lemma unitaryPeakPoly_self {n : ℕ} [NeZero n] {u₀ : Matrix (Fin n) (Fin n) ℂ}
    (hu₀ : u₀ ∈ unitaryGroup (Fin n) ℂ) : unitaryPeakPoly u₀ u₀ = 1 := by
  unfold unitaryPeakPoly
  rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hu₀, trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]; norm_num

private lemma unitaryPeakPoly_norm_le_one_and_eq_iff {n : ℕ} [NeZero n]
    {u₀ z : Matrix (Fin n) (Fin n) ℂ} (hu₀ : u₀ ∈ unitaryGroup (Fin n) ℂ)
    (hz : z ∈ closedMatrixBall n) :
    ‖unitaryPeakPoly u₀ z‖ ≤ 1 ∧ (‖unitaryPeakPoly u₀ z‖ = 1 ↔ z = u₀) := by
  let M : Matrix (Fin n) (Fin n) ℂ := u₀ᴴ * z
  have hM_norm : ‖M‖ ≤ 1 := by
    rw [show M = star u₀ * z from rfl, l2_opNorm_unitary_mul (Unitary.star_mem hu₀)]
    exact mem_closedMatrixBall_iff.mp hz
  set ζ : ℂ := (n : ℂ)⁻¹ * M.trace
  have hζ_norm : ‖ζ‖ ≤ 1 := by
    simpa only [Fintype.card_fin, ζ] using (norm_normalized_trace_le_l2_opNorm M).trans hM_norm
  have hle : ‖unitaryPeakPoly u₀ z‖ ≤ 1 := by
    change ‖(ζ + 1) / 2‖ ≤ 1; rw [norm_div, RCLike.norm_ofNat]
    have htri := norm_add_le ζ 1; rw [norm_one] at htri; linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ by subst h; rw [unitaryPeakPoly_self hu₀, norm_one]⟩⟩
  change ‖(ζ + 1) / 2‖ = 1 at heq
  rw [norm_div, RCLike.norm_ofNat, div_eq_one_iff_eq (by norm_num)] at heq
  have hζ_eq_one : ζ = 1 := by
    have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 := by
      have h1 : ‖ζ‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg ζ)).mpr hζ_norm
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hsum2 : (ζ.re + 1) ^ 2 + ζ.im ^ 2 = 4 := by
      have h4 : ‖ζ + 1‖ ^ 2 = 4 := by rw [heq]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h4
      simpa only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
        ← sq] using h4
    have hre : ζ.re = 1 := by nlinarith [sq_nonneg (ζ.re - 1), sq_nonneg ζ.im]
    have him : ζ.im = 0 := by nlinarith [sq_nonneg ζ.im]
    exact Complex.ext (by simpa using hre) (by simpa using him)
  have htr_eq : M.trace = (n : ℂ) :=
    ((inv_mul_eq_one₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))).mp hζ_eq_one).symm
  have hid : (1 - M)ᴴ * (1 - M) + (1 - Mᴴ * M) = 1 + 1 - M - Mᴴ := by
    rw [conjTranspose_sub, conjTranspose_one]; noncomm_ring
  have hpsd := mem_closedMatrixBall_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hM_norm
  have htr_psd : 0 ≤ (1 - Mᴴ * M).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have htr_rhs : (1 + 1 - M - Mᴴ).trace.re = 0 := by
    simp [trace_sub, trace_add, trace_one, trace_conjTranspose, htr_eq]
  have hhs : ∑ i : Fin n, ∑ j : Fin n, ‖(1 - M) j i‖ ^ 2 = ((1 - M)ᴴ * (1 - M)).trace.re := by
    let K : Matrix (Fin n) (Fin n) ℂ := 1 - M
    change ∑ i : Fin n, ∑ j : Fin n, ‖K j i‖ ^ 2 = (Kᴴ * K).trace.re
    rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hhs_le : ∑ i : Fin n, ∑ j : Fin n, ‖(1 - M) j i‖ ^ 2 ≤ 0 := by
    have htr_eq0 := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X.trace.re) hid
    rw [trace_add, Complex.add_re, htr_rhs, ← hhs] at htr_eq0; linarith
  have hM_eq_one : M = 1 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖(1 - M) j i‖).mp
        (le_antisymm hhs_le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine (sub_eq_zero.mp (Matrix.ext fun j i ↦ ?_)).symm
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖(1 - M) k i‖).mp
      (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  rw [← Matrix.one_mul z, ← Unitary.mul_star_self_of_mem hu₀, star_eq_conjTranspose,
    Matrix.mul_assoc, show u₀ᴴ * z = M from rfl, hM_eq_one, Matrix.mul_one]

/-- **Minimality of the Shilov boundary $\mathrm{U}(n)$**: for `n ≠ 0`, any subset
`K ⊆ closedMatrixBall n` on which every function continuous on `closedMatrixBall n` and complex
differentiable on `matrixBall n` attains an upper bound for its modulus contains `U(n)`. -/
theorem unitaryGroup_subset_of_forall_exists_norm_le {n : ℕ} [NeZero n]
    {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hK : K ⊆ closedMatrixBall n)
    (hmax : ∀ f : Matrix (Fin n) (Fin n) ℂ → ℂ,
      ContinuousOn f (closedMatrixBall n) → DifferentiableOn ℂ f (matrixBall n) →
      ∀ z ∈ closedMatrixBall n, ∃ w ∈ K, ‖f z‖ ≤ ‖f w‖) :
    (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ K := by
  intro u₀ hu₀
  have hf_diff := differentiable_unitaryPeakPoly u₀
  obtain ⟨w, hwK, hle⟩ := hmax (unitaryPeakPoly u₀) hf_diff.continuous.continuousOn
    hf_diff.differentiableOn u₀ (unitaryGroup_subset_closedMatrixBall n hu₀)
  rw [unitaryPeakPoly_self hu₀, norm_one] at hle
  obtain ⟨hw_le, hw_iff⟩ := unitaryPeakPoly_norm_le_one_and_eq_iff hu₀ (hK hwK)
  exact hw_iff.mp (le_antisymm hw_le hle) ▸ hwK

end MatrixBall

end Papers.arxiv_2109_09168
