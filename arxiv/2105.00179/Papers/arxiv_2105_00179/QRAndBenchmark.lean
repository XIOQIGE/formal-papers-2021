module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry
import Papers.arxiv_2105_00179.Defs
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Radial-Dilation Benchmark and Real QR Triangularization

This module proves the bounded-domain radial-dilation non-isometric benchmark
`x ↦ (1 + ε / (2 * d)) • x` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d`, basic
isometry (`isometry_toEuclideanLin_of_mem_orthogonalGroup`) and transposition lemmas for
`Matrix.orthogonalGroup (Fin n) ℝ`, the real QR decomposition with nonnegative diagonal entries
(Theorem 2.1, `main.tex:433`), and simultaneous orthogonal upper-triangularization of
standard-basis images (Lemma 2.2, `main.tex:634`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_00179

/-! ### 1. Radial-dilation benchmark on closed Euclidean balls -/

/-- On `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` with `1 ≤ d` and `0 < ε`, the radial
dilation `x ↦ (1 + ε / (2 * d)) • x` is a `Metric.IsRoughIsometricEmbedding ε`. -/
theorem isRoughIsometricEmbedding_smul_closedBall {n : ℕ} {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    Metric.IsRoughIsometricEmbedding ε
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d ↦
        (1 + ε / (2 * d)) • x.1) := by
  rw [isRoughIsometricEmbedding_subtype_iff]
  refine ⟨hε.le, fun x y ↦ ?_⟩
  have hscale : 0 ≤ 1 + ε / (2 * d) := by positivity
  have hsub :
      ‖(1 + ε / (2 * d)) • x.1 - (1 + ε / (2 * d)) • y.1‖ - ‖x.1 - y.1‖ =
        (ε / (2 * d)) * ‖x.1 - y.1‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hscale]
    ring
  rw [hsub, abs_of_nonneg (by positivity)]
  have hx : ‖x.1‖ ≤ d := by
    have hx' := Metric.mem_closedBall.mp x.2
    rwa [dist_zero_right] at hx'
  have hy : ‖y.1‖ ≤ d := by
    have hy' := Metric.mem_closedBall.mp y.2
    rwa [dist_zero_right] at hy'
  have hxy : ‖x.1 - y.1‖ ≤ 2 * d := by
    calc ‖x.1 - y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
      _ ≤ d + d := add_le_add hx hy
      _ = 2 * d := by ring
  calc (ε / (2 * d)) * ‖x.1 - y.1‖ ≤ (ε / (2 * d)) * (2 * d) := by gcongr
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- For `1 ≤ n`, `1 ≤ d`, and `0 < ε`, the radial dilation `x ↦ (1 + ε / (2 * d)) • x` on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d` is not an exact isometry. -/
theorem not_isometry_smul_closedBall {n : ℕ} {d ε : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hε : 0 < ε) :
    ¬ Isometry
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d ↦
        (1 + ε / (2 * d)) • x.1) := by
  intro hiso
  let i₀ : Fin n := ⟨0, by omega⟩
  have hx₀_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 d :=
    Metric.mem_closedBall_self (by linarith)
  have hx₁_mem : EuclideanSpace.single i₀ (1 : ℝ) ∈ Metric.closedBall 0 d := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using hd
  have hdist := hiso.dist_eq ⟨EuclideanSpace.single i₀ 1, hx₁_mem⟩ ⟨0, hx₀_mem⟩
  simp only [Subtype.dist_eq, dist_zero_right, smul_zero, norm_smul] at hdist
  have hsingle : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
  have hscale : 0 ≤ 1 + ε / (2 * d) := by positivity
  rw [Real.norm_of_nonneg hscale, hsingle, mul_one] at hdist
  have hpos : 0 < ε / (2 * d) := by positivity
  linarith

/-- Joint non-isometric benchmark witness on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d`:
for `1 ≤ n`, `1 ≤ d`, and `0 < ε`, the radial dilation `x ↦ (1 + ε / (2 * d)) • x` is a
`Metric.IsRoughIsometricEmbedding ε`, fixes `0`, and is not an `Isometry`. -/
theorem isRoughIsometricEmbedding_and_not_isometry_smul_closedBall
    {n : ℕ} {d ε : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hε : 0 < ε) :
    Metric.IsRoughIsometricEmbedding ε
        (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d ↦
          (1 + ε / (2 * d)) • x.1) ∧
      ((fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d ↦
        (1 + ε / (2 * d)) • x.1) ⟨0, Metric.mem_closedBall_self (by linarith)⟩ = 0) ∧
      ¬ Isometry
        (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) d ↦
          (1 + ε / (2 * d)) • x.1) :=
  ⟨isRoughIsometricEmbedding_smul_closedBall hd hε, smul_zero _,
    not_isometry_smul_closedBall hn hd hε⟩

/-! ### 2. Orthogonal matrices and Euclidean linear isometries -/

/-- The transpose of an orthogonal real matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Pᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hP

/-- Multiplying by `P` and then `Pᵀ` via `Matrix.toEuclideanLin` is the identity when
`P ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem toEuclideanLin_transpose_apply_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin Pᵀ (Matrix.toEuclideanLin P x) = x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hP]

/-- Multiplying by `Pᵀ` and then `P` via `Matrix.toEuclideanLin` is the identity when
`P ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem toEuclideanLin_apply_transpose_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin P (Matrix.toEuclideanLin Pᵀ x) = x :=
  toEuclideanLin_transpose_apply_self (transpose_mem_orthogonalGroup hP) x

/-- Every real orthogonal matrix preserves the Euclidean norm under `Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin P x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner :
      @inner ℝ _ _ (Matrix.toEuclideanLin P x) (Matrix.toEuclideanLin P x) =
        @inner ℝ _ _ (Matrix.toEuclideanLin Pᵀ (Matrix.toEuclideanLin P x)) x := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [toEuclideanLin_transpose_apply_self hP] at hinner
  simpa [real_inner_self_eq_norm_sq] using hinner

/-- Every real orthogonal matrix induces an `Isometry` of `EuclideanSpace ℝ (Fin n)`. -/
theorem isometry_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Isometry (Matrix.toEuclideanLin P) :=
  AddMonoidHomClass.isometry_of_norm (Matrix.toEuclideanLin P)
    (norm_toEuclideanLin_of_mem_orthogonalGroup hP)

/-! ### 3. Real QR decomposition and basis-image triangularization -/

/-- **Real QR decomposition** (Theorem 2.1, `main.tex:433`): every real `n × n` matrix `A`
factors as `A = Q * R` with `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`, `R.IsUpperTriangular`, and
nonnegative diagonal entries `0 ≤ R i i`. -/
theorem exists_orthogonal_mul_upperTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ R : Matrix (Fin n) (Fin n) ℝ,
      R.IsUpperTriangular ∧ (∀ i : Fin n, 0 ≤ R i i) ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hA⟩ := Matrix.exists_qr_factorization A
  exact ⟨Q, hQ, R, Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hR_trap,
    fun i ↦ hR_diag i i rfl, hA⟩

/-- **Orthogonal upper-triangularization of standard-basis images**
(Lemma 2.2, `main.tex:634`): for any subset `D` of `EuclideanSpace ℝ (Fin n)` containing the
standard basis vectors `EuclideanSpace.single i 1` and any map `f : D → EuclideanSpace ℝ (Fin n)`,
there exist an orthogonal matrix `P ∈ Matrix.orthogonalGroup (Fin n) ℝ` and real numbers `e' i j`
with `0 ≤ e' i i` such that
`(Matrix.toEuclideanLin P (f ⟨EuclideanSpace.single i 1, he i⟩)).ofLp j` equals `e' i j` for
`j ≤ i` and `0` for `i < j`. -/
theorem exists_orthogonal_basis_images_triangular {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (he : ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) ∈ D)
    (f : D → EuclideanSpace ℝ (Fin n)) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ e' : Fin n → Fin n → ℝ,
      (∀ i j : Fin n,
        (Matrix.toEuclideanLin P (f ⟨EuclideanSpace.single i 1, he i⟩)).ofLp j =
          if j ≤ i then e' i j else 0) ∧
      (∀ i : Fin n, 0 ≤ e' i i) := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j i ↦ (f ⟨EuclideanSpace.single i 1, he i⟩).ofLp j
  obtain ⟨Q, hQ, R, hR_tri, hR_diag, hA⟩ := exists_orthogonal_mul_upperTriangular A
  have hQtA : Qᵀ * A = R := by
    rw [hA, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mul]
  refine ⟨Qᵀ, transpose_mem_orthogonalGroup hQ, fun i j ↦ R j i, fun i j ↦ ?_, hR_diag⟩
  have hcoord :
      (Matrix.toEuclideanLin Qᵀ (f ⟨EuclideanSpace.single i 1, he i⟩)).ofLp j = R j i := by
    rw [← hQtA]
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcoord]
  split_ifs with hji
  · rfl
  · exact hR_tri (not_le.mp hji)

end Papers.arxiv_2105_00179
