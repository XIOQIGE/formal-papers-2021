module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Spectral Norm, Trace-Power Bounds, Frobenius Trick, and Loewner Order

Matrix-analytic foundation for the approximate PSD decomposition and norm bounds of
`arXiv:2111.09250` (`psdness.tex`, `well-conditioned-L.tex`, `appendix-norm-bounds.tex`):

- `matOpNorm`: Euclidean spectral norm of a real matrix and its C*-algebraic properties.
- `matOpNorm_pow_two_mul_le_trace_pow`: trace-power bound `‖A‖^(2q) ≤ trace ((A * Aᵀ)^q)`.
- `trace_mul_transpose_eq_sum` and `frobenius_trick_second_part`
  (`lem:frobenius-trick-second-part`, `psdness.tex:1364`):
  Frobenius trace identity and Cauchy–Schwarz bound on expected traces of sums of random matrices.
- `convex_comb_opNorm_pow_expect_le`: $L^{2q}$ Jensen/Minkowski trace-power bound for convex
  combinations of random matrices (proving the quasi-indicator convex-combination step with
  sharp constant `1`).
- `LoewnerLe` and projected spectral/cross-term inequalities (`well-conditioned-L.tex:55-62`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Matrix Real
open scoped BigOperators

/-- Spectral (`ℓ² → ℓ²` operator) norm of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- Spectral norm is nonnegative. -/
theorem matOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

/-- Spectral norm of `0` is `0`. -/
@[simp]
theorem matOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    matOpNorm (0 : Matrix m n ℝ) = 0 := by
  simp [matOpNorm]

/-- Triangle inequality for `matOpNorm`. -/
theorem matOpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  simpa [matOpNorm, map_add] using
    norm_add_le (Matrix.toEuclideanLin A).toContinuousLinearMap
      (Matrix.toEuclideanLin B).toContinuousLinearMap

/-- Finite-sum triangle inequality for `matOpNorm`. -/
theorem matOpNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (A : ι → Matrix m n ℝ) :
    matOpNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, matOpNorm (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (matOpNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Scalar homogeneity of `matOpNorm`. -/
theorem matOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) :
    matOpNorm (c • A) = |c| * matOpNorm A := by
  simpa [matOpNorm, map_smul, Real.norm_eq_abs] using
    norm_smul c (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Spectral norm bound on matrix-vector multiplication. -/
theorem norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ matOpNorm A * ‖x‖ :=
  ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap x

/-- Characterization of `matOpNorm A ≤ C` via Euclidean vectors. -/
theorem matOpNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) :
    matOpNorm A ≤ C ↔ ∀ x : EuclideanSpace ℝ n, ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hC

/-- Submultiplicativity of `matOpNorm`. -/
theorem matOpNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  rw [matOpNorm_le_iff _ (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B))]
  intro x
  have hcomp : Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp]
  calc ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x)‖
      ≤ matOpNorm A * ‖Matrix.toEuclideanLin B x‖ := norm_toEuclideanLin_le A _
    _ ≤ matOpNorm A * (matOpNorm B * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B x) (matOpNorm_nonneg A)
    _ = matOpNorm A * matOpNorm B * ‖x‖ := by ring

/-- Spectral norm is invariant under transposition. -/
theorem matOpNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matOpNorm Aᵀ = matOpNorm A := by
  let f := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hadj : (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap = f.adjoint := by
    ext x i
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact congrArg (fun g : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n ↦ (g x) i) h1
  simp [matOpNorm, f, hadj]

/-- C*-identity: `matOpNorm (A * Aᵀ) = (matOpNorm A)^2`. -/
theorem matOpNorm_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    matOpNorm (A * Aᵀ) = (matOpNorm A) ^ 2 := by
  apply le_antisymm
  · calc matOpNorm (A * Aᵀ) ≤ matOpNorm A * matOpNorm Aᵀ := matOpNorm_mul_le A Aᵀ
      _ = (matOpNorm A) ^ 2 := by rw [matOpNorm_transpose, sq]
  · rw [← matOpNorm_transpose A]
    have h1 : matOpNorm Aᵀ ≤ Real.sqrt (matOpNorm (A * Aᵀ)) := by
      rw [matOpNorm_le_iff _ (Real.sqrt_nonneg _)]
      intro x
      have hsq : ‖Matrix.toEuclideanLin Aᵀ x‖ ^ 2 ≤ matOpNorm (A * Aᵀ) * ‖x‖ ^ 2 := by
        have hinner : ‖Matrix.toEuclideanLin Aᵀ x‖ ^ 2 =
            inner ℝ (Matrix.toEuclideanLin Aᵀ x) (Matrix.toEuclideanLin Aᵀ x) :=
          (real_inner_self_eq_norm_sq _).symm
        have hadj : inner ℝ (Matrix.toEuclideanLin Aᵀ x) (Matrix.toEuclideanLin Aᵀ x) =
            inner ℝ x (Matrix.toEuclideanLin (A * Aᵀ) x) := by
          have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin Aᵀ) x
            (Matrix.toEuclideanLin Aᵀ x)
          have ha : (Matrix.toEuclideanLin Aᵀ).adjoint = Matrix.toEuclideanLin A := by
            have := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) Aᵀ).symm
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at this
            exact this
          rw [← h, ha]
          congr 1
          ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hinner, hadj]
        calc inner ℝ x (Matrix.toEuclideanLin (A * Aᵀ) x)
            ≤ ‖x‖ * ‖Matrix.toEuclideanLin (A * Aᵀ) x‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖ * (matOpNorm (A * Aᵀ) * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (A * Aᵀ) x) (norm_nonneg x)
          _ = matOpNorm (A * Aᵀ) * ‖x‖ ^ 2 := by ring
      have hsq2 : ‖Matrix.toEuclideanLin Aᵀ x‖ ^ 2 ≤
          (Real.sqrt (matOpNorm (A * Aᵀ)) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (matOpNorm_nonneg _)]
        exact hsq
      exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    calc (matOpNorm Aᵀ) ^ 2 ≤ (Real.sqrt (matOpNorm (A * Aᵀ))) ^ 2 :=
          pow_le_pow_left₀ (matOpNorm_nonneg _) h1 2
      _ = matOpNorm (A * Aᵀ) := Real.sq_sqrt (matOpNorm_nonneg _)

/-- Inner-product evaluation of a matrix via `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) (x y : EuclideanSpace ℝ m) :
    inner ℝ x (Matrix.toEuclideanLin B y) = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, mul_comm]

/-- Trace of a power of a real Hermitian matrix equals the sum of the `q`-th powers of its
eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues_pow {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) (q : ℕ) :
    (B ^ q).trace = ∑ i : m, (hB.eigenvalues i) ^ q := by
  have hspec := hB.spectral_theorem
  let U : Matrix m m ℝ := (hB.eigenvectorUnitary : Matrix m m ℝ)
  have hUU : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hB_eq : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def] using hspec
  have hpow : ∀ k : ℕ, B ^ k = U * Matrix.diagonal (fun i ↦ (hB.eigenvalues i) ^ k) * Uᵀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      exact hU_mul.symm
    | succ k ih =>
      calc B ^ (k + 1) = B ^ k * B := pow_succ B k
        _ = (U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ k) * Uᵀ) *
              (U * Matrix.diagonal hB.eigenvalues * Uᵀ) := by
            rw [ih]
            exact congrArg ((U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ k) * Uᵀ) * ·) hB_eq
        _ = U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ k) * (Uᵀ * U) *
              Matrix.diagonal hB.eigenvalues * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ k) *
              Matrix.diagonal hB.eigenvalues) * Uᵀ := by
            rw [hUU, Matrix.mul_one]
            simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ hB.eigenvalues i ^ (k + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            rfl
  rw [hpow q, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

/-- **Trace-power spectral norm bound**: for any real matrix `A` and any `q ≥ 1`,
`(matOpNorm A)^(2 * q) ≤ Matrix.trace ((A * Aᵀ) ^ q)`. -/
theorem matOpNorm_pow_two_mul_le_trace_pow {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (matOpNorm A) ^ (2 * q) ≤ ((A * Aᵀ) ^ q).trace := by
  let B : Matrix m m ℝ := A * Aᵀ
  have hB_eq : B = A * Aᴴ := by simp [B, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hB : B.IsHermitian := hB_eq ▸ Matrix.isHermitian_mul_conjTranspose_self A
  have heig_nonneg : ∀ i : m, 0 ≤ hB.eigenvalues i := fun i ↦ by
    have h0 := Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i
    convert h0 using 2
  rw [trace_pow_eq_sum_eigenvalues_pow hB q]
  by_cases hm : Nonempty m
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ hB.eigenvalues Finset.univ_nonempty
    have hnorm_sq : (matOpNorm A) ^ 2 ≤ hB.eigenvalues i₀ := by
      rw [← matOpNorm_mul_transpose_self A]
      rw [matOpNorm_le_iff _ (heig_nonneg i₀)]
      intro x
      let b := hB.eigenvectorBasis
      have hx : ‖Matrix.toEuclideanLin B x‖ ^ 2 =
          ∑ i : m, (hB.eigenvalues i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
        rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : b.repr (Matrix.toEuclideanLin B x) i = hB.eigenvalues i * b.repr x i := by
          rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
          have hsym : inner ℝ (b i) (Matrix.toEuclideanLin B x) =
              inner ℝ (Matrix.toEuclideanLin B (b i)) x := by
            have := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin B) (b i) x
            have ha : (Matrix.toEuclideanLin B).adjoint = Matrix.toEuclideanLin B := by
              rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]
            rw [ha] at this
            rw [real_inner_comm (Matrix.toEuclideanLin B x), this, real_inner_comm]
          rw [hsym]
          have hev : Matrix.toEuclideanLin B (b i) = hB.eigenvalues i • b i := by
            ext j
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
              congrFun (hB.mulVec_eigenvectorBasis i) j
          rw [hev, real_inner_smul_left]
        rw [hcomp, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hle : ‖Matrix.toEuclideanLin B x‖ ^ 2 ≤ (hB.eigenvalues i₀ * ‖x‖) ^ 2 := by
        rw [hx, mul_pow, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hli : hB.eigenvalues i ≤ hB.eigenvalues i₀ := hi₀ i (Finset.mem_univ i)
        have hsqi : (hB.eigenvalues i) ^ 2 ≤ (hB.eigenvalues i₀) ^ 2 :=
          pow_le_pow_left₀ (heig_nonneg i) hli 2
        exact mul_le_mul_of_nonneg_right hsqi (sq_nonneg _)
      exact le_of_sq_le_sq hle (mul_nonneg (heig_nonneg i₀) (norm_nonneg x))
    calc (matOpNorm A) ^ (2 * q) = ((matOpNorm A) ^ 2) ^ q := by rw [pow_mul]
      _ ≤ (hB.eigenvalues i₀) ^ q := pow_le_pow_left₀ (sq_nonneg _) hnorm_sq q
      _ ≤ ∑ i : m, (hB.eigenvalues i) ^ q :=
          Finset.single_le_sum (fun i _ ↦ pow_nonneg (heig_nonneg i) q) (Finset.mem_univ i₀)
  · have hzero : matOpNorm A = 0 := by
      apply le_antisymm _ (matOpNorm_nonneg A)
      rw [matOpNorm_le_iff _ le_rfl]
      intro x
      have : Matrix.toEuclideanLin A x = 0 := by
        ext i; exact (hm ⟨i⟩).elim
      simp [this]
    have h2q : 2 * q ≠ 0 := by omega
    rw [hzero, zero_pow h2q]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (heig_nonneg i) q

/-- Spectral norm is bounded by the Frobenius norm `√(trace (A * Aᵀ))`. -/
theorem matOpNorm_le_sqrt_trace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matOpNorm A ≤ Real.sqrt (A * Aᵀ).trace := by
  classical
  have h := matOpNorm_pow_two_mul_le_trace_pow A (q := 1) le_rfl
  simp only [mul_one, pow_one] at h
  exact (Real.le_sqrt (matOpNorm_nonneg A) ((sq_nonneg _).trans h)).mpr h

/-- Trace of `A * Bᵀ` equals the Frobenius inner product `∑ a, ∑ b, A a b * B a b`. -/
theorem trace_mul_transpose_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A * Bᵀ).trace = ∑ a : m, ∑ b : n, A a b * B a b := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Trace of `A * Aᵀ` is nonnegative. -/
theorem trace_mul_transpose_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    0 ≤ (A * Aᵀ).trace := by
  rw [trace_mul_transpose_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (A a b)

/-- **Lemma (`lem:frobenius-trick-second-part`, `psdness.tex:1364-1378`)**:
for any finite-probability average with nonnegative weights `w` and random matrices `M_1, …, M_k`,
`E[trace ((∑_i M_i) (∑_i M_i)ᵀ)] ≤ (∑_i √(E[trace (M_i M_iᵀ)]))^2`. -/
theorem frobenius_trick_second_part {Ω ι m n : Type*} [Fintype Ω] [Fintype m] [Fintype n]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (s : Finset ι) (M : ι → Ω → Matrix m n ℝ) :
    (∑ ω : Ω, w ω * ((∑ i ∈ s, M i ω) * (∑ i ∈ s, M i ω)ᵀ).trace) ≤
      (∑ i ∈ s, Real.sqrt (∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace)) ^ 2 := by
  have hcs : ∀ i j : ι,
      ∑ ω : Ω, w ω * (M i ω * (M j ω)ᵀ).trace ≤
        Real.sqrt (∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace) *
          Real.sqrt (∑ ω : Ω, w ω * (M j ω * (M j ω)ᵀ).trace) := by
    intro i j
    have hsq : (∑ ω : Ω, w ω * (M i ω * (M j ω)ᵀ).trace) ^ 2 ≤
        (∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace) *
          (∑ ω : Ω, w ω * (M j ω * (M j ω)ᵀ).trace) := by
      let f : Ω × m × n → ℝ := fun t ↦ Real.sqrt (w t.1) * M i t.1 t.2.1 t.2.2
      let g : Ω × m × n → ℝ := fun t ↦ Real.sqrt (w t.1) * M j t.1 t.2.1 t.2.2
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × m × n)) f g
      have hl : ∑ t : Ω × m × n, f t * g t = ∑ ω : Ω, w ω * (M i ω * (M j ω)ᵀ).trace := by
        simp only [f, g, Fintype.sum_prod_type, trace_mul_transpose_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        calc Real.sqrt (w ω) * M i ω a b * (Real.sqrt (w ω) * M j ω a b)
            = (Real.sqrt (w ω) * Real.sqrt (w ω)) * (M i ω a b * M j ω a b) := by ring
          _ = w ω * (M i ω a b * M j ω a b) := by rw [Real.mul_self_sqrt (hw ω)]
      have hr1 : ∑ t : Ω × m × n, f t ^ 2 = ∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace := by
        simp only [f, Fintype.sum_prod_type, trace_mul_transpose_eq_sum, Finset.mul_sum, mul_pow,
          Real.sq_sqrt (hw _)]
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring
      have hr2 : ∑ t : Ω × m × n, g t ^ 2 = ∑ ω : Ω, w ω * (M j ω * (M j ω)ᵀ).trace := by
        simp only [g, Fintype.sum_prod_type, trace_mul_transpose_eq_sum, Finset.mul_sum, mul_pow,
          Real.sq_sqrt (hw _)]
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hl, hr1, hr2] at h1
      exact h1
    have hnn1 : 0 ≤ ∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (trace_mul_transpose_self_nonneg _)
    have hnn2 : 0 ≤ ∑ ω : Ω, w ω * (M j ω * (M j ω)ᵀ).trace :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (trace_mul_transpose_self_nonneg _)
    have hsq2 : (∑ ω : Ω, w ω * (M i ω * (M j ω)ᵀ).trace) ^ 2 ≤
        (Real.sqrt (∑ ω : Ω, w ω * (M i ω * (M i ω)ᵀ).trace) *
          Real.sqrt (∑ ω : Ω, w ω * (M j ω * (M j ω)ᵀ).trace)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      exact hsq
    exact le_of_sq_le_sq hsq2 (by positivity)
  have hexp : ∑ ω : Ω, w ω * ((∑ i ∈ s, M i ω) * (∑ i ∈ s, M i ω)ᵀ).trace =
      ∑ i ∈ s, ∑ j ∈ s, ∑ ω : Ω, w ω * (M i ω * (M j ω)ᵀ).trace := by
    have hinner : ∀ ω : Ω, ((∑ i ∈ s, M i ω) * (∑ i ∈ s, M i ω)ᵀ).trace =
        ∑ i ∈ s, ∑ j ∈ s, (M i ω * (M j ω)ᵀ).trace := fun ω ↦ by
      simp_rw [trace_mul_transpose_eq_sum, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      calc ∑ a : m, ∑ b : n, ∑ i ∈ s, ∑ j ∈ s, M i ω a b * M j ω a b
          = ∑ a : m, ∑ i ∈ s, ∑ b : n, ∑ j ∈ s, M i ω a b * M j ω a b :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i ∈ s, ∑ a : m, ∑ b : n, ∑ j ∈ s, M i ω a b * M j ω a b := Finset.sum_comm
        _ = ∑ i ∈ s, ∑ a : m, ∑ j ∈ s, ∑ b : n, M i ω a b * M j ω a b :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i ∈ s, ∑ j ∈ s, ∑ a : m, ∑ b : n, M i ω a b * M j ω a b :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hexp, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcs i j

/-- **Convex-combination trace-power bound**: if `M ω = ∑ i ∈ s, c i • M_i ω` with nonnegative
weights `c i ≥ 0`, `∑ c i ≤ 1`, and `q ≥ 1`, then
`E[(matOpNorm (M ω))^(2q)] ≤ B` whenever every `E[trace ((M_i ω * (M_i ω)ᵀ)^q)] ≤ B`. -/
theorem convex_comb_opNorm_pow_expect_le {Ω ι m n : Type*} [Fintype Ω] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (hcsum : ∑ i ∈ s, c i ≤ 1)
    (M : ι → Ω → Matrix m n ℝ) {q : ℕ} (hq : 1 ≤ q) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ s, ∑ ω : Ω, w ω * ((M i ω * (M i ω)ᵀ) ^ q).trace ≤ B) :
    ∑ ω : Ω, w ω * (matOpNorm (∑ i ∈ s, c i • M i ω)) ^ (2 * q) ≤ B := by
  have hpt : ∀ ω : Ω,
      (matOpNorm (∑ i ∈ s, c i • M i ω)) ^ (2 * q) ≤
        ∑ i ∈ s, c i * (matOpNorm (M i ω)) ^ (2 * q) := by
    intro ω
    have htri : matOpNorm (∑ i ∈ s, c i • M i ω) ≤ ∑ i ∈ s, c i * matOpNorm (M i ω) := by
      refine (matOpNorm_sum_le s _).trans ?_
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [matOpNorm_smul, abs_of_nonneg (hc i hi)]
    rcases eq_or_lt_of_le (Finset.sum_nonneg hc) with hsum0 | hsumpos
    · have hc0 : ∀ i ∈ s, c i = 0 := fun i hi ↦
        le_antisymm (by have := Finset.single_le_sum hc hi; linarith) (hc i hi)
      have hM0 : ∑ i ∈ s, c i • M i ω = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i hi, zero_smul]
      rw [hM0, matOpNorm_zero, zero_pow (by omega)]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) (pow_nonneg (matOpNorm_nonneg _) _)
    · set S := ∑ i ∈ s, c i
      have hconv := convexOn_pow (𝕜 := ℝ) (2 * q)
      have hj := hconv.map_sum_le (t := s) (w := fun i ↦ c i / S)
        (p := fun i ↦ matOpNorm (M i ω))
        (fun i hi ↦ div_nonneg (hc i hi) hsumpos.le)
        (by rw [← Finset.sum_div, div_self hsumpos.ne'])
        (fun i _ ↦ Set.mem_Ici.mpr (matOpNorm_nonneg _))
      have hscale : (∑ i ∈ s, c i * matOpNorm (M i ω)) ^ (2 * q) =
          S ^ (2 * q) * (∑ i ∈ s, (c i / S) * matOpNorm (M i ω)) ^ (2 * q) := by
        rw [← mul_pow, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hsumpos.ne']
      calc (matOpNorm (∑ i ∈ s, c i • M i ω)) ^ (2 * q)
          ≤ (∑ i ∈ s, c i * matOpNorm (M i ω)) ^ (2 * q) :=
            pow_le_pow_left₀ (matOpNorm_nonneg _) htri _
        _ = S ^ (2 * q) * (∑ i ∈ s, (c i / S) * matOpNorm (M i ω)) ^ (2 * q) := hscale
        _ ≤ S ^ (2 * q) * ∑ i ∈ s, (c i / S) * (matOpNorm (M i ω)) ^ (2 * q) :=
            mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hj) (by positivity)
        _ = S ^ (2 * q - 1) * ∑ i ∈ s, c i * (matOpNorm (M i ω)) ^ (2 * q) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpowS : S ^ (2 * q) / S = S ^ (2 * q - 1) := by
              conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, pow_succ]
              exact mul_div_cancel_right₀ _ hsumpos.ne'
            calc S ^ (2 * q) * (c i / S * matOpNorm (M i ω) ^ (2 * q))
                = (S ^ (2 * q) / S) * (c i * matOpNorm (M i ω) ^ (2 * q)) := by ring
              _ = S ^ (2 * q - 1) * (c i * matOpNorm (M i ω) ^ (2 * q)) := by rw [hpowS]
        _ ≤ 1 * ∑ i ∈ s, c i * (matOpNorm (M i ω)) ^ (2 * q) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hsumpos.le hcsum)
              (Finset.sum_nonneg fun i hi ↦
                mul_nonneg (hc i hi) (pow_nonneg (matOpNorm_nonneg _) _))
        _ = ∑ i ∈ s, c i * (matOpNorm (M i ω)) ^ (2 * q) := one_mul _
  calc ∑ ω : Ω, w ω * (matOpNorm (∑ i ∈ s, c i • M i ω)) ^ (2 * q)
      ≤ ∑ ω : Ω, w ω * ∑ i ∈ s, c i * (matOpNorm (M i ω)) ^ (2 * q) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
    _ = ∑ i ∈ s, c i * ∑ ω : Ω, w ω * (matOpNorm (M i ω)) ^ (2 * q) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    _ ≤ ∑ i ∈ s, c i * ∑ ω : Ω, w ω * ((M i ω * (M i ω)ᵀ) ^ q).trace := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hc i hi)
        exact Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (matOpNorm_pow_two_mul_le_trace_pow (M i ω) hq) (hw ω)
    _ ≤ ∑ i ∈ s, c i * B :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hbound i hi) (hc i hi)
    _ = (∑ i ∈ s, c i) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hcsum hB
    _ = B := one_mul B

/-- Loewner order `A ⪯ B` on real square matrices (`(B - A).PosSemidef`). -/
def LoewnerLe {n : Type*} (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

/-- Reflexivity of `LoewnerLe`. -/
theorem loewnerLe_refl {n : Type*} (A : Matrix n n ℝ) : LoewnerLe A A := by
  simpa [LoewnerLe] using Matrix.PosSemidef.zero (n := n) (R := ℝ)

/-- Transitivity of `LoewnerLe`. -/
theorem loewnerLe_trans {n : Type*} {A B C : Matrix n n ℝ}
    (h1 : LoewnerLe A B) (h2 : LoewnerLe B C) : LoewnerLe A C := by
  have h : C - A = (C - B) + (B - A) := by abel
  rw [LoewnerLe, h]
  exact h2.add h1

/-- Additivity of `LoewnerLe`. -/
theorem loewnerLe_add {n : Type*} {A₁ B₁ A₂ B₂ : Matrix n n ℝ}
    (h1 : LoewnerLe A₁ B₁) (h2 : LoewnerLe A₂ B₂) : LoewnerLe (A₁ + A₂) (B₁ + B₂) := by
  have h : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [LoewnerLe, h]
  exact h1.add h2

/-- Finite-sum monotonicity of `LoewnerLe`. -/
theorem loewnerLe_sum {ι n : Type*} (s : Finset ι)
    {A B : ι → Matrix n n ℝ} (h : ∀ i ∈ s, LoewnerLe (A i) (B i)) :
    LoewnerLe (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using loewnerLe_refl (0 : Matrix n n ℝ)
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact loewnerLe_add (h a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Nonnegative scalar multiplication preserves `LoewnerLe`. -/
theorem loewnerLe_smul {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℝ}
    (h : LoewnerLe A B) : LoewnerLe (c • A) (c • B) := by
  rw [LoewnerLe, ← smul_sub]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul]
    have hij : (B - A) j i = (B - A) i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.1 i) j
    rw [hij]
  · have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c • (B - A)) i j * xj) =
        c * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B - A) i j * xj) := by
      simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact mul_nonneg hc (h.2 x)

/-- Congruence `C * A * Cᵀ ⪯ C * B * Cᵀ` preserves `LoewnerLe`. -/
theorem loewnerLe_conj {m n : Type*} [Fintype n]
    (C : Matrix m n ℝ) {A B : Matrix n n ℝ} (h : LoewnerLe A B) :
    LoewnerLe (C * A * Cᵀ) (C * B * Cᵀ) := by
  rw [LoewnerLe]
  have heq : C * B * Cᵀ - C * A * Cᵀ = C * (B - A) * Cᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact h.mul_mul_conjTranspose_same C

/-- `A * Aᵀ ⪯ (matOpNorm A)^2 • P` whenever `P` is an orthogonal projection with `P * A = A`. -/
theorem mul_transpose_self_loewnerLe_proj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (P : Matrix m m ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P)
    (hPA : P * A = A) :
    LoewnerLe (A * Aᵀ) ((matOpNorm A) ^ 2 • P) := by
  classical
  rw [LoewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    have hPij : P j i = P i j := congrFun (congrFun hPsym i) j
    rw [hPij]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · let y : EuclideanSpace ℝ m := WithLp.toLp 2 (P *ᵥ x)
    have hPx : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hPidem]
    have hAx : Aᵀ *ᵥ x = Aᵀ *ᵥ (P *ᵥ x) := by
      have hAt : Aᵀ * P = Aᵀ := by
        calc Aᵀ * P = Aᵀ * Pᵀ := by rw [hPsym]
          _ = (P * A)ᵀ := (Matrix.transpose_mul P A).symm
          _ = Aᵀ := by rw [hPA]
      rw [Matrix.mulVec_mulVec, hAt]
    have hquad1 : x ⬝ᵥ (P *ᵥ x) = ‖y‖ ^ 2 := by
      calc x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by rw [hPx]
        _ = (x ᵥ* P) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
        _ = (Pᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [hPsym]
        _ = ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [y, dotProduct, sq]
    have hquad2 : x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = ‖Matrix.toEuclideanLin Aᵀ y‖ ^ 2 := by
      calc x ⬝ᵥ ((A * Aᵀ) *ᵥ x)
          = x ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = (x ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
        _ = (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = (Aᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) := by rw [hAx]
        _ = ‖Matrix.toEuclideanLin Aᵀ y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [y, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]
    have hstep : star x ⬝ᵥ (((matOpNorm A) ^ 2 • P - A * Aᵀ) *ᵥ x) =
        (matOpNorm A) ^ 2 * ‖y‖ ^ 2 - ‖Matrix.toEuclideanLin Aᵀ y‖ ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, star_trivial,
        smul_eq_mul, hquad1, hquad2]
    rw [hstep, sub_nonneg]
    have hle := norm_toEuclideanLin_le Aᵀ y
    rw [matOpNorm_transpose] at hle
    calc ‖Matrix.toEuclideanLin Aᵀ y‖ ^ 2
        ≤ (matOpNorm A * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (matOpNorm A) ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2

/-- Spectral Loewner bound on a projected subspace: if `P` is an orthogonal projection with
`P * A = A`, `A * P = A`, and `Aᵀ = A`, then `(-matOpNorm A) • P ⪯ A` and
`A ⪯ (matOpNorm A) • P`. -/
theorem symm_loewnerLe_opNorm_smul_proj {m : Type*} [Fintype m] [DecidableEq m]
    (A P : Matrix m m ℝ) (hAsym : Aᵀ = A) (hPsym : Pᵀ = P) (hPidem : P * P = P)
    (hPA : P * A = A) (hAP : A * P = A) :
    LoewnerLe ((-matOpNorm A) • P) A ∧ LoewnerLe A ((matOpNorm A) • P) := by
  have hmain : ∀ s : ℝ, |s| = 1 → LoewnerLe (s • A) ((matOpNorm A) • P) := by
    intro s hs
    rw [LoewnerLe, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hPij : P j i = P i j := congrFun (congrFun hPsym i) j
      have hAij : A j i = A i j := congrFun (congrFun hAsym i) j
      rw [hPij, hAij]
    · let y : EuclideanSpace ℝ m := WithLp.toLp 2 (P *ᵥ x)
      have hPx : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hPidem]
      have hquadP : x ⬝ᵥ (P *ᵥ x) = ‖y‖ ^ 2 := by
        calc x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by rw [hPx]
          _ = (x ᵥ* P) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
          _ = (Pᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_transpose]
          _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [hPsym]
          _ = ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
      have hquadA : x ⬝ᵥ (A *ᵥ x) = inner ℝ y (Matrix.toEuclideanLin A y) := by
        have h1 : x ⬝ᵥ (A *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
          calc x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((P * A * P) *ᵥ x) := by rw [hPA, hAP]
            _ = x ⬝ᵥ ((P * (A * P)) *ᵥ x) := by rw [Matrix.mul_assoc]
            _ = x ⬝ᵥ (P *ᵥ (A *ᵥ (P *ᵥ x))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = (x ᵥ* P) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
            _ = (Pᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [Matrix.mulVec_transpose]
            _ = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [hPsym]
        rw [h1, inner_toEuclideanLin_eq_dotProduct]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, star_trivial, smul_eq_mul, smul_eq_mul,
        hquadP, hquadA, sub_nonneg]
      calc s * inner ℝ y (Matrix.toEuclideanLin A y)
          ≤ |s * inner ℝ y (Matrix.toEuclideanLin A y)| := le_abs_self _
        _ = |inner ℝ y (Matrix.toEuclideanLin A y)| := by rw [abs_mul, hs, one_mul]
        _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin A y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (matOpNorm A * ‖y‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A y) (norm_nonneg y)
        _ = matOpNorm A * ‖y‖ ^ 2 := by ring
  refine ⟨?_, by simpa using hmain 1 (by norm_num)⟩
  have hneg := hmain (-1) (by norm_num)
  rw [LoewnerLe] at hneg ⊢
  have heq : A - (-matOpNorm A) • P = (matOpNorm A) • P - (-1 : ℝ) • A := by
    ext i j; simp; ring
  rw [heq]
  exact hneg

/-- Characterization of `LoewnerLe`. -/
@[simp]
theorem loewnerLe_iff {m : Type*} {A B : Matrix m m ℝ} :
    LoewnerLe A B ↔ (B - A).PosSemidef :=
  Iff.rfl

/-- Cross-term Loewner bound (`well-conditioned-L.tex:55-62`):
for `a, b : ℝ` and matrices `M, N` projected by orthogonal projections `P₁, P₂`,
`-(a * b) • (M * Nᵀ + N * Mᵀ) ⪯ (a^2 * ‖M‖^2) • P₁ + (b^2 * ‖N‖^2) • P₂`. -/
theorem cross_term_loewnerLe_proj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) (P₁ P₂ : Matrix m m ℝ)
    (hP₁sym : P₁ᵀ = P₁) (hP₁idem : P₁ * P₁ = P₁) (hP₁M : P₁ * M = M)
    (hP₂sym : P₂ᵀ = P₂) (hP₂idem : P₂ * P₂ = P₂) (hP₂N : P₂ * N = N)
    {a b : ℝ} :
    LoewnerLe (-(a * b) • (M * Nᵀ + N * Mᵀ))
      ((a ^ 2 * (matOpNorm M) ^ 2) • P₁ + (b ^ 2 * (matOpNorm N) ^ 2) • P₂) := by
  classical
  have hdiff_psd : ((a • M + b • N) * (a • M + b • N)ᵀ).PosSemidef := by
    let C := a • M + b • N
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · calc star x ⬝ᵥ ((C * Cᵀ) *ᵥ x)
          = x ⬝ᵥ (C *ᵥ (Cᵀ *ᵥ x)) := by rw [star_trivial, Matrix.mulVec_mulVec]
        _ = (x ᵥ* C) ⬝ᵥ (Cᵀ *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
        _ = (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = ∑ k : n, (Cᵀ *ᵥ x) k * (Cᵀ *ᵥ x) k := rfl
        _ ≥ 0 := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hexp : (a • M + b • N) * (a • M + b • N)ᵀ =
      a ^ 2 • (M * Mᵀ) + b ^ 2 • (N * Nᵀ) + (a * b) • (M * Nᵀ + N * Mᵀ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hstep1 : LoewnerLe (-(a * b) • (M * Nᵀ + N * Mᵀ))
      (a ^ 2 • (M * Mᵀ) + b ^ 2 • (N * Nᵀ)) := by
    rw [LoewnerLe]
    have h : a ^ 2 • (M * Mᵀ) + b ^ 2 • (N * Nᵀ) - (-(a * b) • (M * Nᵀ + N * Mᵀ)) =
        (a • M + b • N) * (a • M + b • N)ᵀ := by
      rw [hexp]; ext i j; simp; ring
    rw [h]
    exact hdiff_psd
  have hstep2 : LoewnerLe (a ^ 2 • (M * Mᵀ) + b ^ 2 • (N * Nᵀ))
      ((a ^ 2 * (matOpNorm M) ^ 2) • P₁ + (b ^ 2 * (matOpNorm N) ^ 2) • P₂) := by
    have h1 := loewnerLe_smul (sq_nonneg a)
      (mul_transpose_self_loewnerLe_proj M P₁ hP₁sym hP₁idem hP₁M)
    have h2 := loewnerLe_smul (sq_nonneg b)
      (mul_transpose_self_loewnerLe_proj N P₂ hP₂sym hP₂idem hP₂N)
    simpa [smul_smul] using loewnerLe_add h1 h2
  exact loewnerLe_trans hstep1 hstep2

end Papers.arxiv_2111_09250
