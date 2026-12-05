module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Qi, Fang Li, Shengli Tan, Xiangyun
   Zhang, "Training Generative Adversarial Networks with Adaptive Composite Gradient",
   arXiv:2111.05508 (v1), https://arxiv.org/abs/2111.05508. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05508.BilinearConvergence
public import Papers.arxiv_2111_05508.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectral Analysis of Adaptive Composite Gradient for Bilinear Games

Formalization of the bilinear composite gradient reduction, the $6d \times 6d$ block iteration
matrix $F$, its sixth-order characteristic polynomial factorization, and the spectral radius bound
$\rho(F) < 1$ with linear Lyapunov convergence from Qi, Li, Tan, and Zhang (`arXiv:2111.05508v1`).

## Main declarations

* `Papers.arxiv_2111_05508.acgBlockMatrix`: $6d \times 6d$ iterative block matrix $F$.
* `Papers.arxiv_2111_05508.acgStateVec`: 6-block augmented state vector in `Fin 6 × Fin d → ℝ`.
* `Papers.arxiv_2111_05508.acgBilinear_reduced_step_eq_mulVec`: reduction of a Case 2 composite
  gradient step on `bilinearPayoff` to `acgBlockMatrix *ᵥ z`.
* `Papers.arxiv_2111_05508.transpose_mul_self_isHermitian`,
  `Papers.arxiv_2111_05508.acgBlockMatrix_sub_scalar_det`,
  `Papers.arxiv_2111_05508.acgBlockMatrix_mem_spectrum_iff`: characteristic polynomial
  factorization and spectrum characterization of $F$.
* `Papers.arxiv_2111_05508.acgBlockMatrix_norm_eig_lt_one`,
  `Papers.arxiv_2111_05508.acgBlockMatrix_spectralRadius_lt_one`,
  `Papers.arxiv_2111_05508.acgBlockMatrix_spectralRadius_lt_one_of_isUnit`,
  `Papers.arxiv_2111_05508.acgBlockMatrix_not_spectralRadius_lt_one_of_one_le_abs_tau`: spectral
  radius bound $\rho(F) < 1$ and sharpness when $|\tau| \ge 1$.
* `Papers.arxiv_2111_05508.acgLyapunovNormSq`,
  `Papers.arxiv_2111_05508.acg_bilinear_lyapunov_linear_convergence`,
  `Papers.arxiv_2111_05508.acg_bilinear_case2_lyapunov_linear_convergence`,
  `Papers.arxiv_2111_05508.erratum_prop55_printed_hypotheses_empty`,
  `Papers.arxiv_2111_05508.acg_bilinear_nonvacuity_witness`: Lyapunov energy decay, Case 2
  trajectory convergence, unsatisfiability of the printed step-size condition, and a $2 \times 2$
  non-vacuity witness with singular $F$ ($\tau = 0$).

## Source correspondence

Read against `ACG.tex` (`arXiv:2111.05508v1`, Section 5.1 &
Appendix A.2–A.3):

* `\eqref{f13}` and `\eqref{matrix}` (`ACG.tex` lines 487–507): `acgBlockMatrix`, `acgStateVec`,
  `acgBilinear_reduced_step_eq_mulVec`.
* `Proposition \ref{p2}` (`ACG.tex` lines 509–516, Appendix A.2 lines 883–917):
  `transpose_mul_self_isHermitian`, `acgBlockMatrix_sub_scalar_det`,
  `acgBlockMatrix_mem_spectrum_iff` (generalized without assuming nonsingularity of `A`).
* `Proposition \ref{p3}` (`ACG.tex` lines 517–523, Appendix A.3 lines 919–998):
  `acgBlockMatrix_norm_eig_lt_one`, `acgBlockMatrix_spectralRadius_lt_one`,
  `acgBlockMatrix_spectralRadius_lt_one_of_isUnit`,
  `acgBlockMatrix_not_spectralRadius_lt_one_of_one_le_abs_tau`, `acgLyapunovNormSq`,
  `acg_bilinear_lyapunov_linear_convergence`, `acg_bilinear_case2_lyapunov_linear_convergence`.

## Formalization Notes

* Erratum 1 (`ACG.tex` line 520, `Proposition \ref{p3}` & Appendix A.3 line 965): the printed
  hypothesis `|\alpha + \beta_1| + |2\beta_1(1 + \gamma)| \le (\alpha + \beta_1)^2
  \sqrt{\lambda_{\min}(A^T A)} / 10` is impossible (`erratum_prop55_printed_hypotheses_empty`);
  Appendix A.3 eq. (A.11) uses `|(\alpha + \beta_1) - 2\beta_1(1 + \gamma)|`, under which
  jointly satisfiable trajectories exist (`acg_bilinear_nonvacuity_witness`).
* Erratum 6 (`ACG.tex` lines 954, 958): `(1 - s)^2` is printed inside `\mathcal{S}` and
  `\mathcal{T}` in place of `(1 - s^2)^2`.
-/

public section

namespace Papers.arxiv_2111_05508

noncomputable section

open scoped Matrix RealInnerProductSpace

/-! ### Bilinear composite gradient reduction and $6d \times 6d$ iterative matrix $F$ -/

/-- The $6d \times 6d$ block iterative matrix `F` governing the Case 2 Adaptive Composite Gradient
dynamics on bilinear zero-sum games. -/
def acgBlockMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) : Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℝ :=
  fun p q ↦ match p.1, q.1 with
    | 0, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
    | 0, 1 => (-(alpha + beta₁) • A) p.2 q.2
    | 0, 3 => ((beta₁ * (1 + gamma)) • A) p.2 q.2
    | 0, 4 => (-beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
    | 1, 0 => ((alpha + beta₁) • Aᵀ) p.2 q.2
    | 1, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
    | 1, 2 => (-(beta₁ * (1 + gamma)) • Aᵀ) p.2 q.2
    | 1, 5 => (beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
    | 2, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
    | 3, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
    | 4, 4 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
    | 5, 5 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
    | _, _ => 0

/-- Defining formula for `acgBlockMatrix`. -/
theorem acgBlockMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) :
    acgBlockMatrix A alpha beta₁ beta₂ gamma tau =
      fun p q ↦ match p.1, q.1 with
        | 0, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2 | 0, 1 => (-(alpha + beta₁) • A) p.2 q.2
        | 0, 3 => ((beta₁ * (1 + gamma)) • A) p.2 q.2
        | 0, 4 => (-beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 1, 0 => ((alpha + beta₁) • Aᵀ) p.2 q.2 | 1, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 1, 2 => (-(beta₁ * (1 + gamma)) • Aᵀ) p.2 q.2
        | 1, 5 => (beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 2, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 3, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 4, 4 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 5, 5 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | _, _ => 0 := by
  unfold acgBlockMatrix; rfl

/-- Entrywise evaluation of `acgBlockMatrix`. -/
@[simp] theorem acgBlockMatrix_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) (p q : Fin 6 × Fin d) :
    acgBlockMatrix A alpha beta₁ beta₂ gamma tau p q =
      match p.1, q.1 with
        | 0, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2 | 0, 1 => (-(alpha + beta₁) • A) p.2 q.2
        | 0, 3 => ((beta₁ * (1 + gamma)) • A) p.2 q.2
        | 0, 4 => (-beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 1, 0 => ((alpha + beta₁) • Aᵀ) p.2 q.2 | 1, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 1, 2 => (-(beta₁ * (1 + gamma)) • Aᵀ) p.2 q.2
        | 1, 5 => (beta₂ • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 2, 0 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 3, 1 => (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2
        | 4, 4 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | 5, 5 => (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 q.2
        | _, _ => 0 := by
  rw [acgBlockMatrix_def]

/-- 6-block augmented state vector
`[\theta_t, \phi_t, \theta_{t-1}, \phi_{t-1}, \bar{w}_{\theta_t}, \bar{w}_{\phi_t}]^T`
in `Fin 6 × Fin d → ℝ`. -/
def acgStateVec {d : ℕ}
    (thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi : EuclideanSpace ℝ (Fin d)) :
    Fin 6 × Fin d → ℝ :=
  fun p ↦ match p.1 with
    | 0 => thetaCurr.ofLp p.2
    | 1 => phiCurr.ofLp p.2
    | 2 => thetaPrev.ofLp p.2
    | 3 => phiPrev.ofLp p.2
    | 4 => wBarTheta.ofLp p.2
    | 5 => wBarPhi.ofLp p.2

/-- Defining formula for `acgStateVec`. -/
theorem acgStateVec_def {d : ℕ}
    (thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi : EuclideanSpace ℝ (Fin d)) :
    acgStateVec thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi =
      fun p ↦ match p.1 with
        | 0 => thetaCurr.ofLp p.2 | 1 => phiCurr.ofLp p.2 | 2 => thetaPrev.ofLp p.2
        | 3 => phiPrev.ofLp p.2 | 4 => wBarTheta.ofLp p.2 | 5 => wBarPhi.ofLp p.2 := by
  unfold acgStateVec; rfl

/-- Entrywise evaluation of `acgStateVec`. -/
@[simp] theorem acgStateVec_apply {d : ℕ}
    (thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi : EuclideanSpace ℝ (Fin d))
    (p : Fin 6 × Fin d) :
    acgStateVec thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi p =
      match p.1 with
        | 0 => thetaCurr.ofLp p.2 | 1 => phiCurr.ofLp p.2 | 2 => thetaPrev.ofLp p.2
        | 3 => phiPrev.ofLp p.2 | 4 => wBarTheta.ofLp p.2 | 5 => wBarPhi.ofLp p.2 := by
  rw [acgStateVec_def]

/-- When `vecProj (A \phi_{t-1}) (A \phi_t - A \phi_{t-1}) = \gamma A \phi_{t-1}` and
`vecProj (A^T \theta_{t-1}) (A^T \theta_t - A^T \theta_{t-1}) = \gamma A^T \theta_{t-1}`, the
Case 2 composite gradient update on `bilinearPayoff A` with `wBarThetaNext = tau • wBarTheta` and
`wBarPhiNext = tau • wBarPhi` equals multiplication by
`acgBlockMatrix A alpha beta₁ beta₂ gamma tau` on the augmented state vector. -/
theorem acgBilinear_reduced_step_eq_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {k t : ℕ} {alpha beta beta₁ beta₂ gamma tau : ℝ} {useComposite : Prop}
    (halpha : alpha ≠ 0) (ht : t % k = 0) (hcomp : useComposite)
    (thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi : EuclideanSpace ℝ (Fin d))
    (hproj₁ : vecProj (Matrix.toEuclideanLin A phiPrev)
      (Matrix.toEuclideanLin A phiCurr - Matrix.toEuclideanLin A phiPrev) =
      gamma • Matrix.toEuclideanLin A phiPrev)
    (hproj₂ : vecProj (Matrix.toEuclideanLin Aᵀ thetaPrev)
      (Matrix.toEuclideanLin Aᵀ thetaCurr - Matrix.toEuclideanLin Aᵀ thetaPrev) =
      gamma • Matrix.toEuclideanLin Aᵀ thetaPrev) :
    let wNext := acgBilinearStep
      (fun w ↦ gradient (fun u ↦ bilinearPayoff A u w.2) w.1)
      (fun w ↦ gradient (fun v ↦ bilinearPayoff A w.1 v) w.2)
      k alpha beta beta₁ beta₂ useComposite
      (thetaPrev, phiPrev) (thetaCurr, phiCurr) (wBarTheta, wBarPhi) t
    acgStateVec wNext.1 wNext.2 thetaCurr phiCurr (tau • wBarTheta) (tau • wBarPhi) =
      acgBlockMatrix A alpha beta₁ beta₂ gamma tau *ᵥ
        acgStateVec thetaCurr phiCurr thetaPrev phiPrev wBarTheta wBarPhi := by
  dsimp only
  have hstep : acgBilinearStep
      (fun w ↦ gradient (fun u ↦ bilinearPayoff A u w.2) w.1)
      (fun w ↦ gradient (fun v ↦ bilinearPayoff A w.1 v) w.2)
      k alpha beta beta₁ beta₂ useComposite
      (thetaPrev, phiPrev) (thetaCurr, phiCurr) (wBarTheta, wBarPhi) t =
      let G := acgBilinearCompositeGrad
        (fun w ↦ gradient (fun u ↦ bilinearPayoff A u w.2) w.1)
        (fun w ↦ gradient (fun v ↦ bilinearPayoff A w.1 v) w.2)
        alpha beta₁ beta₂ (thetaPrev, phiPrev) (thetaCurr, phiCurr) (wBarTheta, wBarPhi)
      (thetaCurr - alpha • G.1, phiCurr + alpha • G.2) := by
    rw [acgBilinearStep_def]
    split_ifs with h
    · rfl
    · exact absurd ⟨ht, hcomp⟩ h
  rw [hstep, acgBilinearCompositeGrad_def]
  simp only [gradient_bilinearPayoff_left, gradient_bilinearPayoff_right, hproj₁, hproj₂]
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six,
    acgStateVec_apply, acgBlockMatrix_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  · simp only [sub_eq_add_neg, mul_assoc, ← Finset.mul_sum]
    linear_combination
      -(∑ x, A r x * phiCurr.ofLp x -
        (∑ x, A r x * phiPrev.ofLp x + gamma * ∑ x, A r x * phiPrev.ofLp x)) *
          mul_div_cancel₀ beta₁ halpha -
      wBarTheta.ofLp r * mul_div_cancel₀ beta₂ halpha
  · simp only [sub_eq_add_neg, mul_assoc, ← Finset.mul_sum]
    linear_combination
      (∑ x, Aᵀ r x * thetaCurr.ofLp x -
        (∑ x, Aᵀ r x * thetaPrev.ofLp x + gamma * ∑ x, Aᵀ r x * thetaPrev.ofLp x)) *
          mul_div_cancel₀ beta₁ halpha +
      wBarPhi.ofLp r * mul_div_cancel₀ beta₂ halpha

/-! ### Determinant and eigenvalue characterization -/

/-- For any real square matrix `A`, the Gram matrix `Aᵀ * A` is Hermitian. -/
theorem transpose_mul_self_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma det_fromBlocks_swap {n : Type*} [Fintype n] [DecidableEq n] :
    (Matrix.fromBlocks (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) 0).det =
      (-1 : ℂ) ^ Fintype.card n := by
  have hmul : Matrix.fromBlocks (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
        (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) *
      Matrix.fromBlocks (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) 0 *
      Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 0 1 =
      Matrix.fromBlocks (1 : Matrix n n ℂ) 0 1 (-1) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_neg, Matrix.det_one] at hd
  simpa using hd

private lemma det_fromBlocks_skew_quad {d : ℕ} (p q : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℂ)) (-q • M)
      (q • Mᵀ) (p • (1 : Matrix (Fin d) (Fin d) ℂ))).det =
      (p ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) + q ^ 2 • (Mᵀ * M)).det := by
  by_cases hp : p = 0
  · subst hp
    have hmul : Matrix.fromBlocks ((0 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (-q • M)
        (q • Mᵀ) ((0 : ℂ) • 1) =
        Matrix.fromBlocks (-q • M) 0 0 (q • Mᵀ) *
          Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) 1 0 := by
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hmul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, det_fromBlocks_swap,
      Fintype.card_fin, Matrix.det_smul, Matrix.det_smul, Matrix.det_transpose,
      Fintype.card_fin]
    have hrhs : ((0 : ℂ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) + q ^ 2 • (Mᵀ * M)).det =
        (q ^ 2) ^ d * (M.det * M.det) := by
      simp [Matrix.det_mul, Matrix.det_transpose]
    rw [hrhs, neg_pow]
    calc
      ((-1 : ℂ) ^ d * q ^ d * M.det) * (q ^ d * M.det) * (-1 : ℂ) ^ d
          = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) * (q ^ d * q ^ d) * (M.det * M.det) := by ring
      _ = (((-1 : ℂ) * (-1 : ℂ)) ^ d) * ((q * q) ^ d) * (M.det * M.det) := by
          rw [← mul_pow, ← mul_pow]
      _ = (q ^ 2) ^ d * (M.det * M.det) := by norm_num [sq]
  · let L := Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 (-q • Mᵀ)
      (p • (1 : Matrix (Fin d) (Fin d) ℂ))
    let C := Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℂ)) (-q • M)
      (q • Mᵀ) (p • (1 : Matrix (Fin d) (Fin d) ℂ))
    have hLC : L * C = Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℂ)) (-q • M) 0
        (p ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) + q ^ 2 • (Mᵀ * M)) := by
      dsimp only [L, C]
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc, sq]
        ring
    have hdetLC := congrArg Matrix.det hLC
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at hdetLC
    have hdetL : L.det = (p • (1 : Matrix (Fin d) (Fin d) ℂ)).det := by
      dsimp only [L]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rw [hdetL] at hdetLC
    have hpdet : (p • (1 : Matrix (Fin d) (Fin d) ℂ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; exact pow_ne_zero d hp
    exact mul_left_cancel₀ hpdet hdetLC

private lemma acgBlockMatrix_det_reduced {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) (lam : ℂ) :
    let F_ℂ := (acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)
    let p : ℂ := lam * (1 - lam)
    let q : ℂ := lam * ((alpha : ℂ) + beta₁) - (beta₁ : ℂ) * (1 + gamma)
    let A_ℂ : Matrix (Fin d) (Fin d) ℂ := A.map (algebraMap ℝ ℂ)
    (F_ℂ - lam • (1 : Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℂ)).det =
      ((tau : ℂ) - lam) ^ (2 * d) *
        (p ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) + q ^ 2 • (A_ℂᵀ * A_ℂ)).det := by
  intro F_ℂ p q A_ℂ
  let a : ℂ := (alpha : ℂ) + beta₁
  let b : ℂ := (beta₁ : ℂ) * (1 + gamma)
  let c₂ : ℂ := (beta₂ : ℂ)
  let e60 : Fin 6 ≃ Fin 4 ⊕ Fin 2 :=
    { toFun := fun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inl 3
                   | 4 => Sum.inr 0 | 5 => Sum.inr 1
      invFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inl 3 => 3
                    | Sum.inr 0 => 4 | Sum.inr 1 => 5
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
  let e6 : Fin 6 × Fin d ≃ (Fin 4 × Fin d) ⊕ (Fin 2 × Fin d) :=
    (e60.prodCongr (Equiv.refl (Fin d))).trans (Equiv.sumProdDistrib (Fin 4) (Fin 2) (Fin d))
  let M₄ : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
    fun p q ↦ match p.1, q.1 with
      | 0, 0 => ((1 - lam) • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | 0, 1 => (-a • A_ℂ) p.2 q.2
      | 0, 3 => (b • A_ℂ) p.2 q.2
      | 1, 0 => (a • A_ℂᵀ) p.2 q.2
      | 1, 1 => ((1 - lam) • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | 1, 2 => (-b • A_ℂᵀ) p.2 q.2
      | 2, 0 => (1 : Matrix (Fin d) (Fin d) ℂ) p.2 q.2
      | 2, 2 => (-lam • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | 3, 1 => (1 : Matrix (Fin d) (Fin d) ℂ) p.2 q.2
      | 3, 3 => (-lam • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | _, _ => 0
  let B₄₂ : Matrix (Fin 4 × Fin d) (Fin 2 × Fin d) ℂ :=
    fun p q ↦ match p.1, q.1 with
      | 0, 0 => (-c₂ • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | 1, 1 => (c₂ • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | _, _ => 0
  let D₂ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    ((tau : ℂ) - lam) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ)
  have hre6 : Matrix.reindex e6 e6 (F_ℂ - lam • 1) = Matrix.fromBlocks M₄ B₄₂ 0 D₂ := by
    ext (⟨i, r⟩ | ⟨i, r⟩) (⟨j, c⟩ | ⟨j, c⟩) <;>
      simp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      fin_cases i <;> fin_cases j <;>
      dsimp only [e6, e60, M₄, B₄₂, D₂] <;>
      simp [F_ℂ, A_ℂ, a, b, c₂, Matrix.one_apply, sub_eq_add_neg] <;>
      split_ifs <;> simp
  have hdet6 : (F_ℂ - lam • 1).det = ((tau : ℂ) - lam) ^ (2 * d) * M₄.det := by
    rw [← Matrix.det_reindex_self e6, hre6, Matrix.det_fromBlocks_zero₂₁]
    have hD₂ : D₂.det = ((tau : ℂ) - lam) ^ (2 * d) := by
      dsimp only [D₂]; rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    rw [hD₂, mul_comm]
  let e40 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
      invFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
  let e4 : Fin 4 × Fin d ≃ (Fin 2 × Fin d) ⊕ (Fin 2 × Fin d) :=
    (e40.prodCongr (Equiv.refl (Fin d))).trans (Equiv.sumProdDistrib (Fin 2) (Fin 2) (Fin d))
  let B₁₁ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    fun p q ↦ match p.1, q.1 with
      | 0, 0 => ((1 - lam) • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
      | 0, 1 => (-a • A_ℂ) p.2 q.2 | 1, 0 => (a • A_ℂᵀ) p.2 q.2
      | 1, 1 => ((1 - lam) • (1 : Matrix (Fin d) (Fin d) ℂ)) p.2 q.2
  let B₁₂ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    fun p q ↦ match p.1, q.1 with
      | 0, 1 => (b • A_ℂ) p.2 q.2 | 1, 0 => (-b • A_ℂᵀ) p.2 q.2
      | _, _ => 0
  let I₂ : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ := 1
  have hre4 : Matrix.reindex e4 e4 M₄ = Matrix.fromBlocks B₁₁ B₁₂ I₂ (-lam • I₂) := by
    ext (⟨i, r⟩ | ⟨i, r⟩) (⟨j, c⟩ | ⟨j, c⟩) <;>
      simp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      fin_cases i <;> fin_cases j <;>
      dsimp only [e4, e40, M₄, B₁₁, B₁₂, I₂, Matrix.submatrix] <;>
      simp [Matrix.one_apply, sub_eq_add_neg] <;>
      rfl
  have hdet4 : M₄.det = (B₁₂ + lam • B₁₁).det := by
    rw [← Matrix.det_reindex_self e4, hre4]
    have hswap : Matrix.fromBlocks 0 I₂ I₂ 0 * Matrix.fromBlocks B₁₁ B₁₂ I₂ (-lam • I₂) =
        Matrix.fromBlocks I₂ (-lam • I₂) B₁₁ B₁₂ := by
      rw [Matrix.fromBlocks_multiply]; simp [I₂]
    have hdswap : (Matrix.fromBlocks 0 I₂ I₂ 0).det = 1 := by
      rw [det_fromBlocks_swap, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul]
      norm_num
    have h1 := congrArg Matrix.det hswap
    rw [Matrix.det_mul, hdswap, one_mul, Matrix.det_fromBlocks_one₁₁] at h1
    dsimp only [I₂] at h1
    rw [h1, Matrix.mul_smul, neg_smul, Matrix.mul_one, sub_neg_eq_add, add_comm]
  let e2 : Fin 2 × Fin d ≃ Fin d ⊕ Fin d :=
    (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin d))).trans
      (Equiv.sumProdDistrib (Fin 1) (Fin 1) (Fin d)) |>.trans
      ((Equiv.uniqueProd (Fin d) (Fin 1)).sumCongr (Equiv.uniqueProd (Fin d) (Fin 1)))
  have hre2 : Matrix.reindex e2 e2 (B₁₂ + lam • B₁₁) =
      Matrix.fromBlocks (p • (1 : Matrix (Fin d) (Fin d) ℂ)) (-q • A_ℂ)
        (q • A_ℂᵀ) (p • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    ext (r | r) (c | c)
    · change B₁₂ (0, r) (0, c) + lam * B₁₁ (0, r) (0, c) = (p • (1 : Matrix (Fin d) (Fin d) ℂ)) r c
      simp [B₁₁, B₁₂, p, Matrix.one_apply]
    · change B₁₂ (0, r) (1, c) + lam * B₁₁ (0, r) (1, c) = (-q • A_ℂ) r c
      simp [B₁₁, B₁₂, q, a, b]; ring
    · change B₁₂ (1, r) (0, c) + lam * B₁₁ (1, r) (0, c) = (q • A_ℂᵀ) r c
      simp [B₁₁, B₁₂, q, a, b]; ring
    · change B₁₂ (1, r) (1, c) + lam * B₁₁ (1, r) (1, c) = (p • (1 : Matrix (Fin d) (Fin d) ℂ)) r c
      simp [B₁₁, B₁₂, p, Matrix.one_apply]
  rw [hdet6, hdet4, ← Matrix.det_reindex_self e2, hre2, det_fromBlocks_skew_quad]

/-- Determinant factorization of `F_ℂ - \lambda I_{6d}` into `(\tau - \lambda)^{2d}` times the
product over eigenvalues `\xi_j^2` of `A^T A` of `\lambda^2(1-\lambda)^2 + (\lambda(\alpha+\beta_1)
- \beta_1(1+\gamma))^2 \xi_j^2`. -/
theorem acgBlockMatrix_sub_scalar_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) (hATA : (Aᵀ * A).IsHermitian) (lam : ℂ) :
    let F_ℂ := (acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)
    (F_ℂ - lam • (1 : Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℂ)).det =
      ((tau : ℂ) - lam) ^ (2 * d) * ∏ j : Fin d,
        (lam ^ 2 * (1 - lam) ^ 2 +
          (lam * ((alpha : ℂ) + beta₁) - (beta₁ : ℂ) * (1 + gamma)) ^ 2 *
            (hATA.eigenvalues j : ℂ)) := by
  intro F_ℂ
  let a : ℂ := (alpha : ℂ) + beta₁
  let b : ℂ := (beta₁ : ℂ) * (1 + gamma)
  let p : ℂ := lam * (1 - lam)
  let q : ℂ := lam * a - b
  let A_ℂ : Matrix (Fin d) (Fin d) ℂ := A.map (algebraMap ℝ ℂ)
  let U : Matrix (Fin d) (Fin d) ℝ := (hATA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let V : Matrix (Fin d) (Fin d) ℝ := star U
  let U_ℂ : Matrix (Fin d) (Fin d) ℂ := U.map (algebraMap ℝ ℂ)
  let V_ℂ : Matrix (Fin d) (Fin d) ℂ := V.map (algebraMap ℝ ℂ)
  let D_ℂ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun j : Fin d ↦ (hATA.eigenvalues j : ℂ))
  have hUV : U_ℂ * V_ℂ = 1 := by
    have h1 : U * V = 1 := Unitary.coe_mul_star_self hATA.eigenvectorUnitary
    have hmap1 := congrArg (Matrix.map · (algebraMap ℝ ℂ)) h1
    ext i j
    have hij := congrFun (congrFun hmap1 i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] at hij
    split_ifs at hij with h
    · simpa [U_ℂ, V_ℂ, Matrix.mul_apply, Matrix.one_apply, h] using hij
    · simpa [U_ℂ, V_ℂ, Matrix.mul_apply, Matrix.one_apply, h] using hij
  have hATA_ℂ : A_ℂᵀ * A_ℂ = U_ℂ * D_ℂ * V_ℂ := by
    have hspec : Aᵀ * A = U * Matrix.diagonal hATA.eigenvalues * V := by
      simpa [U, V, Unitary.conjStarAlgAut_apply] using hATA.spectral_theorem
    have hmap := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hspec
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      map_sum, map_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    simpa [A_ℂ, U_ℂ, V_ℂ, D_ℂ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hij
  have hdiag : p ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) + q ^ 2 • (A_ℂᵀ * A_ℂ) =
      U_ℂ * Matrix.diagonal (fun j : Fin d ↦ p ^ 2 + q ^ 2 * (hATA.eigenvalues j : ℂ)) * V_ℂ := by
    rw [hATA_ℂ]; ext i j
    simp only [D_ℂ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hUVij := congrFun (congrFun hUV i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hUVij
    calc
      (if i = j then p ^ 2 else 0) +
          q ^ 2 * ∑ x : Fin d, U_ℂ i x * (hATA.eigenvalues x : ℂ) * V_ℂ x j
        = p ^ 2 * (if i = j then 1 else 0) +
            q ^ 2 * ∑ x : Fin d, U_ℂ i x * (hATA.eigenvalues x : ℂ) * V_ℂ x j := by
          split_ifs <;> ring
      _ = p ^ 2 * ∑ x : Fin d, U_ℂ i x * V_ℂ x j +
            q ^ 2 * ∑ x : Fin d, U_ℂ i x * (hATA.eigenvalues x : ℂ) * V_ℂ x j := by rw [hUVij]
      _ = ∑ x : Fin d, U_ℂ i x * (p ^ 2 + q ^ 2 * (hATA.eigenvalues x : ℂ)) * V_ℂ x j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [acgBlockMatrix_det_reduced, hdiag, Matrix.det_mul, Matrix.det_mul]
  have hdetUV : U_ℂ.det * V_ℂ.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
  calc
    ((tau : ℂ) - lam) ^ (2 * d) *
        (U_ℂ.det * (Matrix.diagonal fun j ↦ p ^ 2 + q ^ 2 * (hATA.eigenvalues j : ℂ)).det * V_ℂ.det)
      = ((tau : ℂ) - lam) ^ (2 * d) * (U_ℂ.det * V_ℂ.det) *
          (Matrix.diagonal fun j ↦ p ^ 2 + q ^ 2 * (hATA.eigenvalues j : ℂ)).det := by ring
    _ = ((tau : ℂ) - lam) ^ (2 * d) *
          ∏ j : Fin d, (p ^ 2 + q ^ 2 * (hATA.eigenvalues j : ℂ)) := by
        rw [hdetUV, mul_one, Matrix.det_diagonal]
    _ = ((tau : ℂ) - lam) ^ (2 * d) * ∏ j : Fin d,
          (lam ^ 2 * (1 - lam) ^ 2 +
            (lam * ((alpha : ℂ) + beta₁) - (beta₁ : ℂ) * (1 + gamma)) ^ 2 *
              (hATA.eigenvalues j : ℂ)) := by simp only [p, q, a, b, mul_pow]

/-- Complex spectrum characterization for `acgBlockMatrix`: for `0 < d`, `\lambda \in
\mathrm{Sp}(F)` if and only if `\lambda = \tau` or `\lambda` is a root of the quartic factor
for at least one eigenvalue `\xi_j^2` of `A^T A`. -/
theorem acgBlockMatrix_mem_spectrum_iff {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) (hATA : (Aᵀ * A).IsHermitian) (lam : ℂ) :
    lam ∈ spectrum ℂ ((acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)) ↔
      lam = (tau : ℂ) ∨ ∃ j : Fin d,
        lam ^ 2 * (1 - lam) ^ 2 +
          (lam * ((alpha : ℂ) + beta₁) - (beta₁ : ℂ) * (1 + gamma)) ^ 2 *
            (hATA.eigenvalues j : ℂ) = 0 := by
  let F_ℂ := (acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)
  have h1 : lam ∈ spectrum ℂ F_ℂ ↔
      (F_ℂ - lam • (1 : Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℂ)).det = 0 := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hsub : algebraMap ℂ (Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℂ) lam - F_ℂ =
        -(F_ℂ - lam • (1 : Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    rw [hsub, Matrix.det_neg, mul_eq_zero]; simp
  rw [h1, acgBlockMatrix_sub_scalar_det A alpha beta₁ beta₂ gamma tau hATA lam,
    mul_eq_zero, pow_eq_zero_iff (by omega : 2 * d ≠ 0), sub_eq_zero, eq_comm,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]

/-! ### Spectral radius bound `\rho(F) < 1` and sharpness -/

private lemma quadratic_unit_disk_bound {s x y : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hdiff : x ^ 2 - y ^ 2 = 1 - s ^ 2) (hprod : x * y ≤ s ^ 2 / 10) :
    ((1 + x) / 2) ^ 2 + ((s + y) / 2) ^ 2 < 1 := by
  have hx2 : x ^ 2 = 1 - s ^ 2 + y ^ 2 := by linarith
  suffices hgoal : x + s * y + y ^ 2 < 1 by nlinarith
  by_cases hs : s ≤ 4 / 5
  · have hx_lb : 3 / 5 ≤ x := by nlinarith
    have hy_ub : y ≤ s ^ 2 / 6 := by nlinarith
    have hx_pos_ub : 0 < 1 - s ^ 2 / 2 + y ^ 2 := by nlinarith
    have hx_sq_diff : x ^ 2 < (1 - s ^ 2 / 2 + y ^ 2) ^ 2 := by
      have hid : (1 - s ^ 2 / 2 + y ^ 2) ^ 2 - x ^ 2 =
          s ^ 4 / 4 + y ^ 2 * (1 - s ^ 2) + y ^ 4 := by rw [hx2]; ring
      have hpos : 0 < s ^ 4 / 4 + y ^ 2 * (1 - s ^ 2) + y ^ 4 := by
        have hs4 : 0 < s ^ 4 := pow_pos hs0 4; have h1s2 : 0 ≤ 1 - s ^ 2 := by nlinarith
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y; have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy 4
        nlinarith
      linarith
    have hx_ub : x < 1 - s ^ 2 / 2 + y ^ 2 := by nlinarith
    have hsy : s * y ≤ s * (s ^ 2 / 6) := mul_le_mul_of_nonneg_left hy_ub hs0.le
    have hy2_ub : y ^ 2 ≤ (s ^ 2 / 6) ^ 2 := by nlinarith
    have hpoly : s ^ 2 * (1 / 2 - s / 6 - s ^ 2 / 18) > 0 :=
      mul_pos (sq_pos_of_pos hs0) (by nlinarith)
    nlinarith
  · push Not at hs
    have hxy0 : 0 ≤ x * y := mul_nonneg hx hy; have hxy_ub : x * y ≤ 1 / 10 := by nlinarith
    have hy4 : y ^ 4 ≤ (x * y) ^ 2 := by
      have hy2_le_x2 : y ^ 2 ≤ x ^ 2 := by nlinarith
      calc
        y ^ 4 = y ^ 2 * y ^ 2 := by ring
        _ ≤ x ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hy2_le_x2 (sq_nonneg y)
        _ = (x * y) ^ 2 := by ring
    have hy2_ub : y ^ 2 ≤ 1 / 10 := by nlinarith
    have hsum_sq : (x + y) ^ 2 < (7 / 8) ^ 2 := by
      have hid : (x + y) ^ 2 = 1 - s ^ 2 + 2 * y ^ 2 + 2 * (x * y) := by
        linarith [show (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) by ring]
      nlinarith
    have hsum_ub : x + y < 7 / 8 := by nlinarith
    have hsy : s * y ≤ y := by nlinarith
    linarith

private lemma quartic_root_norm_lt_one {a b xi : ℝ} {lam : ℂ}
    (hxi : 0 < xi) (ha0 : 0 < a) (ha1 : a * xi ≤ 1)
    (ht : |a - 2 * b| ≤ a ^ 2 * xi / 10)
    (hroot : lam ^ 2 * (1 - lam) ^ 2 + (lam * (a : ℂ) - (b : ℂ)) ^ 2 * (xi : ℂ) ^ 2 = 0) :
    ‖lam‖ < 1 := by
  have hfac : (lam * (1 - lam) - Complex.I * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ))) *
      (lam * (1 - lam) + Complex.I * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ))) = 0 := by
    calc
      (lam * (1 - lam) - Complex.I * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ))) *
          (lam * (1 - lam) + Complex.I * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ)))
        = (lam * (1 - lam)) ^ 2 - Complex.I ^ 2 * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ)) ^ 2 := by
          ring
      _ = lam ^ 2 * (1 - lam) ^ 2 + (lam * (a : ℂ) - (b : ℂ)) ^ 2 * (xi : ℂ) ^ 2 := by
          rw [Complex.I_sq]; ring
      _ = 0 := hroot
  have hbranch : ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      lam * (1 - lam) + (sigma : ℂ) * Complex.I * ((lam * (a : ℂ) - (b : ℂ)) * (xi : ℂ)) = 0 := by
    rcases mul_eq_zero.mp hfac with hminus | hplus
    · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination hminus⟩
    · exact ⟨1, Or.inl rfl, by push_cast; linear_combination hplus⟩
  rcases hbranch with ⟨sigma, hsigma, hquad⟩
  have hsigma_sq : sigma ^ 2 = 1 := by rcases hsigma with rfl | rfl <;> norm_num
  let s : ℝ := a * xi
  let t : ℝ := (a - 2 * b) * xi
  let w : ℂ := 2 * lam - 1 - (sigma : ℂ) * (s : ℂ) * Complex.I
  have hw_sq : w ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) + ((2 * sigma * t : ℝ) : ℂ) * Complex.I := by
    dsimp only [w, s, t]; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsigC : (sigma : ℂ) ^ 2 = 1 := by exact_mod_cast hsigma_sq
    linear_combination -4 * hquad + (-(a : ℂ) ^ 2 * (xi : ℂ) ^ 2 * hsigC) +
      ((sigma : ℂ) ^ 2 * (a : ℂ) ^ 2 * (xi : ℂ) ^ 2 * hI2)
  have hw_re_im : w.re ^ 2 - w.im ^ 2 = 1 - s ^ 2 ∧ w.re * w.im = sigma * t := by
    have hre := congrArg Complex.re hw_sq; have him := congrArg Complex.im hw_sq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add] at hre him
    exact ⟨by linarith, by linarith⟩
  have hlam_re : lam.re = (1 + w.re) / 2 := by
    have h2 : w.re = 2 * lam.re - 1 := by simp [w]
    linarith
  have hlam_im : lam.im = (sigma * s + w.im) / 2 := by
    have h2 : w.im = 2 * lam.im - sigma * s := by simp [w]
    linarith
  have habs_sigma : |sigma| = 1 := by rcases hsigma with rfl | rfl <;> norm_num
  have hprod : |w.re| * |w.im| ≤ s ^ 2 / 10 := by
    rw [← abs_mul, hw_re_im.2, abs_mul, habs_sigma, one_mul]
    dsimp only [t]; rw [abs_mul, abs_of_pos hxi]
    calc
      |a - 2 * b| * xi ≤ (a ^ 2 * xi / 10) * xi := mul_le_mul_of_nonneg_right ht hxi.le
      _ = s ^ 2 / 10 := by dsimp only [s]; ring
  have hnorm_sq : ‖lam‖ ^ 2 ≤ ((1 + |w.re|) / 2) ^ 2 + ((s + |w.im|) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hlam_re, hlam_im]
    have hre_le : ((1 + w.re) / 2) ^ 2 ≤ ((1 + |w.re|) / 2) ^ 2 := by
      have h1 : |1 + w.re| ≤ 1 + |w.re| := by simpa using abs_add_le 1 w.re
      have h2 : (1 + w.re) ^ 2 ≤ (1 + |w.re|) ^ 2 := by
        rw [← sq_abs (1 + w.re)]; nlinarith [abs_nonneg (1 + w.re), abs_nonneg w.re]
      linarith
    have him_le : ((sigma * s + w.im) / 2) ^ 2 ≤ ((s + |w.im|) / 2) ^ 2 := by
      have h1 : |sigma * s + w.im| ≤ s + |w.im| := by
        calc
          |sigma * s + w.im| ≤ |sigma * s| + |w.im| := abs_add_le _ _
          _ = |sigma| * |s| + |w.im| := by rw [abs_mul]
          _ = s + |w.im| := by rw [habs_sigma, one_mul, abs_of_pos (mul_pos ha0 hxi)]
      have h2 : (sigma * s + w.im) ^ 2 ≤ (s + |w.im|) ^ 2 := by
        rw [← sq_abs (sigma * s + w.im)]
        nlinarith [abs_nonneg (sigma * s + w.im), abs_nonneg w.im, mul_pos ha0 hxi]
      linarith
    linarith
  have hlt1 : ‖lam‖ ^ 2 < 1 := lt_of_le_of_lt hnorm_sq
    (quadratic_unit_disk_bound (mul_pos ha0 hxi) ha1 (abs_nonneg w.re) (abs_nonneg w.im)
      (by rw [sq_abs, sq_abs]; exact hw_re_im.1) hprod)
  nlinarith [norm_nonneg lam]

/-- Eigenvalue modulus bound for `acgBlockMatrix`: under the repaired step-size and momentum
condition
`|(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤ (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10`,
every complex eigenvalue `\lambda \in \mathrm{Sp}(F)` satisfies `\|\lambda\| < 1`. -/
theorem acgBlockMatrix_norm_eig_lt_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau lamMin lamMax : ℝ)
    (hATA : (Aᵀ * A).IsHermitian) (hd : 0 < d) (htau : |tau| < 1)
    (hlamMin : 0 < lamMin)
    (hlamBounds : ∀ j : Fin d, lamMin ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ lamMax)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt lamMax)
    (ht_bound : |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10)
    {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ
      ((acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ))) :
    ‖lam‖ < 1 := by
  rw [acgBlockMatrix_mem_spectrum_iff hd A alpha beta₁ beta₂ gamma tau hATA lam] at hlam
  rcases hlam with rfl | ⟨j, hroot⟩
  · simpa [Complex.norm_real] using htau
  · obtain ⟨hj_lo, hj_hi⟩ := hlamBounds j
    have hev_pos : 0 < hATA.eigenvalues j := lt_of_lt_of_le hlamMin hj_lo
    let xi : ℝ := Real.sqrt (hATA.eigenvalues j)
    have hxi_pos : 0 < xi := Real.sqrt_pos.mpr hev_pos
    have hxi_sq : (hATA.eigenvalues j : ℂ) = (xi : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hev_pos.le).symm
    have hsqrtMax_pos : 0 < Real.sqrt lamMax := Real.sqrt_pos.mpr (lt_of_lt_of_le hev_pos hj_hi)
    have ha_xi_le : (alpha + beta₁) * xi ≤ 1 := by
      calc
        (alpha + beta₁) * xi ≤ (1 / Real.sqrt lamMax) * Real.sqrt lamMax :=
          mul_le_mul ha_le (Real.sqrt_le_sqrt hj_hi) hxi_pos.le (by positivity)
        _ = 1 := one_div_mul_cancel hsqrtMax_pos.ne'
    have hsqrtMin_le_xi : Real.sqrt lamMin ≤ xi := Real.sqrt_le_sqrt hj_lo
    have ht_step : |(alpha + beta₁) - 2 * (beta₁ * (1 + gamma))| ≤
        (alpha + beta₁) ^ 2 * xi / 10 := by
      have habs : |(alpha + beta₁) - 2 * (beta₁ * (1 + gamma))| ≤
          |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| := by
        rw [mul_assoc]
      have hmon : (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10 ≤ (alpha + beta₁) ^ 2 * xi / 10 := by
        have hsq_nonneg : 0 ≤ (alpha + beta₁) ^ 2 := sq_nonneg _; nlinarith
      exact le_trans habs (le_trans ht_bound hmon)
    rw [hxi_sq] at hroot
    have hroot' : lam ^ 2 * (1 - lam) ^ 2 +
        (lam * ((alpha + beta₁ : ℝ) : ℂ) - ((beta₁ * (1 + gamma) : ℝ) : ℂ)) ^ 2 *
          (xi : ℂ) ^ 2 = 0 := by simpa using hroot
    exact quartic_root_norm_lt_one hxi_pos ha_pos ha_xi_le ht_step hroot'

/-- Spectral radius bound for `acgBlockMatrix`: under the repaired step-size and momentum
conditions, the $6d \times 6d$ iterative matrix `F` satisfies `\rho(F) < 1`. -/
theorem acgBlockMatrix_spectralRadius_lt_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau lamMin lamMax : ℝ)
    (hATA : (Aᵀ * A).IsHermitian) (hd : 0 < d) (htau : |tau| < 1)
    (hlamMin : 0 < lamMin)
    (hlamBounds : ∀ j : Fin d, lamMin ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ lamMax)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt lamMax)
    (ht_bound : |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10) :
    spectralRadius ℂ ((acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)) < 1 := by
  have : Nonempty (Fin 6 × Fin d) := ⟨(0, ⟨0, hd⟩)⟩
  open scoped Matrix.Norms.L2Operator in
  refine spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun lam hlam ↦ ?_
  have hlt := acgBlockMatrix_norm_eig_lt_one A alpha beta₁ beta₂ gamma tau lamMin lamMax
    hATA hd htau hlamMin hlamBounds ha_pos ha_le ht_bound hlam
  exact_mod_cast hlt

private lemma eigenvalues_isHermitian_transpose_mul_self_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hATA : (Aᵀ * A).IsHermitian) (j : Fin d) :
    (isHermitian_mul_transpose_self Aᵀ).eigenvalues j = hATA.eigenvalues j := by
  have h_eq : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsHermitian), B = Aᵀ * A →
      hB.eigenvalues j = hATA.eigenvalues j := by
    rintro _ _ rfl; rfl
  exact h_eq (Aᵀ * Aᵀᵀ) (isHermitian_mul_transpose_self Aᵀ) (by rw [Matrix.transpose_transpose])

/-- Spectral radius bound instantiated directly with the canonical extremal eigenvalues
`minEigAAT Aᵀ hd` and `maxEigAAT Aᵀ hd` of `A^T A` for nonsingular `A`. -/
theorem acgBlockMatrix_spectralRadius_lt_one_of_isUnit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau : ℝ) (hA : IsUnit A) (hd : 0 < d) (htau : |tau| < 1)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt (maxEigAAT Aᵀ hd))
    (ht_bound : |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt (minEigAAT Aᵀ hd) / 10) :
    spectralRadius ℂ ((acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)) < 1 := by
  have hATA := transpose_mul_self_isHermitian A
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_transpose A).2 hA
  have hbounds : ∀ j : Fin d,
      minEigAAT Aᵀ hd ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ maxEigAAT Aᵀ hd := fun j ↦ by
    rw [← eigenvalues_isHermitian_transpose_mul_self_eq A hATA j]
    exact ⟨minEigAAT_le_eigenvalues Aᵀ hd j, eigenvalues_le_maxEigAAT Aᵀ hd j⟩
  exact acgBlockMatrix_spectralRadius_lt_one A alpha beta₁ beta₂ gamma tau
    (minEigAAT Aᵀ hd) (maxEigAAT Aᵀ hd) hATA hd htau (minEigAAT_pos Aᵀ hAT hd) hbounds
    ha_pos ha_le ht_bound

/-- Sharpness of `|\tau| < 1`: when `0 < d` and `1 \le |\tau|`, `\tau` lies in the complex
spectrum of `F` with `1 \le \|\tau\|`, so `\rho(F) < 1` cannot hold. -/
theorem acgBlockMatrix_not_spectralRadius_lt_one_of_one_le_abs_tau {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (alpha beta₁ beta₂ gamma tau : ℝ) (htau : 1 ≤ |tau|) :
    let F_ℂ := (acgBlockMatrix A alpha beta₁ beta₂ gamma tau).map (algebraMap ℝ ℂ)
    (tau : ℂ) ∈ spectrum ℂ F_ℂ ∧ 1 ≤ ‖(tau : ℂ)‖ ∧ ¬(spectralRadius ℂ F_ℂ < 1) := by
  intro F_ℂ
  have hmem : (tau : ℂ) ∈ spectrum ℂ F_ℂ := by
    rw [acgBlockMatrix_mem_spectrum_iff hd A alpha beta₁ beta₂ gamma tau
      (transpose_mul_self_isHermitian A) (tau : ℂ)]
    exact Or.inl rfl
  have hnorm : 1 ≤ ‖(tau : ℂ)‖ := by simpa [Complex.norm_real] using htau
  refine ⟨hmem, hnorm, fun hlt ↦ ?_⟩
  have : Nonempty (Fin 6 × Fin d) := ⟨(0, ⟨0, hd⟩)⟩
  open scoped Matrix.Norms.L2Operator in
  have hle : (‖(tau : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ F_ℂ := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ F_ℂ) ↦ (‖k‖₊ : ENNReal)) (tau : ℂ) hmem
  have hlt' : (‖(tau : ℂ)‖₊ : ENNReal) < 1 := lt_of_le_of_lt hle hlt
  have h1 : (1 : ENNReal) ≤ (‖(tau : ℂ)‖₊ : ENNReal) := by exact_mod_cast hnorm
  exact not_lt_of_ge h1 hlt'

/-! ### Lyapunov norm convergence, erratum disproof, and non-vacuity -/

/-- Squared Lyapunov energy `\bigtriangleup_t := \|\theta_t\|^2 + \|\phi_t\|^2 +
\|\theta_{t+1}\|^2 + \|\phi_{t+1}\|^2 + \|\bar{w}_{\theta_{t+1}}\|^2 + \|\bar{w}_{\phi_{t+1}}\|^2`.
-/
def acgLyapunovNormSq {d : ℕ}
    (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ‖theta t‖ ^ 2 + ‖phi t‖ ^ 2 + ‖theta (t + 1)‖ ^ 2 + ‖phi (t + 1)‖ ^ 2 +
    ‖wBarTheta (t + 1)‖ ^ 2 + ‖wBarPhi (t + 1)‖ ^ 2

/-- Defining formula for `acgLyapunovNormSq`. -/
theorem acgLyapunovNormSq_def {d : ℕ}
    (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    acgLyapunovNormSq theta phi wBarTheta wBarPhi t =
      ‖theta t‖ ^ 2 + ‖phi t‖ ^ 2 + ‖theta (t + 1)‖ ^ 2 + ‖phi (t + 1)‖ ^ 2 +
        ‖wBarTheta (t + 1)‖ ^ 2 + ‖wBarPhi (t + 1)‖ ^ 2 := by
  unfold acgLyapunovNormSq; rfl

/-- `acgLyapunovNormSq` equals the squared Euclidean norm of the 6-block augmented state
vector `WithLp.toLp 2 (acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
(wBarTheta (t + 1)) (wBarPhi (t + 1)))`. -/
theorem acgLyapunovNormSq_eq_stateVec_norm_sq {d : ℕ}
    (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    acgLyapunovNormSq theta phi wBarTheta wBarPhi t =
      ‖WithLp.toLp 2 (acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
        (wBarTheta (t + 1)) (wBarPhi (t + 1)))‖ ^ 2 := by
  rw [acgLyapunovNormSq_def]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_six,
    acgStateVec_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Linear convergence of the Lyapunov energy `\bigtriangleup_t` to `0` for any trajectory
`(theta_t, phi_t, wBarTheta_t, wBarPhi_t)` evolving via `z_{t+1} = F z_t` under the repaired
spectral-radius hypotheses (including singular `F` such as `\tau = 0`). -/
theorem acg_bilinear_lyapunov_linear_convergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (alpha beta₁ beta₂ gamma tau lamMin lamMax : ℝ)
    (hATA : (Aᵀ * A).IsHermitian) (hd : 0 < d) (htau : |tau| < 1)
    (hlamMin : 0 < lamMin)
    (hlamBounds : ∀ j : Fin d, lamMin ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ lamMax)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt lamMax)
    (ht_bound : |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10)
    (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ t : ℕ,
      acgStateVec (theta (t + 2)) (phi (t + 2)) (theta (t + 1)) (phi (t + 1))
        (wBarTheta (t + 2)) (wBarPhi (t + 2)) =
      acgBlockMatrix A alpha beta₁ beta₂ gamma tau *ᵥ
        acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
          (wBarTheta (t + 1)) (wBarPhi (t + 1))) :
    (∃ C ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ, acgLyapunovNormSq theta phi wBarTheta wBarPhi t ≤ C * (r ^ 2) ^ t) ∧
      Filter.Tendsto (acgLyapunovNormSq theta phi wBarTheta wBarPhi) Filter.atTop (nhds 0) := by
  have hrho := acgBlockMatrix_spectralRadius_lt_one A alpha beta₁ beta₂ gamma tau lamMin lamMax
    hATA hd htau hlamMin hlamBounds ha_pos ha_le ht_bound
  let z : ℕ → EuclideanSpace ℝ (Fin 6 × Fin d) := fun t ↦
    WithLp.toLp 2 (acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
      (wBarTheta (t + 1)) (wBarPhi (t + 1)))
  have hz : ∀ t : ℕ,
      z (t + 1) = Matrix.toEuclideanLin (acgBlockMatrix A alpha beta₁ beta₂ gamma tau) (z t) := by
    intro t
    ext p
    exact congr_fun (hstep t) p
  obtain ⟨⟨C, hC, r, hr, hbound⟩, htend⟩ :=
    linear_convergence_of_spectralRadius_lt_one_fintype hrho hz
  have hlyap_eq : ∀ t : ℕ, acgLyapunovNormSq theta phi wBarTheta wBarPhi t = ‖z t‖ ^ 2 :=
    fun t ↦ acgLyapunovNormSq_eq_stateVec_norm_sq theta phi wBarTheta wBarPhi t
  refine ⟨⟨(C * ‖z 0‖) ^ 2, sq_nonneg _, r, hr, fun t ↦ ?_⟩, ?_⟩
  · rw [hlyap_eq t]
    have h1 : ‖z t‖ ≤ C * r ^ t * ‖z 0‖ := hbound t
    have h2 : ‖z t‖ ^ 2 ≤ (C * r ^ t * ‖z 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      ‖z t‖ ^ 2 ≤ (C * r ^ t * ‖z 0‖) ^ 2 := h2
      _ = (C * ‖z 0‖) ^ 2 * (r ^ 2) ^ t := by ring
  · have hfun : acgLyapunovNormSq theta phi wBarTheta wBarPhi = fun t ↦ ‖z t‖ ^ 2 :=
      funext hlyap_eq
    rw [hfun]
    have hnorm0 : Filter.Tendsto (fun t : ℕ ↦ ‖z t‖) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 htend
    simpa using hnorm0.pow 2

/-- Full Case 2 bilinear ACG trajectory convergence: a sequence generated directly by
`acgBilinearStep` on `bilinearPayoff A` (`k = 1`, `useComposite`, common projection scalar
`gamma`, contracting extrapolations `wBarTheta (t + 2) = tau • wBarTheta (t + 1)` and
`wBarPhi (t + 2) = tau • wBarPhi (t + 1)`) achieves linear convergence of `acgLyapunovNormSq`
to `0` for nonsingular `A`. -/
theorem acg_bilinear_case2_lyapunov_linear_convergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) {alpha beta beta₁ beta₂ gamma tau : ℝ}
    (halpha_ne : alpha ≠ 0) (htau : |tau| < 1)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt (maxEigAAT Aᵀ hd))
    (ht_bound : |(alpha + beta₁) - 2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt (minEigAAT Aᵀ hd) / 10)
    {useComposite : Prop} (hcomp : useComposite)
    (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin d))
    (hz_step : ∀ t : ℕ, (theta (t + 2), phi (t + 2)) = acgBilinearStep
      (fun w ↦ gradient (fun u ↦ bilinearPayoff A u w.2) w.1)
      (fun w ↦ gradient (fun v ↦ bilinearPayoff A w.1 v) w.2)
      1 alpha beta beta₁ beta₂ useComposite
      (theta t, phi t) (theta (t + 1), phi (t + 1)) (wBarTheta (t + 1), wBarPhi (t + 1)) (t + 1))
    (hwBarTheta : ∀ t : ℕ, wBarTheta (t + 2) = tau • wBarTheta (t + 1))
    (hwBarPhi : ∀ t : ℕ, wBarPhi (t + 2) = tau • wBarPhi (t + 1))
    (hproj₁ : ∀ t : ℕ, vecProj (Matrix.toEuclideanLin A (phi t))
      (Matrix.toEuclideanLin A (phi (t + 1)) - Matrix.toEuclideanLin A (phi t)) =
      gamma • Matrix.toEuclideanLin A (phi t))
    (hproj₂ : ∀ t : ℕ, vecProj (Matrix.toEuclideanLin Aᵀ (theta t))
      (Matrix.toEuclideanLin Aᵀ (theta (t + 1)) - Matrix.toEuclideanLin Aᵀ (theta t)) =
      gamma • Matrix.toEuclideanLin Aᵀ (theta t)) :
    (∃ C ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t : ℕ, acgLyapunovNormSq theta phi wBarTheta wBarPhi t ≤ C * (r ^ 2) ^ t) ∧
      Filter.Tendsto (acgLyapunovNormSq theta phi wBarTheta wBarPhi) Filter.atTop (nhds 0) := by
  have hATA := transpose_mul_self_isHermitian A
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_transpose A).2 hA
  have hbounds : ∀ j : Fin d,
      minEigAAT Aᵀ hd ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ maxEigAAT Aᵀ hd := fun j ↦ by
    rw [← eigenvalues_isHermitian_transpose_mul_self_eq A hATA j]
    exact ⟨minEigAAT_le_eigenvalues Aᵀ hd j, eigenvalues_le_maxEigAAT Aᵀ hd j⟩
  have hstep : ∀ t : ℕ,
      acgStateVec (theta (t + 2)) (phi (t + 2)) (theta (t + 1)) (phi (t + 1))
        (wBarTheta (t + 2)) (wBarPhi (t + 2)) =
      acgBlockMatrix A alpha beta₁ beta₂ gamma tau *ᵥ
        acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
          (wBarTheta (t + 1)) (wBarPhi (t + 1)) := by
    intro t
    have hred := acgBilinear_reduced_step_eq_mulVec A (beta := beta) (beta₁ := beta₁)
      (beta₂ := beta₂) (tau := tau) halpha_ne (Nat.mod_one (t + 1)) hcomp
      (theta (t + 1)) (phi (t + 1)) (theta t) (phi t) (wBarTheta (t + 1)) (wBarPhi (t + 1))
      (hproj₁ t) (hproj₂ t)
    dsimp only at hred
    rw [← hz_step t, ← hwBarTheta t, ← hwBarPhi t] at hred
    exact hred
  exact acg_bilinear_lyapunov_linear_convergence A alpha beta₁ beta₂ gamma tau
    (minEigAAT Aᵀ hd) (maxEigAAT Aᵀ hd) hATA hd htau (minEigAAT_pos Aᵀ hAT hd) hbounds
    ha_pos ha_le ht_bound theta phi wBarTheta wBarPhi hstep

/-- Unsatisfiability of the printed step-size condition: for any `0 < lamMin ≤ lamMax` and
`0 < alpha + beta₁ ≤ 1 / Real.sqrt lamMax`, the inequality
`|alpha + beta₁| + |2 * beta₁ * (1 + gamma)| ≤ (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10`
implies `False` because `(alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10 ≤ (alpha + beta₁) / 10`. -/
theorem erratum_prop55_printed_hypotheses_empty {alpha beta₁ gamma lamMin lamMax : ℝ}
    (hlamMin : 0 < lamMin) (hMinMax : lamMin ≤ lamMax)
    (ha_pos : 0 < alpha + beta₁) (ha_le : alpha + beta₁ ≤ 1 / Real.sqrt lamMax)
    (hprinted : |alpha + beta₁| + |2 * beta₁ * (1 + gamma)| ≤
      (alpha + beta₁) ^ 2 * Real.sqrt lamMin / 10) : False := by
  have hsqrtMax_pos : 0 < Real.sqrt lamMax := Real.sqrt_pos.mpr (lt_of_lt_of_le hlamMin hMinMax)
  have ha_sqrtMax : (alpha + beta₁) * Real.sqrt lamMax ≤ 1 :=
    (le_div_iff₀ hsqrtMax_pos).1 ha_le
  have ha_sqrtMin : (alpha + beta₁) * Real.sqrt lamMin ≤ 1 := by
    nlinarith [Real.sqrt_le_sqrt hMinMax]
  have hsq_le : (alpha + beta₁) ^ 2 * Real.sqrt lamMin ≤ alpha + beta₁ := by
    calc
      (alpha + beta₁) ^ 2 * Real.sqrt lamMin
          = (alpha + beta₁) * ((alpha + beta₁) * Real.sqrt lamMin) := by ring
      _ ≤ (alpha + beta₁) * 1 := mul_le_mul_of_nonneg_left ha_sqrtMin ha_pos.le
      _ = alpha + beta₁ := mul_one _
  have habs_a : |alpha + beta₁| = alpha + beta₁ := abs_of_pos ha_pos
  have habs_b : 0 ≤ |2 * beta₁ * (1 + gamma)| := abs_nonneg _
  linarith

/-- Non-vacuity witness for the repaired spectral radius and Lyapunov convergence bounds on the
non-diagonal `2 × 2` matrix `A = [[2, 1], [1, 2]]` (with distinct `A^T A` eigenvalues `1` and `9`),
parameters `alpha = 1/6, beta₁ = 1/6, beta₂ = 1/2, gamma = 0, tau = 0` (where `¬ IsUnit F` yet
`\rho(F) < 1`), and an explicit nonzero trajectory satisfying `hstep`,
`acgLyapunovNormSq ... 0 = 1`, and linear convergence to `0`. -/
theorem acg_bilinear_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    let F := acgBlockMatrix A (1 / 6) (1 / 6) (1 / 2) 0 0
    let hATA : (Aᵀ * A).IsHermitian := transpose_mul_self_isHermitian A
    IsUnit A ∧ (∃ i j : Fin 2, hATA.eigenvalues i = 1 ∧ hATA.eigenvalues j = 9) ∧
      (∀ j : Fin 2, (1 : ℝ) ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ 9) ∧
      ¬ IsUnit F ∧
      spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1 ∧
      ∃ (theta phi wBarTheta wBarPhi : ℕ → EuclideanSpace ℝ (Fin 2)),
        acgLyapunovNormSq theta phi wBarTheta wBarPhi 0 = 1 ∧
        (∀ t : ℕ,
          acgStateVec (theta (t + 2)) (phi (t + 2)) (theta (t + 1)) (phi (t + 1))
            (wBarTheta (t + 2)) (wBarPhi (t + 2)) =
          F *ᵥ acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
            (wBarTheta (t + 1)) (wBarPhi (t + 1))) ∧
        (∃ C ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          ∀ t : ℕ, acgLyapunovNormSq theta phi wBarTheta wBarPhi t ≤ C * (r ^ 2) ^ t) ∧
        Filter.Tendsto (acgLyapunovNormSq theta phi wBarTheta wBarPhi) Filter.atTop (nhds 0) := by
  intro A F hATA
  have hdetA : A.det = 3 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 (by linarith))
  have htr : hATA.eigenvalues 0 + hATA.eigenvalues 1 = 10 := by
    have htr1 := hATA.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at htr1
    have htr2 : (Aᵀ * A).trace = 10 := by
      simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
    linarith
  have hdet : hATA.eigenvalues 0 * hATA.eigenvalues 1 = 9 := by
    have hdet1 := hATA.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at hdet1
    have hdet2 : (Aᵀ * A).det = 9 := by
      rw [Matrix.det_mul, Matrix.det_transpose, hdetA]
      norm_num
    linarith
  have heig_set : ∀ j : Fin 2, hATA.eigenvalues j = 1 ∨ hATA.eigenvalues j = 9 := by
    have h0 : (hATA.eigenvalues 0 - 1) * (hATA.eigenvalues 0 - 9) = 0 := by
      linear_combination hATA.eigenvalues 0 * htr - hdet
    rcases mul_eq_zero.1 h0 with h01 | h09
    · have h0eq : hATA.eigenvalues 0 = 1 := sub_eq_zero.1 h01
      have h1eq : hATA.eigenvalues 1 = 9 := by linarith
      intro j; fin_cases j <;> simp [h0eq, h1eq]
    · have h0eq : hATA.eigenvalues 0 = 9 := sub_eq_zero.1 h09
      have h1eq : hATA.eigenvalues 1 = 1 := by linarith
      intro j; fin_cases j <;> simp [h0eq, h1eq]
  have hdistinct : ∃ i j : Fin 2, hATA.eigenvalues i = 1 ∧ hATA.eigenvalues j = 9 := by
    rcases heig_set 0 with h0 | h0
    · exact ⟨0, 1, h0, by linarith⟩
    · exact ⟨1, 0, by linarith, h0⟩
  have hbounds : ∀ j : Fin 2, (1 : ℝ) ≤ hATA.eigenvalues j ∧ hATA.eigenvalues j ≤ 9 := by
    intro j
    rcases heig_set j with hj | hj <;> rw [hj] <;> constructor <;> norm_num
  have hnotUnitF : ¬ IsUnit F := by
    intro hFu
    have hmem : (0 : ℂ) ∈ spectrum ℂ (F.map (algebraMap ℝ ℂ)) :=
      (acgBlockMatrix_mem_spectrum_iff (by decide : 0 < 2) A (1 / 6) (1 / 6) (1 / 2) 0 0 hATA
        0).2 (Or.inl rfl)
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hmem
    obtain ⟨u, hu⟩ := hFu.exists_right_inv
    refine hmem (isUnit_iff_exists_inv.2 ⟨u.map (algebraMap ℝ ℂ), ?_⟩)
    ext i j
    have hij := congrFun (congrFun hu i) j
    have hmap := congrArg (algebraMap ℝ ℂ) hij
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmap
  have hsqrt1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrho : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1 :=
    acgBlockMatrix_spectralRadius_lt_one A (1 / 6) (1 / 6) (1 / 2) 0 0 1 9 hATA
      (by decide : 0 < 2) (by norm_num) zero_lt_one hbounds (by norm_num)
      (by rw [hsqrt9]; norm_num) (by rw [hsqrt1]; norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let z0 : Fin 6 × Fin 2 → ℝ := acgStateVec e₀ 0 0 0 0 0
  let zSeq : ℕ → Fin 6 × Fin 2 → ℝ := fun t ↦ (F ^ t) *ᵥ z0
  let theta : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | t + 1 => WithLp.toLp 2 (fun r ↦ zSeq t (0, r))
  let phi : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | t + 1 => WithLp.toLp 2 (fun r ↦ zSeq t (1, r))
  let wBarTheta : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | t + 1 => WithLp.toLp 2 (fun r ↦ zSeq t (4, r))
  let wBarPhi : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | t + 1 => WithLp.toLp 2 (fun r ↦ zSeq t (5, r))
  have hzSeq_succ : ∀ t : ℕ, zSeq (t + 1) = F *ᵥ zSeq t := fun t ↦ by
    simp only [zSeq, pow_succ', Matrix.mulVec_mulVec]
  have hF_row2 : ∀ (v : Fin 6 × Fin 2 → ℝ) (r : Fin 2), (F *ᵥ v) (2, r) = v (0, r) := by
    intro v r
    simp only [F, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six,
      Fin.sum_univ_two, acgBlockMatrix_apply, Matrix.one_apply]
    fin_cases r <;> simp
  have hF_row3 : ∀ (v : Fin 6 × Fin 2 → ℝ) (r : Fin 2), (F *ᵥ v) (3, r) = v (1, r) := by
    intro v r
    simp only [F, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six,
      Fin.sum_univ_two, acgBlockMatrix_apply, Matrix.one_apply]
    fin_cases r <;> simp
  have hstate : ∀ t : ℕ,
      acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
        (wBarTheta (t + 1)) (wBarPhi (t + 1)) = zSeq t := by
    intro t
    cases t with
    | zero =>
      ext ⟨i, r⟩
      fin_cases i <;> simp [theta, phi, wBarTheta, wBarPhi, zSeq, z0]
    | succ t =>
      ext ⟨i, r⟩
      fin_cases i
      · rfl
      · rfl
      · exact (hF_row2 (zSeq t) r).symm.trans (congrFun (hzSeq_succ t) (2, r)).symm
      · exact (hF_row3 (zSeq t) r).symm.trans (congrFun (hzSeq_succ t) (3, r)).symm
      · rfl
      · rfl
  have hstep : ∀ t : ℕ,
      acgStateVec (theta (t + 2)) (phi (t + 2)) (theta (t + 1)) (phi (t + 1))
        (wBarTheta (t + 2)) (wBarPhi (t + 2)) =
      F *ᵥ acgStateVec (theta (t + 1)) (phi (t + 1)) (theta t) (phi t)
        (wBarTheta (t + 1)) (wBarPhi (t + 1)) := fun t ↦ by
    rw [hstate (t + 1), hstate t, hzSeq_succ t]
  have hlyap0 : acgLyapunovNormSq theta phi wBarTheta wBarPhi 0 = 1 := by
    rw [acgLyapunovNormSq_eq_stateVec_norm_sq, hstate 0]
    simp [zSeq, z0, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_six, e₀]
  have hconv := acg_bilinear_lyapunov_linear_convergence A (1 / 6) (1 / 6) (1 / 2) 0 0 1 9
    hATA (by decide : 0 < 2) (by norm_num) zero_lt_one hbounds (by norm_num)
    (by rw [hsqrt9]; norm_num) (by rw [hsqrt1]; norm_num) theta phi wBarTheta wBarPhi hstep
  exact ⟨hA, hdistinct, hbounds, hnotUnitF, hrho, theta, phi, wBarTheta, wBarPhi,
    hlyap0, hstep, hconv.1, hconv.2⟩

end

end Papers.arxiv_2111_05508
