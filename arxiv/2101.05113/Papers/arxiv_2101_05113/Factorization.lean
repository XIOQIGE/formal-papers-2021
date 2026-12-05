module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Yuanxin Li, Yuejie Chi, "Beyond
   Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing",
   arXiv:2101.05113 (v1), https://arxiv.org/abs/2101.05113, DOI:
   https://doi.org/10.1109/TSP.2021.3051425. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05113.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Warm-Up Matrix Factorization and RIP-Perturbed Two-Stepsize Convergence (`arXiv:2101.05113`)

This module formalizes the symmetry of optimal invertible alignment, the gradient dominance and
smoothness lemmas (`lemma:gradient-dominance` and `lemma:smoothness`), the shared RIP-perturbed
two-stepsize gradient descent convergence engine, and local linear convergence of unregularized
gradient descent for asymmetric low-rank matrix factorization (`thm:matrix_factorization`) from:

- Cong Ma, Yuanxin Li, Yuejie Chi, *"Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing"*, `arXiv:2101.05113v1` (2021).

## Main declarations

- `Papers.arxiv_2101_05113.isOptimalAlignment_symm`: symmetry of optimal alignment under
  `(X, Y, Q) ↦ (Y, X, (Q⁻¹)ᵀ)`.
- `Papers.arxiv_2101_05113.gradient_dominance_left`,
  `Papers.arxiv_2101_05113.gradient_dominance_right`: gradient dominance inequalities
  (`lemma:gradient-dominance`).
- `Papers.arxiv_2101_05113.smoothness_left`, `Papers.arxiv_2101_05113.smoothness_right`:
  gradient smoothness inequalities (`lemma:smoothness`).
- `Papers.arxiv_2101_05113.sensingTwoStepGDStep`,
  `Papers.arxiv_2101_05113.sensingTwoStepGDIter`,
  `Papers.arxiv_2101_05113.rip_two_step_gd_convergence`: general RIP-perturbed two-stepsize
  local linear convergence engine.
- `Papers.arxiv_2101_05113.matrix_factorization_convergence_of`,
  `Papers.arxiv_2101_05113.matrix_factorization_convergence`: local linear convergence for
  asymmetric low-rank matrix factorization (`thm:matrix_factorization`).

## Source correspondence

- `analysis.tex` and `appendix.tex`:
  - `thm:matrix_factorization` (`analysis.tex:87-101`): `matrix_factorization_convergence_of`,
    `matrix_factorization_convergence`, via `rip_two_step_gd_convergence`
    (`analysis.tex:142-328`).
  - `lemma:gradient-dominance` (`analysis.tex:105-123`, `appendix.tex:95-120`):
    `gradient_dominance_left`, `gradient_dominance_right`.
  - `lemma:smoothness` (`analysis.tex:125-140`, `appendix.tex:121-157`): `smoothness_left`,
    `smoothness_right`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2101_05113

section MatrixHelpers

private lemma frobenius_norm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  simp [Matrix.transpose_apply]

private lemma frobenius_norm_mul_le_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.frobenius_norm_mul_le_mul_spectralNorm A B).trans
    (mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm B) (norm_nonneg A))

private lemma frobenius_norm_sq_sum_cols {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin k, ∑ i : Fin m, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_mul_ge_singularValue_min_mul {m k r : ℕ} (hr : 1 ≤ r)
    (X : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    X.singularValue (r - 1) * ‖B‖ ≤ ‖X * B‖ := by
  refine (sq_le_sq₀ (mul_nonneg (X.singularValue_nonneg _) (norm_nonneg _))
    (norm_nonneg _)).mp ?_
  rw [mul_pow, frobenius_norm_sq_sum_cols, frobenius_norm_sq_sum_cols, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun l ↦ B l j
  have hv : ‖v‖ ^ 2 = ∑ l : Fin r, B l j ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
  have hXv : ‖X.toEuclideanLin v‖ ^ 2 = ∑ i : Fin m, (X * B) i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Real.norm_eq_abs]
  rw [← hv, ← hXv, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (X.singularValue_nonneg _) (norm_nonneg _))
    (Matrix.singularValue_min_mul_norm_le_norm_apply hr X v) 2

private lemma inv_transpose_mul_transpose {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.det ≠ 0) : (Q⁻¹)ᵀ * Qᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ),
    Matrix.transpose_one]

private lemma transpose_mul_inv_transpose {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.det ≠ 0) : Qᵀ * (Q⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ),
    Matrix.transpose_one]

private lemma inv_transpose_det_ne_zero {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.det ≠ 0) : ((Q⁻¹)ᵀ).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (inv_transpose_mul_transpose hQ)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private lemma inv_transpose_inv_transpose {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.det ≠ 0) : (((Q⁻¹)ᵀ)⁻¹)ᵀ = Q := by
  rw [Matrix.inv_eq_right_inv (inv_transpose_mul_transpose hQ), Matrix.transpose_transpose]

end MatrixHelpers

section AlignmentAndGradientLemmas

variable {n₁ n₂ r : ℕ}

/-- Symmetry of optimal invertible alignment under swapping `(X, Xstar)` with `(Y, Ystar)` and
replacing `Q` by `(Q⁻¹)ᵀ`. -/
theorem isOptimalAlignment_symm {X Xstar : Matrix (Fin n₁) (Fin r) ℝ}
    {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Matrix.IsOptimalAlignment X Xstar Y Ystar Q) :
    Matrix.IsOptimalAlignment Y Ystar X Xstar (Q⁻¹)ᵀ := by
  refine ⟨inv_transpose_det_ne_zero hQ.1, fun P hP ↦ ?_⟩
  have hle := hQ.2 (P⁻¹)ᵀ (inv_transpose_det_ne_zero hP)
  simp only [Matrix.invertibleAlignObj_def] at hle ⊢
  rw [inv_transpose_inv_transpose hP] at hle
  rw [inv_transpose_inv_transpose hQ.1]
  linarith

private lemma isOptimalAlignment_one_of_isOptimalAlignment
    {X Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Matrix.IsOptimalAlignment X Xstar Y Ystar Q) :
    Matrix.IsOptimalAlignment (X * Q) Xstar (Y * (Q⁻¹)ᵀ) Ystar 1 := by
  refine ⟨by simp, fun P hP ↦ ?_⟩
  have hle := hQ.2 (Q * P) (by rw [Matrix.det_mul]; exact mul_ne_zero hQ.1 hP)
  have hinv : ((Q * P)⁻¹)ᵀ = (Q⁻¹)ᵀ * (P⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul]
  rw [Matrix.invertibleAlignObj_def, Matrix.invertibleAlignObj_def] at hle ⊢
  simpa [Matrix.mul_assoc, hinv] using hle

/-- **Gradient dominance (left factor, `lemma:gradient-dominance`)**: when `(X, Y)` is aligned
with `(Xstar, Ystar)` at `Q = 1`, `‖Y * (X - Xstar)ᵀ‖ ^ 2 - (1 / 4) * ‖X - Xstar‖ ^ 4 ≤
⟪X - Xstar, (X * Yᵀ - Xstar * Ystarᵀ) * Y⟫_ℝ`. -/
theorem gradient_dominance_left {X Xstar : Matrix (Fin n₁) (Fin r) ℝ}
    {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    (halign : Matrix.IsOptimalAlignment X Xstar Y Ystar 1) :
    ‖Y * (X - Xstar)ᵀ‖ ^ 2 - (1 / 4 : ℝ) * ‖X - Xstar‖ ^ 4 ≤
      ⟪X - Xstar, (X * Yᵀ - Xstar * Ystarᵀ) * Y⟫_ℝ := by
  set Ex : Matrix (Fin n₁) (Fin r) ℝ := X - Xstar
  set Ey : Matrix (Fin n₂) (Fin r) ℝ := Y - Ystar
  have hres : X * Yᵀ - Xstar * Ystarᵀ = Ex * Yᵀ + Xstar * Eyᵀ := by
    simp only [Ex, Ey, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
  have hgram : Xᵀ * Ex = Eyᵀ * Y := by simpa [Ex, Ey] using alignment_first_order halign
  have hinner : ⟪Ex, (X * Yᵀ - Xstar * Ystarᵀ) * Y⟫_ℝ =
      (Exᵀ * Ex * Yᵀ * Y).trace + (Exᵀ * Xstar * Eyᵀ * Y).trace := by
    rw [hres, Matrix.add_mul, inner_add_right, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hconj : Exᴴ = Exᵀ := by ext i j; simp
    rw [hconj]; simp only [Matrix.mul_assoc]
  have hterm1 : (Exᵀ * Ex * Yᵀ * Y).trace = ‖Y * Exᵀ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hconj : (Y * Exᵀ)ᴴ = (Y * Exᵀ)ᵀ := by ext i j; simp
    rw [hconj, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc (Ex * Yᵀ) Y Exᵀ, Matrix.trace_mul_comm (Ex * Yᵀ * Y) Exᵀ]
    simp only [Matrix.mul_assoc]
  have hterm2 : (Exᵀ * Xstar * Eyᵀ * Y).trace =
      ‖Exᵀ * X - (1 / 2 : ℝ) • (Exᵀ * Ex)‖ ^ 2 - (1 / 4 : ℝ) * ‖Exᵀ * Ex‖ ^ 2 := by
    have hXstar : Xstar = X - Ex := by simp [Ex]
    have hsplit : Exᵀ * Xstar * Eyᵀ * Y =
        (Exᵀ * X) * (Xᵀ * Ex) - (Exᵀ * Ex) * (Xᵀ * Ex) := by
      calc
        Exᵀ * Xstar * Eyᵀ * Y = Exᵀ * Xstar * (Eyᵀ * Y) := by simp only [Matrix.mul_assoc]
        _ = Exᵀ * (X - Ex) * (Xᵀ * Ex) := by rw [hgram, hXstar]
        _ = (Exᵀ * X) * (Xᵀ * Ex) - (Exᵀ * Ex) * (Xᵀ * Ex) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    have hconj : (Exᵀ * X)ᴴ = (Exᵀ * X)ᵀ := by ext i j; simp
    have htr_sq : ((Exᵀ * X) * (Xᵀ * Ex)).trace = ‖Exᵀ * X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hconj,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
    have htr_cross : ((Exᵀ * Ex) * (Xᵀ * Ex)).trace = ⟪Exᵀ * X, Exᵀ * Ex⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hconj,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
    have hcomp : ‖Exᵀ * X - (1 / 2 : ℝ) • (Exᵀ * Ex)‖ ^ 2 =
        ‖Exᵀ * X‖ ^ 2 - ⟪Exᵀ * X, Exᵀ * Ex⟫_ℝ + (1 / 4 : ℝ) * ‖Exᵀ * Ex‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
        real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm,
        starRingEnd_apply, star_trivial]
      ring
    rw [hsplit, Matrix.trace_sub, htr_sq, htr_cross]
    linarith
  have hEx_pow : ‖Exᵀ * Ex‖ ^ 2 ≤ ‖Ex‖ ^ 4 := by
    have h1 : ‖Exᵀ * Ex‖ ≤ ‖Ex‖ ^ 2 := by
      simpa [frobenius_norm_transpose, sq] using frobenius_norm_mul_le_mul Exᵀ Ex
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖Ex‖ ^ 2) ^ 2 = ‖Ex‖ ^ 4 by ring]
  rw [hinner, hterm1, hterm2]
  nlinarith [sq_nonneg ‖Exᵀ * X - (1 / 2 : ℝ) • (Exᵀ * Ex)‖]

/-- **Gradient dominance (right factor, `lemma:gradient-dominance`)**: symmetric counterpart to
`gradient_dominance_left`. -/
theorem gradient_dominance_right {X Xstar : Matrix (Fin n₁) (Fin r) ℝ}
    {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    (halign : Matrix.IsOptimalAlignment X Xstar Y Ystar 1) :
    ‖X * (Y - Ystar)ᵀ‖ ^ 2 - (1 / 4 : ℝ) * ‖Y - Ystar‖ ^ 4 ≤
      ⟪Y - Ystar, (X * Yᵀ - Xstar * Ystarᵀ)ᵀ * X⟫_ℝ := by
  have hsymm : Matrix.IsOptimalAlignment Y Ystar X Xstar 1 := by
    simpa using isOptimalAlignment_symm halign
  have hleft := gradient_dominance_left hsymm
  have hT : Y * Xᵀ - Ystar * Xstarᵀ = (X * Yᵀ - Xstar * Ystarᵀ)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  rwa [hT] at hleft

/-- **Smoothness (left factor, `lemma:smoothness`)**: Frobenius bound on
`(X * Yᵀ - Xstar * Ystarᵀ) * Y`. -/
theorem smoothness_left {X Xstar : Matrix (Fin n₁) (Fin r) ℝ}
    {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    (hY : Matrix.spectralNorm (Y - Ystar) ≤ Matrix.spectralNorm Ystar / 4) :
    ‖(X * Yᵀ - Xstar * Ystarᵀ) * Y‖ ≤
      (3 / 2 : ℝ) * Matrix.spectralNorm Ystar *
        (‖(X - Xstar) * Yᵀ‖ + ‖X * (Y - Ystar)ᵀ‖ + ‖X - Xstar‖ * ‖Y - Ystar‖) := by
  have hspecY : Matrix.spectralNorm Y ≤ (3 / 2 : ℝ) * Matrix.spectralNorm Ystar := by
    rw [show Y = Ystar + (Y - Ystar) by abel]
    linarith [Matrix.spectralNorm_add_le Ystar (Y - Ystar), Matrix.spectralNorm_nonneg Ystar]
  have hsplit : X * Yᵀ - Xstar * Ystarᵀ =
      (X - Xstar) * Yᵀ + X * (Y - Ystar)ᵀ + (Xstar - X) * (Y - Ystar)ᵀ := by
    simp only [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
  have herr : ‖X * Yᵀ - Xstar * Ystarᵀ‖ ≤
      ‖(X - Xstar) * Yᵀ‖ + ‖X * (Y - Ystar)ᵀ‖ + ‖X - Xstar‖ * ‖Y - Ystar‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    have hmul := Matrix.frobenius_norm_mul_le_mul_spectralNorm (Xstar - X) (Y - Ystar)ᵀ
    rw [norm_sub_rev, Matrix.spectralNorm_transpose] at hmul
    exact hmul.trans
      (mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm _) (norm_nonneg _))
  calc
    ‖(X * Yᵀ - Xstar * Ystarᵀ) * Y‖
        ≤ ‖X * Yᵀ - Xstar * Ystarᵀ‖ * Matrix.spectralNorm Y :=
          Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    _ ≤ (‖(X - Xstar) * Yᵀ‖ + ‖X * (Y - Ystar)ᵀ‖ + ‖X - Xstar‖ * ‖Y - Ystar‖) *
          ((3 / 2 : ℝ) * Matrix.spectralNorm Ystar) :=
          mul_le_mul herr hspecY (Matrix.spectralNorm_nonneg _) (by positivity)
    _ = (3 / 2 : ℝ) * Matrix.spectralNorm Ystar *
          (‖(X - Xstar) * Yᵀ‖ + ‖X * (Y - Ystar)ᵀ‖ + ‖X - Xstar‖ * ‖Y - Ystar‖) := by ring

/-- **Smoothness (right factor, `lemma:smoothness`)**: symmetric counterpart to
`smoothness_left`. -/
theorem smoothness_right {X Xstar : Matrix (Fin n₁) (Fin r) ℝ}
    {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    (hX : Matrix.spectralNorm (X - Xstar) ≤ Matrix.spectralNorm Xstar / 4) :
    ‖(X * Yᵀ - Xstar * Ystarᵀ)ᵀ * X‖ ≤
      (3 / 2 : ℝ) * Matrix.spectralNorm Xstar *
        (‖(X - Xstar) * Yᵀ‖ + ‖X * (Y - Ystar)ᵀ‖ + ‖X - Xstar‖ * ‖Y - Ystar‖) := by
  have hleft := smoothness_left (X := Y) (Xstar := Ystar) (Y := X) (Ystar := Xstar) hX
  have h1 : (Y * Xᵀ - Ystar * Xstarᵀ) * X = (X * Yᵀ - Xstar * Ystarᵀ)ᵀ * X := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  have h2 : ‖(Y - Ystar) * Xᵀ‖ = ‖X * (Y - Ystar)ᵀ‖ := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h3 : ‖Y * (X - Xstar)ᵀ‖ = ‖(X - Xstar) * Yᵀ‖ := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h1, h2, h3] at hleft
  linarith

end AlignmentAndGradientLemmas

section TwoStepsizeAlgorithm

variable {m n₁ n₂ r : ℕ}

/-- One two-stepsize gradient descent step for matrix sensing with possibly distinct factor
step sizes `ηX / sigmaMax` and `ηY / sigmaMax`. -/
noncomputable def sensingTwoStepGDStep (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    (y : Fin m → ℝ) (sigmaMax ηX ηY : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
  (Z.1 - (ηX / sigmaMax) • (res * Z.2),
   Z.2 - (ηY / sigmaMax) • (resᵀ * Z.1))

/-- Definitional expansion of `sensingTwoStepGDStep`. -/
theorem sensingTwoStepGDStep_def (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    (y : Fin m → ℝ) (sigmaMax ηX ηY : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    sensingTwoStepGDStep A y sigmaMax ηX ηY Z =
      let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
      (Z.1 - (ηX / sigmaMax) • (res * Z.2),
       Z.2 - (ηY / sigmaMax) • (resᵀ * Z.1)) := by
  rfl

/-- `t`-th iterate of two-stepsize matrix sensing gradient descent. -/
noncomputable def sensingTwoStepGDIter (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    (y : Fin m → ℝ) (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax ηX ηY : ℝ) : ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => (X₀, Y₀)
  | t + 1 =>
    sensingTwoStepGDStep A y sigmaMax ηX ηY (sensingTwoStepGDIter A y X₀ Y₀ sigmaMax ηX ηY t)

/-- Base case of `sensingTwoStepGDIter`. -/
@[simp]
theorem sensingTwoStepGDIter_zero (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax ηX ηY : ℝ) :
    sensingTwoStepGDIter A y X₀ Y₀ sigmaMax ηX ηY 0 = (X₀, Y₀) := by
  rfl

/-- Recursive step of `sensingTwoStepGDIter`. -/
@[simp]
theorem sensingTwoStepGDIter_succ (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax ηX ηY : ℝ) (t : ℕ) :
    sensingTwoStepGDIter A y X₀ Y₀ sigmaMax ηX ηY (t + 1) =
      sensingTwoStepGDStep A y sigmaMax ηX ηY
        (sensingTwoStepGDIter A y X₀ Y₀ sigmaMax ηX ηY t) := by
  rfl

/-- Equal step sizes `ηX = ηY = η` recover `sensingNormGDIter`. -/
theorem sensingTwoStepGDIter_eq_sensingNormGDIter (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    (y : Fin m → ℝ) (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) (t : ℕ) :
    sensingTwoStepGDIter A y X₀ Y₀ sigmaMax η η t =
      sensingNormGDIter A y X₀ Y₀ sigmaMax η t := by
  induction t with
  | zero => rw [sensingTwoStepGDIter_zero, sensingNormGDIter_zero]
  | succ t ih =>
    rw [sensingTwoStepGDIter_succ, sensingNormGDIter_succ, ih, sensingTwoStepGDStep_def,
      sensingNormGDStep_def]

/-- Choosing `ηX = η * sigmaMax / ‖Y₀‖₂²` and `ηY = η * sigmaMax / ‖X₀‖₂²` recovers
`sensingGDIter` whenever `sigmaMax ≠ 0`. -/
theorem sensingTwoStepGDIter_eq_sensingGDIter (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    (y : Fin m → ℝ) (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    {sigmaMax : ℝ} (hσ : sigmaMax ≠ 0) (η : ℝ) (t : ℕ) :
    sensingTwoStepGDIter A y X₀ Y₀ sigmaMax
        (η * sigmaMax / Matrix.spectralNorm Y₀ ^ 2)
        (η * sigmaMax / Matrix.spectralNorm X₀ ^ 2) t =
      sensingGDIter A y X₀ Y₀ η t := by
  have h1 : η * sigmaMax / Matrix.spectralNorm Y₀ ^ 2 / sigmaMax =
      η / Matrix.spectralNorm Y₀ ^ 2 := by
    rw [div_div, mul_comm (Matrix.spectralNorm Y₀ ^ 2) sigmaMax, ← div_div,
      mul_div_cancel_right₀ η hσ]
  have h2 : η * sigmaMax / Matrix.spectralNorm X₀ ^ 2 / sigmaMax =
      η / Matrix.spectralNorm X₀ ^ 2 := by
    rw [div_div, mul_comm (Matrix.spectralNorm X₀ ^ 2) sigmaMax, ← div_div,
      mul_div_cancel_right₀ η hσ]
  induction t with
  | zero => rw [sensingTwoStepGDIter_zero, sensingGDIter_zero]
  | succ t ih =>
    rw [sensingTwoStepGDIter_succ, sensingGDIter_succ, ih, sensingTwoStepGDStep_def,
      sensingGDStep_def, h1, h2]

end TwoStepsizeAlgorithm

section RIPHelpers

private lemma mul_toEuclideanLin {l k p : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma spectralNorm_one_le {r : ℕ} :
    Matrix.spectralNorm (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]
  intro x; rw [one_toEuclideanLin, one_mul]

private lemma isMatrixRIP_transpose {m n₁ n₂ r : ℕ} {δ : ℝ}
    {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ} (hRIP : Matrix.IsMatrixRIP A r δ) :
    Matrix.IsMatrixRIP (fun i ↦ (A i)ᵀ) r δ := by
  refine ⟨hRIP.delta_nonneg, fun M hM ↦ ?_⟩
  have hop : Matrix.matrixRIPOp (fun i ↦ (A i)ᵀ) M = Matrix.matrixRIPOp A Mᵀ := by
    ext i
    rw [Matrix.matrixRIPOp_apply, Matrix.matrixRIPOp_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    simp [Matrix.transpose_apply]
  rw [hop, ← frobenius_norm_transpose M]
  exact hRIP.2 Mᵀ (by simpa [Matrix.rank_transpose] using hM)

private lemma matrixRIPAdjoint_sub {ι n₁ n₂ : Type*} [Fintype ι]
    (A : ι → Matrix n₁ n₂ ℝ) (y₁ y₂ : ι → ℝ) :
    Matrix.matrixRIPAdjoint A (y₁ - y₂) =
      Matrix.matrixRIPAdjoint A y₁ - Matrix.matrixRIPAdjoint A y₂ := by
  rw [sub_eq_add_neg, Matrix.matrixRIPAdjoint_add,
    show -y₂ = (-1 : ℝ) • y₂ by ext i; simp,
    Matrix.matrixRIPAdjoint_smul, neg_one_smul, sub_eq_add_neg]

private lemma matrixRIPAdjoint_transpose {m n₁ n₂ : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    Matrix.matrixRIPAdjoint (fun i ↦ (A i)ᵀ) y = (Matrix.matrixRIPAdjoint A y)ᵀ := by
  simp only [Matrix.matrixRIPAdjoint_def, Matrix.transpose_sum, Matrix.transpose_smul]

private lemma matrixRIPOp_transpose {m n₁ n₂ : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.matrixRIPOp (fun i ↦ (A i)ᵀ) Mᵀ = Matrix.matrixRIPOp A M := by
  ext i
  rw [Matrix.matrixRIPOp_apply, Matrix.matrixRIPOp_apply,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  simp [Matrix.transpose_apply]

private lemma spectralNorm_inv_le_of_sub_one_le {r : ℕ} {Λ : Matrix (Fin r) (Fin r) ℝ}
    (hΛ_det : Λ.det ≠ 0) (hΛ_180 : Matrix.spectralNorm (Λ - 1) ≤ 1 / 180) :
    Matrix.spectralNorm Λ⁻¹ ≤ 180 / 179 := by
  have hmul_inv : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ_det)
  have key : ∀ (w v : EuclideanSpace ℝ (Fin r)),
      Λ.toEuclideanLin v = w → ‖v‖ ≤ (180 / 179 : ℝ) * ‖w‖ := by
    intro w v hΛv
    have hv_eq : v = w - (Λ - 1).toEuclideanLin v := by
      rw [map_sub, LinearMap.sub_apply, hΛv, one_toEuclideanLin, sub_sub_cancel]
    have hnorm_diff : ‖(Λ - 1).toEuclideanLin v‖ ≤ (1 / 180 : ℝ) * ‖v‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (Λ - 1) v).trans
        (mul_le_mul_of_nonneg_right hΛ_180 (norm_nonneg _))
    have htri : ‖v‖ ≤ ‖w‖ + ‖(Λ - 1).toEuclideanLin v‖ := by
      conv_lhs => rw [hv_eq]
      exact norm_sub_le _ _
    have hv_le : ‖v‖ ≤ ‖w‖ + (1 / 180 : ℝ) * ‖v‖ :=
      htri.trans (add_le_add le_rfl hnorm_diff)
    linarith only [hv_le]
  rw [Matrix.spectralNorm_le_iff (by norm_num)]
  intro w
  exact key w (Λ⁻¹.toEuclideanLin w) (by rw [← mul_toEuclideanLin, hmul_inv, one_toEuclideanLin])

private lemma gram_near_identity_bounds {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ)
    (Rhat : Matrix.orthogonalGroup (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : ‖Q - (Rhat : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 / (400 * Real.sqrt κ)) :
    Q.det ≠ 0 ∧ (1 / 2 : ℝ) ≤ Q.singularValue (r - 1) ∧ Matrix.spectralNorm Q ≤ 3 / 2 ∧
      Matrix.spectralNorm (Qᵀ * Q - 1) ≤ 1 / (180 * Real.sqrt κ) ∧
      Matrix.spectralNorm (Qᵀ * Q) ≤ 2 ∧
      Matrix.spectralNorm ((Qᵀ * Q)⁻¹) ≤ 2 ∧
      Matrix.spectralNorm ((Qᵀ * Q)⁻¹ - 1) ≤ 1 / (180 * Real.sqrt κ) := by
  set R₀ : Matrix (Fin r) (Fin r) ℝ := (Rhat : Matrix (Fin r) (Fin r) ℝ)
  set Δ : Matrix (Fin r) (Fin r) ℝ := Q - R₀
  set Λ : Matrix (Fin r) (Fin r) ℝ := Qᵀ * Q
  have hsqrtκ : 1 ≤ Real.sqrt κ := by simpa using Real.sqrt_le_sqrt hκ
  have hsqrtκ_pos : 0 < Real.sqrt κ := by positivity
  have hΔ_spec : Matrix.spectralNorm Δ ≤ 1 / (400 * Real.sqrt κ) :=
    (Matrix.spectralNorm_le_frobenius_norm Δ).trans hQ
  have hΔ_400 : Matrix.spectralNorm Δ ≤ 1 / 400 :=
    hΔ_spec.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hR_sv : 1 ≤ R₀.singularValue (r - 1) := one_le_orthogonal_singularValue_min hr Rhat
  have hR_spec : Matrix.spectralNorm R₀ ≤ 1 := orthogonal_spectralNorm_le_one Rhat
  have hQ_sv : (1 / 2 : ℝ) ≤ Q.singularValue (r - 1) := by
    have hweyl := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Q R₀ (r - 1))).2
    linarith only [hweyl, hΔ_400, hR_sv]
  have hQ_det : Q.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    have hQw : Q.toEuclideanLin w = 0 := by ext i; exact congrFun hv0 i
    have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply hr Q w
    rw [hQw, norm_zero] at hlow
    have hpos : 0 < Q.singularValue (r - 1) * ‖w‖ :=
      mul_pos (by linarith only [hQ_sv]) (norm_pos_iff.mpr hw_ne)
    linarith only [hlow, hpos]
  have hQ_spec : Matrix.spectralNorm Q ≤ 3 / 2 := by
    rw [show Q = R₀ + Δ by simp [Δ]]
    exact (Matrix.spectralNorm_add_le R₀ Δ).trans (by linarith only [hR_spec, hΔ_400])
  have hΛ_det : Λ.det ≠ 0 := by
    rw [show Λ = Qᵀ * Q from rfl, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hQ_det hQ_det
  have hΛ_tight : Matrix.spectralNorm (Λ - 1) ≤ (801 / 160000 : ℝ) / Real.sqrt κ := by
    have hsplit : Λ - 1 = R₀ᵀ * Δ + Δᵀ * R₀ + Δᵀ * Δ := by
      have hQeq : Q = R₀ + Δ := by simp [Δ]
      calc
        Λ - 1 = (R₀ + Δ)ᵀ * (R₀ + Δ) - 1 := by rw [← hQeq]
        _ = R₀ᵀ * R₀ + R₀ᵀ * Δ + Δᵀ * R₀ + Δᵀ * Δ - 1 := by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
        _ = R₀ᵀ * Δ + Δᵀ * R₀ + Δᵀ * Δ := by
          rw [orthogonal_transpose_mul_self Rhat]; abel
    have h1 : Matrix.spectralNorm (R₀ᵀ * Δ) ≤ Matrix.spectralNorm Δ := by
      have hm := Matrix.spectralNorm_mul_le R₀ᵀ Δ
      rw [Matrix.spectralNorm_transpose] at hm
      exact hm.trans (mul_le_of_le_one_left (Matrix.spectralNorm_nonneg _) hR_spec)
    have h2 : Matrix.spectralNorm (Δᵀ * R₀) ≤ Matrix.spectralNorm Δ := by
      have hm := Matrix.spectralNorm_mul_le Δᵀ R₀
      rw [Matrix.spectralNorm_transpose] at hm
      exact hm.trans (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hR_spec)
    have h3 : Matrix.spectralNorm (Δᵀ * Δ) ≤ Matrix.spectralNorm Δ ^ 2 := by
      rw [Matrix.spectralNorm_transpose_mul_self]
    have hsum : Matrix.spectralNorm (Λ - 1) ≤
        2 * Matrix.spectralNorm Δ + Matrix.spectralNorm Δ ^ 2 := by
      rw [hsplit]
      exact (Matrix.spectralNorm_add_le _ _).trans
        (add_le_add ((Matrix.spectralNorm_add_le _ _).trans (by linarith only [h1, h2])) h3)
    have hquad : 2 * Matrix.spectralNorm Δ + Matrix.spectralNorm Δ ^ 2 ≤
        (801 / 400 : ℝ) * Matrix.spectralNorm Δ := by
      nlinarith only [Matrix.spectralNorm_nonneg Δ, hΔ_400]
    have hu := mul_le_mul_of_nonneg_left hΔ_spec (by norm_num : (0 : ℝ) ≤ 801 / 400)
    have heq : (801 / 400 : ℝ) * (1 / (400 * Real.sqrt κ)) =
        (801 / 160000 : ℝ) / Real.sqrt κ := by ring
    linarith only [hsum, hquad, hu, heq]
  have hΛ_diff : Matrix.spectralNorm (Λ - 1) ≤ 1 / (180 * Real.sqrt κ) := by
    refine hΛ_tight.trans ?_
    rw [show 1 / (180 * Real.sqrt κ) = (1 / 180 : ℝ) / Real.sqrt κ by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsqrtκ_pos.le
  have hΛ_180 : Matrix.spectralNorm (Λ - 1) ≤ 1 / 180 :=
    hΛ_diff.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith only [hsqrtκ]))
  have hΛ_norm : Matrix.spectralNorm Λ ≤ 2 := by
    rw [show Λ = 1 + (Λ - 1) by abel]
    exact (Matrix.spectralNorm_add_le 1 (Λ - 1)).trans
      (by linarith only [spectralNorm_one_le (r := r), hΛ_180])
  have hΛinv_norm : Matrix.spectralNorm Λ⁻¹ ≤ 180 / 179 :=
    spectralNorm_inv_le_of_sub_one_le hΛ_det hΛ_180
  have hΛinv_diff : Matrix.spectralNorm (Λ⁻¹ - 1) ≤ 1 / (180 * Real.sqrt κ) := by
    have hsplit : Λ⁻¹ - 1 = -(Λ⁻¹ * (Λ - 1)) := by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul Λ (isUnit_iff_ne_zero.mpr hΛ_det),
        Matrix.mul_one, neg_sub]
    rw [hsplit, Matrix.spectralNorm_neg]
    have hmul := (Matrix.spectralNorm_mul_le Λ⁻¹ (Λ - 1)).trans
      (mul_le_mul hΛinv_norm hΛ_tight (Matrix.spectralNorm_nonneg _) (by norm_num))
    refine hmul.trans ?_
    rw [show (180 / 179 : ℝ) * ((801 / 160000 : ℝ) / Real.sqrt κ) =
        (180 / 179 * (801 / 160000) : ℝ) / Real.sqrt κ by ring,
      show 1 / (180 * Real.sqrt κ) = (1 / 180 : ℝ) / Real.sqrt κ by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hsqrtκ_pos.le
  exact ⟨hQ_det, hQ_sv, hQ_spec, hΛ_diff, hΛ_norm, hΛinv_norm.trans (by norm_num), hΛinv_diff⟩

private lemma factor_perturbation_bounds {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) {Xtilde : Matrix (Fin n₁) (Fin r) ℝ}
    {Ytilde : Matrix (Fin n₂) (Fin r) ℝ} {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100)
    (hclose : ‖Xtilde - gt.Xstar‖ ^ 2 + ‖Ytilde - gt.Ystar‖ ^ 2 ≤
      (c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) ^ 2) :
    ‖Xtilde - gt.Xstar‖ ≤ c₀ * Real.sqrt (gt.sigmaMin hr) ∧
      ‖Ytilde - gt.Ystar‖ ≤ c₀ * Real.sqrt (gt.sigmaMin hr) ∧
      Matrix.spectralNorm (Xtilde - gt.Xstar) ≤ Matrix.spectralNorm gt.Xstar / 4 ∧
      Matrix.spectralNorm (Ytilde - gt.Ystar) ≤ Matrix.spectralNorm gt.Ystar / 4 ∧
      Matrix.spectralNorm Xtilde ≤ 2 * Real.sqrt (gt.sigmaMax hr) ∧
      Matrix.spectralNorm Ytilde ≤ 2 * Real.sqrt (gt.sigmaMax hr) ∧
      gt.sigmaMin hr / 2 ≤ Xtilde.singularValue (r - 1) ^ 2 ∧
      gt.sigmaMin hr / 2 ≤ Ytilde.singularValue (r - 1) ^ 2 := by
  have hσmin_pos := gt.sigmaMin_pos hr
  have hκ_pos := gt.kappa_pos hr
  have hrpow_le : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (gt.one_le_kappa hr) (by norm_num)
  have hbound : c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) ≤
      c₀ * Real.sqrt (gt.sigmaMin hr) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hrpow_le, hc₀_pos]) (Real.sqrt_nonneg _)
  have hbound_sq : (c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) ^ 2 ≤
      (c₀ * Real.sqrt (gt.sigmaMin hr)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hκ_pos.le _))
      (Real.sqrt_nonneg _)) hbound 2
  have hEx : ‖Xtilde - gt.Xstar‖ ≤ c₀ * Real.sqrt (gt.sigmaMin hr) :=
    le_of_sq_le_sq (by linarith only [hclose, hbound_sq, sq_nonneg ‖Ytilde - gt.Ystar‖])
      (by positivity)
  have hEy : ‖Ytilde - gt.Ystar‖ ≤ c₀ * Real.sqrt (gt.sigmaMin hr) :=
    le_of_sq_le_sq (by linarith only [hclose, hbound_sq, sq_nonneg ‖Xtilde - gt.Xstar‖])
      (by positivity)
  have hsqrt_le : Real.sqrt (gt.sigmaMin hr) ≤ Real.sqrt (gt.sigmaMax hr) :=
    Real.sqrt_le_sqrt (gt.sigmaMin_le_sigmaMax hr)
  have hEx_spec : Matrix.spectralNorm (Xtilde - gt.Xstar) ≤ Matrix.spectralNorm gt.Xstar / 4 := by
    rw [gt.xstar_spectralNorm hr]
    refine (Matrix.spectralNorm_le_frobenius_norm _).trans (hEx.trans ?_)
    have h1 := mul_le_mul hc₀_le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
    linarith only [h1, Real.sqrt_nonneg (gt.sigmaMax hr)]
  have hEy_spec : Matrix.spectralNorm (Ytilde - gt.Ystar) ≤ Matrix.spectralNorm gt.Ystar / 4 := by
    rw [gt.ystar_spectralNorm hr]
    refine (Matrix.spectralNorm_le_frobenius_norm _).trans (hEy.trans ?_)
    have h1 := mul_le_mul hc₀_le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
    linarith only [h1, Real.sqrt_nonneg (gt.sigmaMax hr)]
  have hX_spec : Matrix.spectralNorm Xtilde ≤ 2 * Real.sqrt (gt.sigmaMax hr) := by
    rw [show Xtilde = gt.Xstar + (Xtilde - gt.Xstar) by abel]
    have hadd := Matrix.spectralNorm_add_le gt.Xstar (Xtilde - gt.Xstar)
    rw [gt.xstar_spectralNorm hr] at hadd hEx_spec
    linarith only [hadd, hEx_spec, Real.sqrt_nonneg (gt.sigmaMax hr)]
  have hY_spec : Matrix.spectralNorm Ytilde ≤ 2 * Real.sqrt (gt.sigmaMax hr) := by
    rw [show Ytilde = gt.Ystar + (Ytilde - gt.Ystar) by abel]
    have hadd := Matrix.spectralNorm_add_le gt.Ystar (Ytilde - gt.Ystar)
    rw [gt.ystar_spectralNorm hr] at hadd hEy_spec
    linarith only [hadd, hEy_spec, Real.sqrt_nonneg (gt.sigmaMax hr)]
  have hX_sv : gt.sigmaMin hr / 2 ≤ Xtilde.singularValue (r - 1) ^ 2 := by
    have hweyl :=
      (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le_frobenius_norm Xtilde gt.Xstar (r - 1))).2
    rw [gt.xstar_singularValue_min hr] at hweyl
    have hsmall := hEx.trans (mul_le_mul_of_nonneg_right hc₀_le (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (by positivity) (by linarith only [hweyl, hsmall] :
      (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMin hr) ≤ Xtilde.singularValue (r - 1)) 2
    rw [mul_pow, Real.sq_sqrt hσmin_pos.le] at hsq
    linarith only [hsq, hσmin_pos]
  have hY_sv : gt.sigmaMin hr / 2 ≤ Ytilde.singularValue (r - 1) ^ 2 := by
    have hweyl :=
      (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le_frobenius_norm Ytilde gt.Ystar (r - 1))).2
    rw [gt.ystar_singularValue_min hr] at hweyl
    have hsmall := hEy.trans (mul_le_mul_of_nonneg_right hc₀_le (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (by positivity) (by linarith only [hweyl, hsmall] :
      (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMin hr) ≤ Ytilde.singularValue (r - 1)) 2
    rw [mul_pow, Real.sq_sqrt hσmin_pos.le] at hsq
    linarith only [hsq, hσmin_pos]
  exact ⟨hEx, hEy, hEx_spec, hEy_spec, hX_spec, hY_spec, hX_sv, hY_sv⟩

private lemma rip_gamma_left_bound {m n₁ n₂ r : ℕ}
    {Xtilde Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Ytilde Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ} {δ σmin σmax κ : ℝ}
    (hσmin : 0 < σmin) (hσmax : 0 < σmax) (hκ : 1 ≤ κ) (hκ_eq : σmax = κ * σmin)
    (hYstar_spec : Matrix.spectralNorm Ystar = Real.sqrt σmax)
    (halign : Matrix.IsOptimalAlignment Xtilde Xstar Ytilde Ystar 1)
    (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ : δ ≤ 1 / 1000)
    {Λ : Matrix (Fin r) (Fin r) ℝ}
    (hΛ_diff : Matrix.spectralNorm (Λ - 1) ≤ 1 / (180 * Real.sqrt κ))
    (hY_spec : Matrix.spectralNorm Ytilde ≤ 2 * Real.sqrt σmax)
    (hEx_norm : ‖Xtilde - Xstar‖ ≤ (1 / 100 : ℝ) * Real.sqrt σmin)
    (hEy_norm : ‖Ytilde - Ystar‖ ≤ (1 / 100 : ℝ) * Real.sqrt σmin)
    (hEy_spec : Matrix.spectralNorm (Ytilde - Ystar) ≤ Matrix.spectralNorm Ystar / 4) :
    (99 / 100 : ℝ) * ‖(Xtilde - Xstar) * Ytildeᵀ‖ ^ 2 -
        (1 / 100 : ℝ) * ‖Xtilde * (Ytilde - Ystar)ᵀ‖ ^ 2 -
        (1 / 50 : ℝ) * σmin * ‖Xtilde - Xstar‖ ^ 2 ≤
      ⟪Xtilde - Xstar,
        Matrix.matrixRIPAdjoint A
          (Matrix.matrixRIPOp A (Xtilde * Ytildeᵀ - Xstar * Ystarᵀ)) * (Ytilde * Λ)⟫_ℝ := by
  set Ex := Xtilde - Xstar
  set Ey := Ytilde - Ystar
  set Merr := Xtilde * Ytildeᵀ - Xstar * Ystarᵀ
  set res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A Merr)
  set B₁ := ‖Ex * Ytildeᵀ‖
  set B₂ := ‖Xtilde * Eyᵀ‖
  set D₁ := ‖Ex‖
  set D₂ := ‖Ey‖
  set x := Real.sqrt σmin * D₁
  have hsqrt_prod : Real.sqrt σmax = Real.sqrt κ * Real.sqrt σmin := by
    rw [hκ_eq, Real.sqrt_mul (by linarith only [hκ])]
  have hsqrtκ_pos : 0 < Real.sqrt κ := by positivity
  have hsplit_inner : ⟪Ex, res * (Ytilde * Λ)⟫_ℝ =
      ⟪Ex, Merr * Ytilde⟫_ℝ + ⟪Ex, Merr * Ytilde * (Λ - 1)⟫_ℝ +
        ⟪Ex, (res - Merr) * (Ytilde * Λ)⟫_ℝ := by
    have h2 : Merr * (Ytilde * Λ) = Merr * Ytilde + Merr * Ytilde * (Λ - 1) := by
      rw [Matrix.mul_assoc Merr Ytilde (Λ - 1), ← Matrix.mul_add Merr Ytilde (Ytilde * (Λ - 1)),
        ← Matrix.mul_one Ytilde, Matrix.mul_assoc Ytilde 1 (Λ - 1), Matrix.one_mul,
        ← Matrix.mul_add Ytilde 1 (Λ - 1)]
      simp
    have h1 : res * (Ytilde * Λ) =
        Merr * Ytilde + Merr * Ytilde * (Λ - 1) + (res - Merr) * (Ytilde * Λ) := by
      calc
        res * (Ytilde * Λ) = Merr * (Ytilde * Λ) + (res - Merr) * (Ytilde * Λ) := by
          rw [← Matrix.add_mul, add_sub_cancel]
        _ = Merr * Ytilde + Merr * Ytilde * (Λ - 1) + (res - Merr) * (Ytilde * Λ) := by rw [h2]
    rw [h1, inner_add_right, inner_add_right]
  have hBY_eq : ‖Ytilde * Exᵀ‖ = B₁ := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hx_sq : x ^ 2 = σmin * D₁ ^ 2 := by
    rw [show x = Real.sqrt σmin * D₁ from rfl, mul_pow, Real.sq_sqrt hσmin.le]
  have hterm1 : B₁ ^ 2 - (1 / 40000 : ℝ) * x ^ 2 ≤ ⟪Ex, Merr * Ytilde⟫_ℝ := by
    have hgd := gradient_dominance_left halign
    rw [hBY_eq] at hgd
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hEx_norm 2
    rw [mul_pow, Real.sq_sqrt hσmin.le] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg D₁)
    nlinarith only [hgd, h4, hx_sq]
  have hMerr_Y : ‖Merr * Ytilde‖ ≤ (3 / 2 : ℝ) * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by
    have hsm := smoothness_left (X := Xtilde) (Xstar := Xstar) hEy_spec
    rwa [hYstar_spec] at hsm
  have hD₁D₂ : D₁ * D₂ ≤ (1 / 100 : ℝ) * x := by
    have h := mul_le_mul_of_nonneg_left hEy_norm (norm_nonneg Ex)
    linarith only [h, show D₁ * ((1 / 100 : ℝ) * Real.sqrt σmin) = (1 / 100 : ℝ) * x by ring]
  have hterm2 : |⟪Ex, Merr * Ytilde * (Λ - 1)⟫_ℝ| ≤
      (1 / 200 : ℝ) * B₁ ^ 2 + (1 / 200 : ℝ) * B₂ ^ 2 + (1 / 100 : ℝ) * x ^ 2 := by
    have h1 : |⟪Ex, Merr * Ytilde * (Λ - 1)⟫_ℝ| ≤
        D₁ * ‖Merr * Ytilde‖ * Matrix.spectralNorm (Λ - 1) :=
      (abs_real_inner_le_norm Ex _).trans
        (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _)
          (norm_nonneg _)) |>.trans_eq (by ring)
    have h2 : Real.sqrt σmax * Matrix.spectralNorm (Λ - 1) ≤ (1 / 180 : ℝ) * Real.sqrt σmin := by
      refine (mul_le_mul_of_nonneg_left hΛ_diff (Real.sqrt_nonneg _)).trans_eq ?_
      rw [hsqrt_prod]; field_simp [hsqrtκ_pos.ne']
    have h3 : ‖Merr * Ytilde‖ * Matrix.spectralNorm (Λ - 1) ≤
        (1 / 120 : ℝ) * Real.sqrt σmin * (B₁ + B₂ + D₁ * D₂) := by
      have h3a := mul_le_mul_of_nonneg_right hMerr_Y (Matrix.spectralNorm_nonneg (Λ - 1))
      have h3b := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (3 / 2 : ℝ) * (B₁ + B₂ + D₁ * D₂))
      linarith only [h3a, h3b, show (3 / 2 : ℝ) * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) *
          Matrix.spectralNorm (Λ - 1) =
        (3 / 2 : ℝ) * (B₁ + B₂ + D₁ * D₂) * (Real.sqrt σmax * Matrix.spectralNorm (Λ - 1)) by ring,
        show (3 / 2 : ℝ) * (B₁ + B₂ + D₁ * D₂) * ((1 / 180 : ℝ) * Real.sqrt σmin) =
          (1 / 120 : ℝ) * Real.sqrt σmin * (B₁ + B₂ + D₁ * D₂) by ring]
    have h4a := mul_le_mul_of_nonneg_left h3 (norm_nonneg Ex)
    have h4b : (1 / 120 : ℝ) * x * (B₁ + B₂ + D₁ * D₂) ≤
        (1 / 120 : ℝ) * x * (B₁ + B₂ + x / 100) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD₁D₂]) (by positivity)
    have h5 : (1 / 120 : ℝ) * x * (B₁ + B₂ + x / 100) ≤
        (1 / 200 : ℝ) * B₁ ^ 2 + (1 / 200 : ℝ) * B₂ ^ 2 + (1 / 100 : ℝ) * x ^ 2 :=
      by nlinarith only [sq_nonneg (B₁ / 10 - x / 12), sq_nonneg (B₂ / 10 - x / 12)]
    linarith only [h1, h4a, h4b, h5,
      show D₁ * ((1 / 120 : ℝ) * Real.sqrt σmin * (B₁ + B₂ + D₁ * D₂)) =
        (1 / 120 : ℝ) * x * (B₁ + B₂ + D₁ * D₂) by ring]
  set M₁ₐ := Ex * Ytildeᵀ
  set M₁ᵦ := Xtilde * Eyᵀ
  set M₁c := Ex * Eyᵀ
  have hM_split : Merr = M₁ₐ + M₁ᵦ - M₁c := by
    simp only [Merr, M₁ₐ, M₁ᵦ, M₁c, Ex, Ey, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have hM₁ₐ_rk : M₁ₐ.rank ≤ r :=
    (Matrix.rank_mul_le_left Ex Ytildeᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Ex)
  have hM₁ᵦ_rk : M₁ᵦ.rank ≤ r :=
    (Matrix.rank_mul_le_left Xtilde Eyᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Xtilde)
  have hM₁c_rk : M₁c.rank ≤ r :=
    (Matrix.rank_mul_le_left Ex Eyᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Ex)
  have hterm3 : |⟪Ex, (res - Merr) * (Ytilde * Λ)⟫_ℝ| ≤
      (5 / 2000 : ℝ) * B₁ ^ 2 + (3 / 2000 : ℝ) * B₂ ^ 2 + (1 / 2000 : ℝ) * x ^ 2 := by
    set M₂ := Ex * (Ytilde * Λ)ᵀ
    have hM₂_rk : M₂.rank ≤ r :=
      (Matrix.rank_mul_le_left Ex (Ytilde * Λ)ᵀ).trans
        (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Ex)
    have htr : ⟪Ex, (res - Merr) * (Ytilde * Λ)⟫_ℝ = ((res - Merr) * M₂ᵀ).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      have hconj : Exᴴ = Exᵀ := by ext i j; simp
      rw [hconj, Matrix.trace_mul_comm]
      simp only [M₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hres_split : res - Merr =
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) +
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) -
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) := by
      dsimp only [res]
      rw [hM_split, Matrix.matrixRIPOp_sub, Matrix.matrixRIPOp_add,
        matrixRIPAdjoint_sub, Matrix.matrixRIPAdjoint_add]
      abel
    have htr_split : ((res - Merr) * M₂ᵀ).trace =
        ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) * M₂ᵀ).trace +
        ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) * M₂ᵀ).trace -
        ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) * M₂ᵀ).trace := by
      rw [hres_split, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]
    have hM₂_norm : ‖M₂‖ ≤ B₁ + x / 90 := by
      rw [← frobenius_norm_transpose]
      have hT : M₂ᵀ = Ytilde * Exᵀ + Ytilde * (Λ - 1) * Exᵀ := by
        calc
          M₂ᵀ = Ytilde * Λ * Exᵀ := by
            simp only [M₂, Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = Ytilde * (1 + (Λ - 1)) * Exᵀ := by rw [add_sub_cancel]
          _ = Ytilde * Exᵀ + Ytilde * (Λ - 1) * Exᵀ := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      rw [hT]
      refine (norm_add_le _ _).trans (add_le_add (by rw [hBY_eq]) ?_)
      have hm1 := (Matrix.frobenius_norm_mul_le_spectralNorm_mul (Ytilde * (Λ - 1)) Exᵀ).trans
        (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le Ytilde (Λ - 1)) (norm_nonneg _))
      rw [frobenius_norm_transpose] at hm1
      have hspec_prod : Matrix.spectralNorm Ytilde * Matrix.spectralNorm (Λ - 1) ≤
          (1 / 90 : ℝ) * Real.sqrt σmin := by
        refine (mul_le_mul hY_spec hΛ_diff (Matrix.spectralNorm_nonneg _)
          (by positivity)).trans_eq ?_
        rw [hsqrt_prod]; field_simp [hsqrtκ_pos.ne']; ring
      exact hm1.trans ((mul_le_mul_of_nonneg_right hspec_prod (norm_nonneg _)).trans_eq (by ring))
    have hM₁c_norm : ‖M₁c‖ ≤ x / 100 :=
      (by simpa [M₁c, frobenius_norm_transpose] using frobenius_norm_mul_le_mul Ex Eyᵀ :
        ‖M₁c‖ ≤ D₁ * D₂).trans (by linarith only [hD₁D₂])
    have ha := hRIP.abs_trace_sub_le hM₁ₐ_rk hM₂_rk
    have hb := hRIP.abs_trace_sub_le hM₁ᵦ_rk hM₂_rk
    have hc := hRIP.abs_trace_sub_le hM₁c_rk hM₂_rk
    have htri : |⟪Ex, (res - Merr) * (Ytilde * Λ)⟫_ℝ| ≤ δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) * ‖M₂‖ := by
      rw [htr, htr_split]
      calc
        |((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) * M₂ᵀ).trace +
            ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) * M₂ᵀ).trace -
            ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) * M₂ᵀ).trace|
            ≤ |((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) * M₂ᵀ).trace +
                ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) * M₂ᵀ).trace| +
              |((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) * M₂ᵀ).trace| :=
          abs_sub _ _
        _ ≤ δ * ‖M₁ₐ‖ * ‖M₂‖ + δ * ‖M₁ᵦ‖ * ‖M₂‖ + δ * ‖M₁c‖ * ‖M₂‖ :=
          add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc
        _ = δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) * ‖M₂‖ := by ring
    have hsum_le : δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) * ‖M₂‖ ≤
        (1 / 1000 : ℝ) * (B₁ + B₂ + x / 100) * (B₁ + x / 90) := by
      have h1 : δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) ≤ (1 / 1000 : ℝ) * (B₁ + B₂ + x / 100) :=
        mul_le_mul hδ (by linarith only [hM₁c_norm]) (by positivity) (by norm_num)
      exact mul_le_mul h1 hM₂_norm (norm_nonneg _) (by positivity)
    have hquad : (B₁ + B₂ + x / 100) * (B₁ + x / 90) ≤
        (5 / 2 : ℝ) * B₁ ^ 2 + (3 / 2 : ℝ) * B₂ ^ 2 + (1 / 2 : ℝ) * x ^ 2 := by
      nlinarith only [sq_nonneg (B₁ - B₂), sq_nonneg (B₁ - x), sq_nonneg (B₂ - x)]
    linarith only [htri, hsum_le, hquad]
  have habs2 := (abs_le.mp hterm2).1
  have habs3 := (abs_le.mp hterm3).1
  rw [hsplit_inner]
  have hfinal : (99 / 100 : ℝ) * B₁ ^ 2 - (1 / 100 : ℝ) * B₂ ^ 2 - (1 / 50 : ℝ) * x ^ 2 ≤
      ⟪Ex, Merr * Ytilde⟫_ℝ + ⟪Ex, Merr * Ytilde * (Λ - 1)⟫_ℝ +
        ⟪Ex, (res - Merr) * (Ytilde * Λ)⟫_ℝ := by
    linarith only [hterm1, habs2, habs3, sq_nonneg B₁, sq_nonneg B₂, sq_nonneg x]
  rwa [hx_sq, ← mul_assoc ((1 / 50 : ℝ)) σmin (D₁ ^ 2)] at hfinal

private lemma rip_beta_left_bound {m n₁ n₂ r : ℕ}
    {Xtilde Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Ytilde Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ} {δ σmax : ℝ} (hσmax : 0 < σmax)
    (hYstar_spec : Matrix.spectralNorm Ystar = Real.sqrt σmax)
    (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ : δ ≤ 1 / 1000)
    {Λ : Matrix (Fin r) (Fin r) ℝ} (hΛ_norm : Matrix.spectralNorm Λ ≤ 2)
    (hY_spec : Matrix.spectralNorm Ytilde ≤ 2 * Real.sqrt σmax)
    (hEy_spec : Matrix.spectralNorm (Ytilde - Ystar) ≤ Matrix.spectralNorm Ystar / 4) :
    ‖Matrix.matrixRIPAdjoint A
        (Matrix.matrixRIPOp A (Xtilde * Ytildeᵀ - Xstar * Ystarᵀ)) * (Ytilde * Λ)‖ ^ 2 ≤
      48 * σmax * (‖(Xtilde - Xstar) * Ytildeᵀ‖ ^ 2 + ‖Xtilde * (Ytilde - Ystar)ᵀ‖ ^ 2 +
        ‖Xtilde - Xstar‖ ^ 2 * ‖Ytilde - Ystar‖ ^ 2) := by
  set Ex := Xtilde - Xstar
  set Ey := Ytilde - Ystar
  set Merr := Xtilde * Ytildeᵀ - Xstar * Ystarᵀ
  set res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A Merr)
  set B₁ := ‖Ex * Ytildeᵀ‖
  set B₂ := ‖Xtilde * Eyᵀ‖
  set D₁ := ‖Ex‖
  set D₂ := ‖Ey‖
  set M₁ₐ := Ex * Ytildeᵀ
  set M₁ᵦ := Xtilde * Eyᵀ
  set M₁c := Ex * Eyᵀ
  have hM_split : Merr = M₁ₐ + M₁ᵦ - M₁c := by
    simp only [Merr, M₁ₐ, M₁ᵦ, M₁c, Ex, Ey, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have hM₁ₐ_rk : M₁ₐ.rank ≤ r :=
    (Matrix.rank_mul_le_left Ex Ytildeᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Ex)
  have hM₁ᵦ_rk : M₁ᵦ.rank ≤ r :=
    (Matrix.rank_mul_le_left Xtilde Eyᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Xtilde)
  have hM₁c_rk : M₁c.rank ≤ r :=
    (Matrix.rank_mul_le_left Ex Eyᵀ).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width Ex)
  have hMerr_Y : ‖Merr * Ytilde‖ ≤ (3 / 2 : ℝ) * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by
    have hsm := smoothness_left (X := Xtilde) (Xstar := Xstar) hEy_spec
    rwa [hYstar_spec] at hsm
  have h1 : ‖Merr * (Ytilde * Λ)‖ ≤ 3 * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by
    rw [← Matrix.mul_assoc]
    have hm := (Matrix.frobenius_norm_mul_le_mul_spectralNorm (Merr * Ytilde) Λ).trans
      (mul_le_mul hMerr_Y hΛ_norm (Matrix.spectralNorm_nonneg _) (by positivity))
    linarith only [hm]
  have h2 : ‖(res - Merr) * (Ytilde * Λ)‖ ≤
      (4 / 1000 : ℝ) * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by
    have hres_split : res - Merr =
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) +
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) -
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) := by
      dsimp only [res]
      rw [hM_split, Matrix.matrixRIPOp_sub, Matrix.matrixRIPOp_add,
        matrixRIPAdjoint_sub, Matrix.matrixRIPAdjoint_add]
      abel
    have hsplit_mul : (res - Merr) * (Ytilde * Λ) =
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ₐ) - M₁ₐ) * (Ytilde * Λ) +
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁ᵦ) - M₁ᵦ) * (Ytilde * Λ) -
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁c) - M₁c) * (Ytilde * Λ) := by
      rw [hres_split, Matrix.sub_mul, Matrix.add_mul]
    have hcard : Fintype.card (Fin r) ≤ r := by simp
    have ha := hRIP.frobenius_norm_sub_mul_le hcard hM₁ₐ_rk (Ytilde * Λ)
    have hb := hRIP.frobenius_norm_sub_mul_le hcard hM₁ᵦ_rk (Ytilde * Λ)
    have hc := hRIP.frobenius_norm_sub_mul_le hcard hM₁c_rk (Ytilde * Λ)
    have hspec_YL : Matrix.spectralNorm (Ytilde * Λ) ≤ 4 * Real.sqrt σmax := by
      have hm := (Matrix.spectralNorm_mul_le Ytilde Λ).trans
        (mul_le_mul hY_spec hΛ_norm (Matrix.spectralNorm_nonneg _) (by positivity))
      linarith only [hm]
    have hM₁c_norm : ‖M₁c‖ ≤ D₁ * D₂ := by
      simpa [M₁c, frobenius_norm_transpose] using frobenius_norm_mul_le_mul Ex Eyᵀ
    have htri : ‖(res - Merr) * (Ytilde * Λ)‖ ≤
        δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) * Matrix.spectralNorm (Ytilde * Λ) := by
      rw [hsplit_mul]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      linarith only [ha, hb, hc]
    have hsum_norm : δ * (‖M₁ₐ‖ + ‖M₁ᵦ‖ + ‖M₁c‖) ≤ (1 / 1000 : ℝ) * (B₁ + B₂ + D₁ * D₂) :=
      mul_le_mul hδ (by linarith only [hM₁c_norm]) (by positivity) (by norm_num)
    exact htri.trans ((mul_le_mul hsum_norm hspec_YL (Matrix.spectralNorm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hnorm_sum : ‖res * (Ytilde * Λ)‖ ≤ 4 * Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by
    rw [show res * (Ytilde * Λ) = Merr * (Ytilde * Λ) + (res - Merr) * (Ytilde * Λ) by
      rw [← Matrix.add_mul, add_sub_cancel]]
    have htri := norm_add_le (Merr * (Ytilde * Λ)) ((res - Merr) * (Ytilde * Λ))
    have hnn : 0 ≤ Real.sqrt σmax * (B₁ + B₂ + D₁ * D₂) := by positivity
    linarith only [htri, h1, h2, hnn]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hquad : (B₁ + B₂ + D₁ * D₂) ^ 2 ≤ 3 * (B₁ ^ 2 + B₂ ^ 2 + D₁ ^ 2 * D₂ ^ 2) := by
    nlinarith only [sq_nonneg (B₁ - B₂), sq_nonneg (B₁ - D₁ * D₂), sq_nonneg (B₂ - D₁ * D₂)]
  rw [mul_pow, mul_pow, Real.sq_sqrt hσmax.le] at hsq
  have h16 : (4 : ℝ) ^ 2 * σmax * (B₁ + B₂ + D₁ * D₂) ^ 2 ≤
      (4 : ℝ) ^ 2 * σmax * (3 * (B₁ ^ 2 + B₂ ^ 2 + D₁ ^ 2 * D₂ ^ 2)) :=
    mul_le_mul_of_nonneg_left hquad (by positivity)
  linarith only [hsq, h16]

end RIPHelpers

section ConvergenceEngine

private lemma rip_two_step_one_step {m n₁ n₂ r : ℕ} (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ c₀ η ηX ηY : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ_le : δ ≤ 1 / 1000)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 120) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100)
    (hηX_low : (9 / 10 : ℝ) * η ≤ ηX) (hηX_high : ηX ≤ (10 / 9 : ℝ) * η)
    (hηY_low : (9 / 10 : ℝ) * η ≤ ηY) (hηY_high : ηY ≤ (10 / 9 : ℝ) * η)
    (Rhat : Matrix.orthogonalGroup (Fin r) ℝ)
    {X : Matrix (Fin n₁) (Fin r) ℝ} {Y : Matrix (Fin n₂) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ_align : Matrix.IsOptimalAlignment X gt.Xstar Y gt.Ystar Q)
    (hQ_close : ‖Q - (Rhat : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 / (400 * Real.sqrt (gt.kappa hr)))
    (hD_bound : Matrix.invertibleAlignDist X gt.Xstar Y gt.Ystar ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) :
    let Znext := sensingTwoStepGDStep A (Matrix.matrixRIPOp A gt.Mstar) (gt.sigmaMax hr) ηX ηY
      (X, Y)
    Matrix.invertibleAlignObj Znext.1 gt.Xstar Znext.2 gt.Ystar Q ≤
      (1 - η / (24 * gt.kappa hr)) * Matrix.invertibleAlignDist X gt.Xstar Y gt.Ystar ^ 2 := by
  have hσmin_pos := gt.sigmaMin_pos hr
  have hσmax_pos := gt.sigmaMax_pos hr
  have hκ_ge := gt.one_le_kappa hr
  have hκ_pos := gt.kappa_pos hr
  have hκ_eq : gt.sigmaMax hr = gt.kappa hr * gt.sigmaMin hr := by
    rw [gt.kappa_def]; field_simp [hσmin_pos.ne']
  obtain ⟨hQ_det, _, _, hΛ_diff, hΛ_norm, hΛinv_norm, hΛinv_diff⟩ :=
    gram_near_identity_bounds hr hκ_ge Rhat hQ_close
  set Xtilde : Matrix (Fin n₁) (Fin r) ℝ := X * Q
  set Ytilde : Matrix (Fin n₂) (Fin r) ℝ := Y * (Q⁻¹)ᵀ
  set Ex : Matrix (Fin n₁) (Fin r) ℝ := Xtilde - gt.Xstar
  set Ey : Matrix (Fin n₂) (Fin r) ℝ := Ytilde - gt.Ystar
  set Λ : Matrix (Fin r) (Fin r) ℝ := Qᵀ * Q
  have hD_sq : ‖Ex‖ ^ 2 + ‖Ey‖ ^ 2 = Matrix.invertibleAlignDist X gt.Xstar Y gt.Ystar ^ 2 := by
    rw [hQ_align.invertibleAlignDist_sq_eq, Matrix.invertibleAlignObj_def]
  have hclose : ‖Ex‖ ^ 2 + ‖Ey‖ ^ 2 ≤
      (c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) ^ 2 := by
    rw [hD_sq]
    exact pow_le_pow_left₀ (Matrix.invertibleAlignDist_nonneg _ _ _ _) hD_bound 2
  obtain ⟨hEx_norm, hEy_norm, hEx_spec, hEy_spec, hX_spec, hY_spec, hX_sv, hY_sv⟩ :=
    factor_perturbation_bounds hr gt hc₀_pos hc₀_le hclose
  have hEx_100 : ‖Ex‖ ≤ (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMin hr) :=
    hEx_norm.trans (mul_le_mul_of_nonneg_right hc₀_le (Real.sqrt_nonneg _))
  have hEy_100 : ‖Ey‖ ≤ (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMin hr) :=
    hEy_norm.trans (mul_le_mul_of_nonneg_right hc₀_le (Real.sqrt_nonneg _))
  have halign1 : Matrix.IsOptimalAlignment Xtilde gt.Xstar Ytilde gt.Ystar 1 :=
    isOptimalAlignment_one_of_isOptimalAlignment hQ_align
  have halign1_symm : Matrix.IsOptimalAlignment Ytilde gt.Ystar Xtilde gt.Xstar 1 := by
    simpa using isOptimalAlignment_symm halign1
  have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det
  have hXY_eq : X * Yᵀ = Xtilde * Ytildeᵀ := by
    simp only [Xtilde, Ytilde, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q⁻¹ Yᵀ,
      Matrix.mul_nonsing_inv Q hunitQ, Matrix.one_mul]
  set Merr := Xtilde * Ytildeᵀ - gt.Xstar * gt.Ystarᵀ
  set res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A Merr)
  have hres_eq : Matrix.matrixRIPAdjoint A
      (Matrix.matrixRIPOp A (X * Yᵀ) - Matrix.matrixRIPOp A gt.Mstar) = res := by
    rw [← Matrix.matrixRIPOp_sub, hXY_eq, ← gt.xstar_mul_ystar_transpose]
  have hYΛ_eq : Y * Q = Ytilde * Λ := by
    simp only [Ytilde, Λ]
    rw [Matrix.mul_assoc Y (Q⁻¹)ᵀ (Qᵀ * Q), ← Matrix.mul_assoc (Q⁻¹)ᵀ Qᵀ Q,
      inv_transpose_mul_transpose hQ_det, Matrix.one_mul]
  have hXΛ_eq : X * (Q⁻¹)ᵀ = Xtilde * Λ⁻¹ := by
    have hΛinv : Λ⁻¹ = Q⁻¹ * (Q⁻¹)ᵀ := Matrix.inv_eq_right_inv <| by
      calc
        Qᵀ * Q * (Q⁻¹ * (Q⁻¹)ᵀ) = Qᵀ * (Q * Q⁻¹) * (Q⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * (Q⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv Q hunitQ]
        _ = Qᵀ * (Q⁻¹)ᵀ := by rw [Matrix.mul_one]
        _ = 1 := transpose_mul_inv_transpose hQ_det
    rw [hΛinv, show Xtilde = X * Q from rfl, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Q⁻¹ (Q⁻¹)ᵀ, Matrix.mul_nonsing_inv Q hunitQ, Matrix.one_mul]
  set Znext := sensingTwoStepGDStep A (Matrix.matrixRIPOp A gt.Mstar) (gt.sigmaMax hr) ηX ηY (X, Y)
  have hZ1 : Znext.1 * Q - gt.Xstar = Ex - (ηX / gt.sigmaMax hr) • (res * (Ytilde * Λ)) := by
    simp only [Znext, sensingTwoStepGDStep_def, hres_eq, Matrix.sub_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc res Y Q, hYΛ_eq, ← Matrix.mul_assoc res Ytilde Λ]
    simp only [Ex, Xtilde]; abel
  have hZ2 : Znext.2 * (Q⁻¹)ᵀ - gt.Ystar =
      Ey - (ηY / gt.sigmaMax hr) • (resᵀ * (Xtilde * Λ⁻¹)) := by
    simp only [Znext, sensingTwoStepGDStep_def, hres_eq, Matrix.sub_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc resᵀ X (Q⁻¹)ᵀ, hXΛ_eq, ← Matrix.mul_assoc resᵀ Xtilde Λ⁻¹]
    simp only [Ey, Ytilde]; abel
  have hηX_nonneg : 0 ≤ ηX := by linarith only [hη_pos, hηX_low]
  have hηY_nonneg : 0 ≤ ηY := by linarith only [hη_pos, hηY_low]
  have hα₁ : ‖Znext.1 * Q - gt.Xstar‖ ^ 2 = ‖Ex‖ ^ 2 +
      (ηX / gt.sigmaMax hr) ^ 2 * ‖res * (Ytilde * Λ)‖ ^ 2 -
      2 * (ηX / gt.sigmaMax hr) * ⟪Ex, res * (Ytilde * Λ)⟫_ℝ := by
    rw [hZ1, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hηX_nonneg hσmax_pos.le),
      real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm,
      starRingEnd_apply, star_trivial]
    ring
  have hα₂ : ‖Znext.2 * (Q⁻¹)ᵀ - gt.Ystar‖ ^ 2 = ‖Ey‖ ^ 2 +
      (ηY / gt.sigmaMax hr) ^ 2 * ‖resᵀ * (Xtilde * Λ⁻¹)‖ ^ 2 -
      2 * (ηY / gt.sigmaMax hr) * ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ := by
    rw [hZ2, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hηY_nonneg hσmax_pos.le),
      real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm,
      starRingEnd_apply, star_trivial]
    ring
  set B₁ := ‖Ex * Ytildeᵀ‖
  set B₂ := ‖Xtilde * Eyᵀ‖
  have hBY_eq : ‖Ytilde * Exᵀ‖ = B₁ := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBX_eq : ‖Ey * Xtildeᵀ‖ = B₂ := by
    rw [← frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hresT : Matrix.matrixRIPAdjoint (fun i ↦ (A i)ᵀ)
      (Matrix.matrixRIPOp (fun i ↦ (A i)ᵀ) (Ytilde * Xtildeᵀ - gt.Ystar * gt.Xstarᵀ)) = resᵀ := by
    rw [show Ytilde * Xtildeᵀ - gt.Ystar * gt.Xstarᵀ = Merrᵀ by
      simp only [Merr, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose],
      matrixRIPOp_transpose, matrixRIPAdjoint_transpose]
  have hγ₁ : (99 / 100 : ℝ) * B₁ ^ 2 - (1 / 100 : ℝ) * B₂ ^ 2 -
      (1 / 50 : ℝ) * gt.sigmaMin hr * ‖Ex‖ ^ 2 ≤ ⟪Ex, res * (Ytilde * Λ)⟫_ℝ :=
    rip_gamma_left_bound hσmin_pos hσmax_pos hκ_ge hκ_eq (gt.ystar_spectralNorm hr)
      halign1 hRIP hδ_le hΛ_diff hY_spec hEx_100 hEy_100 hEy_spec
  have hγ₂ : (99 / 100 : ℝ) * B₂ ^ 2 - (1 / 100 : ℝ) * B₁ ^ 2 -
      (1 / 50 : ℝ) * gt.sigmaMin hr * ‖Ey‖ ^ 2 ≤ ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ := by
    have hsym := rip_gamma_left_bound hσmin_pos hσmax_pos hκ_ge hκ_eq (gt.xstar_spectralNorm hr)
      halign1_symm (isMatrixRIP_transpose hRIP) hδ_le hΛinv_diff hX_spec hEy_100 hEx_100 hEx_spec
    rwa [hBY_eq, hBX_eq, hresT] at hsym
  have hβ₁ : ‖res * (Ytilde * Λ)‖ ^ 2 ≤
      48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2) :=
    rip_beta_left_bound hσmax_pos (gt.ystar_spectralNorm hr) hRIP hδ_le hΛ_norm hY_spec hEy_spec
  have hβ₂ : ‖resᵀ * (Xtilde * Λ⁻¹)‖ ^ 2 ≤
      48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2) := by
    have hsym := rip_beta_left_bound (Xtilde := Ytilde) (Xstar := gt.Ystar) hσmax_pos
      (gt.xstar_spectralNorm hr) (isMatrixRIP_transpose hRIP) hδ_le hΛinv_norm hX_spec hEx_spec
    rw [hBY_eq, hBX_eq, hresT] at hsym
    linarith only [hsym, show ‖Ey‖ ^ 2 * ‖Ex‖ ^ 2 = ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2 by ring]
  have hγ_comb :
      (3 / 4 : ℝ) * η * (B₁ ^ 2 + B₂ ^ 2) -
          (1 / 45 : ℝ) * η * gt.sigmaMin hr * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) ≤
        ηX * ⟪Ex, res * (Ytilde * Λ)⟫_ℝ + ηY * ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hγ₁ hηX_nonneg
    have h2 := mul_le_mul_of_nonneg_left hγ₂ hηY_nonneg
    nlinarith only [h1, h2, hη_pos, hηX_low, hηX_high, hηY_low, hηY_high,
      sq_nonneg B₁, sq_nonneg B₂,
      mul_nonneg hσmin_pos.le (sq_nonneg ‖Ex‖), mul_nonneg hσmin_pos.le (sq_nonneg ‖Ey‖)]
  have hExEy_sq :
      ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2 ≤ (1 / 10000 : ℝ) * gt.sigmaMin hr * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by
    have hEy_sq := pow_le_pow_left₀ (norm_nonneg _) hEy_100 2
    rw [mul_pow, Real.sq_sqrt hσmin_pos.le] at hEy_sq
    nlinarith only [mul_le_mul_of_nonneg_left hEy_sq (sq_nonneg ‖Ex‖),
      mul_nonneg hσmin_pos.le (sq_nonneg ‖Ey‖)]
  have hβ_comb : (ηX / gt.sigmaMax hr) ^ 2 * ‖res * (Ytilde * Λ)‖ ^ 2 +
      (ηY / gt.sigmaMax hr) ^ 2 * ‖resᵀ * (Xtilde * Λ⁻¹)‖ ^ 2 ≤
      (144 * η ^ 2 / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) +
      (1 / 1000 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by
    have hηXY_sq : ηX ^ 2 + ηY ^ 2 ≤ 3 * η ^ 2 := by
      nlinarith only [hηX_low, hηX_high, hηY_low, hηY_high, hη_pos]
    have h1 := mul_le_mul_of_nonneg_left hβ₁ (sq_nonneg (ηX / gt.sigmaMax hr))
    have h2 := mul_le_mul_of_nonneg_left hβ₂ (sq_nonneg (ηY / gt.sigmaMax hr))
    have h3 : ((ηX ^ 2 + ηY ^ 2) / gt.sigmaMax hr ^ 2) *
        (48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2)) ≤
        (144 * η ^ 2 / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2) := by
      have hdiv := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hηXY_sq (sq_nonneg (gt.sigmaMax hr)))
        (by positivity : 0 ≤ 48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2))
      refine hdiv.trans_eq ?_; field_simp [hσmax_pos.ne']; ring
    have h4 : (144 * η ^ 2 / gt.sigmaMax hr) * (‖Ex‖ ^ 2 * ‖Ey‖ ^ 2) ≤
        (1 / 1000 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hExEy_sq
        (by positivity : 0 ≤ 144 * η ^ 2 / gt.sigmaMax hr)
      have heq : (144 * η ^ 2 / gt.sigmaMax hr) * ((1 / 10000 : ℝ) * gt.sigmaMin hr) =
          (144 / 10000 : ℝ) * η * (η / gt.kappa hr) := by
        rw [hκ_eq]; field_simp [hσmin_pos.ne', hκ_pos.ne']
      have hm' : (144 * η ^ 2 / gt.sigmaMax hr) * (‖Ex‖ ^ 2 * ‖Ey‖ ^ 2) ≤
          ((144 / 10000 : ℝ) * η * (η / gt.kappa hr)) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by
        calc
          (144 * η ^ 2 / gt.sigmaMax hr) * (‖Ex‖ ^ 2 * ‖Ey‖ ^ 2)
              ≤ (144 * η ^ 2 / gt.sigmaMax hr) *
                  ((1 / 10000 : ℝ) * gt.sigmaMin hr * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2)) := hm
          _ = (144 * η ^ 2 / gt.sigmaMax hr) * ((1 / 10000 : ℝ) * gt.sigmaMin hr) *
                  (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by ring
          _ = ((144 / 10000 : ℝ) * η * (η / gt.kappa hr)) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by rw [heq]
      have hm2 := mul_le_mul_of_nonneg_right
        (by linarith only [hη_le] : (144 / 10000 : ℝ) * η ≤ 1 / 1000)
        (mul_nonneg (div_nonneg hη_pos.le hκ_pos.le) (by positivity : 0 ≤ ‖Ex‖ ^ 2 + ‖Ey‖ ^ 2))
      linarith only [hm', hm2,
        show ((144 / 10000 : ℝ) * η * (η / gt.kappa hr)) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) =
          ((144 / 10000 : ℝ) * η) * ((η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2)) by ring,
        show (1 / 1000 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) =
          (1 / 1000 : ℝ) * ((η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2)) by ring]
    linarith only [h1, h2, h3, h4, show (ηX / gt.sigmaMax hr) ^ 2 *
        (48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2)) +
        (ηY / gt.sigmaMax hr) ^ 2 *
        (48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2)) =
      ((ηX ^ 2 + ηY ^ 2) / gt.sigmaMax hr ^ 2) *
        (48 * gt.sigmaMax hr * (B₁ ^ 2 + B₂ ^ 2 + ‖Ex‖ ^ 2 * ‖Ey‖ ^ 2)) by ring]
  have hB₁_sv : (gt.sigmaMin hr / 2) * ‖Ex‖ ^ 2 ≤ B₁ ^ 2 := by
    have h1 := frobenius_norm_mul_ge_singularValue_min_mul hr Ytilde Exᵀ
    rw [frobenius_norm_transpose] at h1
    have hsq := pow_le_pow_left₀ (mul_nonneg (Ytilde.singularValue_nonneg _) (norm_nonneg _)) h1 2
    rw [mul_pow, hBY_eq] at hsq
    exact (mul_le_mul_of_nonneg_right hY_sv (sq_nonneg ‖Ex‖)).trans hsq
  have hB₂_sv : (gt.sigmaMin hr / 2) * ‖Ey‖ ^ 2 ≤ B₂ ^ 2 := by
    have h1 := frobenius_norm_mul_ge_singularValue_min_mul hr Xtilde Eyᵀ
    rw [frobenius_norm_transpose] at h1
    have hsq := pow_le_pow_left₀ (mul_nonneg (Xtilde.singularValue_nonneg _) (norm_nonneg _)) h1 2
    rw [mul_pow] at hsq
    exact (mul_le_mul_of_nonneg_right hX_sv (sq_nonneg ‖Ey‖)).trans hsq
  have hγ_div :
      (3 / 2 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) -
        (2 / 45 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) ≤
      2 * (ηX / gt.sigmaMax hr) * ⟪Ex, res * (Ytilde * Λ)⟫_ℝ +
        2 * (ηY / gt.sigmaMax hr) * ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hγ_comb hσmax_pos.le) zero_le_two
    have he1 : 2 * (((3 / 4 : ℝ) * η * (B₁ ^ 2 + B₂ ^ 2) -
        (1 / 45 : ℝ) * η * gt.sigmaMin hr * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2)) / gt.sigmaMax hr) =
        (3 / 2 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) -
        (2 / 45 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by
      rw [hκ_eq]; field_simp [hσmin_pos.ne', hκ_pos.ne']; ring
    linarith only [hm, he1, show 2 * ((ηX * ⟪Ex, res * (Ytilde * Λ)⟫_ℝ +
        ηY * ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ) / gt.sigmaMax hr) =
      2 * (ηX / gt.sigmaMax hr) * ⟪Ex, res * (Ytilde * Λ)⟫_ℝ +
        2 * (ηY / gt.sigmaMax hr) * ⟪Ey, resᵀ * (Xtilde * Λ⁻¹)⟫_ℝ by ring]
  have hcoef : (3 / 10 : ℝ) * (η / gt.sigmaMax hr) ≤
      (3 / 2 : ℝ) * (η / gt.sigmaMax hr) - 144 * η ^ 2 / gt.sigmaMax hr := by
    have h2 := (div_le_div_of_nonneg_right (by nlinarith only [hη_pos, hη_le] :
      144 * η ^ 2 ≤ (6 / 5 : ℝ) * η) hσmax_pos.le).trans_eq (by ring :
        (6 / 5 : ℝ) * η / gt.sigmaMax hr = (6 / 5 : ℝ) * (η / gt.sigmaMax hr))
    linarith only [h2]
  have hB_comb : (144 * η ^ 2 / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) -
      (3 / 2 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) ≤
      -((3 / 10 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2)) := by
    have hneg : 144 * η ^ 2 / gt.sigmaMax hr - (3 / 2 : ℝ) * (η / gt.sigmaMax hr) ≤
        -(3 / 10 : ℝ) * (η / gt.sigmaMax hr) := by linarith only [hcoef]
    have hm := mul_le_mul_of_nonneg_right hneg (by positivity : 0 ≤ B₁ ^ 2 + B₂ ^ 2)
    linarith only [hm, show (144 * η ^ 2 / gt.sigmaMax hr - (3 / 2 : ℝ) * (η / gt.sigmaMax hr)) *
        (B₁ ^ 2 + B₂ ^ 2) =
      (144 * η ^ 2 / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) -
        (3 / 2 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) by ring,
      show -(3 / 10 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) =
        -((3 / 10 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2)) by ring]
  have hlow_sv : (3 / 20 : ℝ) * (η / gt.kappa hr) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) ≤
      (3 / 10 : ℝ) * (η / gt.sigmaMax hr) * (B₁ ^ 2 + B₂ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith only [hB₁_sv, hB₂_sv] :
      gt.sigmaMin hr / 2 * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) ≤ B₁ ^ 2 + B₂ ^ 2)
      (by positivity : 0 ≤ (3 / 10 : ℝ) * (η / gt.sigmaMax hr))
    refine (le_of_eq ?_).trans hm
    rw [hκ_eq]; field_simp [hσmin_pos.ne', hκ_pos.ne']; ring
  dsimp only
  rw [Matrix.invertibleAlignObj_def, hα₁, hα₂, ← hD_sq]
  have hnn : 0 ≤ η / gt.kappa hr := div_nonneg hη_pos.le hκ_pos.le
  have hc : (1 / 1000 : ℝ) * (η / gt.kappa hr) + (2 / 45 : ℝ) * (η / gt.kappa hr) -
      (3 / 20 : ℝ) * (η / gt.kappa hr) ≤ -(η / (24 * gt.kappa hr)) := by
    rw [show η / (24 * gt.kappa hr) = (1 / 24 : ℝ) * (η / gt.kappa hr) by ring]
    linarith only [hnn]
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ‖Ex‖ ^ 2 + ‖Ey‖ ^ 2)
  rw [sub_mul, add_mul] at hm
  have hgoal_eq : (1 - η / (24 * gt.kappa hr)) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) =
      (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) + -(η / (24 * gt.kappa hr)) * (‖Ex‖ ^ 2 + ‖Ey‖ ^ 2) := by ring
  linarith only [hβ_comb, hγ_div, hB_comb, hlow_sv, hm, hgoal_eq]

end ConvergenceEngine

section MainConvergenceTheorems

variable {m n₁ n₂ r : ℕ}

/-- **Shared RIP-perturbed two-stepsize local linear convergence engine**:
under rank-`2r` RIP with `δ ≤ 1 / 1000`, step-size bounds `0 < η ≤ 1 / 120`,
`(9 / 10) * η ≤ ηX, ηY ≤ (10 / 9) * η`, and initialization in the basin
`orthAlignDist [X₀; Y₀] [X⋆; Y⋆] ≤ c₀ * κ ^ (-3/2) * √σ_min` with `c₀ ≤ η / 200000`,
the iterates satisfy linear convergence in `invertibleAlignDist` at rate `1 - η / (50 * κ)`
while maintaining an optimal alignment matrix `Q_t` within `1 / (400 * √κ)` of the initial
best rotation `Rhat`. -/
theorem rip_two_step_gd_convergence (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ c₀ η ηX ηY : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ_le : δ ≤ 1 / 1000)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 120) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ η / 200000)
    (hηX_low : (9 / 10 : ℝ) * η ≤ ηX) (hηX_high : ηX ≤ (10 / 9 : ℝ) * η)
    (hηY_low : (9 / 10 : ℝ) * η ≤ ηY) (hηY_high : ηY ≤ (10 / 9 : ℝ) * η)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) :
    ∃ Rhat : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖stackFactors X₀ Y₀ * (Rhat : Matrix (Fin r) (Fin r) ℝ) -
          stackFactors gt.Xstar gt.Ystar‖ =
        orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ∧
      ∀ t : ℕ,
        let Z := sensingTwoStepGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀
          (gt.sigmaMax hr) ηX ηY t
        Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
          (1 - η / (50 * gt.kappa hr)) ^ t *
            Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar ∧
        ∃ Q : Matrix (Fin r) (Fin r) ℝ,
          Matrix.IsOptimalAlignment Z.1 gt.Xstar Z.2 gt.Ystar Q ∧
          ‖Q - (Rhat : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 / (400 * Real.sqrt (gt.kappa hr)) := by
  have hσmin_pos := gt.sigmaMin_pos hr
  have hκ_ge := gt.one_le_kappa hr
  have hκ_pos := gt.kappa_pos hr
  have hc₀_100 : c₀ ≤ 1 / 100 := by linarith only [hc₀_le, hη_le]
  have hc₀_geo : 250 * c₀ / η + 5 * c₀ ≤ 1 / 400 := by
    have h2 : 250 * c₀ / η ≤ 1 / 800 := (div_le_iff₀ hη_pos).mpr (by linarith only [hc₀_le])
    linarith only [h2, hc₀_le, hη_le]
  set q : ℝ := 1 - η / (50 * gt.kappa hr)
  have hq_pos : 0 < q := by
    have h1 := (div_le_div_of_nonneg_left hη_pos.le (by positivity) (by linarith only [hκ_ge] :
      50 ≤ 50 * gt.kappa hr)).trans (div_le_div_of_nonneg_right hη_le (by norm_num : (0 : ℝ) ≤ 50))
    linarith only [h1]
  have hq_lt_one : q < 1 := by linarith only [div_pos hη_pos (by positivity : 0 < 50 * gt.kappa hr)]
  have hone_sub_q : 1 - q = η / (50 * gt.kappa hr) := by ring
  obtain ⟨Rhat, hRhat_eq, _⟩ :=
    exists_best_rotation (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar)
  set R₀ : Matrix (Fin r) (Fin r) ℝ := (Rhat : Matrix (Fin r) (Fin r) ℝ)
  set δ₀ : ℝ := c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)
  have hnorm_eq : ‖X₀ * R₀ - gt.Xstar‖ ^ 2 + ‖Y₀ * R₀ - gt.Ystar‖ ^ 2 =
      orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ^ 2 := by
    rw [← hRhat_eq, stackFactors_mul, stackFactors_sub, norm_sq_stackFactors]
  have hinit_sq := pow_le_pow_left₀ (orthAlignDist_nonneg _ _) hinit 2
  have hX₀_close : ‖X₀ * R₀ - gt.Xstar‖ ≤ δ₀ :=
    le_of_sq_le_sq (by linarith only [hnorm_eq, hinit_sq, sq_nonneg ‖Y₀ * R₀ - gt.Ystar‖])
      (by positivity)
  have hY₀_close : ‖Y₀ * (R₀⁻¹)ᵀ - gt.Ystar‖ ≤ δ₀ := by
    rw [orthogonal_inv_transpose Rhat]
    exact le_of_sq_le_sq (by linarith only [hnorm_eq, hinit_sq, sq_nonneg ‖X₀ * R₀ - gt.Xstar‖])
      (by positivity)
  have hδ₀_small : δ₀ ≤ gt.Xstar.singularValue (r - 1) / 80 := by
    rw [gt.xstar_singularValue_min hr]
    have hrpow : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hκ_ge (by norm_num)
    have hc : c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 / 80 := by
      nlinarith only [hrpow, hc₀_pos, hc₀_100, Real.rpow_nonneg hκ_pos.le (-(3 / 2 : ℝ))]
    exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (gt.sigmaMin hr))).trans_eq (by ring)
  obtain ⟨Q₀, hQ₀_align, _, hQ₀_close⟩ := alignment_near_rotation hr
    (by rw [gt.xstar_singularValue_min hr]; positivity)
    (by linarith only [one_le_orthogonal_singularValue_min hr Rhat])
    (by linarith only [orthogonal_spectralNorm_le_one Rhat])
    hX₀_close hY₀_close hδ₀_small
  rw [gt.xstar_singularValue_min hr] at hQ₀_close
  have hQ₀_geo : ‖Q₀ - R₀‖ ≤
      5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * ((1 - q ^ 0) / (1 - q) + 1) := by
    have h1 : 5 * δ₀ / Real.sqrt (gt.sigmaMin hr) =
        5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [δ₀]; field_simp [(Real.sqrt_pos.mpr hσmin_pos).ne']
    rw [← norm_neg, neg_sub]
    simpa [pow_zero, sub_self, zero_div, zero_add, mul_one, h1] using hQ₀_close
  have hgeo_bound : ∀ t : ℕ,
      5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * ((1 - q ^ t) / (1 - q) + 1) ≤
        1 / (400 * Real.sqrt (gt.kappa hr)) := by
    intro t
    have hrpow_eq : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) =
        1 / (gt.kappa hr * Real.sqrt (gt.kappa hr)) := by
      rw [Real.rpow_neg hκ_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hκ_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    have h1 : (1 - q ^ t) / (1 - q) ≤ 50 * gt.kappa hr / η := by
      rw [hone_sub_q]
      have hnum_le : 1 - q ^ t ≤ 1 := by linarith only [pow_nonneg hq_pos.le t]
      refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
      field_simp [hη_pos.ne']
    have hstep1 := mul_le_mul_of_nonneg_left (by linarith only [h1] :
      (1 - q ^ t) / (1 - q) + 1 ≤ 50 * gt.kappa hr / η + 1)
      (by positivity : 0 ≤ 5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)))
    have hstep2 : 5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * (50 * gt.kappa hr / η + 1) =
        (250 * c₀ / η + 5 * c₀ / gt.kappa hr) / Real.sqrt (gt.kappa hr) := by
      rw [hrpow_eq]; field_simp [hκ_pos.ne', (Real.sqrt_pos.mpr hκ_pos).ne']; ring
    have hnum : 250 * c₀ / η + 5 * c₀ / gt.kappa hr ≤ 1 / 400 := by
      linarith only [div_le_self (by positivity : 0 ≤ 5 * c₀) hκ_ge, hc₀_geo]
    have hdiv := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg (gt.kappa hr))
    linarith only [hstep1, hstep2, hdiv,
      show (1 / 400 : ℝ) / Real.sqrt (gt.kappa hr) =
        1 / (400 * Real.sqrt (gt.kappa hr)) by ring]
  have hind : ∀ t : ℕ,
      let Z := sensingTwoStepGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀
        (gt.sigmaMax hr) ηX ηY t
      Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
        q ^ t * Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar ∧
      ∃ Q : Matrix (Fin r) (Fin r) ℝ,
        Matrix.IsOptimalAlignment Z.1 gt.Xstar Z.2 gt.Ystar Q ∧
        ‖Q - R₀‖ ≤ 5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * ((1 - q ^ t) / (1 - q) + 1) := by
    intro t
    induction t with
    | zero => refine ⟨by simp, Q₀, hQ₀_align, hQ₀_geo⟩
    | succ t ih =>
      obtain ⟨hD_t, Q_t, hQ_t_align, hQ_t_geo⟩ := ih
      set Zt := sensingTwoStepGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀
        (gt.sigmaMax hr) ηX ηY t
      set Znext := sensingTwoStepGDStep A (Matrix.matrixRIPOp A gt.Mstar) (gt.sigmaMax hr)
        ηX ηY Zt
      have hQ_t_close : ‖Q_t - R₀‖ ≤ 1 / (400 * Real.sqrt (gt.kappa hr)) :=
        hQ_t_geo.trans (hgeo_bound t)
      have hD0_le : Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar ≤ δ₀ :=
        (invertibleAlignDist_le_orthAlignDist X₀ gt.Xstar Y₀ gt.Ystar).trans hinit
      have hDt_le : Matrix.invertibleAlignDist Zt.1 gt.Xstar Zt.2 gt.Ystar ≤ q ^ t * δ₀ :=
        hD_t.trans (mul_le_mul_of_nonneg_left hD0_le (pow_nonneg hq_pos.le t))
      have hDt_le_δ0 : Matrix.invertibleAlignDist Zt.1 gt.Xstar Zt.2 gt.Ystar ≤ δ₀ :=
        hDt_le.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq_pos.le hq_lt_one.le))
      have hstep := rip_two_step_one_step hr gt A hRIP hδ_le hη_pos hη_le hc₀_pos hc₀_100
        hηX_low hηX_high hηY_low hηY_high Rhat hQ_t_align hQ_t_close hDt_le_δ0
      have hrate_sq : 1 - η / (24 * gt.kappa hr) ≤ q ^ 2 := by
        have h1 : q ^ 2 = 1 - η / (25 * gt.kappa hr) + (η / (50 * gt.kappa hr)) ^ 2 := by
          dsimp only [q]; ring
        have h2 := div_le_div_of_nonneg_left hη_pos.le (by positivity) (by linarith only [hκ_pos] :
          24 * gt.kappa hr ≤ 25 * gt.kappa hr)
        linarith only [h1, h2, sq_nonneg (η / (50 * gt.kappa hr))]
      have hobj_le : Matrix.invertibleAlignObj Znext.1 gt.Xstar Znext.2 gt.Ystar Q_t ≤
          (q * Matrix.invertibleAlignDist Zt.1 gt.Xstar Zt.2 gt.Ystar) ^ 2 := by
        rw [mul_pow]
        exact hstep.trans (mul_le_mul_of_nonneg_right hrate_sq (sq_nonneg _))
      have hDnext : Matrix.invertibleAlignDist Znext.1 gt.Xstar Znext.2 gt.Ystar ≤
          q ^ (t + 1) * Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar := by
        have h1 := (Matrix.invertibleAlignDist_le_sqrt_of_det_ne_zero Znext.1 gt.Xstar Znext.2
          gt.Ystar hQ_t_align.1).trans (Real.sqrt_le_sqrt hobj_le)
        rw [Real.sqrt_sq (mul_nonneg hq_pos.le (Matrix.invertibleAlignDist_nonneg _ _ _ _))] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hD_t hq_pos.le)
        rw [pow_succ']
        linarith only [h2]
      obtain ⟨_, hQt_sv, hQt_spec, _, _, _, _⟩ :=
        gram_near_identity_bounds hr hκ_ge Rhat hQ_t_close
      have hobj_le_qt : Matrix.invertibleAlignObj Znext.1 gt.Xstar Znext.2 gt.Ystar Q_t ≤
          (q ^ t * δ₀) ^ 2 := by
        have h3 : q * Matrix.invertibleAlignDist Zt.1 gt.Xstar Zt.2 gt.Ystar ≤ q ^ t * δ₀ :=
          (mul_le_mul_of_nonneg_left hDt_le hq_pos.le).trans
            (mul_le_of_le_one_left (by positivity) hq_lt_one.le)
        exact hobj_le.trans (pow_le_pow_left₀
          (mul_nonneg hq_pos.le (Matrix.invertibleAlignDist_nonneg _ _ _ _)) h3 2)
      have hXnext_close : ‖Znext.1 * Q_t - gt.Xstar‖ ≤ q ^ t * δ₀ := by
        rw [Matrix.invertibleAlignObj_def] at hobj_le_qt
        exact le_of_sq_le_sq
          (by linarith only [hobj_le_qt, sq_nonneg ‖Znext.2 * (Q_t⁻¹)ᵀ - gt.Ystar‖])
          (by positivity)
      have hYnext_close : ‖Znext.2 * (Q_t⁻¹)ᵀ - gt.Ystar‖ ≤ q ^ t * δ₀ := by
        rw [Matrix.invertibleAlignObj_def] at hobj_le_qt
        exact le_of_sq_le_sq
          (by linarith only [hobj_le_qt, sq_nonneg ‖Znext.1 * Q_t - gt.Xstar‖])
          (by positivity)
      have hqt_δ₀_small : q ^ t * δ₀ ≤ gt.Xstar.singularValue (r - 1) / 80 :=
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hq_pos.le hq_lt_one.le)).trans
          hδ₀_small
      obtain ⟨Qnext, hQnext_align, _, hQnext_close⟩ := alignment_near_rotation hr
        (by rw [gt.xstar_singularValue_min hr]; positivity) hQt_sv hQt_spec
        hXnext_close hYnext_close hqt_δ₀_small
      rw [gt.xstar_singularValue_min hr] at hQnext_close
      have hQnext_geo : ‖Qnext - R₀‖ ≤
          5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * ((1 - q ^ (t + 1)) / (1 - q) + 1) := by
        have htri : ‖Qnext - R₀‖ ≤ ‖Q_t - Qnext‖ + ‖Q_t - R₀‖ := by
          calc
            ‖Qnext - R₀‖ = ‖(Qnext - Q_t) + (Q_t - R₀)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖Qnext - Q_t‖ + ‖Q_t - R₀‖ := norm_add_le _ _
            _ = ‖Q_t - Qnext‖ + ‖Q_t - R₀‖ := by rw [norm_sub_rev]
        have hstep_q : ‖Q_t - Qnext‖ ≤ 5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * q ^ t := by
          refine hQnext_close.trans_eq ?_
          dsimp only [δ₀]; field_simp [(Real.sqrt_pos.mpr hσmin_pos).ne']
        have halg : 5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * q ^ t +
            5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * ((1 - q ^ t) / (1 - q) + 1) =
            5 * c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
              ((1 - q ^ (t + 1)) / (1 - q) + 1) := by
          have h1q : 1 - q ≠ 0 := by linarith only [hq_lt_one]
          rw [pow_succ']; field_simp [h1q]; ring
        linarith only [htri, hstep_q, hQ_t_geo, halg]
      refine ⟨hDnext, Qnext, hQnext_align, hQnext_geo⟩
  refine ⟨Rhat, hRhat_eq, fun t ↦ ?_⟩
  obtain ⟨hD, Q, hQ_align, hQ_geo⟩ := hind t
  exact ⟨hD, Q, hQ_align, hQ_geo.trans (hgeo_bound t)⟩

private noncomputable def stdMatrixBasis (n₁ n₂ : ℕ) :
    Fin (n₁ * n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
  fun k ↦ Matrix.of fun a b ↦ if (a, b) = finProdFinEquiv.symm k then 1 else 0

private lemma stdMatrixBasis_isMatrixRIP (n₁ n₂ r : ℕ) :
    Matrix.IsMatrixRIP (stdMatrixBasis n₁ n₂) (2 * r) 0 := by
  refine ⟨le_rfl, fun M _ ↦ ?_⟩
  have hentry : ∀ k : Fin (n₁ * n₂),
      Matrix.matrixRIPOp (stdMatrixBasis n₁ n₂) M k =
        M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    intro k
    rw [Matrix.matrixRIPOp_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm k).1]
    · rw [Finset.sum_eq_single (finProdFinEquiv.symm k).2]
      · simp only [stdMatrixBasis, Matrix.of_apply, ↓reduceIte, one_mul]
      · intro b _ hb
        simp only [stdMatrixBasis, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hb), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [stdMatrixBasis, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.fst h) ha), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hnorm_sq : ‖WithLp.toLp 2 (Matrix.matrixRIPOp (stdMatrixBasis n₁ n₂) M)‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hsum1 : ∑ k : Fin (n₁ * n₂),
        ‖Matrix.matrixRIPOp (stdMatrixBasis n₁ n₂) M k‖ ^ 2 =
        ∑ k : Fin (n₁ * n₂),
          (M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hentry, Real.norm_eq_abs, sq_abs]
    rw [hsum1, Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin n₁ × Fin n₂ ↦ (M p.1 p.2) ^ 2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm_sq]
  exact ⟨by linarith only [sq_nonneg ‖M‖], by linarith only [sq_nonneg ‖M‖]⟩

private lemma stdMatrixBasis_adjoint_op {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.matrixRIPAdjoint (stdMatrixBasis n₁ n₂)
      (Matrix.matrixRIPOp (stdMatrixBasis n₁ n₂) M) = M := by
  ext i j
  rw [Matrix.matrixRIPAdjoint_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.matrixRIPOp_apply,
    Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
  · have hij : finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) :=
      finProdFinEquiv.symm_apply_apply (i, j)
    have hsum : ∑ a : Fin n₁, ∑ b : Fin n₂,
        stdMatrixBasis n₁ n₂ (finProdFinEquiv (i, j)) a b * M a b = M i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp only [stdMatrixBasis, Matrix.of_apply, hij, ↓reduceIte, one_mul]
        · intro b _ hb
          simp only [stdMatrixBasis, Matrix.of_apply, hij]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h) hb), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [stdMatrixBasis, Matrix.of_apply, hij]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.fst h) ha), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    simp only [stdMatrixBasis, Matrix.of_apply, hij, ↓reduceIte, mul_one]
  · intro k _ hk
    have hneq : (i, j) ≠ finProdFinEquiv.symm k :=
      fun h ↦ hk (finProdFinEquiv.symm_apply_eq.mp h.symm)
    simp only [stdMatrixBasis, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma stdMatrixBasis_iter_eq_mfGDIter {n₁ n₂ r : ℕ} (gt : GroundTruthSVD n₁ n₂ r)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) (t : ℕ) :
    sensingTwoStepGDIter (stdMatrixBasis n₁ n₂)
        (Matrix.matrixRIPOp (stdMatrixBasis n₁ n₂) gt.Mstar) X₀ Y₀ sigmaMax η η t =
      mfGDIter gt.Mstar X₀ Y₀ sigmaMax η t := by
  induction t with
  | zero => rw [sensingTwoStepGDIter_zero, mfGDIter_zero]
  | succ t ih =>
    rw [sensingTwoStepGDIter_succ, mfGDIter_succ, ih, sensingTwoStepGDStep_def, mfGDStep_def]
    dsimp only
    rw [← Matrix.matrixRIPOp_sub, stdMatrixBasis_adjoint_op]

/-- Parameterized local linear convergence of unregularized gradient descent for matrix
factorization (`thm:matrix_factorization`). -/
theorem matrix_factorization_convergence_of {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) {c₀ η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 120)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ η / 200000)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) (t : ℕ) :
    Matrix.invertibleAlignDist
        (mfGDIter gt.Mstar X₀ Y₀ (gt.sigmaMax hr) η t).1 gt.Xstar
        (mfGDIter gt.Mstar X₀ Y₀ (gt.sigmaMax hr) η t).2 gt.Ystar ≤
      (1 - η / (50 * gt.kappa hr)) ^ t *
        Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar := by
  obtain ⟨_, _, hconv⟩ := rip_two_step_gd_convergence hr gt (stdMatrixBasis n₁ n₂)
    (stdMatrixBasis_isMatrixRIP n₁ n₂ r) (by norm_num) hη_pos hη_le hc₀_pos hc₀_le
    (ηX := η) (ηY := η) (by linarith only [hη_pos]) (by linarith only [hη_pos])
    (by linarith only [hη_pos]) (by linarith only [hη_pos]) X₀ Y₀ hinit
  have h := (hconv t).1
  rwa [stdMatrixBasis_iter_eq_mfGDIter] at h

/-- **Local linear convergence for asymmetric matrix factorization (`thm:matrix_factorization`)**:
there exist universal constants `c₀ > 0` and `η > 0` such that unregularized gradient descent
converges linearly in `invertibleAlignDist` at rate `1 - η / (50 * κ)` from any initialization
satisfying `orthAlignDist [X₀; Y₀] [X⋆; Y⋆] ≤ c₀ * κ ^ (-3/2) * √σ_min`. -/
theorem matrix_factorization_convergence :
    ∃ c₀ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {n₁ n₂ r : ℕ} (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
        (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ),
        orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
          c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) →
        ∀ t : ℕ,
          Matrix.invertibleAlignDist
              (mfGDIter gt.Mstar X₀ Y₀ (gt.sigmaMax hr) η t).1 gt.Xstar
              (mfGDIter gt.Mstar X₀ Y₀ (gt.sigmaMax hr) η t).2 gt.Ystar ≤
            (1 - η / (50 * gt.kappa hr)) ^ t *
              Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar := by
  refine ⟨1 / 24000000, by norm_num, 1 / 120, by norm_num,
    fun hr gt X₀ Y₀ hinit t ↦ ?_⟩
  exact matrix_factorization_convergence_of hr gt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) X₀ Y₀ hinit t

end MainConvergenceTheorems

end Papers.arxiv_2101_05113
