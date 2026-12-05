/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryLog

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Normal

/-!
# Principal Matrix Logarithm (`arXiv:2110.04210`, Appendix 5.3)

Formalization of the principal matrix logarithm definition, uniqueness, existence, and unit-ball
identification from Appendix 5.3 (`\subsection{Logarithm of a special unitary matrix}`,
`Paper.tex`, lines 1567–1685), built over
`PaperLib.Analysis.Matrix.UnitaryLog`. The Jensen–`\arccos` trace bounds, special unitary
logarithm criterion, and tightness witnesses reside in
`Papers.arxiv_2110_04210.LogarithmCriteria`.

## Main declarations

- **Principal matrix logarithm, existence, uniqueness, and unit-ball identification**:
  `Papers.arxiv_2110_04210.isPrincipalLog_iff`,
  `Papers.arxiv_2110_04210.eq_of_isStarNormal_of_isPrincipalLog`,
  `Papers.arxiv_2110_04210.eq_of_mem_u_of_isPrincipalLog`,
  `Papers.arxiv_2110_04210.exists_mem_u_isPrincipalLog`,
  `Papers.arxiv_2110_04210.existsUnique_mem_u_isPrincipalLog`,
  `Papers.arxiv_2110_04210.log_mem_u_of_frobenius_norm_sub_one_lt_one`,
  `Papers.arxiv_2110_04210.isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one`,
  `Papers.arxiv_2110_04210.eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one`.

## Source correspondence

- `Paper.tex`, Appendix 5.3 (``, lines 1567–1685):
  - Definition (lines 1572–1578): `isPrincipalLog_iff`,
    `eq_of_isStarNormal_of_isPrincipalLog`, `eq_of_mem_u_of_isPrincipalLog`,
    `exists_mem_u_isPrincipalLog`, `existsUnique_mem_u_isPrincipalLog`.
  - Power-series identification (lines 1667–1685):
    `log_mem_u_of_frobenius_norm_sub_one_lt_one`,
    `isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one`,
    `eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one`.

## Formalization Notes

- `Paper.tex` line 1576 misprints `\pi < Im (z) \leq \pi` instead of `-\pi < Im(z) \le \pi`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2110_04210

/-! ### 1. Principal Logarithm, Existence, Uniqueness, and Unit-Ball Identification -/

section PrincipalLogarithm

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Characterization of `Matrix.IsPrincipalLog A X`: `exp X = A` and every eigenvalue
`z ∈ spectrum ℂ X` satisfies `-π < z.im ≤ π`. -/
theorem isPrincipalLog_iff (A X : Matrix N N ℂ) :
    Matrix.IsPrincipalLog A X ↔
      NormedSpace.exp X = A ∧ ∀ z ∈ spectrum ℂ X, -Real.pi < z.im ∧ z.im ≤ Real.pi :=
  Matrix.isPrincipalLog_iff A X

private lemma exp_eq_exp_of_im_mem_Ioc {z w : ℂ}
    (hz : -Real.pi < z.im ∧ z.im ≤ Real.pi) (hw : -Real.pi < w.im ∧ w.im ≤ Real.pi)
    (h : Complex.exp z = Complex.exp w) : z = w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him : z.im = w.im + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.ofReal_im] using this
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_int : -1 < k ∧ k < 1 :=
    ⟨by exact_mod_cast (by nlinarith : -1 < (k : ℝ)),
     by exact_mod_cast (by nlinarith : (k : ℝ) < 1)⟩
  have hk0 : k = 0 := by omega
  simp [hk, hk0]

private lemma unitary_diag_of_isStarNormal (X : Matrix N N ℂ) [IsStarNormal X] :
    ∃ (V : Matrix.unitaryGroup N ℂ) (d : N → ℂ),
      X = (V : Matrix N N ℂ) * Matrix.diagonal d * (V : Matrix N N ℂ)ᴴ ∧
      (∀ i, d i ∈ spectrum ℂ X) ∧
      NormedSpace.exp X =
        (V : Matrix N N ℂ) * Matrix.diagonal (fun i ↦ Complex.exp (d i)) *
          (V : Matrix N N ℂ)ᴴ := by
  obtain ⟨Vmat, hVmem, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal X
  let V : Matrix.unitaryGroup N ℂ := ⟨Vmat, hVmem⟩
  have hVV : (V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVmem
  have hd' : (V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ) = Matrix.diagonal d := by
    simpa only [V, Matrix.star_eq_conjTranspose] using hd
  have hX : X = (V : Matrix N N ℂ) * Matrix.diagonal d * (V : Matrix N N ℂ)ᴴ := by
    calc X = ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) * X *
            ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) := by
          rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = (V : Matrix N N ℂ) * ((V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ)) *
            (V : Matrix N N ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (V : Matrix N N ℂ) * Matrix.diagonal d * (V : Matrix N N ℂ)ᴴ := by rw [hd']
  refine ⟨V, d, hX, fun i ↦ ?_, ?_⟩
  · have hspec : spectrum ℂ ((V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ)) = spectrum ℂ X := by
      simpa [V, ← Matrix.star_eq_conjTranspose] using
        spectrum.units_conjugate' (a := X) (u := Unitary.toUnits V)
    rw [← hspec, hd', spectrum_diagonal]
    exact ⟨i, rfl⟩
  · have hexp_conj : NormedSpace.exp X =
        (V : Matrix N N ℂ) * NormedSpace.exp (Matrix.diagonal d) * (V : Matrix N N ℂ)ᴴ := by
      conv_lhs => rw [hX]
      simpa [V, ← Matrix.star_eq_conjTranspose] using
        Matrix.exp_units_conj (Unitary.toUnits V) (Matrix.diagonal d)
    rw [hexp_conj, Matrix.exp_diagonal]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.exp_eq_exp_ℂ]
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Uniqueness of normal principal logarithms: if normal matrices `X, Y : Matrix N N ℂ` both
satisfy `Matrix.IsPrincipalLog A X` and `Matrix.IsPrincipalLog A Y`, then `X = Y`. -/
theorem eq_of_isStarNormal_of_isPrincipalLog {A X Y : Matrix N N ℂ}
    [IsStarNormal X] [IsStarNormal Y]
    (hX : Matrix.IsPrincipalLog A X) (hY : Matrix.IsPrincipalLog A Y) : X = Y := by
  obtain ⟨hXexp, hXspec⟩ := (Matrix.isPrincipalLog_iff A X).mp hX
  obtain ⟨hYexp, hYspec⟩ := (Matrix.isPrincipalLog_iff A Y).mp hY
  obtain ⟨V₁, d₁, hXeq, hd₁_spec, hXexp_eq⟩ := unitary_diag_of_isStarNormal X
  obtain ⟨V₂, d₂, hYeq, hd₂_spec, hYexp_eq⟩ := unitary_diag_of_isStarNormal Y
  have h1V₁ : (V₁ : Matrix N N ℂ)ᴴ * (V₁ : Matrix N N ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V₁.2
  have h2V₂ : (V₂ : Matrix N N ℂ) * (V₂ : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V₂.2
  have h2V₂' : (V₂ : Matrix N N ℂ)ᴴ * (V₂ : Matrix N N ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V₂.2
  have h1V₁' : (V₁ : Matrix N N ℂ) * (V₁ : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V₁.2
  let M : Matrix N N ℂ := (V₂ : Matrix N N ℂ)ᴴ * (V₁ : Matrix N N ℂ)
  have hexp_eq : (V₁ : Matrix N N ℂ) * Matrix.diagonal (fun i ↦ Complex.exp (d₁ i)) *
        (V₁ : Matrix N N ℂ)ᴴ =
      (V₂ : Matrix N N ℂ) * Matrix.diagonal (fun j ↦ Complex.exp (d₂ j)) *
        (V₂ : Matrix N N ℂ)ᴴ := by rw [← hXexp_eq, ← hYexp_eq, hXexp, hYexp]
  have hcomm_exp : M * Matrix.diagonal (fun i ↦ Complex.exp (d₁ i)) =
      Matrix.diagonal (fun j ↦ Complex.exp (d₂ j)) * M := by
    have hmul := congrArg (fun Z ↦ (V₂ : Matrix N N ℂ)ᴴ * Z * (V₁ : Matrix N N ℂ)) hexp_eq
    calc M * Matrix.diagonal (fun i ↦ Complex.exp (d₁ i))
        = (V₂ : Matrix N N ℂ)ᴴ * ((V₁ : Matrix N N ℂ) *
            Matrix.diagonal (fun i ↦ Complex.exp (d₁ i)) * (V₁ : Matrix N N ℂ)ᴴ) *
            (V₁ : Matrix N N ℂ) := by simp only [M, Matrix.mul_assoc, h1V₁, Matrix.mul_one]
      _ = (V₂ : Matrix N N ℂ)ᴴ * ((V₂ : Matrix N N ℂ) *
            Matrix.diagonal (fun j ↦ Complex.exp (d₂ j)) * (V₂ : Matrix N N ℂ)ᴴ) *
            (V₁ : Matrix N N ℂ) := hmul
      _ = Matrix.diagonal (fun j ↦ Complex.exp (d₂ j)) * M := by
          simp only [M, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (V₂ : Matrix N N ℂ)ᴴ (V₂ : Matrix N N ℂ), h2V₂', Matrix.one_mul]
  have hcomm_d : M * Matrix.diagonal d₁ = Matrix.diagonal d₂ * M := by
    ext j i
    have hij := congrArg (fun Z : Matrix N N ℂ ↦ Z j i) hcomm_exp
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases hM : M j i = 0
    · simp [hM]
    · have hd_ij := exp_eq_exp_of_im_mem_Ioc (hXspec _ (hd₁_spec i)) (hYspec _ (hd₂_spec j))
        (mul_left_cancel₀ hM (by simpa [mul_comm] using hij))
      rw [hd_ij, mul_comm]
  have hfinal := congrArg (fun Z ↦ (V₂ : Matrix N N ℂ) * Z * (V₁ : Matrix N N ℂ)ᴴ) hcomm_d
  calc X = (V₂ : Matrix N N ℂ) * (M * Matrix.diagonal d₁) * (V₁ : Matrix N N ℂ)ᴴ := by
        simp only [M, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V₂ : Matrix N N ℂ) (V₂ : Matrix N N ℂ)ᴴ, h2V₂,
          Matrix.one_mul, ← Matrix.mul_assoc _ (Matrix.diagonal d₁), ← hXeq]
    _ = (V₂ : Matrix N N ℂ) * (Matrix.diagonal d₂ * M) * (V₁ : Matrix N N ℂ)ᴴ := hfinal
    _ = Y := by
        simp only [M, Matrix.mul_assoc, h1V₁', Matrix.mul_one]
        rw [← Matrix.mul_assoc (V₂ : Matrix N N ℂ), ← hYeq]

/-- Uniqueness of skew-Hermitian principal logarithms: if `X, Y ∈ LieAlgebra.Unitary.u N` are
both principal logarithms of `A`, then `X = Y`. -/
theorem eq_of_mem_u_of_isPrincipalLog {A X Y : Matrix N N ℂ}
    (hXu : X ∈ LieAlgebra.Unitary.u N) (hYu : Y ∈ LieAlgebra.Unitary.u N)
    (hX : Matrix.IsPrincipalLog A X) (hY : Matrix.IsPrincipalLog A Y) : X = Y := by
  have : IsStarNormal X := ⟨by
    rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hXu, neg_mul, mul_neg]⟩
  have : IsStarNormal Y := ⟨by
    rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hYu, neg_mul, mul_neg]⟩
  exact eq_of_isStarNormal_of_isPrincipalLog hX hY

/-- Every `U : Matrix.unitaryGroup N ℂ` admits a skew-Hermitian principal logarithm
`X ∈ LieAlgebra.Unitary.u N`. -/
theorem exists_mem_u_isPrincipalLog (U : Matrix.unitaryGroup N ℂ) :
    ∃ X ∈ LieAlgebra.Unitary.u N, Matrix.IsPrincipalLog (U : Matrix N N ℂ) X :=
  Matrix.exists_mem_u_isPrincipalLog U

/-- Every `U : Matrix.unitaryGroup N ℂ` has a unique skew-Hermitian principal logarithm
`X ∈ LieAlgebra.Unitary.u N`. -/
theorem existsUnique_mem_u_isPrincipalLog (U : Matrix.unitaryGroup N ℂ) :
    ∃! X : Matrix N N ℂ,
      X ∈ LieAlgebra.Unitary.u N ∧ Matrix.IsPrincipalLog (U : Matrix N N ℂ) X := by
  obtain ⟨X, hXu, hXlog⟩ := exists_mem_u_isPrincipalLog U
  exact ⟨X, ⟨hXu, hXlog⟩, fun Y ⟨hYu, hYlog⟩ ↦ eq_of_mem_u_of_isPrincipalLog hYu hXu hYlog hXlog⟩

/-- On `‖U - 1‖_F < 1`, `NormedSpace.log U` is skew-Hermitian for `U : Matrix.unitaryGroup N ℂ`. -/
theorem log_mem_u_of_frobenius_norm_sub_one_lt_one {U : Matrix.unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    NormedSpace.log (U : Matrix N N ℂ) ∈ LieAlgebra.Unitary.u N :=
  Matrix.log_mem_u_of_frobenius_norm_sub_one_lt_one hU

/-- On `‖U - 1‖_F < 1`, `NormedSpace.log U` is a principal logarithm of
`U : Matrix.unitaryGroup N ℂ`. -/
theorem isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one {U : Matrix.unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    Matrix.IsPrincipalLog (U : Matrix N N ℂ) (NormedSpace.log (U : Matrix N N ℂ)) :=
  Matrix.isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one hU

/-- On `‖U - 1‖_F < 1`, any skew-Hermitian principal logarithm of `U` equals `NormedSpace.log U`. -/
theorem eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one
    {U : Matrix.unitaryGroup N ℂ} {X : Matrix N N ℂ}
    (hXu : X ∈ LieAlgebra.Unitary.u N) (hXlog : Matrix.IsPrincipalLog (U : Matrix N N ℂ) X)
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) : X = NormedSpace.log (U : Matrix N N ℂ) :=
  Matrix.eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one hXu hXlog hU

end PrincipalLogarithm

end Papers.arxiv_2110_04210

end
