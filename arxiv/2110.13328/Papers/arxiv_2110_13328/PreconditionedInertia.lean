module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13328.Inertia

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Preconditioned Inertia, Algebraic Multiplicities, and Symmetric Sum-Inverse Lemma

Block inverse square root and split-preconditioning similarity bridge for `M⁻¹ * K`, direct
orthogonal-complement and Schur-congruence proof of Theorem 2 (`\label{thm:inertia}`), and the
disproof and corrected symmetric reformulation of Lemma 2 (`\label{lem:inv_times_sum}`).

## Main declarations

- Block inverse square root and split preconditioning: `invSqrt_precondM`, `splitPrecondK`,
  `splitPrecondK_def`, `isSymm_splitPrecondK`, `isHermitian_splitPrecondK`,
  `splitPrecondK_eq_fromBlocks3`, `normalizedB_mul_transpose_add_normalizedD`,
  `normalizedC_mul_transpose_add_normalizedE`, `charpoly_inv_precondM_mul_saddleK`,
  `spectrum_inv_precondM_mul_saddleK`, `splits_charpoly_inv_precondM_mul_saddleK`.
- Theorem 2 (`\label{thm:inertia}`): `splitPrecondK_inertia`, `splitPrecondK_sub_one_inertia`,
  `thm_inertia_precond_eigenvalues`, `thm_inertia_precond_charpoly`, `thm_inertia_precond`.
- Lemma 2 (`\label{lem:inv_times_sum}`) disproof and repair: `lem2_counterexample_not_isSymm`,
  `lem2_symmetrized_isSymm`, `lem2_symmetrized_posSemidef`,
  `lem2_one_sub_symmetrized_posSemidef`, `lem2_charpoly_inv_add_mul`,
  `lem2_spectrum_inv_add_mul`, `lem2_symmetrized_posSemidef_le_one`.

## Source correspondence

Corresponds to `bg22_tech_report.tex` (`arXiv:2110.13328`):
- Section 3.1 (`\label{thm:inertia}`, lines 588–644): `splitPrecondK`, `splitPrecondK_inertia`,
  `splitPrecondK_sub_one_inertia`, `thm_inertia_precond`.
- Section 3.2 (`\label{lem:inv_times_sum}`, lines 653–656): `lem2_counterexample_not_isSymm`,
  `lem2_symmetrized_posSemidef_le_one`.

## Formalization notes

Lemma 2 (`\label{lem:inv_times_sum}`, `bg22_tech_report.tex:653-656`) claims that for PSD `M, N`
with `M + N` SPD, `(M + N)⁻¹ * M` is symmetric PSD with eigenvalues in `[0, 1]`. Because
`(M + N)⁻¹` and `M` need not commute, `(M + N)⁻¹ * M` need not be symmetric
(`lem2_counterexample_not_isSymm`); the valid statement holds for the congruent symmetrized
matrix `(M + N)^{-1/2} * M * (M + N)^{-1/2}` (`lem2_symmetrized_posSemidef_le_one`), which
shares the characteristic polynomial and spectrum of `(M + N)⁻¹ * M`.
-/

public section

open Matrix Polynomial
open scoped Finset MatrixOrder

namespace Papers.arxiv_2110_13328

/-! ### 1. Block Inverse Square Root and Split-Preconditioning Bridge -/

section SplitPreconditioning

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- The inverse square root of `precondM` is block-diagonal with blocks `A^{-1/2}`,
`S₁^{-1/2}`, and `S₂^{-1/2}`. -/
theorem invSqrt_precondM {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (posDef_precondM hA hS₁ hS₂).invSqrt =
      fromBlocks3 hA.invSqrt 0 0 0 hS₁.invSqrt 0 0 0 hS₂.invSqrt := by
  have hM : (precondM A B C D E).PosSemidef := (posDef_precondM hA hS₁ hS₂).posSemidef
  have hS : (fromBlocks3 (CFC.sqrt A) 0 0 0 (CFC.sqrt (schur1 A B D)) 0 0 0
      (CFC.sqrt (schur2 A B C D E))).PosSemidef := by
    rw [fromBlocks3_def, fromRows_zero, fromCols_zero,
      PosSemidef.fromBlocks_diagonal_iff, PosSemidef.fromBlocks_diagonal_iff]
    exact ⟨⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A),
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (schur1 A B D))⟩,
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (schur2 A B C D E))⟩
  have hsqrt : CFC.sqrt (precondM A B C D E) =
      fromBlocks3 (CFC.sqrt A) 0 0 0 (CFC.sqrt (schur1 A B D)) 0 0 0
        (CFC.sqrt (schur2 A B C D E)) := by
    rw [CFC.sqrt_eq_iff _ _ hM.nonneg hS.nonneg, precondM_def, fromBlocks3_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self (schur1 A B D) hS₁.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self (schur2 A B C D E) hS₂.posSemidef.nonneg]
  rw [PosDef.invSqrt_def, hsqrt,
    fromBlocks3_diagonal_inv (hA.isStrictlyPositive.isUnit_cfcSqrt A)
      (hS₁.isStrictlyPositive.isUnit_cfcSqrt (schur1 A B D))
      (hS₂.isStrictlyPositive.isUnit_cfcSqrt (schur2 A B C D E)),
    ← hA.invSqrt_def, ← hS₁.invSqrt_def, ← hS₂.invSqrt_def]

/-- Split-preconditioned double saddle-point matrix `M^{-1/2} * K * M^{-1/2}`. -/
noncomputable def splitPrecondK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ :=
  (posDef_precondM hA hS₁ hS₂).invSqrt * saddleK A B C D E *
    (posDef_precondM hA hS₁ hS₂).invSqrt

/-- Definitional unfolding of `splitPrecondK`. -/
theorem splitPrecondK_def {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    splitPrecondK hA hS₁ hS₂ =
      (posDef_precondM hA hS₁ hS₂).invSqrt * saddleK A B C D E *
        (posDef_precondM hA hS₁ hS₂).invSqrt := by rfl

/-- `splitPrecondK` is symmetric whenever `D` and `E` are symmetric. -/
theorem isSymm_splitPrecondK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm)
    (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (splitPrecondK hA hS₁ hS₂).IsSymm := by
  rw [splitPrecondK_def]
  exact (posDef_precondM hA hS₁ hS₂).isSymm_invSqrt_mul_mul_invSqrt
    (isSymm_saddleK hA.isHermitian.eq hD hE B C)

/-- `splitPrecondK` is Hermitian whenever `D` and `E` are symmetric. -/
theorem isHermitian_splitPrecondK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm)
    (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (splitPrecondK hA hS₁ hS₂).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_splitPrecondK hA hD hE hS₁ hS₂)

/-- Explicit `3 × 3` block form of `splitPrecondK` in terms of normalized blocks
`B̃ = S₁^{-1/2} B A^{-1/2}`, `C̃ = S₂^{-1/2} C S₁^{-1/2}`, `D̃ = S₁^{-1/2} D S₁^{-1/2}`,
and `Ẽ = S₂^{-1/2} E S₂^{-1/2}`. -/
theorem splitPrecondK_eq_fromBlocks3 {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    let Btilde := hS₁.invSqrt * B * hA.invSqrt
    let Ctilde := hS₂.invSqrt * C * hS₁.invSqrt
    let Dtilde := hS₁.invSqrt * D * hS₁.invSqrt
    let Etilde := hS₂.invSqrt * E * hS₂.invSqrt
    splitPrecondK hA hS₁ hS₂ =
      fromBlocks3 1 Btildeᵀ 0 Btilde (-Dtilde) Ctildeᵀ 0 Ctilde Etilde := by
  intro Btilde Ctilde Dtilde Etilde
  rw [splitPrecondK_def, invSqrt_precondM hA hS₁ hS₂, saddleK_def, fromBlocks3_mul,
    fromBlocks3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, neg_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  have h11 : hA.invSqrt * (A * hA.invSqrt) = 1 :=
    by rw [← Matrix.mul_assoc]; exact hA.invSqrt_mul_self_mul_invSqrt
  have h12 : hA.invSqrt * (Bᵀ * hS₁.invSqrt) = Btildeᵀ := by
    simp only [Btilde, transpose_mul, hA.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq,
      Matrix.mul_assoc]
  have h23 : hS₁.invSqrt * (Cᵀ * hS₂.invSqrt) = Ctildeᵀ := by
    simp only [Ctilde, transpose_mul, hS₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq,
      Matrix.mul_assoc]
  rw [h11, h12, h23]
  dsimp only [Btilde, Ctilde, Dtilde, Etilde]
  simp only [Matrix.mul_assoc]

/-- Normalized Schur complement identity `B̃ * B̃ᵀ + D̃ = 1`. -/
theorem normalizedB_mul_transpose_add_normalizedD {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hS₁ : (schur1 A B D).PosDef) :
    (hS₁.invSqrt * B * hA.invSqrt) * (hS₁.invSqrt * B * hA.invSqrt)ᵀ +
      hS₁.invSqrt * D * hS₁.invSqrt = 1 := by
  have hBBt : (hS₁.invSqrt * B * hA.invSqrt) * (hS₁.invSqrt * B * hA.invSqrt)ᵀ =
      hS₁.invSqrt * (B * A⁻¹ * Bᵀ) * hS₁.invSqrt := by
    rw [transpose_mul, transpose_mul, hA.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq]
    rw [show (hS₁.invSqrt * B * hA.invSqrt) * (hA.invSqrt * (Bᵀ * hS₁.invSqrt)) =
        hS₁.invSqrt * (B * (hA.invSqrt * hA.invSqrt) * Bᵀ) * hS₁.invSqrt by
      simp only [Matrix.mul_assoc], hA.invSqrt_mul_invSqrt]
  rw [hBBt]
  calc hS₁.invSqrt * (B * A⁻¹ * Bᵀ) * hS₁.invSqrt + hS₁.invSqrt * D * hS₁.invSqrt
      = hS₁.invSqrt * (D + B * A⁻¹ * Bᵀ) * hS₁.invSqrt := by
        rw [Matrix.mul_add, Matrix.add_mul, add_comm (hS₁.invSqrt * D * hS₁.invSqrt)]
    _ = hS₁.invSqrt * schur1 A B D * hS₁.invSqrt := by rw [← schur1_def]
    _ = 1 := hS₁.invSqrt_mul_self_mul_invSqrt

/-- Normalized second Schur complement identity `C̃ * C̃ᵀ + Ẽ = 1`. -/
theorem normalizedC_mul_transpose_add_normalizedE {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef) :
    (hS₂.invSqrt * C * hS₁.invSqrt) * (hS₂.invSqrt * C * hS₁.invSqrt)ᵀ +
      hS₂.invSqrt * E * hS₂.invSqrt = 1 := by
  have hCCt : (hS₂.invSqrt * C * hS₁.invSqrt) * (hS₂.invSqrt * C * hS₁.invSqrt)ᵀ =
      hS₂.invSqrt * (C * (schur1 A B D)⁻¹ * Cᵀ) * hS₂.invSqrt := by
    rw [transpose_mul, transpose_mul, hS₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq]
    rw [show (hS₂.invSqrt * C * hS₁.invSqrt) * (hS₁.invSqrt * (Cᵀ * hS₂.invSqrt)) =
        hS₂.invSqrt * (C * (hS₁.invSqrt * hS₁.invSqrt) * Cᵀ) * hS₂.invSqrt by
      simp only [Matrix.mul_assoc], hS₁.invSqrt_mul_invSqrt]
  rw [hCCt]
  calc hS₂.invSqrt * (C * (schur1 A B D)⁻¹ * Cᵀ) * hS₂.invSqrt + hS₂.invSqrt * E * hS₂.invSqrt
      = hS₂.invSqrt * (E + C * (schur1 A B D)⁻¹ * Cᵀ) * hS₂.invSqrt := by
        rw [Matrix.mul_add, Matrix.add_mul, add_comm (hS₂.invSqrt * E * hS₂.invSqrt)]
    _ = hS₂.invSqrt * schur2 A B C D E * hS₂.invSqrt := by rw [← schur2_def]
    _ = 1 := hS₂.invSqrt_mul_self_mul_invSqrt

/-- The left-preconditioned matrix `M⁻¹ * K` and the symmetric split-preconditioned matrix
`splitPrecondK` have the exact same characteristic polynomial. -/
theorem charpoly_inv_precondM_mul_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    ((precondM A B C D E)⁻¹ * saddleK A B C D E).charpoly =
      (splitPrecondK hA hS₁ hS₂).charpoly := by
  have hM := posDef_precondM hA hS₁ hS₂
  rw [splitPrecondK_def, Matrix.charpoly_mul_comm _ hM.invSqrt, ← Matrix.mul_assoc,
    hM.invSqrt_mul_invSqrt]

/-- The left-preconditioned matrix `M⁻¹ * K` and `splitPrecondK` have the same real spectrum. -/
theorem spectrum_inv_precondM_mul_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    spectrum ℝ ((precondM A B C D E)⁻¹ * saddleK A B C D E) =
      spectrum ℝ (splitPrecondK hA hS₁ hS₂) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_inv_precondM_mul_saddleK hA hS₁ hS₂]

/-- The characteristic polynomial of `M⁻¹ * K` splits completely into linear factors over `ℝ`. -/
theorem splits_charpoly_inv_precondM_mul_saddleK {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.IsSymm) (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef)
    (hS₂ : (schur2 A B C D E).PosDef) :
    ((precondM A B C D E)⁻¹ * saddleK A B C D E).charpoly.Splits := by
  rw [charpoly_inv_precondM_mul_saddleK hA hS₁ hS₂]
  exact (isHermitian_splitPrecondK hA hD hE hS₁ hS₂).splits_charpoly

end SplitPreconditioning

/-! ### 2. Inertia and Algebraic Multiplicities (Theorem 2, `\label{thm:inertia}`) -/

section Theorem2Inertia

private lemma isUnit_of_mul_transpose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (h : P * Pᵀ = 1) : IsUnit P :=
  ⟨⟨P, Pᵀ, h, mul_eq_one_comm.mp h⟩, rfl⟩

private lemma inertia_transpose_mul_mul_of_orthonormal {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Q : Matrix α β ℝ} (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    (isHermitian_transpose_mul_mul Q hM).posInertia = hM.posInertia ∧
      (isHermitian_transpose_mul_mul Q hM).negInertia = hM.negInertia := by
  have hQ : Q.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQTQ
  have hQT : Qᵀ.IsOrthonormalCols :=
    isOrthonormalCols_iff.mpr (by simpa only [transpose_transpose] using hQQT)
  have hcard : Fintype.card β = Fintype.card α := le_antisymm hQ.card_le hQT.card_le
  let e : β ≃ α := Fintype.equivOfCardEq hcard
  let P : Matrix α α ℝ := Matrix.of fun i j ↦ Q j (e.symm i)
  have hPmul : P * M * Pᵀ = (Qᵀ * M * Q).submatrix e.symm e.symm := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, transpose_apply, of_apply,
      Finset.sum_mul]
  have hPPt : P * Pᵀ = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, transpose_apply, of_apply]
    have h1 := congrFun (congrFun hQTQ (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h1 ⊢
    exact h1
  have hPunit : IsUnit P := isUnit_of_mul_transpose_eq_one hPPt
  have hM_orth := isHermitian_transpose_mul_mul Q hM
  have hM_sub := hM_orth.submatrix e.symm
  refine ⟨?_, ?_⟩
  · rw [← IsHermitian.posInertia_submatrix_equiv_self e hM_orth]
    exact posInertia_congr_eq hPunit hPmul.symm hM hM_sub
  · rw [← IsHermitian.negInertia_submatrix_equiv_self e hM_orth]
    exact negInertia_congr_eq hPunit hPmul.symm hM hM_sub

private lemma nullity_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B P : Matrix ι ι ℝ}
    (hP : IsUnit P) (hB_eq : B = P * A * Pᵀ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    B.nullity = A.nullity := by
  have hpos := posInertia_congr_eq hP hB_eq hA hB
  have hneg := negInertia_congr_eq hP hB_eq hA hB
  have h1 := hB.posInertia_add_negInertia_add_nullity
  have h2 := hA.posInertia_add_negInertia_add_nullity
  omega

section PrecondInertiaBody

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- Inertia `(n + p, m, 0)` of the split-preconditioned matrix `splitPrecondK`. -/
theorem splitPrecondK_inertia {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm)
    (hE : E.IsSymm) (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    let hKt := isHermitian_splitPrecondK hA hD hE hS₁ hS₂
    hKt.posInertia = Fintype.card ι₁ + Fintype.card ι₃ ∧
      hKt.negInertia = Fintype.card ι₂ ∧
      (splitPrecondK hA hS₁ hS₂).nullity = 0 := by
  intro hKt
  have hM := posDef_precondM hA hS₁ hS₂
  have hK := isHermitian_iff_isSymm.mpr (isSymm_saddleK hA.isHermitian.eq hD hE B C)
  have hEq : splitPrecondK hA hS₁ hS₂ =
      hM.invSqrt * saddleK A B C D E * hM.invSqrtᵀ := by
    rw [splitPrecondK_def, hM.isSymm_invSqrt.eq]
  obtain ⟨hposK, hnegK, hnullK⟩ := lem1_inertia_saddleK hA hD hE hS₁ hS₂
  exact ⟨(posInertia_congr_eq hM.isUnit_invSqrt hEq hK hKt).trans hposK,
    (negInertia_congr_eq hM.isUnit_invSqrt hEq hK hKt).trans hnegK,
    (nullity_congr_eq hM.isUnit_invSqrt hEq hK hKt).trans hnullK⟩

/-- Core Schur-congruence step of Theorem 2 (`\label{thm:inertia}`): under SPD `A`, PSD `D, E`,
and full-row-rank `B, C`, the shifted split-preconditioned matrix `splitPrecondK - 1` has
positive inertia `m`, negative inertia `m + p`, and nullity `n - m` (with `m ≤ n`). -/
theorem splitPrecondK_sub_one_inertia {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let hS₁ := posDef_schur1_of_hasFullRowRank hA hD hB
    let hS₂ := posDef_schur2_of_hasFullRowRank hS₁ hE hC
    let hKt1 := (isHermitian_splitPrecondK hA hD.isHermitian.eq hE.isHermitian.eq hS₁ hS₂).sub
      isHermitian_one
    Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      hKt1.posInertia = Fintype.card ι₂ ∧
      hKt1.negInertia = Fintype.card ι₂ + Fintype.card ι₃ ∧
      (splitPrecondK hA hS₁ hS₂ - 1).nullity = Fintype.card ι₁ - Fintype.card ι₂ := by
  intro hS₁ hS₂ hKt1
  let Btilde : Matrix ι₂ ι₁ ℝ := hS₁.invSqrt * B * hA.invSqrt
  let Ctilde : Matrix ι₃ ι₂ ℝ := hS₂.invSqrt * C * hS₁.invSqrt
  let Dtilde : Matrix ι₂ ι₂ ℝ := hS₁.invSqrt * D * hS₁.invSqrt
  let Etilde : Matrix ι₃ ι₃ ℝ := hS₂.invSqrt * E * hS₂.invSqrt
  have hBtilde_rk : Btilde.HasFullRowRank :=
    (hB.mul_left_of_isUnit hS₁.isUnit_invSqrt).mul_right_of_isUnit hA.isUnit_invSqrt
  have hCtilde_rk : Ctilde.HasFullRowRank :=
    (hC.mul_left_of_isUnit hS₂.isUnit_invSqrt).mul_right_of_isUnit hS₁.isUnit_invSqrt
  have hBBt : (Btilde * Btildeᵀ).PosDef := hBtilde_rk.posDef_mul_transpose
  have hS₃ : (Ctilde * Ctildeᵀ).PosDef := hCtilde_rk.posDef_mul_transpose
  let S₃ : Matrix ι₃ ι₃ ℝ := Ctilde * Ctildeᵀ
  have hS₃_sym : S₃.IsSymm := isHermitian_iff_isSymm.mp hS₃.isHermitian
  let R : Matrix ι₂ ι₂ ℝ := CFC.sqrt (Btilde * Btildeᵀ)
  have hR : R.PosDef := hBBt.posDef_cfcSqrt.1
  have hR_sym : R.IsSymm := hR.isHermitian.eq
  let U : Matrix ι₁ ι₂ ℝ := (hBBt.invSqrt * Btilde)ᵀ
  have hUT : Uᵀ = hBBt.invSqrt * Btilde := by rw [transpose_transpose]
  have hU : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff, hUT]
    calc hBBt.invSqrt * Btilde * U
        = hBBt.invSqrt * Btilde * (Btildeᵀ * hBBt.invSqrtᵀ) := by
          rw [show U = Btildeᵀ * hBBt.invSqrtᵀ from transpose_mul _ _]
      _ = hBBt.invSqrt * (Btilde * Btildeᵀ) * hBBt.invSqrt := by
          rw [hBBt.isSymm_invSqrt.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Btilde,
            ← Matrix.mul_assoc hBBt.invSqrt]
      _ = 1 := hBBt.invSqrt_mul_self_mul_invSqrt
  have hcard_le : Fintype.card ι₂ ≤ Fintype.card ι₁ := hU.card_le
  obtain ⟨U_perp, hUp_orth, hU_Up, hUU_sum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  have hBtilde_fac : Btilde = R * Uᵀ := by
    calc Btilde = (R * hBBt.invSqrt) * Btilde := by
          dsimp only [R]; rw [hBBt.sqrt_mul_invSqrt, Matrix.one_mul]
      _ = R * Uᵀ := by rw [Matrix.mul_assoc, hUT]
  have hBtildeU : Btilde * U = R := by
    rw [hBtilde_fac, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU, Matrix.mul_one]
  have hBtildeUp : Btilde * U_perp = 0 := by
    rw [hBtilde_fac, Matrix.mul_assoc, hU_Up, Matrix.mul_zero]
  let ι₀ := Fin (Fintype.card ι₁ - Fintype.card ι₂)
  let Q : Matrix ι₁ (ι₀ ⊕ ι₂) ℝ := fromCols U_perp U
  have hQTQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [transpose_fromCols, fromRows_mul_fromCols,
      show U_perpᵀ * U = 0 by simpa [transpose_mul] using congrArg transpose hU_Up,
      hU_Up, isOrthonormalCols_iff.mp hUp_orth, isOrthonormalCols_iff.mp hU, fromBlocks_one]
  have hQQT : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [transpose_fromCols, fromCols_mul_fromRows, add_comm, hUU_sum]
  have hBtildeQ : Btilde * Q = fromCols 0 R := by
    dsimp only [Q]
    rw [Matrix.mul_fromCols, hBtildeUp, hBtildeU]
  have hQTBtildeT : Qᵀ * Btildeᵀ = fromRows 0 R := by
    calc Qᵀ * Btildeᵀ = (Btilde * Q)ᵀ := (transpose_mul Btilde Q).symm
      _ = (fromCols 0 R)ᵀ := by rw [hBtildeQ]
      _ = fromRows 0 R := by rw [transpose_fromCols, transpose_zero, hR_sym]
  let Qblk : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) (((ι₀ ⊕ ι₂) ⊕ ι₂) ⊕ ι₃) ℝ :=
    fromBlocks3 Q 0 0 0 1 0 0 0 1
  have hQblkT_Qblk : Qblkᵀ * Qblk = 1 := by
    dsimp only [Qblk]
    rw [fromBlocks3_transpose, fromBlocks3_mul]
    simp only [transpose_zero, transpose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.one_mul, hQTQ, fromBlocks3_one]
  have hQblk_QblkT : Qblk * Qblkᵀ = 1 := by
    dsimp only [Qblk]
    rw [fromBlocks3_transpose, fromBlocks3_mul]
    simp only [transpose_zero, transpose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.one_mul, hQQT, fromBlocks3_one]
  have hKt1_eq : splitPrecondK hA hS₁ hS₂ - 1 =
      fromBlocks3 0 Btildeᵀ 0 Btilde (-Dtilde - 1) Ctildeᵀ 0 Ctilde (-S₃) := by
    rw [splitPrecondK_eq_fromBlocks3 hA hS₁ hS₂, ← fromBlocks3_one, fromBlocks3_sub]
    dsimp only [Btilde, Ctilde, Dtilde, Etilde, S₃]
    have hEtilde : hS₂.invSqrt * E * hS₂.invSqrt - 1 =
        -((hS₂.invSqrt * C * hS₁.invSqrt) * (hS₂.invSqrt * C * hS₁.invSqrt)ᵀ) := by
      have hCE := normalizedC_mul_transpose_add_normalizedE hS₁ hS₂
      exact sub_eq_iff_eq_add.mpr (by rw [← hCE]; abel)
    simp only [sub_self, sub_zero, hEtilde]
  have hM₁_eq : Qblkᵀ * (splitPrecondK hA hS₁ hS₂ - 1) * Qblk =
      fromBlocks3 0 (fromRows 0 R) 0 (fromCols 0 R) (-Dtilde - 1) Ctildeᵀ 0 Ctilde (-S₃) := by
    rw [hKt1_eq]
    dsimp only [Qblk]
    rw [fromBlocks3_transpose, fromBlocks3_mul, fromBlocks3_mul]
    simp only [transpose_zero, transpose_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.one_mul, Matrix.mul_one, hQTBtildeT, hBtildeQ]
  let K_red : Matrix ((ι₂ ⊕ ι₂) ⊕ ι₃) ((ι₂ ⊕ ι₂) ⊕ ι₃) ℝ :=
    fromBlocks3 0 R 0 R (-Dtilde - 1) Ctildeᵀ 0 Ctilde (-S₃)
  let eAssoc : ι₀ ⊕ ((ι₂ ⊕ ι₂) ⊕ ι₃) ≃ ((ι₀ ⊕ ι₂) ⊕ ι₂) ⊕ ι₃ :=
    { toFun
        | Sum.inl i₀ => Sum.inl (Sum.inl (Sum.inl i₀))
        | Sum.inr (Sum.inl (Sum.inl i₂)) => Sum.inl (Sum.inl (Sum.inr i₂))
        | Sum.inr (Sum.inl (Sum.inr j₂)) => Sum.inl (Sum.inr j₂)
        | Sum.inr (Sum.inr i₃) => Sum.inr i₃
      invFun
        | Sum.inl (Sum.inl (Sum.inl i₀)) => Sum.inl i₀
        | Sum.inl (Sum.inl (Sum.inr i₂)) => Sum.inr (Sum.inl (Sum.inl i₂))
        | Sum.inl (Sum.inr j₂) => Sum.inr (Sum.inl (Sum.inr j₂))
        | Sum.inr i₃ => Sum.inr (Sum.inr i₃)
      left_inv x := by rcases x with i₀ | ((i₂ | j₂) | i₃) <;> rfl
      right_inv x := by rcases x with ((i₀ | i₂) | j₂) | i₃ <;> rfl }
  have hsub_eq : (Qblkᵀ * (splitPrecondK hA hS₁ hS₂ - 1) * Qblk).submatrix eAssoc eAssoc =
      fromBlocks (0 : Matrix ι₀ ι₀ ℝ) 0 0 K_red := by
    rw [hM₁_eq]
    ext (i₀ | ((i₂ | i₂) | i₃)) (j₀ | ((j₂ | j₂) | j₃)) <;>
      simp [K_red, eAssoc, fromBlocks3_apply₁₁, fromBlocks3_apply₁₂, fromBlocks3_apply₁₃,
        fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃, fromBlocks3_apply₃₁,
        fromBlocks3_apply₃₂, fromBlocks3_apply₃₃]
  have hDtilde_sym : Dtilde.IsSymm := hS₁.isSymm_invSqrt_mul_mul_invSqrt hD.isHermitian.eq
  have hK_red_herm : K_red.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    dsimp only [K_red, S₃]
    simp only [Matrix.IsSymm, fromBlocks3_transpose, transpose_zero, hR_sym.eq,
      transpose_sub, transpose_neg, hDtilde_sym.eq, transpose_one, transpose_mul,
      transpose_transpose]
  have hblk0_herm : (fromBlocks (0 : Matrix ι₀ ι₀ ℝ) 0 0 K_red).IsHermitian :=
    isHermitian_zero.fromBlocks conjTranspose_zero hK_red_herm
  have hM₁_herm := isHermitian_transpose_mul_mul Qblk hKt1
  obtain ⟨hpos_orth, hneg_orth⟩ :=
    inertia_transpose_mul_mul_of_orthonormal hQblkT_Qblk hQblk_QblkT hKt1
  have hsub_herm := hM₁_herm.submatrix eAssoc
  have hM₁_pos : hM₁_herm.posInertia = hK_red_herm.posInertia := by
    rw [← IsHermitian.posInertia_submatrix_equiv_self eAssoc.symm hM₁_herm,
      posInertia_congr_eq isUnit_one (by
        change (Qblkᵀ * (splitPrecondK hA hS₁ hS₂ - 1) * Qblk).submatrix eAssoc eAssoc =
          1 * fromBlocks 0 0 0 K_red * 1ᵀ
        rw [hsub_eq, Matrix.one_mul, transpose_one, Matrix.mul_one]) hblk0_herm hsub_herm,
      IsHermitian.posInertia_fromBlocks_zero isHermitian_zero hK_red_herm,
      IsHermitian.posInertia_zero, zero_add]
  have hM₁_neg : hM₁_herm.negInertia = hK_red_herm.negInertia := by
    rw [← IsHermitian.negInertia_submatrix_equiv_self eAssoc.symm hM₁_herm,
      negInertia_congr_eq isUnit_one (by
        change (Qblkᵀ * (splitPrecondK hA hS₁ hS₂ - 1) * Qblk).submatrix eAssoc eAssoc =
          1 * fromBlocks 0 0 0 K_red * 1ᵀ
        rw [hsub_eq, Matrix.one_mul, transpose_one, Matrix.mul_one]) hblk0_herm hsub_herm,
      IsHermitian.negInertia_fromBlocks_zero isHermitian_zero hK_red_herm,
      IsHermitian.negInertia_zero, zero_add]
  let H : Matrix ι₂ ι₂ ℝ := -Dtilde - 1 + Ctildeᵀ * S₃⁻¹ * Ctilde
  have hH_sym : H.IsSymm := by
    dsimp only [H]
    simp only [Matrix.IsSymm, transpose_add, transpose_sub, transpose_neg, hDtilde_sym.eq,
      transpose_one, transpose_mul, transpose_transpose, transpose_nonsing_inv, hS₃_sym.eq,
      Matrix.mul_assoc]
  let L₃ : Matrix ((ι₂ ⊕ ι₂) ⊕ ι₃) ((ι₂ ⊕ ι₂) ⊕ ι₃) ℝ :=
    fromBlocks3 1 0 0 0 1 (-(Ctildeᵀ * S₃⁻¹)) 0 0 1
  have hL₃_unit : IsUnit L₃ :=
    isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
  have hS₃inv_mul : S₃⁻¹ * S₃ = 1 :=
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S₃).mp hS₃.isUnit)
  have hS₃mul_inv : S₃ * S₃⁻¹ = 1 :=
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S₃).mp hS₃.isUnit)
  have hL₃_eq : K_red = L₃ * fromBlocks3 0 R 0 R H 0 0 0 (-S₃) * L₃ᵀ := by
    have hL₃T : L₃ᵀ = fromBlocks3 1 0 0 0 1 0 0 (-(S₃⁻¹ * Ctilde)) 1 := by
      dsimp only [L₃]
      simp only [fromBlocks3_transpose, transpose_one, transpose_zero, transpose_neg,
        transpose_mul, transpose_nonsing_inv, transpose_transpose, hS₃_sym.eq]
    rw [hL₃T]
    dsimp only [L₃, K_red]
    rw [fromBlocks3_mul, fromBlocks3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, neg_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have h23 : Ctildeᵀ * S₃⁻¹ * S₃ = Ctildeᵀ := by
      rw [Matrix.mul_assoc, hS₃inv_mul, Matrix.mul_one]
    have h32 : S₃ * (S₃⁻¹ * Ctilde) = Ctilde := by
      rw [← Matrix.mul_assoc, hS₃mul_inv, Matrix.one_mul]
    have h22 : H + -(Ctildeᵀ * (S₃⁻¹ * Ctilde)) = -Dtilde - 1 := by
      dsimp only [H]; rw [Matrix.mul_assoc Ctildeᵀ S₃⁻¹ Ctilde]; abel
    rw [h23, h32, h22]
  let K₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ := fromBlocks 0 R R H
  have hK₂_herm : K₂.IsHermitian :=
    isHermitian_iff_isSymm.mpr (by
      dsimp only [K₂]
      simp only [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, hR_sym.eq, hH_sym.eq])
  have hmid3_eq : fromBlocks3 0 R 0 R H 0 0 0 (-S₃) = fromBlocks K₂ 0 0 (-S₃) := by
    rw [fromBlocks3_def, fromRows_zero, fromCols_zero]
  have hmid3_herm : (fromBlocks3 0 R 0 R H 0 0 0 (-S₃)).IsHermitian := by
    rw [hmid3_eq]; exact hK₂_herm.fromBlocks conjTranspose_zero hS₃.isHermitian.neg
  let L₂ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ := fromBlocks 1 0 ((1 / 2 : ℝ) • (H * R⁻¹)) 1
  have hL₂_unit : IsUnit L₂ := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hRinv_mul : R⁻¹ * R = 1 :=
    nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hRmul_inv : R * R⁻¹ = 1 :=
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hL₂_eq : K₂ = L₂ * fromBlocks 0 R R 0 * L₂ᵀ := by
    have hL₂T : L₂ᵀ = fromBlocks 1 ((1 / 2 : ℝ) • (R⁻¹ * H)) 0 1 := by
      dsimp only [L₂]
      simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_smul,
        transpose_mul, transpose_nonsing_inv, hR_sym.eq, hH_sym.eq]
    rw [hL₂T]
    dsimp only [L₂, K₂]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc H R⁻¹ R, hRinv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc R R⁻¹ H, hRmul_inv, Matrix.one_mul, ← add_smul, add_halves, one_smul]
  let L₀ : Matrix (ι₂ ⊕ ι₂) (ι₂ ⊕ ι₂) ℝ := fromBlocks 1 1 1 (-1)
  have hL₀_sq : L₀ * L₀ = (2 : ℝ) • 1 := by
    dsimp only [L₀]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_neg, neg_neg, add_neg_cancel]
    ext (i | i) (j | j) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;>
      by_cases hij : i = j <;> simp [hij] <;> norm_num
  have hL₀_unit : IsUnit L₀ :=
    ⟨⟨L₀, (1 / 2 : ℝ) • L₀,
      by rw [Matrix.mul_smul, hL₀_sq, smul_smul]; norm_num,
      by rw [Matrix.smul_mul, hL₀_sq, smul_smul]; norm_num⟩, rfl⟩
  let R2 : Matrix ι₂ ι₂ ℝ := (1 / 2 : ℝ) • R
  have hR2 : R2.PosDef := hR.smul (by norm_num)
  have hL₀_eq : fromBlocks 0 R R 0 = L₀ * fromBlocks R2 0 0 (-R2) * L₀ᵀ := by
    have hL₀T : L₀ᵀ = L₀ := by
      dsimp only [L₀]; simp only [fromBlocks_transpose, transpose_one, transpose_neg]
    rw [hL₀T]
    dsimp only [L₀]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    congr 1
    · simp [R2]
    · simp only [R2, ← two_smul ℝ, smul_smul]; norm_num
    · simp only [R2, ← two_smul ℝ, smul_smul]; norm_num
    · simp [R2]
  have h0R_herm : (fromBlocks (0 : Matrix ι₂ ι₂ ℝ) R R 0).IsHermitian :=
    isHermitian_iff_isSymm.mpr (by
      simp only [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, hR_sym.eq])
  have hdiag2_herm : (fromBlocks R2 0 0 (-R2)).IsHermitian :=
    hR2.isHermitian.fromBlocks conjTranspose_zero hR2.isHermitian.neg
  have hK₂_pos : hK₂_herm.posInertia = Fintype.card ι₂ := by
    rw [posInertia_congr_eq hL₂_unit hL₂_eq h0R_herm hK₂_herm,
      posInertia_congr_eq hL₀_unit hL₀_eq hdiag2_herm h0R_herm,
      IsHermitian.posInertia_fromBlocks_zero hR2.isHermitian hR2.isHermitian.neg,
      IsHermitian.posInertia_neg hR2.isHermitian, posInertia_of_posDef hR2,
      negInertia_of_posDef hR2, add_zero]
  have hK₂_neg : hK₂_herm.negInertia = Fintype.card ι₂ := by
    rw [negInertia_congr_eq hL₂_unit hL₂_eq h0R_herm hK₂_herm,
      negInertia_congr_eq hL₀_unit hL₀_eq hdiag2_herm h0R_herm,
      IsHermitian.negInertia_fromBlocks_zero hR2.isHermitian hR2.isHermitian.neg,
      IsHermitian.negInertia_neg hR2.isHermitian, negInertia_of_posDef hR2,
      posInertia_of_posDef hR2, zero_add]
  have hK_red_pos : hK_red_herm.posInertia = Fintype.card ι₂ := by
    rw [posInertia_congr_eq hL₃_unit hL₃_eq hmid3_herm hK_red_herm,
      posInertia_congr_eq isUnit_one (by rw [hmid3_eq, Matrix.one_mul, transpose_one,
        Matrix.mul_one]) (hK₂_herm.fromBlocks conjTranspose_zero hS₃.isHermitian.neg) hmid3_herm,
      IsHermitian.posInertia_fromBlocks_zero hK₂_herm hS₃.isHermitian.neg, hK₂_pos,
      IsHermitian.posInertia_neg hS₃.isHermitian, negInertia_of_posDef hS₃, add_zero]
  have hK_red_neg : hK_red_herm.negInertia = Fintype.card ι₂ + Fintype.card ι₃ := by
    rw [negInertia_congr_eq hL₃_unit hL₃_eq hmid3_herm hK_red_herm,
      negInertia_congr_eq isUnit_one (by rw [hmid3_eq, Matrix.one_mul, transpose_one,
        Matrix.mul_one]) (hK₂_herm.fromBlocks conjTranspose_zero hS₃.isHermitian.neg) hmid3_herm,
      IsHermitian.negInertia_fromBlocks_zero hK₂_herm hS₃.isHermitian.neg, hK₂_neg,
      IsHermitian.negInertia_neg hS₃.isHermitian, posInertia_of_posDef hS₃]
  have hpos_final : hKt1.posInertia = Fintype.card ι₂ := by rw [← hpos_orth, hM₁_pos, hK_red_pos]
  have hneg_final : hKt1.negInertia = Fintype.card ι₂ + Fintype.card ι₃ := by
    rw [← hneg_orth, hM₁_neg, hK_red_neg]
  have hsum := hKt1.posInertia_add_negInertia_add_nullity
  rw [hpos_final, hneg_final, Fintype.card_sum, Fintype.card_sum] at hsum
  have hadd : (splitPrecondK hA hS₁ hS₂ - 1).nullity + Fintype.card ι₂ = Fintype.card ι₁ :=
    Nat.add_right_cancel (m := Fintype.card ι₂ + Fintype.card ι₃) (by
      calc (splitPrecondK hA hS₁ hS₂ - 1).nullity + Fintype.card ι₂ +
              (Fintype.card ι₂ + Fintype.card ι₃)
          = Fintype.card ι₂ + (Fintype.card ι₂ + Fintype.card ι₃) +
              (splitPrecondK hA hS₁ hS₂ - 1).nullity := by ring
        _ = Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ := hsum
        _ = Fintype.card ι₁ + (Fintype.card ι₂ + Fintype.card ι₃) := by ring)
  exact ⟨hcard_le, hpos_final, hneg_final, Nat.eq_sub_of_add_eq hadd⟩

private lemma card_eigenvalues_splitPrecondK_sub_one
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hE : E.IsSymm)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i | P (((isHermitian_splitPrecondK hA hD hE hS₁ hS₂).sub isHermitian_one).eigenvalues i)} =
      #{i | P ((isHermitian_splitPrecondK hA hD hE hS₁ hS₂).eigenvalues i - 1)} := by
  let hKt := isHermitian_splitPrecondK hA hD hE hS₁ hS₂
  let hKt1 := hKt.sub isHermitian_one
  have h_aeval : Polynomial.aeval (splitPrecondK hA hS₁ hS₂) (X - 1 : ℝ[X]) =
      splitPrecondK hA hS₁ hS₂ - 1 := by simp
  have heig : (hKt.aeval (X - 1 : ℝ[X])).eigenvalues = hKt1.eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff (hKt.aeval (X - 1 : ℝ[X])) hKt1).mpr
      (congrArg Matrix.charpoly h_aeval)
  have hcard := hKt.card_eigenvalues_aeval (X - 1 : ℝ[X]) P
  simp only [heig, eval_sub, eval_X, eval_one] at hcard
  exact hcard

/-- Eigenvalue count formulation of Theorem 2 (`\label{thm:inertia}`) on `splitPrecondK`. -/
theorem thm_inertia_precond_eigenvalues {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let hS₁ := posDef_schur1_of_hasFullRowRank hA hD hB
    let hS₂ := posDef_schur2_of_hasFullRowRank hS₁ hE hC
    let hKt := isHermitian_splitPrecondK hA hD.isHermitian.eq hE.isHermitian.eq hS₁ hS₂
    Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      #{i | hKt.eigenvalues i < 0} = Fintype.card ι₂ ∧
      #{i | 0 < hKt.eigenvalues i ∧ hKt.eigenvalues i < 1} = Fintype.card ι₃ ∧
      #{i | hKt.eigenvalues i = 1} = Fintype.card ι₁ - Fintype.card ι₂ ∧
      #{i | 1 < hKt.eigenvalues i} = Fintype.card ι₂ := by
  intro hS₁ hS₂ hKt
  have hDs := hD.isHermitian.eq
  have hEs := hE.isHermitian.eq
  obtain ⟨_, hneg_K, hnull_K⟩ := splitPrecondK_inertia hA hDs hEs hS₁ hS₂
  obtain ⟨hcard_le, hpos_K1, hneg_K1, hnull_K1⟩ :=
    splitPrecondK_sub_one_inertia hA hD hE hB hC
  have hpart_i : #{i | hKt.eigenvalues i < 0} = Fintype.card ι₂ := by
    rw [← IsHermitian.negInertia_def]; exact hneg_K
  have hzero_K : #{i | hKt.eigenvalues i = 0} = 0 := by
    rw [IsHermitian.card_eigenvalues_eq_zero]; exact hnull_K
  have hpart_iv : #{i | 1 < hKt.eigenvalues i} = Fintype.card ι₂ := by
    have h1 := card_eigenvalues_splitPrecondK_sub_one hA hDs hEs hS₁ hS₂ (fun x ↦ 0 < x)
    rw [← IsHermitian.posInertia_def] at h1
    have hcong : #{i | 0 < hKt.eigenvalues i - 1} = #{i | 1 < hKt.eigenvalues i} :=
      congrArg Finset.card (Finset.filter_congr fun i _ ↦ sub_pos)
    exact hcong.symm.trans (h1.symm.trans hpos_K1)
  have hpart_iii : #{i | hKt.eigenvalues i = 1} = Fintype.card ι₁ - Fintype.card ι₂ := by
    have h1 := card_eigenvalues_splitPrecondK_sub_one hA hDs hEs hS₁ hS₂ (fun x ↦ x = 0)
    rw [IsHermitian.card_eigenvalues_eq_zero] at h1
    have hcong : #{i | hKt.eigenvalues i - 1 = 0} = #{i | hKt.eigenvalues i = 1} :=
      congrArg Finset.card (Finset.filter_congr fun i _ ↦ sub_eq_zero)
    exact hcong.symm.trans (h1.symm.trans hnull_K1)
  have hlt1 : #{i | hKt.eigenvalues i < 1} = Fintype.card ι₂ + Fintype.card ι₃ := by
    have h1 := card_eigenvalues_splitPrecondK_sub_one hA hDs hEs hS₁ hS₂ (fun x ↦ x < 0)
    rw [← IsHermitian.negInertia_def] at h1
    have hcong : #{i | hKt.eigenvalues i - 1 < 0} = #{i | hKt.eigenvalues i < 1} :=
      congrArg Finset.card (Finset.filter_congr fun i _ ↦ sub_neg)
    exact hcong.symm.trans (h1.symm.trans hneg_K1)
  have hpart_ii : #{i | 0 < hKt.eigenvalues i ∧ hKt.eigenvalues i < 1} = Fintype.card ι₃ := by
    let S_lt1 := Finset.univ.filter fun i ↦ hKt.eigenvalues i < 1
    let S_neg := Finset.univ.filter fun i ↦ hKt.eigenvalues i < 0
    let S_open := Finset.univ.filter fun i ↦ 0 < hKt.eigenvalues i ∧ hKt.eigenvalues i < 1
    have hsplit : S_lt1 = S_neg ∪ S_open := by
      ext i
      simp only [S_lt1, S_neg, S_open, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun hi ↦ ?_, fun h ↦ h.elim (fun hn ↦ by linarith) (fun ho ↦ ho.2)⟩
      rcases lt_trichotomy (hKt.eigenvalues i) 0 with h | h | h
      · exact Or.inl h
      · exfalso
        have hmem : i ∈ Finset.univ.filter fun j ↦ hKt.eigenvalues j = 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [Finset.card_eq_zero.mp hzero_K] at hmem
        exact Finset.notMem_empty i hmem
      · exact Or.inr ⟨h, hi⟩
    have hdisj : Disjoint S_neg S_open := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    change #{i | hKt.eigenvalues i < 1} =
      #{i | hKt.eigenvalues i < 0} + #{i | 0 < hKt.eigenvalues i ∧ hKt.eigenvalues i < 1}
      at hcard
    omega
  exact ⟨hcard_le, hpart_i, hpart_ii, hpart_iii, hpart_iv⟩

private lemma countP_roots_charpoly_inv_precondM
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.IsSymm) (hE : E.IsSymm)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef)
    (P : ℝ → Prop) [DecidablePred P] :
    ((precondM A B C D E)⁻¹ * saddleK A B C D E).charpoly.roots.countP P =
      #{i | P ((isHermitian_splitPrecondK hA hD hE hS₁ hS₂).eigenvalues i)} := by
  let hKt := isHermitian_splitPrecondK hA hD hE hS₁ hS₂
  rw [charpoly_inv_precondM_mul_saddleK hA hS₁ hS₂, hKt.roots_charpoly_eq_eigenvalues]
  have hofReal : RCLike.ofReal ∘ hKt.eigenvalues = hKt.eigenvalues := rfl
  rw [hofReal, Multiset.countP_map, Finset.card_def, Finset.filter_val,
    ← Multiset.countP_eq_card_filter]

/-- Characteristic-polynomial algebraic multiplicity formulation of Theorem 2
(`\label{thm:inertia}`) for `(precondM A B C D E)⁻¹ * saddleK A B C D E`. -/
theorem thm_inertia_precond_charpoly {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {C : Matrix ι₃ ι₂ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hD : D.PosSemidef) (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let p := ((precondM A B C D E)⁻¹ * saddleK A B C D E).charpoly
    p.Splits ∧
      p.roots.countP (· < 0) = Fintype.card ι₂ ∧
      p.roots.countP (fun x ↦ 0 < x ∧ x < 1) = Fintype.card ι₃ ∧
      p.rootMultiplicity 1 = Fintype.card ι₁ - Fintype.card ι₂ ∧
      p.roots.countP (· = 1) = Fintype.card ι₁ - Fintype.card ι₂ ∧
      p.roots.countP (1 < ·) = Fintype.card ι₂ := by
  intro p
  let hS₁ := posDef_schur1_of_hasFullRowRank hA hD hB
  let hS₂ := posDef_schur2_of_hasFullRowRank hS₁ hE hC
  have hDs := hD.isHermitian.eq
  have hEs := hE.isHermitian.eq
  obtain ⟨_, h_i, h_ii, h_iii, h_iv⟩ := thm_inertia_precond_eigenvalues hA hD hE hB hC
  have hsplits := splits_charpoly_inv_precondM_mul_saddleK hA hDs hEs hS₁ hS₂
  have hc_i := countP_roots_charpoly_inv_precondM hA hDs hEs hS₁ hS₂ (· < 0)
  have hc_ii := countP_roots_charpoly_inv_precondM hA hDs hEs hS₁ hS₂ (fun x ↦ 0 < x ∧ x < 1)
  have hc_iii := countP_roots_charpoly_inv_precondM hA hDs hEs hS₁ hS₂ (· = 1)
  have hc_iv := countP_roots_charpoly_inv_precondM hA hDs hEs hS₁ hS₂ (1 < ·)
  have hmult : p.rootMultiplicity 1 = p.roots.countP (· = 1) := by
    rw [← Polynomial.count_roots, Multiset.count]
    exact Multiset.countP_congr rfl fun x _ ↦ by simp [eq_comm]
  exact ⟨hsplits, hc_i.trans h_i, hc_ii.trans h_ii, hmult.trans (hc_iii.trans h_iii),
    hc_iii.trans h_iii, hc_iv.trans h_iv⟩

/-- **Theorem 2 (`\label{thm:inertia}`, `bg22_tech_report.tex:588-644`)**:
Under SPD `A`, PSD `D, E`, and full-row-rank `B, C`, the preconditioned system `M⁻¹ * K` (and
its congruent symmetric matrix `splitPrecondK`) has `m` negative eigenvalues, `p` eigenvalues in
`(0, 1)`, `n - m` eigenvalues equal to `1`, and `m` eigenvalues greater than `1`, counted both via
`splitPrecondK.eigenvalues` and via algebraic multiplicities of `(M⁻¹ * K).charpoly`. -/
theorem thm_inertia_precond {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef) (hD : D.PosSemidef)
    (hE : E.PosSemidef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    let hS₁ := posDef_schur1_of_hasFullRowRank hA hD hB
    let hS₂ := posDef_schur2_of_hasFullRowRank hS₁ hE hC
    let hKt := isHermitian_splitPrecondK hA hD.isHermitian.eq hE.isHermitian.eq hS₁ hS₂
    let p := ((precondM A B C D E)⁻¹ * saddleK A B C D E).charpoly
    Fintype.card ι₂ ≤ Fintype.card ι₁ ∧
      p.Splits ∧
      #{i | hKt.eigenvalues i < 0} = Fintype.card ι₂ ∧
      #{i | 0 < hKt.eigenvalues i ∧ hKt.eigenvalues i < 1} = Fintype.card ι₃ ∧
      #{i | hKt.eigenvalues i = 1} = Fintype.card ι₁ - Fintype.card ι₂ ∧
      #{i | 1 < hKt.eigenvalues i} = Fintype.card ι₂ ∧
      p.roots.countP (· < 0) = Fintype.card ι₂ ∧
      p.roots.countP (fun x ↦ 0 < x ∧ x < 1) = Fintype.card ι₃ ∧
      p.rootMultiplicity 1 = Fintype.card ι₁ - Fintype.card ι₂ ∧
      p.roots.countP (1 < ·) = Fintype.card ι₂ := by
  intro hS₁ hS₂ hKt p
  obtain ⟨hle, h1, h2, h3, h4⟩ := thm_inertia_precond_eigenvalues hA hD hE hB hC
  obtain ⟨hsplits, c1, c2, cm, _, c4⟩ := thm_inertia_precond_charpoly hA hD hE hB hC
  exact ⟨hle, hsplits, h1, h2, h3, h4, c1, c2, cm, c4⟩

end PrecondInertiaBody

end Theorem2Inertia

/-! ### 3. Disproof and Repaired Formulation of Lemma 2 (`\label{lem:inv_times_sum}`) -/

section Lemma2InvTimesSum

/-- Counterexample refuting the literal claim in Lemma 2 (`\label{lem:inv_times_sum}`) that
`(M + N)⁻¹ * M` is symmetric: `M = diag(1, 0)` and `N = [[1, 1], [1, 2]]` satisfy `M ≥ 0`,
`N ≥ 0`, and `M + N > 0`, yet `((M + N)⁻¹ * M) 0 1 = 0 ≠ -1 / 3 = ((M + N)⁻¹ * M) 1 0`. -/
theorem lem2_counterexample_not_isSymm :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (1 : ℝ) else if j = 0 then 1 else 2
    M.PosSemidef ∧ N.PosSemidef ∧ (M + N).PosDef ∧ ¬ ((M + N)⁻¹ * M).IsSymm := by
  intro M N
  have hM : M.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hN : N.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) fun x ↦ ?_
    have hmul : star x ⬝ᵥ (N *ᵥ x) = (x 0 + x 1) ^ 2 + (x 1) ^ 2 := by
      simp [N, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hmul]
    positivity
  have hMN : (M + N).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, N])) fun x hx ↦ ?_
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hmul : star x ⬝ᵥ ((M + N) *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [M, N, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hmul]
    rcases hx01 with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 : ℝ) / 3 else -(1 : ℝ) / 3
  have hPinv : Pinv * (M + N) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pinv, M, N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv_eq : (M + N)⁻¹ = Pinv := Matrix.inv_eq_left_inv hPinv
  have hnot_sym : ¬ ((M + N)⁻¹ * M).IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    simp only [transpose_apply, hinv_eq] at h01
    simp [Pinv, M, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hM, hN, hMN, hnot_sym⟩

section RepairedLemma2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetrized matrix `S = (M + N)^{-1/2} * M * (M + N)^{-1/2}` is symmetric. -/
theorem lem2_symmetrized_isSymm {M N : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hMN : (M + N).PosDef) : (hMN.invSqrt * M * hMN.invSqrt).IsSymm :=
  hMN.isSymm_invSqrt_mul_mul_invSqrt hM.isHermitian.eq

/-- The symmetrized matrix `S = (M + N)^{-1/2} * M * (M + N)^{-1/2}` is positive semidefinite. -/
theorem lem2_symmetrized_posSemidef {M N : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hMN : (M + N).PosDef) : (hMN.invSqrt * M * hMN.invSqrt).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hMN.isSymm_invSqrt.eq] using
    hM.mul_mul_conjTranspose_same hMN.invSqrt

/-- For PSD `M, N` with `M + N` SPD, `1 - (M + N)^{-1/2} * M * (M + N)^{-1/2}` equals
`(M + N)^{-1/2} * N * (M + N)^{-1/2}` and is positive semidefinite (`S ≤ 1`). -/
theorem lem2_one_sub_symmetrized_posSemidef {M N : Matrix ι ι ℝ} (hN : N.PosSemidef)
    (hMN : (M + N).PosDef) : (1 - hMN.invSqrt * M * hMN.invSqrt).PosSemidef := by
  have h1 : 1 - hMN.invSqrt * M * hMN.invSqrt = hMN.invSqrt * N * hMN.invSqrt := by
    calc 1 - hMN.invSqrt * M * hMN.invSqrt
        = hMN.invSqrt * (M + N) * hMN.invSqrt - hMN.invSqrt * M * hMN.invSqrt := by
          rw [hMN.invSqrt_mul_self_mul_invSqrt]
      _ = hMN.invSqrt * N * hMN.invSqrt := by
          rw [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left]
  rw [h1]
  simpa only [conjTranspose_eq_transpose_of_trivial, hMN.isSymm_invSqrt.eq] using
    hN.mul_mul_conjTranspose_same hMN.invSqrt

/-- `(M + N)⁻¹ * M` shares its characteristic polynomial with the symmetric matrix
`(M + N)^{-1/2} * M * (M + N)^{-1/2}`. -/
theorem lem2_charpoly_inv_add_mul {M N : Matrix ι ι ℝ} (hMN : (M + N).PosDef) :
    ((M + N)⁻¹ * M).charpoly = (hMN.invSqrt * M * hMN.invSqrt).charpoly := by
  rw [Matrix.charpoly_mul_comm _ hMN.invSqrt, ← Matrix.mul_assoc, hMN.invSqrt_mul_invSqrt]

/-- `(M + N)⁻¹ * M` shares its real spectrum with `(M + N)^{-1/2} * M * (M + N)^{-1/2}`. -/
theorem lem2_spectrum_inv_add_mul {M N : Matrix ι ι ℝ} (hMN : (M + N).PosDef) :
    spectrum ℝ ((M + N)⁻¹ * M) = spectrum ℝ (hMN.invSqrt * M * hMN.invSqrt) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, lem2_charpoly_inv_add_mul hMN]

/-- **Repaired Lemma 2 (`\label{lem:inv_times_sum}`, `bg22_tech_report.tex:653-656`)**:
For symmetric positive semidefinite `M, N` with `M + N` positive definite, the congruent
symmetrized matrix `S := (M + N)^{-1/2} * M * (M + N)^{-1/2}` satisfies `S.IsSymm`,
`S.PosSemidef`, `(1 - S).PosSemidef` (`S ≤ 1`), shares the characteristic polynomial (which splits
over `ℝ`) and spectrum of `(M + N)⁻¹ * M`, has all spectrum points and eigenvalues in `[0, 1]`,
and satisfies `0 ≤ v ⬝ᵥ (S *ᵥ v) ≤ v ⬝ᵥ v` for all `v`. -/
theorem lem2_symmetrized_posSemidef_le_one {M N : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) (hMN : (M + N).PosDef) :
    let S := hMN.invSqrt * M * hMN.invSqrt
    let hS := isHermitian_iff_isSymm.mpr (lem2_symmetrized_isSymm hM hMN)
    S.IsSymm ∧
      S.PosSemidef ∧
      (1 - S).PosSemidef ∧
      S ≤ 1 ∧
      ((M + N)⁻¹ * M).charpoly = S.charpoly ∧
      ((M + N)⁻¹ * M).charpoly.Splits ∧
      spectrum ℝ ((M + N)⁻¹ * M) = spectrum ℝ S ∧
      (∀ μ ∈ spectrum ℝ ((M + N)⁻¹ * M), μ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : ι, hS.eigenvalues j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (S *ᵥ v) ∧ v ⬝ᵥ (S *ᵥ v) ≤ v ⬝ᵥ v) := by
  intro S hS
  have hS_sym := lem2_symmetrized_isSymm hM hMN
  have hS_psd := lem2_symmetrized_posSemidef hM hMN
  have h1S_psd := lem2_one_sub_symmetrized_posSemidef hN hMN
  have hS_le_one : S ≤ 1 := Matrix.le_iff.mpr h1S_psd
  have hchar := lem2_charpoly_inv_add_mul (M := M) hMN
  have hsplits : ((M + N)⁻¹ * M).charpoly.Splits := by rw [hchar]; exact hS.splits_charpoly
  have hspec := lem2_spectrum_inv_add_mul (M := M) hMN
  have heig : ∀ j : ι, hS.eigenvalues j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have h0 : 0 ≤ hS.eigenvalues j := hS_psd.eigenvalues_nonneg j
    have h1 : hS.eigenvalues j ≤ 1 := by
      let v : ι → ℝ := ⇑(hS.eigenvectorBasis j)
      have hv_nonneg := h1S_psd.dotProduct_mulVec_nonneg v
      have hdot_S : v ⬝ᵥ (S *ᵥ v) = hS.eigenvalues j := by
        simpa [v] using (hS.eigenvalues_eq j).symm
      have hdot_one : v ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ v) = 1 := by
        have hnorm : ‖hS.eigenvectorBasis j‖ ^ 2 = 1 := by
          simp [hS.eigenvectorBasis.orthonormal.1 j]
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial] at hnorm
        simpa [one_mulVec] using hnorm
      have hsub : star v ⬝ᵥ ((1 - S) *ᵥ v) = 1 - hS.eigenvalues j := by
        rw [star_trivial, sub_mulVec, dotProduct_sub, hdot_one, hdot_S]
      linarith
    exact ⟨h0, h1⟩
  have hspec_mem : ∀ μ ∈ spectrum ℝ ((M + N)⁻¹ * M), μ ∈ Set.Icc (0 : ℝ) 1 := by
    intro μ hμ
    rw [hspec, hS.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨j, rfl⟩ := hμ
    exact heig j
  have hquad : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (S *ᵥ v) ∧ v ⬝ᵥ (S *ᵥ v) ≤ v ⬝ᵥ v := fun v ↦
    ⟨by simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg v,
      sub_nonneg.mp (by
        simpa only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] using
          h1S_psd.dotProduct_mulVec_nonneg v)⟩
  exact ⟨hS_sym, hS_psd, h1S_psd, hS_le_one, hchar, hsplits, hspec, hspec_mem, heig, hquad⟩

end RepairedLemma2

end Lemma2InvTimesSum

end Papers.arxiv_2110_13328
