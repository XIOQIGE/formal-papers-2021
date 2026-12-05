module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Yuejian Peng, "An Oppenheim type inequality for positive definite block matrices",
arXiv:2109.02819, https://arxiv.org/abs/2109.02819 (Linear and Multilinear Algebra 70 (19)
(2022) 4455-4466, DOI 10.1080/03081087.2021.1882370). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2109_02819.BlockMatrix

import PaperLib.Analysis.Matrix.DetSupermodularity
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Lin's Block-Hadamard Oppenheim Inequality for Commuting-Block Positive Definite Matrices

Formalization of Lin's block-Hadamard Oppenheim inequality (``) for positive
definite block matrices `A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` over `[RCLike 𝕜]` whose
`k × k` blocks pairwise commute (`∀ i j r s, Commute (block A i j) (block B r s)`), together with
the underlying commuting-block Schur complement Loewner inequality, the one-step determinant ratio
inequality, a concrete non-diagonal commuting-block strict witness, and a non-commuting contrast
witness showing why the blockwise commutativity hypothesis is nontrivial for `k ≥ 2`.

## Main declarations

- **Commuting-block Schur complement Loewner inequalities**:
  `Papers.arxiv_2109_02819.leadingBlockSchur_mul_le_block_mul`,
  `Papers.arxiv_2109_02819.blockHadamard_leadingBlockSchur_ineq`,
  `Papers.arxiv_2109_02819.block_mul_leadingBlockSchur_le_blockHadamard`.
- **One-step determinant ratio inequality**:
  `Papers.arxiv_2109_02819.blockHadamard_det_ratio_ineq`.
- **Lin's block-Hadamard Oppenheim inequality**:
  `Papers.arxiv_2109_02819.lin_blockHadamard_ineq`.
- **Non-vacuity and non-commuting contrast witnesses**:
  `Papers.arxiv_2109_02819.linWitnessA`, `Papers.arxiv_2109_02819.linWitnessA_def`,
  `Papers.arxiv_2109_02819.linWitnessA_apply`,
  `Papers.arxiv_2109_02819.linWitnessB`, `Papers.arxiv_2109_02819.linWitnessB_def`,
  `Papers.arxiv_2109_02819.linWitnessB_apply`,
  `Papers.arxiv_2109_02819.lin_blockHadamard_nonvacuity_witness`,
  `Papers.arxiv_2109_02819.linNoncommWitnessB`,
  `Papers.arxiv_2109_02819.linNoncommWitnessB_def`,
  `Papers.arxiv_2109_02819.linNoncommWitnessB_apply`,
  `Papers.arxiv_2109_02819.lin_blockHadamard_noncommuting_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 1, ``):
- `` (Lin 2014): `Papers.arxiv_2109_02819.lin_blockHadamard_ineq`, proved via
  `Papers.arxiv_2109_02819.blockHadamard_leadingBlockSchur_ineq` and
  `Papers.arxiv_2109_02819.blockHadamard_det_ratio_ineq`.
- Section 1 motivation on the strength of blockwise commutativity for `k ≥ 2`:
  `Papers.arxiv_2109_02819.lin_blockHadamard_nonvacuity_witness` and
  `Papers.arxiv_2109_02819.lin_blockHadamard_noncommuting_witness`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2109_02819

noncomputable section

/-! ### 1. Commuting-Block Schur Complement Loewner Inequalities -/

section CommutingBlockSchur

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The product of two commuting positive-semidefinite matrices of size `k × k` is positive
semidefinite (proved via `posSemidef_blockHadamard_of_commute` with `n = 1`). -/
private lemma posSemidef_mul_of_commute {k : ℕ} {P Q : Matrix (Fin k) (Fin k) 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hcomm : Commute P Q) :
    (P * Q).PosSemidef := by
  let A' : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) 𝕜 := P.submatrix Prod.snd Prod.snd
  let B' : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) 𝕜 := Q.submatrix Prod.snd Prod.snd
  have hA' : A'.PosSemidef := hP.submatrix Prod.snd
  have hB' : B'.PosSemidef := hQ.submatrix Prod.snd
  have hblkA : ∀ i j : Fin 1, block A' i j = P := fun _ _ ↦ by
    ext a b; simp [A', block_apply]
  have hblkB : ∀ r s : Fin 1, block B' r s = Q := fun _ _ ↦ by
    ext a b; simp [B', block_apply]
  have hAB : (blockHadamard A' B').PosSemidef :=
    posSemidef_blockHadamard_of_commute hA' hB' fun i j r s ↦ by rw [hblkA, hblkB]; exact hcomm
  have hdiag := posSemidef_block_diag hAB 0
  rwa [block_blockHadamard, hblkA, hblkB] at hdiag

/-- Singular bordered `(μ + 1) × (μ + 1)` block matrix with `(1, 1)` block
`leadingBlockSubmatrix A μ _`, `(1, 2)` block `X = leadingBlockOffDiag A μ hμ`, `(2, 1)` block
`Xᴴ`, and `(2, 2)` block `quadOverLin X (leadingBlockSubmatrix A μ _)`. -/
private def borderedQuadOverLin {n k : ℕ} (A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜)
    (μ : ℕ) (hμ : μ + 1 ≤ n) : Matrix (Fin (μ + 1) × Fin k) (Fin (μ + 1) × Fin k) 𝕜 :=
  (fromBlocks (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ))
      (leadingBlockOffDiag A μ hμ) (leadingBlockOffDiag A μ hμ)ᴴ
      (quadOverLin (leadingBlockOffDiag A μ hμ)
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)))).submatrix
    (blockSuccEquiv μ k).symm (blockSuccEquiv μ k).symm

private lemma quadOverLin_eq_block_sub_leadingBlockSchur {n k : ℕ}
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    quadOverLin (leadingBlockOffDiag A μ hμ)
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) =
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur A μ hμ := by
  rw [leadingBlockSchur_def, quadOverLin_def, sub_sub_cancel]

private lemma posSemidef_borderedQuadOverLin {n k : ℕ}
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (borderedQuadOverLin A μ hμ).PosSemidef := by
  have hAμ : (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).PosDef :=
    posDef_leadingBlockSubmatrix hA μ (Nat.le_of_succ_le hμ)
  exact ((hAμ.posSemidef_fromBlocks_iff_quadOverLin_le _ _).mpr le_rfl).submatrix
    (blockSuccEquiv μ k).symm

private lemma block_borderedQuadOverLin_castSucc_castSucc {n k : ℕ}
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) (μ : ℕ) (hμ : μ + 1 ≤ n) (r s : Fin μ) :
    block (borderedQuadOverLin A μ hμ) r.castSucc s.castSucc =
      block A (Fin.castLE (Nat.le_of_succ_le hμ) r) (Fin.castLE (Nat.le_of_succ_le hμ) s) := by
  ext a b
  simp [borderedQuadOverLin, block_apply, blockSuccEquiv_symm_castSucc, leadingBlockSubmatrix_apply]

private lemma block_borderedQuadOverLin_castSucc_last {n k : ℕ}
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) (μ : ℕ) (hμ : μ + 1 ≤ n) (r : Fin μ) :
    block (borderedQuadOverLin A μ hμ) r.castSucc (Fin.last μ) =
      block A (Fin.castLE (Nat.le_of_succ_le hμ) r) ⟨μ, hμ⟩ := by
  ext a b
  simp [borderedQuadOverLin, block_apply, blockSuccEquiv_symm_castSucc, blockSuccEquiv_symm_last,
    leadingBlockOffDiag_apply]

private lemma block_borderedQuadOverLin_last_castSucc {n k : ℕ}
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.IsHermitian) (μ : ℕ) (hμ : μ + 1 ≤ n)
    (s : Fin μ) :
    block (borderedQuadOverLin A μ hμ) (Fin.last μ) s.castSucc =
      block A ⟨μ, hμ⟩ (Fin.castLE (Nat.le_of_succ_le hμ) s) := by
  ext a b
  simp [borderedQuadOverLin, block_apply, blockSuccEquiv_symm_castSucc, blockSuccEquiv_symm_last,
    conjTranspose_apply, leadingBlockOffDiag_apply, hA.apply]

private lemma block_borderedQuadOverLin_last_last {n k : ℕ}
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    block (borderedQuadOverLin A μ hμ) (Fin.last μ) (Fin.last μ) =
      quadOverLin (leadingBlockOffDiag A μ hμ)
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) := by
  ext a b
  simp [borderedQuadOverLin, block_apply, blockSuccEquiv_symm_last]

private lemma commute_block_borderedQuadOverLin {n k : ℕ}
    {A : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.IsHermitian) (μ : ℕ) (hμ : μ + 1 ≤ n)
    {M : Matrix (Fin k) (Fin k) 𝕜} (hcomm : ∀ i j, Commute (block A i j) M)
    (i j : Fin (μ + 1)) :
    Commute (block (borderedQuadOverLin A μ hμ) i j) M := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [block_borderedQuadOverLin_last_last, quadOverLin_eq_block_sub_leadingBlockSchur]
      exact (hcomm ⟨μ, hμ⟩ ⟨μ, hμ⟩).sub_left (commute_leadingBlockSchur hA μ hμ hcomm)
    | cast s =>
      rw [block_borderedQuadOverLin_last_castSucc hA]
      exact hcomm ⟨μ, hμ⟩ (Fin.castLE (Nat.le_of_succ_le hμ) s)
  | cast r =>
    induction j using Fin.lastCases with
    | last =>
      rw [block_borderedQuadOverLin_castSucc_last]
      exact hcomm (Fin.castLE (Nat.le_of_succ_le hμ) r) ⟨μ, hμ⟩
    | cast s =>
      rw [block_borderedQuadOverLin_castSucc_castSucc]
      exact hcomm (Fin.castLE (Nat.le_of_succ_le hμ) r) (Fin.castLE (Nat.le_of_succ_le hμ) s)

private lemma blockHadamard_borderedQuadOverLin_submatrix {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (blockHadamard (borderedQuadOverLin A μ hμ) (borderedQuadOverLin B μ hμ)).submatrix
        (blockSuccEquiv μ k) (blockSuccEquiv μ k) =
      fromBlocks (leadingBlockSubmatrix (blockHadamard A B) μ (Nat.le_of_succ_le hμ))
        (leadingBlockOffDiag (blockHadamard A B) μ hμ)
        (leadingBlockOffDiag (blockHadamard A B) μ hμ)ᴴ
        (quadOverLin (leadingBlockOffDiag A μ hμ)
            (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) *
          quadOverLin (leadingBlockOffDiag B μ hμ)
            (leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ))) := by
  have hC_herm : (blockHadamard A B).IsHermitian :=
    (posDef_blockHadamard_of_commute hA hB hcomm).isHermitian
  ext (⟨r, a⟩ | a) (⟨s, b⟩ | b)
  · simp only [submatrix_apply, blockSuccEquiv_apply_inl, fromBlocks_apply₁₁,
      leadingBlockSubmatrix_apply]
    rw [← block_apply (blockHadamard _ _), block_blockHadamard,
      block_borderedQuadOverLin_castSucc_castSucc, block_borderedQuadOverLin_castSucc_castSucc,
      ← block_blockHadamard, block_apply]
  · simp only [submatrix_apply, blockSuccEquiv_apply_inl, blockSuccEquiv_apply_inr,
      fromBlocks_apply₁₂, leadingBlockOffDiag_apply]
    rw [← block_apply (blockHadamard _ _), block_blockHadamard,
      block_borderedQuadOverLin_castSucc_last, block_borderedQuadOverLin_castSucc_last,
      ← block_blockHadamard, block_apply]
  · simp only [submatrix_apply, blockSuccEquiv_apply_inr, blockSuccEquiv_apply_inl,
      fromBlocks_apply₂₁, conjTranspose_apply, leadingBlockOffDiag_apply, hC_herm.apply]
    rw [← block_apply (blockHadamard _ _), block_blockHadamard,
      block_borderedQuadOverLin_last_castSucc hA.isHermitian,
      block_borderedQuadOverLin_last_castSucc hB.isHermitian, ← block_blockHadamard, block_apply]
  · simp only [submatrix_apply, blockSuccEquiv_apply_inr, fromBlocks_apply₂₂]
    rw [← block_apply (blockHadamard _ _), block_blockHadamard,
      block_borderedQuadOverLin_last_last, block_borderedQuadOverLin_last_last]

private lemma quadOverLin_blockHadamard_le {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    quadOverLin (leadingBlockOffDiag (blockHadamard A B) μ hμ)
        (leadingBlockSubmatrix (blockHadamard A B) μ (Nat.le_of_succ_le hμ)) ≤
      quadOverLin (leadingBlockOffDiag A μ hμ)
          (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)) *
        quadOverLin (leadingBlockOffDiag B μ hμ)
          (leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)) := by
  have hcomm_hat : ∀ i j r s : Fin (μ + 1),
      Commute (block (borderedQuadOverLin A μ hμ) i j)
        (block (borderedQuadOverLin B μ hμ) r s) := fun i j r s ↦
    (commute_block_borderedQuadOverLin hB.isHermitian μ hμ
      (fun u v ↦ (commute_block_borderedQuadOverLin hA.isHermitian μ hμ
        (fun x y ↦ hcomm x y u v) i j).symm) r s).symm
  have hhat_psd :
      (blockHadamard (borderedQuadOverLin A μ hμ) (borderedQuadOverLin B μ hμ)).PosSemidef :=
    posSemidef_blockHadamard_of_commute (posSemidef_borderedQuadOverLin hA μ hμ)
      (posSemidef_borderedQuadOverLin hB μ hμ) hcomm_hat
  have hfb_psd := hhat_psd.submatrix (blockSuccEquiv μ k)
  rw [blockHadamard_borderedQuadOverLin_submatrix hA hB hcomm μ hμ] at hfb_psd
  have hCμ_pd : (leadingBlockSubmatrix (blockHadamard A B) μ (Nat.le_of_succ_le hμ)).PosDef :=
    posDef_leadingBlockSubmatrix (posDef_blockHadamard_of_commute hA hB hcomm) μ
      (Nat.le_of_succ_le hμ)
  exact (hCμ_pd.posSemidef_fromBlocks_iff_quadOverLin_le _ _).mp hfb_psd

/-- **Lower Loewner sandwich for commuting leading block Schur complements**: if `A` and `B` are
positive definite with pairwise commuting `k × k` blocks, then
`leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ ≤`
`block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ`. -/
theorem leadingBlockSchur_mul_le_block_mul {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ ≤
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ := by
  have hSB_psd : (leadingBlockSchur B μ hμ).PosSemidef :=
    (posDef_leadingBlockSchur hB μ hμ).posSemidef
  have hdiff_psd : (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur A μ hμ).PosSemidef :=
    Matrix.le_iff.mp (leadingBlockSchur_le_block hA μ hμ)
  have hcomm_Aμ_SB : Commute (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩) (leadingBlockSchur B μ hμ) :=
    (commute_leadingBlockSchur hB.isHermitian μ hμ
      fun r s ↦ (hcomm ⟨μ, hμ⟩ ⟨μ, hμ⟩ r s).symm).symm
  have hcomm_SA_SB : Commute (leadingBlockSchur A μ hμ) (leadingBlockSchur B μ hμ) :=
    (commute_leadingBlockSchur hB.isHermitian μ hμ fun r s ↦
      (commute_leadingBlockSchur hA.isHermitian μ hμ fun i j ↦ hcomm i j r s).symm).symm
  rw [Matrix.le_iff, ← Matrix.sub_mul]
  exact posSemidef_mul_of_commute hdiff_psd hSB_psd (hcomm_Aμ_SB.sub_left hcomm_SA_SB)

/-- **Block-Hadamard Schur complement Loewner inequality**: for positive definite block matrices
`A` and `B` with pairwise commuting `k × k` blocks and `μ + 1 ≤ n`,
`block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ +`
`block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur A μ hμ ≤`
`leadingBlockSchur (blockHadamard A B) μ hμ + leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ`.
-/
theorem blockHadamard_leadingBlockSchur_ineq {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ +
        block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur A μ hμ ≤
      leadingBlockSchur (blockHadamard A B) μ hμ +
        leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ := by
  have hQ_le := quadOverLin_blockHadamard_le hA hB hcomm μ hμ
  rw [quadOverLin_eq_block_sub_leadingBlockSchur (blockHadamard A B) μ hμ,
    quadOverLin_eq_block_sub_leadingBlockSchur A μ hμ,
    quadOverLin_eq_block_sub_leadingBlockSchur B μ hμ, block_blockHadamard] at hQ_le
  have hcomm_SA_Bμ : Commute (leadingBlockSchur A μ hμ) (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩) :=
    commute_leadingBlockSchur hA.isHermitian μ hμ fun i j ↦ hcomm i j ⟨μ, hμ⟩ ⟨μ, hμ⟩
  rw [Matrix.le_iff] at hQ_le ⊢
  have hsub_eq :
      leadingBlockSchur (blockHadamard A B) μ hμ +
          leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ -
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ +
          block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur A μ hμ) =
        (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur A μ hμ) *
            (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ - leadingBlockSchur B μ hμ) -
          (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ -
            leadingBlockSchur (blockHadamard A B) μ hμ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hcomm_SA_Bμ.eq]
    abel
  rwa [hsub_eq]

/-- **Upper Loewner sandwich for commuting leading block Schur complements**: if `A` and `B` are
positive definite with pairwise commuting `k × k` blocks, then
`block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ ≤ leadingBlockSchur (blockHadamard A B) μ hμ`.
-/
theorem block_mul_leadingBlockSchur_le_blockHadamard {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ ≤
      leadingBlockSchur (blockHadamard A B) μ hμ := by
  have hcomm_SA_SB : Commute (leadingBlockSchur A μ hμ) (leadingBlockSchur B μ hμ) :=
    (commute_leadingBlockSchur hB.isHermitian μ hμ fun r s ↦
      (commute_leadingBlockSchur hA.isHermitian μ hμ fun i j ↦ hcomm i j r s).symm).symm
  have hlow : leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ ≤
      block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur A μ hμ := by
    rw [hcomm_SA_SB.eq]
    exact leadingBlockSchur_mul_le_block_mul hB hA (fun r s i j ↦ (hcomm i j r s).symm) μ hμ
  have hsum := blockHadamard_leadingBlockSchur_ineq hA hB hcomm μ hμ
  exact le_of_add_le_add_right ((add_le_add_right hlow _).trans hsum)

/-- **One-step block-Hadamard determinant ratio inequality**: for positive definite block matrices
`A` and `B` with pairwise commuting `k × k` blocks and `μ + 1 ≤ n`, applying Lin's four-matrix
determinant inequality to `blockHadamard_leadingBlockSchur_ineq` yields
`det A_{μμ} * det B_{μ+1} / det B_μ + det B_{μμ} * det A_{μ+1} / det A_μ ≤
  det (A □ B)_{μ+1} / det (A □ B)_μ + det (A_{μ+1} * B_{μ+1}) / det (A_μ * B_μ)`. -/
theorem blockHadamard_det_ratio_ineq {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) (μ : ℕ) (hμ : μ + 1 ≤ n) :
    (block A ⟨μ, hμ⟩ ⟨μ, hμ⟩).det * (leadingBlockSubmatrix B (μ + 1) hμ).det /
        (leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det +
      (block B ⟨μ, hμ⟩ ⟨μ, hμ⟩).det * (leadingBlockSubmatrix A (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ)).det ≤
      (leadingBlockSubmatrix (blockHadamard A B) (μ + 1) hμ).det /
        (leadingBlockSubmatrix (blockHadamard A B) μ (Nat.le_of_succ_le hμ)).det +
      (leadingBlockSubmatrix A (μ + 1) hμ * leadingBlockSubmatrix B (μ + 1) hμ).det /
        (leadingBlockSubmatrix A μ (Nat.le_of_succ_le hμ) *
          leadingBlockSubmatrix B μ (Nat.le_of_succ_le hμ)).det := by
  have hcomm_SA_SB : Commute (leadingBlockSchur A μ hμ) (leadingBlockSchur B μ hμ) :=
    (commute_leadingBlockSchur hB.isHermitian μ hμ fun r s ↦
      (commute_leadingBlockSchur hA.isHermitian μ hμ fun i j ↦ hcomm i j r s).symm).symm
  have hY : (leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ).PosSemidef :=
    posSemidef_mul_of_commute (posDef_leadingBlockSchur hA μ hμ).posSemidef
      (posDef_leadingBlockSchur hB μ hμ).posSemidef hcomm_SA_SB
  have hYW : leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ ≤
      block A ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur B μ hμ :=
    leadingBlockSchur_mul_le_block_mul hA hB hcomm μ hμ
  have hYZ : leadingBlockSchur A μ hμ * leadingBlockSchur B μ hμ ≤
      block B ⟨μ, hμ⟩ ⟨μ, hμ⟩ * leadingBlockSchur A μ hμ := by
    rw [hcomm_SA_SB.eq]
    exact leadingBlockSchur_mul_le_block_mul hB hA (fun r s i j ↦ (hcomm i j r s).symm) μ hμ
  have hsum := blockHadamard_leadingBlockSchur_ineq hA hB hcomm μ hμ
  have hdet := hY.det_add_det_le_det_add_det hYW hYZ hsum
  have hAB_pd : (blockHadamard A B).PosDef := posDef_blockHadamard_of_commute hA hB hcomm
  simp only [Matrix.det_mul, det_leadingBlockSchur_eq_div hA μ hμ,
    det_leadingBlockSchur_eq_div hB μ hμ, det_leadingBlockSchur_eq_div hAB_pd μ hμ] at hdet
  rw [div_mul_div_comm, ← mul_div_assoc, ← mul_div_assoc] at hdet
  simpa only [Matrix.det_mul] using hdet

end CommutingBlockSchur

/-! ### 2. Lin's Block-Hadamard Oppenheim Inequality -/

section LinTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

private def linFactor {n k : ℕ} (A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜)
    (j : ℕ) (hj : j + 2 ≤ n) : 𝕜 :=
  (block A ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩).det *
      (leadingBlockSubmatrix A (j + 1) (by omega)).det /
      (leadingBlockSubmatrix A (j + 2) hj).det +
    (block B ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩).det *
      (leadingBlockSubmatrix B (j + 1) (by omega)).det /
      (leadingBlockSubmatrix B (j + 2) hj).det - 1

private lemma linFactor_nonneg {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (j : ℕ) (hj : j + 2 ≤ n) : 0 ≤ linFactor A B j hj := by
  have hfA := one_le_fischer_block_ratio hA (j + 1) hj
  have hfB := one_le_fischer_block_ratio hB (j + 1) hj
  have h1 : (1 : 𝕜) ≤ linFactor A B j hj := by
    have h3 := sub_le_sub_right (add_le_add hfA hfB) (1 : 𝕜)
    simpa only [linFactor, add_sub_cancel_right] using h3
  exact (zero_le_one (α := 𝕜)).trans h1

private lemma lin_blockHadamard_step {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s))
    (t : ℕ) (ht : t + 2 ≤ n) :
    (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det *
        linFactor A B t ht ≤
      (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
          (leadingBlockSubmatrix (blockHadamard A B) (t + 1) (by omega)).det *
        (leadingBlockSubmatrix A (t + 1) (by omega) *
          leadingBlockSubmatrix B (t + 1) (by omega)).det := by
  have ht1 : t + 1 ≤ n := by omega
  have hratio := blockHadamard_det_ratio_ineq hA hB hcomm (t + 1) ht
  have hA1 : 0 < (leadingBlockSubmatrix A (t + 1) ht1).det :=
    leadingBlockSubmatrix_det_pos hA (t + 1) ht1
  have hB1 : 0 < (leadingBlockSubmatrix B (t + 1) ht1).det :=
    leadingBlockSubmatrix_det_pos hB (t + 1) ht1
  have hA2 : 0 < (leadingBlockSubmatrix A (t + 2) ht).det :=
    leadingBlockSubmatrix_det_pos hA (t + 2) ht
  have hB2 : 0 < (leadingBlockSubmatrix B (t + 2) ht).det :=
    leadingBlockSubmatrix_det_pos hB (t + 2) ht
  have hC1 : 0 < (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det :=
    leadingBlockSubmatrix_det_pos (posDef_blockHadamard_of_commute hA hB hcomm) (t + 1) ht1
  have hAB1_nonneg : 0 ≤
      (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det := by
    rw [Matrix.det_mul]; exact mul_nonneg hA1.le hB1.le
  have hmul := mul_le_mul_of_nonneg_right hratio hAB1_nonneg
  have hsub := sub_le_sub_right hmul
    (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det
  have hA1_ne : (leadingBlockSubmatrix A (t + 1) ht1).det ≠ 0 := hA1.ne'
  have hB1_ne : (leadingBlockSubmatrix B (t + 1) ht1).det ≠ 0 := hB1.ne'
  have hA2_ne : (leadingBlockSubmatrix A (t + 2) ht).det ≠ 0 := hA2.ne'
  have hB2_ne : (leadingBlockSubmatrix B (t + 2) ht).det ≠ 0 := hB2.ne'
  have hC1_ne : (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det ≠ 0 := hC1.ne'
  have hlhs :
      ((block A ⟨t + 1, ht⟩ ⟨t + 1, ht⟩).det * (leadingBlockSubmatrix B (t + 2) ht).det /
          (leadingBlockSubmatrix B (t + 1) ht1).det +
        (block B ⟨t + 1, ht⟩ ⟨t + 1, ht⟩).det * (leadingBlockSubmatrix A (t + 2) ht).det /
          (leadingBlockSubmatrix A (t + 1) ht1).det) *
        (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det -
        (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det =
      (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det *
        linFactor A B t ht := by
    simp only [linFactor, Matrix.det_mul]
    field_simp [hA1_ne, hB1_ne, hA2_ne, hB2_ne]
  have hrhs :
      ((leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
          (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det +
        (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det /
          (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det) *
        (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det -
        (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det =
      (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
          (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det *
        (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det := by
    simp only [Matrix.det_mul]
    field_simp [hA1_ne, hB1_ne, hC1_ne]
    ring
  rw [hlhs, hrhs] at hsub
  exact hsub

private lemma lin_blockHadamard_leading {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s))
    (t : ℕ) (ht : t + 1 ≤ n) :
    (leadingBlockSubmatrix A (t + 1) ht * leadingBlockSubmatrix B (t + 1) ht).det *
      ∏ μ : Fin t, linFactor A B μ.1 (by omega) ≤
      (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht).det := by
  induction t with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Matrix.det_mul]
    rw [leadingBlockSubmatrix_one_det, leadingBlockSubmatrix_one_det,
      leadingBlockSubmatrix_one_det, ← Matrix.det_mul, ← block_blockHadamard]
  | succ t ih =>
    have ht1 : t + 1 ≤ n := by omega
    have hprod_nonneg : 0 ≤ ∏ μ : Fin t, linFactor A B μ.1 (by omega) :=
      Finset.prod_nonneg fun μ _ ↦ linFactor_nonneg hA hB μ.1 (by omega)
    have hstep := lin_blockHadamard_step hA hB hcomm t ht
    have hC1_pos : 0 < (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det :=
      leadingBlockSubmatrix_det_pos (posDef_blockHadamard_of_commute hA hB hcomm) (t + 1) ht1
    have hC2_pos : 0 < (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det :=
      leadingBlockSubmatrix_det_pos (posDef_blockHadamard_of_commute hA hB hcomm) (t + 2) ht
    have hC_ratio_nonneg : 0 ≤
        (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
          (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det :=
      div_nonneg hC2_pos.le hC1_pos.le
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      (leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det *
          ((∏ μ : Fin t, linFactor A B μ.1 (by omega)) * linFactor A B t ht)
          = ((leadingBlockSubmatrix A (t + 2) ht * leadingBlockSubmatrix B (t + 2) ht).det *
              linFactor A B t ht) *
              ∏ μ : Fin t, linFactor A B μ.1 (by omega) := by ring
      _ ≤ ((leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
              (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det *
            (leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det) *
            ∏ μ : Fin t, linFactor A B μ.1 (by omega) :=
          mul_le_mul_of_nonneg_right hstep hprod_nonneg
      _ = (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
            (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det *
          ((leadingBlockSubmatrix A (t + 1) ht1 * leadingBlockSubmatrix B (t + 1) ht1).det *
            ∏ μ : Fin t, linFactor A B μ.1 (by omega)) := by ring
      _ ≤ (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det /
            (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det *
            (leadingBlockSubmatrix (blockHadamard A B) (t + 1) ht1).det :=
          mul_le_mul_of_nonneg_left (ih ht1) hC_ratio_nonneg
      _ = (leadingBlockSubmatrix (blockHadamard A B) (t + 2) ht).det :=
          div_mul_cancel₀ _ hC1_pos.ne'

/-- **Lin's block-Hadamard Oppenheim inequality (Lin 2014)**: for positive definite block matrices
`A, B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` such that every `k × k` block of `A` commutes
with every `k × k` block of `B`,
$$\det(\mathbf{A} \mathbf{B}) \prod_{\mu=2}^n
  \left(\frac{\det A_{\mu\mu} \det \mathbf{A}_{\mu-1}}{\det \mathbf{A}_\mu}
    + \frac{\det B_{\mu\mu} \det \mathbf{B}_{\mu-1}}{\det \mathbf{B}_\mu} - 1\right)
  \le \det(\mathbf{A} \,\Box\, \mathbf{B}).$$ -/
theorem lin_blockHadamard_ineq {n k : ℕ}
    {A B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜}
    (hA : A.PosDef) (hB : B.PosDef)
    (hcomm : ∀ i j r s : Fin n, Commute (block A i j) (block B r s)) :
    (A * B).det *
      ∏ μ : Fin (n - 1),
        ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
            (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
          (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
            (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
            (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1) ≤
      (blockHadamard A B).det := by
  cases n with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ m =>
    have hlead := lin_blockHadamard_leading hA hB hcomm m le_rfl
    simp only [leadingBlockSubmatrix_full] at hlead
    have hprod_eq :
        ∏ μ : Fin (m + 1 - 1), linFactor A B μ.1 (by omega) =
          ∏ μ : Fin m, linFactor A B μ.1 (by omega) :=
      Fintype.prod_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ fun μ ↦ by
        simp only [finCongr_apply, Fin.val_cast]
    change (A * B).det * ∏ μ : Fin (m + 1 - 1), linFactor A B μ.1 (by omega) ≤ _
    rw [hprod_eq]
    exact hlead

end LinTheorem

/-! ### 3. Non-Vacuity and Non-Commuting Contrast Witnesses -/

section Witnesses

/-- Helper: `2 × 2` symmetric circulant matrix `[[a, b], [b, a]]`. -/
private def circ2 {𝕜 : Type*} (a b : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of ![![a, b], ![b, a]]

private lemma commute_circ2 {𝕜 : Type*} [CommSemiring 𝕜] (a b c d : 𝕜) :
    Commute (circ2 a b) (circ2 c d) := by
  rw [Commute, SemiconjBy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circ2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Concrete `2 × 2` block matrix with `2 × 2` non-diagonal symmetric circulant blocks:
`A₀₀ = [[3, -1], [-1, 3]]`, `A₀₁ = A₁₀ = [[1, 1], [1, 1]]`, `A₁₁ = [[4, 2], [2, 4]]`. -/
def linWitnessA (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | ⟨0, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
    | ⟨0, _⟩, ⟨1, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
    | ⟨1, _⟩, ⟨0, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
    | ⟨1, _⟩, ⟨1, _⟩ => ![![(4 : 𝕜), 2], ![2, 4]] p.2 q.2

/-- Definitional expansion of `linWitnessA`. -/
theorem linWitnessA_def (𝕜 : Type*) [RCLike 𝕜] :
    linWitnessA 𝕜 = Matrix.of fun p q ↦
      match p.1, q.1 with
      | ⟨0, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨0, _⟩, ⟨1, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
      | ⟨1, _⟩, ⟨0, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
      | ⟨1, _⟩, ⟨1, _⟩ => ![![(4 : 𝕜), 2], ![2, 4]] p.2 q.2 := by rfl

/-- Entrywise evaluation of `linWitnessA`. -/
@[simp, grind =]
theorem linWitnessA_apply {𝕜 : Type*} [RCLike 𝕜] (p q : Fin 2 × Fin 2) :
    linWitnessA 𝕜 p q =
      match p.1, q.1 with
      | ⟨0, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨0, _⟩, ⟨1, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
      | ⟨1, _⟩, ⟨0, _⟩ => ![![(1 : 𝕜), 1], ![1, 1]] p.2 q.2
      | ⟨1, _⟩, ⟨1, _⟩ => ![![(4 : 𝕜), 2], ![2, 4]] p.2 q.2 := by rfl

/-- Concrete `2 × 2` block matrix with `2 × 2` non-diagonal symmetric circulant blocks commuting
with every block of `linWitnessA`: `B₀₀ = [[4, -2], [-2, 4]]`, `B₀₁ = B₁₀ = [[3, -1], [-1, 3]]`,
`B₁₁ = [[6, -2], [-2, 6]]`. -/
def linWitnessB (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | ⟨0, _⟩, ⟨0, _⟩ => ![![(4 : 𝕜), -2], ![-2, 4]] p.2 q.2
    | ⟨0, _⟩, ⟨1, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
    | ⟨1, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
    | ⟨1, _⟩, ⟨1, _⟩ => ![![(6 : 𝕜), -2], ![-2, 6]] p.2 q.2

/-- Definitional expansion of `linWitnessB`. -/
theorem linWitnessB_def (𝕜 : Type*) [RCLike 𝕜] :
    linWitnessB 𝕜 = Matrix.of fun p q ↦
      match p.1, q.1 with
      | ⟨0, _⟩, ⟨0, _⟩ => ![![(4 : 𝕜), -2], ![-2, 4]] p.2 q.2
      | ⟨0, _⟩, ⟨1, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨1, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨1, _⟩, ⟨1, _⟩ => ![![(6 : 𝕜), -2], ![-2, 6]] p.2 q.2 := by rfl

/-- Entrywise evaluation of `linWitnessB`. -/
@[simp, grind =]
theorem linWitnessB_apply {𝕜 : Type*} [RCLike 𝕜] (p q : Fin 2 × Fin 2) :
    linWitnessB 𝕜 p q =
      match p.1, q.1 with
      | ⟨0, _⟩, ⟨0, _⟩ => ![![(4 : 𝕜), -2], ![-2, 4]] p.2 q.2
      | ⟨0, _⟩, ⟨1, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨1, _⟩, ⟨0, _⟩ => ![![(3 : 𝕜), -1], ![-1, 3]] p.2 q.2
      | ⟨1, _⟩, ⟨1, _⟩ => ![![(6 : 𝕜), -2], ![-2, 6]] p.2 q.2 := by rfl

/-- Concrete `2 × 2` positive-definite diagonal block matrix `diag(2, 1, 2, 1)` whose diagonal
blocks do not commute with those of `linWitnessA`. -/
def linNoncommWitnessB (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  diagonal fun p : Fin 2 × Fin 2 ↦ if p.2 = 0 then (2 : 𝕜) else 1

/-- Definitional expansion of `linNoncommWitnessB`. -/
theorem linNoncommWitnessB_def (𝕜 : Type*) [RCLike 𝕜] :
    linNoncommWitnessB 𝕜 =
      diagonal fun p : Fin 2 × Fin 2 ↦ if p.2 = 0 then (2 : 𝕜) else 1 := by rfl

/-- Entrywise evaluation of `linNoncommWitnessB`. -/
@[simp, grind =]
theorem linNoncommWitnessB_apply {𝕜 : Type*} [RCLike 𝕜] (p q : Fin 2 × Fin 2) :
    linNoncommWitnessB 𝕜 p q =
      diagonal (fun r : Fin 2 × Fin 2 ↦ if r.2 = 0 then (2 : 𝕜) else 1) p q := by rfl

private lemma star_mul_self_nonneg {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 0 ≤ star z * z := by
  simp [RCLike.star_def, RCLike.conj_mul]

private lemma star_mul_self_pos {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : z ≠ 0) :
    (0 : 𝕜) < star z * z := by
  simpa [RCLike.star_def, RCLike.conj_mul] using
    (RCLike.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz)) :
      (0 : 𝕜) < ((‖z‖ ^ 2 : ℝ) : 𝕜))

private lemma pos_of_sum_four_sq {𝕜 : Type*} [RCLike 𝕜] {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    {z₁ z₂ z₃ z₄ : 𝕜} (hne : z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 ∨ z₄ ≠ 0) :
    (0 : 𝕜) < (c₁ : 𝕜) * (star z₁ * z₁) + (c₂ : 𝕜) * (star z₂ * z₂) +
      (c₃ : 𝕜) * (star z₃ * z₃) + (c₄ : 𝕜) * (star z₄ * z₄) := by
  have h1 : 0 ≤ (c₁ : 𝕜) * (star z₁ * z₁) :=
    mul_nonneg (RCLike.ofReal_pos.mpr hc₁).le (star_mul_self_nonneg z₁)
  have h2 : 0 ≤ (c₂ : 𝕜) * (star z₂ * z₂) :=
    mul_nonneg (RCLike.ofReal_pos.mpr hc₂).le (star_mul_self_nonneg z₂)
  have h3 : 0 ≤ (c₃ : 𝕜) * (star z₃ * z₃) :=
    mul_nonneg (RCLike.ofReal_pos.mpr hc₃).le (star_mul_self_nonneg z₃)
  have h4 : 0 ≤ (c₄ : 𝕜) * (star z₄ * z₄) :=
    mul_nonneg (RCLike.ofReal_pos.mpr hc₄).le (star_mul_self_nonneg z₄)
  rcases hne with hz | hz | hz | hz
  · have hp : 0 < (c₁ : 𝕜) * (star z₁ * z₁) :=
      mul_pos (RCLike.ofReal_pos.mpr hc₁) (star_mul_self_pos hz)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp h2) h3) h4
  · have hp : 0 < (c₂ : 𝕜) * (star z₂ * z₂) :=
      mul_pos (RCLike.ofReal_pos.mpr hc₂) (star_mul_self_pos hz)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 hp) h3) h4
  · have hp : 0 < (c₃ : 𝕜) * (star z₃ * z₃) :=
      mul_pos (RCLike.ofReal_pos.mpr hc₃) (star_mul_self_pos hz)
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (add_nonneg h1 h2) hp) h4
  · have hp : 0 < (c₄ : 𝕜) * (star z₄ * z₄) :=
      mul_pos (RCLike.ofReal_pos.mpr hc₄) (star_mul_self_pos hz)
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h1 h2) h3) hp

private lemma exists_ne_zero_uv {𝕜 : Type*} [RCLike 𝕜] {x : Fin 2 × Fin 2 → 𝕜} (hx : x ≠ 0) :
    (x (0, 0) + x (0, 1) + (x (1, 0) + x (1, 1))) ≠ 0 ∨
      (x (1, 0) + x (1, 1)) ≠ 0 ∨
      (x (0, 0) - x (0, 1)) ≠ 0 ∨
      (x (1, 0) - x (1, 1)) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' : x (0, 0) + x (0, 1) = 0 := by
    rw [h2, add_zero] at h1; exact h1
  have h00 : x (0, 0) = 0 := by
    have hsum : (2 : 𝕜) * x (0, 0) = 0 := by
      calc (2 : 𝕜) * x (0, 0) = (x (0, 0) + x (0, 1)) + (x (0, 0) - x (0, 1)) := by ring
        _ = 0 := by rw [h1', h3, add_zero]
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have h01 : x (0, 1) = 0 := by
    rw [h00, zero_add] at h1'; exact h1'
  have h10 : x (1, 0) = 0 := by
    have hsum : (2 : 𝕜) * x (1, 0) = 0 := by
      calc (2 : 𝕜) * x (1, 0) = (x (1, 0) + x (1, 1)) + (x (1, 0) - x (1, 1)) := by ring
        _ = 0 := by rw [h2, h4, add_zero]
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have h11 : x (1, 1) = 0 := by
    rw [h10, zero_add] at h2; exact h2
  exact hx (funext fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> assumption)

private lemma posDef_linWitnessA (𝕜 : Type*) [RCLike 𝕜] : (linWitnessA 𝕜).PosDef := by
  have hH : (linWitnessA 𝕜).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> simp
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (linWitnessA 𝕜 *ᵥ x) =
        ((1 : ℝ) : 𝕜) * (star (x (0, 0) + x (0, 1) + (x (1, 0) + x (1, 1))) *
            (x (0, 0) + x (0, 1) + (x (1, 0) + x (1, 1)))) +
          ((2 : ℝ) : 𝕜) * (star (x (1, 0) + x (1, 1)) * (x (1, 0) + x (1, 1))) +
          ((2 : ℝ) : 𝕜) * (star (x (0, 0) - x (0, 1)) * (x (0, 0) - x (0, 1))) +
          ((1 : ℝ) : 𝕜) * (star (x (1, 0) - x (1, 1)) * (x (1, 0) - x (1, 1))) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, linWitnessA_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_add, star_sub]
    push_cast; ring
  rw [hquad]
  exact pos_of_sum_four_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (exists_ne_zero_uv hx)

private lemma posDef_linWitnessB (𝕜 : Type*) [RCLike 𝕜] : (linWitnessB 𝕜).PosDef := by
  have hH : (linWitnessB 𝕜).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> simp
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (linWitnessB 𝕜 *ᵥ x) =
        ((1 : ℝ) : 𝕜) * (star (x (0, 0) + x (0, 1) + (x (1, 0) + x (1, 1))) *
            (x (0, 0) + x (0, 1) + (x (1, 0) + x (1, 1)))) +
          ((1 : ℝ) : 𝕜) * (star (x (1, 0) + x (1, 1)) * (x (1, 0) + x (1, 1))) +
          ((1 : ℝ) : 𝕜) * (star (x (0, 0) - x (0, 1)) * (x (0, 0) - x (0, 1))) +
          ((2 : ℝ) : 𝕜) * (star (x (1, 0) - x (1, 1)) * (x (1, 0) - x (1, 1))) +
          ((2 : ℝ) : 𝕜) * (star (x (0, 0) - x (0, 1) + (x (1, 0) - x (1, 1))) *
            (x (0, 0) - x (0, 1) + (x (1, 0) - x (1, 1)))) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, linWitnessB_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_add, star_sub]
    push_cast; ring
  rw [hquad]
  have hpos4 := pos_of_sum_four_sq (𝕜 := 𝕜) (c₁ := 1) (c₂ := 1) (c₃ := 1) (c₄ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (exists_ne_zero_uv hx)
  have h5 : 0 ≤ ((2 : ℝ) : 𝕜) * (star (x (0, 0) - x (0, 1) + (x (1, 0) - x (1, 1))) *
      (x (0, 0) - x (0, 1) + (x (1, 0) - x (1, 1)))) :=
    mul_nonneg (RCLike.ofReal_pos.mpr (by norm_num)).le (star_mul_self_nonneg _)
  exact add_pos_of_pos_of_nonneg hpos4 h5

private lemma det_from_inv_fin2 {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hA : A.PosDef)
    (inv0 : Matrix (Fin 2) (Fin 2) 𝕜)
    (hinv : leadingBlockSubmatrix A 1 (by omega) *
        inv0.submatrix Prod.snd Prod.snd = 1)
    {d0 dS : 𝕜}
    (hd0 : (block A 0 0).det = d0)
    (hdS : (block A 1 1 - (block A 0 1)ᴴ * inv0 * block A 0 1).det = dS) :
    A.det = d0 * dS := by
  have hfull : A = leadingBlockSubmatrix A 2 le_rfl := (leadingBlockSubmatrix_full A le_rfl).symm
  rw [hfull, det_leadingBlockSubmatrix_succ hA 1 le_rfl, leadingBlockSubmatrix_one_det]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [h0, hd0]
  congr 1
  have hinv_eq : (leadingBlockSubmatrix A 1 (by omega))⁻¹ = inv0.submatrix Prod.snd Prod.snd :=
    Matrix.inv_eq_right_inv hinv
  have hschur : leadingBlockSchur A 1 le_rfl =
      block A 1 1 - (block A 0 1)ᴴ * inv0 * block A 0 1 := by
    rw [leadingBlockSchur_def, hinv_eq]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      conjTranspose_apply, leadingBlockOffDiag_apply, submatrix_apply, block_apply]
    rfl
  rw [hschur, hdS]

/-- **Non-vacuity and strict-inequality witness for Lin's block-Hadamard Oppenheim inequality**:
`linWitnessA 𝕜` and `linWitnessB 𝕜` are positive definite `2 × 2` block matrices with non-diagonal
`2 × 2` blocks whose blocks pairwise commute, and they achieve strict inequality
`28672 < 30720` in `lin_blockHadamard_ineq`. -/
theorem lin_blockHadamard_nonvacuity_witness (𝕜 : Type*) [RCLike 𝕜] :
    let A := linWitnessA 𝕜
    let B := linWitnessB 𝕜
    A.PosDef ∧ B.PosDef ∧
      (∀ i j r s : Fin 2, Commute (block A i j) (block B r s)) ∧
      (∀ i j : Fin 2, block A i j 0 1 ≠ 0) ∧
      (∀ r s : Fin 2, block B r s 0 1 ≠ 0) ∧
      (A * B).det *
          ∏ μ : Fin (2 - 1),
            ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
              (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1) = 28672 ∧
      (blockHadamard A B).det = 30720 ∧
      (A * B).det *
          ∏ μ : Fin (2 - 1),
            ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
              (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1) <
        (blockHadamard A B).det := by
  dsimp only
  let A := linWitnessA 𝕜
  let B := linWitnessB 𝕜
  have hA_pd : A.PosDef := posDef_linWitnessA 𝕜
  have hB_pd : B.PosDef := posDef_linWitnessB 𝕜
  have hA_blk : ∀ i j : Fin 2, ∃ a b : 𝕜, block A i j = circ2 a b := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ⟨3, -1, by ext a b; fin_cases a <;> fin_cases b <;> simp [A, circ2]⟩
    · exact ⟨1, 1, by ext a b; fin_cases a <;> fin_cases b <;> simp [A, circ2]⟩
    · exact ⟨1, 1, by ext a b; fin_cases a <;> fin_cases b <;> simp [A, circ2]⟩
    · exact ⟨4, 2, by ext a b; fin_cases a <;> fin_cases b <;> simp [A, circ2]⟩
  have hB_blk : ∀ r s : Fin 2, ∃ c d : 𝕜, block B r s = circ2 c d := fun r s ↦ by
    fin_cases r <;> fin_cases s
    · exact ⟨4, -2, by ext a b; fin_cases a <;> fin_cases b <;> simp [B, circ2]⟩
    · exact ⟨3, -1, by ext a b; fin_cases a <;> fin_cases b <;> simp [B, circ2]⟩
    · exact ⟨3, -1, by ext a b; fin_cases a <;> fin_cases b <;> simp [B, circ2]⟩
    · exact ⟨6, -2, by ext a b; fin_cases a <;> fin_cases b <;> simp [B, circ2]⟩
  have hcomm : ∀ i j r s : Fin 2, Commute (block A i j) (block B r s) := fun i j r s ↦ by
    obtain ⟨a, b, hAb⟩ := hA_blk i j
    obtain ⟨c, d, hBb⟩ := hB_blk r s
    rw [hAb, hBb]; exact commute_circ2 a b c d
  have hA_nondiag : ∀ i j : Fin 2, block A i j 0 1 ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB_nondiag : ∀ r s : Fin 2, block B r s 0 1 ≠ 0 := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> simp [B]
  have hA00_det : (block A 0 0).det = 8 := by
    simp [A, det_fin_two]; norm_num
  have hA11_det : (block A 1 1).det = 12 := by
    simp [A, det_fin_two]; norm_num
  have hB00_det : (block B 0 0).det = 12 := by
    simp [B, det_fin_two]; norm_num
  have hB11_det : (block B 1 1).det = 32 := by
    simp [B, det_fin_two]; norm_num
  have hA_det : A.det = 64 := by
    have hinv : leadingBlockSubmatrix A 1 (by omega) *
        (Matrix.of ![![(3 : 𝕜) / 8, 1 / 8], ![1 / 8, 3 / 8]]).submatrix Prod.snd Prod.snd = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
        simp [A, Matrix.mul_apply, Fintype.sum_prod_type] <;> norm_num
    have hdS : (block A 1 1 - (block A 0 1)ᴴ *
        Matrix.of ![![(3 : 𝕜) / 8, 1 / 8], ![1 / 8, 3 / 8]] * block A 0 1).det = 8 := by
      simp [A, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    simpa only [show (8 : 𝕜) * 8 = 64 by norm_num] using det_from_inv_fin2 hA_pd _ hinv hA00_det hdS
  have hB_det : B.det = 128 := by
    have hinv : leadingBlockSubmatrix B 1 (by omega) *
        (Matrix.of ![![(1 : 𝕜) / 3, 1 / 6], ![1 / 6, 1 / 3]]).submatrix Prod.snd Prod.snd = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
        simp [B, Matrix.mul_apply, Fintype.sum_prod_type] <;> norm_num
    have hdS : (block B 1 1 - (block B 0 1)ᴴ *
        Matrix.of ![![(1 : 𝕜) / 3, 1 / 6], ![1 / 6, 1 / 3]] * block B 0 1).det = 32 / 3 := by
      simp [B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    simpa only [show (12 : 𝕜) * (32 / 3) = 128 by norm_num] using
      det_from_inv_fin2 hB_pd _ hinv hB00_det hdS
  have hC_pd : (blockHadamard A B).PosDef := posDef_blockHadamard_of_commute hA_pd hB_pd hcomm
  have hC_det : (blockHadamard A B).det = 30720 := by
    have hC00_det : (block (blockHadamard A B) 0 0).det = 96 := by
      rw [block_blockHadamard, Matrix.det_mul, hA00_det, hB00_det]; norm_num
    have hinv : leadingBlockSubmatrix (blockHadamard A B) 1 (by omega) *
        (Matrix.of ![![(7 : 𝕜) / 48, 5 / 48], ![5 / 48, 7 / 48]]).submatrix Prod.snd Prod.snd =
          1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
        simp [A, B, Matrix.mul_apply, Fintype.sum_prod_type, leadingBlockSubmatrix_apply,
          blockHadamard_def] <;> norm_num
    have hdS : (block (blockHadamard A B) 1 1 - (block (blockHadamard A B) 0 1)ᴴ *
        Matrix.of ![![(7 : 𝕜) / 48, 5 / 48], ![5 / 48, 7 / 48]] *
          block (blockHadamard A B) 0 1).det = 320 := by
      simp [A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, block_blockHadamard, map_ofNat]
      norm_num
    simpa only [show (96 : 𝕜) * 320 = 30720 by norm_num] using
      det_from_inv_fin2 hC_pd _ hinv hC00_det hdS
  have hlhs :
      (A * B).det *
        ∏ μ : Fin (2 - 1),
          ((block A ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix A (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix A (μ.1 + 2) (by omega)).det +
            (block B ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix B (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix B (μ.1 + 2) (by omega)).det - 1) = 28672 := by
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add, leadingBlockSubmatrix_full, Matrix.det_mul]
    rw [leadingBlockSubmatrix_one_det A (by omega), leadingBlockSubmatrix_one_det B (by omega)]
    change A.det * B.det *
      ((block A 1 1).det * (block A 0 0).det / A.det +
        (block B 1 1).det * (block B 0 0).det / B.det - 1) = 28672
    rw [hA_det, hB_det, hA00_det, hA11_det, hB00_det, hB11_det]
    norm_num
  refine ⟨hA_pd, hB_pd, hcomm, hA_nondiag, hB_nondiag, hlhs, hC_det, ?_⟩
  rw [hlhs, hC_det]
  exact_mod_cast (by norm_num : (28672 : ℝ) < 30720)

/-- **Non-commuting positive-definite contrast witness (`n = 2, k = 2`)**: `linWitnessA 𝕜` and
`linNoncommWitnessB 𝕜` are positive definite `2 × 2` block matrices with `2 × 2` blocks whose
blocks fail to commute, and their block Hadamard product `blockHadamard A B` is neither Hermitian
nor positive semidefinite, illustrating why the blockwise commutativity hypothesis in
`lin_blockHadamard_ineq` is essential for `k ≥ 2`. -/
theorem lin_blockHadamard_noncommuting_witness (𝕜 : Type*) [RCLike 𝕜] :
    let A := linWitnessA 𝕜
    let B := linNoncommWitnessB 𝕜
    A.PosDef ∧ B.PosDef ∧
      ¬ (∀ i j r s : Fin 2, Commute (block A i j) (block B r s)) ∧
      ¬ (blockHadamard A B).IsHermitian ∧
      ¬ (blockHadamard A B).PosSemidef := by
  dsimp only
  let A := linWitnessA 𝕜
  let B := linNoncommWitnessB 𝕜
  have hA_pd : A.PosDef := posDef_linWitnessA 𝕜
  have hB_pd : B.PosDef := by
    dsimp only [B]
    rw [linNoncommWitnessB_def, posDef_diagonal_iff]
    intro p; split_ifs <;> norm_num
  have hnot_comm : ¬ (∀ i j r s : Fin 2, Commute (block A i j) (block B r s)) := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 1) (h 0 0 0 0).eq
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnot_herm : ¬ (blockHadamard A B).IsHermitian := fun hH ↦ by
    have h01 := hH.apply (0, 0) (0, 1)
    rw [← block_apply (blockHadamard A B) 0 0 1 0, ← block_apply (blockHadamard A B) 0 0 0 1,
      block_blockHadamard] at h01
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨hA_pd, hB_pd, hnot_comm, hnot_herm, fun hpsd ↦ hnot_herm hpsd.isHermitian⟩

end Witnesses

end

end Papers.arxiv_2109_02819
