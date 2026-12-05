module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.Matrix

/-!
# Appendix A: Matrix and Random-Matrix Lemmas

This module formalizes the matrix inversion, Moore–Penrose pseudoinverse, trace, and
sample-covariance asymptotic results from Appendix A (`\label{AppenA}`) of Wei, Zhao, Zhao,
and Cai (`arXiv:2101.03314v1`), together with explicit probability-space counterexamples
clarifying the normalization and column-independence hypotheses required for sample-covariance
convergence.

## Main declarations

- `Papers.«arxiv-2101.03314».inv_fromBlocks_of_isUnit`: $2 \times 2$ block matrix invertibility
  and explicit inverse via the Schur complement.
- `Papers.«arxiv-2101.03314».inv_fromBlocks_zero_offdiag`: specialization of the $2 \times 2$
  block inverse to block-diagonal matrices.
- `Papers.«arxiv-2101.03314».pinv_fromBlocks_of_absorption`: Hartwig's closed-form Moore–Penrose
  pseudoinverse formula for a $2 \times 2$ block matrix under range/nullspace absorption and
  vanishing generalized Schur complement.
- `Papers.«arxiv-2101.03314».pinv_fromBlocks_sub_neg`: symmetric rank-one-style block
  pseudoinverse identity for `fromBlocks E (-E) (-E) E`.
- `Papers.«arxiv-2101.03314».integral_trace_eq_trace_integral`: interchange of Bochner
  expectation and matrix trace.
- `Papers.«arxiv-2101.03314».trace_mul_cycle`,
  `Papers.«arxiv-2101.03314».trace_mul_cycle_three`,
  `Papers.«arxiv-2101.03314».trace_mul_cycle_three'`: cyclic invariance of matrix trace for
  two- and three-factor products of conformable matrices, together with the `2 × 2`
  counterexample `Papers.«arxiv-2101.03314».trace_mul_three_ne_rev` to non-cyclic reversal.
- `Papers.«arxiv-2101.03314».sampleCovMatrix_tendsto_ae`: almost-sure entrywise convergence of
  normalized sample covariance matrices for i.i.d. square-integrable random vectors via the
  strong law of large numbers.
- `Papers.«arxiv-2101.03314».ringInverse_sampleCovMatrix_tendsto_ae`: almost-sure entrywise
  convergence of `Ring.inverse` applied to normalized sample covariance matrices when the
  population second-moment matrix is invertible.
- `Papers.«arxiv-2101.03314».not_indep_cols_of_diag_expected_gram`: finite probability-space
  counterexample showing that diagonality of the expected Gram matrix does not imply
  independence of the columns.
- `Papers.«arxiv-2101.03314».expected_gram_inv_ne_inv_expected_gram_dependent`: finite
  probability-space counterexample showing that without normalization and column independence,
  expected inverse Gram matrices differ from inverses of expected Gram matrices for all `n`.
- `Papers.«arxiv-2101.03314».expected_gram_inv_ne_inv_expected_gram_iid`: product-space
  counterexample with i.i.d. columns showing that for finite sample size `n = 2`, the expected
  inverse Gram entry `41 / 160` differs from the inverse expected Gram entry `1 / 5`.

## Source correspondence

- Appendix A (`\label{AppenA}`), Lemma `\label{lemma1}`
  (`IRS_chaEst9_2.tex`, lines 1794–1812):
  `inv_fromBlocks_of_isUnit`, `inv_fromBlocks_zero_offdiag`.
- Appendix A (`\label{AppenA}`), Lemma `\label{lemma2}` (lines 1814–1838) and Equation
  `\eqref{D-2}` (lines 989–1006): `pinv_fromBlocks_of_absorption`, `pinv_fromBlocks_sub_neg`.
- Appendix A (`\label{AppenA}`), Lemma `\label{lemma3}` (lines 1840–1850):
  `integral_trace_eq_trace_integral`.
- Appendix A (`\label{AppenA}`), Lemma `\label{lemma4}` (lines 1852–1859):
  `trace_mul_cycle`, `trace_mul_cycle_three`, `trace_mul_cycle_three'`,
  `trace_mul_three_ne_rev`.
- Appendix A (`\label{AppenA}`), Proposition `\label{PRO1}` (lines 1772–1792):
  `sampleCovMatrix_tendsto_ae`, `ringInverse_sampleCovMatrix_tendsto_ae`,
  `not_indep_cols_of_diag_expected_gram`,
  `expected_gram_inv_ne_inv_expected_gram_dependent`,
  `expected_gram_inv_ne_inv_expected_gram_iid`.

## Formalization notes

- In `arXiv:2101.03314v1` (`IRS_chaEst9_2.tex`, Appendix A, Proposition `\label{PRO1}`,
  lines 1772–1792), the literal statement omits the `1 / n` sample-average normalization (the
  proof rescales each column by `1 / √n`), asserts that diagonality of the expected Gram matrix
  implies independence of the columns (disproved on `Bool` by
  `not_indep_cols_of_diag_expected_gram`), and writes an exact equality between expected inverse
  Gram and inverse expected Gram matrices rather than an asymptotic almost-sure limit of
  normalized sample covariances (disproved for dependent columns across all `n` by
  `expected_gram_inv_ne_inv_expected_gram_dependent` and for i.i.d. columns at `n = 2` by
  `expected_gram_inv_ne_inv_expected_gram_iid`).
- In `arXiv:2101.03314v1` (`IRS_chaEst9_2.tex`, Appendix A, Lemma `\label{lemma4}`, line 1857),
  the second displayed equality prints `\mathrm{tr}(CBA)` instead of the cyclic permutation
  `\mathrm{tr}(CAB)` (`trace_mul_cycle_three'`), disproved for `2 × 2` complex matrices by
  `trace_mul_three_ne_rev`.
-/

@[expose] public section

open scoped MeasureTheory ProbabilityTheory ENNReal Matrix ComplexOrder Function

namespace Papers.arxiv_2101_03314

/-! ### Block Matrix Inversion via Schur Complement -/

section BlockInverse

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- A $2 \times 2$ block matrix `Matrix.fromBlocks A B C D` over a commutative ring is a unit
with the explicit Schur-complement block inverse whenever `A` and `D - C * A⁻¹ * B` are units. -/
theorem inv_fromBlocks_of_isUnit
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    IsUnit (Matrix.fromBlocks A B C D) ∧
      (Matrix.fromBlocks A B C D)⁻¹ =
        Matrix.fromBlocks
          (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
          (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
          (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
          ((D - C * A⁻¹ * B)⁻¹) := by
  cases hA.nonempty_invertible
  have hS' : IsUnit (D - C * ⅟A * B) := by rwa [Matrix.invOf_eq_nonsing_inv]
  cases hS'.nonempty_invertible
  have _ : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₁₁Invertible A B C D
  refine ⟨isUnit_of_invertible (Matrix.fromBlocks A B C D), ?_⟩
  simp_rw [← Matrix.invOf_eq_nonsing_inv]
  exact Matrix.invOf_fromBlocks₁₁_eq A B C D

/-- The nonsingular inverse of a block-diagonal $2 \times 2$ matrix with invertible diagonal
blocks is the block-diagonal matrix of their inverses. -/
theorem inv_fromBlocks_zero_offdiag
    {A : Matrix m m R} {D : Matrix n n R} (hA : IsUnit A) (hD : IsUnit D) :
    (Matrix.fromBlocks A (0 : Matrix m n R) (0 : Matrix n m R) D)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  have hS : IsUnit (D - (0 : Matrix n m R) * A⁻¹ * (0 : Matrix m n R)) := by
    simpa using hD
  have h := (inv_fromBlocks_of_isUnit hA hS).2
  simpa using h

end BlockInverse

/-! ### Block Matrix Moore–Penrose Pseudoinverse -/

section BlockPinv

private lemma isMoorePenroseInverse_fromBlocks_aux {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix m q ℂ) (C : Matrix p n ℂ) (D : Matrix p q ℂ)
    (hB : (1 - A * A.pinv) * B = 0)
    (hC : C * (1 - A.pinv * A) = 0)
    (hD : D - C * A.pinv * B = 0)
    (KB : Matrix n q ℂ) (hKB : KB = A.pinv * B)
    (KC : Matrix p m ℂ) (hKC : KC = C * A.pinv)
    (KBt : Matrix q q ℂ) (hKBt : KBt = 1 + KBᴴ * KB)
    (KCt : Matrix p p ℂ) (hKCt : KCt = 1 + KC * KCᴴ)
    (PB : Matrix n n ℂ) (hPB : PB = 1 - KB * KBt⁻¹ * KBᴴ)
    (QB : Matrix q n ℂ) (hQB : QB = KBt⁻¹ * KBᴴ)
    (PC : Matrix m m ℂ) (hPC : PC = 1 - KCᴴ * KCt⁻¹ * KC)
    (QC : Matrix m p ℂ) (hQC : QC = KCᴴ * KCt⁻¹) :
    Matrix.IsMoorePenroseInverse (Matrix.fromBlocks A B C D)
      (Matrix.fromBlocks (PB * A.pinv * PC) (PB * A.pinv * KCᴴ * KCt⁻¹)
        (QB * A.pinv * PC) (QB * A.pinv * KCᴴ * KCt⁻¹)) := by
  rw [Matrix.mul_assoc (PB * A.pinv) KCᴴ KCt⁻¹,
    Matrix.mul_assoc (QB * A.pinv) KCᴴ KCt⁻¹, ← hQC]
  have hKBt_pos : KBt.PosDef := by
    rw [hKBt]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self KB)
  have hKCt_pos : KCt.PosDef := by
    rw [hKCt]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose KC)
  have hKBt_det : IsUnit KBt.det := (Matrix.isUnit_iff_isUnit_det KBt).mp hKBt_pos.isUnit
  have hKCt_det : IsUnit KCt.det := (Matrix.isUnit_iff_isUnit_det KCt).mp hKCt_pos.isUnit
  have hKBt_inv_herm : KBt⁻¹.IsHermitian := hKBt_pos.inv.isHermitian
  have hKCt_inv_herm : KCt⁻¹.IsHermitian := hKCt_pos.inv.isHermitian
  have hAB : A * KB = B := by
    have h1 : B - A * (A.pinv * B) = 0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hB
    rw [hKB]
    exact (sub_eq_zero.mp h1).symm
  have hCA : KC * A = C := by
    have h1 : C - C * A.pinv * A = 0 := by
      simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hC
    rw [hKC]
    exact (sub_eq_zero.mp h1).symm
  have hD_eq : D = KC * A * KB := by
    calc D = C * A.pinv * B := sub_eq_zero.mp hD
      _ = (KC * A) * (A.pinv * B) := by rw [← hCA, Matrix.mul_assoc]
      _ = KC * A * KB := by rw [hKB]
  have hKB_proj : A.pinv * A * KB = KB := by
    rw [hKB, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hKBH_proj : KBᴴ * (A.pinv * A) = KBᴴ := by
    calc KBᴴ * (A.pinv * A) = KBᴴ * (A.pinv * A)ᴴ := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = (A.pinv * A * KB)ᴴ := by rw [← Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = KBᴴ := by rw [hKB_proj]
  have hKC_proj : KC * (A * A.pinv) = KC := by
    calc KC * (A * A.pinv) = C * (A.pinv * A * A.pinv) := by
          rw [hKC, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = C * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
      _ = KC := hKC.symm
  have hKCH_proj : A * A.pinv * KCᴴ = KCᴴ := by
    calc A * A.pinv * KCᴴ = (A * A.pinv)ᴴ * KCᴴ := by rw [(Matrix.isHermitian_mul_pinv A).eq]
      _ = (KC * (A * A.pinv))ᴴ := by rw [← Matrix.conjTranspose_mul]
      _ = KCᴴ := by rw [hKC_proj]
  have hKB_gram : KBᴴ * KB = KBt - 1 := by
    rw [hKBt]
    exact (add_sub_cancel_left 1 (KBᴴ * KB)).symm
  have hKC_gram : KC * KCᴴ = KCt - 1 := by
    rw [hKCt]
    exact (add_sub_cancel_left 1 (KC * KCᴴ)).symm
  have hQB_KB : QB * KB = 1 - KBt⁻¹ := by
    calc QB * KB = KBt⁻¹ * (KBᴴ * KB) := by rw [hQB, Matrix.mul_assoc]
      _ = KBt⁻¹ * (KBt - 1) := by rw [hKB_gram]
      _ = 1 - KBt⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul KBt hKBt_det, Matrix.mul_one]
  have hPB_KB : PB * KB = KB * KBt⁻¹ := by
    calc PB * KB = KB - KB * (KBt⁻¹ * (KBᴴ * KB)) := by
          rw [hPB, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = KB - KB * (QB * KB) := by rw [hQB, Matrix.mul_assoc]
      _ = KB - KB * (1 - KBt⁻¹) := by rw [hQB_KB]
      _ = KB * KBt⁻¹ := by rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have hKBH_PB : KBᴴ * PB = QB := by
    have h1 : (KBᴴ * KB) * KBt⁻¹ = 1 - KBt⁻¹ := by
      rw [hKB_gram, Matrix.sub_mul, Matrix.mul_nonsing_inv KBt hKBt_det, Matrix.one_mul]
    calc KBᴴ * PB = KBᴴ - ((KBᴴ * KB) * KBt⁻¹) * KBᴴ := by
          rw [hPB, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = KBᴴ - (1 - KBt⁻¹) * KBᴴ := by rw [h1]
      _ = QB := by rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel, hQB]
  have hKC_QC : KC * QC = 1 - KCt⁻¹ := by
    calc KC * QC = (KC * KCᴴ) * KCt⁻¹ := by rw [hQC, Matrix.mul_assoc]
      _ = (KCt - 1) * KCt⁻¹ := by rw [hKC_gram]
      _ = 1 - KCt⁻¹ := by
          rw [Matrix.sub_mul, Matrix.mul_nonsing_inv KCt hKCt_det, Matrix.one_mul]
  have hKC_PC : KC * PC = KCt⁻¹ * KC := by
    have h1 : (KC * KCᴴ) * KCt⁻¹ = 1 - KCt⁻¹ := by
      rw [hKC_gram, Matrix.sub_mul, Matrix.mul_nonsing_inv KCt hKCt_det, Matrix.one_mul]
    calc KC * PC = KC - ((KC * KCᴴ) * KCt⁻¹) * KC := by
          rw [hPC, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = KC - (1 - KCt⁻¹) * KC := by rw [h1]
      _ = KCt⁻¹ * KC := by rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  have hPB_sum : PB + KB * QB = 1 := by
    rw [hPB, hQB, ← Matrix.mul_assoc, sub_add_cancel]
  have hPC_sum : PC + QC * KC = 1 := by
    rw [hPC, hQC, Matrix.mul_assoc, sub_add_cancel]
  have hM_eq : Matrix.fromBlocks A B C D = Matrix.fromBlocks A (A * KB) (KC * A) (KC * A * KB) :=
    Matrix.fromBlocks_inj.mpr ⟨rfl, hAB.symm, hCA.symm, hD_eq⟩
  have hMG : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks (PB * A.pinv * PC) (PB * A.pinv * QC)
        (QB * A.pinv * PC) (QB * A.pinv * QC) =
      Matrix.fromBlocks (A * A.pinv - KCᴴ * KCt⁻¹ * KC) (KCᴴ * KCt⁻¹) (KCt⁻¹ * KC) (1 - KCt⁻¹) := by
    rw [hM_eq]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * (PB * A.pinv * PC) + A * KB * (QB * A.pinv * PC)
          = A * (PB + KB * QB) * A.pinv * PC := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = A * A.pinv * (1 - KCᴴ * KCt⁻¹ * KC) := by rw [hPB_sum, Matrix.mul_one, hPC]
        _ = A * A.pinv - (A * A.pinv * KCᴴ) * KCt⁻¹ * KC := by
              simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = A * A.pinv - KCᴴ * KCt⁻¹ * KC := by rw [hKCH_proj]
    · calc A * (PB * A.pinv * QC) + A * KB * (QB * A.pinv * QC)
          = A * (PB + KB * QB) * A.pinv * QC := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (A * A.pinv * KCᴴ) * KCt⁻¹ := by
              simp only [hPB_sum, Matrix.mul_one, hQC, Matrix.mul_assoc]
        _ = KCᴴ * KCt⁻¹ := by rw [hKCH_proj]
    · calc KC * A * (PB * A.pinv * PC) + KC * A * KB * (QB * A.pinv * PC)
          = KC * (A * (PB + KB * QB) * A.pinv) * PC := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (KC * (A * A.pinv)) * PC := by rw [hPB_sum, Matrix.mul_one]
        _ = KCt⁻¹ * KC := by rw [hKC_proj, hKC_PC]
    · calc KC * A * (PB * A.pinv * QC) + KC * A * KB * (QB * A.pinv * QC)
          = KC * (A * (PB + KB * QB) * A.pinv) * QC := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (KC * (A * A.pinv)) * QC := by rw [hPB_sum, Matrix.mul_one]
        _ = 1 - KCt⁻¹ := by rw [hKC_proj, hKC_QC]
  have hGM : Matrix.fromBlocks (PB * A.pinv * PC) (PB * A.pinv * QC)
        (QB * A.pinv * PC) (QB * A.pinv * QC) *
      Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (A.pinv * A - KB * KBt⁻¹ * KBᴴ) (KB * KBt⁻¹) (KBt⁻¹ * KBᴴ) (1 - KBt⁻¹) := by
    rw [hM_eq]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc PB * A.pinv * PC * A + PB * A.pinv * QC * (KC * A)
          = PB * A.pinv * (PC + QC * KC) * A := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = (1 - KB * KBt⁻¹ * KBᴴ) * (A.pinv * A) := by
              rw [hPC_sum, Matrix.mul_one, hPB, Matrix.mul_assoc]
        _ = A.pinv * A - KB * KBt⁻¹ * (KBᴴ * (A.pinv * A)) := by
              simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = A.pinv * A - KB * KBt⁻¹ * KBᴴ := by rw [hKBH_proj]
    · calc PB * A.pinv * PC * (A * KB) + PB * A.pinv * QC * (KC * A * KB)
          = PB * A.pinv * (PC + QC * KC) * A * KB := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = PB * (A.pinv * A * KB) := by
              simp only [hPC_sum, Matrix.mul_one, Matrix.mul_assoc]
        _ = KB * KBt⁻¹ := by rw [hKB_proj, hPB_KB]
    · calc QB * A.pinv * PC * A + QB * A.pinv * QC * (KC * A)
          = QB * A.pinv * (PC + QC * KC) * A := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = KBt⁻¹ * (KBᴴ * (A.pinv * A)) := by
              simp only [hPC_sum, Matrix.mul_one, hQB, Matrix.mul_assoc]
        _ = KBt⁻¹ * KBᴴ := by rw [hKBH_proj]
    · calc QB * A.pinv * PC * (A * KB) + QB * A.pinv * QC * (KC * A * KB)
          = QB * A.pinv * (PC + QC * KC) * A * KB := by
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = QB * (A.pinv * A * KB) := by
              simp only [hPC_sum, Matrix.mul_one, Matrix.mul_assoc]
        _ = QB * KB := by rw [hKB_proj]
        _ = 1 - KBt⁻¹ := hQB_KB
  have h_top_step :
      (A.pinv * A - KB * KBt⁻¹ * KBᴴ) * (PB * A.pinv) + KB * KBt⁻¹ * (QB * A.pinv) =
        PB * A.pinv := by
    have h1 : A.pinv * A * PB = A.pinv * A - KB * KBt⁻¹ * KBᴴ := by
      calc A.pinv * A * PB
          = A.pinv * A * 1 - A.pinv * A * (KB * KBt⁻¹ * KBᴴ) := by rw [hPB, Matrix.mul_sub]
        _ = A.pinv * A - (A.pinv * A * KB) * KBt⁻¹ * KBᴴ := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = A.pinv * A - KB * KBt⁻¹ * KBᴴ := by rw [hKB_proj]
    calc (A.pinv * A - KB * KBt⁻¹ * KBᴴ) * (PB * A.pinv) + KB * KBt⁻¹ * (QB * A.pinv)
        = (A.pinv * A * PB - KB * KBt⁻¹ * (KBᴴ * PB) + KB * KBt⁻¹ * QB) * A.pinv := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = (A.pinv * A * PB) * A.pinv := by rw [hKBH_PB, sub_add_cancel]
      _ = (A.pinv * A - KB * KBt⁻¹ * KBᴴ) * A.pinv := by rw [h1]
      _ = A.pinv * A * A.pinv - KB * KBt⁻¹ * KBᴴ * A.pinv := by rw [Matrix.sub_mul]
      _ = PB * A.pinv := by
            rw [Matrix.pinv_mul_self_mul_pinv, hPB, Matrix.sub_mul, Matrix.one_mul]
  have h_bot_step :
      KBt⁻¹ * KBᴴ * (PB * A.pinv) + (1 - KBt⁻¹) * (QB * A.pinv) = QB * A.pinv := by
    calc KBt⁻¹ * KBᴴ * (PB * A.pinv) + (1 - KBt⁻¹) * (QB * A.pinv)
        = (KBt⁻¹ * (KBᴴ * PB) + (1 - KBt⁻¹) * QB) * A.pinv := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = QB * A.pinv := by rw [hKBH_PB, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, hM_eq]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.sub_mul, Matrix.mul_assoc, sub_add_cancel]
      rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    · calc (A * A.pinv - KCᴴ * KCt⁻¹ * KC) * (A * KB) + KCᴴ * KCt⁻¹ * (KC * A * KB)
          = A * A.pinv * (A * KB) - KCᴴ * KCt⁻¹ * (KC * A * KB) +
              KCᴴ * KCt⁻¹ * (KC * A * KB) := by
              simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (A * A.pinv * A) * KB := by rw [sub_add_cancel, ← Matrix.mul_assoc]
        _ = A * KB := by rw [Matrix.mul_pinv_mul_self]
    · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
    · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
  · rw [hGM]
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Matrix.add_mul, Matrix.mul_assoc] using congrArg (· * PC) h_top_step
    · simpa only [Matrix.add_mul, Matrix.mul_assoc] using congrArg (· * QC) h_top_step
    · simpa only [Matrix.add_mul, Matrix.mul_assoc] using congrArg (· * PC) h_bot_step
    · simpa only [Matrix.add_mul, Matrix.mul_assoc] using congrArg (· * QC) h_bot_step
  · rw [hMG]
    refine Matrix.IsHermitian.fromBlocks ?_ ?_ (Matrix.isHermitian_one.sub hKCt_inv_herm)
    · refine (Matrix.isHermitian_mul_pinv A).sub ?_
      simpa only [Matrix.mul_assoc] using
        Matrix.isHermitian_conjTranspose_mul_mul KC hKCt_inv_herm
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKCt_inv_herm.eq]
  · rw [hGM]
    refine Matrix.IsHermitian.fromBlocks ?_ ?_ (Matrix.isHermitian_one.sub hKBt_inv_herm)
    · exact (Matrix.isHermitian_pinv_mul A).sub
        (Matrix.isHermitian_mul_mul_conjTranspose KB hKBt_inv_herm)
    · rw [Matrix.conjTranspose_mul, hKBt_inv_herm.eq]

/-- Hartwig's closed-form formula for the Moore–Penrose pseudoinverse of a $2 \times 2$ complex
block matrix `Matrix.fromBlocks A B C D` under the range/nullspace absorption conditions
`(1 - A * A.pinv) * B = 0`, `C * (1 - A.pinv * A) = 0`, and `D - C * A.pinv * B = 0`. -/
theorem pinv_fromBlocks_of_absorption {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    {A : Matrix m n ℂ} {B : Matrix m q ℂ} {C : Matrix p n ℂ} {D : Matrix p q ℂ}
    (hB : (1 - A * A.pinv) * B = 0)
    (hC : C * (1 - A.pinv * A) = 0)
    (hD : D - C * A.pinv * B = 0) :
    let KB := A.pinv * B
    let KC := C * A.pinv
    let KBt := 1 + KBᴴ * KB
    let KCt := 1 + KC * KCᴴ
    (Matrix.fromBlocks A B C D).pinv =
      Matrix.fromBlocks
        ((1 - KB * KBt⁻¹ * KBᴴ) * A.pinv * (1 - KCᴴ * KCt⁻¹ * KC))
        ((1 - KB * KBt⁻¹ * KBᴴ) * A.pinv * KCᴴ * KCt⁻¹)
        (KBt⁻¹ * KBᴴ * A.pinv * (1 - KCᴴ * KCt⁻¹ * KC))
        (KBt⁻¹ * KBᴴ * A.pinv * KCᴴ * KCt⁻¹) := by
  dsimp only
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_fromBlocks_aux A B C D hB hC hD
      (A.pinv * B) rfl
      (C * A.pinv) rfl
      (1 + (A.pinv * B)ᴴ * (A.pinv * B)) rfl
      (1 + C * A.pinv * (C * A.pinv)ᴴ) rfl
      (1 - A.pinv * B * (1 + (A.pinv * B)ᴴ * (A.pinv * B))⁻¹ * (A.pinv * B)ᴴ) rfl
      ((1 + (A.pinv * B)ᴴ * (A.pinv * B))⁻¹ * (A.pinv * B)ᴴ) rfl
      (1 - (C * A.pinv)ᴴ * (1 + C * A.pinv * (C * A.pinv)ᴴ)⁻¹ * (C * A.pinv)) rfl
      ((C * A.pinv)ᴴ * (1 + C * A.pinv * (C * A.pinv)ᴴ)⁻¹) rfl)

/-- The Moore–Penrose pseudoinverse of the symmetric $2 \times 2$ block matrix
`Matrix.fromBlocks E (-E) (-E) E` is
`(1 / 4 : ℂ) • Matrix.fromBlocks E.pinv (-E.pinv) (-E.pinv) E.pinv`. -/
theorem pinv_fromBlocks_sub_neg {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℂ) :
    (Matrix.fromBlocks E (-E) (-E) E).pinv =
      (1 / 4 : ℂ) • Matrix.fromBlocks E.pinv (-E.pinv) (-E.pinv) E.pinv := by
  let M : Matrix (m ⊕ m) (n ⊕ n) ℂ := Matrix.fromBlocks E (-E) (-E) E
  let F : Matrix (n ⊕ n) (m ⊕ m) ℂ := Matrix.fromBlocks E.pinv (-E.pinv) (-E.pinv) E.pinv
  have hMF : M * F = (2 : ℂ) • Matrix.fromBlocks (E * E.pinv) (-(E * E.pinv))
      (-(E * E.pinv)) (E * E.pinv) := by
    rw [Matrix.fromBlocks_smul]
    simp only [M, F, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, two_smul]
  have hFM : F * M = (2 : ℂ) • Matrix.fromBlocks (E.pinv * E) (-(E.pinv * E))
      (-(E.pinv * E)) (E.pinv * E) := by
    rw [Matrix.fromBlocks_smul]
    simp only [M, F, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, two_smul]
  have hMG : M * ((1 / 4 : ℂ) • F) =
      (1 / 2 : ℂ) • Matrix.fromBlocks (E * E.pinv) (-(E * E.pinv))
        (-(E * E.pinv)) (E * E.pinv) := by
    rw [Matrix.mul_smul, hMF, smul_smul]
    norm_num
  have hGM : ((1 / 4 : ℂ) • F) * M =
      (1 / 2 : ℂ) • Matrix.fromBlocks (E.pinv * E) (-(E.pinv * E))
        (-(E.pinv * E)) (E.pinv * E) := by
    rw [Matrix.smul_mul, hFM, smul_smul]
    norm_num
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc M * ((1 / 4 : ℂ) • F) * M
        = (1 / 2 : ℂ) • (Matrix.fromBlocks (E * E.pinv) (-(E * E.pinv))
            (-(E * E.pinv)) (E * E.pinv) * M) := by rw [hMG, Matrix.smul_mul]
      _ = (1 / 2 : ℂ) • ((2 : ℂ) • M) := by
            congr 1
            rw [Matrix.fromBlocks_smul]
            simp only [M, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
              Matrix.mul_pinv_mul_self, two_smul]
      _ = M := by rw [smul_smul]; norm_num
  · calc ((1 / 4 : ℂ) • F) * M * ((1 / 4 : ℂ) • F)
        = (1 / 8 : ℂ) • (Matrix.fromBlocks (E.pinv * E) (-(E.pinv * E))
            (-(E.pinv * E)) (E.pinv * E) * F) := by
            rw [hGM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            norm_num
      _ = (1 / 8 : ℂ) • ((2 : ℂ) • F) := by
            congr 1
            rw [Matrix.fromBlocks_smul]
            simp only [F, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
              Matrix.pinv_mul_self_mul_pinv, two_smul]
      _ = (1 / 4 : ℂ) • F := by rw [smul_smul]; norm_num
  · rw [hMG]
    refine (Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_mul_pinv E) ?_
      (Matrix.isHermitian_mul_pinv E)).smul (by simp [IsSelfAdjoint])
    rw [Matrix.conjTranspose_neg, (Matrix.isHermitian_mul_pinv E).eq]
  · rw [hGM]
    refine (Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_pinv_mul E) ?_
      (Matrix.isHermitian_pinv_mul E)).smul (by simp [IsSelfAdjoint])
    rw [Matrix.conjTranspose_neg, (Matrix.isHermitian_pinv_mul E).eq]

end BlockPinv

/-! ### Expectation and Cyclic Trace Identities -/

section TraceIdentities

/-- Linearity of Bochner expectation and matrix trace: for an entrywise integrable random complex
matrix `X`, the expectation of `trace X` equals the trace of the entrywise expectation matrix. -/
theorem integral_trace_eq_trace_integral {Ω n : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [Fintype n] (X : Ω → Matrix n n ℂ)
    (hX : ∀ i j, MeasureTheory.Integrable (fun ω ↦ X ω i j) P) :
    ∫ ω, (X ω).trace ∂P = (Matrix.of fun i j ↦ ∫ ω, X ω i j ∂P).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hX i i

/-- Cyclic invariance of the trace for a product of two conformable matrices over a commutative
ring. -/
theorem trace_mul_cycle {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

/-- Cyclic invariance `(A * B * C).trace = (B * C * A).trace` for three conformable matrices
over a commutative ring. -/
theorem trace_mul_cycle_three {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p] [CommRing R]
    (A : Matrix m n R) (B : Matrix n p R) (C : Matrix p m R) :
    (A * B * C).trace = (B * C * A).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Cyclic invariance `(A * B * C).trace = (C * A * B).trace` for three conformable matrices
over a commutative ring. -/
theorem trace_mul_cycle_three' {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p] [CommRing R]
    (A : Matrix m n R) (B : Matrix n p R) (C : Matrix p m R) :
    (A * B * C).trace = (C * A * B).trace :=
  Matrix.trace_mul_cycle A B C

/-- Counterexample showing that non-cyclic reversal `(A * B * C).trace = (C * B * A).trace`
fails for `2 × 2` complex matrices (`(A * B * C).trace = 1 ≠ 0 = (C * B * A).trace`). -/
theorem trace_mul_three_ne_rev :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ, (A * B * C).trace ≠ (C * B * A).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, B, C, ?_⟩
  have h1 : (A * B * C).trace = 1 := by
    simp [A, B, C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (C * B * A).trace = 0 := by
    simp [A, B, C, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1, h2]
  exact one_ne_zero

end TraceIdentities

/-! ### Sample Covariance Law of Large Numbers and Counterexamples -/

section SampleCovariance

/-- Strong law of large numbers for normalized sample covariance matrices: for i.i.d. random
vectors `Y : ℕ → Ω → (Fin p → ℂ)` with finite second moments, the normalized sample covariance
matrix `(1 / n) • ∑ t < n, Matrix.vecMulVec (Y t ω) (star (Y t ω))` converges entrywise almost
surely to the population second-moment matrix `C`. -/
theorem sampleCovMatrix_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {p : ℕ} (Y : ℕ → Ω → (Fin p → ℂ))
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib (Y t) (Y 0) P P)
    (hint : ∀ i, MeasureTheory.Integrable (fun ω ↦ ‖Y 0 ω i‖ ^ 2) P)
    (C : Matrix (Fin p) (Fin p) ℂ)
    (hC : ∀ i j, C i j = ∫ ω, Y 0 ω i * star (Y 0 ω j) ∂P) :
    ∀ᵐ ω ∂P, ∀ i j,
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 / (n : ℂ)) • ∑ t ∈ Finset.range n, Matrix.vecMulVec (Y t ω) (star (Y t ω))) i j)
        Filter.atTop (nhds (C i j)) := by
  have h_ae : ∀ i j : Fin p, ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 / (n : ℂ)) • ∑ t ∈ Finset.range n, Matrix.vecMulVec (Y t ω) (star (Y t ω))) i j)
        Filter.atTop (nhds (C i j)) := by
    intro i j
    let φ : (Fin p → ℂ) → ℂ := fun v ↦ v i * star (v j)
    let Z : ℕ → Ω → ℂ := fun t ω ↦ φ (Y t ω)
    have hφ : Measurable φ :=
      (measurable_pi_apply i).mul (continuous_star.measurable.comp (measurable_pi_apply j))
    have hY0_meas : AEMeasurable (Y 0) P := (hident 0).aemeasurable_snd
    have hZ0_meas : MeasureTheory.AEStronglyMeasurable (Z 0) P :=
      (hφ.comp_aemeasurable hY0_meas).aestronglyMeasurable
    have hZ0_int : MeasureTheory.Integrable (Z 0) P := by
      refine ((hint i).add (hint j)).mono' hZ0_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Z, φ]
      simp only [Pi.add_apply, norm_mul, norm_star]
      nlinarith [sq_nonneg (‖Y 0 ω i‖ - ‖Y 0 ω j‖), norm_nonneg (Y 0 ω i), norm_nonneg (Y 0 ω j)]
    have hZ_indep : Pairwise ((· ⟂ᵢ[P] ·) on Z) :=
      fun s t hst ↦ (hindep.indepFun hst).comp hφ hφ
    have hZ_ident : ∀ t, ProbabilityTheory.IdentDistrib (Z t) (Z 0) P P :=
      fun t ↦ (hident t).comp hφ
    have h_slln := ProbabilityTheory.strong_law_ae Z hZ0_int hZ_indep hZ_ident
    filter_upwards [h_slln] with ω hω
    have h_eq : (fun n : ℕ ↦
        ((1 / (n : ℂ)) • ∑ t ∈ Finset.range n, Matrix.vecMulVec (Y t ω) (star (Y t ω))) i j) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, Z t ω := by
      ext n
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, one_div, Z, φ]
    rw [h_eq, hC i j]
    exact hω
  exact MeasureTheory.ae_all_iff.mpr fun i ↦ MeasureTheory.ae_all_iff.mpr fun j ↦ h_ae i j

/-- Continuous-inverse corollary of `sampleCovMatrix_tendsto_ae`: when the population
second-moment matrix `C` is invertible, `Ring.inverse` applied to the normalized sample
covariance matrix converges entrywise almost surely to `C⁻¹`. -/
theorem ringInverse_sampleCovMatrix_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {p : ℕ} (Y : ℕ → Ω → (Fin p → ℂ))
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib (Y t) (Y 0) P P)
    (hint : ∀ i, MeasureTheory.Integrable (fun ω ↦ ‖Y 0 ω i‖ ^ 2) P)
    (C : Matrix (Fin p) (Fin p) ℂ)
    (hC : ∀ i j, C i j = ∫ ω, Y 0 ω i * star (Y 0 ω j) ∂P)
    (hC_unit : IsUnit C) :
    ∀ᵐ ω ∂P, ∀ i j,
      Filter.Tendsto
        (fun n : ℕ ↦
          (Ring.inverse
            ((1 / (n : ℂ)) •
              ∑ t ∈ Finset.range n, Matrix.vecMulVec (Y t ω) (star (Y t ω)))) i j)
        Filter.atTop (nhds (C⁻¹ i j)) := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  have hinv_det : ContinuousAt Ring.inverse C.det := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hdet.unit
  have hinv_mat : ContinuousAt Inv.inv C := continuousAt_matrix_inv C hinv_det
  filter_upwards [sampleCovMatrix_tendsto_ae P Y hindep hident hint C hC] with ω hω i j
  have hmat : Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℂ)) • ∑ t ∈ Finset.range n, Matrix.vecMulVec (Y t ω) (star (Y t ω)))
      Filter.atTop (nhds C) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ hω r c
  have hinv_tendsto := (hinv_mat.tendsto.comp hmat)
  have h_entry := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hinv_tendsto) i)) j
  simpa only [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse] using h_entry

private lemma isFiniteMeasure_half_dirac (b₀ : Bool) :
    MeasureTheory.IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b₀) :=
  ⟨by simp⟩

private lemma integral_bool_uniform (f : Bool → ℂ) :
    ∫ b : Bool, f b ∂((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false) =
      (1 / 2 : ℂ) * f true + (1 / 2 : ℂ) * f false := by
  have hint : ∀ b₀ : Bool, MeasureTheory.Integrable f
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b₀) := fun b₀ ↦ by
    have _ := isFiniteMeasure_half_dirac b₀
    exact MeasureTheory.Integrable.of_bound
      (Measurable.of_discrete (f := f)).aestronglyMeasurable
      (‖f true‖ + ‖f false‖)
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)
  rw [MeasureTheory.integral_add_measure (hint true) (hint false),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num [Complex.real_smul]

private lemma inv_fin_one_apply (M : Matrix (Fin 1) (Fin 1) ℂ) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  by_cases h : M 0 0 = 0
  · simp [h]
  · exact Ring.inverse_eq_inv (M 0 0)

/-- Counterexample showing that diagonality of `𝔼[X Xᴴ]` does not imply independence of the
columns of `X`: on `Bool` with uniform probability measure, choosing `X true = 1` and
`X false = ![![0, 1], ![1, 0]]` in `Matrix (Fin 2) (Fin 2) ℂ` gives `X b * (X b)ᴴ = 1` for both
outcomes (so `𝔼[X Xᴴ] = 1` is diagonal with zero off-diagonal entries), yet the two columns of `X`
are not independent (`X ω 0 1 = 1 - X ω 0 0`). -/
theorem not_indep_cols_of_diag_expected_gram :
    let P : MeasureTheory.Measure Bool :=
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
    let X : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
      fun b ↦ if b then 1 else Matrix.of ![![0, 1], ![1, 0]]
    MeasureTheory.IsProbabilityMeasure P ∧
      Matrix.of (fun i j ↦ ∫ ω, (X ω * (X ω)ᴴ) i j ∂P) = 1 ∧
      ¬ ProbabilityTheory.IndepFun (fun ω i ↦ X ω i 0) (fun ω i ↦ X ω i 1) P := by
  dsimp only
  let P : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
  let X : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
    fun b ↦ if b then 1 else Matrix.of ![![0, 1], ![1, 0]]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_⟩
    have hP_univ : P Set.univ = (1 / 2 : ℝ≥0∞) + 1 / 2 := by simp [P]
    rw [hP_univ, ENNReal.add_halves 1]
  · have hgram : ∀ b : Bool, X b * (X b)ᴴ = 1 := by
      intro b
      cases b
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [X, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [X]
    ext i j
    rw [Matrix.of_apply, integral_bool_uniform (fun ω ↦ (X ω * (X ω)ᴴ) i j),
      hgram true, hgram false]
    ring
  · intro hindep
    have hmeas0 : Measurable fun v : Fin 2 → ℂ ↦ v 0 := measurable_pi_apply 0
    have hindep0 : ProbabilityTheory.IndepFun (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 1) P :=
      hindep.comp hmeas0 hmeas0
    have hmeas_one : MeasurableSet ({(1 : ℂ)} : Set ℂ) := measurableSet_singleton 1
    have hmul := ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul hindep0
      ({(1 : ℂ)} : Set ℂ) ({(1 : ℂ)} : Set ℂ) hmeas_one hmeas_one
    have hpre0 : (fun ω ↦ X ω 0 0) ⁻¹' {(1 : ℂ)} = {true} := by
      ext b; cases b <;> simp [X]
    have hpre1 : (fun ω ↦ X ω 0 1) ⁻¹' {(1 : ℂ)} = {false} := by
      ext b; cases b <;> simp [X]
    have hdisj : ({true} : Set Bool) ∩ {false} = ∅ := by
      ext b; cases b <;> simp
    rw [hpre0, hpre1, hdisj, MeasureTheory.measure_empty] at hmul
    have htrue : P ({true} : Set Bool) = 1 / 2 := by simp [P]
    have hfalse : P ({false} : Set Bool) = 1 / 2 := by simp [P]
    rw [htrue, hfalse] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    norm_num at hreal

/-- Counterexample showing that without `1 / n` normalization and column independence, the
expected inverse Gram matrix differs from the inverse of the expected Gram matrix for every
`n : ℕ`: on `Bool` with uniform probability measure and constant rows `z' b ∈ {1, 2}`,
`𝔼[X_n X_nᴴ] = ((5 / 2) * (n + 1)) • 1` is diagonal, yet
`𝔼[(X_n X_nᴴ)⁻¹] 0 0 ≠ (𝔼[X_n X_nᴴ])⁻¹ 0 0`. -/
theorem expected_gram_inv_ne_inv_expected_gram_dependent (n : ℕ) :
    let P : MeasureTheory.Measure Bool :=
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
    let z' : Bool → ℂ := fun b ↦ if b then 1 else 2
    let X_n : Bool → Matrix (Fin 1) (Fin (n + 1)) ℂ := fun b ↦ Matrix.of fun _ _ ↦ z' b
    Matrix.of (fun i j ↦ ∫ ω, (X_n ω * (X_n ω)ᴴ) i j ∂P) = ((5 / 2 : ℂ) * (n + 1)) • 1 ∧
      ∫ ω, ((X_n ω * (X_n ω)ᴴ)⁻¹) 0 0 ∂P ≠
        ((Matrix.of fun i j ↦ ∫ ω, (X_n ω * (X_n ω)ᴴ) i j ∂P)⁻¹) 0 0 := by
  dsimp only
  let P : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
  let z' : Bool → ℂ := fun b ↦ if b then 1 else 2
  let X_n : Bool → Matrix (Fin 1) (Fin (n + 1)) ℂ := fun b ↦ Matrix.of fun _ _ ↦ z' b
  have hgram_true : (X_n true * (X_n true)ᴴ) 0 0 = (n : ℂ) + 1 := by
    simp [X_n, z', Matrix.mul_apply]
  have hgram_false : (X_n false * (X_n false)ᴴ) 0 0 = 4 * ((n : ℂ) + 1) := by
    simp [X_n, z', Matrix.mul_apply]
    ring
  have hexp : Matrix.of (fun i j ↦ ∫ ω, (X_n ω * (X_n ω)ᴴ) i j ∂P) =
      ((5 / 2 : ℂ) * (n + 1)) • 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Matrix.of_apply, integral_bool_uniform (fun ω ↦ (X_n ω * (X_n ω)ᴴ) 0 0),
      hgram_true, hgram_false]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  refine ⟨hexp, ?_⟩
  rw [hexp, inv_fin_one_apply, integral_bool_uniform (fun ω ↦ ((X_n ω * (X_n ω)ᴴ)⁻¹) 0 0)]
  simp only [inv_fin_one_apply, hgram_true, hgram_false, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  intro h_eq
  field_simp [hn] at h_eq
  norm_num at h_eq

private lemma integral_finTwo_bool_uniform (F : (Fin 2 → Bool) → ℂ) :
    ∫ ω : Fin 2 → Bool, F ω ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false)) =
      (1 / 4 : ℂ) *
        (F ![true, true] + F ![true, false] + F ![false, true] + F ![false, false]) := by
  let P₀ : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
  have hP₀_fin : MeasureTheory.IsFiniteMeasure P₀ := by
    refine ⟨?_⟩
    have hP₀_univ : P₀ Set.univ = (1 / 2 : ℝ≥0∞) + 1 / 2 := by simp [P₀]
    rw [hP₀_univ, ENNReal.add_halves 1]
    exact ENNReal.one_lt_top
  let _ := hP₀_fin
  let G : Bool × Bool → ℂ := fun p ↦ F ![p.1, p.2]
  have hFG : ∀ ω : Fin 2 → Bool, F ω = G (MeasurableEquiv.finTwoArrow ω) := by
    intro ω
    dsimp only [G, MeasurableEquiv.finTwoArrow_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  let B : ℝ := ‖G (true, true)‖ + ‖G (true, false)‖ + ‖G (false, true)‖ + ‖G (false, false)‖
  have hG_int : MeasureTheory.Integrable G (P₀.prod P₀) :=
    MeasureTheory.Integrable.of_bound
      (Measurable.of_discrete (f := G)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ⟨b₀, b₁⟩ ↦ by
        cases b₀ <;> cases b₁ <;> dsimp only [B] <;>
          linarith [norm_nonneg (G (true, true)), norm_nonneg (G (true, false)),
            norm_nonneg (G (false, true)), norm_nonneg (G (false, false))])
  have h_int_eq :
      (∫ ω : Fin 2 → Bool, F ω ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦ P₀)) =
        ∫ ω : Fin 2 → Bool, G (MeasurableEquiv.finTwoArrow ω)
          ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦ P₀) := by
    congr 1
    exact funext hFG
  rw [h_int_eq, (MeasureTheory.measurePreserving_finTwoArrow P₀).integral_comp' G,
    MeasureTheory.integral_prod G hG_int]
  simp only [P₀, integral_bool_uniform, G]
  ring

/-- Counterexample with i.i.d. columns (`Ω = Fin 2 → Bool` with uniform product measure and
column entries in `{1, 2}`): even when the columns of `X` are independent and identically
distributed, for finite sample size `n = 2` one has
`𝔼[(X Xᴴ)⁻¹] 0 0 = 41 / 160 ≠ 1 / 5 = (𝔼[X Xᴴ])⁻¹ 0 0`. -/
theorem expected_gram_inv_ne_inv_expected_gram_iid :
    let P₀ : MeasureTheory.Measure Bool :=
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
    let P : MeasureTheory.Measure (Fin 2 → Bool) := MeasureTheory.Measure.pi fun _ : Fin 2 ↦ P₀
    let x : Fin 2 → (Fin 2 → Bool) → ℂ := fun t ω ↦ if ω t then 1 else 2
    let X : (Fin 2 → Bool) → Matrix (Fin 1) (Fin 2) ℂ :=
      fun ω ↦ Matrix.of ![![x 0 ω, x 1 ω]]
    MeasureTheory.IsProbabilityMeasure P ∧
      ProbabilityTheory.IndepFun (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 1) P ∧
      ProbabilityTheory.IdentDistrib (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 1) P P ∧
      ∫ ω, ((X ω * (X ω)ᴴ)⁻¹) 0 0 ∂P = 41 / 160 ∧
      ((Matrix.of fun i j ↦ ∫ ω, (X ω * (X ω)ᴴ) i j ∂P)⁻¹) 0 0 = 1 / 5 ∧
      ∫ ω, ((X ω * (X ω)ᴴ)⁻¹) 0 0 ∂P ≠
        ((Matrix.of fun i j ↦ ∫ ω, (X ω * (X ω)ᴴ) i j ∂P)⁻¹) 0 0 := by
  dsimp only
  let P₀ : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false
  let P : MeasureTheory.Measure (Fin 2 → Bool) := MeasureTheory.Measure.pi fun _ : Fin 2 ↦ P₀
  let x : Fin 2 → (Fin 2 → Bool) → ℂ := fun t ω ↦ if ω t then 1 else 2
  let X : (Fin 2 → Bool) → Matrix (Fin 1) (Fin 2) ℂ :=
    fun ω ↦ Matrix.of ![![x 0 ω, x 1 ω]]
  have hP₀ : MeasureTheory.IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    have hP₀_univ : P₀ Set.univ = (1 / 2 : ℝ≥0∞) + 1 / 2 := by simp [P₀]
    rw [hP₀_univ, ENNReal.add_halves 1]
  have hP : MeasureTheory.IsProbabilityMeasure P := by
    let _ := hP₀
    exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let φ : Bool → ℂ := fun b ↦ if b then 1 else 2
  have hφ : Measurable φ := Measurable.of_discrete
  have hindep : ProbabilityTheory.IndepFun (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 1) P := by
    let _ := hP₀
    have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ P₀)
      (X := fun _ : Fin 2 ↦ φ) (fun _ ↦ hφ.aemeasurable)
    exact hi.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hident : ProbabilityTheory.IdentDistrib (fun ω ↦ X ω 0 0) (fun ω ↦ X ω 0 1) P P := by
    let _ := hP₀
    have hmp0 := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ P₀) 0
    have hmp1 := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ P₀) 1
    have hid0 : ProbabilityTheory.IdentDistrib (fun ω : Fin 2 → Bool ↦ ω 0) id P P₀ :=
      ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
        by simpa using hmp0.map_eq⟩
    have hid1 : ProbabilityTheory.IdentDistrib (fun ω : Fin 2 → Bool ↦ ω 1) id P P₀ :=
      ⟨(measurable_pi_apply 1).aemeasurable, measurable_id.aemeasurable,
        by simpa using hmp1.map_eq⟩
    exact (hid0.comp hφ).trans (hid1.comp hφ).symm
  have h_tt : (X ![true, true] * (X ![true, true])ᴴ) 0 0 = 2 := by
    simp [X, x, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have h_tf : (X ![true, false] * (X ![true, false])ᴴ) 0 0 = 5 := by
    simp [X, x, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    norm_num
  have h_ft : (X ![false, true] * (X ![false, true])ᴴ) 0 0 = 5 := by
    simp [X, x, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    norm_num
  have h_ff : (X ![false, false] * (X ![false, false])ᴴ) 0 0 = 8 := by
    simp [X, x, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    norm_num
  have h_lhs : ∫ ω, ((X ω * (X ω)ᴴ)⁻¹) 0 0 ∂P = 41 / 160 := by
    rw [integral_finTwo_bool_uniform (fun ω ↦ ((X ω * (X ω)ᴴ)⁻¹) 0 0)]
    simp only [inv_fin_one_apply, h_tt, h_tf, h_ft, h_ff]
    norm_num
  have h_rhs : ((Matrix.of fun i j ↦ ∫ ω, (X ω * (X ω)ᴴ) i j ∂P)⁻¹) 0 0 = 1 / 5 := by
    rw [inv_fin_one_apply, Matrix.of_apply,
      integral_finTwo_bool_uniform (fun ω ↦ (X ω * (X ω)ᴴ) 0 0), h_tt, h_tf, h_ft, h_ff]
    norm_num
  refine ⟨hP, hindep, hident, h_lhs, h_rhs, ?_⟩
  rw [h_lhs, h_rhs]
  norm_num

end SampleCovariance

end Papers.arxiv_2101_03314
