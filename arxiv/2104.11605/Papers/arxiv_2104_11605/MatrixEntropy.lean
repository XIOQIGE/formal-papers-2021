/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2104_11605.MatrixTrace
public import Papers.arxiv_2104_11605.StrongSmoothnessDuality
public import Papers.arxiv_2104_11605.TwoBoxMonotone

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Negative Von Neumann Entropy, Operator Monotonicity of `log`, and Matrix Log-Sum-Exp

This module continues `Papers.arxiv_2104_11605.MatrixTrace` with Examples 5(a) and 5(b) of
Section 6 (`\label{ex_trace}`, `main.tex:1395–1418`) of `main.tex`
(`arXiv:2104.11605v1`):

1. **Positive definite symmetric matrices and operator monotonicity of `Real.log`**:
   openness and convexity of `posDefSymMatrix N`, operator antitonicity of matrix inversion
   (`posDef_inv_le_inv`), and dimension-free Loewner operator monotonicity of `Real.log` on
   `(0, ∞)` (`isOperatorMonotoneOn_log`).
2. **Example 5(a) (`main.tex:1397–1411`) — Negative von Neumann entropy and Gibbs duality**:
   `negVonNeumannEntropy`, eigenvalue and `Tr(A log A)` representations, convexity, Fréchet
   differentiability, and isotone differential on `posDefSymMatrix N`, non-compactness of the open
   positive-definite density set `posDefDensityMatrices N` for `2 ≤ N` alongside compactness and
   convexity of `symDensityMatrices N`, `1`- and `(1 / 2)`-strong convexity of
   `negVonNeumannEntropy` on unit-trace-bounded positive-definite matrices,
   `posDefDensityMatrices N`, and `symDensityMatrices N`, restricted Legendre–Fenchel conjugate
   identities yielding `matrixLogSumExp`, and `1`- and `2`-strong smoothness of `matrixLogSumExp`
   via Lemma 3 (`isStronglySmoothOn_restrictedFenchelConjugate`).
3. **Example 5(b) (`main.tex:1413–1417`) — `Tr(e^A)` and `log(Tr(e^A))`**:
   `C¹` regularity, positivity, strict convexity, and `log`-convexity of `Matrix.reTraceExpFun`, an
   explicit `2 × 2` counterexample refuting global isotonicity of `d(Tr ∘ exp)` on symmetric
   matrices (`not_isIsotoneDerivOn_reTraceExpFun_two`, `not_isMatrixMonotoneOn_two_exp`),
   directional isotonicity along diagonal matrices (`gateauxDeriv_reTraceExpFun_diag_mono`), and
   failure of isotonicity of `d(matrixLogSumExp)` for `2 ≤ N`
   (`not_isIsotoneDerivOn_matrixLogSumExp`).

## Main declarations

* `posDefSymMatrix`, `posDefSymMatrix_eq_spectralSubset_Ioi`, `isOpen_posDefSymMatrix`,
  `convex_posDefSymMatrix`, `posDef_of_le`, `posDef_inv_le_inv`, `isOperatorMonotoneOn_log`
* `posDefDensityMatrices`, `symDensityMatrices`,
  `posDefDensityMatrices_subset_symDensityMatrices`, `convex_posDefDensityMatrices`,
  `convex_symDensityMatrices`, `isCompact_symDensityMatrices`,
  `not_isCompact_posDefDensityMatrices`
* `negVonNeumannEntropy`, `negVonNeumannEntropy_eq_sum_eigenvalues_mul_log`,
  `negVonNeumannEntropy_eq_trace_mul_cfc_log`, `negVonNeumannEntropy_eq_traceFun`,
  `continuous_negVonNeumannEntropy`, `convexOn_negVonNeumannEntropy_posDefSymMatrix`,
  `hasFDerivAt_negVonNeumannEntropy`, `gateauxDeriv_negVonNeumannEntropy_apply`,
  `gateauxDifferentiableOn_negVonNeumannEntropy`, `isIsotoneDerivOn_negVonNeumannEntropy`,
  `strongConvexOn_one_negVonNeumannEntropy_spectralSubset_Icc`,
  `strongConvexOn_one_negVonNeumannEntropy_trace_le_one`,
  `strongConvexOn_one_negVonNeumannEntropy_posDefDensityMatrices`,
  `strongConvexOn_half_negVonNeumannEntropy_posDefDensityMatrices`,
  `strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices`,
  `strongConvexOn_half_negVonNeumannEntropy_symDensityMatrices`
* `matrixLogSumExp`, `restrictedFenchelConjugate_posDefDensityMatrices_negVonNeumannEntropy`,
  `restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy`,
  `convexOn_matrixLogSumExp`, `differentiable_matrixLogSumExp`,
  `isStronglySmoothOn_one_matrixLogSumExp`, `isStronglySmoothOn_two_matrixLogSumExp`
* `reTraceExpFun_eq_traceFun_exp`, `contDiff_one_reTraceExpFun`, `reTraceExpFun_pos`,
  `convexOn_reTraceExpFun`, `convexOn_log_reTraceExpFun`, `gateauxDeriv_reTraceExpFun_apply`,
  `not_isMatrixMonotoneOn_two_exp`, `not_isIsotoneDerivOn_reTraceExpFun_two`,
  `diagSymMatrix`, `diagSymMatrixCLM`, `gateauxDeriv_reTraceExpFun_diag_mono`,
  `matrixLogSumExp_diagSymMatrix`, `not_isIsotoneDerivOn_matrixLogSumExp`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:1395–1418`):

* Example 5(a) (`main.tex:1397–1411`): `negVonNeumannEntropy`, `posDefDensityMatrices`,
  `symDensityMatrices`, `isIsotoneDerivOn_negVonNeumannEntropy`,
  `strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices`,
  `strongConvexOn_half_negVonNeumannEntropy_symDensityMatrices`,
  `restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy`,
  `isStronglySmoothOn_two_matrixLogSumExp`.
* Example 5(b) (`main.tex:1413–1417`): `contDiff_one_reTraceExpFun`,
  `convexOn_log_reTraceExpFun`, `not_isIsotoneDerivOn_reTraceExpFun_two`,
  `gateauxDeriv_reTraceExpFun_diag_mono`, `not_isIsotoneDerivOn_matrixLogSumExp`.

## Formalization notes

* **Example 5(a) (`main.tex:1398–1400`)**: `{A ∈ Sym⁺⁺(N, ℝ) : Tr(A) = 1}` is convex and non-empty
  for `N ≥ 1`, but is not compact for `N ≥ 2` (`not_isCompact_posDefDensityMatrices`); its closure
  `symDensityMatrices N` (all positive semidefinite unit-trace symmetric matrices) is compact and
  convex (`isCompact_symDensityMatrices`, `convex_symDensityMatrices`), and both sets have the same
  restricted Legendre–Fenchel conjugate `matrixLogSumExp` via Lemma 3 (which requires no
  compactness).
* **Example 5(b) (`main.tex:1413–1414`)**: `Tr(e^A)` does not have an isotone differential on
  `Sym(N, ℝ)` for `N ≥ 2` because `Real.exp` is not `2 × 2` operator monotone
  (`not_isMatrixMonotoneOn_two_exp`, `not_isIsotoneDerivOn_reTraceExpFun_two`); isotonicity holds
  along commuting diagonal matrices (`gateauxDeriv_reTraceExpFun_diag_mono`).
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory Set
open scoped Topology ContDiff Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Positive definite cone and operator monotonicity of `Real.log` -/

section OperatorMonotoneLog

/-- Open convex cone `Sym⁺⁺(N, ℝ)` of positive definite `N × N` real symmetric matrices. -/
def posDefSymMatrix (N : ℕ) : Set (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :=
  {A | (A : Matrix (Fin N) (Fin N) ℝ).PosDef}

theorem posDefSymMatrix_def (N : ℕ) :
    posDefSymMatrix N =
      {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) | (A : Matrix (Fin N) (Fin N) ℝ).PosDef} := by
  rw [posDefSymMatrix]

@[simp, grind =]
theorem mem_posDefSymMatrix_iff {N : ℕ} {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ posDefSymMatrix N ↔ (A : Matrix (Fin N) (Fin N) ℝ).PosDef := by
  rw [posDefSymMatrix_def]; rfl

/-- `posDefSymMatrix N` coincides with `spectralSubset N (Set.Ioi 0)`. -/
theorem posDefSymMatrix_eq_spectralSubset_Ioi (N : ℕ) :
    posDefSymMatrix N = spectralSubset N (Set.Ioi 0) := by
  ext A
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [mem_posDefSymMatrix_iff, mem_spectralSubset_iff_eigenvalues, hA.posDef_iff_eigenvalues_pos]
  rfl

/-- `posDefSymMatrix N` is open in `Sym(N, ℝ)`. -/
theorem isOpen_posDefSymMatrix (N : ℕ) : IsOpen (posDefSymMatrix N) := by
  rw [posDefSymMatrix_eq_spectralSubset_Ioi]
  exact isOpen_spectralSubset isOpen_Ioi

/-- `posDefSymMatrix N` is convex in `Sym(N, ℝ)`. -/
theorem convex_posDefSymMatrix (N : ℕ) : Convex ℝ (posDefSymMatrix N) := by
  rw [posDefSymMatrix_eq_spectralSubset_Ioi]
  exact convex_spectralSubset (convex_Ioi 0)

/-- If `A ≤ B` in `Sym(N, ℝ)` and `A` is positive definite, then `B` is positive definite. -/
theorem posDef_of_le {N : ℕ} {A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hA : (A : Matrix (Fin N) (Fin N) ℝ).PosDef) (hAB : A ≤ B) :
    (B : Matrix (Fin N) (Fin N) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hAx : 0 < x ⬝ᵥ ((A : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) := by
    simpa only [star_trivial] using hA.2 hx
  exact hAx.trans_le ((selfAdjoint_le_iff_dotProduct_mulVec.mp hAB) x)

private lemma posSemidef_inv_sub_one_of_posDef_of_one_sub_posSemidef {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (hle : (1 - M).PosSemidef) :
    (M⁻¹ - 1).PosSemidef := by
  have hMH : M.IsHermitian := hM.isHermitian
  have hsubH : (M⁻¹ - 1).IsHermitian := hM.inv.isHermitian.sub Matrix.isHermitian_one
  have hMinv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hone_lin : ∀ w : EuclideanSpace ℝ (Fin N),
      Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ) w = w := fun w ↦ by
    ext k; exact congr_fun (Matrix.one_mulVec w.ofLp) k
  have hmul_lin : ∀ (X Y : Matrix (Fin N) (Fin N) ℝ) (w : EuclideanSpace ℝ (Fin N)),
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y w) =
        Matrix.toEuclideanLin (X * Y) w := fun X Y w ↦ by
    ext k; exact congr_fun (Matrix.mulVec_mulVec w.ofLp X Y) k
  have heig_le : ∀ i : Fin N, hMH.eigenvalues i ≤ 1 := fun i ↦ by
    let u := hMH.eigenvectorBasis i
    have hu : ‖u‖ = 1 := hMH.eigenvectorBasis.orthonormal.1 i
    have hnn : 0 ≤ ⟪Matrix.toEuclideanLin (1 - M) u, u⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hle).2 u.ofLp
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, hone_lin,
      hMH.toEuclideanLin_eigenvectorBasis i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq] at hnn
    linarith
  have heig_inv : ∀ i : Fin N,
      Matrix.toEuclideanLin (M⁻¹ - 1) (hMH.eigenvectorBasis i) =
        ((hMH.eigenvalues i)⁻¹ - 1) • hMH.eigenvectorBasis i := fun i ↦ by
    let u := hMH.eigenvectorBasis i
    have hpos : 0 < hMH.eigenvalues i := hMH.posDef_iff_eigenvalues_pos.mp hM i
    have hMu : Matrix.toEuclideanLin M u = hMH.eigenvalues i • u :=
      hMH.toEuclideanLin_eigenvectorBasis i
    have hMinvu : Matrix.toEuclideanLin M⁻¹ u = (hMH.eigenvalues i)⁻¹ • u := by
      have h1 : Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M u) = u := by
        rw [hmul_lin, hMinv_mul, hone_lin]
      rw [hMu, map_smul] at h1
      have h2 := congr_arg ((hMH.eigenvalues i)⁻¹ • ·) h1
      rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h2
    rw [map_sub, LinearMap.sub_apply, hMinvu, hone_lin, sub_smul, one_smul]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsubH, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hquad : star v ⬝ᵥ ((M⁻¹ - 1) *ᵥ v) = ⟪Matrix.toEuclideanLin (M⁻¹ - 1) x, x⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hsum := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
    (Matrix.toEuclideanLin (M⁻¹ - 1)) hMH.eigenvectorBasis heig_inv x
  rw [RCLike.re_to_real] at hsum
  rw [hquad, hsum]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  exact sub_nonneg.mpr (one_le_inv₀ (hMH.posDef_iff_eigenvalues_pos.mp hM i) |>.mpr (heig_le i))

/-- Operator antitonicity of matrix inversion on `Sym⁺⁺(N, ℝ)`: if `0 < A ≤ B`, then `0 < B` and
`B⁻¹ ≤ A⁻¹` in the Loewner order. -/
theorem posDef_inv_le_inv {N : ℕ} {A B : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hA : (A : Matrix (Fin N) (Fin N) ℝ).PosDef) (hAB : A ≤ B) :
    (B : Matrix (Fin N) (Fin N) ℝ).PosDef ∧
      (B : Matrix (Fin N) (Fin N) ℝ)⁻¹ ≤ (A : Matrix (Fin N) (Fin N) ℝ)⁻¹ := by
  have hB : (B : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hA hAB
  refine ⟨hB, ?_⟩
  let Am : Matrix (Fin N) (Fin N) ℝ := A.1
  let Bm : Matrix (Fin N) (Fin N) ℝ := B.1
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Bm
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Bm)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_tr : Sᵀ = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm
  have hSS : S * S = Bm := by
    have h := hB.posSemidef.sqrt_mul_transpose_sqrt
    rwa [hS_tr] at h
  have hS_det_ne : S.det ≠ 0 := fun h0 ↦
    hB.det_pos.ne' (show Bm.det = 0 by rw [← hSS, Matrix.det_mul, h0, zero_mul])
  have hS_unit_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det_ne
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit_det
  have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]
  have hBinv_eq : Bm⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Bm * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [hSS]
      _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul_inv, Matrix.mul_one, hS_mul_inv]
  let M : Matrix (Fin N) (Fin N) ℝ := S⁻¹ * Am * S⁻¹
  have hM_posDef : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hM_herm : M.IsHermitian := by
      have h := hA.posSemidef.mul_mul_conjTranspose_same S⁻¹
      rw [hSinv_herm] at h
      exact h.isHermitian
    refine ⟨hM_herm, fun x hx ↦ ?_⟩
    have hSx_ne : S⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (S * S⁻¹) *ᵥ x := by rw [hS_mul_inv, Matrix.one_mulVec]
        _ = S *ᵥ (S⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec x S S⁻¹).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hquad : star x ⬝ᵥ (M *ᵥ x) = star (S⁻¹ *ᵥ x) ⬝ᵥ (Am *ᵥ (S⁻¹ *ᵥ x)) := by
      have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSinv_herm
      simp only [M, star_trivial]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hSinv_tr]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hSx_ne
  have h1_sub_M : (1 - M).PosSemidef := by
    have hconj := (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same S⁻¹
    rw [hSinv_herm] at hconj
    have heq : S⁻¹ * (Bm - Am) * S⁻¹ = 1 - M := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc S⁻¹ * Bm * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSS]
        _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS_inv_mul, hS_mul_inv, one_mul]
    rwa [heq] at hconj
  have hMinv_eq : M⁻¹ = S * Am⁻¹ * S := by
    have hA_mul_inv : Am * Am⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Am (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    refine Matrix.inv_eq_right_inv ?_
    calc (S⁻¹ * Am * S⁻¹) * (S * Am⁻¹ * S)
        = S⁻¹ * Am * (S⁻¹ * S) * Am⁻¹ * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (Am * Am⁻¹) * S := by rw [hS_inv_mul, Matrix.mul_one, Matrix.mul_assoc S⁻¹]
      _ = 1 := by rw [hA_mul_inv, Matrix.mul_one, hS_inv_mul]
  have hMinv_sub := posSemidef_inv_sub_one_of_posDef_of_one_sub_posSemidef hM_posDef h1_sub_M
  rw [Matrix.le_iff]
  have hconj := hMinv_sub.mul_mul_conjTranspose_same S⁻¹
  rw [hSinv_herm] at hconj
  have heq : S⁻¹ * (M⁻¹ - 1) * S⁻¹ = Am⁻¹ - Bm⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hBinv_eq, hMinv_eq]
    congr 1
    calc S⁻¹ * (S * Am⁻¹ * S) * S⁻¹
        = (S⁻¹ * S) * Am⁻¹ * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Am⁻¹ := by rw [hS_inv_mul, hS_mul_inv, one_mul, Matrix.mul_one]
  rwa [heq] at hconj

private lemma dotProduct_cfc_mulVec_eq_sum {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) (f : ℝ → ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (cfc f P *ᵥ x) =
      ∑ i : Fin N, f (hP.eigenvalues i) *
        ‖hP.eigenvectorBasis.repr (WithLp.toLp 2 x) i‖ ^ 2 := by
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have hquad : x ⬝ᵥ (cfc f P *ᵥ x) = ⟪Matrix.toEuclideanLin (cfc f P) y, y⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hw : ∀ i : Fin N,
      Matrix.toEuclideanLin (cfc f P) (hP.eigenvectorBasis i) =
        f (hP.eigenvalues i) • hP.eigenvectorBasis i := fun i ↦
    hP.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hP.toEuclideanLin_eigenvectorBasis i)
  have hsum := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
    (Matrix.toEuclideanLin (cfc f P)) hP.eigenvectorBasis hw y
  rw [RCLike.re_to_real] at hsum
  exact hquad.trans hsum

private lemma cfc_shifted_inv_eq_inv_add_smul {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (P + u • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef ∧
      cfc (fun s : ℝ ↦ (u + s)⁻¹) P = (P + u • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
  have hP_sa : IsSelfAdjoint P := Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian
  have hPu : (P + u • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hP.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all u)), fun x hx ↦ ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have h1 : 0 < star x ⬝ᵥ (P *ᵥ x) := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hx
    have h2 : 0 ≤ u * (star x ⬝ᵥ x) := mul_nonneg hu (by
      rw [star_trivial]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    linarith
  refine ⟨hPu, (Matrix.inv_eq_right_inv ?_).symm⟩
  have hspec_pos : ∀ s ∈ spectrum ℝ P, 0 < s := by
    intro s hs
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨i, rfl⟩ := hs
    exact hP.isHermitian.posDef_iff_eigenvalues_pos.mp hP i
  have hcont_lin : ContinuousOn (fun s : ℝ ↦ u + s) (spectrum ℝ P) :=
    (continuous_const.add continuous_id).continuousOn
  have hcont_inv : ContinuousOn (fun s : ℝ ↦ (u + s)⁻¹) (spectrum ℝ P) :=
    hcont_lin.inv₀ fun s hs ↦ by linarith [hspec_pos s hs]
  have hcfc_lin : cfc (fun s : ℝ ↦ u + s) P = P + u • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [cfc_add P (fun _ : ℝ ↦ u) (fun s : ℝ ↦ s) continuousOn_const continuousOn_id,
      cfc_const u P hP_sa, Algebra.algebraMap_eq_smul_one, cfc_id' ℝ P hP_sa, add_comm]
  rw [← hcfc_lin, ← cfc_mul (fun s : ℝ ↦ u + s) (fun s : ℝ ↦ (u + s)⁻¹) P hcont_lin hcont_inv]
  have hcongr : cfc (fun s : ℝ ↦ (u + s) * (u + s)⁻¹) P = cfc (fun _ : ℝ ↦ (1 : ℝ)) P :=
    cfc_congr fun s hs ↦ mul_inv_cancel₀ (by linarith [hspec_pos s hs])
  rw [hcongr, cfc_const 1 P hP_sa, map_one]

private lemma integral_inv_sub_inv_eq_log {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∫ u in (0 : ℝ)..M, ((u + 1)⁻¹ - (u + c)⁻¹) =
      Real.log c + Real.log ((M + 1) / (M + c)) := by
  let F : ℝ → ℝ := fun u ↦ Real.log (u + 1) - Real.log (u + c)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) M, HasDerivAt F ((u + 1)⁻¹ - (u + c)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hM] at hu
    have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
    have huc : u + c ≠ 0 := by linarith [hu.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (u + 1)⁻¹ u := by
      simpa only [one_div] using ((hasDerivAt_id' u).add_const 1).log hu1
    have hdc : HasDerivAt (fun t : ℝ ↦ Real.log (t + c)) (u + c)⁻¹ u := by
      simpa only [one_div] using ((hasDerivAt_id' u).add_const c).log huc
    exact hd1.sub hdc
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u + 1)⁻¹ - (u + c)⁻¹) volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hM]
    exact ((continuousOn_id.add continuousOn_const).inv₀
        fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1]).sub
      ((continuousOn_id.add continuousOn_const).inv₀
        fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_add, Real.log_one, zero_sub, sub_neg_eq_add]
  rw [Real.log_div (by linarith) (by linarith)]
  ring

private lemma tendsto_log_ratio_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℝ ↦ Real.log ((M + 1) / (M + c))) atTop (𝓝 0) := by
  have hrat : Tendsto (fun M : ℝ ↦ (1 + M⁻¹) / (1 + c * M⁻¹)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℝ ↦ 1 + M⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    have h2 : Tendsto (fun M : ℝ ↦ 1 + c * M⁻¹) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    simpa [Pi.div_def] using Filter.Tendsto.div h1 h2 (by norm_num)
  have hcongr : (fun M : ℝ ↦ (M + 1) / (M + c)) =ᶠ[atTop]
      fun M : ℝ ↦ (1 + M⁻¹) / (1 + c * M⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hMc : M + c ≠ 0 := by linarith
    field_simp [hM.ne', hMc]
  have hlim := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hrat.congr' hcongr.symm))
  simpa only [Function.comp_def, Real.log_one] using hlim

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b ∧
      (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hj_int := hf j (Finset.mem_insert_self j s)
      simp_rw [Finset.sum_insert hj]
      exact ⟨hj_int.add hint_s, by rw [intervalIntegral.integral_add hj_int hint_s, heq_s]⟩

/-- **Löwner–Heinz / operator monotonicity of `Real.log` on `(0, ∞)`**: for every `N : ℕ` and
positive definite `N × N` real symmetric matrices `A ≤ B`, `cfc Real.log A ≤ cfc Real.log B`. -/
theorem isOperatorMonotoneOn_log : IsOperatorMonotoneOn (Set.Ioi 0) Real.log := by
  rw [isOperatorMonotoneOn_def]
  intro N
  rw [isMatrixMonotoneOn_def]
  intro A hA_spec B hB_spec hAB
  rw [← posDefSymMatrix_eq_spectralSubset_Ioi, mem_posDefSymMatrix_iff] at hA_spec hB_spec
  have hA_herm : (A : Matrix (Fin N) (Fin N) ℝ).IsHermitian := hA_spec.isHermitian
  have hB_herm : (B : Matrix (Fin N) (Fin N) ℝ).IsHermitian := hB_spec.isHermitian
  have hsub_herm : (cfc Real.log (B : Matrix (Fin N) (Fin N) ℝ) -
      cfc Real.log (A : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsub_herm, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
    dotProduct_cfc_mulVec_eq_sum hA_herm Real.log x,
    dotProduct_cfc_mulVec_eq_sum hB_herm Real.log x]
  let wA : Fin N → ℝ := fun i ↦ ‖hA_herm.eigenvectorBasis.repr (WithLp.toLp 2 x) i‖ ^ 2
  let wB : Fin N → ℝ := fun i ↦ ‖hB_herm.eigenvectorBasis.repr (WithLp.toLp 2 x) i‖ ^ 2
  have hpointwise : ∀ u : ℝ, 0 ≤ u →
      ∑ i : Fin N, ((u + 1)⁻¹ - (u + hA_herm.eigenvalues i)⁻¹) * wA i ≤
        ∑ i : Fin N, ((u + 1)⁻¹ - (u + hB_herm.eigenvalues i)⁻¹) * wB i := by
    intro u hu
    let g : ℝ → ℝ := fun s ↦ (u + 1)⁻¹ - (u + s)⁻¹
    let Au : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
      ⟨(A : Matrix (Fin N) (Fin N) ℝ) + u • 1,
        A.2.add ((IsSelfAdjoint.all u).smul (IsSelfAdjoint.one _))⟩
    let Bu : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
      ⟨(B : Matrix (Fin N) (Fin N) ℝ) + u • 1,
        B.2.add ((IsSelfAdjoint.all u).smul (IsSelfAdjoint.one _))⟩
    have hAu_le_Bu : Au ≤ Bu := by
      rw [selfAdjoint_le_iff_posSemidef]
      change (((B : Matrix (Fin N) (Fin N) ℝ) + u • 1) -
        ((A : Matrix (Fin N) (Fin N) ℝ) + u • 1)).PosSemidef
      rw [add_sub_add_right_eq_sub]
      exact Matrix.le_iff.mp hAB
    obtain ⟨hAu_pos, _⟩ := cfc_shifted_inv_eq_inv_add_smul hA_spec hu
    have hinv_le : (Bu : Matrix (Fin N) (Fin N) ℝ)⁻¹ ≤ (Au : Matrix (Fin N) (Fin N) ℝ)⁻¹ :=
      (posDef_inv_le_inv hAu_pos hAu_le_Bu).2
    have hcfc_g_eq : ∀ (P : selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
        (hP : (P : Matrix (Fin N) (Fin N) ℝ).PosDef),
        cfc g (P : Matrix (Fin N) (Fin N) ℝ) =
          (u + 1)⁻¹ • 1 - ((P : Matrix (Fin N) (Fin N) ℝ) + u • 1)⁻¹ := by
      intro P hP
      have hspec : ∀ s ∈ spectrum ℝ (P : Matrix (Fin N) (Fin N) ℝ), 0 < s := by
        intro s hs
        rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
        obtain ⟨i, rfl⟩ := hs
        exact hP.isHermitian.posDef_iff_eigenvalues_pos.mp hP i
      have hcont : ContinuousOn (fun s : ℝ ↦ (u + s)⁻¹)
          (spectrum ℝ (P : Matrix (Fin N) (Fin N) ℝ)) :=
        (continuousOn_const.add continuousOn_id).inv₀
          fun s hs h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hspec s hs]
      have hP_sa : IsSelfAdjoint (P : Matrix (Fin N) (Fin N) ℝ) := P.2
      rw [show g = fun s : ℝ ↦ (u + 1)⁻¹ - (u + s)⁻¹ from rfl,
        cfc_sub (fun _ : ℝ ↦ (u + 1)⁻¹) (fun s : ℝ ↦ (u + s)⁻¹) _ continuousOn_const hcont,
        cfc_const _ _ hP_sa, Algebra.algebraMap_eq_smul_one,
        (cfc_shifted_inv_eq_inv_add_smul hP hu).2]
    have hquad_le : x ⬝ᵥ (cfc g (A : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) ≤
        x ⬝ᵥ (cfc g (B : Matrix (Fin N) (Fin N) ℝ) *ᵥ x) := by
      have hdiff_psd : (cfc g (B : Matrix (Fin N) (Fin N) ℝ) -
          cfc g (A : Matrix (Fin N) (Fin N) ℝ)).PosSemidef := by
        rw [hcfc_g_eq A hA_spec, hcfc_g_eq B hB_spec, sub_sub_sub_cancel_left]
        exact Matrix.le_iff.mp hinv_le
      have hx_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_psd).2 x
      rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hx_nn
    simpa only [dotProduct_cfc_mulVec_eq_sum hA_herm g x,
      dotProduct_cfc_mulVec_eq_sum hB_herm g x, g, wA, wB] using hquad_le
  have hint_le : ∀ M : ℝ, 0 ≤ M →
      ∑ i : Fin N,
          (Real.log (hA_herm.eigenvalues i) +
            Real.log ((M + 1) / (M + hA_herm.eigenvalues i))) * wA i ≤
        ∑ i : Fin N,
          (Real.log (hB_herm.eigenvalues i) +
            Real.log ((M + 1) / (M + hB_herm.eigenvalues i))) * wB i := by
    intro M hM
    have hcontA : ∀ i : Fin N, IntervalIntegrable
        (fun u : ℝ ↦ ((u + 1)⁻¹ - (u + hA_herm.eigenvalues i)⁻¹) * wA i) volume 0 M := fun i ↦ by
      have hc : 0 < hA_herm.eigenvalues i := hA_herm.posDef_iff_eigenvalues_pos.mp hA_spec i
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM]
      exact (((continuousOn_id.add continuousOn_const).inv₀
          fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1]).sub
        ((continuousOn_id.add continuousOn_const).inv₀
          fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1])).mul
        continuousOn_const
    have hcontB : ∀ i : Fin N, IntervalIntegrable
        (fun u : ℝ ↦ ((u + 1)⁻¹ - (u + hB_herm.eigenvalues i)⁻¹) * wB i) volume 0 M := fun i ↦ by
      have hc : 0 < hB_herm.eigenvalues i := hB_herm.posDef_iff_eigenvalues_pos.mp hB_spec i
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hM]
      exact (((continuousOn_id.add continuousOn_const).inv₀
          fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1]).sub
        ((continuousOn_id.add continuousOn_const).inv₀
          fun u hu h0 ↦ by simp only [Pi.add_apply, id_eq] at h0; linarith [hu.1])).mul
        continuousOn_const
    obtain ⟨hsumA_int, hsumA_eq⟩ := intervalIntegrable_and_integral_sum Finset.univ
      fun i _ ↦ hcontA i
    obtain ⟨hsumB_int, hsumB_eq⟩ := intervalIntegrable_and_integral_sum Finset.univ
      fun i _ ↦ hcontB i
    have hmono := intervalIntegral.integral_mono_on hM hsumA_int hsumB_int fun u hu ↦
      hpointwise u hu.1
    rw [hsumA_eq, hsumB_eq] at hmono
    have hevalA : ∀ i : Fin N,
        (∫ u in (0 : ℝ)..M, ((u + 1)⁻¹ - (u + hA_herm.eigenvalues i)⁻¹) * wA i) =
          (Real.log (hA_herm.eigenvalues i) +
            Real.log ((M + 1) / (M + hA_herm.eigenvalues i))) * wA i := fun i ↦ by
      rw [intervalIntegral.integral_mul_const,
        integral_inv_sub_inv_eq_log (hA_herm.posDef_iff_eigenvalues_pos.mp hA_spec i) hM]
    have hevalB : ∀ i : Fin N,
        (∫ u in (0 : ℝ)..M, ((u + 1)⁻¹ - (u + hB_herm.eigenvalues i)⁻¹) * wB i) =
          (Real.log (hB_herm.eigenvalues i) +
            Real.log ((M + 1) / (M + hB_herm.eigenvalues i))) * wB i := fun i ↦ by
      rw [intervalIntegral.integral_mul_const,
        integral_inv_sub_inv_eq_log (hB_herm.posDef_iff_eigenvalues_pos.mp hB_spec i) hM]
    simpa only [hevalA, hevalB] using hmono
  have hlimA : Tendsto (fun M : ℝ ↦ ∑ i : Fin N,
      (Real.log (hA_herm.eigenvalues i) +
        Real.log ((M + 1) / (M + hA_herm.eigenvalues i))) * wA i) atTop
      (𝓝 (∑ i : Fin N, Real.log (hA_herm.eigenvalues i) * wA i)) := by
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    have hc := tendsto_log_ratio_zero (hA_herm.posDef_iff_eigenvalues_pos.mp hA_spec i)
    simpa only [add_zero] using (tendsto_const_nhds.add hc).mul_const (wA i)
  have hlimB : Tendsto (fun M : ℝ ↦ ∑ i : Fin N,
      (Real.log (hB_herm.eigenvalues i) +
        Real.log ((M + 1) / (M + hB_herm.eigenvalues i))) * wB i) atTop
      (𝓝 (∑ i : Fin N, Real.log (hB_herm.eigenvalues i) * wB i)) := by
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    have hc := tendsto_log_ratio_zero (hB_herm.posDef_iff_eigenvalues_pos.mp hB_spec i)
    simpa only [add_zero] using (tendsto_const_nhds.add hc).mul_const (wB i)
  exact le_of_tendsto_of_tendsto hlimA hlimB
    (Filter.eventually_atTop.mpr ⟨0, fun M hM ↦ hint_le M hM⟩)

end OperatorMonotoneLog

/-! ### 2. Example 5(a): Negative von Neumann entropy, strong convexity, and Gibbs duality -/

section VonNeumannEntropy

/-- Convex set `{A ∈ Sym⁺⁺(N, ℝ) | Tr(A) = 1}` of positive definite symmetric density matrices. -/
def posDefDensityMatrices (N : ℕ) : Set (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :=
  {A | (A : Matrix (Fin N) (Fin N) ℝ).PosDef ∧ (A : Matrix (Fin N) (Fin N) ℝ).trace = 1}

theorem posDefDensityMatrices_def (N : ℕ) :
    posDefDensityMatrices N =
      {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) |
        (A : Matrix (Fin N) (Fin N) ℝ).PosDef ∧ (A : Matrix (Fin N) (Fin N) ℝ).trace = 1} := by
  rw [posDefDensityMatrices]

@[simp, grind =]
theorem mem_posDefDensityMatrices_iff {N : ℕ} {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ posDefDensityMatrices N ↔
      (A : Matrix (Fin N) (Fin N) ℝ).PosDef ∧ (A : Matrix (Fin N) (Fin N) ℝ).trace = 1 := by
  rw [posDefDensityMatrices_def]; rfl

/-- Compact convex set `{A ∈ Sym(N, ℝ) | A.IsDensityMatrix}` of all real symmetric density
matrices. -/
def symDensityMatrices (N : ℕ) : Set (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :=
  {A | (A : Matrix (Fin N) (Fin N) ℝ).IsDensityMatrix}

theorem symDensityMatrices_def (N : ℕ) :
    symDensityMatrices N =
      {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) |
        (A : Matrix (Fin N) (Fin N) ℝ).IsDensityMatrix} := by
  rw [symDensityMatrices]

@[simp, grind =]
theorem mem_symDensityMatrices_iff {N : ℕ} {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ symDensityMatrices N ↔ (A : Matrix (Fin N) (Fin N) ℝ).IsDensityMatrix := by
  rw [symDensityMatrices_def]; rfl

/-- Positive definite symmetric density matrices are symmetric density matrices. -/
theorem posDefDensityMatrices_subset_symDensityMatrices (N : ℕ) :
    posDefDensityMatrices N ⊆ symDensityMatrices N :=
  fun _ hA ↦ Matrix.isDensityMatrix_iff.mpr ⟨hA.1.posSemidef, hA.2⟩

/-- `posDefDensityMatrices N` is convex. -/
theorem convex_posDefDensityMatrices (N : ℕ) : Convex ℝ (posDefDensityMatrices N) := by
  intro A hA B hB a b ha hb hab
  refine ⟨convex_posDefSymMatrix N hA.1 hB.1 ha hb hab, ?_⟩
  change (a • (A : Matrix (Fin N) (Fin N) ℝ) + b • (B : Matrix (Fin N) (Fin N) ℝ)).trace = 1
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.2, hB.2, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, hab]

/-- `symDensityMatrices N` is convex. -/
theorem convex_symDensityMatrices (N : ℕ) : Convex ℝ (symDensityMatrices N) := by
  intro A hA B hB a b ha hb hab
  exact Matrix.convex_setOf_isDensityMatrix hA hB ha hb hab

private lemma symDensityMatrices_subset_spectralSubset_Icc (N : ℕ) :
    symDensityMatrices N ⊆ spectralSubset N (Set.Icc 0 1) := by
  intro A hA
  rw [mem_symDensityMatrices_iff] at hA
  rw [mem_spectralSubset_iff_eigenvalues]
  intro i
  let hAH := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  have hnn : ∀ j : Fin N, 0 ≤ hAH.eigenvalues j := fun j ↦ hA.posSemidef.eigenvalues_nonneg j
  have hsum : ∑ j : Fin N, hAH.eigenvalues j = 1 := by
    have htr := hAH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    linarith [hA.trace]
  exact ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq hsum⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `symDensityMatrices N` is compact in `Sym(N, ℝ)`. -/
theorem isCompact_symDensityMatrices (N : ℕ) : IsCompact (symDensityMatrices N) := by
  rw [Subtype.isCompact_iff]
  let box : Set (Matrix (Fin N) (Fin N) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-(N : ℝ)) N
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : ((↑) '' symDensityMatrices N : Set (Matrix (Fin N) (Fin N) ℝ)) =
      {M : Matrix (Fin N) (Fin N) ℝ | Mᵀ = M} ∩
        (⋂ v : Fin N → ℝ, {M : Matrix (Fin N) (Fin N) ℝ | 0 ≤ v ⬝ᵥ (M *ᵥ v)}) ∩
        {M : Matrix (Fin N) (Fin N) ℝ | M.trace = 1} := by
    ext M
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [mem_symDensityMatrices_iff, Matrix.isDensityMatrix_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec] at hA
      refine ⟨⟨?_, Set.mem_iInter.mpr fun v ↦ ?_⟩, hA.2⟩
      · change (A : Matrix (Fin N) (Fin N) ℝ)ᵀ = A
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.1.eq
      · change 0 ≤ v ⬝ᵥ ((A : Matrix (Fin N) (Fin N) ℝ) *ᵥ v)
        simpa only [star_trivial] using hA.1.2 v
    · rintro ⟨⟨hM_tr, hM_quad⟩, hM_trace⟩
      have hM_herm : M.IsHermitian := by
        change Mᴴ = M; rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
      refine ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM_herm⟩, ?_, rfl⟩
      rw [mem_symDensityMatrices_iff, Matrix.isDensityMatrix_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨⟨hM_herm, fun v ↦ ?_⟩, hM_trace⟩
      have hv : 0 ≤ v ⬝ᵥ (M *ᵥ v) := Set.mem_iInter.mp hM_quad v
      simpa only [star_trivial] using hv
  refine hbox.of_isClosed_subset ?_ ?_
  · rw [himg]
    refine ((isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun v ↦ ?_)).inter ?_
    · exact continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j)
    · have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ v ⬝ᵥ (M *ᵥ v)) := by
        have hentry : ∀ i j : Fin N,
            Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) := fun i j ↦
          (continuous_apply j).comp (continuous_apply i)
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_sum_finset _ fun i _ ↦ continuous_const.mul
          (continuous_sum_finset _ fun j _ ↦ (hentry i j).mul continuous_const)
      exact isClosed_Ici.preimage hcont
    · exact isClosed_singleton.preimage
        (continuous_sum_finset _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i))
  · rintro _ ⟨A, hA, rfl⟩ i _ j _
    have hspec := symDensityMatrices_subset_spectralSubset_Icc N hA
    rw [mem_spectralSubset_iff_eigenvalues] at hspec
    have h1a : ((A : Matrix (Fin N) (Fin N) ℝ) i j) ^ 2 ≤
        ∑ l : Fin N, ((A : Matrix (Fin N) (Fin N) ℝ) l j) ^ 2 :=
      Finset.single_le_sum (f := fun l ↦ ((A : Matrix (Fin N) (Fin N) ℝ) l j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h1b : ∑ l : Fin N, ((A : Matrix (Fin N) (Fin N) ℝ) l j) ^ 2 ≤
        ∑ k : Fin N, ∑ l : Fin N, ((A : Matrix (Fin N) (Fin N) ℝ) l k) ^ 2 :=
      Finset.single_le_sum
        (f := fun k ↦ ∑ l : Fin N, ((A : Matrix (Fin N) (Fin N) ℝ) l k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h1 := h1a.trans h1b
    have h2 : ∑ k : Fin N, ∑ l : Fin N, ((A : Matrix (Fin N) (Fin N) ℝ) l k) ^ 2 = ‖A‖ ^ 2 := by
      rw [norm_sq_selfAdjoint_eq_trace_transpose_mul, Matrix.trace]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.transpose_apply, sq]
    have h3 : ‖A‖ ^ 2 ≤ N := by
      rw [norm_sq_selfAdjoint_eq_sum_sq_eigenvalues]
      calc ∑ k : Fin N, (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues k ^ 2
          ≤ ∑ _k : Fin N, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            nlinarith [(hspec k).1, (hspec k).2]
        _ = N := by simp
    have h4 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · norm_num
      · have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hpos
        nlinarith
    have hsq : ((A : Matrix (Fin N) (Fin N) ℝ) i j) ^ 2 ≤ (N : ℝ) ^ 2 := by linarith
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) N], by nlinarith [Nat.cast_nonneg (α := ℝ) N]⟩

/-- For `2 ≤ N`, the positive-definite unit-trace set `posDefDensityMatrices N` is not compact in
`Sym(N, ℝ)` (a rank-one positive semidefinite boundary matrix lies in its closure outside
`posDefDensityMatrices N`). -/
theorem not_isCompact_posDefDensityMatrices {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsCompact (posDefDensityMatrices N) := by
  intro hcomp
  have hclosed : IsClosed (posDefDensityMatrices N) := hcomp.isClosed
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := by intro h; exact absurd (congr_arg Fin.val h) (by simp [i₀, i₁])
  let Pmat : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i : Fin N ↦ if i = i₀ then (1 : ℝ) else 0
  have hP_sa : IsSelfAdjoint Pmat :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_diagonal _)
  let P : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) := ⟨Pmat, hP_sa⟩
  have hP_psd : Pmat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr hP_sa, fun x ↦ ?_⟩
    rw [star_trivial]
    simp only [Pmat, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases h : i = i₀ <;> simp [h, mul_self_nonneg]
  have hP_tr : Pmat.trace = 1 := by simp [Pmat, Matrix.trace_diagonal]
  let Mmat : Matrix (Fin N) (Fin N) ℝ := (Fintype.card (Fin N) : ℝ)⁻¹ • 1
  have hM_pos : Mmat.PosDef := Matrix.posDef_inv_card_smul_one
  have hM_dm : Mmat.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  let M : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
    ⟨Mmat, Matrix.isHermitian_iff_isSelfAdjoint.mp hM_pos.isHermitian⟩
  let seq : ℕ → selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
    fun k ↦ (1 - (1 / ((k : ℝ) + 2))) • P + (1 / ((k : ℝ) + 2)) • M
  have hseq_mem : ∀ k : ℕ, seq k ∈ posDefDensityMatrices N := fun k ↦ by
    let t : ℝ := 1 / ((k : ℝ) + 2)
    have ht0 : 0 < t := by positivity
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr (seq k).2, fun x hx ↦ ?_⟩
      change 0 < star x ⬝ᵥ (((1 - t) • Pmat + t • Mmat) *ᵥ x)
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : 0 ≤ (1 - t) * (star x ⬝ᵥ (Pmat *ᵥ x)) :=
        mul_nonneg ht1 ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 x)
      have h2 : 0 < t * (star x ⬝ᵥ (Mmat *ᵥ x)) :=
        mul_pos ht0 ((Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hx)
      linarith
    · change ((1 - t) • Pmat + t • Mmat).trace = 1
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP_tr, hM_dm.trace,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_add_cancel]
  have hseq_lim : Tendsto seq atTop (𝓝 P) := by
    rw [tendsto_subtype_rng]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have ht : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    change Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * Pmat i j +
      (1 / ((k : ℝ) + 2)) * Mmat i j) atTop (𝓝 (Pmat i j))
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (Pmat i j)).add
      (ht.mul_const (Mmat i j))
  have hP_in : P ∈ posDefDensityMatrices N :=
    hclosed.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)
  let v : Fin N → ℝ := Pi.single i₁ 1
  have hv_ne : v ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP_in.1).2 hv_ne
  have hv_zero : star v ⬝ᵥ (Pmat *ᵥ v) = 0 := by
    simp [Pmat, v, star_trivial, dotProduct, Matrix.mulVec_diagonal, hi₀₁]
  linarith

/-- Negative von Neumann entropy `S(A) = -vonNeumannEntropy(A) = Tr(A log A)` on `Sym(N, ℝ)`. -/
noncomputable def negVonNeumannEntropy {N : ℕ}
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) : ℝ :=
  -(A : Matrix (Fin N) (Fin N) ℝ).vonNeumannEntropy

theorem negVonNeumannEntropy_def {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    negVonNeumannEntropy A = -(A : Matrix (Fin N) (Fin N) ℝ).vonNeumannEntropy := by
  rw [negVonNeumannEntropy]

@[simp, grind =]
theorem negVonNeumannEntropy_apply {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    negVonNeumannEntropy A = -(A : Matrix (Fin N) (Fin N) ℝ).vonNeumannEntropy :=
  negVonNeumannEntropy_def A

/-- Spectral formula `S(A) = ∑ k, λ_k(A) * log(λ_k(A))`. -/
theorem negVonNeumannEntropy_eq_sum_eigenvalues_mul_log {N : ℕ}
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    negVonNeumannEntropy A =
      ∑ k : Fin N,
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues k *
          Real.log ((Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues k) := by
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [negVonNeumannEntropy_def, hA.vonNeumannEntropy_eq_sum_negMulLog, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

/-- Operator formula `S(A) = Tr(A * cfc Real.log A)` on `Sym(N, ℝ)`. -/
theorem negVonNeumannEntropy_eq_trace_mul_cfc_log {N : ℕ}
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    negVonNeumannEntropy A =
      ((A : Matrix (Fin N) (Fin N) ℝ) * cfc Real.log (A : Matrix (Fin N) (Fin N) ℝ)).trace := by
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [negVonNeumannEntropy_def, hA.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, RCLike.re_to_real,
    neg_neg]

/-- Identification `negVonNeumannEntropy = traceFun (fun t ↦ t * Real.log t)`. -/
theorem negVonNeumannEntropy_eq_traceFun {N : ℕ} :
    (negVonNeumannEntropy (N := N)) = traceFun (N := N) (fun t : ℝ ↦ t * Real.log t) := by
  ext A
  rw [negVonNeumannEntropy_eq_sum_eigenvalues_mul_log, traceFun_eq_sum_eigenvalues]

/-- `negVonNeumannEntropy` is globally continuous on `Sym(N, ℝ)`. -/
theorem continuous_negVonNeumannEntropy (N : ℕ) :
    Continuous (negVonNeumannEntropy (N := N)) := by
  let toHerm : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) →
      {M : Matrix (Fin N) (Fin N) ℝ // M.IsHermitian} :=
    fun A ↦ ⟨A.1, Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2⟩
  have hcont_herm : Continuous toHerm := Continuous.subtype_mk continuous_subtype_val _
  have heq : (negVonNeumannEntropy (N := N)) =
      fun A ↦ ∑ k : Fin N, -Real.negMulLog ((toHerm A).2.eigenvalues k) := by
    ext A
    rw [negVonNeumannEntropy_def, (toHerm A).2.vonNeumannEntropy_eq_sum_negMulLog,
      Finset.sum_neg_distrib]
  rw [heq]
  exact continuous_sum_finset _ fun k _ ↦
    Real.continuous_negMulLog.neg.comp
      ((continuous_apply k).comp (Matrix.continuous_eigenvalues.comp hcont_herm))

private lemma contDiffOn_mul_log_Ioi :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t * Real.log t) (Set.Ioi 0) :=
  contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht)

private lemma deriv_mul_log_of_pos {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ s * Real.log s) t = 1 + Real.log t := by
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.negMulLog s) (-(-Real.log t - 1)) t :=
    (Real.hasDerivAt_negMulLog ht.ne').neg
  have hfun : (fun s : ℝ ↦ s * Real.log s) = fun s : ℝ ↦ -Real.negMulLog s := by
    ext s; rw [Real.negMulLog_def]; ring
  rw [hfun, hd.deriv]
  ring

/-- `negVonNeumannEntropy` is convex on `posDefSymMatrix N`. -/
theorem convexOn_negVonNeumannEntropy_posDefSymMatrix (N : ℕ) :
    ConvexOn ℝ (posDefSymMatrix N) (negVonNeumannEntropy (N := N)) := by
  have hfun : (fun t : ℝ ↦ t * Real.log t) = fun t : ℝ ↦ -Real.negMulLog t := by
    ext s; rw [Real.negMulLog_def]; ring
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) := by
    rw [hfun]
    exact (Real.concaveOn_negMulLog.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).neg
  rw [negVonNeumannEntropy_eq_traceFun, posDefSymMatrix_eq_spectralSubset_Ioi]
  exact convexOn_traceFun_spectralSubset hconv

/-- Fréchet derivative of `negVonNeumannEntropy` at any `A ∈ posDefSymMatrix N`. -/
theorem hasFDerivAt_negVonNeumannEntropy {N : ℕ}
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} (hA : A ∈ posDefSymMatrix N) :
    HasFDerivAt (negVonNeumannEntropy (N := N))
      (Matrix.traceSpectralGradCLM (fun t : ℝ ↦ t * Real.log t) A) A := by
  rw [posDefSymMatrix_eq_spectralSubset_Ioi] at hA
  rw [negVonNeumannEntropy_eq_traceFun]
  exact hasFDerivAt_traceFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    (contDiffOn_mul_log_Ioi.of_le (by simp)) hA

/-- Gâteaux derivative of `negVonNeumannEntropy` on `posDefSymMatrix N`:
`dS(A)(X) = Tr((1 + log A) X)`. -/
theorem gateauxDeriv_negVonNeumannEntropy_apply {N : ℕ}
    {A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} (hA : A ∈ posDefSymMatrix N)
    (X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    _root_.gateauxDeriv ℝ (negVonNeumannEntropy (N := N)) A X =
      (((1 : Matrix (Fin N) (Fin N) ℝ) + cfc Real.log (A : Matrix (Fin N) (Fin N) ℝ)) *
        (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
  have hspec : A ∈ spectralSubset N (Set.Ioi 0) := by
    rwa [← posDefSymMatrix_eq_spectralSubset_Ioi]
  rw [negVonNeumannEntropy_eq_traceFun, gateauxDeriv_traceFun_apply_of_contDiffOn isOpen_Ioi
    (convex_Ioi 0) (contDiffOn_mul_log_Ioi.of_le (by simp)) hspec X]
  have hA_sa : IsSelfAdjoint (A : Matrix (Fin N) (Fin N) ℝ) := A.2
  have hcongr : cfc (deriv (fun t : ℝ ↦ t * Real.log t)) (A : Matrix (Fin N) (Fin N) ℝ) =
      cfc (fun t : ℝ ↦ (1 : ℝ) + Real.log t) (A : Matrix (Fin N) (Fin N) ℝ) :=
    cfc_congr fun t ht ↦ deriv_mul_log_of_pos (mem_spectralSubset_iff.mp hspec ht)
  have hcont_log : ContinuousOn Real.log (spectrum ℝ (A : Matrix (Fin N) (Fin N) ℝ)) :=
    Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (mem_spectralSubset_iff.mp hspec ht)
  rw [hcongr, cfc_add _ (fun _ : ℝ ↦ (1 : ℝ)) Real.log continuousOn_const hcont_log,
    cfc_const (1 : ℝ) _ hA_sa, map_one]

/-- `negVonNeumannEntropy` is Gâteaux differentiable on `posDefSymMatrix N`. -/
theorem gateauxDifferentiableOn_negVonNeumannEntropy (N : ℕ) :
    GateauxDifferentiableOn (negVonNeumannEntropy (N := N)) (posDefSymMatrix N) := by
  rw [negVonNeumannEntropy_eq_traceFun, posDefSymMatrix_eq_spectralSubset_Ioi]
  exact gateauxDifferentiableOn_traceFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    (contDiffOn_mul_log_Ioi.of_le (by simp))

/-- The Gâteaux differential of `negVonNeumannEntropy` is isotone on `posDefSymMatrix N`. -/
theorem isIsotoneDerivOn_negVonNeumannEntropy (N : ℕ) :
    IsIsotoneDerivOn (negVonNeumannEntropy (N := N)) (posDefSymMatrix N) := by
  rw [negVonNeumannEntropy_eq_traceFun, posDefSymMatrix_eq_spectralSubset_Ioi,
    isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv isOpen_Ioi (convex_Ioi 0)
      (contDiffOn_mul_log_Ioi.of_le (by simp)),
    isMatrixMonotoneOn_def]
  intro A hA B hB hAB
  have hcfc_eq : ∀ (P : selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
      (hP : P ∈ spectralSubset N (Set.Ioi 0)),
      cfc (deriv (fun t : ℝ ↦ t * Real.log t)) (P : Matrix (Fin N) (Fin N) ℝ) =
        1 + cfc Real.log (P : Matrix (Fin N) (Fin N) ℝ) := by
    intro P hP
    have hP_sa : IsSelfAdjoint (P : Matrix (Fin N) (Fin N) ℝ) := P.2
    have hcongr : cfc (deriv (fun t : ℝ ↦ t * Real.log t)) (P : Matrix (Fin N) (Fin N) ℝ) =
        cfc (fun t : ℝ ↦ (1 : ℝ) + Real.log t) (P : Matrix (Fin N) (Fin N) ℝ) :=
      cfc_congr fun t ht ↦ deriv_mul_log_of_pos (mem_spectralSubset_iff.mp hP ht)
    have hcont : ContinuousOn Real.log (spectrum ℝ (P : Matrix (Fin N) (Fin N) ℝ)) :=
      Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (mem_spectralSubset_iff.mp hP ht)
    rw [hcongr, cfc_add _ (fun _ : ℝ ↦ (1 : ℝ)) Real.log continuousOn_const hcont,
      cfc_const (1 : ℝ) _ hP_sa, map_one]
  rw [hcfc_eq A hA, hcfc_eq B hB, Matrix.le_iff, add_sub_add_left_eq_sub, ← Matrix.le_iff]
  exact isMatrixMonotoneOn_def N (Set.Ioi 0) Real.log |>.mp
    ((isOperatorMonotoneOn_def (Set.Ioi 0) Real.log |>.mp isOperatorMonotoneOn_log) N) hA hB hAB

private lemma strongConvexOn_one_scalar_mul_log_Icc :
    StrongConvexOn (Set.Icc 0 1) 1 (fun t : ℝ ↦ t * Real.log t) := by
  rw [strongConvexOn_iff_convex]
  let g : ℝ → ℝ := fun t ↦ -Real.negMulLog t - (1 / 2 : ℝ) * t ^ 2
  have hcongr : (fun t : ℝ ↦ t * Real.log t - 1 / 2 * ‖t‖ ^ 2) = g := by
    ext t; simp [g, Real.negMulLog_def, Real.norm_eq_abs, sq_abs]
  rw [hcongr]
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (Real.continuous_negMulLog.neg.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (Real.log x + 1 - x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t ↦ -Real.negMulLog t) (-(-Real.log x - 1)) x :=
      (Real.hasDerivAt_negMulLog hx.1.ne').neg
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    convert h1.sub h2 using 1
    ring
  have hg_deriv_eq : EqOn (deriv g) (fun x ↦ Real.log x + 1 - x) (Set.Ioo 0 1) :=
    fun x hx ↦ (hg_deriv x hx).deriv
  have hg' : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg''_at : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv g) (x⁻¹ - 1) x := by
    intro x hx
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log t + 1 - t) (x⁻¹ - 1) x :=
      ((Real.hasDerivAt_log hx.1.ne').add_const 1).sub (hasDerivAt_id' x)
    exact hd.congr_of_eventuallyEq (hg_deriv_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  have hg'' : DifferentiableOn ℝ (deriv g) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hg''_at x hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont hg' hg'' fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [Function.iterate_succ_apply', Function.iterate_one, (hg''_at x hx).deriv]
  exact sub_nonneg.mpr (one_le_inv₀ hx.1 |>.mpr hx.2.le)

private lemma strongConvexOn_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D : Set E} {α : ℝ} {Φ : E → ℝ} (h : StrongConvexOn C α Φ) (hDC : D ⊆ C)
    (hD : Convex ℝ D) : StrongConvexOn D α Φ :=
  ⟨hD, fun _ hx _ hy _ _ ha hb hab ↦ h.2 (hDC hx) (hDC hy) ha hb hab⟩

/-- `negVonNeumannEntropy` is `1`-strongly convex in the Frobenius norm on
`spectralSubset N (Set.Icc 0 1)`. -/
theorem strongConvexOn_one_negVonNeumannEntropy_spectralSubset_Icc (N : ℕ) :
    StrongConvexOn (spectralSubset N (Set.Icc 0 1)) 1 (negVonNeumannEntropy (N := N)) := by
  rw [negVonNeumannEntropy_eq_traceFun]
  exact strongConvexOn_traceFun_spectralSubset strongConvexOn_one_scalar_mul_log_Icc

/-- `negVonNeumannEntropy` is `1`-strongly convex on `{A ∈ posDefSymMatrix N | Tr(A) ≤ 1}`. -/
theorem strongConvexOn_one_negVonNeumannEntropy_trace_le_one (N : ℕ) :
    StrongConvexOn {A ∈ posDefSymMatrix N | (A : Matrix (Fin N) (Fin N) ℝ).trace ≤ 1} 1
      (negVonNeumannEntropy (N := N)) := by
  have hconv : Convex ℝ {A ∈ posDefSymMatrix N | (A : Matrix (Fin N) (Fin N) ℝ).trace ≤ 1} := by
    rintro A ⟨hA_pos, hA_tr⟩ B ⟨hB_pos, hB_tr⟩ a b ha hb hab
    refine ⟨convex_posDefSymMatrix N hA_pos hB_pos ha hb hab, ?_⟩
    change (a • (A : Matrix (Fin N) (Fin N) ℝ) + b • (B : Matrix (Fin N) (Fin N) ℝ)).trace ≤ 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  refine strongConvexOn_subset (strongConvexOn_one_negVonNeumannEntropy_spectralSubset_Icc N)
    ?_ hconv
  rintro A ⟨hA_pos, hA_tr⟩
  rw [mem_posDefSymMatrix_iff] at hA_pos
  rw [mem_spectralSubset_iff_eigenvalues]
  intro i
  let hAH := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  have hpos : ∀ j : Fin N, 0 < hAH.eigenvalues j := hAH.posDef_iff_eigenvalues_pos.mp hA_pos
  have hsum : ∑ j : Fin N, hAH.eigenvalues j = (A : Matrix (Fin N) (Fin N) ℝ).trace := by
    have h := hAH.trace_eq_sum_eigenvalues
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.symm
  exact ⟨(hpos i).le,
    (Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i)).trans (hsum.trans_le hA_tr)⟩

/-- `negVonNeumannEntropy` is `1`-strongly convex on `posDefDensityMatrices N`. -/
theorem strongConvexOn_one_negVonNeumannEntropy_posDefDensityMatrices (N : ℕ) :
    StrongConvexOn (posDefDensityMatrices N) 1 (negVonNeumannEntropy (N := N)) :=
  strongConvexOn_subset (strongConvexOn_one_negVonNeumannEntropy_trace_le_one N)
    (fun _ hA ↦ ⟨hA.1, hA.2.le⟩) (convex_posDefDensityMatrices N)

/-- `negVonNeumannEntropy` is `(1 / 2)`-strongly convex on `posDefDensityMatrices N`. -/
theorem strongConvexOn_half_negVonNeumannEntropy_posDefDensityMatrices (N : ℕ) :
    StrongConvexOn (posDefDensityMatrices N) (1 / 2) (negVonNeumannEntropy (N := N)) :=
  (strongConvexOn_one_negVonNeumannEntropy_posDefDensityMatrices N).mono (by norm_num)

/-- `negVonNeumannEntropy` is `1`-strongly convex on the compact convex set `symDensityMatrices N`.
-/
theorem strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices (N : ℕ) :
    StrongConvexOn (symDensityMatrices N) 1 (negVonNeumannEntropy (N := N)) :=
  strongConvexOn_subset (strongConvexOn_one_negVonNeumannEntropy_spectralSubset_Icc N)
    (symDensityMatrices_subset_spectralSubset_Icc N) (convex_symDensityMatrices N)

/-- `negVonNeumannEntropy` is `(1 / 2)`-strongly convex on the compact convex set
`symDensityMatrices N`. -/
theorem strongConvexOn_half_negVonNeumannEntropy_symDensityMatrices (N : ℕ) :
    StrongConvexOn (symDensityMatrices N) (1 / 2) (negVonNeumannEntropy (N := N)) :=
  (strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices N).mono (by norm_num)

/-- Matrix log-sum-exp functional `Y ↦ log(Tr(e^Y))` on `Sym(N, ℝ)`. -/
noncomputable def matrixLogSumExp {N : ℕ}
    (Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) : ℝ :=
  Real.log (Matrix.reTraceExpFun Y)

theorem matrixLogSumExp_def {N : ℕ} (Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    matrixLogSumExp Y = Real.log (Matrix.reTraceExpFun Y) := by
  rw [matrixLogSumExp]

@[simp, grind =]
theorem matrixLogSumExp_apply {N : ℕ} (Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    matrixLogSumExp Y = Real.log (Matrix.reTraceExpFun Y) :=
  matrixLogSumExp_def Y

private lemma gibbsFreeEnergy_neg_one_eq_neg_matrixLogSumExp {N : ℕ}
    (Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    Matrix.gibbsFreeEnergy (-(Y : Matrix (Fin N) (Fin N) ℝ)) 1 = -matrixLogSumExp Y := by
  rw [Matrix.gibbsFreeEnergy_def, matrixLogSumExp_def, Matrix.reTraceExpFun_def]
  simp

private lemma posDefDensityMatrices_nonempty (N : ℕ) [NeZero N] :
    (posDefDensityMatrices N).Nonempty := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  let Mmat : Matrix (Fin N) (Fin N) ℝ := (Fintype.card (Fin N) : ℝ)⁻¹ • 1
  have hpos : Mmat.PosDef := Matrix.posDef_inv_card_smul_one
  have hdm : Mmat.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  exact ⟨⟨Mmat, Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.isHermitian⟩, hpos, hdm.trace⟩

private lemma inner_sub_negVonNeumannEntropy_le_matrixLogSumExp {N : ℕ}
    (Y ρ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) (hρ : ρ ∈ symDensityMatrices N) :
    ⟪Y, ρ⟫_ℝ - negVonNeumannEntropy ρ ≤ matrixLogSumExp Y := by
  have hY : (Y : Matrix (Fin N) (Fin N) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  have hle := hY.neg.gibbsFreeEnergy_le zero_lt_one hρ
  rw [gibbsFreeEnergy_neg_one_eq_neg_matrixLogSumExp, neg_mul, Matrix.trace_neg, map_neg,
    RCLike.re_to_real, one_mul, ← inner_selfAdjoint_eq_trace] at hle
  rw [negVonNeumannEntropy_def]
  linarith

private lemma exists_gibbs_achieving_matrixLogSumExp {N : ℕ} [NeZero N]
    (Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    ∃ G ∈ posDefDensityMatrices N, ⟪Y, G⟫_ℝ - negVonNeumannEntropy G = matrixLogSumExp Y := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hY : (Y : Matrix (Fin N) (Fin N) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2
  let Gmat : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.gibbsDensity (-(Y : Matrix (Fin N) (Fin N) ℝ)) 1
  have hG_pos : Gmat.PosDef := hY.neg.posDef_gibbsDensity 1
  have hG_dm : Gmat.IsDensityMatrix := hY.neg.isDensityMatrix_gibbsDensity 1
  let G : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
    ⟨Gmat, Matrix.isHermitian_iff_isSelfAdjoint.mp hG_pos.isHermitian⟩
  refine ⟨G, ⟨hG_pos, hG_dm.trace⟩, ?_⟩
  have heq := hY.neg.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy zero_lt_one
  rw [gibbsFreeEnergy_neg_one_eq_neg_matrixLogSumExp, neg_mul, Matrix.trace_neg, map_neg,
    RCLike.re_to_real, one_mul] at heq
  rw [inner_selfAdjoint_eq_trace, negVonNeumannEntropy_def]
  change ((Y : Matrix (Fin N) (Fin N) ℝ) * Gmat).trace - (-Gmat.vonNeumannEntropy) =
    matrixLogSumExp Y
  linarith

/-- For `N ≥ 1`, the restricted Legendre–Fenchel conjugate of `negVonNeumannEntropy` over
`posDefDensityMatrices N` equals `matrixLogSumExp`. -/
theorem restrictedFenchelConjugate_posDefDensityMatrices_negVonNeumannEntropy (N : ℕ) [NeZero N] :
    restrictedFenchelConjugate (posDefDensityMatrices N) (negVonNeumannEntropy (N := N)) =
      matrixLogSumExp (N := N) := by
  ext Y
  have hne := posDefDensityMatrices_nonempty N
  have hsc := strongConvexOn_one_negVonNeumannEntropy_posDefDensityMatrices N
  have hspec := restrictedFenchelConjugate_finite_and_sSup hne zero_lt_one hsc Y
  rw [hspec.2.2]
  obtain ⟨G, hG_mem, hG_eq⟩ := exists_gibbs_achieving_matrixLogSumExp Y
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, G, hG_mem, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact inner_sub_negVonNeumannEntropy_le_matrixLogSumExp Y ρ
      (posDefDensityMatrices_subset_symDensityMatrices N hρ)
  · rw [← hG_eq]
    exact le_csSup hspec.2.1 ⟨G, hG_mem, rfl⟩

/-- For `N ≥ 1`, the restricted Legendre–Fenchel conjugate of `negVonNeumannEntropy` over
`symDensityMatrices N` equals `matrixLogSumExp`. -/
theorem restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy (N : ℕ) [NeZero N] :
    restrictedFenchelConjugate (symDensityMatrices N) (negVonNeumannEntropy (N := N)) =
      matrixLogSumExp (N := N) := by
  ext Y
  have hne : (symDensityMatrices N).Nonempty :=
    (posDefDensityMatrices_nonempty N).mono (posDefDensityMatrices_subset_symDensityMatrices N)
  have hsc := strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices N
  have hspec := restrictedFenchelConjugate_finite_and_sSup hne zero_lt_one hsc Y
  rw [hspec.2.2]
  obtain ⟨G, hG_mem, hG_eq⟩ := exists_gibbs_achieving_matrixLogSumExp Y
  have hG_sym : G ∈ symDensityMatrices N := posDefDensityMatrices_subset_symDensityMatrices N hG_mem
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, G, hG_sym, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact inner_sub_negVonNeumannEntropy_le_matrixLogSumExp Y ρ hρ
  · rw [← hG_eq]
    exact le_csSup hspec.2.1 ⟨G, hG_sym, rfl⟩

/-- `matrixLogSumExp` is convex on `Sym(N, ℝ)` (`N ≥ 1`). -/
theorem convexOn_matrixLogSumExp (N : ℕ) [NeZero N] :
    ConvexOn ℝ Set.univ (matrixLogSumExp (N := N)) := by
  rw [← restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy N]
  have hne : (symDensityMatrices N).Nonempty :=
    (posDefDensityMatrices_nonempty N).mono (posDefDensityMatrices_subset_symDensityMatrices N)
  exact (isStronglySmoothOn_restrictedFenchelConjugate hne zero_lt_one
    (strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices N)).2.1

/-- `matrixLogSumExp` is everywhere Fréchet differentiable on `Sym(N, ℝ)` (`N ≥ 1`). -/
theorem differentiable_matrixLogSumExp (N : ℕ) [NeZero N] :
    Differentiable ℝ (matrixLogSumExp (N := N)) := by
  rw [← restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy N]
  have hne : (symDensityMatrices N).Nonempty :=
    (posDefDensityMatrices_nonempty N).mono (posDefDensityMatrices_subset_symDensityMatrices N)
  exact (isStronglySmoothOn_restrictedFenchelConjugate hne zero_lt_one
    (strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices N)).2.2.1

/-- For `N ≥ 1`, `matrixLogSumExp` is `1`-strongly smooth on `Sym(N, ℝ)` by Fenchel duality with
the `1`-strong convexity of `negVonNeumannEntropy`. -/
theorem isStronglySmoothOn_one_matrixLogSumExp (N : ℕ) [NeZero N] :
    IsStronglySmoothOn Set.univ 1 (matrixLogSumExp (N := N)) := by
  rw [← restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy N]
  have hne : (symDensityMatrices N).Nonempty :=
    (posDefDensityMatrices_nonempty N).mono (posDefDensityMatrices_subset_symDensityMatrices N)
  simpa only [div_one] using (isStronglySmoothOn_restrictedFenchelConjugate hne zero_lt_one
    (strongConvexOn_one_negVonNeumannEntropy_symDensityMatrices N)).2.2.2

/-- For `N ≥ 1`, `matrixLogSumExp` is `2`-strongly smooth on `Sym(N, ℝ)`, deduced from the
`(1 / 2)`-strong convexity of `negVonNeumannEntropy`. -/
theorem isStronglySmoothOn_two_matrixLogSumExp (N : ℕ) [NeZero N] :
    IsStronglySmoothOn Set.univ 2 (matrixLogSumExp (N := N)) := by
  rw [← restrictedFenchelConjugate_symDensityMatrices_negVonNeumannEntropy N]
  have hne : (symDensityMatrices N).Nonempty :=
    (posDefDensityMatrices_nonempty N).mono (posDefDensityMatrices_subset_symDensityMatrices N)
  have h := (isStronglySmoothOn_restrictedFenchelConjugate hne (by norm_num : (0 : ℝ) < 1 / 2)
    (strongConvexOn_half_negVonNeumannEntropy_symDensityMatrices N)).2.2.2
  simpa only [one_div_one_div] using h

end VonNeumannEntropy

/-! ### 3. Example 5(b): `Tr(e^A)`, `2 × 2` non-isotonicity of `d(Tr ∘ exp)`, and diagonal repair -/

section TraceExponential

/-- On `Sym(N, ℝ)`, `Matrix.reTraceExpFun` agrees identically with `traceFun Real.exp`. -/
theorem reTraceExpFun_eq_traceFun_exp (N : ℕ) :
    (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) → ℝ) =
      traceFun (N := N) Real.exp := by
  ext A
  rw [Matrix.reTraceExpFun_def, RCLike.re_to_real, traceFun_apply,
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).cfc_exp]

/-- For `N ≥ 1`, `Matrix.reTraceExpFun A > 0` for every `A ∈ Sym(N, ℝ)`. -/
theorem reTraceExpFun_pos {N : ℕ} [NeZero N]
    (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) : 0 < Matrix.reTraceExpFun A := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  rw [Matrix.reTraceExpFun_def]
  exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).re_trace_exp_pos

/-- `Matrix.reTraceExpFun` is `C¹` on `Sym(N, ℝ)`. -/
theorem contDiff_one_reTraceExpFun (N : ℕ) :
    ContDiff ℝ 1 (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) → ℝ) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin 0) (Fin 0) ℝ) → ℝ) =
        fun _ ↦ 0 := by ext A; rw [Matrix.reTraceExpFun_def]; simp [Matrix.trace]
    rw [hzero]; exact contDiff_const
  · have : NeZero N := ⟨hN⟩
    have heq : (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) → ℝ) =
        Real.exp ∘ matrixLogSumExp (N := N) := by
      ext A; rw [Function.comp_apply, matrixLogSumExp_def, Real.exp_log (reTraceExpFun_pos A)]
    rw [heq]
    exact (Real.contDiff_exp.of_le le_top).comp
      (contDiffOn_univ.mp (isStronglySmoothOn_one_matrixLogSumExp N).contDiffOn)

/-- `Matrix.reTraceExpFun` is convex on `Sym(N, ℝ)`. -/
theorem convexOn_reTraceExpFun (N : ℕ) :
    ConvexOn ℝ Set.univ
      (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) → ℝ) := by
  rw [reTraceExpFun_eq_traceFun_exp N]; exact convexOn_traceFun convexOn_exp

/-- For `N ≥ 1`, `Matrix.reTraceExpFun` (`A ↦ Tr(e^A)`) is `log`-convex on `Sym(N, ℝ)`. -/
theorem convexOn_log_reTraceExpFun (N : ℕ) [NeZero N] :
    ConvexOn ℝ Set.univ
      (fun A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) ↦ Real.log (Matrix.reTraceExpFun A)) := by
  have heq : (fun A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) ↦ Real.log (Matrix.reTraceExpFun A)) =
      matrixLogSumExp (N := N) := funext fun A ↦ (matrixLogSumExp_def A).symm
  rw [heq]; exact convexOn_matrixLogSumExp N

/-- Gâteaux derivative of `Matrix.reTraceExpFun` on `Sym(N, ℝ)`:
`d(Tr ∘ exp)(A)(X) = Tr(e^A X)`. -/
theorem gateauxDeriv_reTraceExpFun_apply {N : ℕ}
    (A X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    _root_.gateauxDeriv ℝ Matrix.reTraceExpFun A X =
      (NormedSpace.exp (A : Matrix (Fin N) (Fin N) ℝ) * (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
  have hfd := Matrix.hasFDerivAt_reTraceExpFun A
  calc _root_.gateauxDeriv ℝ Matrix.reTraceExpFun A X
      = Matrix.reTraceExpGradCLM A X :=
        DFunLike.congr_fun hfd.hasGateauxDerivAt.gateauxDeriv X
    _ = (NormedSpace.exp (A : Matrix (Fin N) (Fin N) ℝ) *
          (X : Matrix (Fin N) (Fin N) ℝ)).trace := by
        simpa only [RCLike.re_to_real] using Matrix.reTraceExpGradCLM_apply A X

/-- `Real.exp` is NOT `2 × 2` operator monotone: for `A = [[0, 2], [2, 0]] ≤ B = [[3, 2], [2, 0]]`,
`e^B - e^A` fails to be positive semidefinite along `v = (1, -2)`. -/
theorem not_isMatrixMonotoneOn_two_exp : ¬ IsMatrixMonotoneOn 2 Set.univ Real.exp := by
  intro hmono
  let Amat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![2, 0]]
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![2, 0]]
  have hA_sa : IsSelfAdjoint Amat := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Amat]
  have hB_sa : IsSelfAdjoint Bmat := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat]
  have hA_herm : Amat.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hA_sa
  have hB_herm : Bmat.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hB_sa
  let A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Amat, hA_sa⟩
  let B : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Bmat, hB_sa⟩
  have hAB : A ≤ B := by
    rw [selfAdjoint_le_iff_dotProduct_mulVec]; intro w
    simp only [A, B, Amat, Bmat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (w 0)]
  have hA_mem : A ∈ spectralSubset 2 Set.univ := by rw [spectralSubset_univ]; trivial
  have hB_mem : B ∈ spectralSubset 2 Set.univ := by rw [spectralSubset_univ]; trivial
  have hexp_le : cfc Real.exp Amat ≤ cfc Real.exp Bmat :=
    isMatrixMonotoneOn_def 2 Set.univ Real.exp |>.mp hmono hA_mem hB_mem hAB
  let vy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hquad_le : ⟪Matrix.toEuclideanLin (cfc Real.exp Amat) vy, vy⟫_ℝ ≤
      ⟪Matrix.toEuclideanLin (cfc Real.exp Bmat) vy, vy⟫_ℝ := by
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hexp_le)).2 ![1, -2]
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    have hq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        ⟪Matrix.toEuclideanLin M vy, vy⟫_ℝ = ![1, -2] ⬝ᵥ (M *ᵥ ![1, -2]) := fun M ↦ by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rwa [hq, hq]
  have hB_eig : Matrix.toEuclideanLin Bmat vy = ((-1 : ℝ) : ℝ) • vy := by
    ext i; change (Bmat *ᵥ vy.ofLp) i = ((-1 : ℝ) • vy).ofLp i
    fin_cases i <;> simp [vy, Bmat, Matrix.mulVec]; norm_num
  have hB_exp : Matrix.toEuclideanLin (cfc Real.exp Bmat) vy = Real.exp (-1) • vy :=
    hB_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.exp hB_eig
  have hB_val : ⟪Matrix.toEuclideanLin (cfc Real.exp Bmat) vy, vy⟫_ℝ = 5 * Real.exp (-1) := by
    rw [hB_exp, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [vy, dotProduct, Fin.sum_univ_two]; ring
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hA_eig1 : Matrix.toEuclideanLin Amat u₁ = ((2 : ℝ) : ℝ) • u₁ := by
    ext i; change (Amat *ᵥ u₁.ofLp) i = ((2 : ℝ) • u₁).ofLp i
    fin_cases i <;> simp [u₁, Amat, Matrix.mulVec]
  have hA_eig2 : Matrix.toEuclideanLin Amat u₂ = ((-2 : ℝ) : ℝ) • u₂ := by
    ext i; change (Amat *ᵥ u₂.ofLp) i = ((-2 : ℝ) • u₂).ofLp i
    fin_cases i <;> simp [u₂, Amat, Matrix.mulVec]
  have hA_exp1 : Matrix.toEuclideanLin (cfc Real.exp Amat) u₁ = Real.exp 2 • u₁ :=
    hA_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.exp hA_eig1
  have hA_exp2 : Matrix.toEuclideanLin (cfc Real.exp Amat) u₂ = Real.exp (-2) • u₂ :=
    hA_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.exp hA_eig2
  have hvy_decomp : vy = (-1 / 2 : ℝ) • u₁ + (3 / 2 : ℝ) • u₂ := by
    ext i; fin_cases i <;> simp [vy, u₁, u₂] <;> norm_num
  have hA_val : ⟪Matrix.toEuclideanLin (cfc Real.exp Amat) vy, vy⟫_ℝ =
      (1 / 2 : ℝ) * Real.exp 2 + (9 / 2 : ℝ) * Real.exp (-2) := by
    have hlin : Matrix.toEuclideanLin (cfc Real.exp Amat) vy =
        (-1 / 2 : ℝ) • (Real.exp 2 • u₁) + (3 / 2 : ℝ) • (Real.exp (-2) • u₂) := by
      rw [hvy_decomp, map_add, map_smul, map_smul, hA_exp1, hA_exp2]
    rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have hu1v : ⟪u₁, vy⟫_ℝ = -1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [u₁, vy, dotProduct, Fin.sum_univ_two]; norm_num
    have hu2v : ⟪u₂, vy⟫_ℝ = 3 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [u₂, vy, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hu1v, hu2v]; ring
  rw [hA_val, hB_val] at hquad_le
  have he_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have he1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have h := mul_le_mul he_half he_half (by norm_num) (by positivity)
    rw [← Real.exp_add] at h; norm_num at h ⊢; exact h
  have he2 : (81 / 16 : ℝ) ≤ Real.exp 2 := by
    have h := mul_le_mul he1 he1 (by norm_num) (by positivity)
    rw [← Real.exp_add] at h; norm_num at h ⊢; exact h
  have he_neg1 : Real.exp (-1) ≤ 4 / 9 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) he1).trans_eq (by norm_num)
  linarith [Real.exp_pos (-2)]

/-- `Matrix.reTraceExpFun` (`A ↦ Tr(e^A)`) does not have an isotone Gâteaux differential on
`Sym(2, ℝ)`. -/
theorem not_isIsotoneDerivOn_reTraceExpFun_two :
    ¬ IsIsotoneDerivOn
      (Matrix.reTraceExpFun : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) → ℝ) Set.univ := by
  rw [reTraceExpFun_eq_traceFun_exp 2, ← spectralSubset_univ 2,
    isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv isOpen_univ convex_univ
      (Real.contDiff_exp.of_le le_top).contDiffOn, Real.deriv_exp]
  exact not_isMatrixMonotoneOn_two_exp

/-- Isometric positive linear embedding `x ↦ diagonal x` from `EuclideanSpace ℝ (Fin N)` into
`Sym(N, ℝ)`. -/
def diagSymMatrix {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
  ⟨Matrix.diagonal x.ofLp,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_diagonal x.ofLp)⟩

theorem diagSymMatrix_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (diagSymMatrix x : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x.ofLp := by
  rw [diagSymMatrix]

@[simp, grind =]
theorem coe_diagSymMatrix {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (diagSymMatrix x : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x.ofLp :=
  diagSymMatrix_def x

/-- Continuous linear map version of `diagSymMatrix`. -/
noncomputable def diagSymMatrixCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
  LinearMap.mkContinuous
    { toFun := diagSymMatrix
      map_add' := fun x y ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        rw [coe_diagSymMatrix]
        change Matrix.diagonal (x + y).ofLp i j =
          Matrix.diagonal x.ofLp i j + Matrix.diagonal y.ofLp i j
        by_cases h : i = j <;> simp [h]
      map_smul' := fun r x ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        rw [coe_diagSymMatrix]
        change Matrix.diagonal (r • x).ofLp i j = r * Matrix.diagonal x.ofLp i j
        by_cases h : i = j <;> simp [h] }
    1 fun x ↦ by
      have hsq : ‖diagSymMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_selfAdjoint_eq_trace_transpose_mul, coe_diagSymMatrix,
          Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
          EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      have hnorm : ‖diagSymMatrix x‖ = ‖x‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      change ‖diagSymMatrix x‖ ≤ 1 * ‖x‖
      rw [hnorm, one_mul]

theorem diagSymMatrixCLM_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    diagSymMatrixCLM N x = diagSymMatrix x := by
  rw [diagSymMatrixCLM]; rfl

@[simp, grind =]
theorem diagSymMatrixCLM_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    diagSymMatrixCLM N x = diagSymMatrix x :=
  diagSymMatrixCLM_def N x

private lemma diagSymMatrix_mono {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≤ y) :
    diagSymMatrix x ≤ diagSymMatrix y := by
  rw [selfAdjoint_le_iff_dotProduct_mulVec]
  intro v
  simp only [coe_diagSymMatrix, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : x.ofLp i ≤ y.ofLp i := hxy i
  nlinarith [sq_nonneg (v i)]

private lemma exp_diagonal_real {N : ℕ} (d : Fin N → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.exp (d i)) := by
  have hd_herm : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  rw [← hd_herm.cfc_exp]
  ext i j
  let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hv_eig : Matrix.toEuclideanLin (Matrix.diagonal d) v = (d j) • v := by
    ext k
    change (Matrix.diagonal d *ᵥ v.ofLp) k = ((d j) • v).ofLp k
    by_cases hkj : k = j <;> simp [v, Matrix.mulVec_diagonal, hkj]
  have hv_exp := hd_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.exp hv_eig
  have hrow : (cfc Real.exp (Matrix.diagonal d) *ᵥ v.ofLp) i =
      (Real.exp (d j) • v).ofLp i := congr_arg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp i) hv_exp
  by_cases hij : i = j
  · subst hij; simpa [v, Matrix.mulVec] using hrow
  · simpa [v, Matrix.mulVec, hij] using hrow

/-- Along diagonal matrices `diagSymMatrix x ≤ diagSymMatrix y` (`x ≤ y`) and nonnegative diagonal
directions `diagSymMatrix h` (`0 ≤ h`), the Gâteaux differential of `Matrix.reTraceExpFun` is
monotone. -/
theorem gateauxDeriv_reTraceExpFun_diag_mono {N : ℕ} {x y h : EuclideanSpace ℝ (Fin N)}
    (hxy : x ≤ y) (hh : 0 ≤ h) :
    _root_.gateauxDeriv ℝ Matrix.reTraceExpFun (diagSymMatrix x) (diagSymMatrix h) ≤
      _root_.gateauxDeriv ℝ Matrix.reTraceExpFun (diagSymMatrix y) (diagSymMatrix h) := by
  rw [gateauxDeriv_reTraceExpFun_apply, gateauxDeriv_reTraceExpFun_apply, coe_diagSymMatrix,
    coe_diagSymMatrix, coe_diagSymMatrix, exp_diagonal_real, exp_diagonal_real,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Matrix.trace_diagonal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhi : 0 ≤ h.ofLp i := hh i
  have hle : Real.exp (x.ofLp i) ≤ Real.exp (y.ofLp i) := Real.exp_le_exp.mpr (hxy i)
  exact mul_le_mul_of_nonneg_right hle hhi

/-- Restricting `matrixLogSumExp` to diagonal symmetric matrices recovers the vector `logSumExp`
functional on `EuclideanSpace ℝ (Fin N)`. -/
theorem matrixLogSumExp_diagSymMatrix {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    matrixLogSumExp (diagSymMatrix x) = logSumExp x := by
  rw [matrixLogSumExp_def, Matrix.reTraceExpFun_def, coe_diagSymMatrix, exp_diagonal_real,
    Matrix.trace_diagonal, RCLike.re_to_real, logSumExp_def]

/-- For `2 ≤ N`, the Gâteaux differential of `matrixLogSumExp` (`Y ↦ log(Tr(e^Y))`) is not
isotone on `Sym(N, ℝ)`. -/
theorem not_isIsotoneDerivOn_matrixLogSumExp {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsIsotoneDerivOn (matrixLogSumExp (N := N)) Set.univ := by
  have : NeZero N := ⟨by omega⟩
  intro hiso
  apply not_isIsotoneDerivOn_logSumExp hN
  rw [isIsotoneDerivOn_def]
  intro x _ y _ hxy
  refine (operatorConeLe_def _ _).mpr fun h hh ↦ ?_
  have hfun : (logSumExp (N := N)) = matrixLogSumExp ∘ diagSymMatrixCLM N := by
    ext z
    rw [Function.comp_apply, diagSymMatrixCLM_apply, matrixLogSumExp_diagSymMatrix]
  have hgateaux : ∀ z : EuclideanSpace ℝ (Fin N),
      _root_.gateauxDeriv ℝ (logSumExp (N := N)) z h =
        _root_.gateauxDeriv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z) (diagSymMatrix h) := by
    intro z
    have hfd_z := (differentiable_matrixLogSumExp N (diagSymMatrix z)).hasFDerivAt
    have hcomp : HasFDerivAt (logSumExp (N := N))
        ((fderiv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z)).comp (diagSymMatrixCLM N)) z := by
      rw [hfun]
      have hfd_clm : HasFDerivAt (matrixLogSumExp (N := N))
          (fderiv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z)) (diagSymMatrixCLM N z) := by
        rwa [diagSymMatrixCLM_apply]
      exact hfd_clm.comp z (diagSymMatrixCLM N).hasFDerivAt
    calc _root_.gateauxDeriv ℝ (logSumExp (N := N)) z h
        = ((fderiv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z)).comp
            (diagSymMatrixCLM N)) h :=
          DFunLike.congr_fun hcomp.hasGateauxDerivAt.gateauxDeriv h
      _ = fderiv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z) (diagSymMatrix h) := by
          rw [ContinuousLinearMap.comp_apply, diagSymMatrixCLM_apply]
      _ = _root_.gateauxDeriv ℝ (matrixLogSumExp (N := N)) (diagSymMatrix z) (diagSymMatrix h) :=
          (DFunLike.congr_fun hfd_z.hasGateauxDerivAt.gateauxDeriv (diagSymMatrix h)).symm
  rw [hgateaux x, hgateaux y]
  have h0_le : (0 : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) ≤ diagSymMatrix h := by
    have h0 : diagSymMatrix (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
      ext i j; rw [coe_diagSymMatrix]; simp
    rw [← h0]
    exact diagSymMatrix_mono hh
  exact (operatorConeLe_def _ _).mp
    (isIsotoneDerivOn_def _ _ |>.mp hiso (Set.mem_univ _) (Set.mem_univ _)
      (diagSymMatrix_mono hxy)) h0_le

end TraceExponential

end Papers.arxiv_2104_11605

