/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.Defs

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Telescopic Traces, Spectral Localization, Tridiagonal Uniqueness, and Cauchy/Vandermonde Bridges

This module formalizes Section 2 (introductory results), Remarks 1–2, the Jacobi/tridiagonal
specialization (Section 3.1), cubic and inverse border quadratic forms, diagonal shifting, and the
Appendix A–B Vandermonde and Cauchy matrix identities:

1. **Theorem 1**:
   direct formulas recovering every diagonal entry `A i i` and squared off-diagonal column norm
   `‖a^{(n)}‖^2` from the nested leading spectra `σ^{(1)}, …, σ^{(N)}`, together with the
   uniqueness theorem `isHermitian_diag_and_borderNorm_eq_of_leadingEigenvaluesInc_eq`.
2. **Remark 1**:
   Gershgorin localization `isHermitian_eigenvaluesInc_mem_gershgorin_closedBall` paired
   with the inverse spectral sphere confinement `isHermitian_leadingBorderVec_mem_sphere`.
3. **Remark 2 and Section 3.1 (Jacobi uniqueness)**:
   full reconstruction of arbitrary real symmetric tridiagonal matrices (`IsBanded 1 1`) from
   all leading spectra plus off-diagonal signs, and two-spectra uniqueness (`σ^{(N)}`, `σ^{(N-1)}`,
   plus off-diagonal signs) for Jacobi matrices with nonzero off-diagonal entries.
4. **Cubic/inverse border forms and diagonal shift**:
   spectral and trace/determinant expressions for `a ⬝ᵥ (A^{(n)} *ᵥ a)` and
   `a ⬝ᵥ ((A^{(n)})⁻¹ *ᵥ a)`, and invertibility of all leading minors under a uniform real scalar
   shift `A + c • 1` preserving regularity and eigenvectors.
5. **Appendix A & B bridges**:
   paper-indexed formulations of `\label{cauchy-symmetry}`, Gow's inverse, Cauchy double sums,
   Lemma 7, Lemma 8, Proposition 9, and the repaired transposed Vandermonde inverse
   Lemma 10.

## Main declarations

* `diagFromSpectra`, `borderNormSqFromSpectra`,
  `isHermitian_diag_eq_sum_eigenvaluesInc`,
  `isHermitian_borderNormSq_eq_sum_eigenvaluesInc`,
  `isHermitian_diag_and_borderNorm_eq_of_leadingEigenvaluesInc_eq`
* `isHermitian_eigenvaluesInc_mem_gershgorin_closedBall`,
  `isHermitian_leadingBorderVec_mem_sphere`
* `isHermitian_tridiag_border_abs_eq`,
  `tridiag_eq_of_leadingEigenvaluesInc_eq_of_signInd_eq`,
  `symTridiag_eq_of_topTwo_charpoly_eq_of_signInd_eq`,
  `symTridiag_eq_of_topTwo_eigenvaluesInc_eq_of_signInd_eq`
* `isHermitian_leadingBorderVec_cubic_eq_trace`,
  `isHermitian_leadingBorderVec_cubic_eq_sum_eigenbasis`,
  `isHermitian_leadingBorderVec_inv_eq_det`,
  `isHermitian_leadingBorderVec_inv_eq_sum_eigenbasis`,
  `isHermitian_exists_shift_all_leading_det_ne_zero`
* `cauchySubMatrix_eq_paper_vandermonde`,
  `sum_pow_div_nodalEraseProd_eq_zero`,
  `sum_pow_div_nodalEraseProd_sub_one`,
  `sum_pow_div_nodalEraseProd_eq`,
  `sum_inv_mul_nodalEraseProd_eq`,
  `xiSq_sum_cauchyInv_eq`,
  `paper_vandermonde_transpose_inv_apply`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`):
  - `\label{thm1}`, `\label{radius}`: Section 1 (`TelescopicRecovery`).
  - `\label{rem1}`: Section 2 (`GershgorinConfinement`).
  - `\label{rem2}` and Section 3.1: Section 3 (`TridiagonalUniqueness`).
  - `\label{third}`, diagonal shift (line 210): Section 4
    (`QuadraticFormsAndShift`).
  - Appendix A (`\label{cauchy-symmetry}`, Gow Eq 750, sum Eq 754, Lemma 7
    `\label{vandermonde}`, Lemma 8 `\label{summation}`,
    Prop 9 `\label{summation1}`, Eq 965) and Appendix B (`\label{identity-xi}`, repaired Lemma 10
    `\label{vandermonde-inv}`): Section 5 (`AppendixBridges`).

## Formalization notes

* Lemma 10: the stated formula equals `((V_t)ᵀ)⁻¹` for
  `V_{i,j} = t_i^{j-1}` rather than `V_t⁻¹`; see `Papers/arxiv_2106_01819/Counterexamples.lean` for
  the `2 × 2` counterexample and `paper_vandermonde_transpose_inv_apply` below for the
  repaired identity.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Theorem 1: Diagonal Entries and Border Vector Norms from Leading Spectra -/

section TelescopicRecovery

/-- Sign-indicator reconstruction: `signInd x * |x| = x` for every `x : ℝ`. -/
theorem signInd_mul_abs (x : ℝ) : signInd x * |x| = x := by
  calc
    signInd x * |x| = signInd x * (signInd x * x) := by rw [signInd_mul_eq_abs]
    _ = (signInd x * signInd x) * x := by ring
    _ = x := by rw [signInd_mul_self, one_mul]

/-- Spectral recovery formula for the `i`-th diagonal entry `h = ∑ σ^{(i+1)} - ∑ σ^{(i)}` from a
family of nested spectra `σ : ∀ n ≤ N, Fin n → ℝ`. -/
@[expose] def diagFromSpectra {N : ℕ} (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ) (i : Fin N) : ℝ :=
  (∑ k : Fin (i.1 + 1), σ (i.1 + 1) i.isLt k) -
    ∑ r : Fin i.1, σ i.1 (Nat.le_of_lt i.isLt) r

theorem diagFromSpectra_def {N : ℕ} (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ) (i : Fin N) :
    diagFromSpectra σ i =
      (∑ k : Fin (i.1 + 1), σ (i.1 + 1) i.isLt k) -
        ∑ r : Fin i.1, σ i.1 (Nat.le_of_lt i.isLt) r := rfl

/-- Spectral recovery formula for `R^{(n)} = |a^{(n)}|^2` from a family of nested spectra
`σ : ∀ n ≤ N, Fin n → ℝ`. -/
@[expose] noncomputable def borderNormSqFromSpectra {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ) {n : ℕ} (hn : n + 1 ≤ N) : ℝ :=
  let h := (∑ k : Fin (n + 1), σ (n + 1) hn k) -
    ∑ r : Fin n, σ n (Nat.le_of_succ_le hn) r
  ((∑ k : Fin (n + 1), σ (n + 1) hn k ^ 2) -
    (∑ r : Fin n, σ n (Nat.le_of_succ_le hn) r ^ 2) - h ^ 2) / 2

theorem borderNormSqFromSpectra_def {N : ℕ} (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    {n : ℕ} (hn : n + 1 ≤ N) :
    borderNormSqFromSpectra σ hn =
      let h := (∑ k : Fin (n + 1), σ (n + 1) hn k) -
        ∑ r : Fin n, σ n (Nat.le_of_succ_le hn) r
      ((∑ k : Fin (n + 1), σ (n + 1) hn k ^ 2) -
        (∑ r : Fin n, σ n (Nat.le_of_succ_le hn) r ^ 2) - h ^ 2) / 2 := rfl

/-- Diagonal entry `A 0 0` equals the unique eigenvalue of `A^{(1)}` when `1 ≤ N`. -/
theorem isHermitian_diag_zero_eq_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (h1 : 1 ≤ N) :
    A ⟨0, h1⟩ ⟨0, h1⟩ =
      (hA.leadingPrincipalSubmatrix h1).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 1).symm 0) := by
  have htr := isHermitian_leadingTraceDiff_eq_diag hA h1
  have hsum := isHermitian_leadingTraceDiff_eq_sum_eigenvaluesInc hA h1
  rw [Fin.sum_univ_one, Fin.sum_univ_zero, sub_zero] at hsum
  exact htr.symm.trans hsum

/-- Equation: every diagonal entry `A_{n,n}` equals the telescopic spectral sum
`∑ k, λ_k^{(n+1)} - ∑ r, λ_r^{(n)}`. -/
theorem isHermitian_diag_eq_sum_eigenvaluesInc {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    A ⟨n, hn⟩ ⟨n, hn⟩ =
      (∑ k : Fin (n + 1),
          (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc
            (Fin.cast (Fintype.card_fin (n + 1)).symm k)) -
        ∑ r : Fin n,
          (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm r) :=
  (isHermitian_leadingTraceDiff_eq_diag hA hn).symm.trans
    (isHermitian_leadingTraceDiff_eq_sum_eigenvaluesInc hA hn)

/-- Equation: the squared Euclidean norm `|a^{(n)}|^2` is explicitly expressed
in terms of `σ^{(n+1)}` and `σ^{(n)}`. -/
theorem isHermitian_borderNormSq_eq_sum_eigenvaluesInc {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn =
      ((∑ k : Fin (n + 1),
          (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc
            (Fin.cast (Fintype.card_fin (n + 1)).symm k) ^ 2) -
        (∑ r : Fin n,
          (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm r) ^ 2) -
        leadingTraceDiff A hn ^ 2) / 2 :=
  (isHermitian_leadingBorderNormSq_eq_dotProduct hA hn).symm.trans
    (isHermitian_leadingBorderNormSq_eq_sum_eigenvaluesInc hA hn)

/-- Constructive evaluation of `diagFromSpectra` on the actual leading spectra of `A`. -/
theorem isHermitian_diagFromSpectra_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) :
    diagFromSpectra (fun n hn k ↦
      (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm k)) i =
      A i i := by
  rw [diagFromSpectra_def, ← isHermitian_diag_eq_sum_eigenvaluesInc hA i.isLt]

/-- Constructive evaluation of `borderNormSqFromSpectra` on the actual leading spectra of `A`. -/
theorem isHermitian_borderNormSqFromSpectra_eq {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    borderNormSqFromSpectra (fun m hm k ↦
      (hA.leadingPrincipalSubmatrix hm).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k)) hn =
      leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn := by
  rw [borderNormSqFromSpectra_def, ← isHermitian_leadingTraceDiff_eq_sum_eigenvaluesInc hA hn,
    ← isHermitian_borderNormSq_eq_sum_eigenvaluesInc hA hn]

/-- **Theorem 1**: two `N × N` real symmetric matrices whose nested leading
principal submatrices `A^{(n)}` and `B^{(n)}` (`1 ≤ n ≤ N`) share the same spectra have identical
diagonal entries `A i i = B i i` and identical squared off-diagonal border norms `|a^{(n)}|^2` (and
radii `‖a^{(n)}‖`). -/
theorem isHermitian_diag_and_borderNorm_eq_of_leadingEigenvaluesInc_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hspec : ∀ (n : ℕ) (hn : n ≤ N),
      (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc =
        (hB.leadingPrincipalSubmatrix hn).eigenvaluesInc) :
    (∀ i : Fin N, A i i = B i i) ∧
      (∀ (n : ℕ) (hn : n + 1 ≤ N),
        leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn =
          leadingBorderVec B hn ⬝ᵥ leadingBorderVec B hn ∧
        leadingBorderRadius A hn = leadingBorderRadius B hn) := by
  refine ⟨fun i ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← isHermitian_diagFromSpectra_eq hA i, ← isHermitian_diagFromSpectra_eq hB i]
    simp only [diagFromSpectra_def, hspec]
  · have hnorm : leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn =
        leadingBorderVec B hn ⬝ᵥ leadingBorderVec B hn := by
      rw [← isHermitian_borderNormSqFromSpectra_eq hA hn,
        ← isHermitian_borderNormSqFromSpectra_eq hB hn]
      simp only [borderNormSqFromSpectra_def, hspec]
    refine ⟨hnorm, ?_⟩
    rw [leadingBorderRadius_def, leadingBorderRadius_def,
      isHermitian_leadingBorderNormSq_eq_dotProduct hA hn,
      isHermitian_leadingBorderNormSq_eq_dotProduct hB hn, hnorm]

end TelescopicRecovery

/-! ### 2. Remark 1: Gershgorin Localization and Inverse Sphere Confinement -/

section GershgorinConfinement

/-- **Remark 1 (`\label{rem1}`, forward Gershgorin)**: every eigenvalue `λ_j` of a real symmetric
matrix `A` lies in a Gershgorin closed interval centered at some diagonal entry `A k k` with
half-width `∑ l ≠ k, |A k l|`. -/
theorem isHermitian_eigenvaluesInc_mem_gershgorin_closedBall {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (j : Fin N) :
    ∃ k : Fin N,
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) ∈
        Metric.closedBall (A k k) (∑ l ∈ Finset.univ.erase k, |A k l|) := by
  let μ := hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j)
  have hv_ne : (⇑(hA.eigenvectorBasisInc j) : Fin N → ℝ) ≠ 0 := fun h0 ↦
    (hA.eigenvectorBasisInc.orthonormal.ne_zero j) (WithLp.ofLp_injective 2 h0)
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    apply hv_ne
    rw [Submodule.eq_bot_iff] at hbot
    exact hbot _ (Module.End.mem_eigenspace_iff.mpr <| by
      rw [Matrix.toLin'_apply]
      exact hA.mulVec_eigenvectorBasisInc j)
  simpa only [Real.norm_eq_abs] using _root_.eigenvalue_mem_ball heig

/-- **Remark 1 (`\label{rem1}`, inverse confinement)**: the diagonal entry `A_{n,n}` is determined
by `leadingTraceDiff A hn`, and the off-diagonal border vector `|a^{(n)}⟩` lies on the Euclidean
sphere of spectrally determined radius `leadingBorderRadius A hn`. -/
theorem isHermitian_leadingBorderVec_mem_sphere {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    A ⟨n, hn⟩ ⟨n, hn⟩ = leadingTraceDiff A hn ∧
      leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn = leadingBorderNormSq A hn ∧
      WithLp.toLp 2 (leadingBorderVec A hn) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (leadingBorderRadius A hn) := by
  refine ⟨(isHermitian_leadingTraceDiff_eq_diag hA hn).symm,
    (isHermitian_leadingBorderNormSq_eq_dotProduct hA hn).symm, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 (leadingBorderVec A hn)‖ ^ 2 = leadingBorderRadius A hn ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hdot : ∑ x : Fin n, leadingBorderVec A hn x ^ 2 =
        leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn :=
      Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [hdot, ← isHermitian_leadingBorderNormSq_eq_dotProduct hA hn,
      isHermitian_leadingBorderRadius_sq hA hn]
  have hle : 0 ≤ ‖WithLp.toLp 2 (leadingBorderVec A hn)‖ := norm_nonneg _
  have hr : 0 ≤ leadingBorderRadius A hn := leadingBorderRadius_nonneg A hn
  nlinarith [sq_nonneg (‖WithLp.toLp 2 (leadingBorderVec A hn)‖ - leadingBorderRadius A hn)]

end GershgorinConfinement

/-! ### 3. Remark 2 and Section 3.1: Tridiagonal (Jacobi) Uniqueness -/

section TridiagonalUniqueness

/-- For a `(1, 1)`-banded matrix, all coordinates of `leadingBorderVec hn` except the last one
vanish. -/
theorem isBanded_leadingBorderVec_eq_zero_of_tridiag {N n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded 1 1) (hn : n + 1 ≤ N)
    {i : Fin n} (hi : i.1 + 1 < n) : leadingBorderVec A hn i = 0 := by
  rw [leadingBorderVec_apply]
  exact hA _ _ (Or.inr (by dsimp; omega))

/-- For a real symmetric `(1, 1)`-banded matrix, the superdiagonal entry `A_{n-1, n}` (`0 < n`)
satisfies `|A_{n-1, n}| = leadingBorderRadius A hn` and is determined by `signInd`. -/
theorem isHermitian_tridiag_border_abs_eq {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hb : A.IsBanded 1 1) (hn : n + 1 ≤ N) (h0 : 0 < n) :
    A ⟨n - 1, by omega⟩ ⟨n, hn⟩ ^ 2 = leadingBorderNormSq A hn ∧
      |A ⟨n - 1, by omega⟩ ⟨n, hn⟩| = leadingBorderRadius A hn ∧
      A ⟨n - 1, by omega⟩ ⟨n, hn⟩ =
        signInd (A ⟨n - 1, by omega⟩ ⟨n, hn⟩) * leadingBorderRadius A hn := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt h0 Nat.one_pos⟩
  have hsum : leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn =
      A ⟨n - 1, by omega⟩ ⟨n, hn⟩ ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single lastIdx]
    · have hc : Fin.castLE hn lastIdx.castSucc = ⟨n - 1, by omega⟩ := Fin.ext rfl
      have hl : Fin.castLE hn (Fin.last n) = ⟨n, hn⟩ := Fin.ext rfl
      rw [leadingBorderVec_apply, hc, hl, sq]
    · intro i _ hne
      have hi : i.1 + 1 < n := by
        have hv : i.1 ≠ lastIdx.1 := fun h ↦ hne (Fin.ext h)
        dsimp [lastIdx] at hv
        omega
      rw [isBanded_leadingBorderVec_eq_zero_of_tridiag hb hn hi, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ lastIdx) hmem
  have hsq : A ⟨n - 1, by omega⟩ ⟨n, hn⟩ ^ 2 = leadingBorderNormSq A hn := by
    rw [← hsum, isHermitian_leadingBorderNormSq_eq_dotProduct hA hn]
  have habs : |A ⟨n - 1, by omega⟩ ⟨n, hn⟩| = leadingBorderRadius A hn := by
    rw [leadingBorderRadius_def, ← hsq, Real.sqrt_sq_eq_abs]
  refine ⟨hsq, habs, ?_⟩
  rw [← habs, signInd_mul_abs]

/-- **Remark 2**: two `N × N` real symmetric tridiagonal (`IsBanded 1 1`) matrices
with identical leading principal spectra `σ^{(1)}, …, σ^{(N)}` and identical superdiagonal signs
are equal. -/
theorem tridiag_eq_of_leadingEigenvaluesInc_eq_of_signInd_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAb : A.IsBanded 1 1) (hBb : B.IsBanded 1 1)
    (hspec : ∀ (n : ℕ) (hn : n ≤ N),
      (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc =
        (hB.leadingPrincipalSubmatrix hn).eigenvaluesInc)
    (hsgn : ∀ (n : ℕ) (hn : n + 1 ≤ N) (h0 : 0 < n),
      signInd (A ⟨n - 1, by omega⟩ ⟨n, hn⟩) = signInd (B ⟨n - 1, by omega⟩ ⟨n, hn⟩)) :
    A = B := by
  obtain ⟨hdiag, hnorm⟩ :=
    isHermitian_diag_and_borderNorm_eq_of_leadingEigenvaluesInc_eq hA hB hspec
  have hsymmA : A.IsSymm := isHermitian_iff_isSymm.mp hA
  have hsymmB : B.IsSymm := isHermitian_iff_isSymm.mp hB
  ext i j
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
  · by_cases h1 : i.1 + 1 = j.1
    · have hi : (⟨j.1 - 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      have hj : (⟨j.1, j.isLt⟩ : Fin N) = j := Fin.ext rfl
      have hA_eq := (isHermitian_tridiag_border_abs_eq hA hAb j.isLt (by omega)).2.2
      have hB_eq := (isHermitian_tridiag_border_abs_eq hB hBb j.isLt (by omega)).2.2
      have hs := hsgn j.1 j.isLt (by omega)
      rw [hi, hj] at hA_eq hB_eq hs
      rw [hA_eq, hB_eq, hs, (hnorm j.1 j.isLt).2]
    · rw [hAb i j (Or.inr (by omega)), hBb i j (Or.inr (by omega))]
  · have heq : i = j := Fin.ext hij
    subst heq
    exact hdiag i
  · rw [hsymmA.apply j i, hsymmB.apply j i]
    by_cases h1 : j.1 + 1 = i.1
    · have hj : (⟨i.1 - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      have hi : (⟨i.1, i.isLt⟩ : Fin N) = i := Fin.ext rfl
      have hA_eq := (isHermitian_tridiag_border_abs_eq hA hAb i.isLt (by omega)).2.2
      have hB_eq := (isHermitian_tridiag_border_abs_eq hB hBb i.isLt (by omega)).2.2
      have hs := hsgn i.1 i.isLt (by omega)
      rw [hj, hi] at hA_eq hB_eq hs
      rw [hA_eq, hB_eq, hs, (hnorm i.1 i.isLt).2]
    · rw [hAb j i (Or.inr (by omega)), hBb j i (Or.inr (by omega))]

/-- Characteristic polynomial of any real symmetric matrix expressed as the nodal polynomial of its
ascending eigenvalues `eigenvaluesInc`. -/
theorem isHermitian_charpoly_eq_nodalPoly_eigenvaluesInc {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.charpoly =
      nodalPoly (fun k : Fin m ↦ hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k)) := by
  have hsplit := hA.splits_charpoly.eq_prod_roots_of_monic A.charpoly_monic
  rw [hsplit, hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, nodalPoly_def,
    Finset.prod_eq_multiset_prod]
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  change (Finset.univ.val.map fun x ↦ X - C (hA.eigenvalues₀ x)).prod =
    (Finset.univ.val.map fun k : Fin m ↦
      X - C (hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k))).prod
  rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod]
  refine (Equiv.prod_comp e fun x ↦ X - C (hA.eigenvalues₀ x)).symm.trans ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hev : hA.eigenvalues₀ (e k) =
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) := by
    rw [IsHermitian.eigenvaluesInc_def]
    congr 1
    ext
    simp [e, Fin.val_rev]
  rw [hev]

private lemma charpoly_step_symTridiag_cancel {m : ℕ} {a₁ a₂ : ℝ} {b₁ b₂ : ℝ}
    {P₁ P₂ Q : ℝ[X]} (hb₁ : b₁ ≠ 0) (hQ_deg : Q.natDegree = m + 1)
    (hP₁_monic : P₁.Monic) (hP₁_deg : P₁.natDegree = m)
    (hP₂_monic : P₂.Monic) (hP₂_deg : P₂.natDegree = m)
    (heq : (X - C a₁) * Q - C (b₁ ^ 2) * P₁ = (X - C a₂) * Q - C (b₂ ^ 2) * P₂) :
    a₁ = a₂ ∧ b₁ ^ 2 = b₂ ^ 2 ∧ P₁ = P₂ := by
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hdiff : C (a₂ - a₁) * Q = C (b₁ ^ 2) * P₁ - C (b₂ ^ 2) * P₂ := by
      rw [map_sub]
      linear_combination heq
    have hca_s : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hlhs : (C (a₂ - a₁) * Q).natDegree = m + 1 := by
      rw [natDegree_C_mul hca_s, hQ_deg]
    have hrhs1 : (C (b₁ ^ 2) * P₁).natDegree ≤ m := (natDegree_C_mul_le _ _).trans hP₁_deg.le
    have hrhs2 : (C (b₂ ^ 2) * P₂).natDegree ≤ m := (natDegree_C_mul_le _ _).trans hP₂_deg.le
    have hrhs : (C (b₁ ^ 2) * P₁ - C (b₂ ^ 2) * P₂).natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (max_le hrhs1 hrhs2)
    rw [hdiff] at hlhs
    omega
  subst ha_eq
  have hPeq : C (b₁ ^ 2) * P₁ = C (b₂ ^ 2) * P₂ := sub_right_inj.mp heq
  have hb₁_sq : b₁ ^ 2 ≠ 0 := pow_ne_zero 2 hb₁
  have hlead₁ : (C (b₁ ^ 2) * P₁).leadingCoeff = b₁ ^ 2 := by
    rw [leadingCoeff_mul, hP₁_monic.leadingCoeff, mul_one, leadingCoeff_C]
  have hlead₂ : (C (b₂ ^ 2) * P₂).leadingCoeff = b₂ ^ 2 := by
    rw [leadingCoeff_mul, hP₂_monic.leadingCoeff, mul_one, leadingCoeff_C]
  have hb_sq : b₁ ^ 2 = b₂ ^ 2 := by rw [← hlead₁, ← hlead₂, hPeq]
  rw [hb_sq] at hPeq
  have hCne : C (b₂ ^ 2) ≠ 0 := C_ne_zero.mpr (hb_sq ▸ hb₁_sq)
  exact ⟨rfl, hb_sq, mul_left_cancel₀ hCne hPeq⟩

private lemma charpoly_leading_symTridiag_congr {N m n : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (hm : m ≤ N) (hn : n ≤ N) (h : m = n) :
    ((symTridiag N a b).leadingPrincipalSubmatrix hm).charpoly =
      ((symTridiag N a b).leadingPrincipalSubmatrix hn).charpoly := by
  subst h
  rfl

private lemma charpoly_symTridiag_step {N k : ℕ} (hk : k + 2 ≤ N)
    (a₁ a₂ : Fin N → ℝ) (b₁ b₂ : Fin (N - 1) → ℝ)
    (hb₁ : b₁ ⟨k, by omega⟩ ≠ 0)
    (h2 : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix hk).charpoly =
      ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix hk).charpoly)
    (h1 : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly =
      ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly) :
    a₁ ⟨k + 1, hk⟩ = a₂ ⟨k + 1, hk⟩ ∧
      b₁ ⟨k, by omega⟩ ^ 2 = b₂ ⟨k, by omega⟩ ^ 2 ∧
      ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly =
        ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly := by
  rw [charpoly_symTridiag_add_two hk a₁ b₁, charpoly_symTridiag_add_two hk a₂ b₂, h1] at h2
  have hP₁ : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly.Monic :=
    charpoly_monic _
  have hP₂ : ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly.Monic :=
    charpoly_monic _
  have hdP₁ :
      ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly.natDegree =
        k := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdP₂ :
      ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly.natDegree =
        k := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdQ : ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix
      (Nat.le_of_succ_le hk)).charpoly.natDegree = k + 1 := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have heq' :
      (X - C (a₁ ⟨k + 1, hk⟩)) *
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly -
        C (b₁ ⟨k, by omega⟩ ^ 2) *
          ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly =
      (X - C (a₂ ⟨k + 1, hk⟩)) *
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly -
        C (b₂ ⟨k, by omega⟩ ^ 2) *
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly := by
    simp only [sq]
    exact h2
  exact charpoly_step_symTridiag_cancel hb₁ hdQ hP₁ hdP₁ hP₂ hdP₂ heq'

/-- **Section 3.1 (Two-spectra Jacobi uniqueness, characteristic polynomial form)**:
two real symmetric tridiagonal matrices `symTridiag N a₁ b₁` and `symTridiag N a₂ b₂` with nonzero
off-diagonal entries (`∀ i, b₁ i ≠ 0`) that share the full characteristic polynomial, the
`(N - 1) × (N - 1)` leading minor characteristic polynomial, and the off-diagonal signs `signInd`
are equal. -/
theorem symTridiag_eq_of_topTwo_charpoly_eq_of_signInd_eq {N : ℕ}
    (a₁ a₂ : Fin N → ℝ) (b₁ b₂ : Fin (N - 1) → ℝ)
    (hb₁ : ∀ i : Fin (N - 1), b₁ i ≠ 0)
    (hcharN : (symTridiag N a₁ b₁).charpoly = (symTridiag N a₂ b₂).charpoly)
    (hcharN1 : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (Nat.sub_le N 1)).charpoly =
      ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.sub_le N 1)).charpoly)
    (hsgn : ∀ i : Fin (N - 1), signInd (b₁ i) = signInd (b₂ i)) :
    symTridiag N a₁ b₁ = symTridiag N a₂ b₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  · have hdown : ∀ d : ℕ, d ≤ N - 1 →
        ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (Nat.sub_le N d)).charpoly =
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.sub_le N d)).charpoly ∧
        ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix (by omega : N - 1 - d ≤ N)).charpoly =
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (by omega : N - 1 - d ≤ N)).charpoly := by
      intro d hd
      induction d with
      | zero =>
        refine ⟨?_, ?_⟩
        · have hs₁ : (symTridiag N a₁ b₁).leadingPrincipalSubmatrix (Nat.sub_le N 0) =
              symTridiag N a₁ b₁ := leadingPrincipalSubmatrix_self _ _
          have hs₂ : (symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.sub_le N 0) =
              symTridiag N a₂ b₂ := leadingPrincipalSubmatrix_self _ _
          rw [hs₁, hs₂]
          exact hcharN
        · exact hcharN1
      | succ d ih =>
        obtain ⟨hP_top, hP_mid⟩ := ih (Nat.le_of_succ_le hd)
        have hm2 : (N - 2 - d) + 2 ≤ N := by omega
        have h2' : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix hm2).charpoly =
            ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix hm2).charpoly := by
          refine (charpoly_leading_symTridiag_congr a₁ b₁ hm2 (Nat.sub_le N d) (by omega)).trans
            (hP_top.trans (charpoly_leading_symTridiag_congr a₂ b₂ (Nat.sub_le N d) hm2
              (by omega)))
        have h1' : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix
              (Nat.le_of_succ_le hm2)).charpoly =
            ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.le_of_succ_le hm2)).charpoly := by
          refine (charpoly_leading_symTridiag_congr a₁ b₁ _ (by omega : N - 1 - d ≤ N)
            (by omega)).trans (hP_mid.trans (charpoly_leading_symTridiag_congr a₂ b₂
              (by omega : N - 1 - d ≤ N) _ (by omega)))
        have hstep := charpoly_symTridiag_step hm2 a₁ a₂ b₁ b₂ (hb₁ ⟨N - 2 - d, by omega⟩) h2' h1'
        refine ⟨(charpoly_leading_symTridiag_congr a₁ b₁ (Nat.sub_le N (d + 1))
            (Nat.le_of_succ_le hm2) (by omega)).trans
              (h1'.trans (charpoly_leading_symTridiag_congr a₂ b₂ (Nat.le_of_succ_le hm2)
                (Nat.sub_le N (d + 1)) (by omega))), ?_⟩
        exact (charpoly_leading_symTridiag_congr a₁ b₁ _ _ (by omega)).trans
          (hstep.2.2.trans (charpoly_leading_symTridiag_congr a₂ b₂ _ _ (by omega)))
    have hstep_all : ∀ k : ℕ, ∀ hk : k + 2 ≤ N,
        a₁ ⟨k + 1, hk⟩ = a₂ ⟨k + 1, hk⟩ ∧ b₁ ⟨k, by omega⟩ ^ 2 = b₂ ⟨k, by omega⟩ ^ 2 := by
      intro k hk
      obtain ⟨hP_top, hP_mid⟩ := hdown (N - 2 - k) (by omega)
      have h2' : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix hk).charpoly =
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix hk).charpoly :=
        (charpoly_leading_symTridiag_congr a₁ b₁ hk _ (by omega)).trans
          (hP_top.trans (charpoly_leading_symTridiag_congr a₂ b₂ _ hk (by omega)))
      have h1' : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix
            (Nat.le_of_succ_le hk)).charpoly =
          ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly :=
        (charpoly_leading_symTridiag_congr a₁ b₁ _ (by omega) (by omega)).trans
          (hP_mid.trans (charpoly_leading_symTridiag_congr a₂ b₂ (by omega) _ (by omega)))
      have hs := charpoly_symTridiag_step hk a₁ a₂ b₁ b₂ (hb₁ ⟨k, by omega⟩) h2' h1'
      exact ⟨hs.1, hs.2.1⟩
    have ha_eq : a₁ = a₂ := by
      funext i
      by_cases hi0 : i.1 = 0
      · have hi_zero : i = ⟨0, hN⟩ := Fin.ext hi0
        subst hi_zero
        have hbot := (hdown (N - 1) le_rfl).1
        have h1_eq : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix hN).charpoly =
            ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix hN).charpoly :=
          (charpoly_leading_symTridiag_congr a₁ b₁ hN _ (by omega)).trans
            (hbot.trans (charpoly_leading_symTridiag_congr a₂ b₂ _ hN (by omega)))
        have heq1 : ((symTridiag N a₁ b₁).leadingPrincipalSubmatrix hN).charpoly =
            X - C (a₁ ⟨0, hN⟩) := by
          rw [leadingPrincipalSubmatrix_symTridiag, charpoly, det_fin_one]
          simp only [charmatrix_apply_eq, symTridiag_apply_self]
          exact congrArg (fun x ↦ X - C x) (congrArg a₁ (Fin.ext rfl))
        have heq2 : ((symTridiag N a₂ b₂).leadingPrincipalSubmatrix hN).charpoly =
            X - C (a₂ ⟨0, hN⟩) := by
          rw [leadingPrincipalSubmatrix_symTridiag, charpoly, det_fin_one]
          simp only [charmatrix_apply_eq, symTridiag_apply_self]
          exact congrArg (fun x ↦ X - C x) (congrArg a₂ (Fin.ext rfl))
        rw [heq1, heq2] at h1_eq
        have hev := congrArg (eval 0) h1_eq
        simp only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] at hev
        exact hev
      · have hk2 : (i.1 - 1) + 2 ≤ N := by omega
        have hi_eq : (⟨(i.1 - 1) + 1, hk2⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
        have hs := (hstep_all (i.1 - 1) hk2).1
        simpa only [hi_eq] using hs
    have hb_eq : b₁ = b₂ := by
      funext i
      have hk2 : i.1 + 2 ≤ N := by omega
      have hs := (hstep_all i.1 hk2).2
      have hi_eq : (⟨i.1, by omega⟩ : Fin (N - 1)) = i := Fin.ext rfl
      rw [hi_eq] at hs
      have habs : |b₁ i| = |b₂ i| := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hs]
      calc b₁ i = signInd (b₁ i) * |b₁ i| := (signInd_mul_abs _).symm
        _ = signInd (b₂ i) * |b₂ i| := by rw [hsgn i, habs]
        _ = b₂ i := signInd_mul_abs _
    rw [ha_eq, hb_eq]

/-- **Section 3.1 (Two-spectra Jacobi uniqueness, eigenvalue form)**:
two real symmetric tridiagonal matrices `symTridiag N a₁ b₁` and `symTridiag N a₂ b₂` with nonzero
off-diagonals (`∀ i, b₁ i ≠ 0`) having equal `σ^{(N)}`, equal `σ^{(N-1)}`, and equal off-diagonal
signs are equal. -/
theorem symTridiag_eq_of_topTwo_eigenvaluesInc_eq_of_signInd_eq {N : ℕ}
    (a₁ a₂ : Fin N → ℝ) (b₁ b₂ : Fin (N - 1) → ℝ)
    (hb₁ : ∀ i : Fin (N - 1), b₁ i ≠ 0)
    (heigN : (isHermitian_symTridiag N a₁ b₁).eigenvaluesInc =
      (isHermitian_symTridiag N a₂ b₂).eigenvaluesInc)
    (heigN1 : ((isHermitian_symTridiag N a₁ b₁).leadingPrincipalSubmatrix
        (Nat.sub_le N 1)).eigenvaluesInc =
      ((isHermitian_symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.sub_le N 1)).eigenvaluesInc)
    (hsgn : ∀ i : Fin (N - 1), signInd (b₁ i) = signInd (b₂ i)) :
    symTridiag N a₁ b₁ = symTridiag N a₂ b₂ := by
  refine symTridiag_eq_of_topTwo_charpoly_eq_of_signInd_eq a₁ a₂ b₁ b₂ hb₁ ?_ ?_ hsgn
  · rw [isHermitian_charpoly_eq_nodalPoly_eigenvaluesInc (isHermitian_symTridiag N a₁ b₁),
      isHermitian_charpoly_eq_nodalPoly_eigenvaluesInc (isHermitian_symTridiag N a₂ b₂), heigN]
  · rw [isHermitian_charpoly_eq_nodalPoly_eigenvaluesInc
        ((isHermitian_symTridiag N a₁ b₁).leadingPrincipalSubmatrix (Nat.sub_le N 1)),
      isHermitian_charpoly_eq_nodalPoly_eigenvaluesInc
        ((isHermitian_symTridiag N a₂ b₂).leadingPrincipalSubmatrix (Nat.sub_le N 1)), heigN1]

end TridiagonalUniqueness

/-! ### 4. Cubic and Inverse Quadratic Forms and Diagonal Shifts -/

section QuadraticFormsAndShift

/-- Equation (`\label{third}`, trace side): `⟨a^{(n)} | A^{(n)} | a^{(n)}⟩` in terms of cubic
traces of `A^{(n+1)}` and `A^{(n)}`. -/
theorem isHermitian_leadingBorderVec_cubic_eq_trace {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    let h := leadingTraceDiff A hn
    let a := leadingBorderVec A hn
    a ⬝ᵥ (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ a) =
      ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 3).trace -
        3 * h * (a ⬝ᵥ a) - h ^ 3) / 3 := by
  dsimp only
  have htr := trace_symBorderMatrix_cube
    (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)) (leadingBorderVec A hn)
    (A ⟨n, hn⟩ ⟨n, hn⟩)
  rw [← isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hA hn,
    ← isHermitian_leadingTraceDiff_eq_diag hA hn] at htr
  linarith

/-- Equation (`\label{third}`, spectral side): `⟨a^{(n)} | A^{(n)} | a^{(n)}⟩` expanded in any
orthonormal eigenbasis of `A^{(n)}`. -/
theorem isHermitian_leadingBorderVec_cubic_eq_sum_eigenbasis {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (_hA : A.IsHermitian) (hn : n + 1 ≤ N)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) = lam r • ⇑(b r)) :
    leadingBorderVec A hn ⬝ᵥ
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ leadingBorderVec A hn) =
      ∑ k : Fin n, lam k * (leadingBorderVec A hn ⬝ᵥ ⇑(b k)) ^ 2 :=
  dotProduct_mulVec_eq_sum_eigenbasis hb (leadingBorderVec A hn)

/-- Equation (`\label{determinants}`, determinant side): when `det A^{(n)} ≠ 0`,
`⟨a^{(n)} | (A^{(n)})⁻¹ | a^{(n)}⟩ = h - det A^{(n+1)} / det A^{(n)}`. -/
theorem isHermitian_leadingBorderVec_inv_eq_det {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N)
    (hdet : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ≠ 0) :
    leadingBorderVec A hn ⬝ᵥ
        ((A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))⁻¹ *ᵥ leadingBorderVec A hn) =
      leadingTraceDiff A hn -
        (A.leadingPrincipalSubmatrix hn).det /
          (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det := by
  have hinv := dotProduct_inv_mulVec_eq_det_symBorderMatrix hdet (leadingBorderVec A hn)
    (A ⟨n, hn⟩ ⟨n, hn⟩)
  rwa [← isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hA hn,
    ← isHermitian_leadingTraceDiff_eq_diag hA hn] at hinv

/-- Equation (`\label{determinants}`, spectral side): when all eigenvalues of `A^{(n)}` are
nonzero, `det A^{(n)}` is a unit and `⟨a^{(n)} | (A^{(n)})⁻¹ | a^{(n)}⟩` equals
`∑ k, ⟨a^{(n)} | v^{(n)}(k)⟩^2 / λ_k^{(n)}`. -/
theorem isHermitian_leadingBorderVec_inv_eq_sum_eigenbasis {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (_hA : A.IsHermitian) (hn : n + 1 ≤ N)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam : ∀ r, lam r ≠ 0) :
    IsUnit (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).det ∧
      leadingBorderVec A hn ⬝ᵥ
          ((A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))⁻¹ *ᵥ leadingBorderVec A hn) =
        ∑ k : Fin n, (leadingBorderVec A hn ⬝ᵥ ⇑(b k)) ^ 2 / lam k :=
  dotProduct_inv_mulVec_eq_sum_eigenbasis hb hlam (leadingBorderVec A hn)

/-- Shifting a real Hermitian matrix by `c • 1` adds `c` to every eigenvalue and preserves
`IsHermitian`. -/
theorem isHermitian_eigenvaluesInc_add_smul_one {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (c : ℝ) :
    ∃ hMc : (M + c • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian,
      ∀ k : Fin (Fintype.card (Fin m)), hMc.eigenvaluesInc k = hM.eigenvaluesInc k + c := by
  have hc1 : (c • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (isHermitian_iff_isSymm.mp isHermitian_one).smul c
  have hMc : (M + c • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := hM.add hc1
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  let bRev := hM.eigenvectorBasisInc.reindex e
  let lamRev : Fin (Fintype.card (Fin m)) → ℝ := fun k ↦ hM.eigenvalues₀ k + c
  have hlamRev_ant : Antitone lamRev :=
    fun i j hij ↦ add_le_add_left (hM.eigenvalues₀_antitone hij) c
  have hbRev : ∀ k, (M + c • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin (bRev k) =
      lamRev k • bRev k := fun k ↦ by
    apply WithLp.ofLp_injective 2
    let f : Fin (Fintype.card (Fin m)) → Fin m := fun j ↦ (Fin.cast (Fintype.card_fin m) j).rev
    have he_symm : e.symm k = f k := rfl
    have heig := hM.mulVec_eigenvectorBasisInc (f k)
    have heig_val : hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm (f k)) =
        hM.eigenvalues₀ k := by
      rw [IsHermitian.eigenvaluesInc_def]
      refine congrArg hM.eigenvalues₀ (Fin.ext ?_)
      simp only [f, Fin.val_rev, Fin.val_cast, Fintype.card_fin]
      have hk := k.isLt
      simp only [Fintype.card_fin] at hk
      omega
    rw [heig_val] at heig
    simp only [bRev, OrthonormalBasis.reindex_apply, he_symm, toLpLin_apply, add_mulVec,
      smul_mulVec, one_mulVec, WithLp.ofLp_smul, lamRev]
    rw [heig, add_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hMc) finrank_euclideanSpace bRev hlamRev_ant hbRev
  refine ⟨hMc, fun k ↦ ?_⟩
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact congrFun heq k.rev

/-- Shifting a real symmetric matrix by `c • 1` preserves `leadingBorderVec`,
`leadingPrincipalSubmatrix` eigenvalue shifts, and `IsLeadingRegular`. -/
theorem isHermitian_shift_smul_one_props {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (∀ (n : ℕ) (hn : n + 1 ≤ N), leadingBorderVec (A + c • 1) hn = leadingBorderVec A hn) ∧
      ((A + c • 1).IsLeadingRegular ↔ A.IsLeadingRegular) := by
  have hc1 : (c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (isHermitian_iff_isSymm.mp isHermitian_one).smul c
  have hAc : (A + c • 1).IsHermitian := hA.add hc1
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · ext i
    have hne : Fin.castLE hn i.castSucc ≠ Fin.castLE hn (Fin.last n) := fun h ↦
      (Fin.castSucc_lt_last i).ne (Fin.castLE_injective hn h)
    simp only [leadingBorderVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hne, mul_zero, add_zero]
  · rw [isLeadingRegular_iff_disjoint hAc, isLeadingRegular_iff_disjoint hA]
    refine forall₂_congr fun n hn ↦ ?_
    have hsub₁ : (A + c • 1).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) =
        A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) + c • 1 := by
      ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply]
    have hsub₂ : (A + c • 1).leadingPrincipalSubmatrix hn =
        A.leadingPrincipalSubmatrix hn + c • 1 := by
      ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply]
    obtain ⟨h1, heig1⟩ :=
      isHermitian_eigenvaluesInc_add_smul_one
        (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)) c
    obtain ⟨h2, heig2⟩ :=
      isHermitian_eigenvaluesInc_add_smul_one (hA.leadingPrincipalSubmatrix hn) c
    have hcongr1 := IsHermitian.eigenvaluesInc_congr hsub₁
      (hAc.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)) h1
    have hcongr2 := IsHermitian.eigenvaluesInc_congr hsub₂
      (hAc.leadingPrincipalSubmatrix hn) h2
    rw [hcongr1, hcongr2]
    simp only [Set.disjoint_left, Set.mem_range, heig1, heig2]
    refine ⟨fun h a ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, fun h a ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
    · exact h (a := a + c) ⟨i, by linarith⟩ ⟨j, by linarith⟩
    · exact h (a := a - c) ⟨i, by linarith⟩ ⟨j, by linarith⟩

/-- Diagonal shift existence (line 210): for any real symmetric `A`, there exists a scalar shift
`c : ℝ` such that all leading principal submatrices `(A + c • 1)^{(n)}` (`n ≤ N`) have nonzero
eigenvalues and nonzero determinant, while preserving `IsLeadingRegular`. -/
theorem isHermitian_exists_shift_all_leading_det_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ c : ℝ,
      ∃ hAc : (A + c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian,
        ((A + c • 1).IsLeadingRegular ↔ A.IsLeadingRegular) ∧
        (∀ (n : ℕ) (hn : n ≤ N),
          (∀ k, (hAc.leadingPrincipalSubmatrix hn).eigenvaluesInc k ≠ 0) ∧
            ((A + c • 1).leadingPrincipalSubmatrix hn).det ≠ 0) := by
  let S : Finset ℝ := Finset.univ.biUnion fun n : Fin (N + 1) ↦
    Finset.univ.image fun k : Fin (Fintype.card (Fin n.1)) ↦
      -(hA.leadingPrincipalSubmatrix (Nat.lt_succ_iff.mp n.isLt)).eigenvaluesInc k
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset S
  have hc1 : (c • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (isHermitian_iff_isSymm.mp isHermitian_one).smul c
  have hAc : (A + c • 1).IsHermitian := hA.add hc1
  refine ⟨c, hAc, (isHermitian_shift_smul_one_props hA c).2, fun n hn ↦ ?_⟩
  have hsub : (A + c • 1).leadingPrincipalSubmatrix hn =
      A.leadingPrincipalSubmatrix hn + c • 1 := by
    ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply]
  obtain ⟨hM, heig⟩ := isHermitian_eigenvaluesInc_add_smul_one (hA.leadingPrincipalSubmatrix hn) c
  have hcongr := IsHermitian.eigenvaluesInc_congr hsub (hAc.leadingPrincipalSubmatrix hn) hM
  have hlam : ∀ k : Fin (Fintype.card (Fin n)),
      (hAc.leadingPrincipalSubmatrix hn).eigenvaluesInc k ≠ 0 := fun k h0 ↦ by
    rw [hcongr, heig k] at h0
    apply hc
    rw [Finset.mem_biUnion]
    refine ⟨⟨n, Nat.lt_succ_of_le hn⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩⟩
    linarith
  refine ⟨hlam, ?_⟩
  have hdet := (hAc.leadingPrincipalSubmatrix hn).det_eq_prod_eigenvalues
  rw [hdet, Finset.prod_ne_zero_iff]
  intro i _
  have heq : (hAc.leadingPrincipalSubmatrix hn).eigenvalues i =
      (hAc.leadingPrincipalSubmatrix hn).eigenvaluesInc
        (((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i).rev) := by
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
    simp
  rw [heq]
  exact hlam _

end QuadraticFormsAndShift

/-! ### 5. Appendix A and B Notation Bridges -/

section AppendixBridges

/-- Appendix A, Lemma 7: Vandermonde factorization of `cauchySubMatrix`
in the paper's transposed convention `V_x = (Matrix.vandermonde x)ᵀ`,
`V_y = (Matrix.vandermonde y)ᵀ`: `C(x, y) = -P V_x⁻¹ V_y Q⁻¹`. -/
theorem cauchySubMatrix_eq_paper_vandermonde {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hxy : ∀ i j, x i - y j ≠ 0) :
    let P := Matrix.diagonal fun k ↦ nodalEraseProd x k (x k)
    let Q := Matrix.diagonal fun j ↦ nodalProd x (y j)
    let Vx := (Matrix.vandermonde x)ᵀ
    let Vy := (Matrix.vandermonde y)ᵀ
    cauchySubMatrix x y = -(P * Vx⁻¹ * Vy * Q⁻¹) :=
  cauchySubMatrix_eq_vandermonde_factorization hx hxy

/-- Appendix A, Lemma 8 (`\label{summation}`, case `0 ≤ m < n - 1`). -/
theorem sum_pow_div_nodalEraseProd_eq_zero {n m : ℕ} {t : Fin n → ℝ}
    (ht : Function.Injective t) (hm : m < n - 1) :
    ∑ k : Fin n, t k ^ m / nodalEraseProd t k (t k) = 0 := by
  have hdd := Finset.dividedDiffEval_univ_pow_eq_zero ht hm
  rw [Finset.dividedDiffEval_def] at hdd
  simpa only [nodalEraseProd_def] using hdd

/-- Appendix A, Lemma 8 (`\label{summation}`, case `m = n - 1`). -/
theorem sum_pow_div_nodalEraseProd_sub_one {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : Function.Injective t) :
    ∑ k : Fin n, t k ^ (n - 1) / nodalEraseProd t k (t k) = 1 := by
  have hdd := Finset.dividedDiffEval_univ_pow_sub_one hn ht
  rw [Finset.dividedDiffEval_def] at hdd
  simpa only [nodalEraseProd_def] using hdd

/-- Appendix A, Lemma 8 (`\label{summation}`, case `m = n`). -/
theorem sum_pow_div_nodalEraseProd_eq {n : ℕ} {t : Fin n → ℝ}
    (ht : Function.Injective t) :
    ∑ k : Fin n, t k ^ n / nodalEraseProd t k (t k) = ∑ j : Fin n, t j := by
  have hdd := Finset.dividedDiffEval_univ_pow_eq ht
  rw [Finset.dividedDiffEval_def] at hdd
  simpa only [nodalEraseProd_def] using hdd

/-- Appendix A, Proposition 9. -/
theorem sum_inv_mul_nodalEraseProd_eq {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0) :
    ∑ k : Fin n, 1 / (t k * nodalEraseProd t k (t k)) = -((-1 : ℝ) ^ n) / ∏ i : Fin n, t i := by
  simpa only [one_div] using Finset.dividedDiffEval_zpow_neg_one hn ht ht0

/-- Appendix B, Eq: row-weighted Cauchy inverse sum yielding `ξ_r^2`. -/
theorem xiSq_sum_cauchyInv_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0)
    (r : Fin n) (xLast : ℝ) :
    let h := (∑ k : Fin n, x k + xLast) - ∑ k : Fin n, y k
    ∑ k : Fin n, (cauchySubMatrix x y)⁻¹ r k * (x k - h) =
      -(((y r - xLast) * nodalProd x (y r)) / nodalEraseProd y r (y r)) :=
  sum_inv_cauchySubMatrix_row_mul_sub_succ hx hy hxy r xLast

/-- Appendix B, Lemma 10 (`\label{vandermonde-inv}`, repaired): for `V_t = Matrix.vandermonde t`
(`(V_t)_{i,j} = t_i ^ j`), the paper's Viète-sum inverse formula evaluates `((V_t)ᵀ)⁻¹ i j`. -/
theorem paper_vandermonde_transpose_inv_apply {n : ℕ} {t : Fin n → ℝ}
    (ht : Function.Injective t) (i j : Fin n) :
    ((Matrix.vandermonde t)ᵀ)⁻¹ i j =
      ((-1 : ℝ) ^ (n - 1 - j.1) * ((Finset.univ.erase i).val.map t).esymm (n - 1 - j.1)) /
        nodalEraseProd t i (t i) :=
  vandermonde_transpose_inv_apply ht i j

end AppendixBridges

end Papers.arxiv_2106_01819
