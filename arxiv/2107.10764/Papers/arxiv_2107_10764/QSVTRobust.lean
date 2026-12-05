module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.QSVT
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator-Norm Robustness of Quantum Singular Value Transformation

This module proves the operator-norm robustness bound for definite-parity QSVT (GSLW19 Lemma 22)
via the spectral PSD square-root continuity inequality `‖√P - √Q‖ ≤ √‖P - Q‖` and the canonical
`(1, 1, 0)`-block-encoding unitary dilation `[[X, √(I - X Xᴴ)], [√(I - Xᴴ X), -Xᴴ]]`.

## Main definitions

* `Papers.«arxiv-2107.10764».canonicalDilation`: canonical `(1, 1, 0)`-block-encoding unitary
  dilation of any `n`-qubit contraction `X` (`‖X‖ ≤ 1`).

## Main results

* `Papers.«arxiv-2107.10764».l2OpNorm_qsvtDefParityGate_sub_le`: telescoping bound under unitary
  perturbation.
* `Papers.«arxiv-2107.10764».qsvt_defParity_robust`: operator-norm robustness bound
  `‖blockExtract a n (qsvtDefParityGate a n U Φ) - aeval (α⁻¹ • A) P‖ ≤ 4 d √(ε / α)`.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### PSD Matrix Square Root and Operator-Norm Continuity -/

private noncomputable def psdSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
    (Matrix.diagonal fun k ↦ (Real.sqrt (hH.eigenvalues k) : ℂ))

private theorem psdSqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (psdSqrt hH).IsHermitian := by
  unfold psdSqrt Matrix.IsHermitian
  rw [← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private theorem psdSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hnn : ∀ k, 0 ≤ hH.eigenvalues k) :
    psdSqrt hH * psdSqrt hH = H := by
  unfold psdSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun k ↦
      ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i)]
    · rfl
  rw [hdiag, ← hH.spectral_theorem]

private theorem psdSqrt_mulVec_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (k : ι) :
    psdSqrt hH *ᵥ (hH.eigenvectorBasis k).ofLp =
      (Real.sqrt (hH.eigenvalues k) : ℂ) • (hH.eigenvectorBasis k).ofLp := by
  unfold psdSqrt
  change ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *
      (star hH.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ (hH.eigenvectorBasis k).ofLp = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (star hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ (hH.eigenvectorBasis k).ofLp =
      Pi.single k 1 := hH.star_eigenvectorUnitary_mulVec k
  rw [h1]
  have h2 : (Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
      (Real.sqrt (hH.eigenvalues k) : ℂ) • Pi.single k (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [h2, Matrix.mulVec_smul, hH.eigenvectorUnitary_mulVec k]

private theorem psdSqrt_mulVec_of_eigenvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) (w : EuclideanSpace ℂ ι)
    (hw : H *ᵥ w.ofLp = (μ : ℂ) • w.ofLp) :
    psdSqrt hH *ᵥ w.ofLp = (Real.sqrt μ : ℂ) • w.ofLp := by
  have hexp : w = ∑ k : ι, inner ℂ (hH.eigenvectorBasis k) w • hH.eigenvectorBasis k :=
    (hH.eigenvectorBasis.sum_repr' w).symm
  have hcoeff : ∀ k : ι,
      inner ℂ (hH.eigenvectorBasis k) w * (Real.sqrt (hH.eigenvalues k) : ℂ) =
        inner ℂ (hH.eigenvectorBasis k) w * (Real.sqrt μ : ℂ) := by
    intro k
    by_cases hk : inner ℂ (hH.eigenvectorBasis k) w = 0
    · simp [hk]
    · have h1 : inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H w) =
          (μ : ℂ) * inner ℂ (hH.eigenvectorBasis k) w := by
        have hHw : Matrix.toEuclideanCLM (𝕜 := ℂ) H w = (μ : ℂ) • w := by
          ext z; exact congrFun hw z
        rw [hHw, inner_smul_right]
      have h2 : inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H w) =
          (hH.eigenvalues k : ℂ) * inner ℂ (hH.eigenvectorBasis k) w := by
        have hsymm : inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanCLM (𝕜 := ℂ) H w) =
            inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis k)) w := by
          simp only [← dotProduct_star_eq_inner, Matrix.ofLp_toEuclideanCLM, Matrix.star_mulVec,
            ← Matrix.dotProduct_mulVec, hH.eq]
        rw [hsymm]
        have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis k) =
            (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k := by
          ext z; exact congrFun (by simpa using hH.mulVec_eigenvectorBasis k) z
        rw [heig, inner_smul_left, Complex.conj_ofReal]
      have heq : (hH.eigenvalues k : ℂ) = (μ : ℂ) :=
        mul_right_cancel₀ hk (h2.symm.trans h1)
      have heqr : hH.eigenvalues k = μ := Complex.ofReal_injective heq
      rw [heqr]
  have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (psdSqrt hH) w = (Real.sqrt μ : ℂ) • w := by
    conv_lhs => rw [hexp]
    conv_rhs => rw [hexp]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    have hk : Matrix.toEuclideanCLM (𝕜 := ℂ) (psdSqrt hH) (hH.eigenvectorBasis k) =
        (Real.sqrt (hH.eigenvalues k) : ℂ) • hH.eigenvectorBasis k := by
      ext z; exact congrFun (psdSqrt_mulVec_eigenvectorBasis hH k) z
    rw [hk, smul_smul, smul_smul, hcoeff k, mul_comm]
  ext z
  exact congrFun (congrArg WithLp.ofLp hlin) z

private theorem inner_psdSqrt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (psdSqrt hH) v)).re := by
  have hexp : v = ∑ k : ι, inner ℂ (hH.eigenvectorBasis k) v • hH.eigenvectorBasis k :=
    (hH.eigenvectorBasis.sum_repr' v).symm
  have hS : Matrix.toEuclideanCLM (𝕜 := ℂ) (psdSqrt hH) v =
      ∑ k : ι, (inner ℂ (hH.eigenvectorBasis k) v * (Real.sqrt (hH.eigenvalues k) : ℂ)) •
        hH.eigenvectorBasis k := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    have hk : Matrix.toEuclideanCLM (𝕜 := ℂ) (psdSqrt hH) (hH.eigenvectorBasis k) =
        (Real.sqrt (hH.eigenvalues k) : ℂ) • hH.eigenvectorBasis k := by
      ext z; exact congrFun (psdSqrt_mulVec_eigenvectorBasis hH k) z
    rw [hk, smul_smul]
  rw [hS, inner_sum]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [inner_smul_right]
  have hconj : inner ℂ v (hH.eigenvectorBasis k) = star (inner ℂ (hH.eigenvectorBasis k) v) :=
    (inner_conj_symm _ _).symm
  rw [hconj]
  have hrearr :
      inner ℂ (hH.eigenvectorBasis k) v * (Real.sqrt (hH.eigenvalues k) : ℂ) *
        star (inner ℂ (hH.eigenvectorBasis k) v) =
      ((‖inner ℂ (hH.eigenvectorBasis k) v‖ ^ 2 * Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) := by
    have hprod : inner ℂ (hH.eigenvectorBasis k) v * star (inner ℂ (hH.eigenvectorBasis k) v) =
        ((‖inner ℂ (hH.eigenvectorBasis k) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [Complex.ofReal_mul, ← hprod]
    ring
  rw [hrearr, Complex.ofReal_re]
  positivity

private theorem l2OpNorm_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ = ‖M‖ := by
  have hU : ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
      have h1 : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) v) := by
        rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
      have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
        rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
      rw [h1, h2]
      simp only [← dotProduct_star_eq_inner, Matrix.ofLp_toEuclideanCLM]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [hUU, Matrix.one_mulVec]
    rw [hnorm, one_mul]
  have hUs : ‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖ ≤ 1 := by
    change ‖(U : Matrix ι ι ℂ)ᴴ‖ ≤ 1
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU
  apply le_antisymm
  · change ‖(U : Matrix ι ι ℂ) * M * ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖ ≤ ‖M‖
    calc ‖(U : Matrix ι ι ℂ) * M * ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖
        ≤ ‖(U : Matrix ι ι ℂ) * M‖ * ‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix ι ι ℂ)‖ * ‖M‖) * ‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hUs (norm_nonneg _)
            (by positivity)
      _ = ‖M‖ := by ring
  · have hback : M = ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M) * (U : Matrix ι ι ℂ) := by
      change M = ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
        ((U : Matrix ι ι ℂ) * M * ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) *
        (U : Matrix ι ι ℂ)
      have h1 : ((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
        Matrix.mul_one]
    conv_lhs => rw [hback]
    calc ‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
            Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M * (U : Matrix ι ι ℂ)‖
        ≤ ‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
            Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ * ‖(U : Matrix ι ι ℂ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖((star U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)‖ *
            ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖) * ‖(U : Matrix ι ι ℂ)‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUs (norm_nonneg _)) hU (norm_nonneg _)
            (by positivity)
      _ = ‖Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M‖ := by ring

private theorem l2OpNorm_hermitian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ k : ι, |hD.eigenvalues k| ≤ M) : ‖D‖ ≤ M := by
  rw [hD.spectral_theorem, l2OpNorm_conj_unitary, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg hM]
  intro k
  simpa [RCLike.ofReal_eq_complex_ofReal] using heig k

private theorem norm_sq_toEuclideanCLM_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 =
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Bᴴ * B) v)).re := by
  have h1 : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) =
      inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Bᴴ * B) v) := by
    simp only [← dotProduct_star_eq_inner, Matrix.ofLp_toEuclideanCLM]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)).re =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [← h2, h1]

private theorem l2OpNorm_psdSqrt_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPnn : ∀ k, 0 ≤ hP.eigenvalues k) (hQnn : ∀ k, 0 ≤ hQ.eigenvalues k) :
    ‖psdSqrt hP - psdSqrt hQ‖ ≤ Real.sqrt ‖P - Q‖ := by
  set S := psdSqrt hP
  set T := psdSqrt hQ
  have hS : S.IsHermitian := psdSqrt_isHermitian hP
  have hT : T.IsHermitian := psdSqrt_isHermitian hQ
  have hD : (S - T).IsHermitian := hS.sub hT
  refine l2OpNorm_hermitian_le hD (Real.sqrt_nonneg _) fun k ↦ ?_
  set v := hD.eigenvectorBasis k
  set ev := hD.eigenvalues k
  have hv_norm : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 k
  have hDv : Matrix.toEuclideanCLM (𝕜 := ℂ) (S - T) v = (ev : ℂ) • v := by
    ext z
    change ((S - T) *ᵥ v.ofLp) z = ((ev : ℂ) • v.ofLp) z
    exact congrFun (by simpa [v, ev] using hD.mulVec_eigenvectorBasis k) z
  have hS_sq : S * S = P := psdSqrt_mul_self hP hPnn
  have hT_sq : T * T = Q := psdSqrt_mul_self hQ hQnn
  have hnorm_Sv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S v‖ ^ 2 =
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) P v)).re := by
    have h := norm_sq_toEuclideanCLM_eq' S v
    rw [hS.eq, hS_sq] at h
    exact h
  have hnorm_Tv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) T v‖ ^ 2 =
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) Q v)).re := by
    have h := norm_sq_toEuclideanCLM_eq' T v
    rw [hT.eq, hT_sq] at h
    exact h
  have hPQ_bound : |(inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)).re| ≤ ‖P - Q‖ := by
    calc |(inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)).re|
        ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖P - Q‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]; ring
  have hdiff_re : (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)).re =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) T v‖ ^ 2 := by
    rw [map_sub, sub_apply, inner_sub_right, Complex.sub_re, hnorm_Sv, hnorm_Tv]
  have hev_sq : ev ^ 2 ≤ ‖P - Q‖ := by
    by_cases hev_sign : 0 ≤ ev
    · have hSv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) S v =
          Matrix.toEuclideanCLM (𝕜 := ℂ) T v + (ev : ℂ) • v := by
        rw [map_sub, sub_apply] at hDv
        exact eq_add_of_sub_eq' hDv
      have hexp : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S v‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) T v‖ ^ 2 +
            2 * ev * (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) T v)).re + ev ^ 2 := by
        rw [hSv_eq, norm_add_sq (𝕜 := ℂ)]
        have h1 : ‖(ev : ℂ) • v‖ ^ 2 = ev ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
        have h2 : RCLike.re (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) T v) ((ev : ℂ) • v)) =
            ev * (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) T v)).re := by
          rw [inner_smul_right]
          have hsym : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) T v) v).re =
              (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) T v)).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          simp [hsym]
        rw [h1, h2]; ring
      have hTv_nn : 0 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) T v)).re :=
        inner_psdSqrt_nonneg hQ v
      have hge : ev ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)).re := by
        rw [hdiff_re, hexp]
        nlinarith
      exact hge.trans (le_trans (le_abs_self _) hPQ_bound)
    · have hTv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) T v =
          Matrix.toEuclideanCLM (𝕜 := ℂ) S v + ((-ev : ℝ) : ℂ) • v := by
        rw [map_sub, sub_apply] at hDv
        have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) T v - Matrix.toEuclideanCLM (𝕜 := ℂ) S v =
            ((-ev : ℝ) : ℂ) • v := by
          rw [← neg_sub, hDv, Complex.ofReal_neg, neg_smul]
        exact eq_add_of_sub_eq' hsub
      have hexp : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) T v‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S v‖ ^ 2 +
            2 * (-ev) * (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) S v)).re + ev ^ 2 := by
        rw [hTv_eq, norm_add_sq (𝕜 := ℂ)]
        have h1 : ‖((-ev : ℝ) : ℂ) • v‖ ^ 2 = ev ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one, abs_neg, sq_abs]
        have h2 : RCLike.re (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) S v) (((-ev : ℝ) : ℂ) • v)) =
            (-ev) * (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) S v)).re := by
          rw [inner_smul_right]
          have hsym : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) S v) v).re =
              (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) S v)).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          simp [hsym]
        rw [h1, h2]; ring
      have hSv_nn : 0 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) S v)).re :=
        inner_psdSqrt_nonneg hP v
      have hge : ev ^ 2 ≤ -(inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - Q) v)).re := by
        rw [hdiff_re, hexp]
        nlinarith
      exact hge.trans (le_trans (neg_le_abs _) hPQ_bound)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hev_sq

private theorem one_sub_conjTranspose_mul_isHermitian {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : (1 - Xᴴ * X).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self X)

private theorem one_sub_mul_conjTranspose_isHermitian {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : (1 - X * Xᴴ).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self X)

private theorem one_sub_conjTranspose_mul_eigs_nonneg {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : ‖X‖ ≤ 1) (k : Fin n → Bool) :
    0 ≤ (one_sub_conjTranspose_mul_isHermitian X).eigenvalues k := by
  set hH := one_sub_conjTranspose_mul_isHermitian X
  set v := hH.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hev : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Xᴴ * X) v = (hH.eigenvalues k : ℂ) • v := by
    ext z
    change ((1 - Xᴴ * X) *ᵥ v.ofLp) z = ((hH.eigenvalues k : ℂ) • v.ofLp) z
    have hm := hH.mulVec_eigenvectorBasis k
    exact congrFun (by simpa [v] using hm) z
  have hre : (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Xᴴ * X) v)).re = hH.eigenvalues k := by
    rw [hev, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  rw [← hre, map_sub, sub_apply, inner_sub_right, Complex.sub_re, map_one,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv_norm, ← norm_sq_toEuclideanCLM_eq]
  simp only [one_pow, RCLike.ofReal_one, Complex.one_re]
  have hXv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X v‖ ≤ 1 := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖X‖ * 1 := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]
      _ ≤ 1 := by linarith
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) X v)]

private theorem one_sub_mul_conjTranspose_eigs_nonneg {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : ‖X‖ ≤ 1) (k : Fin n → Bool) :
    0 ≤ (one_sub_mul_conjTranspose_isHermitian X).eigenvalues k := by
  have hXs : ‖Xᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hX
  have h := one_sub_conjTranspose_mul_eigs_nonneg Xᴴ hXs k
  simpa only [Matrix.conjTranspose_conjTranspose] using h

private theorem mul_psdSqrt_intertwine {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    X * psdSqrt (one_sub_conjTranspose_mul_isHermitian X) =
      psdSqrt (one_sub_mul_conjTranspose_isHermitian X) * X := by
  set hR := one_sub_conjTranspose_mul_isHermitian X
  set hL := one_sub_mul_conjTranspose_isHermitian X
  have hact : ∀ k : Fin n → Bool,
      (X * psdSqrt hR) *ᵥ (hR.eigenvectorBasis k).ofLp =
        (psdSqrt hL * X) *ᵥ (hR.eigenvectorBasis k).ofLp := by
    intro k
    set v := hR.eigenvectorBasis k
    set μ := hR.eigenvalues k
    have hRv : (1 - Xᴴ * X) *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
      simpa [v, μ] using hR.mulVec_eigenvectorBasis k
    have hXv_eig : (1 - X * Xᴴ) *ᵥ (Matrix.toEuclideanCLM (𝕜 := ℂ) X v).ofLp =
        (μ : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) X v).ofLp := by
      have hid : (1 - X * Xᴴ) * X = X * (1 - Xᴴ * X) := by
        simp [mul_sub, sub_mul, Matrix.mul_assoc]
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hid, ← Matrix.mulVec_mulVec, hRv,
        Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec, psdSqrt_mulVec_eigenvectorBasis hR k, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec]
    have hleft := psdSqrt_mulVec_of_eigenvec hL μ (Matrix.toEuclideanCLM (𝕜 := ℂ) X v) hXv_eig
    simpa [Matrix.ofLp_toEuclideanCLM] using hleft.symm
  have hlin : Matrix.toEuclideanLin (X * psdSqrt hR) = Matrix.toEuclideanLin (psdSqrt hL * X) := by
    refine hR.eigenvectorBasis.toBasis.ext fun k ↦ ?_
    ext y
    exact congrFun (hact k) y
  exact Matrix.toEuclideanLin.injective hlin

/-! ### 2×2 Block Matrices and Canonical Unitary Dilation -/

private def blockMatrix2 {n : ℕ}
    (M00 M01 M10 M11 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (1 + n) → Bool) (Fin (1 + n) → Bool) ℂ :=
  Matrix.of fun y x ↦
    match (splitBitsEquiv 1 n y).1 0, (splitBitsEquiv 1 n x).1 0 with
    | false, false => M00 (splitBitsEquiv 1 n y).2 (splitBitsEquiv 1 n x).2
    | false, true => M01 (splitBitsEquiv 1 n y).2 (splitBitsEquiv 1 n x).2
    | true, false => M10 (splitBitsEquiv 1 n y).2 (splitBitsEquiv 1 n x).2
    | true, true => M11 (splitBitsEquiv 1 n y).2 (splitBitsEquiv 1 n x).2

private theorem blockMatrix2_mul {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    blockMatrix2 A00 A01 A10 A11 * blockMatrix2 B00 B01 B10 B11 =
      blockMatrix2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
        (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext y x
  simp only [Matrix.mul_apply, blockMatrix2, Matrix.of_apply]
  rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type]
  let e1 : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f ↦ f 0
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl }
  rw [← e1.symm.sum_comp, Fintype.sum_bool]
  simp only [Equiv.apply_symm_apply, e1, Equiv.coe_fn_symm_mk]
  cases hy : (splitBitsEquiv 1 n y).1 0 <;> cases hx : (splitBitsEquiv 1 n x).1 0 <;>
    simp only [Matrix.add_apply, Matrix.mul_apply] <;> rw [add_comm]

private theorem blockMatrix2_conjTranspose {n : ℕ}
    (A00 A01 A10 A11 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (blockMatrix2 A00 A01 A10 A11)ᴴ = blockMatrix2 A00ᴴ A10ᴴ A01ᴴ A11ᴴ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, blockMatrix2, Matrix.of_apply]
  cases hy : (splitBitsEquiv 1 n y).1 0 <;> cases hx : (splitBitsEquiv 1 n x).1 0 <;> rfl

private theorem blockMatrix2_one {n : ℕ} :
    blockMatrix2 (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) 0 0 1 = 1 := by
  ext y x
  simp only [blockMatrix2, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  cases hy : (splitBitsEquiv 1 n y).1 0 <;> cases hx : (splitBitsEquiv 1 n x).1 0
  · refine if_congr ?_ rfl rfl
    constructor
    · intro h
      apply (splitBitsEquiv 1 n).injective
      refine Prod.ext (funext fun i ↦ ?_) h
      rw [Fin.eq_zero i, hy, hx]
    · intro h; rw [h]
  · have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; cases hy
    simp [hne]
  · have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; cases hy
    simp [hne]
  · refine if_congr ?_ rfl rfl
    constructor
    · intro h
      apply (splitBitsEquiv 1 n).injective
      refine Prod.ext (funext fun i ↦ ?_) h
      rw [Fin.eq_zero i, hy, hx]
    · intro h; rw [h]

private theorem l2OpNorm_blockMatrix2_le {n : ℕ}
    (M00 M01 M10 M11 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ‖blockMatrix2 M00 M01 M10 M11‖ ≤ max ‖M00‖ ‖M11‖ + max ‖M01‖ ‖M10‖ := by
  have hsplit : blockMatrix2 M00 M01 M10 M11 =
      blockMatrix2 M00 0 0 M11 + blockMatrix2 0 M01 M10 0 := by
    ext y x
    simp only [Matrix.add_apply, blockMatrix2, Matrix.of_apply, Matrix.zero_apply]
    cases (splitBitsEquiv 1 n y).1 0 <;> cases (splitBitsEquiv 1 n x).1 0 <;> simp
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    set v0 : Qubits n := WithLp.toLp 2 fun x ↦ v.ofLp ((splitBitsEquiv 1 n).symm (fun _ ↦ false, x))
    set v1 : Qubits n := WithLp.toLp 2 fun x ↦ v.ofLp ((splitBitsEquiv 1 n).symm (fun _ ↦ true, x))
    let e1 : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0, invFun := fun b _ ↦ b,
        left_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
    have hv_sq : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
        Fintype.sum_bool, add_comm]
      rfl
    have hAv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockMatrix2 M00 0 0 M11) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M00 v0‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M11 v1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
        Fintype.sum_bool, add_comm]
      have hcoord : ∀ (b : Bool) (y : Fin n → Bool),
          (blockMatrix2 M00 0 0 M11 *ᵥ v.ofLp) ((splitBitsEquiv 1 n).symm (fun _ ↦ b, y)) =
            if b = false then (M00 *ᵥ v0.ofLp) y else (M11 *ᵥ v1.ofLp) y := by
        intro b y
        simp only [Matrix.mulVec, dotProduct, blockMatrix2, Matrix.of_apply]
        rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
          Fintype.sum_bool]
        cases b <;> simp [e1, v0, v1]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_
      · simp only [e1, Equiv.coe_fn_symm_mk, Matrix.ofLp_toEuclideanCLM]
        rw [hcoord false y]; rfl
      · simp only [e1, Equiv.coe_fn_symm_mk, Matrix.ofLp_toEuclideanCLM]
        rw [hcoord true y]; rfl
    have h0 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M00 v0‖ ≤ max ‖M00‖ ‖M11‖ * ‖v0‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M00 v0‖
          ≤ ‖M00‖ * ‖v0‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max ‖M00‖ ‖M11‖ * ‖v0‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M11 v1‖ ≤ max ‖M00‖ ‖M11‖ * ‖v1‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M11 v1‖
          ≤ ‖M11‖ * ‖v1‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max ‖M00‖ ‖M11‖ * ‖v1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hv_sq, hAv_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M00 v0),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M11 v1)]
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    set v0 : Qubits n := WithLp.toLp 2 fun x ↦ v.ofLp ((splitBitsEquiv 1 n).symm (fun _ ↦ false, x))
    set v1 : Qubits n := WithLp.toLp 2 fun x ↦ v.ofLp ((splitBitsEquiv 1 n).symm (fun _ ↦ true, x))
    let e1 : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0, invFun := fun b _ ↦ b,
        left_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
    have hv_sq : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
        Fintype.sum_bool, add_comm]
      rfl
    have hAv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockMatrix2 0 M01 M10 0) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M01 v1‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M10 v0‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
        Fintype.sum_bool, add_comm]
      have hcoord : ∀ (b : Bool) (y : Fin n → Bool),
          (blockMatrix2 0 M01 M10 0 *ᵥ v.ofLp) ((splitBitsEquiv 1 n).symm (fun _ ↦ b, y)) =
            if b = false then (M01 *ᵥ v1.ofLp) y else (M10 *ᵥ v0.ofLp) y := by
        intro b y
        simp only [Matrix.mulVec, dotProduct, blockMatrix2, Matrix.of_apply]
        rw [← (splitBitsEquiv 1 n).symm.sum_comp, Fintype.sum_prod_type, ← e1.symm.sum_comp,
          Fintype.sum_bool]
        cases b <;> simp [e1, v0, v1]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_
      · simp only [e1, Equiv.coe_fn_symm_mk, Matrix.ofLp_toEuclideanCLM]
        rw [hcoord false y]; rfl
      · simp only [e1, Equiv.coe_fn_symm_mk, Matrix.ofLp_toEuclideanCLM]
        rw [hcoord true y]; rfl
    have h0 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M01 v1‖ ≤ max ‖M01‖ ‖M10‖ * ‖v1‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M01 v1‖
          ≤ ‖M01‖ * ‖v1‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max ‖M01‖ ‖M10‖ * ‖v1‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M10 v0‖ ≤ max ‖M01‖ ‖M10‖ * ‖v0‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M10 v0‖
          ≤ ‖M10‖ * ‖v0‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max ‖M01‖ ‖M10‖ * ‖v0‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hv_sq, hAv_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M01 v1),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M10 v0)]

/-- Canonical `(1, 1, 0)`-block-encoding unitary dilation of any `n`-qubit contraction `X`
(`‖X‖ ≤ 1`), given in block form by `[[X, √(I - X Xᴴ)], [√(I - Xᴴ X), -Xᴴ]]`. -/
noncomputable def canonicalDilation {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : ‖X‖ ≤ 1) : Gate (1 + n) :=
  let SL := psdSqrt (one_sub_mul_conjTranspose_isHermitian X)
  let SR := psdSqrt (one_sub_conjTranspose_mul_isHermitian X)
  ⟨blockMatrix2 X SL SR (-Xᴴ), by
    change blockMatrix2 X SL SR (-Xᴴ) ∈ Matrix.unitaryGroup (Fin (1 + n) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockMatrix2_conjTranspose,
      blockMatrix2_mul]
    have hSL : SLᴴ = SL := (psdSqrt_isHermitian _).eq
    have hSR : SRᴴ = SR := (psdSqrt_isHermitian _).eq
    have hSL_sq : SL * SL = 1 - X * Xᴴ :=
      psdSqrt_mul_self _ (one_sub_mul_conjTranspose_eigs_nonneg X hX)
    have hSR_sq : SR * SR = 1 - Xᴴ * X :=
      psdSqrt_mul_self _ (one_sub_conjTranspose_mul_eigs_nonneg X hX)
    have hint : X * SR = SL * X := mul_psdSqrt_intertwine X
    have hint' : SR * Xᴴ = Xᴴ * SL := by
      have h := congrArg Matrix.conjTranspose hint
      simp only [Matrix.conjTranspose_mul, hSR, hSL] at h
      exact h
    rw [hSL, hSR, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, hSL_sq, hSR_sq]
    have h00 : X * Xᴴ + (1 - X * Xᴴ) = 1 := by abel
    have h01 : X * SR + SL * (-X) = 0 := by rw [mul_neg, hint]; abel
    have h10 : SR * Xᴴ + (-Xᴴ) * SL = 0 := by rw [neg_mul, hint']; abel
    have h11 : (1 - Xᴴ * X) + (-Xᴴ) * (-X) = 1 := by rw [neg_mul_neg]; abel
    rw [h00, h01, h10, h11, blockMatrix2_one]⟩

/-- The extracted top-left block of `canonicalDilation X hX` equals `X`. -/
@[simp] theorem blockExtract_canonicalDilation {n : ℕ}
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hX : ‖X‖ ≤ 1) :
    blockExtract 1 n (canonicalDilation X hX : Matrix _ _ ℂ) = X := by
  ext y x
  simp [blockExtract_apply, canonicalDilation, blockMatrix2]

private theorem l2OpNorm_canonicalDilation_sub_le {n : ℕ}
    (B A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hB : ‖B‖ ≤ 1) (hA : ‖A‖ ≤ 1) :
    ‖(canonicalDilation B hB).1 - (canonicalDilation A hA).1‖ ≤
      ‖B - A‖ + Real.sqrt (2 * ‖B - A‖) := by
  set SLB := psdSqrt (one_sub_mul_conjTranspose_isHermitian B)
  set SRB := psdSqrt (one_sub_conjTranspose_mul_isHermitian B)
  set SLA := psdSqrt (one_sub_mul_conjTranspose_isHermitian A)
  set SRA := psdSqrt (one_sub_conjTranspose_mul_isHermitian A)
  have hsub : (canonicalDilation B hB).1 - (canonicalDilation A hA).1 =
      blockMatrix2 (B - A) (SLB - SLA) (SRB - SRA) (-(Bᴴ - Aᴴ)) := by
    ext y x
    simp only [Matrix.sub_apply, canonicalDilation, blockMatrix2, Matrix.of_apply,
      Matrix.neg_apply, Matrix.conjTranspose_apply]
    cases (splitBitsEquiv 1 n y).1 0 <;> cases (splitBitsEquiv 1 n x).1 0 <;> ring
  rw [hsub]
  refine (l2OpNorm_blockMatrix2_le _ _ _ _).trans (add_le_add ?_ ?_)
  · have h1 : ‖-(Bᴴ - Aᴴ)‖ = ‖B - A‖ := by
      rw [norm_neg, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    rw [h1, max_self]
  · have hL : ‖SLB - SLA‖ ≤ Real.sqrt (2 * ‖B - A‖) := by
      refine (l2OpNorm_psdSqrt_sub_le _ _ (one_sub_mul_conjTranspose_eigs_nonneg B hB)
        (one_sub_mul_conjTranspose_eigs_nonneg A hA)).trans (Real.sqrt_le_sqrt ?_)
      have hid : (1 - B * Bᴴ) - (1 - A * Aᴴ) = (A - B) * Aᴴ + B * (Aᴴ - Bᴴ) := by
        simp [sub_mul, mul_sub]
      rw [hid]
      calc ‖(A - B) * Aᴴ + B * (Aᴴ - Bᴴ)‖
          ≤ ‖(A - B) * Aᴴ‖ + ‖B * (Aᴴ - Bᴴ)‖ := norm_add_le _ _
        _ ≤ ‖A - B‖ * ‖Aᴴ‖ + ‖B‖ * ‖Aᴴ - Bᴴ‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ = ‖B - A‖ * ‖A‖ + ‖B‖ * ‖B - A‖ := by
            rw [norm_sub_rev, Matrix.l2_opNorm_conjTranspose, ← Matrix.conjTranspose_sub,
              Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
        _ ≤ ‖B - A‖ * 1 + 1 * ‖B - A‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        _ = 2 * ‖B - A‖ := by ring
    have hR : ‖SRB - SRA‖ ≤ Real.sqrt (2 * ‖B - A‖) := by
      refine (l2OpNorm_psdSqrt_sub_le _ _ (one_sub_conjTranspose_mul_eigs_nonneg B hB)
        (one_sub_conjTranspose_mul_eigs_nonneg A hA)).trans (Real.sqrt_le_sqrt ?_)
      have hid : (1 - Bᴴ * B) - (1 - Aᴴ * A) = (Aᴴ - Bᴴ) * A + Bᴴ * (A - B) := by
        simp [sub_mul, mul_sub]
      rw [hid]
      calc ‖(Aᴴ - Bᴴ) * A + Bᴴ * (A - B)‖
          ≤ ‖(Aᴴ - Bᴴ) * A‖ + ‖Bᴴ * (A - B)‖ := norm_add_le _ _
        _ ≤ ‖Aᴴ - Bᴴ‖ * ‖A‖ + ‖Bᴴ‖ * ‖A - B‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ = ‖B - A‖ * ‖A‖ + ‖B‖ * ‖B - A‖ := by
            rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, norm_sub_rev,
              Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
        _ ≤ ‖B - A‖ * 1 + 1 * ‖B - A‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        _ = 2 * ‖B - A‖ := by ring
    exact max_le hL hR

/-! ### Unitary Telescoping and QSVT Robustness (GSLW19 Lemma 22) -/

private theorem l2OpNorm_gate_le_one' {m : ℕ} (U : Gate m) :
    ‖(U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact l2OpNorm_gate_le_one U

private theorem l2OpNorm_unitary_mul_sub {m : ℕ} (U₁ U₂ V₁ V₂ : Gate m) :
    ‖(U₁ * V₁).1 - (U₂ * V₂).1‖ ≤ ‖U₁.1 - U₂.1‖ + ‖V₁.1 - V₂.1‖ := by
  have hid : (U₁ * V₁).1 - (U₂ * V₂).1 = (U₁.1 - U₂.1) * V₁.1 + U₂.1 * (V₁.1 - V₂.1) := by
    simp only [Submonoid.coe_mul, sub_mul, mul_sub]
    abel
  rw [hid]
  calc ‖(U₁.1 - U₂.1) * V₁.1 + U₂.1 * (V₁.1 - V₂.1)‖
      ≤ ‖(U₁.1 - U₂.1) * V₁.1‖ + ‖U₂.1 * (V₁.1 - V₂.1)‖ := norm_add_le _ _
    _ ≤ ‖U₁.1 - U₂.1‖ * ‖V₁.1‖ + ‖U₂.1‖ * ‖V₁.1 - V₂.1‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ ‖U₁.1 - U₂.1‖ * 1 + 1 * ‖V₁.1 - V₂.1‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (l2OpNorm_gate_le_one' V₁) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (l2OpNorm_gate_le_one' U₂) (norm_nonneg _))
    _ = ‖U₁.1 - U₂.1‖ + ‖V₁.1 - V₂.1‖ := by ring

/-- Telescoping bound: perturbing the block-encoding unitary `U` by `Δ` perturbs the degree-`d`
definite-parity QSVT unitary by at most `d * Δ`. -/
theorem l2OpNorm_qsvtDefParityGate_sub_le {a n d : ℕ} (U₁ U₂ : Gate (a + n))
    (Φ : Fin (d + 1) → ℝ) :
    ‖(qsvtDefParityGate a n U₁ Φ).1 - (qsvtDefParityGate a n U₂ Φ).1‖ ≤
      (d : ℝ) * ‖U₁.1 - U₂.1‖ := by
  induction d with
  | zero =>
    simp [qsvtDefParityGate_zero]
  | succ m ih =>
    rw [qsvtDefParityGate_succ, qsvtDefParityGate_succ]
    have hstep := l2OpNorm_unitary_mul_sub
      (projPhaseGate a n (Φ 0) * (if m % 2 = 0 then U₁ else star U₁))
      (projPhaseGate a n (Φ 0) * (if m % 2 = 0 then U₂ else star U₂))
      (qsvtDefParityGate a n U₁ (fun i ↦ Φ i.succ))
      (qsvtDefParityGate a n U₂ (fun i ↦ Φ i.succ))
    have hleft := l2OpNorm_unitary_mul_sub
      (projPhaseGate a n (Φ 0)) (projPhaseGate a n (Φ 0))
      (if m % 2 = 0 then U₁ else star U₁) (if m % 2 = 0 then U₂ else star U₂)
    have hmid : ‖(if m % 2 = 0 then U₁ else star U₁).1 -
        (if m % 2 = 0 then U₂ else star U₂).1‖ = ‖U₁.1 - U₂.1‖ := by
      split_ifs
      · rfl
      · simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_sub,
          Matrix.l2_opNorm_conjTranspose]
    have hih := ih (fun i ↦ Φ i.succ)
    simp only [sub_self, norm_zero, zero_add, hmid] at hleft
    simp only [Submonoid.coe_mul] at hstep hleft
    push_cast
    linarith

/-- Operator-norm robustness of definite-parity QSVT (GSLW19 Lemma 22):
if `U` is an `(α, a, ε)`-block-encoding of a Hermitian matrix `A` satisfying `‖A‖ ≤ α`, and `Φ`
implements a complex polynomial `P` on `[-1, 1]` via `qspEval Φ x 0 0 = P(x)`, then
`‖blockExtract a n (qsvtDefParityGate a n U Φ) - P(A / α)‖ ≤ 4 d √(ε / α)`. -/
theorem qsvt_defParity_robust {a n d : ℕ} {α ε : ℝ} (U : Gate (a + n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A.IsHermitian)
    (hAnorm : ‖A‖ ≤ α) (hU : IsBlockEncoding α a ε U A)
    (Φ : Fin (d + 1) → ℝ) (P : ℂ[X])
    (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval Φ x 0 0 = P.eval (x : ℂ)) :
    ‖blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) -
      Polynomial.aeval ((α⁻¹ : ℂ) • A) P‖ ≤ 4 * (d : ℝ) * Real.sqrt (ε / α) := by
  obtain ⟨hα, hε, hbe⟩ := isBlockEncoding_iff.mp hU
  set A₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((α⁻¹ : ℝ) : ℂ) • A
  set B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := blockExtract a n (U : Matrix _ _ ℂ)
  have hA₀_herm : A₀.IsHermitian := by
    unfold A₀ Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]
  have hA₀_norm : ‖A₀‖ ≤ 1 := by
    unfold A₀
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα))]
    calc α⁻¹ * ‖A‖ ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hAnorm (inv_nonneg.mpr (le_of_lt hα))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hα)
  have hB_norm : ‖B‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact l2OpNorm_blockExtract_gate_le_one a n U
  have hBA : ‖B - A₀‖ ≤ ε / α := by
    rw [norm_sub_rev]
    have hsmul : A₀ - B = ((α⁻¹ : ℝ) : ℂ) • (A - (α : ℂ) • B) := by
      unfold A₀
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hα),
        Complex.ofReal_one, one_smul]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα)),
      div_eq_inv_mul]
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hbe
    exact mul_le_mul_of_nonneg_left hbe (inv_nonneg.mpr (le_of_lt hα))
  have hB_eq : blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) =
      blockExtract 1 n (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ : Matrix _ _ ℂ) :=
    blockExtract_qsvtDefParityGate_eq_of_blockExtract_eq U (canonicalDilation B hB_norm)
      (by simp [B]) Φ
  have hA_eq : Polynomial.aeval ((α⁻¹ : ℂ) • A) P =
      blockExtract 1 n (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1 := by
    have hA₀_eq : ((α⁻¹ : ℂ) • A) = A₀ := by
      unfold A₀
      rw [Complex.ofReal_inv]
    rw [hA₀_eq]
    exact (blockExtract_qsvtDefParityGate_of_hermitian (canonicalDilation A₀ hA₀_norm) A₀
      hA₀_herm (blockExtract_canonicalDilation A₀ hA₀_norm) Φ P hP).symm
  rw [hB_eq, hA_eq]
  cases d with
  | zero =>
    simp [qsvtDefParityGate_zero]
  | succ m =>
    by_cases hη : ε / α ≤ 1
    · have h1 : ‖blockExtract 1 n
          (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ).1 -
          blockExtract 1 n
          (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1‖ ≤
          ‖(qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ).1 -
            (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
        have hsub : blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ).1 -
            blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1 =
            blockExtract 1 n
              ((qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ).1 -
                (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1) := by
          ext y x; simp [blockExtract_apply]
        rw [hsub]
        exact l2OpNorm_blockExtract_le 1 n _
      have h2 := l2OpNorm_qsvtDefParityGate_sub_le (canonicalDilation B hB_norm)
        (canonicalDilation A₀ hA₀_norm) Φ
      have h3 := l2OpNorm_canonicalDilation_sub_le B A₀ hB_norm hA₀_norm
      have hη_nn : 0 ≤ ε / α := div_nonneg hε (le_of_lt hα)
      have h4 : ‖B - A₀‖ + Real.sqrt (2 * ‖B - A₀‖) ≤ 4 * Real.sqrt (ε / α) := by
        have hba_le : ‖B - A₀‖ ≤ Real.sqrt (ε / α) := by
          calc ‖B - A₀‖ ≤ ε / α := hBA
            _ ≤ Real.sqrt (ε / α) := by
                conv_lhs => rw [← Real.sqrt_sq hη_nn]
                exact Real.sqrt_le_sqrt (by nlinarith)
        have hsqrt2 : Real.sqrt (2 * ‖B - A₀‖) ≤ 3 * Real.sqrt (ε / α) := by
          calc Real.sqrt (2 * ‖B - A₀‖)
              ≤ Real.sqrt (2 * (ε / α)) := Real.sqrt_le_sqrt (by linarith)
            _ ≤ Real.sqrt (9 * (ε / α)) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt 9 * Real.sqrt (ε / α) := Real.sqrt_mul (by norm_num) _
            _ = 3 * Real.sqrt (ε / α) := by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      calc ‖blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ).1 -
            blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ).1‖
          ≤ ((m + 1 : ℕ) : ℝ) * ‖(canonicalDilation B hB_norm).1 -
              (canonicalDilation A₀ hA₀_norm).1‖ := h1.trans h2
        _ ≤ ((m + 1 : ℕ) : ℝ) * (4 * Real.sqrt (ε / α)) :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        _ = 4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by ring
    · have hη_gt : 1 < ε / α := lt_of_not_ge hη
      have hnorm1 : ‖blockExtract 1 n
          (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ : Matrix _ _ ℂ)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact l2OpNorm_blockExtract_gate_le_one 1 n _
      have hnorm2 : ‖blockExtract 1 n
          (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ : Matrix _ _ ℂ)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact l2OpNorm_blockExtract_gate_le_one 1 n _
      have hsqrt_ge : 1 ≤ Real.sqrt (ε / α) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (le_of_lt hη_gt)
      have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      calc ‖blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ : Matrix _ _ ℂ) -
            blockExtract 1 n
            (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ : Matrix _ _ ℂ)‖
          ≤ ‖blockExtract 1 n
              (qsvtDefParityGate 1 n (canonicalDilation B hB_norm) Φ : Matrix _ _ ℂ)‖ +
            ‖blockExtract 1 n
              (qsvtDefParityGate 1 n (canonicalDilation A₀ hA₀_norm) Φ : Matrix _ _ ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hnorm1 hnorm2
        _ ≤ 4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by nlinarith

end Papers.arxiv_2107_10764
