module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandan Kumar Sheemar, Symeon Chatzinotas,
   Dirk Slock, Eva Lagunas, Jorge Querol, "Parallel and Distributed Hybrid Beamforming for
   Multicell Millimeter Wave MIMO Full Duplex", arXiv:2112.02335 (v11),
   https://arxiv.org/abs/2112.02335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2112_02335.LagrangianDefs
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Minorization-Maximization Bounds, Repaired Gradients, and Counterexample Witnesses

This module formalizes the Section III Minorization-Maximization (MM) matrix inequalities, exact
directional derivative identities for the repaired Table II gradients, single-link and global
difference-of-convex (DC) minorizers of the weighted sum-rate (WSR), and concrete network
counterexamples for compiled-source discrepancies in `arXiv:2112.02335v11`:

1. **Matrix log-determinant bounds and derivatives**: `logReDet_le_add_reTrace_inv_mul_sub`,
   `logReDet_rel_tangent_lower_bound`, `hasDerivAt_logReDet_add_smul`,
   `hasDerivAt_logReDet_rel_add_smul`.
2. **Covariance perturbations and gradient duality**: `updateULCov`, `updateDLCov`, affine
   perturbation identities, trace dualities `reTrace_ulTotalInterferenceGrad_mul` and
   `reTrace_dlTotalInterferenceGrad_mul`, and directional derivatives
   `hasDerivAt_ulInterferenceWSR` and `hasDerivAt_dlInterferenceWSR`.
3. **Touching global WSR minorizers**: `ulSingleLinkMinorizer`, `dlSingleLinkMinorizer`, and
   `dcGlobalMinorizer` with touching and global lower-bound theorems (see `MinorizationRemark1.lean`
   for Remark 1 directional-derivative matching and the Remark 1 gradient-equality counterexample).
4. **Compiled-source counterexamples**: `erratum_selfLDR_minorizer_false` (positive self-LDR
   violates `WSR ≥ \underline{WSR}` in `\label{eqWSR2}`, lines 856–867) and
   `erratum_tableII_row6_literal_mismatch` (literal Row 6 in `\label{table_gradients}`, line 541).

## Source correspondence

* Section III (`\label{simplificazione_problem}` 477, `\label{eqWSR}` 491, `\label{grad_kb}` 502,
  `\label{grad_jb}` 514, `\label{table_gradients}` 536–543, `\label{Largrangian_min}` 617–623,
  Remark 1 626–628) and Section IV-E (`\label{eqWSR2}` 856–867) of
  `main.tex` (`arXiv:2112.02335v11`).
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

/-! ### 1. Matrix log-determinant inequalities and directional derivatives -/

private lemma exists_hermitian_sq_eq {n : Type*} [Fintype n] {S : Matrix n n ℂ}
    (hS : S.PosSemidef) : ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * R = S := by
  classical
  open scoped Matrix.Norms.L2Operator in
  exact ⟨CFC.sqrt S, (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian,
    CFC.sqrt_mul_sqrt_self S hS.nonneg⟩

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hpos := (det_eq_coe_re_and_pos_of_posDef hA).2; simp [h0] at hpos

private lemma reTrace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ reTrace (A * B) := by
  obtain ⟨R, hR, hRR⟩ := exists_hermitian_sq_eq hA
  have hconj : (R * B * R).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same R; rwa [hR.eq] at h
  have htr : reTrace (R * B * R) = reTrace (A * B) := by
    rw [reTrace_def, reTrace_def, Matrix.mul_assoc R B R, Matrix.trace_mul_comm R (B * R),
      Matrix.mul_assoc, hRR, Matrix.trace_mul_comm B A]
  exact htr ▸ reTrace_nonneg_of_posSemidef hconj

/-- Concave tangent upper bound for `logReDet` on positive-definite complex matrices:
`logReDet B ≤ logReDet A + reTrace (A⁻¹ * (B - A))`. -/
theorem logReDet_le_add_reTrace_inv_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    logReDet B ≤ logReDet A + reTrace (A⁻¹ * (B - A)) := by
  obtain ⟨L, hLherm, hLL⟩ := exists_hermitian_sq_eq hA.inv.posSemidef
  have hL_inj : Function.Injective L.mulVec := fun x y hxy ↦ by
    have h1 : A⁻¹ *ᵥ x = A⁻¹ *ᵥ y := by rw [← hLL, ← mulVec_mulVec, ← mulVec_mulVec, hxy]
    simpa [mulVec_mulVec, Matrix.mul_nonsing_inv A (posDef_isUnit_det hA)] using
      congr_arg A.mulVec h1
  let M : Matrix n n ℂ := L * B * L
  have hM : M.PosDef := by have h := hB.conjTranspose_mul_mul_same hL_inj; rwa [hLherm.eq] at h
  have hM_log : logReDet M = logReDet B - logReDet A := by
    have hdet : M.det = (A⁻¹ * B).det := by
      simp only [M, Matrix.det_mul]
      rw [mul_comm (L.det * B.det) L.det, ← mul_assoc, ← Matrix.det_mul, hLL]
    rw [← logReDet_inv_mul_of_posDef hA hB, logReDet_def, logReDet_def, hdet]
  have hM_eig_log : logReDet M = ∑ i, Real.log (hM.isHermitian.eigenvalues i) := by
    have hdet : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      rw [hM.isHermitian.det_eq_prod_eigenvalues]; norm_cast
    rw [logReDet_def, hdet, Complex.ofReal_re, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  have hM_tr : reTrace M = ∑ i, hM.isHermitian.eigenvalues i := by
    rw [reTrace_def, hM.isHermitian.trace_eq_sum_eigenvalues]; simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
  have hrhs : ∑ i, (hM.isHermitian.eigenvalues i - 1) = reTrace (A⁻¹ * (B - A)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hM_tr]
    have htrM : reTrace M = reTrace (A⁻¹ * B) := by
      rw [reTrace_def, reTrace_def]; change (L * B * L).trace.re = (A⁻¹ * B).trace.re
      rw [Matrix.mul_assoc L B L, Matrix.trace_mul_comm L (B * L), Matrix.mul_assoc, hLL,
        Matrix.trace_mul_comm B A⁻¹]
    have htr1 : reTrace (A⁻¹ * A) = (Fintype.card n : ℝ) := by
      rw [Matrix.nonsing_inv_mul A (posDef_isUnit_det hA), reTrace_def, Matrix.trace_one]; simp
    rw [Matrix.mul_sub, reTrace_sub, htrM, htr1]
  linarith [hM_log, hM_eig_log, hsum, hrhs]

/-- Relative convex supporting-hyperplane lower bound for `X ↦ logReDet (X⁻¹ * (X + S))` on
positive-definite `X, X₀` and positive-semidefinite `S`. -/
theorem logReDet_rel_tangent_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {X X₀ S : Matrix n n ℂ} (hX : X.PosDef) (hX₀ : X₀.PosDef) (hS : S.PosSemidef) :
    logReDet (X₀⁻¹ * (X₀ + S)) - reTrace ((X₀⁻¹ - (X₀ + S)⁻¹) * (X - X₀)) ≤
      logReDet (X⁻¹ * (X + S)) := by
  obtain ⟨R, hRherm, hRR⟩ := exists_hermitian_sq_eq hS
  have hY : (X + S).PosDef := hX.add_posSemidef hS
  have hY₀ : (X₀ + S).PosDef := hX₀.add_posSemidef hS
  let Z : Matrix n n ℂ := 1 + R * X⁻¹ * R
  let Z₀ : Matrix n n ℂ := 1 + R * X₀⁻¹ * R
  have hZ : Z.PosDef := Matrix.PosDef.one.add_posSemidef <| by
    have h := hX.inv.posSemidef.conjTranspose_mul_mul_same R; rwa [hRherm.eq] at h
  have hZ₀ : Z₀.PosDef := Matrix.PosDef.one.add_posSemidef <| by
    have h := hX₀.inv.posSemidef.conjTranspose_mul_mul_same R; rwa [hRherm.eq] at h
  have hSfac : S = R * Rᴴ := by rw [hRherm.eq, hRR]
  have hZ_log : logReDet (X⁻¹ * (X + S)) = logReDet Z := by
    rw [hSfac, logReDet_inv_mul_add_mul_conjTranspose hX R, hRherm.eq]
  have hZ₀_log : logReDet (X₀⁻¹ * (X₀ + S)) = logReDet Z₀ := by
    rw [hSfac, logReDet_inv_mul_add_mul_conjTranspose hX₀ R, hRherm.eq]
  have hwoodbury {W : Matrix n n ℂ} (hW : W.PosDef) :
      (1 + R * W⁻¹ * R)⁻¹ = 1 - R * (W + S)⁻¹ * R := by
    have h1 := Matrix.mul_nonsing_inv (W + S) (posDef_isUnit_det (hW.add_posSemidef hS))
    have h2 := Matrix.nonsing_inv_mul W (posDef_isUnit_det hW)
    have hmid : W⁻¹ - (W + S)⁻¹ - W⁻¹ * S * (W + S)⁻¹ = 0 := by
      calc W⁻¹ - (W + S)⁻¹ - W⁻¹ * S * (W + S)⁻¹
          = W⁻¹ * ((W + S) * (W + S)⁻¹) - (W⁻¹ * W) * (W + S)⁻¹ - W⁻¹ * S * (W + S)⁻¹ := by
              rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
        _ = 0 := by noncomm_ring
    refine Matrix.inv_eq_right_inv ?_
    calc (1 + R * W⁻¹ * R) * (1 - R * (W + S)⁻¹ * R)
        = 1 + R * (W⁻¹ - (W + S)⁻¹ - W⁻¹ * (R * R) * (W + S)⁻¹) * R := by noncomm_ring
      _ = 1 := by rw [hRR, hmid, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have htan := logReDet_le_add_reTrace_inv_mul_sub hZ₀.inv hZ.inv
  have hlog_inv {W : Matrix n n ℂ} (hW : W.PosDef) : logReDet W⁻¹ = -logReDet W := by
    simpa [Matrix.mul_one, logReDet_one] using logReDet_inv_mul_of_posDef hW Matrix.PosDef.one
  rw [hlog_inv hZ, hlog_inv hZ₀, Matrix.nonsing_inv_nonsing_inv (A := Z₀) (posDef_isUnit_det hZ₀)]
    at htan
  have hop_conv : ((X + S)⁻¹ - (X₀ + S)⁻¹ + (X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹).PosSemidef := by
    have hherm : ((X₀ + S)⁻¹ * (X - X₀))ᴴ = (X - X₀) * (X₀ + S)⁻¹ := by
      rw [conjTranspose_mul, conjTranspose_sub, hX.isHermitian.eq, hX₀.isHermitian.eq,
        hY₀.inv.isHermitian.eq]
    have hsub : X - X₀ = (X + S) - (X₀ + S) := by abel
    have h1 := Matrix.mul_nonsing_inv (X + S) (posDef_isUnit_det hY)
    have h2 := Matrix.nonsing_inv_mul (X + S) (posDef_isUnit_det hY)
    have h3 := Matrix.nonsing_inv_mul (X₀ + S) (posDef_isUnit_det hY₀)
    have h4 := Matrix.mul_nonsing_inv (X₀ + S) (posDef_isUnit_det hY₀)
    have hstep : (X₀ + S)⁻¹ * (X - X₀) * (X + S)⁻¹ = (X₀ + S)⁻¹ - (X + S)⁻¹ := by
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, h3,
        Matrix.one_mul]
    have hident : (X + S)⁻¹ - (X₀ + S)⁻¹ + (X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹ =
        ((X₀ + S)⁻¹ * (X - X₀)) * (X + S)⁻¹ * ((X₀ + S)⁻¹ * (X - X₀))ᴴ := by
      rw [hherm]
      calc (X + S)⁻¹ - (X₀ + S)⁻¹ + (X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹
          = (X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹ -
              ((X + S)⁻¹ * ((X + S) - (X₀ + S)) * (X₀ + S)⁻¹) := by
                rw [Matrix.mul_sub (X + S)⁻¹, Matrix.sub_mul, h2, Matrix.one_mul,
                  Matrix.mul_assoc (X + S)⁻¹, h4, Matrix.mul_one]; abel
        _ = ((X₀ + S)⁻¹ - (X + S)⁻¹) * (X - X₀) * (X₀ + S)⁻¹ := by rw [← hsub]; noncomm_ring
        _ = ((X₀ + S)⁻¹ * (X - X₀)) * (X + S)⁻¹ * ((X - X₀) * (X₀ + S)⁻¹) := by
              rw [← hstep]; noncomm_ring
    rw [hident]; exact hY.inv.posSemidef.mul_mul_conjTranspose_same _
  have hdiff_psd : (R * ((X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R - (Z⁻¹ - Z₀⁻¹)).PosSemidef := by
    have heq : R * ((X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R - (Z⁻¹ - Z₀⁻¹) =
        R * ((X + S)⁻¹ - (X₀ + S)⁻¹ + (X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R := by
      change _ - ((1 + R * X⁻¹ * R)⁻¹ - (1 + R * X₀⁻¹ * R)⁻¹) = _
      rw [hwoodbury hX, hwoodbury hX₀]; noncomm_ring
    rw [heq]; have h := hop_conv.conjTranspose_mul_mul_same R; rwa [hRherm.eq] at h
  have htr_le : reTrace (Z₀ * (Z⁻¹ - Z₀⁻¹)) ≤
      reTrace (Z₀ * (R * ((X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R)) := by
    have h := reTrace_mul_nonneg_of_posSemidef hZ₀.posSemidef hdiff_psd
    rw [Matrix.mul_sub, reTrace_sub] at h; linarith
  have hcoeff : (X₀ + S)⁻¹ * (R * Z₀ * R) * (X₀ + S)⁻¹ = X₀⁻¹ - (X₀ + S)⁻¹ := by
    have hRZR : R * Z₀ * R = S * X₀⁻¹ * (X₀ + S) := by
      have h1 := Matrix.nonsing_inv_mul X₀ (posDef_isUnit_det hX₀)
      calc R * Z₀ * R = (R * R) + (R * R) * X₀⁻¹ * (R * R) := by dsimp [Z₀]; noncomm_ring
        _ = S * (X₀⁻¹ * X₀) + S * X₀⁻¹ * S := by rw [hRR, h1, Matrix.mul_one]
        _ = S * X₀⁻¹ * (X₀ + S) := by noncomm_ring
    have h1 := Matrix.mul_nonsing_inv (X₀ + S) (posDef_isUnit_det hY₀)
    have h2 := Matrix.nonsing_inv_mul (X₀ + S) (posDef_isUnit_det hY₀)
    have h3 := Matrix.mul_nonsing_inv X₀ (posDef_isUnit_det hX₀)
    calc (X₀ + S)⁻¹ * (R * Z₀ * R) * (X₀ + S)⁻¹
        = (X₀ + S)⁻¹ * (S * X₀⁻¹ * ((X₀ + S) * (X₀ + S)⁻¹)) := by rw [hRZR]; simp [Matrix.mul_assoc]
      _ = (X₀ + S)⁻¹ * ((X₀ + S) - X₀) * X₀⁻¹ := by
            rw [h1, Matrix.mul_one, add_sub_cancel_left]; simp [Matrix.mul_assoc]
      _ = X₀⁻¹ - (X₀ + S)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h3,
              Matrix.mul_one]
  have htr_eq : reTrace (Z₀ * (R * ((X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R)) =
      reTrace ((X₀⁻¹ - (X₀ + S)⁻¹) * (X - X₀)) := by
    rw [← hcoeff, reTrace_def, reTrace_def]; congr 1
    calc (Z₀ * (R * ((X₀ + S)⁻¹ * (X - X₀) * (X₀ + S)⁻¹) * R)).trace
        = ((Z₀ * R * (X₀ + S)⁻¹ * (X - X₀)) * ((X₀ + S)⁻¹ * R)).trace := by simp [Matrix.mul_assoc]
      _ = (((X₀ + S)⁻¹ * R) * (Z₀ * R * (X₀ + S)⁻¹ * (X - X₀))).trace := Matrix.trace_mul_comm _ _
      _ = (((X₀ + S)⁻¹ * (R * Z₀ * R) * (X₀ + S)⁻¹) * (X - X₀)).trace := by simp [Matrix.mul_assoc]
  linarith [hZ_log, hZ₀_log, htan, htr_le, htr_eq]

/-- Real directional derivative of `t ↦ logReDet (A + (t : ℂ) • H)` at `t = 0` for positive-definite
`A`, equal to `reTrace (A⁻¹ * H)`. -/
theorem hasDerivAt_logReDet_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (H : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ ↦ logReDet (A + (t : ℂ) • H)) (reTrace (A⁻¹ * H)) 0 := by
  obtain ⟨hAdet, hApos⟩ := det_eq_coe_re_and_pos_of_posDef hA
  let B : Matrix n n ℂ := A⁻¹ * H
  let P : Polynomial ℂ :=
    (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C)).divX.divX
  have hpoly (t : ℝ) : (A + (t : ℂ) • H).det.re = A.det.re *
      (1 + reTrace B * t + ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).re * t ^ (i + 2)) := by
    have hfac : A + (t : ℂ) • H = A * (1 + (t : ℂ) • B) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A (posDef_isUnit_det hA), Matrix.one_mul]
    have hpeval : (P.eval (t : ℂ) * (t : ℂ) ^ 2).re =
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).re * t ^ (i + 2) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← pow_add, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hfac, Matrix.det_mul, hAdet, Matrix.det_one_add_smul (t : ℂ) B, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; congr 1
    rw [Complex.add_re, Complex.add_re, Complex.one_re, hpeval, reTrace_def, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + reTrace B * t) (reTrace B) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (reTrace B)).const_add (1 : ℝ)
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).re * t ^ (i + 2)) 0 0 :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range (P.natDegree + 1)) ↦ by
      simpa [zero_pow (Nat.succ_ne_zero i)] using
        (hasDerivAt_pow (i + 2) (0 : ℝ)).const_mul (P.coeff i).re).congr_deriv Finset.sum_const_zero
  have hre : HasDerivAt (fun t : ℝ ↦ (A + (t : ℂ) • H).det.re) (A.det.re * reTrace B) 0 :=
    (((hd1.add hd2).const_mul A.det.re).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hpoly)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (A + (t : ℂ) • H).det.re) (reTrace B) 0 :=
    (hre.log (by simpa using hApos.ne')).congr_deriv <| by
      rw [Complex.ofReal_zero, zero_smul, add_zero, mul_div_cancel_left₀ _ hApos.ne']
  exact hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ logReDet_def _)

/-- Real directional derivative of `t ↦ logReDet ((X + t • H)⁻¹ * (X + S + t • H))` at `t = 0` for
positive-definite `X`, positive-semidefinite `S`, and Hermitian `H`, equal to
`-reTrace ((X⁻¹ - (X + S)⁻¹) * H)`. -/
theorem hasDerivAt_logReDet_rel_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {X S : Matrix n n ℂ} (hX : X.PosDef) (hS : S.PosSemidef) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ logReDet ((X + (t : ℂ) • H)⁻¹ * (X + S + (t : ℂ) • H)))
      (-reTrace ((X⁻¹ - (X + S)⁻¹) * H)) 0 := by
  have hY : (X + S).PosDef := hX.add_posSemidef hS
  have hsub : HasDerivAt (fun t : ℝ ↦ logReDet (X + S + (t : ℂ) • H) - logReDet (X + (t : ℂ) • H))
      (-reTrace ((X⁻¹ - (X + S)⁻¹) * H)) 0 :=
    ((hasDerivAt_logReDet_add_smul hY H).sub (hasDerivAt_logReDet_add_smul hX H)).congr_deriv
      (by rw [Matrix.sub_mul, reTrace_sub]; ring)
  have hopen_pd {W : Matrix n n ℂ} (hW : W.PosDef) : ∀ᶠ t : ℝ in nhds 0, (W + (t : ℂ) • H).PosDef :=
    by
      have hSA (t : ℝ) : (W + (t : ℂ) • H) ∈ selfAdjoint (Matrix n n ℂ) :=
        Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
          rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hW.isHermitian.eq, hH.eq,
            Complex.star_def, Complex.conj_ofReal]
      have hcont : Continuous
          (fun t : ℝ ↦ (⟨W + (t : ℂ) • H, hSA t⟩ : selfAdjoint (Matrix n n ℂ))) :=
        Continuous.subtype_mk
          (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)) _
      have hmem : (⟨W + ((0 : ℝ) : ℂ) • H, hSA 0⟩ : selfAdjoint (Matrix n n ℂ)) ∈
          {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef} := by
        change (W + ((0 : ℝ) : ℂ) • H).PosDef; simpa using hW
      exact ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := n) (𝕜 := ℂ)).preimage hcont).mem_nhds
        hmem
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [hopen_pd hX, hopen_pd hY] with t htX htY
  exact logReDet_inv_mul_of_posDef htX htY

/-! ### 2. Single-link updates, covariance perturbations, and gradient trace duality -/

/-- Update a single UL transmit covariance `T b k_b` to `X` while keeping all other links fixed. -/
def updateULCov {net : MulticellFDNetwork} (T : ULCovFamily net) (b : Fin net.B)
    (k_b : Fin (net.U_b b)) (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    ULCovFamily net :=
  fun c k ↦ if h : c = b then if hk : k = h ▸ k_b then hk ▸ (h ▸ X) else T c k else T c k

@[simp] theorem updateULCov_self {net : MulticellFDNetwork} (T : ULCovFamily net)
    (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    updateULCov T b k_b X b k_b = X := by simp [updateULCov]

theorem updateULCov_ne {net : MulticellFDNetwork} (T : ULCovFamily net)
    (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ)
    {c : Fin net.B} {k : Fin (net.U_b c)}
    (hne : (⟨c, k⟩ : Σ c', Fin (net.U_b c')) ≠ ⟨b, k_b⟩) :
    updateULCov T b k_b X c k = T c k := by
  by_cases hc : c = b
  · subst hc; have hk : k ≠ k_b := fun h ↦ hne (by subst h; rfl); simp [updateULCov, hk]
  · simp [updateULCov, hc]

theorem posSemidef_updateULCov {net : MulticellFDNetwork} {T : ULCovFamily net}
    (hT : ∀ c k, (T c k).PosSemidef) (b : Fin net.B) (k_b : Fin (net.U_b b))
    {X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ} (hX : X.PosSemidef) :
    ∀ c k, (updateULCov T b k_b X c k).PosSemidef := fun c k ↦ by
  by_cases h : (⟨c, k⟩ : Σ c', Fin (net.U_b c')) = ⟨b, k_b⟩
  · cases h; simpa using hX
  · simpa [updateULCov_ne T b k_b X h] using hT c k

/-- Update a single DL transmit covariance `Q b j_b` to `X` while keeping all other links fixed. -/
def updateDLCov {net : MulticellFDNetwork} (Q : DLCovFamily net) (b : Fin net.B)
    (j_b : Fin (net.D_b b)) (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) : DLCovFamily net :=
  fun c j ↦ if h : c = b then if j = h ▸ j_b then h ▸ X else Q c j else Q c j

@[simp] theorem updateDLCov_self {net : MulticellFDNetwork} (Q : DLCovFamily net)
    (b : Fin net.B) (j_b : Fin (net.D_b b)) (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) :
    updateDLCov Q b j_b X b j_b = X := by simp [updateDLCov]

theorem updateDLCov_ne {net : MulticellFDNetwork} (Q : DLCovFamily net)
    (b : Fin net.B) (j_b : Fin (net.D_b b)) (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ)
    {c : Fin net.B} {j : Fin (net.D_b c)}
    (hne : (⟨c, j⟩ : Σ c', Fin (net.D_b c')) ≠ ⟨b, j_b⟩) :
    updateDLCov Q b j_b X c j = Q c j := by
  by_cases hc : c = b
  · subst hc; have hj : j ≠ j_b := fun h ↦ hne (by subst h; rfl); simp [updateDLCov, hj]
  · simp [updateDLCov, hc]

theorem posSemidef_updateDLCov {net : MulticellFDNetwork} {Q : DLCovFamily net}
    (hQ : ∀ c j, (Q c j).PosSemidef) (b : Fin net.B) (j_b : Fin (net.D_b b))
    {X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ} (hX : X.PosSemidef) :
    ∀ c j, (updateDLCov Q b j_b X c j).PosSemidef := fun c j ↦ by
  by_cases h : (⟨c, j⟩ : Σ c', Fin (net.D_b c')) = ⟨b, j_b⟩
  · cases h; simpa using hX
  · simpa [updateDLCov_ne Q b j_b X h] using hQ c j

/-- Forward LDR channel pushforward `H (X + k diag(X)) Hᴴ + β diag(H X Hᴴ)` dual to
`ldrChannelPullback`. -/
def ldrChannelPushforward {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (H : Matrix n m ℂ) (X : Matrix m m ℂ) (beta k : ℝ) : Matrix n n ℂ :=
  H * (X + (k : ℂ) • Matrix.diagonal X.diag) * Hᴴ +
    (beta : ℂ) • Matrix.diagonal (H * X * Hᴴ).diag

theorem ldrChannelPushforward_def {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (H : Matrix n m ℂ) (X : Matrix m m ℂ) (beta k : ℝ) :
    ldrChannelPushforward H X beta k =
      H * (X + (k : ℂ) • Matrix.diagonal X.diag) * Hᴴ +
        (beta : ℂ) • Matrix.diagonal (H * X * Hᴴ).diag := by rfl

private lemma ldrChannelPushforward_smul {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (H : Matrix n m ℂ) (X : Matrix m m ℂ) (beta k : ℝ) (t : ℂ) :
    ldrChannelPushforward H (t • X) beta k = t • ldrChannelPushforward H X beta k := by
  simp only [ldrChannelPushforward, diagonal_diag_smul, smul_add]
  rw [smul_comm (k : ℂ) t, ← smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, diagonal_diag_smul, smul_comm (beta : ℂ) t]

private lemma ldrChannelPushforward_isHermitian {m n : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] (H : Matrix n m ℂ) {X : Matrix m m ℂ} (hX : X.IsHermitian) (beta k : ℝ) :
    (ldrChannelPushforward H X beta k).IsHermitian := by
  have h1 : (X + (k : ℂ) • Matrix.diagonal X.diag).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hX.eq,
      (isHermitian_diagonal_diag hX).eq, Complex.star_def, Complex.conj_ofReal]
  have h2 := Matrix.isHermitian_conjTranspose_mul_mul Hᴴ h1
  have h3 := Matrix.isHermitian_conjTranspose_mul_mul Hᴴ hX
  rw [conjTranspose_conjTranspose] at h2 h3
  rw [ldrChannelPushforward_def, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
    h2.eq, (isHermitian_diagonal_diag h3).eq, Complex.star_def, Complex.conj_ofReal]

private lemma sum_updateULCov_sub {net : MulticellFDNetwork} {p : Type*}
    (T : ULCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ)
    (f : ∀ (c' : Fin net.B) (k : Fin (net.U_b c')),
      Matrix (Fin (net.M_ul c' k)) (Fin (net.M_ul c' k)) ℂ → Matrix p p ℂ) :
    (∑ c' : Fin net.B, ∑ k : Fin (net.U_b c'), f c' k (updateULCov T b k_b X c' k)) -
      (∑ c' : Fin net.B, ∑ k : Fin (net.U_b c'), f c' k (T c' k)) =
      f b k_b X - f b k_b (T b k_b) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k_b (fun k _ hk ↦ by
        rw [updateULCov_ne T b k_b X (fun h ↦ hk (by simpa using h)), sub_self])
      (fun h ↦ absurd (Finset.mem_univ k_b) h)]; simp
  · exact fun c' _ hc' ↦ by
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [updateULCov_ne T b k_b X (fun h ↦ hc' (congrArg Sigma.fst h))], sub_self]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

private lemma sum_updateDLCov_sub {net : MulticellFDNetwork} {p : Type*}
    (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ)
    (L : ∀ c' : Fin net.B, Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ → Matrix p p ℂ)
    (hL : ∀ c' A B, L c' A - L c' B = L c' (A - B))
    (g : ∀ c' : Fin net.B, Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ →
      Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ) :
    (∑ c' : Fin net.B, L c' (∑ j : Fin (net.D_b c'), g c' (updateDLCov Q b j_b X c' j))) -
      (∑ c' : Fin net.B, L c' (∑ j : Fin (net.D_b c'), g c' (Q c' j))) =
      L b (g b X - g b (Q b j_b)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · rw [hL, ← Finset.sum_sub_distrib, Finset.sum_eq_single j_b (fun j _ hj ↦ by
        rw [updateDLCov_ne Q b j_b X (fun h ↦ hj (by simpa using h)), sub_self])
      (fun h ↦ absurd (Finset.mem_univ j_b) h)]; simp
  · exact fun c' _ hc' ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [updateDLCov_ne Q b j_b X (fun h ↦ hc' (congrArg Sigma.fst h))], sub_self]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

/-- Exact affine perturbation of `dlInterferenceCov` under a single-link UL update `T b k_b ↦ X`. -/
theorem dlInterferenceCov_updateULCov_sub (net : MulticellFDNetwork)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ)
    (c : Fin net.B) (j_c : Fin (net.D_b c)) :
    dlInterferenceCov net (updateULCov T b k_b X) Q c j_c - dlInterferenceCov net T Q c j_c =
      ldrChannelPushforward (net.H_ci c j_c b k_b) (X - T b k_b)
        (net.beta_dl c j_c) (net.k_ul b k_b) := by
  have hund : dlUndistortedCov net (updateULCov T b k_b X) Q c j_c -
      dlUndistortedCov net T Q c j_c =
      net.H_ci c j_c b k_b * (X - T b k_b) * (net.H_ci c j_c b k_b)ᴴ := by
    rw [dlUndistortedCov_def, dlUndistortedCov_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      add_sub_add_left_eq_sub,
      sum_updateULCov_sub T b k_b X (fun x k M ↦ net.H_ci c j_c x k * M * (net.H_ci c j_c x k)ᴴ),
      Matrix.mul_sub, Matrix.sub_mul]
  rw [dlInterferenceCov_def, dlInterferenceCov_def, sub_sub_sub_cancel_right, dlTotalCov_def,
    dlTotalCov_def, add_sub_add_right_eq_sub, add_sub_add_comm, ← smul_sub, ← diagonal_diag_sub,
    hund, Finset.sum_add_distrib, Finset.sum_add_distrib, add_sub_add_left_eq_sub,
    sum_updateULCov_sub T b k_b X (fun x k M ↦
      net.H_ci c j_c x k * (M + (net.k_ul x k : ℂ) • Matrix.diagonal M.diag) *
        (net.H_ci c j_c x k)ᴴ),
    ldrChannelPushforward_def, diagonal_diag_sub, smul_sub]
  congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]; abel

/-- Exact affine perturbation of `ulInterferenceCov` under a single-link UL update `T b k_b ↦ X`
for any other UL link `(c, k_c) ≠ (b, k_b)`. -/
theorem ulInterferenceCov_updateULCov_sub_ne (net : MulticellFDNetwork)
    (F : CombinerFamily net) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ)
    (c : Fin net.B) (k_c : Fin (net.U_b c))
    (hne : (⟨c, k_c⟩ : Σ c', Fin (net.U_b c')) ≠ ⟨b, k_b⟩) :
    ulInterferenceCov net F (updateULCov T b k_b X) Q c k_c - ulInterferenceCov net F T Q c k_c =
      ldrChannelPushforward ((F c)ᴴ * net.H_ul_bs c b k_b) (X - T b k_b)
        (net.beta_bs c) (net.k_ul b k_b) := by
  have hant_tot : ulAntennaTotalCov net (updateULCov T b k_b X) Q c - ulAntennaTotalCov net T Q c =
      net.H_ul_bs c b k_b *
        ((X - T b k_b) + (net.k_ul b k_b : ℂ) • Matrix.diagonal (X - T b k_b).diag) *
        (net.H_ul_bs c b k_b)ᴴ := by
    rw [ulAntennaTotalCov_def, ulAntennaTotalCov_def, add_sub_add_right_eq_sub,
      Finset.sum_add_distrib, Finset.sum_add_distrib, add_sub_add_right_eq_sub,
      sum_updateULCov_sub T b k_b X (fun x k M ↦
        net.H_ul_bs c x k * (M + (net.k_ul x k : ℂ) • Matrix.diagonal M.diag) *
          (net.H_ul_bs c x k)ᴴ),
      diagonal_diag_sub, smul_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]; abel
  have hant_und : ulAntennaUndistortedCov net (updateULCov T b k_b X) Q c -
      ulAntennaUndistortedCov net T Q c =
      net.H_ul_bs c b k_b * (X - T b k_b) * (net.H_ul_bs c b k_b)ᴴ := by
    rw [ulAntennaUndistortedCov_def, ulAntennaUndistortedCov_def, Finset.sum_add_distrib,
      Finset.sum_add_distrib, add_sub_add_right_eq_sub,
      sum_updateULCov_sub T b k_b X (fun x k M ↦ net.H_ul_bs c x k * M * (net.H_ul_bs c x k)ᴴ),
      Matrix.mul_sub, Matrix.sub_mul]
  rw [ulInterferenceCov_def, ulInterferenceCov_def, add_sub_add_comm, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ulAntennaInterferenceCov_def, ulAntennaInterferenceCov_def,
    updateULCov_ne T b k_b X hne, sub_sub_sub_cancel_right, hant_tot, ← smul_sub,
    ← diagonal_diag_sub, ulUndistortedCov_def, ulUndistortedCov_def, ← Matrix.sub_mul,
    ← Matrix.mul_sub, hant_und, ldrChannelPushforward_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- When the active UL link has vanishing self-LDR (`k_ul b k_b = 0` and `beta_bs b = 0`), its own
interference-plus-noise covariance `ulInterferenceCov` is invariant under `T b k_b ↦ X`. -/
theorem ulInterferenceCov_updateULCov_self_eq (net : MulticellFDNetwork)
    (F : CombinerFamily net) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (k_b : Fin (net.U_b b)) (hk0 : net.k_ul b k_b = 0) (hb0 : net.beta_bs b = 0)
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    ulInterferenceCov net F (updateULCov T b k_b X) Q b k_b =
      ulInterferenceCov net F T Q b k_b := by
  rw [ulInterferenceCov_eq_of_beta_bs_zero net F _ Q hb0 k_b,
    ulInterferenceCov_eq_of_beta_bs_zero net F _ Q hb0 k_b]
  congr 2; apply sub_eq_zero.mp
  rw [ulAntennaInterferenceCov_def, ulAntennaInterferenceCov_def, updateULCov_self,
    MulticellFDNetwork.H_ul_def, sub_sub_sub_comm, ulAntennaTotalCov_def, ulAntennaTotalCov_def,
    add_sub_add_right_eq_sub, Finset.sum_add_distrib, Finset.sum_add_distrib,
    add_sub_add_right_eq_sub, sum_updateULCov_sub T b k_b X (fun x k M ↦
      net.H_ul_bs b x k * (M + (net.k_ul x k : ℂ) • Matrix.diagonal M.diag) *
        (net.H_ul_bs b x k)ᴴ)]
  simp [hk0]

/-- Exact affine perturbation of `dlInterferenceCov` under a single-link DL update `Q b j_b ↦ X`
for any other DL link `(c, j_c) ≠ (b, j_b)`. -/
theorem dlInterferenceCov_updateDLCov_sub_ne (net : MulticellFDNetwork)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ)
    (c : Fin net.B) (j_c : Fin (net.D_b c))
    (hne : (⟨c, j_c⟩ : Σ c', Fin (net.D_b c')) ≠ ⟨b, j_b⟩) :
    dlInterferenceCov net T (updateDLCov Q b j_b X) c j_c - dlInterferenceCov net T Q c j_c =
      ldrChannelPushforward (net.H_bs_dl c j_c b) (X - Q b j_b)
        (net.beta_dl c j_c) (net.k_bs b) := by
  have hlin (c' : Fin net.B) (A B : Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ) :
      net.H_bs_dl c j_c c' * A * (net.H_bs_dl c j_c c')ᴴ -
        net.H_bs_dl c j_c c' * B * (net.H_bs_dl c j_c c')ᴴ =
      net.H_bs_dl c j_c c' * (A - B) * (net.H_bs_dl c j_c c')ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hund : dlUndistortedCov net T (updateDLCov Q b j_b X) c j_c -
      dlUndistortedCov net T Q c j_c =
      net.H_bs_dl c j_c b * (X - Q b j_b) * (net.H_bs_dl c j_c b)ᴴ := by
    rw [dlUndistortedCov_def, dlUndistortedCov_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      add_sub_add_right_eq_sub]
    exact sum_updateDLCov_sub Q b j_b X
      (fun c' M ↦ net.H_bs_dl c j_c c' * M * (net.H_bs_dl c j_c c')ᴴ) hlin (fun _ M ↦ M)
  rw [dlInterferenceCov_def, dlInterferenceCov_def, updateDLCov_ne Q b j_b X hne,
    sub_sub_sub_cancel_right, dlTotalCov_def, dlTotalCov_def, add_sub_add_right_eq_sub,
    add_sub_add_comm, ← smul_sub, ← diagonal_diag_sub, hund, Finset.sum_add_distrib,
    Finset.sum_add_distrib, add_sub_add_right_eq_sub,
    sum_updateDLCov_sub Q b j_b X (fun c' M ↦ net.H_bs_dl c j_c c' * M * (net.H_bs_dl c j_c c')ᴴ)
      hlin (fun c' M ↦ M + (net.k_bs c' : ℂ) • Matrix.diagonal M.diag), ldrChannelPushforward_def,
    diagonal_diag_sub, smul_sub]
  congr 1; congr 1; congr 1; abel

/-- Exact affine perturbation of `ulInterferenceCov` under a single-link DL update `Q b j_b ↦ X`. -/
theorem ulInterferenceCov_updateDLCov_sub (net : MulticellFDNetwork)
    (F : CombinerFamily net) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (j_b : Fin (net.D_b b)) (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ)
    (c : Fin net.B) (k_c : Fin (net.U_b c)) :
    ulInterferenceCov net F T (updateDLCov Q b j_b X) c k_c - ulInterferenceCov net F T Q c k_c =
      ldrChannelPushforward ((F c)ᴴ * net.H_bs_bs c b) (X - Q b j_b)
        (net.beta_bs c) (net.k_bs b) := by
  have hlin (c' : Fin net.B) (A B : Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ) :
      net.H_bs_bs c c' * A * (net.H_bs_bs c c')ᴴ - net.H_bs_bs c c' * B * (net.H_bs_bs c c')ᴴ =
        net.H_bs_bs c c' * (A - B) * (net.H_bs_bs c c')ᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hant_tot : ulAntennaTotalCov net T (updateDLCov Q b j_b X) c - ulAntennaTotalCov net T Q c =
      net.H_bs_bs c b * ((X - Q b j_b) + (net.k_bs b : ℂ) • Matrix.diagonal (X - Q b j_b).diag) *
        (net.H_bs_bs c b)ᴴ := by
    rw [ulAntennaTotalCov_def, ulAntennaTotalCov_def, add_sub_add_right_eq_sub,
      Finset.sum_add_distrib, Finset.sum_add_distrib, add_sub_add_left_eq_sub,
      sum_updateDLCov_sub Q b j_b X (fun c' M ↦ net.H_bs_bs c c' * M * (net.H_bs_bs c c')ᴴ)
        hlin (fun c' M ↦ M + (net.k_bs c' : ℂ) • Matrix.diagonal M.diag), diagonal_diag_sub,
      smul_sub]
    congr 1; congr 1; abel
  have hant_und : ulAntennaUndistortedCov net T (updateDLCov Q b j_b X) c -
      ulAntennaUndistortedCov net T Q c =
      net.H_bs_bs c b * (X - Q b j_b) * (net.H_bs_bs c b)ᴴ := by
    rw [ulAntennaUndistortedCov_def, ulAntennaUndistortedCov_def, Finset.sum_add_distrib,
      Finset.sum_add_distrib, add_sub_add_left_eq_sub]
    exact sum_updateDLCov_sub Q b j_b X (fun c' M ↦ net.H_bs_bs c c' * M * (net.H_bs_bs c c')ᴴ)
      hlin (fun _ M ↦ M)
  rw [ulInterferenceCov_def, ulInterferenceCov_def, add_sub_add_comm, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ulAntennaInterferenceCov_def, ulAntennaInterferenceCov_def,
    sub_sub_sub_cancel_right, hant_tot, ← smul_sub, ← diagonal_diag_sub, ulUndistortedCov_def,
    ulUndistortedCov_def, ← Matrix.sub_mul, ← Matrix.mul_sub, hant_und, ldrChannelPushforward_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- When the active DL link has vanishing self-LDR (`k_bs b = 0` and `beta_dl b j_b = 0`), its own
interference-plus-noise covariance `dlInterferenceCov` is invariant under `Q b j_b ↦ X`. -/
theorem dlInterferenceCov_updateDLCov_self_eq (net : MulticellFDNetwork)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (hk0 : net.k_bs b = 0) (hb0 : net.beta_dl b j_b = 0)
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) :
    dlInterferenceCov net T (updateDLCov Q b j_b X) b j_b = dlInterferenceCov net T Q b j_b := by
  apply sub_eq_zero.mp
  rw [dlInterferenceCov_def, dlInterferenceCov_def, updateDLCov_self, MulticellFDNetwork.H_dl_def]
  have hlin (c' : Fin net.B) (A B : Matrix (Fin (net.M_b c')) (Fin (net.M_b c')) ℂ) :
      net.H_bs_dl b j_b c' * A * (net.H_bs_dl b j_b c')ᴴ -
        net.H_bs_dl b j_b c' * B * (net.H_bs_dl b j_b c')ᴴ =
      net.H_bs_dl b j_b c' * (A - B) * (net.H_bs_dl b j_b c')ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have htot : dlTotalCov net T (updateDLCov Q b j_b X) b j_b - dlTotalCov net T Q b j_b =
      net.H_bs_dl b j_b b * X * (net.H_bs_dl b j_b b)ᴴ -
        net.H_bs_dl b j_b b * Q b j_b * (net.H_bs_dl b j_b b)ᴴ := by
    rw [dlTotalCov_def, dlTotalCov_def]
    simp only [hb0, Complex.ofReal_zero, zero_smul, add_zero]
    rw [add_sub_add_right_eq_sub, Finset.sum_add_distrib, Finset.sum_add_distrib,
      add_sub_add_right_eq_sub,
      sum_updateDLCov_sub Q b j_b X (fun c' M ↦ net.H_bs_dl b j_b c' * M * (net.H_bs_dl b j_b c')ᴴ)
        hlin (fun c' M ↦ M + (net.k_bs c' : ℂ) • Matrix.diagonal M.diag)]
    simp only [hk0, Complex.ofReal_zero, zero_smul, add_zero, Matrix.mul_sub, Matrix.sub_mul]
  rw [sub_sub_sub_comm, htot, sub_self]

private lemma reTrace_complex_real_smul {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    reTrace ((c : ℂ) • M) = c * reTrace M := by
  rw [reTrace_def, reTrace_def, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma reTrace_sum {ι n : Type*} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ) :
    reTrace (∑ i ∈ s, f i) = ∑ i ∈ s, reTrace (f i) := by
  simp only [reTrace_def, Matrix.trace_sum, Complex.re_sum]

private lemma covGlobalWSR_sub_ul_eq (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    covGlobalWSR net F T Q - ulWeightedRate net F T Q b k_b =
      (∑ m_b ∈ Finset.univ.erase k_b, ulWeightedRate net F T Q b m_b) +
      (∑ j_b : Fin (net.D_b b), dlWeightedRate net T Q b j_b) +
      (∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c), ulWeightedRate net F T Q c k_c) +
      (∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c), dlWeightedRate net T Q c j_c) := by
  rw [covGlobalWSR_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_add_distrib]
  simp only [cellULWSR_def, cellDLWSR_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_b)]; ring

private lemma covGlobalWSR_sub_dl_eq (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    covGlobalWSR net F T Q - dlWeightedRate net T Q b j_b =
      (∑ k_b : Fin (net.U_b b), ulWeightedRate net F T Q b k_b) +
      (∑ l_b ∈ Finset.univ.erase j_b, dlWeightedRate net T Q b l_b) +
      (∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c), ulWeightedRate net F T Q c k_c) +
      (∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c), dlWeightedRate net T Q c j_c) := by
  rw [covGlobalWSR_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.sum_add_distrib]
  simp only [cellULWSR_def, cellDLWSR_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_b)]; ring

/-- Total interference gradient sum for UL link `(b, k_b)` across all other links. -/
noncomputable def ulTotalInterferenceGrad (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ :=
  gradULInCell net F T_hat Q_hat b k_b + gradULToInCellDL net T_hat Q_hat b k_b +
    gradULOutCellUL net F T_hat Q_hat b k_b + gradULOutCellDL net T_hat Q_hat b k_b

theorem ulTotalInterferenceGrad_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    ulTotalInterferenceGrad net F T_hat Q_hat b k_b =
      gradULInCell net F T_hat Q_hat b k_b + gradULToInCellDL net T_hat Q_hat b k_b +
        gradULOutCellUL net F T_hat Q_hat b k_b + gradULOutCellDL net T_hat Q_hat b k_b := by rfl

/-- Total interference gradient sum for DL link `(b, j_b)` across all other links. -/
noncomputable def dlTotalInterferenceGrad (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  gradDLInCellUL net F T_hat Q_hat b + gradDLInCellDL net T_hat Q_hat b j_b +
    gradDLOutCellUL net F T_hat Q_hat b + gradDLOutCellDL net T_hat Q_hat b

theorem dlTotalInterferenceGrad_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    dlTotalInterferenceGrad net F T_hat Q_hat b j_b =
      gradDLInCellUL net F T_hat Q_hat b + gradDLInCellDL net T_hat Q_hat b j_b +
        gradDLOutCellUL net F T_hat Q_hat b + gradDLOutCellDL net T_hat Q_hat b := by rfl

/-- Exact trace duality equating the four repaired UL interference gradients against `ΔT` with the
weighted sum of inverse-covariance sensitivities across all interfered links. -/
theorem reTrace_ulTotalInterferenceGrad_mul (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * (X - T_hat b k_b)) =
      (∑ m_b ∈ Finset.univ.erase k_b, net.w_ul b m_b *
        reTrace (ulRateDiffInv net F T_hat Q_hat b m_b *
          (ulInterferenceCov net F (updateULCov T_hat b k_b X) Q_hat b m_b -
            ulInterferenceCov net F T_hat Q_hat b m_b))) +
      (∑ j_b : Fin (net.D_b b), net.w_dl b j_b * reTrace (dlRateDiffInv net T_hat Q_hat b j_b *
        (dlInterferenceCov net (updateULCov T_hat b k_b X) Q_hat b j_b -
          dlInterferenceCov net T_hat Q_hat b j_b))) +
      (∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c), net.w_ul c k_c *
        reTrace (ulRateDiffInv net F T_hat Q_hat c k_c *
          (ulInterferenceCov net F (updateULCov T_hat b k_b X) Q_hat c k_c -
            ulInterferenceCov net F T_hat Q_hat c k_c))) +
      (∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c), net.w_dl c j_c *
        reTrace (dlRateDiffInv net T_hat Q_hat c j_c *
          (dlInterferenceCov net (updateULCov T_hat b k_b X) Q_hat c j_c -
            dlInterferenceCov net T_hat Q_hat c j_c))) := by
  rw [ulTotalInterferenceGrad_def]; simp only [Matrix.add_mul, reTrace_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [gradULInCell_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun m_b hm_b ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      ulInterferenceCov_updateULCov_sub_ne net F T_hat Q_hat b k_b X b m_b
        (fun h ↦ (Finset.ne_of_mem_erase hm_b) (by simpa using h)),
      ldrChannelPushforward_def, MulticellFDNetwork.H_ul_def]
  · rw [gradULToInCellDL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun j_b _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      dlInterferenceCov_updateULCov_sub net T_hat Q_hat b k_b X b j_b, ldrChannelPushforward_def]
  · rw [gradULOutCellUL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.sum_mul, reTrace_sum]; refine Finset.sum_congr rfl fun k_c _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      ulInterferenceCov_updateULCov_sub_ne net F T_hat Q_hat b k_b X c k_c
        (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)), ldrChannelPushforward_def]
  · rw [gradULOutCellDL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_mul, reTrace_sum]; refine Finset.sum_congr rfl fun j_c _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      dlInterferenceCov_updateULCov_sub net T_hat Q_hat b k_b X c j_c, ldrChannelPushforward_def]

/-- Exact trace duality equating the four repaired DL interference gradients against `ΔQ` with the
weighted sum of inverse-covariance sensitivities across all interfered links. -/
theorem reTrace_dlTotalInterferenceGrad_mul (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) :
    reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * (X - Q_hat b j_b)) =
      (∑ k_b : Fin (net.U_b b), net.w_ul b k_b * reTrace (ulRateDiffInv net F T_hat Q_hat b k_b *
        (ulInterferenceCov net F T_hat (updateDLCov Q_hat b j_b X) b k_b -
          ulInterferenceCov net F T_hat Q_hat b k_b))) +
      (∑ l_b ∈ Finset.univ.erase j_b, net.w_dl b l_b *
        reTrace (dlRateDiffInv net T_hat Q_hat b l_b *
          (dlInterferenceCov net T_hat (updateDLCov Q_hat b j_b X) b l_b -
            dlInterferenceCov net T_hat Q_hat b l_b))) +
      (∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c), net.w_ul c k_c *
        reTrace (ulRateDiffInv net F T_hat Q_hat c k_c *
          (ulInterferenceCov net F T_hat (updateDLCov Q_hat b j_b X) c k_c -
            ulInterferenceCov net F T_hat Q_hat c k_c))) +
      (∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c), net.w_dl c j_c *
        reTrace (dlRateDiffInv net T_hat Q_hat c j_c *
          (dlInterferenceCov net T_hat (updateDLCov Q_hat b j_b X) c j_c -
            dlInterferenceCov net T_hat Q_hat c j_c))) := by
  rw [dlTotalInterferenceGrad_def]; simp only [Matrix.add_mul, reTrace_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [gradDLInCellUL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun k_b _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      ulInterferenceCov_updateDLCov_sub net F T_hat Q_hat b j_b X b k_b,
      ldrChannelPushforward_def, MulticellFDNetwork.H_si_def]
  · rw [gradDLInCellDL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun l_b hl_b ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      dlInterferenceCov_updateDLCov_sub_ne net T_hat Q_hat b j_b X b l_b
        (fun h ↦ (Finset.ne_of_mem_erase hl_b) (by simpa using h)),
      ldrChannelPushforward_def, MulticellFDNetwork.H_dl_def]
  · rw [gradDLOutCellUL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_mul, reTrace_sum]; refine Finset.sum_congr rfl fun k_c _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      ulInterferenceCov_updateDLCov_sub net F T_hat Q_hat b j_b X c k_c, ldrChannelPushforward_def]
  · rw [gradDLOutCellDL_def, Finset.sum_mul, reTrace_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.sum_mul, reTrace_sum]; refine Finset.sum_congr rfl fun j_c _ ↦ ?_
    rw [Matrix.smul_mul, reTrace_complex_real_smul, reTrace_ldrChannelPullback_mul,
      dlInterferenceCov_updateDLCov_sub_ne net T_hat Q_hat b j_b X c j_c
        (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)), ldrChannelPushforward_def]

private lemma hasDerivAt_ulWeightedRate_affine (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    {c : Fin net.B} (hFc : Function.Injective (F c).mulVec) (k_c : Fin (net.U_b c))
    (T_line : ℝ → ULCovFamily net) (Q_line : ℝ → DLCovFamily net)
    {P : Matrix (Fin (net.N_RF c)) (Fin (net.N_RF c)) ℂ} (hP : P.IsHermitian)
    (hsame : ∀ t, T_line t c k_c = T_hat c k_c)
    (haff : ∀ t, ulInterferenceCov net F (T_line t) (Q_line t) c k_c =
      ulInterferenceCov net F T_hat Q_hat c k_c + (t : ℂ) • P) :
    HasDerivAt (fun t : ℝ ↦ ulWeightedRate net F (T_line t) (Q_line t) c k_c)
      (-(net.w_ul c k_c * reTrace (ulRateDiffInv net F T_hat Q_hat c k_c * P))) 0 := by
  let S := (F c)ᴴ * (net.H_ul c k_c * T_hat c k_c * (net.H_ul c k_c)ᴴ) * F c
  have hS : S.PosSemidef := ((hT c k_c).mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _
  have hd := ((hasDerivAt_logReDet_rel_add_smul (posDef_ulInterferenceCov net hT hQ hFc k_c)
    hS hP).const_mul (net.w_ul c k_c)).congr_deriv <| by
    rw [ulInterferenceCov_add_signal net F T_hat Q_hat c k_c, ← ulRateDiffInv_def, mul_neg]
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ulWeightedRate_def, ← ulInterferenceCov_add_signal net F (T_line t) (Q_line t) c k_c,
    haff t, hsame t]; congr 2; congr 1; abel

private lemma hasDerivAt_dlWeightedRate_affine (net : MulticellFDNetwork)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (c : Fin net.B) (j_c : Fin (net.D_b c))
    (T_line : ℝ → ULCovFamily net) (Q_line : ℝ → DLCovFamily net)
    {P : Matrix (Fin (net.N_dl c j_c)) (Fin (net.N_dl c j_c)) ℂ} (hP : P.IsHermitian)
    (hsame : ∀ t, Q_line t c j_c = Q_hat c j_c)
    (haff : ∀ t, dlInterferenceCov net (T_line t) (Q_line t) c j_c =
      dlInterferenceCov net T_hat Q_hat c j_c + (t : ℂ) • P) :
    HasDerivAt (fun t : ℝ ↦ dlWeightedRate net (T_line t) (Q_line t) c j_c)
      (-(net.w_dl c j_c * reTrace (dlRateDiffInv net T_hat Q_hat c j_c * P))) 0 := by
  let S := net.H_dl c j_c * Q_hat c j_c * (net.H_dl c j_c)ᴴ
  have hS : S.PosSemidef := (hQ c j_c).mul_mul_conjTranspose_same _
  have hd := ((hasDerivAt_logReDet_rel_add_smul (posDef_dlInterferenceCov net hT hQ c j_c)
    hS hP).const_mul (net.w_dl c j_c)).congr_deriv <| by
    rw [dlInterferenceCov_add_signal net T_hat Q_hat c j_c, ← dlRateDiffInv_def, mul_neg]
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [dlWeightedRate_def, ← dlInterferenceCov_add_signal net (T_line t) (Q_line t) c j_c,
    haff t, hsame t]; congr 2; congr 1; abel

/-- Exact 1D directional derivative of the non-concave UL interference WSR sum along `T_{k_b} + t H`
equals `-reTrace (ulTotalInterferenceGrad ... * H)`. -/
theorem hasDerivAt_ulInterferenceWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (k_b : Fin (net.U_b b))
    {H : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ} (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦
      let T' := updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)
      covGlobalWSR net F T' Q_hat - ulWeightedRate net F T' Q_hat b k_b)
      (-reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H)) 0 := by
  let T_line (t : ℝ) := updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)
  have hd_ul (c : Fin net.B) (k_c : Fin (net.U_b c))
      (hne : (⟨c, k_c⟩ : Σ c', Fin (net.U_b c')) ≠ ⟨b, k_b⟩) :
      HasDerivAt (fun t : ℝ ↦ ulWeightedRate net F (T_line t) Q_hat c k_c)
        (-(net.w_ul c k_c * reTrace (ulRateDiffInv net F T_hat Q_hat c k_c *
          (ulInterferenceCov net F (updateULCov T_hat b k_b (T_hat b k_b + H)) Q_hat c k_c -
            ulInterferenceCov net F T_hat Q_hat c k_c)))) 0 := by
    have h1 :=
      ulInterferenceCov_updateULCov_sub_ne net F T_hat Q_hat b k_b (T_hat b k_b + H) c k_c hne
    rw [add_sub_cancel_left] at h1; rw [h1]
    refine hasDerivAt_ulWeightedRate_affine net F hT hQ (hF c) k_c T_line (fun _ ↦ Q_hat)
      (ldrChannelPushforward_isHermitian _ hH _ _) (fun t ↦ updateULCov_ne T_hat b k_b _ hne)
      fun t ↦ eq_add_of_sub_eq' ?_
    have ht := ulInterferenceCov_updateULCov_sub_ne net F T_hat Q_hat b k_b
      (T_hat b k_b + (t : ℂ) • H) c k_c hne
    rwa [add_sub_cancel_left, ldrChannelPushforward_smul] at ht
  have hd_dl (c : Fin net.B) (j_c : Fin (net.D_b c)) :
      HasDerivAt (fun t : ℝ ↦ dlWeightedRate net (T_line t) Q_hat c j_c)
        (-(net.w_dl c j_c * reTrace (dlRateDiffInv net T_hat Q_hat c j_c *
          (dlInterferenceCov net (updateULCov T_hat b k_b (T_hat b k_b + H)) Q_hat c j_c -
            dlInterferenceCov net T_hat Q_hat c j_c)))) 0 := by
    have h1 := dlInterferenceCov_updateULCov_sub net T_hat Q_hat b k_b (T_hat b k_b + H) c j_c
    rw [add_sub_cancel_left] at h1; rw [h1]
    refine hasDerivAt_dlWeightedRate_affine net hT hQ c j_c T_line (fun _ ↦ Q_hat)
      (ldrChannelPushforward_isHermitian _ hH _ _) (fun _ ↦ rfl) fun t ↦ eq_add_of_sub_eq' ?_
    have ht :=
      dlInterferenceCov_updateULCov_sub net T_hat Q_hat b k_b (T_hat b k_b + (t : ℂ) • H) c j_c
    rwa [add_sub_cancel_left, ldrChannelPushforward_smul] at ht
  have hcomb := (((HasDerivAt.fun_sum (u := Finset.univ.erase k_b) fun m_b hm_b ↦
      hd_ul b m_b (fun h ↦ (Finset.ne_of_mem_erase hm_b) (by simpa using h))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j_b _ ↦ hd_dl b j_b)).add
    (HasDerivAt.fun_sum (u := Finset.univ.erase b) fun c hc ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun k_c _ ↦
        hd_ul c k_c (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)))).add
    (HasDerivAt.fun_sum (u := Finset.univ.erase b) fun c _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j_c _ ↦ hd_dl c j_c)
  have hdual := reTrace_ulTotalInterferenceGrad_mul net F T_hat Q_hat b k_b (T_hat b k_b + H)
  rw [add_sub_cancel_left] at hdual
  refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp only [Finset.sum_neg_distrib]; rw [hdual]; ring
  · dsimp only [Pi.add_apply]; exact covGlobalWSR_sub_ul_eq net F (T_line t) Q_hat b k_b

/-- Exact 1D directional derivative of the non-concave DL interference WSR sum along `Q_{j_b} + t H`
equals `-reTrace (dlTotalInterferenceGrad ... * H)`. -/
theorem hasDerivAt_dlInterferenceWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (j_b : Fin (net.D_b b))
    {H : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ} (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦
      let Q' := updateDLCov Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H)
      covGlobalWSR net F T_hat Q' - dlWeightedRate net T_hat Q' b j_b)
      (-reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H)) 0 := by
  let Q_line (t : ℝ) := updateDLCov Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H)
  have hd_ul (c : Fin net.B) (k_c : Fin (net.U_b c)) :
      HasDerivAt (fun t : ℝ ↦ ulWeightedRate net F T_hat (Q_line t) c k_c)
        (-(net.w_ul c k_c * reTrace (ulRateDiffInv net F T_hat Q_hat c k_c *
          (ulInterferenceCov net F T_hat (updateDLCov Q_hat b j_b (Q_hat b j_b + H)) c k_c -
            ulInterferenceCov net F T_hat Q_hat c k_c)))) 0 := by
    have h1 := ulInterferenceCov_updateDLCov_sub net F T_hat Q_hat b j_b (Q_hat b j_b + H) c k_c
    rw [add_sub_cancel_left] at h1; rw [h1]
    refine hasDerivAt_ulWeightedRate_affine net F hT hQ (hF c) k_c (fun _ ↦ T_hat) Q_line
      (ldrChannelPushforward_isHermitian _ hH _ _) (fun _ ↦ rfl) fun t ↦ eq_add_of_sub_eq' ?_
    have ht := ulInterferenceCov_updateDLCov_sub net F T_hat Q_hat b j_b
      (Q_hat b j_b + (t : ℂ) • H) c k_c
    rwa [add_sub_cancel_left, ldrChannelPushforward_smul] at ht
  have hd_dl (c : Fin net.B) (j_c : Fin (net.D_b c))
      (hne : (⟨c, j_c⟩ : Σ c', Fin (net.D_b c')) ≠ ⟨b, j_b⟩) :
      HasDerivAt (fun t : ℝ ↦ dlWeightedRate net T_hat (Q_line t) c j_c)
        (-(net.w_dl c j_c * reTrace (dlRateDiffInv net T_hat Q_hat c j_c *
          (dlInterferenceCov net T_hat (updateDLCov Q_hat b j_b (Q_hat b j_b + H)) c j_c -
            dlInterferenceCov net T_hat Q_hat c j_c)))) 0 := by
    have h1 :=
      dlInterferenceCov_updateDLCov_sub_ne net T_hat Q_hat b j_b (Q_hat b j_b + H) c j_c hne
    rw [add_sub_cancel_left] at h1; rw [h1]
    refine hasDerivAt_dlWeightedRate_affine net hT hQ c j_c (fun _ ↦ T_hat) Q_line
      (ldrChannelPushforward_isHermitian _ hH _ _) (fun t ↦ updateDLCov_ne Q_hat b j_b _ hne)
      fun t ↦ eq_add_of_sub_eq' ?_
    have ht := dlInterferenceCov_updateDLCov_sub_ne net T_hat Q_hat b j_b
      (Q_hat b j_b + (t : ℂ) • H) c j_c hne
    rwa [add_sub_cancel_left, ldrChannelPushforward_smul] at ht
  have hcomb := (((HasDerivAt.fun_sum (u := Finset.univ) fun k_b _ ↦ hd_ul b k_b).add
    (HasDerivAt.fun_sum (u := Finset.univ.erase j_b) fun l_b hl_b ↦
      hd_dl b l_b (fun h ↦ (Finset.ne_of_mem_erase hl_b) (by simpa using h)))).add
    (HasDerivAt.fun_sum (u := Finset.univ.erase b) fun c _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun k_c _ ↦ hd_ul c k_c)).add
    (HasDerivAt.fun_sum (u := Finset.univ.erase b) fun c hc ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j_c _ ↦
        hd_dl c j_c (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)))
  have hdual := reTrace_dlTotalInterferenceGrad_mul net F T_hat Q_hat b j_b (Q_hat b j_b + H)
  rw [add_sub_cancel_left] at hdual
  refine (hcomb.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp only [Finset.sum_neg_distrib]; rw [hdual]; ring
  · dsimp only [Pi.add_apply]; exact covGlobalWSR_sub_dl_eq net F T_hat (Q_line t) b j_b

/-! ### 3. Single-link touching minorizers and unconditional global DC minorizer -/

/-- Single-link UL minorizer around `(T_hat, Q_hat)` as a function of `X = T_{k_b}`, keeping the
direct UL rate with frozen `R_{\overline{k_b}}` (`sigmaUL1`) and linearizing all interfered rates
via `ulTotalInterferenceGrad`. -/
noncomputable def ulSingleLinkMinorizer (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) : ℝ :=
  covGlobalWSR net F T_hat Q_hat - ulWeightedRate net F T_hat Q_hat b k_b +
    net.w_ul b k_b * logReDet (1 + sigmaUL1 net F T_hat Q_hat b k_b * X) -
    reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * (X - T_hat b k_b))

theorem ulSingleLinkMinorizer_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    ulSingleLinkMinorizer net F T_hat Q_hat b k_b X =
      covGlobalWSR net F T_hat Q_hat - ulWeightedRate net F T_hat Q_hat b k_b +
        net.w_ul b k_b * logReDet (1 + sigmaUL1 net F T_hat Q_hat b k_b * X) -
        reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * (X - T_hat b k_b)) := by rfl

private lemma logReDet_direct_eq_sigma {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {R : Matrix n n ℂ} (hR : R.PosDef) (A : Matrix n m ℂ)
    (X : Matrix m m ℂ) :
    logReDet (R⁻¹ * (R + A * X * Aᴴ)) = logReDet (1 + (Aᴴ * R⁻¹ * A) * X) := by
  have h1 : R⁻¹ * (R + A * X * Aᴴ) = 1 + (R⁻¹ * A * X) * Aᴴ := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul R (posDef_isUnit_det hR)]; simp [Matrix.mul_assoc]
  rw [h1, logReDet_def, logReDet_def]; congr 2
  rw [Matrix.det_one_add_mul_comm (R⁻¹ * A * X) Aᴴ]; simp [Matrix.mul_assoc]

private lemma ulLogReDet_eq_sigmaUL1 (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    {b : Fin net.B} (hFb : Function.Injective (F b).mulVec) (k_b : Fin (net.U_b b))
    (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ) :
    logReDet ((ulInterferenceCov net F T_hat Q_hat b k_b)⁻¹ *
      (ulInterferenceCov net F T_hat Q_hat b k_b +
        (F b)ᴴ * (net.H_ul b k_b * X * (net.H_ul b k_b)ᴴ) * F b)) =
      logReDet (1 + sigmaUL1 net F T_hat Q_hat b k_b * X) := by
  have hdir := logReDet_direct_eq_sigma (posDef_ulInterferenceCov net hT hQ hFb k_b)
    ((F b)ᴴ * net.H_ul b k_b) X
  simpa [sigmaUL1_def, conjTranspose_mul, Matrix.mul_assoc] using hdir

private lemma ulRate_tangent_bound (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat T' : ULCovFamily net} {Q_hat Q' : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hT' : ∀ c k, (T' c k).PosSemidef) (hQ' : ∀ c j, (Q' c j).PosSemidef)
    {c : Fin net.B} (hFc : Function.Injective (F c).mulVec) (k_c : Fin (net.U_b c))
    (hsame : T' c k_c = T_hat c k_c) :
    ulWeightedRate net F T_hat Q_hat c k_c -
      net.w_ul c k_c * reTrace (ulRateDiffInv net F T_hat Q_hat c k_c *
        (ulInterferenceCov net F T' Q' c k_c - ulInterferenceCov net F T_hat Q_hat c k_c)) ≤
      ulWeightedRate net F T' Q' c k_c := by
  let S := (F c)ᴴ * (net.H_ul c k_c * T_hat c k_c * (net.H_ul c k_c)ᴴ) * F c
  have hS : S.PosSemidef := ((hT c k_c).mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _
  have hrel := logReDet_rel_tangent_lower_bound (posDef_ulInterferenceCov net hT' hQ' hFc k_c)
    (posDef_ulInterferenceCov net hT hQ hFc k_c) hS
  have h2 : ulInterferenceCov net F T' Q' c k_c + S = ulTotalCov net F T' Q' c := by
    simpa [S, hsame] using ulInterferenceCov_add_signal net F T' Q' c k_c
  rw [ulInterferenceCov_add_signal net F T_hat Q_hat c k_c, h2, ← ulRateDiffInv_def] at hrel
  simpa [mul_sub, ← ulWeightedRate_def] using mul_le_mul_of_nonneg_left hrel (net.w_ul_nonneg c k_c)

private lemma dlRate_tangent_bound (net : MulticellFDNetwork)
    {T_hat T' : ULCovFamily net} {Q_hat Q' : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hT' : ∀ c k, (T' c k).PosSemidef) (hQ' : ∀ c j, (Q' c j).PosSemidef)
    (c : Fin net.B) (j_c : Fin (net.D_b c)) (hsame : Q' c j_c = Q_hat c j_c) :
    dlWeightedRate net T_hat Q_hat c j_c -
      net.w_dl c j_c * reTrace (dlRateDiffInv net T_hat Q_hat c j_c *
        (dlInterferenceCov net T' Q' c j_c - dlInterferenceCov net T_hat Q_hat c j_c)) ≤
      dlWeightedRate net T' Q' c j_c := by
  let S := net.H_dl c j_c * Q_hat c j_c * (net.H_dl c j_c)ᴴ
  have hS : S.PosSemidef := (hQ c j_c).mul_mul_conjTranspose_same _
  have hrel := logReDet_rel_tangent_lower_bound (posDef_dlInterferenceCov net hT' hQ' c j_c)
    (posDef_dlInterferenceCov net hT hQ c j_c) hS
  have h2 : dlInterferenceCov net T' Q' c j_c + S = dlTotalCov net T' Q' c j_c := by
    simpa [S, hsame] using dlInterferenceCov_add_signal net T' Q' c j_c
  rw [dlInterferenceCov_add_signal net T_hat Q_hat c j_c, h2, ← dlRateDiffInv_def] at hrel
  simpa [mul_sub, ← dlWeightedRate_def] using mul_le_mul_of_nonneg_left hrel (net.w_dl_nonneg c j_c)

/-- Touching equality of `ulSingleLinkMinorizer` at the expansion point `X = T_hat b k_b`. -/
theorem ulSingleLinkMinorizer_touching (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    {b : Fin net.B} (hFb : Function.Injective (F b).mulVec) (k_b : Fin (net.U_b b)) :
    ulSingleLinkMinorizer net F T_hat Q_hat b k_b (T_hat b k_b) =
      covGlobalWSR net F T_hat Q_hat := by
  rw [ulSingleLinkMinorizer_def, sub_self, Matrix.mul_zero, reTrace_zero, sub_zero,
    ← ulLogReDet_eq_sigmaUL1 net F hT hQ hFb k_b (T_hat b k_b),
    ulInterferenceCov_add_signal net F T_hat Q_hat b k_b, ← ulWeightedRate_def]; ring

/-- Global minorization theorem for `ulSingleLinkMinorizer` under vanishing active-link self-LDR
(`k_ul b k_b = 0` and `beta_bs b = 0`). -/
theorem ulSingleLinkMinorizer_le_covGlobalWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (hk0 : net.k_ul b k_b = 0) (hb0 : net.beta_bs b = 0)
    {X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ} (hX : X.PosSemidef) :
    ulSingleLinkMinorizer net F T_hat Q_hat b k_b X ≤
      covGlobalWSR net F (updateULCov T_hat b k_b X) Q_hat := by
  have hT' := posSemidef_updateULCov hT b k_b hX
  have hself : ulWeightedRate net F (updateULCov T_hat b k_b X) Q_hat b k_b =
      net.w_ul b k_b * logReDet (1 + sigmaUL1 net F T_hat Q_hat b k_b * X) := by
    rw [ulWeightedRate_def,
      ← ulInterferenceCov_add_signal net F (updateULCov T_hat b k_b X) Q_hat b k_b,
      ulInterferenceCov_updateULCov_self_eq net F T_hat Q_hat b k_b hk0 hb0 X, updateULCov_self,
      ulLogReDet_eq_sigmaUL1 net F hT hQ (hF b) k_b X]
  have hs1 := Finset.sum_le_sum (s := Finset.univ.erase k_b) fun m_b hm_b ↦
    ulRate_tangent_bound net F hT hQ hT' hQ (hF b) m_b
      (updateULCov_ne T_hat b k_b X (fun h ↦ (Finset.ne_of_mem_erase hm_b) (by simpa using h)))
  have hs2 := Finset.sum_le_sum (s := Finset.univ) fun j_b _ ↦
    dlRate_tangent_bound net hT hQ hT' hQ b j_b rfl
  have hs3 := Finset.sum_le_sum (s := Finset.univ.erase b) fun c hc ↦
    Finset.sum_le_sum (s := Finset.univ) fun k_c _ ↦
      ulRate_tangent_bound net F hT hQ hT' hQ (hF c) k_c
        (updateULCov_ne T_hat b k_b X (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)))
  have hs4 := Finset.sum_le_sum (s := Finset.univ.erase b) fun c _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j_c _ ↦
      dlRate_tangent_bound net hT hQ hT' hQ c j_c rfl
  simp only [Finset.sum_sub_distrib] at hs1 hs2 hs3 hs4
  have hsp1 := covGlobalWSR_sub_ul_eq net F T_hat Q_hat b k_b
  have hsp2 := covGlobalWSR_sub_ul_eq net F (updateULCov T_hat b k_b X) Q_hat b k_b
  rw [ulSingleLinkMinorizer_def, reTrace_ulTotalInterferenceGrad_mul net F T_hat Q_hat b k_b X,
    hsp1, ← hself]
  linarith [hs1, hs2, hs3, hs4, hsp2]

/-- Single-link DL minorizer around `(T_hat, Q_hat)` as a function of `X = Q_{j_b}`, keeping the
direct DL rate with frozen `R_{\overline{j_b}}` (`sigmaDL1`) and linearizing all interfered rates
via `dlTotalInterferenceGrad`. -/
noncomputable def dlSingleLinkMinorizer (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) : ℝ :=
  covGlobalWSR net F T_hat Q_hat - dlWeightedRate net T_hat Q_hat b j_b +
    net.w_dl b j_b * logReDet (1 + sigmaDL1 net T_hat Q_hat b j_b * X) -
    reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * (X - Q_hat b j_b))

theorem dlSingleLinkMinorizer_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ) :
    dlSingleLinkMinorizer net F T_hat Q_hat b j_b X =
      covGlobalWSR net F T_hat Q_hat - dlWeightedRate net T_hat Q_hat b j_b +
        net.w_dl b j_b * logReDet (1 + sigmaDL1 net T_hat Q_hat b j_b * X) -
        reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * (X - Q_hat b j_b)) := by rfl

/-- Touching equality of `dlSingleLinkMinorizer` at the expansion point `X = Q_hat b j_b`. -/
theorem dlSingleLinkMinorizer_touching (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    dlSingleLinkMinorizer net F T_hat Q_hat b j_b (Q_hat b j_b) =
      covGlobalWSR net F T_hat Q_hat := by
  rw [dlSingleLinkMinorizer_def, sub_self, Matrix.mul_zero, reTrace_zero, sub_zero]
  have hdir := logReDet_direct_eq_sigma (posDef_dlInterferenceCov net hT hQ b j_b)
    (net.H_dl b j_b) (Q_hat b j_b)
  rw [← sigmaDL1_def, dlInterferenceCov_add_signal net T_hat Q_hat b j_b] at hdir
  rw [← hdir, ← dlWeightedRate_def]; ring

/-- Global minorization theorem for `dlSingleLinkMinorizer` under vanishing active-link self-LDR
(`k_bs b = 0` and `beta_dl b j_b = 0`). -/
theorem dlSingleLinkMinorizer_le_covGlobalWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (hk0 : net.k_bs b = 0) (hb0 : net.beta_dl b j_b = 0)
    {X : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ} (hX : X.PosSemidef) :
    dlSingleLinkMinorizer net F T_hat Q_hat b j_b X ≤
      covGlobalWSR net F T_hat (updateDLCov Q_hat b j_b X) := by
  have hQ' := posSemidef_updateDLCov hQ b j_b hX
  have hself : dlWeightedRate net T_hat (updateDLCov Q_hat b j_b X) b j_b =
      net.w_dl b j_b * logReDet (1 + sigmaDL1 net T_hat Q_hat b j_b * X) := by
    have hdir := logReDet_direct_eq_sigma (posDef_dlInterferenceCov net hT hQ b j_b)
      (net.H_dl b j_b) X
    rw [← sigmaDL1_def] at hdir
    rw [dlWeightedRate_def,
      ← dlInterferenceCov_add_signal net T_hat (updateDLCov Q_hat b j_b X) b j_b,
      dlInterferenceCov_updateDLCov_self_eq net T_hat Q_hat b j_b hk0 hb0 X, updateDLCov_self, hdir]
  have hs1 := Finset.sum_le_sum (s := Finset.univ) fun k_b _ ↦
    ulRate_tangent_bound net F hT hQ hT hQ' (hF b) k_b rfl
  have hs2 := Finset.sum_le_sum (s := Finset.univ.erase j_b) fun l_b hl_b ↦
    dlRate_tangent_bound net hT hQ hT hQ' b l_b
      (updateDLCov_ne Q_hat b j_b X (fun h ↦ (Finset.ne_of_mem_erase hl_b) (by simpa using h)))
  have hs3 := Finset.sum_le_sum (s := Finset.univ.erase b) fun c _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun k_c _ ↦
      ulRate_tangent_bound net F hT hQ hT hQ' (hF c) k_c rfl
  have hs4 := Finset.sum_le_sum (s := Finset.univ.erase b) fun c hc ↦
    Finset.sum_le_sum (s := Finset.univ) fun j_c _ ↦
      dlRate_tangent_bound net hT hQ hT hQ' c j_c
        (updateDLCov_ne Q_hat b j_b X (fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Sigma.fst h)))
  simp only [Finset.sum_sub_distrib] at hs1 hs2 hs3 hs4
  have hsp1 := covGlobalWSR_sub_dl_eq net F T_hat Q_hat b j_b
  have hsp2 := covGlobalWSR_sub_dl_eq net F T_hat (updateDLCov Q_hat b j_b X) b j_b
  rw [dlSingleLinkMinorizer_def, reTrace_dlTotalInterferenceGrad_mul net F T_hat Q_hat b j_b X,
    hsp1, ← hself]
  linarith [hs1, hs2, hs3, hs4, hsp2]

/-- Unconditional joint difference-of-convex (DC) minorizer of `covGlobalWSR` retaining all concave
`logReDet R_u(T, Q)` terms and linearizing `-logReDet R_{\overline{u}}(T, Q)` around
`(T_hat, Q_hat)`. -/
noncomputable def dcGlobalMinorizer (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) : ℝ :=
  ∑ b : Fin net.B,
    ((∑ k : Fin (net.U_b b), net.w_ul b k * (logReDet (ulTotalCov net F T Q b) -
        logReDet (ulInterferenceCov net F T_hat Q_hat b k) -
        reTrace ((ulInterferenceCov net F T_hat Q_hat b k)⁻¹ *
          (ulInterferenceCov net F T Q b k - ulInterferenceCov net F T_hat Q_hat b k)))) +
     (∑ j : Fin (net.D_b b), net.w_dl b j * (logReDet (dlTotalCov net T Q b j) -
        logReDet (dlInterferenceCov net T_hat Q_hat b j) -
        reTrace ((dlInterferenceCov net T_hat Q_hat b j)⁻¹ *
          (dlInterferenceCov net T Q b j - dlInterferenceCov net T_hat Q_hat b j)))))

theorem dcGlobalMinorizer_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) :
    dcGlobalMinorizer net F T_hat Q_hat T Q =
      ∑ b : Fin net.B,
        ((∑ k : Fin (net.U_b b), net.w_ul b k * (logReDet (ulTotalCov net F T Q b) -
            logReDet (ulInterferenceCov net F T_hat Q_hat b k) -
            reTrace ((ulInterferenceCov net F T_hat Q_hat b k)⁻¹ *
              (ulInterferenceCov net F T Q b k - ulInterferenceCov net F T_hat Q_hat b k)))) +
         (∑ j : Fin (net.D_b b), net.w_dl b j * (logReDet (dlTotalCov net T Q b j) -
            logReDet (dlInterferenceCov net T_hat Q_hat b j) -
            reTrace ((dlInterferenceCov net T_hat Q_hat b j)⁻¹ *
              (dlInterferenceCov net T Q b j - dlInterferenceCov net T_hat Q_hat b j))))) := by rfl

/-- Touching equality of `dcGlobalMinorizer` at `(T, Q) = (T_hat, Q_hat)` for all non-negative LDR
parameters. -/
theorem dcGlobalMinorizer_touching (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ b, Function.Injective (F b).mulVec) :
    dcGlobalMinorizer net F T_hat Q_hat T_hat Q_hat = covGlobalWSR net F T_hat Q_hat := by
  rw [dcGlobalMinorizer_def, covGlobalWSR_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cellULWSR_def, cellDLWSR_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [sub_self, Matrix.mul_zero, reTrace_zero, sub_zero, ulWeightedRate_def,
      logReDet_inv_mul_of_posDef (posDef_ulInterferenceCov net hT hQ (hF b) k)
        (posDef_ulTotalCov net hT hQ (hF b))]
  · rw [sub_self, Matrix.mul_zero, reTrace_zero, sub_zero, dlWeightedRate_def,
      logReDet_inv_mul_of_posDef (posDef_dlInterferenceCov net hT hQ b j)
        (posDef_dlTotalCov net hT hQ b j)]

/-- Unconditional simultaneous minorization bound: `dcGlobalMinorizer ≤ covGlobalWSR` for all
positive-semidefinite `(T, Q)` simultaneously and all non-negative LDR parameters. -/
theorem dcGlobalMinorizer_le_covGlobalWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat T : ULCovFamily net} {Q_hat Q : DLCovFamily net}
    (hT_hat : ∀ b k, (T_hat b k).PosSemidef) (hQ_hat : ∀ b j, (Q_hat b j).PosSemidef)
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (hF : ∀ b, Function.Injective (F b).mulVec) :
    dcGlobalMinorizer net F T_hat Q_hat T Q ≤ covGlobalWSR net F T Q := by
  rw [dcGlobalMinorizer_def, covGlobalWSR_def]; refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [cellULWSR_def, cellDLWSR_def]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
  · rw [ulWeightedRate_def, logReDet_inv_mul_of_posDef
      (posDef_ulInterferenceCov net hT hQ (hF b) k) (posDef_ulTotalCov net hT hQ (hF b))]
    refine mul_le_mul_of_nonneg_left ?_ (net.w_ul_nonneg b k)
    linarith [logReDet_le_add_reTrace_inv_mul_sub
      (posDef_ulInterferenceCov net hT_hat hQ_hat (hF b) k)
      (posDef_ulInterferenceCov net hT hQ (hF b) k)]
  · rw [dlWeightedRate_def, logReDet_inv_mul_of_posDef
      (posDef_dlInterferenceCov net hT hQ b j) (posDef_dlTotalCov net hT hQ b j)]
    refine mul_le_mul_of_nonneg_left ?_ (net.w_dl_nonneg b j)
    linarith [logReDet_le_add_reTrace_inv_mul_sub
      (posDef_dlInterferenceCov net hT_hat hQ_hat b j)
      (posDef_dlInterferenceCov net hT hQ b j)]

/-! ### 4. Concrete counterexamples for compiled-source discrepancies -/

private noncomputable abbrev selfLDRCounterexampleNet : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 0, U_b := fun _ ↦ 1, M_b := fun _ ↦ 1, N_b := fun _ ↦ 1,
    M_RF := fun _ ↦ 1, N_RF := fun _ ↦ 1, N_dl := fun _ j ↦ Fin.elim0 j, M_ul := fun _ _ ↦ 1,
    d_dl := fun _ j ↦ Fin.elim0 j, d_ul := fun _ _ ↦ 1, n_phase := fun _ ↦ 1,
    k_ul := fun _ _ ↦ 1, beta_dl := fun _ j ↦ Fin.elim0 j, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ j ↦ Fin.elim0 j,
    w_ul := fun _ _ ↦ 1, w_dl := fun _ j ↦ Fin.elim0 j, p_ul := fun _ _ ↦ 4, p_bs := fun _ ↦ 0,
    H_bs_dl := fun _ j _ ↦ Fin.elim0 j, H_ul_bs := fun _ _ _ ↦ 1,
    H_ci := fun _ j _ _ ↦ Fin.elim0 j, H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ by norm_num, sigma_dl_sq_pos := fun _ j ↦ Fin.elim0 j,
    k_ul_nonneg := fun _ _ ↦ by norm_num, beta_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    k_bs_nonneg := fun _ ↦ by norm_num, beta_bs_nonneg := fun _ ↦ by norm_num,
    w_ul_nonneg := fun _ _ ↦ by norm_num, w_dl_nonneg := fun _ j ↦ Fin.elim0 j,
    p_ul_nonneg := fun _ _ ↦ by norm_num, p_bs_nonneg := fun _ ↦ by norm_num,
    n_phase_pos := fun _ ↦ by norm_num }

/-- Counterexample showing that under positive self-link LDR (`k_ul > 0`), the frozen-`Σ¹`
single-link minorizer `ulSingleLinkMinorizer` strictly exceeds the true `covGlobalWSR` at a
positive-definite transmit covariance `X = 4 • I` (`ln 3 > ln (9/5)`). -/
theorem erratum_selfLDR_minorizer_false :
    ∃ (net : MulticellFDNetwork) (F : CombinerFamily net)
      (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
      (b : Fin net.B) (k_b : Fin (net.U_b b))
      (X : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ),
      (∀ c k, (T_hat c k).PosSemidef) ∧ (∀ c j, (Q_hat c j).PosSemidef) ∧
      (∀ c, Function.Injective (F c).mulVec) ∧ X.PosSemidef ∧ 0 < net.k_ul b k_b ∧
      covGlobalWSR net F (updateULCov T_hat b k_b X) Q_hat <
        ulSingleLinkMinorizer net F T_hat Q_hat b k_b X := by
  let F : CombinerFamily selfLDRCounterexampleNet := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let T_hat : ULCovFamily selfLDRCounterexampleNet := fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q_hat : DLCovFamily selfLDRCounterexampleNet := fun _ j ↦ Fin.elim0 j
  let b : Fin selfLDRCounterexampleNet.B := ⟨0, by decide⟩
  let k_b : Fin (selfLDRCounterexampleNet.U_b b) := ⟨0, by decide⟩
  let X : Matrix (Fin (selfLDRCounterexampleNet.M_ul b k_b))
    (Fin (selfLDRCounterexampleNet.M_ul b k_b)) ℂ := ((4 : ℝ) : ℂ) • 1
  refine ⟨selfLDRCounterexampleNet, F, T_hat, Q_hat, b, k_b, X,
    fun _ _ ↦ Matrix.PosDef.one.posSemidef, fun _ j ↦ Fin.elim0 j,
    fun _ x y hxy ↦ by
      have h1 := Matrix.one_mulVec x; have h2 := Matrix.one_mulVec y
      exact h1.symm.trans (hxy.trans h2),
    Matrix.PosDef.one.posSemidef.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩),
    by change (0 : ℝ) < 1; norm_num, ?_⟩
  have hinv_s (a : ℂ) (ha : a ≠ 0) :
      (a • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = a⁻¹ • 1 :=
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, Matrix.mul_one]
  have hb0 : selfLDRCounterexampleNet.beta_bs b = 0 := rfl
  have hB1 : (Finset.univ : Finset (Fin selfLDRCounterexampleNet.B)) = {b} := by decide
  have hU1 : (Finset.univ : Finset (Fin (selfLDRCounterexampleNet.U_b b))) = {k_b} := by decide
  have hD0 : (Finset.univ : Finset (Fin (selfLDRCounterexampleNet.D_b b))) = ∅ := rfl
  have hRint_hat :
      ulInterferenceCov selfLDRCounterexampleNet F T_hat Q_hat b k_b = (2 : ℂ) • 1 := by
    rw [ulInterferenceCov_eq_of_beta_bs_zero selfLDRCounterexampleNet F T_hat Q_hat hb0 k_b,
      ulAntennaInterferenceCov_def, ulAntennaTotalCov_def, MulticellFDNetwork.H_ul_def]
    simp only [selfLDRCounterexampleNet, F, T_hat, b, k_b, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Fin.sum_univ_one, Complex.ofReal_one, one_smul, add_zero]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hRint_X :
      ulInterferenceCov selfLDRCounterexampleNet F (updateULCov T_hat b k_b X) Q_hat b k_b =
        (5 : ℂ) • 1 := by
    rw [ulInterferenceCov_eq_of_beta_bs_zero selfLDRCounterexampleNet F _ Q_hat hb0 k_b,
      ulAntennaInterferenceCov_def, ulAntennaTotalCov_def, MulticellFDNetwork.H_ul_def,
      updateULCov_self]
    simp only [selfLDRCounterexampleNet, F, T_hat, b, k_b, X, updateULCov, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Fin.sum_univ_one, Complex.ofReal_one, one_smul, add_zero]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hRtot_X : ulTotalCov selfLDRCounterexampleNet F (updateULCov T_hat b k_b X) Q_hat b =
      (9 : ℂ) • 1 := by
    rw [← ulInterferenceCov_add_signal selfLDRCounterexampleNet F
      (updateULCov T_hat b k_b X) Q_hat b k_b, hRint_X, updateULCov_self,
      MulticellFDNetwork.H_ul_def]
    ext i j; fin_cases i; fin_cases j
    simp [selfLDRCounterexampleNet, F, b, k_b, X]; norm_num
  have hwsr_eq (T_v : ULCovFamily selfLDRCounterexampleNet) :
      covGlobalWSR selfLDRCounterexampleNet F T_v Q_hat =
        ulWeightedRate selfLDRCounterexampleNet F T_v Q_hat b k_b := by
    rw [covGlobalWSR_def, hB1, Finset.sum_singleton, cellULWSR_def, cellDLWSR_def, hU1,
      Finset.sum_singleton, hD0, Finset.sum_empty, add_zero]
  have hwsr_X : covGlobalWSR selfLDRCounterexampleNet F (updateULCov T_hat b k_b X) Q_hat =
      Real.log (9 / 5) := by
    rw [hwsr_eq, ulWeightedRate_def, hRint_X, hRtot_X, hinv_s 5 (by norm_num), Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, logReDet_def, Matrix.det_smul, Matrix.det_one,
      mul_one]
    change (1 : ℝ) * Real.log ((((5 : ℂ)⁻¹ * 9) ^ 1).re) = Real.log (9 / 5); norm_num
  have hgrad0 : ulTotalInterferenceGrad selfLDRCounterexampleNet F T_hat Q_hat b k_b = 0 := by
    have he1 : (Finset.univ : Finset (Fin 1)).erase ⟨0, by decide⟩ = ∅ := by decide
    rw [ulTotalInterferenceGrad_def, gradULInCell_def, gradULToInCellDL_def, gradULOutCellUL_def,
      gradULOutCellDL_def, he1, hD0]; simp
  have hmin_X : ulSingleLinkMinorizer selfLDRCounterexampleNet F T_hat Q_hat b k_b X =
      Real.log 3 := by
    rw [ulSingleLinkMinorizer_def, hwsr_eq T_hat, sub_self, zero_add, hgrad0, Matrix.zero_mul,
      reTrace_zero, sub_zero, sigmaUL1_def, hRint_hat, hinv_s 2 (by norm_num)]
    have harg : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        ((selfLDRCounterexampleNet.H_ul b k_b)ᴴ * F b * ((2 : ℂ)⁻¹ • 1) * (F b)ᴴ *
          selfLDRCounterexampleNet.H_ul b k_b) * X = (3 : ℂ) • 1 := by
      rw [MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j
      simp [selfLDRCounterexampleNet, F, b, k_b, X]; norm_num
    rw [harg, logReDet_def, Matrix.det_smul, Matrix.det_one, mul_one]
    change (1 : ℝ) * Real.log (((3 : ℂ) ^ 1).re) = Real.log 3; norm_num
  rw [hwsr_X, hmin_X]; exact Real.log_lt_log (by norm_num) (by norm_num)

private noncomputable abbrev tableIIRow6Net : MulticellFDNetwork :=
  { B := 1, D_b := fun _ ↦ 2, U_b := fun _ ↦ 0, M_b := fun _ ↦ 2, N_b := fun _ ↦ 1,
    M_RF := fun _ ↦ 2, N_RF := fun _ ↦ 1, N_dl := fun _ _ ↦ 2, M_ul := fun _ k ↦ Fin.elim0 k,
    d_dl := fun _ _ ↦ 2, d_ul := fun _ k ↦ Fin.elim0 k, n_phase := fun _ ↦ 1,
    k_ul := fun _ k ↦ Fin.elim0 k, beta_dl := fun _ _ ↦ 0, k_bs := fun _ ↦ 0,
    beta_bs := fun _ ↦ 0, sigma_bs_sq := fun _ ↦ 1, sigma_dl_sq := fun _ _ ↦ 1,
    w_ul := fun _ k ↦ Fin.elim0 k, w_dl := fun _ _ ↦ 1, p_ul := fun _ k ↦ Fin.elim0 k,
    p_bs := fun _ ↦ 4,
    H_bs_dl := fun _ _ _ ↦ Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 1 then (1 : ℂ) else 0,
    H_ul_bs := fun _ _ k ↦ Fin.elim0 k, H_ci := fun _ _ _ k ↦ Fin.elim0 k,
    H_bs_bs := fun _ _ ↦ 0,
    sigma_bs_sq_pos := fun _ ↦ by norm_num, sigma_dl_sq_pos := fun _ _ ↦ by norm_num,
    k_ul_nonneg := fun _ k ↦ Fin.elim0 k, beta_dl_nonneg := fun _ _ ↦ by norm_num,
    k_bs_nonneg := fun _ ↦ by norm_num, beta_bs_nonneg := fun _ ↦ by norm_num,
    w_ul_nonneg := fun _ k ↦ Fin.elim0 k, w_dl_nonneg := fun _ _ ↦ by norm_num,
    p_ul_nonneg := fun _ k ↦ Fin.elim0 k, p_bs_nonneg := fun _ ↦ by norm_num,
    n_phase_pos := fun _ ↦ by norm_num }

/-- Counterexample showing that the literal printed in-cell DL gradient expression
`H_{l_b}ᴴ (R_{\overline{l_b}}⁻¹ - R_{l_b}⁻¹ + β_{l_b} diag(...)) H_{l_b}ᴴ` (with conjugate
transpose on the rightmost factor, well-typed on square channels) yields a strictly different
directional trace sensitivity than the exact partial derivative `gradDLInCellDL`. -/
theorem erratum_tableII_row6_literal_mismatch :
    ∃ (net : MulticellFDNetwork) (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
      (b : Fin net.B) (j_b : Fin (net.D_b b))
      (hsq : ∀ l : Fin (net.D_b b), net.N_dl b l = net.M_b b)
      (ΔQ : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ),
      (∀ c k, (T_hat c k).PosSemidef) ∧ (∀ c j, (Q_hat c j).PosSemidef) ∧ ΔQ.IsHermitian ∧
      let literalRow6 : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
        ∑ l_b ∈ Finset.univ.erase j_b,
          let H : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
            Matrix.reindex (finCongr (hsq l_b)) (Equiv.refl _) (net.H_dl b l_b)
          let Δ : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
            Matrix.reindex (finCongr (hsq l_b)) (finCongr (hsq l_b))
              (dlRateDiffInv net T_hat Q_hat b l_b)
          (net.w_dl b l_b : ℂ) •
            (Hᴴ * (Δ + (net.beta_dl b l_b : ℂ) • Matrix.diagonal Δ.diag) * Hᴴ +
              (net.k_bs b : ℂ) • Matrix.diagonal (Hᴴ * Δ * H).diag)
      reTrace (literalRow6 * ΔQ) ≠ reTrace (gradDLInCellDL net T_hat Q_hat b j_b * ΔQ) := by
  let T_hat : ULCovFamily tableIIRow6Net := fun _ k ↦ Fin.elim0 k
  let Q_hat : DLCovFamily tableIIRow6Net := fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let b : Fin tableIIRow6Net.B := ⟨0, by decide⟩
  let j_b : Fin (tableIIRow6Net.D_b b) := ⟨0, by decide⟩
  let l₁ : Fin (tableIIRow6Net.D_b b) := ⟨1, by decide⟩
  let hsq : ∀ l : Fin (tableIIRow6Net.D_b b), tableIIRow6Net.N_dl b l = tableIIRow6Net.M_b b :=
    fun _ ↦ rfl
  let ΔQ : Matrix (Fin (tableIIRow6Net.M_b b)) (Fin (tableIIRow6Net.M_b b)) ℂ := 1
  refine ⟨tableIIRow6Net, T_hat, Q_hat, b, j_b, hsq, ΔQ,
    fun _ k ↦ Fin.elim0 k, fun _ _ ↦ Matrix.PosDef.one.posSemidef, Matrix.isHermitian_one, ?_⟩
  dsimp only; intro heq
  have herase : (Finset.univ : Finset (Fin (tableIIRow6Net.D_b b))).erase j_b = {l₁} := by decide
  have hRtot : dlTotalCov tableIIRow6Net T_hat Q_hat b l₁ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (3 : ℂ) else 1) := by
    rw [dlTotalCov_def]
    simp only [tableIIRow6Net, Q_hat, b, l₁, Fin.sum_univ_one, Fin.sum_univ_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, add_zero, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRint : dlInterferenceCov tableIIRow6Net T_hat Q_hat b l₁ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (2 : ℂ) else 1) := by
    rw [dlInterferenceCov_def, hRtot, MulticellFDNetwork.H_dl_def]
    simp only [tableIIRow6Net, Q_hat, b, l₁, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinv_d (a : ℂ) (ha : a ≠ 0) :
      (Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then a else 1))⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then a⁻¹ else 1) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply, ha]
  have hdiff : dlRateDiffInv tableIIRow6Net T_hat Q_hat b l₁ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 0 then (1 / 6 : ℂ) else 0) := by
    rw [dlRateDiffInv_def, hRint, hRtot, hinv_d 2 (by norm_num), hinv_d 3 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hlit0 : reTrace ((∑ l_b ∈ Finset.univ.erase j_b,
      let H : Matrix (Fin (tableIIRow6Net.M_b b)) (Fin (tableIIRow6Net.M_b b)) ℂ :=
        Matrix.reindex (finCongr (hsq l_b)) (Equiv.refl _) (tableIIRow6Net.H_dl b l_b)
      let Δ : Matrix (Fin (tableIIRow6Net.M_b b)) (Fin (tableIIRow6Net.M_b b)) ℂ :=
        Matrix.reindex (finCongr (hsq l_b)) (finCongr (hsq l_b))
          (dlRateDiffInv tableIIRow6Net T_hat Q_hat b l_b)
      (tableIIRow6Net.w_dl b l_b : ℂ) •
        (Hᴴ * (Δ + (tableIIRow6Net.beta_dl b l_b : ℂ) • Matrix.diagonal Δ.diag) * Hᴴ +
          (tableIIRow6Net.k_bs b : ℂ) • Matrix.diagonal (Hᴴ * Δ * H).diag)) * ΔQ) = 0 := by
    rw [herase, Finset.sum_singleton]
    have hm : (let H : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.reindex (Equiv.refl _) (Equiv.refl _) (tableIIRow6Net.H_dl b l₁)
        let Δ : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.reindex (Equiv.refl _) (Equiv.refl _)
            (dlRateDiffInv tableIIRow6Net T_hat Q_hat b l₁)
        (tableIIRow6Net.w_dl b l₁ : ℂ) •
          (Hᴴ * (Δ + (tableIIRow6Net.beta_dl b l₁ : ℂ) • Matrix.diagonal Δ.diag) * Hᴴ +
            (tableIIRow6Net.k_bs b : ℂ) • Matrix.diagonal (Hᴴ * Δ * H).diag)) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      dsimp only; rw [hdiff, MulticellFDNetwork.H_dl_def]
      simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
        Matrix.submatrix_id_id, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
        add_zero, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply]
    exact (congr_arg reTrace hm).trans reTrace_zero
  have htrue : reTrace (gradDLInCellDL tableIIRow6Net T_hat Q_hat b j_b * ΔQ) = 1 / 6 := by
    have hm : gradDLInCellDL tableIIRow6Net T_hat Q_hat b j_b * ΔQ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i.1 = 1 then (1 / 6 : ℂ) else 0) := by
      rw [gradDLInCellDL_def, herase, Finset.sum_singleton, ldrChannelPullback_def, hdiff,
        MulticellFDNetwork.H_dl_def]
      simp only [tableIIRow6Net, b, l₁, ΔQ, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, add_zero, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [hm, reTrace_def, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  rw [hlit0, htrue] at heq; norm_num at heq

end Papers.arxiv_2112_02335
