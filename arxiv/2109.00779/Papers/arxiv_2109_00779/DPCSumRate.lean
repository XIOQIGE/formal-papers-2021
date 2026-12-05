module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00779.DPCSINRDuality
public import Papers.arxiv_2109_00779.DPCSINRBalancing
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dirty Paper Coding Sum-Rate Maximization and Downlink–Uplink Duality

Formalizes Section 5.1 (`\label{sec-5}`: `\label{subsub: MAC}`, `\label{susub: opt for MAC}`,
`\label{subsub: duality}`, `\label{subsub: downlink}`) and the Theorem 1 KKT system
`\eqref{eq-kkt-yd}` of Xiang Liu, Tianyao Huang, and Yimin Liu, *Transmit Design for Joint MIMO
Radar and Multiuser Communications with Transmit Covariance Constraint* (`arXiv:2109.00779v1`),
under standard Lean axioms.

## Main declarations

* **DPC sum-rate & dual MAC (`\label{sec-5}`, `\label{subsub: MAC}`)**: `dpcSumRatePrimalOpt`,
  `dpcSumRatePrimalOpt_eq_sSup_dpcReformFeasible`, `dpcSumRatePrimalOpt_effectiveChannelCov_eq`,
  `macSINR`, `macMMSEFilter`, `macMMSESINR`, `macSINR_macMMSEFilter_eq`, `macSINR_le_macMMSESINR`.
* **Telescoping identity & saddle-point objective (`\label{susub: opt for MAC}`)**: `macRateObj`,
  `sumRate_macMMSESINR_eq_macRateObj`, `concaveOn_macRateObj_right`, `convexOn_macRateObj_left`,
  `erratum_sec5_g_convex_concave_counterexample`.
* **Downlink–uplink duality & recovery (`\label{subsub: duality}`, `\label{subsub: downlink}`)**:
  `exists_forwardMacTargetDual`, `forall_dpcDualStep_sum_le_one_iff_exists_macMMSESINR`,
  `achievable_gbc_iff_achievable_mac`, `dpcSumRateRecoverScalars`, `dpcSumRateRecoverFu`,
  `dpcSINR_mul_dpcSumRateRecoverFu_eq`, `dpcSumRateKKT`, `recover_from_dpcSumRateKKT`.

## Source correspondence

Corresponds to `document.tex` (`arXiv:2109.00779v1`), Section 5.1
(`\label{sec-5}`, `\eqref{eq-max-dpc_sumrate}`–`\eqref{eq-sinr-ul}`, lines 850–1072) and Appendix
F (`\eqref{eq-kkt-yd}`).

## Formalization notes

* **Section 5.1.2 (`\label{susub: opt for MAC}`, line 943 of `document.tex` in
  `arXiv:2109.00779v1`)**: The text states that
  $g(\bm{Y}, \bm{d}) = \log|\bm{Y} + \sum_{k=1}^K d_k \bm{u}_k \bm{u}_k^H| - \log|\bm{Y}|$ in
  `\eqref{eq-weighted-rate-dual}` *"is convex in $\bm{d}$ and is concave in $\bm{Y}$"*, swapping
  the variables of $\min_{\bm{Y}} \max_{\bm{d}} g(\bm{Y}, \bm{d})$. In fact, $g(\bm{Y}, \bm{d})$
  is **concave** in $\bm{d}$ on $\{\bm{d} \ge 0\}$ for $\bm{Y} \succ 0$
  (`concaveOn_macRateObj_right`) and **convex** in $\bm{Y}$ on $\{\bm{Y} \succ 0\}$ for
  $\bm{d} \ge 0$ (`convexOn_macRateObj_left`), as witnessed by
  `erratum_sec5_g_convex_concave_counterexample`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### Private Helpers -/

section Helpers

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_star_dotProduct_comm {r : ℕ} (u f : Fin r → ℂ) :
    ‖star u ⬝ᵥ f‖ = ‖star f ⬝ᵥ u‖ := by
  rw [show star u ⬝ᵥ f = star (star f ⬝ᵥ u) by simp [dotProduct, mul_comm], norm_star]

private lemma re_star_dotProduct_self {r : ℕ} (x : Fin r → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin r, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_star_mul_self (x i)

private lemma mulVec_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ f = (star u ⬝ᵥ f) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_mulVec_star {p q r t : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin r) (Fin t) ℂ) (u : Fin q → ℂ) (v : Fin t → ℂ) :
    Matrix.vecMulVec (A *ᵥ u) (star (B *ᵥ v)) = A * Matrix.vecMulVec u (star v) * Bᴴ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]

private lemma re_dotProduct_smul_vecMulVec {r : ℕ} (c : ℝ) (u f : Fin r → ℂ) :
    (star f ⬝ᵥ ((c • Matrix.vecMulVec u (star u)) *ᵥ f)).re = c * ‖star u ⬝ᵥ f‖ ^ 2 := by
  have h1 : star f ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ f) =
      star (star u ⬝ᵥ f) * (star u ⬝ᵥ f) := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1; simp [dotProduct, mul_comm]
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, h1, re_star_mul_self]

private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ ?_
  have h1 := re_dotProduct_smul_vecMulVec 1 v x; simp only [one_smul, one_mul] at h1
  exact Complex.nonneg_iff.mpr
    ⟨h1 ▸ sq_nonneg _, ((isHermitian_vecMulVec_self v).im_star_dotProduct_mulVec_self x).symm⟩

private lemma posSemidef_sum_rankOne {r : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin r → ℂ)
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i • Matrix.vecMulVec (v i) (star (v i))).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i hi ↦ (posSemidef_vecMulVec_self (v i)).smul (hc i hi)

private lemma im_dotProduct_inv_mulVec_eq_zero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.PosDef) (u : Fin r → ℂ) : (star u ⬝ᵥ (M⁻¹ *ᵥ u)).im = 0 := by
  simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self u

private lemma norm_sq_dotProduct_inv_mulVec {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.PosDef) (u : Fin r → ℂ) :
    ‖star u ⬝ᵥ (M⁻¹ *ᵥ u)‖ ^ 2 = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) ^ 2 := by
  rw [(Complex.ext rfl (im_dotProduct_inv_mulVec_eq_zero hM u) :
    star u ⬝ᵥ (M⁻¹ *ᵥ u) = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℂ)), Complex.norm_real,
    Real.norm_eq_abs, ← RCLike.re_to_complex,
    abs_of_nonneg (hM.inv.posSemidef.re_dotProduct_nonneg u), Complex.ofReal_re]

private lemma dotProduct_norm_sq_le {r : ℕ} (u v : Fin r → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self]
  have hpow := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le Finset.univ fun i ↦ star u i * v i) 2
  simp_rw [norm_mul, Pi.star_apply, norm_star] at hpow
  exact hpow.trans (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))

private lemma posDef_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]; exact hY.add_posSemidef (posSemidef_sum_rankOne _ u fun i _ ↦ hd i)

private lemma posDef_sub_rankOne_iff {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    {u : Fin r → ℂ} (hu : u ≠ 0) (c : ℝ) :
    (M - c • Matrix.vecMulVec u (star u)).PosSemidef ↔ c * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re ≤ 1 := by
  have hquad_pos : 0 < (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re := hM.inv.re_dotProduct_pos hu
  let S := TauCeti.MongeAmpere.posDefInvSqrt hM
  have hSherm : Sᴴ = S := (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hM).eq
  let _ : Invertible S := (TauCeti.MongeAmpere.isUnit_posDefInvSqrt hM).invertible
  let w : Fin r → ℂ := S *ᵥ u
  have hw_sq : (star w ⬝ᵥ w).re = (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re := by
    congr 1; simp only [w, Matrix.star_mulVec, hSherm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]; rw [TauCeti.MongeAmpere.posDefInvSqrt_sq hM]
  have hconj : S * (M - c • Matrix.vecMulVec u (star u)) * S =
      1 - c • Matrix.vecMulVec w (star w) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, TauCeti.MongeAmpere.posDefInvSqrt_mul_self_mul hM,
      Matrix.mul_smul, Matrix.smul_mul]; nth_rw 2 [← hSherm]; rw [← vecMulVec_mulVec_star]
  have hherm : (1 - c • Matrix.vecMulVec w (star w)).IsHermitian :=
    Matrix.isHermitian_one.sub ((isHermitian_vecMulVec_self w).smul (by simp [IsSelfAdjoint]))
  have hquad (y : Fin r → ℂ) : (star y ⬝ᵥ ((1 - c • Matrix.vecMulVec w (star w)) *ᵥ y)).re =
        (star y ⬝ᵥ y).re - c * ‖star w ⬝ᵥ y‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      re_dotProduct_smul_vecMulVec]
  constructor
  · intro hpsd
    have h2 := (by rw [← hconj]; nth_rw 1 [← hSherm]; exact hpsd.conjTranspose_mul_mul_same S :
      (1 - c • Matrix.vecMulVec w (star w)).PosSemidef).re_dotProduct_nonneg w
    have him : (star w ⬝ᵥ w).im = 0 := by
      simpa using (Matrix.isHermitian_one (n := Fin r) (α := ℂ)).im_star_dotProduct_mulVec_self w
    have hww_norm : ‖star w ⬝ᵥ w‖ = (star w ⬝ᵥ w).re := by
      rw [(Complex.ext rfl him : star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ)), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hw_sq ▸ hquad_pos.le), Complex.ofReal_re]
    rw [RCLike.re_to_complex, hquad, hww_norm, sq, hw_sq] at h2; nlinarith [hquad_pos]
  · intro hle
    have hpsd' : (1 - c • Matrix.vecMulVec w (star w)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_
      rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self y).symm⟩
      rw [hquad]; have hcs := dotProduct_norm_sq_le w y; rw [hw_sq] at hcs
      have hy_nn : 0 ≤ (star y ⬝ᵥ y).re := by
        rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases le_or_gt c 0 with hc0 | hc0
      · linarith [mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg ‖star w ⬝ᵥ y‖)]
      · nlinarith [mul_le_mul_of_nonneg_left hcs hc0.le]
    rw [show M - c • Matrix.vecMulVec u (star u) =
        (S⁻¹)ᴴ * (1 - c • Matrix.vecMulVec w (star w)) * S⁻¹ by
      rw [Matrix.conjTranspose_nonsing_inv, hSherm, ← hconj, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_inv_of_invertible, Matrix.mul_one]]
    exact hpsd'.conjTranspose_mul_mul_same S⁻¹

private lemma det_add_smul_vecMulVec_star {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    (u : Fin r → ℂ) (c : ℝ) : (M + c • Matrix.vecMulVec u (star u)).det =
      M.det * (1 + (c : ℂ) * (star u ⬝ᵥ (M⁻¹ *ᵥ u))) := by
  let _ : Invertible M := hM.isUnit.invertible
  let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℂ) := invertibleOne
  have hinvM : ⅟M = M⁻¹ := (Matrix.inv_eq_right_inv (mul_invOf_self M)).symm
  let B := Matrix.replicateCol (Fin 1) u
  let C := -((c : ℂ) • Matrix.replicateRow (Fin 1) (star u))
  have h1 : (Matrix.fromBlocks M B C 1).det = (M + c • Matrix.vecMulVec u (star u)).det := by
    rw [Matrix.det_fromBlocks₂₂ M B C 1, Matrix.det_one, one_mul]; congr 1; ext i j
    simp [B, C, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.real_smul, sub_eq_add_neg]
  rw [← h1, Matrix.det_fromBlocks₁₁ M B C 1, Matrix.det_fin_one, hinvM]; congr 1
  simp only [C, B, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.mulVec,
    dotProduct, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)

private lemma userVec_norm_sq_eq_re {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (k : Fin K) :
    ∑ j : Fin D.r, ‖D.userVec k j‖ ^ 2 = (R_h k k).re := by
  have hgram := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ (M k k).re)
    D.userMatrix_mul_conjTranspose_self
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hgram
  rw [← hgram]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.userVec_def, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma dotProduct_userVec_col_eq {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (F_u : Matrix (Fin D.r) (Fin K) ℂ) (k i : Fin K) :
    star (D.userVec k) ⬝ᵥ (fun j ↦ F_u j i) = (D.userMatrix * F_u) k i := by
  simp only [dotProduct, Pi.star_apply, D.userVec_def, star_star, Matrix.mul_apply]

private lemma contDiffAt_affine_entry {r : ℕ} (A H : Matrix (Fin r) (Fin r) ℂ) (t₀ : ℝ)
    (i j : Fin r) : ContDiffAt ℝ 2 (fun t : ℝ ↦ (A + t • H) i j) t₀ := by
  rw [show (fun t : ℝ ↦ (A + t • H) i j) = fun t : ℝ ↦ A i j + Complex.ofRealCLM t * H i j by
    ext t; simp [Complex.real_smul]]
  exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const)

private lemma deriv_affine_mat {r : ℕ} (A H : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    Matrix.of (fun i j ↦ deriv (fun s : ℝ ↦ (A + s • H) i j) t) = H := by
  ext i j; simp only [Matrix.of_apply]
  rw [show (fun s : ℝ ↦ (A + s • H) i j) = fun s : ℝ ↦ A i j + Complex.ofRealCLM s * H i j by
    ext s; simp [Complex.real_smul]]
  exact (by simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (H i j)).const_add (A i j) :
    HasDerivAt (fun s : ℝ ↦ A i j + Complex.ofRealCLM s * H i j) (H i j) t).deriv

private lemma deriv2_affine_mat {r : ℕ} (A H : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    Matrix.of (fun i j ↦ deriv (deriv (fun s : ℝ ↦ (A + s • H) i j)) t) = 0 := by
  ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [show deriv (fun s : ℝ ↦ (A + s • H) i j) = fun _ ↦ H i j from
    funext fun s ↦ congrFun (congrFun (deriv_affine_mat A H s) i) j, deriv_const]

private lemma contDiffAt_log_det_re_affine {r : ℕ} {A H : Matrix (Fin r) (Fin r) ℂ}
    {t₀ : ℝ} (hpos : (A + t₀ • H).PosDef) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (A + t • H).det.re) t₀ := by
  have hdet : ContDiffAt ℝ 2 (fun t : ℝ ↦ (A + t • H).det) t₀ := by
    have hcomp := ((TauCeti.MongeAmpere.contDiff_det (n := r)).of_le (by simp)).contDiffAt.comp t₀
      (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ contDiffAt_affine_entry A H t₀ i j)
    rwa [show ((fun X : Fin r → Fin r → ℂ ↦ (Matrix.of X).det) ∘
        fun t : ℝ ↦ fun i j ↦ (A + t • H) i j) = fun t : ℝ ↦ (A + t • H).det by
      ext t; rfl] at hcomp
  exact (Complex.reCLM.contDiff.contDiffAt.comp t₀ hdet).log
    (TauCeti.MongeAmpere.det_re_pos_of_posDef hpos).ne'

private lemma re_trace_psd_mul_hermitian_mul_psd_mul_hermitian_nonneg {r : ℕ}
    {P Q H : Matrix (Fin r) (Fin r) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hH : H.IsHermitian) : 0 ≤ ((P * H * Q * H).trace).re := by
  let SP := CFC.sqrt P; let SQ := CFC.sqrt Q; let W := SP * H * SQ
  have hSP_herm : SPᴴ = SP := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hSQ_herm : SQᴴ = SQ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq
  have htr : (P * H * Q * H).trace = (W * Wᴴ).trace := by
    rw [show Wᴴ = SQ * H * SP by
      simp only [W, Matrix.conjTranspose_mul, hSP_herm, hSQ_herm, hH.eq, Matrix.mul_assoc],
      ← CFC.sqrt_mul_sqrt_self P hP.nonneg, ← CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    simpa only [W, Matrix.mul_assoc] using Matrix.trace_mul_comm SP (SP * H * SQ * SQ * H)
  rw [htr, Matrix.trace, Complex.re_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ ↦ by rw [mul_comm (W i j), re_star_mul_self]; exact sq_nonneg _

private lemma re_trace_inv_hermitian_sq_mono {r : ℕ} {A B H : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hab : A ≤ B) (hH : H.IsHermitian) :
    ((A * H * A * H).trace).re ≤ ((B * H * B * H).trace).re := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have hdiff : (B * H * B * H).trace - (A * H * A * H).trace =
      ((B - A) * H * B * H).trace + ((B - A) * H * A * H).trace := by
    have hcomm : (A * H * (B - A) * H).trace = ((B - A) * H * A * H).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * H) ((B - A) * H)
    rw [← Matrix.trace_sub, show B * H * B * H - A * H * A * H =
        (B - A) * H * B * H + A * H * (B - A) * H by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel, Matrix.trace_add, hcomm]
  have hre := congrArg Complex.re hdiff; rw [Complex.sub_re, Complex.add_re] at hre
  linarith [re_trace_psd_mul_hermitian_mul_psd_mul_hermitian_nonneg hBA hB hH,
    re_trace_psd_mul_hermitian_mul_psd_mul_hermitian_nonneg hBA hA hH]

private def macPrefixMat {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (m : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Y + ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < m),
    d i • Matrix.vecMulVec (u i) (star (u i))

private lemma posDef_macPrefixMat {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (m : ℕ) : (macPrefixMat u Y d m).PosDef :=
  hY.add_posSemidef (posSemidef_sum_rankOne _ u fun i _ ↦ hd i)

private lemma macPrefixMat_eq_step {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (k : Fin K) :
    macPrefixMat u Y d k = dpcDualMatrixStep u Y d k := by
  rw [macPrefixMat, dpcDualMatrixStep_def]; congr 2

private lemma macPrefixMat_succ {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (n : ℕ) (hn : n < K) :
    macPrefixMat u Y d (n + 1) =
      macPrefixMat u Y d n + d ⟨n, hn⟩ • Matrix.vecMulVec (u ⟨n, hn⟩) (star (u ⟨n, hn⟩)) := by
  let k : Fin K := ⟨n, hn⟩
  have hfilt : Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < n + 1) =
      insert k (Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, k]; omega
  simp only [macPrefixMat, hfilt,
    Finset.sum_insert (by simp [k] : k ∉ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < n))]
  dsimp [k]; abel

private lemma sum_Ico_sub_inv {r : ℕ} (M : ℕ → Matrix (Fin r) (Fin r) ℂ) {m K : ℕ}
    (hm : m ≤ K) : ∑ n ∈ Finset.Ico m K, ((M n)⁻¹ - (M (n + 1))⁻¹) = (M m)⁻¹ - (M K)⁻¹ := by
  induction hm with
  | refl => simp
  | @step k hk ih => rw [Nat.succ_eq_add_one, Finset.sum_Ico_succ_top hk, ih]; abel

end Helpers

/-! ### 1. DPC Sum-Rate Maximization and Dual Uplink MAC Model -/

section SumRateAndMAC

/-- Optimal value of the reformulated DPC sum-rate maximization problem. -/
def dpcSumRatePrimalOpt {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ F γ, dpcReformPosFeasible R_h F γ ∧ sumRate γ = v}

/-- Definitional expansion of `dpcSumRatePrimalOpt`. -/
theorem dpcSumRatePrimalOpt_def {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) :
    dpcSumRatePrimalOpt R_h =
      sSup {v : ℝ | ∃ F γ, dpcReformPosFeasible R_h F γ ∧ sumRate γ = v} := by
  rw [dpcSumRatePrimalOpt]

private lemma tbfFFConstraint_row_norm_sq_le {K : ℕ} {R_h G : Matrix (Fin K) (Fin K) ℂ}
    (hG : tbfFFConstraint R_h G) (k : Fin K) : ∑ i : Fin K, ‖G k i‖ ^ 2 ≤ (R_h k k).re := by
  have hdiag : 0 ≤ ((R_h - G * Gᴴ) k k).re :=
    (RCLike.nonneg_iff.mp (((tbfFFConstraint_iff R_h G).mp hG).diag_nonneg (i := k))).1
  rw [Matrix.sub_apply, Complex.sub_re] at hdiag
  have hmul : ((G * Gᴴ) k k).re = ∑ i : Fin K, ‖G k i‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (G k i), re_star_mul_self]
  linarith

private lemma posSemidef_sub_masked_mul_conjTranspose {K : ℕ}
    (G : Matrix (Fin K) (Fin K) ℂ) (p : Fin K → Prop) [DecidablePred p] :
    (G * Gᴴ - (Matrix.of fun j i ↦ if p i then G j i else 0) *
      (Matrix.of fun j i ↦ if p i then G j i else 0)ᴴ).PosSemidef := by
  rw [show G * Gᴴ - (Matrix.of fun j i ↦ if p i then G j i else 0) *
      (Matrix.of fun j i ↦ if p i then G j i else 0)ᴴ =
      (Matrix.of fun j i ↦ if p i then 0 else G j i) *
        (Matrix.of fun j i ↦ if p i then 0 else G j i)ᴴ by
    ext a b; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : p i <;> simp [hi]]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private lemma sumRate_bddAbove_of_dpcReformFeasible {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} :
    BddAbove {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v} := by
  refine ⟨∑ k : Fin K, Real.log (1 + max ((R_h k k).re) 0), ?_⟩
  rintro v ⟨F, γ, hfeas, rfl⟩
  rw [dpcReformFeasible_iff_le_dpcSINR] at hfeas; rcases hfeas with ⟨hFF, hγ⟩; rw [sumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ Real.log_le_log (by linarith [(hγ k).1]) ?_
  have hFkk : ‖F k k‖ ^ 2 ≤ (R_h k k).re :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖F k i‖) (Finset.mem_univ k)).trans
      (tbfFFConstraint_row_norm_sq_le hFF k)
  have hsinr_le : dpcSINR F k ≤ ‖F k k‖ ^ 2 := by
    rw [dpcSINR_def]; exact div_le_self (sq_nonneg _)
      (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.filter (k < ·)) ↦
        sq_nonneg ‖F k i‖])
  linarith [(hγ k).2, le_max_left (R_h k k).re 0]

/-- Equality between the strictly positive DPC sum-rate supremum `dpcSumRatePrimalOpt` and the
nonnegative-slack DPC sum-rate supremum when `R_h` is positive semidefinite with nonzero diagonal
entries (or `K = 0`). -/
theorem dpcSumRatePrimalOpt_eq_sSup_dpcReformFeasible {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0) : dpcSumRatePrimalOpt R_h =
      sSup {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v} := by
  classical
  rw [dpcSumRatePrimalOpt_def]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine congrArg sSup (Set.ext fun v ↦ ?_)
    simp [dpcReformPosFeasible_def, dpcReformFeasible_def]
  · obtain ⟨FStar, γStar, hγStar_pos, hStar_feas, -, -⟩ :=
      exists_isGreatest_dpcBalancing hK hR_h hdiag
    have hStar_feas' :=
      (dpcReformPosFeasible_iff_le_dpcSINR R_h FStar (fun _ ↦ γStar)).mp hStar_feas
    let S_pos := {v : ℝ | ∃ F γ, dpcReformPosFeasible R_h F γ ∧ sumRate γ = v}
    have hne_pos : S_pos.Nonempty := ⟨sumRate _, FStar, fun _ ↦ γStar, hStar_feas, rfl⟩
    have hsub : S_pos ⊆ {v : ℝ | ∃ F γ, dpcReformFeasible R_h F γ ∧ sumRate γ = v} :=
      fun _ ⟨F, γ, hf, hv⟩ ↦ by
        rw [dpcReformPosFeasible_iff_le_dpcSINR] at hf
        exact ⟨F, γ, (dpcReformFeasible_iff_le_dpcSINR R_h F γ).mpr
          ⟨hf.1, fun k ↦ ⟨(hf.2 k).1.le, (hf.2 k).2⟩⟩, hv⟩
    have hbdd_pos : BddAbove S_pos := sumRate_bddAbove_of_dpcReformFeasible.mono hsub
    refine le_antisymm (csSup_le_csSup sumRate_bddAbove_of_dpcReformFeasible hne_pos hsub)
      (csSup_le (hne_pos.mono hsub) ?_)
    rintro u ⟨F, γ, hfeas, rfl⟩
    rw [dpcReformFeasible_iff_le_dpcSINR] at hfeas; rcases hfeas with ⟨hFF, hγ⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ck : Fin K → ℝ := fun k ↦ max ((R_h k k).re) 0 + 1
    have hck_ge1 (k : Fin K) : 1 ≤ ck k := by dsimp [ck]; linarith [le_max_right ((R_h k k).re) 0]
    let B : ℝ := 1 + ∑ k : Fin K, (ck k + 1)
    have hB_ge (k : Fin K) : ck k + 1 ≤ B := by
      have h1 := Finset.single_le_sum (f := fun j ↦ ck j + 1)
        (fun j _ ↦ by linarith [hck_ge1 j]) (Finset.mem_univ k)
      dsimp [B]; linarith
    have hB_pos : (2 : ℝ) < B := by
      have h1 := Finset.single_le_sum (f := fun j ↦ ck j + 1)
        (fun j _ ↦ by linarith [hck_ge1 j]) (Finset.mem_univ ⟨0, hK⟩)
      dsimp [B]; linarith [hck_ge1 ⟨0, hK⟩]
    let C : ℝ := ∑ k : Fin K, B * γ k
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith) (hγ k).1
    let δ : ℝ := min (1 / (2 * B)) (ε / (C + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (by linarith))
    have hδB_le : δ * B ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans
        (by field_simp [(by linarith : (0 : ℝ) < B).ne']; rfl)
    have hδ_lt_one : δ < 1 := by nlinarith
    let F_new : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun j i ↦
      if γ i = 0 then (Real.sqrt δ : ℂ) * FStar j i else (Real.sqrt (1 - δ) : ℂ) * F j i
    have hFnew_sq (j i : Fin K) :
        ‖F_new j i‖ ^ 2 = if γ i = 0 then δ * ‖FStar j i‖ ^ 2 else (1 - δ) * ‖F j i‖ ^ 2 := by
      by_cases hgi : γ i = 0 <;> simp [F_new, hgi, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt (sub_nonneg.mpr hδ_lt_one.le)]
    have hFF_new : tbfFFConstraint R_h F_new := by
      rw [tbfFFConstraint_iff] at hFF ⊢
      let M₁ := Matrix.of fun j i ↦ if γ i = 0 then FStar j i else 0
      let M₂ := Matrix.of fun j i ↦ if γ i = 0 then 0 else F j i
      have hmat : F_new * F_newᴴ = δ • (M₁ * M₁ᴴ) + (1 - δ) • (M₂ * M₂ᴴ) := by
        ext a b; simp only [F_new, M₁, M₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq {t : ℝ} (ht : 0 ≤ t) (z w : ℂ) :
            ((Real.sqrt t : ℂ) * z) * ((Real.sqrt t : ℂ) * w) = (t : ℂ) * (z * w) := by
          rw [show ((Real.sqrt t : ℂ) * z) * ((Real.sqrt t : ℂ) * w) =
            ((Real.sqrt t * Real.sqrt t : ℝ) : ℂ) * (z * w) by push_cast; ring,
            Real.mul_self_sqrt ht]
        by_cases hgi : γ i = 0
        · simpa [hgi, star_mul'] using hsq hδ_pos.le (FStar a i) (star (FStar b i))
        · simpa [hgi, star_mul', Complex.ofReal_sub, Complex.ofReal_one] using
            hsq (sub_nonneg.mpr hδ_lt_one.le) (F a i) (star (F b i))
      rw [show R_h - F_new * F_newᴴ = δ • (R_h - FStar * FStarᴴ) + (1 - δ) • (R_h - F * Fᴴ) +
          δ • (FStar * FStarᴴ - M₁ * M₁ᴴ) + (1 - δ) • (F * Fᴴ - M₂ * M₂ᴴ) by
        rw [hmat]; conv_lhs => rw [show R_h = δ • R_h + (1 - δ) • R_h by
          rw [← add_smul, add_sub_cancel, one_smul]]
        simp only [smul_sub]; abel]
      exact (((((tbfFFConstraint_iff R_h FStar).mp hStar_feas'.1).smul hδ_pos.le).add
        (hFF.smul (sub_nonneg.mpr hδ_lt_one.le))).add
        ((posSemidef_sub_masked_mul_conjTranspose FStar (fun i ↦ γ i = 0)).smul hδ_pos.le)).add
        ((by convert posSemidef_sub_masked_mul_conjTranspose F (fun i ↦ γ i ≠ 0) using 2
             ext a b; simp [M₂, ite_not] : (F * Fᴴ - M₂ * M₂ᴴ).PosSemidef).smul
          (sub_nonneg.mpr hδ_lt_one.le))
    let γ_new : Fin K → ℝ := fun k ↦ if γ k = 0 then (δ * γStar) / ck k else (1 - δ * B) * γ k
    have hfeas_new : dpcReformPosFeasible R_h F_new γ_new := by
      rw [dpcReformPosFeasible_iff_le_dpcSINR]; refine ⟨hFF_new, fun k ↦ ?_⟩
      have hden_le_ck : (∑ i ∈ Finset.univ.filter (k < ·), ‖F_new k i‖ ^ 2) + 1 ≤ ck k := by
        have hsub_sum : ∑ i ∈ Finset.univ.filter (k < ·), ‖F_new k i‖ ^ 2 ≤
            ∑ i : Fin K, ‖F_new k i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        linarith [tbfFFConstraint_row_norm_sq_le hFF_new k, le_max_left ((R_h k k).re) 0]
      by_cases hgk : γ k = 0
      · have hgk_eq : γ_new k = (δ * γStar) / ck k := ite_eq_left_iff.mpr fun h ↦ absurd hgk h
        refine ⟨hgk_eq ▸ div_pos (mul_pos hδ_pos hγStar_pos) (by linarith [hck_ge1 k]), ?_⟩
        rw [hgk_eq, dpcSINR_def, hFnew_sq, ite_eq_left_iff.mpr fun h ↦ absurd hgk h]
        have hstar_k : γStar ≤ ‖FStar k k‖ ^ 2 := by
          have hs := (hStar_feas'.2 k).2; rw [dpcSINR_def] at hs
          exact hs.trans (div_le_self (sq_nonneg _)
            (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.filter (k < ·)) ↦
              sq_nonneg ‖FStar k i‖]))
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hstar_k hδ_pos.le)
          (by positivity) hden_le_ck
      · have hgk_eq : γ_new k = (1 - δ * B) * γ k := ite_eq_right_iff.mpr fun h ↦ absurd h hgk
        refine ⟨hgk_eq ▸ mul_pos (by linarith) (lt_of_le_of_ne (hγ k).1 (Ne.symm hgk)), ?_⟩
        rw [hgk_eq, dpcSINR_def, hFnew_sq, ite_eq_right_iff.mpr fun h ↦ absurd h hgk]
        set A : ℝ := (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1
        have hA0 : 0 ≤ ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hA1 : 1 ≤ A := by dsimp [A]; linarith
        have hden_split : (∑ i ∈ Finset.univ.filter (k < ·), ‖F_new k i‖ ^ 2) + 1 ≤
            (1 + δ * ck k) * A := by
          have hsum_le : ∑ i ∈ Finset.univ.filter (k < ·), ‖F_new k i‖ ^ 2 ≤
              (1 - δ) * ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 +
                δ * ∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hFnew_sq]; split_ifs
            · linarith [mul_nonneg (sub_nonneg.mpr hδ_lt_one.le) (sq_nonneg ‖F k i‖)]
            · linarith [mul_nonneg hδ_pos.le (sq_nonneg ‖FStar k i‖)]
          have hstar_tail : ∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2 ≤ ck k := by
            have hsub' : ∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2 ≤
                ∑ i : Fin K, ‖FStar k i‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                sq_nonneg _
            linarith [tbfFFConstraint_row_norm_sq_le hStar_feas'.1 k,
              le_max_left ((R_h k k).re) 0]
          dsimp [A] at hA1 ⊢; nlinarith [hck_ge1 k, mul_nonneg hδ_pos.le hA0]
        have hsinr_k := (hγ k).2; rw [dpcSINR_def] at hsinr_k
        have hfrac : (1 - δ * B) * (1 + δ * ck k) ≤ 1 - δ := by
          have hck0 : 0 ≤ ck k := by linarith [hck_ge1 k]
          nlinarith [hB_ge k, mul_nonneg (by linarith [hB_ge k] : 0 ≤ B - ck k - 1) hδ_pos.le,
            mul_nonneg (sq_nonneg δ) (mul_nonneg (by linarith : 0 ≤ B) hck0)]
        calc (1 - δ * B) * γ k
            ≤ (1 - δ * B) * (‖F k k‖ ^ 2 / A) := mul_le_mul_of_nonneg_left hsinr_k (by linarith)
          _ ≤ ((1 - δ) / (1 + δ * ck k)) * (‖F k k‖ ^ 2 / A) :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hfrac) (by positivity)
          _ = ((1 - δ) * ‖F k k‖ ^ 2) / ((1 + δ * ck k) * A) := by rw [div_mul_div_comm]
          _ ≤ _ := div_le_div_of_nonneg_left
              (mul_nonneg (sub_nonneg.mpr hδ_lt_one.le) (sq_nonneg _)) (by positivity) hden_split
    have hgap : sumRate γ ≤ sumRate γ_new + ε := by
      have hterm_gap (k : Fin K) :
          Real.log (1 + γ k) - Real.log (1 + γ_new k) ≤ δ * (B * γ k) := by
        by_cases hgk : γ k = 0
        · have hpos_k : 0 < γ_new k := by
            dsimp [γ_new]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgk h]
            exact div_pos (mul_pos hδ_pos hγStar_pos) (by linarith [hck_ge1 k])
          rw [hgk, add_zero, Real.log_one, zero_sub, mul_zero, mul_zero]
          linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + γ_new k)]
        · have hgk_pos : 0 < γ k := lt_of_le_of_ne (hγ k).1 (Ne.symm hgk)
          have hgn_eq : γ_new k = (1 - δ * B) * γ k := ite_eq_right_iff.mpr fun h ↦ absurd h hgk
          have h1 : 0 < 1 + γ k := by linarith
          have h2 : 0 < 1 + γ_new k := by rw [hgn_eq]; nlinarith
          rw [hgn_eq] at h2 ⊢; rw [← Real.log_div h1.ne' h2.ne']
          refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
          rw [div_sub_one h2.ne', div_le_iff₀ h2]
          nlinarith [mul_nonneg (by positivity : 0 ≤ δ * (B * γ k))
            (by nlinarith : 0 ≤ (1 - δ * B) * γ k)]
      have hsum_gap : sumRate γ - sumRate γ_new ≤ δ * C := by
        rw [sumRate_def, sumRate_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ hterm_gap k
      have hδC : δ * C ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_nn).trans
          (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith)
      linarith
    have hsup_le : sumRate γ_new ≤ sSup S_pos := le_csSup hbdd_pos ⟨F_new, γ_new, hfeas_new, rfl⟩
    dsimp only [S_pos] at hsup_le; linarith

/-- Equivalence between the original transmit-covariance-constrained DPC sum-rate supremum and
`dpcSumRatePrimalOpt (effectiveChannelCov H R_o)`. -/
theorem dpcSumRatePrimalOpt_effectiveChannelCov_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    (hdiag : ∀ k, (effectiveChannelCov H R_o k k).re ≠ 0) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ sumRate (dpcSINR (H * W_c)) = v} =
      dpcSumRatePrimalOpt (effectiveChannelCov H R_o) := (sSup_dpc_eq_sumRate H hR_o).trans
    (dpcSumRatePrimalOpt_eq_sSup_dpcReformFeasible
      (posSemidef_effectiveChannelCov H hR_o) hdiag).symm

/-- Dual uplink MAC SINR with reverse successive interference cancellation order `{K - 1, ..., 0}`
under receive filters `fHat : Fin K → Fin r → ℂ`. -/
def macSINR {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (fHat : Fin K → Fin r → ℂ) (k : Fin K) : ℝ :=
  (d k * ‖star (fHat k) ⬝ᵥ u k‖ ^ 2) /
    ((∑ i ∈ Finset.univ.filter (· < k), d i * ‖star (fHat k) ⬝ᵥ u i‖ ^ 2) +
      (star (fHat k) ⬝ᵥ (Y *ᵥ fHat k)).re)

/-- Definitional expansion of `macSINR`. -/
theorem macSINR_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (fHat : Fin K → Fin r → ℂ) (k : Fin K) : macSINR u Y d fHat k =
      (d k * ‖star (fHat k) ⬝ᵥ u k‖ ^ 2) /
        ((∑ i ∈ Finset.univ.filter (· < k), d i * ‖star (fHat k) ⬝ᵥ u i‖ ^ 2) +
          (star (fHat k) ⬝ᵥ (Y *ᵥ fHat k)).re) := by rw [macSINR]

/-- Dual uplink MMSE receive filter `(Y + ∑_{i < k} d_i u_i u_iᴴ)⁻¹ u_k` for user `k`. -/
def macMMSEFilter {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) : Fin r → ℂ := (dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k

/-- Definitional expansion of `macMMSEFilter`. -/
theorem macMMSEFilter_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) :
    macMMSEFilter u Y d k = (dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k := by rw [macMMSEFilter]

/-- Dual uplink MAC SINR `d_k u_kᴴ (Y + ∑_{i < k} d_i u_i u_iᴴ)⁻¹ u_k` achieved by the MMSE
receive filter. -/
def macMMSESINR {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) : ℝ := d k * (star (u k) ⬝ᵥ (macMMSEFilter u Y d k)).re

/-- Definitional expansion of `macMMSESINR`. -/
theorem macMMSESINR_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) :
    macMMSESINR u Y d k = d k * (star (u k) ⬝ᵥ (macMMSEFilter u Y d k)).re := by rw [macMMSESINR]

/-- Nonnegativity of `macMMSESINR` when `Y` is positive definite and `d ≥ 0`. -/
theorem macMMSESINR_nonneg {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    (k : Fin K) : 0 ≤ macMMSESINR u Y d k := by
  rw [macMMSESINR_def, macMMSEFilter_def]; exact mul_nonneg (hd k)
    ((posDef_dpcDualMatrixStep u hY hd k).inv.posSemidef.re_dotProduct_nonneg (u k))

private lemma macSINR_den_eq {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (f : Fin r → ℂ) (k : Fin K) :
    (∑ i ∈ Finset.univ.filter (· < k), d i * ‖star f ⬝ᵥ u i‖ ^ 2) +
      (star f ⬝ᵥ (Y *ᵥ f)).re = (star f ⬝ᵥ (dpcDualMatrixStep u Y d k *ᵥ f)).re := by
  simp only [dpcDualMatrixStep_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [re_dotProduct_smul_vecMulVec, norm_star_dotProduct_comm]

/-- Exact attainment of `macMMSESINR` by the MMSE receive filter `macMMSEFilter`. -/
theorem macSINR_macMMSEFilter_eq {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    (k : Fin K) : macSINR u Y d (macMMSEFilter u Y d) k = macMMSESINR u Y d k := by
  let M := dpcDualMatrixStep u Y d k; have hM : M.PosDef := posDef_dpcDualMatrixStep u hY hd k
  let _ : Invertible M := hM.isUnit.invertible; let f : Fin r → ℂ := M⁻¹ *ᵥ u k
  have hMf : M *ᵥ f = u k := by simp [f, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
  have hstar_eq : star f ⬝ᵥ u k = star (u k) ⬝ᵥ f := by
    rw [(by simp [dotProduct, mul_comm] : star f ⬝ᵥ u k = star (star (u k) ⬝ᵥ f)),
      Complex.star_def, Complex.conj_eq_iff_im.mpr (im_dotProduct_inv_mulVec_eq_zero hM (u k))]
  rw [macSINR_def, macMMSESINR_def]; change (d k * ‖star f ⬝ᵥ u k‖ ^ 2) /
      ((∑ i ∈ Finset.univ.filter (· < k), d i * ‖star f ⬝ᵥ u i‖ ^ 2) +
        (star f ⬝ᵥ (Y *ᵥ f)).re) = d k * (star (u k) ⬝ᵥ f).re
  rw [macSINR_den_eq, show dpcDualMatrixStep u Y d k = M from rfl, hMf, hstar_eq,
    norm_sq_dotProduct_inv_mulVec hM (u k)]
  change (d k * ((star (u k) ⬝ᵥ f).re) ^ 2) / (star (u k) ⬝ᵥ f).re = d k * (star (u k) ⬝ᵥ f).re
  rcases eq_or_lt_of_le (hM.inv.posSemidef.re_dotProduct_nonneg (u k)) with hq0 | hq_pos
  · change 0 = (star (u k) ⬝ᵥ f).re at hq0; simp [← hq0]
  · change 0 < (star (u k) ⬝ᵥ f).re at hq_pos; field_simp [hq_pos.ne']

/-- Optimality of the MMSE receive filter `macMMSEFilter`: for `Y.PosDef` and `d ≥ 0`, every
linear receive filter `fHat` satisfies `macSINR u Y d fHat k ≤ macMMSESINR u Y d k`. -/
theorem macSINR_le_macMMSESINR {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    (fHat : Fin K → Fin r → ℂ) (k : Fin K) : macSINR u Y d fHat k ≤ macMMSESINR u Y d k := by
  let M := dpcDualMatrixStep u Y d k; have hM : M.PosDef := posDef_dpcDualMatrixStep u hY hd k
  by_cases hf0 : fHat k = 0
  · rw [macSINR_def, hf0]; simp [macMMSESINR_nonneg u hY hd k]
  · have hden_pos : 0 < (star (fHat k) ⬝ᵥ (M *ᵥ fHat k)).re := hM.re_dotProduct_pos hf0
    rw [macSINR_def, macSINR_den_eq, div_le_iff₀ hden_pos, macMMSESINR_def, macMMSEFilter_def]
    have hcs : ‖star (fHat k) ⬝ᵥ u k‖ ^ 2 ≤
        (star (u k) ⬝ᵥ (M⁻¹ *ᵥ u k)).re * (star (fHat k) ⬝ᵥ (M *ᵥ fHat k)).re := by
      let S := TauCeti.MongeAmpere.posDefInvSqrt hM
      have hSherm : Sᴴ = S := (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hM).eq
      let _ : Invertible S := (TauCeti.MongeAmpere.isUnit_posDefInvSqrt hM).invertible
      let a : Fin r → ℂ := S *ᵥ u k; let b : Fin r → ℂ := S⁻¹ *ᵥ fHat k
      rw [norm_star_dotProduct_comm (fHat k) (u k), show star (u k) ⬝ᵥ fHat k = star a ⬝ᵥ b by
          simp only [a, b, Matrix.star_mulVec, hSherm, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec],
        show star (u k) ⬝ᵥ (M⁻¹ *ᵥ u k) = star a ⬝ᵥ a by
          simp only [a, Matrix.star_mulVec, hSherm, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]; rw [TauCeti.MongeAmpere.posDefInvSqrt_sq hM],
        show star (fHat k) ⬝ᵥ (M *ᵥ fHat k) = star b ⬝ᵥ b by
          have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSherm]
          have hSMS : S * M * S = 1 := TauCeti.MongeAmpere.posDefInvSqrt_mul_self_mul hM
          simp only [b, Matrix.star_mulVec, hSinv_herm, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
          rw [show S⁻¹ * S⁻¹ = M by
            rw [show S⁻¹ * S⁻¹ = S⁻¹ * (S * M * S) * S⁻¹ by rw [hSMS]; simp, ← Matrix.mul_assoc,
              ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_assoc,
              Matrix.mul_inv_of_invertible, Matrix.mul_one]]]
      exact dotProduct_norm_sq_le a b
    have hmul := mul_le_mul_of_nonneg_left hcs (hd k); linarith

end SumRateAndMAC

/-! ### 2. Telescoping Sum-Rate Identity and Saddle-Point Objective -/

section TelescopingObjective

/-- Dual MAC sum-rate saddle-point objective `g(Y, d) = log |Y + ∑_k d_k u_k u_kᴴ| - log |Y|`. -/
def macRateObj {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) : ℝ :=
  Real.log (Y + ∑ k : Fin K, d k • Matrix.vecMulVec (u k) (star (u k))).det.re - Real.log Y.det.re

/-- Definitional expansion of `macRateObj`. -/
theorem macRateObj_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) : macRateObj u Y d =
      Real.log (Y + ∑ k : Fin K, d k • Matrix.vecMulVec (u k) (star (u k))).det.re -
        Real.log Y.det.re := by rw [macRateObj]

/-- Telescoping determinant identity: for `Y.PosDef` and `d ≥ 0`, the MMSE dual MAC sum rate
equals `macRateObj u Y d`. -/
theorem sumRate_macMMSESINR_eq_macRateObj {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ} (hd : ∀ k, 0 ≤ d k) :
    sumRate (macMMSESINR u Y d) = macRateObj u Y d := by
  let M := macPrefixMat u Y d; have hM_pd (n : ℕ) : (M n).PosDef := posDef_macPrefixMat u hY hd n
  have hstep (n : ℕ) (hn : n < K) : Real.log (1 + macMMSESINR u Y d ⟨n, hn⟩) =
        Real.log (M (n + 1)).det.re - Real.log (M n).det.re := by
    let k : Fin K := ⟨n, hn⟩
    have hdet := det_add_smul_vecMulVec_star (hM_pd n) (u k) (d k)
    rw [← macPrefixMat_succ u Y d n hn] at hdet
    have hdet_re : (M (n + 1)).det.re =
        (M n).det.re * (1 + d k * (star (u k) ⬝ᵥ ((M n)⁻¹ *ᵥ u k)).re) := by
      rw [hdet, TauCeti.MongeAmpere.det_eq_ofReal_re_of_posDef (hM_pd n),
        (Complex.ext rfl (im_dotProduct_inv_mulVec_eq_zero (hM_pd n) (u k)) :
          star (u k) ⬝ᵥ ((M n)⁻¹ *ᵥ u k) = ((star (u k) ⬝ᵥ ((M n)⁻¹ *ᵥ u k)).re : ℂ))]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re]; ring
    have hsinr_eq : macMMSESINR u Y d k = d k * (star (u k) ⬝ᵥ ((M n)⁻¹ *ᵥ u k)).re := by
      rw [macMMSESINR_def, macMMSEFilter_def, ← macPrefixMat_eq_step]
    have hdet_pos : 0 < (M n).det.re := TauCeti.MongeAmpere.det_re_pos_of_posDef (hM_pd n)
    have h1sinr_pos : 0 < 1 + macMMSESINR u Y d k := by linarith [macMMSESINR_nonneg u hY hd k]
    rw [hsinr_eq, ← mul_div_cancel_left₀ (1 + d k * (star (u k) ⬝ᵥ ((M n)⁻¹ *ᵥ u k)).re)
      hdet_pos.ne', Real.log_div (mul_pos hdet_pos (by linarith)).ne' hdet_pos.ne', hdet_re]
  let g : ℕ → ℝ := fun n ↦ if h : n < K then Real.log (1 + macMMSESINR u Y d ⟨n, h⟩) else 0
  rw [sumRate_def, show ∑ k : Fin K, Real.log (1 + macMMSESINR u Y d k) = ∑ k : Fin K, g k from
      Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt], Fin.sum_univ_eq_sum_range g,
    show ∑ n ∈ Finset.range K, g n =
        ∑ n ∈ Finset.range K, (Real.log (M (n + 1)).det.re - Real.log (M n).det.re) from
      Finset.sum_congr rfl fun n hn ↦ by
        have hn' : n < K := Finset.mem_range.mp hn; simp [g, hn', hstep n hn'],
    Finset.sum_range_sub (fun n ↦ Real.log (M n).det.re), show M 0 = Y by simp [M, macPrefixMat],
    show M K = Y + ∑ k : Fin K, d k • Matrix.vecMulVec (u k) (star (u k)) by
      simp [M, macPrefixMat], macRateObj_def]

end TelescopingObjective

/-! ### 3. Curvature of `macRateObj` and Curvature Counterexample -/

section CurvatureAndErratum

/-- For `Y.PosDef`, `d ↦ macRateObj u Y d` is **concave** on `{d : Fin K → ℝ | ∀ k, 0 ≤ d k}`. -/
theorem concaveOn_macRateObj_right {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) :
    ConcaveOn ℝ {d : Fin K → ℝ | ∀ k, 0 ≤ d k} (macRateObj u Y) := by
  refine ⟨fun _ hd₁ _ hd₂ _ _ ha hb _ k ↦
    add_nonneg (mul_nonneg ha (hd₁ k)) (mul_nonneg hb (hd₂ k)),
    fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  let M : (Fin K → ℝ) → Matrix (Fin r) (Fin r) ℂ :=
    fun d ↦ Y + ∑ k : Fin K, d k • Matrix.vecMulVec (u k) (star (u k))
  have hM_pd {d : Fin K → ℝ} (hd : ∀ k, 0 ≤ d k) : (M d).PosDef :=
    hY.add_posSemidef (posSemidef_sum_rankOne _ u fun k _ ↦ hd k)
  let M₀ := M (a • d₁ + b • d₂)
  have hM₀_pd : M₀.PosDef :=
    hM_pd fun k ↦ add_nonneg (mul_nonneg ha (hd₁ k)) (mul_nonneg hb (hd₂ k))
  have hcomb : a • (M d₁ - M₀) + b • (M d₂ - M₀) = 0 := by
    have haff : M₀ = a • M d₁ + b • M d₂ := by
      dsimp only [M₀, M]; rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
        add_add_add_comm, ← add_smul, hab, one_smul, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, ← haff, sub_self]
  have h1 := TauCeti.MongeAmpere.log_det_sub_le_trace_inv_mul_sub hM₀_pd (hM_pd hd₁)
  have h2 := TauCeti.MongeAmpere.log_det_sub_le_trace_inv_mul_sub hM₀_pd (hM_pd hd₂)
  have hzero : a * ((M₀⁻¹ * (M d₁ - M₀)).trace).re + b * ((M₀⁻¹ * (M d₂ - M₀)).trace).re = 0 := by
    have hc : (M₀⁻¹ * (a • (M d₁ - M₀) + b • (M d₂ - M₀))).trace = 0 := by
      rw [hcomb, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul] at hc
    simpa [Complex.real_smul] using congrArg Complex.re hc
  simp only [macRateObj_def, smul_eq_mul]
  change a * (Real.log (M d₁).det.re - Real.log Y.det.re) +
      b * (Real.log (M d₂).det.re - Real.log Y.det.re) ≤
    Real.log M₀.det.re - Real.log Y.det.re
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * (Real.log (M d₁).det.re - Real.log Y.det.re) +
      b * (Real.log (M d₂).det.re - Real.log Y.det.re) -
      (Real.log M₀.det.re - Real.log Y.det.re) =
      a * (Real.log (M d₁).det.re - Real.log M₀.det.re) +
      b * (Real.log (M d₂).det.re - Real.log M₀.det.re) := by
    linear_combination (Real.log M₀.det.re - Real.log Y.det.re) * hab
  linarith

/-- For `d ≥ 0`, `Y ↦ macRateObj u Y d` is **convex** on
`{Y : Matrix (Fin r) (Fin r) ℂ | Y.PosDef}`. -/
theorem convexOn_macRateObj_left {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {d : Fin K → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ConvexOn ℝ {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosDef} (fun Y ↦ macRateObj u Y d) := by
  have hconv_pd : Convex ℝ {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosDef} := by
    intro Y₁ hY₁ Y₂ hY₂ a b ha hb hab
    rcases eq_or_lt_of_le hb with rfl | hb0
    · obtain rfl : a = 1 := by linarith
      simpa
    · obtain rfl : a = 1 - b := by linarith
      exact (Matrix.quadOverLin_one_sub_smul_add_smul_le
        (0 : Matrix (Fin r) (Fin r) ℂ) 0 hY₁ hY₂ ⟨hb0.le, by linarith⟩).1
  refine ⟨hconv_pd, fun Y₁ hY₁ Y₂ hY₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with rfl | hb_lt1
    · obtain rfl : a = 0 := by linarith
      simp
    · obtain rfl : a = 1 - b := by linarith
      let S := ∑ k : Fin K, d k • Matrix.vecMulVec (u k) (star (u k)); let H := Y₂ - Y₁
      have hS_psd : S.PosSemidef := posSemidef_sum_rankOne _ u fun k _ ↦ hd k
      have hline (t : ℝ) : (1 - t) • Y₁ + t • Y₂ = Y₁ + t • H := by
        dsimp [H]; rw [sub_smul, one_smul, smul_sub]; abel
      have hpos1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (Y₁ + t • H).PosDef := by
        rw [← hline t]; exact (Matrix.quadOverLin_one_sub_smul_add_smul_le
          (0 : Matrix (Fin r) (Fin r) ℂ) 0 hY₁ hY₂ ht).1
      have hpos2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ((Y₁ + S) + t • H).PosDef := by
        rw [show (Y₁ + S) + t • H = (Y₁ + t • H) + S by abel]
        exact (hpos1 t ht).add_posSemidef hS_psd
      let f₁ : ℝ → ℝ := fun s ↦ Real.log ((Y₁ + S) + s • H).det.re
      let f₂ : ℝ → ℝ := fun s ↦ Real.log (Y₁ + s • H).det.re
      have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s ↦ f₁ s - f₂ s) := by
        have hc2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 (fun s ↦ f₁ s - f₂ s) t :=
          (contDiffAt_log_det_re_affine (hpos2 t ht)).sub
            (contDiffAt_log_det_re_affine (hpos1 t ht))
        refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
          (fun t ht ↦ (hc2 t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hc2 t (interior_subset ht)).differentiableAt
            (by norm_num)).differentiableWithinAt)
          (fun t ht ↦ (((hc2 t (interior_subset ht)).derivWithin (m := 1)
            (by norm_num)).differentiableAt (by norm_num)).differentiableWithinAt) fun t ht ↦ ?_
        have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self htoo
        have hderiv1 :
            deriv (fun s ↦ f₁ s - f₂ s) =ᶠ[nhds t] fun s ↦ deriv f₁ s - deriv f₂ s := by
          filter_upwards [(isOpen_Ioo.mem_nhds htoo)] with s hs
          exact deriv_sub ((contDiffAt_log_det_re_affine
              (hpos2 s (Set.Ioo_subset_Icc_self hs))).differentiableAt (by norm_num))
            ((contDiffAt_log_det_re_affine
              (hpos1 s (Set.Ioo_subset_Icc_self hs))).differentiableAt (by norm_num))
        have hderiv2 : deriv (deriv (fun s ↦ f₁ s - f₂ s)) t =
            deriv (deriv f₁) t - deriv (deriv f₂) t := by
          rw [Filter.EventuallyEq.deriv_eq hderiv1]; exact deriv_sub
            (((contDiffAt_log_det_re_affine (hpos2 t ht')).derivWithin (m := 1)
              (by norm_num)).differentiableAt (by norm_num))
            (((contDiffAt_log_det_re_affine (hpos1 t ht')).derivWithin (m := 1)
              (by norm_num)).differentiableAt (by norm_num))
        have hd2_f1 := TauCeti.MongeAmpere.second_deriv_log_det_re
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htoo) fun s hs ↦
            hpos2 s (Set.Ioo_subset_Icc_self hs))
          (fun i j ↦ contDiffAt_affine_entry (Y₁ + S) H t i j)
        have hd2_f2 := TauCeti.MongeAmpere.second_deriv_log_det_re
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htoo) fun s hs ↦
            hpos1 s (Set.Ioo_subset_Icc_self hs))
          (fun i j ↦ contDiffAt_affine_entry Y₁ H t i j)
        rw [deriv_affine_mat, deriv2_affine_mat, Matrix.mul_zero, Matrix.trace_zero,
          Complex.zero_re, zero_sub] at hd2_f1 hd2_f2
        change 0 ≤ deriv (deriv (fun s ↦ f₁ s - f₂ s)) t
        rw [hderiv2, show deriv (deriv f₁) t = _ from hd2_f1,
          show deriv (deriv f₂) t = _ from hd2_f2]
        have hle_mat : Y₁ + t • H ≤ (Y₁ + S) + t • H := by
          rw [Matrix.le_iff, show (Y₁ + S) + t • H - (Y₁ + t • H) = S by abel]; exact hS_psd
        linarith [re_trace_inv_hermitian_sq_mono (hpos2 t ht').inv.posSemidef
          (hpos1 t ht').inv.posSemidef ((hpos1 t ht').inv_le_inv hle_mat)
          (hY₂.isHermitian.sub hY₁.isHermitian)]
      have hineq := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr hb_lt1.le) hb_pos.le (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, one_smul, add_zero,
        f₁, f₂] at hineq
      dsimp only; rw [macRateObj_def, macRateObj_def, macRateObj_def]
      change _ ≤ (1 - b) * _ + b * _
      rw [show (1 - b) • Y₁ + b • Y₂ + ∑ k, d k • Matrix.vecMulVec (u k) (star (u k)) =
            Y₁ + S + b • H by rw [hline b]; dsimp [S]; abel,
        show (1 - b) • Y₁ + b • Y₂ = Y₁ + b • H from hline b,
        show Y₂ + ∑ k, d k • Matrix.vecMulVec (u k) (star (u k)) = Y₁ + S + H by
          dsimp [S, H]; abel, show Y₂ = Y₁ + H by dsimp [H]; abel]
      exact hineq

/-- Concrete scalar (`r = K = 1`) witness refuting convexity of `macRateObj` in `d` (showing
strict concavity at `Y = 1`, `d₁ = ![0]`, `d₂ = ![2]`) and refuting concavity of `macRateObj` in
`Y` (showing strict convexity at `Y₁ = diagonal ![1]`, `Y₂ = diagonal ![3]`, `d = ![1]`). -/
theorem erratum_sec5_g_convex_concave_counterexample : let u : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1]
    let Y : Matrix (Fin 1) (Fin 1) ℂ := 1; let d₁ : Fin 1 → ℝ := ![0]; let d₂ : Fin 1 → ℝ := ![2]
    let Y₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (![(1 : ℂ)])
    let Y₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (![(3 : ℂ)]); let d : Fin 1 → ℝ := ![1]
    Y.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧
      macRateObj u Y ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) = Real.log 2 ∧
      (1 / 2 : ℝ) * macRateObj u Y d₁ + (1 / 2 : ℝ) * macRateObj u Y d₂ =
        (1 / 2 : ℝ) * Real.log 3 ∧
      (1 / 2 : ℝ) * macRateObj u Y d₁ + (1 / 2 : ℝ) * macRateObj u Y d₂ <
        macRateObj u Y ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) ∧
      macRateObj u ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) d = Real.log (3 / 2) ∧
      (1 / 2 : ℝ) * macRateObj u Y₁ d + (1 / 2 : ℝ) * macRateObj u Y₂ d =
        (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (4 / 3) ∧
      macRateObj u ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) d <
        (1 / 2 : ℝ) * macRateObj u Y₁ d + (1 / 2 : ℝ) * macRateObj u Y₂ d := by
  intro u Y d₁ d₂ Y₁ Y₂ d
  have hY₁ : Y₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; dsimp [Y₁]; norm_num
  have hY₂ : Y₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; dsimp [Y₂]; norm_num
  have heval (Y₀ : Matrix (Fin 1) (Fin 1) ℂ) (d₀ : Fin 1 → ℝ) :
      macRateObj u Y₀ d₀ = Real.log ((Y₀ 0 0).re + d₀ 0) - Real.log (Y₀ 0 0).re := by
    rw [macRateObj_def, Matrix.det_fin_one, Matrix.det_fin_one, Matrix.add_apply,
      Fin.sum_univ_one, Matrix.smul_apply, Matrix.vecMulVec_apply]; simp [u]
  have hd_mid : macRateObj u Y ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) = Real.log 2 := by
    rw [heval]; simp [Y, d₁, d₂]; norm_num
  have hd_avg : (1 / 2 : ℝ) * macRateObj u Y d₁ + (1 / 2 : ℝ) * macRateObj u Y d₂ =
      (1 / 2 : ℝ) * Real.log 3 := by rw [heval, heval]; simp [Y, d₁, d₂]; norm_num
  have hY_mid : macRateObj u ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) d = Real.log (3 / 2) := by
    rw [heval]; simp [Y₁, Y₂, d]; norm_num [← Real.log_div]
  have hY_avg : (1 / 2 : ℝ) * macRateObj u Y₁ d + (1 / 2 : ℝ) * macRateObj u Y₂ d =
      (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (4 / 3) := by
    rw [heval, heval]; simp [Y₁, Y₂, d]; norm_num [← Real.log_div]
  refine ⟨Matrix.PosDef.one, hY₁, hY₂, hd_mid, hd_avg, ?_, hY_mid, hY_avg, ?_⟩
  · rw [hd_avg, hd_mid, show Real.log 2 = (1 / 2 : ℝ) * (2 * Real.log 2) by ring,
      ← Real.log_rpow zero_lt_two (2 : ℝ)]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  · rw [hY_mid, hY_avg, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
      show Real.log (3 / 2) = (1 / 2 : ℝ) * (2 * Real.log (3 / 2)) by ring,
      ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2) (2 : ℝ)]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) (by norm_num)) (by norm_num)

end CurvatureAndErratum

/-! ### 4. Downlink–Uplink Duality and Downlink Primal Recovery -/

section DualityAndRecovery

private lemma macMMSESINR_inv_antitone_step {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d₁ d₂ : Fin K → ℝ}
    (hd₁ : ∀ i, 0 ≤ d₁ i) {k : Fin K} (hpre : ∀ i : Fin K, i < k → d₁ i ≤ d₂ i) :
    (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d₂ k)⁻¹ *ᵥ u k)).re ≤
      (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d₁ k)⁻¹ *ᵥ u k)).re := by
  have hle : dpcDualMatrixStep u Y d₁ k ≤ dpcDualMatrixStep u Y d₂ k := by
    rw [Matrix.le_iff, dpcDualMatrixStep_def, dpcDualMatrixStep_def,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]; exact posSemidef_sum_rankOne _ u fun i hi ↦
      sub_nonneg.mpr (hpre i (Finset.mem_filter.mp hi).2)
  have hquad := (Matrix.le_iff.mp
    ((posDef_dpcDualMatrixStep u hY hd₁ k).inv_le_inv hle)).re_dotProduct_nonneg (u k)
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hquad; linarith

private lemma le_of_macMMSESINR_le {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0)
    {d₁ d₂ : Fin K → ℝ} (hd₁ : ∀ k, 0 ≤ d₁ k) (hd₂ : ∀ k, 0 ≤ d₂ k)
    (hsinr : ∀ k, macMMSESINR u Y d₁ k ≤ macMMSESINR u Y d₂ k) : ∀ k, d₁ k ≤ d₂ k := by
  have hrec : ∀ n : ℕ, ∀ k : Fin K, (k : ℕ) < n → d₁ k ≤ d₂ k := by
    intro n; induction n with
    | zero => intro _ hk; omega
    | succ n ih =>
      intro k hk
      have hq_pos : 0 < (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d₁ k)⁻¹ *ᵥ u k)).re :=
        (posDef_dpcDualMatrixStep u hY hd₁ k).inv.re_dotProduct_pos (hu k)
      have hq_le := macMMSESINR_inv_antitone_step u hY hd₁ fun i hik ↦
        ih i (Nat.lt_of_lt_of_le (Fin.lt_def.mp hik) (Nat.lt_succ_iff.mp hk))
      have h1 := hsinr k; rw [macMMSESINR_def, macMMSEFilter_def, macMMSESINR_def,
        macMMSEFilter_def] at h1
      exact le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_left hq_le (hd₂ k))) hq_pos
  exact fun k ↦ hrec K k k.isLt

/-- Forward-recursion construction of the unique uplink power vector `dStar` achieving
`macMMSESINR u Y dStar k = γ k` for all `k`, which simultaneously attains the maximum of the
semidefinite dual sum-power objective at `Y` and the minimum of the uplink MMSE-SINR sum-power
objective at `Y`. -/
theorem exists_forwardMacTargetDual {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) : ∃ dStar : Fin K → ℝ, (∀ k, 0 < dStar k) ∧
      (∀ k : Fin K, (dpcDualMatrixStep u Y dStar k -
        (dStar k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef) ∧
      (∀ k, macMMSESINR u Y dStar k = γ k) ∧ IsGreatest {s : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧
        (∀ k : Fin K, (dpcDualMatrixStep u Y d k -
          (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef) ∧
        ∑ k, d k = s} (∑ k, dStar k) ∧ IsLeast {s : ℝ | ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧
        (∀ k, γ k ≤ macMMSESINR u Y d k) ∧ ∑ k, d k = s} (∑ k, dStar k) := by
  have hind : ∀ n : ℕ, ∃ d : Fin K → ℝ, ∀ k : Fin K, (k : ℕ) < n → 0 < d k ∧
      macMMSESINR u Y d k = γ k := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ 0, fun _ hk ↦ by omega⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih; let M_n := macPrefixMat u Y d n
      have hM_pd : M_n.PosDef := hY.add_posSemidef
        (posSemidef_sum_rankOne _ u fun i hi ↦ (hd i (Finset.mem_filter.mp hi).2).1.le)
      let d_new : Fin K → ℝ := fun k ↦ if (k : ℕ) < n then d k
        else if (k : ℕ) = n then γ k / (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re else 0
      refine ⟨d_new, fun k hk ↦ ?_⟩
      have hstep_eq : ∀ k' : Fin K, (k' : ℕ) ≤ n →
          dpcDualMatrixStep u Y d_new k' = dpcDualMatrixStep u Y d k' := fun k' hk' ↦ by
        rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : (i : ℕ) < n := lt_of_lt_of_le (Fin.lt_def.mp (Finset.mem_filter.mp hi).2) hk'
        congr 1; dsimp [d_new]; exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
      by_cases hkn : (k : ℕ) < n
      · have hdk : d_new k = d k := ite_eq_left_iff.mpr fun h ↦ absurd hkn h
        rw [macMMSESINR_def, macMMSEFilter_def, hdk, hstep_eq k hkn.le]; exact hd k hkn
      · have hkeq : (k : ℕ) = n := by omega
        have hdk : d_new k = γ k / (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re := by
          dsimp [d_new]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
            ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h)]
        have hMk : dpcDualMatrixStep u Y d_new k = M_n := by
          rw [hstep_eq k hkeq.le, dpcDualMatrixStep_def]; dsimp [M_n]; congr 2; ext i
          simp [hkeq, Fin.lt_def]
        have hden : 0 < (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re := hM_pd.inv.re_dotProduct_pos (hu k)
        refine ⟨hdk ▸ div_pos (hγ k) hden, ?_⟩
        rw [macMMSESINR_def, macMMSEFilter_def, hMk, hdk, div_mul_cancel₀ _ hden.ne']
  obtain ⟨dStar, hdStar⟩ := hind K
  have hdStar_pos : ∀ k, 0 < dStar k := fun k ↦ (hdStar k k.isLt).1
  have hdStar_nn : ∀ k, 0 ≤ dStar k := fun k ↦ (hdStar_pos k).le
  have hdStar_eq : ∀ k, macMMSESINR u Y dStar k = γ k := fun k ↦ (hdStar k k.isLt).2
  have hdStar_psd : ∀ k : Fin K, (dpcDualMatrixStep u Y dStar k -
      (dStar k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef := fun k ↦ by
    rw [posDef_sub_rankOne_iff (posDef_dpcDualMatrixStep u hY hdStar_nn k) (hu k),
      div_mul_eq_mul_div, ← macMMSEFilter_def, ← macMMSESINR_def, hdStar_eq k,
      div_self (hγ k).ne']
  exact ⟨dStar, hdStar_pos, hdStar_psd, hdStar_eq,
    ⟨⟨dStar, hdStar_nn, hdStar_psd, rfl⟩, fun _ ⟨d, hd, hpsd, hs⟩ ↦
      hs ▸ Finset.sum_le_sum fun k _ ↦ le_of_macMMSESINR_le u hY hu hd hdStar_nn (fun j ↦ by
        have h1 := (posDef_sub_rankOne_iff (posDef_dpcDualMatrixStep u hY hd j) (hu j) _).mp
          (hpsd j)
        rw [div_mul_eq_mul_div, div_le_iff₀ (hγ j), one_mul] at h1
        rw [macMMSESINR_def, macMMSEFilter_def, hdStar_eq j]; exact h1) k⟩,
    ⟨⟨dStar, hdStar_nn, fun k ↦ (hdStar_eq k).ge, rfl⟩, fun _ ⟨d, hd, hmac, hs⟩ ↦
      hs ▸ Finset.sum_le_sum fun k _ ↦
        le_of_macMMSESINR_le u hY hu hdStar_nn hd (fun j ↦ (hdStar_eq j).le.trans (hmac j)) k⟩⟩

/-- Inner power-minimization equivalence at a fixed positive-definite noise covariance `Y`: every
dual-feasible uplink power vector `d` satisfies `∑ k, d k ≤ 1` if and only if some `d ≥ 0` with
`∑ k, d k ≤ 1` achieves `γ k ≤ macMMSESINR u Y d k` for all `k`. -/
theorem forall_dpcDualStep_sum_le_one_iff_exists_macMMSESINR {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) : (∀ d : Fin K → ℝ, (∀ k, 0 ≤ d k) →
      (∀ k : Fin K, (dpcDualMatrixStep u Y d k -
        (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef) → ∑ k, d k ≤ 1) ↔
    ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k ≤ 1 ∧ ∀ k, γ k ≤ macMMSESINR u Y d k := by
  obtain ⟨dStar, hdStar_pos, hdStar_psd, hdStar_eq, hgreat, hleast⟩ :=
    exists_forwardMacTargetDual u hY hγ hu
  refine ⟨fun hall ↦ ⟨dStar, fun k ↦ (hdStar_pos k).le,
      hall dStar (fun k ↦ (hdStar_pos k).le) hdStar_psd, fun k ↦ (hdStar_eq k).ge⟩, ?_⟩
  rintro ⟨d_mac, hd_mac, hsum_mac, hmac⟩ d hd hpsd
  linarith [hgreat.2 ⟨d, hd, hpsd, rfl⟩, hleast.2 ⟨d_mac, hd_mac, hmac, rfl⟩]

/-- Downlink–uplink achievable SINR region equivalence: a positive SINR vector `γ` is achievable
in the downlink Gaussian broadcast channel (`∃ F, dpcReformPosFeasible R_h F γ`) if and only if
for every worst-case positive-definite uplink noise covariance `Y ∈ omega2 D.r`, there exists an
uplink power allocation `d ≥ 0` with `∑ k, d k ≤ 1` achieving
`γ k ≤ macMMSESINR D.userVec Y d k` for all `k`. -/
theorem achievable_gbc_iff_achievable_mac {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0)
    (D : SpectralDecomposition R_h) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (∃ F, dpcReformPosFeasible R_h F γ) ↔ ∀ Y ∈ omega2 D.r, Y.PosDef →
        ∃ d : Fin K → ℝ, (∀ k, 0 ≤ d k) ∧ ∑ k, d k ≤ 1 ∧
          ∀ k, γ k ≤ macMMSESINR D.userVec Y d k := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨fun _ _ _ _ ↦ ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp, fun k ↦ Fin.elim0 k⟩,
      fun _ ↦ ⟨0, (dpcReformPosFeasible_def R_h 0 γ).mpr ⟨?_, fun k ↦ Fin.elim0 k⟩⟩⟩
    rw [tbfFFConstraint_iff, Matrix.zero_mul, sub_zero]; exact hR_h
  · let u := D.userVec
    have hu : ∀ k, u k ≠ 0 := fun k hk ↦ hdiag k (by
      have h := userVec_norm_sq_eq_re D k; simp [u, hk] at h; exact h.symm)
    have hr : 0 < D.r := by
      by_contra hr0
      have : IsEmpty (Fin D.r) := by rw [Nat.eq_zero_of_not_pos hr0]; infer_instance
      exact hdiag ⟨0, hK⟩ (by simpa using (userVec_norm_sq_eq_re D ⟨0, hK⟩).symm)
    constructor
    · rintro ⟨F, hfeas⟩ Y hY_mem hY_pd; rw [dpcReformPosFeasible_def] at hfeas
      obtain ⟨F_u, hFu_feas⟩ := (exists_dpcPowerPrimalFeasible_iff_reduced D γ 1).mp
        ⟨F, (dpcPowerPrimalFeasible_def R_h F γ 1).mpr
          ⟨zero_le_one, by simpa only [one_smul, ← tbfFFConstraint_def] using hfeas.1,
            fun k ↦ (hfeas.2 k).2⟩⟩
      obtain ⟨dStar, hdStar_pos, hdStar_psd, hdStar_eq, -, -⟩ :=
        exists_forwardMacTargetDual u hY_pd hγ hu
      exact ⟨dStar, fun k ↦ (hdStar_pos k).le,
        (weakDuality_dpcPower u hγ).1 F_u 1 Y dStar hFu_feas
          ((dpcDualFeasible_def u γ Y dStar).mpr
            ⟨hY_mem, fun k ↦ (hdStar_pos k).le, hdStar_psd⟩), fun k ↦ (hdStar_eq k).ge⟩
    · intro hmac
      obtain ⟨YStar, dStar, hdual_star, hgreat_star, hstrong⟩ :=
        strongDuality_dpcPower hr u hγ hu
      rcases (dpcDualFeasible_def u γ YStar dStar).mp hdual_star with
        ⟨hYStar_mem, hdStar_nn, hdStar_psd⟩
      have hsum_approx : ∀ n : ℕ, (1 - 1 / (n + 2 : ℝ)) * ∑ k, dStar k ≤ 1 := by
        intro n; let eps : ℝ := 1 / (n + 2 : ℝ); have heps0 : 0 < eps := by positivity
        have heps1 : eps < 1 := by rw [div_lt_one (by positivity)]; linarith
        let Y_n : Matrix (Fin D.r) (Fin D.r) ℂ := (1 - eps) • YStar + (eps / D.r) • 1
        have hY_n_pd : Y_n.PosDef := by
          dsimp [Y_n]; rw [add_comm]
          exact (Matrix.PosDef.one.smul (div_pos heps0 (Nat.cast_pos.mpr hr))).add_posSemidef
            ((mem_omega2_iff.mp hYStar_mem).1.smul (sub_nonneg.mpr heps1.le))
        have hY_n_mem : Y_n ∈ omega2 D.r := mem_omega2_iff.mpr ⟨hY_n_pd.posSemidef, by
          have hr0 : (D.r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
          simp [Y_n, (mem_omega2_iff.mp hYStar_mem).2, Complex.real_smul]; field_simp [hr0]; ring⟩
        let d_n : Fin K → ℝ := (1 - eps) • dStar
        have hd_n_psd (k : Fin K) : (dpcDualMatrixStep u Y_n d_n k - (d_n k / γ k) •
              Matrix.vecMulVec (u k) (star (u k))).PosSemidef := by
          rw [show dpcDualMatrixStep u Y_n d_n k -
              (d_n k / γ k) • Matrix.vecMulVec (u k) (star (u k)) =
              (1 - eps) • (dpcDualMatrixStep u YStar dStar k -
                (dStar k / γ k) • Matrix.vecMulVec (u k) (star (u k))) +
              (eps / D.r) • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) by
            simp only [Y_n, d_n, dpcDualMatrixStep_def, Pi.smul_apply, smul_eq_mul, smul_sub,
              smul_add, Finset.smul_sum, mul_div_assoc, mul_smul]; abel]
          exact ((hdStar_psd k).smul (sub_nonneg.mpr heps1.le)).add
            (Matrix.PosDef.one.posSemidef.smul (div_pos heps0 (Nat.cast_pos.mpr hr)).le)
        have hsum_n := (forall_dpcDualStep_sum_le_one_iff_exists_macMMSESINR
          u hY_n_pd hγ hu).mpr (hmac Y_n hY_n_mem hY_n_pd)
          d_n (fun k ↦ mul_nonneg (sub_nonneg.mpr heps1.le) (hdStar_nn k)) hd_n_psd
        rwa [show ∑ k, d_n k = (1 - 1 / (n + 2 : ℝ)) * ∑ k, dStar k by
          simp [d_n, eps, ← Finset.mul_sum]] at hsum_n
      have hsum_star_le1 : ∑ k, dStar k ≤ 1 := by
        refine le_of_tendsto_of_tendsto ?_ (tendsto_const_nhds (f := Filter.atTop))
          (Filter.Eventually.of_forall hsum_approx)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))).mul_const
          (∑ k, dStar k)
      obtain ⟨F_uStar, lamStar, hfeas_u, hleast_u, -⟩ := exists_isMinOn_dpcPowerReduced u hγ hu
      have hlam_le1 : lamStar ≤ 1 := by
        rw [← (by rw [dpcPowerReducedOpt_def, hleast_u.csInf_eq] :
          dpcPowerReducedOpt u γ = lamStar), ← hstrong, dpcDualOpt_def, hgreat_star.csSup_eq]
        exact hsum_star_le1
      have hfeas_u' := (dpcPowerReducedFeasible_def u F_uStar γ lamStar).mp hfeas_u
      obtain ⟨F, hP_feas⟩ := (exists_dpcPowerPrimalFeasible_iff_reduced D γ 1).mpr
        ⟨F_uStar, (dpcPowerReducedFeasible_def u F_uStar γ 1).mpr ⟨zero_le_one, by
          rw [show (1 : ℝ) • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - F_uStar * F_uStarᴴ =
              (1 - lamStar) • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) +
                (lamStar • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - F_uStar * F_uStarᴴ) by
            rw [sub_smul, one_smul]; abel]
          exact (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hlam_le1)).add hfeas_u'.2.1,
          hfeas_u'.2.2⟩⟩
      have hP_feas' := (dpcPowerPrimalFeasible_def R_h F γ 1).mp hP_feas
      exact ⟨F, (dpcReformPosFeasible_def R_h F γ).mpr
        ⟨by simpa only [one_smul, tbfFFConstraint_def] using hP_feas'.2.1,
          fun k ↦ ⟨hγ k, hP_feas'.2.2 k⟩⟩⟩

/-- Backward-substitution downlink power scalars `b_k` matching the MMSE uplink SINR for active
users (`0 < d k`) and vanishing for inactive users (`d k = 0`). -/
def dpcSumRateRecoverScalars {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : Fin K → ℝ :=
  @Nat.rec (fun _ ↦ Fin K → ℝ) (fun _ ↦ 0)
    (fun n b k ↦ if K - (k : ℕ) ≤ n then b k else if d k ≤ 0 then 0 else
      macMMSESINR u Y d k * ((∑ i ∈ Finset.univ.filter (k < ·),
        ‖star (u k) ⬝ᵥ (Real.sqrt (b i) • macMMSEFilter u Y d i)‖ ^ 2) + 1) /
        ‖star (u k) ⬝ᵥ macMMSEFilter u Y d k‖ ^ 2) K

/-- Definitional expansion of `dpcSumRateRecoverScalars`. -/
theorem dpcSumRateRecoverScalars_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : dpcSumRateRecoverScalars u Y d =
      @Nat.rec (fun _ ↦ Fin K → ℝ) (fun _ ↦ 0)
        (fun n b k ↦ if K - (k : ℕ) ≤ n then b k else if d k ≤ 0 then 0 else
          macMMSESINR u Y d k * ((∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ (Real.sqrt (b i) • macMMSEFilter u Y d i)‖ ^ 2) + 1) /
            ‖star (u k) ⬝ᵥ macMMSEFilter u Y d k‖ ^ 2) K := by rw [dpcSumRateRecoverScalars]

/-- Rank-reduced downlink precoder `F_u` with columns `√(b_k) • macMMSEFilter u Y d k`. -/
def dpcSumRateRecoverFu {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : Matrix (Fin r) (Fin K) ℂ :=
  Matrix.of fun j k ↦ (Real.sqrt (dpcSumRateRecoverScalars u Y d k) : ℂ) * macMMSEFilter u Y d k j

/-- Definitional expansion of `dpcSumRateRecoverFu`. -/
theorem dpcSumRateRecoverFu_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : dpcSumRateRecoverFu u Y d =
      Matrix.of fun j k ↦
        (Real.sqrt (dpcSumRateRecoverScalars u Y d k) : ℂ) * macMMSEFilter u Y d k j := by
  rw [dpcSumRateRecoverFu]

/-- Nonnegativity, inactive vanishing, and exact triangular linear SINR equation satisfied by
`dpcSumRateRecoverScalars`. -/
theorem dpcSumRateRecoverScalars_properties {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hu : ∀ k, u k ≠ 0) : let b := dpcSumRateRecoverScalars u Y d
    let fTilde := macMMSEFilter u Y d; let γ_ul := macMMSESINR u Y d
    ∀ k : Fin K, 0 ≤ b k ∧ (d k = 0 → b k = 0) ∧ (0 < d k → 0 < b k ∧
        (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * b k -
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * b i = 1) := by
  intro b fTilde γ_ul
  let step : ℕ → (Fin K → ℝ) → (Fin K → ℝ) := fun n prev k ↦
    if K - (k : ℕ) ≤ n then prev k else if d k ≤ 0 then 0 else γ_ul k *
      ((∑ i ∈ Finset.univ.filter (k < ·),
        ‖star (u k) ⬝ᵥ (Real.sqrt (prev i) • fTilde i)‖ ^ 2) + 1) /
        ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2
  let seq : ℕ → Fin K → ℝ := @Nat.rec (fun _ ↦ Fin K → ℝ) (fun _ ↦ 0) step
  have hind : ∀ n : ℕ, ∀ k : Fin K, K - (k : ℕ) ≤ n → 0 ≤ seq n k ∧ (d k = 0 → seq n k = 0) ∧
      (0 < d k → 0 < seq n k ∧ (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * seq n k -
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * seq n i = 1) := by
    intro n; induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      have hbi (i : Fin K) (hi : k < i) : seq (n + 1) i = seq n i :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : K - (i : ℕ) ≤ n) h
      by_cases hkn : K - (k : ℕ) ≤ n
      · rw [show seq (n + 1) k = seq n k from ite_eq_left_iff.mpr fun h ↦ absurd hkn h,
          Finset.sum_congr rfl fun i hi ↦ by rw [hbi i (Finset.mem_filter.mp hi).2]]
        exact ih k hkn
      · rcases eq_or_lt_of_le (hd k) with hdk0 | hdk_pos
        · rw [show seq (n + 1) k = 0 by
            change step n (seq n) k = 0; dsimp [step]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
              ite_eq_left_iff.mpr (fun h ↦ absurd hdk0.symm.le h)]]
          exact ⟨le_rfl, fun _ ↦ rfl, fun hlt ↦ absurd hdk0.symm hlt.ne'⟩
        · have hbk : seq (n + 1) k = γ_ul k * ((∑ i ∈ Finset.univ.filter (k < ·),
                ‖star (u k) ⬝ᵥ (Real.sqrt (seq n i) • fTilde i)‖ ^ 2) + 1) /
              ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 := by
            change step n (seq n) k = _; dsimp [step]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hdk_pos))]
          have hq : 0 < (star (u k) ⬝ᵥ fTilde k).re := by
            dsimp [fTilde]; rw [macMMSEFilter_def]
            exact (posDef_dpcDualMatrixStep u hY hd k).inv.re_dotProduct_pos (hu k)
          have hnorm : 0 < ‖star (u k) ⬝ᵥ fTilde k‖ := hq.trans_le (Complex.re_le_norm _)
          have hγ_pos : 0 < γ_ul k := by
            dsimp [γ_ul]; rw [macMMSESINR_def]; exact mul_pos hdk_pos hq
          have hbk_pos : 0 < seq (n + 1) k := by
            rw [hbk]; exact div_pos (mul_pos hγ_pos
              (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) one_pos))
              (sq_pos_of_pos hnorm)
          refine ⟨hbk_pos.le, fun h0 ↦ absurd h0 hdk_pos.ne', fun _ ↦ ⟨hbk_pos, ?_⟩⟩
          rw [hbk, show ∑ i ∈ Finset.univ.filter (k < ·),
                ‖star (u k) ⬝ᵥ (Real.sqrt (seq n i) • fTilde i)‖ ^ 2 =
              ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * seq (n + 1) i by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hki : k < i := (Finset.mem_filter.mp hi).2
            rw [hbi i hki, dotProduct_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_pow, Real.sq_sqrt (ih i (by omega)).1, mul_comm]]
          field_simp [hγ_pos.ne', hnorm.ne']; ring
  intro k; rw [show b = seq K from dpcSumRateRecoverScalars_def u Y d]; exact hind K k (by omega)

/-- Exact downlink SINR and sum-rate recovery: for `YStar.PosDef`, `0 ≤ dStar`, and
`∀ k, D.userVec k ≠ 0`, `F := D.userMatrix * dpcSumRateRecoverFu D.userVec YStar dStar` achieves
`dpcSINR F k = macMMSESINR D.userVec YStar dStar k` for every `k` and
`sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar`. -/
theorem dpcSINR_mul_dpcSumRateRecoverFu_eq {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {YStar : Matrix (Fin D.r) (Fin D.r) ℂ} (hY : YStar.PosDef)
    {dStar : Fin K → ℝ} (hd : ∀ k, 0 ≤ dStar k) (hu : ∀ k, D.userVec k ≠ 0) :
    let F := D.userMatrix * dpcSumRateRecoverFu D.userVec YStar dStar
    (∀ k : Fin K, dpcSINR F k = macMMSESINR D.userVec YStar dStar k) ∧
      sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar := by
  intro F; let u := D.userVec; let b := dpcSumRateRecoverScalars u YStar dStar
  let fTilde := macMMSEFilter u YStar dStar; let γ_ul := macMMSESINR u YStar dStar
  have hprops : ∀ k : Fin K, 0 ≤ b k ∧ (dStar k = 0 → b k = 0) ∧ (0 < dStar k → 0 < b k ∧
      (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * b k -
        ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * b i = 1) :=
    dpcSumRateRecoverScalars_properties u hY hd hu
  have hsinr : ∀ k : Fin K, dpcSINR F k = γ_ul k := by
    intro k
    have hnorm_sq (i : Fin K) : ‖F k i‖ ^ 2 = ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * b i := by
      rw [show F k i = (Real.sqrt (b i) : ℂ) * (star (u k) ⬝ᵥ fTilde i) by
          dsimp [F, u, b, fTilde]
          rw [← dotProduct_userVec_col_eq D (dpcSumRateRecoverFu D.userVec YStar dStar) k i,
            dpcSumRateRecoverFu_def]
          simp only [dotProduct, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hprops i).1, mul_comm]
    rcases eq_or_lt_of_le (hd k) with hdk0 | hdk_pos
    · rw [dpcSINR_def, hnorm_sq k, (hprops k).2.1 hdk0.symm, mul_zero, zero_div]
      dsimp [γ_ul]; rw [macMMSESINR_def, ← hdk0, zero_mul]
    · obtain ⟨_, heq⟩ := (hprops k).2.2 hdk_pos
      have hγ_pos : 0 < γ_ul k := by
        dsimp [γ_ul]; rw [macMMSESINR_def, macMMSEFilter_def]
        exact mul_pos hdk_pos ((posDef_dpcDualMatrixStep u hY hd k).inv.re_dotProduct_pos (hu k))
      have hden_pos : 0 < (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) one_pos
      rw [dpcSINR_def, div_eq_iff hden_pos.ne']; simp_rw [hnorm_sq]
      have hmul := congrArg (γ_ul k * ·) heq
      have hcancel : γ_ul k * ((1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * b k) =
          ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * b k := by field_simp [hγ_pos.ne']
      linarith
  exact ⟨hsinr, by rw [show dpcSINR F = γ_ul from funext hsinr,
    sumRate_macMMSESINR_eq_macRateObj u hY hd]⟩

/-- When `(1 - F_u * F_uᴴ).PosSemidef` holds for
`F_u := dpcSumRateRecoverFu D.userVec YStar dStar`, `F := D.userMatrix * F_u` satisfies the
downlink power constraint `tbfFFConstraint R_h F` and achieves
`sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar`. -/
theorem tbfFFConstraint_mul_dpcSumRateRecoverFu {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {YStar : Matrix (Fin D.r) (Fin D.r) ℂ} (hY : YStar.PosDef)
    {dStar : Fin K → ℝ} (hd : ∀ k, 0 ≤ dStar k) (hu : ∀ k, D.userVec k ≠ 0)
    (hFu : (1 - dpcSumRateRecoverFu D.userVec YStar dStar *
      (dpcSumRateRecoverFu D.userVec YStar dStar)ᴴ).PosSemidef) :
    let F := D.userMatrix * dpcSumRateRecoverFu D.userVec YStar dStar
    tbfFFConstraint R_h F ∧ (∀ k : Fin K, dpcSINR F k = macMMSESINR D.userVec YStar dStar k) ∧
      sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar := by
  intro F; obtain ⟨hsinr, hsum⟩ := dpcSINR_mul_dpcSumRateRecoverFu_eq D hY hd hu
  exact ⟨(D.tbfFFConstraint_iff_exists_reduced F).mpr ⟨_, hFu, rfl⟩, hsinr, hsum⟩

/-- Saddle-point KKT optimality system for `(YStar, dStar)` on `omega2 r × Δ_K` with respect to
`macRateObj u`. -/
def dpcSumRateKKT {r K : ℕ} (u : Fin K → Fin r → ℂ) (YStar : Matrix (Fin r) (Fin r) ℂ)
    (dStar : Fin K → ℝ) (η ν : ℝ) (φ : Fin K → ℝ) : Prop := YStar ∈ omega2 r ∧ YStar.PosDef ∧
    (∀ k, 0 ≤ dStar k) ∧ ∑ k : Fin K, dStar k = 1 ∧
    (YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ - YStar⁻¹ +
      (ν : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) = 0 ∧ ∀ j : Fin K, 0 ≤ φ j ∧ φ j * dStar j = 0 ∧
      (star (u j) ⬝ᵥ
        ((YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ *ᵥ u j)).re -
        η + φ j = 0

/-- Definitional expansion of `dpcSumRateKKT`. -/
theorem dpcSumRateKKT_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (YStar : Matrix (Fin r) (Fin r) ℂ)
    (dStar : Fin K → ℝ) (η ν : ℝ) (φ : Fin K → ℝ) : dpcSumRateKKT u YStar dStar η ν φ ↔
      YStar ∈ omega2 r ∧ YStar.PosDef ∧ (∀ k, 0 ≤ dStar k) ∧ ∑ k : Fin K, dStar k = 1 ∧
      (YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ - YStar⁻¹ +
        (ν : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) = 0 ∧ ∀ j : Fin K, 0 ≤ φ j ∧ φ j * dStar j = 0 ∧
        (star (u j) ⬝ᵥ
          ((YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k)))⁻¹ *ᵥ u j)).re -
          η + φ j = 0 := by rw [dpcSumRateKKT]

/-- Complete primal recovery from any saddle-point KKT solution `(YStar, dStar)` satisfying
`dpcSumRateKKT`: `F_u := dpcSumRateRecoverFu D.userVec YStar dStar` satisfies `F_u * F_uᴴ = 1`
(hence `(1 - F_u * F_uᴴ).PosSemidef`), and `F := D.userMatrix * F_u` satisfies
`tbfFFConstraint R_h F`, `dpcSINR F k = macMMSESINR D.userVec YStar dStar k`, and
`sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar`. -/
theorem recover_from_dpcSumRateKKT {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {YStar : Matrix (Fin D.r) (Fin D.r) ℂ}
    {dStar : Fin K → ℝ} {η ν : ℝ} {φ : Fin K → ℝ}
    (hkkt : dpcSumRateKKT D.userVec YStar dStar η ν φ) (hu : ∀ k, D.userVec k ≠ 0) :
    let F_u := dpcSumRateRecoverFu D.userVec YStar dStar
    let F := D.userMatrix * F_u
    F_u * F_uᴴ = 1 ∧ (1 - F_u * F_uᴴ).PosSemidef ∧ tbfFFConstraint R_h F ∧
      (∀ k : Fin K, dpcSINR F k = macMMSESINR D.userVec YStar dStar k) ∧
      sumRate (dpcSINR F) = macRateObj D.userVec YStar dStar := by
  intro F_u F
  rcases (dpcSumRateKKT_def D.userVec YStar dStar η ν φ).mp hkkt with
    ⟨hY_mem, hY_pd, hd_nn, hsum1, hkkt_Y, hkkt_d⟩
  let u := D.userVec; let fTilde := macMMSEFilter u YStar dStar
  let γ_ul := macMMSESINR u YStar dStar; let M := macPrefixMat u YStar dStar
  let M_K := YStar + ∑ k : Fin K, dStar k • Matrix.vecMulVec (u k) (star (u k))
  let w : Fin K → ℝ := fun k ↦ dStar k / (1 + γ_ul k)
  let b := dpcSumRateRecoverScalars u YStar dStar
  have hMK_pd : M_K.PosDef := hY_pd.add_posSemidef (posSemidef_sum_rankOne _ u fun k _ ↦ hd_nn k)
  have hM_pd (m : ℕ) : (M m).PosDef := posDef_macPrefixMat u hY_pd hd_nn m
  have hfT_step (j : Fin K) : fTilde j = (M j)⁻¹ *ᵥ u j := by
    dsimp [fTilde, M]; rw [macMMSEFilter_def, ← macPrefixMat_eq_step]
  have hγ_step (j : Fin K) : γ_ul j = dStar j * (star (u j) ⬝ᵥ fTilde j).re := by
    dsimp [γ_ul, fTilde]; rw [macMMSESINR_def]
  have hMK_re (k : Fin K) : (star (u k) ⬝ᵥ (M_K⁻¹ *ᵥ u k)).re = η - φ k := by
    have h := (hkkt_d k).2.2
    change (star (u k) ⬝ᵥ (M_K⁻¹ *ᵥ u k)).re - η + φ k = 0 at h; linarith
  obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀ : Fin K, 0 < dStar j₀ := by
    by_contra hno; push Not at hno; simp [fun k ↦ le_antisymm (hno k) (hd_nn k)] at hsum1
  have hη_pos : 0 < η := by
    have hφ0 : φ j₀ = 0 := (mul_eq_zero.mp (hkkt_d j₀).2.1).resolve_right hj₀_pos.ne'
    have hq : 0 < (star (u j₀) ⬝ᵥ (M_K⁻¹ *ᵥ u j₀)).re := hMK_pd.inv.re_dotProduct_pos (hu j₀)
    linarith [hMK_re j₀]
  have hν_eq_η : ν = η := by
    let _ : Invertible YStar := hY_pd.isUnit.invertible
    let _ : Invertible M_K := hMK_pd.isUnit.invertible
    have htr1 := congrArg Matrix.trace (by rw [hkkt_Y, Matrix.zero_mul] :
      (M_K⁻¹ - YStar⁻¹ + (ν : ℂ) • 1) * YStar = 0)
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.inv_mul_of_invertible, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
      (mem_omega2_iff.mp hY_mem).2, smul_eq_mul, mul_one, Matrix.trace_zero,
      Fintype.card_fin] at htr1
    have htr2 := congrArg Matrix.trace (by
      simpa only [M_K, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul] using
        Matrix.inv_mul_of_invertible M_K :
      M_K⁻¹ * YStar + ∑ k : Fin K, dStar k • (M_K⁻¹ * Matrix.vecMulVec (u k) (star (u k))) = 1)
    rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr2
    have hterm_tr (k : Fin K) :
        (dStar k • (M_K⁻¹ * Matrix.vecMulVec (u k) (star (u k)))).trace =
          ((dStar k * (η - φ k) : ℝ) : ℂ) := by
      have htr_r1 : (M_K⁻¹ * Matrix.vecMulVec (u k) (star (u k))).trace =
          star (u k) ⬝ᵥ (M_K⁻¹ *ᵥ u k) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Matrix.trace_smul, Complex.real_smul, htr_r1,
        (Complex.ext rfl (im_dotProduct_inv_mulVec_eq_zero hMK_pd (u k)) :
          star (u k) ⬝ᵥ (M_K⁻¹ *ᵥ u k) = ((star (u k) ⬝ᵥ (M_K⁻¹ *ᵥ u k)).re : ℂ)), hMK_re k]
      push_cast; ring
    simp_rw [hterm_tr] at htr2
    rw [← Complex.ofReal_sum, show ∑ k : Fin K, dStar k * (η - φ k) = η by
      rw [show ∑ k : Fin K, dStar k * (η - φ k) =
            η * ∑ k : Fin K, dStar k - ∑ k : Fin K, φ k * dStar k by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ η,
            mul_comm _ (φ _)],
        hsum1, Finset.sum_eq_zero fun k _ ↦ (hkkt_d k).2.1, mul_one, sub_zero]] at htr2
    exact Complex.ofReal_injective (by linear_combination htr1 - htr2)
  have hν_pos : 0 < ν := hν_eq_η ▸ hη_pos
  have hstep_inv (n : ℕ) (hn : n < K) : (M n)⁻¹ - (M (n + 1))⁻¹ =
        w ⟨n, hn⟩ • Matrix.vecMulVec (fTilde ⟨n, hn⟩) (star (fTilde ⟨n, hn⟩)) := by
    let k : Fin K := ⟨n, hn⟩
    let _ : Invertible (M n) := (hM_pd n).isUnit.invertible
    let _ : Invertible (M (n + 1)) := (hM_pd (n + 1)).isUnit.invertible
    have hfT_eq : fTilde k = (M n)⁻¹ *ᵥ u k := hfT_step k
    have him : (star (u k) ⬝ᵥ fTilde k).im = 0 :=
      hfT_eq ▸ im_dotProduct_inv_mulVec_eq_zero (hM_pd n) (u k)
    have hMsucc_fT : M (n + 1) *ᵥ fTilde k = ((1 + γ_ul k : ℝ) : ℂ) • u k := by
      dsimp [M]; rw [macPrefixMat_succ u YStar dStar n hn, Matrix.add_mulVec, hfT_eq,
        Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, Matrix.smul_mulVec,
        mulVec_vecMulVec_self, ← hfT_eq,
        (Complex.ext rfl him : star (u k) ⬝ᵥ fTilde k = ((star (u k) ⬝ᵥ fTilde k).re : ℂ)),
        hγ_step]; ext i; simp [Complex.real_smul]; ring
    have h1γ_pos : 0 < 1 + γ_ul k := by linarith [macMMSESINR_nonneg u hY_pd hd_nn k]
    have hMsucc_inv_u : (M (n + 1))⁻¹ *ᵥ u k = (((1 + γ_ul k)⁻¹ : ℝ) : ℂ) • fTilde k := by
      have h1 := congrArg ((((1 + γ_ul k)⁻¹ : ℝ) : ℂ) • ·)
        (congrArg (M (n + 1))⁻¹.mulVec hMsucc_fT)
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
        Matrix.mulVec_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1γ_pos.ne',
        Complex.ofReal_one, one_smul] at h1; exact h1.symm
    rw [show (M n)⁻¹ - (M (n + 1))⁻¹ =
        (M (n + 1))⁻¹ * (dStar k • Matrix.vecMulVec (u k) (star (u k))) * (M n)⁻¹ by
      rw [show (M n)⁻¹ - (M (n + 1))⁻¹ = (M (n + 1))⁻¹ * (M (n + 1) - M n) * (M n)⁻¹ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]]
      dsimp [M]; rw [macPrefixMat_succ u YStar dStar n hn, add_sub_cancel_left],
      Matrix.mul_smul, Matrix.smul_mul, ← (hM_pd n).inv.isHermitian.eq, ← vecMulVec_mulVec_star,
      hMsucc_inv_u, ← hfT_eq, Matrix.smul_vecMulVec]
    ext i j
    simp only [w, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have htel (m : ℕ) (hm : m ≤ K) : (M m)⁻¹ - M_K⁻¹ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ m ≤ (i : ℕ)),
          w i • Matrix.vecMulVec (fTilde i) (star (fTilde i)) := by
    rw [show M_K = M K by simp [M, macPrefixMat, M_K], ← sum_Ico_sub_inv M hm]; symm
    exact Finset.sum_bij (fun (i : Fin K) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
      (fun i _ ↦ (hstep_inv i i.isLt).symm)
  let c : Fin K → ℝ := fun k ↦ w k / ν
  have hb_eq_c : ∀ k : Fin K, b k = c k := by
    have hprops : ∀ k : Fin K, 0 ≤ b k ∧ (dStar k = 0 → b k = 0) ∧ (0 < dStar k → 0 < b k ∧
        (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * b k -
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * b i = 1) :=
      dpcSumRateRecoverScalars_properties u hY_pd hd_nn hu
    have hrec : ∀ n : ℕ, ∀ k : Fin K, K - (k : ℕ) ≤ n → b k = c k := by
      intro n; induction n with
      | zero => intro k hk; omega
      | succ n ih =>
        intro k hk
        rcases eq_or_lt_of_le (hd_nn k) with hdk0 | hdk_pos
        · rw [(hprops k).2.1 hdk0.symm]; simp [c, w, ← hdk0]
        · have hφ_k : φ k = 0 := (mul_eq_zero.mp (hkkt_d k).2.1).resolve_right hdk_pos.ne'
          have hrel := congrArg (fun X : Matrix (Fin D.r) (Fin D.r) ℂ ↦
            (star (u k) ⬝ᵥ (X *ᵥ u k)).re) (htel k k.isLt.le)
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hMK_re k, hφ_k, sub_zero,
            ← hfT_step, show Finset.univ.filter (fun i : Fin K ↦ (k : ℕ) ≤ (i : ℕ)) =
              insert k (Finset.univ.filter (k < ·)) by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.lt_def, Fin.ext_iff]; omega,
            Finset.sum_insert (by simp : k ∉ _), Matrix.add_mulVec, dotProduct_add,
            Complex.add_re, re_dotProduct_smul_vecMulVec, Matrix.sum_mulVec, dotProduct_sum,
            Complex.re_sum, norm_star_dotProduct_comm] at hrel
          have hrel' : (star (u k) ⬝ᵥ fTilde k).re - η = w k * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 +
              ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * w i :=
            hrel.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
              rw [re_dotProduct_smul_vecMulVec, norm_star_dotProduct_comm, mul_comm]))
          have hq_pos : 0 < (star (u k) ⬝ᵥ fTilde k).re :=
            hfT_step k ▸ (hM_pd k).inv.re_dotProduct_pos (hu k)
          have hγ_pos : 0 < γ_ul k := hγ_step k ▸ mul_pos hdk_pos hq_pos
          have hleft_id : (star (u k) ⬝ᵥ fTilde k).re - w k * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 =
              (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * w k := by
            rw [show ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 = ((star (u k) ⬝ᵥ fTilde k).re) ^ 2 by
                rw [hfT_step k]; exact norm_sq_dotProduct_inv_mulVec (hM_pd k) (u k),
              show w k = dStar k / (1 + γ_ul k) from rfl, hγ_step]
            field_simp [hdk_pos.ne', hq_pos.ne',
              (show 0 < 1 + dStar k * (star (u k) ⬝ᵥ fTilde k).re by positivity).ne']; ring
          have hc_eq : (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * c k -
              ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * c i = 1 := by
            rw [show (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * c k -
                ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * c i =
                ((1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * w k -
                  ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * w i) / ν by
              dsimp [c]; rw [sub_div, Finset.sum_div, mul_div_assoc]; congr 1
              exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm,
              (by linarith [hleft_id, hrel', hν_eq_η] :
                (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 * w k -
                  ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ fTilde i‖ ^ 2 * w i = ν),
              div_self hν_pos.ne']
          obtain ⟨_, hb_lin⟩ := (hprops k).2.2 hdk_pos
          rw [Finset.sum_congr rfl fun i hi ↦ by
            have hki : k < i := (Finset.mem_filter.mp hi).2; rw [ih i (by omega)]] at hb_lin
          have hcoef_pos : 0 < (1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2 :=
            mul_pos (one_div_pos.mpr hγ_pos)
              (sq_pos_of_pos (hq_pos.trans_le (Complex.re_le_norm _)))
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
            ((1 / γ_ul k) * ‖star (u k) ⬝ᵥ fTilde k‖ ^ 2) * (b k - c k) = 0)).resolve_left
            hcoef_pos.ne')
    exact fun k ↦ hrec K k (by omega)
  have hFu_mul : F_u * F_uᴴ = 1 := by
    have hsum_vec :
        F_u * F_uᴴ = ∑ k : Fin K, b k • Matrix.vecMulVec (fTilde k) (star (fTilde k)) := by
      dsimp [F_u, fTilde, b, u]; ext i j
      simp only [dpcSumRateRecoverFu_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Complex.real_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', ← mul_assoc, mul_right_comm _ (fTilde k i),
        show (Real.sqrt (b k) : ℂ) * star ((Real.sqrt (b k) : ℂ)) = (b k : ℂ) by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt ((dpcSumRateRecoverScalars_properties u hY_pd hd_nn hu k).1)],
        mul_assoc]; rfl
    have htel0 := htel 0 (Nat.zero_le K)
    rw [show M 0 = YStar by simp [M, macPrefixMat],
      show Finset.univ.filter (fun i : Fin K ↦ 0 ≤ (i : ℕ)) = Finset.univ by ext i; simp] at htel0
    rw [hsum_vec, show ∑ k : Fin K, b k • Matrix.vecMulVec (fTilde k) (star (fTilde k)) =
        ν⁻¹ • ∑ k : Fin K, w k • Matrix.vecMulVec (fTilde k) (star (fTilde k)) by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hb_eq_c k, smul_smul]; dsimp [c]; congr 1; ring, ← htel0,
      show YStar⁻¹ - M_K⁻¹ = ν • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) by
        ext i j; have hij := congrFun (congrFun hkkt_Y i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Complex.real_smul, Matrix.zero_apply] at hij ⊢; linear_combination -hij,
      smul_smul, inv_mul_cancel₀ hν_pos.ne', one_smul]
  have hFu_psd : (1 - F_u * F_uᴴ).PosSemidef := by
    rw [hFu_mul, sub_self]; exact Matrix.PosSemidef.zero
  obtain ⟨hFF, hsinr, hsum⟩ := tbfFFConstraint_mul_dpcSumRateRecoverFu D hY_pd hd_nn hu hFu_psd
  exact ⟨hFu_mul, hFu_psd, hFF, hsinr, hsum⟩

end DualityAndRecovery

end Papers.arxiv_2109_00779

end
