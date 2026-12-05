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

public import Papers.arxiv_2112_02335.Minorization
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Remark 1 Directional-Derivative Matching and Self-LDR Gradient Counterexample

This module formalizes Section III Remark 1 (`main.tex:626–628`) of `arXiv:2112.02335v11`:

1. **Single-link directional-derivative matching under vanishing self-LDR**:
   `hasDerivAt_ulSingleLinkMinorizer_and_covGlobalWSR` (when `k_ul b k_b = 0` and
   `beta_bs b = 0`) and `hasDerivAt_dlSingleLinkMinorizer_and_covGlobalWSR` (when `k_bs b = 0`
   and `beta_dl b j_b = 0`).
2. **Unconditional DC directional-derivative matching**: `hasDerivAt_dcGlobalMinorizer` proves
   that `dcGlobalMinorizer` and `covGlobalWSR` share the same directional derivative along every
   simultaneous Hermitian perturbation `(dT, dQ)` for all `k, β ≥ 0`.
3. **Self-LDR Remark 1 gradient-equality counterexample**: `erratum_selfLDR_gradient_mismatch`
   exhibits a 1-cell network with `k_ul = 1 > 0` where `ulSingleLinkMinorizer` and `covGlobalWSR`
   have distinct directional derivatives `1/3 ≠ 1/6` along `H = 1`.
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

/-! ### 1. Matrix log-determinant and affine covariance perturbation helpers -/

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hpos := (det_eq_coe_re_and_pos_of_posDef hA).2; simp [h0] at hpos

private lemma reTrace_complex_real_smul {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    reTrace ((c : ℂ) • M) = c * reTrace M := by
  rw [reTrace_def, reTrace_def, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma eventually_posDef_add_smul {n : Type*} [Finite n] {W H : Matrix n n ℂ}
    (hW : W.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t : ℝ in nhds 0, (W + (t : ℂ) • H).PosDef := by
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

private lemma isHermitian_real_smul {n : Type*} {c : ℝ} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : ((c : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]

private lemma isHermitian_mul_mul_conjTranspose {m n : Type*} [Fintype m]
    (H : Matrix n m ℂ) {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    (H * M * Hᴴ).IsHermitian := by
  simpa [conjTranspose_conjTranspose] using Matrix.isHermitian_conjTranspose_mul_mul Hᴴ hM

private lemma isHermitian_finset_sum {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f (fun M : Matrix n n ℂ ↦ M.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero hf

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

private lemma hasDerivAt_logReDet_inv_mul_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ B₀ P_A P_B : Matrix n n ℂ} (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hPA : P_A.IsHermitian) (hPB : P_B.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ logReDet ((B₀ + (t : ℂ) • P_B)⁻¹ * (A₀ + (t : ℂ) • P_A)))
      (reTrace (A₀⁻¹ * P_A) - reTrace (B₀⁻¹ * P_B)) 0 := by
  have hd :=
    (hasDerivAt_logReDet_add_smul hA₀ P_A).fun_sub (hasDerivAt_logReDet_add_smul hB₀ P_B)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_posDef_add_smul hB₀ hPB, eventually_posDef_add_smul hA₀ hPA] with t
    htB htA
  exact logReDet_inv_mul_of_posDef htB htA

private lemma hasDerivAt_dcMinorizer_term {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ B₀ : Matrix n n ℂ} (hA₀ : A₀.PosDef) (P_A P_B : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ ↦ logReDet (A₀ + (t : ℂ) • P_A) - logReDet B₀ -
        reTrace (B₀⁻¹ * ((B₀ + (t : ℂ) • P_B) - B₀)))
      (reTrace (A₀⁻¹ * P_A) - reTrace (B₀⁻¹ * P_B)) 0 := by
  have hd1 := (hasDerivAt_logReDet_add_smul hA₀ P_A).sub_const (logReDet B₀)
  have hd2 : HasDerivAt (fun t : ℝ ↦ reTrace (B₀⁻¹ * ((B₀ + (t : ℂ) • P_B) - B₀)))
      (reTrace (B₀⁻¹ * P_B)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * reTrace (B₀⁻¹ * P_B)) (reTrace (B₀⁻¹ * P_B)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (reTrace (B₀⁻¹ * P_B))
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left, Matrix.mul_smul, reTrace_complex_real_smul]
  exact hd1.sub hd2

/-! ### 2. Remark 1 single-link directional-derivative matching under vanishing self-LDR -/

/-- Under vanishing active-link self-LDR (`k_ul b k_b = 0` and `beta_bs b = 0`),
`ulSingleLinkMinorizer` and `covGlobalWSR` share the same directional derivative at `t = 0` along
any Hermitian perturbation `T_{k_b} + (t : ℂ) • H`. -/
theorem hasDerivAt_ulSingleLinkMinorizer_and_covGlobalWSR (net : MulticellFDNetwork)
    (F : CombinerFamily net) {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (k_b : Fin (net.U_b b))
    (hk0 : net.k_ul b k_b = 0) (hb0 : net.beta_bs b = 0)
    {H : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ} (hH : H.IsHermitian) :
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦
        ulSingleLinkMinorizer net F T_hat Q_hat b k_b (T_hat b k_b + (t : ℂ) • H)) d 0 ∧
      HasDerivAt (fun t : ℝ ↦
        covGlobalWSR net F (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat) d 0 := by
  let R_int := ulInterferenceCov net F T_hat Q_hat b k_b
  let R_tot := ulTotalCov net F T_hat Q_hat b
  let M_sig := (F b)ᴴ * (net.H_ul b k_b * H * (net.H_ul b k_b)ᴴ) * F b
  have hR_int : R_int.PosDef := posDef_ulInterferenceCov net hT hQ (hF b) k_b
  have hR_tot : R_tot.PosDef := posDef_ulTotalCov net hT hQ (hF b)
  have hM_sig : M_sig.IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul (F b)
      (isHermitian_mul_mul_conjTranspose (net.H_ul b k_b) hH)
  have hd_sig : HasDerivAt
      (fun t : ℝ ↦ logReDet (1 + sigmaUL1 net F T_hat Q_hat b k_b * (T_hat b k_b + (t : ℂ) • H)))
      (reTrace (R_tot⁻¹ * M_sig)) 0 := by
    have hd_tot := (hasDerivAt_logReDet_add_smul hR_tot M_sig).sub_const (logReDet R_int)
    refine hd_tot.congr_of_eventuallyEq ?_
    filter_upwards [eventually_posDef_add_smul hR_tot hM_sig] with t ht
    rw [← logReDet_inv_mul_of_posDef hR_int ht, ← ulLogReDet_eq_sigmaUL1 net F hT hQ (hF b) k_b]
    congr 2
    have hsplit : R_int + (F b)ᴴ * (net.H_ul b k_b * (T_hat b k_b + (t : ℂ) • H) *
        (net.H_ul b k_b)ᴴ) * F b = R_tot + (t : ℂ) • M_sig := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, ← add_assoc,
        ulInterferenceCov_add_signal net F T_hat Q_hat b k_b, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit]
  have hd_dir : HasDerivAt (fun t : ℝ ↦
      ulWeightedRate net F (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat b k_b)
      (net.w_ul b k_b * reTrace (R_tot⁻¹ * M_sig)) 0 := by
    refine (hd_sig.const_mul (net.w_ul b k_b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ulWeightedRate_def, ← ulInterferenceCov_add_signal net F _ Q_hat b k_b,
      ulInterferenceCov_updateULCov_self_eq net F T_hat Q_hat b k_b hk0 hb0 _,
      updateULCov_self, ulLogReDet_eq_sigmaUL1 net F hT hQ (hF b) k_b]
  have hd_int := hasDerivAt_ulInterferenceWSR net F hT hQ hF b k_b hH
  have hd_wsr : HasDerivAt (fun t : ℝ ↦
      covGlobalWSR net F (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat)
      (net.w_ul b k_b * reTrace (R_tot⁻¹ * M_sig) -
        reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H)) 0 := by
    refine ((hd_int.fun_add hd_dir).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦
      reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b *
        ((T_hat b k_b + (t : ℂ) • H) - T_hat b k_b)))
      (reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦
        t * reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H))
        (reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const
        (reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left, Matrix.mul_smul, reTrace_complex_real_smul]
  have hd_min : HasDerivAt (fun t : ℝ ↦
      ulSingleLinkMinorizer net F T_hat Q_hat b k_b (T_hat b k_b + (t : ℂ) • H))
      (net.w_ul b k_b * reTrace (R_tot⁻¹ * M_sig) -
        reTrace (ulTotalInterferenceGrad net F T_hat Q_hat b k_b * H)) 0 := by
    refine (((((hd_sig.const_mul (net.w_ul b k_b)).const_add
        (covGlobalWSR net F T_hat Q_hat -
          ulWeightedRate net F T_hat Q_hat b k_b)).fun_sub hd_lin).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    rw [ulSingleLinkMinorizer_def]
  exact ⟨_, hd_min, hd_wsr⟩

/-- Under vanishing active-link self-LDR (`k_bs b = 0` and `beta_dl b j_b = 0`),
`dlSingleLinkMinorizer` and `covGlobalWSR` share the same directional derivative at `t = 0` along
any Hermitian perturbation `Q_{j_b} + (t : ℂ) • H`. -/
theorem hasDerivAt_dlSingleLinkMinorizer_and_covGlobalWSR (net : MulticellFDNetwork)
    (F : CombinerFamily net) {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec) (b : Fin net.B) (j_b : Fin (net.D_b b))
    (hk0 : net.k_bs b = 0) (hb0 : net.beta_dl b j_b = 0)
    {H : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ} (hH : H.IsHermitian) :
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦
        dlSingleLinkMinorizer net F T_hat Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H)) d 0 ∧
      HasDerivAt (fun t : ℝ ↦
        covGlobalWSR net F T_hat (updateDLCov Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H))) d 0 := by
  let R_int := dlInterferenceCov net T_hat Q_hat b j_b
  let R_tot := dlTotalCov net T_hat Q_hat b j_b
  let M_sig := net.H_dl b j_b * H * (net.H_dl b j_b)ᴴ
  have hR_int : R_int.PosDef := posDef_dlInterferenceCov net hT hQ b j_b
  have hR_tot : R_tot.PosDef := posDef_dlTotalCov net hT hQ b j_b
  have hM_sig : M_sig.IsHermitian := isHermitian_mul_mul_conjTranspose (net.H_dl b j_b) hH
  have hd_sig : HasDerivAt
      (fun t : ℝ ↦ logReDet (1 + sigmaDL1 net T_hat Q_hat b j_b * (Q_hat b j_b + (t : ℂ) • H)))
      (reTrace (R_tot⁻¹ * M_sig)) 0 := by
    have hd_tot := (hasDerivAt_logReDet_add_smul hR_tot M_sig).sub_const (logReDet R_int)
    refine hd_tot.congr_of_eventuallyEq ?_
    filter_upwards [eventually_posDef_add_smul hR_tot hM_sig] with t ht
    have hdir := logReDet_direct_eq_sigma hR_int (net.H_dl b j_b) (Q_hat b j_b + (t : ℂ) • H)
    rw [← sigmaDL1_def] at hdir
    rw [← logReDet_inv_mul_of_posDef hR_int ht, ← hdir]
    congr 2
    have hsplit : R_int + net.H_dl b j_b * (Q_hat b j_b + (t : ℂ) • H) * (net.H_dl b j_b)ᴴ =
        R_tot + (t : ℂ) • M_sig := by
      rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc,
        dlInterferenceCov_add_signal net T_hat Q_hat b j_b,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit]
  have hd_dir : HasDerivAt (fun t : ℝ ↦
      dlWeightedRate net T_hat (updateDLCov Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H)) b j_b)
      (net.w_dl b j_b * reTrace (R_tot⁻¹ * M_sig)) 0 := by
    refine (hd_sig.const_mul (net.w_dl b j_b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hdir := logReDet_direct_eq_sigma hR_int (net.H_dl b j_b) (Q_hat b j_b + (t : ℂ) • H)
    rw [← sigmaDL1_def] at hdir
    rw [dlWeightedRate_def, ← dlInterferenceCov_add_signal net T_hat _ b j_b,
      dlInterferenceCov_updateDLCov_self_eq net T_hat Q_hat b j_b hk0 hb0 _,
      updateDLCov_self, hdir]
  have hd_int := hasDerivAt_dlInterferenceWSR net F hT hQ hF b j_b hH
  have hd_wsr : HasDerivAt (fun t : ℝ ↦
      covGlobalWSR net F T_hat (updateDLCov Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H)))
      (net.w_dl b j_b * reTrace (R_tot⁻¹ * M_sig) -
        reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H)) 0 := by
    refine ((hd_int.fun_add hd_dir).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦
      reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b *
        ((Q_hat b j_b + (t : ℂ) • H) - Q_hat b j_b)))
      (reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦
        t * reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H))
        (reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const
        (reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_left, Matrix.mul_smul, reTrace_complex_real_smul]
  have hd_min : HasDerivAt (fun t : ℝ ↦
      dlSingleLinkMinorizer net F T_hat Q_hat b j_b (Q_hat b j_b + (t : ℂ) • H))
      (net.w_dl b j_b * reTrace (R_tot⁻¹ * M_sig) -
        reTrace (dlTotalInterferenceGrad net F T_hat Q_hat b j_b * H)) 0 := by
    refine (((((hd_sig.const_mul (net.w_dl b j_b)).const_add
        (covGlobalWSR net F T_hat Q_hat -
          dlWeightedRate net T_hat Q_hat b j_b)).fun_sub hd_lin).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp only
    rw [dlSingleLinkMinorizer_def]
  exact ⟨_, hd_min, hd_wsr⟩

/-! ### 3. Unconditional directional-derivative matching for `dcGlobalMinorizer` -/

private lemma add_smul_diagonal_diag {n : Type*} [DecidableEq n] (k : ℝ) (t : ℂ)
    (X Y : Matrix n n ℂ) :
    (X + t • Y) + (k : ℂ) • Matrix.diagonal (X + t • Y).diag =
      (X + (k : ℂ) • Matrix.diagonal X.diag) + t • (Y + (k : ℂ) • Matrix.diagonal Y.diag) := by
  rw [diagonal_diag_add, diagonal_diag_smul, smul_add, smul_add, smul_comm (k : ℂ) t]; abel

private lemma conj_add_smul {m n : Type*} [Fintype m] (H : Matrix n m ℂ) (t : ℂ)
    (X Y : Matrix m m ℂ) :
    H * (X + t • Y) * Hᴴ = H * X * Hᴴ + t • (H * Y * Hᴴ) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def ulAntennaCovLinear (net : MulticellFDNetwork)
    (dT : ULCovFamily net) (dQ : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ :=
  ∑ c : Fin net.B,
    ((∑ k_c : Fin (net.U_b c),
      net.H_ul_bs b c k_c *
        (dT c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (dT c k_c).diag) *
        (net.H_ul_bs b c k_c)ᴴ) +
     net.H_bs_bs b c *
      (∑ j_c : Fin (net.D_b c),
        (dQ c j_c + (net.k_bs c : ℂ) • Matrix.diagonal (dQ c j_c).diag)) *
      (net.H_bs_bs b c)ᴴ)

private lemma isHermitian_ulAntennaCovLinear (net : MulticellFDNetwork)
    {dT : ULCovFamily net} {dQ : DLCovFamily net}
    (hdT : ∀ c k, (dT c k).IsHermitian) (hdQ : ∀ c j, (dQ c j).IsHermitian) (b : Fin net.B) :
    (ulAntennaCovLinear net dT dQ b).IsHermitian := by
  refine isHermitian_finset_sum _ _ fun c _ ↦ Matrix.IsHermitian.add ?_ ?_
  · refine isHermitian_finset_sum _ _ fun k_c _ ↦ isHermitian_mul_mul_conjTranspose _ ?_
    exact (hdT c k_c).add (isHermitian_real_smul (isHermitian_diagonal_diag (hdT c k_c)))
  · refine isHermitian_mul_mul_conjTranspose _ (isHermitian_finset_sum _ _ fun j_c _ ↦ ?_)
    exact (hdQ c j_c).add (isHermitian_real_smul (isHermitian_diagonal_diag (hdQ c j_c)))

private noncomputable def ulTotalCovLinear (net : MulticellFDNetwork) (F : CombinerFamily net)
    (dT : ULCovFamily net) (dQ : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ :=
  (F b)ᴴ * ulAntennaCovLinear net dT dQ b * F b +
    (net.beta_bs b : ℂ) • Matrix.diagonal (ulUndistortedCov net F dT dQ b).diag

private lemma isHermitian_ulTotalCovLinear (net : MulticellFDNetwork) (F : CombinerFamily net)
    {dT : ULCovFamily net} {dQ : DLCovFamily net}
    (hdT : ∀ c k, (dT c k).IsHermitian) (hdQ : ∀ c j, (dQ c j).IsHermitian) (b : Fin net.B) :
    (ulTotalCovLinear net F dT dQ b).IsHermitian := by
  refine Matrix.IsHermitian.add
    (Matrix.isHermitian_conjTranspose_mul_mul (F b) (isHermitian_ulAntennaCovLinear net hdT hdQ b))
    (isHermitian_real_smul (isHermitian_diagonal_diag ?_))
  rw [ulUndistortedCov_def, ulAntennaUndistortedCov_def]
  refine Matrix.isHermitian_conjTranspose_mul_mul (F b)
    (isHermitian_finset_sum _ _ fun c _ ↦ Matrix.IsHermitian.add
      (isHermitian_finset_sum _ _ fun k_c _ ↦ isHermitian_mul_mul_conjTranspose _ (hdT c k_c))
      (isHermitian_mul_mul_conjTranspose _ (isHermitian_finset_sum _ _ fun j_c _ ↦ hdQ c j_c)))

private lemma ulTotalCov_add_smul (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat dT : ULCovFamily net) (Q_hat dQ : DLCovFamily net) (b : Fin net.B) (t : ℂ) :
    ulTotalCov net F (T_hat + t • dT) (Q_hat + t • dQ) b =
      ulTotalCov net F T_hat Q_hat b + t • ulTotalCovLinear net F dT dQ b := by
  have hant : ulAntennaTotalCov net (T_hat + t • dT) (Q_hat + t • dQ) b =
      ulAntennaTotalCov net T_hat Q_hat b + t • ulAntennaCovLinear net dT dQ b := by
    rw [ulAntennaTotalCov_def, ulAntennaTotalCov_def]
    have hsum :
        (∑ c : Fin net.B,
          ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c *
              ((T_hat + t • dT) c k_c +
                (net.k_ul c k_c : ℂ) • Matrix.diagonal ((T_hat + t • dT) c k_c).diag) *
              (net.H_ul_bs b c k_c)ᴴ) +
           net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c), ((Q_hat + t • dQ) c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ)) =
        (∑ c : Fin net.B,
          ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c *
              (T_hat c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c).diag) *
              (net.H_ul_bs b c k_c)ᴴ) +
           net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c), (Q_hat c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ)) + t • ulAntennaCovLinear net dT dQ b := by
      rw [ulAntennaCovLinear, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hs1 : (∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c *
            ((T_hat + t • dT) c k_c +
              (net.k_ul c k_c : ℂ) • Matrix.diagonal ((T_hat + t • dT) c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ) =
          (∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c *
            (T_hat c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ) +
          t • ∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c *
            (dT c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (dT c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k_c _ ↦ ?_
        change net.H_ul_bs b c k_c * ((T_hat c k_c + t • dT c k_c) +
            (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c + t • dT c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ = _
        rw [add_smul_diagonal_diag, conj_add_smul]
      have hs2 : net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c), ((Q_hat + t • dQ) c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ =
          net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c), (Q_hat c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ +
          t • (net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c), (dQ c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal (dQ c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ) := by
        have hsumQ : (∑ j_c : Fin (net.D_b c), ((Q_hat + t • dQ) c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c j_c).diag)) =
            (∑ j_c : Fin (net.D_b c), (Q_hat c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c j_c).diag)) +
            t • ∑ j_c : Fin (net.D_b c), (dQ c j_c +
              (net.k_bs c : ℂ) • Matrix.diagonal (dQ c j_c).diag) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j_c _ ↦ ?_
          change (Q_hat c j_c + t • dQ c j_c) +
              (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c j_c + t • dQ c j_c).diag = _
          rw [add_smul_diagonal_diag]
        rw [hsumQ, conj_add_smul]
      rw [hs1, hs2, smul_add]; abel
    rw [hsum]; abel
  have hund : ulUndistortedCov net F (T_hat + t • dT) (Q_hat + t • dQ) b =
      ulUndistortedCov net F T_hat Q_hat b + t • ulUndistortedCov net F dT dQ b := by
    rw [ulUndistortedCov_def, ulUndistortedCov_def, ulUndistortedCov_def,
      ulAntennaUndistortedCov_def, ulAntennaUndistortedCov_def, ulAntennaUndistortedCov_def]
    have hsum : (∑ c : Fin net.B,
          ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * (T_hat + t • dT) c k_c *
              (net.H_ul_bs b c k_c)ᴴ) +
           net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), (Q_hat + t • dQ) c j_c) *
              (net.H_bs_bs b c)ᴴ)) =
        (∑ c : Fin net.B,
          ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * T_hat c k_c *
              (net.H_ul_bs b c k_c)ᴴ) +
           net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), Q_hat c j_c) *
              (net.H_bs_bs b c)ᴴ)) +
        t • ∑ c : Fin net.B,
          ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * dT c k_c *
              (net.H_ul_bs b c k_c)ᴴ) +
           net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), dQ c j_c) *
              (net.H_bs_bs b c)ᴴ) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hs1 : (∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * (T_hat + t • dT) c k_c *
            (net.H_ul_bs b c k_c)ᴴ) =
          (∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * T_hat c k_c *
            (net.H_ul_bs b c k_c)ᴴ) +
          t • ∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * dT c k_c *
            (net.H_ul_bs b c k_c)ᴴ := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k_c _ ↦ ?_
        change net.H_ul_bs b c k_c * (T_hat c k_c + t • dT c k_c) * (net.H_ul_bs b c k_c)ᴴ = _
        rw [conj_add_smul]
      have hs2 : net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), (Q_hat + t • dQ) c j_c) *
            (net.H_bs_bs b c)ᴴ =
          net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), Q_hat c j_c) * (net.H_bs_bs b c)ᴴ +
          t • (net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), dQ c j_c) * (net.H_bs_bs b c)ᴴ) := by
        have hq : (∑ j_c : Fin (net.D_b c), (Q_hat + t • dQ) c j_c) =
            (∑ j_c : Fin (net.D_b c), Q_hat c j_c) +
              t • ∑ j_c : Fin (net.D_b c), dQ c j_c := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j_c _ ↦ rfl
        rw [hq, conj_add_smul]
      rw [hs1, hs2, smul_add]; abel
    rw [hsum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [ulTotalCov_def, ulTotalCov_def, ulTotalCovLinear, hant, hund,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, diagonal_diag_add,
    diagonal_diag_smul, smul_add, smul_comm (net.beta_bs b : ℂ) t, smul_add]
  abel

private lemma ulInterferenceCov_add_smul (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat dT : ULCovFamily net) (Q_hat dQ : DLCovFamily net)
    (b : Fin net.B) (k : Fin (net.U_b b)) (t : ℂ) :
    ulInterferenceCov net F (T_hat + t • dT) (Q_hat + t • dQ) b k =
      ulInterferenceCov net F T_hat Q_hat b k +
        t • (ulTotalCovLinear net F dT dQ b -
          (F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b) := by
  have h1 := ulInterferenceCov_add_signal net F (T_hat + t • dT) (Q_hat + t • dQ) b k
  have h2 := ulInterferenceCov_add_signal net F T_hat Q_hat b k
  rw [ulTotalCov_add_smul] at h1
  have hsig : (F b)ᴴ * (net.H_ul b k * (T_hat + t • dT) b k * (net.H_ul b k)ᴴ) * F b =
      (F b)ᴴ * (net.H_ul b k * T_hat b k * (net.H_ul b k)ᴴ) * F b +
        t • ((F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b) := by
    change (F b)ᴴ * (net.H_ul b k * (T_hat b k + t • dT b k) * (net.H_ul b k)ᴴ) * F b = _
    rw [conj_add_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsig, ← h2] at h1
  have h1' :
      ulInterferenceCov net F (T_hat + t • dT) (Q_hat + t • dQ) b k +
          t • ((F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b) =
        ulInterferenceCov net F T_hat Q_hat b k + t • ulTotalCovLinear net F dT dQ b := by
    apply add_right_cancel
      (b := (F b)ᴴ * (net.H_ul b k * T_hat b k * (net.H_ul b k)ᴴ) * F b)
    calc
      _ = ulInterferenceCov net F (T_hat + t • dT) (Q_hat + t • dQ) b k +
            ((F b)ᴴ * (net.H_ul b k * T_hat b k * (net.H_ul b k)ᴴ) * F b +
              t • ((F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b)) := by abel
      _ = ulInterferenceCov net F T_hat Q_hat b k +
            (F b)ᴴ * (net.H_ul b k * T_hat b k * (net.H_ul b k)ᴴ) * F b +
            t • ulTotalCovLinear net F dT dQ b := h1
      _ = _ := by abel
  rw [smul_sub]
  calc
    _ = ulInterferenceCov net F (T_hat + t • dT) (Q_hat + t • dQ) b k +
          t • ((F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b) -
          t • ((F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b) := by abel
    _ = _ := by rw [h1']; abel

private noncomputable def dlTotalCovLinear (net : MulticellFDNetwork)
    (dT : ULCovFamily net) (dQ : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ :=
  (∑ c : Fin net.B,
    (net.H_bs_dl b j c *
      (∑ n_c : Fin (net.D_b c),
        (dQ c n_c + (net.k_bs c : ℂ) • Matrix.diagonal (dQ c n_c).diag)) *
      (net.H_bs_dl b j c)ᴴ +
     ∑ k_c : Fin (net.U_b c),
      net.H_ci b j c k_c *
        (dT c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (dT c k_c).diag) *
        (net.H_ci b j c k_c)ᴴ)) +
  (net.beta_dl b j : ℂ) • Matrix.diagonal (dlUndistortedCov net dT dQ b j).diag

private lemma isHermitian_dlTotalCovLinear (net : MulticellFDNetwork)
    {dT : ULCovFamily net} {dQ : DLCovFamily net}
    (hdT : ∀ c k, (dT c k).IsHermitian) (hdQ : ∀ c j, (dQ c j).IsHermitian)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlTotalCovLinear net dT dQ b j).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ (isHermitian_real_smul (isHermitian_diagonal_diag ?_))
  · refine isHermitian_finset_sum _ _ fun c _ ↦ Matrix.IsHermitian.add ?_ ?_
    · refine isHermitian_mul_mul_conjTranspose _ (isHermitian_finset_sum _ _ fun n_c _ ↦ ?_)
      exact (hdQ c n_c).add (isHermitian_real_smul (isHermitian_diagonal_diag (hdQ c n_c)))
    · refine isHermitian_finset_sum _ _ fun k_c _ ↦ isHermitian_mul_mul_conjTranspose _ ?_
      exact (hdT c k_c).add (isHermitian_real_smul (isHermitian_diagonal_diag (hdT c k_c)))
  · rw [dlUndistortedCov_def]
    refine isHermitian_finset_sum _ _ fun c _ ↦ Matrix.IsHermitian.add
      (isHermitian_mul_mul_conjTranspose _ (isHermitian_finset_sum _ _ fun n_c _ ↦ hdQ c n_c))
      (isHermitian_finset_sum _ _ fun k_c _ ↦ isHermitian_mul_mul_conjTranspose _ (hdT c k_c))

private lemma dlTotalCov_add_smul (net : MulticellFDNetwork)
    (T_hat dT : ULCovFamily net) (Q_hat dQ : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) (t : ℂ) :
    dlTotalCov net (T_hat + t • dT) (Q_hat + t • dQ) b j =
      dlTotalCov net T_hat Q_hat b j + t • dlTotalCovLinear net dT dQ b j := by
  have hund : dlUndistortedCov net (T_hat + t • dT) (Q_hat + t • dQ) b j =
      dlUndistortedCov net T_hat Q_hat b j + t • dlUndistortedCov net dT dQ b j := by
    rw [dlUndistortedCov_def, dlUndistortedCov_def, dlUndistortedCov_def, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hs1 : net.H_bs_dl b j c * (∑ n_c : Fin (net.D_b c), (Q_hat + t • dQ) c n_c) *
          (net.H_bs_dl b j c)ᴴ =
        net.H_bs_dl b j c * (∑ n_c : Fin (net.D_b c), Q_hat c n_c) * (net.H_bs_dl b j c)ᴴ +
        t • (net.H_bs_dl b j c * (∑ n_c : Fin (net.D_b c), dQ c n_c) *
          (net.H_bs_dl b j c)ᴴ) := by
      have hq : (∑ n_c : Fin (net.D_b c), (Q_hat + t • dQ) c n_c) =
          (∑ n_c : Fin (net.D_b c), Q_hat c n_c) +
            t • ∑ n_c : Fin (net.D_b c), dQ c n_c := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n_c _ ↦ rfl
      rw [hq, conj_add_smul]
    have hs2 : (∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c * (T_hat + t • dT) c k_c *
          (net.H_ci b j c k_c)ᴴ) =
        (∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c * T_hat c k_c * (net.H_ci b j c k_c)ᴴ) +
        t • ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c * dT c k_c * (net.H_ci b j c k_c)ᴴ := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k_c _ ↦ ?_
      change net.H_ci b j c k_c * (T_hat c k_c + t • dT c k_c) * (net.H_ci b j c k_c)ᴴ = _
      rw [conj_add_smul]
    rw [hs1, hs2, smul_add]; abel
  have hsum :
      (∑ c : Fin net.B,
        (net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), ((Q_hat + t • dQ) c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ +
         ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          ((T_hat + t • dT) c k_c +
            (net.k_ul c k_c : ℂ) • Matrix.diagonal ((T_hat + t • dT) c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ)) =
      (∑ c : Fin net.B,
        (net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), (Q_hat c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ +
         ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          (T_hat c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ)) +
      t • ∑ c : Fin net.B,
        (net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), (dQ c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (dQ c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ +
         ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          (dT c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (dT c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hs1 : net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), ((Q_hat + t • dQ) c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ =
        net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), (Q_hat c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ +
        t • (net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c), (dQ c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (dQ c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ) := by
      have hq : (∑ n_c : Fin (net.D_b c), ((Q_hat + t • dQ) c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal ((Q_hat + t • dQ) c n_c).diag)) =
          (∑ n_c : Fin (net.D_b c), (Q_hat c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c n_c).diag)) +
          t • ∑ n_c : Fin (net.D_b c), (dQ c n_c +
            (net.k_bs c : ℂ) • Matrix.diagonal (dQ c n_c).diag) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n_c _ ↦ ?_
        change (Q_hat c n_c + t • dQ c n_c) +
            (net.k_bs c : ℂ) • Matrix.diagonal (Q_hat c n_c + t • dQ c n_c).diag = _
        rw [add_smul_diagonal_diag]
      rw [hq, conj_add_smul]
    have hs2 : (∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          ((T_hat + t • dT) c k_c +
            (net.k_ul c k_c : ℂ) • Matrix.diagonal ((T_hat + t • dT) c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ) =
        (∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          (T_hat c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ) +
        t • ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c *
          (dT c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (dT c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k_c _ ↦ ?_
      change net.H_ci b j c k_c * ((T_hat c k_c + t • dT c k_c) +
          (net.k_ul c k_c : ℂ) • Matrix.diagonal (T_hat c k_c + t • dT c k_c).diag) *
          (net.H_ci b j c k_c)ᴴ = _
      rw [add_smul_diagonal_diag, conj_add_smul]
    rw [hs1, hs2, smul_add]; abel
  rw [dlTotalCov_def, dlTotalCov_def, dlTotalCovLinear, hsum, hund, diagonal_diag_add,
    diagonal_diag_smul, smul_add, smul_comm (net.beta_dl b j : ℂ) t, smul_add]
  abel

private lemma dlInterferenceCov_add_smul (net : MulticellFDNetwork)
    (T_hat dT : ULCovFamily net) (Q_hat dQ : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) (t : ℂ) :
    dlInterferenceCov net (T_hat + t • dT) (Q_hat + t • dQ) b j =
      dlInterferenceCov net T_hat Q_hat b j +
        t • (dlTotalCovLinear net dT dQ b j - net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ) := by
  have h1 := dlInterferenceCov_add_signal net (T_hat + t • dT) (Q_hat + t • dQ) b j
  have h2 := dlInterferenceCov_add_signal net T_hat Q_hat b j
  rw [dlTotalCov_add_smul] at h1
  have hsig : net.H_dl b j * (Q_hat + t • dQ) b j * (net.H_dl b j)ᴴ =
      net.H_dl b j * Q_hat b j * (net.H_dl b j)ᴴ +
        t • (net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ) := by
    change net.H_dl b j * (Q_hat b j + t • dQ b j) * (net.H_dl b j)ᴴ = _
    rw [conj_add_smul]
  rw [hsig, ← h2] at h1
  have h1' :
      dlInterferenceCov net (T_hat + t • dT) (Q_hat + t • dQ) b j +
          t • (net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ) =
        dlInterferenceCov net T_hat Q_hat b j + t • dlTotalCovLinear net dT dQ b j := by
    apply add_right_cancel (b := net.H_dl b j * Q_hat b j * (net.H_dl b j)ᴴ)
    calc
      _ = dlInterferenceCov net (T_hat + t • dT) (Q_hat + t • dQ) b j +
            (net.H_dl b j * Q_hat b j * (net.H_dl b j)ᴴ +
              t • (net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ)) := by abel
      _ = dlInterferenceCov net T_hat Q_hat b j +
            net.H_dl b j * Q_hat b j * (net.H_dl b j)ᴴ +
            t • dlTotalCovLinear net dT dQ b j := h1
      _ = _ := by abel
  rw [smul_sub]
  calc
    _ = dlInterferenceCov net (T_hat + t • dT) (Q_hat + t • dQ) b j +
          t • (net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ) -
          t • (net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ) := by abel
    _ = _ := by rw [h1']; abel

/-- For all non-negative LDR factors and any simultaneous Hermitian perturbations `(dT, dQ)`,
`dcGlobalMinorizer` and `covGlobalWSR` share the same directional derivative at `t = 0` along
`(T_hat + t • dT, Q_hat + t • dQ)`. -/
theorem hasDerivAt_dcGlobalMinorizer (net : MulticellFDNetwork) (F : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c k, (T_hat c k).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec)
    (dT : ULCovFamily net) (dQ : DLCovFamily net)
    (hdT : ∀ c k, (dT c k).IsHermitian) (hdQ : ∀ c j, (dQ c j).IsHermitian) :
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦
        dcGlobalMinorizer net F T_hat Q_hat (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ)) d 0 ∧
      HasDerivAt (fun t : ℝ ↦
        covGlobalWSR net F (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ)) d 0 := by
  let d_ul (b : Fin net.B) (k : Fin (net.U_b b)) : ℝ :=
    net.w_ul b k *
      (reTrace ((ulTotalCov net F T_hat Q_hat b)⁻¹ * ulTotalCovLinear net F dT dQ b) -
       reTrace ((ulInterferenceCov net F T_hat Q_hat b k)⁻¹ *
         (ulTotalCovLinear net F dT dQ b -
           (F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b)))
  let d_dl (b : Fin net.B) (j : Fin (net.D_b b)) : ℝ :=
    net.w_dl b j *
      (reTrace ((dlTotalCov net T_hat Q_hat b j)⁻¹ * dlTotalCovLinear net dT dQ b j) -
       reTrace ((dlInterferenceCov net T_hat Q_hat b j)⁻¹ *
         (dlTotalCovLinear net dT dQ b j - net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ)))
  have hul_wsr (b : Fin net.B) (k : Fin (net.U_b b)) :
      HasDerivAt (fun t : ℝ ↦
        ulWeightedRate net F (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ) b k)
        (d_ul b k) 0 := by
    have hPA := isHermitian_ulTotalCovLinear net F hdT hdQ b
    have hPB : (ulTotalCovLinear net F dT dQ b -
        (F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b).IsHermitian :=
      hPA.sub (Matrix.isHermitian_conjTranspose_mul_mul (F b)
        (isHermitian_mul_mul_conjTranspose (net.H_ul b k) (hdT b k)))
    have hd := (hasDerivAt_logReDet_inv_mul_add_smul (posDef_ulTotalCov net hT hQ (hF b))
      (posDef_ulInterferenceCov net hT hQ (hF b) k) hPA hPB).const_mul (net.w_ul b k)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ulWeightedRate_def, ulTotalCov_add_smul, ulInterferenceCov_add_smul]
  have hul_dc (b : Fin net.B) (k : Fin (net.U_b b)) :
      HasDerivAt (fun t : ℝ ↦
        net.w_ul b k * (logReDet (ulTotalCov net F (T_hat + (t : ℂ) • dT) (Q_hat +
          (t : ℂ) • dQ) b) -
          logReDet (ulInterferenceCov net F T_hat Q_hat b k) -
          reTrace ((ulInterferenceCov net F T_hat Q_hat b k)⁻¹ *
            (ulInterferenceCov net F (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ) b k -
              ulInterferenceCov net F T_hat Q_hat b k))))
        (d_ul b k) 0 := by
    have hd := (hasDerivAt_dcMinorizer_term
      (B₀ := ulInterferenceCov net F T_hat Q_hat b k)
      (posDef_ulTotalCov net hT hQ (hF b))
      (ulTotalCovLinear net F dT dQ b)
      (ulTotalCovLinear net F dT dQ b -
        (F b)ᴴ * (net.H_ul b k * dT b k * (net.H_ul b k)ᴴ) * F b)).const_mul (net.w_ul b k)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ulTotalCov_add_smul, ulInterferenceCov_add_smul]
  have hdl_wsr (b : Fin net.B) (j : Fin (net.D_b b)) :
      HasDerivAt (fun t : ℝ ↦
        dlWeightedRate net (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ) b j)
        (d_dl b j) 0 := by
    have hPA := isHermitian_dlTotalCovLinear net hdT hdQ b j
    have hPB : (dlTotalCovLinear net dT dQ b j -
        net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ).IsHermitian :=
      hPA.sub (isHermitian_mul_mul_conjTranspose (net.H_dl b j) (hdQ b j))
    have hd := (hasDerivAt_logReDet_inv_mul_add_smul (posDef_dlTotalCov net hT hQ b j)
      (posDef_dlInterferenceCov net hT hQ b j) hPA hPB).const_mul (net.w_dl b j)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [dlWeightedRate_def, dlTotalCov_add_smul, dlInterferenceCov_add_smul]
  have hdl_dc (b : Fin net.B) (j : Fin (net.D_b b)) :
      HasDerivAt (fun t : ℝ ↦
        net.w_dl b j * (logReDet (dlTotalCov net (T_hat + (t : ℂ) • dT) (Q_hat +
          (t : ℂ) • dQ) b j) -
          logReDet (dlInterferenceCov net T_hat Q_hat b j) -
          reTrace ((dlInterferenceCov net T_hat Q_hat b j)⁻¹ *
            (dlInterferenceCov net (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ) b j -
              dlInterferenceCov net T_hat Q_hat b j))))
        (d_dl b j) 0 := by
    have hd := (hasDerivAt_dcMinorizer_term
      (B₀ := dlInterferenceCov net T_hat Q_hat b j)
      (posDef_dlTotalCov net hT hQ b j)
      (dlTotalCovLinear net dT dQ b j)
      (dlTotalCovLinear net dT dQ b j -
        net.H_dl b j * dQ b j * (net.H_dl b j)ᴴ)).const_mul (net.w_dl b j)
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [dlTotalCov_add_smul, dlInterferenceCov_add_smul]
  let d : ℝ := ∑ b : Fin net.B, ((∑ k : Fin (net.U_b b), d_ul b k) +
    ∑ j : Fin (net.D_b b), d_dl b j)
  have hd_dc : HasDerivAt (fun t : ℝ ↦
      dcGlobalMinorizer net F T_hat Q_hat (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ)) d 0 := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin net.B))) fun b _ ↦
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hul_dc b k).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdl_dc b j)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [dcGlobalMinorizer_def]
  have hd_wsr : HasDerivAt (fun t : ℝ ↦
      covGlobalWSR net F (T_hat + (t : ℂ) • dT) (Q_hat + (t : ℂ) • dQ)) d 0 := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin net.B))) fun b _ ↦
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hul_wsr b k).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdl_wsr b j)
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [covGlobalWSR_def]; simp only [cellULWSR_def, cellDLWSR_def]
  exact ⟨d, hd_dc, hd_wsr⟩

/-! ### 4. Self-LDR counterexample to Remark 1 gradient equality -/

private noncomputable abbrev selfLDRGradCounterexampleNet : MulticellFDNetwork :=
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

/-- Counterexample to Section III Remark 1 (`main.tex:626–628`): under positive self-link LDR
(`k_ul = 1 > 0`), `ulSingleLinkMinorizer` and `covGlobalWSR` have strictly different directional
derivatives (`1/3 ≠ 1/6`) along `H = 1` at `t = 0`. -/
theorem erratum_selfLDR_gradient_mismatch :
    ∃ (net : MulticellFDNetwork) (F : CombinerFamily net)
      (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
      (b : Fin net.B) (k_b : Fin (net.U_b b))
      (H : Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ)
      (d_min d_wsr : ℝ),
      (∀ c k, (T_hat c k).PosSemidef) ∧ (∀ c j, (Q_hat c j).PosSemidef) ∧
      (∀ c, Function.Injective (F c).mulVec) ∧ H.IsHermitian ∧
      0 < net.k_ul b k_b ∧ net.beta_bs b = 0 ∧
      HasDerivAt (fun t : ℝ ↦
        ulSingleLinkMinorizer net F T_hat Q_hat b k_b (T_hat b k_b + (t : ℂ) • H)) d_min 0 ∧
      HasDerivAt (fun t : ℝ ↦
        covGlobalWSR net F (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat)
        d_wsr 0 ∧
      d_min ≠ d_wsr := by
  let F : CombinerFamily selfLDRGradCounterexampleNet := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let T_hat : ULCovFamily selfLDRGradCounterexampleNet :=
    fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let Q_hat : DLCovFamily selfLDRGradCounterexampleNet := fun _ j ↦ Fin.elim0 j
  let b : Fin selfLDRGradCounterexampleNet.B := ⟨0, by decide⟩
  let k_b : Fin (selfLDRGradCounterexampleNet.U_b b) := ⟨0, by decide⟩
  let H : Matrix (Fin (selfLDRGradCounterexampleNet.M_ul b k_b))
    (Fin (selfLDRGradCounterexampleNet.M_ul b k_b)) ℂ := 1
  refine ⟨selfLDRGradCounterexampleNet, F, T_hat, Q_hat, b, k_b, H, (1 / 3 : ℝ), (1 / 6 : ℝ),
    fun _ _ ↦ Matrix.PosDef.one.posSemidef, fun _ j ↦ Fin.elim0 j,
    fun _ x y hxy ↦ by
      have h1 := Matrix.one_mulVec x; have h2 := Matrix.one_mulVec y
      exact h1.symm.trans (hxy.trans h2),
    Matrix.isHermitian_one, by change (0 : ℝ) < 1; norm_num, rfl, ?_, ?_, by norm_num⟩
  · have hB1 : (Finset.univ : Finset (Fin selfLDRGradCounterexampleNet.B)) = {b} := by decide
    have hU1 : (Finset.univ : Finset (Fin (selfLDRGradCounterexampleNet.U_b b))) = {k_b} := by
      decide
    have hD0 : (Finset.univ : Finset (Fin (selfLDRGradCounterexampleNet.D_b b))) = ∅ := rfl
    have hwsr_eq : covGlobalWSR selfLDRGradCounterexampleNet F T_hat Q_hat =
        ulWeightedRate selfLDRGradCounterexampleNet F T_hat Q_hat b k_b := by
      rw [covGlobalWSR_def, hB1, Finset.sum_singleton, cellULWSR_def, cellDLWSR_def, hU1,
        Finset.sum_singleton, hD0, Finset.sum_empty, add_zero]
    have hgrad0 : ulTotalInterferenceGrad selfLDRGradCounterexampleNet F T_hat Q_hat b k_b = 0 := by
      have he1 : (Finset.univ : Finset (Fin 1)).erase ⟨0, by decide⟩ = ∅ := by decide
      rw [ulTotalInterferenceGrad_def, gradULInCell_def, gradULToInCellDL_def, gradULOutCellUL_def,
        gradULOutCellDL_def, he1, hD0]; simp
    have hRint_hat :
        ulInterferenceCov selfLDRGradCounterexampleNet F T_hat Q_hat b k_b = (2 : ℂ) • 1 := by
      rw [ulInterferenceCov_eq_of_beta_bs_zero selfLDRGradCounterexampleNet F T_hat Q_hat rfl k_b,
        ulAntennaInterferenceCov_def, ulAntennaTotalCov_def, MulticellFDNetwork.H_ul_def]
      simp only [selfLDRGradCounterexampleNet, F, T_hat, b, k_b, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Fin.sum_univ_one, Complex.ofReal_one, one_smul, add_zero]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    have hinv2 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (2 : ℂ)⁻¹ • 1 :=
      Matrix.inv_eq_right_inv <| by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
          Matrix.mul_one]
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((3 + t) / 2)) (1 / 3) 0 := by
      have hd_lin : HasDerivAt (fun t : ℝ ↦ (3 + t) / 2) (1 / 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 3).div_const 2).congr_deriv (by norm_num)
      exact (hd_lin.log (by norm_num)).congr_deriv (by norm_num)
    refine hd_log.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ulSingleLinkMinorizer_def, hwsr_eq, sub_self, zero_add, hgrad0, Matrix.zero_mul,
      reTrace_zero, sub_zero, sigmaUL1_def, hRint_hat, hinv2]
    have harg : (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        ((selfLDRGradCounterexampleNet.H_ul b k_b)ᴴ * F b * ((2 : ℂ)⁻¹ • 1) * (F b)ᴴ *
          selfLDRGradCounterexampleNet.H_ul b k_b) * (T_hat b k_b + (t : ℂ) • H) =
        (((3 + t) / 2 : ℝ) : ℂ) • 1 := by
      rw [MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j
      simp [selfLDRGradCounterexampleNet, F, T_hat, b, k_b, H]; ring
    rw [harg, logReDet_def, Matrix.det_smul, Matrix.det_one, mul_one]
    change (1 : ℝ) * Real.log (((((3 + t) / 2 : ℝ) : ℂ) ^ 1).re) = Real.log ((3 + t) / 2)
    simp
  · have hB1 : (Finset.univ : Finset (Fin selfLDRGradCounterexampleNet.B)) = {b} := by decide
    have hU1 : (Finset.univ : Finset (Fin (selfLDRGradCounterexampleNet.U_b b))) = {k_b} := by
      decide
    have hD0 : (Finset.univ : Finset (Fin (selfLDRGradCounterexampleNet.D_b b))) = ∅ := rfl
    have hRint (t : ℝ) :
        ulInterferenceCov selfLDRGradCounterexampleNet F
          (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat b k_b =
          ((2 + t : ℝ) : ℂ) • 1 := by
      rw [ulInterferenceCov_eq_of_beta_bs_zero selfLDRGradCounterexampleNet F _ Q_hat rfl k_b,
        ulAntennaInterferenceCov_def, ulAntennaTotalCov_def, MulticellFDNetwork.H_ul_def,
        updateULCov_self]
      simp only [selfLDRGradCounterexampleNet, F, T_hat, b, k_b, H, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Fin.sum_univ_one, Complex.ofReal_one, one_smul, add_zero]
      ext i j; fin_cases i; fin_cases j; simp; ring
    have hRtot (t : ℝ) :
        ulTotalCov selfLDRGradCounterexampleNet F
          (updateULCov T_hat b k_b (T_hat b k_b + (t : ℂ) • H)) Q_hat b =
          ((3 + 2 * t : ℝ) : ℂ) • 1 := by
      rw [← ulInterferenceCov_add_signal selfLDRGradCounterexampleNet F _ Q_hat b k_b,
        hRint t, updateULCov_self, MulticellFDNetwork.H_ul_def]
      ext i j; fin_cases i; fin_cases j
      simp [selfLDRGradCounterexampleNet, F, T_hat, b, k_b, H]; ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((3 + 2 * t) / (2 + t))) (1 / 6) 0 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 3 + 2 * t) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 3
      have hden : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 2
      exact ((hnum.div hden (by norm_num)).log (by norm_num)).congr_deriv (by norm_num)
    have hne : ∀ᶠ t : ℝ in nhds 0, (2 + t : ℝ) ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num)
    refine hd_log.congr_of_eventuallyEq ?_
    filter_upwards [hne] with t ht
    have htc : ((2 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hinv_t : (((2 + t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((2 + t : ℝ) : ℂ)⁻¹ • 1 :=
      Matrix.inv_eq_right_inv <| by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htc, one_smul,
          Matrix.mul_one]
    rw [covGlobalWSR_def, hB1, Finset.sum_singleton, cellULWSR_def, cellDLWSR_def, hU1,
      Finset.sum_singleton, hD0, Finset.sum_empty, add_zero, ulWeightedRate_def,
      hRint t, hRtot t, hinv_t, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      logReDet_def, Matrix.det_smul, Matrix.det_one, mul_one]
    change (1 : ℝ) * Real.log ((((2 + t : ℝ) : ℂ)⁻¹ * ((3 + 2 * t : ℝ) : ℂ)) ^ 1).re =
      Real.log ((3 + 2 * t) / (2 + t))
    rw [pow_one, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div,
      one_mul]

end Papers.arxiv_2112_02335
