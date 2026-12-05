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

public import Papers.arxiv_2112_02335.DigitalAndAnalogBeamforming
public import Papers.arxiv_2112_02335.Minorization
public import Papers.arxiv_2112_02335.PowerAndConvergence

/-!
# Parallel and Distributed HYBF: Local Cache Synchronization and Three-Layer Subproblems

This module formalizes Section V-A and V-B of `arXiv:2112.02335v11`:
1. **Local cache synchronization and decoupled Lagrangian**: equality of
   `zUL1`, `zUL2`, `zDL1`, `zDL2`, and `decoupledLagrangian` at `synchronizedCache` with
   `sigmaUL1/2`, `sigmaDL1/2`, and `minorizedLagrangian`, cache PSD/PD guarantees, and
   single-link MM monotonicity bridge.
2. **UL three-layer sub-problems**: bottom-layer GDE/KKT optimality, middle-layer matrix/diag
   water-filling and dual bisection root convergence, and top-layer single-user GDE combiner.
3. **DL three-layer sub-problems** (`\label{lag_DL_vj}`, Algorithm 2 `\label{alg_2}`):
bottom-layer GDE/KKT,
   middle-layer Kronecker and single-RF optimality, and top-layer coupled sum-power dual convexity,
   saddle-point KKT, and bisection convergence.
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators Filter Finset
open scoped ComplexOrder MatrixOrder Kronecker

private lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Local cache synchronization, positivity, and single-link MM bridge -/

section CacheConsistency

/-- Synchronized `zUL1` at `F_hat b` agrees with centralized `sigmaUL1`. -/
theorem synchronizedCache_zUL1_eq (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B)
    (k : Fin (net.U_b b)) :
    zUL1 (synchronizedCache net F_hat T_hat Q_hat) (F_hat b) k =
      sigmaUL1 net F_hat T_hat Q_hat b k := by
  rw [zUL1_def, sigmaUL1_def]; rfl

/-- Synchronized `zUL2` at `lam b k` agrees with centralized `sigmaUL2`. -/
theorem synchronizedCache_zUL2_eq (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (b : Fin net.B) (k : Fin (net.U_b b)) :
    zUL2 (synchronizedCache net F_hat T_hat Q_hat) b k (lam b k) =
      sigmaUL2 net F_hat T_hat Q_hat lam b k := by
  rw [zUL2_def, sigmaUL2_def]; change (_ + _) + (_ + _) + _ = _; abel

/-- Synchronized `zDL1` agrees with centralized `sigmaDL1`. -/
theorem synchronizedCache_zDL1_eq (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (b : Fin net.B)
    (j : Fin (net.D_b b)) :
    zDL1 (synchronizedCache net F_hat T_hat Q_hat) b j =
      sigmaDL1 net T_hat Q_hat b j := by
  rw [zDL1_def, sigmaDL1_def]; rfl

/-- Synchronized `zDL2` at `psi b` agrees with centralized `sigmaDL2`. -/
theorem synchronizedCache_zDL2_eq (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) (psi : Fin net.B → ℝ)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    zDL2 (synchronizedCache net F_hat T_hat Q_hat) b j (psi b) =
      sigmaDL2 net F_hat T_hat Q_hat psi b j := by
  rw [zDL2_def, sigmaDL2_def]; change (_ + _) + (_ + _) + _ = _; abel

/-- Under synchronized local cache and matching combiners `bf.F b = F_hat b`, the decoupled
Lagrangian equals `minorizedLagrangian`. -/
theorem decoupledLagrangian_synchronizedCache_eq_minorizedLagrangian (net : MulticellFDNetwork)
    (F_hat : CombinerFamily net) (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (psi : Fin net.B → ℝ)
    (bf : HybridBeamformer net) (hF : ∀ b, bf.F b = F_hat b) :
    decoupledLagrangian (synchronizedCache net F_hat T_hat Q_hat) lam psi bf =
      minorizedLagrangian net F_hat T_hat Q_hat lam psi bf := by
    rw [decoupledLagrangian_def, minorizedLagrangian_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [localDLCellLagrangian_def, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_)) rfl
    · rw [localULLinkLagrangian_def, hF b, synchronizedCache_zUL1_eq, synchronizedCache_zUL2_eq]
    · rw [synchronizedCache_zDL1_eq, synchronizedCache_zDL2_eq]

/-- `zUL1` is positive semidefinite whenever `cache.R_ul_inv b k` is positive semidefinite. -/
theorem posSemidef_zUL1 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    {b : Fin net.B} (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ)
    {k : Fin (net.U_b b)} (hR : (cache.R_ul_inv b k).PosSemidef) :
    (zUL1 cache F_b k).PosSemidef := by
  rw [zUL1_def, show (net.H_ul b k)ᴴ * F_b * cache.R_ul_inv b k * F_bᴴ * net.H_ul b k =
      (F_bᴴ * net.H_ul b k)ᴴ * cache.R_ul_inv b k * (F_bᴴ * net.H_ul b k) by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]]
  exact hR.conjTranspose_mul_mul_same _

/-- `zUL2` is strictly positive definite whenever `L_ul_in`, `L_ul_out` are PSD and `0 < lam_bk`. -/
theorem posDef_zUL2 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (k : Fin (net.U_b b)) {lam_bk : ℝ}
    (hLin : (cache.L_ul_in b k).PosSemidef) (hLout : (cache.L_ul_out b k).PosSemidef)
    (hlam : 0 < lam_bk) : (zUL2 cache b k lam_bk).PosDef := by
  rw [zUL2_def]
  exact Matrix.PosDef.posSemidef_add (hLin.add hLout)
    (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp [hlam], by simp⟩))

/-- `zDL1` is positive semidefinite whenever `cache.R_dl_inv b j` is positive semidefinite. -/
theorem posSemidef_zDL1 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    {b : Fin net.B} {j : Fin (net.D_b b)} (hR : (cache.R_dl_inv b j).PosSemidef) :
    (zDL1 cache b j).PosSemidef := by
  rw [zDL1_def]
  exact hR.conjTranspose_mul_mul_same (net.H_dl b j)

/-- `zDL2` is strictly positive definite whenever `L_dl_in`, `L_dl_out` are PSD and `0 < psi_b`. -/
theorem posDef_zDL2 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (j : Fin (net.D_b b)) {psi_b : ℝ}
    (hLin : (cache.L_dl_in b j).PosSemidef) (hLout : (cache.L_dl_out b j).PosSemidef)
    (hpsi : 0 < psi_b) : (zDL2 cache b j psi_b).PosDef := by
  rw [zDL2_def]
  exact Matrix.PosDef.posSemidef_add (hLin.add hLout)
    (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp [hpsi], by simp⟩))

private lemma posSemidef_coe_smul_ldr {m n : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] {w beta k : ℝ} (hw : 0 ≤ w) (hbeta : 0 ≤ beta) (hk : 0 ≤ k)
    (H : Matrix n m ℂ) {Delta : Matrix n n ℂ} (hD : Delta.PosSemidef) :
    ((w : ℂ) • ldrChannelPullback H Delta beta k).PosSemidef :=
  (posSemidef_ldrChannelPullback H hD hbeta hk).smul (Complex.nonneg_iff.mpr ⟨hw, rfl⟩)

/-- All eight interference gradients and covariance inverses in `synchronizedCache` inherit PSD/PD
from `(T_hat, Q_hat)` PSD and column-injective `F_hat`. -/
theorem synchronizedCache_positivity (net : MulticellFDNetwork) {F_hat : CombinerFamily net}
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F_hat c).mulVec) :
    let c := synchronizedCache net F_hat T_hat Q_hat
    (∀ b k, (c.L_ul_in b k).PosSemidef ∧ (c.L_ul_out b k).PosSemidef ∧
      (c.R_ul_inv b k).PosDef ∧ (c.R_ul_ant_tot b k).PosDef ∧
      (c.R_ul_ant_int b k).PosDef) ∧
    (∀ b j, (c.L_dl_in b j).PosSemidef ∧ (c.L_dl_out b j).PosSemidef ∧
      (c.R_dl_inv b j).PosDef) := by
  refine ⟨fun b k ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun b j ↦ ⟨?_, ?_, ?_⟩⟩
  · refine Matrix.PosSemidef.add ?_ ?_
    · rw [gradULInCell_def]
      exact Matrix.posSemidef_sum _ fun m _ ↦ posSemidef_coe_smul_ldr (net.w_ul_nonneg b m)
        (net.beta_bs_nonneg b) (net.k_ul_nonneg b k) _ (posSemidef_ulRateDiffInv net hT hQ (hF b) m)
    · rw [gradULToInCellDL_def]
      exact Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_coe_smul_ldr (net.w_dl_nonneg b j)
        (net.beta_dl_nonneg b j) (net.k_ul_nonneg b k) _ (posSemidef_dlRateDiffInv net hT hQ b j)
  · refine Matrix.PosSemidef.add ?_ ?_
    · rw [gradULOutCellUL_def]
      exact Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦
        posSemidef_coe_smul_ldr (net.w_ul_nonneg c k_c) (net.beta_bs_nonneg c)
          (net.k_ul_nonneg b k) _ (posSemidef_ulRateDiffInv net hT hQ (hF c) k_c)
    · rw [gradULOutCellDL_def]
      exact Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun j_c _ ↦
        posSemidef_coe_smul_ldr (net.w_dl_nonneg c j_c) (net.beta_dl_nonneg c j_c)
          (net.k_ul_nonneg b k) _ (posSemidef_dlRateDiffInv net hT hQ c j_c)
  · exact (posDef_ulInterferenceCov net hT hQ (hF b) k).inv
  · exact posDef_ulAntennaTotalCov net hT hQ b
  · exact posDef_ulAntennaInterferenceCov net hT hQ b k
  · refine Matrix.PosSemidef.add ?_ ?_
    · rw [gradDLInCellUL_def]
      exact Matrix.posSemidef_sum _ fun k_b _ ↦ posSemidef_coe_smul_ldr (net.w_ul_nonneg b k_b)
        (net.beta_bs_nonneg b) (net.k_bs_nonneg b) _ (posSemidef_ulRateDiffInv net hT hQ (hF b) k_b)
    · rw [gradDLInCellDL_def]
      exact Matrix.posSemidef_sum _ fun l_b _ ↦ posSemidef_coe_smul_ldr (net.w_dl_nonneg b l_b)
        (net.beta_dl_nonneg b l_b) (net.k_bs_nonneg b) _ (posSemidef_dlRateDiffInv net hT hQ b l_b)
  · refine Matrix.PosSemidef.add ?_ ?_
    · rw [gradDLOutCellUL_def]
      exact Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦
        posSemidef_coe_smul_ldr (net.w_ul_nonneg c k_c) (net.beta_bs_nonneg c)
          (net.k_bs_nonneg b) _ (posSemidef_ulRateDiffInv net hT hQ (hF c) k_c)
    · rw [gradDLOutCellDL_def]
      exact Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun j_c _ ↦
        posSemidef_coe_smul_ldr (net.w_dl_nonneg c j_c) (net.beta_dl_nonneg c j_c)
          (net.k_bs_nonneg b) _ (posSemidef_dlRateDiffInv net hT hQ c j_c)
  · exact (posDef_dlInterferenceCov net hT hQ b j).inv

/-- Exact identity relating `localULLinkLagrangian` at `lam = 0` to `ulSingleLinkMinorizer`. -/
theorem localULLinkLagrangian_synchronizedCache_eq_ulSingleLinkMinorizer (net : MulticellFDNetwork)
    (F_hat : CombinerFamily net) (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (b : Fin net.B) (k : Fin (net.U_b b))
    (U_bk : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ) :
    localULLinkLagrangian (synchronizedCache net F_hat T_hat Q_hat) b k (F_hat b) 0 U_bk =
      ulSingleLinkMinorizer net F_hat T_hat Q_hat b k (U_bk * U_bkᴴ) -
        (covGlobalWSR net F_hat T_hat Q_hat - ulWeightedRate net F_hat T_hat Q_hat b k +
          reTrace (ulTotalInterferenceGrad net F_hat T_hat Q_hat b k * T_hat b k)) := by
  have hdet : (1 + U_bkᴴ * sigmaUL1 net F_hat T_hat Q_hat b k * U_bk).det =
      (1 + sigmaUL1 net F_hat T_hat Q_hat b k * (U_bk * U_bkᴴ)).det := by
    rw [Matrix.mul_assoc U_bkᴴ _ U_bk, det_one_add_mul_comm U_bkᴴ]
    simp only [Matrix.mul_assoc]
  have htr : reTrace (U_bkᴴ * sigmaUL2 net F_hat T_hat Q_hat (fun _ _ ↦ 0) b k * U_bk) =
      reTrace (ulTotalInterferenceGrad net F_hat T_hat Q_hat b k * (U_bk * U_bkᴴ)) := by
    rw [sigmaUL2_def, Complex.ofReal_zero, zero_smul, add_zero, ← ulTotalInterferenceGrad_def,
      Matrix.mul_assoc U_bkᴴ _ U_bk, reTrace_mul_comm U_bkᴴ]
    simp only [Matrix.mul_assoc]
  rw [localULLinkLagrangian_def, synchronizedCache_zUL1_eq,
    synchronizedCache_zUL2_eq net F_hat T_hat Q_hat (fun _ _ ↦ 0) b k, zero_mul,
    add_zero, logReDet_def, hdet, ← logReDet_def, htr, ulSingleLinkMinorizer_def, Matrix.mul_sub,
    reTrace_sub]; ring

/-- Single-link UL update on `localULLinkLagrangian` (with `k_ul b k = 0`, `beta_bs b = 0`)
monotonically increases `covGlobalWSR`. -/
theorem singleLinkUL_monotone_covGlobalWSR (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ c m, (T_hat c m).PosSemidef) (hQ : ∀ c j, (Q_hat c j).PosSemidef)
    (hF : ∀ c, Function.Injective (F_hat c).mulVec) (b : Fin net.B) (k : Fin (net.U_b b))
    (hk0 : net.k_ul b k = 0) (hb0 : net.beta_bs b = 0)
    (U_old U_new : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ)
    (h_old : U_old * U_oldᴴ = T_hat b k)
    (h_inc : localULLinkLagrangian (synchronizedCache net F_hat T_hat Q_hat) b k (F_hat b) 0 U_old ≤
      localULLinkLagrangian (synchronizedCache net F_hat T_hat Q_hat) b k (F_hat b) 0 U_new) :
    covGlobalWSR net F_hat T_hat Q_hat ≤
      covGlobalWSR net F_hat (updateULCov T_hat b k (U_new * U_newᴴ)) Q_hat := by
  rw [localULLinkLagrangian_synchronizedCache_eq_ulSingleLinkMinorizer,
    localULLinkLagrangian_synchronizedCache_eq_ulSingleLinkMinorizer, h_old,
    ulSingleLinkMinorizer_touching net F_hat hT hQ (hF b) k] at h_inc
  exact (by linarith : covGlobalWSR net F_hat T_hat Q_hat ≤
    ulSingleLinkMinorizer net F_hat T_hat Q_hat b k (U_new * U_newᴴ)).trans
    (ulSingleLinkMinorizer_le_covGlobalWSR net F_hat hT hQ hF b k hk0 hb0
      (Matrix.posSemidef_self_mul_conjTranspose U_new))

end CacheConsistency

/-! ### 2. UL three-layer sub-problems and dual bisection -/

section ULSubproblems

/-- `localULLinkLagrangian` equals `digitalBeamObj` on `(zUL1, zUL2)` plus constant `λ p_{k_b}`. -/
theorem localULLinkLagrangian_eq_digitalBeamObj {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (k : Fin (net.U_b b))
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (lam_bk : ℝ)
    (U_bk : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ) :
    localULLinkLagrangian cache b k F_b lam_bk U_bk =
      digitalBeamObj (net.w_ul b k) (zUL1 cache F_b k) (zUL2 cache b k lam_bk) U_bk +
        lam_bk * net.p_ul b k := by
  rw [localULLinkLagrangian_def, digitalBeamObj_def]

/-- Bottom-layer UL optimality and weighted KKT for `localULLinkLagrangian` across parallel
processors in cell `b`. -/
theorem parallelULBottomLayer_optimal {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) {b : Fin net.B}
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (lam_b : Fin (net.U_b b) → ℝ)
    (hR : ∀ k, (cache.R_ul_inv b k).PosSemidef)
    (hLin : ∀ k, (cache.L_ul_in b k).PosSemidef)
    (hLout : ∀ k, (cache.L_ul_out b k).PosSemidef)
    (hlam : ∀ k, 0 < lam_b k) (hd : ∀ k, net.d_ul b k ≤ net.M_ul b k) :
    let U_opt : ∀ k, Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ := fun k ↦
      optDigitalBeamformer (hd k) (net.w_ul b k)
        (posSemidef_zUL1 cache F_b (hR k)) (posDef_zUL2 cache b k (hLin k) (hLout k) (hlam k))
    (∀ k U, localULLinkLagrangian cache b k F_b (lam_b k) U ≤
        localULLinkLagrangian cache b k F_b (lam_b k) (U_opt k)) ∧
      (∀ k, (net.w_ul b k : ℂ) • (zUL1 cache F_b k * U_opt k *
          (1 + (U_opt k)ᴴ * zUL1 cache F_b k * U_opt k)⁻¹) -
        zUL2 cache b k (lam_b k) * U_opt k = 0) ∧
      (∀ U : ∀ k, Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ,
        ∑ k, localULLinkLagrangian cache b k F_b (lam_b k) (U k) ≤
          ∑ k, localULLinkLagrangian cache b k F_b (lam_b k) (U_opt k)) := by
  intro U_opt
  have hlink : ∀ k U, localULLinkLagrangian cache b k F_b (lam_b k) U ≤
      localULLinkLagrangian cache b k F_b (lam_b k) (U_opt k) := fun k U ↦ by
    rw [localULLinkLagrangian_eq_digitalBeamObj, localULLinkLagrangian_eq_digitalBeamObj]
    exact add_le_add (digitalBeamObj_le_optDigitalBeamformer (hd k) (net.w_ul_nonneg b k)
      (posSemidef_zUL1 cache F_b (hR k))
      (posDef_zUL2 cache b k (hLin k) (hLout k) (hlam k)) U) le_rfl
  exact ⟨hlink, fun k ↦ optDigitalBeamformer_kkt (hd k) (net.w_ul b k)
    (posSemidef_zUL1 cache F_b (hR k)) (posDef_zUL2 cache b k (hLin k) (hLout k) (hlam k)),
    fun U ↦ Finset.sum_le_sum fun k _ ↦ hlink k (U k)⟩

/-- Link between beamformer `U * √P` and matrix power allocation `powerAllocObj` for PSD `P`. -/
theorem localULLinkLagrangian_sqrt_eq_powerAllocObj {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (k : Fin (net.U_b b))
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (lam_bk : ℝ)
    (U_bk : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ)
    {P_kb : Matrix (Fin (net.d_ul b k)) (Fin (net.d_ul b k)) ℂ} (hP : P_kb.PosSemidef) :
    localULLinkLagrangian cache b k F_b lam_bk (U_bk * CFC.sqrt P_kb) =
      powerAllocObj (net.w_ul b k) (U_bkᴴ * zUL1 cache F_b k * U_bk)
        (U_bkᴴ * zUL2 cache b k lam_bk * U_bk) P_kb + lam_bk * net.p_ul b k := by
  classical
  set S := CFC.sqrt P_kb
  have hSh : Sᴴ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P_kb)).1.eq
  have hSS : S * S = P_kb := CFC.sqrt_mul_sqrt_self P_kb hP.nonneg
  have hdet : (1 + (U_bk * S)ᴴ * zUL1 cache F_b k * (U_bk * S)).det =
      (1 + U_bkᴴ * zUL1 cache F_b k * U_bk * P_kb).det := by
    rw [show (U_bk * S)ᴴ * zUL1 cache F_b k * (U_bk * S) =
        S * ((U_bkᴴ * zUL1 cache F_b k * U_bk) * S) by
      simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc],
      det_one_add_mul_comm S, show U_bkᴴ * zUL1 cache F_b k * U_bk * S * S =
        U_bkᴴ * zUL1 cache F_b k * U_bk * (S * S) by simp only [Matrix.mul_assoc], hSS]
  have htr : reTrace ((U_bk * S)ᴴ * zUL2 cache b k lam_bk * (U_bk * S)) =
      reTrace (U_bkᴴ * zUL2 cache b k lam_bk * U_bk * P_kb) := by
    rw [show (U_bk * S)ᴴ * zUL2 cache b k lam_bk * (U_bk * S) =
        S * ((U_bkᴴ * zUL2 cache b k lam_bk * U_bk) * S) by
      simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc],
      reTrace_mul_comm S, show U_bkᴴ * zUL2 cache b k lam_bk * U_bk * S * S =
        U_bkᴴ * zUL2 cache b k lam_bk * U_bk * (S * S) by simp only [Matrix.mul_assoc], hSS]
  rw [localULLinkLagrangian_def, powerAllocObj_def, logReDet_def, hdet, ← logReDet_def, htr]

/-- Per-link UL middle-layer power optimality for diagonalized effective channel gains `a` and
penalty gains `g`, together with dual bisection root convergence. -/
theorem parallelULMiddleLayer_diag_and_bisection {net : MulticellFDNetwork} (b : Fin net.B)
    (k : Fin (net.U_b b)) {a g : Fin (net.d_ul b k) → ℝ} (ha : ∀ r, 0 ≤ a r)
    (hg : ∀ r, 0 ≤ g r) {lo hi : ℝ} (hlo_pos : 0 < lo) (hle : lo ≤ hi)
    (hlo : 0 < waterFillingTotalPower (net.w_ul b k) a g lo - net.p_ul b k)
    (hhi : waterFillingTotalPower (net.w_ul b k) a g hi - net.p_ul b k ≤ 0) :
    let A := Matrix.diagonal fun r ↦ (a r : ℂ)
    let f : ℝ → ℝ := fun lam ↦ waterFillingTotalPower (net.w_ul b k) a g lam - net.p_ul b k
    (∀ lam : ℝ, 0 < lam → ∀ P : Matrix (Fin (net.d_ul b k)) (Fin (net.d_ul b k)) ℂ,
      P.PosSemidef →
      powerAllocObj (net.w_ul b k) A (Matrix.diagonal fun r ↦ (g r + lam : ℂ)) P ≤
        powerAllocObj (net.w_ul b k) A (Matrix.diagonal fun r ↦ (g r + lam : ℂ))
          (diagWaterFilling (net.w_ul b k) a fun r ↦ g r + lam)) ∧
      (∃ lam_star ∈ Set.Icc lo hi,
        Tendsto (fun n ↦ (bisectionIter f lo hi n).1) atTop (nhds lam_star) ∧
        Tendsto (fun n ↦ (bisectionIter f lo hi n).2) atTop (nhds lam_star) ∧
        waterFillingTotalPower (net.w_ul b k) a g lam_star = net.p_ul b k) := by
  intro A f
  refine ⟨fun lam hlam P hP ↦ ?_, ?_⟩
  · have hdiag_eq : (Matrix.diagonal fun r ↦ (g r + lam : ℂ)) =
        Matrix.diagonal fun r ↦ ((g r + lam : ℝ) : ℂ) := by
      congr 1; ext r; exact (Complex.ofReal_add _ _).symm
    rw [hdiag_eq]
    exact powerAllocObj_diagonal_le_diagWaterFilling
      (net.w_ul_nonneg b k) ha (fun r ↦ add_pos_of_nonneg_of_pos (hg r) hlam) hP
  · have hcont : ContinuousOn f (Set.Icc lo hi) := by
      have hf_eq : f = fun lam ↦
          (∑ r, if 0 < a r ∧ 0 < g r + lam then max 0 (net.w_ul b k / (g r + lam) - (a r)⁻¹)
            else 0) - net.p_ul b k := by
        ext lam; simp only [waterFillingTotalPower_def, f]
      rw [hf_eq]
      refine ContinuousOn.sub (continuousOn_finsetSum Finset.univ fun r _ ↦ ?_) continuousOn_const
      by_cases har : 0 < a r
      · have hden : ∀ x ∈ Set.Icc lo hi, g r + x ≠ 0 := fun x hx ↦
          (add_pos_of_nonneg_of_pos (hg r) (hlo_pos.trans_le hx.1)).ne'
        have heq : Set.EqOn
            (fun x ↦ if 0 < a r ∧ 0 < g r + x then max 0 (net.w_ul b k / (g r + x) - (a r)⁻¹)
              else 0)
            (fun x ↦ max 0 (net.w_ul b k / (g r + x) - (a r)⁻¹)) (Set.Icc lo hi) :=
          fun x hx ↦ by simp [har, add_pos_of_nonneg_of_pos (hg r) (hlo_pos.trans_le hx.1)]
        exact ContinuousOn.congr (continuousOn_const.sup
          ((continuousOn_const.div (continuousOn_const.add continuousOn_id) hden).sub
            continuousOn_const)) heq
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp [har]
    obtain ⟨lam_star, hmem, ht₁, ht₂, hroot⟩ :=
      bisectionIter_tendsto_root f hle hlo hhi hcont
    exact ⟨lam_star, hmem, ht₁, ht₂, sub_eq_zero.mp hroot⟩

/-- Top-layer antenna-level UL parallel analog combiner objective
`∑_{k ∈ 𝒰_b} w_{k_b} (ln det(F_bᴴ R_{k_b}^a F_b) - ln det(F_bᴴ R_{\overline{k_b}}^a F_b))`. -/
noncomputable def parallelAnalogCombinerObj {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) : ℝ :=
  ∑ k : Fin (net.U_b b), net.w_ul b k *
    (logReDet (F_bᴴ * cache.R_ul_ant_tot b k * F_b) -
     logReDet (F_bᴴ * cache.R_ul_ant_int b k * F_b))

/-- At `synchronizedCache`, `parallelAnalogCombinerObj` agrees identically with
`analogCombinerObj`. -/
theorem parallelAnalogCombinerObj_synchronizedCache_eq (net : MulticellFDNetwork)
    (F_hat : CombinerFamily net) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) :
    parallelAnalogCombinerObj (synchronizedCache net F_hat T Q) b F_b =
      analogCombinerObj net T Q b F_b := by
  rw [parallelAnalogCombinerObj, analogCombinerObj_def]; rfl

/-- Single-UL-user (`U_b b = 1`) global optimality of the GDE analog combiner `gdeDirections` for
`parallelAnalogCombinerObj` over all full-column-rank combiners `F_b` (`N_RF b ≤ N_b b`). -/
theorem parallelAnalogCombinerObj_single_user_optimal {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) {b : Fin net.B} (hU : net.U_b b = 1)
    (hr : net.N_RF b ≤ net.N_b b) (hTot : (cache.R_ul_ant_tot b ⟨0, by omega⟩).PosDef)
    (hInt : (cache.R_ul_ant_int b ⟨0, by omega⟩).PosDef)
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (hF : Function.Injective F_b.mulVec) :
    let F_opt := gdeDirections hr hTot.posSemidef hInt
    parallelAnalogCombinerObj cache b F_b ≤ parallelAnalogCombinerObj cache b F_opt := by
  intro F_opt
  let k0 : Fin (net.U_b b) := ⟨0, by omega⟩
  have hsingle : ∀ X : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ,
      parallelAnalogCombinerObj cache b X = net.w_ul b k0 * analogCombinerPencilObj
        (cache.R_ul_ant_tot b k0) (cache.R_ul_ant_int b k0) X := fun X ↦ by
    rw [parallelAnalogCombinerObj, analogCombinerPencilObj_def, Finset.sum_eq_single k0]
    · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
    · intro h; exact absurd (Finset.mem_univ k0) h
  rw [hsingle F_b, hsingle F_opt]
  exact mul_le_mul_of_nonneg_left
    (analogCombinerPencilObj_le_gde hr hTot hInt F_b hF) (net.w_ul_nonneg b k0)

end ULSubproblems

/-! ### 3. DL three-layer sub-problems and coupled sum-power dual -/

section DLSubproblems

/-- Per-user decomposition of `localDLCellLagrangian` into `digitalBeamObj` on
`(W_bᴴ Z_{j_b}^1 W_b, W_bᴴ Z_{j_b}^2 W_b)`. -/
theorem localDLCellLagrangian_eq_sum_digitalBeamObj {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (psi_b : ℝ)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) :
    localDLCellLagrangian cache b psi_b W_b V_b =
      (∑ j : Fin (net.D_b b),
        digitalBeamObj (net.w_dl b j) (W_bᴴ * zDL1 cache b j * W_b)
          (W_bᴴ * zDL2 cache b j psi_b * W_b) (V_b j)) + psi_b * net.p_bs b := by
  rw [localDLCellLagrangian_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
  rw [digitalBeamObj_def]
  simp only [Matrix.mul_assoc]

/-- Bottom-layer DL optimality and weighted KKT for `localDLCellLagrangian` across parallel
processors in cell `b`. -/
theorem parallelDLBottomLayer_optimal {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) {b : Fin net.B}
    {W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ} (hW : Function.Injective W_b.mulVec)
    {psi_b : ℝ} (hpsi : 0 < psi_b)
    (hR : ∀ j, (cache.R_dl_inv b j).PosSemidef)
    (hLin : ∀ j, (cache.L_dl_in b j).PosSemidef)
    (hLout : ∀ j, (cache.L_dl_out b j).PosSemidef)
    (hd : ∀ j, net.d_dl b j ≤ net.M_RF b) :
    let V_opt : ∀ j, Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ := fun j ↦
      optDigitalBeamformer (hd j) (net.w_dl b j)
        ((posSemidef_zDL1 cache (hR j)).conjTranspose_mul_mul_same W_b)
        ((posDef_zDL2 cache b j (hLin j) (hLout j) hpsi).conjTranspose_mul_mul_same hW)
    (∀ V_b : ∀ j, Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ,
      localDLCellLagrangian cache b psi_b W_b V_b ≤
        localDLCellLagrangian cache b psi_b W_b V_opt) ∧
      (∀ j, (net.w_dl b j : ℂ) • ((W_bᴴ * zDL1 cache b j * W_b) * V_opt j *
          (1 + (V_opt j)ᴴ * (W_bᴴ * zDL1 cache b j * W_b) * V_opt j)⁻¹) -
        (W_bᴴ * zDL2 cache b j psi_b * W_b) * V_opt j = 0) := by
  intro V_opt
  refine ⟨fun V_b ↦ ?_, fun j ↦ optDigitalBeamformer_kkt (hd j) (net.w_dl b j)
    ((posSemidef_zDL1 cache (hR j)).conjTranspose_mul_mul_same W_b)
    ((posDef_zDL2 cache b j (hLin j) (hLout j) hpsi).conjTranspose_mul_mul_same hW)⟩
  rw [localDLCellLagrangian_eq_sum_digitalBeamObj, localDLCellLagrangian_eq_sum_digitalBeamObj]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
  exact digitalBeamObj_le_optDigitalBeamformer (hd j) (net.w_dl_nonneg b j)
    ((posSemidef_zDL1 cache (hR j)).conjTranspose_mul_mul_same W_b)
    ((posDef_zDL2 cache b j (hLin j) (hLout j) hpsi).conjTranspose_mul_mul_same hW) (V_b j)

/-- Exact identity expressing `localDLCellLagrangian` as `analogBeamObj` on `(zDL1, zDL2)` plus
a constant multiplier term independent of `W_b`. -/
theorem localDLCellLagrangian_eq_analogBeamObj {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (psi_b : ℝ)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) :
    localDLCellLagrangian cache b psi_b W_b V_b =
      analogBeamObj (net.w_dl b) (fun j ↦ zDL1 cache b j)
        (fun j ↦ zDL2 cache b j psi_b) V_b W_b + psi_b * net.p_bs b := by
  rw [localDLCellLagrangian_def, analogBeamObj_def]

/-- Equivalence between middle-layer DL analog KKT and the vectorized Kronecker equation
`\label{analog_BF_parallel}`. -/
theorem parallelDLMiddleLayer_kkt_iff_kronecker {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (psi_b : ℝ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ) :
    analogBeamKKT (net.w_dl b) (fun j ↦ zDL1 cache b j) (fun j ↦ zDL2 cache b j psi_b) V_b W_b ↔
      analogKroneckerLHS (net.w_dl b) (fun j ↦ zDL1 cache b j) V_b W_b *ᵥ W_b.vec =
        analogKroneckerRHS (fun j ↦ zDL2 cache b j psi_b) V_b *ᵥ W_b.vec :=
  analogBeamKKT_iff_kronecker _ _ _ V_b W_b

/-- Single-DL-user, single-RF-chain (`D_b b = 1`, `M_RF b = 1`, `d_dl b 0 = 1`) global optimality
for middle-layer parallel analog beamforming on `localDLCellLagrangian`. -/
theorem parallelDLMiddleLayer_single_rf_optimal {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) {b : Fin net.B}
    (hD : net.D_b b = 1) (hRF : net.M_RF b = 1) (hM : 1 ≤ net.M_b b)
    (hd : net.d_dl b ⟨0, by omega⟩ = 1) {psi_b : ℝ} (hpsi : 0 < psi_b)
    (hR : (cache.R_dl_inv b ⟨0, by omega⟩).PosSemidef)
    (hLin : (cache.L_dl_in b ⟨0, by omega⟩).PosSemidef)
    (hLout : (cache.L_dl_out b ⟨0, by omega⟩).PosSemidef)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (hV0 : (Matrix.reindex (finCongr hRF) (finCongr hd) (V_b ⟨0, by omega⟩)) 0 0 ≠ 0)
    (W : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ) :
    let j0 : Fin (net.D_b b) := ⟨0, by omega⟩
    let V0 : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.reindex (finCongr hRF) (finCongr hd) (V_b j0)
    let W_opt1 : Matrix (Fin (net.M_b b)) (Fin 1) ℂ :=
      (V0 0 0)⁻¹ • optDigitalBeamformer hM (net.w_dl b j0)
        (posSemidef_zDL1 cache hR) (posDef_zDL2 cache b j0 hLin hLout hpsi)
    let W_opt : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ :=
      Matrix.reindex (Equiv.refl _) (finCongr hRF).symm W_opt1
    localDLCellLagrangian cache b psi_b W V_b ≤
      localDLCellLagrangian cache b psi_b W_opt V_b := by
  intro j0 V0 W_opt1 W_opt
  rw [localDLCellLagrangian_eq_analogBeamObj, localDLCellLagrangian_eq_analogBeamObj]
  refine add_le_add ?_ le_rfl
  have hre : ∀ X : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ,
      analogBeamObj (net.w_dl b) (fun j ↦ zDL1 cache b j)
        (fun j ↦ zDL2 cache b j psi_b) V_b X =
      analogBeamObj (fun _ : Fin 1 ↦ net.w_dl b j0) (fun _ ↦ zDL1 cache b j0)
        (fun _ ↦ zDL2 cache b j0 psi_b) (fun _ ↦ V0)
        (Matrix.reindex (Equiv.refl _) (finCongr hRF) X) := fun X ↦ by
    rw [analogBeamObj_def, analogBeamObj_def, Fin.sum_univ_one]
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ j0) h)]
    let eR := finCongr hRF
    let eD := finCongr hd
    let X1 := Matrix.reindex (Equiv.refl _) eR X
    have hXV : X * V_b j0 = Matrix.reindex (Equiv.refl _) eD.symm (X1 * V0) := by
      ext i m
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, X1, V0]
      exact Fintype.sum_equiv eR (fun r ↦ X i r * V_b j0 r m)
        (fun s ↦ X ((Equiv.refl _).symm ((Equiv.refl _).symm i)) (eR.symm s) *
          V_b j0 ((finCongr hRF).symm s) ((finCongr hd).symm (eD.symm.symm m)))
        fun r ↦ by simp [eR, eD]
    rw [show (V_b j0)ᴴ * Xᴴ * zDL1 cache b j0 * X * V_b j0 =
        (X * V_b j0)ᴴ * zDL1 cache b j0 * (X * V_b j0) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      show (V_b j0)ᴴ * Xᴴ * zDL2 cache b j0 psi_b * X * V_b j0 =
        (X * V_b j0)ᴴ * zDL2 cache b j0 psi_b * (X * V_b j0) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      show V0ᴴ * X1ᴴ * zDL1 cache b j0 * X1 * V0 = (X1 * V0)ᴴ * zDL1 cache b j0 * (X1 * V0) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      show V0ᴴ * X1ᴴ * zDL2 cache b j0 psi_b * X1 * V0 =
        (X1 * V0)ᴴ * zDL2 cache b j0 psi_b * (X1 * V0) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hXV]
    have hquad : ∀ A : Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ,
        (Matrix.reindex (Equiv.refl _) eD.symm (X1 * V0))ᴴ * A *
          Matrix.reindex (Equiv.refl _) eD.symm (X1 * V0) =
        Matrix.reindex eD.symm eD.symm ((X1 * V0)ᴴ * A * (X1 * V0)) := fun A ↦ by
      ext a b'; simp [Matrix.mul_apply, Matrix.reindex_apply]
    have htr_re : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
        reTrace (Matrix.reindex eD.symm eD.symm M) = reTrace M := fun M ↦ by
      rw [reTrace_def, reTrace_def, Matrix.trace, Matrix.trace]
      simp only [Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rw [Fintype.sum_equiv eD (fun i ↦ M (eD i) (eD i)) (fun i ↦ M i i) fun _ ↦ rfl]
    rw [hquad (zDL1 cache b j0), hquad (zDL2 cache b j0 psi_b), logReDet_def, logReDet_def,
      show (1 : Matrix (Fin (net.d_dl b j0)) _ ℂ) +
        Matrix.reindex eD.symm eD.symm ((X1 * V0)ᴴ * zDL1 cache b j0 * (X1 * V0)) =
        Matrix.reindex eD.symm eD.symm (1 + (X1 * V0)ᴴ * zDL1 cache b j0 * (X1 * V0)) by
      ext a b'; simp [Matrix.one_apply],
      Matrix.det_reindex_self, htr_re]
  rw [hre W, hre W_opt]
  have hWopt : Matrix.reindex (Equiv.refl (Fin (net.M_b b))) (finCongr hRF) W_opt = W_opt1 := by
    ext i r; simp [W_opt]
  rw [hWopt]
  exact analogBeamObj_single_rf_optimal hM (net.w_dl_nonneg b j0)
    (posSemidef_zDL1 cache hR) (posDef_zDL2 cache b j0 hLin hLout hpsi) V0 hV0 _

/-- Corrected per-cell DL top-layer stream-power Lagrangian summing user `powerAllocObj` terms
with a single BS sum-power multiplier term `ψ_b p_b`. -/
noncomputable def cellDLPowLagrangian {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (psi_b : ℝ)
    (P_dl : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ) : ℝ :=
  (∑ j : Fin (net.D_b b),
    powerAllocObj (net.w_dl b j)
      ((W_b * V_b j)ᴴ * zDL1 cache b j * (W_b * V_b j))
      ((W_b * V_b j)ᴴ * zDL2 cache b j psi_b * (W_b * V_b j)) (P_dl j)) +
    psi_b * net.p_bs b

theorem cellDLPowLagrangian_def {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (psi_b : ℝ)
    (P_dl : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ) :
    cellDLPowLagrangian cache b W_b V_b psi_b P_dl =
      (∑ j : Fin (net.D_b b),
        powerAllocObj (net.w_dl b j)
          ((W_b * V_b j)ᴴ * zDL1 cache b j * (W_b * V_b j))
          ((W_b * V_b j)ᴴ * zDL2 cache b j psi_b * (W_b * V_b j)) (P_dl j)) +
        psi_b * net.p_bs b := by rfl

/-- Primal-plus-slack representation of `cellDLPowLagrangian`, showing affinity in `ψ_b`. -/
theorem cellDLPowLagrangian_eq_primal_add_slack {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (psi_b : ℝ)
    (P_dl : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ) :
    cellDLPowLagrangian cache b W_b V_b psi_b P_dl =
      cellDLPowLagrangian cache b W_b V_b 0 P_dl +
        psi_b * (net.p_bs b - ∑ j : Fin (net.D_b b),
          reTrace (W_b * V_b j * P_dl j * (V_b j)ᴴ * W_bᴴ)) := by
  have hz : ∀ j, zDL2 cache b j psi_b = zDL2 cache b j 0 + (psi_b : ℂ) • 1 := fun j ↦ by
    rw [zDL2_def, zDL2_def, Complex.ofReal_zero, zero_smul, add_zero]
  have hterm : ∀ j, powerAllocObj (net.w_dl b j)
      ((W_b * V_b j)ᴴ * zDL1 cache b j * (W_b * V_b j))
      ((W_b * V_b j)ᴴ * zDL2 cache b j psi_b * (W_b * V_b j)) (P_dl j) =
      powerAllocObj (net.w_dl b j)
        ((W_b * V_b j)ᴴ * zDL1 cache b j * (W_b * V_b j))
        ((W_b * V_b j)ᴴ * zDL2 cache b j 0 * (W_b * V_b j)) (P_dl j) -
        psi_b * reTrace (W_b * V_b j * P_dl j * (V_b j)ᴴ * W_bᴴ) := fun j ↦ by
    rw [hz j, powerAllocObj_def, powerAllocObj_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, reTrace_add,
      show reTrace ((psi_b : ℂ) • ((W_b * V_b j)ᴴ * (W_b * V_b j) * P_dl j)) =
        psi_b * reTrace (W_b * V_b j * P_dl j * (V_b j)ᴴ * W_bᴴ) by
        rw [reTrace_def, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← reTrace_def,
          Matrix.mul_assoc (W_b * V_b j)ᴴ, reTrace_mul_comm (W_b * V_b j)ᴴ]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    ring
  rw [cellDLPowLagrangian_def, cellDLPowLagrangian_def]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [zero_mul, add_zero, ← Finset.mul_sum, mul_sub]; ring

/-- Dual function `g_b^{DL}(ψ_b)` for the coupled sum-power top layer in cell `b`. -/
noncomputable def cellDLPowDualFn {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ)
    (psi_b : ℝ) : ℝ :=
  ⨆ P : {P : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ //
      ∀ j, (P j).PosSemidef},
    cellDLPowLagrangian cache b W_b V_b psi_b P.1

/-- Minimax weak duality and saddle-point complementary slackness for the per-cell coupled DL
power Lagrangian `cellDLPowLagrangian`. -/
theorem parallelDLTopLayer_weak_duality_and_saddlePoint {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) :
    ((⨆ P : {P : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ //
        ∀ j, (P j).PosSemidef},
      ⨅ psi : {psi : ℝ // 0 ≤ psi}, (cellDLPowLagrangian cache b W_b V_b psi.1 P.1 : EReal)) ≤
     (⨅ psi : {psi : ℝ // 0 ≤ psi},
      ⨆ P : {P : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ //
        ∀ j, (P j).PosSemidef}, (cellDLPowLagrangian cache b W_b V_b psi.1 P.1 : EReal))) ∧
    (∀ (psi0 : ℝ) (P0 : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ),
      0 ≤ psi0 → (∀ j, (P0 j).PosSemidef) →
      (∀ P, (∀ j, (P j).PosSemidef) →
        cellDLPowLagrangian cache b W_b V_b psi0 P ≤ cellDLPowLagrangian cache b W_b V_b psi0 P0) →
      (∀ psi, 0 ≤ psi →
        cellDLPowLagrangian cache b W_b V_b psi0 P0 ≤ cellDLPowLagrangian cache b W_b V_b psi P0) →
      (∑ j, reTrace (W_b * V_b j * P0 j * (V_b j)ᴴ * W_bᴴ) ≤ net.p_bs b) ∧
      psi0 * (net.p_bs b - ∑ j, reTrace (W_b * V_b j * P0 j * (V_b j)ᴴ * W_bᴴ)) = 0 ∧
      ∀ P, (∀ j, (P j).PosSemidef) →
        ∑ j, reTrace (W_b * V_b j * P j * (V_b j)ᴴ * W_bᴴ) ≤ net.p_bs b →
        cellDLPowLagrangian cache b W_b V_b 0 P ≤ cellDLPowLagrangian cache b W_b V_b 0 P0) := by
  refine ⟨iSup_le fun P ↦ le_iInf fun psi ↦ iInf_le_of_le psi (le_iSup_of_le P le_rfl), ?_⟩
  intro psi0 P0 hpsi0 _ hmax hmin
  let s := net.p_bs b - ∑ j, reTrace (W_b * V_b j * P0 j * (V_b j)ᴴ * W_bᴴ)
  have h1 := hmin (psi0 + 1) (by linarith)
  rw [cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b psi0 P0,
    cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b (psi0 + 1) P0] at h1
  have hs : 0 ≤ s := by change _ + psi0 * s ≤ _ + (psi0 + 1) * s at h1; linarith
  have h0 := hmin 0 le_rfl
  rw [cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b psi0 P0] at h0
  have hcs : psi0 * s = 0 := le_antisymm
    (by change _ + psi0 * s ≤ _ at h0; linarith) (mul_nonneg hpsi0 hs)
  refine ⟨sub_nonneg.mp hs, hcs, fun P hP_psd hP_feas ↦ ?_⟩
  have hm := hmax P hP_psd
  rw [cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b psi0 P,
    cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b psi0 P0] at hm
  have hm0 : cellDLPowLagrangian cache b W_b V_b 0 P + psi0 * (net.p_bs b - ∑ j,
      reTrace (W_b * V_b j * P j * (V_b j)ᴴ * W_bᴴ)) ≤
      cellDLPowLagrangian cache b W_b V_b 0 P0 + psi0 * s := hm
  rw [hcs, add_zero] at hm0
  linarith [mul_nonneg hpsi0 (sub_nonneg.mpr hP_feas)]

/-- Convexity of the per-cell DL dual function `cellDLPowDualFn` on `Set.Ioi 0`, together with
coupled multi-user sum-power bisection root convergence. -/
theorem parallelDLTopLayer_dual_convex_and_bisection {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B)
    {W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ}
    {V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ}
    (hWV : ∀ j, Function.Injective (W_b * V_b j).mulVec)
    (hR : ∀ j, (cache.R_dl_inv b j).PosSemidef)
    (hLin : ∀ j, (cache.L_dl_in b j).PosSemidef)
    (hLout : ∀ j, (cache.L_dl_out b j).PosSemidef)
    {a g : ∀ j : Fin (net.D_b b), Fin (net.d_dl b j) → ℝ} (ha : ∀ j r, 0 ≤ a j r)
    (hg : ∀ j r, 0 ≤ g j r) {lo hi : ℝ} (hlo_pos : 0 < lo) (hle : lo ≤ hi)
    (hlo : 0 < (∑ j, waterFillingTotalPower (net.w_dl b j) (a j) (g j) lo) - net.p_bs b)
    (hhi : (∑ j, waterFillingTotalPower (net.w_dl b j) (a j) (g j) hi) - net.p_bs b ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) (cellDLPowDualFn cache b W_b V_b) ∧
      (∀ (psi : ℝ), 0 < psi → ∀ j : Fin (net.D_b b),
        ∀ P : Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ, P.PosSemidef →
          powerAllocObj (net.w_dl b j) (Matrix.diagonal fun r ↦ (a j r : ℂ))
            (Matrix.diagonal fun r ↦ (g j r + psi : ℂ)) P ≤
          powerAllocObj (net.w_dl b j) (Matrix.diagonal fun r ↦ (a j r : ℂ))
            (Matrix.diagonal fun r ↦ (g j r + psi : ℂ))
            (diagWaterFilling (net.w_dl b j) (a j) fun r ↦ g j r + psi)) ∧
      let f : ℝ → ℝ := fun psi ↦
        (∑ j, waterFillingTotalPower (net.w_dl b j) (a j) (g j) psi) - net.p_bs b
      ∃ psi_star ∈ Set.Icc lo hi,
        Tendsto (fun n ↦ (bisectionIter f lo hi n).1) atTop (nhds psi_star) ∧
        Tendsto (fun n ↦ (bisectionIter f lo hi n).2) atTop (nhds psi_star) ∧
        (∑ j, waterFillingTotalPower (net.w_dl b j) (a j) (g j) psi_star) = net.p_bs b := by
  have hbdd : ∀ {psi : ℝ}, 0 < psi → BddAbove (Set.range fun P :
      {P : ∀ j : Fin (net.D_b b), Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ //
        ∀ j, (P j).PosSemidef} ↦ cellDLPowLagrangian cache b W_b V_b psi P.1) := by
    intro psi hpsi
    let B0 : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ := fun j ↦
      (W_b * V_b j)ᴴ * zDL2 cache b j psi * (W_b * V_b j)
    let A0 : ∀ j, Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ := fun j ↦
      (W_b * V_b j)ᴴ * zDL1 cache b j * (W_b * V_b j)
    have hB0 : ∀ j, (B0 j).PosDef := fun j ↦
      (posDef_zDL2 cache b j (hLin j) (hLout j) hpsi).conjTranspose_mul_mul_same (hWV j)
    have hA0 : ∀ j, (A0 j).PosSemidef := fun j ↦
      (posSemidef_zDL1 cache (hR j)).conjTranspose_mul_mul_same _
    choose C hC using fun j ↦ (by
      rcases (net.w_dl_nonneg b j).eq_or_lt with hj0 | hj_pos
      · refine ⟨0, fun P hP ↦ ?_⟩
        rw [powerAllocObj_def, ← hj0, zero_mul, zero_sub, neg_nonpos]
        classical
        have hsh : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).1.eq
        rw [reTrace_def, ← hP.trace_sqrt_mul_mul_sqrt (B0 j), ← reTrace_def]
        exact reTrace_nonneg_of_posSemidef
          (by nth_rw 1 [← hsh]; exact (hB0 j).posSemidef.conjTranspose_mul_mul_same _)
      · let Bsc : Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ :=
          (((net.w_dl b j)⁻¹ : ℝ) : ℂ) • B0 j
        let A' : Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ := A0 j + Bsc
        have hBs : Bsc.PosDef :=
          (hB0 j).smul (Complex.lt_def.mpr ⟨by simp [inv_pos.mpr hj_pos], by simp⟩)
        have hA' : A'.PosDef := Matrix.PosDef.posSemidef_add (hA0 j) hBs
        have hle_B : Bsc ≤ A' := by
          rw [Matrix.le_iff, show A' - Bsc = A0 j by dsimp [A']; abel]
          exact hA0 j
        have hinv_le : A'⁻¹ ≤ ((net.w_dl b j : ℝ) : ℂ) • (B0 j)⁻¹ := by
          have hinv := hBs.inv_le_inv hle_B
          have hinv_eq : Bsc⁻¹ = ((net.w_dl b j : ℝ) : ℂ) • (B0 j)⁻¹ := Matrix.inv_eq_right_inv (by
            dsimp only [Bsc]
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ hj_pos.ne', Complex.ofReal_one, one_smul,
              Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp (hB0 j).isUnit)])
          rwa [← hinv_eq]
        have hact : (activeMatrixWaterFilling (net.w_dl b j) A' (B0 j)).PosSemidef := by
          rw [activeMatrixWaterFilling_def]
          simpa [Matrix.le_iff] using hinv_le
        refine ⟨powerAllocObj (net.w_dl b j) A' (B0 j)
          (activeMatrixWaterFilling (net.w_dl b j) A' (B0 j)), fun P hP ↦ ?_⟩
        refine le_trans ?_ (powerAllocObj_le_activeMatrixWaterFilling hj_pos hA' (hB0 j) hact hP)
        classical
        have hlog : logReDet (1 + A0 j * P) ≤ logReDet (1 + A' * P) := by
          let SP := CFC.sqrt P
          have hSPh : SPᴴ = SP := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).1.eq
          have hSS : SP * SP = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
          have hd1 : (1 + A0 j * P).det = (1 + SP * A0 j * SP).det := by
            rw [← hSS, ← Matrix.mul_assoc (A0 j) SP SP, det_one_add_mul_comm (A0 j * SP) SP,
              ← Matrix.mul_assoc]
          have hd2 : (1 + A' * P).det = (1 + SP * A' * SP).det := by
            rw [← hSS, ← Matrix.mul_assoc A' SP SP, det_one_add_mul_comm (A' * SP) SP,
              ← Matrix.mul_assoc]
          rw [logReDet_def, logReDet_def, hd1, hd2, ← logReDet_def, ← logReDet_def]
          have hM1 : (1 + SP * A0 j * SP).PosDef := Matrix.PosDef.one.add_posSemidef
            (by nth_rw 1 [← hSPh]; exact (hA0 j).conjTranspose_mul_mul_same SP)
          have hM2 : (1 + SP * A' * SP).PosDef := Matrix.PosDef.one.add_posSemidef
            (by nth_rw 1 [← hSPh]; exact hA'.posSemidef.conjTranspose_mul_mul_same SP)
          have hdiff_psd : ((1 + SP * A' * SP) - (1 + SP * A0 j * SP)).PosSemidef := by
            rw [show (1 + SP * A' * SP) - (1 + SP * A0 j * SP) = SP * Bsc * SP by
              simp only [A', Matrix.mul_add, Matrix.add_mul]; abel]
            nth_rw 1 [← hSPh]
            exact hBs.posSemidef.conjTranspose_mul_mul_same SP
          have htan := logReDet_le_add_reTrace_inv_mul_sub hM2 hM1
          have hS2h : (CFC.sqrt (1 + SP * A' * SP)⁻¹)ᴴ = CFC.sqrt (1 + SP * A' * SP)⁻¹ :=
            (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 + SP * A' * SP)⁻¹)).1.eq
          have htr_nonneg :
              0 ≤ reTrace ((1 + SP * A' * SP)⁻¹ * ((1 + SP * A' * SP) - (1 + SP * A0 j * SP))) := by
            rw [reTrace_def, Matrix.trace_mul_comm ((1 + SP * A' * SP)⁻¹),
              ← hM2.inv.posSemidef.trace_sqrt_mul_mul_sqrt _, ← reTrace_def]
            exact reTrace_nonneg_of_posSemidef
              (by nth_rw 1 [← hS2h]; exact hdiff_psd.conjTranspose_mul_mul_same _)
          rw [show (1 + SP * A0 j * SP) - (1 + SP * A' * SP) =
              -((1 + SP * A' * SP) - (1 + SP * A0 j * SP)) by abel,
            Matrix.mul_neg, reTrace_neg] at htan
          linarith
        rw [powerAllocObj_def, powerAllocObj_def]
        linarith [mul_le_mul_of_nonneg_left hlog hj_pos.le] :
      ∃ C : ℝ, ∀ P : Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ,
        P.PosSemidef → powerAllocObj (net.w_dl b j) (A0 j) (B0 j) P ≤ C)
    exact ⟨(∑ j, C j) + psi * net.p_bs b, by
      rintro _ ⟨P, rfl⟩
      exact add_le_add (Finset.sum_le_sum fun j _ ↦ hC j _ (P.2 j)) le_rfl⟩
  refine ⟨⟨convex_Ioi 0, fun x hx y hy t₁ t₂ ht₁' ht₂' hsum ↦ ?_⟩, ?_⟩
  · have : Nonempty {P : ∀ j : Fin (net.D_b b),
        Matrix (Fin (net.d_dl b j)) (Fin (net.d_dl b j)) ℂ // ∀ j, (P j).PosSemidef} :=
      ⟨⟨fun _ ↦ 0, fun _ ↦ .zero⟩⟩
    refine ciSup_le fun P ↦ ?_
    have haff : cellDLPowLagrangian cache b W_b V_b (t₁ • x + t₂ • y) P.1 =
        t₁ • cellDLPowLagrangian cache b W_b V_b x P.1 +
          t₂ • cellDLPowLagrangian cache b W_b V_b y P.1 := by
      simp only [smul_eq_mul]
      rw [cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b (t₁ * x + t₂ * y) P.1,
        cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b x P.1,
        cellDLPowLagrangian_eq_primal_add_slack cache b W_b V_b y P.1]
      have h1 : (t₁ + t₂) * cellDLPowLagrangian cache b W_b V_b 0 P.1 =
          cellDLPowLagrangian cache b W_b V_b 0 P.1 := by rw [hsum, one_mul]
      linarith
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd hx) P) ht₁')
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd hy) P) ht₂')
  · refine ⟨fun psi hpsi j P hP ↦ ?_, ?_⟩
    · have hdiag_eq : (Matrix.diagonal fun r ↦ (g j r + psi : ℂ)) =
          Matrix.diagonal fun r ↦ ((g j r + psi : ℝ) : ℂ) := by
        congr 1; ext r; exact (Complex.ofReal_add _ _).symm
      rw [hdiag_eq]
      exact powerAllocObj_diagonal_le_diagWaterFilling
        (net.w_dl_nonneg b j) (ha j) (fun r ↦ add_pos_of_nonneg_of_pos (hg j r) hpsi) hP
    · let f : ℝ → ℝ := fun psi ↦
        (∑ j, waterFillingTotalPower (net.w_dl b j) (a j) (g j) psi) - net.p_bs b
      have hcont : ContinuousOn f (Set.Icc lo hi) :=
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_waterFillingTotalPower (net.w_dl b j) (a j) (hg j) hlo_pos).sub
          continuousOn_const
      obtain ⟨psi_star, hmem, ht₁, ht₂, hroot⟩ := bisectionIter_tendsto_root f hle hlo hhi hcont
      exact ⟨psi_star, hmem, ht₁, ht₂, sub_eq_zero.mp hroot⟩

end DLSubproblems

end Papers.arxiv_2112_02335
