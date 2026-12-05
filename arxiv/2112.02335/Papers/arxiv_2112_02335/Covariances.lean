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

public import Papers.arxiv_2112_02335.Defs

/-!
# Network Covariances, WSR Objective, Feasibility, and Two-Cell Benchmark Witness

This module formalizes the signal, interference-plus-noise, and total covariance matrices,
their positive-semidefiniteness and positive-definiteness theorems, the weighted sum-rate (WSR)
objective and its six-part user/cell decomposition, power and discrete phase-shifter feasibility
predicates, and a concrete non-degenerate two-cell network instantiation of `arXiv:2112.02335v11`.

## Main declarations

* `Papers.arxiv_2112_02335.ulTransmitCov`, `Papers.arxiv_2112_02335.dlTransmitCov`
* `Papers.arxiv_2112_02335.dlInterferenceCov`, `Papers.arxiv_2112_02335.dlTotalCov`
* `Papers.arxiv_2112_02335.ulInterferenceCov`, `Papers.arxiv_2112_02335.ulTotalCov`
* `Papers.arxiv_2112_02335.covGlobalWSR`, `Papers.arxiv_2112_02335.globalWSR`
* `Papers.arxiv_2112_02335.IsULPowerFeasible`, `Papers.arxiv_2112_02335.IsDLPowerFeasible`,
  `Papers.arxiv_2112_02335.IsPhaseFeasible`, `Papers.arxiv_2112_02335.IsWSRFeasible`
* `Papers.arxiv_2112_02335.twoCellBenchmarkNetwork`,
  `Papers.arxiv_2112_02335.twoCellFeasibleBeamformer_isWSRFeasible_and_injective`

## Source correspondence

* Section II and Section III of `main.tex`
  (`arXiv:2112.02335v11`).

## Formalization notes

* Line 428 swaps the uplink and downlink subtracted signal terms in `R_{\overline{k_b}}` and
  `R_{\overline{j_b}}`; we formalize
  `R_{\overline{k_b}} = R_{k_b} - F_bᴴ H_{k_b} T_{k_b} H_{k_b}ᴴ F_b` and
  `R_{\overline{j_b}} = R_{j_b} - H_{j_b} Q_{j_b} H_{j_b}ᴴ` consistent with the covariance and
  Lagrangian equations.
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder

/-! ### 1. Transmit, undistorted, interference-plus-noise, and total covariances -/

/-- Uplink transmit covariance matrix `T_{k_b} = U_{k_b} U_{k_b}ᴴ`. -/
def ulTransmitCov {net : MulticellFDNetwork} (bf : HybridBeamformer net) : ULCovFamily net :=
  fun b k ↦ bf.U b k * (bf.U b k)ᴴ

theorem ulTransmitCov_def {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulTransmitCov bf b k = bf.U b k * (bf.U b k)ᴴ := by rfl

/-- Uplink transmit covariance matrices `U_{k_b} U_{k_b}ᴴ` are positive semidefinite. -/
theorem posSemidef_ulTransmitCov {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    (ulTransmitCov bf b k).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (bf.U b k)

/-- Downlink effective transmit covariance matrix `Q_{j_b} = W_b V_{j_b} V_{j_b}ᴴ W_bᴴ`. -/
def dlTransmitCov {net : MulticellFDNetwork} (bf : HybridBeamformer net) : DLCovFamily net :=
  fun b j ↦ (bf.W b * bf.V b j) * (bf.W b * bf.V b j)ᴴ

theorem dlTransmitCov_def {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlTransmitCov bf b j = (bf.W b * bf.V b j) * (bf.W b * bf.V b j)ᴴ := by rfl

/-- Factored form `W_b (V_{j_b} V_{j_b}ᴴ) W_bᴴ` of `dlTransmitCov`. -/
theorem dlTransmitCov_eq {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlTransmitCov bf b j = bf.W b * (bf.V b j * (bf.V b j)ᴴ) * (bf.W b)ᴴ := by
  simp [dlTransmitCov, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Downlink transmit covariance matrices are positive semidefinite. -/
theorem posSemidef_dlTransmitCov {net : MulticellFDNetwork} (bf : HybridBeamformer net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlTransmitCov bf b j).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (bf.W b * bf.V b j)

/-- Covariance `Φ_{j_b}` of the undistorted signal arriving at DL user `j_b`. -/
def dlUndistortedCov (net : MulticellFDNetwork) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ :=
  ∑ c : Fin net.B,
    (net.H_bs_dl b j c * (∑ n_c : Fin (net.D_b c), Q c n_c) * (net.H_bs_dl b j c)ᴴ +
     ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c * T c k_c * (net.H_ci b j c k_c)ᴴ)

theorem dlUndistortedCov_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlUndistortedCov net T Q b j =
      ∑ c : Fin net.B,
        (net.H_bs_dl b j c * (∑ n_c : Fin (net.D_b c), Q c n_c) * (net.H_bs_dl b j c)ᴴ +
         ∑ k_c : Fin (net.U_b c), net.H_ci b j c k_c * T c k_c * (net.H_ci b j c k_c)ᴴ) := by rfl

/-- Antenna-level covariance of the undistorted signal arriving at FD BS `b` before `F_b`. -/
def ulAntennaUndistortedCov (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ :=
  ∑ c : Fin net.B,
    ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * T c k_c * (net.H_ul_bs b c k_c)ᴴ) +
     net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), Q c j_c) * (net.H_bs_bs b c)ᴴ)

theorem ulAntennaUndistortedCov_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    ulAntennaUndistortedCov net T Q b =
      ∑ c : Fin net.B,
        ((∑ k_c : Fin (net.U_b c), net.H_ul_bs b c k_c * T c k_c * (net.H_ul_bs b c k_c)ᴴ) +
         net.H_bs_bs b c * (∑ j_c : Fin (net.D_b c), Q c j_c) * (net.H_bs_bs b c)ᴴ) := by rfl

/-- Covariance `Φ_b = F_bᴴ Φ_b^a F_b` of the undistorted signal at FD BS `b` after `F_b`. -/
def ulUndistortedCov (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ :=
  (F b)ᴴ * ulAntennaUndistortedCov net T Q b * F b

theorem ulUndistortedCov_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    ulUndistortedCov net F T Q b = (F b)ᴴ * ulAntennaUndistortedCov net T Q b * F b := by rfl

/-- Total received signal-plus-interference-plus-noise covariance `R_{j_b}` at DL user `j_b`. -/
def dlTotalCov (net : MulticellFDNetwork) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ :=
  (∑ c : Fin net.B,
    (net.H_bs_dl b j c *
      (∑ n_c : Fin (net.D_b c), (Q c n_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c n_c).diag)) *
      (net.H_bs_dl b j c)ᴴ +
     ∑ k_c : Fin (net.U_b c),
      net.H_ci b j c k_c *
        (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
        (net.H_ci b j c k_c)ᴴ)) +
  (net.beta_dl b j : ℂ) • Matrix.diagonal (dlUndistortedCov net T Q b j).diag +
  (net.sigma_dl_sq b j : ℂ) • (1 : Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ)

theorem dlTotalCov_def (net : MulticellFDNetwork) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlTotalCov net T Q b j =
      (∑ c : Fin net.B,
        (net.H_bs_dl b j c *
          (∑ n_c : Fin (net.D_b c),
            (Q c n_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c n_c).diag)) *
          (net.H_bs_dl b j c)ᴴ +
         ∑ k_c : Fin (net.U_b c),
          net.H_ci b j c k_c *
            (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
            (net.H_ci b j c k_c)ᴴ)) +
      (net.beta_dl b j : ℂ) • Matrix.diagonal (dlUndistortedCov net T Q b j).diag +
      (net.sigma_dl_sq b j : ℂ) • (1 : Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ) := by
  rfl

/-- Interference-plus-noise covariance `R_{\overline{j_b}} = R_{j_b} - H_{j_b} Q_{j_b} H_{j_b}ᴴ`
at DL user `j_b`. -/
def dlInterferenceCov (net : MulticellFDNetwork) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ :=
  dlTotalCov net T Q b j - net.H_dl b j * Q b j * (net.H_dl b j)ᴴ

theorem dlInterferenceCov_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlInterferenceCov net T Q b j =
      dlTotalCov net T Q b j - net.H_dl b j * Q b j * (net.H_dl b j)ᴴ := by rfl

@[simp]
theorem dlInterferenceCov_add_signal (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlInterferenceCov net T Q b j + net.H_dl b j * Q b j * (net.H_dl b j)ᴴ =
      dlTotalCov net T Q b j :=
  sub_add_cancel _ _

/-- Antenna-level total received covariance `R_{k_b}^a` at FD BS `b` before `F_b`. -/
def ulAntennaTotalCov (net : MulticellFDNetwork) (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) : Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ :=
  (∑ c : Fin net.B,
    ((∑ k_c : Fin (net.U_b c),
      net.H_ul_bs b c k_c *
        (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
        (net.H_ul_bs b c k_c)ᴴ) +
     net.H_bs_bs b c *
      (∑ j_c : Fin (net.D_b c), (Q c j_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c j_c).diag)) *
      (net.H_bs_bs b c)ᴴ)) +
  (net.sigma_bs_sq b : ℂ) • (1 : Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ)

theorem ulAntennaTotalCov_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    ulAntennaTotalCov net T Q b =
      (∑ c : Fin net.B,
        ((∑ k_c : Fin (net.U_b c),
          net.H_ul_bs b c k_c *
            (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ) +
         net.H_bs_bs b c *
          (∑ j_c : Fin (net.D_b c),
            (Q c j_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c j_c).diag)) *
          (net.H_bs_bs b c)ᴴ)) +
      (net.sigma_bs_sq b : ℂ) • (1 : Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ) := by rfl

/-- Antenna-level interference-plus-noise covariance `R_{\overline{k_b}}^a` for UL user `k_b` at
FD BS `b` before `F_b`. -/
def ulAntennaInterferenceCov (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ :=
  ulAntennaTotalCov net T Q b - net.H_ul b k * T b k * (net.H_ul b k)ᴴ

theorem ulAntennaInterferenceCov_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulAntennaInterferenceCov net T Q b k =
      ulAntennaTotalCov net T Q b - net.H_ul b k * T b k * (net.H_ul b k)ᴴ := by rfl

@[simp]
theorem ulAntennaInterferenceCov_add_signal (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulAntennaInterferenceCov net T Q b k + net.H_ul b k * T b k * (net.H_ul b k)ᴴ =
      ulAntennaTotalCov net T Q b :=
  sub_add_cancel _ _

/-- Total received covariance `R_{k_b}` at FD BS `b` after analog combiner `F_b`. -/
def ulTotalCov (net : MulticellFDNetwork) (F : CombinerFamily net) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ :=
  (F b)ᴴ * ulAntennaTotalCov net T Q b * F b +
    (net.beta_bs b : ℂ) • Matrix.diagonal (ulUndistortedCov net F T Q b).diag

theorem ulTotalCov_def (net : MulticellFDNetwork) (F : CombinerFamily net) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    ulTotalCov net F T Q b =
      (F b)ᴴ * ulAntennaTotalCov net T Q b * F b +
        (net.beta_bs b : ℂ) • Matrix.diagonal (ulUndistortedCov net F T Q b).diag := by rfl

/-- Interference-plus-noise covariance `R_{\overline{k_b}}` for UL user `k_b` at FD BS `b` after
analog combiner `F_b`. -/
def ulInterferenceCov (net : MulticellFDNetwork) (F : CombinerFamily net) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ :=
  (F b)ᴴ * ulAntennaInterferenceCov net T Q b k * F b +
    (net.beta_bs b : ℂ) • Matrix.diagonal (ulUndistortedCov net F T Q b).diag

theorem ulInterferenceCov_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulInterferenceCov net F T Q b k =
      (F b)ᴴ * ulAntennaInterferenceCov net T Q b k * F b +
        (net.beta_bs b : ℂ) • Matrix.diagonal (ulUndistortedCov net F T Q b).diag := by rfl

/-- Additive signal-plus-interference decomposition of `ulTotalCov`. -/
theorem ulInterferenceCov_add_signal (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulInterferenceCov net F T Q b k +
      (F b)ᴴ * (net.H_ul b k * T b k * (net.H_ul b k)ᴴ) * F b =
      ulTotalCov net F T Q b := by
  simp only [ulInterferenceCov, ulTotalCov, ulAntennaInterferenceCov]
  have h : (F b)ᴴ * (ulAntennaTotalCov net T Q b - net.H_ul b k * T b k * (net.H_ul b k)ᴴ) * F b +
      (F b)ᴴ * (net.H_ul b k * T b k * (net.H_ul b k)ᴴ) * F b =
      (F b)ᴴ * ulAntennaTotalCov net T Q b * F b := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]
  rw [add_right_comm, h]

/-- When receive LDR factor `β_b = 0`, `ulTotalCov` reduces to `F_bᴴ R_{k_b}^a F_b`. -/
theorem ulTotalCov_eq_of_beta_bs_zero (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) {b : Fin net.B} (hbeta : net.beta_bs b = 0) :
    ulTotalCov net F T Q b = (F b)ᴴ * ulAntennaTotalCov net T Q b * F b := by
  simp [ulTotalCov, hbeta]

/-- When receive LDR factor `β_b = 0`, `ulInterferenceCov` reduces to
`F_bᴴ R_{\overline{k_b}}^a F_b`. -/
theorem ulInterferenceCov_eq_of_beta_bs_zero (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) {b : Fin net.B} (hbeta : net.beta_bs b = 0)
    (k : Fin (net.U_b b)) :
    ulInterferenceCov net F T Q b k = (F b)ᴴ * ulAntennaInterferenceCov net T Q b k * F b := by
  simp [ulInterferenceCov, hbeta]

/-! ### 2. Positive-semidefiniteness and positive-definiteness of network covariances -/

private lemma posSemidef_real_smul {n : Type*} {M : Matrix n n ℂ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

private lemma posDef_real_smul_one {n : Type*} [DecidableEq n]
    {c : ℝ} (hc : 0 < c) : ((c : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
  Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp [hc], by simp⟩)

/-- `dlUndistortedCov` is positive semidefinite for positive-semidefinite `(T, Q)`. -/
theorem posSemidef_dlUndistortedCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlUndistortedCov net T Q b j).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun c _ ↦ ?_
  refine Matrix.PosSemidef.add
    ((Matrix.posSemidef_sum Finset.univ fun n_c _ ↦ hQ c n_c).mul_mul_conjTranspose_same
      (net.H_bs_dl b j c)) ?_
  exact Matrix.posSemidef_sum Finset.univ fun k_c _ ↦
    (hT c k_c).mul_mul_conjTranspose_same (net.H_ci b j c k_c)

/-- `ulAntennaUndistortedCov` is positive semidefinite for positive-semidefinite `(T, Q)`. -/
theorem posSemidef_ulAntennaUndistortedCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) :
    (ulAntennaUndistortedCov net T Q b).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun c _ ↦ ?_
  refine Matrix.PosSemidef.add
    (Matrix.posSemidef_sum Finset.univ fun k_c _ ↦
      (hT c k_c).mul_mul_conjTranspose_same (net.H_ul_bs b c k_c)) ?_
  exact (Matrix.posSemidef_sum Finset.univ fun j_c _ ↦ hQ c j_c).mul_mul_conjTranspose_same
    (net.H_bs_bs b c)

/-- Downlink interference-plus-noise covariance `dlInterferenceCov` is strictly positive definite
for all positive-semidefinite transmit covariances `(T, Q)`. -/
theorem posDef_dlInterferenceCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlInterferenceCov net T Q b j).PosDef := by
  have hmain :
      dlInterferenceCov net T Q b j =
        ((∑ c ∈ Finset.univ.erase b,
          net.H_bs_dl b j c *
            (∑ n_c : Fin (net.D_b c),
              (Q c n_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c n_c).diag)) *
            (net.H_bs_dl b j c)ᴴ) +
         net.H_dl b j *
          ((∑ n_b ∈ Finset.univ.erase j, Q b n_b) +
            ∑ n_b : Fin (net.D_b b), (net.k_bs b : ℂ) • Matrix.diagonal (Q b n_b).diag) *
          (net.H_dl b j)ᴴ +
         (∑ c : Fin net.B, ∑ k_c : Fin (net.U_b c),
          net.H_ci b j c k_c *
            (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
            (net.H_ci b j c k_c)ᴴ) +
         (net.beta_dl b j : ℂ) • Matrix.diagonal (dlUndistortedCov net T Q b j).diag) +
        (net.sigma_dl_sq b j : ℂ) • 1 := by
    simp only [dlInterferenceCov, dlTotalCov, MulticellFDNetwork.H_dl_def]
    rw [Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have hsplit :
        ∑ n_b : Fin (net.D_b b), (Q b n_b + (net.k_bs b : ℂ) • Matrix.diagonal (Q b n_b).diag) =
        (Q b j + ∑ n_b ∈ Finset.univ.erase j, Q b n_b) +
          ∑ n_b : Fin (net.D_b b), (net.k_bs b : ℂ) • Matrix.diagonal (Q b n_b).diag := by
      rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [hsplit]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hmain]
  refine Matrix.PosDef.posSemidef_add ?_ (posDef_real_smul_one (net.sigma_dl_sq_pos b j))
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_) ?_
  · refine Matrix.posSemidef_sum _ fun c _ ↦ ?_
    refine (Matrix.posSemidef_sum _ fun n_c _ ↦ ?_).mul_mul_conjTranspose_same _
    exact Matrix.PosSemidef.add (hQ c n_c)
      (posSemidef_real_smul (posSemidef_diagonal_diag (hQ c n_c)) (net.k_bs_nonneg c))
  · refine (Matrix.PosSemidef.add
      (Matrix.posSemidef_sum _ fun n_b _ ↦ hQ b n_b) ?_).mul_mul_conjTranspose_same _
    exact Matrix.posSemidef_sum _ fun n_b _ ↦
      posSemidef_real_smul (posSemidef_diagonal_diag (hQ b n_b)) (net.k_bs_nonneg b)
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦ ?_
    exact (Matrix.PosSemidef.add (hT c k_c)
      (posSemidef_real_smul (posSemidef_diagonal_diag (hT c k_c))
        (net.k_ul_nonneg c k_c))).mul_mul_conjTranspose_same _
  · exact posSemidef_real_smul
      (posSemidef_diagonal_diag (posSemidef_dlUndistortedCov net hT hQ b j))
      (net.beta_dl_nonneg b j)

/-- Downlink total received covariance `dlTotalCov` is strictly positive definite for all
positive-semidefinite transmit covariances `(T, Q)`. -/
theorem posDef_dlTotalCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlTotalCov net T Q b j).PosDef := by
  rw [← dlInterferenceCov_add_signal net T Q b j]
  exact (posDef_dlInterferenceCov net hT hQ b j).add_posSemidef
    ((hQ b j).mul_mul_conjTranspose_same _)

/-- Antenna-level uplink interference-plus-noise covariance `ulAntennaInterferenceCov` is strictly
positive definite for all positive-semidefinite `(T, Q)`. -/
theorem posDef_ulAntennaInterferenceCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    (ulAntennaInterferenceCov net T Q b k).PosDef := by
  have hmain :
      ulAntennaInterferenceCov net T Q b k =
        ((∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c),
          net.H_ul_bs b c k_c *
            (T c k_c + (net.k_ul c k_c : ℂ) • Matrix.diagonal (T c k_c).diag) *
            (net.H_ul_bs b c k_c)ᴴ) +
         (∑ m_b ∈ Finset.univ.erase k, net.H_ul b m_b * T b m_b * (net.H_ul b m_b)ᴴ) +
         (∑ m_b : Fin (net.U_b b),
          net.H_ul b m_b * ((net.k_ul b m_b : ℂ) • Matrix.diagonal (T b m_b).diag) *
            (net.H_ul b m_b)ᴴ) +
         (∑ c : Fin net.B,
          net.H_bs_bs b c *
            (∑ j_c : Fin (net.D_b c),
              (Q c j_c + (net.k_bs c : ℂ) • Matrix.diagonal (Q c j_c).diag)) *
            (net.H_bs_bs b c)ᴴ)) +
        (net.sigma_bs_sq b : ℂ) • 1 := by
    simp only [ulAntennaInterferenceCov, ulAntennaTotalCov, MulticellFDNetwork.H_ul_def]
    rw [Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have hsplit :
        ∑ k_c : Fin (net.U_b b),
          net.H_ul_bs b b k_c *
            (T b k_c + (net.k_ul b k_c : ℂ) • Matrix.diagonal (T b k_c).diag) *
            (net.H_ul_bs b b k_c)ᴴ =
        (net.H_ul_bs b b k * T b k * (net.H_ul_bs b b k)ᴴ +
          ∑ m_b ∈ Finset.univ.erase k, net.H_ul_bs b b m_b * T b m_b * (net.H_ul_bs b b m_b)ᴴ) +
        ∑ m_b : Fin (net.U_b b),
          net.H_ul_bs b b m_b * ((net.k_ul b m_b : ℂ) • Matrix.diagonal (T b m_b).diag) *
            (net.H_ul_bs b b m_b)ᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [hsplit]
    abel
  rw [hmain]
  refine Matrix.PosDef.posSemidef_add ?_ (posDef_real_smul_one (net.sigma_bs_sq_pos b))
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_) ?_
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦ ?_
    exact (Matrix.PosSemidef.add (hT c k_c)
      (posSemidef_real_smul (posSemidef_diagonal_diag (hT c k_c))
        (net.k_ul_nonneg c k_c))).mul_mul_conjTranspose_same _
  · exact Matrix.posSemidef_sum _ fun m_b _ ↦ (hT b m_b).mul_mul_conjTranspose_same _
  · exact Matrix.posSemidef_sum _ fun m_b _ ↦
      (posSemidef_real_smul (posSemidef_diagonal_diag (hT b m_b))
        (net.k_ul_nonneg b m_b)).mul_mul_conjTranspose_same _
  · refine Matrix.posSemidef_sum _ fun c _ ↦ ?_
    refine (Matrix.posSemidef_sum _ fun j_c _ ↦ ?_).mul_mul_conjTranspose_same _
    exact Matrix.PosSemidef.add (hQ c j_c)
      (posSemidef_real_smul (posSemidef_diagonal_diag (hQ c j_c)) (net.k_bs_nonneg c))

/-- Antenna-level total uplink covariance `ulAntennaTotalCov` is strictly positive definite for all
positive-semidefinite `(T, Q)`. -/
theorem posDef_ulAntennaTotalCov (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) :
    (ulAntennaTotalCov net T Q b).PosDef := by
  by_cases hU : 0 < net.U_b b
  · let k₀ : Fin (net.U_b b) := ⟨0, hU⟩
    rw [← ulAntennaInterferenceCov_add_signal net T Q b k₀]
    exact (posDef_ulAntennaInterferenceCov net hT hQ b k₀).add_posSemidef
      ((hT b k₀).mul_mul_conjTranspose_same _)
  · refine Matrix.PosDef.posSemidef_add ?_ (posDef_real_smul_one (net.sigma_bs_sq_pos b))
    refine Matrix.posSemidef_sum _ fun c _ ↦ ?_
    refine Matrix.PosSemidef.add (Matrix.posSemidef_sum _ fun k_c _ ↦ ?_) ?_
    · exact (Matrix.PosSemidef.add (hT c k_c)
        (posSemidef_real_smul (posSemidef_diagonal_diag (hT c k_c))
          (net.k_ul_nonneg c k_c))).mul_mul_conjTranspose_same _
    · refine (Matrix.posSemidef_sum _ fun j_c _ ↦ ?_).mul_mul_conjTranspose_same _
      exact Matrix.PosSemidef.add (hQ c j_c)
        (posSemidef_real_smul (posSemidef_diagonal_diag (hQ c j_c)) (net.k_bs_nonneg c))

/-- Post-combiner uplink interference-plus-noise covariance `ulInterferenceCov` is strictly positive
definite whenever combiner `F b` has linearly independent columns (`Injective (F b).mulVec`). -/
theorem posDef_ulInterferenceCov (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    {b : Fin net.B} (hF : Function.Injective (F b).mulVec) (k : Fin (net.U_b b)) :
    (ulInterferenceCov net F T Q b k).PosDef := by
  have hpsd := (posSemidef_ulAntennaUndistortedCov net hT hQ b).conjTranspose_mul_mul_same (F b)
  refine ((posDef_ulAntennaInterferenceCov net hT hQ b k).conjTranspose_mul_mul_same
    hF).add_posSemidef ?_
  exact posSemidef_real_smul (posSemidef_diagonal_diag hpsd) (net.beta_bs_nonneg b)

/-- Post-combiner uplink total covariance `ulTotalCov` is strictly positive definite whenever
analog combiner `F b` has linearly independent columns (`Injective (F b).mulVec`). -/
theorem posDef_ulTotalCov (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    {b : Fin net.B} (hF : Function.Injective (F b).mulVec) :
    (ulTotalCov net F T Q b).PosDef := by
  have hpsd := (posSemidef_ulAntennaUndistortedCov net hT hQ b).conjTranspose_mul_mul_same (F b)
  refine ((posDef_ulAntennaTotalCov net hT hQ b).conjTranspose_mul_mul_same hF).add_posSemidef ?_
  exact posSemidef_real_smul (posSemidef_diagonal_diag hpsd) (net.beta_bs_nonneg b)

/-! ### 3. Weighted sum-rate (WSR), additive decompositions, and constraints -/

/-- Weighted achievable rate `w_{k_b} ln det(R_{\overline{k_b}}⁻¹ R_{k_b})` of UL user `k_b`. -/
noncomputable def ulWeightedRate (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) : ℝ :=
  net.w_ul b k * logReDet ((ulInterferenceCov net F T Q b k)⁻¹ * ulTotalCov net F T Q b)

theorem ulWeightedRate_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulWeightedRate net F T Q b k =
      net.w_ul b k * logReDet ((ulInterferenceCov net F T Q b k)⁻¹ * ulTotalCov net F T Q b) := by
  rfl

/-- Weighted achievable rate `w_{j_b} ln det(R_{\overline{j_b}}⁻¹ R_{j_b})` of DL user `j_b`. -/
noncomputable def dlWeightedRate (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) : ℝ :=
  net.w_dl b j * logReDet ((dlInterferenceCov net T Q b j)⁻¹ * dlTotalCov net T Q b j)

theorem dlWeightedRate_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlWeightedRate net T Q b j =
      net.w_dl b j * logReDet ((dlInterferenceCov net T Q b j)⁻¹ * dlTotalCov net T Q b j) := by
  rfl

/-- Cell-level uplink weighted sum-rate `∑_{k_b ∈ 𝒰_b} WR_{k_b}^{UL}`. -/
noncomputable def cellULWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) : ℝ :=
  ∑ k : Fin (net.U_b b), ulWeightedRate net F T Q b k

theorem cellULWSR_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    cellULWSR net F T Q b = ∑ k : Fin (net.U_b b), ulWeightedRate net F T Q b k := by rfl

/-- Cell-level downlink weighted sum-rate `∑_{j_b ∈ 𝒟_b} WR_{j_b}^{DL}`. -/
noncomputable def cellDLWSR (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) : ℝ :=
  ∑ j : Fin (net.D_b b), dlWeightedRate net T Q b j

theorem cellDLWSR_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    cellDLWSR net T Q b = ∑ j : Fin (net.D_b b), dlWeightedRate net T Q b j := by rfl

/-- Global network weighted sum-rate `WSR(F, T, Q)` in covariance coordinates. -/
noncomputable def covGlobalWSR (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) : ℝ :=
  ∑ b : Fin net.B, (cellULWSR net F T Q b + cellDLWSR net T Q b)

theorem covGlobalWSR_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) :
    covGlobalWSR net F T Q =
      ∑ b : Fin net.B, (cellULWSR net F T Q b + cellDLWSR net T Q b) := by rfl

/-- Global network weighted sum-rate `WSR(bf)` evaluated on a `HybridBeamformer`. -/
noncomputable def globalWSR {net : MulticellFDNetwork} (bf : HybridBeamformer net) : ℝ :=
  covGlobalWSR net bf.F (ulTransmitCov bf) (dlTransmitCov bf)

theorem globalWSR_def {net : MulticellFDNetwork} (bf : HybridBeamformer net) :
    globalWSR bf = covGlobalWSR net bf.F (ulTransmitCov bf) (dlTransmitCov bf) := by rfl

/-- Six-term additive decomposition of `covGlobalWSR` isolating a distinguished UL user `k_b` and
DL user `j_b` in cell `b` from the remaining in-cell and out-cell rate sums. -/
theorem covGlobalWSR_eq_six_part_split (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net)
    (b : Fin net.B) (k_b : Fin (net.U_b b)) (j_b : Fin (net.D_b b)) :
    covGlobalWSR net F T Q =
      ulWeightedRate net F T Q b k_b +
      (∑ m_b ∈ Finset.univ.erase k_b, ulWeightedRate net F T Q b m_b) +
      dlWeightedRate net T Q b j_b +
      (∑ l_b ∈ Finset.univ.erase j_b, dlWeightedRate net T Q b l_b) +
      (∑ c ∈ Finset.univ.erase b, cellULWSR net F T Q c) +
      (∑ c ∈ Finset.univ.erase b, cellDLWSR net T Q c) := by
  simp only [covGlobalWSR, cellULWSR, cellDLWSR]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_b)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_b)]
  ring

/-- Uplink per-user transmit power constraint `Re(Tr(U_{k_b} U_{k_b}ᴴ)) ≤ p_{k_b}`. -/
def IsULPowerFeasible {net : MulticellFDNetwork} (bf : HybridBeamformer net) : Prop :=
  ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
    reTrace (ulTransmitCov bf b k) ≤ net.p_ul b k

@[simp]
theorem isULPowerFeasible_iff {net : MulticellFDNetwork} (bf : HybridBeamformer net) :
    IsULPowerFeasible bf ↔
      ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
        reTrace (ulTransmitCov bf b k) ≤ net.p_ul b k := by rfl

/-- Downlink per-BS coupled transmit sum-power constraint
`Re(Tr(∑_{j ∈ 𝒟_b} W_b V_j V_jᴴ W_bᴴ)) ≤ p_b`. -/
def IsDLPowerFeasible {net : MulticellFDNetwork} (bf : HybridBeamformer net) : Prop :=
  ∀ b : Fin net.B,
    reTrace (∑ j : Fin (net.D_b b), dlTransmitCov bf b j) ≤ net.p_bs b

@[simp]
theorem isDLPowerFeasible_iff {net : MulticellFDNetwork} (bf : HybridBeamformer net) :
    IsDLPowerFeasible bf ↔
      ∀ b : Fin net.B,
        reTrace (∑ j : Fin (net.D_b b), dlTransmitCov bf b j) ≤ net.p_bs b := by rfl

/-- Discrete phase-shifter constraint requiring all analog beamformer and combiner entries to
belong to `phaseAlphabet (net.n_phase b)`. -/
def IsPhaseFeasible {net : MulticellFDNetwork} (bf : HybridBeamformer net) : Prop :=
  ∀ b : Fin net.B,
    (∀ m n, bf.W b m n ∈ phaseAlphabet (net.n_phase b)) ∧
    (∀ m n, bf.F b m n ∈ phaseAlphabet (net.n_phase b))

@[simp]
theorem isPhaseFeasible_iff {net : MulticellFDNetwork} (bf : HybridBeamformer net) :
    IsPhaseFeasible bf ↔
      ∀ b : Fin net.B,
        (∀ m n, bf.W b m n ∈ phaseAlphabet (net.n_phase b)) ∧
        (∀ m n, bf.F b m n ∈ phaseAlphabet (net.n_phase b)) := by rfl

/-- Joint power and discrete phase-shifter feasibility of a hybrid beamformer. -/
def IsWSRFeasible {net : MulticellFDNetwork} (bf : HybridBeamformer net) : Prop :=
  IsULPowerFeasible bf ∧ IsDLPowerFeasible bf ∧ IsPhaseFeasible bf

@[simp]
theorem isWSRFeasible_iff {net : MulticellFDNetwork} (bf : HybridBeamformer net) :
    IsWSRFeasible bf ↔ IsULPowerFeasible bf ∧ IsDLPowerFeasible bf ∧ IsPhaseFeasible bf := by
  rfl

/-! ### 4. Concrete non-degenerate two-cell network witness -/

/-- Non-degenerate two-cell (`B = 2`) full-duplex multi-antenna network with one multi-antenna DL
and UL user per cell (`M_b = N_b = M_RF = N_RF = N_dl = M_ul = 2`, `d_dl = d_ul = 2`), positive
LDR and thermal noise parameters, and nonzero direct, Rician SI, and cross-cell channels. -/
@[expose]
noncomputable def twoCellBenchmarkNetwork : MulticellFDNetwork where
  B := 2
  D_b := fun _ ↦ 1
  U_b := fun _ ↦ 1
  M_b := fun _ ↦ 2
  N_b := fun _ ↦ 2
  M_RF := fun _ ↦ 2
  N_RF := fun _ ↦ 2
  N_dl := fun _ _ ↦ 2
  M_ul := fun _ _ ↦ 2
  d_dl := fun _ _ ↦ 2
  d_ul := fun _ _ ↦ 2
  n_phase := fun _ ↦ 4
  k_ul := fun _ _ ↦ 1 / 100
  beta_dl := fun _ _ ↦ 1 / 100
  k_bs := fun _ ↦ 1 / 100
  beta_bs := fun _ ↦ 1 / 100
  sigma_bs_sq := fun _ ↦ 1 / 10
  sigma_dl_sq := fun _ _ ↦ 1 / 10
  w_ul := fun _ _ ↦ 1
  w_dl := fun _ _ ↦ 1
  p_ul := fun _ _ ↦ 1
  p_bs := fun _ ↦ 1
  H_bs_dl := fun b _ c ↦ if b = c then (2 : Matrix (Fin 2) (Fin 2) ℂ) else ((1 / 5 : ℂ) • 1)
  H_ul_bs := fun b c _ ↦ if b = c then (2 : Matrix (Fin 2) (Fin 2) ℂ) else ((1 / 5 : ℂ) • 1)
  H_ci := fun b _ c _ ↦ if b = c then ((1 / 4 : ℂ) • 1) else ((1 / 10 : ℂ) • 1)
  H_bs_bs := fun b c ↦
    if b = c then
      ricianSIChannel 1 (losChannel 2 2 1 1 (fun _ _ ↦ 2)) ((1 / 2 : ℂ) • 1)
    else ((1 / 8 : ℂ) • 1)
  sigma_bs_sq_pos := fun _ ↦ by norm_num
  sigma_dl_sq_pos := fun _ _ ↦ by norm_num
  k_ul_nonneg := fun _ _ ↦ by norm_num
  beta_dl_nonneg := fun _ _ ↦ by norm_num
  k_bs_nonneg := fun _ ↦ by norm_num
  beta_bs_nonneg := fun _ ↦ by norm_num
  w_ul_nonneg := fun _ _ ↦ by norm_num
  w_dl_nonneg := fun _ _ ↦ by norm_num
  p_ul_nonneg := fun _ _ ↦ by norm_num
  p_bs_nonneg := fun _ ↦ by norm_num
  n_phase_pos := fun _ ↦ by norm_num

@[simp]
theorem twoCellBenchmarkNetwork_H_bs_dl (b : Fin twoCellBenchmarkNetwork.B)
    (j : Fin (twoCellBenchmarkNetwork.D_b b)) (c : Fin twoCellBenchmarkNetwork.B) :
    twoCellBenchmarkNetwork.H_bs_dl b j c =
      if b = c then (2 : Matrix (Fin 2) (Fin 2) ℂ) else ((1 / 5 : ℂ) • 1) := by rfl

@[simp]
theorem twoCellBenchmarkNetwork_w_dl (b : Fin twoCellBenchmarkNetwork.B)
    (j : Fin (twoCellBenchmarkNetwork.D_b b)) :
    twoCellBenchmarkNetwork.w_dl b j = 1 := by rfl

/-- Two-by-two Hadamard phase matrix `[[1, 1], [1, -1]]` with entries in `phaseAlphabet 4`. -/
@[expose]
def hadamardTwoPhaseMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then (-1 : ℂ) else 1

theorem hadamardTwoPhaseMatrix_def :
    hadamardTwoPhaseMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i.1 = 1 ∧ j.1 = 1 then (-1 : ℂ) else 1 := by rfl

private lemma one_mem_phaseAlphabet_four : (1 : ℂ) ∈ phaseAlphabet 4 := by
  rw [phaseAlphabet_def]
  exact ⟨⟨0, by decide⟩, by simp⟩

private lemma neg_one_mem_phaseAlphabet_four : (-1 : ℂ) ∈ phaseAlphabet 4 := by
  rw [phaseAlphabet_def]
  refine ⟨⟨2, by decide⟩, ?_⟩
  have h : (((2 : ℝ) * Real.pi * (2 : ℝ) / (4 : ℝ) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  simpa using (congr_arg Complex.exp h).trans Complex.exp_pi_mul_I

private lemma hadamardTwoPhaseMatrix_mem_phaseAlphabet (i j : Fin 2) :
    hadamardTwoPhaseMatrix i j ∈ phaseAlphabet 4 := by
  dsimp [hadamardTwoPhaseMatrix]
  split_ifs
  · exact neg_one_mem_phaseAlphabet_four
  · exact one_mem_phaseAlphabet_four

private lemma hadamardTwoPhaseMatrix_mulVec_injective :
    Function.Injective hadamardTwoPhaseMatrix.mulVec := by
  intro x y hxy
  have h0 : x 0 + x 1 = y 0 + y 1 := by
    simpa [hadamardTwoPhaseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun hxy 0
  have h1 : x 0 - x 1 = y 0 - y 1 := by
    simpa [hadamardTwoPhaseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg] using congr_fun hxy 1
  ext i
  fin_cases i
  · change x 0 = y 0; linear_combination (h0 + h1) / 2
  · change x 1 = y 1; linear_combination (h0 - h1) / 2

/-- Non-degenerate feasible hybrid beamformer on `twoCellBenchmarkNetwork` with full-rank
Hadamard analog matrices in `phaseAlphabet 4` and nonzero scaled-identity digital beamformers
`U = (1/2) • 1`, `V = (1/4) • 1` (transmit powers `1/2 ≤ 1` and `1/4 ≤ 1`). -/
@[expose]
noncomputable def twoCellFeasibleBeamformer : HybridBeamformer twoCellBenchmarkNetwork where
  U := fun _ _ ↦ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  V := fun _ _ ↦ (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  W := fun _ ↦ hadamardTwoPhaseMatrix
  F := fun _ ↦ hadamardTwoPhaseMatrix

@[simp]
theorem twoCellFeasibleBeamformer_U (b : Fin twoCellBenchmarkNetwork.B)
    (k : Fin (twoCellBenchmarkNetwork.U_b b)) :
    twoCellFeasibleBeamformer.U b k = (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp]
theorem twoCellFeasibleBeamformer_V (b : Fin twoCellBenchmarkNetwork.B)
    (j : Fin (twoCellBenchmarkNetwork.D_b b)) :
    twoCellFeasibleBeamformer.V b j = (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp]
theorem twoCellFeasibleBeamformer_W (b : Fin twoCellBenchmarkNetwork.B) :
    twoCellFeasibleBeamformer.W b = hadamardTwoPhaseMatrix := by rfl

@[simp]
theorem twoCellFeasibleBeamformer_F (b : Fin twoCellBenchmarkNetwork.B) :
    twoCellFeasibleBeamformer.F b = hadamardTwoPhaseMatrix := by rfl

private lemma scalar_smul_one_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (c • (1 : Matrix n n ℂ)).mulVec := fun x y hxy ↦ by
  ext i
  have hi := congr_fun hxy i
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hc hi

/-- Joint non-vacuity verification: `twoCellFeasibleBeamformer` satisfies all power and discrete
phase-shifter constraints (`IsWSRFeasible`) and has full-column-rank analog and digital beamformers
and combiners `F_b`, `W_b`, `W_b * V_{j_b}`, and `U_{k_b}` in every cell. -/
theorem twoCellFeasibleBeamformer_isWSRFeasible_and_injective :
    IsWSRFeasible twoCellFeasibleBeamformer ∧
      (∀ b : Fin twoCellBenchmarkNetwork.B,
        Function.Injective (twoCellFeasibleBeamformer.F b).mulVec ∧
        Function.Injective (twoCellFeasibleBeamformer.W b).mulVec) ∧
      (∀ b k, Function.Injective (twoCellFeasibleBeamformer.U b k).mulVec) ∧
      (∀ b j, Function.Injective
        (twoCellFeasibleBeamformer.W b * twoCellFeasibleBeamformer.V b j).mulVec) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b k
    change reTrace ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) ≤ 1
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      reTrace_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · intro b
    change reTrace (∑ _j : Fin 1,
      (hadamardTwoPhaseMatrix * (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
        (hadamardTwoPhaseMatrix * (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))ᴴ) ≤ 1
    have hHH : hadamardTwoPhaseMatrix * hadamardTwoPhaseMatrixᴴ = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadamardTwoPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [Fin.sum_univ_one]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, hHH, reTrace_def, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  · intro b
    exact ⟨hadamardTwoPhaseMatrix_mem_phaseAlphabet, hadamardTwoPhaseMatrix_mem_phaseAlphabet⟩
  · intro b
    exact ⟨hadamardTwoPhaseMatrix_mulVec_injective, hadamardTwoPhaseMatrix_mulVec_injective⟩
  · intro b k
    exact scalar_smul_one_mulVec_injective (c := ((1 / 2 : ℝ) : ℂ)) (by norm_num)
  · intro b j
    change Function.Injective (hadamardTwoPhaseMatrix *
      (((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).mulVec
    rw [Matrix.mul_smul, Matrix.mul_one]
    intro x y hxy
    simp only [Matrix.smul_mulVec] at hxy
    exact hadamardTwoPhaseMatrix_mulVec_injective
      (smul_right_injective (Fin 2 → ℂ) (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 0) hxy)

end Papers.arxiv_2112_02335
