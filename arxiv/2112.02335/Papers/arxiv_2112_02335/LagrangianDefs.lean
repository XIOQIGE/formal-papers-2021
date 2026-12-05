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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2112_02335.Covariances
public import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Minorization Gradients, Auxiliary Matrices, and Centralized/Decoupled Lagrangians

This module defines the Minorization-Maximization (MM) gradient blocks, auxiliary signal and
penalty matrices `Σ^1, Σ^2`, centralized minorized Lagrangian, and Section V local-memory cache
and per-cell/per-link decoupled Lagrangians of `arXiv:2112.02335v11`, together with their
positive-semidefiniteness, positive-definiteness, and synchronization consistency theorems.

## Main declarations

* `Papers.arxiv_2112_02335.ldrChannelPullback`
* `Papers.arxiv_2112_02335.gradULInCell`, `Papers.arxiv_2112_02335.gradULToInCellDL`,
  `Papers.arxiv_2112_02335.gradULOutCellUL`, `Papers.arxiv_2112_02335.gradULOutCellDL`
* `Papers.arxiv_2112_02335.gradDLInCellUL`, `Papers.arxiv_2112_02335.gradDLInCellDL`,
  `Papers.arxiv_2112_02335.gradDLOutCellUL`, `Papers.arxiv_2112_02335.gradDLOutCellDL`
* `Papers.arxiv_2112_02335.sigmaUL1`, `Papers.arxiv_2112_02335.sigmaUL2`,
  `Papers.arxiv_2112_02335.sigmaDL1`, `Papers.arxiv_2112_02335.sigmaDL2`
* `Papers.arxiv_2112_02335.minorizedLagrangian`
* `Papers.arxiv_2112_02335.LocalInterferenceCache`, `Papers.arxiv_2112_02335.synchronizedCache`,
  `Papers.arxiv_2112_02335.decoupledLagrangian`

## Source correspondence

* Section III and Section V of
  `main.tex` (`arXiv:2112.02335v11`).

## Formalization notes

* Table II (`\label{table_gradients}`, lines 536–543) contains index and conjugate-transpose
  misprints in rows 1, 2, 4, 5, and 6; we define the repaired partial-derivative operators here
  and establish their exact directional-derivative and minorizer properties (alongside literal-row
  counterexamples) in `Minorization.lean`.
* Equation `\label{Largrangian_decoupled}` (line 954) writes `Z_{j_b}^1` instead of `Z_{j_b}^2` in
  the downlink trace penalty; `localDLCellLagrangian` and `decoupledLagrangian` use `Z_{j_b}^2`,
  matching `\label{lag_DL_vj}` (line 1080) and `minorizedLagrangian`.
* Equations `\label{Largrangian_min}` (line 621), `\label{Largrangian}` (line 906),
  `\label{Largrangian_decoupled}` (line 954), and `\label{lag_DL_vj}` (line 1080) place
  `+ ψ_b p_b` inside `∑_{j_b}`; `minorizedLagrangian`, `localDLCellLagrangian`, and
  `decoupledLagrangian` place `+ ψ_b p_b` once per cell outside the per-DL-user sum
  (`erratum_localDLCellLagrangian_psi_overcount` in `DistributedAnalysis.lean`).
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

/-! ### 1. Adjoint LDR pullback and inverse-covariance sensitivity kernels -/

/-- Adjoint limited-dynamic-range (LDR) channel pullback
`Hᴴ (Δ + β diag(Δ)) H + k diag(Hᴴ Δ H)`. -/
def ldrChannelPullback {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix n m ℂ) (Delta : Matrix n n ℂ) (beta k : ℝ) : Matrix m m ℂ :=
  Hᴴ * (Delta + (beta : ℂ) • Matrix.diagonal Delta.diag) * H +
    (k : ℂ) • Matrix.diagonal (Hᴴ * Delta * H).diag

theorem ldrChannelPullback_def {m n : Type*} [DecidableEq m] [Fintype n] [DecidableEq n]
    (H : Matrix n m ℂ) (Delta : Matrix n n ℂ) (beta k : ℝ) :
    ldrChannelPullback H Delta beta k =
      Hᴴ * (Delta + (beta : ℂ) • Matrix.diagonal Delta.diag) * H +
        (k : ℂ) • Matrix.diagonal (Hᴴ * Delta * H).diag := by rfl

/-- `ldrChannelPullback H Delta beta k` is positive semidefinite whenever `Delta` is positive
semidefinite and `0 ≤ beta`, `0 ≤ k`. -/
theorem posSemidef_ldrChannelPullback {m n : Type*} [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix n m ℂ) {Delta : Matrix n n ℂ}
    (hDelta : Delta.PosSemidef) {beta k : ℝ} (hbeta : 0 ≤ beta) (hk : 0 ≤ k) :
    (ldrChannelPullback H Delta beta k).PosSemidef := by
  have hb : (0 : ℂ) ≤ (beta : ℂ) := Complex.nonneg_iff.mpr ⟨hbeta, rfl⟩
  have hk' : (0 : ℂ) ≤ (k : ℂ) := Complex.nonneg_iff.mpr ⟨hk, rfl⟩
  have hmid := Matrix.PosSemidef.add hDelta ((posSemidef_diagonal_diag hDelta).smul hb)
  refine Matrix.PosSemidef.add (hmid.conjTranspose_mul_mul_same H) ?_
  exact (posSemidef_diagonal_diag (hDelta.conjTranspose_mul_mul_same H)).smul hk'

private lemma diagonal_diag_mul_trace {p : Type*} [Fintype p] [DecidableEq p]
    (A B : Matrix p p ℂ) :
    (Matrix.diagonal A.diag * B).trace = (A * Matrix.diagonal B.diag).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
  simp

/-- Hilbert–Schmidt trace duality for `ldrChannelPullback`:
`Re Tr(ldrChannelPullback H Δ β k * X) =
Re Tr(Δ * (H (X + k diag(X)) Hᴴ + β diag(H X Hᴴ)))`. -/
theorem reTrace_ldrChannelPullback_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix n m ℂ) (Delta : Matrix n n ℂ)
    (beta k : ℝ) (X : Matrix m m ℂ) :
    reTrace (ldrChannelPullback H Delta beta k * X) =
      reTrace (Delta * (H * (X + (k : ℂ) • Matrix.diagonal X.diag) * Hᴴ +
        (beta : ℂ) • Matrix.diagonal (H * X * Hᴴ).diag)) := by
  suffices h :
      (ldrChannelPullback H Delta beta k * X).trace =
        (Delta * (H * (X + (k : ℂ) • Matrix.diagonal X.diag) * Hᴴ +
          (beta : ℂ) • Matrix.diagonal (H * X * Hᴴ).diag)).trace by
    rw [reTrace_def, reTrace_def]
    exact congr_arg Complex.re h
  simp only [ldrChannelPullback, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
  have h1 : (Hᴴ * Delta * H * X).trace = (Delta * (H * X * Hᴴ)).trace := by
    rw [Matrix.mul_assoc (Hᴴ * Delta) H X, Matrix.mul_assoc Hᴴ Delta (H * X),
      Matrix.trace_mul_comm Hᴴ (Delta * (H * X)), Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (Hᴴ * Matrix.diagonal Delta.diag * H * X).trace =
      (Delta * Matrix.diagonal (H * X * Hᴴ).diag).trace := by
    rw [Matrix.mul_assoc (Hᴴ * Matrix.diagonal Delta.diag) H X,
      Matrix.mul_assoc Hᴴ (Matrix.diagonal Delta.diag) (H * X),
      Matrix.trace_mul_comm Hᴴ (Matrix.diagonal Delta.diag * (H * X)), Matrix.mul_assoc,
      Matrix.mul_assoc, diagonal_diag_mul_trace]
  have h3 : (Matrix.diagonal (Hᴴ * Delta * H).diag * X).trace =
      (Delta * (H * Matrix.diagonal X.diag * Hᴴ)).trace := by
    rw [diagonal_diag_mul_trace,
      Matrix.mul_assoc (Hᴴ * Delta) H (Matrix.diagonal X.diag),
      Matrix.mul_assoc Hᴴ Delta (H * Matrix.diagonal X.diag),
      Matrix.trace_mul_comm Hᴴ (Delta * (H * Matrix.diagonal X.diag)), Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [h1, h2, h3, add_right_comm]

/-- Uplink inverse-covariance difference `R_{\overline{k_b}}⁻¹ - R_{k_b}⁻¹`. -/
noncomputable def ulRateDiffInv (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ :=
  (ulInterferenceCov net F T Q b k)⁻¹ - (ulTotalCov net F T Q b)⁻¹

theorem ulRateDiffInv_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k : Fin (net.U_b b)) :
    ulRateDiffInv net F T Q b k =
      (ulInterferenceCov net F T Q b k)⁻¹ - (ulTotalCov net F T Q b)⁻¹ := by rfl

/-- Downlink inverse-covariance difference `R_{\overline{j_b}}⁻¹ - R_{j_b}⁻¹`. -/
noncomputable def dlRateDiffInv (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ :=
  (dlInterferenceCov net T Q b j)⁻¹ - (dlTotalCov net T Q b j)⁻¹

theorem dlRateDiffInv_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    dlRateDiffInv net T Q b j =
      (dlInterferenceCov net T Q b j)⁻¹ - (dlTotalCov net T Q b j)⁻¹ := by rfl

/-- `dlRateDiffInv` is positive semidefinite for all positive-semidefinite `(T, Q)`. -/
theorem posSemidef_dlRateDiffInv (net : MulticellFDNetwork)
    {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (dlRateDiffInv net T Q b j).PosSemidef := by
  have hle : dlInterferenceCov net T Q b j ≤ dlTotalCov net T Q b j := by
    rw [Matrix.le_iff, ← dlInterferenceCov_add_signal net T Q b j, add_sub_cancel_left]
    exact (hQ b j).mul_mul_conjTranspose_same (net.H_dl b j)
  have hinv := (posDef_dlInterferenceCov net hT hQ b j).inv_le_inv hle
  exact Matrix.le_iff.mp hinv

/-- `ulRateDiffInv` is positive semidefinite whenever `F b` has linearly independent columns. -/
theorem posSemidef_ulRateDiffInv (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T : ULCovFamily net} {Q : DLCovFamily net}
    (hT : ∀ b k, (T b k).PosSemidef) (hQ : ∀ b j, (Q b j).PosSemidef)
    {b : Fin net.B} (hF : Function.Injective (F b).mulVec) (k : Fin (net.U_b b)) :
    (ulRateDiffInv net F T Q b k).PosSemidef := by
  have hle : ulInterferenceCov net F T Q b k ≤ ulTotalCov net F T Q b := by
    rw [Matrix.le_iff]
    have hdiff :
        ulTotalCov net F T Q b - ulInterferenceCov net F T Q b k =
          (F b)ᴴ * (net.H_ul b k * T b k * (net.H_ul b k)ᴴ) * F b := by
      rw [← ulInterferenceCov_add_signal net F T Q b k, add_sub_cancel_left]
    rw [hdiff]
    exact ((hT b k).mul_mul_conjTranspose_same (net.H_ul b k)).conjTranspose_mul_mul_same (F b)
  have hinv := (posDef_ulInterferenceCov net hT hQ hF k).inv_le_inv hle
  exact Matrix.le_iff.mp hinv

/-! ### 2. Eight MM partial-derivative blocks and auxiliary matrices `Σ^1, Σ^2` -/

/-- In-cell UL-to-UL interference gradient `Ĝ_{\overline{k_b}, b}^{UL}`. -/
noncomputable def gradULInCell (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ :=
  ∑ m_b ∈ Finset.univ.erase k_b,
    (net.w_ul b m_b : ℂ) •
      ldrChannelPullback ((F b)ᴴ * net.H_ul b k_b)
        (ulRateDiffInv net F T Q b m_b) (net.beta_bs b) (net.k_ul b k_b)

theorem gradULInCell_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    gradULInCell net F T Q b k_b =
      ∑ m_b ∈ Finset.univ.erase k_b,
        (net.w_ul b m_b : ℂ) •
          ldrChannelPullback ((F b)ᴴ * net.H_ul b k_b)
            (ulRateDiffInv net F T Q b m_b) (net.beta_bs b) (net.k_ul b k_b) := by rfl

/-- In-cell UL-to-DL cross-interference gradient `Ĝ_{k_b, b}^{DL}`. -/
noncomputable def gradULToInCellDL (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ :=
  ∑ j_b : Fin (net.D_b b),
    (net.w_dl b j_b : ℂ) •
      ldrChannelPullback (net.H_ci b j_b b k_b)
        (dlRateDiffInv net T Q b j_b) (net.beta_dl b j_b) (net.k_ul b k_b)

theorem gradULToInCellDL_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    gradULToInCellDL net T Q b k_b =
      ∑ j_b : Fin (net.D_b b),
        (net.w_dl b j_b : ℂ) •
          ldrChannelPullback (net.H_ci b j_b b k_b)
            (dlRateDiffInv net T Q b j_b) (net.beta_dl b j_b) (net.k_ul b k_b) := by rfl

/-- Out-cell UL-to-UL interference gradient `Ĝ_{k_b, \overline{b}}^{UL}`. -/
noncomputable def gradULOutCellUL (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ :=
  ∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c),
    (net.w_ul c k_c : ℂ) •
      ldrChannelPullback ((F c)ᴴ * net.H_ul_bs c b k_b)
        (ulRateDiffInv net F T Q c k_c) (net.beta_bs c) (net.k_ul b k_b)

theorem gradULOutCellUL_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    gradULOutCellUL net F T Q b k_b =
      ∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c),
        (net.w_ul c k_c : ℂ) •
          ldrChannelPullback ((F c)ᴴ * net.H_ul_bs c b k_b)
            (ulRateDiffInv net F T Q c k_c) (net.beta_bs c) (net.k_ul b k_b) := by rfl

/-- Out-cell UL-to-DL cross-interference gradient `Ĝ_{k_b, \overline{b}}^{DL}`. -/
noncomputable def gradULOutCellDL (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k_b)) (Fin (net.M_ul b k_b)) ℂ :=
  ∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c),
    (net.w_dl c j_c : ℂ) •
      ldrChannelPullback (net.H_ci c j_c b k_b)
        (dlRateDiffInv net T Q c j_c) (net.beta_dl c j_c) (net.k_ul b k_b)

theorem gradULOutCellDL_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (k_b : Fin (net.U_b b)) :
    gradULOutCellDL net T Q b k_b =
      ∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c),
        (net.w_dl c j_c : ℂ) •
          ldrChannelPullback (net.H_ci c j_c b k_b)
            (dlRateDiffInv net T Q c j_c) (net.beta_dl c j_c) (net.k_ul b k_b) := by rfl

/-- In-cell DL-to-UL self-interference gradient `Ĝ_{j_b, b}^{UL}`. -/
noncomputable def gradDLInCellUL (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  ∑ k_b : Fin (net.U_b b),
    (net.w_ul b k_b : ℂ) •
      ldrChannelPullback ((F b)ᴴ * net.H_si b)
        (ulRateDiffInv net F T Q b k_b) (net.beta_bs b) (net.k_bs b)

theorem gradDLInCellUL_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    gradDLInCellUL net F T Q b =
      ∑ k_b : Fin (net.U_b b),
        (net.w_ul b k_b : ℂ) •
          ldrChannelPullback ((F b)ᴴ * net.H_si b)
            (ulRateDiffInv net F T Q b k_b) (net.beta_bs b) (net.k_bs b) := by rfl

/-- In-cell DL-to-DL multi-user interference gradient `Ĝ_{\overline{j_b}, b}^{DL}`. -/
noncomputable def gradDLInCellDL (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  ∑ l_b ∈ Finset.univ.erase j_b,
    (net.w_dl b l_b : ℂ) •
      ldrChannelPullback (net.H_dl b l_b)
        (dlRateDiffInv net T Q b l_b) (net.beta_dl b l_b) (net.k_bs b)

theorem gradDLInCellDL_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) (j_b : Fin (net.D_b b)) :
    gradDLInCellDL net T Q b j_b =
      ∑ l_b ∈ Finset.univ.erase j_b,
        (net.w_dl b l_b : ℂ) •
          ldrChannelPullback (net.H_dl b l_b)
            (dlRateDiffInv net T Q b l_b) (net.beta_dl b l_b) (net.k_bs b) := by rfl

/-- Out-cell BS-to-BS interference gradient `Ĝ_{j_b, \overline{b}}^{UL}`. -/
noncomputable def gradDLOutCellUL (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  ∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c),
    (net.w_ul c k_c : ℂ) •
      ldrChannelPullback ((F c)ᴴ * net.H_bs_bs c b)
        (ulRateDiffInv net F T Q c k_c) (net.beta_bs c) (net.k_bs b)

theorem gradDLOutCellUL_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T : ULCovFamily net) (Q : DLCovFamily net) (b : Fin net.B) :
    gradDLOutCellUL net F T Q b =
      ∑ c ∈ Finset.univ.erase b, ∑ k_c : Fin (net.U_b c),
        (net.w_ul c k_c : ℂ) •
          ldrChannelPullback ((F c)ᴴ * net.H_bs_bs c b)
            (ulRateDiffInv net F T Q c k_c) (net.beta_bs c) (net.k_bs b) := by rfl

/-- Out-cell BS-to-DL interference gradient `Ĝ_{j_b, \overline{b}}^{DL}`. -/
noncomputable def gradDLOutCellDL (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  ∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c),
    (net.w_dl c j_c : ℂ) •
      ldrChannelPullback (net.H_bs_dl c j_c b)
        (dlRateDiffInv net T Q c j_c) (net.beta_dl c j_c) (net.k_bs b)

theorem gradDLOutCellDL_def (net : MulticellFDNetwork) (T : ULCovFamily net)
    (Q : DLCovFamily net) (b : Fin net.B) :
    gradDLOutCellDL net T Q b =
      ∑ c ∈ Finset.univ.erase b, ∑ j_c : Fin (net.D_b c),
        (net.w_dl c j_c : ℂ) •
          ldrChannelPullback (net.H_bs_dl c j_c b)
            (dlRateDiffInv net T Q c j_c) (net.beta_dl c j_c) (net.k_bs b) := by rfl

/-- Auxiliary uplink signal matrix `Σ_{k_b}^1 = H_{k_b}ᴴ F_b R_{\overline{k_b}}⁻¹ F_bᴴ H_{k_b}`. -/
noncomputable def sigmaUL1 (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ :=
  (net.H_ul b k)ᴴ * F b * (ulInterferenceCov net F T_hat Q_hat b k)⁻¹ * (F b)ᴴ * net.H_ul b k

theorem sigmaUL1_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    sigmaUL1 net F T_hat Q_hat b k =
      (net.H_ul b k)ᴴ * F b * (ulInterferenceCov net F T_hat Q_hat b k)⁻¹ * (F b)ᴴ *
        net.H_ul b k := by rfl

/-- Auxiliary downlink signal matrix `Σ_{j_b}^1 = H_{j_b}ᴴ R_{\overline{j_b}}⁻¹ H_{j_b}`. -/
noncomputable def sigmaDL1 (net : MulticellFDNetwork) (T_hat : ULCovFamily net)
    (Q_hat : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  (net.H_dl b j)ᴴ * (dlInterferenceCov net T_hat Q_hat b j)⁻¹ * net.H_dl b j

theorem sigmaDL1_def (net : MulticellFDNetwork) (T_hat : ULCovFamily net)
    (Q_hat : DLCovFamily net) (b : Fin net.B) (j : Fin (net.D_b b)) :
    sigmaDL1 net T_hat Q_hat b j =
      (net.H_dl b j)ᴴ * (dlInterferenceCov net T_hat Q_hat b j)⁻¹ * net.H_dl b j := by rfl

/-- Auxiliary uplink penalty matrix
`Σ_{k_b}^2 = Ĝ_{\overline{k_b},b}^{UL} + Ĝ_{k_b,b}^{DL} + Ĝ_{k_b,\overline{b}}^{UL} +
Ĝ_{k_b,\overline{b}}^{DL} + λ_{k_b} I`. -/
noncomputable def sigmaUL2 (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ :=
  gradULInCell net F T_hat Q_hat b k +
    gradULToInCellDL net T_hat Q_hat b k +
    gradULOutCellUL net F T_hat Q_hat b k +
    gradULOutCellDL net T_hat Q_hat b k +
    (lam b k : ℂ) • 1

theorem sigmaUL2_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ)
    (b : Fin net.B) (k : Fin (net.U_b b)) :
    sigmaUL2 net F T_hat Q_hat lam b k =
      gradULInCell net F T_hat Q_hat b k +
        gradULToInCellDL net T_hat Q_hat b k +
        gradULOutCellUL net F T_hat Q_hat b k +
        gradULOutCellDL net T_hat Q_hat b k +
        (lam b k : ℂ) • 1 := by rfl

/-- Auxiliary downlink penalty matrix
`Σ_{j_b}^2 = Ĝ_{j_b,b}^{UL} + Ĝ_{\overline{j_b},b}^{DL} + Ĝ_{j_b,\overline{b}}^{UL} +
Ĝ_{j_b,\overline{b}}^{DL} + ψ_b I`. -/
noncomputable def sigmaDL2 (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (psi : Fin net.B → ℝ) (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  gradDLInCellUL net F T_hat Q_hat b +
    gradDLInCellDL net T_hat Q_hat b j +
    gradDLOutCellUL net F T_hat Q_hat b +
    gradDLOutCellDL net T_hat Q_hat b +
    (psi b : ℂ) • 1

theorem sigmaDL2_def (net : MulticellFDNetwork) (F : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (psi : Fin net.B → ℝ) (b : Fin net.B) (j : Fin (net.D_b b)) :
    sigmaDL2 net F T_hat Q_hat psi b j =
      gradDLInCellUL net F T_hat Q_hat b +
        gradDLInCellDL net T_hat Q_hat b j +
        gradDLOutCellUL net F T_hat Q_hat b +
        gradDLOutCellDL net T_hat Q_hat b +
        (psi b : ℂ) • 1 := by rfl

/-- Centralized minorized Lagrangian `ℒ` around reference state `(F_hat, T_hat, Q_hat)`. -/
noncomputable def minorizedLagrangian (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (psi : Fin net.B → ℝ)
    (bf : HybridBeamformer net) : ℝ :=
  ∑ b : Fin net.B,
    ((∑ k : Fin (net.U_b b),
      (net.w_ul b k * logReDet (1 + (bf.U b k)ᴴ * sigmaUL1 net F_hat T_hat Q_hat b k * bf.U b k) -
       reTrace ((bf.U b k)ᴴ * sigmaUL2 net F_hat T_hat Q_hat lam b k * bf.U b k) +
       lam b k * net.p_ul b k)) +
     (∑ j : Fin (net.D_b b),
      (net.w_dl b j *
        logReDet (1 + (bf.V b j)ᴴ * (bf.W b)ᴴ * sigmaDL1 net T_hat Q_hat b j * bf.W b * bf.V b j) -
       reTrace ((bf.V b j)ᴴ * (bf.W b)ᴴ * sigmaDL2 net F_hat T_hat Q_hat psi b j *
         bf.W b * bf.V b j))) +
     psi b * net.p_bs b)

theorem minorizedLagrangian_def (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (psi : Fin net.B → ℝ)
    (bf : HybridBeamformer net) :
    minorizedLagrangian net F_hat T_hat Q_hat lam psi bf =
      ∑ b : Fin net.B,
        ((∑ k : Fin (net.U_b b),
          (net.w_ul b k *
            logReDet (1 + (bf.U b k)ᴴ * sigmaUL1 net F_hat T_hat Q_hat b k * bf.U b k) -
           reTrace ((bf.U b k)ᴴ * sigmaUL2 net F_hat T_hat Q_hat lam b k * bf.U b k) +
           lam b k * net.p_ul b k)) +
         (∑ j : Fin (net.D_b b),
          (net.w_dl b j *
            logReDet (1 + (bf.V b j)ᴴ * (bf.W b)ᴴ * sigmaDL1 net T_hat Q_hat b j *
              bf.W b * bf.V b j) -
           reTrace ((bf.V b j)ᴴ * (bf.W b)ᴴ * sigmaDL2 net F_hat T_hat Q_hat psi b j *
             bf.W b * bf.V b j))) +
         psi b * net.p_bs b) := by rfl

/-! ### 3. Positive-semidefiniteness and positive-definiteness of `Σ^1, Σ^2` -/

/-- `sigmaDL1` is positive semidefinite for all positive-semidefinite `(T_hat, Q_hat)`. -/
theorem posSemidef_sigmaDL1 (net : MulticellFDNetwork)
    {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    (sigmaDL1 net T_hat Q_hat b j).PosSemidef :=
  (posDef_dlInterferenceCov net hT hQ b j).inv.posSemidef.conjTranspose_mul_mul_same
    (net.H_dl b j)

/-- `sigmaUL1` is positive semidefinite whenever `F b` has linearly independent columns. -/
theorem posSemidef_sigmaUL1 (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    {b : Fin net.B} (hF : Function.Injective (F b).mulVec) (k : Fin (net.U_b b)) :
    (sigmaUL1 net F T_hat Q_hat b k).PosSemidef := by
  have h : sigmaUL1 net F T_hat Q_hat b k =
      ((F b)ᴴ * net.H_ul b k)ᴴ * (ulInterferenceCov net F T_hat Q_hat b k)⁻¹ *
        ((F b)ᴴ * net.H_ul b k) := by
    simp [sigmaUL1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h]
  exact (posDef_ulInterferenceCov net hT hQ hF k).inv.posSemidef.conjTranspose_mul_mul_same _

/-- `sigmaUL2` is strictly positive definite whenever all `F c` have linearly independent columns
and multiplier `lam b k > 0`. -/
theorem posDef_sigmaUL2 (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec)
    {lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ}
    {b : Fin net.B} {k : Fin (net.U_b b)} (hlam : 0 < lam b k) :
    (sigmaUL2 net F T_hat Q_hat lam b k).PosDef := by
  refine Matrix.PosDef.posSemidef_add ?_
    (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp [hlam], by simp⟩))
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_) ?_
  · refine Matrix.posSemidef_sum _ fun m_b _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_ulRateDiffInv net hT hQ (hF b) m_b)
      (net.beta_bs_nonneg b) (net.k_ul_nonneg b k)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_ul_nonneg b m_b, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun j_b _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_dlRateDiffInv net hT hQ b j_b)
      (net.beta_dl_nonneg b j_b) (net.k_ul_nonneg b k)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_dl_nonneg b j_b, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_ulRateDiffInv net hT hQ (hF c) k_c)
      (net.beta_bs_nonneg c) (net.k_ul_nonneg b k)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_ul_nonneg c k_c, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun j_c _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_dlRateDiffInv net hT hQ c j_c)
      (net.beta_dl_nonneg c j_c) (net.k_ul_nonneg b k)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_dl_nonneg c j_c, rfl⟩)

/-- `sigmaDL2` is strictly positive definite whenever all `F c` have linearly independent columns
and multiplier `psi b > 0`. -/
theorem posDef_sigmaDL2 (net : MulticellFDNetwork)
    {F : CombinerFamily net} {T_hat : ULCovFamily net} {Q_hat : DLCovFamily net}
    (hT : ∀ b k, (T_hat b k).PosSemidef) (hQ : ∀ b j, (Q_hat b j).PosSemidef)
    (hF : ∀ c, Function.Injective (F c).mulVec)
    {psi : Fin net.B → ℝ} {b : Fin net.B} (hpsi : 0 < psi b) (j : Fin (net.D_b b)) :
    (sigmaDL2 net F T_hat Q_hat psi b j).PosDef := by
  refine Matrix.PosDef.posSemidef_add ?_
    (Matrix.PosDef.one.smul (Complex.lt_def.mpr ⟨by simp [hpsi], by simp⟩))
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_) ?_
  · refine Matrix.posSemidef_sum _ fun k_b _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_ulRateDiffInv net hT hQ (hF b) k_b)
      (net.beta_bs_nonneg b) (net.k_bs_nonneg b)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_ul_nonneg b k_b, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun l_b _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_dlRateDiffInv net hT hQ b l_b)
      (net.beta_dl_nonneg b l_b) (net.k_bs_nonneg b)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_dl_nonneg b l_b, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun k_c _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_ulRateDiffInv net hT hQ (hF c) k_c)
      (net.beta_bs_nonneg c) (net.k_bs_nonneg b)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_ul_nonneg c k_c, rfl⟩)
  · refine Matrix.posSemidef_sum _ fun c _ ↦ Matrix.posSemidef_sum _ fun j_c _ ↦ ?_
    exact (posSemidef_ldrChannelPullback _ (posSemidef_dlRateDiffInv net hT hQ c j_c)
      (net.beta_dl_nonneg c j_c) (net.k_bs_nonneg b)).smul
      (Complex.nonneg_iff.mpr ⟨net.w_dl_nonneg c j_c, rfl⟩)

/-! ### 4. Distributed local interference cache and decoupled Lagrangian -/

/-- Local interference and covariance memory saved across FD BSs in P&D-HYBF. -/
structure LocalInterferenceCache (net : MulticellFDNetwork) where
  /-- Saved in-cell interference gradient `L_{k_b}^{In}` for UL user `k_b`. -/
  L_ul_in : ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ
  /-- Saved out-cell interference gradient `L_{k_b}^{Out}` for UL user `k_b`. -/
  L_ul_out : ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ
  /-- Saved in-cell interference gradient `L_{j_b}^{In}` for DL user `j_b`. -/
  L_dl_in : ∀ b : Fin net.B, Fin (net.D_b b) →
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ
  /-- Saved out-cell interference gradient `L_{j_b}^{Out}` for DL user `j_b`. -/
  L_dl_out : ∀ b : Fin net.B, Fin (net.D_b b) →
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ
  /-- Saved inverse DL interference-plus-noise covariance `\overline{R_{\overline{j_b}}⁻¹}`. -/
  R_dl_inv : ∀ (b : Fin net.B) (j : Fin (net.D_b b)),
    Matrix (Fin (net.N_dl b j)) (Fin (net.N_dl b j)) ℂ
  /-- Saved inverse UL interference-plus-noise covariance `\overline{R_{\overline{k_b}}⁻¹}`. -/
  R_ul_inv : ∀ b : Fin net.B, Fin (net.U_b b) →
    Matrix (Fin (net.N_RF b)) (Fin (net.N_RF b)) ℂ
  /-- Saved antenna-level total UL covariance `\overline{R_{k_b}^a}`. -/
  R_ul_ant_tot : ∀ b : Fin net.B, Fin (net.U_b b) →
    Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ
  /-- Saved antenna-level interference UL covariance `\overline{R_{\overline{k_b}}^a}`. -/
  R_ul_ant_int : ∀ b : Fin net.B, Fin (net.U_b b) →
    Matrix (Fin (net.N_b b)) (Fin (net.N_b b)) ℂ

/-- Synchronized local cache constructed from a reference state `(F_hat, T_hat, Q_hat)`. -/
@[expose]
noncomputable def synchronizedCache (net : MulticellFDNetwork) (F_hat : CombinerFamily net)
    (T_hat : ULCovFamily net) (Q_hat : DLCovFamily net) : LocalInterferenceCache net where
  L_ul_in b k := gradULInCell net F_hat T_hat Q_hat b k + gradULToInCellDL net T_hat Q_hat b k
  L_ul_out b k := gradULOutCellUL net F_hat T_hat Q_hat b k + gradULOutCellDL net T_hat Q_hat b k
  L_dl_in b j := gradDLInCellUL net F_hat T_hat Q_hat b + gradDLInCellDL net T_hat Q_hat b j
  L_dl_out b _ := gradDLOutCellUL net F_hat T_hat Q_hat b + gradDLOutCellDL net T_hat Q_hat b
  R_dl_inv b j := (dlInterferenceCov net T_hat Q_hat b j)⁻¹
  R_ul_inv b k := (ulInterferenceCov net F_hat T_hat Q_hat b k)⁻¹
  R_ul_ant_tot b _ := ulAntennaTotalCov net T_hat Q_hat b
  R_ul_ant_int b k := ulAntennaInterferenceCov net T_hat Q_hat b k

/-- Local UL signal matrix
`Z_{k_b}^1 = H_{k_b}ᴴ F_b \overline{R_{\overline{k_b}}⁻¹} F_bᴴ H_{k_b}`. -/
def zUL1 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net) {b : Fin net.B}
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (k : Fin (net.U_b b)) :
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ :=
  (net.H_ul b k)ᴴ * F_b * cache.R_ul_inv b k * F_bᴴ * net.H_ul b k

theorem zUL1_def {net : MulticellFDNetwork} (cache : LocalInterferenceCache net) {b : Fin net.B}
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (k : Fin (net.U_b b)) :
    zUL1 cache F_b k = (net.H_ul b k)ᴴ * F_b * cache.R_ul_inv b k * F_bᴴ * net.H_ul b k := by rfl

/-- Local UL penalty matrix `Z_{k_b}^2 = \overline{L_{k_b}^{In}} + \overline{L_{k_b}^{Out}} +
λ_{k_b} I`. -/
def zUL2 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (k : Fin (net.U_b b)) (lam_bk : ℝ) :
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ :=
  cache.L_ul_in b k + cache.L_ul_out b k + (lam_bk : ℂ) • 1

theorem zUL2_def {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (k : Fin (net.U_b b)) (lam_bk : ℝ) :
    zUL2 cache b k lam_bk = cache.L_ul_in b k + cache.L_ul_out b k + (lam_bk : ℂ) • 1 := by rfl

/-- Local DL signal matrix `Z_{j_b}^1 = H_{j_b}ᴴ \overline{R_{\overline{j_b}}⁻¹} H_{j_b}`. -/
def zDL1 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  (net.H_dl b j)ᴴ * cache.R_dl_inv b j * net.H_dl b j

theorem zDL1_def {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (j : Fin (net.D_b b)) :
    zDL1 cache b j = (net.H_dl b j)ᴴ * cache.R_dl_inv b j * net.H_dl b j := by rfl

/-- Local DL penalty matrix `Z_{j_b}^2 = \overline{L_{j_b}^{In}} + \overline{L_{j_b}^{Out}} +
ψ_b I`. -/
def zDL2 {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (j : Fin (net.D_b b)) (psi_b : ℝ) :
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ :=
  cache.L_dl_in b j + cache.L_dl_out b j + (psi_b : ℂ) • 1

theorem zDL2_def {net : MulticellFDNetwork} (cache : LocalInterferenceCache net)
    (b : Fin net.B) (j : Fin (net.D_b b)) (psi_b : ℝ) :
    zDL2 cache b j psi_b = cache.L_dl_in b j + cache.L_dl_out b j + (psi_b : ℂ) • 1 := by rfl

/-- Per-link UL Lagrangian `ℒ_{k_b}` as a function of `U_{k_b}` and local cache `cache`. -/
noncomputable def localULLinkLagrangian {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (k : Fin (net.U_b b))
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (lam_bk : ℝ)
    (U_bk : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ) : ℝ :=
  net.w_ul b k * logReDet (1 + U_bkᴴ * zUL1 cache F_b k * U_bk) -
    reTrace (U_bkᴴ * zUL2 cache b k lam_bk * U_bk) +
    lam_bk * net.p_ul b k

theorem localULLinkLagrangian_def {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (k : Fin (net.U_b b))
    (F_b : Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ) (lam_bk : ℝ)
    (U_bk : Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ) :
    localULLinkLagrangian cache b k F_b lam_bk U_bk =
      net.w_ul b k * logReDet (1 + U_bkᴴ * zUL1 cache F_b k * U_bk) -
        reTrace (U_bkᴴ * zUL2 cache b k lam_bk * U_bk) +
        lam_bk * net.p_ul b k := by rfl

/-- Per-cell DL Lagrangian `ℒ_b^{DL}` as a function of `(W_b, V_b)` and local cache `cache`, with a
single BS sum-power term `ψ_b p_b` per cell. -/
noncomputable def localDLCellLagrangian {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (psi_b : ℝ)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) : ℝ :=
  (∑ j : Fin (net.D_b b),
    (net.w_dl b j * logReDet (1 + (V_b j)ᴴ * W_bᴴ * zDL1 cache b j * W_b * V_b j) -
     reTrace ((V_b j)ᴴ * W_bᴴ * zDL2 cache b j psi_b * W_b * V_b j))) +
    psi_b * net.p_bs b

theorem localDLCellLagrangian_def {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net) (b : Fin net.B) (psi_b : ℝ)
    (W_b : Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ)
    (V_b : ∀ j : Fin (net.D_b b), Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ) :
    localDLCellLagrangian cache b psi_b W_b V_b =
      (∑ j : Fin (net.D_b b),
        (net.w_dl b j * logReDet (1 + (V_b j)ᴴ * W_bᴴ * zDL1 cache b j * W_b * V_b j) -
         reTrace ((V_b j)ᴴ * W_bᴴ * zDL2 cache b j psi_b * W_b * V_b j))) +
        psi_b * net.p_bs b := by rfl

/-- Decoupled network Lagrangian summing `localULLinkLagrangian` and `localDLCellLagrangian` across
all cells `b ∈ Fin net.B`. -/
noncomputable def decoupledLagrangian {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (psi : Fin net.B → ℝ)
    (bf : HybridBeamformer net) : ℝ :=
  ∑ b : Fin net.B,
    ((∑ k : Fin (net.U_b b), localULLinkLagrangian cache b k (bf.F b) (lam b k) (bf.U b k)) +
     localDLCellLagrangian cache b (psi b) (bf.W b) (bf.V b))

theorem decoupledLagrangian_def {net : MulticellFDNetwork}
    (cache : LocalInterferenceCache net)
    (lam : ∀ b : Fin net.B, Fin (net.U_b b) → ℝ) (psi : Fin net.B → ℝ)
    (bf : HybridBeamformer net) :
    decoupledLagrangian cache lam psi bf =
      ∑ b : Fin net.B,
        ((∑ k : Fin (net.U_b b), localULLinkLagrangian cache b k (bf.F b) (lam b k) (bf.U b k)) +
         localDLCellLagrangian cache b (psi b) (bf.W b) (bf.V b)) := by rfl

end Papers.arxiv_2112_02335
