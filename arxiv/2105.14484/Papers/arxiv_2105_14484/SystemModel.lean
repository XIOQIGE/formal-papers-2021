module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Li Wang, Yusha Liu,
   Lu Gan, Lajos Hanzo, "Joint Training of the Superimposed Direct and Reflected Links in
   Reconfigurable Intelligent Surface Assisted Multiuser Communications", arXiv:2105.14484 (v1),
   https://arxiv.org/abs/2105.14484. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeightedRKHS
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# RIS-Assisted Multiuser System Model, Protocol Repairs, and Channel Estimation MSEs

Formalization of the system model, DFT-based cascaded channel estimation protocol, superimposed
training framework, transmit precoding power matrix equivalence, and single-user channel
estimation MSEs from `arXiv:2105.14484v1`.

## Main declarations

* Cascaded channel and UL/DL signal model: `reflectedLinkCol`, `augmentedPhaseVec`,
  `cascadedChannelBlock`, `cascadedChannelMat`, `dlEffectiveChannel`, `ulReceivedSignal`,
  `dlReceivedSignal`, `dlSinr`, `totalTransmitPower`, `IsPowerMinBeamFeasible`,
  `IsPowerMinFeasible`, `dlEffectiveChannel_eq_cascaded_mulVec`,
  `ulReceivedSignal_eq_cascaded_sum`, `star_dlEffectiveChannel_eq`,
  `dlReceivedSignal_eq_star_effective`, `isPowerMinFeasible_iff_beamFeasible_and_unitModulus`.
* DFT-based channel estimation and sensing-matrix repair: `dftEq31Signal`, `dftSensingMatrixBad`,
  `dftSensingMatrix`, `dftChannelEstimate`, `col_conjTranspose_dft_eq_augmentedPhaseVec`,
  `dftProtocol_ones_mismatch_and_singular`, `dftProtocol_repaired_matrix`.
* Superimposed training and optimal TPC power matrix: `superimposedChannel`,
  `superimposedChannelMat`, `superimposedLS`, `optTpcMatrix`, `optTpcDir`, `sinrPowerMatrix`,
  `minCandidatePower`, `superimposedChannel_cascaded`, `superimposedTraining_matrix_col`,
  `superimposedLS_eq_add_noise`, `superimposedLS_noiseless`,
  `dlSinr_eq_iff_vecMul_sinrPowerMatrix`, `forall_dlSinr_eq_iff_eq_vecMul_inv`.
* Single-user MSE formulas and ergodic achievable rate: `ergodicAchievableRate`,
  `onOffDirectEstErr`, `onOffReflectedEstErr`, `unitaryThreePhaseReflectedEstErr`,
  `threePhaseReflectedEstErr`, `dftEstErr`, `mse_onOff_direct`, `mse_onOff_reflected`,
  `mse_unitaryThreePhase_general`, `mse_threePhase_dft_zero`, `mse_threePhase_dft_zero_ne`,
  `mse_threePhase_dft_ne_zero`, `mse_threePhase_dft_avg`, `mse_threePhase_unitary_constRowSum`,
  `exists_unitary_constRowSum_finOne`, `exists_unitary_constRowSum_finTwo`, `mse_dft_all`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2105.14484v1`):
  * Section `\ref{s2}` (`eq2-1`, `eq2-2`): `reflectedLinkCol`, `augmentedPhaseVec`,
    `cascadedChannelBlock`, `cascadedChannelMat`, `dlEffectiveChannel`, `ulReceivedSignal`,
    `dlReceivedSignal`, `dlEffectiveChannel_eq_cascaded_mulVec`,
    `ulReceivedSignal_eq_cascaded_sum`, `dlReceivedSignal_eq_star_effective`.
  * Section `\ref{s3-1}` (`eq3-1`..`eq3-4`): `dftEq31Signal`, `dftSensingMatrixBad`,
    `dftSensingMatrix`, `dftChannelEstimate`, `dftProtocol_ones_mismatch_and_singular`,
    `dftProtocol_repaired_matrix`.
  * Section `\ref{s3-2}` (`eq3-5`, `eq3-6`): `dlSinr`, `totalTransmitPower`, `IsPowerMinFeasible`.
  * Section `\ref{s4-1}` (`eq4-1`..`eq4-8`): `superimposedChannel`, `superimposedChannelMat`,
    `superimposedLS`, `IsPowerMinBeamFeasible`, `optTpcMatrix`, `optTpcDir`, `sinrPowerMatrix`,
    `minCandidatePower`, `superimposedLS_eq_add_noise`, `dlSinr_eq_iff_vecMul_sinrPowerMatrix`,
    `forall_dlSinr_eq_iff_eq_vecMul_inv`.
  * Section `\ref{s5-1}` (`eq5-12`..`eq5-15`): `ergodicAchievableRate`, `onOffDirectEstErr`,
    `onOffReflectedEstErr`, `threePhaseReflectedEstErr`, `unitaryThreePhaseReflectedEstErr`,
    `dftEstErr`, `mse_onOff_direct`, `mse_onOff_reflected`, `mse_threePhase_dft_zero`,
    `mse_threePhase_dft_zero_ne`, `mse_threePhase_dft_ne_zero`, `mse_threePhase_dft_avg`,
    `mse_threePhase_unitary_constRowSum`, `mse_dft_all`.

## Formalization notes

* Kronecker factor in `eq3-2`/`eq3-3` (`bare_jrnl.tex:161,169`): the paper writes the all-ones
  matrix `1_{N+1, N+1}` inside `(I_K ⊗ F^H)(√α x_p ⊗ 1_{N+1, N+1})` and `X ⊗ 1_{N+1, N+1}`,
  which yields a singular sensing matrix (`det(G_bad G_bad^H) = 0`) and disagrees with `eq3-1`
  even for `K = 1, N = 1`. Replacing `1_{N+1, N+1}` by the identity `I_{N+1}` repairs `eq3-2`,
  `eq3-3`, and `eq3-4` (`dftProtocol_ones_mismatch_and_singular`, `dftProtocol_repaired_matrix`).
* Per-index vs. average MSE in `eq5-14` (`bare_jrnl.tex:505`): for the DFT phase matrix `F` of
  size `N ≥ 1`, the three-phase estimator does not have identical MSE `2 σ^2 / N` on every
  individual reflected element: the DC index `n = 0` has MSE `(1 + 1/N) σ^2`, non-DC indices
  `n ≠ 0` have MSE `(1/N) σ^2`, and the average over `n` equals `2 σ^2 / N`
  (`mse_threePhase_dft_zero`, `mse_threePhase_dft_zero_ne`, `mse_threePhase_dft_ne_zero`,
  `mse_threePhase_dft_avg`). Constant elementwise MSE `2 σ^2 / N` holds when the `N × N` unitary
  phase matrix satisfies `‖∑ t, Uᴴ n t‖^2 = N` for all `n`
  (`mse_threePhase_unitary_constRowSum`).
-/

public section

namespace Papers.arxiv_2105_14484

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder Kronecker Matrix

/-! ### 1. Cascaded RIS-Assisted Multiuser System Model -/

/-- Reflected BS-RIS-user channel column vector via a single RIS element. -/
def reflectedLinkCol {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (n : Fin N) : Fin M → ℂ :=
  fun m ↦ star (U n m) * v_k n

/-- Definitional unfolding of `reflectedLinkCol`. -/
theorem reflectedLinkCol_def {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (n : Fin N) : reflectedLinkCol U v_k n = fun m ↦ star (U n m) * v_k n := by
  rfl

/-- Entrywise evaluation of `reflectedLinkCol`. -/
@[simp, grind =]
theorem reflectedLinkCol_apply {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (n : Fin N) (m : Fin M) : reflectedLinkCol U v_k n m = star (U n m) * v_k n := by
  rfl

/-- Augmented RIS phase-shift vector prepending `1` for the direct link to the conjugated
RIS reflection coefficients. -/
def augmentedPhaseVec {N : ℕ} (φ : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.cons 1 (fun n ↦ star (φ n))

/-- Definitional unfolding of `augmentedPhaseVec`. -/
theorem augmentedPhaseVec_def {N : ℕ} (φ : Fin N → ℂ) :
    augmentedPhaseVec φ = Fin.cons 1 (fun n ↦ star (φ n)) := by
  rfl

/-- Zero-th entry of `augmentedPhaseVec` equals `1`. -/
@[simp, grind =]
theorem augmentedPhaseVec_zero {N : ℕ} (φ : Fin N → ℂ) : augmentedPhaseVec φ 0 = 1 := by
  rfl

/-- Successor entry of `augmentedPhaseVec` equals the conjugate reflection coefficient. -/
@[simp, grind =]
theorem augmentedPhaseVec_succ {N : ℕ} (φ : Fin N → ℂ) (n : Fin N) :
    augmentedPhaseVec φ n.succ = star (φ n) := by
  rfl

/-- Combined direct and reflected channel matrix block for a single user. -/
def cascadedChannelBlock {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) : Matrix (Fin M) (Fin (N + 1)) ℂ :=
  Matrix.of fun m ↦ Fin.cons (h_dk m) (fun n ↦ reflectedLinkCol U v_k n m)

/-- Definitional unfolding of `cascadedChannelBlock`. -/
theorem cascadedChannelBlock_def {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) :
    cascadedChannelBlock U v_k h_dk =
      Matrix.of fun m ↦ Fin.cons (h_dk m) (fun n ↦ reflectedLinkCol U v_k n m) := by
  rfl

/-- Direct-link column entry of `cascadedChannelBlock`. -/
@[simp, grind =]
theorem cascadedChannelBlock_apply_zero {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (m : Fin M) :
    cascadedChannelBlock U v_k h_dk m 0 = h_dk m := by
  rfl

/-- Reflected-link column entry of `cascadedChannelBlock`. -/
@[simp, grind =]
theorem cascadedChannelBlock_apply_succ {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (m : Fin M) (n : Fin N) :
    cascadedChannelBlock U v_k h_dk m n.succ = star (U n m) * v_k n := by
  rfl

/-- Multiuser cascaded channel matrix horizontally concatenating all users' blocks. -/
def cascadedChannelMat {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v : Fin K → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ :=
  Matrix.of fun m p ↦ cascadedChannelBlock U (v p.1) (h_d p.1) m p.2

/-- Definitional unfolding of `cascadedChannelMat`. -/
theorem cascadedChannelMat_def {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) :
    cascadedChannelMat U v h_d =
      Matrix.of fun m p ↦ cascadedChannelBlock U (v p.1) (h_d p.1) m p.2 := by
  rfl

/-- Entrywise evaluation of `cascadedChannelMat`. -/
@[simp, grind =]
theorem cascadedChannelMat_apply {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (m : Fin M)
    (p : Fin K × Fin (N + 1)) :
    cascadedChannelMat U v h_d m p = cascadedChannelBlock U (v p.1) (h_d p.1) m p.2 := by
  rfl

/-- Effective uplink/superimposed channel vector combining direct and RIS-reflected links. -/
def dlEffectiveChannel {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) : Fin M → ℂ :=
  Uᴴ *ᵥ (Matrix.diagonal φ)ᴴ *ᵥ v_k + h_dk

/-- Definitional unfolding of `dlEffectiveChannel`. -/
theorem dlEffectiveChannel_def {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) :
    dlEffectiveChannel U v_k h_dk φ = Uᴴ *ᵥ (Matrix.diagonal φ)ᴴ *ᵥ v_k + h_dk := by
  rfl

/-- Coordinatewise formula for `dlEffectiveChannel`. -/
@[simp, grind =]
theorem dlEffectiveChannel_apply {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) (m : Fin M) :
    dlEffectiveChannel U v_k h_dk φ m =
      (∑ n : Fin N, star (U n m) * star (φ n) * v_k n) + h_dk m := by
  simp [dlEffectiveChannel_def, Matrix.mulVec, dotProduct, mul_assoc]

/-- Uplink received baseband pilot signal at the base station. -/
noncomputable def ulReceivedSignal {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (φ : Fin N → ℂ)
    (x : Fin K → ℂ) (α : ℝ) (z : Fin M → ℂ) : Fin M → ℂ :=
  (∑ k : Fin K, ((Real.sqrt α : ℂ) * x k) • dlEffectiveChannel U (v k) (h_d k) φ) + z

/-- Definitional unfolding of `ulReceivedSignal`. -/
theorem ulReceivedSignal_def {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (φ : Fin N → ℂ)
    (x : Fin K → ℂ) (α : ℝ) (z : Fin M → ℂ) :
    ulReceivedSignal U v h_d φ x α z =
      (∑ k : Fin K, ((Real.sqrt α : ℂ) * x k) • dlEffectiveChannel U (v k) (h_d k) φ) + z := by
  rfl

/-- Coordinatewise evaluation of `ulReceivedSignal`. -/
@[simp, grind =]
theorem ulReceivedSignal_apply {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (φ : Fin N → ℂ)
    (x : Fin K → ℂ) (α : ℝ) (z : Fin M → ℂ) (m : Fin M) :
    ulReceivedSignal U v h_d φ x α z m =
      (∑ k : Fin K, (Real.sqrt α : ℂ) * x k * dlEffectiveChannel U (v k) (h_d k) φ m) + z m := by
  simp [ulReceivedSignal_def]

/-- Downlink received baseband data signal at user `k`. -/
def dlReceivedSignal {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → ℂ)
    (n_k : ℂ) : ℂ :=
  ((star v_k ᵥ* (Matrix.diagonal φ * U)) + star h_dk) ⬝ᵥ (∑ j : Fin K, s j • w j) + n_k

/-- Definitional unfolding of `dlReceivedSignal`. -/
theorem dlReceivedSignal_def {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v_k : Fin N → ℂ)
    (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → ℂ)
    (n_k : ℂ) :
    dlReceivedSignal U v_k h_dk φ w s n_k =
      ((star v_k ᵥ* (Matrix.diagonal φ * U)) + star h_dk) ⬝ᵥ (∑ j : Fin K, s j • w j) + n_k := by
  rfl

/-- Downlink SINR for user `k` under linear transmit precoding vectors `w` and noise power
`σ_n2`. -/
noncomputable def dlSinr {K M : ℕ} (h : Fin K → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    (σ_n2 : ℝ) (k : Fin K) : ℝ :=
  ‖star (h k) ⬝ᵥ w k‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w j‖ ^ 2) + σ_n2)

/-- Definitional unfolding of `dlSinr`. -/
theorem dlSinr_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (σ_n2 : ℝ)
    (k : Fin K) :
    dlSinr h w σ_n2 k =
      ‖star (h k) ⬝ᵥ w k‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w j‖ ^ 2) + σ_n2) := by
  rfl

/-- Nonnegativity of `dlSinr` whenever `0 ≤ σ_n2`. -/
theorem dlSinr_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    {σ_n2 : ℝ} (hσ : 0 ≤ σ_n2) (k : Fin K) : 0 ≤ dlSinr h w σ_n2 k := by
  rw [dlSinr_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ)

/-- Total base station downlink transmit power across all users. -/
noncomputable def totalTransmitPower {K M : ℕ} (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, ‖w k m‖ ^ 2

/-- Definitional unfolding of `totalTransmitPower`. -/
theorem totalTransmitPower_def {K M : ℕ} (w : Fin K → Fin M → ℂ) :
    totalTransmitPower w = ∑ k : Fin K, ∑ m : Fin M, ‖w k m‖ ^ 2 := by
  rfl

/-- Nonnegativity of `totalTransmitPower`. -/
theorem totalTransmitPower_nonneg {K M : ℕ} (w : Fin K → Fin M → ℂ) :
    0 ≤ totalTransmitPower w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Feasibility of downlink transmit precoders for fixed effective channels under per-user SINR
targets `γ`. -/
def IsPowerMinBeamFeasible {K M : ℕ} (h : Fin K → Fin M → ℂ) (γ : Fin K → ℝ)
    (σ_n2 : ℝ) (w : Fin K → Fin M → ℂ) : Prop :=
  ∀ k : Fin K, γ k ≤ dlSinr h w σ_n2 k

/-- Definitional unfolding of `IsPowerMinBeamFeasible`. -/
theorem isPowerMinBeamFeasible_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (γ : Fin K → ℝ)
    (σ_n2 : ℝ) (w : Fin K → Fin M → ℂ) :
    IsPowerMinBeamFeasible h γ σ_n2 w = ∀ k : Fin K, γ k ≤ dlSinr h w σ_n2 k := by
  rfl

/-- Characterization of `IsPowerMinBeamFeasible`. -/
@[simp, grind =]
theorem isPowerMinBeamFeasible_iff {K M : ℕ} (h : Fin K → Fin M → ℂ) (γ : Fin K → ℝ)
    (σ_n2 : ℝ) (w : Fin K → Fin M → ℂ) :
    IsPowerMinBeamFeasible h γ σ_n2 w ↔ ∀ k : Fin K, γ k ≤ dlSinr h w σ_n2 k := by
  rfl

/-- Joint transmit precoding and RIS unit-modulus phase-shift feasibility for downlink power
minimization. -/
def IsPowerMinFeasible {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ) (v : Fin K → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) (σ_n2 : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) : Prop :=
  (∀ k : Fin K, γ k ≤ dlSinr (fun j ↦ dlEffectiveChannel U (v j) (h_d j) φ) w σ_n2 k) ∧
    (∀ n : Fin N, ‖φ n‖ = 1)

/-- Definitional unfolding of `IsPowerMinFeasible`. -/
theorem isPowerMinFeasible_def {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) (σ_n2 : ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    IsPowerMinFeasible U v h_d γ σ_n2 w φ =
      ((∀ k : Fin K, γ k ≤ dlSinr (fun j ↦ dlEffectiveChannel U (v j) (h_d j) φ) w σ_n2 k) ∧
        (∀ n : Fin N, ‖φ n‖ = 1)) := by
  rfl

/-- Characterization of `IsPowerMinFeasible`. -/
@[simp, grind =]
theorem isPowerMinFeasible_iff {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) (σ_n2 : ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    IsPowerMinFeasible U v h_d γ σ_n2 w φ ↔
      (∀ k : Fin K, γ k ≤ dlSinr (fun j ↦ dlEffectiveChannel U (v j) (h_d j) φ) w σ_n2 k) ∧
        (∀ n : Fin N, ‖φ n‖ = 1) := by
  rfl

/-- Factorization of the effective channel as the cascaded channel block times the augmented
phase vector. -/
theorem dlEffectiveChannel_eq_cascaded_mulVec {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) :
    dlEffectiveChannel U v_k h_dk φ =
      cascadedChannelBlock U v_k h_dk *ᵥ augmentedPhaseVec φ := by
  ext m
  rw [dlEffectiveChannel_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [cascadedChannelBlock_apply_zero, augmentedPhaseVec_zero, mul_one,
    cascadedChannelBlock_apply_succ, augmentedPhaseVec_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Uplink received signal expressed both as the user sum over cascaded channel blocks and as a
single multiuser matrix-vector product. -/
theorem ulReceivedSignal_eq_cascaded_sum {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (x : Fin K → ℂ)
    (α : ℝ) (z : Fin M → ℂ) :
    ulReceivedSignal U v h_d φ x α z =
      (∑ k : Fin K, ((Real.sqrt α : ℂ) * x k) •
        (cascadedChannelBlock U (v k) (h_d k) *ᵥ augmentedPhaseVec φ)) + z ∧
    ulReceivedSignal U v h_d φ x α z =
      cascadedChannelMat U v h_d *ᵥ
        (fun p ↦ (Real.sqrt α : ℂ) * x p.1 * augmentedPhaseVec φ p.2) + z := by
  constructor
  · simp_rw [← dlEffectiveChannel_eq_cascaded_mulVec, ulReceivedSignal_def]
  · ext m
    rw [ulReceivedSignal_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dlEffectiveChannel_eq_cascaded_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cascadedChannelMat_apply]
    ring

/-- Conjugate transpose of the effective channel equals the downlink row channel. -/
theorem star_dlEffectiveChannel_eq {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) :
    star (dlEffectiveChannel U v_k h_dk φ) =
      (star v_k ᵥ* (Matrix.diagonal φ * U)) + star h_dk := by
  rw [dlEffectiveChannel_def, star_add, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.vecMul_vecMul]

/-- Equivalence between direct/reflected downlink signal expansion and the effective channel
conjugate-dot formulation. -/
theorem dlReceivedSignal_eq_star_effective {K N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (φ : Fin N → ℂ) (w : Fin K → Fin M → ℂ)
    (s : Fin K → ℂ) (n_k : ℂ) :
    dlReceivedSignal U v_k h_dk φ w s n_k =
      star (dlEffectiveChannel U v_k h_dk φ) ⬝ᵥ (∑ j : Fin K, s j • w j) + n_k := by
  rw [dlReceivedSignal_def, star_dlEffectiveChannel_eq]

/-- For fixed RIS phase shifts, joint power-minimization feasibility reduces to transmit
beamforming feasibility for the induced effective channels. -/
theorem isPowerMinFeasible_iff_beamFeasible_and_unitModulus {K N M : ℕ}
    (U : Matrix (Fin N) (Fin M) ℂ) (v : Fin K → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ)
    (γ : Fin K → ℝ) (σ_n2 : ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    IsPowerMinFeasible U v h_d γ σ_n2 w φ ↔
      IsPowerMinBeamFeasible (fun j ↦ dlEffectiveChannel U (v j) (h_d j) φ) γ σ_n2 w ∧
        (∀ n : Fin N, ‖φ n‖ = 1) := by
  rfl

/-! ### 2. DFT-Based Channel Estimation and Sensing-Matrix Repair -/

/-- Slotwise uplink received signal during DFT-based channel estimation. -/
noncomputable def dftEq31Signal {K N M : ℕ} (H_k : Fin K → Matrix (Fin M) (Fin (N + 1)) ℂ)
    (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ)
    (Z : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ) (p : Fin K) (t : Fin (N + 1)) :
    Fin M → ℂ :=
  (∑ k : Fin K,
    ((Real.sqrt α : ℂ) * X k p) •
      (H_k k *ᵥ fun i ↦ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ i t)) +
    fun m ↦ Z m (p, t)

/-- Definitional unfolding of `dftEq31Signal`. -/
theorem dftEq31Signal_def {K N M : ℕ} (H_k : Fin K → Matrix (Fin M) (Fin (N + 1)) ℂ)
    (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ)
    (Z : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ) (p : Fin K) (t : Fin (N + 1)) :
    dftEq31Signal H_k X α Z p t =
      (∑ k : Fin K,
        ((Real.sqrt α : ℂ) * X k p) •
          (H_k k *ᵥ fun i ↦ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ i t)) +
        fun m ↦ Z m (p, t) := by
  rfl

/-- Coordinatewise evaluation of `dftEq31Signal`. -/
@[simp, grind =]
theorem dftEq31Signal_apply {K N M : ℕ} (H_k : Fin K → Matrix (Fin M) (Fin (N + 1)) ℂ)
    (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ)
    (Z : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ) (p : Fin K) (t : Fin (N + 1))
    (m : Fin M) :
    dftEq31Signal H_k X α Z p t m =
      (∑ k : Fin K,
        (Real.sqrt α : ℂ) * X k p *
          (H_k k *ᵥ fun i ↦ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ i t) m) +
        Z m (p, t) := by
  simp [dftEq31Signal_def]

/-- Erroneous sensing matrix using the all-ones `(N + 1) × (N + 1)` Kronecker factor. -/
noncomputable def dftSensingMatrixBad (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ) :
    Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ :=
  ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) *
    ((Real.sqrt α : ℂ) • (X ⊗ₖ Matrix.of fun _ _ ↦ (1 : ℂ)))

/-- Definitional unfolding of `dftSensingMatrixBad`. -/
theorem dftSensingMatrixBad_def (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ) :
    dftSensingMatrixBad K N X α =
      ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) *
        ((Real.sqrt α : ℂ) • (X ⊗ₖ Matrix.of fun _ _ ↦ (1 : ℂ))) := by
  rfl

/-- Repaired DFT sensing matrix using the `(N + 1) × (N + 1)` identity Kronecker factor. -/
noncomputable def dftSensingMatrix (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ) :
    Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ :=
  ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) *
    ((Real.sqrt α : ℂ) • (X ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)))

/-- Definitional unfolding of `dftSensingMatrix`. -/
theorem dftSensingMatrix_def (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ) :
    dftSensingMatrix K N X α =
      ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) *
        ((Real.sqrt α : ℂ) • (X ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))) := by
  rfl

/-- Repaired sensing matrix simplifies to the Kronecker product `√α • (X ⊗ₖ Fᴴ)`. -/
theorem dftSensingMatrix_eq_kronecker (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ) :
    dftSensingMatrix K N X α =
      (Real.sqrt α : ℂ) • (X ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) := by
  rw [dftSensingMatrix_def, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- Entrywise evaluation of `dftSensingMatrix`. -/
@[simp, grind =]
theorem dftSensingMatrix_apply (K N : ℕ) (X : Matrix (Fin K) (Fin K) ℂ) (α : ℝ)
    (k : Fin K) (i : Fin (N + 1)) (p : Fin K) (t : Fin (N + 1)) :
    dftSensingMatrix K N X α (k, i) (p, t) =
      (Real.sqrt α : ℂ) * X k p * (Matrix.unnormalizedDftMatrix (N + 1))ᴴ i t := by
  rw [dftSensingMatrix_eq_kronecker, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul,
    mul_assoc]

/-- Least-squares channel matrix estimator `Y * Gᴴ * (G * Gᴴ)⁻¹`. -/
noncomputable def dftChannelEstimate {M K N : ℕ}
    (Y : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ)
    (G : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ :=
  Y * Gᴴ * (G * Gᴴ)⁻¹

/-- Definitional unfolding of `dftChannelEstimate`. -/
theorem dftChannelEstimate_def {M K N : ℕ}
    (Y : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ)
    (G : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ) :
    dftChannelEstimate Y G = Y * Gᴴ * (G * Gᴴ)⁻¹ := by
  rfl

/-- Every column of `Fᴴ` for the `(N + 1) × (N + 1)` unnormalized DFT matrix equals the
augmented phase vector of a unit-modulus RIS configuration. -/
theorem col_conjTranspose_dft_eq_augmentedPhaseVec (N : ℕ) (t : Fin (N + 1)) :
    (fun i ↦ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ i t) =
        augmentedPhaseVec (fun n : Fin N ↦ Matrix.unnormalizedDftMatrix (N + 1) t n.succ) ∧
      (∀ n : Fin N, ‖Matrix.unnormalizedDftMatrix (N + 1) t n.succ‖ = 1) := by
  constructor
  · ext i
    cases i using Fin.cases with
    | zero =>
      simp [augmentedPhaseVec_zero, Matrix.conjTranspose_apply,
        Matrix.unnormalizedDftMatrix_apply]
    | succ n =>
      simp [augmentedPhaseVec_succ, Matrix.conjTranspose_apply]
  · intro n
    rw [Matrix.unnormalizedDftMatrix_apply]
    have hmul :
        2 * Real.pi * Complex.I * (t : ℂ) * (n.succ : ℂ) / ((N + 1 : ℕ) : ℂ) =
          (((2 * Real.pi * (t : ℝ) * (n.succ : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I) := by
      push_cast
      ring
    rw [hmul]
    exact Complex.norm_exp_ofReal_mul_I _

private lemma dft_conjTranspose_mul_ones_row {N : ℕ} (hN : 1 ≤ N) (t : Fin (N + 1)) :
    ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
      (Matrix.of fun (_ _ : Fin (N + 1)) ↦ (1 : ℂ))) ⟨1, by omega⟩ t = 0 := by
  rw [Matrix.mul_apply]
  calc
    ∑ j : Fin (N + 1),
        (Matrix.unnormalizedDftMatrix (N + 1))ᴴ ⟨1, by omega⟩ j *
          (Matrix.of fun (_ _ : Fin (N + 1)) ↦ (1 : ℂ)) j t
      = ∑ j : Fin (N + 1),
          (Matrix.unnormalizedDftMatrix (N + 1))ᴴ ⟨1, by omega⟩ j *
            Matrix.unnormalizedDftMatrix (N + 1) j 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.unnormalizedDftMatrix_apply]
    _ = ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
          Matrix.unnormalizedDftMatrix (N + 1)) ⟨1, by omega⟩ 0 := by
        rw [← Matrix.mul_apply]
    _ = 0 := by
        rw [Matrix.conjTranspose_unnormalizedDftMatrix_mul (Nat.succ_pos N), Matrix.smul_apply,
          Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp)), smul_zero]

/-- Counterexample showing that replacing `I_{N+1}` by the all-ones matrix `1_{N+1,N+1}` makes
`G_bad * G_badᴴ` singular (`det = 0`, `¬ IsUnit`) for all `K ≥ 1`, `N ≥ 1`, `α > 0`, and already
violates the slotwise signal model at `K = 1, N = 1, t = 1`. -/
theorem dftProtocol_ones_mismatch_and_singular {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (X : Matrix (Fin K) (Fin K) ℂ) {α : ℝ} (hα : 0 < α) :
    ((dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ).det = 0 ∧
      ¬ IsUnit (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ) ∧
      (X ≠ 0 → dftSensingMatrixBad K N X α ≠ 0)) ∧
    (let H_k : Fin 1 → Matrix (Fin 1) (Fin 2) ℂ :=
        fun _ ↦ cascadedChannelBlock 1 (fun _ ↦ 1) (fun _ ↦ 1)
      let H : Matrix (Fin 1) (Fin 1 × Fin 2) ℂ := Matrix.of fun m p ↦ H_k p.1 m p.2
      (fun m ↦ (H * dftSensingMatrixBad 1 1 1 1) m (0, (1 : Fin 2))) ≠
        dftEq31Signal H_k 1 1 0 0 (1 : Fin 2)) := by
  have hBad :
      dftSensingMatrixBad K N X α =
        (Real.sqrt α : ℂ) •
          (X ⊗ₖ ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
            (Matrix.of fun (_ _ : Fin (N + 1)) ↦ (1 : ℂ)))) := by
    rw [dftSensingMatrixBad_def, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  let r0 : Fin K × Fin (N + 1) := (⟨0, hK⟩, ⟨1, by omega⟩)
  have hrow0 :
      ∀ c : Fin K × Fin (N + 1),
        (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ) r0 c = 0 := by
    intro c
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : dftSensingMatrixBad K N X α r0 j = 0 := by
      rw [hBad, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul,
        dft_conjTranspose_mul_ones_row hN j.2, mul_zero, mul_zero]
    rw [hj0, zero_mul]
  have hdet0 : (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero r0 hrow0
  have hnotUnit : ¬ IsUnit (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ) := by
    rintro ⟨u, hu⟩
    have h1 : (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ * u.inv) r0 r0 = 1 := by
      rw [← hu, Units.val_inv, Matrix.one_apply_eq]
    have h0 :
        (dftSensingMatrixBad K N X α * (dftSensingMatrixBad K N X α)ᴴ * u.inv) r0 r0 = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hrow0 j, zero_mul]
    exact one_ne_zero (h1.symm.trans h0)
  have hnonzero : X ≠ 0 → dftSensingMatrixBad K N X α ≠ 0 := by
    intro hX hG0
    apply hX
    ext k p
    have hentry := congrArg (fun M : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ ↦
      M (k, 0) (p, 0)) hG0
    have hFJ00 :
        ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
          (Matrix.of fun (_ _ : Fin (N + 1)) ↦ (1 : ℂ))) 0 0 = ((N + 1 : ℕ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.unnormalizedDftMatrix_apply]
    rw [hBad, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul, hFJ00,
      Matrix.zero_apply] at hentry
    have hsq0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
    have hN0 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    simpa [hsq0, hN0] using hentry
  refine ⟨⟨hdet0, hnotUnit, hnonzero⟩, ?_⟩
  intro H_k H heq
  have hval := congrFun heq 0
  have hBad1 :
      dftSensingMatrixBad 1 1 1 1 =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
          ((Matrix.unnormalizedDftMatrix 2)ᴴ *
            (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ))) := by
    rw [dftSensingMatrixBad_def, Real.sqrt_one, Complex.ofReal_one, one_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hF01 : (Matrix.unnormalizedDftMatrix (1 + 1))ᴴ 0 (1 : Fin 2) = 1 := by
    simp [Matrix.conjTranspose_apply, Matrix.unnormalizedDftMatrix_apply]
  have hF11 : (Matrix.unnormalizedDftMatrix (1 + 1))ᴴ (1 : Fin 2) (1 : Fin 2) = -1 := by
    rw [Matrix.conjTranspose_apply, Matrix.unnormalizedDftMatrix_apply]
    have hexp :
        2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) * ((1 : Fin 2) : ℂ) / ((1 + 1 : ℕ) : ℂ) =
          Real.pi * Complex.I := by
      simp; ring
    rw [hexp, Complex.exp_pi_mul_I]
    norm_num
  have hFJ01 :
      ((Matrix.unnormalizedDftMatrix 2)ᴴ *
        (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ))) 0 (1 : Fin 2) = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.conjTranspose_apply, Matrix.unnormalizedDftMatrix_apply]
    norm_num
  have hFJ11 :
      ((Matrix.unnormalizedDftMatrix 2)ᴴ *
        (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ))) (1 : Fin 2) (1 : Fin 2) = 0 :=
    dft_conjTranspose_mul_ones_row le_rfl (1 : Fin 2)
  have hLHS :
      (H * dftSensingMatrixBad 1 1 1 1) 0 (0, (1 : Fin 2)) = 2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, hBad1, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [H, H_k, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
      cascadedChannelBlock_apply_zero, cascadedChannelBlock_apply_succ, star_one, mul_one]
    rw [Fin.succ_zero_eq_one, hFJ01, hFJ11]
    norm_num
  have hRHS : dftEq31Signal H_k 1 1 0 0 (1 : Fin 2) 0 = 0 := by
    rw [dftEq31Signal_apply, Fin.sum_univ_one]
    simp only [Real.sqrt_one, Complex.ofReal_one, Matrix.one_apply_eq, mul_one, Matrix.zero_apply,
      add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, H_k,
      cascadedChannelBlock_apply_zero, cascadedChannelBlock_apply_succ, star_one, mul_one, one_mul]
    rw [Fin.succ_zero_eq_one, hF01, hF11]
    norm_num
  rw [hLHS, hRHS] at hval
  norm_num at hval

/-- Repaired DFT sensing matrix `G = (I_K ⊗ Fᴴ)(√α (X ⊗ I_{N+1}))` matches the slotwise
signal model, yields `G * Gᴴ = α ((X * Xᴴ) ⊗ ((N + 1) I_{N+1}))`, and recovers `H` exactly via
least squares when `X * Xᴴ = c I_K` (`c > 0`, `α > 0`). -/
theorem dftProtocol_repaired_matrix {M K N : ℕ}
    (H_k : Fin K → Matrix (Fin M) (Fin (N + 1)) ℂ) (X : Matrix (Fin K) (Fin K) ℂ)
    {α : ℝ} (hα : 0 < α) (Z : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ) :
    let G := dftSensingMatrix K N X α
    let H : Matrix (Fin M) (Fin K × Fin (N + 1)) ℂ := Matrix.of fun m p ↦ H_k p.1 m p.2
    G = (Real.sqrt α : ℂ) • (X ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) ∧
    (∀ (p : Fin K) (t : Fin (N + 1)),
      (fun m ↦ (H * G + Z) m (p, t)) = dftEq31Signal H_k X α Z p t) ∧
    G * Gᴴ =
      (α : ℂ) •
        ((X * Xᴴ) ⊗ₖ
          (((N + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))) ∧
    (∀ {c : ℝ}, 0 < c → X * Xᴴ = (c : ℂ) • 1 →
      IsUnit (G * Gᴴ) ∧
      (G * Gᴴ)⁻¹ = (((α * c * ((N + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • 1 ∧
      dftChannelEstimate (H * G + Z) G = H + Z * Gᴴ * (G * Gᴴ)⁻¹ ∧
      dftChannelEstimate (H * G) G = H) := by
  intro G H
  have hG : G = (Real.sqrt α : ℂ) • (X ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ) :=
    dftSensingMatrix_eq_kronecker K N X α
  have hcol :
      ∀ (p : Fin K) (t : Fin (N + 1)),
        (fun m ↦ (H * G + Z) m (p, t)) = dftEq31Signal H_k X α Z p t := by
    intro p t
    ext m
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, dftEq31Signal_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [H, G, Matrix.of_apply, dftSensingMatrix_apply]
    ring
  have hsq : (Real.sqrt α : ℂ) * star (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα.le]
  have hGG :
      G * Gᴴ =
        (α : ℂ) •
          ((X * Xᴴ) ⊗ₖ
            (((N + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))) := by
    calc
      G * Gᴴ
        = ((Real.sqrt α : ℂ) • (X ⊗ₖ (Matrix.unnormalizedDftMatrix (N + 1))ᴴ)) *
            (star (Real.sqrt α : ℂ) •
              (Xᴴ ⊗ₖ ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ)ᴴ)) := by
          rw [hG, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker]
      _ = ((Real.sqrt α : ℂ) * star (Real.sqrt α : ℂ)) •
            ((X * Xᴴ) ⊗ₖ
              ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
                Matrix.unnormalizedDftMatrix (N + 1))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_conjTranspose,
            ← Matrix.mul_kronecker_mul]
      _ = _ := by
          rw [hsq, Matrix.conjTranspose_unnormalizedDftMatrix_mul (Nat.succ_pos N)]
  refine ⟨hG, hcol, hGG, ?_⟩
  intro c hc hXX
  let s : ℝ := α * c * ((N + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := mul_pos (mul_pos hα hc) (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hGG_scalar :
      G * Gᴴ = (s : ℂ) • (1 : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ) := by
    rw [hGG, hXX]
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply, smul_eq_mul, s,
      Prod.mk.injEq]
    by_cases hk : k₁ = k₂ <;> by_cases hi : i₁ = i₂ <;> simp [hk, hi]
    ring
  have hinv_r :
      G * Gᴴ * (((s⁻¹ : ℝ) : ℂ) •
        (1 : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ)) = 1 := by
    rw [hGG_scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
  have hinv_l :
      (((s⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ)) * (G * Gᴴ) =
        1 := by
    rw [hGG_scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
  have hunit : IsUnit (G * Gᴴ) :=
    ⟨⟨G * Gᴴ, ((s⁻¹ : ℝ) : ℂ) • 1, hinv_r, hinv_l⟩, rfl⟩
  have hinv :
      (G * Gᴴ)⁻¹ =
        (((α * c * ((N + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          (1 : Matrix (Fin K × Fin (N + 1)) (Fin K × Fin (N + 1)) ℂ) :=
    Matrix.inv_eq_right_inv hinv_r
  have hLS : dftChannelEstimate (H * G + Z) G = H + Z * Gᴴ * (G * Gᴴ)⁻¹ := by
    rw [dftChannelEstimate_def, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc H G Gᴴ,
      Matrix.mul_assoc H (G * Gᴴ) (G * Gᴴ)⁻¹, hinv]
    change H * (G * Gᴴ * ((s⁻¹ : ℝ) : ℂ) • 1) + Z * Gᴴ * (((s⁻¹ : ℝ) : ℂ) • 1) =
      H + Z * Gᴴ * (((s⁻¹ : ℝ) : ℂ) • 1)
    rw [hinv_r, Matrix.mul_one]
  have hLS0 : dftChannelEstimate (H * G) G = H := by
    rw [dftChannelEstimate_def, Matrix.mul_assoc H G Gᴴ, Matrix.mul_assoc H (G * Gᴴ) (G * Gᴴ)⁻¹,
      hinv]
    change H * (G * Gᴴ * ((s⁻¹ : ℝ) : ℂ) • 1) = H
    rw [hinv_r, Matrix.mul_one]
  exact ⟨hunit, hinv, hLS, hLS0⟩

/-! ### 3. Superimposed Training and Optimal TPC Power Allocation -/

/-- Superimposed effective channel vector for training period `q`. -/
def superimposedChannel {N M : ℕ} (H_k : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (φ_q : Fin N → ℂ) : Fin M → ℂ :=
  H_k *ᵥ augmentedPhaseVec φ_q

/-- Definitional unfolding of `superimposedChannel`. -/
theorem superimposedChannel_def {N M : ℕ} (H_k : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (φ_q : Fin N → ℂ) : superimposedChannel H_k φ_q = H_k *ᵥ augmentedPhaseVec φ_q := by
  rfl

/-- Coordinatewise evaluation of `superimposedChannel`. -/
@[simp, grind =]
theorem superimposedChannel_apply {N M : ℕ} (H_k : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (φ_q : Fin N → ℂ) (m : Fin M) :
    superimposedChannel H_k φ_q m = ∑ i : Fin (N + 1), H_k m i * augmentedPhaseVec φ_q i := by
  rfl

/-- Superimposed channel of a cascaded block equals `dlEffectiveChannel`. -/
theorem superimposedChannel_cascaded {N M : ℕ} (U : Matrix (Fin N) (Fin M) ℂ)
    (v_k : Fin N → ℂ) (h_dk : Fin M → ℂ) (φ_q : Fin N → ℂ) :
    superimposedChannel (cascadedChannelBlock U v_k h_dk) φ_q =
      dlEffectiveChannel U v_k h_dk φ_q :=
  (dlEffectiveChannel_eq_cascaded_mulVec U v_k h_dk φ_q).symm

/-- `M × K` matrix whose columns are the users' superimposed channels `h_q k`. -/
def superimposedChannelMat {K M : ℕ} (h_q : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ h_q k m

/-- Definitional unfolding of `superimposedChannelMat`. -/
theorem superimposedChannelMat_def {K M : ℕ} (h_q : Fin K → Fin M → ℂ) :
    superimposedChannelMat h_q = Matrix.of fun m k ↦ h_q k m := by
  rfl

/-- Entrywise evaluation of `superimposedChannelMat`. -/
@[simp, grind =]
theorem superimposedChannelMat_apply {K M : ℕ} (h_q : Fin K → Fin M → ℂ)
    (m : Fin M) (k : Fin K) :
    superimposedChannelMat h_q m k = h_q k m := by
  rfl

/-- Least-squares estimate of the superimposed channel matrix using orthogonal pilots. -/
noncomputable def superimposedLS {M K L : ℕ} (Y_q : Matrix (Fin M) (Fin L) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (α : ℝ) : Matrix (Fin M) (Fin K) ℂ :=
  (((K : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) • (Y_q * Xᴴ)

/-- Definitional unfolding of `superimposedLS`. -/
theorem superimposedLS_def {M K L : ℕ} (Y_q : Matrix (Fin M) (Fin L) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (α : ℝ) :
    superimposedLS Y_q X α = (((K : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) • (Y_q * Xᴴ) := by
  rfl

/-- Entrywise evaluation of `superimposedLS`. -/
@[simp, grind =]
theorem superimposedLS_apply {M K L : ℕ} (Y_q : Matrix (Fin M) (Fin L) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (α : ℝ) (m : Fin M) (k : Fin K) :
    superimposedLS Y_q X α m k = (((K : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) * (Y_q * Xᴴ) m k := by
  rfl

/-- Column-by-column agreement between the multiuser superimposed training matrix signal and
the sum of per-user pilot contributions. -/
theorem superimposedTraining_matrix_col {K M L : ℕ} (h_q : Fin K → Fin M → ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (α : ℝ) (Z_q : Matrix (Fin M) (Fin L) ℂ) (l : Fin L) :
    (fun m ↦ ((Real.sqrt α : ℂ) • (superimposedChannelMat h_q * X) + Z_q) m l) =
      (∑ k : Fin K, ((Real.sqrt α : ℂ) * X k l) • h_q k) + fun m ↦ Z_q m l := by
  ext m
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    superimposedChannelMat_apply, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Orthogonal-pilot least-squares superimposed channel recovery with additive noise term. -/
theorem superimposedLS_eq_add_noise {M K L : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α)
    (H_q : Matrix (Fin M) (Fin K) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    (Z_q : Matrix (Fin M) (Fin L) ℂ) (hXX : X * Xᴴ = (K : ℂ) • 1) :
    superimposedLS ((Real.sqrt α : ℂ) • (H_q * X) + Z_q) X α =
      H_q + (((K : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) • (Z_q * Xᴴ) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq0 : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  rw [superimposedLS_def, Matrix.add_mul, smul_add, Matrix.smul_mul, Matrix.mul_assoc,
    hXX, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  have hcoef :
      (((K : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) * ((Real.sqrt α : ℂ) * (K : ℂ)) = 1 := by
    push_cast
    field_simp [hK0, hsq0]
  rw [mul_assoc, hcoef, one_smul]

/-- Exact noiseless superimposed channel recovery under orthogonal pilots. -/
theorem superimposedLS_noiseless {M K L : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α)
    (H_q : Matrix (Fin M) (Fin K) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    (hXX : X * Xᴴ = (K : ℂ) • 1) :
    superimposedLS ((Real.sqrt α : ℂ) • (H_q * X)) X α = H_q := by
  have h := superimposedLS_eq_add_noise hK hα H_q X 0 hXX
  simpa [Matrix.zero_mul] using h

/-- Dual-uplink regularized covariance matrix in the optimal downlink TPC formula. -/
noncomputable def optTpcMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ) (lam : Fin K → ℝ)
    (σ_n2 : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (1 : Matrix (Fin M) (Fin M) ℂ) +
    ∑ j : Fin K, ((lam j / σ_n2 : ℝ) : ℂ) • Matrix.vecMulVec (h j) (star (h j))

/-- Definitional unfolding of `optTpcMatrix`. -/
theorem optTpcMatrix_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (lam : Fin K → ℝ) (σ_n2 : ℝ) :
    optTpcMatrix h lam σ_n2 =
      (1 : Matrix (Fin M) (Fin M) ℂ) +
        ∑ j : Fin K, ((lam j / σ_n2 : ℝ) : ℂ) • Matrix.vecMulVec (h j) (star (h j)) := by
  rfl

/-- Positive definiteness of `optTpcMatrix` when `0 < σ_n2` and multipliers `lam j ≥ 0`. -/
theorem optTpcMatrix_posDef {K M : ℕ} (h : Fin K → Fin M → ℂ) (lam : Fin K → ℝ)
    (hlam : ∀ j : Fin K, 0 ≤ lam j) {σ_n2 : ℝ} (hσ : 0 < σ_n2) :
    (optTpcMatrix h lam σ_n2).PosDef := by
  rw [optTpcMatrix_def]
  refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
  suffices hsum : ∀ s : Finset (Fin K),
      (∑ j ∈ s, ((lam j / σ_n2 : ℝ) : ℂ) • Matrix.vecMulVec (h j) (star (h j))).PosSemidef from
    hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ((Matrix.posSemidef_vecMulVec_self_star (h j)).smul
      (Complex.zero_le_real.mpr (div_nonneg (hlam j) hσ.le))).add ih

/-- Normalized optimal downlink transmit precoding direction vector for user `k`. -/
noncomputable def optTpcDir {K M : ℕ} (h : Fin K → Fin M → ℂ) (lam : Fin K → ℝ)
    (σ_n2 : ℝ) (k : Fin K) : Fin M → ℂ :=
  let v := (optTpcMatrix h lam σ_n2)⁻¹ *ᵥ h k
  ((Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2)⁻¹ : ℝ) : ℂ) • v

/-- Definitional unfolding of `optTpcDir`. -/
theorem optTpcDir_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (lam : Fin K → ℝ) (σ_n2 : ℝ)
    (k : Fin K) :
    optTpcDir h lam σ_n2 k =
      let v := (optTpcMatrix h lam σ_n2)⁻¹ *ᵥ h k
      ((Real.sqrt (∑ m : Fin M, ‖v m‖ ^ 2)⁻¹ : ℝ) : ℂ) • v := by
  rfl

/-- Real `K × K` linear system matrix relating transmit powers and SINR targets. -/
noncomputable def sinrPowerMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (wTilde : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (γ i)⁻¹ * ‖star (h i) ⬝ᵥ wTilde i‖ ^ 2
    else -‖star (h j) ⬝ᵥ wTilde i‖ ^ 2

/-- Definitional unfolding of `sinrPowerMatrix`. -/
theorem sinrPowerMatrix_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (wTilde : Fin K → Fin M → ℂ)
    (γ : Fin K → ℝ) :
    sinrPowerMatrix h wTilde γ =
      Matrix.of fun i j ↦
        if i = j then (γ i)⁻¹ * ‖star (h i) ⬝ᵥ wTilde i‖ ^ 2
        else -‖star (h j) ⬝ᵥ wTilde i‖ ^ 2 := by
  rfl

/-- Entrywise evaluation of `sinrPowerMatrix`. -/
@[simp, grind =]
theorem sinrPowerMatrix_apply {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (wTilde : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) (i j : Fin K) :
    sinrPowerMatrix h wTilde γ i j =
      if i = j then (γ i)⁻¹ * ‖star (h i) ⬝ᵥ wTilde i‖ ^ 2
      else -‖star (h j) ⬝ᵥ wTilde i‖ ^ 2 := by
  rfl

/-- Diagonal entry of `sinrPowerMatrix`. -/
theorem sinrPowerMatrix_apply_eq {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (wTilde : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) (i : Fin K) :
    sinrPowerMatrix h wTilde γ i i = (γ i)⁻¹ * ‖star (h i) ⬝ᵥ wTilde i‖ ^ 2 := by
  simp

/-- Off-diagonal entry of `sinrPowerMatrix`. -/
theorem sinrPowerMatrix_apply_ne {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (wTilde : Fin K → Fin M → ℂ) (γ : Fin K → ℝ) {i j : Fin K} (hij : i ≠ j) :
    sinrPowerMatrix h wTilde γ i j = -‖star (h j) ⬝ᵥ wTilde i‖ ^ 2 := by
  simp [hij]

/-- Minimum total transmit power achieved across `Q` candidate training periods. -/
noncomputable def minCandidatePower {Q K M : ℕ} [NeZero Q]
    (W : Fin Q → Fin K → Fin M → ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun q ↦ totalTransmitPower (W q))

/-- Definitional unfolding of `minCandidatePower`. -/
theorem minCandidatePower_def {Q K M : ℕ} [NeZero Q] (W : Fin Q → Fin K → Fin M → ℂ) :
    minCandidatePower W =
      Finset.univ.inf' Finset.univ_nonempty (fun q ↦ totalTransmitPower (W q)) := by
  rfl

private lemma norm_sq_dotProduct_sqrt_smul {M : ℕ} (u v : Fin M → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    ‖u ⬝ᵥ ((Real.sqrt p : ℂ) • v)‖ ^ 2 = p * ‖u ⬝ᵥ v‖ ^ 2 := by
  rw [dotProduct_smul, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg p), Real.sq_sqrt hp]

/-- Equivalence between user `j` achieving SINR target `γ j` and the `j`-th coordinate of the
row-vector equation `p ᵥ* sinrPowerMatrix h wTilde γ = σ_n2`. -/
theorem dlSinr_eq_iff_vecMul_sinrPowerMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (w wTilde : Fin K → Fin M → ℂ) (p γ : Fin K → ℝ) (σ_n2 : ℝ)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hw : ∀ k : Fin K, w k = (Real.sqrt (p k) : ℂ) • wTilde k)
    {j : Fin K} (hγ : 0 < γ j) (hσ : 0 < σ_n2) :
    dlSinr h w σ_n2 j = γ j ↔ (p ᵥ* sinrPowerMatrix h wTilde γ) j = σ_n2 := by
  have hden_pos : 0 < (∑ i ∈ Finset.univ.erase j, ‖star (h j) ⬝ᵥ w i‖ ^ 2) + σ_n2 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  have hvecMul :
      (p ᵥ* sinrPowerMatrix h wTilde γ) j =
        (γ j)⁻¹ * ‖star (h j) ⬝ᵥ w j‖ ^ 2 -
          ∑ i ∈ Finset.univ.erase j, ‖star (h j) ⬝ᵥ w i‖ ^ 2 := by
    rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      sinrPowerMatrix_apply_eq, hw j, norm_sq_dotProduct_sqrt_smul _ _ (hp j), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [sinrPowerMatrix_apply_ne _ _ _ hij, hw i, norm_sq_dotProduct_sqrt_smul _ _ (hp i)]
      ring
  rw [dlSinr_def, hvecMul, div_eq_iff hden_pos.ne']
  constructor
  · intro hEq
    have hinv : (γ j)⁻¹ * ‖star (h j) ⬝ᵥ w j‖ ^ 2 =
        (∑ i ∈ Finset.univ.erase j, ‖star (h j) ⬝ᵥ w i‖ ^ 2) + σ_n2 := by
      rw [hEq]
      field_simp [hγ.ne']
    linarith
  · intro hEq
    have hinv : ‖star (h j) ⬝ᵥ w j‖ ^ 2 =
        γ j * ((∑ i ∈ Finset.univ.erase j, ‖star (h j) ⬝ᵥ w i‖ ^ 2) + σ_n2) := by
      have h1 : (γ j)⁻¹ * ‖star (h j) ⬝ᵥ w j‖ ^ 2 =
          (∑ i ∈ Finset.univ.erase j, ‖star (h j) ⬝ᵥ w i‖ ^ 2) + σ_n2 := by linarith
      calc
        ‖star (h j) ⬝ᵥ w j‖ ^ 2 = γ j * ((γ j)⁻¹ * ‖star (h j) ⬝ᵥ w j‖ ^ 2) := by
          field_simp [hγ.ne']
        _ = _ := by rw [h1]
    exact hinv

/-- Under invertible `M := sinrPowerMatrix h wTilde γ`, all users meet their SINR targets with
equality if and only if `p = (fun _ ↦ σ_n2) ᵥ* M⁻¹`. -/
theorem forall_dlSinr_eq_iff_eq_vecMul_inv {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (w wTilde : Fin K → Fin M → ℂ) (p γ : Fin K → ℝ) (σ_n2 : ℝ)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hw : ∀ k : Fin K, w k = (Real.sqrt (p k) : ℂ) • wTilde k)
    (hγ : ∀ j : Fin K, 0 < γ j) (hσ : 0 < σ_n2)
    (hunit : IsUnit (sinrPowerMatrix h wTilde γ)) :
    (∀ j : Fin K, dlSinr h w σ_n2 j = γ j) ↔
      p = (fun _ ↦ σ_n2) ᵥ* (sinrPowerMatrix h wTilde γ)⁻¹ := by
  let S := sinrPowerMatrix h wTilde γ
  obtain ⟨u, hu⟩ := hunit
  have hSR : S * (↑u⁻¹ : Matrix (Fin K) (Fin K) ℝ) = 1 := by
    simpa [hu] using u.mul_inv
  have hSL : (↑u⁻¹ : Matrix (Fin K) (Fin K) ℝ) * S = 1 := by
    simpa [hu] using u.inv_mul
  have hinv_eq : S⁻¹ = (↑u⁻¹ : Matrix (Fin K) (Fin K) ℝ) := Matrix.inv_eq_right_inv hSR
  have hmul_inv : S * S⁻¹ = 1 := by rw [hinv_eq, hSR]
  have hinv_mul : S⁻¹ * S = 1 := by rw [hinv_eq, hSL]
  have h1 : (∀ j : Fin K, dlSinr h w σ_n2 j = γ j) ↔ p ᵥ* S = fun _ ↦ σ_n2 := by
    simp_rw [dlSinr_eq_iff_vecMul_sinrPowerMatrix h w wTilde p γ σ_n2 hp hw (hγ _) hσ]
    exact ⟨fun hx ↦ funext hx, fun hx j ↦ congrFun hx j⟩
  rw [h1]
  constructor
  · intro hpS
    calc
      p = p ᵥ* (1 : Matrix (Fin K) (Fin K) ℝ) := by simp
      _ = p ᵥ* (S * S⁻¹) := by rw [hmul_inv]
      _ = (p ᵥ* S) ᵥ* S⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = (fun _ ↦ σ_n2) ᵥ* S⁻¹ := by rw [hpS]
  · intro hpInv
    calc
      p ᵥ* S = ((fun _ ↦ σ_n2) ᵥ* S⁻¹) ᵥ* S := by rw [hpInv]
      _ = (fun _ ↦ σ_n2) ᵥ* (S⁻¹ * S) := by rw [Matrix.vecMul_vecMul]
      _ = (fun _ ↦ σ_n2) ᵥ* 1 := by rw [hinv_mul]
      _ = fun _ ↦ σ_n2 := by simp [Matrix.vecMul_one]

/-! ### 4. Single-User Channel Estimation MSEs and Ergodic Achievable Rate -/

/-- Ergodic achievable rate in bits per second per Hertz given coherence time `τ_co`, training
overhead `τ`, transmit power `P`, noise variance `σ2`, and expected effective channel gain. -/
noncomputable def ergodicAchievableRate (τ_co τ P σ2 avgChannelGain : ℝ) : ℝ :=
  ((τ_co - τ) / τ_co) * Real.logb 2 (1 + P * avgChannelGain / σ2)

/-- Definitional unfolding of `ergodicAchievableRate`. -/
theorem ergodicAchievableRate_def (τ_co τ P σ2 avgChannelGain : ℝ) :
    ergodicAchievableRate τ_co τ P σ2 avgChannelGain =
      ((τ_co - τ) / τ_co) * Real.logb 2 (1 + P * avgChannelGain / σ2) := by
  rfl

/-- Direct-link estimation error of the ON/OFF channel estimator. -/
noncomputable def onOffDirectEstErr {N : ℕ} (α : ℝ) (z : Fin (N + 1) → ℂ) : ℂ :=
  ((Real.sqrt α : ℂ)⁻¹) * z 0

/-- Definitional unfolding of `onOffDirectEstErr`. -/
theorem onOffDirectEstErr_def {N : ℕ} (α : ℝ) (z : Fin (N + 1) → ℂ) :
    onOffDirectEstErr α z = ((Real.sqrt α : ℂ)⁻¹) * z 0 := by
  rfl

/-- Reflected-link estimation error of the ON/OFF channel estimator at element `n`. -/
noncomputable def onOffReflectedEstErr {N : ℕ} (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) :
    ℂ :=
  ((Real.sqrt α : ℂ)⁻¹) * (z n.succ - z 0)

/-- Definitional unfolding of `onOffReflectedEstErr`. -/
theorem onOffReflectedEstErr_def {N : ℕ} (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) :
    onOffReflectedEstErr α z n = ((Real.sqrt α : ℂ)⁻¹) * (z n.succ - z 0) := by
  rfl

/-- Entrywise evaluation of `onOffReflectedEstErr`. -/
@[simp, grind =]
theorem onOffReflectedEstErr_apply {N : ℕ} (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) :
    onOffReflectedEstErr α z n = ((Real.sqrt α : ℂ)⁻¹) * (z n.succ - z 0) := by
  rfl

/-- Reflected-link estimation error of a three-phase estimator using an arbitrary `N × N`
phase matrix `U`. -/
noncomputable def unitaryThreePhaseReflectedEstErr {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) : ℂ :=
  (((N : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) * ∑ t : Fin N, Uᴴ n t * (z t.succ - z 0)

/-- Definitional unfolding of `unitaryThreePhaseReflectedEstErr`. -/
theorem unitaryThreePhaseReflectedEstErr_def {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (α : ℝ)
    (z : Fin (N + 1) → ℂ) (n : Fin N) :
    unitaryThreePhaseReflectedEstErr U α z n =
      (((N : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) * ∑ t : Fin N, Uᴴ n t * (z t.succ - z 0) := by
  rfl

/-- Entrywise evaluation of `unitaryThreePhaseReflectedEstErr`. -/
@[simp, grind =]
theorem unitaryThreePhaseReflectedEstErr_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (α : ℝ)
    (z : Fin (N + 1) → ℂ) (n : Fin N) :
    unitaryThreePhaseReflectedEstErr U α z n =
      (((N : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) * ∑ t : Fin N, Uᴴ n t * (z t.succ - z 0) := by
  rfl

/-- Reflected-link estimation error of the DFT-based three-phase estimator at element `n`. -/
noncomputable def threePhaseReflectedEstErr (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ)
    (n : Fin N) : ℂ :=
  unitaryThreePhaseReflectedEstErr (Matrix.unnormalizedDftMatrix N) α z n

/-- Definitional unfolding of `threePhaseReflectedEstErr`. -/
theorem threePhaseReflectedEstErr_def (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) :
    threePhaseReflectedEstErr N α z n =
      unitaryThreePhaseReflectedEstErr (Matrix.unnormalizedDftMatrix N) α z n := by
  rfl

/-- Entrywise evaluation of `threePhaseReflectedEstErr`. -/
@[simp, grind =]
theorem threePhaseReflectedEstErr_apply (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ) (n : Fin N) :
    threePhaseReflectedEstErr N α z n =
      (((N : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) *
        ∑ t : Fin N, (Matrix.unnormalizedDftMatrix N)ᴴ n t * (z t.succ - z 0) := by
  rfl

/-- Joint channel estimation error of the DFT-based estimator across direct (`i = 0`) and
reflected (`i = n.succ`) components. -/
noncomputable def dftEstErr (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ) (i : Fin (N + 1)) : ℂ :=
  ((((N + 1 : ℕ) : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) *
    ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *ᵥ z) i

/-- Definitional unfolding of `dftEstErr`. -/
theorem dftEstErr_def (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    dftEstErr N α z i =
      ((((N + 1 : ℕ) : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) *
        ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *ᵥ z) i := by
  rfl

/-- Entrywise evaluation of `dftEstErr`. -/
@[simp, grind =]
theorem dftEstErr_apply (N : ℕ) (α : ℝ) (z : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    dftEstErr N α z i =
      ((((N + 1 : ℕ) : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ) *
        ((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *ᵥ z) i := by
  rfl

private lemma integral_norm_sq_mulVec_whiteNoise {m d : ℕ} (L : Matrix (Fin m) (Fin d) ℂ)
    {σ_z2 : ℝ} (hσ : 0 ≤ σ_z2) (i : Fin m) :
    ∫ z : Fin d → ℂ, ‖(L *ᵥ z) i‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin d → ℂ) ((σ_z2 : ℂ) • 1) =
      σ_z2 * ∑ j : Fin d, ‖L i j‖ ^ 2 := by
  let C : Matrix (Fin d) (Fin d) ℂ := (σ_z2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hC : C.PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ)
  have hCL : (L * C * Lᴴ).PosSemidef := hC.mul_mul_conjTranspose_same L
  have hmap :
      (properComplexGaussianMeasure (0 : Fin d → ℂ) C).map (fun z ↦ L *ᵥ z + 0) =
        properComplexGaussianMeasure (0 : Fin m → ℂ) (L * C * Lᴴ) := by
    simpa [Matrix.mulVec_zero, add_zero] using
      TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ) hC L 0
  have hcontL : Continuous (fun z : Fin d → ℂ ↦ L *ᵥ z + 0) := by
    rw [continuous_pi_iff]
    intro r
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    fun_prop
  have hcontNorm : Continuous (fun w : Fin m → ℂ ↦ ‖w i - 0‖ ^ 2) := by
    fun_prop
  have hint :
      ∫ z : Fin d → ℂ, ‖(L *ᵥ z) i‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin d → ℂ) C =
        ((L * C * Lᴴ) i i).re := by
    calc
      ∫ z : Fin d → ℂ, ‖(L *ᵥ z) i‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin d → ℂ) C
        = ∫ z : Fin d → ℂ, ‖(L *ᵥ z + 0) i - 0‖ ^ 2
            ∂properComplexGaussianMeasure (0 : Fin d → ℂ) C := by
          simp
      _ = ∫ w : Fin m → ℂ, ‖w i - 0‖ ^ 2
            ∂((properComplexGaussianMeasure (0 : Fin d → ℂ) C).map (fun z ↦ L *ᵥ z + 0)) := by
          rw [integral_map hcontL.measurable.aemeasurable hcontNorm.aestronglyMeasurable]
      _ = ((L * C * Lᴴ) i i).re := by
          rw [hmap]
          exact TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hCL i
  rw [hint]
  have hdiag : (L * C * Lᴴ) i i = (σ_z2 : ℂ) * ∑ j : Fin d, ((‖L i j‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (L * C * Lᴴ) i i = ((σ_z2 : ℂ) • (L * Lᴴ)) i i := by
        simp only [C, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (σ_z2 : ℂ) * ∑ j : Fin d, ((‖L i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
  rw [hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- Mean squared error of the ON/OFF direct-link channel estimator equals `σ_z^2 / α`. -/
theorem mse_onOff_direct {N : ℕ} {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) :
    ∫ z : Fin (N + 1) → ℂ, ‖onOffDirectEstErr α z‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      σ_z2 / α := by
  let L : Matrix (Fin 1) (Fin (N + 1)) ℂ :=
    Matrix.of fun _ j ↦ if j = 0 then ((Real.sqrt α : ℂ)⁻¹) else 0
  have hL : ∀ z : Fin (N + 1) → ℂ, (L *ᵥ z) 0 = onOffDirectEstErr α z := fun z ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, onOffDirectEstErr_def]
    simp [L]
  simp_rw [← hL, integral_norm_sq_mulVec_whiteNoise L hσ 0, Fin.sum_univ_succ]
  simp only [L, Matrix.of_apply, ↓reduceIte, Fin.succ_ne_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg α), inv_pow,
    Real.sq_sqrt hα.le, div_eq_mul_inv]

/-- Mean squared error of the ON/OFF reflected-link channel estimator equals `2 * σ_z^2 / α`. -/
theorem mse_onOff_reflected {N : ℕ} {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) (n : Fin N) :
    ∫ z : Fin (N + 1) → ℂ, ‖onOffReflectedEstErr α z n‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      2 * σ_z2 / α := by
  let L : Matrix (Fin 1) (Fin (N + 1)) ℂ :=
    Matrix.of fun _ j ↦
      if j = n.succ then ((Real.sqrt α : ℂ)⁻¹)
      else if j = 0 then -((Real.sqrt α : ℂ)⁻¹) else 0
  have h0ne : (0 : Fin (N + 1)) ≠ n.succ := (Fin.succ_ne_zero n).symm
  have hL : ∀ z : Fin (N + 1) → ℂ, (L *ᵥ z) 0 = onOffReflectedEstErr α z n := fun z ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, onOffReflectedEstErr_def]
    have hsum :
        (∑ x : Fin N, L 0 x.succ * z x.succ) = (Real.sqrt α : ℂ)⁻¹ * z n.succ := by
      rw [Finset.sum_eq_single n]
      · simp [L]
      · intro b _ hb
        have hne : b.succ ≠ n.succ := fun h ↦ hb (Fin.succ_injective _ h)
        simp [L, hne, Fin.succ_ne_zero b]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    rw [hsum]
    simp only [L, Matrix.of_apply, h0ne, ↓reduceIte]
    ring
  have hnorm_sum : (∑ j : Fin (N + 1), ‖L 0 j‖ ^ 2) = 2 * α⁻¹ := by
    rw [Fin.sum_univ_succ]
    have htail : (∑ x : Fin N, ‖L 0 x.succ‖ ^ 2) = α⁻¹ := by
      rw [Finset.sum_eq_single n]
      · simp [L, Real.sq_sqrt hα.le]
      · intro b _ hb
        have hne : b.succ ≠ n.succ := fun h ↦ hb (Fin.succ_injective _ h)
        simp [L, hne, Fin.succ_ne_zero b]
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    have hhead : ‖L 0 0‖ ^ 2 = α⁻¹ := by
      simp [L, h0ne, Real.sq_sqrt hα.le]
    rw [hhead, htail]
    ring
  simp_rw [← hL, integral_norm_sq_mulVec_whiteNoise L hσ 0, hnorm_sum]
  ring

/-- General elementwise MSE identity for the three-phase reflected-link estimator with phase
matrix `U`. -/
theorem mse_unitaryThreePhase_general {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) (n : Fin N) :
    ∫ z : Fin (N + 1) → ℂ, ‖unitaryThreePhaseReflectedEstErr U α z n‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      ((σ_z2 / α) / ((N : ℝ) ^ 2)) * (‖∑ t : Fin N, Uᴴ n t‖ ^ 2 + ((Uᴴ * U) n n).re) := by
  let c : ℂ := (((N : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ)
  let L : Matrix (Fin N) (Fin (N + 1)) ℂ :=
    Matrix.of fun r j ↦ Fin.cases (-c * ∑ t : Fin N, Uᴴ r t) (fun t ↦ c * Uᴴ r t) j
  have hL : ∀ z : Fin (N + 1) → ℂ, (L *ᵥ z) n = unitaryThreePhaseReflectedEstErr U α z n :=
    fun z ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, unitaryThreePhaseReflectedEstErr_def]
    simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    change (-c * ∑ t : Fin N, Uᴴ n t) * z 0 + ∑ t : Fin N, c * Uᴴ n t * z t.succ =
      c * ∑ t : Fin N, Uᴴ n t * (z t.succ - z 0)
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    have hswap : (∑ x : Fin N, c * Uᴴ n x * z 0) = ∑ x : Fin N, c * (z 0 * Uᴴ n x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap2 : (∑ x : Fin N, c * (Uᴴ n x * z 0)) = ∑ x : Fin N, c * (z 0 * Uᴴ n x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap3 : (∑ t : Fin N, c * Uᴴ n t * z t.succ) = ∑ t : Fin N, c * (Uᴴ n t * z t.succ) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hswap, hswap2, hswap3]
    abel
  have hnorm_c : ‖c‖ ^ 2 = ((N : ℝ) ^ 2 * α)⁻¹ := by
    have hpos : 0 ≤ (N : ℝ) * Real.sqrt α := mul_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg α)
    simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos, inv_pow, mul_pow,
      Real.sq_sqrt hα.le]
  have hU_diag : ((Uᴴ * U) n n).re = ∑ t : Fin N, ‖Uᴴ n t‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.conjTranspose_apply, norm_star, mul_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum :
      (∑ j : Fin (N + 1), ‖L n j‖ ^ 2) =
        ((N : ℝ) ^ 2 * α)⁻¹ * (‖∑ t : Fin N, Uᴴ n t‖ ^ 2 + ((Uᴴ * U) n n).re) := by
    rw [Fin.sum_univ_succ, hU_diag]
    simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, neg_mul, norm_neg, norm_mul,
      mul_pow, hnorm_c, ← Finset.mul_sum, ← mul_add]
  simp_rw [← hL, integral_norm_sq_mulVec_whiteNoise L hσ n, hsum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0, hα.ne']

/-- Elementwise MSE at the DC index `n = 0` for the DFT-based three-phase estimator equals
`(1 + 1 / N) * (σ_z^2 / α)`. -/
theorem mse_threePhase_dft_zero {N : ℕ} (hN : 1 ≤ N) {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) :
    ∫ z : Fin (N + 1) → ℂ, ‖threePhaseReflectedEstErr N α z ⟨0, hN⟩‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      (1 + 1 / (N : ℝ)) * (σ_z2 / α) := by
  simp_rw [threePhaseReflectedEstErr_def]
  rw [mse_unitaryThreePhase_general hN (Matrix.unnormalizedDftMatrix N) hα hσ ⟨0, hN⟩]
  have hsum : ∑ t : Fin N, (Matrix.unnormalizedDftMatrix N)ᴴ ⟨0, hN⟩ t = (N : ℂ) := by
    simp [Matrix.conjTranspose_apply, Matrix.unnormalizedDftMatrix_apply]
  have hdiag :
      (((Matrix.unnormalizedDftMatrix N)ᴴ * Matrix.unnormalizedDftMatrix N) ⟨0, hN⟩ ⟨0, hN⟩).re =
        (N : ℝ) := by
    rw [Matrix.conjTranspose_unnormalizedDftMatrix_mul hN, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.natCast_re]
  rw [hsum, hdiag, Complex.norm_natCast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- For `2 ≤ N`, `0 < α`, and `0 < σ_z2`, the DC-index MSE `(1 + 1 / N) * (σ_z^2 / α)` of the
DFT-based three-phase estimator strictly exceeds the uniform `2 * (σ_z^2 / α) / N` formula. -/
theorem mse_threePhase_dft_zero_ne {N : ℕ} (hN : 2 ≤ N) {α σ_z2 : ℝ} (hα : 0 < α)
    (hσ : 0 < σ_z2) :
    ∫ z : Fin (N + 1) → ℂ, ‖threePhaseReflectedEstErr N α z ⟨0, by omega⟩‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) ≠
      2 * (σ_z2 / α) / (N : ℝ) := by
  rw [mse_threePhase_dft_zero (by omega : 1 ≤ N) hα hσ.le]
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hσ2 : 0 < σ_z2 / α := div_pos hσ hα
  intro heq
  have h1 : (1 + 1 / (N : ℝ)) * (σ_z2 / α) = (2 / (N : ℝ)) * (σ_z2 / α) := by
    linarith [show 2 * (σ_z2 / α) / (N : ℝ) = (2 / (N : ℝ)) * (σ_z2 / α) by ring]
  have h2 : 1 + 1 / (N : ℝ) = 2 / (N : ℝ) := mul_right_cancel₀ hσ2.ne' h1
  have h3 : (N : ℝ) + 1 = 2 := by
    have := congrArg (· * (N : ℝ)) h2
    field_simp [hNpos.ne'] at this
    linarith
  linarith

/-- Elementwise MSE at every non-DC index `n ≠ 0` for the DFT-based three-phase estimator equals
`(1 / N) * (σ_z^2 / α)`. -/
theorem mse_threePhase_dft_ne_zero {N : ℕ} (hN : 1 ≤ N) {α σ_z2 : ℝ} (hα : 0 < α)
    (hσ : 0 ≤ σ_z2) {n : Fin N} (hn : n ≠ ⟨0, hN⟩) :
    ∫ z : Fin (N + 1) → ℂ, ‖threePhaseReflectedEstErr N α z n‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      (1 / (N : ℝ)) * (σ_z2 / α) := by
  simp_rw [threePhaseReflectedEstErr_def]
  rw [mse_unitaryThreePhase_general hN (Matrix.unnormalizedDftMatrix N) hα hσ n]
  have hsum : ∑ t : Fin N, (Matrix.unnormalizedDftMatrix N)ᴴ n t = 0 := by
    have h0 : ∀ t : Fin N, Matrix.unnormalizedDftMatrix N t ⟨0, hN⟩ = 1 := fun t ↦ by
      simp [Matrix.unnormalizedDftMatrix_apply]
    calc
      ∑ t : Fin N, (Matrix.unnormalizedDftMatrix N)ᴴ n t
        = ∑ t : Fin N, (Matrix.unnormalizedDftMatrix N)ᴴ n t *
            Matrix.unnormalizedDftMatrix N t ⟨0, hN⟩ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [h0 t, mul_one]
      _ = ((Matrix.unnormalizedDftMatrix N)ᴴ * Matrix.unnormalizedDftMatrix N) n ⟨0, hN⟩ := by
          rw [← Matrix.mul_apply]
      _ = 0 := by
          rw [Matrix.conjTranspose_unnormalizedDftMatrix_mul hN, Matrix.smul_apply,
            Matrix.one_apply_ne hn, smul_zero]
  have hdiag :
      (((Matrix.unnormalizedDftMatrix N)ᴴ * Matrix.unnormalizedDftMatrix N) n n).re =
        (N : ℝ) := by
    rw [Matrix.conjTranspose_unnormalizedDftMatrix_mul hN, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.natCast_re]
  rw [hsum, hdiag, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Average MSE across all `N` reflected elements for the DFT-based three-phase estimator equals
`2 * (σ_z^2 / α) / N`. -/
theorem mse_threePhase_dft_avg {N : ℕ} (hN : 1 ≤ N) {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) :
    (N : ℝ)⁻¹ *
        ∑ n : Fin N,
          ∫ z : Fin (N + 1) → ℂ, ‖threePhaseReflectedEstErr N α z n‖ ^ 2
            ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      2 * (σ_z2 / α) / (N : ℝ) := by
  let n0 : Fin N := ⟨0, hN⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n0),
    mse_threePhase_dft_zero hN hα hσ]
  have htail :
      (∑ n ∈ Finset.univ.erase n0,
        ∫ z : Fin (N + 1) → ℂ, ‖threePhaseReflectedEstErr N α z n‖ ^ 2
          ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1)) =
        ((N - 1 : ℕ) : ℝ) * ((1 / (N : ℝ)) * (σ_z2 / α)) := by
    rw [Finset.sum_congr rfl fun n hn ↦
        mse_threePhase_dft_ne_zero hN hα hσ (Finset.mem_erase.mp hn).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ n0), Finset.card_fin,
      nsmul_eq_mul]
  rw [htail]
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hNcast]
  field_simp [hN0]
  ring

/-- Constant elementwise MSE `2 * (σ_z^2 / α) / N` holds for any unitary-up-to-scale phase
matrix `U` whose conjugate-transpose row sums all have squared modulus `N`. -/
theorem mse_threePhase_unitary_constRowSum {N : ℕ} (hN : 1 ≤ N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hUU : U * Uᴴ = (N : ℂ) • 1) (hrow : ∀ n : Fin N, ‖∑ t : Fin N, Uᴴ n t‖ ^ 2 = (N : ℝ))
    {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) (n : Fin N) :
    ∫ z : Fin (N + 1) → ℂ, ‖unitaryThreePhaseReflectedEstErr U α z n‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      2 * (σ_z2 / α) / (N : ℝ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hright : U * ((N : ℂ)⁻¹ • Uᴴ) = 1 := by
    rw [Matrix.mul_smul, hUU, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hleft : ((N : ℂ)⁻¹ • Uᴴ) * U = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp hright
  have hUHU : Uᴴ * U = (N : ℂ) • 1 := by
    calc
      Uᴴ * U = (N : ℂ) • (((N : ℂ)⁻¹ • Uᴴ) * U) := by
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hN0, one_smul]
      _ = (N : ℂ) • 1 := by rw [hleft]
  rw [mse_unitaryThreePhase_general hN U hα hσ n, hrow n, hUHU, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.natCast_re]
  field_simp [hN0_real]
  ring

/-- Joint satisfiability witness of the constant-row-sum unitary three-phase condition for `N = 1`.
-/
theorem exists_unitary_constRowSum_finOne :
    ∃ U : Matrix (Fin 1) (Fin 1) ℂ,
      U * Uᴴ = (1 : ℂ) • 1 ∧ ∀ n : Fin 1, ‖∑ t : Fin 1, Uᴴ n t‖ ^ 2 = (1 : ℝ) :=
  ⟨1, by simp, fun n ↦ by fin_cases n; simp⟩

/-- Joint satisfiability witness of the constant-row-sum unitary three-phase condition for `N = 2`.
-/
theorem exists_unitary_constRowSum_finTwo :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U * Uᴴ = (2 : ℂ) • 1 ∧ ∀ n : Fin 2, ‖∑ t : Fin 2, Uᴴ n t‖ ^ 2 = (2 : ℝ) := by
  refine ⟨!![1, 1; Complex.I, -Complex.I], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply] <;> ring_nf
  · intro n
    fin_cases n <;>
      · rw [← Complex.normSq_eq_norm_sq]
        simp [Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.normSq_apply]
        norm_num

/-- Mean squared error of the DFT-based channel estimator equals `(σ_z^2 / α) / (N + 1)` on every
component (both direct `i = 0` and reflected `i = n.succ`). -/
theorem mse_dft_all (N : ℕ) {α σ_z2 : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ_z2) (i : Fin (N + 1)) :
    ∫ z : Fin (N + 1) → ℂ, ‖dftEstErr N α z i‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin (N + 1) → ℂ) ((σ_z2 : ℂ) • 1) =
      (σ_z2 / α) / ((N + 1 : ℕ) : ℝ) := by
  let c : ℂ := ((((N + 1 : ℕ) : ℝ) * Real.sqrt α : ℝ)⁻¹ : ℂ)
  let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := c • (Matrix.unnormalizedDftMatrix (N + 1))ᴴ
  have hL : ∀ z : Fin (N + 1) → ℂ, (L *ᵥ z) i = dftEstErr N α z i := fun z ↦ by
    dsimp only [L]
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, dftEstErr_def]
  have hnorm_c : ‖c‖ ^ 2 = (((N + 1 : ℕ) : ℝ) ^ 2 * α)⁻¹ := by
    have hpos : 0 ≤ ((N + 1 : ℕ) : ℝ) * Real.sqrt α :=
      mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos, inv_pow, mul_pow,
      Real.sq_sqrt hα.le]
  have hdiag :
      (((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
          Matrix.unnormalizedDftMatrix (N + 1)) i i).re = ((N + 1 : ℕ) : ℝ) := by
    rw [Matrix.conjTranspose_unnormalizedDftMatrix_mul (Nat.succ_pos N), Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.natCast_re]
  have hsum :
      (∑ j : Fin (N + 1), ‖L i j‖ ^ 2) = (((N + 1 : ℕ) : ℝ) * α)⁻¹ := by
    have hF :
        ∑ j : Fin (N + 1), ‖(Matrix.unnormalizedDftMatrix (N + 1))ᴴ i j‖ ^ 2 =
          ((N + 1 : ℕ) : ℝ) := by
      have hre :
          (∑ j : Fin (N + 1), ‖(Matrix.unnormalizedDftMatrix (N + 1))ᴴ i j‖ ^ 2) =
            (((Matrix.unnormalizedDftMatrix (N + 1))ᴴ *
              Matrix.unnormalizedDftMatrix (N + 1)) i i).re := by
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.conjTranspose_apply, norm_star, mul_comm, RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre, hdiag]
    calc
      ∑ j : Fin (N + 1), ‖L i j‖ ^ 2
        = ∑ j : Fin (N + 1), ‖c‖ ^ 2 * ‖(Matrix.unnormalizedDftMatrix (N + 1))ᴴ i j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [L, mul_pow]
      _ = ‖c‖ ^ 2 * ∑ j : Fin (N + 1), ‖(Matrix.unnormalizedDftMatrix (N + 1))ᴴ i j‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (((N + 1 : ℕ) : ℝ) * α)⁻¹ := by
          rw [hnorm_c, hF]
          have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hN0, hα.ne']
  simp_rw [← hL, integral_norm_sq_mulVec_whiteNoise L hσ i, hsum]
  ring

end Papers.arxiv_2105_14484
