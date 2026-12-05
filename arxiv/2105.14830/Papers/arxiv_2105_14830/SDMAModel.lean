module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, H. Vincent Poor, "Advantages
   of NOMA for Multi-User BackCom Networks", arXiv:2105.14830 (v1),
   https://arxiv.org/abs/2105.14830. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# SDMA Backscatter-Assisted NOMA System Model and Sum-Capacity Analysis

This module formalizes Sections 2, 3.1, and 5 (analytical monotonicity) of Zhiguo Ding and
H. Vincent Poor, *"Advantages of NOMA for Multi-User BackCom Networks"* (`arXiv:2105.14830v1`),
under standard Lean axioms.

In a full-duplex SDMA-based ambient backscatter communication (BackCom) network, an $N$-antenna
full-duplex base station serves $K$ single-antenna legacy downlink users via spatial beamforming
vectors $\mathbf{w}_k$ while simultaneously receiving uplink reflections from $M$ single-antenna
BackCom devices with reflection coefficients $\eta_m \in [0, 1]$.

## Main declarations

- **System model (`SDMABackComSystem`)**: `SDMABackComSystem`, `beamformerMatrix`,
  `broadcastSignal`, `downlinkRxSignal`, `downlinkInterference`,
  `integral_normSq_downlinkInterference`, `downlinkInterferencePower`, `downlinkSINR`,
  `downlinkRate`.
- **Uplink MAC & noise pre-whitening**: `uplinkBSObservation`, `noiseSICovariance`,
  `posDef_noiseSICovariance`, `preWhiteningMatrix`, `whitenedChannelVec`,
  `whitenedChannelMatrix`, `powerAllocDiag`, `preWhitening_uplinkBSObservation_eq`,
  `preWhiteningMatrix_mul_noiseSICovariance_mul_conjTranspose`.
- **SIC sum capacity, MMSE/SIC detector & order invariance**: `macCovTerm`,
  `macInterferenceNoiseCov`, `posDef_macInterferenceNoiseCov`, `macEffectiveSignalVec`,
  `macSICDetector`, `macSICDetectorSINR`, `macDeviceRate`,
  `macDeviceRate_eq_logb_one_add_detector_sinr`, `macDeviceRate_last`, `macDeviceRatePerm`,
  `macSumCapacity`, `sum_macDeviceRate_eq_macSumCapacity`,
  `sum_macDeviceRatePerm_eq_macSumCapacity`, `macSumCapacity_eq_logb_det_re_one_add_mul`.
- **Throughput maximization (Problem P1), Remark 1 & OMA comparison**: `sdmaFeasibleSet`,
  `downlinkRate_ge_iff_interference_le`, `convex_sdmaFeasibleSet`, `isCompact_sdmaFeasibleSet`,
  `concaveOn_macSumCapacity`, `exists_isMaxOn_macSumCapacity`,
  `zero_mem_sdmaFeasibleSet_of_nonneg`, `omaSumRate`, `omaSumRate_eq_sum_logb_one_add_normSq`,
  `omaSumRate_le_macSumCapacity`.
- **Section 5 analytical monotonicity**: `withSIFactor`, `macSumCapacity_mono_reflection`,
  `macSumCapacity_anti_siFactor`.

## Source correspondence

- **Section 2 (System Model)**:
  - Broadcast signal $\mathbf{s}_0$: `SDMABackComSystem.broadcastSignal`.
  - Downlink received signal $y_k$, eq. (1): `SDMABackComSystem.downlinkRxSignal`.
  - Backscatter interference $I$ and power $\mathcal{E}_{x_k, s_m}\{I I^*\}$:
    `SDMABackComSystem.downlinkInterference`,
    `SDMABackComSystem.integral_normSq_downlinkInterference`,
    `SDMABackComSystem.downlinkInterferencePower`.
  - Downlink rate $R_k^{\mathrm{D}}$: `SDMABackComSystem.downlinkSINR`,
    `SDMABackComSystem.downlinkRate`.
  - Base-station observation $\mathbf{y}_{\mathrm{BS}}$, eq. (2):
    `SDMABackComSystem.uplinkBSObservation`.
- **Section 3.1 (Approach I - A Sum-Capacity Approaching Design)**:
  - Noise-plus-SI covariance $\sigma^2 \mathbf{I}_N + \alpha P_0 \mathbf{C}_{\mathrm{SI}}$ and
    pre-whitening filter: `SDMABackComSystem.noiseSICovariance`,
    `SDMABackComSystem.posDef_noiseSICovariance`, `SDMABackComSystem.preWhiteningMatrix`,
    `SDMABackComSystem.preWhiteningMatrix_mul_noiseSICovariance_mul_conjTranspose`.
  - Pre-whitened model $\tilde{\mathbf{y}}_{\mathrm{BS}} = \tilde{\mathbf{H}}\mathbf{D}\mathbf{s}
    + \tilde{\mathbf{n}}_{\mathrm{BS}}$, eq. (3): `SDMABackComSystem.whitenedChannelVec`,
    `SDMABackComSystem.whitenedChannelMatrix`, `SDMABackComSystem.powerAllocDiag`,
    `SDMABackComSystem.preWhitening_uplinkBSObservation_eq`.
  - Explicit MMSE/SIC detector, post-detection SINR, and final-stage rate:
    `SDMABackComSystem.macInterferenceNoiseCov`,
    `SDMABackComSystem.posDef_macInterferenceNoiseCov`,
    `SDMABackComSystem.macEffectiveSignalVec`, `SDMABackComSystem.macSICDetector`,
    `SDMABackComSystem.macSICDetectorSINR`,
    `SDMABackComSystem.macDeviceRate_eq_logb_one_add_detector_sinr`,
    `SDMABackComSystem.macDeviceRate_last`.
  - SIC rates $R_m^{\mathrm{MAC}}$, eq. (4), sum capacity $R_{\mathrm{sum}}^{\mathrm{MAC}}$,
    eq. (5), and decoding-order invariance: `SDMABackComSystem.macDeviceRate`,
    `SDMABackComSystem.macDeviceRatePerm`, `SDMABackComSystem.macSumCapacity`,
    `SDMABackComSystem.sum_macDeviceRate_eq_macSumCapacity`,
    `SDMABackComSystem.sum_macDeviceRatePerm_eq_macSumCapacity`,
    `SDMABackComSystem.macSumCapacity_eq_logb_det_re_one_add_mul`.
  - Problem (P1) (``), constraints `\eqref{1st:1}`--`\eqref{1st:2}`, and target-rate
    threshold equivalence: `SDMABackComSystem.sdmaFeasibleSet`,
    `SDMABackComSystem.downlinkRate_ge_iff_interference_le`.
  - Remark 1 (convexity, compactness, concavity, attainment):
    `SDMABackComSystem.convex_sdmaFeasibleSet`, `SDMABackComSystem.isCompact_sdmaFeasibleSet`,
    `SDMABackComSystem.concaveOn_macSumCapacity`,
    `SDMABackComSystem.exists_isMaxOn_macSumCapacity`,
    `SDMABackComSystem.zero_mem_sdmaFeasibleSet_of_nonneg`.
  - NOMA vs. OMA time-sharing dominance: `SDMABackComSystem.omaSumRate`,
    `SDMABackComSystem.omaSumRate_eq_sum_logb_one_add_normSq`,
    `SDMABackComSystem.omaSumRate_le_macSumCapacity`.
- **Section 5 (Analytical Monotonicity)**:
  - Monotonicity in reflection coefficients $\eta_m$ and antitonicity in self-interference
    factor $\alpha$: `SDMABackComSystem.withSIFactor`,
    `SDMABackComSystem.macSumCapacity_mono_reflection`,
    `SDMABackComSystem.macSumCapacity_anti_siFactor`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_14830

open scoped ComplexOrder Matrix

/-! ### System Model and Downlink Interference Analysis -/

/-- Full-duplex SDMA-based ambient BackCom network parameters: an `N`-antenna base station serving
`K` single-antenna legacy downlink users and `M` single-antenna uplink BackCom devices. -/
@[ext]
structure SDMABackComSystem where
  /-- Number of base-station antennas `N`. -/
  N : ℕ
  /-- Number of legacy downlink users `K`. -/
  K : ℕ
  /-- Number of uplink BackCom devices `M`. -/
  M : ℕ
  /-- Base-station transmit power `P₀ > 0`. -/
  power : ℝ
  /-- Receiver / base-station thermal noise variance `σ² > 0`. -/
  noiseVar : ℝ
  /-- Residual full-duplex self-interference factor `α ∈ [0, 1]`. -/
  siFactor : ℝ
  /-- Downlink spatial beamforming vectors `w_k ∈ ℂ^N` for `k : Fin K`. -/
  beamformer : Fin K → Fin N → ℂ
  /-- Base-station-to-user downlink channel vectors `g_k ∈ ℂ^N` for `k : Fin K`. -/
  dlChannel : Fin K → Fin N → ℂ
  /-- Base-station-to-device channel vectors `h_m ∈ ℂ^N` for `m : Fin M`. -/
  bdChannel : Fin M → Fin N → ℂ
  /-- Device-to-user backscatter channel gains `g_{m,k} ∈ ℂ` for `m : Fin M`, `k : Fin K`. -/
  bdUserGain : Fin M → Fin K → ℂ
  /-- Self-interference channel covariance matrix `C_{\mathrm{SI}} ∈ ℂ^{N × N}`. -/
  siCov : Matrix (Fin N) (Fin N) ℂ
  /-- Positivity of the base-station transmit power `P₀`. -/
  power_pos : 0 < power
  /-- Positivity of the noise variance `σ²`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Nonnegativity of the residual self-interference factor `α`. -/
  siFactor_nonneg : 0 ≤ siFactor
  /-- Upper bound `α ≤ 1` on the residual self-interference factor. -/
  siFactor_le_one : siFactor ≤ 1
  /-- Positive semidefiniteness of the self-interference covariance matrix `C_{\mathrm{SI}}`. -/
  siCov_posSemidef : siCov.PosSemidef

namespace SDMABackComSystem

/-- Downlink beamforming matrix `W = [w_1 ... w_K] : Matrix (Fin N) (Fin K) ℂ`, whose `k`-th
column is `sys.beamformer k`. -/
def beamformerMatrix (sys : SDMABackComSystem) : Matrix (Fin sys.N) (Fin sys.K) ℂ :=
  Matrix.of fun i k ↦ sys.beamformer k i

@[simp, grind =]
lemma beamformerMatrix_apply (sys : SDMABackComSystem) (i : Fin sys.N) (k : Fin sys.K) :
    sys.beamformerMatrix i k = sys.beamformer k i := rfl

@[simp]
lemma vecMul_beamformerMatrix_apply (sys : SDMABackComSystem) (v : Fin sys.N → ℂ)
    (k : Fin sys.K) :
    (v ᵥ* sys.beamformerMatrix) k = v ⬝ᵥ sys.beamformer k := rfl

/-- Base-station broadcast signal `s₀(x) = √P₀ ∑ k, x_k w_k`. -/
def broadcastSignal (sys : SDMABackComSystem) (x : Fin sys.K → ℂ) : Fin sys.N → ℂ :=
  ((Real.sqrt sys.power : ℝ) : ℂ) • ∑ k : Fin sys.K, x k • sys.beamformer k

@[simp, grind =]
lemma broadcastSignal_apply (sys : SDMABackComSystem) (x : Fin sys.K → ℂ) (i : Fin sys.N) :
    sys.broadcastSignal x i =
      ((Real.sqrt sys.power : ℝ) : ℂ) * ∑ k : Fin sys.K, x k * sys.beamformer k i := by
  simp [broadcastSignal, Finset.sum_apply]

lemma broadcastSignal_eq_mulVec (sys : SDMABackComSystem) (x : Fin sys.K → ℂ) :
    sys.broadcastSignal x = ((Real.sqrt sys.power : ℝ) : ℂ) • (sys.beamformerMatrix *ᵥ x) := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Backscatter interference term `I_k = ∑ m, √η_m g_{m,k} (h_m ⬝ᵥ s₀(x)) s_m` at user `k`. -/
def downlinkInterference (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (k : Fin sys.K) : ℂ :=
  ∑ m : Fin sys.M,
    ((Real.sqrt (η m) : ℝ) : ℂ) * sys.bdUserGain m k *
      (sys.bdChannel m ⬝ᵥ sys.broadcastSignal x) * s m

@[simp]
lemma downlinkInterference_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (k : Fin sys.K) :
    sys.downlinkInterference η x s k =
      ∑ m : Fin sys.M,
        ((Real.sqrt (η m) : ℝ) : ℂ) * sys.bdUserGain m k *
          (sys.bdChannel m ⬝ᵥ sys.broadcastSignal x) * s m := rfl

/-- Signal `y_k = g_k ⬝ᵥ s₀(x) + I_k + n_k` received by downlink user `k`. -/
def downlinkRxSignal (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (n : Fin sys.K → ℂ) (k : Fin sys.K) : ℂ :=
  sys.dlChannel k ⬝ᵥ sys.broadcastSignal x + sys.downlinkInterference η x s k + n k

@[simp]
lemma downlinkRxSignal_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (x : Fin sys.K → ℂ) (s : Fin sys.M → ℂ) (n : Fin sys.K → ℂ) (k : Fin sys.K) :
    sys.downlinkRxSignal η x s n k =
      sys.dlChannel k ⬝ᵥ sys.broadcastSignal x + sys.downlinkInterference η x s k + n k := rfl

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integrable_of_integral_normSq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {f : Ω → ℂ} (h : ∫ ω, ‖f ω‖ ^ 2 ∂P = 1) :
    MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  by_contra hnot
  rw [MeasureTheory.integral_undef hnot] at h
  exact one_ne_zero h.symm

private lemma integrable_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {u v : Ω → ℂ}
    (hu_meas : MeasureTheory.AEStronglyMeasurable u P)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v P)
    (hu_sq : MeasureTheory.Integrable (fun ω ↦ ‖u ω‖ ^ 2) P)
    (hv_sq : MeasureTheory.Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    MeasureTheory.Integrable (fun ω ↦ u ω * star (v ω)) P := by
  refine ((hu_sq.add hv_sq).div_const 2).mono' (hu_meas.mul hv_meas.star) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Pi.add_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integral_mul_star_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {u v : Ω → ℂ}
    (huv : ProbabilityTheory.IndepFun u v P)
    (hu_meas : MeasureTheory.AEStronglyMeasurable u P)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v P)
    (hu_mean : ∫ ω, u ω ∂P = 0) :
    ∫ ω, u ω * star (v ω) ∂P = 0 := by
  have huv' : ProbabilityTheory.IndepFun u (fun ω ↦ star (v ω)) P :=
    huv.comp measurable_id continuous_star.measurable
  rw [huv'.integral_fun_mul_eq_mul_integral hu_meas hv_meas.star]
  simp [hu_mean]

/-- **Downlink backscatter interference power identity**: for independent zero-mean unit-variance
complex BackCom symbols `s_1, ..., s_M` independent of the downlink symbol vector `x` (with
`𝔼[‖x_j‖²] = 1` and `𝔼[x_j * star (x_l)] = δ_{jl}`), the expected interference power at user `k`
equals `P₀ * ∑ m, η_m * ‖g_{m,k}‖² * ∑ j, ‖h_m ⬝ᵥ w_j‖²`. -/
theorem integral_normSq_downlinkInterference (sys : SDMABackComSystem)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m)
    {x : Ω → Fin sys.K → ℂ} {s : Ω → Fin sys.M → ℂ}
    (hx_meas : AEMeasurable x P) (hs_meas : AEMeasurable s P)
    (hs_indep : ProbabilityTheory.iIndepFun (fun m ω ↦ s ω m) P)
    (hsx_indep : ProbabilityTheory.IndepFun s x P)
    (hs_mean : ∀ m, ∫ ω, s ω m ∂P = 0)
    (hs_var : ∀ m, ∫ ω, ‖s ω m‖ ^ 2 ∂P = 1)
    (hx_norm : ∀ j, ∫ ω, ‖x ω j‖ ^ 2 ∂P = 1)
    (hx_orth : ∀ j l, j ≠ l → ∫ ω, x ω j * star (x ω l) ∂P = 0)
    (k : Fin sys.K) :
    ∫ ω, ‖sys.downlinkInterference η (x ω) (s ω) k‖ ^ 2 ∂P =
      sys.power * ∑ m : Fin sys.M,
        η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 := by
  have hx_j_meas : ∀ j : Fin sys.K, MeasureTheory.AEStronglyMeasurable (fun ω ↦ x ω j) P :=
    fun j ↦ ((measurable_pi_apply j).comp_aemeasurable hx_meas).aestronglyMeasurable
  have hs_m_meas : ∀ m : Fin sys.M, MeasureTheory.AEStronglyMeasurable (fun ω ↦ s ω m) P :=
    fun m ↦ ((measurable_pi_apply m).comp_aemeasurable hs_meas).aestronglyMeasurable
  have hx_sq : ∀ j : Fin sys.K, MeasureTheory.Integrable (fun ω ↦ ‖x ω j‖ ^ 2) P :=
    fun j ↦ integrable_of_integral_normSq_eq_one (hx_norm j)
  have hs_sq : ∀ m : Fin sys.M, MeasureTheory.Integrable (fun ω ↦ ‖s ω m‖ ^ 2) P :=
    fun m ↦ integrable_of_integral_normSq_eq_one (hs_var m)
  let c : Fin sys.M → Fin sys.K → ℂ := fun m j ↦
    ((Real.sqrt (η m) : ℝ) : ℂ) * sys.bdUserGain m k *
      ((Real.sqrt sys.power : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ sys.beamformer j)
  let zFun : Fin sys.M → (Fin sys.K → ℂ) → ℂ := fun m u ↦ ∑ j : Fin sys.K, c m j * u j
  have hz_eq : ∀ (m : Fin sys.M) (u : Fin sys.K → ℂ),
      ((Real.sqrt (η m) : ℝ) : ℂ) * sys.bdUserGain m k *
        (sys.bdChannel m ⬝ᵥ sys.broadcastSignal u) = zFun m u := by
    intro m u
    simp only [zFun, c, broadcastSignal, dotProduct_smul, dotProduct_sum, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hI_eq : ∀ ω, sys.downlinkInterference η (x ω) (s ω) k =
      ∑ m : Fin sys.M, zFun m (x ω) * s ω m := by
    intro ω
    simp only [downlinkInterference, hz_eq]
  have hx_prod_int : ∀ j l : Fin sys.K,
      MeasureTheory.Integrable (fun ω ↦ x ω j * star (x ω l)) P :=
    fun j l ↦ integrable_mul_star (hx_j_meas j) (hx_j_meas l) (hx_sq j) (hx_sq l)
  have hs_prod_int : ∀ m m' : Fin sys.M,
      MeasureTheory.Integrable (fun ω ↦ s ω m * star (s ω m')) P :=
    fun m m' ↦ integrable_mul_star (hs_m_meas m) (hs_m_meas m') (hs_sq m) (hs_sq m')
  have hz_prod_int : ∀ m m' : Fin sys.M,
      MeasureTheory.Integrable (fun ω ↦ zFun m (x ω) * star (zFun m' (x ω))) P := by
    intro m m'
    have hexpand : (fun ω ↦ zFun m (x ω) * star (zFun m' (x ω))) =
        fun ω ↦ ∑ j : Fin sys.K, ∑ l : Fin sys.K,
          (c m j * star (c m' l)) * (x ω j * star (x ω l)) := by
      ext ω
      simp only [zFun, star_sum, star_mul']
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hexpand]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hx_prod_int j l).const_mul _
  have hterm_indep : ∀ m m' : Fin sys.M,
      ProbabilityTheory.IndepFun
        (fun ω ↦ s ω m * star (s ω m'))
        (fun ω ↦ zFun m (x ω) * star (zFun m' (x ω))) P := by
    intro m m'
    let φ : (Fin sys.M → ℂ) → ℂ := fun v ↦ v m * star (v m')
    let ψ : (Fin sys.K → ℂ) → ℂ := fun u ↦ zFun m u * star (zFun m' u)
    have hφ : Measurable φ :=
      (measurable_pi_apply m).mul (continuous_star.measurable.comp (measurable_pi_apply m'))
    have hψ_z : ∀ r : Fin sys.M, Measurable (zFun r) := fun r ↦
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hψ : Measurable ψ := (hψ_z m).mul (continuous_star.measurable.comp (hψ_z m'))
    exact hsx_indep.comp₀ hs_meas hx_meas hφ.aemeasurable hψ.aemeasurable
  have hterm_int : ∀ m m' : Fin sys.M,
      MeasureTheory.Integrable
        (fun ω ↦ (zFun m (x ω) * star (zFun m' (x ω))) * (s ω m * star (s ω m'))) P :=
    fun m m' ↦ (hterm_indep m m').symm.integrable_mul (hz_prod_int m m') (hs_prod_int m m')
  have hs_cross : ∀ m m' : Fin sys.M,
      ∫ ω, s ω m * star (s ω m') ∂P = if m = m' then 1 else 0 := by
    intro m m'
    split_ifs with hmm'
    · subst hmm'
      simp_rw [complex_mul_star_self, integral_complex_ofReal, hs_var m, Complex.ofReal_one]
    · exact integral_mul_star_eq_zero_of_indepFun
        (hs_indep.indepFun hmm') (hs_m_meas m) (hs_m_meas m') (hs_mean m)
  have hz_diag : ∀ m : Fin sys.M,
      ∫ ω, zFun m (x ω) * star (zFun m (x ω)) ∂P =
        ((sys.power * (η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2) : ℝ) : ℂ) := by
    intro m
    have hexpand : (fun ω ↦ zFun m (x ω) * star (zFun m (x ω))) =
        fun ω ↦ ∑ j : Fin sys.K, ∑ l : Fin sys.K,
          (c m j * star (c m l)) * (x ω j * star (x ω l)) := by
      ext ω
      simp only [zFun, star_sum, star_mul']
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hexpand, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hx_prod_int j l).const_mul _]
    have hinner : ∀ j : Fin sys.K,
        (∫ ω, ∑ l : Fin sys.K, (c m j * star (c m l)) * (x ω j * star (x ω l)) ∂P) =
          ((‖c m j‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hx_prod_int j l).const_mul _]
      have hterm : ∀ l : Fin sys.K,
          (∫ ω, (c m j * star (c m l)) * (x ω j * star (x ω l)) ∂P) =
            if l = j then ((‖c m j‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro l
        rw [MeasureTheory.integral_const_mul]
        split_ifs with hlj
        · rcases hlj with rfl
          rw [complex_mul_star_self]
          simp_rw [complex_mul_star_self, integral_complex_ofReal, hx_norm l,
            Complex.ofReal_one, mul_one]
        · rw [hx_orth j l (Ne.symm hlj), mul_zero]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    have hnorm_c : ∀ j : Fin sys.K,
        ‖c m j‖ ^ 2 =
          sys.power * (η m * ‖sys.bdUserGain m k‖ ^ 2 *
            ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2) := by
      intro j
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hη m), Real.sq_sqrt sys.power_pos.le]
      ring
    simp_rw [hnorm_c, mul_assoc]
    push_cast
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hnorm_expand : (fun ω ↦ ((‖sys.downlinkInterference η (x ω) (s ω) k‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ ∑ m : Fin sys.M, ∑ m' : Fin sys.M,
        (zFun m (x ω) * star (zFun m' (x ω))) * (s ω m * star (s ω m')) := by
    ext ω
    rw [← complex_mul_star_self, hI_eq ω]
    simp only [star_sum, star_mul']
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    ring
  rw [hnorm_expand, MeasureTheory.integral_finsetSum _ fun m _ ↦
    MeasureTheory.integrable_finsetSum _ fun m' _ ↦ hterm_int m m']
  have houter : ∀ m : Fin sys.M,
      (∫ ω, ∑ m' : Fin sys.M,
        (zFun m (x ω) * star (zFun m' (x ω))) * (s ω m * star (s ω m')) ∂P) =
        ((sys.power * (η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [MeasureTheory.integral_finsetSum _ fun m' _ ↦ hterm_int m m']
    have hinner : ∀ m' : Fin sys.M,
        (∫ ω, (zFun m (x ω) * star (zFun m' (x ω))) * (s ω m * star (s ω m')) ∂P) =
          if m' = m then
            ((sys.power * (η m * ‖sys.bdUserGain m k‖ ^ 2 *
              ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2) : ℝ) : ℂ)
          else 0 := by
      intro m'
      have hind := (hterm_indep m m').symm.integral_fun_mul_eq_mul_integral
        (hz_prod_int m m').aestronglyMeasurable (hs_prod_int m m').aestronglyMeasurable
      change ∫ ω, (zFun m (x ω) * star (zFun m' (x ω))) * (s ω m * star (s ω m')) ∂P =
        (∫ ω, zFun m (x ω) * star (zFun m' (x ω)) ∂P) *
          (∫ ω, s ω m * star (s ω m') ∂P) at hind
      rw [hind, hs_cross m m']
      by_cases hm'm : m' = m
      · rcases hm'm with rfl
        simp only [↓reduceIte, mul_one, hz_diag m']
      · simp [hm'm, Ne.symm hm'm]
    simp_rw [hinner]
    simp
  simp_rw [houter]
  push_cast
  rw [← Finset.mul_sum]

/-- Downlink backscatter interference power
`P₀ * ∑ m, η_m * ‖g_{m,k}‖² * ∑ j, ‖h_m ⬝ᵥ w_j‖²` experienced by downlink user `k`. -/
def downlinkInterferencePower (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (k : Fin sys.K) : ℝ :=
  sys.power * ∑ m : Fin sys.M,
    η m * ‖sys.bdUserGain m k‖ ^ 2 *
      ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2

@[simp]
lemma downlinkInterferencePower_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (k : Fin sys.K) :
    sys.downlinkInterferencePower η k =
      sys.power * ∑ m : Fin sys.M,
        η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 :=
  rfl

lemma downlinkInterferencePower_nonneg (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (k : Fin sys.K) :
    0 ≤ sys.downlinkInterferencePower η k := by
  refine mul_nonneg sys.power_pos.le (Finset.sum_nonneg fun m _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (hη m) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Signal-to-interference-plus-noise ratio (SINR) at downlink user `k`. -/
def downlinkSINR (sys : SDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) : ℝ :=
  (sys.power * ‖sys.dlChannel k ⬝ᵥ sys.beamformer k‖ ^ 2) /
    (sys.power * ∑ i ∈ Finset.univ.erase k, ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2 +
      sys.downlinkInterferencePower η k + sys.noiseVar)

@[simp]
lemma downlinkSINR_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ) (k : Fin sys.K) :
    sys.downlinkSINR η k =
      (sys.power * ‖sys.dlChannel k ⬝ᵥ sys.beamformer k‖ ^ 2) /
        (sys.power * ∑ i ∈ Finset.univ.erase k, ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2 +
          sys.downlinkInterferencePower η k + sys.noiseVar) :=
  rfl

lemma downlinkSINR_denom_pos (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (k : Fin sys.K) :
    0 < sys.power * ∑ i ∈ Finset.univ.erase k, ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2 +
      sys.downlinkInterferencePower η k + sys.noiseVar := by
  have h1 : 0 ≤ sys.power * ∑ i ∈ Finset.univ.erase k,
      ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2 :=
    mul_nonneg sys.power_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith [sys.noiseVar_pos, sys.downlinkInterferencePower_nonneg hη k]

lemma downlinkSINR_nonneg (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (k : Fin sys.K) :
    0 ≤ sys.downlinkSINR η k :=
  div_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _))
    (sys.downlinkSINR_denom_pos hη k).le

/-- Achievable downlink data rate `R_k^{\mathrm{D}}(η) = \log_b(1 + \mathrm{SINR}_k(η))` with
logarithm base `b`. -/
def downlinkRate (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ) (k : Fin sys.K) : ℝ :=
  Real.logb b (1 + sys.downlinkSINR η k)

@[simp]
lemma downlinkRate_def (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ) (k : Fin sys.K) :
    sys.downlinkRate b η k = Real.logb b (1 + sys.downlinkSINR η k) := rfl

/-! ### Uplink MAC Signal Model and Noise Pre-Whitening -/

/-- Base-station uplink observation vector
`y_{\mathrm{BS}} = ∑ m, √η_m (h_m ⬝ᵥ s₀) s_m h_m + s_{\mathrm{SI}} + n_{\mathrm{BS}}`. -/
def uplinkBSObservation (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (s : Fin sys.M → ℂ)
    (s_SI : Fin sys.N → ℂ) (n_BS : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (∑ m : Fin sys.M,
    (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀) * s m) • sys.bdChannel m) +
    s_SI + n_BS

@[simp]
lemma uplinkBSObservation_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (s : Fin sys.M → ℂ)
    (s_SI : Fin sys.N → ℂ) (n_BS : Fin sys.N → ℂ) :
    sys.uplinkBSObservation η s₀ s s_SI n_BS =
      (∑ m : Fin sys.M,
        (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀) * s m) • sys.bdChannel m) +
        s_SI + n_BS := rfl

/-- Effective noise-plus-self-interference covariance matrix
`A_{\mathrm{SI}} = σ² I_N + α P₀ C_{\mathrm{SI}}` at the base station. -/
def noiseSICovariance (sys : SDMABackComSystem) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  sys.noiseVar • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) +
    (sys.siFactor * sys.power) • sys.siCov

@[simp]
lemma noiseSICovariance_def (sys : SDMABackComSystem) :
    sys.noiseSICovariance =
      sys.noiseVar • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) +
        (sys.siFactor * sys.power) • sys.siCov := rfl

/-- The noise-plus-self-interference covariance `A_{\mathrm{SI}}` is positive definite. -/
theorem posDef_noiseSICovariance (sys : SDMABackComSystem) :
    sys.noiseSICovariance.PosDef :=
  (Matrix.PosDef.one.smul sys.noiseVar_pos).add_posSemidef
    (sys.siCov_posSemidef.smul (mul_nonneg sys.siFactor_nonneg sys.power_pos.le))

section PreWhitening

open scoped MatrixOrder

/-- Pre-whitening matrix `W_{\mathrm{pw}} = (\mathrm{CFC.sqrt}\, A_{\mathrm{SI}})^{-1}`. -/
def preWhiteningMatrix (sys : SDMABackComSystem) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  (CFC.sqrt sys.noiseSICovariance)⁻¹

@[simp]
lemma preWhiteningMatrix_def (sys : SDMABackComSystem) :
    sys.preWhiteningMatrix = (CFC.sqrt sys.noiseSICovariance)⁻¹ := rfl

lemma isHermitian_preWhiteningMatrix (sys : SDMABackComSystem) :
    sys.preWhiteningMatrix.IsHermitian := by
  rw [preWhiteningMatrix, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg sys.noiseSICovariance)).isHermitian.eq]

/-- **Whitened noise covariance identity**:
`W_{\mathrm{pw}} * A_{\mathrm{SI}} * W_{\mathrm{pw}}^H = 1`. -/
theorem preWhiteningMatrix_mul_noiseSICovariance_mul_conjTranspose
    (sys : SDMABackComSystem) :
    sys.preWhiteningMatrix * sys.noiseSICovariance * sys.preWhiteningMatrixᴴ = 1 := by
  let S : Matrix (Fin sys.N) (Fin sys.N) ℂ := CFC.sqrt sys.noiseSICovariance
  have hS_sq : S * S = sys.noiseSICovariance :=
    CFC.sqrt_mul_sqrt_self _ sys.posDef_noiseSICovariance.posSemidef.nonneg
  have hS_unit : IsUnit S := sys.posDef_noiseSICovariance.isStrictlyPositive.isUnit_cfcSqrt _
  have hST : S * sys.preWhiteningMatrix = 1 := by
    rw [preWhiteningMatrix]
    exact Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  have hTS : sys.preWhiteningMatrix * S = 1 := by
    rw [preWhiteningMatrix]
    exact Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  calc sys.preWhiteningMatrix * sys.noiseSICovariance * sys.preWhiteningMatrixᴴ
      = sys.preWhiteningMatrix * (S * S) * sys.preWhiteningMatrix := by
        rw [← hS_sq, sys.isHermitian_preWhiteningMatrix.eq]
    _ = (sys.preWhiteningMatrix * S) * (S * sys.preWhiteningMatrix) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hTS, hST, mul_one]

end PreWhitening

/-- Pre-whitened BackCom channel vector `h̃_m = W_{\mathrm{pw}} *ᵥ h_m`. -/
def whitenedChannelVec (sys : SDMABackComSystem) (m : Fin sys.M) : Fin sys.N → ℂ :=
  sys.preWhiteningMatrix *ᵥ sys.bdChannel m

@[simp]
lemma whitenedChannelVec_def (sys : SDMABackComSystem) (m : Fin sys.M) :
    sys.whitenedChannelVec m = sys.preWhiteningMatrix *ᵥ sys.bdChannel m := rfl

/-- Pre-whitened channel matrix `H̃ = [h̃_1 ... h̃_M] : Matrix (Fin N) (Fin M) ℂ`. -/
def whitenedChannelMatrix (sys : SDMABackComSystem) : Matrix (Fin sys.N) (Fin sys.M) ℂ :=
  Matrix.of fun i m ↦ sys.whitenedChannelVec m i

@[simp, grind =]
lemma whitenedChannelMatrix_apply (sys : SDMABackComSystem) (i : Fin sys.N) (m : Fin sys.M) :
    sys.whitenedChannelMatrix i m = sys.whitenedChannelVec m i := rfl

/-- Diagonal backscatter power-allocation matrix `D` with entries `D_{m,m} = √η_m (h_m ⬝ᵥ s₀)`. -/
def powerAllocDiag (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) : Matrix (Fin sys.M) (Fin sys.M) ℂ :=
  Matrix.diagonal fun m : Fin sys.M ↦
    ((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)

@[simp]
lemma powerAllocDiag_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) :
    sys.powerAllocDiag η s₀ =
      Matrix.diagonal fun m : Fin sys.M ↦
        ((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀) := rfl

/-- **Pre-whitened MAC algebraic identity**:
`W_{\mathrm{pw}} *ᵥ y_{\mathrm{BS}} = (H̃ * D) *ᵥ s + W_{\mathrm{pw}} *ᵥ (s_{\mathrm{SI}}`
`+ n_{\mathrm{BS}})`. -/
theorem preWhitening_uplinkBSObservation_eq (sys : SDMABackComSystem)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) (s : Fin sys.M → ℂ)
    (s_SI : Fin sys.N → ℂ) (n_BS : Fin sys.N → ℂ) :
    sys.preWhiteningMatrix *ᵥ sys.uplinkBSObservation η s₀ s s_SI n_BS =
      (sys.whitenedChannelMatrix * sys.powerAllocDiag η s₀) *ᵥ s +
        sys.preWhiteningMatrix *ᵥ (s_SI + n_BS) := by
  rw [uplinkBSObservation, add_assoc, Matrix.mulVec_add, Matrix.mulVec_add]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, whitenedChannelMatrix_apply, whitenedChannelVec_def,
    powerAllocDiag_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-! ### MAC Sum Capacity, SIC Telescoping, and Order Invariance -/

/-- Rank-one Hermitian covariance contribution `η_m ‖h_m ⬝ᵥ s₀‖² • (h̃_m ⊗ star h̃_m)` of
BackCom device `m` in the pre-whitened MAC. -/
def macCovTerm (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  (η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
    Matrix.vecMulVec (sys.whitenedChannelVec m) (star (sys.whitenedChannelVec m))

@[simp]
lemma macCovTerm_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macCovTerm η s₀ m =
      (η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
        Matrix.vecMulVec (sys.whitenedChannelVec m) (star (sys.whitenedChannelVec m)) := rfl

lemma posSemidef_macCovTerm (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    (sys.macCovTerm η s₀ m).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (mul_nonneg (hη m) (sq_nonneg _))

lemma posDef_one_add_sum_macCovTerm (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun m _ ↦ sys.posSemidef_macCovTerm hη s₀ m)

/-- Residual interference-plus-noise covariance matrix
`\Sigma_m = I_N + \sum_{i > m} \eta_i \|\mathbf{h}_i^T \mathbf{s}_0\|^2`
`\tilde{\mathbf{h}}_i \tilde{\mathbf{h}}_i^H` at stage `m` of successive interference
cancellation. -/
def macInterferenceNoiseCov (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ i

@[simp]
lemma macInterferenceNoiseCov_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macInterferenceNoiseCov η s₀ m =
      1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ i := rfl

/-- The residual interference-plus-noise covariance `\Sigma_m` at SIC stage `m` is positive
definite whenever `η_i ≥ 0` for all `i`. -/
theorem posDef_macInterferenceNoiseCov (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ i, 0 ≤ η i) (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    (sys.macInterferenceNoiseCov η s₀ m).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum (Finset.Ioi m) fun i _ ↦ sys.posSemidef_macCovTerm hη s₀ i)

/-- Effective pre-whitened signal vector
`\mathbf{v}_m = \sqrt{\eta_m} (\mathbf{h}_m^T \mathbf{s}_0) \tilde{\mathbf{h}}_m`
of BackCom device `m`. -/
def macEffectiveSignalVec (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : Fin sys.N → ℂ :=
  (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)) • sys.whitenedChannelVec m

@[simp]
lemma macEffectiveSignalVec_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macEffectiveSignalVec η s₀ m =
      (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)) •
        sys.whitenedChannelVec m := rfl

/-- MMSE/SIC linear detection row vector
`\sqrt{\eta_m} \mathbf{h}_m^H \mathbf{s}_0^* \tilde{\mathbf{h}}_m^H \mathbf{\Sigma}_m^{-1}`
applied at stage `m` of successive interference cancellation. -/
def macSICDetector (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : Fin sys.N → ℂ :=
  star (sys.macEffectiveSignalVec η s₀ m) ᵥ* (sys.macInterferenceNoiseCov η s₀ m)⁻¹

@[simp]
lemma macSICDetector_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macSICDetector η s₀ m =
      star (sys.macEffectiveSignalVec η s₀ m) ᵥ*
        (sys.macInterferenceNoiseCov η s₀ m)⁻¹ := rfl

/-- Post-detection SINR `\mathbf{v}_m^H \mathbf{\Sigma}_m^{-1} \mathbf{v}_m` achieved by the
MMSE/SIC detector `macSICDetector` at stage `m`. -/
def macSICDetectorSINR (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : ℝ :=
  (sys.macSICDetector η s₀ m ⬝ᵥ sys.macEffectiveSignalVec η s₀ m).re

@[simp]
lemma macSICDetectorSINR_def (sys : SDMABackComSystem) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macSICDetectorSINR η s₀ m =
      (sys.macSICDetector η s₀ m ⬝ᵥ sys.macEffectiveSignalVec η s₀ m).re := rfl

/-- Achievable uplink data rate `R_m^{\mathrm{MAC}}` of BackCom device `m` under canonical SIC
decoding order `0 < 1 < ... < M - 1`. -/
def macDeviceRate (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : ℝ :=
  Real.logb b
    (1 + (1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ i)⁻¹ * sys.macCovTerm η s₀ m).det.re

@[simp]
lemma macDeviceRate_def (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macDeviceRate b η s₀ m =
      Real.logb b
        (1 + (1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ i)⁻¹ *
          sys.macCovTerm η s₀ m).det.re := rfl

/-- **MMSE/SIC detector SINR-to-rate identity**: for `η_i ≥ 0`, the stage-`m` SIC rate
equals `\log_b(1 + \mathrm{SINR}_m^{\mathrm{SIC}})`, where `\mathrm{SINR}_m^{\mathrm{SIC}}`
is the inner product of `macSICDetector` with `macEffectiveSignalVec`. -/
theorem macDeviceRate_eq_logb_one_add_detector_sinr (sys : SDMABackComSystem) (b : ℝ)
    {η : Fin sys.M → ℝ} (hη : ∀ i, 0 ≤ η i) (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.macDeviceRate b η s₀ m = Real.logb b (1 + sys.macSICDetectorSINR η s₀ m) := by
  set v : Fin sys.N → ℂ := sys.macEffectiveSignalVec η s₀ m
  set S_cov : Matrix (Fin sys.N) (Fin sys.N) ℂ := sys.macInterferenceNoiseCov η s₀ m
  have hcov : sys.macCovTerm η s₀ m = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [macCovTerm_def, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, Complex.real_smul, v, macEffectiveSignalVec_def, smul_eq_mul]
    have hsqrt : ((Real.sqrt (η m) : ℝ) : ℂ) * ((Real.sqrt (η m) : ℝ) : ℂ) =
        ((η m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη m)]
    have hnorm : (sys.bdChannel m ⬝ᵥ s₀) * star (sys.bdChannel m ⬝ᵥ s₀) =
        ((‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self _
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_mul, ← hsqrt, ← hnorm]
    simp only [Complex.star_def]
    ring
  let A : Matrix (Fin sys.N) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (S_cov⁻¹ *ᵥ v)
  let B : Matrix (Fin 1) (Fin sys.N) ℂ := Matrix.replicateRow (Fin 1) (star v)
  have hAB : S_cov⁻¹ * sys.macCovTerm η s₀ m = A * B := by
    rw [hcov]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, A, B, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, mul_assoc]
  have hBA : (1 + B * A).det = 1 + sys.macSICDetector η s₀ m ⬝ᵥ v := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, B, A,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply]
    congr 1
    change star v ⬝ᵥ (S_cov⁻¹ *ᵥ v) = (star v ᵥ* S_cov⁻¹) ⬝ᵥ v
    exact Matrix.dotProduct_mulVec (star v) S_cov⁻¹ v
  rw [macDeviceRate_def]
  change Real.logb b (1 + S_cov⁻¹ * sys.macCovTerm η s₀ m).det.re =
    Real.logb b (1 + sys.macSICDetectorSINR η s₀ m)
  rw [hAB, Matrix.det_one_add_mul_comm A B, hBA, Complex.add_re, Complex.one_re,
    macSICDetectorSINR_def]

/-- **Final-stage SIC rate simplification**: when `Finset.Ioi m = ∅` (i.e. `∀ i, ¬ m < i`),
all multi-user backscatter interference has been cancelled and
`macDeviceRate b η s₀ m = Real.logb b (1 + sys.macCovTerm η s₀ m).det.re`. -/
theorem macDeviceRate_last (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) (hm : Finset.Ioi m = ∅) :
    sys.macDeviceRate b η s₀ m = Real.logb b (1 + sys.macCovTerm η s₀ m).det.re := by
  rw [macDeviceRate_def, hm, Finset.sum_empty, add_zero, inv_one, one_mul]

/-- Achievable uplink data rate at stage `m` under an arbitrary SIC decoding permutation
`π : Equiv.Perm (Fin M)`. -/
def macDeviceRatePerm (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (π : Equiv.Perm (Fin sys.M)) (m : Fin sys.M) : ℝ :=
  Real.logb b
    (1 + (1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ (π i))⁻¹ *
      sys.macCovTerm η s₀ (π m)).det.re

@[simp]
lemma macDeviceRatePerm_def (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (π : Equiv.Perm (Fin sys.M)) (m : Fin sys.M) :
    sys.macDeviceRatePerm b η s₀ π m =
      Real.logb b
        (1 + (1 + ∑ i ∈ Finset.Ioi m, sys.macCovTerm η s₀ (π i))⁻¹ *
          sys.macCovTerm η s₀ (π m)).det.re := rfl

/-- Uplink BackCom MAC sum capacity
`R_{\mathrm{sum}}^{\mathrm{MAC}} = \log_b \det (I_N + ∑ m, η_m ‖h_m ⬝ᵥ s₀‖² h̃_m h̃_m^H)`. -/
def macSumCapacity (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) : ℝ :=
  Real.logb b (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det.re

@[simp]
lemma macSumCapacity_def (sys : SDMABackComSystem) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) :
    sys.macSumCapacity b η s₀ =
      Real.logb b (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det.re := rfl

/-- **SIC sum-capacity telescoping theorem**: summing the per-device SIC rates `macDeviceRate`
across all `M` BackCom devices equals `macSumCapacity`. -/
theorem sum_macDeviceRate_eq_macSumCapacity (sys : SDMABackComSystem) (b : ℝ)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    ∑ m : Fin sys.M, sys.macDeviceRate b η s₀ m = sys.macSumCapacity b η s₀ := by
  have hsic := Matrix.log_det_re_one_add_sum_eq_sum_sic (sys.posSemidef_macCovTerm hη s₀)
  simp only [RCLike.re_eq_complex_re] at hsic
  simp only [macDeviceRate_def, macSumCapacity_def, Real.logb]
  rw [← Finset.sum_div, hsic]

/-- **SIC decoding order invariance**: for every permutation `π : Equiv.Perm (Fin M)`, the sum of
per-stage SIC rates under decoding order `π` equals `macSumCapacity`. -/
theorem sum_macDeviceRatePerm_eq_macSumCapacity (sys : SDMABackComSystem) (b : ℝ)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ)
    (π : Equiv.Perm (Fin sys.M)) :
    ∑ m : Fin sys.M, sys.macDeviceRatePerm b η s₀ π m = sys.macSumCapacity b η s₀ := by
  have hperm := Matrix.sum_log_det_re_sic_perm_eq (sys.posSemidef_macCovTerm hη s₀) π
  simp only [RCLike.re_eq_complex_re] at hperm
  simp only [macDeviceRatePerm_def, Real.logb]
  rw [← Finset.sum_div, hperm]
  have h := sys.sum_macDeviceRate_eq_macSumCapacity b hη s₀
  simpa only [macDeviceRate_def, Real.logb, ← Finset.sum_div] using h

/-- **Matrix outer-product form of MAC sum capacity**:
`macSumCapacity b η s₀ = \log_b \det (1 + (H̃ * D) * (H̃ * D)^H)`. -/
theorem macSumCapacity_eq_logb_det_re_one_add_mul (sys : SDMABackComSystem) (b : ℝ)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    sys.macSumCapacity b η s₀ =
      Real.logb b
        (1 + (sys.whitenedChannelMatrix * sys.powerAllocDiag η s₀) *
          (sys.whitenedChannelMatrix * sys.powerAllocDiag η s₀)ᴴ).det.re := by
  rw [macSumCapacity_def]
  refine congrArg (fun M : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦ Real.logb b M.det.re) ?_
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.conjTranspose_apply, powerAllocDiag_def,
    Matrix.mul_diagonal, whitenedChannelMatrix_apply, macCovTerm_def, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsqrt : ((Real.sqrt (η m) : ℝ) : ℂ) * ((Real.sqrt (η m) : ℝ) : ℂ) = ((η m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη m)]
  have hnorm : (sys.bdChannel m ⬝ᵥ s₀) * star (sys.bdChannel m ⬝ᵥ s₀) =
      ((‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self _
  symm
  calc sys.whitenedChannelVec m i *
        (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)) *
        star (sys.whitenedChannelVec m j *
          (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)))
      = (((Real.sqrt (η m) : ℝ) : ℂ) * ((Real.sqrt (η m) : ℝ) : ℂ)) *
          ((sys.bdChannel m ⬝ᵥ s₀) * star (sys.bdChannel m ⬝ᵥ s₀)) *
          (sys.whitenedChannelVec m i * star (sys.whitenedChannelVec m j)) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    _ = ((η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 : ℝ) : ℂ) *
          (sys.whitenedChannelVec m i * star (sys.whitenedChannelVec m j)) := by
        rw [hsqrt, hnorm, Complex.ofReal_mul]

/-! ### Throughput Maximization Problem (P1), Remark 1, and OMA Comparison -/

/-- Feasible reflection-coefficient set for the sum-capacity maximization problem:
`∑ m, η_m ‖g_{m,k}‖² ∑ j, ‖h_m ⬝ᵥ w_j‖² ≤ τ_k` for all `k : Fin K`, and `0 ≤ η_m ≤ 1` for all
`m : Fin M`. -/
def sdmaFeasibleSet (sys : SDMABackComSystem) (τ : Fin sys.K → ℝ) :
    Set (Fin sys.M → ℝ) :=
  {η : Fin sys.M → ℝ |
    (∀ k : Fin sys.K,
      ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 *
        ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 ≤ τ k) ∧
    (∀ m : Fin sys.M, 0 ≤ η m ∧ η m ≤ 1)}

@[simp]
lemma mem_sdmaFeasibleSet_iff (sys : SDMABackComSystem) (τ : Fin sys.K → ℝ)
    (η : Fin sys.M → ℝ) :
    η ∈ sys.sdmaFeasibleSet τ ↔
      (∀ k : Fin sys.K,
        ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 ≤ τ k) ∧
      (∀ m : Fin sys.M, 0 ≤ η m ∧ η m ≤ 1) :=
  Iff.rfl

/-- **Target-rate interference threshold equivalence**: for base `b > 1` and positive target rate
`R_k > 0`, downlink user `k` achieves `R_k^{\mathrm{D}}(η) ≥ R_k` if and only if the backscatter
interference term `∑ m, η_m ‖g_{m,k}‖² ∑ j, ‖h_m ⬝ᵥ w_j‖²` is bounded by
`(‖g_k ⬝ᵥ w_k‖² - (b^{R_k} - 1) ∑_{i ≠ k} ‖g_k ⬝ᵥ w_i‖²) / (b^{R_k} - 1) - σ² / P₀`. -/
theorem downlinkRate_ge_iff_interference_le (sys : SDMABackComSystem)
    {b : ℝ} (hb : 1 < b) {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m)
    (k : Fin sys.K) {R_k : ℝ} (hR : 0 < R_k) :
    R_k ≤ sys.downlinkRate b η k ↔
      ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 *
        ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 ≤
        (‖sys.dlChannel k ⬝ᵥ sys.beamformer k‖ ^ 2 -
          (b ^ R_k - 1) *
            ∑ i ∈ Finset.univ.erase k, ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2) /
          (b ^ R_k - 1) - sys.noiseVar / sys.power := by
  have hb_pos : 0 < b := by linarith
  have h1_lt : 1 < b ^ R_k := Real.one_lt_rpow hb hR
  set ε : ℝ := b ^ R_k - 1
  have hε_pos : 0 < ε := sub_pos.mpr h1_lt
  set S_I : ℝ := ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 *
    ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2
  set S_off : ℝ := ∑ i ∈ Finset.univ.erase k, ‖sys.dlChannel k ⬝ᵥ sys.beamformer i‖ ^ 2
  set sig : ℝ := ‖sys.dlChannel k ⬝ᵥ sys.beamformer k‖ ^ 2
  have hdenom : 0 < sys.power * S_off + sys.power * S_I + sys.noiseVar := by
    simpa only [downlinkInterferencePower_def, S_I, S_off] using sys.downlinkSINR_denom_pos hη k
  have hsinr_nonneg : 0 ≤ sys.downlinkSINR η k := sys.downlinkSINR_nonneg hη k
  have h1 : R_k ≤ sys.downlinkRate b η k ↔ ε ≤ sys.downlinkSINR η k := by
    rw [downlinkRate_def]
    have hpow_pos : 0 < b ^ R_k := Real.rpow_pos_of_pos hb_pos R_k
    have harg_pos : 0 < 1 + sys.downlinkSINR η k := by linarith
    have hlogb := Real.logb_le_logb hb hpow_pos harg_pos
    rw [Real.logb_rpow hb_pos hb.ne'] at hlogb
    rw [hlogb]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, downlinkSINR_def, downlinkInterferencePower_def]
  change ε ≤ (sys.power * sig) / (sys.power * S_off + sys.power * S_I + sys.noiseVar) ↔
    S_I ≤ (sig - ε * S_off) / ε - sys.noiseVar / sys.power
  rw [le_div_iff₀ hdenom]
  have hP0 : sys.power ≠ 0 := sys.power_pos.ne'
  have hε0 : ε ≠ 0 := hε_pos.ne'
  constructor
  · intro hle
    have hmul : sys.power * ε * S_I ≤
        sys.power * (sig - ε * S_off - ε * (sys.noiseVar / sys.power)) := by
      calc sys.power * ε * S_I
          = ε * (sys.power * S_off + sys.power * S_I + sys.noiseVar) -
              ε * sys.power * S_off - ε * sys.noiseVar := by ring
        _ ≤ sys.power * sig - ε * sys.power * S_off - ε * sys.noiseVar := by linarith
        _ = sys.power * (sig - ε * S_off - ε * (sys.noiseVar / sys.power)) := by field_simp
    have hSI : ε * S_I ≤ sig - ε * S_off - ε * (sys.noiseVar / sys.power) := by
      nlinarith [sys.power_pos]
    rw [le_sub_iff_add_le, le_div_iff₀ hε_pos]
    linarith
  · intro hle
    rw [le_sub_iff_add_le, le_div_iff₀ hε_pos] at hle
    have hSI : ε * S_I ≤ sig - ε * S_off - ε * (sys.noiseVar / sys.power) := by linarith
    have hmul : sys.power * ε * S_I ≤
        sys.power * (sig - ε * S_off - ε * (sys.noiseVar / sys.power)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSI sys.power_pos.le
    have heq : sys.power * (sig - ε * S_off - ε * (sys.noiseVar / sys.power)) =
        sys.power * sig - ε * sys.power * S_off - ε * sys.noiseVar := by field_simp
    linarith

/-- **Convexity of feasible set**: `sdmaFeasibleSet τ` is convex over `ℝ`. -/
theorem convex_sdmaFeasibleSet (sys : SDMABackComSystem) (τ : Fin sys.K → ℝ) :
    Convex ℝ (sys.sdmaFeasibleSet τ) := by
  rw [convex_iff_forall_pos]
  intro η₁ hη₁ η₂ hη₂ a b ha hb hab
  rw [mem_sdmaFeasibleSet_iff] at hη₁ hη₂ ⊢
  refine ⟨fun k ↦ ?_, fun m ↦ ?_⟩
  · set s₁ : ℝ := ∑ m : Fin sys.M, η₁ m * ‖sys.bdUserGain m k‖ ^ 2 *
      ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2
    set s₂ : ℝ := ∑ m : Fin sys.M, η₂ m * ‖sys.bdUserGain m k‖ ^ 2 *
      ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2
    have hs₁ : s₁ ≤ τ k := hη₁.1 k
    have hs₂ : s₂ ≤ τ k := hη₂.1 k
    have hsum :
        (∑ m : Fin sys.M, (a • η₁ + b • η₂) m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2) =
        a * s₁ + b * s₂ := by
      dsimp only [s₁, s₂]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum]
    calc a * s₁ + b * s₂
        ≤ a * τ k + b * τ k :=
          add_le_add (mul_le_mul_of_nonneg_left hs₁ ha.le) (mul_le_mul_of_nonneg_left hs₂ hb.le)
      _ = (a + b) * τ k := by ring
      _ = τ k := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha.le (hη₁.2 m).1) (mul_nonneg hb.le (hη₂.2 m).1), ?_⟩
    calc a * η₁ m + b * η₂ m
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hη₁.2 m).2 ha.le)
            (mul_le_mul_of_nonneg_left (hη₂.2 m).2 hb.le)
      _ = 1 := by linarith

/-- **Compactness of feasible set**: `sdmaFeasibleSet τ` is compact. -/
theorem isCompact_sdmaFeasibleSet (sys : SDMABackComSystem) (τ : Fin sys.K → ℝ) :
    IsCompact (sys.sdmaFeasibleSet τ) := by
  have hset : sys.sdmaFeasibleSet τ =
      {η : Fin sys.M → ℝ | ∀ k : Fin sys.K,
        ∑ m : Fin sys.M, η m * ‖sys.bdUserGain m k‖ ^ 2 *
          ∑ j : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer j‖ ^ 2 ≤ τ k} ∩
      Set.pi Set.univ (fun _ : Fin sys.M ↦ Set.Icc (0 : ℝ) 1) := by
    ext η
    simp [sdmaFeasibleSet, Pi.le_def, forall_and]
  rw [hset]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
  fun_prop

/-- **Concavity of the objective**: for base `b > 1`, `η ↦ macSumCapacity b η s₀` is concave over
`ℝ` on the nonnegative orthant `{η | ∀ m, 0 ≤ η m}`. -/
theorem concaveOn_macSumCapacity (sys : SDMABackComSystem) {b : ℝ} (hb : 1 < b)
    (s₀ : Fin sys.N → ℂ) :
    ConcaveOn ℝ {η : Fin sys.M → ℝ | ∀ m, 0 ≤ η m} (fun η ↦ sys.macSumCapacity b η s₀) := by
  refine ⟨?_, ?_⟩
  · rw [convex_iff_forall_pos]
    intro η₁ hη₁ η₂ hη₂ c₁ c₂ hc₁ hc₂ _ m
    exact add_nonneg (mul_nonneg hc₁.le (hη₁ m)) (mul_nonneg hc₂.le (hη₂ m))
  · intro η₁ hη₁ η₂ hη₂ c₁ c₂ hc₁ hc₂ hsum
    let A : (Fin sys.M → ℝ) → Matrix (Fin sys.N) (Fin sys.N) ℂ :=
      fun η ↦ 1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m
    have hA_pd : ∀ η : Fin sys.M → ℝ, (∀ m, 0 ≤ η m) → (A η).PosDef :=
      fun η hη ↦ sys.posDef_one_add_sum_macCovTerm hη s₀
    have hA_aff : A (c₁ • η₁ + c₂ • η₂) = c₁ • A η₁ + c₂ • A η₂ := by
      have hones :
          c₁ • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) +
            c₂ • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) = 1 := by
        rw [← add_smul, hsum, one_smul]
      have hsums :
          (∑ m : Fin sys.M, sys.macCovTerm (c₁ • η₁ + c₂ • η₂) s₀ m) =
            c₁ • (∑ m : Fin sys.M, sys.macCovTerm η₁ s₀ m) +
            c₂ • (∑ m : Fin sys.M, sys.macCovTerm η₂ s₀ m) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ext i j
        simp only [macCovTerm_def, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
          Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      calc A (c₁ • η₁ + c₂ • η₂)
          = 1 + (c₁ • (∑ m : Fin sys.M, sys.macCovTerm η₁ s₀ m) +
              c₂ • (∑ m : Fin sys.M, sys.macCovTerm η₂ s₀ m)) := by
            dsimp only [A]; rw [hsums]
        _ = (c₁ • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) +
              c₂ • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ)) +
              (c₁ • (∑ m : Fin sys.M, sys.macCovTerm η₁ s₀ m) +
              c₂ • (∑ m : Fin sys.M, sys.macCovTerm η₂ s₀ m)) := by
            rw [hones]
        _ = c₁ • A η₁ + c₂ • A η₂ := by
            dsimp only [A]; simp only [smul_add]; abel
    have hconc := Matrix.concaveOn_log_det_posDef_complex.2
      (hA_pd η₁ hη₁) (hA_pd η₂ hη₂) hc₁ hc₂ hsum
    rw [← hA_aff] at hconc
    have hlogb_nonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb).le
    have hmul := mul_le_mul_of_nonneg_left hconc hlogb_nonneg
    simp only [macSumCapacity_def, Real.logb, div_eq_inv_mul, smul_eq_mul] at hmul ⊢
    linarith

/-- Concavity of `η ↦ macSumCapacity b η s₀` on `sdmaFeasibleSet τ` for base `b > 1`. -/
theorem concaveOn_macSumCapacity_feasible (sys : SDMABackComSystem) {b : ℝ} (hb : 1 < b)
    (τ : Fin sys.K → ℝ) (s₀ : Fin sys.N → ℂ) :
    ConcaveOn ℝ (sys.sdmaFeasibleSet τ) (fun η ↦ sys.macSumCapacity b η s₀) :=
  (sys.concaveOn_macSumCapacity hb s₀).subset
    (fun _ hη m ↦ (hη.2 m).1) (sys.convex_sdmaFeasibleSet τ)

/-- **Attainment of global optimum**: whenever `sdmaFeasibleSet τ` is nonempty,
`η ↦ macSumCapacity b η s₀` attains a global maximum on `sdmaFeasibleSet τ`. -/
theorem exists_isMaxOn_macSumCapacity (sys : SDMABackComSystem) (b : ℝ)
    (τ : Fin sys.K → ℝ) (s₀ : Fin sys.N → ℂ)
    (hfeas : (sys.sdmaFeasibleSet τ).Nonempty) :
    ∃ η ∈ sys.sdmaFeasibleSet τ,
      IsMaxOn (fun η' ↦ sys.macSumCapacity b η' s₀) (sys.sdmaFeasibleSet τ) η := by
  refine (sys.isCompact_sdmaFeasibleSet τ).exists_isMaxOn hfeas ?_
  intro η hη
  have hdet_pos : 0 < (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det.re := by
    have h0 := (sys.posDef_one_add_sum_macCovTerm (fun m ↦ (hη.2 m).1) s₀).det_pos
    rcases Complex.nonneg_iff.mp h0.le with ⟨hre, him⟩
    exact lt_of_le_of_ne hre fun h0re ↦ h0.ne' (Complex.ext h0re.symm him.symm)
  have hcont_mat : Continuous (fun η' : Fin sys.M → ℝ ↦
      (1 + ∑ m : Fin sys.M, sys.macCovTerm η' s₀ m).det.re) := by
    simp only [macCovTerm_def]
    refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
    fun_prop
  have hlog : ContinuousAt (fun η' : Fin sys.M → ℝ ↦
      Real.log (1 + ∑ m : Fin sys.M, sys.macCovTerm η' s₀ m).det.re) η :=
    ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hdet_pos.ne') hcont_mat.continuousAt
  exact (hlog.div_const (Real.log b)).continuousWithinAt

/-- When all interference thresholds `τ_k` are nonnegative, the zero vector `0` belongs to
`sdmaFeasibleSet τ`. -/
theorem zero_mem_sdmaFeasibleSet_of_nonneg (sys : SDMABackComSystem)
    {τ : Fin sys.K → ℝ} (hτ : ∀ k, 0 ≤ τ k) :
    (0 : Fin sys.M → ℝ) ∈ sys.sdmaFeasibleSet τ := by
  rw [mem_sdmaFeasibleSet_iff]
  refine ⟨fun k ↦ ?_, fun m ↦ ⟨le_rfl, zero_le_one⟩⟩
  simpa using hτ k

/-- OMA time-sharing sum rate `∑ m, θ_m \log_b \det(I_N + η_m ‖h_m ⬝ᵥ s₀‖² h̃_m h̃_m^H)` for
time-sharing fractions `θ : Fin M → ℝ`. -/
def omaSumRate (sys : SDMABackComSystem) (b : ℝ) (θ : Fin sys.M → ℝ)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) : ℝ :=
  ∑ m : Fin sys.M, θ m * Real.logb b (1 + sys.macCovTerm η s₀ m).det.re

@[simp]
lemma omaSumRate_def (sys : SDMABackComSystem) (b : ℝ) (θ : Fin sys.M → ℝ)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) :
    sys.omaSumRate b θ η s₀ =
      ∑ m : Fin sys.M, θ m * Real.logb b (1 + sys.macCovTerm η s₀ m).det.re :=
  rfl

/-- Scalar SNR form of the OMA time-sharing sum rate via Sylvester's determinant identity:
`omaSumRate b θ η s₀ = ∑ m, θ_m \log_b (1 + η_m ‖h_m ⬝ᵥ s₀‖² ∑ i, ‖h̃_{m,i}‖²)`. -/
theorem omaSumRate_eq_sum_logb_one_add_normSq (sys : SDMABackComSystem) (b : ℝ)
    (θ : Fin sys.M → ℝ) (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) :
    sys.omaSumRate b θ η s₀ =
      ∑ m : Fin sys.M, θ m *
        Real.logb b (1 + η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 *
          ∑ i : Fin sys.N, ‖sys.whitenedChannelVec m i‖ ^ 2) := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  set c : ℂ := ((η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 : ℝ) : ℂ)
  set v : Fin sys.N → ℂ := sys.whitenedChannelVec m
  let A : Matrix (Fin sys.N) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (c • v)
  let B : Matrix (Fin 1) (Fin sys.N) ℂ := Matrix.replicateRow (Fin 1) (star v)
  have hAB : sys.macCovTerm η s₀ m = A * B := by
    ext i j
    dsimp only [A, B, v, c]
    simp only [macCovTerm_def, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    ring
  have hBA : (1 + B * A).det =
      ((1 + η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 * ∑ i : Fin sys.N, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, B, A,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul]
    have hsum : (∑ x : Fin sys.N, star (v x) * (c * v x)) =
        c * ∑ x : Fin sys.N, ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← complex_mul_star_self (v x)]
      ring
    rw [hsum]
    push_cast [c]
    rfl
  rw [hAB, Matrix.det_one_add_mul_comm A B, hBA, Complex.ofReal_re]

/-- **NOMA vs. OMA Dominance Theorem**: for any base `b > 1`, any time-sharing weights
`θ_m ≥ 0` with `∑ m, θ_m ≤ 1`, and any nonnegative reflection coefficients `η_m ≥ 0`, the OMA
time-sharing sum rate never exceeds the BAC-NOMA MAC sum capacity. -/
theorem omaSumRate_le_macSumCapacity (sys : SDMABackComSystem) {b : ℝ} (hb : 1 < b)
    {θ : Fin sys.M → ℝ} (hθ : ∀ m, 0 ≤ θ m) (hθ_sum : ∑ m : Fin sys.M, θ m ≤ 1)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    sys.omaSumRate b θ η s₀ ≤ sys.macSumCapacity b η s₀ := by
  have hlog := Matrix.sum_smul_log_det_re_one_add_le hθ hθ_sum (sys.posSemidef_macCovTerm hη s₀)
  simp only [RCLike.re_eq_complex_re] at hlog
  have hlogb_nonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb).le
  have hmul := mul_le_mul_of_nonneg_left hlog hlogb_nonneg
  simp only [omaSumRate_def, macSumCapacity_def, Real.logb, div_eq_inv_mul, Finset.mul_sum]
    at hmul ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ by ring)) hmul

/-! ### Analytical Monotonicity Properties (Section 5) -/

/-- **Reflection-coefficient monotonicity**: for base `b > 1` and `0 ≤ η₁ ≤ η₂`, the uplink
MAC sum capacity is monotonically nondecreasing in the reflection coefficients `η`. -/
theorem macSumCapacity_mono_reflection (sys : SDMABackComSystem) {b : ℝ} (hb : 1 < b)
    {η₁ η₂ : Fin sys.M → ℝ} (hη₁ : ∀ m, 0 ≤ η₁ m) (hle : ∀ m, η₁ m ≤ η₂ m)
    (s₀ : Fin sys.N → ℂ) :
    sys.macSumCapacity b η₁ s₀ ≤ sys.macSumCapacity b η₂ s₀ := by
  let A₁ : Matrix (Fin sys.N) (Fin sys.N) ℂ := 1 + ∑ m : Fin sys.M, sys.macCovTerm η₁ s₀ m
  let A₂ : Matrix (Fin sys.N) (Fin sys.N) ℂ := 1 + ∑ m : Fin sys.M, sys.macCovTerm η₂ s₀ m
  have hA₁ : A₁.PosDef := sys.posDef_one_add_sum_macCovTerm hη₁ s₀
  have hdiff : (A₂ - A₁).PosSemidef := by
    have heq : A₂ - A₁ =
        ∑ m : Fin sys.M, ((η₂ m - η₁ m) * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
          Matrix.vecMulVec (sys.whitenedChannelVec m) (star (sys.whitenedChannelVec m)) := by
      simp only [A₁, A₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [macCovTerm_def, ← sub_smul, sub_mul]
    rw [heq]
    refine Matrix.posSemidef_sum Finset.univ fun m _ ↦ ?_
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (mul_nonneg (sub_nonneg.mpr (hle m)) (sq_nonneg _))
  have hlog := hA₁.log_re_det_le_of_sub_posSemidef hdiff
  simp only [RCLike.re_eq_complex_re] at hlog
  rw [macSumCapacity_def, macSumCapacity_def, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos hb).le

/-- Copy of `sys` with residual self-interference factor replaced by `α ∈ [0, 1]`. -/
@[reducible]
def withSIFactor (sys : SDMABackComSystem) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    SDMABackComSystem :=
  { sys with siFactor := α, siFactor_nonneg := h0, siFactor_le_one := h1 }

@[simp]
lemma withSIFactor_siFactor (sys : SDMABackComSystem) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (sys.withSIFactor α h0 h1).siFactor = α := rfl

section SIFactorAntitonicity

open scoped MatrixOrder

private lemma preWhiteningMatrix_sq_eq_inv (sys : SDMABackComSystem) :
    sys.preWhiteningMatrix * sys.preWhiteningMatrix = sys.noiseSICovariance⁻¹ := by
  let S : Matrix (Fin sys.N) (Fin sys.N) ℂ := CFC.sqrt sys.noiseSICovariance
  have hS_sq : S * S = sys.noiseSICovariance :=
    CFC.sqrt_mul_sqrt_self _ sys.posDef_noiseSICovariance.posSemidef.nonneg
  have hS_unit : IsUnit S := sys.posDef_noiseSICovariance.isStrictlyPositive.isUnit_cfcSqrt _
  have hSW : S * sys.preWhiteningMatrix = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  have hmul : sys.noiseSICovariance * (sys.preWhiteningMatrix * sys.preWhiteningMatrix) = 1 := by
    calc sys.noiseSICovariance * (sys.preWhiteningMatrix * sys.preWhiteningMatrix)
        = S * (S * sys.preWhiteningMatrix) * sys.preWhiteningMatrix := by
          rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = S * 1 * sys.preWhiteningMatrix := by rw [hSW]
      _ = S * sys.preWhiteningMatrix := by rw [Matrix.mul_one]
      _ = 1 := hSW
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma vecMulVec_mulVec_self_star {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.IsHermitian) (v : Fin N → ℂ) :
    Matrix.vecMulVec (W *ᵥ v) (star (W *ᵥ v)) =
      W * Matrix.vecMulVec v (star v) * W := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, star_sum,
    star_mul', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hWkj : star (W j k) = W k j := by
    simpa only [Matrix.conjTranspose_apply] using congr_fun₂ hW.eq k j
  rw [hWkj]
  ring

private lemma sum_macCovTerm_eq_sandwich (sys : SDMABackComSystem)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) :
    (∑ m : Fin sys.M, sys.macCovTerm η s₀ m) =
      sys.preWhiteningMatrix *
        (∑ m : Fin sys.M, (η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
          Matrix.vecMulVec (sys.bdChannel m) (star (sys.bdChannel m))) *
        sys.preWhiteningMatrix := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [macCovTerm_def, whitenedChannelVec_def,
    vecMulVec_mulVec_self_star sys.isHermitian_preWhiteningMatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma det_one_add_sum_macCovTerm_eq (sys : SDMABackComSystem)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    let S : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
      ∑ m : Fin sys.M, (η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
        Matrix.vecMulVec (sys.bdChannel m) (star (sys.bdChannel m))
    (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det =
      (1 + CFC.sqrt S * sys.noiseSICovariance⁻¹ * CFC.sqrt S).det := by
  intro S
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun m _ ↦
      (Matrix.posSemidef_vecMulVec_self_star _).smul (mul_nonneg (hη m) (sq_nonneg _))
  set R : Matrix (Fin sys.N) (Fin sys.N) ℂ := CFC.sqrt S
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  have h1 : (∑ m : Fin sys.M, sys.macCovTerm η s₀ m) =
      (sys.preWhiteningMatrix * R) * (R * sys.preWhiteningMatrix) := by
    rw [sys.sum_macCovTerm_eq_sandwich η s₀]
    change sys.preWhiteningMatrix * S * sys.preWhiteningMatrix = _
    rw [← hR_sq]
    simp only [Matrix.mul_assoc]
  have h2 : (R * sys.preWhiteningMatrix) * (sys.preWhiteningMatrix * R) =
      R * sys.noiseSICovariance⁻¹ * R := by
    calc (R * sys.preWhiteningMatrix) * (sys.preWhiteningMatrix * R)
        = R * (sys.preWhiteningMatrix * sys.preWhiteningMatrix) * R := by
          simp only [Matrix.mul_assoc]
      _ = R * sys.noiseSICovariance⁻¹ * R := by rw [sys.preWhiteningMatrix_sq_eq_inv]
  rw [h1, Matrix.det_one_add_mul_comm (sys.preWhiteningMatrix * R) (R * sys.preWhiteningMatrix), h2]

/-- **Self-interference factor antitonicity**: for base `b > 1` and `η_m ≥ 0`, increasing the
residual full-duplex self-interference factor `α` from `sys.siFactor` to `α₂ ∈ [sys.siFactor, 1]`
never increases the uplink MAC sum capacity. -/
theorem macSumCapacity_anti_siFactor (sys : SDMABackComSystem) {b : ℝ} (hb : 1 < b)
    {α₂ : ℝ} (hα : sys.siFactor ≤ α₂) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    (sys.withSIFactor α₂ hα₂0 hα₂1).macSumCapacity b η s₀ ≤ sys.macSumCapacity b η s₀ := by
  let S : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
    ∑ m : Fin sys.M, (η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) •
      Matrix.vecMulVec (sys.bdChannel m) (star (sys.bdChannel m))
  let R : Matrix (Fin sys.N) (Fin sys.N) ℂ := CFC.sqrt S
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  let M₁ : Matrix (Fin sys.N) (Fin sys.N) ℂ := 1 + R * sys.noiseSICovariance⁻¹ * R
  let M₂ : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
    1 + R * (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance⁻¹ * R
  have hM₂_pd : M₂.PosDef := by
    have hinv_psd : (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance⁻¹.PosSemidef :=
      (sys.withSIFactor α₂ hα₂0 hα₂1).posDef_noiseSICovariance.inv.posSemidef
    have hsand_psd : (R * (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance⁻¹ * R).PosSemidef := by
      have h := hinv_psd.conjTranspose_mul_mul_same R
      rwa [hR_herm.eq] at h
    exact Matrix.PosDef.one.add_posSemidef hsand_psd
  have hA_le : sys.noiseSICovariance ≤ (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance := by
    rw [Matrix.le_iff]
    have hsub : (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance - sys.noiseSICovariance =
        ((α₂ - sys.siFactor) * sys.power) • sys.siCov := by
      simp only [noiseSICovariance_def, withSIFactor]
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_mul]
    rw [hsub]
    exact sys.siCov_posSemidef.smul (mul_nonneg (sub_nonneg.mpr hα) sys.power_pos.le)
  have hinv_le : (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance⁻¹ ≤ sys.noiseSICovariance⁻¹ :=
    sys.posDef_noiseSICovariance.inv_le_inv hA_le
  have hM_sub : (M₁ - M₂).PosSemidef := by
    have hsub : M₁ - M₂ =
        R * (sys.noiseSICovariance⁻¹ -
          (sys.withSIFactor α₂ hα₂0 hα₂1).noiseSICovariance⁻¹) * R := by
      simp only [M₁, M₂, add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    have h := (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same R
    rwa [hR_herm.eq] at h
  have hlog := hM₂_pd.log_re_det_le_of_sub_posSemidef hM_sub
  simp only [RCLike.re_eq_complex_re] at hlog
  have hdet₁ : (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det = M₁.det :=
    sys.det_one_add_sum_macCovTerm_eq hη s₀
  have hdet₂ : (1 + ∑ m : Fin (sys.withSIFactor α₂ hα₂0 hα₂1).M,
      (sys.withSIFactor α₂ hα₂0 hα₂1).macCovTerm η s₀ m).det = M₂.det :=
    (sys.withSIFactor α₂ hα₂0 hα₂1).det_one_add_sum_macCovTerm_eq hη s₀
  change Real.logb b (1 + ∑ m : Fin (sys.withSIFactor α₂ hα₂0 hα₂1).M,
      (sys.withSIFactor α₂ hα₂0 hα₂1).macCovTerm η s₀ m).det.re ≤
    Real.logb b (1 + ∑ m : Fin sys.M, sys.macCovTerm η s₀ m).det.re
  rw [hdet₁, hdet₂, Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos hb).le

end SIFactorAntitonicity

end SDMABackComSystem
end Papers.arxiv_2105_14830
