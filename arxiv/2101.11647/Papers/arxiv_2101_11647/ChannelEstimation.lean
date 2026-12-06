module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup

/-!
# Wireless LTI Plant Architecture, AoI Dynamics, Linear MMSE Estimation, and Co-Design Costs

Formalizes Sections II-A through II-C and the shared cost and Cesàro time-average primitives from
Sections III-A and III-B of `arXiv:2101.11647v1` on canonical `Mathlib` and `PaperLib` matrix
and probability carriers:

1. **Discrete-time LTI plant evolution and open-loop spectral instability**: single-step state
   transition `plantNextState` and spectral instability predicate `IsOpenLoopUnstable` implying
   failure of Schur stability.
2. **Analog uncoded MIMO channel, SNR, scheduling, and Age of Information (AoI)**: noisy channel
   reception `channelOutput`, Frobenius SNR `channelSNR`, binary and at-most-one scheduling
   constraints, reliable-transmission indicator `txIndicator`, AoI step `aoiStep` and trajectory
   `aoiSeq`, affine binary representation, and last reception epoch `lastRxEpoch`.
3. **Linear MMSE signal estimation over noisy fading channels**: linear MMSE gain matrix
   `mmseGain`, signal estimate `mmseEstimate`, estimation error `mmseError`, closed-form error
   covariance `mmseErrorCov` via `ProbabilityTheory.kalmanFilterGain` and
   `ProbabilityTheory.kalmanMeasUpdateCov`, unbiasedness, exact second-moment error covariance,
   derived orthogonality between estimate and error, and Gauss–Markov Loewner and trace MSE
   optimality on genuine probability spaces.
4. **Shared co-design cost, clamping, and Cesàro `limsup` primitives**: scheduled transmit power
   `scheduledPower`, proportionally fair logarithmic cost `logCost`, per-link communication cost
   `linkCommCost`, unit-interval clamping `clampUnit`, finite-horizon Cesàro mean `cesaroMean`,
   and extended-real / real long-term Cesàro upper limits `cesaroLimsup` and `cesaroLimsupReal`.

## Main declarations

- `Papers.arxiv_2101_11647.plantNextState`, `Papers.arxiv_2101_11647.IsOpenLoopUnstable`,
  `Papers.arxiv_2101_11647.not_isSchurStable_of_isOpenLoopUnstable`.
- `Papers.arxiv_2101_11647.channelOutput`, `Papers.arxiv_2101_11647.channelSNR`,
  `Papers.arxiv_2101_11647.snrIndicator`, `Papers.arxiv_2101_11647.IsBinarySchedule`,
  `Papers.arxiv_2101_11647.IsAtMostOneScheduled`, `Papers.arxiv_2101_11647.txIndicator`,
  `Papers.arxiv_2101_11647.aoiStep`, `Papers.arxiv_2101_11647.aoiSeq`,
  `Papers.arxiv_2101_11647.lastRxEpoch`.
- `Papers.arxiv_2101_11647.mmseGain`, `Papers.arxiv_2101_11647.mmseEstimate`,
  `Papers.arxiv_2101_11647.mmseError`, `Papers.arxiv_2101_11647.mmseErrorCov`,
  `Papers.arxiv_2101_11647.vecCov_mmseError_eq`,
  `Papers.arxiv_2101_11647.isVecUncorrelated_mmseEstimate_mmseError`,
  `Papers.arxiv_2101_11647.posSemidef_vecCov_linearEstimator_sub_mmseErrorCov`,
  `Papers.arxiv_2101_11647.trace_mmseErrorCov_le_vecCov_linearEstimator`.
- `Papers.arxiv_2101_11647.scheduledPower`, `Papers.arxiv_2101_11647.logCost`,
  `Papers.arxiv_2101_11647.linkCommCost`, `Papers.arxiv_2101_11647.clampUnit`,
  `Papers.arxiv_2101_11647.cesaroMean`, `Papers.arxiv_2101_11647.cesaroLimsup`,
  `Papers.arxiv_2101_11647.cesaroLimsupReal`.

## Source correspondence

Compiled source `IEEE_TCOM_V2_JH.tex` (`arXiv:2101.11647v1`):
- Eq. (1) (Sec. II-A, line 183): `plantNextState`, `IsOpenLoopUnstable`,
  `not_isSchurStable_of_isOpenLoopUnstable`.
- Eq. (2) (Sec. II-B, line 204): `channelOutput`.
- Eq. (3) (Sec. II-B, line 208): `channelSNR`, `snrIndicator`.
- Eqs. (26d)–(26e) (Sec. II-B & III-A, lines 212, 371–372):
  `IsBinarySchedule`, `IsAtMostOneScheduled`, `txIndicator`.
- Eq. (4) (Sec. II-B, line 217; Sec. II-D, line 238): `aoiStep`, `aoiSeq`,
  `aoiStep_eq_one_add_sub_mul`, `lastRxEpoch`.
- Eqs. (5)–(7) (Sec. II-C, lines 226–234): `mmseGain`,
  `mmseEstimate`, `mmseError`, `mmseErrorCov`, `vecCov_mmseError_eq`,
  `isVecUncorrelated_mmseEstimate_mmseError`,
  `posSemidef_vecCov_linearEstimator_sub_mmseErrorCov`,
  `trace_mmseErrorCov_le_vecCov_linearEstimator`.
- Eq. (22) and Sec. III-B clamping/time-average definitions (lines 338–340, 426):
  `scheduledPower`, `logCost`, `linkCommCost`, `clampUnit`, `cesaroMean`, `cesaroLimsup`,
  `cesaroLimsupReal`.

## Formalization notes

None in Sections II-A through II-C (noting the routine column-vector outer-product convention
$\mathbb{E}[n n^\top] = N_0 I$ for row-transposed notation $\mathbb{E}[n^\top n] = N_0 I$ in
Section II-B).
-/

public section

namespace Papers.arxiv_2101_11647

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

/-! ### Section II-A: Discrete-time LTI plant dynamics and open-loop instability -/

section PlantDynamics
variable {d p : Type*}

/-- Single-step discrete-time linear time-invariant (LTI) plant state transition
$x_{k+1} = A x_k + B u_k + w_k$. -/
@[expose]
def plantNextState [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (x : d → ℝ) (u : p → ℝ) (w : d → ℝ) : d → ℝ :=
  A *ᵥ x + B *ᵥ u + w

/-- Definitional formula for `plantNextState`. -/
theorem plantNextState_def [Fintype d] [Fintype p] (A : Matrix d d ℝ) (B : Matrix d p ℝ)
    (x : d → ℝ) (u : p → ℝ) (w : d → ℝ) :
    plantNextState A B x u w = A *ᵥ x + B *ᵥ u + w := rfl

@[simp, grind =] lemma plantNextState_apply [Fintype d] [Fintype p] (A : Matrix d d ℝ)
    (B : Matrix d p ℝ) (x : d → ℝ) (u : p → ℝ) (w : d → ℝ) (j : d) :
    plantNextState A B x u w j = (A *ᵥ x) j + (B *ᵥ u) j + w j := rfl

/-- Open-loop spectral instability of a real state transition matrix $A$: its complexified spectral
radius strictly exceeds $1$. -/
@[expose]
def IsOpenLoopUnstable [Fintype d] (A : Matrix d d ℝ) : Prop :=
  1 < spectralRadius ℂ (A.map Complex.ofRealHom)

/-- Definitional characterization of `IsOpenLoopUnstable`. -/
theorem isOpenLoopUnstable_def [Fintype d] (A : Matrix d d ℝ) :
    IsOpenLoopUnstable A = (1 < spectralRadius ℂ (A.map Complex.ofRealHom)) := rfl

@[simp, grind =] lemma isOpenLoopUnstable_iff [Fintype d] {A : Matrix d d ℝ} :
    IsOpenLoopUnstable A ↔ 1 < spectralRadius ℂ (A.map Complex.ofRealHom) := Iff.rfl

/-- Every open-loop spectrally unstable matrix on a nonempty state index type fails Schur
stability. -/
theorem not_isSchurStable_of_isOpenLoopUnstable [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : IsOpenLoopUnstable A) : ¬ A.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_spectralRadius_lt_one]; exact not_lt_of_gt hA

end PlantDynamics

/-! ### Section II-B: Analog uncoded MIMO channel, SNR, scheduling, and Age of Information -/

section ChannelAndAoI
variable {ι m : Type*}

/-- Received analog uncoded MIMO signal $y = \sqrt{P}\,C H q + n$. -/
@[expose]
noncomputable def channelOutput [Fintype ι] (P : ℝ) (C H : Matrix ι ι ℝ)
    (q n : ι → ℝ) : ι → ℝ :=
  Real.sqrt P • (C *ᵥ (H *ᵥ q)) + n

/-- Definitional formula for `channelOutput`. -/
theorem channelOutput_def [Fintype ι] (P : ℝ) (C H : Matrix ι ι ℝ) (q n : ι → ℝ) :
    channelOutput P C H q n = Real.sqrt P • (C *ᵥ (H *ᵥ q)) + n := rfl

@[simp, grind =] lemma channelOutput_apply [Fintype ι] (P : ℝ) (C H : Matrix ι ι ℝ)
    (q n : ι → ℝ) (j : ι) :
    channelOutput P C H q n j = Real.sqrt P * (C *ᵥ (H *ᵥ q)) j + n j := rfl

/-- Full-observation specialization $C = I$ of `channelOutput`: $y = \sqrt{P}\,H q + n$. -/
@[simp, grind =] lemma channelOutput_one [Fintype ι] [DecidableEq ι] (P : ℝ) (H : Matrix ι ι ℝ)
    (q n : ι → ℝ) : channelOutput P 1 H q n = (Real.sqrt P • H) *ᵥ q + n := by
  simp [channelOutput_def, Matrix.smul_mulVec]

/-- Receiver signal-to-noise ratio $\mathrm{SNR} = P \|H\|_F^2 / N_0$. -/
@[expose]
noncomputable def channelSNR [Fintype ι] (P : ℝ) (H : Matrix ι ι ℝ) (N₀ : ℝ) : ℝ :=
  P * ‖H‖ ^ 2 / N₀

/-- Definitional formula for `channelSNR`. -/
theorem channelSNR_def [Fintype ι] (P : ℝ) (H : Matrix ι ι ℝ) (N₀ : ℝ) :
    channelSNR P H N₀ = P * ‖H‖ ^ 2 / N₀ := rfl

/-- Nonnegativity of `channelSNR` for nonnegative transmit power $P \ge 0$ and noise variance
$N_0 > 0$. -/
theorem channelSNR_nonneg [Fintype ι] {P : ℝ} (hP : 0 ≤ P) (H : Matrix ι ι ℝ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) : 0 ≤ channelSNR P H N₀ :=
  div_nonneg (mul_nonneg hP (sq_nonneg ‖H‖)) hN₀.le

/-- Threshold characterization of `channelSNR` for $N_0 > 0$ and nonzero channel $H \ne 0$. -/
theorem snrTh_le_channelSNR_iff [Fintype ι] {P snrTh N₀ : ℝ} {H : Matrix ι ι ℝ}
    (hN₀ : 0 < N₀) (hH : 0 < ‖H‖ ^ 2) :
    snrTh ≤ channelSNR P H N₀ ↔ snrTh * N₀ / ‖H‖ ^ 2 ≤ P := by
  rw [channelSNR_def, le_div_iff₀ hN₀, div_le_iff₀ hH, mul_comm P]

/-- Successful-decoding SNR indicator $\mathbb{I}_{\{\mathrm{SNR} \ge \mathrm{SNR}_{\mathrm{th}}\}}
\in \{0, 1\}$. -/
@[expose]
noncomputable def snrIndicator (snr snrTh : ℝ) : ℝ :=
  if snrTh ≤ snr then 1 else 0

/-- Definitional formula for `snrIndicator`. -/
theorem snrIndicator_def (snr snrTh : ℝ) :
    snrIndicator snr snrTh = if snrTh ≤ snr then 1 else 0 := rfl

@[simp] lemma snrIndicator_of_le {snr snrTh : ℝ} (h : snrTh ≤ snr) :
    snrIndicator snr snrTh = 1 := by simp [snrIndicator_def, h]

@[simp] lemma snrIndicator_of_lt {snr snrTh : ℝ} (h : snr < snrTh) :
    snrIndicator snr snrTh = 0 := by simp [snrIndicator_def, not_le_of_gt h]

/-- Binary scheduling vector predicate $\alpha_i \in \{0, 1\}$ for all $i \in \mathcal{M}$. -/
@[expose]
def IsBinarySchedule (α : m → ℝ) : Prop := ∀ i, α i = 0 ∨ α i = 1

/-- Definitional characterization of `IsBinarySchedule`. -/
theorem isBinarySchedule_def (α : m → ℝ) : IsBinarySchedule α = ∀ i, α i = 0 ∨ α i = 1 := rfl

@[simp, grind =] lemma isBinarySchedule_iff {α : m → ℝ} :
    IsBinarySchedule α ↔ ∀ i, α i = 0 ∨ α i = 1 := Iff.rfl

/-- Single-channel contention constraint $\sum_{i \in \mathcal{M}} \alpha_i \le 1$. -/
@[expose]
def IsAtMostOneScheduled [Fintype m] (α : m → ℝ) : Prop := ∑ i, α i ≤ 1

/-- Definitional characterization of `IsAtMostOneScheduled`. -/
theorem isAtMostOneScheduled_def [Fintype m] (α : m → ℝ) :
    IsAtMostOneScheduled α = (∑ i, α i ≤ 1) := rfl

@[simp, grind =] lemma isAtMostOneScheduled_iff [Fintype m] {α : m → ℝ} :
    IsAtMostOneScheduled α ↔ ∑ i, α i ≤ 1 := Iff.rfl

/-- Effective reliable-transmission indicator
$\xi = \alpha\,\mathbb{I}_{\{\mathrm{SNR} \ge \mathrm{SNR}_{\mathrm{th}}\}}$. -/
@[expose]
noncomputable def txIndicator (α snr snrTh : ℝ) : ℝ := α * snrIndicator snr snrTh

/-- Definitional formula for `txIndicator`. -/
theorem txIndicator_def (α snr snrTh : ℝ) :
    txIndicator α snr snrTh = α * snrIndicator snr snrTh := rfl

/-- When the SNR reliability constraint $\mathrm{SNR}_{\mathrm{th}} \le \mathrm{SNR}$ holds, the
transmission indicator equals the scheduling variable $\alpha$. -/
@[simp] lemma txIndicator_eq_of_snr_ge (α : ℝ) {snr snrTh : ℝ} (h : snrTh ≤ snr) :
    txIndicator α snr snrTh = α := by rw [txIndicator_def, snrIndicator_of_le h, mul_one]

/-- Channel-SNR specialization: when
$\mathrm{SNR}_{\mathrm{th}} \le \mathrm{channelSNR}\,P\,H\,N_0$, the reliable-transmission
indicator equals the scheduling variable $\alpha$. -/
theorem txIndicator_channelSNR_eq_of_ge [Fintype ι] (α P : ℝ) (H : Matrix ι ι ℝ)
    {N₀ snrTh : ℝ} (h : snrTh ≤ channelSNR P H N₀) :
    txIndicator α (channelSNR P H N₀) snrTh = α :=
  txIndicator_eq_of_snr_ge α h

/-- If $\alpha \in \{0, 1\}$, then `txIndicator α snr snrTh` also takes values in $\{0, 1\}$. -/
theorem txIndicator_eq_zero_or_one {α : ℝ} (hα : α = 0 ∨ α = 1) (snr snrTh : ℝ) :
    txIndicator α snr snrTh = 0 ∨ txIndicator α snr snrTh = 1 := by
  rcases hα with rfl | rfl
  · left; simp [txIndicator_def]
  · by_cases h : snrTh ≤ snr
    · right; simp [h]
    · left; simp [txIndicator_def, snrIndicator_def, h]

/-- Single-step Age-of-Information (AoI) update: resets to $1$ on successful reception
($\xi \ne 0$) and increments to $1 + \beta_{\mathrm{prev}}$ otherwise ($\xi = 0$). -/
@[expose]
noncomputable def aoiStep (ξ βPrev : ℝ) : ℝ :=
  if ξ = 0 then 1 + βPrev else 1

/-- Definitional formula for `aoiStep`. -/
theorem aoiStep_def (ξ βPrev : ℝ) : aoiStep ξ βPrev = if ξ = 0 then 1 + βPrev else 1 := rfl

@[simp] lemma aoiStep_zero (βPrev : ℝ) : aoiStep 0 βPrev = 1 + βPrev := by simp [aoiStep_def]

@[simp] lemma aoiStep_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (βPrev : ℝ) : aoiStep ξ βPrev = 1 := by
  simp [aoiStep_def, hξ]

/-- Strict positivity $1 \le \beta_k$ of `aoiStep` whenever $\beta_{k-1} \ge 0$. -/
theorem one_le_aoiStep (ξ : ℝ) {βPrev : ℝ} (hβ : 0 ≤ βPrev) : 1 ≤ aoiStep ξ βPrev := by
  by_cases hξ : ξ = 0
  · simp [aoiStep_def, hξ, hβ]
  · simp [hξ]

/-- Affine representation $\beta_k = (1 + \beta_{k-1}) - \xi_k \beta_{k-1}$ for binary
transmission indicators $\xi_k \in \{0, 1\}$. -/
theorem aoiStep_eq_one_add_sub_mul {ξ : ℝ} (hξ : ξ = 0 ∨ ξ = 1) (βPrev : ℝ) :
    aoiStep ξ βPrev = (1 + βPrev) - ξ * βPrev := by
  rcases hξ with rfl | rfl <;> simp [aoiStep_def]

/-- Sequential AoI trajectory $\beta_k$ driven by transmission indicator sequence $\xi$ from
initial age $\beta_0$. -/
@[expose]
noncomputable def aoiSeq (ξ : ℕ → ℝ) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => aoiStep (ξ (k + 1)) (aoiSeq ξ β₀ k)

@[simp, grind =] lemma aoiSeq_zero (ξ : ℕ → ℝ) (β₀ : ℝ) : aoiSeq ξ β₀ 0 = β₀ := rfl
@[simp, grind =] lemma aoiSeq_succ (ξ : ℕ → ℝ) (β₀ : ℝ) (k : ℕ) :
    aoiSeq ξ β₀ (k + 1) = aoiStep (ξ (k + 1)) (aoiSeq ξ β₀ k) := rfl

/-- If $\beta_0 \ge 1$, then $\beta_k \ge 1$ at every epoch $k \in \mathbb{N}$. -/
theorem one_le_aoiSeq (ξ : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) : ∀ k, 1 ≤ aoiSeq ξ β₀ k
  | 0 => hβ₀
  | k + 1 => one_le_aoiStep (ξ (k + 1)) (by linarith [one_le_aoiSeq ξ hβ₀ k])

/-- Timestamp $\tilde{n}_l = k' - \beta + 1$ of the latest received update at epoch $k'$. -/
@[expose]
def lastRxEpoch (k' β : ℝ) : ℝ := k' - β + 1

/-- Definitional formula for `lastRxEpoch`. -/
theorem lastRxEpoch_def (k' β : ℝ) : lastRxEpoch k' β = k' - β + 1 := rfl

@[simp, grind =] lemma lastRxEpoch_apply (k' β : ℝ) : lastRxEpoch k' β = k' - β + 1 := rfl

/-- If slot $k_0 \ge 1$ had a successful reception ($\xi_{k_0} \ne 0$) and all subsequent slots up
to $k'$ were idle ($\xi_t = 0$ for $k_0 < t \le k'$), then `lastRxEpoch` recovers $k_0$. -/
theorem lastRxEpoch_aoiSeq_eq {ξ : ℕ → ℝ} (β₀ : ℝ) {k₀ k' : ℕ} (hk₀ : 1 ≤ k₀) (hle : k₀ ≤ k')
    (hrx : ξ k₀ ≠ 0) (hidle : ∀ t, k₀ < t → t ≤ k' → ξ t = 0) :
    lastRxEpoch (k' : ℝ) (aoiSeq ξ β₀ k') = (k₀ : ℝ) := by
  suffices ∀ d, k₀ + d ≤ k' → aoiSeq ξ β₀ (k₀ + d) = (d : ℝ) + 1 by
    have hk' : k₀ + (k' - k₀) = k' := Nat.add_sub_of_le hle
    rw [lastRxEpoch_def, ← hk', this (k' - k₀) (hk'.le)]; push_cast; ring
  intro d hd; induction d with
  | zero => obtain ⟨m, rfl⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
            simp [aoiStep_of_ne_zero hrx]
  | succ d ih =>
    rw [Nat.add_succ, aoiSeq_succ, hidle (k₀ + d + 1) (by omega) (by omega), aoiStep_zero,
      ih (by omega)]
    push_cast; ring

end ChannelAndAoI

/-! ### Section II-C: Linear MMSE signal estimation over noisy fading channels -/

section LinearMMSE

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Linear MMSE filter gain matrix
$G = \sqrt{P}\,\mathcal{S}_q H^\top (P H \mathcal{S}_q H^\top + N_0 I)^{-1}$, defined directly via
`ProbabilityTheory.kalmanFilterGain` with effective observation matrix $\sqrt{P}\,H$ and noise
covariance $N_0 I$. -/
@[expose]
noncomputable def mmseGain (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) : Matrix ι ι ℝ :=
  kalmanFilterGain (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq

/-- Definitional bridge from `mmseGain` to `ProbabilityTheory.kalmanFilterGain`. -/
theorem mmseGain_def (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    mmseGain P Sq H N₀ = kalmanFilterGain (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq := rfl

/-- Explicit matrix formula
$G = \sqrt{P}\,\mathcal{S}_q H^\top (P (H \mathcal{S}_q H^\top) + N_0 I)^{-1}$ when $P \ge 0$. -/
theorem mmseGain_eq_explicit {P : ℝ} (hP : 0 ≤ P) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    mmseGain P Sq H N₀ =
      Real.sqrt P • (Sq * Hᵀ * (P • (H * Sq * Hᵀ) + N₀ • (1 : Matrix ι ι ℝ))⁻¹) := by
  have hHP : (Real.sqrt P • H) * Sq * (Real.sqrt P • H)ᵀ = P • (H * Sq * Hᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt hP, Matrix.mul_assoc]
  rw [mmseGain_def, kalmanFilterGain_def, hHP, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Strict positive definiteness of the MMSE innovation covariance
$(\sqrt{P}\,H)\mathcal{S}_q(\sqrt{P}\,H)^\top + N_0 I$ for $\mathcal{S}_q \succeq 0$ and
$N_0 > 0$. -/
theorem posDef_mmseInnovCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    (kalmanInnovCov (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq).PosDef :=
  posDef_kalmanInnovCov (Real.sqrt P • H) hSq (Matrix.PosDef.one.smul hN₀)

/-- Linear MMSE signal estimate $\bar{q} = G y$. -/
@[expose]
noncomputable def mmseEstimate (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (y : ι → ℝ) : ι → ℝ :=
  mmseGain P Sq H N₀ *ᵥ y

/-- Definitional formula for `mmseEstimate`. -/
theorem mmseEstimate_def (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (y : ι → ℝ) :
    mmseEstimate P Sq H N₀ y = mmseGain P Sq H N₀ *ᵥ y := rfl

@[simp, grind =]
lemma mmseEstimate_apply (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (y : ι → ℝ) (j : ι) :
    mmseEstimate P Sq H N₀ y j = (mmseGain P Sq H N₀ *ᵥ y) j := rfl

/-- Linear MMSE estimation error $v = \bar{q} - q$, so that $\bar{q} = q + v$. -/
@[expose]
noncomputable def mmseError (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (q y : ι → ℝ) : ι → ℝ :=
  mmseEstimate P Sq H N₀ y - q

/-- Definitional formula for `mmseError`. -/
theorem mmseError_def (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (q y : ι → ℝ) :
    mmseError P Sq H N₀ q y = mmseEstimate P Sq H N₀ y - q := rfl

/-- Additive decomposition $\bar{q} = q + v$ between signal, estimate, and MMSE error. -/
@[simp]
theorem add_mmseError_eq_mmseEstimate (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) (q y : ι → ℝ) :
    q + mmseError P Sq H N₀ q y = mmseEstimate P Sq H N₀ y :=
  add_sub_cancel q (mmseEstimate P Sq H N₀ y)

/-- Closed-form MMSE error covariance matrix
$V = \mathcal{S}_q - G \sqrt{P}\,H \mathcal{S}_q$. -/
@[expose]
noncomputable def mmseErrorCov (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) : Matrix ι ι ℝ :=
  Sq - mmseGain P Sq H N₀ * (Real.sqrt P • H) * Sq

/-- Definitional formula for `mmseErrorCov`. -/
theorem mmseErrorCov_def (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    mmseErrorCov P Sq H N₀ = Sq - mmseGain P Sq H N₀ * (Real.sqrt P • H) * Sq := rfl

/-- Identification of `mmseErrorCov` with `ProbabilityTheory.kalmanMeasUpdateCov`. -/
theorem mmseErrorCov_eq_kalmanMeasUpdateCov (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    mmseErrorCov P Sq H N₀ =
      kalmanMeasUpdateCov (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq :=
  (kalmanMeasUpdateCov_eq_sub (Real.sqrt P • H) (N₀ • (1 : Matrix ι ι ℝ)) Sq).symm

/-- Positive semidefiniteness of `mmseErrorCov` for $\mathcal{S}_q \succeq 0$ and $N_0 > 0$. -/
theorem posSemidef_mmseErrorCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    (mmseErrorCov P Sq H N₀).PosSemidef := by
  rw [mmseErrorCov_eq_kalmanMeasUpdateCov]
  exact posSemidef_kalmanMeasUpdateCov (Real.sqrt P • H) hSq (Matrix.PosDef.one.smul hN₀)

/-- Loewner variance reduction $\mathcal{S}_q - V \succeq 0$: MMSE estimation never increases
covariance relative to the prior $\mathcal{S}_q$. -/
theorem posSemidef_sub_mmseErrorCov (P : ℝ) {Sq : Matrix ι ι ℝ} (hSq : Sq.PosSemidef)
    (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    (Sq - mmseErrorCov P Sq H N₀).PosSemidef := by
  have hR : (N₀ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hN₀
  rw [mmseErrorCov_eq_kalmanMeasUpdateCov, kalmanMeasUpdateCov_eq_sub_quad _ hSq hR, sub_sub_cancel]
  exact (posDef_kalmanInnovCov (Real.sqrt P • H) hSq hR).posSemidef.mul_mul_conjTranspose_same _

/-- Exact error covariance matrix of an arbitrary linear estimator $L y - q$ on a probability
space $(\Omega, \mu)$ with uncorrelated $L^2(\mu)$ signal $q$ and noise $n$. -/
theorem vecCov_linearEstimator_error {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : Ω → ι → ℝ} (hq : ∀ i, MemLp (fun ω ↦ q ω i) 2 μ)
    (hn : ∀ i, MemLp (fun ω ↦ n ω i) 2 μ) (hqn : IsVecUncorrelated μ q n)
    (P : ℝ) (H L : Matrix ι ι ℝ) :
    vecCov μ (fun ω ↦ L *ᵥ channelOutput P 1 H (q ω) (n ω) - q ω) =
      (1 - L * (Real.sqrt P • H)) * vecCov μ q * (1 - L * (Real.sqrt P • H))ᵀ +
        L * vecCov μ n * Lᵀ := by
  set M : Matrix ι ι ℝ := Real.sqrt P • H
  have hlin : (fun ω ↦ L *ᵥ channelOutput P 1 H (q ω) (n ω) - q ω) =
      fun ω ↦ -((1 - L * M) *ᵥ q ω) + L *ᵥ n ω := by
    ext ω i
    simp only [channelOutput_one, M, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hA : ∀ i, MemLp (fun ω ↦ (-((1 - L * M) *ᵥ q ω)) i) 2 μ :=
    fun i ↦ (memLp_mulVec (1 - L * M) hq i).neg
  have hB : ∀ i, MemLp (fun ω ↦ (L *ᵥ n ω) i) 2 μ := memLp_mulVec L hn
  have hunc : IsVecUncorrelated μ (fun ω ↦ -((1 - L * M) *ᵥ q ω)) (fun ω ↦ L *ᵥ n ω) :=
    isVecUncorrelated_neg_left
      (isVecUncorrelated_mulVec_right (memLp_mulVec (1 - L * M) hq) hn
        (isVecUncorrelated_mulVec_left hq hn hqn (1 - L * M)) L)
  have hnegCov : vecCov μ (fun ω ↦ -((1 - L * M) *ᵥ q ω)) =
      vecCov μ (fun ω ↦ (1 - L * M) *ᵥ q ω) := by
    have hneg1 : (fun ω ↦ -((1 - L * M) *ᵥ q ω)) =
        fun ω ↦ (-1 : Matrix ι ι ℝ) *ᵥ ((1 - L * M) *ᵥ q ω) := by
      ext ω i; rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hneg1, vecCov_mulVec (-1) (memLp_mulVec (1 - L * M) hq)]
    simp
  rw [hlin, vecCov_add_of_isVecUncorrelated hA hB hunc, hnegCov,
    vecCov_mulVec (1 - L * M) hq, vecCov_mulVec L hn]

/-- Unbiasedness of `mmseEstimate` and `mmseError` for zero-mean integrable signal and noise. -/
theorem vecMean_mmseEstimate_and_mmseError_eq_zero {μ : Measure Ω}
    {q n : Ω → ι → ℝ} (hq : ∀ i, Integrable (fun ω ↦ q ω i) μ)
    (hn : ∀ i, Integrable (fun ω ↦ n ω i) μ)
    (hq0 : vecMean μ q = 0) (hn0 : vecMean μ n = 0)
    (P : ℝ) (Sq H : Matrix ι ι ℝ) (N₀ : ℝ) :
    vecMean μ (fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω))) = 0 ∧
      vecMean μ (fun ω ↦ mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω))) = 0 := by
  have hy : ∀ i, Integrable (fun ω ↦ channelOutput P 1 H (q ω) (n ω) i) μ := by
    intro i
    simp only [channelOutput_one, Pi.add_apply]
    refine Integrable.add ?_ (hn i)
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hq j).const_mul _
  have hy0 : vecMean μ (fun ω ↦ channelOutput P 1 H (q ω) (n ω)) = 0 := by
    have hMq : ∀ i, Integrable (fun ω ↦ ((Real.sqrt P • H) *ᵥ q ω) i) μ := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact integrable_finsetSum Finset.univ fun j _ ↦ (hq j).const_mul _
    simp_rw [channelOutput_one]
    rw [vecMean_add hMq hn, vecMean_mulVec (Real.sqrt P • H) hq, hq0, hn0, Matrix.mulVec_zero,
      add_zero]
  have hest : vecMean μ (fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω))) = 0 := by
    simp_rw [mmseEstimate_def]
    rw [vecMean_mulVec _ hy, hy0, Matrix.mulVec_zero]
  refine ⟨hest, ?_⟩
  have hest_int : ∀ i,
      Integrable (fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω)) i) μ := by
    intro i
    simp only [mmseEstimate_def, Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hy j).const_mul _
  simp_rw [mmseError_def]
  rw [vecMean_sub hest_int hq, hest, hq0, sub_zero]

/-- **Exact MMSE estimation error covariance**: for uncorrelated $L^2(\mu)$ signal $q$ with
covariance $\mathcal{S}_q$ and channel noise $n$ with covariance $N_0 I$ ($N_0 > 0$), the
covariance matrix of `mmseError` equals `mmseErrorCov P Sq H N₀`. -/
theorem vecCov_mmseError_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : Ω → ι → ℝ} (hq : ∀ i, MemLp (fun ω ↦ q ω i) 2 μ)
    (hn : ∀ i, MemLp (fun ω ↦ n ω i) 2 μ) (hqn : IsVecUncorrelated μ q n)
    (P : ℝ) {Sq : Matrix ι ι ℝ} (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (hSq_eq : vecCov μ q = Sq) (hn_eq : vecCov μ n = N₀ • (1 : Matrix ι ι ℝ)) :
    vecCov μ (fun ω ↦ mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω))) =
      mmseErrorCov P Sq H N₀ := by
  have hSq : Sq.PosSemidef := hSq_eq ▸ posSemidef_vecCov hq
  have hR : (N₀ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hN₀
  simp_rw [mmseError_def, mmseEstimate_def]
  rw [vecCov_linearEstimator_error hq hn hqn P H (mmseGain P Sq H N₀), hSq_eq, hn_eq,
    mmseGain_def, ← kalmanMeasUpdateCov_eq_joseph (Real.sqrt P • H) hSq hR,
    ← mmseErrorCov_eq_kalmanMeasUpdateCov]

/-- **MMSE orthogonality principle** (derived from the gain formula without assuming
orthogonality): on a finite-measure space, `mmseEstimate` and `mmseError` are coordinatewise
uncorrelated whenever $\mathrm{Cov}(q) = \mathcal{S}_q$, $\mathrm{Cov}(n) = N_0 I$ ($N_0 > 0$),
and $q, n$ are uncorrelated in $L^2(\mu)$. -/
theorem isVecUncorrelated_mmseEstimate_mmseError {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : Ω → ι → ℝ} (hq : ∀ i, MemLp (fun ω ↦ q ω i) 2 μ)
    (hn : ∀ i, MemLp (fun ω ↦ n ω i) 2 μ) (hqn : IsVecUncorrelated μ q n)
    (P : ℝ) {Sq : Matrix ι ι ℝ} (H : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (hSq_eq : vecCov μ q = Sq) (hn_eq : vecCov μ n = N₀ • (1 : Matrix ι ι ℝ)) :
    IsVecUncorrelated μ
      (fun ω ↦ mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω)))
      (fun ω ↦ mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω))) := by
  set M : Matrix ι ι ℝ := Real.sqrt P • H
  set R : Matrix ι ι ℝ := N₀ • (1 : Matrix ι ι ℝ)
  set G : Matrix ι ι ℝ := mmseGain P Sq H N₀
  have hSq : Sq.PosSemidef := hSq_eq ▸ posSemidef_vecCov hq
  have hR : R.PosDef := Matrix.PosDef.one.smul hN₀
  have hGS : G * kalmanInnovCov M R Sq = Sq * Mᵀ :=
    kalmanFilterGain_mul_kalmanInnovCov M (isUnit_kalmanInnovCov M hSq hR)
  have hcancel : G * (M * Sq * Mᵀ + R) - Sq * Mᵀ = 0 := by
    simpa [kalmanInnovCov_def] using sub_eq_zero.mpr hGS
  have hcross : (G * M - 1) * Sq * (G * M)ᵀ + G * R * Gᵀ = 0 := by
    calc
      (G * M - 1) * Sq * (G * M)ᵀ + G * R * Gᵀ
          = (G * (M * Sq * Mᵀ + R) - Sq * Mᵀ) * Gᵀ := by
              simp only [Matrix.transpose_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
                Matrix.one_mul, Matrix.mul_assoc]
              abel
      _ = 0 := by rw [hcancel, Matrix.zero_mul]
  intro i j
  have hy_eq : ∀ ω, mmseEstimate P Sq H N₀ (channelOutput P 1 H (q ω) (n ω)) =
      (G * M) *ᵥ q ω + G *ᵥ n ω := fun ω ↦ by
    simp [mmseEstimate_def, G, M, channelOutput_one, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hv_eq : ∀ ω, mmseError P Sq H N₀ (q ω) (channelOutput P 1 H (q ω) (n ω)) =
      (G * M - 1) *ᵥ q ω + G *ᵥ n ω := fun ω ↦ by
    rw [mmseError_def, hy_eq ω]
    ext k
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply]
    ring
  simp_rw [hy_eq, hv_eq]
  have hqGM := memLp_mulVec (G * M) hq
  have hqGM1 := memLp_mulVec (G * M - 1) hq
  have hnG := memLp_mulVec G hn
  have hunc1 : IsVecUncorrelated μ (fun ω ↦ (G * M) *ᵥ q ω) (fun ω ↦ G *ᵥ n ω) :=
    isVecUncorrelated_mulVec_right hqGM hn
      (isVecUncorrelated_mulVec_left hq hn hqn (G * M)) G
  have hunc2 : IsVecUncorrelated μ (fun ω ↦ G *ᵥ n ω) (fun ω ↦ (G * M - 1) *ᵥ q ω) :=
    isVecUncorrelated_mulVec_right hnG hq
      (isVecUncorrelated_mulVec_left hn hq hqn.symm G) (G * M - 1)
  change cov[(fun ω ↦ ((G * M) *ᵥ q ω) i) + (fun ω ↦ (G *ᵥ n ω) i),
    (fun ω ↦ ((G * M - 1) *ᵥ q ω) j) + (fun ω ↦ (G *ᵥ n ω) j); μ] = 0
  rw [covariance_add_left (hqGM i) (hnG i) ((hqGM1 j).add (hnG j)),
    covariance_add_right (hqGM i) (hqGM1 j) (hnG j),
    covariance_add_right (hnG i) (hqGM1 j) (hnG j),
    hunc1 i j, hunc2 i j, add_zero, zero_add]
  have hcov_q : cov[fun ω ↦ ((G * M) *ᵥ q ω) i, fun ω ↦ ((G * M - 1) *ᵥ q ω) j; μ] =
      (((G * M) * Sq * (G * M - 1)ᵀ : Matrix ι ι ℝ)) i j := by
    let GM : Matrix ι ι ℝ := G * M
    let GM1 : Matrix ι ι ℝ := G * M - 1
    change cov[fun ω ↦ (GM *ᵥ q ω) i, fun ω ↦ (GM1 *ᵥ q ω) j; μ] = (GM * Sq * GM1ᵀ) i j
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [covariance_fun_sum_fun_sum (fun a ↦ (hq a).const_mul (GM i a))
      (fun b ↦ (hq b).const_mul (GM1 j b)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hab : cov[fun ω ↦ q ω a, fun ω ↦ q ω b; μ] = Sq a b := by
      rw [← hSq_eq]; rfl
    rw [covariance_const_mul_left, covariance_const_mul_right, hab]; ring
  have hcov_n : cov[fun ω ↦ (G *ᵥ n ω) i, fun ω ↦ (G *ᵥ n ω) j; μ] = (G * R * Gᵀ) i j := by
    have := congr_fun (congr_fun (vecCov_mulVec G hn) i) j
    rwa [vecCov_apply, hn_eq] at this
  rw [hcov_q, hcov_n]
  have htr := congr_arg Matrix.transpose hcross
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hSq.isHermitian.isSymm.eq, hR.isHermitian.isSymm.eq, Matrix.transpose_zero,
    Matrix.mul_assoc] at htr
  have hentry := congr_fun (congr_fun htr i) j
  simpa [Matrix.mul_assoc] using hentry

/-- **Gauss–Markov Loewner optimality of `mmseGain`**: for every linear estimator $L y$, its error
covariance exceeds `mmseErrorCov P Sq H N₀` by a positive-semidefinite matrix. -/
theorem posSemidef_vecCov_linearEstimator_sub_mmseErrorCov {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : Ω → ι → ℝ} (hq : ∀ i, MemLp (fun ω ↦ q ω i) 2 μ)
    (hn : ∀ i, MemLp (fun ω ↦ n ω i) 2 μ) (hqn : IsVecUncorrelated μ q n)
    (P : ℝ) {Sq : Matrix ι ι ℝ} (H L : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (hSq_eq : vecCov μ q = Sq) (hn_eq : vecCov μ n = N₀ • (1 : Matrix ι ι ℝ)) :
    (vecCov μ (fun ω ↦ L *ᵥ channelOutput P 1 H (q ω) (n ω) - q ω) -
      mmseErrorCov P Sq H N₀).PosSemidef := by
  have hSq : Sq.PosSemidef := hSq_eq ▸ posSemidef_vecCov hq
  have hR : (N₀ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hN₀
  rw [vecCov_linearEstimator_error hq hn hqn P H L, hSq_eq, hn_eq,
    joseph_completion_of_squares (Real.sqrt P • H) hSq hR L,
    mmseErrorCov_eq_kalmanMeasUpdateCov, add_sub_cancel_left]
  exact (posDef_kalmanInnovCov (Real.sqrt P • H) hSq hR).posSemidef.mul_mul_conjTranspose_same _

/-- **Mean-squared error trace optimality of `mmseGain`**: `mmseErrorCov` minimizes the trace of
the error covariance matrix (total MSE) over all linear estimators $L y$. -/
theorem trace_mmseErrorCov_le_vecCov_linearEstimator {μ : Measure Ω} [IsFiniteMeasure μ]
    {q n : Ω → ι → ℝ} (hq : ∀ i, MemLp (fun ω ↦ q ω i) 2 μ)
    (hn : ∀ i, MemLp (fun ω ↦ n ω i) 2 μ) (hqn : IsVecUncorrelated μ q n)
    (P : ℝ) {Sq : Matrix ι ι ℝ} (H L : Matrix ι ι ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (hSq_eq : vecCov μ q = Sq) (hn_eq : vecCov μ n = N₀ • (1 : Matrix ι ι ℝ)) :
    (mmseErrorCov P Sq H N₀).trace ≤
      (vecCov μ (fun ω ↦ L *ᵥ channelOutput P 1 H (q ω) (n ω) - q ω)).trace := by
  have hpsd :=
    posSemidef_vecCov_linearEstimator_sub_mmseErrorCov hq hn hqn P H L hN₀ hSq_eq hn_eq
  have htr : 0 ≤ (vecCov μ (fun ω ↦ L *ᵥ channelOutput P 1 H (q ω) (n ω) - q ω) -
      mmseErrorCov P Sq H N₀).trace := by
    rw [Matrix.trace]
    exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at htr

end LinearMMSE

/-! ### Shared Section III-A & III-B Cost, Clamping, and Cesàro Time-Average Primitives -/

section CostAndCesaro

variable {m : Type*}

/-- Scheduled transmit power $\hat{P} = \alpha P$. -/
@[expose]
def scheduledPower (α P : ℝ) : ℝ := α * P

/-- Definitional formula for `scheduledPower`. -/
theorem scheduledPower_def (α P : ℝ) : scheduledPower α P = α * P := rfl

@[simp, grind =]
lemma scheduledPower_apply (α P : ℝ) : scheduledPower α P = α * P := rfl

/-- Proportionally fair logarithmic cost function $\mathcal{G}(x) = \log(1 + x)$ for $x > -1$. -/
@[expose]
noncomputable def logCost (x : ℝ) : ℝ := Real.log (1 + x)

/-- Definitional formula for `logCost`. -/
theorem logCost_def (x : ℝ) : logCost x = Real.log (1 + x) := rfl

@[simp]
lemma logCost_zero : logCost 0 = 0 := by simp [logCost_def]

/-- Nonnegativity of `logCost x` for $x \ge 0$. -/
theorem logCost_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logCost x :=
  Real.log_nonneg (by linarith)

/-- Monotonicity of `logCost` on $(-1, \infty)$. -/
theorem logCost_le_logCost {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) : logCost x ≤ logCost y :=
  Real.log_le_log (by linarith) (by linarith)

/-- Per-link network communication cost
$\mathcal{C}_l(\bar{\beta}, \bar{\hat{P}}) = \omega_{\beta_l} \sum_i \log(1 + \bar{\beta}_i) +
\omega_{P_l} \sum_i \log(1 + \bar{\hat{P}}_i)$. -/
@[expose]
noncomputable def linkCommCost [Fintype m] (ωβ ωP : ℝ) (βBar PBar : m → ℝ) : ℝ :=
  ωβ * ∑ i, logCost (βBar i) + ωP * ∑ i, logCost (PBar i)

/-- Definitional formula for `linkCommCost`. -/
theorem linkCommCost_def [Fintype m] (ωβ ωP : ℝ) (βBar PBar : m → ℝ) :
    linkCommCost ωβ ωP βBar PBar =
      ωβ * ∑ i, logCost (βBar i) + ωP * ∑ i, logCost (PBar i) := rfl

/-- Unit-interval lower-bound clamping $\mathcal{G}_{\mathrm{lb}}(x) = \max(\min(x, 1), 0)$. -/
@[expose]
def clampUnit (x : ℝ) : ℝ := max (min x 1) 0

/-- Definitional formula for `clampUnit`. -/
theorem clampUnit_def (x : ℝ) : clampUnit x = max (min x 1) 0 := rfl

/-- `clampUnit x` is always nonnegative. -/
theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_right _ 0

/-- `clampUnit x` never exceeds $1$. -/
theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le (min_le_right x 1) zero_le_one

/-- Monotonicity of `clampUnit`. -/
theorem clampUnit_mono : Monotone clampUnit :=
  fun _ _ h ↦ max_le_max_right 0 (min_le_min_right 1 h)

@[simp]
lemma clampUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 := by
  rw [clampUnit_def, min_eq_left (by linarith), max_eq_right hx]

@[simp]
lemma clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit_def, min_eq_right hx, max_eq_left zero_le_one]

@[simp]
lemma clampUnit_of_mem_Icc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit_def, min_eq_left hx₁, max_eq_left hx₀]

/-- Finite-horizon $1$-indexed Cesàro mean $\frac{1}{K} \sum_{k=1}^K z_k$ for $K \ge 1$. -/
@[expose]
noncomputable def cesaroMean (z : ℕ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, z (k + 1)

/-- Definitional formula for `cesaroMean`. -/
theorem cesaroMean_def (z : ℕ → ℝ) (K : ℕ) :
    cesaroMean z K = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, z (k + 1) := rfl

/-- Pointwise monotonicity of `cesaroMean` for $1$-indexed sequences. -/
theorem cesaroMean_mono {u v : ℕ → ℝ} (h : ∀ k, u (k + 1) ≤ v (k + 1)) (K : ℕ) :
    cesaroMean u K ≤ cesaroMean v K := by
  rw [cesaroMean_def, cesaroMean_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ h k) (inv_nonneg.mpr (Nat.cast_nonneg K))

/-- Bounds $a \le \mathrm{cesaroMean}\,z\,K \le b$ for $K \ge 1$ when $a \le z_{k+1} \le b$. -/
theorem cesaroMean_mem_Icc {z : ℕ → ℝ} {a b : ℝ} (hlo : ∀ k, a ≤ z (k + 1))
    (hhi : ∀ k, z (k + 1) ≤ b) {K : ℕ} (hK : 1 ≤ K) :
    a ≤ cesaroMean z K ∧ cesaroMean z K ≤ b := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [cesaroMean_def]
  constructor
  · have hsum : (K : ℝ) * a ≤ ∑ k ∈ Finset.range K, z (k + 1) := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range K) (fun k _ ↦ hlo k)
    exact (le_inv_mul_iff₀ hKpos).mpr hsum
  · have hsum : ∑ k ∈ Finset.range K, z (k + 1) ≤ (K : ℝ) * b := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range K) (fun k _ ↦ hhi k)
    exact (inv_mul_le_iff₀ hKpos).mpr hsum

/-- Extended-real long-term Cesàro upper limit
$\bar{z} = \limsup_{K \to \infty} \frac{1}{K} \sum_{k=1}^K z_k \in [-\infty, +\infty]$, free of
totalized real-lattice defaults on unbounded sequences. -/
@[expose]
noncomputable def cesaroLimsup (z : ℕ → ℝ) : EReal :=
  Filter.limsup (fun K : ℕ ↦ (cesaroMean z K : EReal)) atTop

/-- Definitional formula for `cesaroLimsup`. -/
theorem cesaroLimsup_def (z : ℕ → ℝ) :
    cesaroLimsup z = Filter.limsup (fun K : ℕ ↦ (cesaroMean z K : EReal)) atTop := rfl

/-- Unconditional monotonicity of `cesaroLimsup` in `EReal`: if $u_k \le v_k$ for all $k \ge 1$,
then $\bar{u} \le \bar{v}$. -/
theorem cesaroLimsup_mono {u v : ℕ → ℝ} (h : ∀ k, u (k + 1) ≤ v (k + 1)) :
    cesaroLimsup u ≤ cesaroLimsup v :=
  Filter.limsup_le_limsup
    (Eventually.of_forall fun K ↦ EReal.coe_le_coe_iff.mpr (cesaroMean_mono h K))

/-- Real-valued long-term Cesàro upper limit $\limsup_{K \to \infty} \frac{1}{K} \sum_{k=1}^K z_k$
for bounded sequences. -/
@[expose]
noncomputable def cesaroLimsupReal (z : ℕ → ℝ) : ℝ :=
  Filter.limsup (cesaroMean z) atTop

/-- Definitional formula for `cesaroLimsupReal`. -/
theorem cesaroLimsupReal_def (z : ℕ → ℝ) :
    cesaroLimsupReal z = Filter.limsup (cesaroMean z) atTop := rfl

/-- Monotonicity of `cesaroLimsupReal` when `u` is bounded below and `v` is bounded above on
$k \ge 1$. -/
theorem cesaroLimsupReal_mono {u v : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ k, a ≤ u (k + 1)) (hv : ∀ k, v (k + 1) ≤ b)
    (h : ∀ᶠ K in atTop, cesaroMean u K ≤ cesaroMean v K) :
    cesaroLimsupReal u ≤ cesaroLimsupReal v := by
  have hev_u : ∀ᶠ K in atTop, a ≤ cesaroMean u K := by
    refine eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsum : (K : ℝ) * a ≤ ∑ k ∈ Finset.range K, u (k + 1) := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range K) (fun k _ ↦ hu k)
    exact (le_inv_mul_iff₀ hKpos).mpr hsum
  have hubdd : IsCoboundedUnder (· ≤ ·) atTop (cesaroMean u) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop hev_u
  have hvbdd : IsBoundedUnder (· ≤ ·) atTop (cesaroMean v) := by
    refine ⟨b, eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsum : ∑ k ∈ Finset.range K, v (k + 1) ≤ (K : ℝ) * b := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range K) (fun k _ ↦ hv k)
    exact (inv_mul_le_iff₀ hKpos).mpr hsum
  exact Filter.limsup_le_limsup h hubdd hvbdd

/-- Agreement `(cesaroLimsupReal z : EReal) = cesaroLimsup z` on every bounded sequence
$a \le z_{k+1} \le b$. -/
theorem coe_cesaroLimsupReal_eq_cesaroLimsup {z : ℕ → ℝ} {a b : ℝ}
    (hlo : ∀ k, a ≤ z (k + 1)) (hhi : ∀ k, z (k + 1) ≤ b) :
    (cesaroLimsupReal z : EReal) = cesaroLimsup z := by
  have hev_lo : ∀ᶠ K in atTop, a ≤ cesaroMean z K :=
    eventually_atTop.mpr ⟨1, fun K hK ↦ (cesaroMean_mem_Icc hlo hhi hK).1⟩
  have hev_hi : ∀ᶠ K in atTop, cesaroMean z K ≤ b :=
    eventually_atTop.mpr ⟨1, fun K hK ↦ (cesaroMean_mem_Icc hlo hhi hK).2⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (cesaroMean z) := ⟨b, hev_hi⟩
  have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop (cesaroMean z) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop hev_lo
  refine le_antisymm ?_ ?_
  · have hE_lo : (a : EReal) ≤ cesaroLimsup z := by
      rw [cesaroLimsup_def]
      exact Filter.le_limsup_of_frequently_le
        ((hev_lo.mono fun K hK ↦ EReal.coe_le_coe_iff.mpr hK).frequently)
    have hE_hi : cesaroLimsup z ≤ (b : EReal) := by
      rw [cesaroLimsup_def]
      exact Filter.limsup_le_of_le (by isBoundedDefault)
        (hev_hi.mono fun K hK ↦ EReal.coe_le_coe_iff.mpr hK)
    generalize hx : cesaroLimsup z = x at hE_lo hE_hi ⊢
    induction x using EReal.rec with
    | bot => exact absurd hE_lo (not_le_of_gt (EReal.bot_lt_coe a))
    | top => exact absurd hE_hi (not_le_of_gt (EReal.coe_lt_top b))
    | coe r =>
      rw [EReal.coe_le_coe_iff, cesaroLimsupReal_def,
        Filter.limsup_le_iff hbdd_below hbdd_above]
      intro y hy
      have hlt : cesaroLimsup z < (y : EReal) := by
        rw [hx]; exact EReal.coe_lt_coe_iff.mpr hy
      have hev := ((Filter.limsup_le_iff (f := atTop)
        (u := fun K ↦ (cesaroMean z K : EReal))).mp le_rfl) (y : EReal) hlt
      exact hev.mono fun K hK ↦ EReal.coe_lt_coe_iff.mp hK
  · rw [cesaroLimsup_def, Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact absurd hy not_lt_bot
    | coe d =>
      have hd : cesaroLimsupReal z < d := EReal.coe_lt_coe_iff.mp hy
      have hev := (Filter.limsup_le_iff hbdd_below hbdd_above).mp le_rfl d hd
      exact hev.mono fun K hK ↦ EReal.coe_lt_coe_iff.mpr hK
    | top => exact Eventually.of_forall fun K ↦ EReal.coe_lt_top (cesaroMean z K)

end CostAndCesaro

end Papers.arxiv_2101_11647
