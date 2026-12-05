module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.NormalApprox
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Basic

/-!
# MISOME-OFDM System Model, Precoding, Rates, and Secret-Key Protocol

This module formalizes Section II and Sections III.A--III.C of
`arXiv:2110.08707v1` (*Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by
M. Marzban, A. El Shafie, and N. Al-Dhahir).

## Main declarations

* `MisomeOfdmSystem`: parameters of a two-way uplink MISOME-OFDM wiretap system with $N$
  orthogonal sub-channels, cyclic prefix length $N_{\mathrm{cp}}$, $N_{\mathrm{A}}$ and
  $N_{\mathrm{B}}$ transmit antennas, $M$ non-colluding eavesdroppers, target rates
  $\mathcal{R}_{\mathrm{data}} = K \mathcal{R}_{\mathrm{key}}$, and key buffer size $Q_{\max}$.
* `SubchannelSplit`: partition of `Fin N` into data sub-channels $\mathcal{U}_{\mathrm{data}}$
  and secret-key sub-channels $\mathcal{U}_{\mathrm{key}} = \mathcal{U}_{\mathrm{data}}^c$.
* `receivedSignal`, `mrtPrecoder`, `channelDot_mul_star_eq_normSq`: baseband received signal
  $\mathbf{h}^\top \mathbf{p} x + n$ (Eq. (1)), Hermitian squared gain
  $(\mathbf{h}^\top \mathbf{p})(\mathbf{h}^\top \mathbf{p})^* = |\mathbf{h}^\top \mathbf{p}|^2$
  (Eq. (5)), and maximum-ratio transmission (MRT) precoder
  $\mathbf{p} = \mathbf{h}^* / \|\mathbf{h}\|$
  with unit-norm and Cauchy--Schwarz optimality theorems (`norm_mrtPrecoder_eq_one`,
  `normSq_channelDot_mrtPrecoder`, `normSq_channelDot_le_norm_sq`).
* `snrGap`: QAM SNR gap $\Gamma = \frac{\gamma_m}{3\gamma_c} (Q^{-1}(P_e / 4))^2$ (Eq. (6)) built on
  `InformationTheory.qInv` and inverted via `InformationTheory.qFunc`.
* `subchannelRate`, `approxDataSumRate`, `instantaneousSecrecyRate`: per-sub-channel rates
  (Eqs. (5), (7)), large-antenna approximations (Eqs. (8), (10), (22)), connection outage
  threshold equivalence (`approxDataSumRate_ge_iff`, Eqs. (9)--(11)), Eve's sum-rate log-product
  identity (`sum_eveSubchannelRate_eq`, Eq. (14)), and secrecy outage event equivalence
  (`instantaneousSecrecyRate_lt_iff`, Eqs. (12)--(13), (23)).
* `exactSelectionScore`, `highSnrSelectionRatio`, `selectTopSubchannels`,
  `le_of_mem_selectTopSubchannels`, `sum_selectTopSubchannels_max`: greedy and global optimality
  of top-$m$ sub-channel selection (Eqs. (4), (20)--(21)) and its high-SNR limit
  (`tendsto_scaled_exactSelectionScore_atTop`).
* `SlotRates`, `FixedSlotOutcome`, `fixedSchemeStep`, `fixedSchemeStep_otp_secrecyRate`,
  `fixedSchemeStep_wiretap_secrecyRate`: single-slot state transition and instantaneous secrecy
  rate of the fixed-allocation secret-key-assisted protocol (Eqs. (2)--(4), (9), (24)).

## Source correspondence

* `main.tex`: Section II (Eqs. (1)--(4), Figs. `figSharedOFDM` and
  `fig:flowChart`), Section III.A (Eqs. (5)--(11)), Section III.B (Eqs. (12)--(14)), and
  Section III.C (Eqs. (20)--(24)).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_08707/README.md` for source-text notes
(including the outer $1/(N + N_{\mathrm{cp}})$ factor in Eq. (12) and the SNR/block-length
discrepancies in Eqs. (22)--(23)).
-/

@[expose] public section

noncomputable section

open Filter Finset PaperLib Real
open scoped BigOperators Topology

namespace Papers.arxiv_2110_08707

/-! ### System parameters and OFDM sub-channel partitioning -/

/-- Parameters of the two-way MISOME-OFDM wiretap system in Section II (`Table:variables`). -/
@[ext]
structure MisomeOfdmSystem where
  /-- Total number of active OFDM sub-channels $N$. -/
  numSubchannels : ℕ
  /-- Cyclic prefix length $N_{\mathrm{cp}} \ge L$. -/
  cpLength : ℕ
  /-- Number of channel impulse response taps $L$. -/
  cirTaps : ℕ
  /-- Number of transmit antennas at Alice $N_{\mathrm{A}}$. -/
  aliceAntennas : ℕ
  /-- Number of transmit antennas at Bob $N_{\mathrm{B}}$. -/
  bobAntennas : ℕ
  /-- Number of non-colluding eavesdroppers $M$. -/
  numEves : ℕ
  /-- Target data rate $\mathcal{R}_{\mathrm{data}}$ (bits/channel use). -/
  targetDataRate : ℝ
  /-- Target secret-key rate $\mathcal{R}_{\mathrm{key}}$ (bits/channel use). -/
  targetKeyRate : ℝ
  /-- Packet size ratio $K = \mathcal{R}_{\mathrm{data}} / \mathcal{R}_{\mathrm{key}}$. -/
  keyRatio : ℕ
  /-- Maximum secret-key queue buffer capacity $Q_{\max}$. -/
  queueCapacity : ℕ
  /-- Positivity of total sub-channel count $N > 0$. -/
  numSubchannels_pos : 0 < numSubchannels
  /-- Cyclic prefix length dominates CIR tap count ($N_{\mathrm{cp}} \ge L$). -/
  cirTaps_le_cpLength : cirTaps ≤ cpLength
  /-- Positivity of transmit antenna counts and eavesdropper count. -/
  aliceAntennas_pos : 0 < aliceAntennas
  bobAntennas_pos : 0 < bobAntennas
  numEves_pos : 0 < numEves
  /-- Positivity of target rates and packet ratio $K \ge 1$. -/
  targetDataRate_pos : 0 < targetDataRate
  targetKeyRate_pos : 0 < targetKeyRate
  keyRatio_pos : 0 < keyRatio
  /-- Divisibility relation $\mathcal{R}_{\mathrm{data}} = K \mathcal{R}_{\mathrm{key}}$. -/
  rate_ratio_eq : targetDataRate = (keyRatio : ℝ) * targetKeyRate
  /-- Buffer capacity accommodates at least one data packet of keys ($K \le Q_{\max}$). -/
  keyRatio_le_queueCapacity : keyRatio ≤ queueCapacity

/-- OFDM block length $N + N_{\mathrm{cp}}$ including the cyclic prefix. -/
def MisomeOfdmSystem.ofdmBlockLength (sys : MisomeOfdmSystem) : ℕ :=
  sys.numSubchannels + sys.cpLength

/-- Definitional unfolding for `MisomeOfdmSystem.ofdmBlockLength`. -/
theorem MisomeOfdmSystem.ofdmBlockLength_def (sys : MisomeOfdmSystem) :
    sys.ofdmBlockLength = sys.numSubchannels + sys.cpLength :=
  rfl

/-- The OFDM block length $N + N_{\mathrm{cp}}$ is strictly positive. -/
theorem MisomeOfdmSystem.ofdmBlockLength_pos (sys : MisomeOfdmSystem) :
    0 < sys.ofdmBlockLength :=
  Nat.add_pos_left sys.numSubchannels_pos sys.cpLength

/-- Partition of the $N$ OFDM sub-channels into data sub-channels $\mathcal{U}_{\mathrm{data}}$
and secret-key sub-channels $\mathcal{U}_{\mathrm{key}} = \mathcal{U}_{\mathrm{data}}^c$. -/
@[ext]
structure SubchannelSplit (N : ℕ) where
  /-- Subset $\mathcal{U}_{\mathrm{data}} \subseteq \mathrm{Fin}\,N$ allocated to data. -/
  dataSet : Finset (Fin N)

/-- Secret-key sub-channel set $\mathcal{U}_{\mathrm{key}} = \mathcal{U}_{\mathrm{data}}^c$. -/
def SubchannelSplit.keySet {N : ℕ} (sp : SubchannelSplit N) : Finset (Fin N) :=
  sp.dataSetᶜ

/-- Definitional unfolding for `SubchannelSplit.keySet`. -/
theorem SubchannelSplit.keySet_def {N : ℕ} (sp : SubchannelSplit N) :
    sp.keySet = sp.dataSetᶜ :=
  rfl

/-- Number of data sub-channels $N_{\mathrm{data}} = |\mathcal{U}_{\mathrm{data}}|$. -/
def SubchannelSplit.numData {N : ℕ} (sp : SubchannelSplit N) : ℕ :=
  sp.dataSet.card

/-- Definitional unfolding for `SubchannelSplit.numData`. -/
theorem SubchannelSplit.numData_def {N : ℕ} (sp : SubchannelSplit N) :
    sp.numData = sp.dataSet.card :=
  rfl

/-- Number of secret-key sub-channels $N_{\mathrm{key}} = |\mathcal{U}_{\mathrm{key}}|$. -/
def SubchannelSplit.numKey {N : ℕ} (sp : SubchannelSplit N) : ℕ :=
  sp.keySet.card

/-- Definitional unfolding for `SubchannelSplit.numKey`. -/
theorem SubchannelSplit.numKey_def {N : ℕ} (sp : SubchannelSplit N) :
    sp.numKey = sp.keySet.card :=
  rfl

/-- Data and secret-key sub-channel sets are disjoint. -/
theorem SubchannelSplit.disjoint {N : ℕ} (sp : SubchannelSplit N) :
    Disjoint sp.dataSet sp.keySet :=
  disjoint_compl_right

/-- Data and secret-key sub-channel sets cover all $N$ sub-channels. -/
theorem SubchannelSplit.union_eq_univ {N : ℕ} (sp : SubchannelSplit N) :
    sp.dataSet ∪ sp.keySet = Finset.univ :=
  Finset.union_compl sp.dataSet

/-- Cardinality conservation $N_{\mathrm{data}} + N_{\mathrm{key}} = N$ (Section II). -/
theorem SubchannelSplit.numData_add_numKey {N : ℕ} (sp : SubchannelSplit N) :
    sp.numData + sp.numKey = N := by
  rw [sp.numData_def, sp.numKey_def, sp.keySet_def, Finset.card_compl, Fintype.card_fin]
  exact Nat.add_sub_of_le (le_trans (Finset.card_le_univ _) (by simp))

/-- All-data sub-channel allocation ($N_{\mathrm{data}} = N, N_{\mathrm{key}} = 0$). -/
def SubchannelSplit.allData (N : ℕ) : SubchannelSplit N where
  dataSet := Finset.univ

/-- All-key sub-channel allocation ($N_{\mathrm{data}} = 0, N_{\mathrm{key}} = N$). -/
def SubchannelSplit.allKey (N : ℕ) : SubchannelSplit N where
  dataSet := ∅

@[simp]
theorem SubchannelSplit.numData_allData (N : ℕ) :
    (SubchannelSplit.allData N).numData = N := by
  simp [SubchannelSplit.numData, SubchannelSplit.allData]

@[simp]
theorem SubchannelSplit.numKey_allData (N : ℕ) :
    (SubchannelSplit.allData N).numKey = 0 := by
  simp [SubchannelSplit.numKey, SubchannelSplit.keySet, SubchannelSplit.allData]

@[simp]
theorem SubchannelSplit.numData_allKey (N : ℕ) :
    (SubchannelSplit.allKey N).numData = 0 := by
  simp [SubchannelSplit.numData, SubchannelSplit.allKey]

@[simp]
theorem SubchannelSplit.numKey_allKey (N : ℕ) :
    (SubchannelSplit.allKey N).numKey = N := by
  simp [SubchannelSplit.numKey, SubchannelSplit.keySet, SubchannelSplit.allKey]

/-! ### Complex MISO baseband signal model and MRT precoding -/

/-- Unconjugated complex inner-sum $\mathbf{h}^\top \mathbf{p} = \sum_i h_i p_i$ on
`EuclideanSpace ℂ (Fin n)`. -/
def channelDot {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ i : Fin n, h i * p i

/-- Definitional unfolding for `channelDot`. -/
theorem channelDot_def {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) :
    channelDot h p = ∑ i : Fin n, h i * p i :=
  rfl

/-- Baseband received signal $y = \mathbf{h}^\top \mathbf{p} x + n_{\mathrm{AWGN}}$ over a
frequency-flat OFDM sub-channel (Eq. (1)). -/
def receivedSignal {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) (x noise : ℂ) : ℂ :=
  channelDot h p * x + noise

/-- Definitional unfolding for `receivedSignal`. -/
theorem receivedSignal_def {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) (x noise : ℂ) :
    receivedSignal h p x noise = channelDot h p * x + noise :=
  rfl

/-- Hermitian squared channel gain $(\mathbf{h}^\top \mathbf{p})(\mathbf{h}^\top \mathbf{p})^* =
|\mathbf{h}^\top \mathbf{p}|^2$ (Eq. (5)). -/
theorem channelDot_mul_star_eq_normSq {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) :
    channelDot h p * star (channelDot h p) = ((‖channelDot h p‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Maximum-ratio transmission (MRT) precoder $\mathbf{p} = \mathbf{h}^* / \|\mathbf{h}\|$ on
`EuclideanSpace ℂ (Fin n)` (Section III.A and Section III.C). -/
def mrtPrecoder {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ ((‖h‖ : ℂ)⁻¹) * star (h i))

/-- Entrywise evaluation of `mrtPrecoder`. -/
@[simp]
theorem mrtPrecoder_apply {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    mrtPrecoder h i = ((‖h‖ : ℂ)⁻¹) * star (h i) :=
  rfl

/-- Conjugating a vector on `EuclideanSpace ℂ (Fin n)` preserves its Euclidean norm. -/
theorem norm_conj_vec {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 (fun i : Fin n ↦ star (h i)) : EuclideanSpace ℂ (Fin n))‖ = ‖h‖ := by
  have hsq :
      ‖(WithLp.toLp 2 (fun i : Fin n ↦ star (h i)) : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
        ‖h‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg h,
    norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ star (h i)) : EuclideanSpace ℂ (Fin n))]

/-- The MRT precoder has unit Euclidean norm whenever the channel vector is nonzero. -/
theorem norm_mrtPrecoder_eq_one {n : ℕ} {h : EuclideanSpace ℂ (Fin n)} (hh : h ≠ 0) :
    ‖mrtPrecoder h‖ = 1 := by
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hvec :
      mrtPrecoder h =
        ((‖h‖ : ℂ)⁻¹) •
          (WithLp.toLp 2 (fun i : Fin n ↦ star (h i)) : EuclideanSpace ℂ (Fin n)) := by
    ext i
    rfl
  rw [hvec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h),
    norm_conj_vec, inv_mul_cancel₀ hnorm]

/-- Applying the MRT precoder yields $\mathbf{h}^\top \mathbf{p} = \|\mathbf{h}\|$. -/
theorem channelDot_mrtPrecoder {n : ℕ} {h : EuclideanSpace ℂ (Fin n)} (hh : h ≠ 0) :
    channelDot h (mrtPrecoder h) = (‖h‖ : ℂ) := by
  have hnorm : (‖h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
  rw [channelDot_def]
  have hsum :
      (∑ i : Fin n, h i * mrtPrecoder h i) =
        ((‖h‖ : ℂ)⁻¹) * ∑ i : Fin n, h i * star (h i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mrtPrecoder_apply]
    ring
  have hnormSq : (∑ i : Fin n, h i * star (h i)) = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hsum, hnormSq]
  push_cast
  field_simp [hnorm]

/-- Squared channel-precoder gain under MRT equals $\|\mathbf{h}\|^2$ (Eq. (7)), including when
$\mathbf{h} = 0$. -/
theorem normSq_channelDot_mrtPrecoder {n : ℕ} (h : EuclideanSpace ℂ (Fin n)) :
    ‖channelDot h (mrtPrecoder h)‖ ^ 2 = ‖h‖ ^ 2 := by
  by_cases hh : h = 0
  · subst hh
    simp [channelDot_def]
  · rw [channelDot_mrtPrecoder hh, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)]

/-- Cauchy--Schwarz optimality: for any unit-norm precoder $\|\mathbf{p}\| = 1$,
$|\mathbf{h}^\top \mathbf{p}|^2 \le \|\mathbf{h}\|^2$. -/
theorem normSq_channelDot_le_norm_sq {n : ℕ} (h p : EuclideanSpace ℂ (Fin n)) (hp : ‖p‖ = 1) :
    ‖channelDot h p‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  let hconj : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ star (h i))
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ hconj p = channelDot h p := by
    rw [PiLp.inner_apply, channelDot_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hconj, mul_comm]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) hconj p
  rw [hinner, norm_conj_vec, hp, mul_one] at hcs
  exact sq_le_sq' (by linarith [norm_nonneg (channelDot h p), norm_nonneg h]) hcs

/-! ### QAM SNR gap and per-sub-channel rates -/

/-- QAM SNR gap $\Gamma = \frac{\gamma_m}{3 \gamma_c} \left(Q^{-1}(P_e / 4)\right)^2$ (Eq. (6)). -/
def snrGap (margin codingGain errorProb : ℝ) : ℝ :=
  (margin / (3 * codingGain)) * (InformationTheory.qInv (errorProb / 4)) ^ 2

/-- Definitional unfolding for `snrGap`. -/
theorem snrGap_def (margin codingGain errorProb : ℝ) :
    snrGap margin codingGain errorProb =
      (margin / (3 * codingGain)) * (InformationTheory.qInv (errorProb / 4)) ^ 2 :=
  rfl

/-- Nonnegativity of the SNR gap when `0 ≤ margin` and `0 ≤ codingGain`. -/
theorem snrGap_nonneg {margin codingGain : ℝ} (hm : 0 ≤ margin) (hc : 0 ≤ codingGain)
    (errorProb : ℝ) :
    0 ≤ snrGap margin codingGain errorProb := by
  rw [snrGap_def]
  exact mul_nonneg (div_nonneg hm (by positivity)) (sq_nonneg _)

/-- Exact Q-function inversion identity for `snrGap` when `0 < errorProb < 2`:
$Q\big(\sqrt{3 \gamma_c \Gamma / \gamma_m}\big) = P_e / 4$. -/
theorem qFunc_sqrt_snrGap {margin codingGain errorProb : ℝ}
    (hm : 0 < margin) (hc : 0 < codingGain) (he0 : 0 < errorProb) (he2 : errorProb < 2) :
    InformationTheory.qFunc
      (Real.sqrt (3 * codingGain * snrGap margin codingGain errorProb / margin)) =
      errorProb / 4 := by
  have hqpos : 0 < InformationTheory.qInv (errorProb / 4) :=
    InformationTheory.qInv_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have harg :
      3 * codingGain * snrGap margin codingGain errorProb / margin =
        (InformationTheory.qInv (errorProb / 4)) ^ 2 := by
    rw [snrGap_def]
    field_simp [hm.ne', hc.ne']
  rw [harg, Real.sqrt_sq hqpos.le]
  exact InformationTheory.qFunc_qInv ⟨by linarith, by linarith⟩

/-- Achievable rate (bits/channel use) over a single OFDM sub-channel with channel gain `gain`,
transmit SNR `snr`, SNR gap `gap`, and block length `blockLen = N + N_cp` (Eqs. (5), (7)). -/
def subchannelRate (blockLen : ℕ) (snr gain gap : ℝ) : ℝ :=
  (1 / (blockLen : ℝ)) * Real.logb 2 (1 + snr * gain / gap)

/-- Definitional unfolding for `subchannelRate`. -/
theorem subchannelRate_def (blockLen : ℕ) (snr gain gap : ℝ) :
    subchannelRate blockLen snr gain gap =
      (1 / (blockLen : ℝ)) * Real.logb 2 (1 + snr * gain / gap) :=
  rfl

/-- Nonnegativity of `subchannelRate` when `0 ≤ snr`, `0 ≤ gain`, and `0 ≤ gap`. -/
theorem subchannelRate_nonneg (blockLen : ℕ) {snr gain gap : ℝ}
    (hsnr : 0 ≤ snr) (hgain : 0 ≤ gain) (hgap : 0 ≤ gap) :
    0 ≤ subchannelRate blockLen snr gain gap := by
  rw [subchannelRate_def]
  refine mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) ?_)
  have hnonneg : 0 ≤ snr * gain / gap := div_nonneg (mul_nonneg hsnr hgain) hgap
  linarith

/-- Achievable Alice--Bob sub-channel rate using MRT precoding $\mathbf{p}_{\mathrm{A}}^d =
(\mathbf{h}_{\mathrm{AB}}^d)^* / \|\mathbf{h}_{\mathrm{AB}}^d\|$ equals the norm-squared rate
formula (Eq. (5) → Eq. (7)). -/
theorem aliceBobRate_mrtPrecoder {n : ℕ} (blockLen : ℕ) (snr gap : ℝ)
    (hAB : EuclideanSpace ℂ (Fin n)) :
    subchannelRate blockLen snr (‖channelDot hAB (mrtPrecoder hAB)‖ ^ 2) gap =
      subchannelRate blockLen snr (‖hAB‖ ^ 2) gap := by
  rw [normSq_channelDot_mrtPrecoder]

/-- Large-$N_{\mathrm{A}}$ deterministic sum-rate approximation over $N_{\mathrm{data}}$
sub-channels when $\|\mathbf{h}_{\mathrm{AB}}^d\|^2 = N_{\mathrm{A}}$ and
$\gamma_{\mathrm{A}}^d = \gamma_{\mathrm{A}}$ (Eqs. (8), (10); also models the Bob--Alice link
approximation in Eq. (22) with $N_{\mathrm{B}}$ antennas and SNR $\gamma_{\mathrm{B}}^k$). -/
def approxDataSumRate (blockLen numData numAntennas : ℕ) (snr gap : ℝ) : ℝ :=
  ((numData : ℝ) / (blockLen : ℝ)) * Real.logb 2 (1 + snr * (numAntennas : ℝ) / gap)

/-- Definitional unfolding for `approxDataSumRate`. -/
theorem approxDataSumRate_def (blockLen numData numAntennas : ℕ) (snr gap : ℝ) :
    approxDataSumRate blockLen numData numAntennas snr gap =
      ((numData : ℝ) / (blockLen : ℝ)) * Real.logb 2 (1 + snr * (numAntennas : ℝ) / gap) :=
  rfl

/-- Summing constant single-sub-channel rates over `U_data` yields `approxDataSumRate`. -/
theorem sum_subchannelRate_eq_approxDataSumRate {N : ℕ} (U_data : Finset (Fin N))
    (blockLen numAntennas : ℕ) (snr gap : ℝ) :
    (∑ _d ∈ U_data, subchannelRate blockLen snr (numAntennas : ℝ) gap) =
      approxDataSumRate blockLen U_data.card numAntennas snr gap := by
  rw [Finset.sum_const, nsmul_eq_mul, subchannelRate_def, approxDataSumRate_def]
  ring

/-- Exact threshold equivalence for no connection outage (complement of Eq. (9)) under the
large-antenna approximation (Eq. (10) ↔ Eq. (11)):
$$\frac{N_{\mathrm{data}}}{N + N_{\mathrm{cp}}} \log_2\left(1 + \gamma_{\mathrm{A}}
\frac{N_{\mathrm{A}}}{\Gamma_{\mathrm{AB}}}\right) \ge \mathcal{R}_{\mathrm{data}}
\iff \gamma_{\mathrm{A}} \frac{N_{\mathrm{A}}}{\Gamma_{\mathrm{AB}}} \ge
2^{\mathcal{R}_{\mathrm{data}} (N + N_{\mathrm{cp}}) / N_{\mathrm{data}}} - 1.$$ -/
theorem approxDataSumRate_ge_iff {blockLen numData numAntennas : ℕ}
    (hb : 0 < blockLen) (hd : 0 < numData) {snr gap targetRate : ℝ}
    (hpos : 0 < 1 + snr * (numAntennas : ℝ) / gap) :
    targetRate ≤ approxDataSumRate blockLen numData numAntennas snr gap ↔
      (2 : ℝ) ^ (targetRate * (blockLen : ℝ) / (numData : ℝ)) - 1 ≤
        snr * (numAntennas : ℝ) / gap := by
  have hb' : (0 : ℝ) < blockLen := Nat.cast_pos.mpr hb
  have hd' : (0 : ℝ) < numData := Nat.cast_pos.mpr hd
  rw [approxDataSumRate_def, ← div_le_iff₀' (div_pos hd' hb'),
    show targetRate / ((numData : ℝ) / (blockLen : ℝ)) =
      targetRate * (blockLen : ℝ) / (numData : ℝ) by field_simp [hb'.ne', hd'.ne'],
    Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos]
  constructor <;> intro h <;> linarith

/-- Eve's sum-rate log-product identity over sub-channels `U` (Eq. (14)):
$$\sum_{d \in U} \frac{1}{N + N_{\mathrm{cp}}} \log_2(1 + \gamma_d g_d) =
\frac{1}{N + N_{\mathrm{cp}}} \log_2 \prod_{d \in U} (1 + \gamma_d g_d).$$ -/
theorem sum_eveSubchannelRate_eq {N : ℕ} (U : Finset (Fin N)) (blockLen : ℕ)
    (snr gain : Fin N → ℝ) (hpos : ∀ d ∈ U, 0 < 1 + snr d * gain d) :
    (∑ d ∈ U, subchannelRate blockLen (snr d) (gain d) 1) =
      (1 / (blockLen : ℝ)) * Real.logb 2 (∏ d ∈ U, (1 + snr d * gain d)) := by
  simp_rw [subchannelRate_def, div_one, ← Finset.mul_sum]
  congr 1
  symm
  exact Real.logb_prod U (fun d ↦ 1 + snr d * gain d) (fun d hd ↦ (hpos d hd).ne')

/-- Instantaneous secrecy rate against $M$ non-colluding eavesdroppers (Eqs. (12), (23)):
$$R_{\mathrm{s}} = \min_{m \in \mathrm{Fin}\,M} \left[\sum_{d \in U} R_{\mathrm{main}}^d -
\sum_{d \in U} R_{\mathrm{eve}, m}^d\right]^+.$$ -/
def instantaneousSecrecyRate {N M : ℕ} (U : Finset (Fin N))
    (mainRate : Fin N → ℝ) (eveRate : Fin M → Fin N → ℝ) : ℝ :=
  if hM : 0 < M then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun m : Fin M ↦ max 0 ((∑ d ∈ U, mainRate d) - (∑ d ∈ U, eveRate m d)))
  else 0

/-- Definitional unfolding for `instantaneousSecrecyRate`. -/
theorem instantaneousSecrecyRate_def {N M : ℕ} (U : Finset (Fin N))
    (mainRate : Fin N → ℝ) (eveRate : Fin M → Fin N → ℝ) :
    instantaneousSecrecyRate U mainRate eveRate =
      if hM : 0 < M then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
          (fun m : Fin M ↦ max 0 ((∑ d ∈ U, mainRate d) - (∑ d ∈ U, eveRate m d)))
      else 0 :=
  rfl

/-- Secrecy outage event equivalence for positive target rate $\mathcal{R} > 0$ and $M > 0$
(Eq. (13)):
$$R_{\mathrm{s}} < \mathcal{R} \iff \sum_{d \in U} R_{\mathrm{main}}^d -
\max_{m \in \mathrm{Fin}\,M} \sum_{d \in U} R_{\mathrm{eve}, m}^d < \mathcal{R}.$$ -/
theorem instantaneousSecrecyRate_lt_iff {N M : ℕ} (hM : 0 < M) (U : Finset (Fin N))
    (mainRate : Fin N → ℝ) (eveRate : Fin M → Fin N → ℝ) {targetRate : ℝ}
    (ht : 0 < targetRate) :
    instantaneousSecrecyRate U mainRate eveRate < targetRate ↔
      (∑ d ∈ U, mainRate d) -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
          (fun m : Fin M ↦ ∑ d ∈ U, eveRate m d) < targetRate := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  rw [instantaneousSecrecyRate]
  split_ifs
  rw [Finset.inf'_lt_iff hne]
  simp only [Finset.mem_univ, true_and, max_lt_iff, ht, sub_lt_iff_lt_add]
  constructor
  · rintro ⟨m, hm⟩
    exact lt_add_of_lt_add_left hm (Finset.le_sup' (fun j : Fin M ↦ ∑ d ∈ U, eveRate j d)
      (Finset.mem_univ m))
  · intro h
    obtain ⟨m₀, _, hm₀⟩ :=
      Finset.exists_mem_eq_sup' hne (fun m : Fin M ↦ ∑ d ∈ U, eveRate m d)
    exact ⟨m₀, by rwa [← hm₀]⟩

/-! ### Greedy sub-channel selection and high-SNR asymptotic limit (Section III.C) -/

/-- Exact secrecy-rate selection metric $R_{\mathrm{BA}}^k - \max_m R_{\mathrm{BE}_m}^k$ on
sub-channel `k` (Eq. (20)). -/
def exactSelectionScore {M : ℕ} (hM : 0 < M) (blockLen : ℕ)
    (snrB gainBA gapBA : ℝ) (gainBE : Fin M → ℝ) : ℝ :=
  subchannelRate blockLen snrB gainBA gapBA -
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun m : Fin M ↦ subchannelRate blockLen snrB (gainBE m) 1)

/-- High-SNR selection ratio $\|\mathbf{h}_{\mathrm{BA}}^k\|^2 / \max_m
\|\mathbf{h}_{\mathrm{BE}_m}^k\|^2$ (Eq. (21)). -/
def highSnrSelectionRatio {M : ℕ} (hM : 0 < M) (gainBA : ℝ) (gainBE : Fin M → ℝ) : ℝ :=
  gainBA / Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) gainBE

/-- High-SNR asymptotic limit of the scaled selection metric $(N + N_{\mathrm{cp}}) \cdot
\text{exactSelectionScore}$ as $\gamma_{\mathrm{B}} \to +\infty$ (Eq. (20) → Eq. (21)):
$$\lim_{\gamma_{\mathrm{B}} \to \infty} \left(\log_2\left(1 + \gamma_{\mathrm{B}}
\frac{g_{\mathrm{BA}}}{\Gamma_{\mathrm{BA}}}\right) - \max_m \log_2\left(1 + \gamma_{\mathrm{B}}
g_{\mathrm{BE}_m}\right)\right) = \log_2\left(\frac{g_{\mathrm{BA}}}{\Gamma_{\mathrm{BA}}
\max_m g_{\mathrm{BE}_m}}\right).$$ -/
theorem tendsto_scaled_exactSelectionScore_atTop {M : ℕ} (hM : 0 < M) {blockLen : ℕ}
    (hb : 0 < blockLen) {gainBA gapBA : ℝ} (hBA : 0 < gainBA) (hgap : 0 < gapBA)
    {gainBE : Fin M → ℝ} (hBE : ∀ m : Fin M, 0 < gainBE m) :
    Tendsto
      (fun snrB : ℝ ↦ (blockLen : ℝ) * exactSelectionScore hM blockLen snrB gainBA gapBA gainBE)
      atTop
      (𝓝 (Real.logb 2 (highSnrSelectionRatio hM gainBA gainBE / gapBA))) := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  let gMax : ℝ := Finset.univ.sup' hne gainBE
  have hgMax : 0 < gMax := by
    rw [Finset.lt_sup'_iff hne]
    exact ⟨⟨0, hM⟩, Finset.mem_univ _, hBE ⟨0, hM⟩⟩
  have hb0 : (blockLen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hev :
      (fun snrB : ℝ ↦
        (blockLen : ℝ) * exactSelectionScore hM blockLen snrB gainBA gapBA gainBE) =ᶠ[atTop]
      (fun snrB : ℝ ↦
        Real.logb 2 ((snrB⁻¹ + gainBA / gapBA) / (snrB⁻¹ + gMax))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrB hsnr
    have hsup_eq :
        Finset.univ.sup' hne (fun m : Fin M ↦ Real.logb 2 (1 + snrB * gainBE m)) =
          Real.logb 2 (1 + snrB * gMax) := by
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff hne]
        intro m _
        have hargm : 0 < 1 + snrB * gainBE m := by positivity [hBE m]
        refine Real.logb_le_logb_of_le (by norm_num) hargm ?_
        have hle : gainBE m ≤ gMax := Finset.le_sup' gainBE (Finset.mem_univ m)
        nlinarith
      · rw [Finset.le_sup'_iff hne]
        obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' hne gainBE
        exact ⟨m₀, Finset.mem_univ m₀, by rw [← hm₀]⟩
    have hscore :
        (blockLen : ℝ) * exactSelectionScore hM blockLen snrB gainBA gapBA gainBE =
          Real.logb 2 (1 + snrB * gainBA / gapBA) - Real.logb 2 (1 + snrB * gMax) := by
      simp only [exactSelectionScore, subchannelRate_def, div_one]
      have hsup_scale :
          Finset.univ.sup' hne
            (fun m : Fin M ↦ (1 / (blockLen : ℝ)) * Real.logb 2 (1 + snrB * gainBE m)) =
          (1 / (blockLen : ℝ)) * Real.logb 2 (1 + snrB * gMax) := by
        rw [← hsup_eq]
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff hne]
          intro m _
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin M ↦ Real.logb 2 (1 + snrB * gainBE j))
              (Finset.mem_univ m)) (by positivity)
        · obtain ⟨m₀, _, hm₀⟩ :=
            Finset.exists_mem_eq_sup' hne (fun j : Fin M ↦ Real.logb 2 (1 + snrB * gainBE j))
          rw [hm₀]
          exact Finset.le_sup'
            (fun j : Fin M ↦ (1 / (blockLen : ℝ)) * Real.logb 2 (1 + snrB * gainBE j))
            (Finset.mem_univ m₀)
      rw [hsup_scale]
      field_simp [hb0]
    rw [hscore, ← Real.logb_div (by positivity) (by positivity)]
    congr 1
    have h1 : 1 + snrB * gainBA / gapBA = snrB * (snrB⁻¹ + gainBA / gapBA) := by
      field_simp [hsnr.ne']
    have h2 : 1 + snrB * gMax = snrB * (snrB⁻¹ + gMax) := by
      field_simp [hsnr.ne']
    rw [h1, h2, mul_div_mul_left _ _ hsnr.ne']
  rw [tendsto_congr' hev]
  have hlim_num :
      Tendsto (fun snrB : ℝ ↦ snrB⁻¹ + gainBA / gapBA) atTop (𝓝 (gainBA / gapBA)) := by
    simpa using tendsto_inv_atTop_zero.add_const (gainBA / gapBA)
  have hlim_den : Tendsto (fun snrB : ℝ ↦ snrB⁻¹ + gMax) atTop (𝓝 gMax) := by
    simpa using tendsto_inv_atTop_zero.add_const gMax
  have hlim_div :
      Tendsto (fun snrB : ℝ ↦ (snrB⁻¹ + gainBA / gapBA) / (snrB⁻¹ + gMax))
        atTop (𝓝 ((gainBA / gapBA) / gMax)) :=
    hlim_num.div hlim_den hgMax.ne'
  have hratio_pos : 0 < (gainBA / gapBA) / gMax := by positivity
  have hcont : ContinuousAt (Real.logb 2) ((gainBA / gapBA) / gMax) :=
    Real.continuousAt_logb hratio_pos.ne'
  have heq : (gainBA / gapBA) / gMax = highSnrSelectionRatio hM gainBA gainBE / gapBA := by
    rw [highSnrSelectionRatio]
    ring
  rw [← heq]
  exact hcont.tendsto.comp hlim_div

/-- Greedy selection of the top `m` sub-channels by score `score : Fin N → ℝ` via descending
order permutation `Tuple.sort (fun i ↦ -score i)` (Eqs. (4), (20)). -/
def selectTopSubchannels {N : ℕ} (m : ℕ) (score : Fin N → ℝ) : Finset (Fin N) :=
  (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m)).image (Tuple.sort (fun i : Fin N ↦ -score i))

/-- `selectTopSubchannels` selects `min m N` distinct sub-channels. -/
theorem card_selectTopSubchannels {N : ℕ} (m : ℕ) (score : Fin N → ℝ) :
    (selectTopSubchannels m score).card = min m N := by
  rw [selectTopSubchannels,
    Finset.card_image_of_injective _ (Equiv.injective _), Finset.card_filter]
  clear score
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hnm : n < m
    · have h1 : min m (n + 1) = n + 1 := Nat.min_eq_right (Nat.succ_le_of_lt hnm)
      have h2 : min m n = n := Nat.min_eq_right hnm.le
      simp [hnm, h2]
    · have h1 : min m (n + 1) = m := Nat.min_eq_left (le_trans (not_lt.mp hnm) (Nat.le_succ n))
      have h2 : min m n = m := Nat.min_eq_left (not_lt.mp hnm)
      simp [hnm, h1, h2]

/-- Every selected sub-channel in `selectTopSubchannels m score` has score at least that of
every unselected sub-channel (Eqs. (4), (20)). -/
theorem le_of_mem_selectTopSubchannels {N : ℕ} (m : ℕ) (score : Fin N → ℝ) {i j : Fin N}
    (hi : i ∈ selectTopSubchannels m score) (hj : j ∉ selectTopSubchannels m score) :
    score j ≤ score i := by
  let σ := Tuple.sort (fun x : Fin N ↦ -score x)
  rw [selectTopSubchannels, Finset.mem_image] at hi hj
  rcases hi with ⟨a, ha, ha_eq⟩
  have hlt : (a : ℕ) < (σ.symm j : ℕ) := by
    have ha' : (a : ℕ) < m := (Finset.mem_filter.mp ha).2
    have hj' : ¬ (σ.symm j : ℕ) < m := fun h ↦
      hj ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, σ.apply_symm_apply j⟩
    omega
  have hmono := Tuple.monotone_sort (fun x : Fin N ↦ -score x) (Fin.le_of_lt hlt)
  dsimp only [Function.comp_apply, σ] at hmono
  rw [ha_eq, Equiv.apply_symm_apply] at hmono
  linarith

/-- Global optimality of `selectTopSubchannels`: the top `m` selected sub-channels maximize
$\sum_{d \in U} \mathrm{score}(d)$ over all subsets $U \subseteq \mathrm{Fin}\,N$ of cardinality
$\min(m, N)$ (Eqs. (4), (20)--(21)). -/
theorem sum_selectTopSubchannels_max {N : ℕ} (m : ℕ) (score : Fin N → ℝ) (U : Finset (Fin N))
    (hU : U.card = min m N) :
    ∑ d ∈ U, score d ≤ ∑ d ∈ selectTopSubchannels m score, score d := by
  let S := selectTopSubchannels m score
  have hScard : S.card = min m N := card_selectTopSubchannels m score
  have hcard_eq : (U \ S).card = (S \ U).card := by
    have h1 : (U \ S).card + (U ∩ S).card = U.card := Finset.card_sdiff_add_card_inter U S
    have h2 : (S \ U).card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
    rw [Finset.inter_comm S U] at h2
    omega
  have hsplitU : ∑ d ∈ U, score d = (∑ d ∈ U \ S, score d) + ∑ d ∈ U ∩ S, score d := by
    have h := Finset.sum_sdiff (f := score) Finset.inter_subset_left (s₁ := U ∩ S) (s₂ := U)
    simpa [Finset.sdiff_inter_self_left] using h.symm
  have hsplitS : ∑ d ∈ S, score d = (∑ d ∈ S \ U, score d) + ∑ d ∈ U ∩ S, score d := by
    have h := Finset.sum_sdiff (f := score) Finset.inter_subset_right (s₁ := U ∩ S) (s₂ := S)
    simpa [Finset.sdiff_inter_self_right] using h.symm
  rw [hsplitU, hsplitS]
  refine add_le_add_left ?_ _
  by_cases hemp : (U \ S).Nonempty
  · obtain ⟨u₀, hu₀, hu₀_max⟩ := Finset.exists_max_image (U \ S) score hemp
    rw [Finset.mem_sdiff] at hu₀
    let M : ℝ := score u₀
    have hS_ge : ∀ v ∈ S \ U, M ≤ score v := fun v hv ↦ by
      rw [Finset.mem_sdiff] at hv
      exact le_of_mem_selectTopSubchannels m score hv.1 hu₀.2
    calc
      ∑ u ∈ U \ S, score u ≤ ∑ _u ∈ U \ S, M := Finset.sum_le_sum hu₀_max
      _ = ((U \ S).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S \ U).card : ℝ) * M := by rw [hcard_eq]
      _ = ∑ _v ∈ S \ U, M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S \ U, score v := Finset.sum_le_sum hS_ge
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hempS : S \ U = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_eq, hemp, Finset.card_empty])
    simp [hemp, hempS]

/-! ### Fixed-allocation single-slot protocol dynamics (Section II, Fig. `fig:flowChart`) -/

/-- Instantaneous realization of sub-channel rates in a single coherence time slot. -/
structure SlotRates (N M : ℕ) where
  /-- Achievable Alice--Bob link rate $R_{\mathrm{AB}}^d$ per sub-channel. -/
  rateAB : Fin N → ℝ
  /-- Achievable Bob--Alice link rate $R_{\mathrm{BA}}^k$ per sub-channel. -/
  rateBA : Fin N → ℝ
  /-- Achievable Alice--Eve$_m$ rate $R_{\mathrm{AE}_m}^d$ per eavesdropper and sub-channel. -/
  rateAE : Fin M → Fin N → ℝ
  /-- Achievable Bob--Eve$_m$ rate $R_{\mathrm{BE}_m}^k$ per eavesdropper and sub-channel. -/
  rateBE : Fin M → Fin N → ℝ

/-- Single-slot transition outcome of the fixed-allocation scheme in Fig. `fig:flowChart`. -/
@[ext]
structure FixedSlotOutcome where
  /-- Next secret-key queue occupancy $Q_{\mathrm{key}}(t+1)$. -/
  nextQueue : ℕ
  /-- Whether Alice transmits data in this slot ($\mathcal{P}_{\mathrm{A}} = 1$). -/
  aliceTransmits : Bool
  /-- Whether Alice uses OTP encryption ($i_{\mathrm{OTP}} = 1$). -/
  usedOtp : Bool
  /-- Whether Bob transmits a secret-key packet in this slot. -/
  bobTransmitsKey : Bool
  /-- Achieved Alice--Bob secrecy rate $R_{\mathrm{s,AB}}$ in this slot. -/
  achievedSecrecyRateAB : ℝ

/-- Deterministic state transition of the fixed-allocation protocol in Fig. `fig:flowChart`
given current queue occupancy $Q_{\mathrm{key}}(t)$, data sub-channel count $N_{\mathrm{data}}$,
and realized sub-channel rates (checking Alice's link threshold from Eq. (9) and Bob's secret-key
threshold from Eq. (24)). At $Q_{\mathrm{key}}(t) \ge K$ with both OTP departure and Bob
key arrival, subtracting $K$ before clamping at $Q_{\max}$ yields
$\min(Q_{\max}, Q_{\mathrm{key}}(t) - K + 1)$, agreeing with `queueTransitionMatrix` at state
$Q_{\max}$ ($Q_{\max} \mapsto Q_{\max} - K + 1$) and `dynamicSchemeStep`. -/
def fixedSchemeStep (sys : MisomeOfdmSystem) (N_data : ℕ) (qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves) : FixedSlotOutcome :=
  let iOtp : Bool := decide (sys.keyRatio ≤ qKey)
  let N_data' : ℕ := min N_data sys.numSubchannels
  let U_data0 : Finset (Fin sys.numSubchannels) :=
    if iOtp then
      selectTopSubchannels N_data' rates.rateAB
    else
      (selectTopSubchannels (sys.numSubchannels - N_data')
        (fun k ↦ rates.rateBA k -
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.numEves_pos⟩⟩)
            (fun m ↦ rates.rateBE m k)))ᶜ
  let U_key0 : Finset (Fin sys.numSubchannels) := U_data0ᶜ
  let rAB0 : ℝ := ∑ d ∈ U_data0, rates.rateAB d
  let pA : Bool := decide (sys.targetDataRate < rAB0)
  let U_key1 : Finset (Fin sys.numSubchannels) := if pA then U_key0 else Finset.univ
  let rsBA : ℝ := instantaneousSecrecyRate U_key1 rates.rateBA rates.rateBE
  let bobTx : Bool := decide (sys.targetKeyRate < rsBA)
  let U_data1 : Finset (Fin sys.numSubchannels) :=
    if bobTx then (if pA then U_data0 else ∅) else Finset.univ
  let rAB1 : ℝ := ∑ d ∈ U_data1, rates.rateAB d
  let aliceTx : Bool := (pA && bobTx) || decide (sys.targetDataRate < rAB1)
  if aliceTx then
    if iOtp then
      let qAfterOtp : ℕ := qKey - sys.keyRatio
      { nextQueue := if bobTx then min sys.queueCapacity (qAfterOtp + 1) else qAfterOtp
        aliceTransmits := true
        usedOtp := true
        bobTransmitsKey := bobTx
        achievedSecrecyRateAB := rAB1 }
    else
      { nextQueue := if bobTx then min sys.queueCapacity (qKey + 1) else qKey
        aliceTransmits := true
        usedOtp := false
        bobTransmitsKey := bobTx
        achievedSecrecyRateAB := instantaneousSecrecyRate U_data1 rates.rateAB rates.rateAE }
  else
    { nextQueue := if bobTx then min sys.queueCapacity (qKey + 1) else qKey
      aliceTransmits := false
      usedOtp := iOtp
      bobTransmitsKey := bobTx
      achievedSecrecyRateAB := 0 }

/-- When $Q_{\mathrm{key}}(t) \ge K$ and Alice transmits (`aliceTransmits = true`), OTP encryption
is used (`usedOtp = true`), `achievedSecrecyRateAB` equals the Alice--Bob link sum rate
$\sum_{d \in U} R_{\mathrm{AB}}^d$ over the active data sub-channel set `U` (and exceeds
`sys.targetDataRate`), and the queue occupancy transitions to `qKey - K` without arrival or
`min sys.queueCapacity (qKey - K + 1)` with Bob's key arrival (Section II, Eqs. (2)--(3),
Fig. `fig:flowChart`). -/
theorem fixedSchemeStep_otp_secrecyRate (sys : MisomeOfdmSystem) (N_data qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves)
    (hq : sys.keyRatio ≤ qKey)
    (htx : (fixedSchemeStep sys N_data qKey rates).aliceTransmits = true) :
    let out := fixedSchemeStep sys N_data qKey rates
    out.usedOtp = true ∧
      (∃ U : Finset (Fin sys.numSubchannels), out.achievedSecrecyRateAB = ∑ d ∈ U, rates.rateAB d) ∧
      sys.targetDataRate < out.achievedSecrecyRateAB ∧
      out.nextQueue =
        (if out.bobTransmitsKey
         then min sys.queueCapacity (qKey - sys.keyRatio + 1)
         else qKey - sys.keyRatio) := by
  have hiOtp : decide (sys.keyRatio ≤ qKey) = true := decide_eq_true hq
  dsimp only at htx ⊢
  simp only [fixedSchemeStep, hiOtp, ↓reduceIte] at htx ⊢
  set U_data0 := selectTopSubchannels (min N_data sys.numSubchannels) rates.rateAB
  set rAB0 := ∑ d ∈ U_data0, rates.rateAB d
  set pA := decide (sys.targetDataRate < rAB0)
  set U_key1 := if pA = true then U_data0ᶜ else Finset.univ
  set bobTx :=
    decide (sys.targetKeyRate < instantaneousSecrecyRate U_key1 rates.rateBA rates.rateBE)
  set U_data1 := if bobTx = true then (if pA = true then U_data0 else ∅) else Finset.univ
  set rAB1 := ∑ d ∈ U_data1, rates.rateAB d
  have halice : ((pA && bobTx) || decide (sys.targetDataRate < rAB1)) = true := by
    by_contra hfalse
    rw [Bool.not_eq_true] at hfalse
    simp [hfalse] at htx
  simp only [halice, ↓reduceIte]
  refine ⟨trivial, ⟨U_data1, rfl⟩, ?_, trivial⟩
  rcases Bool.or_eq_true_iff.mp halice with hpb | hr1
  · rcases Bool.and_eq_true_iff.mp hpb with ⟨hpA, hbob⟩
    have hu1 : U_data1 = U_data0 := by simp [U_data1, hbob, hpA]
    simpa [rAB1, hu1] using of_decide_eq_true hpA
  · exact of_decide_eq_true hr1

/-- When $Q_{\mathrm{key}}(t) < K$ and Alice transmits (`aliceTransmits = true`), wiretap coding is
used instead of OTP (`usedOtp = false`) and `achievedSecrecyRateAB` equals
`instantaneousSecrecyRate U rates.rateAB rates.rateAE` on the assigned data sub-channel set `U`
(Section II, Eq. (4), Eq. (12), Eq. (24), Fig. `fig:flowChart`). -/
theorem fixedSchemeStep_wiretap_secrecyRate (sys : MisomeOfdmSystem) (N_data qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves)
    (hq : qKey < sys.keyRatio)
    (htx : (fixedSchemeStep sys N_data qKey rates).aliceTransmits = true) :
    let out := fixedSchemeStep sys N_data qKey rates
    out.usedOtp = false ∧
      ∃ U : Finset (Fin sys.numSubchannels),
        out.achievedSecrecyRateAB = instantaneousSecrecyRate U rates.rateAB rates.rateAE := by
  have hiOtp : decide (sys.keyRatio ≤ qKey) = false := decide_eq_false (not_le.mpr hq)
  dsimp only at htx ⊢
  simp only [fixedSchemeStep, hiOtp, Bool.false_eq_true, ↓reduceIte] at htx ⊢
  set U_data0 :=
    (selectTopSubchannels (sys.numSubchannels - min N_data sys.numSubchannels)
      (fun k ↦ rates.rateBA k -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.numEves_pos⟩⟩)
          (fun m ↦ rates.rateBE m k)))ᶜ
  set rAB0 := ∑ d ∈ U_data0, rates.rateAB d
  set pA := decide (sys.targetDataRate < rAB0)
  set U_key1 := if pA = true then U_data0ᶜ else Finset.univ
  set bobTx :=
    decide (sys.targetKeyRate < instantaneousSecrecyRate U_key1 rates.rateBA rates.rateBE)
  set U_data1 := if bobTx = true then (if pA = true then U_data0 else ∅) else Finset.univ
  have halice : ((pA && bobTx) || decide (sys.targetDataRate < ∑ d ∈ U_data1, rates.rateAB d)) =
      true := by
    by_contra hfalse
    rw [Bool.not_eq_true] at hfalse
    simp [hfalse] at htx
  simp only [halice, ↓reduceIte]
  exact ⟨trivial, U_data1, rfl⟩

/-- Every branch of `fixedSchemeStep` satisfies the exact state transitions modeled by
`queueTransitionMatrix`:
- when `qKey < K`: `+1` (capped at `Qmax`) on Bob arrival, else `qKey`;
- when `K ≤ qKey ≤ Qmax` and Alice transmits with OTP: `qKey - K + 1` on arrival, else `qKey - K`;
- when `K ≤ qKey ≤ Qmax` and Alice stays silent: `qKey + 1` (capped at `Qmax`) on arrival,
  else `qKey`. -/
theorem fixedSchemeStep_queue_cases (sys : MisomeOfdmSystem) (N_data qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves) (hqQ : qKey ≤ sys.queueCapacity) :
    let out := fixedSchemeStep sys N_data qKey rates
    out.nextQueue =
      if sys.keyRatio ≤ qKey then
        if out.aliceTransmits then
          if out.bobTransmitsKey then qKey - sys.keyRatio + 1 else qKey - sys.keyRatio
        else
          if out.bobTransmitsKey then min sys.queueCapacity (qKey + 1) else qKey
      else
        if out.bobTransmitsKey then min sys.queueCapacity (qKey + 1) else qKey := by
  dsimp only
  by_cases hq : sys.keyRatio ≤ qKey
  · have hiOtp : decide (sys.keyRatio ≤ qKey) = true := decide_eq_true hq
    have hKpos := sys.keyRatio_pos
    have hmin : min sys.queueCapacity (qKey - sys.keyRatio + 1) = qKey - sys.keyRatio + 1 :=
      min_eq_right (by omega)
    rw [ite_eq_left hq]
    simp only [fixedSchemeStep, hiOtp, ↓reduceIte]
    set U_data0 := selectTopSubchannels (min N_data sys.numSubchannels) rates.rateAB
    set pA := decide (sys.targetDataRate < ∑ d ∈ U_data0, rates.rateAB d)
    set U_key1 := if pA = true then U_data0ᶜ else Finset.univ
    set bobTx :=
      decide (sys.targetKeyRate < instantaneousSecrecyRate U_key1 rates.rateBA rates.rateBE)
    set U_data1 := if bobTx = true then (if pA = true then U_data0 else ∅) else Finset.univ
    set aliceTx := (pA && bobTx) || decide (sys.targetDataRate < ∑ d ∈ U_data1, rates.rateAB d)
    rcases Bool.dichotomy aliceTx with hal | hal
    · rw [hal]
      simp [↓reduceIte]
    · rw [hal]
      simp only [↓reduceIte]
      split_ifs <;> simp [hmin]
  · have hiOtp : decide (sys.keyRatio ≤ qKey) = false := decide_eq_false hq
    rw [ite_eq_right hq]
    simp only [fixedSchemeStep, hiOtp, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-! ### Intended-domain non-vacuity benchmark witness (Section VI) -/

/-- Concrete system parameters from the Section VI simulation benchmark:
$N = 64$, $N_{\mathrm{cp}} = L = 8$, $N_{\mathrm{A}} = 2$, $N_{\mathrm{B}} = 8$, $M = 2$,
$\mathcal{R}_{\mathrm{data}} = \mathcal{R}_{\mathrm{key}} = 1.5$, $K = 1$, $Q_{\max} = 10$. -/
def benchmarkSystem : MisomeOfdmSystem where
  numSubchannels := 64
  cpLength := 8
  cirTaps := 8
  aliceAntennas := 2
  bobAntennas := 8
  numEves := 2
  targetDataRate := 3 / 2
  targetKeyRate := 3 / 2
  keyRatio := 1
  queueCapacity := 10
  numSubchannels_pos := by norm_num
  cirTaps_le_cpLength := le_rfl
  aliceAntennas_pos := by norm_num
  bobAntennas_pos := by norm_num
  numEves_pos := by norm_num
  targetDataRate_pos := by norm_num
  targetKeyRate_pos := by norm_num
  keyRatio_pos := by norm_num
  rate_ratio_eq := by norm_num
  keyRatio_le_queueCapacity := by norm_num

/-- Non-vacuity witness showing `MisomeOfdmSystem` is inhabited by the Section VI benchmark. -/
theorem nonempty_misomeOfdmSystem : Nonempty MisomeOfdmSystem :=
  ⟨benchmarkSystem⟩

end Papers.arxiv_2110_08707
