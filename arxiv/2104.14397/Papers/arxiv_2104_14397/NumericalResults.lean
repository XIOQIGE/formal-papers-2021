module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Barbara Ripani, Andrea Modenini, Roberto Garello, Gabriel
Maiolini Capez, Guido Montorsi, "On the use of PN Ranging with High-rate
Spectrally-efficient Modulations", arXiv:2104.14397 (v1),
https://arxiv.org/abs/2104.14397. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2104_14397.SystemModel
public import Papers.arxiv_2104_14397.ChipTrackingLoop
public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel
import Mathlib.Analysis.Complex.Exponential

/-!
# Numerical Results, X-Band Throughput Bounds, and Intended-Domain Witnesses

This module formalizes the quantitative space research mission parameters, X-Band
telemetry throughput comparisons, genie-aided timing jitter floor and decibel
scaling laws (including Figure 5 normalized bandwidth curves), and concrete
constellation and intended-domain non-vacuity witnesses from Sections 1, 4, 5,
and 6 of `arXiv:2104.14397v1`.

## Main declarations

* `missionSymbolRate`, `missionSymbolPeriod`, `missionChipRate`,
  `missionChipPeriod`, `missionChipPeriod_div_missionSymbolPeriod`, and
  `isNonCommensurablePeriod_mission`: Section 5 telemetry symbol rate
  $R = 4.2 \times 10^6\text{ symbol/s}$, ranging chip rate
  $R_c = 3 \times 10^6\text{ chip/s}$, exact ratio $T_c / T = 7 / 5$, and CCSDS
  recommendation 2.4.22A non-commensurability `IsNonCommensurablePeriod`.
* `xBandBandwidthAllocation`, `gmskXBandBitRateBound`, `achievableBitRate`,
  `achievableBitRate_mission_gt_gmskBound`,
  `achievableBitRate_mission_gt_two_mul_gmskBound`, and
  `achievableBitRate_mission_apsk64_gt_gmskBound_mul`: Near-Earth X-Band
  $10\text{ MHz}$ allocation, $8.7\text{ Mbps}$ GMSK bound, and throughput
  comparisons showing 8-PSK through 64-APSK ($12.6$–$25.2\text{ Mbps}$) exceed
  the GMSK bound, with 32-APSK and 64-APSK more than doubling it.
* `energyPerBit`, `bitSNR`, `bitSNR_eq_div`, and
  `bitSNR_strictAnti_bitsPerSymbol`: energy per bit
  $E_b = P_{\mathrm{TM}} / (R b)$ and bit signal-to-noise ratio $E_b / N_0$.
* `envelopeJitterFloor_decade_scaling`,
  `envelopeJitterFloor_150_lt_1500_lt_15000`,
  `normalizedJitterUpperBound_zero_noise`,
  `normalizedJitterUpperBound_sub_floor_eq_inv_eight_loopSNR`,
  `fig5LoopBandwidthRatio`, `normalizedJitterUpperBound_eq_fig5_curve`,
  `toDecibel_envelopeJitterFloor_decade_scaling`, `qpskRolloff02PowerVariance`,
  `apsk64Rolloff02PowerVariance`, and `envelopeJitterFloor_qpsk_lt_half_apsk64`:
  loop-bandwidth scaling across $B_L \in \{150, 1500, 15000\}\text{ Hz}$, Figure 5
  normalized bandwidth $\gamma = 2 B_L T_c$ and decibel curve identity,
  $10\text{ dB/decade}$ jitter-floor reduction, and Table 1 roll-off $0.2$
  QPSK ($\sigma_P^2 = 0.240$) vs. 64-APSK ($\sigma_P^2 = 0.483$) floors.
* `twoRingAPSKRadii`, `twoRingAPSKConstellation`, `apsk16Radii`,
  `apsk16Constellation`, `card_apsk16Constellation`,
  `isAPSKConstellation_apsk16`, `not_isPSKConstellation_apsk16`,
  `sum_apsk16Constellation_eq_zero`, `avgPower_apsk16Constellation`,
  `discreteEnvelopePowerVariance_apsk16`, and
  `exists_intendedDomain_apsk_pnRanging_witness`: concrete PSK, two-ring APSK,
  and CCSDS-style `4+12` zero-mean unit-power 16-APSK constellation witnesses
  and joint intended-domain non-vacuity.

## Source correspondence

* Sections 1 & 6 (`arxiv.tex` lines 59–60, 297–298): `xBandBandwidthAllocation`,
  `gmskXBandBitRateBound`, `achievableBitRate`, `achievableBitRate_mission_*`.
* Sections 2 & 5 (`arxiv.tex` lines 82, 207): `missionSymbolRate`,
  `missionSymbolPeriod`, `missionChipRate`, `missionChipPeriod`,
  `missionSymbolRate_div_missionChipRate`,
  `missionChipPeriod_div_missionSymbolPeriod`,
  `isNonCommensurablePeriod_mission`.
* Section 4 Table 1 (``, lines 145–160) & Section 5 Figure 5
  (``, lines 230–254, `Fig5.plt` lines 27–32):
  `envelopeJitterFloor_decade_scaling`, `envelopeJitterFloor_150_lt_1500_lt_15000`,
  `normalizedJitterUpperBound_zero_noise`,
  `normalizedJitterUpperBound_zero_noise_decade_scaling`,
  `normalizedJitterUpperBound_sub_floor_eq_inv_eight_loopSNR`,
  `fig5LoopBandwidthRatio`, `fig5LoopBandwidthRatio_150`,
  `fig5LoopBandwidthRatio_1500`, `fig5LoopBandwidthRatio_15000`,
  `normalizedJitterUpperBound_eq_fig5_curve`,
  `toDecibel_envelopeJitterFloor_decade_scaling`, `qpskRolloff02PowerVariance`,
  `apsk64Rolloff02PowerVariance`, `envelopeJitterFloor_qpsk_lt_half_apsk64`,
  `rangingJitterUpperBound_sub_theoretical_qpsk_lt_half_apsk64`,
  `energyPerBit`, `bitSNR`, `bitSNR_eq_div`, `bitSNR_strictAnti_bitsPerSymbol`.
* Sections 2, 4 & 5 constellation witnesses and intended-domain non-vacuity:
  `twoRingAPSKRadii`, `twoRingAPSKConstellation`,
  `isAPSKConstellation_twoRingAPSK`, `not_isPSKConstellation_twoRingAPSK`,
  `isPSKConstellation_qpsk`, `apsk16Radii`, `apsk16Constellation`,
  `card_apsk16Constellation`, `isAPSKConstellation_apsk16`,
  `not_isPSKConstellation_apsk16`, `sum_apsk16Constellation_eq_zero`,
  `avgPower_apsk16Constellation`, `discreteEnvelopePowerVariance_apsk16`,
  `loopNoiseBandwidth_const_one`, `loopNoiseBandwidth_const_one_pos`,
  `exists_intendedDomain_apsk_pnRanging_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14397

open MeasureTheory PaperLib
open scoped BigOperators

/-! ### Mission symbol and chip rates and CCSDS 2.4.22A non-commensurability -/

/-- Telemetry channel symbol rate $R = 4.2 \times 10^6\text{ symbol/s}$ simulated
for Space Research missions. -/
def missionSymbolRate : ℝ := (4200000 : ℝ)

/-- Definitional expansion of `missionSymbolRate`. -/
theorem missionSymbolRate_def : missionSymbolRate = (4200000 : ℝ) := by rw [missionSymbolRate]

/-- The mission telemetry symbol rate $R = 4.2 \times 10^6\text{ symbol/s}$ is
strictly positive. -/
theorem missionSymbolRate_pos : 0 < missionSymbolRate := by rw [missionSymbolRate_def]; norm_num

/-- Telemetry symbol period $T = 1 / R$ corresponding to `missionSymbolRate`. -/
noncomputable def missionSymbolPeriod : ℝ := 1 / missionSymbolRate

/-- Definitional expansion of `missionSymbolPeriod`. -/
theorem missionSymbolPeriod_def : missionSymbolPeriod = 1 / missionSymbolRate := by
  rw [missionSymbolPeriod]

/-- The mission telemetry symbol period $T = 1 / R$ is strictly positive. -/
theorem missionSymbolPeriod_pos : 0 < missionSymbolPeriod := by
  rw [missionSymbolPeriod_def]
  positivity [missionSymbolRate_pos]

/-- PN ranging chip rate $R_c = 3 \times 10^6\text{ chip/s}$ simulated for Space
Research missions. -/
def missionChipRate : ℝ := (3000000 : ℝ)

/-- Definitional expansion of `missionChipRate`. -/
theorem missionChipRate_def : missionChipRate = (3000000 : ℝ) := by rw [missionChipRate]

/-- The mission PN ranging chip rate $R_c = 3 \times 10^6\text{ chip/s}$ is
strictly positive. -/
theorem missionChipRate_pos : 0 < missionChipRate := by rw [missionChipRate_def]; norm_num

/-- PN ranging chip period $T_c = 1 / R_c$ corresponding to `missionChipRate`. -/
noncomputable def missionChipPeriod : ℝ := 1 / missionChipRate

/-- Definitional expansion of `missionChipPeriod`. -/
theorem missionChipPeriod_def : missionChipPeriod = 1 / missionChipRate := by
  rw [missionChipPeriod]

/-- The mission PN ranging chip period $T_c = 1 / R_c$ is strictly positive. -/
theorem missionChipPeriod_pos : 0 < missionChipPeriod := by
  rw [missionChipPeriod_def]
  positivity [missionChipRate_pos]

/-- The ratio of the mission telemetry symbol rate to the PN ranging chip rate
equals $7 / 5$. -/
theorem missionSymbolRate_div_missionChipRate :
    missionSymbolRate / missionChipRate = 7 / 5 := by
  rw [missionSymbolRate_def, missionChipRate_def]; norm_num

/-- The ratio of the mission PN ranging chip period $T_c$ to the telemetry symbol
period $T$ equals $7 / 5$. -/
theorem missionChipPeriod_div_missionSymbolPeriod :
    missionChipPeriod / missionSymbolPeriod = 7 / 5 := by
  rw [missionChipPeriod_def, missionSymbolPeriod_def, missionChipRate_def, missionSymbolRate_def]
  norm_num

/-- The mission chip period $T_c = 1 / (3 \times 10^6)$ and telemetry symbol
period $T = 1 / (4.2 \times 10^6)$ satisfy the CCSDS recommendation 2.4.22A
non-commensurability condition $T_c \neq n T$ for all $n \in \mathbb{Z}^+$. -/
theorem isNonCommensurablePeriod_mission :
    IsNonCommensurablePeriod missionChipPeriod missionSymbolPeriod := by
  rw [isNonCommensurablePeriod_iff]
  intro n _ h_eq
  rw [missionChipPeriod_def, missionSymbolPeriod_def, missionChipRate_def,
    missionSymbolRate_def] at h_eq
  have h_real : (5 * n : ℕ) = (7 : ℝ) := by push_cast; linarith
  have h_nat : 5 * n = 7 := by exact_mod_cast h_real
  omega

/-! ### Near-Earth X-Band bandwidth limit and achievable telemetry bit rates -/

/-- The $10\text{ MHz}$ X-Band bandwidth allocation for Near-Earth Space Research
missions under SFCG frequency assignment regulations. -/
def xBandBandwidthAllocation : ℝ := (10000000 : ℝ)

/-- Definitional expansion of `xBandBandwidthAllocation`. -/
theorem xBandBandwidthAllocation_def : xBandBandwidthAllocation = (10000000 : ℝ) := by
  rw [xBandBandwidthAllocation]

/-- The Near-Earth X-Band bandwidth allocation is strictly positive. -/
theorem xBandBandwidthAllocation_pos : 0 < xBandBandwidthAllocation := by
  rw [xBandBandwidthAllocation_def]; norm_num

/-- The classical $8.7\text{ Mbps}$ telemetry bit rate limit for Near-Earth Space
Research missions using GMSK within the $10\text{ MHz}$ X-Band allocation. -/
def gmskXBandBitRateBound : ℝ := (8700000 : ℝ)

/-- Definitional expansion of `gmskXBandBitRateBound`. -/
theorem gmskXBandBitRateBound_def : gmskXBandBitRateBound = (8700000 : ℝ) := by
  rw [gmskXBandBitRateBound]

/-- The classical GMSK X-Band bit rate bound is strictly positive. -/
theorem gmskXBandBitRateBound_pos : 0 < gmskXBandBitRateBound := by
  rw [gmskXBandBitRateBound_def]; norm_num

/-- Uncoded telemetry bit rate $R \cdot b$ for a symbol rate $R$ and modulation
spectral efficiency $b$ bits per symbol. -/
def achievableBitRate (R : ℝ) (bitsPerSymbol : ℕ) : ℝ := R * (bitsPerSymbol : ℝ)

/-- Definitional expansion of `achievableBitRate`. -/
theorem achievableBitRate_def (R : ℝ) (bitsPerSymbol : ℕ) :
    achievableBitRate R bitsPerSymbol = R * (bitsPerSymbol : ℝ) := by rw [achievableBitRate]

/-- At $0$ bits per symbol, the achievable bit rate vanishes. -/
@[simp, grind =]
theorem achievableBitRate_zero_right (R : ℝ) : achievableBitRate R 0 = 0 := by
  simp [achievableBitRate_def]

/-- At symbol rate $R = 0$, the achievable bit rate vanishes. -/
@[simp, grind =]
theorem achievableBitRate_zero_left (bitsPerSymbol : ℕ) :
    achievableBitRate 0 bitsPerSymbol = 0 := by
  simp [achievableBitRate_def]

/-- For positive symbol rate $R > 0$ and positive bits per symbol $b > 0$, the
achievable bit rate is strictly positive. -/
theorem achievableBitRate_pos {R : ℝ} {bitsPerSymbol : ℕ}
    (hR : 0 < R) (hb : 0 < bitsPerSymbol) :
    0 < achievableBitRate R bitsPerSymbol := by
  rw [achievableBitRate_def]
  have hb_real : (0 : ℝ) < (bitsPerSymbol : ℝ) := Nat.cast_pos.mpr hb
  positivity

/-- At fixed positive symbol rate $R > 0$, the achievable bit rate is strictly
increasing in the number of bits per symbol. -/
theorem achievableBitRate_strictMono_bitsPerSymbol {R : ℝ} {b₁ b₂ : ℕ}
    (hR : 0 < R) (hb : b₁ < b₂) :
    achievableBitRate R b₁ < achievableBitRate R b₂ := by
  rw [achievableBitRate_def, achievableBitRate_def]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hb) hR

/-- At `missionSymbolRate` ($4.2\text{ Msymbol/s}$), QPSK ($2\text{ bits/symbol}$)
achieves a bit rate of $8.4\text{ Mbps}$. -/
theorem achievableBitRate_mission_qpsk :
    achievableBitRate missionSymbolRate 2 = 8400000 := by
  rw [achievableBitRate_def, missionSymbolRate_def]; norm_num

/-- At `missionSymbolRate` ($4.2\text{ Msymbol/s}$), 8-PSK ($3\text{ bits/symbol}$)
achieves a bit rate of $12.6\text{ Mbps}$. -/
theorem achievableBitRate_mission_psk8 :
    achievableBitRate missionSymbolRate 3 = 12600000 := by
  rw [achievableBitRate_def, missionSymbolRate_def]; norm_num

/-- At `missionSymbolRate` ($4.2\text{ Msymbol/s}$), 16-APSK ($4\text{ bits/symbol}$)
achieves a bit rate of $16.8\text{ Mbps}$. -/
theorem achievableBitRate_mission_apsk16 :
    achievableBitRate missionSymbolRate 4 = 16800000 := by
  rw [achievableBitRate_def, missionSymbolRate_def]; norm_num

/-- At `missionSymbolRate` ($4.2\text{ Msymbol/s}$), 32-APSK ($5\text{ bits/symbol}$)
achieves a bit rate of $21.0\text{ Mbps}$. -/
theorem achievableBitRate_mission_apsk32 :
    achievableBitRate missionSymbolRate 5 = 21000000 := by
  rw [achievableBitRate_def, missionSymbolRate_def]; norm_num

/-- At `missionSymbolRate` ($4.2\text{ Msymbol/s}$), 64-APSK ($6\text{ bits/symbol}$)
achieves a bit rate of $25.2\text{ Mbps}$. -/
theorem achievableBitRate_mission_apsk64 :
    achievableBitRate missionSymbolRate 6 = 25200000 := by
  rw [achievableBitRate_def, missionSymbolRate_def]; norm_num

/-- Every modulation with at least $3$ bits per symbol (8-PSK, 16-APSK, 32-APSK,
64-APSK) at `missionSymbolRate` strictly exceeds the $8.7\text{ Mbps}$ GMSK
X-Band bit rate bound. -/
theorem achievableBitRate_mission_gt_gmskBound {b : ℕ} (hb : 3 ≤ b) :
    gmskXBandBitRateBound < achievableBitRate missionSymbolRate b := by
  rw [gmskXBandBitRateBound_def, achievableBitRate_def, missionSymbolRate_def]
  have hb_real : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  linarith

/-- Every modulation with at least $5$ bits per symbol (32-APSK and 64-APSK) at
`missionSymbolRate` more than doubles the $8.7\text{ Mbps}$ GMSK X-Band bit rate
bound. -/
theorem achievableBitRate_mission_gt_two_mul_gmskBound {b : ℕ} (hb : 5 ≤ b) :
    2 * gmskXBandBitRateBound < achievableBitRate missionSymbolRate b := by
  rw [gmskXBandBitRateBound_def, achievableBitRate_def, missionSymbolRate_def]
  have hb_real : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  linarith

/-- At `missionSymbolRate`, 64-APSK ($b = 6$, $25.2\text{ Mbps}$) exceeds
$2.89\times$ the $8.7\text{ Mbps}$ GMSK X-Band bit rate bound. -/
theorem achievableBitRate_mission_apsk64_gt_gmskBound_mul :
    (289 / 100 : ℝ) * gmskXBandBitRateBound <
      achievableBitRate missionSymbolRate 6 := by
  rw [gmskXBandBitRateBound_def, achievableBitRate_mission_apsk64]; norm_num

/-- Energy per bit $E_b = P_{\mathrm{TM}} / (R \cdot b)$ as a function of the
received telemetry power $P_{\mathrm{TM}}$, symbol rate $R$, and spectral
efficiency $b$ bits per symbol. -/
noncomputable def energyPerBit (P_TM R : ℝ) (bitsPerSymbol : ℕ) : ℝ :=
  P_TM / achievableBitRate R bitsPerSymbol

/-- Definitional expansion of `energyPerBit`. -/
theorem energyPerBit_def (P_TM R : ℝ) (bitsPerSymbol : ℕ) :
    energyPerBit P_TM R bitsPerSymbol = P_TM / achievableBitRate R bitsPerSymbol := by
  rw [energyPerBit]

/-- Bit signal-to-noise ratio $E_b / N_0$ as a function of received telemetry
power $P_{\mathrm{TM}}$, symbol rate $R$, noise spectral density $N_0$, and
spectral efficiency $b$ bits per symbol. -/
noncomputable def bitSNR (P_TM R N_0 : ℝ) (bitsPerSymbol : ℕ) : ℝ :=
  energyPerBit P_TM R bitsPerSymbol / N_0

/-- Definitional expansion of `bitSNR`. -/
theorem bitSNR_def (P_TM R N_0 : ℝ) (bitsPerSymbol : ℕ) :
    bitSNR P_TM R N_0 bitsPerSymbol = energyPerBit P_TM R bitsPerSymbol / N_0 := by
  rw [bitSNR]

/-- Explicit quotient expression $E_b / N_0 = P_{\mathrm{TM}} / (R b N_0)$ for
`bitSNR`. -/
theorem bitSNR_eq_div (P_TM R N_0 : ℝ) (bitsPerSymbol : ℕ) :
    bitSNR P_TM R N_0 bitsPerSymbol = P_TM / (R * (bitsPerSymbol : ℝ) * N_0) := by
  rw [bitSNR_def, energyPerBit_def, achievableBitRate_def, div_div]

/-- At fixed positive telemetry power $P_{\mathrm{TM}} > 0$, symbol rate $R > 0$,
and noise density $N_0 > 0$, the bit signal-to-noise ratio $E_b / N_0$ is
strictly decreasing in the modulation spectral efficiency $b > 0$. -/
theorem bitSNR_strictAnti_bitsPerSymbol {P_TM R N_0 : ℝ} {b₁ b₂ : ℕ}
    (hP : 0 < P_TM) (hR : 0 < R) (hN : 0 < N_0) (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    bitSNR P_TM R N_0 b₂ < bitSNR P_TM R N_0 b₁ := by
  rw [bitSNR_def, bitSNR_def, energyPerBit_def, energyPerBit_def]
  apply div_lt_div_of_pos_right _ hN
  exact div_lt_div_of_pos_left hP (achievableBitRate_pos hR hb₁)
    (achievableBitRate_strictMono_bitsPerSymbol hR hb)

/-! ### Genie-aided jitter floor scaling, Table 1, and Figure 5 decibel curves -/

/-- Decade reduction of the loop noise bandwidth $B_L \mapsto B_L / 10$ reduces
the non-constant-envelope self-noise jitter floor by a factor of $10$. -/
theorem envelopeJitterFloor_decade_scaling (B_L T_c σ_P_sq : ℝ) :
    envelopeJitterFloor (B_L / 10) T_c σ_P_sq =
      envelopeJitterFloor B_L T_c σ_P_sq / 10 := by
  rw [envelopeJitterFloor_def, envelopeJitterFloor_def]; ring

/-- Across the loop bandwidths $B_L \in \{150, 1500, 15000\}\text{ Hz}$ evaluated
in the genie-aided receiver analysis, the self-noise jitter floor satisfies strict
ordering $\mathrm{floor}(150) < \mathrm{floor}(1500) < \mathrm{floor}(15000)$ for
any $T_c > 0$ and $\sigma_P^2 > 0$. -/
theorem envelopeJitterFloor_150_lt_1500_lt_15000 {T_c σ_P_sq : ℝ}
    (hT : 0 < T_c) (hσ : 0 < σ_P_sq) :
    envelopeJitterFloor 150 T_c σ_P_sq < envelopeJitterFloor 1500 T_c σ_P_sq ∧
      envelopeJitterFloor 1500 T_c σ_P_sq < envelopeJitterFloor 15000 T_c σ_P_sq :=
  ⟨envelopeJitterFloor_strictMono_bandwidth hT hσ (by norm_num),
    envelopeJitterFloor_strictMono_bandwidth hT hσ (by norm_num)⟩

/-- In the noiseless high-SNR limit $N_0 = 0$, the chip-period-normalized ranging
timing jitter upper bound equals the horizontal self-noise floor
$B_L T_c \sigma_P^2 / 8$. -/
@[simp, grind =]
theorem normalizedJitterUpperBound_zero_noise (B_L T_c P σ_P_sq : ℝ) :
    normalizedJitterUpperBound B_L T_c 0 P σ_P_sq = B_L * T_c * σ_P_sq / 8 := by
  rw [normalizedJitterUpperBound_def]; ring

/-- Decade reduction of the loop noise bandwidth $B_L \mapsto B_L / 10$ reduces
the high-SNR normalized jitter floor by a factor of $10$. -/
theorem normalizedJitterUpperBound_zero_noise_decade_scaling (B_L T_c P σ_P_sq : ℝ) :
    normalizedJitterUpperBound (B_L / 10) T_c 0 P σ_P_sq =
      normalizedJitterUpperBound B_L T_c 0 P σ_P_sq / 10 := by
  rw [normalizedJitterUpperBound_zero_noise, normalizedJitterUpperBound_zero_noise]; ring

/-- The excess of `normalizedJitterUpperBound` above its high-SNR horizontal
asymptote $B_L T_c \sigma_P^2 / 8$ equals the classical constant-envelope
thermal term $1 / (8 \cdot \mathrm{SNR}_L)$ with
$\mathrm{SNR}_L = P / (N_0 B_L)$. -/
theorem normalizedJitterUpperBound_sub_floor_eq_inv_eight_loopSNR
    {B_L T_c N_0 P σ_P_sq : ℝ} (hB : B_L ≠ 0) (hN : N_0 ≠ 0) :
    normalizedJitterUpperBound B_L T_c N_0 P σ_P_sq - B_L * T_c * σ_P_sq / 8 =
      1 / (8 * (P / (N_0 * B_L))) := by
  rw [normalizedJitterUpperBound_eq_inv_loopSNR_add_floor hB hN]; ring

/-- Telemetry power variance $\sigma_P^2 = 0.240$ for SRRC-filtered QPSK with
roll-off factor $\beta = 0.2$. -/
noncomputable def qpskRolloff02PowerVariance : ℝ := 240 / 1000

/-- Definitional expansion of `qpskRolloff02PowerVariance`. -/
theorem qpskRolloff02PowerVariance_def :
    qpskRolloff02PowerVariance = 240 / 1000 := by rw [qpskRolloff02PowerVariance]

/-- Telemetry power variance $\sigma_P^2 = 0.483$ for SRRC-filtered 64-APSK with
roll-off factor $\beta = 0.2$. -/
noncomputable def apsk64Rolloff02PowerVariance : ℝ := 483 / 1000

/-- Definitional expansion of `apsk64Rolloff02PowerVariance`. -/
theorem apsk64Rolloff02PowerVariance_def :
    apsk64Rolloff02PowerVariance = 483 / 1000 := by rw [apsk64Rolloff02PowerVariance]

/-- For roll-off $\beta = 0.2$ at `missionChipPeriod` and any positive loop noise
bandwidth $B_L > 0$, the QPSK self-noise jitter floor ($\sigma_P^2 = 0.240$) is
strictly less than half of the 64-APSK self-noise jitter floor
($\sigma_P^2 = 0.483$). -/
theorem envelopeJitterFloor_qpsk_lt_half_apsk64 {B_L : ℝ} (hB : 0 < B_L) :
    envelopeJitterFloor B_L missionChipPeriod qpskRolloff02PowerVariance <
      (1 / 2 : ℝ) *
        envelopeJitterFloor B_L missionChipPeriod apsk64Rolloff02PowerVariance := by
  rw [envelopeJitterFloor_def, envelopeJitterFloor_def,
    qpskRolloff02PowerVariance_def, apsk64Rolloff02PowerVariance_def]
  have hT : 0 < missionChipPeriod := missionChipPeriod_pos
  have hBT : 0 < B_L * missionChipPeriod ^ 3 := by positivity
  linarith

/-- For roll-off $\beta = 0.2$ at `missionChipPeriod` and any positive loop noise
bandwidth $B_L > 0$, the excess ranging jitter gap above the constant-envelope
theoretical jitter for QPSK is strictly less than half the excess gap for
64-APSK. -/
theorem rangingJitterUpperBound_sub_theoretical_qpsk_lt_half_apsk64
    {B_L N_0 P : ℝ} (hB : 0 < B_L) :
    rangingJitterUpperBound B_L missionChipPeriod N_0 P qpskRolloff02PowerVariance -
        theoreticalRangingJitter B_L missionChipPeriod N_0 P <
      (1 / 2 : ℝ) *
        (rangingJitterUpperBound B_L missionChipPeriod N_0 P apsk64Rolloff02PowerVariance -
          theoreticalRangingJitter B_L missionChipPeriod N_0 P) := by
  rw [rangingJitterUpperBound_eq_theoretical_add_floor,
    rangingJitterUpperBound_eq_theoretical_add_floor,
    add_sub_cancel_left, add_sub_cancel_left]
  exact envelopeJitterFloor_qpsk_lt_half_apsk64 hB

/-- Normalized double-sided loop bandwidth parameter $\gamma = 2 B_L T_c$ used in
the Figure 5 genie-aided jitter bound curves. -/
def fig5LoopBandwidthRatio (B_L T_c : ℝ) : ℝ := 2 * B_L * T_c

/-- Definitional expansion of `fig5LoopBandwidthRatio`. -/
theorem fig5LoopBandwidthRatio_def (B_L T_c : ℝ) :
    fig5LoopBandwidthRatio B_L T_c = 2 * B_L * T_c := by rw [fig5LoopBandwidthRatio]

/-- At $B_L = 150\text{ Hz}$ and `missionChipPeriod` ($R_c = 3\text{ Mchip/s}$),
the normalized loop bandwidth parameter equals $\gamma = 10^{-4}$. -/
theorem fig5LoopBandwidthRatio_150 :
    fig5LoopBandwidthRatio 150 missionChipPeriod = 1 / 10000 := by
  rw [fig5LoopBandwidthRatio_def, missionChipPeriod_def, missionChipRate_def]; norm_num

/-- At $B_L = 1500\text{ Hz}$ and `missionChipPeriod` ($R_c = 3\text{ Mchip/s}$),
the normalized loop bandwidth parameter equals $\gamma = 10^{-3}$. -/
theorem fig5LoopBandwidthRatio_1500 :
    fig5LoopBandwidthRatio 1500 missionChipPeriod = 1 / 1000 := by
  rw [fig5LoopBandwidthRatio_def, missionChipPeriod_def, missionChipRate_def]; norm_num

/-- At $B_L = 15000\text{ Hz}$ and `missionChipPeriod` ($R_c = 3\text{ Mchip/s}$),
the normalized loop bandwidth parameter equals $\gamma = 10^{-2}$. -/
theorem fig5LoopBandwidthRatio_15000 :
    fig5LoopBandwidthRatio 15000 missionChipPeriod = 1 / 100 := by
  rw [fig5LoopBandwidthRatio_def, missionChipPeriod_def, missionChipRate_def]; norm_num

/-- Exact equivalence between `normalizedJitterUpperBound` and the Figure 5
decibel-parameterized upper-bound curve
$\gamma \sigma_P^2 / 16 + 10^{-\mathrm{dB}(P / (N_0 B_L)) / 10} / 8$ where
$\gamma = 2 B_L T_c$. -/
theorem normalizedJitterUpperBound_eq_fig5_curve
    {B_L T_c N_0 P σ_P_sq : ℝ} (hB : 0 < B_L) (hN : 0 < N_0) (hP : 0 < P) :
    normalizedJitterUpperBound B_L T_c N_0 P σ_P_sq =
      fig5LoopBandwidthRatio B_L T_c / 16 * σ_P_sq +
        RadioPropagation.fromDecibel (-RadioPropagation.toDecibel (P / (N_0 * B_L))) / 8 := by
  have hSNR : 0 < P / (N_0 * B_L) := div_pos hP (mul_pos hN hB)
  rw [normalizedJitterUpperBound_eq_inv_loopSNR_add_floor hB.ne' hN.ne',
    fig5LoopBandwidthRatio_def, RadioPropagation.fromDecibel_neg,
    RadioPropagation.fromDecibel_toDecibel hSNR]
  field_simp [hP.ne', hN.ne', hB.ne']
  ring

/-- Decade reduction of the loop noise bandwidth $B_L \mapsto B_L / 10$ lowers
the decibel self-noise jitter floor by exactly $10\text{ dB}$. -/
theorem toDecibel_envelopeJitterFloor_decade_scaling
    {B_L T_c σ_P_sq : ℝ} (hB : 0 < B_L) (hT : 0 < T_c) (hσ : 0 < σ_P_sq) :
    RadioPropagation.toDecibel (envelopeJitterFloor (B_L / 10) T_c σ_P_sq) =
      RadioPropagation.toDecibel (envelopeJitterFloor B_L T_c σ_P_sq) - 10 := by
  have hFloor : 0 < envelopeJitterFloor B_L T_c σ_P_sq := by
    rw [envelopeJitterFloor_def]
    positivity
  rw [envelopeJitterFloor_decade_scaling,
    RadioPropagation.toDecibel_div hFloor (by norm_num),
    RadioPropagation.toDecibel_ten]

/-! ### Concrete PSK/APSK constellations and joint intended-domain non-vacuity -/

/-- Ring radii $\{\sqrt{1/2}, \sqrt{3/2}\}$ of a concrete unit-average-energy
two-ring APSK constellation. -/
noncomputable def twoRingAPSKRadii : Finset ℝ :=
  {Real.sqrt (1 / 2), Real.sqrt (3 / 2)}

/-- Definitional expansion of `twoRingAPSKRadii`. -/
theorem twoRingAPSKRadii_def :
    twoRingAPSKRadii = {Real.sqrt (1 / 2), Real.sqrt (3 / 2)} := by
  rw [twoRingAPSKRadii]

/-- Concrete two-ring APSK constellation $\{(\sqrt{1/2} : \mathbb{C}),
(\sqrt{3/2} : \mathbb{C})\}$ with distinct inner and outer ring radii. -/
noncomputable def twoRingAPSKConstellation : Set ℂ :=
  {(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (3 / 2) : ℂ)}

/-- Definitional expansion of `twoRingAPSKConstellation`. -/
theorem twoRingAPSKConstellation_def :
    twoRingAPSKConstellation = {(Real.sqrt (1 / 2) : ℂ), (Real.sqrt (3 / 2) : ℂ)} := by
  rw [twoRingAPSKConstellation]

/-- The concrete two-ring constellation `twoRingAPSKConstellation` is a valid
APSK constellation with ring radii `twoRingAPSKRadii`. -/
theorem isAPSKConstellation_twoRingAPSK :
    IsAPSKConstellation twoRingAPSKRadii twoRingAPSKConstellation := by
  rw [isAPSKConstellation_iff]
  refine ⟨⟨(Real.sqrt (1 / 2) : ℂ), by rw [twoRingAPSKConstellation_def]; simp⟩, ?_, ?_⟩
  · intro r hr
    rw [twoRingAPSKRadii_def] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> positivity
  · intro z hz
    rw [twoRingAPSKConstellation_def] at hz
    rw [twoRingAPSKRadii_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert,
      Finset.coe_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl (Complex.norm_of_nonneg (Real.sqrt_nonneg _))
    · exact Or.inr (Complex.norm_of_nonneg (Real.sqrt_nonneg _))

/-- The two-ring APSK constellation `twoRingAPSKConstellation` does not lie on
the unit circle, witnessing that `IsAPSKConstellation` strictly generalizes
`IsPSKConstellation` to multi-ring non-constant-envelope constellations. -/
theorem not_isPSKConstellation_twoRingAPSK :
    ¬ IsPSKConstellation twoRingAPSKConstellation := by
  rw [isPSKConstellation_iff]
  rintro ⟨_, hnorm⟩
  have h1 : ‖(Real.sqrt (1 / 2) : ℂ)‖ = 1 :=
    hnorm _ (by rw [twoRingAPSKConstellation_def]; simp)
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
  have hsq : Real.sqrt (1 / 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h1]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The standard 4-point QPSK constellation $\{1, i, -1, -i\}$ is a valid unit-circle
PSK constellation. -/
theorem isPSKConstellation_qpsk :
    IsPSKConstellation {1, Complex.I, -1, -Complex.I} := by
  rw [isPSKConstellation_iff]
  refine ⟨⟨1, by simp⟩, fun z hz ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- Ring radii $\{1 / 2, \sqrt{5} / 2\}$ of a concrete CCSDS-style `4+12`
zero-mean unit-average-power 16-APSK constellation. -/
noncomputable def apsk16Radii : Finset ℝ :=
  {1 / 2, Real.sqrt 5 / 2}

/-- Definitional expansion of `apsk16Radii`. -/
theorem apsk16Radii_def :
    apsk16Radii = {1 / 2, Real.sqrt 5 / 2} := by
  rw [apsk16Radii]

/-- Concrete CCSDS-style `4+12` two-ring 16-APSK constellation with inner ring
of $4$ points at radius $r_1 = 1 / 2$ and outer ring of $12$ points at radius
$r_2 = \sqrt{5} / 2$ (satisfying $4 r_1^2 + 12 r_2^2 = 16$). -/
noncomputable def apsk16Constellation : Finset ℂ :=
  {(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} ∪
    (Finset.univ : Finset (Fin 12)).image (fun k ↦
      ((Real.sqrt 5 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6)))

/-- Definitional expansion of `apsk16Constellation`. -/
theorem apsk16Constellation_def :
    apsk16Constellation =
      {(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} ∪
        (Finset.univ : Finset (Fin 12)).image (fun k ↦
          ((Real.sqrt 5 / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6))) := by
  rw [apsk16Constellation]

private noncomputable def apsk16OuterPt (k : Fin 12) : ℂ :=
  ((Real.sqrt 5 / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6))

private theorem apsk16OuterPt_def (k : Fin 12) :
    apsk16OuterPt k =
      ((Real.sqrt 5 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6)) := by
  rw [apsk16OuterPt]

private lemma norm_apsk16OuterPt (k : Fin 12) :
    ‖apsk16OuterPt k‖ = Real.sqrt 5 / 2 := by
  rw [apsk16OuterPt_def, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have harg : Complex.I * ((k.val : ℝ) * Real.pi / 6) =
      (((k.val : ℝ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma apsk16OuterPt_injective : Function.Injective apsk16OuterPt := by
  intro a b hab
  rw [apsk16OuterPt_def, apsk16OuterPt_def] at hab
  have hr_ne : ((Real.sqrt 5 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hr_ne hab)
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero] at him
  have hpi : ((a.val : ℝ) - (b.val : ℝ) - 12 * (m : ℝ)) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.mp hpi with h0 | hpi0
  · have hint : (a.val : ℤ) - (b.val : ℤ) - 12 * m = 0 := by exact_mod_cast h0
    exact Fin.ext (by omega)
  · exact absurd hpi0 Real.pi_ne_zero

private lemma mem_apsk16Inner_norm {z : ℂ}
    (hz : z ∈ ({(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ)) :
    ‖z‖ = 1 / 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma disjoint_apsk16Inner_outer :
    Disjoint ({(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ)
      ((Finset.univ : Finset (Fin 12)).image apsk16OuterPt) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz₂
  have hsq : ((1 / 2 : ℝ)) ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
    rw [← mem_apsk16Inner_norm hz₁, norm_apsk16OuterPt k]
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private lemma card_apsk16Inner :
    ({(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ).card = 4 := by
  have h1 : (1 / 2 : ℂ) ∉ ({Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]; norm_num
  have h2 : Complex.I / 2 ∉ ({-(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]; norm_num
  have h3 : -(1 / 2 : ℂ) ∉ ({-Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_singleton, Complex.ext_iff]; norm_num
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

private lemma card_apsk16Outer :
    ((Finset.univ : Finset (Fin 12)).image apsk16OuterPt).card = 12 := by
  rw [Finset.card_image_of_injective _ apsk16OuterPt_injective, Finset.card_fin]

private lemma apsk16Constellation_eq_union :
    apsk16Constellation =
      {(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} ∪
        (Finset.univ : Finset (Fin 12)).image apsk16OuterPt := by
  rw [apsk16Constellation_def]
  rfl

/-- The CCSDS-style `4+12` 16-APSK constellation `apsk16Constellation` contains
exactly $16$ distinct points. -/
theorem card_apsk16Constellation :
    apsk16Constellation.card = 16 := by
  rw [apsk16Constellation_eq_union, Finset.card_union_of_disjoint disjoint_apsk16Inner_outer,
    card_apsk16Inner, card_apsk16Outer]

/-- The concrete `4+12` 16-APSK constellation `apsk16Constellation` is a valid
APSK constellation with ring radii `apsk16Radii = {1/2, √5/2}`. -/
theorem isAPSKConstellation_apsk16 :
    IsAPSKConstellation apsk16Radii (apsk16Constellation : Set ℂ) := by
  rw [isAPSKConstellation_iff]
  refine ⟨⟨(1 / 2 : ℂ), by rw [Finset.mem_coe, apsk16Constellation_eq_union]; simp⟩, ?_, ?_⟩
  · intro r hr
    rw [apsk16Radii_def] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> positivity
  · intro z hz
    rw [Finset.mem_coe, apsk16Constellation_eq_union, Finset.mem_union] at hz
    rw [apsk16Radii_def, Finset.coe_insert, Finset.coe_singleton]
    rcases hz with hz₁ | hz₂
    · exact Or.inl (mem_apsk16Inner_norm hz₁)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz₂
      exact Or.inr (norm_apsk16OuterPt k)

/-- The concrete `4+12` 16-APSK constellation `apsk16Constellation` does not lie
on the unit circle. -/
theorem not_isPSKConstellation_apsk16 :
    ¬ IsPSKConstellation (apsk16Constellation : Set ℂ) := by
  rw [isPSKConstellation_iff]
  rintro ⟨_, hnorm⟩
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 :=
    hnorm _ (by rw [Finset.mem_coe, apsk16Constellation_eq_union]; simp)
  norm_num at h1

/-- The concrete `4+12` 16-APSK constellation has zero symbol mean:
$\sum_{z \in \Omega_{16}} z = 0$. -/
theorem sum_apsk16Constellation_eq_zero :
    ∑ z ∈ apsk16Constellation, z = 0 := by
  rw [apsk16Constellation_eq_union, Finset.sum_union disjoint_apsk16Inner_outer]
  have h1 : (1 / 2 : ℂ) ∉ ({Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]; norm_num
  have h2 : Complex.I / 2 ∉ ({-(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]; norm_num
  have h3 : -(1 / 2 : ℂ) ∉ ({-Complex.I / 2} : Finset ℂ) := by
    simp only [Finset.mem_singleton, Complex.ext_iff]; norm_num
  have h_in :
      ∑ z ∈ ({(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ), z = 0 := by
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    ring
  have h_out :
      ∑ z ∈ (Finset.univ : Finset (Fin 12)).image apsk16OuterPt, z = 0 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ apsk16OuterPt_injective hab)]
    have h_mul :
        (∑ k : Fin 12, apsk16OuterPt k) =
          ((Real.sqrt 5 / 2 : ℝ) : ℂ) *
            ∑ k : Fin 12, Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ apsk16OuterPt_def k
    have h_phase :
        (∑ k : Fin 12, Complex.exp (Complex.I * ((k.val : ℝ) * Real.pi / 6))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Complex.exp (Complex.I * ((k : ℝ) * Real.pi / 6)))]
      rw [show (12 : ℕ) = 6 + 6 from rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have harg : Complex.I * (((6 + k : ℕ) : ℝ) * Real.pi / 6) =
          (Real.pi : ℂ) * Complex.I + Complex.I * ((k : ℝ) * Real.pi / 6) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, add_neg_cancel]
    rw [h_mul, h_phase, mul_zero]
  rw [h_in, h_out, add_zero]

private lemma sum_apsk16Constellation_radial (f : ℝ → ℝ) :
    (∑ z ∈ apsk16Constellation, f ‖z‖) =
      4 * f (1 / 2) + 12 * f (Real.sqrt 5 / 2) := by
  rw [apsk16Constellation_eq_union, Finset.sum_union disjoint_apsk16Inner_outer]
  have h_in :
      ∑ z ∈ ({(1 / 2 : ℂ), Complex.I / 2, -(1 / 2 : ℂ), -Complex.I / 2} : Finset ℂ), f ‖z‖ =
        4 * f (1 / 2) := by
    rw [Finset.sum_congr rfl (fun z hz ↦ congrArg f (mem_apsk16Inner_norm hz)),
      Finset.sum_const, card_apsk16Inner, nsmul_eq_mul]
    norm_num
  have h_out :
      ∑ z ∈ (Finset.univ : Finset (Fin 12)).image apsk16OuterPt, f ‖z‖ =
        12 * f (Real.sqrt 5 / 2) := by
    have hc :
        ∑ z ∈ (Finset.univ : Finset (Fin 12)).image apsk16OuterPt, f ‖z‖ =
          ∑ _z ∈ (Finset.univ : Finset (Fin 12)).image apsk16OuterPt, f (Real.sqrt 5 / 2) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [norm_apsk16OuterPt]
    rw [hc, Finset.sum_const, card_apsk16Outer, nsmul_eq_mul]
    norm_num
  rw [h_in, h_out]

/-- The concrete `4+12` 16-APSK constellation has unitary average symbol power:
$\frac{1}{16} \sum_{z \in \Omega_{16}} \|z\|^2 = 1$. -/
theorem avgPower_apsk16Constellation :
    (∑ z ∈ apsk16Constellation, ‖z‖ ^ 2) / 16 = 1 := by
  rw [sum_apsk16Constellation_radial (fun r : ℝ ↦ r ^ 2),
    div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- For uniform symbol distribution over `apsk16Constellation`, the discrete
constellation envelope power variance equals
$\frac{1}{16} \sum_{z \in \Omega_{16}} (\|z\|^2 - 1)^2 = 3 / 16$. -/
theorem discreteEnvelopePowerVariance_apsk16 :
    (∑ z ∈ apsk16Constellation, (‖z‖ ^ 2 - 1) ^ 2) / 16 = 3 / 16 := by
  rw [sum_apsk16Constellation_radial (fun r : ℝ ↦ (r ^ 2 - 1) ^ 2),
    div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Closed-form evaluation of `loopNoiseBandwidth` for a constant unit loop
filter $H(f) = 1$. -/
theorem loopNoiseBandwidth_const_one (T_c K_ε : ℝ) :
    loopNoiseBandwidth T_c K_ε (fun _ ↦ 1) =
      (1 / T_c) * ‖((K_ε : ℂ) / (1 + (K_ε : ℂ)))‖ ^ 2 := by
  rw [loopNoiseBandwidth_def]
  have h_const :
      (fun f : ℝ ↦ ‖ctlClosedLoopTransfer K_ε (fun _ ↦ 1) f‖ ^ 2) =
        fun _ ↦ ‖((K_ε : ℂ) / (1 + (K_ε : ℂ)))‖ ^ 2 := by
    ext f
    rw [ctlClosedLoopTransfer_def, mul_one]
  rw [h_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- For positive chip period $T_c > 0$ and positive mid-phase gain $K_\varepsilon > 0$,
the loop noise bandwidth of the constant unit loop filter $H(f) = 1$ is strictly
positive. -/
theorem loopNoiseBandwidth_const_one_pos {T_c K_ε : ℝ}
    (hT : 0 < T_c) (hK : 0 < K_ε) :
    0 < loopNoiseBandwidth T_c K_ε (fun _ ↦ 1) := by
  rw [loopNoiseBandwidth_const_one]
  have hK_ne : (K_ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  have h1K_ne : 1 + (K_ε : ℂ) ≠ 0 := by
    intro h_eq
    have h_re := congrArg Complex.re h_eq
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.zero_re] at h_re
    linarith
  have h_div_ne : ((K_ε : ℂ) / (1 + (K_ε : ℂ))) ≠ 0 := div_ne_zero hK_ne h1K_ne
  have h_norm_pos : 0 < ‖((K_ε : ℂ) / (1 + (K_ε : ℂ)))‖ := norm_pos_iff.mpr h_div_ne
  positivity

/-- Joint intended-domain non-vacuity witness: there exist concrete space-mission
parameters and a closed-loop filter transfer function simultaneously satisfying
CCSDS 2.4.22A period non-commensurability, strict positivity of all physical
rates, powers, and loop noise bandwidth, interval integrability of the closed-loop
transfer function, the closed-form ranging timing variance upper bound, a
strictly positive non-constant-envelope self-noise jitter gap above the
constant-envelope theoretical ranging jitter, and the concrete `4+12` 16-APSK
constellation separation from PSK. -/
theorem exists_intendedDomain_apsk_pnRanging_witness :
    ∃ (T_c T P σ_P_sq N_0 : ℝ) (H : ℝ → ℂ),
      IsNonCommensurablePeriod T_c T ∧
      (0 < T_c ∧ 0 < T ∧ 0 < P ∧ 0 < σ_P_sq ∧ 0 < N_0) ∧
      IntervalIntegrable
        (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain P) H f‖ ^ 2) volume 0 (1 / T_c) ∧
      0 < loopNoiseBandwidth T_c (midPhaseGain P) H ∧
      0 < filteredTimingVariance T_c (midPhaseGain P) H
        (loopErrorVariance (T_c * N_0) (P * σ_P_sq * T_c ^ 2) (midPhaseGain P)) ∧
      filteredTimingVariance T_c (midPhaseGain P) H
        (loopErrorVariance (T_c * N_0) (P * σ_P_sq * T_c ^ 2) (midPhaseGain P)) ≤
        rangingJitterUpperBound (loopNoiseBandwidth T_c (midPhaseGain P) H) T_c N_0 P σ_P_sq ∧
      theoreticalRangingJitter (loopNoiseBandwidth T_c (midPhaseGain P) H) T_c N_0 P <
        rangingJitterUpperBound (loopNoiseBandwidth T_c (midPhaseGain P) H) T_c N_0 P σ_P_sq ∧
      IsAPSKConstellation apsk16Radii (apsk16Constellation : Set ℂ) ∧
      ¬ IsPSKConstellation (apsk16Constellation : Set ℂ) := by
  have h_const :
      (fun f : ℝ ↦ ‖ctlClosedLoopTransfer (midPhaseGain 1) (fun _ ↦ 1) f‖ ^ 2) =
        fun _ ↦ ‖ctlClosedLoopTransfer (midPhaseGain 1) (fun _ ↦ 1) 0‖ ^ 2 := by
    ext f
    rw [ctlClosedLoopTransfer_def, ctlClosedLoopTransfer_def]
  have hInt :
      IntervalIntegrable
        (fun f ↦ ‖ctlClosedLoopTransfer (midPhaseGain 1) (fun _ ↦ 1) f‖ ^ 2)
        volume 0 (1 / missionChipPeriod) := by
    rw [h_const]
    exact intervalIntegrable_const
  have hB : 0 < loopNoiseBandwidth missionChipPeriod (midPhaseGain 1) (fun _ ↦ 1) :=
    loopNoiseBandwidth_const_one_pos missionChipPeriod_pos (midPhaseGain_pos zero_lt_one)
  have hT : 0 < missionChipPeriod := missionChipPeriod_pos
  have hK : 0 < midPhaseGain 1 := midPhaseGain_pos zero_lt_one
  have hσ : 0 < apsk64Rolloff02PowerVariance := by
    rw [apsk64Rolloff02PowerVariance_def]
    norm_num
  refine ⟨missionChipPeriod, missionSymbolPeriod, 1, apsk64Rolloff02PowerVariance, 1,
    fun _ ↦ 1, isNonCommensurablePeriod_mission,
    ⟨missionChipPeriod_pos, missionSymbolPeriod_pos, zero_lt_one, hσ, zero_lt_one⟩,
    hInt, hB, ?_, ?_, ?_, isAPSKConstellation_apsk16, not_isPSKConstellation_apsk16⟩
  · rw [filteredTimingVariance_eq_loopNoiseBandwidth_mul, loopErrorVariance_def]
    positivity
  · exact filteredTimingVariance_le_rangingJitterUpperBound (fun _ ↦ 1)
      missionChipPeriod_pos zero_lt_one hInt rfl le_rfl
  · rw [rangingJitterUpperBound_eq_theoretical_add_floor, lt_add_iff_pos_right,
      envelopeJitterFloor_def]
    positivity

end Papers.arxiv_2104_14397
