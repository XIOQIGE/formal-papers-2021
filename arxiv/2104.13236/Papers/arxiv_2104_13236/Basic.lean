module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# System Model, TDD Frame Timing, and WDM Wavelength Allocation

This module formalizes under standard Lean axioms the physical-layer unit conversions, on-off
keying (OOK) modulation constellation, time-division duplexing (TDD) multi-slot frame and relay
pipeline timing, wavelength-division multiplexing (WDM) wavelength allocation, and link-direction,
transmission-scheme, and weather-attenuation regimes for a triple-hop UAV-assisted underwater
sensor network (UWSN).

## Main declarations

* `Papers.arxiv_2104_13236.dbToLinear`, `Papers.arxiv_2104_13236.dbPerKmToNpPerKm`,
  `Papers.arxiv_2104_13236.ookSymbol`: decibel-to-linear and neper conversions and OOK symbol
  alphabet.
* `Papers.arxiv_2104_13236.TddFrame`, `Papers.arxiv_2104_13236.table3TddFrame`: TDD slot,
  single-link frame, and three-hop DBF pipeline durations, together with strict efficiency bounds
  `0 < η < 1`.
* `Papers.arxiv_2104_13236.wdmReciprocalWavelengthNm`,
  `Papers.arxiv_2104_13236.wdmWavelengthNm`: WDM reciprocal-wavelength grid around `532` nm,
  ceiling-index identity, strict positivity up to `k ≤ 100000`, and conjugate midpoint symmetry.
* `Papers.arxiv_2104_13236.LinkDirection`, `Papers.arxiv_2104_13236.FsoScheme`,
  `Papers.arxiv_2104_13236.WeatherRegime`: downlink/uplink indices, direct vs retro-reflection
  FSO modes, and atmospheric attenuation regimes (`clear < snowy < foggy`).

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 2 and Fig. 2: `ookSymbol`, `TddFrame`,
    `TddFrame.slotDuration`, `TddFrame.totalDuration`, `TddFrame.dbfPipelineDuration`,
    `TddFrame.dataEfficiency`, `table3TddFrame`.
  - Section 4, Eq. (42), Fig. 6,
    and Table 1: `wdmReciprocalWavelengthNm`, `wdmWavelengthNm`,
    `wdmReciprocalWavelengthNm_eq_ceil`, `wdmWavelengthNm_one`, `wdmWavelengthNm_pos`,
    `wdmReciprocalWavelengthNm_symm`, `LinkDirection`, `FsoScheme`, `WeatherRegime`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2104_13236

/-! ### 1. Unit Conversions, OOK Modulation, and TDD Frame Structure -/

section UnitAndTdd

/-- Converts a decibel value `xDb` to linear power ratio `10 ^ (xDb / 10)`. -/
def dbToLinear (xDb : ℝ) : ℝ := (10 : ℝ) ^ (xDb / 10)

/-- Unfolding formula for `dbToLinear`. -/
theorem dbToLinear_def (xDb : ℝ) : dbToLinear xDb = (10 : ℝ) ^ (xDb / 10) := by rfl

/-- `dbToLinear` is strictly positive for all real inputs. -/
theorem dbToLinear_pos (xDb : ℝ) : 0 < dbToLinear xDb := by
  rw [dbToLinear_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Strict monotonicity of `dbToLinear`. -/
theorem dbToLinear_strictMono : StrictMono dbToLinear := by
  intro a b hab
  rw [dbToLinear_def, dbToLinear_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Converts an attenuation coefficient from decibels per kilometer to nepers per kilometer. -/
def dbPerKmToNpPerKm (αDb : ℝ) : ℝ := αDb * Real.log 10 / 10

/-- Unfolding formula for `dbPerKmToNpPerKm`. -/
theorem dbPerKmToNpPerKm_def (αDb : ℝ) :
    dbPerKmToNpPerKm αDb = αDb * Real.log 10 / 10 := by rfl

/-- `dbPerKmToNpPerKm` is strictly positive whenever `0 < αDb`. -/
theorem dbPerKmToNpPerKm_pos {αDb : ℝ} (hα : 0 < αDb) : 0 < dbPerKmToNpPerKm αDb := by
  rw [dbPerKmToNpPerKm_def]
  exact div_pos (mul_pos hα (Real.log_pos (by norm_num))) (by norm_num)

/-- Strict monotonicity of `dbPerKmToNpPerKm`. -/
theorem dbPerKmToNpPerKm_strictMono : StrictMono dbPerKmToNpPerKm := by
  intro a b hab
  rw [dbPerKmToNpPerKm_def, dbPerKmToNpPerKm_def]
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  nlinarith

/-- Beer–Lambert exponential attenuation with `dbPerKmToNpPerKm` matches base-10 decibel loss. -/
theorem exp_neg_dbPerKmToNpPerKm_mul (αDb d : ℝ) :
    Real.exp (-dbPerKmToNpPerKm αDb * d) = (10 : ℝ) ^ (-(αDb * d / 10)) := by
  rw [dbPerKmToNpPerKm_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
  congr 1
  ring

/-- On-off keying (OOK) constellation symbol mapping `false ↦ 0` and `true ↦ √P`. -/
def ookSymbol (P : ℝ) (bit : Bool) : ℝ := if bit then √P else 0

/-- Unfolding formula for `ookSymbol`. -/
theorem ookSymbol_def (P : ℝ) (bit : Bool) :
    ookSymbol P bit = if bit then √P else 0 := by rfl

/-- Evaluation of `ookSymbol` on bit `false`. -/
@[simp]
theorem ookSymbol_false (P : ℝ) : ookSymbol P false = 0 := by rfl

/-- Evaluation of `ookSymbol` on bit `true`. -/
@[simp]
theorem ookSymbol_true (P : ℝ) : ookSymbol P true = √P := by rfl

/-- `ookSymbol` is nonnegative for every real parameter `P` and bit. -/
theorem ookSymbol_nonneg (P : ℝ) (bit : Bool) : 0 ≤ ookSymbol P bit := by
  cases bit <;> simp [Real.sqrt_nonneg]

/-- Squared amplitude of an active OOK symbol at nonnegative transmit power `P`. -/
theorem ookSymbol_true_sq {P : ℝ} (hP : 0 ≤ P) : ookSymbol P true ^ 2 = P := by
  simp [Real.sq_sqrt hP]

/-- Time-division duplexing (TDD) multi-slot transmission frame parameters for the triple-hop
UWSN, partitioning frame time into a synchronization header, `L` uplink/downlink data slots, and a
termination trailer slot. -/
structure TddFrame where
  /-- Number of underwater sensor nodes `K`. -/
  numNodes : ℕ
  /-- Number of TDD data slots `L`. -/
  numSlots : ℕ
  /-- Synchronization header slot duration `τ_HS`. -/
  headerDuration : ℝ
  /-- Uplink sub-slot duration `τ_u` within each data slot. -/
  uplinkDuration : ℝ
  /-- Downlink sub-slot duration `τ_d` within each data slot. -/
  downlinkDuration : ℝ
  /-- Connection termination trailer slot duration `τ_TS`. -/
  trailerDuration : ℝ
  /-- Positivity of sensor node count. -/
  numNodes_pos : 0 < numNodes
  /-- Positivity of TDD data slot count. -/
  numSlots_pos : 0 < numSlots
  /-- Positivity of header slot duration. -/
  headerDuration_pos : 0 < headerDuration
  /-- Positivity of uplink sub-slot duration. -/
  uplinkDuration_pos : 0 < uplinkDuration
  /-- Positivity of downlink sub-slot duration. -/
  downlinkDuration_pos : 0 < downlinkDuration
  /-- Positivity of trailer slot duration. -/
  trailerDuration_pos : 0 < trailerDuration

/-- Total duration `τ = τ_u + τ_d` of a single TDD data slot. -/
def TddFrame.slotDuration (f : TddFrame) : ℝ :=
  f.uplinkDuration + f.downlinkDuration

/-- Unfolding formula for `TddFrame.slotDuration`. -/
theorem TddFrame.slotDuration_def (f : TddFrame) :
    f.slotDuration = f.uplinkDuration + f.downlinkDuration := by rfl

/-- Downlink sub-slot complementarity `τ_d = τ - τ_u`. -/
theorem TddFrame.downlinkDuration_eq_sub (f : TddFrame) :
    f.downlinkDuration = f.slotDuration - f.uplinkDuration := by
  rw [TddFrame.slotDuration_def]
  ring

/-- Each TDD data slot has strictly positive duration. -/
theorem TddFrame.slotDuration_pos (f : TddFrame) : 0 < f.slotDuration := by
  rw [TddFrame.slotDuration_def]
  exact add_pos f.uplinkDuration_pos f.downlinkDuration_pos

/-- Single-link TDD frame duration `τ_HS + L * (τ_u + τ_d) + τ_TS`. -/
def TddFrame.totalDuration (f : TddFrame) : ℝ :=
  f.headerDuration + (f.numSlots : ℝ) * (f.uplinkDuration + f.downlinkDuration) +
    f.trailerDuration

/-- Unfolding formula for `TddFrame.totalDuration`. -/
theorem TddFrame.totalDuration_def (f : TddFrame) :
    f.totalDuration =
      f.headerDuration + (f.numSlots : ℝ) * (f.uplinkDuration + f.downlinkDuration) +
        f.trailerDuration := by rfl

/-- Single-link TDD frame duration expressed in terms of `slotDuration`. -/
theorem TddFrame.totalDuration_eq (f : TddFrame) :
    f.totalDuration =
      f.headerDuration + (f.numSlots : ℝ) * f.slotDuration + f.trailerDuration := by rfl

/-- Single-link TDD frame duration is strictly positive. -/
theorem TddFrame.totalDuration_pos (f : TddFrame) : 0 < f.totalDuration := by
  rw [TddFrame.totalDuration_eq]
  have hL : (0 : ℝ) < f.numSlots := Nat.cast_pos.mpr f.numSlots_pos
  linarith [f.headerDuration_pos, f.trailerDuration_pos, mul_pos hL f.slotDuration_pos]

/-- End-to-end three-hop demodulate-buffer-forward (DBF) schedule duration
`τ_HS + (L + 2) * τ + τ_TS`, accounting for the two-slot relay pipeline across the AUV and UAV. -/
def TddFrame.dbfPipelineDuration (f : TddFrame) : ℝ :=
  f.headerDuration + ((f.numSlots + 2 : ℕ) : ℝ) * f.slotDuration + f.trailerDuration

/-- Unfolding formula for `TddFrame.dbfPipelineDuration`. -/
theorem TddFrame.dbfPipelineDuration_def (f : TddFrame) :
    f.dbfPipelineDuration =
      f.headerDuration + ((f.numSlots + 2 : ℕ) : ℝ) * f.slotDuration + f.trailerDuration := by rfl

/-- The three-hop DBF pipeline adds exactly `2 * τ` over `totalDuration`. -/
theorem TddFrame.dbfPipelineDuration_eq_add (f : TddFrame) :
    f.dbfPipelineDuration = f.totalDuration + 2 * f.slotDuration := by
  rw [TddFrame.dbfPipelineDuration_def, TddFrame.totalDuration_eq]
  push_cast
  ring

/-- Strict inequality `totalDuration < dbfPipelineDuration`. -/
theorem TddFrame.totalDuration_lt_dbfPipelineDuration (f : TddFrame) :
    f.totalDuration < f.dbfPipelineDuration := by
  rw [f.dbfPipelineDuration_eq_add]
  linarith [f.slotDuration_pos]

/-- Fraction of single-link TDD frame time devoted to the `L` data transmission slots. -/
def TddFrame.dataEfficiency (f : TddFrame) : ℝ :=
  (f.numSlots : ℝ) * f.slotDuration / f.totalDuration

/-- Unfolding formula for `TddFrame.dataEfficiency`. -/
theorem TddFrame.dataEfficiency_def (f : TddFrame) :
    f.dataEfficiency = (f.numSlots : ℝ) * f.slotDuration / f.totalDuration := by rfl

/-- TDD frame data efficiency is strictly positive. -/
theorem TddFrame.dataEfficiency_pos (f : TddFrame) : 0 < f.dataEfficiency := by
  rw [TddFrame.dataEfficiency_def]
  have hL : (0 : ℝ) < f.numSlots := Nat.cast_pos.mpr f.numSlots_pos
  exact div_pos (mul_pos hL f.slotDuration_pos) f.totalDuration_pos

/-- TDD frame data efficiency is strictly less than `1` due to header and trailer overhead. -/
theorem TddFrame.dataEfficiency_lt_one (f : TddFrame) : f.dataEfficiency < 1 := by
  rw [TddFrame.dataEfficiency_def, div_lt_one f.totalDuration_pos, TddFrame.totalDuration_eq]
  linarith [f.headerDuration_pos, f.trailerDuration_pos]

/-- TDD frame data efficiency lies strictly inside `(0, 1)`. -/
theorem TddFrame.dataEfficiency_mem_Ioo (f : TddFrame) :
    f.dataEfficiency ∈ Set.Ioo 0 1 :=
  ⟨f.dataEfficiency_pos, f.dataEfficiency_lt_one⟩

/-- Representative TDD multi-slot transmission frame (`K = 7` WDM sensor nodes, `L = 10` slots). -/
def table3TddFrame : TddFrame where
  numNodes := 7
  numSlots := 10
  headerDuration := 1 / 10
  uplinkDuration := 1 / 2
  downlinkDuration := 1 / 2
  trailerDuration := 1 / 10
  numNodes_pos := by decide
  numSlots_pos := by decide
  headerDuration_pos := by norm_num
  uplinkDuration_pos := by norm_num
  downlinkDuration_pos := by norm_num
  trailerDuration_pos := by norm_num

end UnitAndTdd

/-! ### 2. WDM Wavelength Allocation -/

section WdmAllocation

/-- Reciprocal wavelength `1 / λ_k` (in `nm⁻¹`) assigned to the `k`-th UWOC WDM channel around the
`532` nm center wavelength with `30` mm (`30 * 10^6` nm) grid size. -/
def wdmReciprocalWavelengthNm (k : ℕ) : ℝ :=
  1 / 532 + ((-1 : ℝ) ^ (k - 1) / (30 * 10 ^ 6)) * ((k / 2 : ℕ) : ℝ)

/-- Wavelength `λ_k` (in `nm`) assigned to the `k`-th UWOC WDM channel. -/
def wdmWavelengthNm (k : ℕ) : ℝ :=
  (wdmReciprocalWavelengthNm k)⁻¹

/-- Unfolding formula for `wdmReciprocalWavelengthNm`. -/
theorem wdmReciprocalWavelengthNm_def (k : ℕ) :
    wdmReciprocalWavelengthNm k =
      1 / 532 + ((-1 : ℝ) ^ (k - 1) / (30 * 10 ^ 6)) * ((k / 2 : ℕ) : ℝ) := by rfl

/-- Unfolding formula for `wdmWavelengthNm`. -/
theorem wdmWavelengthNm_def (k : ℕ) :
    wdmWavelengthNm k = (wdmReciprocalWavelengthNm k)⁻¹ := by rfl

private lemma int_ceil_sub_one_div_two {k : ℕ} (hk : 1 ≤ k) :
    (⌈((k : ℝ) - 1) / 2⌉ : ℝ) = ((k / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have _ : 1 ≤ m := by omega
    have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m two_pos
    have hceil : ⌈(((2 * m : ℕ) : ℝ) - 1) / 2⌉ = (m : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, hceil]
    push_cast
    rfl
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hceil : ⌈(((2 * m + 1 : ℕ) : ℝ) - 1) / 2⌉ = (m : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hdiv, hceil]
    push_cast
    rfl

/-- For every channel index `1 ≤ k`, `wdmReciprocalWavelengthNm k` equals the ceiling-index WDM
grid formula `1 / 532 + ((-1) ^ (k - 1) / (30 * 10^6)) * ⌈(k - 1) / 2⌉`. -/
theorem wdmReciprocalWavelengthNm_eq_ceil {k : ℕ} (hk : 1 ≤ k) :
    wdmReciprocalWavelengthNm k =
      1 / 532 + ((-1 : ℝ) ^ (k - 1) / (30 * 10 ^ 6)) * (⌈((k : ℝ) - 1) / 2⌉ : ℝ) := by
  rw [wdmReciprocalWavelengthNm_def, int_ceil_sub_one_div_two hk]

/-- The first WDM channel has center wavelength `532` nm. -/
@[simp]
theorem wdmWavelengthNm_one : wdmWavelengthNm 1 = 532 := by
  simp [wdmWavelengthNm_def, wdmReciprocalWavelengthNm_def]

/-- For `k ≤ 100000`, `wdmReciprocalWavelengthNm k` is strictly positive. -/
theorem wdmReciprocalWavelengthNm_pos {k : ℕ} (hk2 : k ≤ 100000) :
    0 < wdmReciprocalWavelengthNm k := by
  rw [wdmReciprocalWavelengthNm_def]
  have hdiv_le : ((k / 2 : ℕ) : ℝ) ≤ 50000 := by exact_mod_cast (by omega : k / 2 ≤ 50000)
  have hpow_ge : (-1 : ℝ) ≤ (-1 : ℝ) ^ (k - 1) := by
    rcases neg_one_pow_eq_or ℝ (k - 1) with h | h <;> linarith
  have hdiv_nonneg : (0 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hterm : -(50000 : ℝ) / (30 * 10 ^ 6) ≤
      ((-1 : ℝ) ^ (k - 1) / (30 * 10 ^ 6)) * ((k / 2 : ℕ) : ℝ) := by
    calc
      -(50000 : ℝ) / (30 * 10 ^ 6)
          = (-1 / (30 * 10 ^ 6)) * 50000 := by ring
      _ ≤ (-1 / (30 * 10 ^ 6)) * ((k / 2 : ℕ) : ℝ) := by nlinarith
      _ ≤ ((-1 : ℝ) ^ (k - 1) / (30 * 10 ^ 6)) * ((k / 2 : ℕ) : ℝ) := by nlinarith
  linarith

/-- For `k ≤ 100000`, the assigned WDM wavelength `wdmWavelengthNm k` is strictly positive. -/
theorem wdmWavelengthNm_pos {k : ℕ} (hk2 : k ≤ 100000) :
    0 < wdmWavelengthNm k := by
  rw [wdmWavelengthNm_def]
  exact inv_pos.mpr (wdmReciprocalWavelengthNm_pos hk2)

/-- Conjugate midpoint symmetry of adjacent WDM reciprocal wavelengths around `1 / 532`. -/
theorem wdmReciprocalWavelengthNm_midpoint (m : ℕ) :
    (wdmReciprocalWavelengthNm (2 * m) + wdmReciprocalWavelengthNm (2 * m + 1)) / 2 =
      1 / 532 := by
  rcases m with _ | m
  · simp [wdmReciprocalWavelengthNm_def]
  · have h1 : (2 * (m + 1)) / 2 = m + 1 := Nat.mul_div_right (m + 1) two_pos
    have h2 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    have hp1 : (-1 : ℝ) ^ (2 * (m + 1) - 1) = -1 := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      simp [pow_add]
    have hp2 : (-1 : ℝ) ^ (2 * (m + 1) + 1 - 1) = 1 := by
      rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega]
      simp [pow_mul]
    rw [wdmReciprocalWavelengthNm_def, wdmReciprocalWavelengthNm_def, h1, h2, hp1, hp2]
    ring

/-- Conjugate reflection symmetry of the WDM reciprocal-wavelength offsets around `1 / 532`. -/
theorem wdmReciprocalWavelengthNm_symm (m : ℕ) :
    wdmReciprocalWavelengthNm (2 * m + 1) - 1 / 532 =
      -(wdmReciprocalWavelengthNm (2 * m) - 1 / 532) := by
  linarith [wdmReciprocalWavelengthNm_midpoint m]

end WdmAllocation

/-! ### 3. Transmission Directions, FSO Schemes, and Weather Regimes -/

/-- Transmission direction index (`downlink` for `j = 1`, `uplink` for `j = 2`). -/
inductive LinkDirection
  | /-- Downlink transmission (`j = 1`, AP to UAV to AUV to SN). -/
    downlink
  | /-- Uplink transmission (`j = 2`, SN to AUV to UAV to AP). -/
    uplink
  deriving DecidableEq, Repr

/-- Numeric index `j ∈ {1, 2}` associated with `LinkDirection`. -/
def LinkDirection.index : LinkDirection → ℕ
  | .downlink => 1
  | .uplink => 2

/-- `LinkDirection.index` on `downlink`. -/
@[simp]
theorem LinkDirection.index_downlink : LinkDirection.downlink.index = 1 := by rfl

/-- `LinkDirection.index` on `uplink`. -/
@[simp]
theorem LinkDirection.index_uplink : LinkDirection.uplink.index = 2 := by rfl

/-- Positivity of `LinkDirection.index`. -/
theorem LinkDirection.index_pos (dir : LinkDirection) : 0 < dir.index := by
  cases dir <;> simp

/-- Instantaneous SNR power exponent `2 * j` (`2` in downlink, `4` in double-path RRS uplink). -/
def LinkDirection.rrsSnrPower (dir : LinkDirection) : ℕ :=
  2 * dir.index

/-- Unfolding formula for `LinkDirection.rrsSnrPower`. -/
theorem LinkDirection.rrsSnrPower_def (dir : LinkDirection) :
    dir.rrsSnrPower = 2 * dir.index := by rfl

/-- `rrsSnrPower` on `downlink` equals `2`. -/
@[simp]
theorem LinkDirection.rrsSnrPower_downlink : LinkDirection.downlink.rrsSnrPower = 2 := by rfl

/-- `rrsSnrPower` on `uplink` equals `4`. -/
@[simp]
theorem LinkDirection.rrsSnrPower_uplink : LinkDirection.uplink.rrsSnrPower = 4 := by rfl

/-- Positivity of `LinkDirection.rrsSnrPower`. -/
theorem LinkDirection.rrsSnrPower_pos (dir : LinkDirection) : 0 < dir.rrsSnrPower := by
  cases dir <;> simp

/-- Full-duplex FSO transmission scheme between the AUV and UAV relays. -/
inductive FsoScheme
  | /-- Direct transmission strategy (DTS) over two independent pointing-limited links. -/
    dts
  | /-- Modulating retro-reflection strategy (RRS) with negligible pointing error. -/
    rrs
  deriving DecidableEq, Repr

/-- Atmospheric weather attenuation regime for the FSO link. -/
inductive WeatherRegime
  | /-- Clear air (`0.44` dB/km). -/
    clear
  | /-- Snowy air (`4.53` dB/km). -/
    snowy
  | /-- Foggy air (`50` dB/km). -/
    foggy
  deriving DecidableEq, Repr

/-- Atmospheric attenuation coefficient (in `dB/km`) for each `WeatherRegime`. -/
def WeatherRegime.attenuationDbPerKm : WeatherRegime → ℝ
  | .clear => 44 / 100
  | .snowy => 453 / 100
  | .foggy => 50

/-- Clear-air attenuation coefficient in `dB/km`. -/
@[simp]
theorem WeatherRegime.attenuationDbPerKm_clear :
    WeatherRegime.clear.attenuationDbPerKm = 44 / 100 := by rfl

/-- Snowy-air attenuation coefficient in `dB/km`. -/
@[simp]
theorem WeatherRegime.attenuationDbPerKm_snowy :
    WeatherRegime.snowy.attenuationDbPerKm = 453 / 100 := by rfl

/-- Foggy-air attenuation coefficient in `dB/km`. -/
@[simp]
theorem WeatherRegime.attenuationDbPerKm_foggy :
    WeatherRegime.foggy.attenuationDbPerKm = 50 := by rfl

/-- Every weather regime has strictly positive atmospheric attenuation. -/
theorem WeatherRegime.attenuationDbPerKm_pos (w : WeatherRegime) :
    0 < w.attenuationDbPerKm := by
  cases w <;> simp

/-- Clear-air attenuation is strictly smaller than snowy-air attenuation. -/
theorem WeatherRegime.attenuationDbPerKm_clear_lt_snowy :
    WeatherRegime.clear.attenuationDbPerKm < WeatherRegime.snowy.attenuationDbPerKm := by
  simp
  norm_num

/-- Snowy-air attenuation is strictly smaller than foggy-air attenuation. -/
theorem WeatherRegime.attenuationDbPerKm_snowy_lt_foggy :
    WeatherRegime.snowy.attenuationDbPerKm < WeatherRegime.foggy.attenuationDbPerKm := by
  simp
  norm_num

end Papers.arxiv_2104_13236
