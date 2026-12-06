module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantinos Ntontin, Alexandros-Apostolos A. Boulogeorgos, Emil Björnson, Dimitrios Selimis,
Wallace Alves Martins, Sergi Abadal, Angeliki Alexiou, Fotis Lazarakis, Steven Kisseleff, and
Symeon Chatzinotas, "Autonomous Reconfigurable Intelligent Surfaces Through Wireless Energy
Harvesting", arXiv:2105.00163v1, https://arxiv.org/abs/2105.00163. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel

/-!
# Autonomous RIS Wireless Energy-Harvesting Link: Geometry and Physical Models

This module defines the three-dimensional street-level geometry, antenna gain patterns, thermal
noise power, static/dynamic RIS power consumption, RF-to-DC wireless energy harvesting, and
end-to-end signal-to-noise ratio (SNR) for an autonomous reconfigurable intelligent surface (RIS)
assisting a blocked millimeter-wave link (`arXiv:2105.00163v1`, Sections II–IV).

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink`: geometric, antenna, channel, and
  power-consumption parameters of an RIS-assisted wireless link, together with `centeredGridOffset`
  and the canonical centered rectangular array constructor `AutonomousRISLink.uniformGrid`.
- `Papers.arxiv_2105_00163.AutonomousRISLink.txPos`, `rxPos`, `risCenter`, `risNormal`, `ruPos`,
  `txCenterDist`, `rxCenterDist`, `txElementDist`, `rxElementDist`, `incidenceAngle`,
  `departureAngle`: three-dimensional Euclidean coordinates in `EuclideanSpace ℝ (Fin 3)`,
  Euclidean distances, and incidence/departure angles at the RIS center.
- `Papers.arxiv_2105_00163.parabolicMaxGain`, `AutonomousRISLink.txMaxGain`,
  `AutonomousRISLink.rxMaxGain`, `ruGainPattern`, `noisePowerDbm`, `noisePowerWatts`,
  `AutonomousRISLink.noisePowerWatts`, `AutonomousRISLink.totalElements`,
  `AutonomousRISLink.chipPower`, `AutonomousRISLink.risPower`: antenna gain patterns, thermal noise
  power conversion, and RIS circuit power consumption.
- `Papers.arxiv_2105_00163.AutonomousRISLink.incidentRuPower`, `absorbedRuPower`,
  `perRuHarvestedCoeff`, `maxHarvestedPower`, `harvestedPower`, `arrayFactor`, `snr`: RF energy
  harvesting and end-to-end SNR definitions.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section II.A (`parabolicMaxGain`, `txMaxGain`, `rxMaxGain`, `ruGainPattern`
  Eq. (2), `noisePowerDbm`, `noisePowerWatts`).
- Section III.A–C (`totalElements`, `chipPower`, `risPower`).
- Section IV.A (`txCenterDist`, `rxCenterDist` Eq. (7),
  `txElementDist`, `rxElementDist` Eq. (6),
  `incidenceAngle` Eq. (8), `departureAngle` Eq. (9),
  `snr` Eq. (5)).
- Section IV.B–C (`incidentRuPower`, `absorbedRuPower` Eq. (10),
  `perRuHarvestedCoeff`, `maxHarvestedPower`, `harvestedPower`
  Eq. (12), `arrayFactor`).

## Formalization notes

In Eq. (6) (`Paper.tex`, lines 686–690), the printed
formula for $r_{2_{p,l}}$ duplicates the TX distance $r_{1_{p,l}}$. Here `rxElementDist` models
the Euclidean distance $\|(r_{1,h} - d_p, y_s, h_s - d_l) - (r_h, 0, h_r)\|_2$ from the $(p,l)$
reflective unit to the receiver center, and the discrepancy with the printed expression is
documented in `Papers/arxiv_2105_00163/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_00163

open PaperLib
open scoped RealInnerProductSpace

/-- Physical, geometric, and circuit parameters of an autonomous wireless-powered RIS link. -/
@[ext]
structure AutonomousRISLink where
  /-- Number of reflective units along the horizontal RIS axis ($M_x$). -/
  mx : ℕ
  /-- Number of reflective units along the vertical RIS axis ($M_y$). -/
  my : ℕ
  /-- Horizontal size/spacing of each reflective unit ($d_x$, in meters). -/
  dx : ℝ
  /-- Vertical size/spacing of each reflective unit ($d_y$, in meters). -/
  dy : ℝ
  /-- Signed horizontal offset $d_p$ of column $p$ from the RIS center. -/
  ruOffsetX : Fin mx → ℝ
  /-- Signed vertical offset $d_l$ of row $l$ from the RIS center. -/
  ruOffsetZ : Fin my → ℝ
  /-- Carrier wavelength ($\lambda$, in meters). -/
  wavelength : ℝ
  /-- Transmit power ($P_t$, in Watts). -/
  txPower : ℝ
  /-- Transmitter parabolic antenna aperture efficiency ($e_t \in (0, 1]$). -/
  txEff : ℝ
  /-- Receiver parabolic antenna aperture efficiency ($e_r \in (0, 1]$). -/
  rxEff : ℝ
  /-- Transmitter parabolic dish diameter ($D_t$, in meters). -/
  txDiam : ℝ
  /-- Receiver parabolic dish diameter ($D_r$, in meters). -/
  rxDiam : ℝ
  /-- Horizontal distance between TX and RX ($r_h$, in meters). -/
  txRxHorizDist : ℝ
  /-- Perpendicular horizontal offset of the RIS plane from the TX–RX baseline ($y_s > 0$). -/
  risPerpDist : ℝ
  /-- Transmitter antenna height ($h_t$, in meters). -/
  txHeight : ℝ
  /-- RIS center height ($h_s$, in meters). -/
  risHeight : ℝ
  /-- Receiver antenna height ($h_r$, in meters). -/
  rxHeight : ℝ
  /-- Signal bandwidth ($W$, in Hz). -/
  bandwidth : ℝ
  /-- Receiver noise figure ($\mathcal{F}_{\mathrm{dB}}$, in dB). -/
  noiseFigureDb : ℝ
  /-- RF-to-DC power conversion efficiency ($\epsilon_{\mathrm{conv}} \in (0, 1)$). -/
  convEff : ℝ
  /-- Static DC power consumption per RU control/impedance circuit ($P_{\mathrm{static}}$, W). -/
  staticChipPower : ℝ
  /-- Dynamic reconfiguration power per RU ($P_{\mathrm{dynamic}}$, W). -/
  dynamicChipPower : ℝ
  /-- Fraction of time spent reconfiguring ($p_r \in [0, 1]$). -/
  reconfigDuty : ℝ
  /-- Number of corporate-feed rectifying circuits ($M_{\mathrm{rect}}$). -/
  numRectifiers : ℕ
  /-- Power consumption per rectifying circuit ($P_{\mathrm{rect}}$, W). -/
  rectifierPower : ℝ
  mx_pos : 0 < mx
  my_pos : 0 < my
  dx_pos : 0 < dx
  dy_pos : 0 < dy
  wavelength_pos : 0 < wavelength
  txPower_pos : 0 < txPower
  txEff_pos : 0 < txEff
  txEff_le_one : txEff ≤ 1
  rxEff_pos : 0 < rxEff
  rxEff_le_one : rxEff ≤ 1
  txDiam_pos : 0 < txDiam
  rxDiam_pos : 0 < rxDiam
  txRxHorizDist_pos : 0 < txRxHorizDist
  risPerpDist_pos : 0 < risPerpDist
  bandwidth_pos : 0 < bandwidth
  convEff_pos : 0 < convEff
  convEff_lt_one : convEff < 1
  staticChipPower_nonneg : 0 ≤ staticChipPower
  dynamicChipPower_nonneg : 0 ≤ dynamicChipPower
  reconfigDuty_nonneg : 0 ≤ reconfigDuty
  reconfigDuty_le_one : reconfigDuty ≤ 1
  rectifierPower_nonneg : 0 ≤ rectifierPower

/-- Centered uniform rectangular $M_x \times M_y$ RU coordinate offset on a grid of pitch $d$. -/
noncomputable def centeredGridOffset (m : ℕ) (d : ℝ) (i : Fin m) : ℝ :=
  ((i : ℝ) + 1 - ((m : ℝ) + 1) / 2) * d

lemma centeredGridOffset_def (m : ℕ) (d : ℝ) (i : Fin m) :
    centeredGridOffset m d i = ((i : ℝ) + 1 - ((m : ℝ) + 1) / 2) * d := by
  rfl

/-- Reversing the index negates `centeredGridOffset`. -/
@[simp]
lemma centeredGridOffset_rev (m : ℕ) (d : ℝ) (i : Fin m) :
    centeredGridOffset m d (Fin.rev i) = -centeredGridOffset m d i := by
  rw [centeredGridOffset_def, centeredGridOffset_def, Fin.val_rev,
    Nat.cast_sub (Nat.succ_le_of_lt i.isLt), Nat.cast_succ]
  ring

/-- Constructs an `AutonomousRISLink` with a centered uniform $M_x \times M_y$ grid of pitch
$d_x \times d_y$. -/
@[expose]
noncomputable def AutonomousRISLink.uniformGrid
    (mx my : ℕ) (dx dy wavelength txPower txEff rxEff txDiam rxDiam
      txRxHorizDist risPerpDist txHeight risHeight rxHeight bandwidth noiseFigureDb
      convEff staticChipPower dynamicChipPower reconfigDuty : ℝ)
    (numRectifiers : ℕ) (rectifierPower : ℝ)
    (hmx : 0 < mx) (hmy : 0 < my) (hdx : 0 < dx) (hdy : 0 < dy)
    (hlam : 0 < wavelength) (hPt : 0 < txPower)
    (het0 : 0 < txEff) (het1 : txEff ≤ 1) (her0 : 0 < rxEff) (her1 : rxEff ≤ 1)
    (hDt : 0 < txDiam) (hDr : 0 < rxDiam) (hrh : 0 < txRxHorizDist) (hys : 0 < risPerpDist)
    (hW : 0 < bandwidth) (heconv0 : 0 < convEff) (heconv1 : convEff < 1)
    (hPstat : 0 ≤ staticChipPower) (hPdyn : 0 ≤ dynamicChipPower)
    (hpr0 : 0 ≤ reconfigDuty) (hpr1 : reconfigDuty ≤ 1)
    (hPrect : 0 ≤ rectifierPower) : AutonomousRISLink where
  mx := mx
  my := my
  dx := dx
  dy := dy
  ruOffsetX := centeredGridOffset mx dx
  ruOffsetZ := centeredGridOffset my dy
  wavelength := wavelength
  txPower := txPower
  txEff := txEff
  rxEff := rxEff
  txDiam := txDiam
  rxDiam := rxDiam
  txRxHorizDist := txRxHorizDist
  risPerpDist := risPerpDist
  txHeight := txHeight
  risHeight := risHeight
  rxHeight := rxHeight
  bandwidth := bandwidth
  noiseFigureDb := noiseFigureDb
  convEff := convEff
  staticChipPower := staticChipPower
  dynamicChipPower := dynamicChipPower
  reconfigDuty := reconfigDuty
  numRectifiers := numRectifiers
  rectifierPower := rectifierPower
  mx_pos := hmx
  my_pos := hmy
  dx_pos := hdx
  dy_pos := hdy
  wavelength_pos := hlam
  txPower_pos := hPt
  txEff_pos := het0
  txEff_le_one := het1
  rxEff_pos := her0
  rxEff_le_one := her1
  txDiam_pos := hDt
  rxDiam_pos := hDr
  txRxHorizDist_pos := hrh
  risPerpDist_pos := hys
  bandwidth_pos := hW
  convEff_pos := heconv0
  convEff_lt_one := heconv1
  staticChipPower_nonneg := hPstat
  dynamicChipPower_nonneg := hPdyn
  reconfigDuty_nonneg := hpr0
  reconfigDuty_le_one := hpr1
  rectifierPower_nonneg := hPrect

/-! ### 1. Three-Dimensional Euclidean Geometry (`EuclideanSpace ℝ (Fin 3)`) -/

section Geometry

variable (L : AutonomousRISLink) (r1h : ℝ)

/-- Transmitter antenna center in $\mathbb{R}^3$: $(0, 0, h_t)$. -/
noncomputable def AutonomousRISLink.txPos : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, L.txHeight]

lemma AutonomousRISLink.txPos_def : L.txPos = !₂[0, 0, L.txHeight] := by rfl

/-- Receiver antenna center in $\mathbb{R}^3$: $(r_h, 0, h_r)$. -/
noncomputable def AutonomousRISLink.rxPos : EuclideanSpace ℝ (Fin 3) :=
  !₂[L.txRxHorizDist, 0, L.rxHeight]

lemma AutonomousRISLink.rxPos_def : L.rxPos = !₂[L.txRxHorizDist, 0, L.rxHeight] := by rfl

/-- RIS center in $\mathbb{R}^3$ as a function of horizontal offset $r_{1,h}$:
$(r_{1,h}, y_s, h_s)$. -/
noncomputable def AutonomousRISLink.risCenter : EuclideanSpace ℝ (Fin 3) :=
  !₂[r1h, L.risPerpDist, L.risHeight]

lemma AutonomousRISLink.risCenter_def :
    L.risCenter r1h = !₂[r1h, L.risPerpDist, L.risHeight] := by rfl

/-- Unit normal vector of the RIS plane pointing toward the TX/RX half-space: $(0, -1, 0)$. -/
noncomputable def risNormal : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, -1, 0]

lemma risNormal_def : risNormal = !₂[0, -1, 0] := by rfl

/-- Three-dimensional position of the $(p, l)$ reflective unit on the RIS aperture:
$(r_{1,h} - d_p, y_s, h_s - d_l)$. -/
noncomputable def AutonomousRISLink.ruPos (p : Fin L.mx) (l : Fin L.my) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[r1h - L.ruOffsetX p, L.risPerpDist, L.risHeight - L.ruOffsetZ l]

lemma AutonomousRISLink.ruPos_def (p : Fin L.mx) (l : Fin L.my) :
    L.ruPos r1h p l = !₂[r1h - L.ruOffsetX p, L.risPerpDist, L.risHeight - L.ruOffsetZ l] := by
  rfl

/-- Distance $r_1(r_{1,h}) = \sqrt{r_{1,h}^2 + y_s^2 + (h_s - h_t)^2}$ between TX and RIS
center. -/
noncomputable def AutonomousRISLink.txCenterDist : ℝ :=
  √(r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2)

lemma AutonomousRISLink.txCenterDist_def :
    L.txCenterDist r1h = √(r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) := by
  rfl

/-- Distance $r_2(r_{1,h}) = \sqrt{(r_h - r_{1,h})^2 + y_s^2 + (h_s - h_r)^2}$ between RIS
center and RX. -/
noncomputable def AutonomousRISLink.rxCenterDist : ℝ :=
  √((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2)

lemma AutonomousRISLink.rxCenterDist_def :
    L.rxCenterDist r1h =
      √((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) := by
  rfl

/-- Distance $r_{1_{p,l}}(r_{1,h}) = \sqrt{(r_{1,h} - d_p)^2 + y_s^2 + (h_s - h_t - d_l)^2}$
between TX and the $(p, l)$ RU element. -/
noncomputable def AutonomousRISLink.txElementDist (p : Fin L.mx) (l : Fin L.my) : ℝ :=
  √((r1h - L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
      (L.risHeight - L.txHeight - L.ruOffsetZ l) ^ 2)

lemma AutonomousRISLink.txElementDist_def (p : Fin L.mx) (l : Fin L.my) :
    L.txElementDist r1h p l =
      √((r1h - L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
          (L.risHeight - L.txHeight - L.ruOffsetZ l) ^ 2) := by
  rfl

/-- Euclidean distance $r_{2_{p,l}}(r_{1,h}) =
\sqrt{(r_h - r_{1,h} + d_p)^2 + y_s^2 + (h_s - h_r - d_l)^2}$ between the $(p, l)$ RU element
and RX. -/
noncomputable def AutonomousRISLink.rxElementDist (p : Fin L.mx) (l : Fin L.my) : ℝ :=
  √((L.txRxHorizDist - r1h + L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
      (L.risHeight - L.rxHeight - L.ruOffsetZ l) ^ 2)

lemma AutonomousRISLink.rxElementDist_def (p : Fin L.mx) (l : Fin L.my) :
    L.rxElementDist r1h p l =
      √((L.txRxHorizDist - r1h + L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
          (L.risHeight - L.rxHeight - L.ruOffsetZ l) ^ 2) := by
  rfl

/-- Angle of incidence $\theta_i(r_{1,h})$ at the RIS center (Eq. (8)). -/
noncomputable def AutonomousRISLink.incidenceAngle : ℝ :=
  Real.arctan (√(r1h ^ 2 + (L.risHeight - L.txHeight) ^ 2) / L.risPerpDist)

lemma AutonomousRISLink.incidenceAngle_def :
    L.incidenceAngle r1h =
      Real.arctan (√(r1h ^ 2 + (L.risHeight - L.txHeight) ^ 2) / L.risPerpDist) := by
  rfl

/-- Angle of departure $\theta_r(r_{1,h})$ at the RIS center (Eq. (9)). -/
noncomputable def AutonomousRISLink.departureAngle : ℝ :=
  Real.arctan (√((r1h - L.txRxHorizDist) ^ 2 + (L.risHeight - L.rxHeight) ^ 2) / L.risPerpDist)

lemma AutonomousRISLink.departureAngle_def :
    L.departureAngle r1h =
      Real.arctan
        (√((r1h - L.txRxHorizDist) ^ 2 + (L.risHeight - L.rxHeight) ^ 2) / L.risPerpDist) := by
  rfl

end Geometry

/-! ### 2. Antenna Gains, Thermal Noise, and RIS Power Consumption -/

section PowerAndNoise

/-- Maximum parabolic dish antenna gain $G_m^{\max} = e_m (\pi D_m / \lambda)^2$. -/
noncomputable def parabolicMaxGain (eff diam wavelength : ℝ) : ℝ :=
  eff * (Real.pi * diam / wavelength) ^ 2

lemma parabolicMaxGain_def (eff diam wavelength : ℝ) :
    parabolicMaxGain eff diam wavelength = eff * (Real.pi * diam / wavelength) ^ 2 := by
  rfl

/-- Transmitter parabolic antenna maximum gain $G_t^{\max}$. -/
noncomputable def AutonomousRISLink.txMaxGain (L : AutonomousRISLink) : ℝ :=
  parabolicMaxGain L.txEff L.txDiam L.wavelength

lemma AutonomousRISLink.txMaxGain_def (L : AutonomousRISLink) :
    L.txMaxGain = parabolicMaxGain L.txEff L.txDiam L.wavelength := by rfl

/-- Receiver parabolic antenna maximum gain $G_r^{\max}$. -/
noncomputable def AutonomousRISLink.rxMaxGain (L : AutonomousRISLink) : ℝ :=
  parabolicMaxGain L.rxEff L.rxDiam L.wavelength

lemma AutonomousRISLink.rxMaxGain_def (L : AutonomousRISLink) :
    L.rxMaxGain = parabolicMaxGain L.rxEff L.rxDiam L.wavelength := by rfl

/-- Reflective unit gain pattern $G_s(\theta) = 4 \cos(\theta)$ (Eq. (2)). -/
noncomputable def ruGainPattern (theta : ℝ) : ℝ :=
  4 * Real.cos theta

lemma ruGainPattern_def (theta : ℝ) : ruGainPattern theta = 4 * Real.cos theta := by rfl

/-- Noise power in dBm:
$\sigma_{\mathrm{dBm}}^2 = -174 + 10 \log_{10}(W) + \mathcal{F}_{\mathrm{dB}}$. -/
noncomputable def noisePowerDbm (bandwidth noiseFigureDb : ℝ) : ℝ :=
  -174 + RadioPropagation.toDecibel bandwidth + noiseFigureDb

lemma noisePowerDbm_def (bandwidth noiseFigureDb : ℝ) :
    noisePowerDbm bandwidth noiseFigureDb = -174 + 10 * Real.logb 10 bandwidth + noiseFigureDb := by
  rw [noisePowerDbm, RadioPropagation.toDecibel_def]

/-- Linear thermal noise power $\sigma^2$ in Watts converted from $\sigma_{\mathrm{dBm}}^2$. -/
noncomputable def noisePowerWatts (bandwidth noiseFigureDb : ℝ) : ℝ :=
  RadioPropagation.dBmToWatts (noisePowerDbm bandwidth noiseFigureDb)

lemma noisePowerWatts_def (bandwidth noiseFigureDb : ℝ) :
    noisePowerWatts bandwidth noiseFigureDb =
      (10 : ℝ) ^ ((noisePowerDbm bandwidth noiseFigureDb - 30) / 10) := by
  rw [noisePowerWatts, RadioPropagation.dBmToWatts_def]

/-- Linear thermal noise power $\sigma^2$ of link `L` (in Watts). -/
noncomputable def AutonomousRISLink.noisePowerWatts (L : AutonomousRISLink) : ℝ :=
  Papers.arxiv_2105_00163.noisePowerWatts L.bandwidth L.noiseFigureDb

lemma AutonomousRISLink.noisePowerWatts_def (L : AutonomousRISLink) :
    L.noisePowerWatts =
      Papers.arxiv_2105_00163.noisePowerWatts L.bandwidth L.noiseFigureDb := by rfl

/-- Total number of reflective units $M_s = M_x \times M_y$. -/
def AutonomousRISLink.totalElements (L : AutonomousRISLink) : ℕ :=
  L.mx * L.my

lemma AutonomousRISLink.totalElements_def (L : AutonomousRISLink) :
    L.totalElements = L.mx * L.my := by rfl

/-- Equivalent continuous power consumption per RU control/semiconductor circuit:
$P_c = P_{\mathrm{static}} + p_r P_{\mathrm{dynamic}}$. -/
def AutonomousRISLink.chipPower (L : AutonomousRISLink) : ℝ :=
  L.staticChipPower + L.reconfigDuty * L.dynamicChipPower

lemma AutonomousRISLink.chipPower_def (L : AutonomousRISLink) :
    L.chipPower = L.staticChipPower + L.reconfigDuty * L.dynamicChipPower := by rfl

/-- Total RIS power consumption
$P_{\mathrm{RIS}} = M_s P_c + M_{\mathrm{rect}} P_{\mathrm{rect}}$. -/
def AutonomousRISLink.risPower (L : AutonomousRISLink) : ℝ :=
  (L.totalElements : ℝ) * L.chipPower + (L.numRectifiers : ℝ) * L.rectifierPower

lemma AutonomousRISLink.risPower_def (L : AutonomousRISLink) :
    L.risPower = (L.totalElements : ℝ) * L.chipPower +
      (L.numRectifiers : ℝ) * L.rectifierPower := by rfl

end PowerAndNoise

/-! ### 3. Energy Harvesting and End-to-End SNR Models -/

section HarvestingAndSnr

variable (L : AutonomousRISLink) (r1h : ℝ)

/-- Incident RF power at each RU element:
$P_{i_{p,l}} = (\frac{\lambda}{4\pi})^2 \frac{P_t G_t^{\max} G_s(\theta_i)}{r_1^2}$. -/
noncomputable def AutonomousRISLink.incidentRuPower : ℝ :=
  (L.wavelength / (4 * Real.pi)) ^ 2 *
    (L.txPower * L.txMaxGain * ruGainPattern (L.incidenceAngle r1h) /
      L.txCenterDist r1h ^ 2)

lemma AutonomousRISLink.incidentRuPower_def :
    L.incidentRuPower r1h =
      (L.wavelength / (4 * Real.pi)) ^ 2 *
        (L.txPower * L.txMaxGain * ruGainPattern (L.incidenceAngle r1h) /
          L.txCenterDist r1h ^ 2) := by
  rfl

/-- Absorbed RF power at an RU element with amplitude response $A_{p,l}$:
$P_{\mathrm{abs}_{p,l}} = (1 - A_{p,l}^2) P_{i_{p,l}}$ (Eq. (10)). -/
noncomputable def AutonomousRISLink.absorbedRuPower (amp : ℝ) : ℝ :=
  (1 - amp ^ 2) * L.incidentRuPower r1h

lemma AutonomousRISLink.absorbedRuPower_def (amp : ℝ) :
    L.absorbedRuPower r1h amp = (1 - amp ^ 2) * L.incidentRuPower r1h := by
  rfl

/-- Per-RU harvested power coefficient $H(r_{1,h}) = \epsilon_{\mathrm{conv}} P_{i_{p,l}}$. -/
noncomputable def AutonomousRISLink.perRuHarvestedCoeff : ℝ :=
  4 * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 * L.txPower * L.txMaxGain *
    Real.cos (L.incidenceAngle r1h) /
    (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2)

lemma AutonomousRISLink.perRuHarvestedCoeff_def :
    L.perRuHarvestedCoeff r1h =
      4 * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 * L.txPower * L.txMaxGain *
        Real.cos (L.incidenceAngle r1h) /
        (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) := by
  rfl

/-- Maximum harvestable power $M_s H(r_{1,h})$ at horizontal placement $r_{1,h}$
(approached as $A_{p,l} \to 0^+$). -/
noncomputable def AutonomousRISLink.maxHarvestedPower : ℝ :=
  (L.totalElements : ℝ) * L.perRuHarvestedCoeff r1h

lemma AutonomousRISLink.maxHarvestedPower_def :
    L.maxHarvestedPower r1h = (L.totalElements : ℝ) * L.perRuHarvestedCoeff r1h := by
  rfl

/-- Total harvested DC power $P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}) =
\epsilon_{\mathrm{conv}} \sum_{p=1}^{M_x} \sum_{l=1}^{M_y} P_{\mathrm{abs}_{p,l}}$. -/
noncomputable def AutonomousRISLink.harvestedPower (amp : Fin L.mx → Fin L.my → ℝ) : ℝ :=
  L.convEff * ∑ p : Fin L.mx, ∑ l : Fin L.my, L.absorbedRuPower r1h (amp p l)

lemma AutonomousRISLink.harvestedPower_def (amp : Fin L.mx → Fin L.my → ℝ) :
    L.harvestedPower r1h amp =
      L.convEff * ∑ p : Fin L.mx, ∑ l : Fin L.my, L.absorbedRuPower r1h (amp p l) := by
  rfl

/-- Complex coherent reflection sum over the $M_x \times M_y$ RIS aperture. -/
noncomputable def AutonomousRISLink.arrayFactor
    (amp phase : Fin L.mx → Fin L.my → ℝ) : ℂ :=
  ∑ p : Fin L.mx, ∑ l : Fin L.my,
    (amp p l : ℂ) *
      Complex.exp
        (-((phase p l +
            2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) / L.wavelength : ℝ) :
            ℂ) *
          Complex.I)

lemma AutonomousRISLink.arrayFactor_def (amp phase : Fin L.mx → Fin L.my → ℝ) :
    L.arrayFactor r1h amp phase =
      ∑ p : Fin L.mx, ∑ l : Fin L.my,
        (amp p l : ℂ) *
          Complex.exp
            (-((phase p l +
                2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) /
                  L.wavelength : ℝ) : ℂ) *
              Complex.I) := by
  rfl

/-- End-to-end received SNR $\rho_s(r_{1,h}, \mathbf{A}, \boldsymbol{\varphi})$
(Eq. (5)). -/
noncomputable def AutonomousRISLink.snr (amp phase : Fin L.mx → Fin L.my → ℝ) : ℝ :=
  (L.wavelength / (4 * Real.pi)) ^ 4 *
    (L.txPower * L.txMaxGain * L.rxMaxGain *
      ruGainPattern (L.incidenceAngle r1h) * ruGainPattern (L.departureAngle r1h) /
      (L.txCenterDist r1h ^ 2 * L.rxCenterDist r1h ^ 2 * L.noisePowerWatts)) *
    ‖L.arrayFactor r1h amp phase‖ ^ 2

lemma AutonomousRISLink.snr_def (amp phase : Fin L.mx → Fin L.my → ℝ) :
    L.snr r1h amp phase =
      (L.wavelength / (4 * Real.pi)) ^ 4 *
        (L.txPower * L.txMaxGain * L.rxMaxGain *
          ruGainPattern (L.incidenceAngle r1h) * ruGainPattern (L.departureAngle r1h) /
          (L.txCenterDist r1h ^ 2 * L.rxCenterDist r1h ^ 2 * L.noisePowerWatts)) *
        ‖L.arrayFactor r1h amp phase‖ ^ 2 := by
  rfl

end HarvestingAndSnr

end Papers.arxiv_2105_00163
