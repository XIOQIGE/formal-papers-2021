module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10799.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Physical-Layer Signals, SINRs, and Instantaneous Capacities for CNOMA-IHS

This module formalizes the two-phase improved hybrid SWIPT cooperative NOMA (CNOMA-IHS) signal
model, energy harvesting and decode-and-forward (DF) relay power budget, received signal-to-
interference-plus-noise ratios (SINRs), and instantaneous symbol capacities of Ahmed Al Amin and
Soo Young Shin, *Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol*
(`arXiv:2106.10799v1`), under standard Lean axioms.

## Main declarations

* `transmitSNR`, `transmitSNR_pos`, `timePartitionSum`: Transmit SNR $\rho = P / \sigma^2$ and
  normalized four-slot time partition $\theta + 3 \cdot \frac{1 - \theta}{3} = 1$.
* `phase1SignalA1`, `rxSignalS1Phase1`, `rxSignalS2Phase1`, `sinrX1Phase1`: Phase-1 time-switching
  broadcast of symbol $x_1$ for energy harvesting at $UE_1$ and direct decoding at $UE_2$.
* `phase1SignalA2`, `rxSignalS1Noma`, `rxSignalS2Noma`: Phase-1 downlink NOMA superposition signal
  for $(x_2, x_3)$ and power-splitting reception at $UE_1$ and $UE_2$.
* `sinrX2Phase1Phys`, `sinrX2Phase1Perfect`, `sinrX2Phase1Paper`, `sinrX3ToX2Paper`,
  `sinrX3ToX2PreSIC`, `sinrX3Phase1`: Phase-1 NOMA SINRs at $UE_1$ and $UE_2$, together with
  exact specialization and strict upper-bound comparisons.
* `harvestedEnergy`, `relayPower`, `harvestedEnergy_div_slot_eq_relayPower`, `rxSignalRelay`,
  `sinrX3Phase2`, `rxSignalS1Phase2`, `sinrX4Phase2`: Phase-2 harvested energy $E_1$, DF relay
  power $P_1$, relayed symbol $\hat{x}_3$ link, and direct near-user symbol $x_4$ link.
* `instCapX1`, `instCapX2`, `instCapX3`, `instCapX4`: Instantaneous achievable capacities for
  $x_1, x_2, x_3, x_4$, together with nonnegativity and measurability results for all SINRs and
  instantaneous capacities.

## Source correspondence

* Section 2.1 (Phase-1 ($t_1$)), Equations (3)–(12): `transmitSNR`, `timePartitionSum`,
  `phase1SignalA1`, `rxSignalS1Phase1`, `rxSignalS2Phase1`, `sinrX1Phase1`, `phase1SignalA2`,
  `rxSignalS1Noma`, `sinrX2Phase1Phys`, `sinrX2Phase1Perfect`, `sinrX2Phase1Paper`,
  `sinrX3ToX2Paper`, `sinrX3ToX2PreSIC`, `rxSignalS2Noma`, and `sinrX3Phase1`.
* Section 2.2 (Phase-2 ($t_2$)), Equations (13)–(17): `rxSignalRelay`, `sinrX3Phase2`,
  `harvestedEnergy`, `relayPower`, `harvestedEnergy_div_slot_eq_relayPower`, `rxSignalS1Phase2`,
  and `sinrX4Phase2`.
* Section 2.3 (Channel Capacities of CNOMA-IHS), Equations (18)–(21): `instCapX1`, `instCapX2`,
  `instCapX3`, and `instCapX4`.

## Formalization notes

* Equation (9) vs. physical post-SIC SINR and Theorem 1's proof: Equation (9) prints
  $\gamma_{x_2}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}{(1 - \delta) + 1}$, omitting the
  post-SIC residual interference $\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_F$ present in Equation
  (8). From Equation (8), the post-SIC SINR is `sinrX2Phase1Phys`, which reduces to
  `sinrX2Phase1Perfect` at $\beta = 0$ (`sinrX2Phase1Phys_zero`), matching $A$ in the proof of
  Theorem 1. For $0 < \delta < 1$, $\rho > 0$, $p_N > 0$, and $h_{S,1} \neq 0$, Equation (9) is
  strictly smaller than `sinrX2Phase1Perfect` (`sinrX2Phase1Paper_lt_perfect`).
* Equation (10) vs. pre-SIC decoding SINR: Equation (10) prints
  $\gamma_{x_3 \to x_2}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_F}{\beta^2 (1 - \delta)\rho
  |h_{S,1}|^2 p_N + 1}$ with $\beta^2$ multiplying the near-user interference term before $x_3$
  is cancelled. Prior to cancellation of $x_3$, the pre-SIC SINR is `sinrX3ToX2PreSIC`, which
  matches $L$ in the proof of Theorem 2 and coincides with Equation (10) when $\beta = 1$
  (`sinrX3ToX2Paper_one`).
* Figure 2 vs. Section 2 slot partition: Figure 2 depicts two post-harvesting sub-slots of
  duration $(1 - \theta)T / 2$ and omits $x_4$, whereas the Section 2 text and Equations (15)
  and (19)–(21) partition $(1 - \theta)T$ into three equal sub-slots of duration $(1 - \theta)T / 3$
  (`timePartitionSum`).
* Noise-normalized energy and relay power in Equations (13)–(15): Equation (15) writes $E_1$ and
  $P_1$ in terms of $\rho = P / \sigma^2$ rather than $P$ (so $P_1$ is normalized by $\sigma^2$),
  matching $\gamma_{x_3}^{t_2} = |h_{1,2}|^2 P_1$ in Equation (14).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2106_10799

/-! ### Transmit SNR and Time Partition -/

/-- Transmit signal-to-noise ratio $\rho = P / \sigma^2$. -/
noncomputable def transmitSNR (P σ2 : ℝ) : ℝ :=
  P / σ2

/-- Definitional equation for `transmitSNR`. -/
theorem transmitSNR_def (P σ2 : ℝ) :
    transmitSNR P σ2 = P / σ2 := rfl

/-- Simplification rule for `transmitSNR`. -/
@[simp, grind =]
theorem transmitSNR_apply (P σ2 : ℝ) :
    transmitSNR P σ2 = P / σ2 := rfl

/-- Transmit SNR is strictly positive when transmit power and noise variance are positive. -/
theorem transmitSNR_pos {P σ2 : ℝ} (hP : 0 < P) (hσ : 0 < σ2) :
    0 < transmitSNR P σ2 := by
  simp only [transmitSNR_apply]
  exact div_pos hP hσ

/-- Transmit SNR is nonnegative when transmit power and noise variance are nonnegative. -/
theorem transmitSNR_nonneg {P σ2 : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σ2) :
    0 ≤ transmitSNR P σ2 := by
  simp only [transmitSNR_apply]
  exact div_nonneg hP hσ

/-- Transmit SNR of an admissible CNOMA-IHS configuration is strictly positive. -/
theorem transmitSNR_config_pos (cfg : SwiptNomaConfig) [hcfg : IsAdmissibleSwiptNoma cfg] :
    0 < transmitSNR cfg.power cfg.noiseVar :=
  transmitSNR_pos hcfg.power_pos hcfg.noiseVar_pos

/-- The four normalized protocol time-slot fractions sum to unity. -/
theorem timePartitionSum (θ : ℝ) :
    θ + (1 - θ) / 3 + (1 - θ) / 3 + (1 - θ) / 3 = 1 := by
  ring

/-! ### Phase-1 Signals and SINRs -/

/-- Phase-1 first-slot broadcast signal $A_1 = \sqrt{P} x_1$ from the base station. -/
noncomputable def phase1SignalA1 (P : ℝ) (x1 : ℂ) : ℂ :=
  Real.sqrt P * x1

/-- Definitional equation for `phase1SignalA1`. -/
theorem phase1SignalA1_def (P : ℝ) (x1 : ℂ) :
    phase1SignalA1 P x1 = Real.sqrt P * x1 := rfl

/-- Simplification rule for `phase1SignalA1`. -/
@[simp, grind =]
theorem phase1SignalA1_apply (P : ℝ) (x1 : ℂ) :
    phase1SignalA1 P x1 = Real.sqrt P * x1 := rfl

/-- Signal received at $UE_1$ during the first segment of phase 1. -/
noncomputable def rxSignalS1Phase1 (P : ℝ) (x1 hS1 n1 : ℂ) : ℂ :=
  (Real.sqrt P * x1) * hS1 + n1

/-- Definitional equation for `rxSignalS1Phase1`. -/
theorem rxSignalS1Phase1_def (P : ℝ) (x1 hS1 n1 : ℂ) :
    rxSignalS1Phase1 P x1 hS1 n1 = (Real.sqrt P * x1) * hS1 + n1 := rfl

/-- Simplification rule for `rxSignalS1Phase1`. -/
@[simp, grind =]
theorem rxSignalS1Phase1_apply (P : ℝ) (x1 hS1 n1 : ℂ) :
    rxSignalS1Phase1 P x1 hS1 n1 = (Real.sqrt P * x1) * hS1 + n1 := rfl

/-- Signal received at $UE_2$ during the first segment of phase 1. -/
noncomputable def rxSignalS2Phase1 (P : ℝ) (x1 hS2 n2 : ℂ) : ℂ :=
  (Real.sqrt P * x1) * hS2 + n2

/-- Definitional equation for `rxSignalS2Phase1`. -/
theorem rxSignalS2Phase1_def (P : ℝ) (x1 hS2 n2 : ℂ) :
    rxSignalS2Phase1 P x1 hS2 n2 = (Real.sqrt P * x1) * hS2 + n2 := rfl

/-- Simplification rule for `rxSignalS2Phase1`. -/
@[simp, grind =]
theorem rxSignalS2Phase1_apply (P : ℝ) (x1 hS2 n2 : ℂ) :
    rxSignalS2Phase1 P x1 hS2 n2 = (Real.sqrt P * x1) * hS2 + n2 := rfl

/-- Received SNR $\gamma_{x_1}^{t_1} = \rho |h_{S,2}|^2$ for decoding $x_1$ at $UE_2$. -/
noncomputable def sinrX1Phase1 (ρ : ℝ) (hS2 : ℂ) : ℝ :=
  ρ * ‖hS2‖ ^ 2

/-- Definitional equation for `sinrX1Phase1`. -/
theorem sinrX1Phase1_def (ρ : ℝ) (hS2 : ℂ) :
    sinrX1Phase1 ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Simplification rule for `sinrX1Phase1`. -/
@[simp, grind =]
theorem sinrX1Phase1_apply (ρ : ℝ) (hS2 : ℂ) :
    sinrX1Phase1 ρ hS2 = ρ * ‖hS2‖ ^ 2 := rfl

/-- Phase-1 downlink NOMA superposition signal $A_2 = \sqrt{p_N P} x_2 + \sqrt{p_F P} x_3$. -/
noncomputable def phase1SignalA2 (pN pF P : ℝ) (x2 x3 : ℂ) : ℂ :=
  Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3

/-- Definitional equation for `phase1SignalA2`. -/
theorem phase1SignalA2_def (pN pF P : ℝ) (x2 x3 : ℂ) :
    phase1SignalA2 pN pF P x2 x3 = Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3 := rfl

/-- Simplification rule for `phase1SignalA2`. -/
@[simp, grind =]
theorem phase1SignalA2_apply (pN pF P : ℝ) (x2 x3 : ℂ) :
    phase1SignalA2 pN pF P x2 x3 = Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3 := rfl

/-- Post-SIC NOMA information-decoding signal at $UE_1$ with power-splitting factor $\delta$
and residual SIC factor $\beta$. -/
noncomputable def rxSignalS1Noma (pN pF δ β P : ℝ) (x2 x3 hS1 n1 : ℂ) : ℂ :=
  (Real.sqrt (pN * (1 - δ) * P) * x2 + β * Real.sqrt (pF * (1 - δ) * P) * x3) * hS1 + n1

/-- Definitional equation for `rxSignalS1Noma`. -/
theorem rxSignalS1Noma_def (pN pF δ β P : ℝ) (x2 x3 hS1 n1 : ℂ) :
    rxSignalS1Noma pN pF δ β P x2 x3 hS1 n1 =
      (Real.sqrt (pN * (1 - δ) * P) * x2 + β * Real.sqrt (pF * (1 - δ) * P) * x3) * hS1 + n1 :=
  rfl

/-- Simplification rule for `rxSignalS1Noma`. -/
@[simp, grind =]
theorem rxSignalS1Noma_apply (pN pF δ β P : ℝ) (x2 x3 hS1 n1 : ℂ) :
    rxSignalS1Noma pN pF δ β P x2 x3 hS1 n1 =
      (Real.sqrt (pN * (1 - δ) * P) * x2 + β * Real.sqrt (pF * (1 - δ) * P) * x3) * hS1 + n1 :=
  rfl

/-- Physical post-SIC SINR for decoding $x_2$ at $UE_1$ under residual interference factor
$\beta$: $\frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}{\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_F + 1}$. -/
noncomputable def sinrX2Phase1Phys (δ β ρ pN pF : ℝ) (hS1 : ℂ) : ℝ :=
  ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF + 1)

/-- Definitional equation for `sinrX2Phase1Phys`. -/
theorem sinrX2Phase1Phys_def (δ β ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Phys δ β ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF + 1) := rfl

/-- Simplification rule for `sinrX2Phase1Phys`. -/
@[simp, grind =]
theorem sinrX2Phase1Phys_apply (δ β ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Phys δ β ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF + 1) := rfl

/-- Perfect-SIC ($\beta = 0$) SNR $(1 - \delta)\rho |h_{S,1}|^2 p_N$ for decoding $x_2$ at
$UE_1$. -/
noncomputable def sinrX2Phase1Perfect (δ ρ pN : ℝ) (hS1 : ℂ) : ℝ :=
  (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN

/-- Definitional equation for `sinrX2Phase1Perfect`. -/
theorem sinrX2Phase1Perfect_def (δ ρ pN : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Perfect δ ρ pN hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN := rfl

/-- Simplification rule for `sinrX2Phase1Perfect`. -/
@[simp, grind =]
theorem sinrX2Phase1Perfect_apply (δ ρ pN : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Perfect δ ρ pN hS1 = (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN := rfl

/-- Printed formula $\frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}{(1 - \delta) + 1}$ for
$\gamma_{x_2}^{t_1}$ at $UE_1$. -/
noncomputable def sinrX2Phase1Paper (δ ρ pN : ℝ) (hS1 : ℂ) : ℝ :=
  ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / ((1 - δ) + 1)

/-- Definitional equation for `sinrX2Phase1Paper`. -/
theorem sinrX2Phase1Paper_def (δ ρ pN : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Paper δ ρ pN hS1 = ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / ((1 - δ) + 1) := rfl

/-- Simplification rule for `sinrX2Phase1Paper`. -/
@[simp, grind =]
theorem sinrX2Phase1Paper_apply (δ ρ pN : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Paper δ ρ pN hS1 = ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) / ((1 - δ) + 1) := rfl

/-- Printed formula $\frac{(1 - \delta)\rho |h_{S,1}|^2 p_F}{\beta^2 (1 - \delta)\rho |h_{S,1}|^2
p_N + 1}$ for decoding $x_3$ at $UE_1$. -/
noncomputable def sinrX3ToX2Paper (δ β ρ pN pF : ℝ) (hS1 : ℂ) : ℝ :=
  ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1)

/-- Definitional equation for `sinrX3ToX2Paper`. -/
theorem sinrX3ToX2Paper_def (δ β ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX3ToX2Paper δ β ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1) := rfl

/-- Simplification rule for `sinrX3ToX2Paper`. -/
@[simp, grind =]
theorem sinrX3ToX2Paper_apply (δ β ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX3ToX2Paper δ β ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1) := rfl

/-- Pre-SIC SINR $\frac{(1 - \delta)\rho |h_{S,1}|^2 p_F}{(1 - \delta)\rho |h_{S,1}|^2 p_N + 1}$
for decoding $x_3$ at $UE_1$ prior to interference cancellation. -/
noncomputable def sinrX3ToX2PreSIC (δ ρ pN pF : ℝ) (hS1 : ℂ) : ℝ :=
  ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1)

/-- Definitional equation for `sinrX3ToX2PreSIC`. -/
theorem sinrX3ToX2PreSIC_def (δ ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX3ToX2PreSIC δ ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1) := rfl

/-- Simplification rule for `sinrX3ToX2PreSIC`. -/
@[simp, grind =]
theorem sinrX3ToX2PreSIC_apply (δ ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX3ToX2PreSIC δ ρ pN pF hS1 =
      ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pF) / ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN + 1) := rfl

/-- Direct NOMA signal received at $UE_2$ during the second segment of phase 1. -/
noncomputable def rxSignalS2Noma (pN pF P : ℝ) (x2 x3 hS2 n2 : ℂ) : ℂ :=
  (Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3) * hS2 + n2

/-- Definitional equation for `rxSignalS2Noma`. -/
theorem rxSignalS2Noma_def (pN pF P : ℝ) (x2 x3 hS2 n2 : ℂ) :
    rxSignalS2Noma pN pF P x2 x3 hS2 n2 =
      (Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3) * hS2 + n2 := rfl

/-- Simplification rule for `rxSignalS2Noma`. -/
@[simp, grind =]
theorem rxSignalS2Noma_apply (pN pF P : ℝ) (x2 x3 hS2 n2 : ℂ) :
    rxSignalS2Noma pN pF P x2 x3 hS2 n2 =
      (Real.sqrt (pN * P) * x2 + Real.sqrt (pF * P) * x3) * hS2 + n2 := rfl

/-- Direct-link SINR $\gamma_{x_3}^{t_1} = \frac{\rho |h_{S,2}|^2 p_F}{\rho |h_{S,2}|^2 p_N + 1}$
for decoding $x_3$ at $UE_2$. -/
noncomputable def sinrX3Phase1 (ρ pN pF : ℝ) (hS2 : ℂ) : ℝ :=
  (ρ * ‖hS2‖ ^ 2 * pF) / (ρ * ‖hS2‖ ^ 2 * pN + 1)

/-- Definitional equation for `sinrX3Phase1`. -/
theorem sinrX3Phase1_def (ρ pN pF : ℝ) (hS2 : ℂ) :
    sinrX3Phase1 ρ pN pF hS2 = (ρ * ‖hS2‖ ^ 2 * pF) / (ρ * ‖hS2‖ ^ 2 * pN + 1) := rfl

/-- Simplification rule for `sinrX3Phase1`. -/
@[simp, grind =]
theorem sinrX3Phase1_apply (ρ pN pF : ℝ) (hS2 : ℂ) :
    sinrX3Phase1 ρ pN pF hS2 = (ρ * ‖hS2‖ ^ 2 * pF) / (ρ * ‖hS2‖ ^ 2 * pN + 1) := rfl

/-! ### Phase-2 Energy Harvesting, Relay Power, and SINRs -/

/-- Harvested energy $E_1 = \eta \rho |h_{S,1}|^2 \theta T + \eta \delta \rho |h_{S,1}|^2
\frac{(1 - \theta) T}{3}$ at $UE_1$ across the two phase-1 sub-slots. -/
noncomputable def harvestedEnergy (η ρ θ δ T : ℝ) (hS1 : ℂ) : ℝ :=
  η * ρ * ‖hS1‖ ^ 2 * θ * T + η * δ * ρ * ‖hS1‖ ^ 2 * ((1 - θ) * T / 3)

/-- Definitional equation for `harvestedEnergy`. -/
theorem harvestedEnergy_def (η ρ θ δ T : ℝ) (hS1 : ℂ) :
    harvestedEnergy η ρ θ δ T hS1 =
      η * ρ * ‖hS1‖ ^ 2 * θ * T + η * δ * ρ * ‖hS1‖ ^ 2 * ((1 - θ) * T / 3) := rfl

/-- Simplification rule for `harvestedEnergy`. -/
@[simp, grind =]
theorem harvestedEnergy_apply (η ρ θ δ T : ℝ) (hS1 : ℂ) :
    harvestedEnergy η ρ θ δ T hS1 =
      η * ρ * ‖hS1‖ ^ 2 * θ * T + η * δ * ρ * ‖hS1‖ ^ 2 * ((1 - θ) * T / 3) := rfl

/-- DF relay transmit power $P_1 = \eta \rho |h_{S,1}|^2 \left(\frac{3\theta}{1 - \theta} +
\delta\right)$ at $UE_1$. -/
noncomputable def relayPower (η ρ θ δ : ℝ) (hS1 : ℂ) : ℝ :=
  η * ρ * ‖hS1‖ ^ 2 * (3 * θ / (1 - θ) + δ)

/-- Definitional equation for `relayPower`. -/
theorem relayPower_def (η ρ θ δ : ℝ) (hS1 : ℂ) :
    relayPower η ρ θ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (3 * θ / (1 - θ) + δ) := rfl

/-- Simplification rule for `relayPower`. -/
@[simp, grind =]
theorem relayPower_apply (η ρ θ δ : ℝ) (hS1 : ℂ) :
    relayPower η ρ θ δ hS1 = η * ρ * ‖hS1‖ ^ 2 * (3 * θ / (1 - θ) + δ) := rfl

/-- Dividing the harvested energy $E_1$ by the relay slot duration $(1 - \theta)T / 3$ yields
the relay power $P_1$. -/
theorem harvestedEnergy_div_slot_eq_relayPower (η ρ θ δ T : ℝ) (hS1 : ℂ)
    (hθ : θ ≠ 1) (hT : T ≠ 0) :
    harvestedEnergy η ρ θ δ T hS1 / ((1 - θ) * T / 3) = relayPower η ρ θ δ hS1 := by
  simp only [harvestedEnergy_apply, relayPower_apply]
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  field_simp [h1, hT]

/-- Signal received at $UE_2$ from DF relaying by $UE_1$ during the first segment of phase 2. -/
noncomputable def rxSignalRelay (P1 : ℝ) (x3hat h12 n2 : ℂ) : ℂ :=
  Real.sqrt P1 * x3hat * h12 + n2

/-- Definitional equation for `rxSignalRelay`. -/
theorem rxSignalRelay_def (P1 : ℝ) (x3hat h12 n2 : ℂ) :
    rxSignalRelay P1 x3hat h12 n2 = Real.sqrt P1 * x3hat * h12 + n2 := rfl

/-- Simplification rule for `rxSignalRelay`. -/
@[simp, grind =]
theorem rxSignalRelay_apply (P1 : ℝ) (x3hat h12 n2 : ℂ) :
    rxSignalRelay P1 x3hat h12 n2 = Real.sqrt P1 * x3hat * h12 + n2 := rfl

/-- Relay-link SINR $\gamma_{x_3}^{t_2} = |h_{1,2}|^2 P_1$ for decoding $\hat{x}_3$ at $UE_2$. -/
noncomputable def sinrX3Phase2 (η ρ θ δ : ℝ) (hS1 h12 : ℂ) : ℝ :=
  ‖h12‖ ^ 2 * relayPower η ρ θ δ hS1

/-- Definitional equation for `sinrX3Phase2`. -/
theorem sinrX3Phase2_def (η ρ θ δ : ℝ) (hS1 h12 : ℂ) :
    sinrX3Phase2 η ρ θ δ hS1 h12 = ‖h12‖ ^ 2 * relayPower η ρ θ δ hS1 := rfl

/-- Simplification rule for `sinrX3Phase2`. -/
@[simp, grind =]
theorem sinrX3Phase2_apply (η ρ θ δ : ℝ) (hS1 h12 : ℂ) :
    sinrX3Phase2 η ρ θ δ hS1 h12 = ‖h12‖ ^ 2 * relayPower η ρ θ δ hS1 := rfl

/-- Signal received at $UE_1$ from direct base-station transmission of $x_4$ during the second
segment of phase 2. -/
noncomputable def rxSignalS1Phase2 (pN P : ℝ) (x4 hS1 n1 : ℂ) : ℂ :=
  Real.sqrt (pN * P) * x4 * hS1 + n1

/-- Definitional equation for `rxSignalS1Phase2`. -/
theorem rxSignalS1Phase2_def (pN P : ℝ) (x4 hS1 n1 : ℂ) :
    rxSignalS1Phase2 pN P x4 hS1 n1 = Real.sqrt (pN * P) * x4 * hS1 + n1 := rfl

/-- Simplification rule for `rxSignalS1Phase2`. -/
@[simp, grind =]
theorem rxSignalS1Phase2_apply (pN P : ℝ) (x4 hS1 n1 : ℂ) :
    rxSignalS1Phase2 pN P x4 hS1 n1 = Real.sqrt (pN * P) * x4 * hS1 + n1 := rfl

/-- Received SNR $\gamma_{x_4}^{t_2} = p_N |h_{S,1}|^2 \rho$ for decoding $x_4$ at $UE_1$ during
phase 2. -/
noncomputable def sinrX4Phase2 (pN ρ : ℝ) (hS1 : ℂ) : ℝ :=
  pN * ‖hS1‖ ^ 2 * ρ

/-- Definitional equation for `sinrX4Phase2`. -/
theorem sinrX4Phase2_def (pN ρ : ℝ) (hS1 : ℂ) :
    sinrX4Phase2 pN ρ hS1 = pN * ‖hS1‖ ^ 2 * ρ := rfl

/-- Simplification rule for `sinrX4Phase2`. -/
@[simp, grind =]
theorem sinrX4Phase2_apply (pN ρ : ℝ) (hS1 : ℂ) :
    sinrX4Phase2 pN ρ hS1 = pN * ‖hS1‖ ^ 2 * ρ := rfl

/-! ### Instantaneous Symbol Capacities -/

/-- Instantaneous achievable capacity $C_{x_1} = \theta \log_2(1 + \gamma_{x_1}^{t_1})$ of
symbol $x_1$ at $UE_2$. -/
noncomputable def instCapX1 (θ ρ : ℝ) (hS2 : ℂ) : ℝ :=
  θ * Real.logb 2 (1 + sinrX1Phase1 ρ hS2)

/-- Definitional equation for `instCapX1`. -/
theorem instCapX1_def (θ ρ : ℝ) (hS2 : ℂ) :
    instCapX1 θ ρ hS2 = θ * Real.logb 2 (1 + sinrX1Phase1 ρ hS2) := rfl

/-- Simplification rule for `instCapX1`. -/
@[simp, grind =]
theorem instCapX1_apply (θ ρ : ℝ) (hS2 : ℂ) :
    instCapX1 θ ρ hS2 = θ * Real.logb 2 (1 + sinrX1Phase1 ρ hS2) := rfl

/-- Instantaneous achievable capacity $C_{x_2} = \frac{1 - \theta}{3} \log_2(1 + \gamma_{x_2})$
of symbol $x_2$ at $UE_1$. -/
noncomputable def instCapX2 (θ γx2 : ℝ) : ℝ :=
  ((1 - θ) / 3) * Real.logb 2 (1 + γx2)

/-- Definitional equation for `instCapX2`. -/
theorem instCapX2_def (θ γx2 : ℝ) :
    instCapX2 θ γx2 = ((1 - θ) / 3) * Real.logb 2 (1 + γx2) := rfl

/-- Simplification rule for `instCapX2`. -/
@[simp, grind =]
theorem instCapX2_apply (θ γx2 : ℝ) :
    instCapX2 θ γx2 = ((1 - θ) / 3) * Real.logb 2 (1 + γx2) := rfl

/-- Instantaneous DF cooperative capacity
$C_{x_3} = \frac{1 - \theta}{3} \log_2(1 + \min(\gamma_{x_3 \to x_2}^{t_1}, \gamma_{x_3}^{t_1},
\gamma_{x_3}^{t_2}))$ of symbol $x_3$. -/
noncomputable def instCapX3 (θ γx3To2 γx3_1 γx3_2 : ℝ) : ℝ :=
  ((1 - θ) / 3) * Real.logb 2 (1 + min γx3To2 (min γx3_1 γx3_2))

/-- Definitional equation for `instCapX3`. -/
theorem instCapX3_def (θ γx3To2 γx3_1 γx3_2 : ℝ) :
    instCapX3 θ γx3To2 γx3_1 γx3_2 =
      ((1 - θ) / 3) * Real.logb 2 (1 + min γx3To2 (min γx3_1 γx3_2)) := rfl

/-- Simplification rule for `instCapX3`. -/
@[simp, grind =]
theorem instCapX3_apply (θ γx3To2 γx3_1 γx3_2 : ℝ) :
    instCapX3 θ γx3To2 γx3_1 γx3_2 =
      ((1 - θ) / 3) * Real.logb 2 (1 + min γx3To2 (min γx3_1 γx3_2)) := rfl

/-- Instantaneous achievable capacity $C_{x_4} = \frac{1 - \theta}{3} \log_2(1 +
\gamma_{x_4}^{t_2})$ of symbol $x_4$ at $UE_1$. -/
noncomputable def instCapX4 (θ pN ρ : ℝ) (hS1 : ℂ) : ℝ :=
  ((1 - θ) / 3) * Real.logb 2 (1 + sinrX4Phase2 pN ρ hS1)

/-- Definitional equation for `instCapX4`. -/
theorem instCapX4_def (θ pN ρ : ℝ) (hS1 : ℂ) :
    instCapX4 θ pN ρ hS1 = ((1 - θ) / 3) * Real.logb 2 (1 + sinrX4Phase2 pN ρ hS1) := rfl

/-- Simplification rule for `instCapX4`. -/
@[simp, grind =]
theorem instCapX4_apply (θ pN ρ : ℝ) (hS1 : ℂ) :
    instCapX4 θ pN ρ hS1 = ((1 - θ) / 3) * Real.logb 2 (1 + sinrX4Phase2 pN ρ hS1) := rfl

/-! ### Algebraic Specializations and SINR Order Bounds -/

/-- Under perfect SIC ($\beta = 0$), the physical post-SIC SINR for $x_2$ equals
`sinrX2Phase1Perfect`. -/
theorem sinrX2Phase1Phys_zero (δ ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX2Phase1Phys δ 0 ρ pN pF hS1 = sinrX2Phase1Perfect δ ρ pN hS1 := by
  simp [sinrX2Phase1Phys_apply, sinrX2Phase1Perfect_apply]

/-- When $\beta = 1$, the printed formula `sinrX3ToX2Paper` coincides with the pre-SIC SINR
`sinrX3ToX2PreSIC`. -/
theorem sinrX3ToX2Paper_one (δ ρ pN pF : ℝ) (hS1 : ℂ) :
    sinrX3ToX2Paper δ 1 ρ pN pF hS1 = sinrX3ToX2PreSIC δ ρ pN pF hS1 := by
  simp [sinrX3ToX2Paper_apply, sinrX3ToX2PreSIC_apply]

/-- For $\delta < 1$, $\rho > 0$, $p_N > 0$, and $h_{S,1} \neq 0$, the printed formula
`sinrX2Phase1Paper` is strictly smaller than `sinrX2Phase1Perfect`. -/
theorem sinrX2Phase1Paper_lt_perfect {δ ρ pN : ℝ} {hS1 : ℂ}
    (hδ : δ < 1) (hρ : 0 < ρ) (hpN : 0 < pN) (hh : hS1 ≠ 0) :
    sinrX2Phase1Paper δ ρ pN hS1 < sinrX2Phase1Perfect δ ρ pN hS1 := by
  simp only [sinrX2Phase1Paper_apply, sinrX2Phase1Perfect_apply]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hhsq : 0 < ‖hS1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnum : 0 < (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN := by positivity
  exact div_lt_self hnum (by linarith)

/-- Under imperfect SIC ($\beta > 0$) with $\delta < 1$, $\rho > 0$, $p_N > 0$, $p_F > 0$,
and $h_{S,1} \neq 0$, the physical post-SIC SINR is strictly smaller than the perfect-SIC
SNR. -/
theorem sinrX2Phase1Phys_lt_perfect {δ β ρ pN pF : ℝ} {hS1 : ℂ}
    (hδ : δ < 1) (hβ : 0 < β) (hρ : 0 < ρ) (hpN : 0 < pN) (hpF : 0 < pF)
    (hh : hS1 ≠ 0) :
    sinrX2Phase1Phys δ β ρ pN pF hS1 < sinrX2Phase1Perfect δ ρ pN hS1 := by
  simp only [sinrX2Phase1Phys_apply, sinrX2Phase1Perfect_apply]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hhsq : 0 < ‖hS1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnum : 0 < (1 - δ) * ρ * ‖hS1‖ ^ 2 * pN := by positivity
  have hint : 0 < β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF := by positivity
  exact div_lt_self hnum (by linarith)

private lemma mul_div_mul_add_one_lt {a num den : ℝ}
    (ha : 0 ≤ a) (hnum : 0 < num) (hden : 0 < den) :
    (a * num) / (a * den + 1) < num / den := by
  have hpos : 0 < a * den + 1 := by positivity
  rw [div_lt_div_iff₀ hpos hden]
  linarith

/-- Interference-limited ceiling for the physical post-SIC SINR of $x_2$ when $\delta \le 1$,
$\beta > 0$, $\rho \ge 0$, $p_N > 0$, and $p_F > 0$:
$\gamma_{x_2, \mathrm{phys}}^{t_1} < \frac{p_N}{\beta^2 p_F}$. -/
theorem sinrX2Phase1Phys_lt_ratio {δ β ρ pN pF : ℝ} (hδ : δ ≤ 1)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hpN : 0 < pN) (hpF : 0 < pF) (hS1 : ℂ) :
    sinrX2Phase1Phys δ β ρ pN pF hS1 < pN / (β ^ 2 * pF) := by
  simp only [sinrX2Phase1Phys_apply]
  have ha : 0 ≤ (1 - δ) * ρ * ‖hS1‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ) hρ) (sq_nonneg _)
  have hden : 0 < β ^ 2 * pF := by positivity
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_div_mul_add_one_lt ha hpN hden

/-- Interference-limited ceiling for the direct-link SINR of $x_3$ at $UE_2$:
$\gamma_{x_3}^{t_1} < \frac{p_F}{p_N}$. -/
theorem sinrX3Phase1_lt_ratio {ρ pN pF : ℝ} (hρ : 0 ≤ ρ) (hpN : 0 < pN) (hpF : 0 < pF)
    (hS2 : ℂ) :
    sinrX3Phase1 ρ pN pF hS2 < pF / pN := by
  simp only [sinrX3Phase1_apply]
  have ha : 0 ≤ ρ * ‖hS2‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
  exact mul_div_mul_add_one_lt ha hpF hpN

/-- Interference-limited ceiling for the pre-SIC SINR of $x_3$ at $UE_1$:
$\gamma_{x_3 \to x_2, \mathrm{pre}}^{t_1} < \frac{p_F}{p_N}$. -/
theorem sinrX3ToX2PreSIC_lt_ratio {δ ρ pN pF : ℝ} (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 < pN) (hpF : 0 < pF) (hS1 : ℂ) :
    sinrX3ToX2PreSIC δ ρ pN pF hS1 < pF / pN := by
  simp only [sinrX3ToX2PreSIC_apply]
  have ha : 0 ≤ (1 - δ) * ρ * ‖hS1‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) hρ) (sq_nonneg _)
  exact mul_div_mul_add_one_lt ha hpF hpN

/-! ### Nonnegativity of SINRs, Power Budget, and Instantaneous Capacities -/

/-- Nonnegativity of `sinrX1Phase1`. -/
theorem sinrX1Phase1_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hS2 : ℂ) :
    0 ≤ sinrX1Phase1 ρ hS2 := by
  simp only [sinrX1Phase1_apply]
  positivity

/-- Nonnegativity of `sinrX2Phase1Phys`. -/
theorem sinrX2Phase1Phys_nonneg {δ ρ pN pF : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) (β : ℝ) (hS1 : ℂ) :
    0 ≤ sinrX2Phase1Phys δ β ρ pN pF hS1 := by
  simp only [sinrX2Phase1Phys_apply]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  positivity

/-- Nonnegativity of `sinrX2Phase1Perfect`. -/
theorem sinrX2Phase1Perfect_nonneg {δ ρ pN : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 ≤ pN) (hS1 : ℂ) :
    0 ≤ sinrX2Phase1Perfect δ ρ pN hS1 := by
  simp only [sinrX2Phase1Perfect_apply]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  positivity

/-- Nonnegativity of `sinrX2Phase1Paper`. -/
theorem sinrX2Phase1Paper_nonneg {δ ρ pN : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 ≤ pN) (hS1 : ℂ) :
    0 ≤ sinrX2Phase1Paper δ ρ pN hS1 := by
  simp only [sinrX2Phase1Paper_apply]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  positivity

/-- Nonnegativity of `sinrX3ToX2Paper`. -/
theorem sinrX3ToX2Paper_nonneg {δ ρ pN pF : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) (β : ℝ) (hS1 : ℂ) :
    0 ≤ sinrX3ToX2Paper δ β ρ pN pF hS1 := by
  simp only [sinrX3ToX2Paper_apply]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  positivity

/-- Nonnegativity of `sinrX3ToX2PreSIC`. -/
theorem sinrX3ToX2PreSIC_nonneg {δ ρ pN pF : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ)
    (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) (hS1 : ℂ) :
    0 ≤ sinrX3ToX2PreSIC δ ρ pN pF hS1 := by
  simp only [sinrX3ToX2PreSIC_apply]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  positivity

/-- Nonnegativity of `sinrX3Phase1`. -/
theorem sinrX3Phase1_nonneg {ρ pN pF : ℝ} (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF)
    (hS2 : ℂ) :
    0 ≤ sinrX3Phase1 ρ pN pF hS2 := by
  simp only [sinrX3Phase1_apply]
  positivity

/-- Nonnegativity of `harvestedEnergy`. -/
theorem harvestedEnergy_nonneg {η ρ θ δ T : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hS1 : ℂ) :
    0 ≤ harvestedEnergy η ρ θ δ T hS1 := by
  simp only [harvestedEnergy_apply]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  positivity

/-- Nonnegativity of `relayPower`. -/
theorem relayPower_nonneg {η ρ θ δ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ) (hS1 : ℂ) :
    0 ≤ relayPower η ρ θ δ hS1 := by
  simp only [relayPower_apply]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  positivity

/-- Nonnegativity of `sinrX3Phase2`. -/
theorem sinrX3Phase2_nonneg {η ρ θ δ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ) (hS1 h12 : ℂ) :
    0 ≤ sinrX3Phase2 η ρ θ δ hS1 h12 := by
  simp only [sinrX3Phase2_apply]
  exact mul_nonneg (sq_nonneg _) (relayPower_nonneg hη hρ hθ0 hθ1 hδ hS1)

/-- Nonnegativity of `sinrX4Phase2`. -/
theorem sinrX4Phase2_nonneg {pN ρ : ℝ} (hpN : 0 ≤ pN) (hρ : 0 ≤ ρ) (hS1 : ℂ) :
    0 ≤ sinrX4Phase2 pN ρ hS1 := by
  simp only [sinrX4Phase2_apply]
  positivity

private lemma logb_two_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.logb 2 (1 + x) :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- Nonnegativity of `instCapX1`. -/
theorem instCapX1_nonneg {θ ρ : ℝ} (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ) (hS2 : ℂ) :
    0 ≤ instCapX1 θ ρ hS2 := by
  simp only [instCapX1_apply]
  exact mul_nonneg hθ (logb_two_one_add_nonneg (sinrX1Phase1_nonneg hρ hS2))

/-- Nonnegativity of `instCapX2`. -/
theorem instCapX2_nonneg {θ γx2 : ℝ} (hθ : θ ≤ 1) (hγ : 0 ≤ γx2) :
    0 ≤ instCapX2 θ γx2 := by
  simp only [instCapX2_apply]
  have h1θ : 0 ≤ (1 - θ) / 3 := by linarith
  exact mul_nonneg h1θ (logb_two_one_add_nonneg hγ)

/-- Nonnegativity of `instCapX3`. -/
theorem instCapX3_nonneg {θ γx3To2 γx3_1 γx3_2 : ℝ} (hθ : θ ≤ 1)
    (h1 : 0 ≤ γx3To2) (h2 : 0 ≤ γx3_1) (h3 : 0 ≤ γx3_2) :
    0 ≤ instCapX3 θ γx3To2 γx3_1 γx3_2 := by
  simp only [instCapX3_apply]
  have h1θ : 0 ≤ (1 - θ) / 3 := by linarith
  exact mul_nonneg h1θ (logb_two_one_add_nonneg (le_min h1 (le_min h2 h3)))

/-- Nonnegativity of `instCapX4`. -/
theorem instCapX4_nonneg {θ pN ρ : ℝ} (hθ : θ ≤ 1) (hpN : 0 ≤ pN) (hρ : 0 ≤ ρ) (hS1 : ℂ) :
    0 ≤ instCapX4 θ pN ρ hS1 := by
  simp only [instCapX4_apply]
  have h1θ : 0 ≤ (1 - θ) / 3 := by linarith
  exact mul_nonneg h1θ (logb_two_one_add_nonneg (sinrX4Phase2_nonneg hpN hρ hS1))

/-! ### Measurability of SINRs and Instantaneous Capacities -/

@[fun_prop]
private lemma measurable_logb_const (b : ℝ) : Measurable (Real.logb b) := by
  have h : Real.logb b = fun x ↦ Real.log x / Real.log b := funext fun _ ↦ rfl
  rw [h]
  fun_prop

/-- Measurability of `sinrX1Phase1 ρ` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX1Phase1 (ρ : ℝ) : Measurable (sinrX1Phase1 ρ) := by
  rw [funext (sinrX1Phase1_apply ρ)]
  fun_prop

/-- Measurability of `sinrX2Phase1Phys δ β ρ pN pF` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX2Phase1Phys (δ β ρ pN pF : ℝ) :
    Measurable (sinrX2Phase1Phys δ β ρ pN pF) := by
  rw [funext (sinrX2Phase1Phys_apply δ β ρ pN pF)]
  fun_prop

/-- Measurability of `sinrX2Phase1Perfect δ ρ pN` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX2Phase1Perfect (δ ρ pN : ℝ) :
    Measurable (sinrX2Phase1Perfect δ ρ pN) := by
  rw [funext (sinrX2Phase1Perfect_apply δ ρ pN)]
  fun_prop

/-- Measurability of `sinrX2Phase1Paper δ ρ pN` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX2Phase1Paper (δ ρ pN : ℝ) :
    Measurable (sinrX2Phase1Paper δ ρ pN) := by
  rw [funext (sinrX2Phase1Paper_apply δ ρ pN)]
  fun_prop

/-- Measurability of `sinrX3ToX2Paper δ β ρ pN pF` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX3ToX2Paper (δ β ρ pN pF : ℝ) :
    Measurable (sinrX3ToX2Paper δ β ρ pN pF) := by
  rw [funext (sinrX3ToX2Paper_apply δ β ρ pN pF)]
  fun_prop

/-- Measurability of `sinrX3ToX2PreSIC δ ρ pN pF` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX3ToX2PreSIC (δ ρ pN pF : ℝ) :
    Measurable (sinrX3ToX2PreSIC δ ρ pN pF) := by
  rw [funext (sinrX3ToX2PreSIC_apply δ ρ pN pF)]
  fun_prop

/-- Measurability of `sinrX3Phase1 ρ pN pF` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX3Phase1 (ρ pN pF : ℝ) :
    Measurable (sinrX3Phase1 ρ pN pF) := by
  rw [funext (sinrX3Phase1_apply ρ pN pF)]
  fun_prop

/-- Measurability of `harvestedEnergy η ρ θ δ T` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_harvestedEnergy (η ρ θ δ T : ℝ) :
    Measurable (harvestedEnergy η ρ θ δ T) := by
  rw [funext (harvestedEnergy_apply η ρ θ δ T)]
  fun_prop

/-- Measurability of `relayPower η ρ θ δ` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_relayPower (η ρ θ δ : ℝ) :
    Measurable (relayPower η ρ θ δ) := by
  rw [funext (relayPower_apply η ρ θ δ)]
  fun_prop

/-- Joint measurability of `sinrX3Phase2 η ρ θ δ` as a function on `ℂ × ℂ`. -/
theorem measurable_sinrX3Phase2 (η ρ θ δ : ℝ) :
    Measurable (fun h : ℂ × ℂ ↦ sinrX3Phase2 η ρ θ δ h.1 h.2) := by
  simp only [sinrX3Phase2_apply]
  fun_prop

/-- Measurability of `sinrX3Phase2` composed with measurable channel maps. -/
@[fun_prop]
theorem measurable_sinrX3Phase2_comp {Ω : Type*} [MeasurableSpace Ω] (η ρ θ δ : ℝ)
    {hS1 h12 : Ω → ℂ} (hh1 : Measurable hS1) (hh2 : Measurable h12) :
    Measurable (fun ω ↦ sinrX3Phase2 η ρ θ δ (hS1 ω) (h12 ω)) :=
  (measurable_sinrX3Phase2 η ρ θ δ).comp (hh1.prodMk hh2)

/-- Measurability of `sinrX4Phase2 pN ρ` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_sinrX4Phase2 (pN ρ : ℝ) :
    Measurable (sinrX4Phase2 pN ρ) := by
  rw [funext (sinrX4Phase2_apply pN ρ)]
  fun_prop

/-- Measurability of `instCapX1 θ ρ` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_instCapX1 (θ ρ : ℝ) :
    Measurable (instCapX1 θ ρ) := by
  rw [funext (instCapX1_apply θ ρ)]
  fun_prop

/-- Measurability of `instCapX2 θ` as a function on `ℝ`. -/
@[fun_prop]
theorem measurable_instCapX2 (θ : ℝ) :
    Measurable (instCapX2 θ) := by
  rw [funext (instCapX2_apply θ)]
  fun_prop

/-- Joint measurability of `instCapX3 θ` as a function on `ℝ × ℝ × ℝ`. -/
theorem measurable_instCapX3 (θ : ℝ) :
    Measurable (fun x : ℝ × ℝ × ℝ ↦ instCapX3 θ x.1 x.2.1 x.2.2) := by
  simp only [instCapX3_apply]
  fun_prop

/-- Measurability of `instCapX3` composed with measurable SINR random variables. -/
@[fun_prop]
theorem measurable_instCapX3_comp {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ)
    {γx3To2 γx3_1 γx3_2 : Ω → ℝ}
    (h1 : Measurable γx3To2) (h2 : Measurable γx3_1) (h3 : Measurable γx3_2) :
    Measurable (fun ω ↦ instCapX3 θ (γx3To2 ω) (γx3_1 ω) (γx3_2 ω)) :=
  (measurable_instCapX3 θ).comp (h1.prodMk (h2.prodMk h3))

/-- Measurability of `instCapX4 θ pN ρ` as a function on `ℂ`. -/
@[fun_prop]
theorem measurable_instCapX4 (θ pN ρ : ℝ) :
    Measurable (instCapX4 θ pN ρ) := by
  rw [funext (instCapX4_apply θ pN ρ)]
  fun_prop

end Papers.arxiv_2106_10799
