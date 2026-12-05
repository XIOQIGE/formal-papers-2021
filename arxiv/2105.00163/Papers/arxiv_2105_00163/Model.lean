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

public import Papers.arxiv_2105_00163.Defs

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Autonomous RIS Link: Geometry, Power, Harvesting, and SNR Identities

This module proves the foundational geometric, antenna-gain, thermal-noise, circuit-power,
wireless energy-harvesting, complex array-factor, and end-to-end SNR identities for the
autonomous RIS link model defined in `Papers.arxiv_2105_00163.Defs` (`arXiv:2105.00163v1`,
Sections II–IV).

## Main declarations

- `Papers.arxiv_2105_00163.norm_risNormal`, `AutonomousRISLink.dist_txPos_risCenter`,
  `AutonomousRISLink.dist_risCenter_rxPos`, `AutonomousRISLink.dist_txPos_ruPos`,
  `AutonomousRISLink.dist_ruPos_rxPos`: exact Euclidean distance identities in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2105_00163.AutonomousRISLink.incidenceAngle_nonneg`,
  `AutonomousRISLink.incidenceAngle_lt_pi_div_two`, `AutonomousRISLink.departureAngle_nonneg`,
  `AutonomousRISLink.departureAngle_lt_pi_div_two`, `AutonomousRISLink.cos_incidenceAngle_eq`,
  `AutonomousRISLink.cos_departureAngle_eq`, `AutonomousRISLink.cos_incidenceAngle_eq_inner`,
  `AutonomousRISLink.cos_departureAngle_eq_inner`: $[0, \pi / 2)$ range bounds and 3D
  inner-product cosine characterizations for incidence and departure angles.
- `Papers.arxiv_2105_00163.parabolicMaxGain_pos`, `ruGainPattern_pos_of_mem_Ico`,
  `AutonomousRISLink.noisePowerWatts_eq`, `AutonomousRISLink.risPower_nonneg`: positivity and
  factorization results for antenna gains, thermal noise, and RIS power consumption.
- `Papers.arxiv_2105_00163.AutonomousRISLink.maxHarvestedPower_eq`,
  `AutonomousRISLink.harvestedPower_eq_expanded`, `AutonomousRISLink.harvestedPower_eq_sum_sq`,
  `AutonomousRISLink.harvestedPower_const`, `AutonomousRISLink.norm_arrayFactor_le`,
  `AutonomousRISLink.norm_arrayFactor_cophased`, `AutonomousRISLink.snr_eq_expanded`: expanded
  closed forms, co-phasing optimality of the array factor, and strict harvested-power bounds.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section II.A (`parabolicMaxGain_pos`, `ruGainPattern_pos_of_mem_Ico`, `noisePowerWatts_eq`).
- Section III.A–C (`totalElements_pos`, `chipPower_nonneg`, `risPower_nonneg`).
- Section IV.A (`dist_txPos_risCenter`, `dist_risCenter_rxPos`, `dist_txPos_ruPos`,
  `dist_ruPos_rxPos`, `cos_incidenceAngle_eq_inner`, `cos_departureAngle_eq_inner`).
- Section IV.B–C (`maxHarvestedPower_eq`, `harvestedPower_eq_expanded`
  ``, `norm_arrayFactor_le`,
  `norm_arrayFactor_cophased`, `snr_eq_expanded` ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00163

open scoped RealInnerProductSpace

/-! ### 1. Three-Dimensional Euclidean Geometry Identities -/

section Geometry

variable (L : AutonomousRISLink) (r1h : ℝ)

/-- The RIS normal vector has unit Euclidean norm. -/
@[simp]
lemma norm_risNormal : ‖risNormal‖ = 1 := by
  rw [risNormal_def, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_three]

/-- Squared TX-to-RIS-center distance $r_1^2$. -/
@[simp]
lemma AutonomousRISLink.txCenterDist_sq :
    L.txCenterDist r1h ^ 2 = r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 := by
  rw [AutonomousRISLink.txCenterDist_def]
  exact Real.sq_sqrt (by positivity)

/-- Positivity of $r_1(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.txCenterDist_pos : 0 < L.txCenterDist r1h := by
  rw [AutonomousRISLink.txCenterDist_def]
  have hy := L.risPerpDist_pos
  positivity

/-- Squared RIS-center-to-RX distance $r_2^2$. -/
@[simp]
lemma AutonomousRISLink.rxCenterDist_sq :
    L.rxCenterDist r1h ^ 2 =
      (L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2 := by
  rw [AutonomousRISLink.rxCenterDist_def]
  exact Real.sq_sqrt (by positivity)

/-- Positivity of $r_2(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.rxCenterDist_pos : 0 < L.rxCenterDist r1h := by
  rw [AutonomousRISLink.rxCenterDist_def]
  have hy := L.risPerpDist_pos
  positivity

/-- Squared TX-to-$(p, l)$-RU distance $r_{1_{p,l}}^2$. -/
@[simp]
lemma AutonomousRISLink.txElementDist_sq (p : Fin L.mx) (l : Fin L.my) :
    L.txElementDist r1h p l ^ 2 =
      (r1h - L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
        (L.risHeight - L.txHeight - L.ruOffsetZ l) ^ 2 := by
  rw [AutonomousRISLink.txElementDist_def]
  exact Real.sq_sqrt (by positivity)

/-- Positivity of $r_{1_{p,l}}(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.txElementDist_pos (p : Fin L.mx) (l : Fin L.my) :
    0 < L.txElementDist r1h p l := by
  rw [AutonomousRISLink.txElementDist_def]
  have hy := L.risPerpDist_pos
  positivity

/-- Squared $(p, l)$-RU-to-RX distance $r_{2_{p,l}}^2$. -/
@[simp]
lemma AutonomousRISLink.rxElementDist_sq (p : Fin L.mx) (l : Fin L.my) :
    L.rxElementDist r1h p l ^ 2 =
      (L.txRxHorizDist - r1h + L.ruOffsetX p) ^ 2 + L.risPerpDist ^ 2 +
        (L.risHeight - L.rxHeight - L.ruOffsetZ l) ^ 2 := by
  rw [AutonomousRISLink.rxElementDist_def]
  exact Real.sq_sqrt (by positivity)

/-- Positivity of $r_{2_{p,l}}(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.rxElementDist_pos (p : Fin L.mx) (l : Fin L.my) :
    0 < L.rxElementDist r1h p l := by
  rw [AutonomousRISLink.rxElementDist_def]
  have hy := L.risPerpDist_pos
  positivity

/-- Euclidean distance in $\mathbb{R}^3$ between `txPos` and `risCenter r1h` equals
`txCenterDist r1h`. -/
lemma AutonomousRISLink.dist_txPos_risCenter :
    dist L.txPos (L.risCenter r1h) = L.txCenterDist r1h := by
  rw [PiLp.dist_eq_of_L2, AutonomousRISLink.txPos_def, AutonomousRISLink.risCenter_def,
    AutonomousRISLink.txCenterDist_def]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1; ring

/-- Euclidean distance in $\mathbb{R}^3$ between `risCenter r1h` and `rxPos` equals
`rxCenterDist r1h`. -/
lemma AutonomousRISLink.dist_risCenter_rxPos :
    dist (L.risCenter r1h) L.rxPos = L.rxCenterDist r1h := by
  rw [PiLp.dist_eq_of_L2, AutonomousRISLink.risCenter_def, AutonomousRISLink.rxPos_def,
    AutonomousRISLink.rxCenterDist_def]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1; ring

/-- Euclidean distance in $\mathbb{R}^3$ between `txPos` and `ruPos r1h p l` equals
`txElementDist r1h p l`. -/
lemma AutonomousRISLink.dist_txPos_ruPos (p : Fin L.mx) (l : Fin L.my) :
    dist L.txPos (L.ruPos r1h p l) = L.txElementDist r1h p l := by
  rw [PiLp.dist_eq_of_L2, AutonomousRISLink.txPos_def, AutonomousRISLink.ruPos_def,
    AutonomousRISLink.txElementDist_def]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1; ring

/-- Euclidean distance in $\mathbb{R}^3$ between `ruPos r1h p l` and `rxPos` equals
`rxElementDist r1h p l`. -/
lemma AutonomousRISLink.dist_ruPos_rxPos (p : Fin L.mx) (l : Fin L.my) :
    dist (L.ruPos r1h p l) L.rxPos = L.rxElementDist r1h p l := by
  rw [PiLp.dist_eq_of_L2, AutonomousRISLink.ruPos_def, AutonomousRISLink.rxPos_def,
    AutonomousRISLink.rxElementDist_def]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1; ring

/-- The incidence angle satisfies $0 \le \theta_i(r_{1,h})$. -/
lemma AutonomousRISLink.incidenceAngle_nonneg : 0 ≤ L.incidenceAngle r1h := by
  rw [AutonomousRISLink.incidenceAngle_def, Real.arctan_nonneg]
  have hy := L.risPerpDist_pos
  positivity

/-- The incidence angle satisfies $\theta_i(r_{1,h}) < \pi / 2$. -/
lemma AutonomousRISLink.incidenceAngle_lt_pi_div_two : L.incidenceAngle r1h < Real.pi / 2 := by
  rw [AutonomousRISLink.incidenceAngle_def]
  exact Real.arctan_lt_pi_div_two _

/-- The departure angle satisfies $0 \le \theta_r(r_{1,h})$. -/
lemma AutonomousRISLink.departureAngle_nonneg : 0 ≤ L.departureAngle r1h := by
  rw [AutonomousRISLink.departureAngle_def, Real.arctan_nonneg]
  have hy := L.risPerpDist_pos
  positivity

/-- The departure angle satisfies $\theta_r(r_{1,h}) < \pi / 2$. -/
lemma AutonomousRISLink.departureAngle_lt_pi_div_two : L.departureAngle r1h < Real.pi / 2 := by
  rw [AutonomousRISLink.departureAngle_def]
  exact Real.arctan_lt_pi_div_two _

private lemma cos_arctan_sqrt_div {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) :
    Real.cos (Real.arctan (√u / y)) = y / √(u + y ^ 2) := by
  rw [Real.cos_arctan]
  have h1 : 1 + (√u / y) ^ 2 = (u + y ^ 2) / y ^ 2 := by
    rw [div_pow, Real.sq_sqrt hu, one_add_div (sq_pos_of_pos hy).ne', add_comm (y ^ 2) u]
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le, one_div_div]

/-- Closed form $\cos(\theta_i(r_{1,h})) = y_s / r_1(r_{1,h})$. -/
lemma AutonomousRISLink.cos_incidenceAngle_eq :
    Real.cos (L.incidenceAngle r1h) = L.risPerpDist / L.txCenterDist r1h := by
  rw [AutonomousRISLink.incidenceAngle_def, AutonomousRISLink.txCenterDist_def,
    cos_arctan_sqrt_div (by positivity) L.risPerpDist_pos]
  congr 2; ring

/-- Positivity of $\cos(\theta_i(r_{1,h}))$. -/
@[simp]
lemma AutonomousRISLink.cos_incidenceAngle_pos : 0 < Real.cos (L.incidenceAngle r1h) := by
  rw [L.cos_incidenceAngle_eq]
  exact div_pos L.risPerpDist_pos (L.txCenterDist_pos r1h)

/-- Closed form $\cos(\theta_r(r_{1,h})) = y_s / r_2(r_{1,h})$. -/
lemma AutonomousRISLink.cos_departureAngle_eq :
    Real.cos (L.departureAngle r1h) = L.risPerpDist / L.rxCenterDist r1h := by
  rw [AutonomousRISLink.departureAngle_def, AutonomousRISLink.rxCenterDist_def,
    cos_arctan_sqrt_div (by positivity) L.risPerpDist_pos]
  congr 2; ring

/-- Positivity of $\cos(\theta_r(r_{1,h}))$. -/
@[simp]
lemma AutonomousRISLink.cos_departureAngle_pos : 0 < Real.cos (L.departureAngle r1h) := by
  rw [L.cos_departureAngle_eq]
  exact div_pos L.risPerpDist_pos (L.rxCenterDist_pos r1h)

/-- Three-dimensional Euclidean inner-product characterization of $\cos(\theta_i(r_{1,h}))$ with
respect to `risNormal`. -/
lemma AutonomousRISLink.cos_incidenceAngle_eq_inner :
    Real.cos (L.incidenceAngle r1h) =
      inner ℝ (L.txPos - L.risCenter r1h) risNormal /
        (‖L.txPos - L.risCenter r1h‖ * ‖risNormal‖) := by
  rw [L.cos_incidenceAngle_eq, norm_risNormal, mul_one, ← dist_eq_norm, L.dist_txPos_risCenter]
  congr 1
  rw [PiLp.inner_apply, AutonomousRISLink.txPos_def, AutonomousRISLink.risCenter_def, risNormal_def]
  simp [Fin.sum_univ_three]

/-- Three-dimensional Euclidean inner-product characterization of $\cos(\theta_r(r_{1,h}))$ with
respect to `risNormal`. -/
lemma AutonomousRISLink.cos_departureAngle_eq_inner :
    Real.cos (L.departureAngle r1h) =
      inner ℝ (L.rxPos - L.risCenter r1h) risNormal /
        (‖L.rxPos - L.risCenter r1h‖ * ‖risNormal‖) := by
  rw [L.cos_departureAngle_eq, norm_risNormal, mul_one, ← dist_eq_norm, dist_comm,
    L.dist_risCenter_rxPos]
  congr 1
  rw [PiLp.inner_apply, AutonomousRISLink.rxPos_def, AutonomousRISLink.risCenter_def, risNormal_def]
  simp [Fin.sum_univ_three]

end Geometry

/-! ### 2. Antenna Gains, Thermal Noise, and RIS Power Consumption -/

section PowerAndNoise

/-- Positivity of parabolic dish antenna gain for positive efficiency, diameter, and wavelength. -/
lemma parabolicMaxGain_pos {eff diam wavelength : ℝ}
    (heff : 0 < eff) (hdiam : 0 < diam) (hlam : 0 < wavelength) :
    0 < parabolicMaxGain eff diam wavelength := by
  rw [parabolicMaxGain_def]
  positivity

/-- Positivity of $G_t^{\max}$. -/
@[simp]
lemma AutonomousRISLink.txMaxGain_pos (L : AutonomousRISLink) : 0 < L.txMaxGain := by
  rw [AutonomousRISLink.txMaxGain_def]
  exact parabolicMaxGain_pos L.txEff_pos L.txDiam_pos L.wavelength_pos

/-- Positivity of $G_r^{\max}$. -/
@[simp]
lemma AutonomousRISLink.rxMaxGain_pos (L : AutonomousRISLink) : 0 < L.rxMaxGain := by
  rw [AutonomousRISLink.rxMaxGain_def]
  exact parabolicMaxGain_pos L.rxEff_pos L.rxDiam_pos L.wavelength_pos

/-- Positivity of $G_s(\theta)$ on $[0, \pi / 2)$. -/
lemma ruGainPattern_pos_of_mem_Ico {theta : ℝ} (h0 : 0 ≤ theta) (h1 : theta < Real.pi / 2) :
    0 < ruGainPattern theta := by
  rw [ruGainPattern_def]
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩)

/-- Positivity of linear noise power $\sigma^2$. -/
@[simp]
lemma AutonomousRISLink.noisePowerWatts_pos (L : AutonomousRISLink) : 0 < L.noisePowerWatts := by
  rw [AutonomousRISLink.noisePowerWatts_def, Papers.arxiv_2105_00163.noisePowerWatts_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Linear factorization $\sigma^2 = 10^{-20.4} W \cdot 10^{\mathcal{F}_{\mathrm{dB}}/10}$ for
$W > 0$. -/
lemma AutonomousRISLink.noisePowerWatts_eq (L : AutonomousRISLink) :
    L.noisePowerWatts =
      (10 : ℝ) ^ ((-204 : ℝ) / 10) * L.bandwidth * (10 : ℝ) ^ (L.noiseFigureDb / 10) := by
  rw [AutonomousRISLink.noisePowerWatts_def, Papers.arxiv_2105_00163.noisePowerWatts_def,
    noisePowerDbm_def]
  have hexp :
      ((-174 + 10 * Real.logb 10 L.bandwidth + L.noiseFigureDb - 30) / 10 : ℝ) =
        (-204 : ℝ) / 10 + Real.logb 10 L.bandwidth + L.noiseFigureDb / 10 := by
    ring
  rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) L.bandwidth_pos]

/-- Positivity of total element count $M_s$. -/
@[simp]
lemma AutonomousRISLink.totalElements_pos (L : AutonomousRISLink) : 0 < L.totalElements := by
  rw [AutonomousRISLink.totalElements_def]
  exact Nat.mul_pos L.mx_pos L.my_pos

/-- Nonnegativity of $P_c$. -/
@[simp]
lemma AutonomousRISLink.chipPower_nonneg (L : AutonomousRISLink) : 0 ≤ L.chipPower := by
  rw [AutonomousRISLink.chipPower_def]
  have h1 := L.staticChipPower_nonneg
  have h2 := L.reconfigDuty_nonneg
  have h3 := L.dynamicChipPower_nonneg
  positivity

/-- Nonnegativity of $P_{\mathrm{RIS}}$. -/
@[simp]
lemma AutonomousRISLink.risPower_nonneg (L : AutonomousRISLink) : 0 ≤ L.risPower := by
  rw [AutonomousRISLink.risPower_def]
  have h1 := L.chipPower_nonneg
  have h2 := L.rectifierPower_nonneg
  positivity

end PowerAndNoise

/-! ### 3. Energy Harvesting, Array Factor, and End-to-End SNR Identities -/

section HarvestingAndSnr

variable (L : AutonomousRISLink) (r1h : ℝ)

/-- Positivity of incident RF power per RU. -/
@[simp]
lemma AutonomousRISLink.incidentRuPower_pos : 0 < L.incidentRuPower r1h := by
  rw [AutonomousRISLink.incidentRuPower_def]
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hGs := ruGainPattern_pos_of_mem_Ico (L.incidenceAngle_nonneg r1h)
    (L.incidenceAngle_lt_pi_div_two r1h)
  have hr1 := L.txCenterDist_pos r1h
  positivity

/-- Positivity of $H(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.perRuHarvestedCoeff_pos : 0 < L.perRuHarvestedCoeff r1h := by
  rw [AutonomousRISLink.perRuHarvestedCoeff_def]
  have hec := L.convEff_pos
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hcos := L.cos_incidenceAngle_pos r1h
  have hy := L.risPerpDist_pos
  positivity

/-- Identity $H(r_{1,h}) = \epsilon_{\mathrm{conv}} P_{i_{p,l}}$. -/
lemma AutonomousRISLink.perRuHarvestedCoeff_eq :
    L.perRuHarvestedCoeff r1h = L.convEff * L.incidentRuPower r1h := by
  rw [AutonomousRISLink.perRuHarvestedCoeff_def, AutonomousRISLink.incidentRuPower_def,
    ruGainPattern_def, L.txCenterDist_sq]
  ring

/-- Positivity of maximum harvestable power $M_s H(r_{1,h})$. -/
@[simp]
lemma AutonomousRISLink.maxHarvestedPower_pos : 0 < L.maxHarvestedPower r1h := by
  rw [AutonomousRISLink.maxHarvestedPower_def]
  have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
  exact mul_pos hMs (L.perRuHarvestedCoeff_pos r1h)

/-- Closed-form expression for maximum harvestable power in terms of $(r_{1,h}, y_s, h_s - h_t)$. -/
lemma AutonomousRISLink.maxHarvestedPower_eq :
    L.maxHarvestedPower r1h =
      4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 * L.txPower *
        L.txMaxGain * L.risPerpDist /
        (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [AutonomousRISLink.maxHarvestedPower_def, AutonomousRISLink.perRuHarvestedCoeff_def,
    L.cos_incidenceAngle_eq, L.txCenterDist_def]
  set d : ℝ := r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2
  have hd : 0 < d := by have hy := L.risPerpDist_pos; positivity
  have hrpow : d ^ (3 / 2 : ℝ) = d * √d := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hd, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp

/-- Expanded harvested power formula matching Equation
``. -/
lemma AutonomousRISLink.harvestedPower_eq_expanded (amp : Fin L.mx → Fin L.my → ℝ) :
    L.harvestedPower r1h amp =
      L.perRuHarvestedCoeff r1h * ∑ p : Fin L.mx, ∑ l : Fin L.my, (1 - amp p l ^ 2) := by
  rw [AutonomousRISLink.harvestedPower_def, L.perRuHarvestedCoeff_eq]
  simp_rw [AutonomousRISLink.absorbedRuPower_def, ← Finset.sum_mul]
  ring

/-- Harvested power expressed in terms of $\sum_{p,l} A_{p,l}^2$. -/
lemma AutonomousRISLink.harvestedPower_eq_sum_sq (amp : Fin L.mx → Fin L.my → ℝ) :
    L.harvestedPower r1h amp =
      L.perRuHarvestedCoeff r1h *
        ((L.totalElements : ℝ) - ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2) := by
  rw [L.harvestedPower_eq_expanded]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, AutonomousRISLink.totalElements_def, Nat.cast_mul]

/-- Harvested power for a uniform RU amplitude $a \in \mathbb{R}$. -/
lemma AutonomousRISLink.harvestedPower_const (a : ℝ) :
    L.harvestedPower r1h (fun _ _ ↦ a) = L.maxHarvestedPower r1h * (1 - a ^ 2) := by
  rw [L.harvestedPower_eq_expanded, AutonomousRISLink.maxHarvestedPower_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    AutonomousRISLink.totalElements_def, Nat.cast_mul]
  ring

/-- Strictly positive harvested power whenever $A_{p,l} \in (0, 1)$. -/
lemma AutonomousRISLink.harvestedPower_pos_of_mem_Ioo {amp : Fin L.mx → Fin L.my → ℝ}
    (hamp : ∀ p l, 0 < amp p l ∧ amp p l < 1) :
    0 < L.harvestedPower r1h amp := by
  rw [L.harvestedPower_eq_expanded]
  apply mul_pos (L.perRuHarvestedCoeff_pos r1h)
  have hp0 : Fin.mk 0 L.mx_pos ∈ (Finset.univ : Finset (Fin L.mx)) := Finset.mem_univ _
  have hl0 : Fin.mk 0 L.my_pos ∈ (Finset.univ : Finset (Fin L.my)) := Finset.mem_univ _
  refine Finset.sum_pos' (fun p _ ↦ Finset.sum_nonneg fun l _ ↦ ?_) ⟨⟨0, L.mx_pos⟩, hp0, ?_⟩
  · have h0 := (hamp p l).1
    have h1 := (hamp p l).2
    nlinarith
  · refine Finset.sum_pos' (fun l _ ↦ ?_) ⟨⟨0, L.my_pos⟩, hl0, ?_⟩
    · have h0 := (hamp ⟨0, L.mx_pos⟩ l).1
      have h1 := (hamp ⟨0, L.mx_pos⟩ l).2
      nlinarith
    · have h0 := (hamp ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩).1
      have h1 := (hamp ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩).2
      nlinarith

/-- Strict upper bound $P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}) < M_s H(r_{1,h})$ whenever
$A_{p,l} \in (0, 1)$. -/
lemma AutonomousRISLink.harvestedPower_lt_maxHarvestedPower_of_mem_Ioo
    {amp : Fin L.mx → Fin L.my → ℝ} (hamp : ∀ p l, 0 < amp p l ∧ amp p l < 1) :
    L.harvestedPower r1h amp < L.maxHarvestedPower r1h := by
  rw [L.harvestedPower_eq_sum_sq, AutonomousRISLink.maxHarvestedPower_def]
  have hH := L.perRuHarvestedCoeff_pos r1h
  have hp0 : Fin.mk 0 L.mx_pos ∈ (Finset.univ : Finset (Fin L.mx)) := Finset.mem_univ _
  have hl0 : Fin.mk 0 L.my_pos ∈ (Finset.univ : Finset (Fin L.my)) := Finset.mem_univ _
  have hsum_pos : 0 < ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 := by
    refine Finset.sum_pos' (fun p _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
      ⟨⟨0, L.mx_pos⟩, hp0, Finset.sum_pos' (fun l _ ↦ sq_nonneg _)
        ⟨⟨0, L.my_pos⟩, hl0, sq_pos_of_pos (hamp ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩).1⟩⟩
  nlinarith

/-- Triangle inequality bound on the RIS complex array factor for nonnegative amplitudes. -/
lemma AutonomousRISLink.norm_arrayFactor_le
    {amp : Fin L.mx → Fin L.my → ℝ} (hamp : ∀ p l, 0 ≤ amp p l)
    (phase : Fin L.mx → Fin L.my → ℝ) :
    ‖L.arrayFactor r1h amp phase‖ ≤ ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l := by
  rw [AutonomousRISLink.arrayFactor_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hexp :
      ‖Complex.exp
          (-((phase p l +
              2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) / L.wavelength :
              ℝ) : ℂ) *
            Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, mul_one, Complex.norm_of_nonneg (hamp p l)]

/-- Co-phasing equality for the RIS array factor when
$\varphi_{p,l} = -\frac{2\pi}{\lambda}(r_{1_{p,l}} + r_{2_{p,l}})$. -/
lemma AutonomousRISLink.norm_arrayFactor_cophased
    {amp : Fin L.mx → Fin L.my → ℝ} (hamp : ∀ p l, 0 ≤ amp p l) :
    ‖L.arrayFactor r1h amp
        (fun p l ↦ -(2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) /
          L.wavelength))‖ =
      ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l := by
  rw [AutonomousRISLink.arrayFactor_def]
  have hsum :
      (∑ p : Fin L.mx, ∑ l : Fin L.my,
        (amp p l : ℂ) *
          Complex.exp
            (-((-(2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) /
                L.wavelength) +
                2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) /
                  L.wavelength : ℝ) : ℂ) *
              Complex.I)) =
        ((∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum]
  rw [hsum]
  exact Complex.norm_of_nonneg
    (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun l _ ↦ hamp p l)

/-- Expanded end-to-end SNR matching Equation ``. -/
lemma AutonomousRISLink.snr_eq_expanded (amp phase : Fin L.mx → Fin L.my → ℝ) :
    L.snr r1h amp phase =
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts)) *
        ‖L.arrayFactor r1h amp phase‖ ^ 2 := by
  rw [AutonomousRISLink.snr_def, ruGainPattern_def, ruGainPattern_def,
    L.txCenterDist_sq, L.rxCenterDist_sq]
  ring

end HarvestingAndSnr

end Papers.arxiv_2105_00163
