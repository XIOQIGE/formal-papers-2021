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

public import Papers.arxiv_2105_00163.Optimization

/-!
# Parametric Monotonicity wrt RIS Power Consumption and Perpendicular Distance

This module establishes parametric monotonicity properties of the autonomous wireless-powered
RIS link model in `Papers.arxiv_2105_00163` (`arXiv:2105.00163v1`, Section V):

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink.maxHarvestedPower_lt_of_risPerpDist_lt`: strict
  decrease of maximum harvestable power $M_s H(r_{1,h})$ as the perpendicular RIS offset $y_s$
  increases under $r_{1,h}^2 + (h_s - h_t)^2 \le 2 y_{s,1}^2$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.reducedSnrFactor_lt_of_risPower_lt`: strict
  decrease of the reduced SNR placement objective $G(r_{1,h})$ as total RIS circuit power
  $P_{\mathrm{RIS}}$ increases.
- `Papers.arxiv_2105_00163.AutonomousRISLink.max_snr_lt_of_risPower_lt`: strict decrease of the
  optimal end-to-end SNR $\rho_s^*$ as $P_{\mathrm{RIS}}$ increases.
- `Papers.arxiv_2105_00163.AutonomousRISLink.optAmp_lt_of_risPower_lt`: strict decrease of the
  optimal RU reflection amplitude $A_{p,l}^*(r_{1,h})$ as $P_{\mathrm{RIS}}$ increases.
- `Papers.arxiv_2105_00163.AutonomousRISLink.optimal_placement_le_of_risPower_lt`: inward shift
  of optimal horizontal placement $r_{1,h}^*$ toward the transmitter ($r_{1,h}^{*(2)} \le
  r_{1,h}^{*(1)}$) as $P_{\mathrm{RIS}}$ increases.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section V (`maxHarvestedPower_lt_of_risPerpDist_lt`, `reducedSnrFactor_lt_of_risPower_lt`,
  `max_snr_lt_of_risPower_lt`, `optAmp_lt_of_risPower_lt`, `optimal_placement_le_of_risPower_lt`,
  corresponding to Fig. ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00163

section Monotonicity

private lemma rpow_three_halves_sq_prop {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma div_add_sq_rpow_three_halves_lt {a y1 y2 : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * y1 ^ 2)
    (hy1 : 0 < y1) (hy12 : y1 < y2) :
    y2 / (a + y2 ^ 2) ^ (3 / 2 : ℝ) < y1 / (a + y1 ^ 2) ^ (3 / 2 : ℝ) := by
  have hy2 : 0 < y2 := hy1.trans hy12
  have hd1 : 0 < a + y1 ^ 2 := by positivity
  have hd2 : 0 < a + y2 ^ 2 := by positivity
  have hsq1 : (y2 / (a + y2 ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = y2 ^ 2 / (a + y2 ^ 2) ^ 3 := by
    rw [div_pow, rpow_three_halves_sq_prop hd2.le]
  have hsq2 : (y1 / (a + y1 ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = y1 ^ 2 / (a + y1 ^ 2) ^ 3 := by
    rw [div_pow, rpow_three_halves_sq_prop hd1.le]
  have hpoly : y2 ^ 2 * (a + y1 ^ 2) ^ 3 < y1 ^ 2 * (a + y2 ^ 2) ^ 3 := by
    have hdiff :
        y1 ^ 2 * (a + y2 ^ 2) ^ 3 - y2 ^ 2 * (a + y1 ^ 2) ^ 3 =
          (y2 ^ 2 - y1 ^ 2) *
            (y1 ^ 2 * y2 ^ 2 * (y1 ^ 2 + y2 ^ 2) + 3 * a * y1 ^ 2 * y2 ^ 2 - a ^ 3) := by
      ring
    have hy2_sq : y1 ^ 2 < y2 ^ 2 := sq_lt_sq' (by linarith) hy12
    have hterm1 : 2 * y1 ^ 6 < y1 ^ 2 * y2 ^ 2 * (y1 ^ 2 + y2 ^ 2) := by
      have hprod : y1 ^ 4 < y1 ^ 2 * y2 ^ 2 := by nlinarith [sq_pos_of_pos hy1]
      have hsum : 2 * y1 ^ 2 < y1 ^ 2 + y2 ^ 2 := by linarith
      nlinarith [sq_pos_of_pos hy1]
    have hterm2 : 3 * a * y1 ^ 4 ≤ 3 * a * y1 ^ 2 * y2 ^ 2 := by
      nlinarith [sq_pos_of_pos hy1]
    have hcubic : 0 ≤ 2 * y1 ^ 6 + 3 * a * y1 ^ 4 - a ^ 3 := by
      have hfac :
          2 * y1 ^ 6 + 3 * a * y1 ^ 4 - a ^ 3 =
            (2 * y1 ^ 2 - a) * (y1 ^ 4 + 2 * a * y1 ^ 2 + a ^ 2) := by
        ring
      rw [hfac]
      have hp1 : 0 ≤ 2 * y1 ^ 2 - a := by linarith
      have hp2 : 0 ≤ y1 ^ 4 + 2 * a * y1 ^ 2 + a ^ 2 := by positivity
      exact mul_nonneg hp1 hp2
    have hpos_inner :
        0 < y1 ^ 2 * y2 ^ 2 * (y1 ^ 2 + y2 ^ 2) + 3 * a * y1 ^ 2 * y2 ^ 2 - a ^ 3 := by
      linarith
    have hpos_prod :
        0 <
          (y2 ^ 2 - y1 ^ 2) *
            (y1 ^ 2 * y2 ^ 2 * (y1 ^ 2 + y2 ^ 2) + 3 * a * y1 ^ 2 * y2 ^ 2 - a ^ 3) :=
      mul_pos (by linarith) hpos_inner
    linarith
  have hdiv_lt : y2 ^ 2 / (a + y2 ^ 2) ^ 3 < y1 ^ 2 / (a + y1 ^ 2) ^ 3 := by
    rw [div_lt_div_iff₀ (pow_pos hd2 3) (pow_pos hd1 3)]
    exact hpoly
  rw [← hsq1, ← hsq2] at hdiv_lt
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hdiv_lt

/-- **Monotonicity of Maximum Harvestable Power wrt Perpendicular Distance $y_s$ (Section V)**:
For fixed RF/geometric parameters with $r_{1,h}^2 + (h_s - h_t)^2 \le 2 y_{s,1}^2$ (in particular,
at $r_{1,h} = 0$ whenever $|h_s - h_t| \le \sqrt{2} y_{s,1}$), increasing $y_s$ strictly reduces
maximum harvestable power $M_s H(r_{1,h})$. -/
theorem AutonomousRISLink.maxHarvestedPower_lt_of_risPerpDist_lt
    (L1 L2 : AutonomousRISLink)
    (hMs : L1.totalElements = L2.totalElements)
    (hconv : L1.convEff = L2.convEff)
    (hlam : L1.wavelength = L2.wavelength)
    (hPt : L1.txPower = L2.txPower)
    (hGt : L1.txMaxGain = L2.txMaxGain)
    (hht : L1.risHeight - L1.txHeight = L2.risHeight - L2.txHeight)
    (hy_lt : L1.risPerpDist < L2.risPerpDist)
    {r1h : ℝ} (hgeom : r1h ^ 2 + (L1.risHeight - L1.txHeight) ^ 2 ≤ 2 * L1.risPerpDist ^ 2) :
    L2.maxHarvestedPower r1h < L1.maxHarvestedPower r1h := by
  rw [L1.maxHarvestedPower_eq, L2.maxHarvestedPower_eq]
  have hMs1 : (0 : ℝ) < L1.totalElements := Nat.cast_pos.mpr L1.totalElements_pos
  have hec1 := L1.convEff_pos
  have hlam1 := L1.wavelength_pos
  have hpi := Real.pi_pos
  have hPt1 := L1.txPower_pos
  have hGt1 := L1.txMaxGain_pos
  have hpref_pos :
      0 <
        4 * (L1.totalElements : ℝ) * L1.convEff * (L1.wavelength / (4 * Real.pi)) ^ 2 *
          L1.txPower * L1.txMaxGain := by
    positivity
  have hbase2 :
      r1h ^ 2 + L2.risPerpDist ^ 2 + (L2.risHeight - L2.txHeight) ^ 2 =
        (r1h ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) + L2.risPerpDist ^ 2 := by
    rw [hht]
    ring
  have h2_eq :
      4 * (L2.totalElements : ℝ) * L2.convEff * (L2.wavelength / (4 * Real.pi)) ^ 2 *
          L2.txPower * L2.txMaxGain * L2.risPerpDist /
        (r1h ^ 2 + L2.risPerpDist ^ 2 + (L2.risHeight - L2.txHeight) ^ 2) ^ (3 / 2 : ℝ) =
      (4 * (L1.totalElements : ℝ) * L1.convEff * (L1.wavelength / (4 * Real.pi)) ^ 2 *
          L1.txPower * L1.txMaxGain) *
        (L2.risPerpDist /
          ((r1h ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) + L2.risPerpDist ^ 2) ^ (3 / 2 : ℝ)) := by
    rw [hbase2, hMs, hconv, hlam, hPt, hGt]
    ring
  have hbase1 :
      r1h ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2 =
        (r1h ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) + L1.risPerpDist ^ 2 := by
    ring
  have h1_eq :
      4 * (L1.totalElements : ℝ) * L1.convEff * (L1.wavelength / (4 * Real.pi)) ^ 2 *
          L1.txPower * L1.txMaxGain * L1.risPerpDist /
        (r1h ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) ^ (3 / 2 : ℝ) =
      (4 * (L1.totalElements : ℝ) * L1.convEff * (L1.wavelength / (4 * Real.pi)) ^ 2 *
          L1.txPower * L1.txMaxGain) *
        (L1.risPerpDist /
          ((r1h ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) + L1.risPerpDist ^ 2) ^ (3 / 2 : ℝ)) := by
    rw [hbase1]
    ring
  rw [h2_eq, h1_eq]
  exact mul_lt_mul_of_pos_left
    (div_add_sq_rpow_three_halves_lt (by positivity) hgeom L1.risPerpDist_pos hy_lt) hpref_pos

/-- **Monotonicity of Reduced Objective $G(r_{1,h})$ wrt RIS Power Consumption (Section V)**:
When two links share geometric, antenna, channel, and conversion parameters and
$P_{\mathrm{RIS}}^{(1)} < P_{\mathrm{RIS}}^{(2)}$, we have $G^{(2)}(r_{1,h}) < G^{(1)}(r_{1,h})$
for every $r_{1,h} \in \mathbb{R}$. -/
theorem AutonomousRISLink.reducedSnrFactor_lt_of_risPower_lt
    (L1 L2 : AutonomousRISLink)
    (hrh : L1.txRxHorizDist = L2.txRxHorizDist)
    (hys : L1.risPerpDist = L2.risPerpDist)
    (hht : L1.risHeight - L1.txHeight = L2.risHeight - L2.txHeight)
    (hhr : L1.risHeight - L1.rxHeight = L2.risHeight - L2.rxHeight)
    (hnoise : L1.noisePowerWatts = L2.noisePowerWatts)
    (hmax : ∀ r1h, L1.maxHarvestedPower r1h = L2.maxHarvestedPower r1h)
    (hris : L1.risPower < L2.risPower)
    (r1h : ℝ) :
    L2.reducedSnrFactor r1h < L1.reducedSnrFactor r1h := by
  have hci : L2.incidenceAngle r1h = L1.incidenceAngle r1h := by
    rw [AutonomousRISLink.incidenceAngle_def, AutonomousRISLink.incidenceAngle_def, hys, hht]
  have hcr : L2.departureAngle r1h = L1.departureAngle r1h := by
    rw [AutonomousRISLink.departureAngle_def, AutonomousRISLink.departureAngle_def, hrh, hys, hhr]
  have hpref_eq :
      Real.cos (L2.incidenceAngle r1h) * Real.cos (L2.departureAngle r1h) /
          ((r1h ^ 2 + L2.risPerpDist ^ 2 + (L2.risHeight - L2.txHeight) ^ 2) *
            ((L2.txRxHorizDist - r1h) ^ 2 + L2.risPerpDist ^ 2 + (L2.risHeight - L2.rxHeight) ^ 2) *
            L2.noisePowerWatts) =
        Real.cos (L1.incidenceAngle r1h) * Real.cos (L1.departureAngle r1h) /
          ((r1h ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) *
            ((L1.txRxHorizDist - r1h) ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.rxHeight) ^ 2) *
            L1.noisePowerWatts) := by
    rw [hci, hcr, hrh, hys, hht, hhr, hnoise]
  have hpref_pos :
      0 <
        Real.cos (L1.incidenceAngle r1h) * Real.cos (L1.departureAngle r1h) /
          ((r1h ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) *
            ((L1.txRxHorizDist - r1h) ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.rxHeight) ^ 2) *
            L1.noisePowerWatts) := by
    have hci1 := L1.cos_incidenceAngle_pos r1h
    have hcr1 := L1.cos_departureAngle_pos r1h
    have hy1 := L1.risPerpDist_pos
    have hn1 := L1.noisePowerWatts_pos
    positivity
  have hsub_lt :
      1 - L2.risPower / L2.maxHarvestedPower r1h <
        1 - L1.risPower / L1.maxHarvestedPower r1h := by
    rw [← hmax r1h]
    have hdiv := div_lt_div_of_pos_right hris (L1.maxHarvestedPower_pos r1h)
    linarith
  rw [L2.reducedSnrFactor_eq, L1.reducedSnrFactor_eq, hpref_eq]
  exact mul_lt_mul_of_pos_left hsub_lt hpref_pos

private lemma snr_optConfig_eq_of_le (L : AutonomousRISLink) {r1h : ℝ}
    (hle : L.risPower ≤ L.maxHarvestedPower r1h) :
    L.snr r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h) =
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (L.totalElements : ℝ) ^ 2 * L.reducedSnrFactor r1h := by
  have hamp_nonneg : ∀ (p : Fin L.mx) (l : Fin L.my), 0 ≤ L.optAmp r1h := fun _ _ ↦ by
    rw [L.optAmp_eq_sqrt]
    exact Real.sqrt_nonneg _
  have hnorm :
      ‖L.arrayFactor r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h)‖ =
        (L.totalElements : ℝ) * L.optAmp r1h := by
    have hphase :
        L.optPhase r1h =
          fun p l ↦ -(2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) /
            L.wavelength) :=
      funext fun p ↦ funext fun l ↦ L.optPhase_def r1h p l
    have hcoph :
        ‖L.arrayFactor r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h)‖ =
          ∑ _p : Fin L.mx, ∑ _l : Fin L.my, L.optAmp r1h := by
      rw [hphase]
      exact L.norm_arrayFactor_cophased r1h hamp_nonneg
    rw [hcoph]
    simp [AutonomousRISLink.totalElements_def, mul_assoc]
  have hsq : L.optAmp r1h ^ 2 = 1 - L.risPower / L.maxHarvestedPower r1h := by
    rw [L.optAmp_eq_sqrt, Real.sq_sqrt]
    have hdiv_le : L.risPower / L.maxHarvestedPower r1h ≤ 1 :=
      (div_le_one (L.maxHarvestedPower_pos r1h)).mpr hle
    linarith
  rw [L.snr_eq_expanded, hnorm, mul_pow, hsq, L.reducedSnrFactor_eq]
  ring

/-- **Monotonicity of Optimal SNR $\rho_s^*$ wrt $P_c$ / $P_{\mathrm{RIS}}$ (Section V)**:
When two links share geometric, antenna, channel, and conversion parameters and
$P_{\mathrm{RIS}}^{(1)} < P_{\mathrm{RIS}}^{(2)}$, the optimal SNR under $L_2$ is strictly lower
than the optimal SNR under $L_1$. -/
theorem AutonomousRISLink.max_snr_lt_of_risPower_lt
    (L1 L2 : AutonomousRISLink)
    (hrh : L1.txRxHorizDist = L2.txRxHorizDist)
    (hys : L1.risPerpDist = L2.risPerpDist)
    (hht : L1.risHeight - L1.txHeight = L2.risHeight - L2.txHeight)
    (hhr : L1.risHeight - L1.rxHeight = L2.risHeight - L2.rxHeight)
    (hlam : L1.wavelength = L2.wavelength)
    (hPt : L1.txPower = L2.txPower)
    (hGt : L1.txMaxGain = L2.txMaxGain)
    (hGr : L1.rxMaxGain = L2.rxMaxGain)
    (hnoise : L1.noisePowerWatts = L2.noisePowerWatts)
    (hMs : L1.totalElements = L2.totalElements)
    (hmax : ∀ r1h, L1.maxHarvestedPower r1h = L2.maxHarvestedPower r1h)
    (hris : L1.risPower < L2.risPower)
    (S : Set ℝ) {r1hStar1 r1hStar2 : ℝ}
    (hr2S : r1hStar2 ∈ S)
    (hFeas2 : L2.IsFeasiblePlacement r1hStar2)
    (hMax1 : IsMaxOn L1.reducedSnrFactor S r1hStar1) :
    L2.snr r1hStar2 (fun _ _ ↦ L2.optAmp r1hStar2) (L2.optPhase r1hStar2) <
      L1.snr r1hStar1 (fun _ _ ↦ L1.optAmp r1hStar1) (L1.optPhase r1hStar1) := by
  have hlt_r2 : L2.reducedSnrFactor r1hStar2 < L1.reducedSnrFactor r1hStar2 :=
    L1.reducedSnrFactor_lt_of_risPower_lt L2 hrh hys hht hhr hnoise hmax hris r1hStar2
  have hle_r1 : L1.reducedSnrFactor r1hStar2 ≤ L1.reducedSnrFactor r1hStar1 := hMax1 hr2S
  have hFeas2' : 0 < L2.risPower ∧ L2.risPower < L2.maxHarvestedPower r1hStar2 :=
    (L2.isFeasiblePlacement_iff r1hStar2).mp hFeas2
  have h2_pos : 0 < L2.reducedSnrFactor r1hStar2 :=
    (L2.reducedSnrFactor_pos_iff hFeas2'.1).mpr hFeas2
  have h1_pos : 0 < L1.reducedSnrFactor r1hStar1 := h2_pos.trans (hlt_r2.trans_le hle_r1)
  have hle1 : L1.risPower ≤ L1.maxHarvestedPower r1hStar1 := by
    rw [L1.reducedSnrFactor_eq] at h1_pos
    have hci1 := L1.cos_incidenceAngle_pos r1hStar1
    have hcr1 := L1.cos_departureAngle_pos r1hStar1
    have hy1 := L1.risPerpDist_pos
    have hn1 := L1.noisePowerWatts_pos
    have hpref1 :
        0 <
          Real.cos (L1.incidenceAngle r1hStar1) * Real.cos (L1.departureAngle r1hStar1) /
            ((r1hStar1 ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2) *
              ((L1.txRxHorizDist - r1hStar1) ^ 2 + L1.risPerpDist ^ 2 +
                (L1.risHeight - L1.rxHeight) ^ 2) *
              L1.noisePowerWatts) := by
      positivity
    have hsub1 : 0 < 1 - L1.risPower / L1.maxHarvestedPower r1hStar1 :=
      (mul_pos_iff_of_pos_left hpref1).mp h1_pos
    exact ((div_le_one (L1.maxHarvestedPower_pos r1hStar1)).mp (by linarith))
  rw [L2.snr_optConfig_eq hFeas2, snr_optConfig_eq_of_le L1 hle1]
  have hScale_eq :
      16 * L2.txPower * L2.txMaxGain * L2.rxMaxGain * (L2.wavelength / (4 * Real.pi)) ^ 4 *
          (L2.totalElements : ℝ) ^ 2 =
        16 * L1.txPower * L1.txMaxGain * L1.rxMaxGain * (L1.wavelength / (4 * Real.pi)) ^ 4 *
          (L1.totalElements : ℝ) ^ 2 := by
    rw [hPt, hGt, hGr, hlam, hMs]
  have hScale_pos :
      0 <
        16 * L1.txPower * L1.txMaxGain * L1.rxMaxGain * (L1.wavelength / (4 * Real.pi)) ^ 4 *
          (L1.totalElements : ℝ) ^ 2 := by
    have hPt1 := L1.txPower_pos
    have hGt1 := L1.txMaxGain_pos
    have hGr1 := L1.rxMaxGain_pos
    have hlam1 := L1.wavelength_pos
    have hpi := Real.pi_pos
    have hMs1 : (0 : ℝ) < L1.totalElements := Nat.cast_pos.mpr L1.totalElements_pos
    positivity
  rw [hScale_eq]
  exact mul_lt_mul_of_pos_left (hlt_r2.trans_le hle_r1) hScale_pos

/-- **Monotonicity of Optimal Amplitude $A_{p,l}^*$ wrt $P_c$ / $P_{\mathrm{RIS}}$ (Section V)**:
At any placement $r_{1,h}$ feasible for $L_2$, increasing $P_{\mathrm{RIS}}$ strictly decreases the
optimal reflection amplitude $A_{p,l}^*(r_{1,h})$ (more RF energy must be absorbed). -/
theorem AutonomousRISLink.optAmp_lt_of_risPower_lt
    (L1 L2 : AutonomousRISLink)
    (hmax : ∀ r1h, L1.maxHarvestedPower r1h = L2.maxHarvestedPower r1h)
    (hris : L1.risPower < L2.risPower)
    {r1h : ℝ} (hFeas2 : L2.IsFeasiblePlacement r1h) :
    L2.optAmp r1h < L1.optAmp r1h := by
  rw [L2.optAmp_eq_sqrt, L1.optAmp_eq_sqrt, ← hmax r1h]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · rw [AutonomousRISLink.isFeasiblePlacement_iff, ← hmax r1h] at hFeas2
    have hdiv : L2.risPower / L1.maxHarvestedPower r1h < 1 :=
      (div_lt_one (L1.maxHarvestedPower_pos r1h)).mpr hFeas2.2
    linarith
  · have hdiv := div_lt_div_of_pos_right hris (L1.maxHarvestedPower_pos r1h)
    linarith

/-- **Monotonicity of Optimal Placement $r_{1,h}^*$ wrt $P_c$ / $P_{\mathrm{RIS}}$ (Section V)**:
When two links share geometric, antenna, channel, and conversion parameters and
$P_{\mathrm{RIS}}^{(1)} < P_{\mathrm{RIS}}^{(2)}$, any maximizer $r_{1,h}^{*(2)} \le r_h$ of
$G^{(2)}$ on $S$ lies at least as close to TX as any maximizer $r_{1,h}^{*(1)} \in S$ of
$G^{(1)}$ ($r_{1,h}^{*(2)} \le r_{1,h}^{*(1)}$). -/
theorem AutonomousRISLink.optimal_placement_le_of_risPower_lt
    (L1 L2 : AutonomousRISLink)
    (hrh : L1.txRxHorizDist = L2.txRxHorizDist)
    (hys : L1.risPerpDist = L2.risPerpDist)
    (hht : L1.risHeight - L1.txHeight = L2.risHeight - L2.txHeight)
    (hhr : L1.risHeight - L1.rxHeight = L2.risHeight - L2.rxHeight)
    (hnoise : L1.noisePowerWatts = L2.noisePowerWatts)
    (hmax : ∀ r1h, L1.maxHarvestedPower r1h = L2.maxHarvestedPower r1h)
    (hris : L1.risPower < L2.risPower)
    (S : Set ℝ) {r1hStar1 r1hStar2 : ℝ}
    (hr1S : r1hStar1 ∈ S) (hr2S : r1hStar2 ∈ S)
    (hr2_le : r1hStar2 ≤ L1.txRxHorizDist)
    (hMax1 : IsMaxOn L1.reducedSnrFactor S r1hStar1)
    (hMax2 : IsMaxOn L2.reducedSnrFactor S r1hStar2) :
    r1hStar2 ≤ r1hStar1 := by
  by_contra! hlt
  set C : ℝ :=
    4 * (L1.totalElements : ℝ) * L1.convEff * (L1.wavelength / (4 * Real.pi)) ^ 2 *
      L1.txPower * L1.txMaxGain
  have hMs_pos : (0 : ℝ) < L1.totalElements := Nat.cast_pos.mpr L1.totalElements_pos
  have hec_pos := L1.convEff_pos
  have hlam_pos := L1.wavelength_pos
  have hpi_pos := Real.pi_pos
  have hPt_pos := L1.txPower_pos
  have hGt_pos := L1.txMaxGain_pos
  have hy_pos := L1.risPerpDist_pos
  have hn_pos := L1.noisePowerWatts_pos
  have hC_pos : 0 < C := by positivity
  have hdiff_eq :
      ∀ r : ℝ,
        L1.reducedSnrFactor r - L2.reducedSnrFactor r =
          ((L2.risPower - L1.risPower) * L1.risPerpDist / (C * L1.noisePowerWatts)) /
            ((L1.txRxHorizDist - r) ^ 2 + L1.risPerpDist ^ 2 +
              (L1.risHeight - L1.rxHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    intro r
    have hci : L2.incidenceAngle r = L1.incidenceAngle r := by
      rw [AutonomousRISLink.incidenceAngle_def, AutonomousRISLink.incidenceAngle_def, hys, hht]
    have hcr : L2.departureAngle r = L1.departureAngle r := by
      rw [AutonomousRISLink.departureAngle_def, AutonomousRISLink.departureAngle_def, hrh, hys, hhr]
    rw [L1.reducedSnrFactor_eq, L2.reducedSnrFactor_eq, ← hmax r, hci, hcr, ← hrh, ← hys,
      ← hht, ← hhr, ← hnoise, L1.maxHarvestedPower_def, L1.perRuHarvestedCoeff_def,
      L1.cos_departureAngle_eq, L1.rxCenterDist_def]
    set d1 : ℝ := r ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.txHeight) ^ 2
    set d2 : ℝ :=
      (L1.txRxHorizDist - r) ^ 2 + L1.risPerpDist ^ 2 + (L1.risHeight - L1.rxHeight) ^ 2
    have hd1_pos : 0 < d1 := by positivity
    have hd2_pos : 0 < d2 := by positivity
    have hcos_i : Real.cos (L1.incidenceAngle r) ≠ 0 := (L1.cos_incidenceAngle_pos r).ne'
    have hrpow : d2 ^ (3 / 2 : ℝ) = d2 * √d2 := by
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hd2_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow]
    dsimp [C]
    field_simp
    ring
  have h1_le : L1.reducedSnrFactor r1hStar2 ≤ L1.reducedSnrFactor r1hStar1 := hMax1 hr2S
  have h2_le : L2.reducedSnrFactor r1hStar1 ≤ L2.reducedSnrFactor r1hStar2 := hMax2 hr1S
  have hnum_pos :
      0 < (L2.risPower - L1.risPower) * L1.risPerpDist / (C * L1.noisePowerWatts) := by
    have hris_pos : 0 < L2.risPower - L1.risPower := sub_pos.mpr hris
    positivity
  have hsq_lt : (L1.txRxHorizDist - r1hStar2) ^ 2 < (L1.txRxHorizDist - r1hStar1) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  have hd2_pos :
      0 <
        ((L1.txRxHorizDist - r1hStar2) ^ 2 + L1.risPerpDist ^ 2 +
          (L1.risHeight - L1.rxHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    positivity
  have hd2_lt :
      ((L1.txRxHorizDist - r1hStar2) ^ 2 + L1.risPerpDist ^ 2 +
          (L1.risHeight - L1.rxHeight) ^ 2) ^ (3 / 2 : ℝ) <
        ((L1.txRxHorizDist - r1hStar1) ^ 2 + L1.risPerpDist ^ 2 +
          (L1.risHeight - L1.rxHeight) ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  have hdiv_lt := div_lt_div_of_pos_left hnum_pos hd2_pos hd2_lt
  rw [← hdiff_eq r1hStar1, ← hdiff_eq r1hStar2] at hdiv_lt
  linarith

end Monotonicity

end Papers.arxiv_2105_00163
