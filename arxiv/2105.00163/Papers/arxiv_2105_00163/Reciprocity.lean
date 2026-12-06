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
# TX–RX Role-Reversal Reciprocity, Harvesting Asymmetry, and Optimal Placement Bounds

This module formalizes TX–RX role-reversal reciprocity of the end-to-end SNR $\rho_s$,
energy-harvesting asymmetry under TX–RX role reversal, and the optimal horizontal placement bound
$0 \le r_{1,h}^* \le r_h / 2$ for equal TX/RX antenna heights (`arXiv:2105.00163v1`,
Sections IV.C and VI).

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink.swapTxRx`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.snr_swapTxRx`: TX–RX role-reversed link
  constructor (`r1h ↦ r_h - r1h` and reversed horizontal aperture indexing) and exact
  reciprocity of the end-to-end SNR $\rho_s$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.maxHarvestedPower_lt_of_abs_lt`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.maxHarvestedPower_swapTxRx_lt`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.not_exists_isFeasibleConfig_swapTxRx_of_lt`:
  strict monotonicity of $M_s H(r_{1,h})$ in $|r_{1,h}|$, strict reduction of harvestable power
  when TX and RX switch roles for $r_{1,h} < r_h / 2$, and infeasibility of the reversed link
  whenever the reversed maximum harvestable power does not exceed $P_{\mathrm{RIS}}$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.optimal_placement_mem_Icc_half_univ`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.optimal_placement_le_half_Icc`: proof that for
  equal TX/RX antenna heights ($h_t = h_r$) and $P_{\mathrm{RIS}} > 0$, every global maximizer
  $r_{1,h}^*$ of $G(r_{1,h})$ on $\mathbb{R}$ (when $P_{\mathrm{RIS}} < M_s H(0)$) or on
  $[0, r_h]$ satisfies $0 \le r_{1,h}^* \le r_h / 2$.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section IV.C (`optimal_placement_mem_Icc_half_univ`, `optimal_placement_le_half_Icc` for the
  reduced placement objective Eq. (17) in Proposition 1).
- Section VI (`swapTxRx`, `snr_swapTxRx`, `maxHarvestedPower_lt_of_abs_lt`,
  `maxHarvestedPower_swapTxRx_lt`, `not_exists_isFeasibleConfig_swapTxRx_of_lt`, formalizing the
  link reciprocity vs. energy-harvesting asymmetry analysis).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00163

/-! ### 1. TX–RX Role Reversal: SNR Reciprocity vs. Energy-Harvesting Asymmetry -/

section ReciprocityAndAsymmetry

/-- Role-reversed link obtained by interchanging TX and RX antenna parameters, heights, and
horizontal RU offsets ($d_p \mapsto -d_{M_x - 1 - p}$). -/
@[expose]
def AutonomousRISLink.swapTxRx (L : AutonomousRISLink) : AutonomousRISLink where
  mx := L.mx
  my := L.my
  dx := L.dx
  dy := L.dy
  ruOffsetX := fun p ↦ -L.ruOffsetX (Fin.rev p)
  ruOffsetZ := L.ruOffsetZ
  wavelength := L.wavelength
  txPower := L.txPower
  txEff := L.rxEff
  rxEff := L.txEff
  txDiam := L.rxDiam
  rxDiam := L.txDiam
  txRxHorizDist := L.txRxHorizDist
  risPerpDist := L.risPerpDist
  txHeight := L.rxHeight
  risHeight := L.risHeight
  rxHeight := L.txHeight
  bandwidth := L.bandwidth
  noiseFigureDb := L.noiseFigureDb
  convEff := L.convEff
  staticChipPower := L.staticChipPower
  dynamicChipPower := L.dynamicChipPower
  reconfigDuty := L.reconfigDuty
  numRectifiers := L.numRectifiers
  rectifierPower := L.rectifierPower
  mx_pos := L.mx_pos
  my_pos := L.my_pos
  dx_pos := L.dx_pos
  dy_pos := L.dy_pos
  wavelength_pos := L.wavelength_pos
  txPower_pos := L.txPower_pos
  txEff_pos := L.rxEff_pos
  txEff_le_one := L.rxEff_le_one
  rxEff_pos := L.txEff_pos
  rxEff_le_one := L.txEff_le_one
  txDiam_pos := L.rxDiam_pos
  rxDiam_pos := L.txDiam_pos
  txRxHorizDist_pos := L.txRxHorizDist_pos
  risPerpDist_pos := L.risPerpDist_pos
  bandwidth_pos := L.bandwidth_pos
  convEff_pos := L.convEff_pos
  convEff_lt_one := L.convEff_lt_one
  staticChipPower_nonneg := L.staticChipPower_nonneg
  dynamicChipPower_nonneg := L.dynamicChipPower_nonneg
  reconfigDuty_nonneg := L.reconfigDuty_nonneg
  reconfigDuty_le_one := L.reconfigDuty_le_one
  rectifierPower_nonneg := L.rectifierPower_nonneg

variable (L : AutonomousRISLink)

private lemma swapTxRx_txMaxGain : L.swapTxRx.txMaxGain = L.rxMaxGain := by
  rw [AutonomousRISLink.txMaxGain_def, AutonomousRISLink.rxMaxGain_def]
  rfl

private lemma swapTxRx_rxMaxGain : L.swapTxRx.rxMaxGain = L.txMaxGain := by
  rw [AutonomousRISLink.rxMaxGain_def, AutonomousRISLink.txMaxGain_def]
  rfl

private lemma swapTxRx_noisePowerWatts : L.swapTxRx.noisePowerWatts = L.noisePowerWatts := by
  rw [AutonomousRISLink.noisePowerWatts_def, AutonomousRISLink.noisePowerWatts_def]
  rfl

private lemma swapTxRx_txCenterDist (r1h : ℝ) :
    L.swapTxRx.txCenterDist (L.txRxHorizDist - r1h) = L.rxCenterDist r1h := by
  rw [AutonomousRISLink.txCenterDist_def, AutonomousRISLink.rxCenterDist_def]
  rfl

private lemma swapTxRx_rxCenterDist (r1h : ℝ) :
    L.swapTxRx.rxCenterDist (L.txRxHorizDist - r1h) = L.txCenterDist r1h := by
  rw [AutonomousRISLink.rxCenterDist_def, AutonomousRISLink.txCenterDist_def]
  congr 1
  dsimp [AutonomousRISLink.swapTxRx]
  ring

private lemma swapTxRx_incidenceAngle (r1h : ℝ) :
    L.swapTxRx.incidenceAngle (L.txRxHorizDist - r1h) = L.departureAngle r1h := by
  rw [AutonomousRISLink.incidenceAngle_def, AutonomousRISLink.departureAngle_def]
  have h1 :
      (L.txRxHorizDist - r1h) ^ 2 + (L.swapTxRx.risHeight - L.swapTxRx.txHeight) ^ 2 =
        (r1h - L.txRxHorizDist) ^ 2 + (L.risHeight - L.rxHeight) ^ 2 := by
    dsimp [AutonomousRISLink.swapTxRx]
    ring
  have h2 : L.swapTxRx.risPerpDist = L.risPerpDist := rfl
  rw [h1, h2]

private lemma swapTxRx_departureAngle (r1h : ℝ) :
    L.swapTxRx.departureAngle (L.txRxHorizDist - r1h) = L.incidenceAngle r1h := by
  rw [AutonomousRISLink.departureAngle_def, AutonomousRISLink.incidenceAngle_def]
  have h1 :
      (L.txRxHorizDist - r1h - L.swapTxRx.txRxHorizDist) ^ 2 +
          (L.swapTxRx.risHeight - L.swapTxRx.rxHeight) ^ 2 =
        r1h ^ 2 + (L.risHeight - L.txHeight) ^ 2 := by
    dsimp [AutonomousRISLink.swapTxRx]
    ring
  have h2 : L.swapTxRx.risPerpDist = L.risPerpDist := rfl
  rw [h1, h2]

private def swapTxRxColEquiv (L : AutonomousRISLink) : Fin L.swapTxRx.mx ≃ Fin L.mx where
  toFun p := ⟨L.mx - (p.1 + 1), Nat.sub_lt L.mx_pos (Nat.succ_pos _)⟩
  invFun p := ⟨L.mx - (p.1 + 1), Nat.sub_lt L.mx_pos (Nat.succ_pos _)⟩
  left_inv p := by ext; dsimp; have hp : p.1 < L.mx := p.isLt; omega
  right_inv p := by ext; dsimp; have hp : p.1 < L.mx := p.isLt; omega

private def swapTxRxRowEquiv (L : AutonomousRISLink) : Fin L.swapTxRx.my ≃ Fin L.my where
  toFun l := ⟨l.1, l.isLt⟩
  invFun l := ⟨l.1, l.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma swapTxRx_txElementDist (r1h : ℝ) (p : Fin L.swapTxRx.mx) (l : Fin L.swapTxRx.my) :
    L.swapTxRx.txElementDist (L.txRxHorizDist - r1h) p l =
      L.rxElementDist r1h (swapTxRxColEquiv L p) (swapTxRxRowEquiv L l) := by
  rw [AutonomousRISLink.txElementDist_def (L := L.swapTxRx),
    AutonomousRISLink.rxElementDist_def (L := L)]
  congr 1
  have hox : L.swapTxRx.ruOffsetX p = -L.ruOffsetX (swapTxRxColEquiv L p) := rfl
  have hoz : L.swapTxRx.ruOffsetZ l = L.ruOffsetZ (swapTxRxRowEquiv L l) := rfl
  have hys : L.swapTxRx.risPerpDist = L.risPerpDist := rfl
  have hhs : L.swapTxRx.risHeight = L.risHeight := rfl
  have hht : L.swapTxRx.txHeight = L.rxHeight := rfl
  rw [hox, hoz, hys, hhs, hht]
  ring

private lemma swapTxRx_rxElementDist (r1h : ℝ) (p : Fin L.swapTxRx.mx) (l : Fin L.swapTxRx.my) :
    L.swapTxRx.rxElementDist (L.txRxHorizDist - r1h) p l =
      L.txElementDist r1h (swapTxRxColEquiv L p) (swapTxRxRowEquiv L l) := by
  rw [AutonomousRISLink.rxElementDist_def (L := L.swapTxRx),
    AutonomousRISLink.txElementDist_def (L := L)]
  congr 1
  have hox : L.swapTxRx.ruOffsetX p = -L.ruOffsetX (swapTxRxColEquiv L p) := rfl
  have hoz : L.swapTxRx.ruOffsetZ l = L.ruOffsetZ (swapTxRxRowEquiv L l) := rfl
  have hrh : L.swapTxRx.txRxHorizDist = L.txRxHorizDist := rfl
  have hys : L.swapTxRx.risPerpDist = L.risPerpDist := rfl
  have hhs : L.swapTxRx.risHeight = L.risHeight := rfl
  have hhr : L.swapTxRx.rxHeight = L.txHeight := rfl
  rw [hox, hoz, hrh, hys, hhs, hhr]
  ring

private lemma swapTxRx_arrayFactor (r1h : ℝ) (amp phase : Fin L.mx → Fin L.my → ℝ) :
    L.swapTxRx.arrayFactor (L.txRxHorizDist - r1h)
        (fun p l ↦ amp (Fin.rev p) l) (fun p l ↦ phase (Fin.rev p) l) =
      L.arrayFactor r1h amp phase := by
  rw [AutonomousRISLink.arrayFactor_def (L := L.swapTxRx),
    AutonomousRISLink.arrayFactor_def (L := L)]
  refine Fintype.sum_equiv (swapTxRxColEquiv L) _ _ fun p ↦ ?_
  refine Fintype.sum_equiv (swapTxRxRowEquiv L) _ _ fun l ↦ ?_
  have h1 := swapTxRx_txElementDist L r1h p l
  have h2 := swapTxRx_rxElementDist L r1h p l
  have hwa : L.swapTxRx.wavelength = L.wavelength := rfl
  rw [h1, h2, hwa,
    add_comm (L.rxElementDist r1h (swapTxRxColEquiv L p) (swapTxRxRowEquiv L l))
      (L.txElementDist r1h (swapTxRxColEquiv L p) (swapTxRxRowEquiv L l))]
  rfl

/-- **TX–RX SNR Reciprocity (Section VI)**:
When TX and RX switch roles (`r1h ↦ r_h - r1h` and reversed aperture column indexing), the
end-to-end SNR $\rho_s$ is identically preserved. -/
theorem AutonomousRISLink.snr_swapTxRx (r1h : ℝ) (amp phase : Fin L.mx → Fin L.my → ℝ) :
    L.swapTxRx.snr (L.txRxHorizDist - r1h)
        (fun p l ↦ amp (Fin.rev p) l) (fun p l ↦ phase (Fin.rev p) l) =
      L.snr r1h amp phase := by
  rw [AutonomousRISLink.snr_def, AutonomousRISLink.snr_def,
    swapTxRx_txMaxGain L, swapTxRx_rxMaxGain L, swapTxRx_noisePowerWatts L,
    swapTxRx_incidenceAngle L, swapTxRx_departureAngle L,
    swapTxRx_txCenterDist L, swapTxRx_rxCenterDist L, swapTxRx_arrayFactor L]
  dsimp [AutonomousRISLink.swapTxRx]
  ring

/-- **Energy-Harvesting Monotonicity wrt Horizontal Distance from TX**:
Maximum harvestable power $M_s H(r_{1,h})$ is strictly decreasing in $|r_{1,h}|$, so placing the
RIS closer to the transmitter strictly increases harvestable energy. -/
theorem AutonomousRISLink.maxHarvestedPower_lt_of_abs_lt {r1h₁ r1h₂ : ℝ}
    (habs : |r1h₁| < |r1h₂|) :
    L.maxHarvestedPower r1h₂ < L.maxHarvestedPower r1h₁ := by
  rw [L.maxHarvestedPower_eq, L.maxHarvestedPower_eq]
  have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
  have hec := L.convEff_pos
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hy := L.risPerpDist_pos
  have hnum :
      0 <
        4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
          L.txPower * L.txMaxGain * L.risPerpDist := by
    positivity
  have hsq : r1h₁ ^ 2 < r1h₂ ^ 2 := by
    rw [← sq_abs r1h₁, ← sq_abs r1h₂]
    exact sq_lt_sq' (by linarith [abs_nonneg r1h₁]) habs
  have hden1 :
      0 < (r1h₁ ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    positivity
  have hden_lt :
      (r1h₁ ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) <
        (r1h₂ ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

/-- **Energy-Harvesting Asymmetry Under TX–RX Role Reversal (Section VI)**:
When TX and RX share equal antenna parameters and heights, any RIS placement closer to the
original TX than RX ($r_{1,h} < r_h / 2$) harvests strictly less energy after TX and RX switch
roles. -/
theorem AutonomousRISLink.maxHarvestedPower_swapTxRx_lt
    (heff : L.txEff = L.rxEff) (hdiam : L.txDiam = L.rxDiam) (hht : L.txHeight = L.rxHeight)
    {r1h : ℝ} (hr1h : r1h < L.txRxHorizDist / 2) :
    L.swapTxRx.maxHarvestedPower (L.txRxHorizDist - r1h) < L.maxHarvestedPower r1h := by
  have hswap_eq :
      L.swapTxRx.maxHarvestedPower (L.txRxHorizDist - r1h) =
        L.maxHarvestedPower (L.txRxHorizDist - r1h) := by
    have hGt : L.swapTxRx.txMaxGain = L.txMaxGain := by
      rw [AutonomousRISLink.txMaxGain_def, AutonomousRISLink.txMaxGain_def,
        parabolicMaxGain_def, parabolicMaxGain_def]
      dsimp [AutonomousRISLink.swapTxRx]
      rw [heff, hdiam]
    rw [AutonomousRISLink.maxHarvestedPower_eq, AutonomousRISLink.maxHarvestedPower_eq,
      AutonomousRISLink.totalElements_def, AutonomousRISLink.totalElements_def, hGt]
    dsimp [AutonomousRISLink.swapTxRx]
    rw [hht]
  rw [hswap_eq]
  apply L.maxHarvestedPower_lt_of_abs_lt
  have hrh := L.txRxHorizDist_pos
  have hsq : r1h ^ 2 < (L.txRxHorizDist - r1h) ^ 2 := by
    have hdiff : (L.txRxHorizDist - r1h) ^ 2 - r1h ^ 2 =
        L.txRxHorizDist * (L.txRxHorizDist - 2 * r1h) := by
      ring
    have hpos : 0 < L.txRxHorizDist * (L.txRxHorizDist - 2 * r1h) :=
      mul_pos hrh (by linarith)
    linarith
  rw [← sq_abs r1h, ← sq_abs (L.txRxHorizDist - r1h)] at hsq
  exact (abs_lt_of_sq_lt_sq' hsq (abs_nonneg _)).2

/-- When the reverse-direction maximum harvestable power at $r_h - r_{1,h}$ does not exceed
$P_{\mathrm{RIS}}$, no feasible RU configuration exists after TX and RX switch roles, even when the
forward configuration is feasible and achieves positive SNR. -/
theorem AutonomousRISLink.not_exists_isFeasibleConfig_swapTxRx_of_lt {r1h : ℝ}
    (hle : L.swapTxRx.maxHarvestedPower (L.txRxHorizDist - r1h) ≤ L.risPower) :
    ¬ ∃ amp, L.swapTxRx.IsFeasibleConfig (L.txRxHorizDist - r1h) amp := by
  rintro ⟨amp, hfeas⟩
  have hplace := hfeas.isFeasiblePlacement
  rw [AutonomousRISLink.isFeasiblePlacement_iff] at hplace
  have hris_eq : L.swapTxRx.risPower = L.risPower := by
    rw [AutonomousRISLink.risPower_def, AutonomousRISLink.risPower_def,
      AutonomousRISLink.totalElements_def, AutonomousRISLink.totalElements_def,
      AutonomousRISLink.chipPower_def, AutonomousRISLink.chipPower_def]
    rfl
  rw [hris_eq] at hplace
  linarith

end ReciprocityAndAsymmetry

/-! ### 2. Optimal Placement Bound `0 ≤ r_{1,h}^* ≤ r_h / 2` -/

section OptimalPlacementHalf

variable (L : AutonomousRISLink)

private lemma reducedSnrFactor_lt_neg {r1h : ℝ} (hr1h : r1h < 0)
    (hpos : 0 < L.reducedSnrFactor r1h) :
    L.reducedSnrFactor r1h < L.reducedSnrFactor (-r1h) := by
  have hmax_eq : L.maxHarvestedPower (-r1h) = L.maxHarvestedPower r1h := by
    rw [L.maxHarvestedPower_eq, L.maxHarvestedPower_eq, neg_sq]
  have hr2_lt : L.rxCenterDist (-r1h) < L.rxCenterDist r1h := by
    rw [L.rxCenterDist_def, L.rxCenterDist_def]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hrh := L.txRxHorizDist_pos
    have hneg : 0 < -r1h := neg_pos.mpr hr1h
    have hdiff :
        ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) -
          ((L.txRxHorizDist - -r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) =
          4 * L.txRxHorizDist * (-r1h) := by
      ring
    have hpos_diff : 0 < 4 * L.txRxHorizDist * (-r1h) := by positivity
    linarith
  have hden_lt :
      ((-r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
          ((L.txRxHorizDist - -r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
          L.noisePowerWatts <
        (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
          ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
          L.noisePowerWatts := by
    have h1 :
        (-r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 =
          r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 := by
      ring
    have h2 :
        (L.txRxHorizDist - -r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2 <
          (L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [L.rxCenterDist_pos (-r1h)]) hr2_lt
      rw [L.rxCenterDist_sq, L.rxCenterDist_sq] at hsq
      exact hsq
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    have hp1 : 0 < r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 := by positivity
    rw [h1]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 hp1) hn
  have hcos_i : Real.cos (L.incidenceAngle (-r1h)) = Real.cos (L.incidenceAngle r1h) := by
    rw [L.cos_incidenceAngle_eq, L.cos_incidenceAngle_eq, L.txCenterDist_def, L.txCenterDist_def,
      neg_sq]
  have hcos_r : Real.cos (L.departureAngle r1h) < Real.cos (L.departureAngle (-r1h)) := by
    rw [L.cos_departureAngle_eq, L.cos_departureAngle_eq]
    exact div_lt_div_of_pos_left L.risPerpDist_pos (L.rxCenterDist_pos (-r1h)) hr2_lt
  have hpref1_pos :
      0 <
        Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) := by
    have hci := L.cos_incidenceAngle_pos r1h
    have hcr := L.cos_departureAngle_pos r1h
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    positivity
  have hsub_pos : 0 < 1 - L.risPower / L.maxHarvestedPower r1h := by
    rw [L.reducedSnrFactor_eq] at hpos
    exact (mul_pos_iff_of_pos_left hpref1_pos).mp hpos
  have hpref_lt :
      Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) <
        Real.cos (L.incidenceAngle (-r1h)) * Real.cos (L.departureAngle (-r1h)) /
          (((-r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - -r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) := by
    have hnum_lt :
        Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) <
          Real.cos (L.incidenceAngle (-r1h)) * Real.cos (L.departureAngle (-r1h)) := by
      rw [hcos_i]
      exact mul_lt_mul_of_pos_left hcos_r (L.cos_incidenceAngle_pos r1h)
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    have hden2_pos :
        0 <
          ((-r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - -r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts := by
      positivity
    exact div_lt_div₀ hnum_lt hden_lt.le
      (mul_pos (L.cos_incidenceAngle_pos (-r1h)) (L.cos_departureAngle_pos (-r1h))).le hden2_pos
  rw [L.reducedSnrFactor_eq, L.reducedSnrFactor_eq, hmax_eq]
  exact mul_lt_mul_of_pos_right hpref_lt hsub_pos

private lemma reducedSnrFactor_lt_sub_left (hht : L.txHeight = L.rxHeight)
    (hris : 0 < L.risPower) {r1h : ℝ} (hr1h : L.txRxHorizDist / 2 < r1h) :
    L.reducedSnrFactor r1h < L.reducedSnrFactor (L.txRxHorizDist - r1h) := by
  have hmax_lt : L.maxHarvestedPower r1h < L.maxHarvestedPower (L.txRxHorizDist - r1h) := by
    apply L.maxHarvestedPower_lt_of_abs_lt
    have hrh := L.txRxHorizDist_pos
    have hsq : (L.txRxHorizDist - r1h) ^ 2 < r1h ^ 2 := by
      have hdiff : r1h ^ 2 - (L.txRxHorizDist - r1h) ^ 2 =
          L.txRxHorizDist * (2 * r1h - L.txRxHorizDist) := by
        ring
      have hp : 0 < L.txRxHorizDist * (2 * r1h - L.txRxHorizDist) := mul_pos hrh (by linarith)
      linarith
    rw [← sq_abs (L.txRxHorizDist - r1h), ← sq_abs r1h] at hsq
    exact (abs_lt_of_sq_lt_sq' hsq (abs_nonneg _)).2
  have hpref_eq :
      Real.cos (L.incidenceAngle (L.txRxHorizDist - r1h)) *
          Real.cos (L.departureAngle (L.txRxHorizDist - r1h)) /
        (((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
          ((L.txRxHorizDist - (L.txRxHorizDist - r1h)) ^ 2 + L.risPerpDist ^ 2 +
            (L.risHeight - L.rxHeight) ^ 2) *
          L.noisePowerWatts) =
      Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
        ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
          ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
          L.noisePowerWatts) := by
    have hci : Real.cos (L.incidenceAngle (L.txRxHorizDist - r1h)) =
        Real.cos (L.departureAngle r1h) := by
      rw [L.cos_incidenceAngle_eq, L.cos_departureAngle_eq, L.txCenterDist_def, L.rxCenterDist_def,
        hht]
    have hcr : Real.cos (L.departureAngle (L.txRxHorizDist - r1h)) =
        Real.cos (L.incidenceAngle r1h) := by
      rw [L.cos_departureAngle_eq, L.cos_incidenceAngle_eq, L.rxCenterDist_def, L.txCenterDist_def,
        hht]
      congr 2
      ring
    rw [hci, hcr, hht]
    ring
  have hpref_pos :
      0 <
        Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) := by
    have hci := L.cos_incidenceAngle_pos r1h
    have hcr := L.cos_departureAngle_pos r1h
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    positivity
  have hsub_lt :
      1 - L.risPower / L.maxHarvestedPower r1h <
        1 - L.risPower / L.maxHarvestedPower (L.txRxHorizDist - r1h) := by
    have hdiv :
        L.risPower / L.maxHarvestedPower (L.txRxHorizDist - r1h) <
          L.risPower / L.maxHarvestedPower r1h :=
      div_lt_div_of_pos_left hris (L.maxHarvestedPower_pos r1h) hmax_lt
    linarith
  rw [L.reducedSnrFactor_eq, L.reducedSnrFactor_eq, hpref_eq]
  exact mul_lt_mul_of_pos_left hsub_lt hpref_pos

/-- **Optimal Placement Bound on $\mathbb{R}$**:
When TX and RX have equal antenna heights ($h_t = h_r$) and $0 < P_{\mathrm{RIS}} < M_s H(0)$,
every unconstrained global maximizer $r_{1,h}^*$ of $G(r_{1,h})$ satisfies
$0 \le r_{1,h}^* \le r_h / 2$ (closer to TX than RX). -/
theorem AutonomousRISLink.optimal_placement_mem_Icc_half_univ
    (hht : L.txHeight = L.rxHeight)
    (hFeas : 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0)
    {r1hStar : ℝ} (hMax : IsMaxOn L.reducedSnrFactor Set.univ r1hStar) :
    0 ≤ r1hStar ∧ r1hStar ≤ L.txRxHorizDist / 2 := by
  have hr0_pos : 0 < L.reducedSnrFactor 0 :=
    (L.reducedSnrFactor_pos_iff hFeas.1).mpr ((L.isFeasiblePlacement_iff 0).mpr hFeas)
  have hStar_pos : 0 < L.reducedSnrFactor r1hStar :=
    lt_of_lt_of_le hr0_pos (hMax (Set.mem_univ 0))
  refine ⟨?_, ?_⟩
  · by_contra! hneg
    exact absurd (hMax (Set.mem_univ (-r1hStar)))
      (not_le_of_gt (reducedSnrFactor_lt_neg L hneg hStar_pos))
  · by_contra! hgt
    exact absurd (hMax (Set.mem_univ (L.txRxHorizDist - r1hStar)))
      (not_le_of_gt (reducedSnrFactor_lt_sub_left L hht hFeas.1 hgt))

/-- **Optimal Placement Bound on $[0, r_h]$**:
When TX and RX have equal antenna heights ($h_t = h_r$) and $0 < P_{\mathrm{RIS}}$, every maximizer
$r_{1,h}^* \in [0, r_h]$ of $G(r_{1,h})$ satisfies $r_{1,h}^* \le r_h / 2$. -/
theorem AutonomousRISLink.optimal_placement_le_half_Icc
    (hht : L.txHeight = L.rxHeight)
    (hris : 0 < L.risPower)
    {r1hStar : ℝ} (hr1hStar : r1hStar ∈ Set.Icc 0 L.txRxHorizDist)
    (hMax : IsMaxOn L.reducedSnrFactor (Set.Icc 0 L.txRxHorizDist) r1hStar) :
    r1hStar ≤ L.txRxHorizDist / 2 := by
  by_contra! hgt
  have hrefl_mem : L.txRxHorizDist - r1hStar ∈ Set.Icc 0 L.txRxHorizDist :=
    ⟨by linarith [hr1hStar.2], by linarith [hr1hStar.1]⟩
  exact absurd (hMax hrefl_mem)
    (not_le_of_gt (reducedSnrFactor_lt_sub_left L hht hris hgt))

end OptimalPlacementHalf

end Papers.arxiv_2105_00163
