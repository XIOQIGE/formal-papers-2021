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

public import Papers.arxiv_2105_00163.Properties

/-!
# Compiled-Source Discrepancy Counterexamples

This module formalizes concrete Lean 4 counterexamples on genuine 28 GHz millimeter-wave link
instances (`table1Link`, satisfying every standing and local assumption of the paper) for the
three statement discrepancies identified in `Paper.tex`
(`arXiv:2105.00163v1`):

## Main declarations

- `Papers.arxiv_2105_00163.erratum_rxElementDist_ne_printed`: counterexample showing
  that in Equation `` (`Paper.tex`, lines 687–690), the
  printed formula for $r_{2_{p,l}}$ duplicates $r_{1_{p,l}}$ and differs from the Euclidean
  distance $\|(r_{1,h} - d_p, y_s, h_s - d_l) - (r_h, 0, h_r)\|_2$ between the $(p, l)$ RU and RX.
- `Papers.arxiv_2105_00163.erratum_appendix_constraint_mismatch`: counterexample showing
  that in the Appendix reformulation `` (`Paper.tex`,
  lines 874–878), the printed constraint $H(r_{1,h}) \sum_{p,l} A_{p,l}^2 = P_{\mathrm{RIS}}$
  (omitting `1 -`) is violated by the optimal configuration $(r_{1,h}, A_{p,l}^*)$ of
  `\eqref{optimization_problem}`.
- `Papers.arxiv_2105_00163.erratum_proposition_solution_at_zero_risPower`,
  `Papers.arxiv_2105_00163.erratum_proposition_solution_supercritical`: counterexamples
  showing that Proposition 1 (``, `Paper.tex`, lines 773–799) requires
  the feasibility condition $0 < P_{\mathrm{RIS}} < P_{\mathrm{harv}}^{\max}(0)$: when
  $P_{\mathrm{RIS}} = 0$ (passive rectifiers with $P_c = 0$),
  `\eqref{amplitude_RUs_optimal_value}` gives $A_{p,l}^* = 1 \notin (0, 1)$ while the feasible set
  is empty; when
  $P_{\mathrm{RIS}} > P_{\mathrm{harv}}^{\max}(0)$ (e.g. Table 1 at $y_s = 20\text{ m}$,
  $P_c = 20\;\mu\text{W}$), the feasible set is empty, the radicand in
  `\eqref{amplitude_RUs_optimal_value}` is negative everywhere, and $G(r_{1,h})$ attains no global
  maximum on $\mathbb{R}$.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section IV.A (``, lines 687–690).
- Section IV.C (`Proposition `, lines 773–799).
- Appendix (``, lines 874–878).

## Formalization notes

All three discrepancies above are documented in `Papers/arxiv_2105_00163/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_00163

private lemma rpow_three_halves_sq_errata {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **Counterexample 1 (``, `Paper.tex` lines 687–690)**:
On the Table 1 millimeter-wave link at $r_{1,h} = 0$, the Euclidean distance between the $(0, 0)$
reflective unit and the receiver `rxPos` is strictly different from the TX-to-RU distance
$r_{1_{0,0}}$ duplicated in the printed formula for $r_{2_{p,l}}$. -/
theorem erratum_rxElementDist_ne_printed :
    let L := table1Link 20 (10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    dist (L.ruPos 0 ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩) L.rxPos ≠
      L.txElementDist 0 ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩ := by
  intro L hEq
  rw [L.dist_ruPos_rxPos] at hEq
  have hSq :
      L.rxElementDist 0 ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩ ^ 2 =
        L.txElementDist 0 ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩ ^ 2 := by
    rw [hEq]
  rw [L.rxElementDist_sq, L.txElementDist_sq] at hSq
  change
    (100 - 0 + centeredGridOffset 50 ((3 / 280 : ℝ) / 2) ⟨0, by norm_num⟩) ^ 2 + 20 ^ 2 +
        (12 - 3 - centeredGridOffset 50 ((3 / 280 : ℝ) / 2) ⟨0, by norm_num⟩) ^ 2 =
      (0 - centeredGridOffset 50 ((3 / 280 : ℝ) / 2) ⟨0, by norm_num⟩) ^ 2 + 20 ^ 2 +
        (12 - 3 - centeredGridOffset 50 ((3 / 280 : ℝ) / 2) ⟨0, by norm_num⟩) ^ 2 at hSq
  rw [centeredGridOffset_def] at hSq
  norm_num at hSq

/-- **Counterexample 2 (``, `Paper.tex` lines 874–878)**:
On the Table 1 millimeter-wave link at $y_s = 20\text{ m}$, $P_c = 1\;\mu\text{W}$, and
$r_{1,h} = 0$, the optimal amplitude configuration $A_{p,l} = A_{p,l}^*(0)$ satisfies
$P_{\mathrm{harv}}(0, \mathbf{A}) = P_{\mathrm{RIS}}$ and $0 < A_{p,l} < 1$, yet violates the
printed Appendix constraint $H(r_{1,h}) \sum_{p,l} A_{p,l}^2 = P_{\mathrm{RIS}}$ (which omits
`1 -`). -/
theorem erratum_appendix_constraint_mismatch :
    let L := table1Link 20 (10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    let amp : Fin L.mx → Fin L.my → ℝ := fun _ _ ↦ L.optAmp 0
    (L.harvestedPower 0 amp = L.risPower ∧ ∀ p l, 0 < amp p l ∧ amp p l < 1) ∧
      L.perRuHarvestedCoeff 0 * ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 ≠ L.risPower := by
  intro L amp
  have hFeas0 : L.IsFeasiblePlacement 0 := by
    rw [AutonomousRISLink.isFeasiblePlacement_iff, table1Link_risPower,
      table1Link_maxHarvestedPower_zero]
    refine ⟨by norm_num, ?_⟩
    have hden_pos : (0 : ℝ) < (20 ^ 2 + 81) ^ (3 / 2 : ℝ) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hpow :
        (2500 * ((10 : ℝ) ^ (-6 : ℝ)) * (20 ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 <
          ((189 / 8 : ℝ) * 20) ^ 2 := by
      rw [mul_pow, rpow_three_halves_sq_errata (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow
  have hConfig := (L.isFeasibleConfig_iff 0 amp).mp (L.isFeasibleConfig_optAmp hFeas0)
  refine ⟨hConfig, ?_⟩
  intro hApp
  have hSumEq := L.harvestedPower_eq_sum_sq 0 amp
  rw [hConfig.1, mul_sub, mul_comm (L.perRuHarvestedCoeff 0) (L.totalElements : ℝ),
    ← L.maxHarvestedPower_def, hApp] at hSumEq
  have hMaxEq : L.maxHarvestedPower 0 = 2 * L.risPower := by linarith
  rw [table1Link_maxHarvestedPower_zero, table1Link_risPower] at hMaxEq
  have hden_pos : (0 : ℝ) < (20 ^ 2 + 81) ^ (3 / 2 : ℝ) := by positivity
  have hMulEq := (div_eq_iff hden_pos.ne').mp hMaxEq
  have hSqEq :
      ((189 / 8 : ℝ) * 20) ^ 2 =
        (2 * (2500 * ((10 : ℝ) ^ (-6 : ℝ))) * (20 ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hMulEq]
  have hpow_rhs :
      (2 * (2500 * ((10 : ℝ) ^ (-6 : ℝ))) * (20 ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 =
        (2 * (2500 * ((10 : ℝ) ^ (-6 : ℝ)))) ^ 2 * (20 ^ 2 + 81) ^ 3 := by
    rw [mul_pow, rpow_three_halves_sq_errata (by norm_num)]
  rw [hpow_rhs] at hSqEq
  norm_num at hSqEq

/-- **Counterexample 3a (`Proposition `, boundary $P_{\mathrm{RIS}} = 0$)**:
When $P_{\mathrm{RIS}} = 0$ (passive rectifiers $P_{\mathrm{rect}} = 0$ and zero chip power
$P_c = 0$), Eq. `\eqref{amplitude_RUs_optimal_value}` evaluates to $A_{p,l}^*(r_{1,h}) = 1$ for
every $r_{1,h} \in \mathbb{R}$, violating the strict constraint $A_{p,l} < 1$ of
`\eqref{optimization_problem}`, and the feasible set of `\eqref{optimization_problem}` is empty. -/
theorem erratum_proposition_solution_at_zero_risPower :
    let L := table1Link 20 0 (by norm_num) le_rfl
    L.risPower = 0 ∧
      (∀ r1h : ℝ, L.optAmp r1h = 1) ∧
      (¬ ∃ r1h amp, L.IsFeasibleConfig r1h amp) := by
  intro L
  have hris0 : L.risPower = 0 := by
    rw [table1Link_risPower]
    norm_num
  refine ⟨hris0, fun r1h ↦ ?_, ?_⟩
  · rw [L.optAmp_eq_sqrt, hris0, zero_div, sub_zero, Real.sqrt_one]
  · rintro ⟨r1h, amp, hfeas⟩
    have hplace := hfeas.isFeasiblePlacement
    rw [AutonomousRISLink.isFeasiblePlacement_iff, hris0] at hplace
    exact lt_irrefl 0 hplace.1

/-- **Counterexample 3b (`Proposition `, supercritical
$P_{\mathrm{RIS}} > P_{\mathrm{harv}}^{\max}(0)$)**:
On the Table 1 millimeter-wave link at $y_s = 20\text{ m}$ and $P_c = 20\;\mu\text{W}$, we have
$P_{\mathrm{RIS}} > P_{\mathrm{harv}}^{\max}(0)$: the feasible set of
`\eqref{optimization_problem}` is empty, the radicand $1 - P_{\mathrm{RIS}} / (M_s H(r_{1,h}))$
inside `\eqref{amplitude_RUs_optimal_value}` is strictly negative for all $r_{1,h} \in \mathbb{R}$,
and $G(r_{1,h})$ attains no global maximum on $\mathbb{R}$. -/
theorem erratum_proposition_solution_supercritical :
    let L := table1Link 20 (20 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    (¬ ∃ r1h amp, L.IsFeasibleConfig r1h amp) ∧
      (∀ r1h : ℝ, 1 - L.risPower / L.maxHarvestedPower r1h < 0) ∧
      (¬ ∃ r1hStar : ℝ, IsMaxOn L.reducedSnrFactor Set.univ r1hStar) := by
  intro L
  have hMax0Lt : L.maxHarvestedPower 0 < L.risPower := by
    rw [table1Link_maxHarvestedPower_zero, table1Link_risPower]
    have hden_pos : (0 : ℝ) < (20 ^ 2 + 81) ^ (3 / 2 : ℝ) := by positivity
    refine (div_lt_iff₀ hden_pos).mpr ?_
    have hpow_rhs :
        (2500 * (20 * (10 : ℝ) ^ (-6 : ℝ)) * (20 ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 =
          (2500 * (20 * (10 : ℝ) ^ (-6 : ℝ))) ^ 2 * (20 ^ 2 + 81) ^ 3 := by
      rw [mul_pow, rpow_three_halves_sq_errata (by norm_num)]
    have hpow :
        ((189 / 8 : ℝ) * 20) ^ 2 <
          (2500 * (20 * (10 : ℝ) ^ (-6 : ℝ)) * (20 ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [hpow_rhs]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow
  have hRadNeg : ∀ r1h : ℝ, 1 - L.risPower / L.maxHarvestedPower r1h < 0 := by
    intro r1h
    have hle : L.maxHarvestedPower r1h < L.risPower :=
      (L.maxHarvestedPower_le_zero r1h).trans_lt hMax0Lt
    linarith [(one_lt_div (L.maxHarvestedPower_pos r1h)).mpr hle]
  have hInfeas : ¬ ∃ r1h amp, L.IsFeasibleConfig r1h amp := by
    rintro ⟨r1h, amp, hfeas⟩
    have hplace := hfeas.isFeasiblePlacement
    rw [AutonomousRISLink.isFeasiblePlacement_iff] at hplace
    linarith [L.maxHarvestedPower_le_zero r1h]
  refine ⟨hInfeas, hRadNeg, ?_⟩
  rintro ⟨r1hStar, hMax⟩
  have hGNeg : ∀ r1h : ℝ, L.reducedSnrFactor r1h < 0 := by
    intro r1h
    rw [L.reducedSnrFactor_eq]
    have hci := L.cos_incidenceAngle_pos r1h
    have hcr := L.cos_departureAngle_pos r1h
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    have hpref :
        0 <
          Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
            ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
              ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                (L.risHeight - L.rxHeight) ^ 2) *
              L.noisePowerWatts) := by
      positivity
    exact mul_neg_of_pos_of_neg hpref (hRadNeg r1h)
  set m : ℝ := -L.reducedSnrFactor r1hStar
  have hm_pos : 0 < m := neg_pos.mpr (hGNeg r1hStar)
  set C : ℝ :=
    4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
      L.txPower * L.txMaxGain * L.risPerpDist
  have hC : 0 < C := by
    have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
    have hec := L.convEff_pos
    have hlam := L.wavelength_pos
    have hpi := Real.pi_pos
    have hPt := L.txPower_pos
    have hGt := L.txMaxGain_pos
    have hy := L.risPerpDist_pos
    positivity
  have hris_pos : 0 < L.risPower := (L.maxHarvestedPower_pos 0).trans hMax0Lt
  have hn := L.noisePowerWatts_pos
  set K : ℝ := 12 * L.risPower / (C * L.noisePowerWatts)
  have hK_pos : 0 < K := by positivity
  set R : ℝ :=
    max (max (2 * L.txRxHorizDist) (L.risPerpDist + |L.risHeight - L.txHeight| + 1))
      (K / m + 1)
  have hR_2rh : 2 * L.txRxHorizDist ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR_geom : L.risPerpDist + |L.risHeight - L.txHeight| + 1 ≤ R :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_Km : K / m + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith [L.txRxHorizDist_pos]
  have hSumSq_le : L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 ≤ R ^ 2 := by
    have hy := L.risPerpDist_pos
    have hab : L.risPerpDist + |L.risHeight - L.txHeight| ≤ R := by linarith
    have h1 :
        L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 ≤
          (L.risPerpDist + |L.risHeight - L.txHeight|) ^ 2 := by
      rw [← sq_abs (L.risHeight - L.txHeight)]
      nlinarith [abs_nonneg (L.risHeight - L.txHeight)]
    have h2 : (L.risPerpDist + |L.risHeight - L.txHeight|) ^ 2 ≤ R ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (L.risHeight - L.txHeight)]) hab
    exact h1.trans h2
  have hd_le_2R2 :
      R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 ≤ 2 * R ^ 2 := by
    linarith
  have hd32_le :
      (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) ≤
        3 * R ^ 3 := by
    have h1 :
        (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) ≤
          (2 * R ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hd_le_2R2 (by norm_num)
    have h2 : (2 * R ^ 2) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * R ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg R), ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hR_pos.le]
      norm_num
    have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hpow : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [rpow_three_halves_sq_errata (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) * R ^ 3 ≤ 3 * R ^ 3 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have hSubBound :
      L.risPower / L.maxHarvestedPower R - 1 < (3 * L.risPower / C) * R ^ 3 := by
    have hpos_div : 0 < L.risPower / L.maxHarvestedPower R :=
      div_pos hris_pos (L.maxHarvestedPower_pos R)
    have hlt_div : L.risPower / L.maxHarvestedPower R - 1 < L.risPower / L.maxHarvestedPower R := by
      linarith
    have hdiv_eq :
        L.risPower / L.maxHarvestedPower R =
          (L.risPower / C) *
            (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
      rw [L.maxHarvestedPower_eq]
      change
        L.risPower /
            (C / (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ)) =
          _
      rw [div_div_eq_mul_div]
      ring
    have hmul_le :
        (L.risPower / C) *
            (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) ≤
          (L.risPower / C) * (3 * R ^ 3) :=
      mul_le_mul_of_nonneg_left hd32_le (by positivity)
    have hring : (L.risPower / C) * (3 * R ^ 3) = (3 * L.risPower / C) * R ^ 3 := by ring
    linarith
  have hPrefBound :
      Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
          ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) ≤
        4 / (L.noisePowerWatts * R ^ 4) := by
    have hnum_le : Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) ≤ 1 := by
      have h1 := Real.cos_le_one (L.incidenceAngle R)
      have h2 := Real.cos_le_one (L.departureAngle R)
      have h2_pos := L.cos_departureAngle_pos R
      nlinarith
    have hd1 : R ^ 2 ≤ R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2 := by
      have hy := L.risPerpDist_pos
      nlinarith [sq_nonneg (L.risHeight - L.txHeight)]
    have hd2 :
        R ^ 2 / 4 ≤
          (L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2 := by
      have hy := L.risPerpDist_pos
      have hdiff : R / 2 ≤ R - L.txRxHorizDist := by linarith
      have hsq : (R / 2) ^ 2 ≤ (L.txRxHorizDist - R) ^ 2 := by
        have hsq' := sq_le_sq' (by linarith) hdiff
        have heq : (R - L.txRxHorizDist) ^ 2 = (L.txRxHorizDist - R) ^ 2 := by ring
        linarith
      have heq4 : R ^ 2 / 4 = (R / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (L.risHeight - L.rxHeight)]
    have hden_ge :
        (L.noisePowerWatts * R ^ 4) / 4 ≤
          (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts := by
      have hprod : R ^ 2 * (R ^ 2 / 4) ≤
          (R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) :=
        mul_le_mul hd1 hd2 (by positivity) (by positivity)
      have hprod' := mul_le_mul_of_nonneg_right hprod hn.le
      have heq : R ^ 2 * (R ^ 2 / 4) * L.noisePowerWatts = (L.noisePowerWatts * R ^ 4) / 4 := by
        ring
      linarith
    have hdiv_le :
        Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
            ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
              ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
              L.noisePowerWatts) ≤
          1 / ((L.noisePowerWatts * R ^ 4) / 4) :=
      div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
    have hfour :
        (1 : ℝ) / ((L.noisePowerWatts * R ^ 4) / 4) = 4 / (L.noisePowerWatts * R ^ 4) := by
      ring
    linarith
  have hPrefPos :
      0 <
        Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
          ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) := by
    have hci := L.cos_incidenceAngle_pos R
    have hcr := L.cos_departureAngle_pos R
    have hy := L.risPerpDist_pos
    positivity
  have hNegGR : -L.reducedSnrFactor R < K / R := by
    rw [L.reducedSnrFactor_eq]
    have hneg_eq :
        -(Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
              ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts) *
            (1 - L.risPower / L.maxHarvestedPower R)) =
          (Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
              ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts)) *
            (L.risPower / L.maxHarvestedPower R - 1) := by
      ring
    rw [hneg_eq]
    have hsub_pos : 0 < L.risPower / L.maxHarvestedPower R - 1 := by linarith [hRadNeg R]
    have hmul_lt :
        (Real.cos (L.incidenceAngle R) * Real.cos (L.departureAngle R) /
              ((R ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - R) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts)) *
            (L.risPower / L.maxHarvestedPower R - 1) <
          (4 / (L.noisePowerWatts * R ^ 4)) * ((3 * L.risPower / C) * R ^ 3) := by
      calc
        _ ≤ (4 / (L.noisePowerWatts * R ^ 4)) * (L.risPower / L.maxHarvestedPower R - 1) :=
          mul_le_mul_of_nonneg_right hPrefBound hsub_pos.le
        _ < (4 / (L.noisePowerWatts * R ^ 4)) * ((3 * L.risPower / C) * R ^ 3) :=
          mul_lt_mul_of_pos_left hSubBound (by positivity)
    have hKR : (4 / (L.noisePowerWatts * R ^ 4)) * ((3 * L.risPower / C) * R ^ 3) = K / R := by
      dsimp [K]
      field_simp
      norm_num
    linarith
  have hKR_lt_m : K / R < m := by
    rw [div_lt_iff₀ hR_pos]
    have hKm_lt_R : K / m < R := by linarith
    have hK_lt_Rm : K < R * m := (div_lt_iff₀ hm_pos).mp hKm_lt_R
    linarith
  have hCmp : L.reducedSnrFactor r1hStar < L.reducedSnrFactor R := by
    dsimp [m] at hKR_lt_m
    linarith
  exact absurd (hMax (Set.mem_univ R)) (not_le_of_gt hCmp)

end Papers.arxiv_2105_00163
