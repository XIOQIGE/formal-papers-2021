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

public import Papers.arxiv_2105_00163.ExistenceAndLagrangian
public import Papers.arxiv_2105_00163.Monotonicity
public import Papers.arxiv_2105_00163.Reciprocity

/-!
# Concrete 28 GHz Table 1 Benchmark, Sustainability Thresholds, and Joint Non-Vacuity

This module formalizes the concrete 28 GHz millimeter-wave autonomous RIS link benchmark from
Table 1 (`Paper.tex`, `arXiv:2105.00163v1`, Sections V–VI),
proves exact feasibility/infeasibility sustainability thresholds across $(y_s, P_c)$ pairs, and
provides joint intended-domain non-vacuity and TX–RX reciprocity-vs-asymmetry witnesses.

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink.HasOptimalHalfPlacement`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.hasOptimalHalfPlacement_iff`: existence predicate
  for a globally optimal placement $r_{1,h}^* \in [0, r_h / 2]$ and matching RU configuration.
- `Papers.arxiv_2105_00163.table1Link`, `Papers.arxiv_2105_00163.table1Link_risPower`,
  `Papers.arxiv_2105_00163.table1Link_maxHarvestedPower_zero`: concrete 28 GHz millimeter-wave
  parameterization from Table 1 and exact closed-form expressions for $P_{\mathrm{RIS}}$ and
  $M_s H(0)$.
- `Papers.arxiv_2105_00163.table1Link_feasible_at_20m_10uW`,
  `Papers.arxiv_2105_00163.table1Link_infeasible_at_30m_10uW`,
  `Papers.arxiv_2105_00163.table1Link_feasible_at_30m_5uW`,
  `Papers.arxiv_2105_00163.table1Link_infeasible_at_50m_5uW`,
  `Papers.arxiv_2105_00163.table1Link_feasible_at_50m_2uW`: sustainability regime witnesses across
  perpendicular distances $y_s \in \{20, 30, 50\}\text{ m}$ and RU chip powers
  $P_c \in \{2, 5, 10\}\;\mu\text{W}$ (Section V).
- `Papers.arxiv_2105_00163.table1Link_asymmetry_at_20m_10uW`: joint intended-domain witness at
  $y_s = 20\text{ m}, P_c = 10\;\mu\text{W}, r_{1,h} = 0\text{ m}$ demonstrating forward
  sustainability alongside reverse-direction TX–RX role-reversal infeasibility (Section VI).
- `Papers.arxiv_2105_00163.table1Link_monotonicity_and_lagrangian_witness`: joint
  intended-domain witness on concrete Table 1 millimeter-wave links instantiating $y_s$- and
  $P_c$-monotonicity, optimal placement inward shift, and Appendix Lagrangian stationarity
  (Section V & Appendix).

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section V & Table 1 (`table1Link`, `table1Link_feasible_at_20m_10uW`,
  `table1Link_infeasible_at_30m_10uW`, `table1Link_feasible_at_30m_5uW`,
  `table1Link_infeasible_at_50m_5uW`, `table1Link_feasible_at_50m_2uW`).
- Section V & Appendix
  (`Papers.arxiv_2105_00163.table1Link_monotonicity_and_lagrangian_witness`, joint Table 1
  parametric monotonicity and Lagrangian stationarity witness).
- Section VI (`table1Link_asymmetry_at_20m_10uW`, concrete realization of link SNR reciprocity vs.
  energy-harvesting asymmetry).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_00163

section Table1Benchmark

/-- Predicate expressing that `L` admits an optimal placement $r_{1,h}^* \in [0, r_h / 2]$ with
optimal RU response globally maximizing $\rho_s$ over all feasible configurations. -/
def AutonomousRISLink.HasOptimalHalfPlacement (L : AutonomousRISLink) : Prop :=
  ∃ r1hStar ∈ Set.Icc (0 : ℝ) (L.txRxHorizDist / 2),
    L.IsFeasibleConfig r1hStar (fun _ _ ↦ L.optAmp r1hStar) ∧
      ∀ r1h amp phase, L.IsFeasibleConfig r1h amp →
        L.snr r1h amp phase ≤
          L.snr r1hStar (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar)

lemma AutonomousRISLink.hasOptimalHalfPlacement_iff (L : AutonomousRISLink) :
    L.HasOptimalHalfPlacement ↔
      ∃ r1hStar ∈ Set.Icc (0 : ℝ) (L.txRxHorizDist / 2),
        L.IsFeasibleConfig r1hStar (fun _ _ ↦ L.optAmp r1hStar) ∧
          ∀ r1h amp phase, L.IsFeasibleConfig r1h amp →
            L.snr r1h amp phase ≤
              L.snr r1hStar (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar) := by rfl

/-- Concrete 28 GHz millimeter-wave link parameters from Table 1 (`Paper.tex`, lines 835–854)
as a function of perpendicular RIS distance $y_s > 0$ and per-RU chip power $P_c \ge 0$ (with
$\lambda = c / f = 3/280\text{ m}$, $d_x = d_y = \lambda / 2$, $P_t = 1\text{ W}$,
$D_t = D_r = 0.3\text{ m}$, $e_t = e_r = 0.7$, $r_h = 100\text{ m}$, $h_t = h_r = 3\text{ m}$,
$h_s = 12\text{ m}$, $W = 2\text{ GHz}$, $\mathcal{F}_{\mathrm{dB}} = 10\text{ dB}$,
$M_x = M_y = 50$, $\epsilon_{\mathrm{conv}} = 0.6$, $M_{\mathrm{rect}} = 100$, and passive
rectifiers $P_{\mathrm{rect}} = 0$). -/
@[expose]
noncomputable def table1Link (ys pc : ℝ) (hys : 0 < ys) (hpc : 0 ≤ pc) : AutonomousRISLink :=
  AutonomousRISLink.uniformGrid
    50 50 ((3 / 280 : ℝ) / 2) ((3 / 280 : ℝ) / 2) (3 / 280 : ℝ)
    1 (7 / 10 : ℝ) (7 / 10 : ℝ) (3 / 10 : ℝ) (3 / 10 : ℝ)
    100 ys 3 12 3 (2 * 10 ^ 9 : ℝ) 10 (6 / 10 : ℝ)
    pc 0 0 100 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hys (by norm_num) (by norm_num) (by norm_num)
    hpc le_rfl le_rfl (by norm_num) le_rfl

lemma table1Link_risPower (ys pc : ℝ) (hys : 0 < ys) (hpc : 0 ≤ pc) :
    (table1Link ys pc hys hpc).risPower = 2500 * pc := by
  rw [AutonomousRISLink.risPower_def, AutonomousRISLink.totalElements_def,
    AutonomousRISLink.chipPower_def]
  change ((50 * 50 : ℕ) : ℝ) * (pc + 0 * 0) + (100 : ℝ) * 0 = 2500 * pc
  ring

lemma table1Link_maxHarvestedPower_zero (ys pc : ℝ) (hys : 0 < ys) (hpc : 0 ≤ pc) :
    (table1Link ys pc hys hpc).maxHarvestedPower 0 =
      (189 / 8 : ℝ) * ys / (ys ^ 2 + 81) ^ (3 / 2 : ℝ) := by
  rw [AutonomousRISLink.maxHarvestedPower_eq, AutonomousRISLink.totalElements_def,
    AutonomousRISLink.txMaxGain_def, parabolicMaxGain_def]
  change
    4 * ((50 * 50 : ℕ) : ℝ) * (6 / 10 : ℝ) * ((3 / 280 : ℝ) / (4 * Real.pi)) ^ 2 * 1 *
        ((7 / 10 : ℝ) * (Real.pi * (3 / 10 : ℝ) / (3 / 280 : ℝ)) ^ 2) * ys /
      (0 ^ 2 + ys ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ) =
    (189 / 8 : ℝ) * ys / (ys ^ 2 + 81) ^ (3 / 2 : ℝ)
  have hden :
      (0 ^ 2 + ys ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (ys ^ 2 + 81) ^ (3 / 2 : ℝ) := by
    congr 1
    ring
  rw [hden]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

private lemma rpow_three_halves_sq_bench {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma table1Link_isFeasiblePlacement_zero_of_sq_lt {ys pc : ℝ}
    (hys : 0 < ys) (hpc : 0 < pc)
    (hsq : (2500 * pc) ^ 2 * (ys ^ 2 + 81) ^ 3 < ((189 / 8 : ℝ) * ys) ^ 2) :
    (table1Link ys pc hys hpc.le).IsFeasiblePlacement 0 := by
  rw [AutonomousRISLink.isFeasiblePlacement_iff, table1Link_risPower,
    table1Link_maxHarvestedPower_zero]
  refine ⟨by positivity, ?_⟩
  have hden_pos : 0 < (ys ^ 2 + 81) ^ (3 / 2 : ℝ) := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hpow :
      (2500 * pc * (ys ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 < ((189 / 8 : ℝ) * ys) ^ 2 := by
    rw [mul_pow, rpow_three_halves_sq_bench (by positivity)]
    exact hsq
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow

private lemma table1Link_infeasible_of_lt_sq {ys pc : ℝ}
    (hys : 0 < ys) (hpc : 0 ≤ pc)
    (hsq : ((189 / 8 : ℝ) * ys) ^ 2 < (2500 * pc) ^ 2 * (ys ^ 2 + 81) ^ 3) :
    ¬ ∃ r1h amp, (table1Link ys pc hys hpc).IsFeasibleConfig r1h amp := by
  rintro ⟨r1h, amp, hfeas⟩
  have hplace := (AutonomousRISLink.exists_isFeasiblePlacement_iff (table1Link ys pc hys hpc)).mp
    ⟨r1h, hfeas.isFeasiblePlacement⟩
  rw [table1Link_risPower, table1Link_maxHarvestedPower_zero] at hplace
  have hden_pos : 0 < (ys ^ 2 + 81) ^ (3 / 2 : ℝ) := by positivity
  have hlt := (lt_div_iff₀ hden_pos).mp hplace.2
  have hpow_rhs :
      (2500 * pc * (ys ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 =
        (2500 * pc) ^ 2 * (ys ^ 2 + 81) ^ 3 := by
    rw [mul_pow, rpow_three_halves_sq_bench (by positivity)]
  have hpow :
      ((189 / 8 : ℝ) * ys) ^ 2 < (2500 * pc * (ys ^ 2 + 81) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hpow_rhs]
    exact hsq
  have hle : (189 / 8 : ℝ) * ys < 2500 * pc * (ys ^ 2 + 81) ^ (3 / 2 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow
  linarith

private lemma table1Link_exists_optimal_of_feasible {ys pc : ℝ}
    (hys : 0 < ys) (hpc : 0 ≤ pc)
    (hFeas : (table1Link ys pc hys hpc).IsFeasiblePlacement 0) :
    (table1Link ys pc hys hpc).HasOptimalHalfPlacement := by
  set L := table1Link ys pc hys hpc
  have hFeas' : 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0 :=
    (AutonomousRISLink.isFeasiblePlacement_iff L 0).mp hFeas
  obtain ⟨r1hStar, hMax⟩ := L.exists_isMaxOn_reducedSnrFactor_univ hFeas'
  have hht : L.txHeight = L.rxHeight := rfl
  have hhalf := L.optimal_placement_mem_Icc_half_univ hht hFeas' hMax
  obtain ⟨amp0, h0⟩ := (L.exists_isFeasibleConfig_iff 0).mpr hFeas
  have hprop := L.proposition_problem_solution ⟨0, amp0, h0⟩ hMax
  exact ⟨r1hStar, hhalf, hprop⟩

/-- **Joint Intended-Domain Non-Vacuity (Table 1 at $y_s = 20\text{ m}, P_c = 10\;\mu\text{W}$)**:
All hypotheses of Proposition 1 (`Paper.tex`, lines 773–799) hold simultaneously on the concrete
28 GHz Table 1 millimeter-wave link at $y_s = 20\text{ m}$ and $P_c = 10\;\mu\text{W}$, yielding a
global maximizer $r_{1,h}^* \in [0, 50]\text{ m}$ with $0 < A_{p,l}^*(r_{1,h}^*) < 1$. -/
theorem table1Link_feasible_at_20m_10uW :
    (table1Link 20 (10 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)).HasOptimalHalfPlacement :=
  table1Link_exists_optimal_of_feasible (by norm_num) (by norm_num)
    (table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num))

/-- At $y_s = 30\text{ m}$ and $P_c = 10\;\mu\text{W}$, autonomous operation is infeasible across
all horizontal RIS placements
($P_{\mathrm{RIS}} > M_s H(0) \approx 2500 \times 9.23\;\mu\text{W}$). -/
theorem table1Link_infeasible_at_30m_10uW :
    ¬ ∃ r1h amp,
      (table1Link 30 (10 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)).IsFeasibleConfig r1h amp :=
  table1Link_infeasible_of_lt_sq (by norm_num) (by norm_num) (by norm_num)

/-- At $y_s = 30\text{ m}$ and $P_c = 5\;\mu\text{W}$, autonomous operation is feasible and attains
a global maximum SNR at $r_{1,h}^* \in [0, 50]\text{ m}$. -/
theorem table1Link_feasible_at_30m_5uW :
    (table1Link 30 (5 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)).HasOptimalHalfPlacement :=
  table1Link_exists_optimal_of_feasible (by norm_num) (by norm_num)
    (table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num))

/-- At $y_s = 50\text{ m}$ and $P_c = 5\;\mu\text{W}$, autonomous operation is infeasible across
all horizontal RIS placements
($P_{\mathrm{RIS}} > M_s H(0) \approx 2500 \times 3.60\;\mu\text{W}$). -/
theorem table1Link_infeasible_at_50m_5uW :
    ¬ ∃ r1h amp,
      (table1Link 50 (5 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)).IsFeasibleConfig r1h amp :=
  table1Link_infeasible_of_lt_sq (by norm_num) (by norm_num) (by norm_num)

/-- At $y_s = 50\text{ m}$ and $P_c = 2\;\mu\text{W}$, autonomous operation is feasible and attains
a global maximum SNR at $r_{1,h}^* \in [0, 50]\text{ m}$. -/
theorem table1Link_feasible_at_50m_2uW :
    (table1Link 50 (2 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)).HasOptimalHalfPlacement :=
  table1Link_exists_optimal_of_feasible (by norm_num) (by norm_num)
    (table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num))

/-- **Reciprocity-vs-Asymmetry Benchmark Witness (Section VI)**:
At $y_s = 20\text{ m}$ and $P_c = 10\;\mu\text{W}$, placing the RIS abreast of TX ($r_{1,h} = 0$)
is energy-harvesting feasible ($P_{\mathrm{RIS}} = 25\;\mathrm{mW} < M_s H(0) \approx
43.0\;\mathrm{mW}$), whereas reversing TX and RX places the RIS $100\text{ m}$ from the new TX
($M_s H_{\mathrm{swap}}(100) \approx 0.45\;\mathrm{mW} \le 25\;\mathrm{mW}$), rendering reverse
operation infeasible despite identical reciprocal SNR. -/
theorem table1Link_asymmetry_at_20m_10uW :
    let L := table1Link 20 (10 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    L.IsFeasiblePlacement 0 ∧
      ¬ ∃ amp, L.swapTxRx.IsFeasibleConfig (L.txRxHorizDist - 0) amp := by
  intro L
  have hFwd : L.IsFeasiblePlacement 0 :=
    table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hFwd, L.not_exists_isFeasibleConfig_swapTxRx_of_lt ?_⟩
  rw [AutonomousRISLink.maxHarvestedPower_eq, table1Link_risPower,
    AutonomousRISLink.totalElements_def, AutonomousRISLink.txMaxGain_def, parabolicMaxGain_def]
  change
    4 * ((50 * 50 : ℕ) : ℝ) * (6 / 10 : ℝ) * ((3 / 280 : ℝ) / (4 * Real.pi)) ^ 2 * 1 *
        ((7 / 10 : ℝ) * (Real.pi * (3 / 10 : ℝ) / (3 / 280 : ℝ)) ^ 2) * 20 /
      ((100 - 0 : ℝ) ^ 2 + 20 ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ) ≤
    2500 * (10 * 10 ^ (-6 : ℝ))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_pos : (0 : ℝ) < ((100 - 0 : ℝ) ^ 2 + 20 ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
    positivity
  have hsimp :
      4 * ((50 * 50 : ℕ) : ℝ) * (6 / 10 : ℝ) * ((3 / 280 : ℝ) / (4 * Real.pi)) ^ 2 * 1 *
          ((7 / 10 : ℝ) * (Real.pi * (3 / 10 : ℝ) / (3 / 280 : ℝ)) ^ 2) * 20 =
        (189 / 8 : ℝ) * 20 := by
    field_simp
    norm_num
  rw [hsimp, div_le_iff₀ hden_pos]
  have hpow_rhs :
      (2500 * (10 * 10 ^ (-6 : ℝ)) *
          ((100 - 0 : ℝ) ^ 2 + 20 ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ)) ^ 2 =
        (2500 * (10 * 10 ^ (-6 : ℝ))) ^ 2 *
          ((100 - 0 : ℝ) ^ 2 + 20 ^ 2 + (12 - 3 : ℝ) ^ 2) ^ 3 := by
    rw [mul_pow, rpow_three_halves_sq_bench (by positivity)]
  have hpow :
      ((189 / 8 : ℝ) * 20) ^ 2 ≤
        (2500 * (10 * 10 ^ (-6 : ℝ)) *
          ((100 - 0 : ℝ) ^ 2 + 20 ^ 2 + (12 - 3 : ℝ) ^ 2) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hpow_rhs]
    norm_num
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hpow

/-- **Joint Intended-Domain Monotonicity and Lagrangian Witness (Section V & Appendix)**:
On concrete 28 GHz Table 1 millimeter-wave links $(y_s, P_c) \in \{(20\text{ m}, 5\;\mu\text{W}),
(20\text{ m}, 10\;\mu\text{W}), (30\text{ m}, 10\;\mu\text{W})\}$, instantiates strict
$y_s$-monotonicity of $M_s H(0)$, strict $P_c$-monotonicity of $A_{p,l}^*(0)$ and optimal SNR
$\rho_s^*$, inward placement shift $r_2 \le r_1$, and Appendix Lagrangian stationarity at $r_{1,h}
= 0$ with negative multiplier $\mu < 0$. -/
theorem table1Link_monotonicity_and_lagrangian_witness :
    let L1 := table1Link 20 (5 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    let L2 := table1Link 20 (10 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    let L3 := table1Link 30 (10 * 10 ^ (-6 : ℝ)) (by norm_num) (by norm_num)
    L3.maxHarvestedPower 0 < L2.maxHarvestedPower 0 ∧
      L2.optAmp 0 < L1.optAmp 0 ∧
      (∃ r1 r2 : ℝ,
        IsMaxOn L1.reducedSnrFactor Set.univ r1 ∧
        IsMaxOn L2.reducedSnrFactor Set.univ r2 ∧
        L2.snr r2 (fun _ _ ↦ L2.optAmp r2) (L2.optPhase r2) <
          L1.snr r1 (fun _ _ ↦ L1.optAmp r1) (L1.optPhase r1) ∧
        r2 ≤ r1) ∧
      (L2.IsFeasibleConfig 0 (fun _ _ ↦ L2.optAmp 0) ∧
        ∃ mu : ℝ, mu < 0 ∧
          ∀ p l,
            deriv
              (fun x : ℝ ↦
                L2.risLagrangian 0
                  (Function.update (fun _ _ ↦ L2.optAmp 0) p
                    (Function.update (fun _ ↦ L2.optAmp 0) l x))
                  mu)
              (L2.optAmp 0) = 0) := by
  intro L1 L2 L3
  have hMs12 : L1.totalElements = L2.totalElements := by
    rw [AutonomousRISLink.totalElements_def, AutonomousRISLink.totalElements_def]
    rfl
  have hMs23 : L2.totalElements = L3.totalElements := by
    rw [AutonomousRISLink.totalElements_def, AutonomousRISLink.totalElements_def]
    rfl
  have hGt12 : L1.txMaxGain = L2.txMaxGain := by
    rw [AutonomousRISLink.txMaxGain_def, AutonomousRISLink.txMaxGain_def]
    rfl
  have hGt23 : L2.txMaxGain = L3.txMaxGain := by
    rw [AutonomousRISLink.txMaxGain_def, AutonomousRISLink.txMaxGain_def]
    rfl
  have hGr12 : L1.rxMaxGain = L2.rxMaxGain := by
    rw [AutonomousRISLink.rxMaxGain_def, AutonomousRISLink.rxMaxGain_def]
    rfl
  have hnoise12 : L1.noisePowerWatts = L2.noisePowerWatts := by
    rw [AutonomousRISLink.noisePowerWatts_def, AutonomousRISLink.noisePowerWatts_def]
    rfl
  have hmax12 : ∀ r1h, L1.maxHarvestedPower r1h = L2.maxHarvestedPower r1h := fun r1h ↦ by
    rw [L1.maxHarvestedPower_eq, L2.maxHarvestedPower_eq, hMs12, hGt12]
    rfl
  have hris12 : L1.risPower < L2.risPower := by
    dsimp only [L1, L2]
    rw [table1Link_risPower, table1Link_risPower]
    norm_num
  have hFeas1_0 : L1.IsFeasiblePlacement 0 :=
    table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num)
  have hFeas2_0 : L2.IsFeasiblePlacement 0 :=
    table1Link_isFeasiblePlacement_zero_of_sq_lt (by norm_num) (by norm_num) (by norm_num)
  have hMaxHarv : L3.maxHarvestedPower 0 < L2.maxHarvestedPower 0 :=
    AutonomousRISLink.maxHarvestedPower_lt_of_risPerpDist_lt L2 L3
      hMs23 rfl rfl rfl hGt23 rfl (by change (20 : ℝ) < 30; norm_num)
      (by change (0 : ℝ) ^ 2 + (12 - 3 : ℝ) ^ 2 ≤ 2 * 20 ^ 2; norm_num)
  have hOptAmp : L2.optAmp 0 < L1.optAmp 0 :=
    AutonomousRISLink.optAmp_lt_of_risPower_lt L1 L2 hmax12 hris12 hFeas2_0
  have hOptPlace :
      ∃ r1 r2 : ℝ,
        IsMaxOn L1.reducedSnrFactor Set.univ r1 ∧
        IsMaxOn L2.reducedSnrFactor Set.univ r2 ∧
        L2.snr r2 (fun _ _ ↦ L2.optAmp r2) (L2.optPhase r2) <
          L1.snr r1 (fun _ _ ↦ L1.optAmp r1) (L1.optPhase r1) ∧
        r2 ≤ r1 := by
    have hFeas1' : 0 < L1.risPower ∧ L1.risPower < L1.maxHarvestedPower 0 :=
      (L1.isFeasiblePlacement_iff 0).mp hFeas1_0
    have hFeas2' : 0 < L2.risPower ∧ L2.risPower < L2.maxHarvestedPower 0 :=
      (L2.isFeasiblePlacement_iff 0).mp hFeas2_0
    obtain ⟨r1, hr1_max⟩ := L1.exists_isMaxOn_reducedSnrFactor_univ hFeas1'
    obtain ⟨r2, hr2_max⟩ := L2.exists_isMaxOn_reducedSnrFactor_univ hFeas2'
    have hr2_half : 0 ≤ r2 ∧ r2 ≤ L2.txRxHorizDist / 2 :=
      L2.optimal_placement_mem_Icc_half_univ rfl hFeas2' hr2_max
    have hr2_le : r2 ≤ L1.txRxHorizDist := by
      have hrh2 : L2.txRxHorizDist = 100 := rfl
      have hrh1 : L1.txRxHorizDist = 100 := rfl
      linarith [hr2_half.2]
    have hFeas2_r2 : L2.IsFeasiblePlacement r2 := by
      have hr0_pos : 0 < L2.reducedSnrFactor 0 :=
        (L2.reducedSnrFactor_pos_iff hFeas2'.1).mpr hFeas2_0
      exact (L2.reducedSnrFactor_pos_iff hFeas2'.1).mp
        (lt_of_lt_of_le hr0_pos (hr2_max (Set.mem_univ 0)))
    have hsnr_lt :
        L2.snr r2 (fun _ _ ↦ L2.optAmp r2) (L2.optPhase r2) <
          L1.snr r1 (fun _ _ ↦ L1.optAmp r1) (L1.optPhase r1) :=
      AutonomousRISLink.max_snr_lt_of_risPower_lt L1 L2
        rfl rfl rfl rfl rfl rfl hGt12 hGr12 hnoise12 hMs12 hmax12 hris12
        Set.univ (Set.mem_univ r2) hFeas2_r2 hr1_max
    have hr_le : r2 ≤ r1 :=
      AutonomousRISLink.optimal_placement_le_of_risPower_lt L1 L2
        rfl rfl rfl rfl hnoise12 hmax12 hris12
        Set.univ (Set.mem_univ r1) (Set.mem_univ r2) hr2_le hr1_max hr2_max
    exact ⟨r1, r2, hr1_max, hr2_max, hsnr_lt, hr_le⟩
  have hLag := L2.exists_lagrange_multiplier_optAmp hFeas2_0
  exact ⟨hMaxHarv, hOptAmp, hOptPlace, hLag⟩

end Table1Benchmark

end Papers.arxiv_2105_00163
