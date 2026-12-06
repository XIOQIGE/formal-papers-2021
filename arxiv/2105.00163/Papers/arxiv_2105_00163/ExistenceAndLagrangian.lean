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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2105_00163.Optimization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Global Existence, Appendix Lagrangian Stationarity, and Constraint Tightness

This module establishes continuity and global existence of optimal horizontal placements for the
reduced SNR objective $G(r_{1,h})$, proves the repaired Appendix Lagrangian first-order
stationarity characterization (Eq. (19)), and proves strict
SNR improvement under excess harvested power together with tightness of the inequality-constrained
energy-harvesting formulation (`arXiv:2105.00163v1`, Section IV.C and Appendix).

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink.continuous_reducedSnrFactor`: continuity of
  $G(r_{1,h})$ on $\mathbb{R}$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.exists_isMaxOn_reducedSnrFactor_Icc`,
  `exists_isMaxOn_reducedSnrFactor_univ`, `exists_global_optimal_config`: existence of global
  maximizers on $[0, r_h]$ and $\mathbb{R}$ across the entire feasible power regime
  $0 < P_{\mathrm{RIS}} < P_{\mathrm{harv}}^{\max}(0)$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.risLagrangian`, `risLagrangian_def`,
  `hasDerivAt_risLagrangian`, `eq_optAmp_of_lagrangian_stationary`,
  `exists_lagrange_multiplier_optAmp`: repaired Appendix Lagrangian, exact partial derivatives,
  and necessary/sufficient first-order stationarity at $A_{p,l}^*(r_{1,h})$ with $\mu < 0$.
- `Papers.arxiv_2105_00163.AutonomousRISLink.exists_strictly_larger_snr_of_harvestedPower_gt`,
  `harvestedPower_eq_of_isMax_inequality_constrained`: strict SNR improvement whenever
  $P_{\mathrm{harv}} > P_{\mathrm{RIS}}$ and equality tightness at any maximizer of the relaxed
  inequality-constrained problem.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section IV.C (`exists_isMaxOn_reducedSnrFactor_Icc`, `exists_isMaxOn_reducedSnrFactor_univ`,
  `exists_global_optimal_config`, Proposition 1).
- Appendix (`risLagrangian`, `hasDerivAt_risLagrangian`, `eq_optAmp_of_lagrangian_stationary`,
  `exists_lagrange_multiplier_optAmp`, `exists_strictly_larger_snr_of_harvestedPower_gt`,
  `harvestedPower_eq_of_isMax_inequality_constrained`, Eq. (18)–(19)).

## Formalization notes

In the Appendix reformulation (`Paper.tex`, Eq. (18),
lines 874–878), the harvested-power constraint prints $H(r_{1,h}) \sum_{p,l} A_{p,l}^2 =
P_{\mathrm{RIS}}$ rather than $H(r_{1,h}) \sum_{p,l} (1 - A_{p,l}^2) = P_{\mathrm{RIS}}$.
Here `risLagrangian` uses the repaired $(1 - A_{p,l}^2)$ term, and a counterexample to the
literal printed constraint is formalized in `Papers/arxiv_2105_00163/Errata.lean` (see also
`Papers/arxiv_2105_00163/README.md`).
-/

public section

namespace Papers.arxiv_2105_00163

/-! ### 1. Continuity and Global Existence of Optimal RIS Placements -/

section Existence

variable (L : AutonomousRISLink)

/-- Continuity of $G(r_{1,h})$ on $\mathbb{R}$. -/
lemma AutonomousRISLink.continuous_reducedSnrFactor : Continuous L.reducedSnrFactor := by
  have hci_eq :
      (fun r1h : ℝ ↦ Real.cos (L.incidenceAngle r1h)) =
        fun r1h : ℝ ↦
          L.risPerpDist / √(r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) :=
    funext fun r1h ↦ by rw [L.cos_incidenceAngle_eq, L.txCenterDist_def]
  have hcr_eq :
      (fun r1h : ℝ ↦ Real.cos (L.departureAngle r1h)) =
        fun r1h : ℝ ↦
          L.risPerpDist /
            √((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) :=
    funext fun r1h ↦ by rw [L.cos_departureAngle_eq, L.rxCenterDist_def]
  have hci_cont : Continuous fun r1h : ℝ ↦ Real.cos (L.incidenceAngle r1h) := by
    rw [hci_eq]
    refine continuous_const.div (Continuous.sqrt (by fun_prop)) fun r1h ↦ ?_
    have hy := L.risPerpDist_pos
    positivity
  have hcr_cont : Continuous fun r1h : ℝ ↦ Real.cos (L.departureAngle r1h) := by
    rw [hcr_eq]
    refine continuous_const.div (Continuous.sqrt (by fun_prop)) fun r1h ↦ ?_
    have hy := L.risPerpDist_pos
    positivity
  have hred_eq :
      L.reducedSnrFactor =
        fun r1h : ℝ ↦
          (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts)) *
            (1 -
              L.risPower * (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) /
                (4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
                  L.txPower * L.txMaxGain * Real.cos (L.incidenceAngle r1h))) :=
    funext L.reducedSnrFactor_def
  rw [hred_eq]
  refine Continuous.mul ?_ (continuous_const.sub ?_)
  · refine (hci_cont.mul hcr_cont).div (by fun_prop) fun r1h ↦ ?_
    have hy := L.risPerpDist_pos
    have hn := L.noisePowerWatts_pos
    positivity
  · refine (continuous_const.mul (by fun_prop)).div (continuous_const.mul hci_cont) fun r1h ↦ ?_
    have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
    have hec := L.convEff_pos
    have hlam := L.wavelength_pos
    have hpi := Real.pi_pos
    have hPt := L.txPower_pos
    have hGt := L.txMaxGain_pos
    have hci := L.cos_incidenceAngle_pos r1h
    positivity

/-- Existence of a feasible maximizer $r_{1,h}^* \in [0, r_h]$ of $G(r_{1,h})$ whenever
$0 < P_{\mathrm{RIS}} < M_s H(0)$. -/
theorem AutonomousRISLink.exists_isMaxOn_reducedSnrFactor_Icc
    (hFeas : 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0) :
    ∃ r1hStar ∈ Set.Icc 0 L.txRxHorizDist,
      L.IsFeasiblePlacement r1hStar ∧
        IsMaxOn L.reducedSnrFactor (Set.Icc 0 L.txRxHorizDist) r1hStar := by
  have hne : (Set.Icc 0 L.txRxHorizDist).Nonempty := ⟨0, le_rfl, L.txRxHorizDist_pos.le⟩
  obtain ⟨r1hStar, hr1hStar_mem, hr1hStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne L.continuous_reducedSnrFactor.continuousOn
  have hr0_mem : (0 : ℝ) ∈ Set.Icc 0 L.txRxHorizDist := ⟨le_rfl, L.txRxHorizDist_pos.le⟩
  have hr0_pos : 0 < L.reducedSnrFactor 0 :=
    (L.reducedSnrFactor_pos_iff hFeas.1).mpr ((L.isFeasiblePlacement_iff 0).mpr hFeas)
  have hStar_pos : 0 < L.reducedSnrFactor r1hStar := lt_of_lt_of_le hr0_pos (hr1hStar_max hr0_mem)
  exact ⟨r1hStar, hr1hStar_mem, (L.reducedSnrFactor_pos_iff hFeas.1).mp hStar_pos, hr1hStar_max⟩

/-- Existence of an unconstrained global maximizer $r_{1,h}^* \in \mathbb{R}$ of $G(r_{1,h})$
whenever $0 < P_{\mathrm{RIS}} < M_s H(0)$. -/
theorem AutonomousRISLink.exists_isMaxOn_reducedSnrFactor_univ
    (hFeas : 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0) :
    ∃ r1hStar : ℝ, IsMaxOn L.reducedSnrFactor Set.univ r1hStar := by
  rcases hFeas with ⟨hris_pos, hlt_max⟩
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
  set B : ℝ := (C / L.risPower) ^ (1 / 3 : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hne : (Set.Icc (-B) B).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨r1hStar, _, hr1hStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne L.continuous_reducedSnrFactor.continuousOn
  refine ⟨r1hStar, fun r1h _ ↦ ?_⟩
  by_cases hr1h_mem : r1h ∈ Set.Icc (-B) B
  · exact hr1hStar_max hr1h_mem
  · have hr0_mem : (0 : ℝ) ∈ Set.Icc (-B) B := ⟨by linarith, by linarith⟩
    have hr0_pos : 0 < L.reducedSnrFactor 0 :=
      (L.reducedSnrFactor_pos_iff hris_pos).mpr
        ((L.isFeasiblePlacement_iff 0).mpr ⟨hris_pos, hlt_max⟩)
    have hStar_pos : 0 < L.reducedSnrFactor r1hStar := lt_of_lt_of_le hr0_pos (hr1hStar_max hr0_mem)
    have hB_lt_abs : B < |r1h| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr1h_mem
      rcases hr1h_mem with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hB_le_sq : B ^ 2 ≤ r1h ^ 2 := by
      rw [← sq_abs r1h]
      exact sq_le_sq' (by linarith) hB_lt_abs.le
    have hCB_lt : (C / L.risPower) ^ (1 / 3 : ℝ) < B := lt_add_one _
    have hCB_nonneg : 0 ≤ (C / L.risPower) ^ (1 / 3 : ℝ) := by positivity
    have hpow3 : C / L.risPower < B ^ 3 := by
      calc
        C / L.risPower = ((C / L.risPower) ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        _ < B ^ 3 := pow_lt_pow_left₀ hCB_lt hCB_nonneg (by norm_num)
    set d : ℝ := r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2
    have hy := L.risPerpDist_pos
    have hd_pos : 0 < d := by positivity
    have hB2_lt_d : B ^ 2 < d := by
      have hy2 : 0 < L.risPerpDist ^ 2 := sq_pos_of_pos hy
      have hz2 : 0 ≤ (L.risHeight - L.txHeight) ^ 2 := sq_nonneg _
      linarith
    have hB3_lt_d32 : B ^ 3 < d ^ (3 / 2 : ℝ) := by
      calc
        B ^ 3 = (B ^ 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        _ < d ^ (3 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) hB2_lt_d (by norm_num)
    have hmax_lt : L.maxHarvestedPower r1h < L.risPower := by
      rw [L.maxHarvestedPower_eq]
      change C / d ^ (3 / 2 : ℝ) < L.risPower
      rw [div_lt_iff₀ (by positivity)]
      have h1 : C < B ^ 3 * L.risPower := (div_lt_iff₀ hris_pos).mp hpow3
      nlinarith
    have hr1h_neg : L.reducedSnrFactor r1h < 0 := by
      rw [L.reducedSnrFactor_eq]
      have hci := L.cos_incidenceAngle_pos r1h
      have hcr := L.cos_departureAngle_pos r1h
      have hn := L.noisePowerWatts_pos
      have hpref :
          0 <
            Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts) := by
        positivity
      have hsub_neg : 1 - L.risPower / L.maxHarvestedPower r1h < 0 := by
        linarith [(one_lt_div (L.maxHarvestedPower_pos r1h)).mpr hmax_lt]
      exact mul_neg_of_pos_of_neg hpref hsub_neg
    exact (hr1h_neg.trans hStar_pos).le

/-- Existence of a globally optimal feasible placement and RIS configuration on $\mathbb{R}$
whenever $0 < P_{\mathrm{RIS}} < M_s H(0)$. -/
theorem AutonomousRISLink.exists_global_optimal_config
    (hFeas : 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0) :
    ∃ r1hStar : ℝ,
      IsMaxOn L.reducedSnrFactor Set.univ r1hStar ∧
        L.IsFeasibleConfig r1hStar (fun _ _ ↦ L.optAmp r1hStar) ∧
        ∀ r1h amp phase, L.IsFeasibleConfig r1h amp →
          L.snr r1h amp phase ≤
            L.snr r1hStar (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar) := by
  obtain ⟨r1hStar, hMax⟩ := L.exists_isMaxOn_reducedSnrFactor_univ hFeas
  have hFeas0 : L.IsFeasiblePlacement 0 := (L.isFeasiblePlacement_iff 0).mpr hFeas
  have hSol :=
    L.proposition_problem_solution
      ⟨0, fun _ _ ↦ L.optAmp 0, L.isFeasibleConfig_optAmp hFeas0⟩ hMax
  exact ⟨r1hStar, hMax, hSol.1, hSol.2⟩

end Existence

/-! ### 2. Appendix Lagrangian Stationarity and Inequality-Constraint Equivalence -/

section AppendixAndRelaxation

variable (L : AutonomousRISLink)

private lemma sq_sum_prod_le_card_mul_sum_sq {mx my : ℕ} (f : Fin mx → Fin my → ℝ) :
    (∑ p : Fin mx, ∑ l : Fin my, f p l) ^ 2 ≤
      ((mx * my : ℕ) : ℝ) * ∑ p : Fin mx, ∑ l : Fin my, f p l ^ 2 := by
  have hcs :=
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin mx × Fin my)))
      (f := fun x : Fin mx × Fin my ↦ f x.1 x.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcs
  simpa only [Fintype.sum_prod_type] using hcs

/-- Repaired Appendix Lagrangian (Eq. (19)):
$\Lambda(r_{1,h}, \mathbf{A}, \mu) = F(r_{1,h})\left(\sum_{p,l} A_{p,l}\right)^2 -
\mu\left(H(r_{1,h})\sum_{p,l}(1 - A_{p,l}^2) - P_{\mathrm{RIS}}\right)$. -/
noncomputable def AutonomousRISLink.risLagrangian (r1h : ℝ)
    (amp : Fin L.mx → Fin L.my → ℝ) (mu : ℝ) : ℝ :=
  L.cophasedPositionCoeff r1h * (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 -
    mu * (L.perRuHarvestedCoeff r1h * ∑ p : Fin L.mx, ∑ l : Fin L.my, (1 - amp p l ^ 2) -
      L.risPower)

lemma AutonomousRISLink.risLagrangian_def (r1h : ℝ)
    (amp : Fin L.mx → Fin L.my → ℝ) (mu : ℝ) :
    L.risLagrangian r1h amp mu =
      L.cophasedPositionCoeff r1h * (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 -
        mu * (L.perRuHarvestedCoeff r1h * ∑ p : Fin L.mx, ∑ l : Fin L.my, (1 - amp p l ^ 2) -
          L.risPower) := by
  rfl

/-- Exact partial derivative of `risLagrangian` with respect to $A_{p_0, l_0}$. -/
lemma AutonomousRISLink.hasDerivAt_risLagrangian (r1h : ℝ)
    (amp : Fin L.mx → Fin L.my → ℝ) (mu : ℝ) (p0 : Fin L.mx) (l0 : Fin L.my) :
    HasDerivAt
      (fun x : ℝ ↦
        L.risLagrangian r1h (Function.update amp p0 (Function.update (amp p0) l0 x)) mu)
      (2 * L.cophasedPositionCoeff r1h * (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) +
        2 * mu * L.perRuHarvestedCoeff r1h * amp p0 l0)
      (amp p0 l0) := by
  let S1 : ℝ :=
    (∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my, amp p l) +
      ∑ l ∈ Finset.univ.erase l0, amp p0 l
  let S2 : ℝ :=
    (∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my, (1 - amp p l ^ 2)) +
      ∑ l ∈ Finset.univ.erase l0, (1 - amp p0 l ^ 2)
  have hsum1 :
      ∀ x : ℝ,
        (∑ p : Fin L.mx, ∑ l : Fin L.my,
          Function.update amp p0 (Function.update (amp p0) l0 x) p l) = S1 + x := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0), Function.update_self]
    have hinner :
        (∑ l : Fin L.my, Function.update (amp p0) l0 x l) =
          x + ∑ l ∈ Finset.univ.erase l0, amp p0 l := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have houter :
        (∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my,
          Function.update amp p0 (Function.update (amp p0) l0 x) p l) =
          ∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my, amp p l := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hinner, houter]
    dsimp [S1]
    ring
  have hsum2 :
      ∀ x : ℝ,
        (∑ p : Fin L.mx, ∑ l : Fin L.my,
          (1 - Function.update amp p0 (Function.update (amp p0) l0 x) p l ^ 2)) =
          S2 + (1 - x ^ 2) := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0), Function.update_self]
    have hinner :
        (∑ l : Fin L.my, (1 - Function.update (amp p0) l0 x l ^ 2)) =
          (1 - x ^ 2) + ∑ l ∈ Finset.univ.erase l0, (1 - amp p0 l ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l0), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have houter :
        (∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my,
          (1 - Function.update amp p0 (Function.update (amp p0) l0 x) p l ^ 2)) =
          ∑ p ∈ Finset.univ.erase p0, ∑ l : Fin L.my, (1 - amp p l ^ 2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hinner, houter]
    dsimp [S2]
    ring
  have hlag_eq :
      (fun x : ℝ ↦
          L.risLagrangian r1h (Function.update amp p0 (Function.update (amp p0) l0 x)) mu) =
        fun x : ℝ ↦
          L.cophasedPositionCoeff r1h * (S1 + x) ^ 2 -
            mu * (L.perRuHarvestedCoeff r1h * (S2 + (1 - x ^ 2)) - L.risPower) := by
    ext x
    rw [L.risLagrangian_def, hsum1 x, hsum2 x]
  rw [hlag_eq]
  have hd1 : HasDerivAt (fun x : ℝ ↦ S1 + x) 1 (amp p0 l0) := by
    simpa using (hasDerivAt_id (amp p0 l0)).const_add S1
  have hd1_sq : HasDerivAt (fun x : ℝ ↦ (S1 + x) ^ 2) (2 * (S1 + amp p0 l0) ^ 1 * 1) (amp p0 l0) :=
    hd1.pow 2
  have hd2 :
      HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * (amp p0 l0) ^ (2 - 1) * 1) (amp p0 l0) :=
    (hasDerivAt_const (amp p0 l0) 1).sub ((hasDerivAt_id (amp p0 l0)).pow 2)
  have hd_full :=
    (hd1_sq.const_mul (L.cophasedPositionCoeff r1h)).sub
      (((hd2.const_add S2).const_mul (L.perRuHarvestedCoeff r1h)).sub_const L.risPower |>.const_mul
        mu)
  have hS1_val : S1 + amp p0 l0 = ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l := by
    simpa [Function.update_eq_self] using (hsum1 (amp p0 l0)).symm
  convert hd_full using 1
  rw [hS1_val]
  ring

/-- Appendix first-order stationarity: if every coordinate partial derivative of `risLagrangian`
vanishes at `(amp, mu)`, $P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}) = P_{\mathrm{RIS}}$, and
$A_{p,l} \in (0, 1)$, then $\mu < 0$ and $A_{p,l} = A_{p,l}^*(r_{1,h})$ for all $(p, l)$. -/
theorem AutonomousRISLink.eq_optAmp_of_lagrangian_stationary {r1h : ℝ}
    {amp : Fin L.mx → Fin L.my → ℝ} {mu : ℝ}
    (hamp_bounds : ∀ p l, 0 < amp p l ∧ amp p l < 1)
    (hharv : L.harvestedPower r1h amp = L.risPower)
    (hstat :
      ∀ p l,
        deriv
          (fun x : ℝ ↦
            L.risLagrangian r1h (Function.update amp p (Function.update (amp p) l x)) mu)
          (amp p l) = 0) :
    mu < 0 ∧ ∀ p l, amp p l = L.optAmp r1h := by
  have hstat' :
      ∀ p l,
        2 * L.cophasedPositionCoeff r1h * (∑ p' : Fin L.mx, ∑ l' : Fin L.my, amp p' l') +
          2 * mu * L.perRuHarvestedCoeff r1h * amp p l = 0 := by
    intro p l
    rw [← (L.hasDerivAt_risLagrangian r1h amp mu p l).deriv]
    exact hstat p l
  let p0 : Fin L.mx := ⟨0, L.mx_pos⟩
  let l0 : Fin L.my := ⟨0, L.my_pos⟩
  have hF : 0 < L.cophasedPositionCoeff r1h := L.cophasedPositionCoeff_pos r1h
  have hH_pos : 0 < L.perRuHarvestedCoeff r1h := L.perRuHarvestedCoeff_pos r1h
  have ha0_pos : 0 < amp p0 l0 := (hamp_bounds p0 l0).1
  have hsum_pos : 0 < ∑ p' : Fin L.mx, ∑ l' : Fin L.my, amp p' l' :=
    Finset.sum_pos
      (fun p' _ ↦ Finset.sum_pos (fun l' _ ↦ (hamp_bounds p' l').1) ⟨l0, Finset.mem_univ _⟩)
      ⟨p0, Finset.mem_univ _⟩
  have hmu_neg : mu < 0 := by
    have h0 := hstat' p0 l0
    have h1 : 0 < L.cophasedPositionCoeff r1h * (∑ p' : Fin L.mx, ∑ l' : Fin L.my, amp p' l') :=
      mul_pos hF hsum_pos
    have h2 : 0 < L.perRuHarvestedCoeff r1h * amp p0 l0 := mul_pos hH_pos ha0_pos
    nlinarith
  have hcoeff_ne : 2 * mu * L.perRuHarvestedCoeff r1h ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hmu_neg.ne) hH_pos.ne'
  have hall_eq : ∀ p l, amp p l = amp p0 l0 := by
    intro p l
    have hp := hstat' p l
    have h0 := hstat' p0 l0
    have hdiff : (2 * mu * L.perRuHarvestedCoeff r1h) * (amp p l - amp p0 l0) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with hzero | hsub
    · exact False.elim (hcoeff_ne hzero)
    · exact sub_eq_zero.mp hsub
  set a0 : ℝ := amp p0 l0
  have hconst : amp = fun _ _ ↦ a0 := funext fun p ↦ funext fun l ↦ hall_eq p l
  have hharv0 : L.harvestedPower r1h (fun _ _ ↦ a0) = L.risPower := by
    simpa [hconst] using hharv
  rw [L.harvestedPower_const] at hharv0
  have ha0_sq : a0 ^ 2 = 1 - L.risPower / L.maxHarvestedPower r1h := by
    have hmax_ne : L.maxHarvestedPower r1h ≠ 0 := (L.maxHarvestedPower_pos r1h).ne'
    field_simp [hmax_ne] at hharv0 ⊢
    linarith
  have ha0_opt : a0 = L.optAmp r1h := by
    rw [L.optAmp_eq_sqrt, ← ha0_sq, Real.sqrt_sq ha0_pos.le]
  exact ⟨hmu_neg, fun p l ↦ by rw [hall_eq p l, ha0_opt]⟩

/-- Feasibility of the optimal uniform amplitude `fun _ _ ↦ L.optAmp r1h` together with the
existence of a negative Lagrange multiplier making it a stationary point of `risLagrangian`. -/
theorem AutonomousRISLink.exists_lagrange_multiplier_optAmp {r1h : ℝ}
    (h : L.IsFeasiblePlacement r1h) :
    L.IsFeasibleConfig r1h (fun _ _ ↦ L.optAmp r1h) ∧
      ∃ mu : ℝ, mu < 0 ∧
        ∀ p l,
          deriv
            (fun x : ℝ ↦
              L.risLagrangian r1h
                (Function.update (fun _ _ ↦ L.optAmp r1h) p
                  (Function.update (fun _ ↦ L.optAmp r1h) l x))
                mu)
            (L.optAmp r1h) = 0 := by
  refine ⟨L.isFeasibleConfig_optAmp h, ?_⟩
  let mu : ℝ :=
    -(L.cophasedPositionCoeff r1h * (L.totalElements : ℝ)) / L.perRuHarvestedCoeff r1h
  have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
  have hF : 0 < L.cophasedPositionCoeff r1h := L.cophasedPositionCoeff_pos r1h
  have hH : 0 < L.perRuHarvestedCoeff r1h := L.perRuHarvestedCoeff_pos r1h
  have hmu_neg : mu < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hF hMs)) hH
  refine ⟨mu, hmu_neg, fun p l ↦ ?_⟩
  rw [(L.hasDerivAt_risLagrangian r1h (fun _ _ ↦ L.optAmp r1h) mu p l).deriv]
  have hsum :
      (∑ _p : Fin L.mx, ∑ _l : Fin L.my, L.optAmp r1h) = (L.totalElements : ℝ) * L.optAmp r1h := by
    simp [AutonomousRISLink.totalElements_def, mul_assoc]
  rw [hsum]
  dsimp [mu]
  have hH_ne : L.perRuHarvestedCoeff r1h ≠ 0 := hH.ne'
  field_simp [hH_ne]
  ring

/-- Strict SNR improvement under excess harvested power: if $0 < P_{\mathrm{RIS}} <
P_{\mathrm{harv}}(r_{1,h}, \mathbf{A})$ and $A_{p,l} \in (0, 1)$, then `L.optAmp r1h`
achieves equality $P_{\mathrm{harv}} = P_{\mathrm{RIS}}$ and strictly higher SNR than
`(amp, phase)`. -/
theorem AutonomousRISLink.exists_strictly_larger_snr_of_harvestedPower_gt {r1h : ℝ}
    {amp phase : Fin L.mx → Fin L.my → ℝ} (hris : 0 < L.risPower)
    (hamp : ∀ p l, 0 < amp p l ∧ amp p l < 1)
    (hgt : L.risPower < L.harvestedPower r1h amp) :
    L.IsFeasibleConfig r1h (fun _ _ ↦ L.optAmp r1h) ∧
      L.snr r1h amp phase < L.snr r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h) := by
  have hPlace : L.IsFeasiblePlacement r1h :=
    (L.isFeasiblePlacement_iff r1h).mpr
      ⟨hris, hgt.trans (L.harvestedPower_lt_maxHarvestedPower_of_mem_Ioo r1h hamp)⟩
  refine ⟨L.isFeasibleConfig_optAmp hPlace, ?_⟩
  have hpos_amp : ∀ p l, 0 ≤ amp p l := fun p l ↦ (hamp p l).1.le
  have htri :
      ‖L.arrayFactor r1h amp phase‖ ^ 2 ≤ (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (L.norm_arrayFactor_le r1h hpos_amp phase) 2
  have hcs :
      (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 ≤
        (L.totalElements : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 := by
    rw [AutonomousRISLink.totalElements_def]
    exact sq_sum_prod_le_card_mul_sum_sq amp
  have hH : 0 < L.perRuHarvestedCoeff r1h := L.perRuHarvestedCoeff_pos r1h
  have hsum_lt :
      ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 <
        (L.totalElements : ℝ) - L.risPower / L.perRuHarvestedCoeff r1h := by
    rw [L.harvestedPower_eq_sum_sq] at hgt
    field_simp [hH.ne'] at hgt ⊢
    linarith
  have hMs_pos : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
  have haf_lt :
      ‖L.arrayFactor r1h amp phase‖ ^ 2 <
        (L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1h) := by
    refine (htri.trans hcs).trans_lt ?_
    have hmul :
        (L.totalElements : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 <
          (L.totalElements : ℝ) *
            ((L.totalElements : ℝ) - L.risPower / L.perRuHarvestedCoeff r1h) :=
      mul_lt_mul_of_pos_left hsum_lt hMs_pos
    refine hmul.trans_eq ?_
    rw [L.maxHarvestedPower_def]
    field_simp [hMs_pos.ne', hH.ne']
  rw [L.snr_optConfig_eq hPlace, L.reducedSnrFactor_eq]
  have hpref : 0 < L.cophasedPositionCoeff r1h := L.cophasedPositionCoeff_pos r1h
  rw [L.cophasedPositionCoeff_def] at hpref
  calc
    L.snr r1h amp phase
      = (16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
            (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts))) *
          ‖L.arrayFactor r1h amp phase‖ ^ 2 := by
        rw [L.snr_eq_expanded]
    _ < (16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
            (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts))) *
          ((L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1h)) := by
        exact mul_lt_mul_of_pos_left haf_lt hpref
    _ = 16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
          (L.totalElements : ℝ) ^ 2 *
          ((Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts)) *
            (1 - L.risPower / L.maxHarvestedPower r1h)) := by
        ring

/-- Any maximizer of the inequality-constrained harvesting problem
$P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}) \ge P_{\mathrm{RIS}}$ over $A_{p,l} \in (0, 1)$
attains the harvesting constraint with equality $P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}^*) =
P_{\mathrm{RIS}}$. -/
theorem AutonomousRISLink.harvestedPower_eq_of_isMax_inequality_constrained {r1h : ℝ}
    {ampStar phaseStar : Fin L.mx → Fin L.my → ℝ}
    (hris : 0 < L.risPower)
    (hamp : ∀ p l, 0 < ampStar p l ∧ ampStar p l < 1)
    (hge : L.risPower ≤ L.harvestedPower r1h ampStar)
    (hMax :
      ∀ amp phase,
        L.risPower ≤ L.harvestedPower r1h amp →
        (∀ p l, 0 < amp p l ∧ amp p l < 1) →
        L.snr r1h amp phase ≤ L.snr r1h ampStar phaseStar) :
    L.harvestedPower r1h ampStar = L.risPower := by
  by_contra hne
  have hgt : L.risPower < L.harvestedPower r1h ampStar :=
    lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨hFeasOpt, hSnrLt⟩ :=
    L.exists_strictly_larger_snr_of_harvestedPower_gt hris hamp hgt
  rw [L.isFeasibleConfig_iff] at hFeasOpt
  have hle := hMax (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h) hFeasOpt.1.ge hFeasOpt.2
  exact not_lt_of_ge hle hSnrLt

end AppendixAndRelaxation

end Papers.arxiv_2105_00163
