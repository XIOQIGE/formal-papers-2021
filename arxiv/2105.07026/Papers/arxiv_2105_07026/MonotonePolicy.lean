module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.MonotonePolicyCounterexamples

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples, Sharpness, and Non-Degenerate Witnesses for Monotone Policies (Section 4.1)

Counterexamples, boundary sharpness, non-degenerate joint witnesses, and negated-universal
disproofs for Section 4.1 and Appendix A of Asadi
and Nurre Pinkley (`arXiv:2105.07026v1`), publicly re-exporting
`Papers.arxiv_2105_07026.MonotonePolicyCounterexamples` (`thm1_violates_puterman_cond4`,
`thm1_violates_puterman_cond4_operational`, `lema2_floor_rounding_counterexample`,
`lema2_discretized_counterexample`, `claim1_counterexample`,
`thm2_counterexample_operational_constU`):

- `thm2_counterexample_stateDependentU`: counterexample to literal Theorem 1
  under the state-dependent upper bound $U(s^2_t) = \frac{M \varepsilon}{2(1 - s^2_t)}$ on a
  strictly non-degenerate station.
- `thm2_counterexample_absorbing`: counterexample to Theorem 1 when including
  the absorbing state $s^2_t = 0$.
- `thm2_counterexample_2d_zeroCharge`: counterexample to Theorem 1 in the full
  2D SAIRP MDP with `Φ = 0` (`a1 = 0`) and constant $U = 2$.
- `thm2_zeroCharge_roundMidpoint_sharpness`: boundary midpoint sharpness for
  `nextCap_zeroCharge_eq_self`.
- `thm2_nondegenerate_witness`: concrete non-degenerate joint witness for
  `thm2_repaired_zeroChargeAction` and `thm2_repaired_of_nextCap_invariant`.
- `lema2_disproof`, `claim1_disproof`, `thm2_disproof`: negated-universal disproofs of literal
  compiled Lemma 3, `Claim 1`, and literal Theorem 1.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

/-! ### Shared Non-Degenerate Witness Helpers -/

private def twoPointPMF (a b : ℕ) : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
    (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
      (fun x : Bool ↦ if x then b else a)

private def twoPointDemand01 : PMF ℕ := twoPointPMF 0 1

private lemma rawNextCap_nonneg_charge (st : BatterySwapStation)
    (s2 : Fin (st.gridSteps + 2)) (a1 a2 : ℕ) :
    st.rawNextCap s2 ((a1 : ℤ), a2) =
      (st.capVal s2 * ((st.batteries : ℝ) - (a2 : ℝ)) + (a2 : ℝ) -
        st.degradation * (a1 : ℝ)) / (st.batteries : ℝ) := by
  rw [BatterySwapStation.rawNextCap_eq_simplified, posAction_of_nonneg (Int.natCast_nonneg a1),
    negAction_of_nonneg (Int.natCast_nonneg a1), Int.toNat_natCast]
  norm_num

private lemma nextCap_of_raw_bounds (st : BatterySwapStation)
    {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a : ℤ × ℕ) (m : ℕ) (hm : m ≤ st.gridSteps)
    (hlo : st.threshold + ((m : ℝ) - 1 / 2) * st.eps ≤ st.rawNextCap s2 a)
    (hhi : st.rawNextCap s2 a < st.threshold + ((m : ℝ) + 1 / 2) * st.eps) :
    st.nextCap s2 a = ⟨m + 1, by omega⟩ :=
  st.nextCap_eq_succ_of_roundGridIndex hs2 hm ((st.roundGridIndex_eq_iff _ m).mpr ⟨hlo, hhi⟩)

private def mkTwoPointStation (M Φ L : ℕ) (hM : 0 < M) (hL : 0 < L)
    (ε δ β chgCost disRev replCost : ℝ) (hε : 0 < ε) (hEnd : (4 / 5 : ℝ) + (L : ℝ) * ε = 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β) (hK : 0 < chgCost) (hJ0 : 0 < disRev)
    (hJβ : disRev ≤ β) (hR : 0 < replCost) (dem : PMF ℕ := twoPointDemand01) :
    BatterySwapStation :=
  { batteries := M, batteries_pos := hM, plugins := Φ, horizon := 2, horizon_pos := by decide,
    threshold := 4 / 5, threshold_pos := by norm_num, threshold_lt_one := by norm_num,
    gridSteps := L, gridSteps_pos := hL, eps := ε, eps_pos := hε, grid_end := hEnd,
    degradation := δ, degradation_nonneg := hδ0.le, degradation_le_one := hδ1.le,
    beta := β, beta_nonneg := hβ.le,
    chargeCost := fun _ ↦ chgCost, chargeCost_nonneg := fun _ ↦ hK.le,
    dischargeRev := fun _ ↦ disRev, dischargeRev_nonneg := fun _ ↦ hJ0.le,
    dischargeRev_le_beta := fun _ ↦ hJβ,
    replaceCost := fun _ ↦ replCost, replaceCost_nonneg := fun _ ↦ hR.le,
    demand := fun _ ↦ dem }

private lemma zero_state_mem_feasActions (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2 : ℕ)
    (hs1 : s1.1 = 0) (hs2 : s2 ≠ 0) (ha2 : a2 ≤ st.batteries) (h0 : 0 ≤ a1)
    (h1 : a1 ≤ ((st.batteries - a2 : ℕ) : ℤ)) (h2 : a1 ≤ (st.plugins : ℤ)) :
    (a1, a2) ∈ st.feasActions (s1, s2) := by
  rw [st.mem_feasActions_pos_iff hs2, hs1, Nat.sub_zero, Nat.cast_zero, neg_zero]
  exact ⟨ha2, max_le h0 (by omega), le_min h1 h2⟩

private lemma zero_state_mem_feasActions_of_eq (st : BatterySwapStation)
    {M Φ : ℕ} (hM : st.batteries = M) (hΦ : st.plugins = Φ)
    (s1 : Fin (st.batteries + 1)) (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2 : ℕ)
    (hs1 : s1.1 = 0) (hs2 : s2 ≠ 0) (ha2 : a2 ≤ M) (h0 : 0 ≤ a1)
    (h1 : a1 ≤ ((M - a2 : ℕ) : ℤ)) (h2 : a1 ≤ (Φ : ℤ)) :
    (a1, a2) ∈ st.feasActions (s1, s2) :=
  zero_state_mem_feasActions st s1 s2 a1 a2 hs1 hs2 (hM ▸ ha2) h0 (hM ▸ h1) (hΦ ▸ h2)

private lemma stage1_greedy_of_opt (st : BatterySwapStation) (hN : st.horizon = 2)
    (feas : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas : ∀ t s, (feas t s).Nonempty)
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (hπfeas : ProbabilityTheory.IsFhFeasiblePolicy feas st.horizon π)
    (hπopt : ∀ t ≤ st.horizon, ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward
        st.terminalReward st.horizon π t = ProbabilityTheory.fhOptValue feas hfeas st.transitionPMF
        st.expectedReward st.terminalReward st.horizon t) :
    ProbabilityTheory.IsFhStageGreedy feas hfeas st.transitionPMF
      st.expectedReward 1 st.terminalReward (π 1) := by
  have hgreedy := ((ProbabilityTheory.fhPolicyValue_eq_fhOptValue_iff_greedy feas hfeas
    st.transitionPMF st.expectedReward st.terminalReward st.horizon).mp
    ⟨hπfeas, hπopt⟩) 1 (by rw [hN]; decide)
  rw [show (1 + 1 : ℕ) = st.horizon from hN.symm, ProbabilityTheory.fhOptValue_terminal feas hfeas
    st.transitionPMF st.expectedReward st.terminalReward st.horizon] at hgreedy
  exact hgreedy

private lemma fhActionVal_terminal_s1_zero_nonneg (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (hs1 : s1.1 = 0) {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0)
    {a1 a2 : ℕ} (ha : ((a1 : ℤ), a2) ∈ st.feasActions (s1, u))
    (hnc : st.nextCap u ((a1 : ℤ), a2) ≠ 0) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
        (s1, u) ((a1 : ℤ), a2) = -(st.chargeCost 1 * (a1 : ℝ)) - st.replaceCost 1 * (a2 : ℝ) +
        st.swapRate (st.nextCap u ((a1 : ℤ), a2)) * ((a1 : ℝ) + (a2 : ℝ)) := by
  have hq := ProbabilityTheory.fhActionVal_disturbance_eq st.cappedDemand (fun _ ↦ st.transitionMap)
    (fun k s a d ↦ st.realizedReward k s a d.1) 1 st.terminalReward (s1, u) ((a1 : ℤ), a2)
  have hneg1 : negAction (a1 : ℤ) = 0 := negAction_of_nonneg (Int.natCast_nonneg a1)
  have hpos1 : posAction (a1 : ℤ) = a1 := by
    rw [posAction_of_nonneg (Int.natCast_nonneg a1), Int.toNat_natCast]
  have hrew : ∀ d : ℕ, st.realizedReward 1 (s1, u) ((a1 : ℤ), a2) d =
      -(st.chargeCost 1 * (a1 : ℝ)) - st.replaceCost 1 * (a2 : ℝ) := fun d ↦ by
    rw [BatterySwapStation.realizedReward_def]; simp only [hu, ↓reduceIte, hs1, hneg1, hpos1]
    norm_num
  have hterm : ∀ d : Fin (st.batteries + 1),
      st.terminalReward (st.transitionMap (s1, u) ((a1 : ℤ), a2) d) =
        st.swapRate (st.nextCap u ((a1 : ℤ), a2)) * ((a1 : ℝ) + (a2 : ℝ)) := fun d ↦ by
    have hch : (st.nextCharge (s1, u) ((a1 : ℤ), a2) d.1).1 = a2 + a1 := by
      rw [st.nextCharge_val_of_feas hu ha d.1, hs1, hpos1, hneg1]; omega
    change st.terminalReward (st.nextCharge (s1, u) ((a1 : ℤ), a2) d.1,
      st.nextCap u ((a1 : ℤ), a2)) = _
    rw [BatterySwapStation.terminalReward_def]; simp only [hnc, ↓reduceIte]; rw [hch]; push_cast
    ring
  refine hq.trans ?_; simp_rw [hrew, hterm]; rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma fhActionVal_terminal_s1_zero (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (hs1 : s1.1 = 0) {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0)
    {a2 : ℕ} (ha : ((0 : ℤ), a2) ∈ st.feasActions (s1, u))
    (hnc : st.nextCap u ((0 : ℤ), a2) ≠ 0) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
        (s1, u) ((0 : ℤ), a2) =
      -(st.replaceCost 1 * (a2 : ℝ)) + st.swapRate (st.nextCap u ((0 : ℤ), a2)) * (a2 : ℝ) := by
  have h := fhActionVal_terminal_s1_zero_nonneg st s1 hs1 hu (a1 := 0) ha hnc
  simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub, zero_add] at h; exact h

private lemma plugin_zero_action_fst {st : BatterySwapStation} (hΦ : st.plugins = 0)
    {s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)} {a : ℤ × ℕ}
    (ha : a ∈ st.feasActions s) : a.1 = 0 := by
  have hb := st.mem_feasActions_bounds ha
  have hp : posAction a.1 = 0 := Nat.eq_zero_of_le_zero (hΦ ▸ hb.2.2.2.1)
  have hn : negAction a.1 = 0 := Nat.eq_zero_of_le_zero (hΦ ▸ hb.2.2.2.2)
  have := posAction_sub_negAction a.1; omega

private lemma swapRate_grid10 (st : BatterySwapStation) (hth : st.threshold = 4 / 5)
    (heps : st.eps = 1 / 100) (hβ : st.beta = 10) (k : ℕ) (hk : k ≤ st.gridSteps) :
    st.swapRate ⟨k + 1, by omega⟩ = 10 + (k : ℝ) / 2 := by
  have hne : (⟨k + 1, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 := by simp
  simp only [BatterySwapStation.swapRate_def, hne, ↓reduceIte, st.capVal_succ, hth, heps, hβ]
  ring

/-! ### Remaining Counterexamples to Literal Theorem 1 -/

private def stateDepUStation : BatterySwapStation :=
  mkTwoPointStation 100 1 20 (by decide) (by decide) (1 / 100) (1 / 1000) 10 1 1 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma stateDepU_lo_nextCap (st : BatterySwapStation)
    (hM : st.batteries = 100) (hL : st.gridSteps = 20) (hth : st.threshold = 4 / 5)
    (heps : st.eps = 1 / 100) (hdeg : st.degradation = 1 / 1000)
    {a1n a2 : ℕ} (ha1 : a1n ≤ 1) (ha2 : a2 ≤ 2) :
    st.nextCap ⟨1, by omega⟩ ((a1n : ℤ), a2) = ⟨1, by omega⟩ := by
  have hc : st.capVal ⟨1, by omega⟩ = 4 / 5 := by
    rw [show (⟨1, by omega⟩ : Fin (st.gridSteps + 2)) = ⟨0 + 1, by omega⟩ from rfl,
      st.capVal_succ, hth]; norm_num
  refine nextCap_of_raw_bounds st (by simp) ((a1n : ℤ), a2) 0 (by omega) ?_ ?_ <;>
    · rw [rawNextCap_nonneg_charge, hc, hM, hdeg, hth, heps]
      have : (a1n : ℝ) ≤ 1 := by exact_mod_cast ha1
      have : (a2 : ℝ) ≤ 2 := by exact_mod_cast ha2
      linarith [Nat.cast_nonneg (α := ℝ) a1n, Nat.cast_nonneg (α := ℝ) a2]

private lemma stateDepU_action_fst (st : BatterySwapStation) (hΦ : st.plugins = 1)
    {s1 : Fin (st.batteries + 1)} (hs1 : s1.1 = 0) {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0)
    {a : ℤ × ℕ} (ha : a ∈ st.feasActions (s1, u)) : ∃ a1n : ℕ, a1n ≤ 1 ∧ a.1 = (a1n : ℤ) := by
  obtain ⟨_, hlo, hhi⟩ := (st.mem_feasActions_pos_iff hu).mp ha
  have h0 : 0 ≤ a.1 := by
    have : max (-(s1.1 : ℤ)) (-(st.plugins : ℤ)) = 0 := by rw [hs1, hΦ]; norm_num
    omega
  have h1 : a.1 ≤ 1 := by have := hhi.trans (min_le_right _ _); rw [hΦ] at this; omega
  exact ⟨a.1.toNat, by omega, (Int.toNat_of_nonneg h0).symm⟩

/-- Counterexample to Theorem 1 (`\label{Thm2}`, `TS_Manuscript.tex:440`) under the paper's
state-dependent bound $U(s^2_t) = \frac{M \varepsilon}{2(1 - s^2_t)}$ on a strictly non-degenerate
station: at `s1 = 0`, every optimal policy chooses `a2 = 2` at `s2 = 0.80` (`U = 5/2`) and
`a2 = 50` at `s2 = 0.99` (`U = 50`). -/
theorem thm2_counterexample_stateDependentU :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2Lo s2Hi : Fin (st.gridSteps + 2)),
      1 < st.horizon ∧ s2Lo ≠ 0 ∧ s2Hi ≠ 0 ∧ s2Lo < s2Hi ∧
      let feasU : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦
          s.2 = ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∨
            (a.2 : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s.2))
      ∀ (hfeas : ∀ t s, (feasU t s).Nonempty)
        (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ),
        ProbabilityTheory.IsFhFeasiblePolicy feasU st.horizon π →
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
            st.horizon π t =
          ProbabilityTheory.fhOptValue feasU hfeas st.transitionPMF st.expectedReward
            st.terminalReward st.horizon t) →
        (π 1 (s1, s2Lo)).2 = 2 ∧ (π 1 (s1, s2Hi)).2 = 50 ∧
          ¬ Antitone (fun s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
            (π 1 (s1, s2.1)).2) := by
  obtain ⟨st, hM, hΦ, hL, hth, heps, hdeg, hβ, hN, hcc, hrc⟩ :
      ∃ st : BatterySwapStation, st.batteries = 100 ∧ st.plugins = 1 ∧ st.gridSteps = 20 ∧
        st.threshold = 4 / 5 ∧ st.eps = 1 / 100 ∧ st.degradation = 1 / 1000 ∧
        st.beta = 10 ∧ st.horizon = 2 ∧ st.chargeCost 1 = 1 ∧ st.replaceCost 1 = 1 :=
    ⟨stateDepUStation, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let s1 : Fin (st.batteries + 1) := 0
  let s2Lo : Fin (st.gridSteps + 2) := ⟨1, by omega⟩
  let s2Hi : Fin (st.gridSteps + 2) := ⟨20, by omega⟩
  have hs1_val : s1.1 = 0 := Fin.val_zero _
  have hlo_ne : s2Lo ≠ 0 := (by simp [s2Lo]); have hhi_ne : s2Hi ≠ 0 := (by simp [s2Hi])
  have hlohi : s2Lo < s2Hi := Fin.mk_lt_mk.mpr (by omega)
  refine ⟨st, s1, s2Lo, s2Hi, by omega, hlo_ne, hhi_ne, hlohi, ?_⟩
  intro feasU hfeas π hπfeas hπopt
  obtain ⟨hfeas_pi, hmax⟩ := (ProbabilityTheory.isFhStageGreedy_iff_forall _ _ _ _).mp
    (stage1_greedy_of_opt st hN feasU hfeas π hπfeas hπopt)
  have hcLo : st.capVal s2Lo = 4 / 5 := by
    rw [show s2Lo = ⟨0 + 1, by omega⟩ from rfl, st.capVal_succ, hth]; norm_num
  have hcHi : st.capVal s2Hi = 99 / 100 := by
    rw [show s2Hi = ⟨19 + 1, by omega⟩ from rfl, st.capVal_succ, hth, heps]; norm_num
  have hM_r : (st.batteries : ℝ) = 100 := by rw [hM]; norm_num
  have h12_mem : ((1 : ℤ), 2) ∈ feasU 1 (s1, s2Lo) := by
    refine Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 s2Lo 1 2
      hs1_val hlo_ne (by omega) (by omega) (by omega) (by omega), Or.inr ?_⟩
    rw [hcLo, hM_r, heps]; norm_num
  have hpi_lo_mem := hfeas_pi (s1, s2Lo)
  have hpi_lo_le : (π 1 (s1, s2Lo)).2 ≤ 2 := by
    rcases (Finset.mem_filter.mp hpi_lo_mem).2 with htop | hle
    · have htop' := congrArg Fin.val htop; dsimp [s2Lo] at htop'; rw [hL] at htop'; omega
    · rw [hcLo, hM_r, heps] at hle
      exact Nat.lt_succ_iff.mp
        (by exact_mod_cast (by linarith : ((π 1 (s1, s2Lo)).2 : ℝ) < 3))
  have hpi_lo_eq : (π 1 (s1, s2Lo)).2 = 2 := by
    obtain ⟨a1n, ha1n, ha1eq⟩ :=
      stateDepU_action_fst st hΦ hs1_val hlo_ne (Finset.mem_filter.mp hpi_lo_mem).1
    have hpair : π 1 (s1, s2Lo) = ((a1n : ℤ), (π 1 (s1, s2Lo)).2) := Prod.ext ha1eq rfl
    have hnc_pi := stateDepU_lo_nextCap st hM hL hth heps hdeg ha1n hpi_lo_le
    have hnc_12 := stateDepU_lo_nextCap st hM hL hth heps hdeg (a1n := 1) (a2 := 2) le_rfl le_rfl
    have hq_pi := fhActionVal_terminal_s1_zero_nonneg st s1 hs1_val hlo_ne
      (hpair ▸ (Finset.mem_filter.mp hpi_lo_mem).1) (by rw [hnc_pi]; exact hlo_ne)
    have hq_12 := fhActionVal_terminal_s1_zero_nonneg st s1 hs1_val hlo_ne (a1 := 1) (a2 := 2)
      (Finset.mem_filter.mp h12_mem).1 (by rw [hnc_12]; exact hlo_ne)
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at hq_12 hnc_12
    have hopt := hmax (s1, s2Lo) (1, 2) h12_mem; rw [hpair] at hopt
    rw [hq_pi, hq_12, hnc_pi, hnc_12, swapRate_grid10 st hth heps hβ 0 (by omega),
      hcc, hrc] at hopt
    have : (a1n : ℝ) ≤ 1 := by exact_mod_cast ha1n
    have : 2 ≤ (π 1 (s1, s2Lo)).2 := by
      exact_mod_cast (by linarith : (2 : ℝ) ≤ ((π 1 (s1, s2Lo)).2 : ℝ))
    omega
  have h50_mem : ((0 : ℤ), 50) ∈ feasU 1 (s1, s2Hi) := by
    refine Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 s2Hi 0 50
      hs1_val hhi_ne (by omega) le_rfl (by omega) (by omega), Or.inr ?_⟩
    rw [hcHi, hM_r, heps]; norm_num
  have hnc_50 : st.nextCap s2Hi (0, 50) = ⟨21, by omega⟩ := by
    refine nextCap_of_raw_bounds st hhi_ne (0, 50) 20 (by omega) ?_ ?_ <;>
      · rw [show ((0 : ℤ), (50 : ℕ)) = (((0 : ℕ) : ℤ), 50) from rfl,
          rawNextCap_nonneg_charge, hcHi, hM, hdeg, hth, heps]; norm_num
  have hpi_hi_mem := hfeas_pi (s1, s2Hi)
  have hpi_hi_eq : (π 1 (s1, s2Hi)).2 = 50 := by
    have hle50 : (π 1 (s1, s2Hi)).2 ≤ 50 := by
      rcases (Finset.mem_filter.mp hpi_hi_mem).2 with htop | hle
      · have htop' := congrArg Fin.val htop; dsimp [s2Hi] at htop'; rw [hL] at htop'; omega
      · rw [hcHi, hM_r, heps] at hle
        exact_mod_cast (by linarith : ((π 1 (s1, s2Hi)).2 : ℝ) ≤ 50)
    by_contra hne50
    have hle49 : (π 1 (s1, s2Hi)).2 ≤ 49 := by omega
    obtain ⟨a1n, ha1n, ha1eq⟩ :=
      stateDepU_action_fst st hΦ hs1_val hhi_ne (Finset.mem_filter.mp hpi_hi_mem).1
    have hpair : π 1 (s1, s2Hi) = ((a1n : ℤ), (π 1 (s1, s2Hi)).2) := Prod.ext ha1eq rfl
    have hnc_pi : st.nextCap s2Hi ((a1n : ℤ), (π 1 (s1, s2Hi)).2) = s2Hi := by
      refine nextCap_of_raw_bounds st hhi_ne ((a1n : ℤ), (π 1 (s1, s2Hi)).2) 19 (by omega) ?_ ?_ <;>
        · rw [rawNextCap_nonneg_charge, hcHi, hM_r, hdeg, hth, heps]
          have : (a1n : ℝ) ≤ 1 := by exact_mod_cast ha1n
          have : ((π 1 (s1, s2Hi)).2 : ℝ) ≤ 49 := by exact_mod_cast hle49
          linarith [Nat.cast_nonneg (α := ℝ) a1n, Nat.cast_nonneg (α := ℝ) (π 1 (s1, s2Hi)).2]
    have hq_pi := fhActionVal_terminal_s1_zero_nonneg st s1 hs1_val hhi_ne
      (hpair ▸ (Finset.mem_filter.mp hpi_hi_mem).1) (by rw [hnc_pi]; exact hhi_ne)
    have hq_50 := fhActionVal_terminal_s1_zero st s1 hs1_val hhi_ne
      (Finset.mem_filter.mp h50_mem).1 (by rw [hnc_50]; simp)
    have hopt := hmax (s1, s2Hi) (0, 50) h50_mem
    rw [hpair] at hopt
    rw [hq_pi, hq_50, hnc_pi, hnc_50, swapRate_grid10 st hth heps hβ 19 (by omega),
      swapRate_grid10 st hth heps hβ 20 (by omega), hcc, hrc] at hopt
    have : (a1n : ℝ) ≤ 1 := by exact_mod_cast ha1n
    have : ((π 1 (s1, s2Hi)).2 : ℝ) ≤ 49 := by exact_mod_cast hle49
    norm_num at hopt; linarith
  refine ⟨hpi_lo_eq, hpi_hi_eq, fun hanti ↦ ?_⟩
  have hle := hanti (Subtype.mk_le_mk.mpr hlohi.le :
    (⟨s2Lo, hlo_ne⟩ : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) ≤ ⟨s2Hi, hhi_ne⟩)
  dsimp only at hle; omega

/-- Counterexample to Theorem 1 when including the absorbing state `s2 = 0` on
a strictly non-degenerate station: under constant bound `U = 1 < 5/2`, feasibility collapses to
`{(0, 0)}` at `s2 = 0` while `a2 = 1` is uniquely optimal at `s2 = θ`. -/
theorem thm2_counterexample_absorbing :
    ∃ (st : BatterySwapStation) (U : ℕ) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)),
      s2 ≠ 0 ∧ (0 : Fin (st.gridSteps + 2)) < s2 ∧
      (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      let feasAbs : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦ a.2 ≤ U
      ∀ (hfeas : ∀ t s, (feasAbs t s).Nonempty)
        (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ),
        ProbabilityTheory.IsFhFeasiblePolicy feasAbs st.horizon π →
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
            st.horizon π t =
          ProbabilityTheory.fhOptValue feasAbs hfeas st.transitionPMF st.expectedReward
            st.terminalReward st.horizon t) →
        (π 1 (s1, 0)).2 = 0 ∧ (π 1 (s1, s2)).2 = 1 ∧
          (π 1 (s1, 0)).2 < (π 1 (s1, s2)).2 ∧
          ¬ Antitone (fun u : Fin (st.gridSteps + 2) ↦ (π 1 (s1, u)).2) := by
  obtain ⟨st, hM, hΦ, hL, hth, heps, hdeg, hβ, hN, hcc, hrc⟩ :
      ∃ st : BatterySwapStation, st.batteries = 100 ∧ st.plugins = 1 ∧ st.gridSteps = 20 ∧
        st.threshold = 4 / 5 ∧ st.eps = 1 / 100 ∧ st.degradation = 1 / 1000 ∧
        st.beta = 10 ∧ st.horizon = 2 ∧ st.chargeCost 1 = 1 ∧ st.replaceCost 1 = 1 :=
    ⟨stateDepUStation, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let s1 : Fin (st.batteries + 1) := 0; let s2 : Fin (st.gridSteps + 2) := ⟨1, by omega⟩
  have hs1_val : s1.1 = 0 := Fin.val_zero _; have hs2ne : s2 ≠ 0 := by simp [s2]
  have hs2pos : (0 : Fin (st.gridSteps + 2)) < s2 := Fin.pos_iff_ne_zero.mpr hs2ne
  have hUbound : ((1 : ℕ) : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := by
    rw [hM, heps, hth]; norm_num
  refine ⟨st, 1, s1, s2, hs2ne, hs2pos, hUbound, ?_⟩
  intro feasAbs hfeas π hπfeas hπopt
  have hpi0_mem : π 1 (s1, 0) ∈ st.feasActions (s1, 0) :=
    (Finset.mem_filter.mp (hπfeas 1 (by rw [hN]; decide) (s1, 0))).1
  rw [st.feasActions_absorbing, Finset.mem_singleton] at hpi0_mem
  have hpi0 : (π 1 (s1, 0)).2 = 0 := by rw [hpi0_mem]
  obtain ⟨hfeas_pi, hmax⟩ := (ProbabilityTheory.isFhStageGreedy_iff_forall _ _ _ _).mp
    (stage1_greedy_of_opt st hN feasAbs hfeas π hπfeas hπopt)
  have h11_mem : ((1 : ℤ), 1) ∈ feasAbs 1 (s1, s2) :=
    Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 1 1
      hs1_val hs2ne (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hpi_s2_mem := hfeas_pi (s1, s2)
  have hpi_a2_le : (π 1 (s1, s2)).2 ≤ 1 := (Finset.mem_filter.mp hpi_s2_mem).2
  obtain ⟨a1n, ha1n, ha1eq⟩ :=
    stateDepU_action_fst st hΦ hs1_val hs2ne (Finset.mem_filter.mp hpi_s2_mem).1
  have hpair : π 1 (s1, s2) = ((a1n : ℤ), (π 1 (s1, s2)).2) := Prod.ext ha1eq rfl
  have hnc_pi := stateDepU_lo_nextCap st hM hL hth heps hdeg ha1n (a2 := (π 1 (s1, s2)).2)
    (by omega)
  have hnc_11 := stateDepU_lo_nextCap st hM hL hth heps hdeg (a1n := 1) (a2 := 1) le_rfl (by decide)
  have hq_pi := fhActionVal_terminal_s1_zero_nonneg st s1 hs1_val hs2ne
    (hpair ▸ (Finset.mem_filter.mp hpi_s2_mem).1) (by rw [hnc_pi]; exact hs2ne)
  have hq_11 := fhActionVal_terminal_s1_zero_nonneg st s1 hs1_val hs2ne (a1 := 1) (a2 := 1)
    (Finset.mem_filter.mp h11_mem).1 (by rw [hnc_11]; exact hs2ne)
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at hq_11 hnc_11
  have hopt := hmax (s1, s2) (1, 1) h11_mem; rw [hpair] at hopt
  rw [hq_pi, hq_11, hnc_pi, hnc_11, swapRate_grid10 st hth heps hβ 0 (by omega),
    hcc, hrc] at hopt
  have : (a1n : ℝ) ≤ 1 := by exact_mod_cast ha1n
  have : 1 ≤ (π 1 (s1, s2)).2 := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ ((π 1 (s1, s2)).2 : ℝ))
  refine ⟨hpi0, by omega, by omega, fun hanti ↦ ?_⟩
  have hle := hanti hs2pos.le; dsimp only at hle; omega

private def zeroCharge2DStation : BatterySwapStation :=
  mkTwoPointStation 100 0 20 (by decide) (by decide) (1 / 100) (1 / 100) 10 1 1 15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Counterexample to Theorem 1 in the full 2D SAIRP MDP even when `a1 = 0` is
the only feasible charge action (`Φ = 0`) and `U = 2 < M * ε / (2 * (1 - θ)) = 5/2`: because
replacing `a2` batteries increases `s1` via Eq. `(3)` (`nextCharge`) and `swapRate` increases with
`s2`, every optimal policy chooses `a2 = 0` at `s2 = θ` and `a2 = 2` at `s2 = 0.99`. -/
theorem thm2_counterexample_2d_zeroCharge :
    ∃ (st : BatterySwapStation) (U : ℕ) (s2Lo s2Hi : Fin (st.gridSteps + 2)),
      s2Lo ≠ 0 ∧ s2Hi ≠ 0 ∧ s2Lo < s2Hi ∧
      (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      (∀ s, ∀ a ∈ st.feasActions s, a.1 = 0) ∧
      let feasConstU : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦ a.2 ≤ U
      (∀ t : ℕ, ∀ s1 : Fin (st.batteries + 1),
        ∀ u v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
          feasConstU t (s1, u.1) = feasConstU t (s1, v.1)) ∧
      ∀ (hfeas : ∀ t s, (feasConstU t s).Nonempty)
        (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ),
        ProbabilityTheory.IsFhFeasiblePolicy feasConstU st.horizon π →
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
            st.horizon π t =
          ProbabilityTheory.fhOptValue feasConstU hfeas st.transitionPMF st.expectedReward
            st.terminalReward st.horizon t) →
        (π 1 (0, s2Lo)).2 = 0 ∧ (π 1 (0, s2Hi)).2 = 2 ∧
          ¬ Antitone (fun u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
            (π 1 (0, u.1)).2) := by
  obtain ⟨st, hM, hΦ, hL, hth, heps, hβ, hN, hrc⟩ :
      ∃ st : BatterySwapStation, st.batteries = 100 ∧ st.plugins = 0 ∧ st.gridSteps = 20 ∧
        st.threshold = 4 / 5 ∧ st.eps = 1 / 100 ∧ st.beta = 10 ∧ st.horizon = 2 ∧
        st.replaceCost 1 = 15 :=
    ⟨zeroCharge2DStation, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let s2Lo : Fin (st.gridSteps + 2) := ⟨1, by omega⟩; let s2Hi : Fin (st.gridSteps + 2) :=
    ⟨20, by omega⟩
  have hlo_ne : s2Lo ≠ 0 := (by simp [s2Lo]); have hhi_ne : s2Hi ≠ 0 := (by simp [s2Hi])
  have hlohi : s2Lo < s2Hi := Fin.mk_lt_mk.mpr (by omega)
  have hUbound : ((2 : ℕ) : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := by
    rw [hM, heps, hth]; norm_num
  have ha1_only0 : ∀ s, ∀ a ∈ st.feasActions s, a.1 = 0 := fun _ _ ha ↦
    plugin_zero_action_fst hΦ ha
  refine ⟨st, 2, s2Lo, s2Hi, hlo_ne, hhi_ne, hlohi, hUbound, ha1_only0, ?_⟩
  dsimp only
  have hsame : ∀ (t : ℕ) (s1 : Fin (st.batteries + 1))
      (u v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}),
      (st.feasActions (s1, u.1)).filter (fun a ↦ a.2 ≤ 2) =
        (st.feasActions (s1, v.1)).filter (fun a ↦ a.2 ≤ 2) := fun t s1 u v ↦ by
    ext ⟨a1, a2⟩
    simp only [Finset.mem_filter, st.mem_feasActions_pos_iff u.2, st.mem_feasActions_pos_iff v.2]
  refine ⟨hsame, fun hfeas π hπfeas hπopt ↦ ?_⟩
  obtain ⟨hfeas_pi, hmax⟩ := (ProbabilityTheory.isFhStageGreedy_iff_forall _ _ _ _).mp
    (stage1_greedy_of_opt st hN _ hfeas π hπfeas hπopt)
  have hs1_val : ((0 : Fin (st.batteries + 1))).1 = 0 := Fin.val_zero _
  have hnc_self : ∀ {u : Fin (st.gridSteps + 2)} (_ : u ≠ 0) {a2 : ℕ} (_ : a2 ≤ 2),
      st.nextCap u (0, a2) = u := fun {u} hu {a2} ha2 ↦
    st.nextCap_zeroCharge_eq_self hu ((by exact_mod_cast ha2 : (a2 : ℝ) ≤ 2).trans_lt hUbound)
  have h0_mem : ((0 : ℤ), 0) ∈ (st.feasActions (0, s2Lo)).filter (fun a ↦ a.2 ≤ 2) :=
    Finset.mem_filter.mpr ⟨st.zero_mem_feasActions (0, s2Lo), by omega⟩
  have hpi_lo_eq : (π 1 (0, s2Lo)).2 = 0 := by
    have hpi_mem := hfeas_pi (0, s2Lo)
    have hpair : π 1 (0, s2Lo) = ((0 : ℤ), (π 1 (0, s2Lo)).2) :=
      Prod.ext (ha1_only0 _ _ (Finset.mem_filter.mp hpi_mem).1) rfl
    have ha2_le : (π 1 (0, s2Lo)).2 ≤ 2 := (Finset.mem_filter.mp hpi_mem).2
    have hq_pi := fhActionVal_terminal_s1_zero st 0 hs1_val hlo_ne
      (hpair ▸ (Finset.mem_filter.mp hpi_mem).1) (by rw [hnc_self hlo_ne ha2_le]; exact hlo_ne)
    have hq_0 := fhActionVal_terminal_s1_zero st 0 hs1_val hlo_ne
      (Finset.mem_filter.mp h0_mem).1 (by rw [hnc_self hlo_ne (Nat.zero_le 2)]; exact hlo_ne)
    have hopt := hmax (0, s2Lo) (0, 0) h0_mem; rw [hpair] at hopt
    rw [hq_pi, hq_0, hnc_self hlo_ne ha2_le, hnc_self hlo_ne (Nat.zero_le 2),
      swapRate_grid10 st hth heps hβ 0 (by omega), hrc] at hopt
    norm_num at hopt
    exact Nat.eq_zero_of_le_zero
      (by exact_mod_cast (by linarith : ((π 1 (0, s2Lo)).2 : ℝ) ≤ 0))
  have h2_mem : ((0 : ℤ), 2) ∈ (st.feasActions (0, s2Hi)).filter (fun a ↦ a.2 ≤ 2) :=
    Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ 0 s2Hi 0 2 hs1_val hhi_ne
      (by omega) le_rfl (by omega) (by omega), by omega⟩
  have hpi_hi_eq : (π 1 (0, s2Hi)).2 = 2 := by
    have hpi_mem := hfeas_pi (0, s2Hi)
    have hpair : π 1 (0, s2Hi) = ((0 : ℤ), (π 1 (0, s2Hi)).2) :=
      Prod.ext (ha1_only0 _ _ (Finset.mem_filter.mp hpi_mem).1) rfl
    have ha2_le : (π 1 (0, s2Hi)).2 ≤ 2 := (Finset.mem_filter.mp hpi_mem).2
    have hq_pi := fhActionVal_terminal_s1_zero st 0 hs1_val hhi_ne
      (hpair ▸ (Finset.mem_filter.mp hpi_mem).1) (by rw [hnc_self hhi_ne ha2_le]; exact hhi_ne)
    have hq_2 := fhActionVal_terminal_s1_zero st 0 hs1_val hhi_ne
      (Finset.mem_filter.mp h2_mem).1 (by rw [hnc_self hhi_ne le_rfl]; exact hhi_ne)
    have hopt := hmax (0, s2Hi) (0, 2) h2_mem; rw [hpair] at hopt
    rw [hq_pi, hq_2, hnc_self hhi_ne ha2_le, hnc_self hhi_ne le_rfl,
      swapRate_grid10 st hth heps hβ 19 (by omega), hrc] at hopt
    norm_num at hopt
    have : 2 ≤ (π 1 (0, s2Hi)).2 := by
      exact_mod_cast (by linarith : (2 : ℝ) ≤ ((π 1 (0, s2Hi)).2 : ℝ))
    omega
  refine ⟨hpi_lo_eq, hpi_hi_eq, fun hanti ↦ ?_⟩
  have hle := hanti (Subtype.mk_le_mk.mpr hlohi.le :
    (⟨s2Lo, hlo_ne⟩ : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) ≤ ⟨s2Hi, hhi_ne⟩)
  dsimp only at hle; omega

/-! ### Boundary Midpoint Sharpness and Non-Degenerate Witness -/

private def midpointStation : BatterySwapStation :=
  mkTwoPointStation 10 1 5 (by decide) (by decide) (1 / 25) (1 / 100) 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Boundary sharpness for `nextCap_zeroCharge_eq_self`: relaxing strict `<` to `≤` fails when
$a^2 = \frac{M \varepsilon}{2(1 - \theta)} = 1$ at $s^2 = \theta = 0.80$ ($M = 10, \varepsilon =
0.04$), where `rawNextCap = 0.82` hits the exact midpoint `0.5` and `round(0.5) = 1`. -/
theorem thm2_zeroCharge_roundMidpoint_sharpness :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a2 : ℕ),
      s2 ≠ 0 ∧ (0, a2) ∈ st.feasActions (s1, s2) ∧
      (a2 : ℝ) = (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      (st.rawNextCap s2 (0, a2) - st.threshold) / st.eps = 1 / 2 ∧
      st.roundGridIndex (st.rawNextCap s2 (0, a2)) = 1 ∧
      st.nextCap s2 (0, a2) ≠ s2 ∧
      st.nextCap s2 (0, a2) ≠ st.nextCap s2 (0, 0) := by
  obtain ⟨st, hM, hΦ, hL, hth, heps, hdeg⟩ :
      ∃ st : BatterySwapStation, st.batteries = 10 ∧ st.plugins = 1 ∧ st.gridSteps = 5 ∧
        st.threshold = 4 / 5 ∧ st.eps = 1 / 25 ∧ st.degradation = 1 / 100 :=
    ⟨midpointStation, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let s1 : Fin (st.batteries + 1) := 0; let s2 : Fin (st.gridSteps + 2) := ⟨1, by omega⟩
  have hs2ne : s2 ≠ 0 := by simp [s2]
  have hfeas : ((0 : ℤ), 1) ∈ st.feasActions (s1, s2) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 0 1 (Fin.val_zero _) hs2ne (by omega) le_rfl
      (by omega) (by omega)
  have hc : st.capVal s2 = 4 / 5 := by
    rw [show s2 = ⟨0 + 1, by omega⟩ from rfl, st.capVal_succ, hth]; norm_num
  have hraw1 : st.rawNextCap s2 (0, 1) = 82 / 100 := by
    rw [show ((0 : ℤ), (1 : ℕ)) = (((0 : ℕ) : ℤ), 1) from rfl,
      rawNextCap_nonneg_charge, hc, hM, hdeg]; norm_num
  have hmid : (st.rawNextCap s2 (0, 1) - st.threshold) / st.eps = 1 / 2 := by
    rw [hraw1, hth, heps]; norm_num
  have hidx1 : st.roundGridIndex (st.rawNextCap s2 (0, 1)) = 1 := by
    rw [BatterySwapStation.roundGridIndex_def, hmid, round_eq]; norm_num
  have hnc1 : st.nextCap s2 (0, 1) = ⟨2, by omega⟩ :=
    st.nextCap_eq_succ_of_roundGridIndex (k := 1) hs2ne (by omega) hidx1
  have hnc0 : st.nextCap s2 (0, 0) = s2 := by
    refine nextCap_of_raw_bounds st hs2ne (0, 0) 0 (by omega) ?_ ?_ <;>
      · rw [show ((0 : ℤ), (0 : ℕ)) = (((0 : ℕ) : ℤ), 0) from rfl,
          rawNextCap_nonneg_charge, hc, hM, hdeg, hth, heps]; norm_num
  have hne : st.nextCap s2 (0, 1) ≠ s2 := by rw [hnc1]; simp [s2]
  exact ⟨st, s1, s2, 1, hs2ne, hfeas, by rw [hM, heps, hth]; norm_num, hmid, hidx1, hne,
    by rw [hnc0]; exact hne⟩

private def twoPointDemand : PMF ℕ := twoPointPMF 1 5

private def nondegWitnessStation : BatterySwapStation :=
  mkTwoPointStation 100 5 20 (by decide) (by decide) (1 / 100) (1 / 100) 10 2 1 15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) twoPointDemand

/-- Concrete non-degenerate joint witness (`M = 100, Φ = 5, H = 2, L = 20, θ = 4/5, ε = 1/100,
δ = 1/100 > 0, β = 10 > 0, chargeCost = 2 > 0, dischargeRev = 1 > 0, replaceCost = 15 > 0`,
non-degenerate 2-point demand) at `s1 = ⟨10, _⟩` and `U = 2 ≥ 1`, simultaneously discharging all
hypotheses of `thm2_repaired_zeroChargeAction` and `thm2_repaired_of_nextCap_invariant` and
witnessing that the operational-slice MBI policy (`topkisMaxRule` / `topkisMinRule`) is
Bellman-greedy optimal and antitone on operational states. -/
theorem thm2_nondegenerate_witness :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1)) (U : ℕ),
      0 < st.plugins ∧ 0 < st.degradation ∧ 0 < st.beta ∧
      (∀ t, 0 < st.chargeCost t) ∧ (∀ t, 0 < st.dischargeRev t) ∧
      (∀ t, 0 < st.replaceCost t) ∧
      (∀ t, ∃ d₁ d₂ : ℕ, d₁ ≠ d₂ ∧
        0 < (st.demand t d₁).toReal ∧ 0 < (st.demand t d₂).toReal) ∧
      s1.1 = 10 ∧ 1 ≤ U ∧
      U ≤ st.batteries - s1.1 ∧
      (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      (∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
        ∀ a2 ∈ Finset.range (U + 1), st.nextCap s2.1 (0, a2) ≠ 0) ∧
      (∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
        ∀ a2 ∈ Finset.range (U + 1), ∀ a2' ∈ Finset.range (U + 1),
          st.nextCap s2.1 (0, a2) = st.nextCap s2.1 (0, a2')) ∧
      let A' : Finset ℕ := Finset.range (U + 1)
      let hA' : A'.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩
      let hfeas : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → A'.Nonempty := fun _ _ ↦ hA'
      let P : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ →
          PMF {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := fun _ ↦ st.opCapKernel 0
      let r : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ → ℝ :=
        fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (0, a2)
      let rN : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ :=
        fun s2 ↦ st.terminalReward (s1, s2.1)
      let VStar := ProbabilityTheory.fhOptValue (fun _ _ ↦ A') hfeas P r rN st.horizon
      let πMax := fun t ↦ ProbabilityTheory.topkisMaxRule A' hA'
        (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
      let πMin := fun t ↦ ProbabilityTheory.topkisMinRule A' hA'
        (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
      (∀ t ≤ st.horizon, Monotone (VStar t)) ∧
        (∀ t < st.horizon, ProbabilityTheory.IsSubadditiveOn (A' : Set ℕ)
          (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))) ∧
        ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMax ∧
        ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMin ∧
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue P r rN st.horizon πMax t = VStar t ∧
          ProbabilityTheory.fhPolicyValue P r rN st.horizon πMin t = VStar t) ∧
        (∀ t < st.horizon, Antitone (πMax t) ∧ Antitone (πMin t)) := by
  let st := nondegWitnessStation
  have hM : st.batteries = 100 := rfl; have hth : st.threshold = 4 / 5 := rfl
  have heps : st.eps = 1 / 100 := rfl; have hdeg : st.degradation = 1 / 100 := rfl
  have hβ : st.beta = 10 := rfl
  let s1 : Fin (st.batteries + 1) := ⟨10, by norm_num [hM]⟩; let U : ℕ := 2
  have hU : U ≤ st.batteries - s1.1 := by change 2 ≤ 100 - 10; omega
  have hUbound : (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := by
    rw [hM, heps, hth]; norm_num
  have ha_lt : ∀ a2 ∈ Finset.range (U + 1),
      (a2 : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := fun a2 ha2 ↦
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2) : (a2 : ℝ) ≤ U).trans_lt
      hUbound
  have hnonabs : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), st.nextCap s2.1 (0, a2) ≠ 0 := fun s2 a2 ha2 ↦ by
    rw [st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2 ha2)]; exact s2.2
  have hinv : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), ∀ a2' ∈ Finset.range (U + 1),
        st.nextCap s2.1 (0, a2) = st.nextCap s2.1 (0, a2') := fun s2 a2 ha2 a2' ha2' ↦ by
    rw [st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2 ha2),
      st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2' ha2')]
  have hdem : ∀ t, ∃ d₁ d₂ : ℕ, d₁ ≠ d₂ ∧
      0 < (st.demand t d₁).toReal ∧ 0 < (st.demand t d₂).toReal := fun _ ↦ by
    have hne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    refine ⟨1, 5, by decide, ?_, ?_⟩ <;>
      · change 0 < (twoPointDemand _).toReal
        rw [twoPointDemand, twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
        first
        | rw [ENNReal.toReal_add ENNReal.zero_ne_top hne, ENNReal.toReal_zero, zero_add]
        | rw [ENNReal.toReal_add hne ENNReal.zero_ne_top, ENNReal.toReal_zero, add_zero]
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  exact ⟨st, s1, U, by decide, by rw [hdeg]; norm_num, by rw [hβ]; norm_num,
    fun t ↦ by have h : st.chargeCost t = 2 := rfl; rw [h]; norm_num,
    fun t ↦ by have h : st.dischargeRev t = 1 := rfl; rw [h]; norm_num,
    fun t ↦ by have h : st.replaceCost t = 15 := rfl; rw [h]; norm_num,
    hdem, rfl, by omega, hU, hUbound, hnonabs, hinv,
    st.thm2_repaired_of_nextCap_invariant s1 0 U hU hnonabs hinv⟩

/-! ### Negated-Universal Disproofs -/

/-- Disproof of literal compiled Lemma 3 (`\label{lema2}`, `TS_Manuscript.tex:1109, 1172`): it is
false that for every valid SAIRP station `st`, operational state `s2` with $s^2_t < 1$, and
feasible action `(a1, a2)`, replacing fewer than `absorbingThreshold s2 a1` batteries causes
discretized transition `nextCap s2 (a1, a2)` to enter the absorbing state `0`. -/
theorem lema2_disproof :
    ¬ ∀ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2 : ℕ),
      s2 ≠ 0 → s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ →
        (a1, a2) ∈ st.feasActions (s1, s2) →
        (a2 : ℤ) < st.absorbingThreshold s2 a1 →
        st.nextCap s2 (a1, a2) = 0 := by
  obtain ⟨st, s1, s2, a1, a2, h1, h2, h3, h4, _, _, hne⟩ := lema2_discretized_counterexample
  exact fun h ↦ hne (h st s1 s2 a1 a2 h1 h2 h3 h4)

/-- Disproof of `Claim 1` in the proof of Theorem 1 (`\label{Thm2}`, `TS_Manuscript.tex:1428`):
it is false that for every valid SAIRP station `st`, operational state `s2` with $s^2_t < 1$, and
feasible actions `(a1, a2')`, `(a1, a2)` with
$a^2 - \widetilde{a^2} \le \frac{M \varepsilon}{2(1 - s^2_t)}$, the discretized next capacities
`nextCap s2 (a1, a2)` and `nextCap s2 (a1, a2')` coincide. -/
theorem claim1_disproof :
    ¬ ∀ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ),
      s2 ≠ 0 → s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ →
        a2' ≤ a2 → (a1, a2') ∈ st.feasActions (s1, s2) →
        (a1, a2) ∈ st.feasActions (s1, s2) →
        ((a2 - a2' : ℕ) : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s2)) →
        st.nextCap s2 (a1, a2) = st.nextCap s2 (a1, a2') := by
  obtain ⟨st, s1, s2, a1, a2', a2, h1, h2, h3, h4, h5, h6, _, hne⟩ := claim1_counterexample
  exact fun h ↦ hne (h st s1 s2 a1 a2' a2 h1 h2 h3 h4 h5 h6)

private lemma feasU_nonempty (st : BatterySwapStation) (_t : ℕ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    ((st.feasActions s).filter fun a ↦
      s.2 = ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∨
        (a.2 : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s.2))).Nonempty := by
  refine ⟨(0, 0), Finset.mem_filter.mpr ⟨st.zero_mem_feasActions s, ?_⟩⟩
  by_cases htop : s.2 = ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩
  · exact Or.inl htop
  · refine Or.inr ?_
    have hsub : 0 < 1 - st.capVal s.2 := sub_pos.mpr
      ((st.capVal_strictMono (lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) htop)).trans_eq
        st.capVal_top)
    have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
    have heps : 0 < st.eps := st.eps_pos
    rw [Nat.cast_zero]; positivity

/-- Disproof of literal Theorem 1 (`\label{Thm2}`, `TS_Manuscript.tex:440`): it is false that for
every valid SAIRP station `st`, under the state-dependent replacement upper bound
$U(s^2_t) = \frac{M \varepsilon}{2(1 - s^2_t)}$, there exists an optimal feasible policy whose
replacement rule is monotone non-increasing in operational capacity $s^2_t$. -/
theorem thm2_disproof :
    ¬ ∀ (st : BatterySwapStation),
      let feasU : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦
          s.2 = ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∨
            (a.2 : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s.2))
      ∀ (hfeas : ∀ t s, (feasU t s).Nonempty),
        ∃ π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ,
          ProbabilityTheory.IsFhFeasiblePolicy feasU st.horizon π ∧
          (∀ t ≤ st.horizon,
            ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
              st.horizon π t =
            ProbabilityTheory.fhOptValue feasU hfeas st.transitionPMF st.expectedReward
              st.terminalReward st.horizon t) ∧
          ∀ t < st.horizon, ∀ (s1 : Fin (st.batteries + 1)),
            Antitone (fun s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
              (π t (s1, s2.1)).2) := by
  obtain ⟨st, s1, _, _, h1lt, _, _, _, h⟩ := thm2_counterexample_stateDependentU
  exact fun hall ↦
    let ⟨π, hπ, hopt, hanti⟩ := hall st (feasU_nonempty st)
    (h _ π hπ hopt).2.2 (hanti 1 h1lt s1)

end Papers.arxiv_2105_07026

end
end
