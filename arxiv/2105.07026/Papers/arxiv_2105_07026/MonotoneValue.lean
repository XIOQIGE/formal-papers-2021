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

public import Papers.arxiv_2105_07026.MonotoneValueBase
public import Papers.arxiv_2105_07026.MonotoneValueRepaired

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Monotone Value Functions: Re-exports, Counterexamples, and Non-Vacuity Witnesses

Top-level module for Section 4.2 (`\label{MonotoneValuefunction}`, `TS_Manuscript.tex:447–468`)
and Appendix B (`\label{APP2}`, `TS_Manuscript.tex:1474–1721`) of Asadi and Nurre Pinkley
(`arXiv:2105.07026v1`). It re-exports the base state-order, unconditional $s^2_t$-monotonicity,
and stagewise results from `MonotoneValueBase`, together with the repaired monotonicity theorems
and positive-regime witnesses from `MonotoneValueRepaired`, and defines concrete counterexamples,
disproofs, and standing-hypothesis non-vacuity witnesses:

- `Papers.arxiv_2105_07026.counterexampleStation`,
  `Papers.arxiv_2105_07026.thm4_thm5_counterexample`,
  `Papers.arxiv_2105_07026.thm5_cond1_absorbing_counterexample`: deterministic counterexamples
  to `\label{Thm4}`, and absorbing-boundary transition monotonicity.
- `Papers.arxiv_2105_07026.nondegenerateCounterexampleStation`,
  `Papers.arxiv_2105_07026.thm4_thm5_counterexample_nondegenerate`,
  `Papers.arxiv_2105_07026.thm5_cond1_absorbing_counterexample_nondegenerate`: strictly
  non-degenerate counterexamples with positive costs, revenues, degradation, and two-point demand.
- `Papers.arxiv_2105_07026.thm4_disproof`, `Papers.arxiv_2105_07026.thm5_disproof`,
  `Papers.arxiv_2105_07026.standing_hypotheses_nonvacuity`: formal disproofs of `\label{Thm4}`
  and `\label{Thm5}` and joint non-vacuity witness for the Section 3 standing hypotheses.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

private lemma transitionMap_fst (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ)
    (d : Fin (st.batteries + 1)) : (st.transitionMap s a d).1 = st.nextCharge s a d.1 := rfl

private lemma transitionMap_snd (st : BatterySwapStation)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ)
    (d : Fin (st.batteries + 1)) : (st.transitionMap s a d).2 = st.nextCap s.2 a := rfl

private lemma fhActionVal_sairp_eq (st : BatterySwapStation) (t : ℕ)
    (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t v s a =
      ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
        (st.realizedReward t s a d.1 + v (st.transitionMap s a d)) :=
  ProbabilityTheory.fhActionVal_disturbance_eq st.cappedDemand (fun _ ↦ st.transitionMap)
    (fun k s a d ↦ st.realizedReward k s a d.1) t v s a

private lemma capVal_index_one (st : BatterySwapStation) :
    st.capVal ⟨1, by omega⟩ = st.threshold := by
  change st.capVal ⟨0 + 1, by omega⟩ = st.threshold; rw [st.capVal_succ]; simp

private lemma capVal_index_two (st : BatterySwapStation) (hL : 1 ≤ st.gridSteps) :
    st.capVal ⟨2, by omega⟩ = st.threshold + st.eps := by
  change st.capVal ⟨1 + 1, by omega⟩ = st.threshold + st.eps; rw [st.capVal_succ]; simp

private lemma swapRate_index_one (st : BatterySwapStation) :
    st.swapRate ⟨1, by omega⟩ = st.beta := by
  have hs2 : (⟨1, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 :=
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  rw [st.swapRate_def]; simp only [hs2, ↓reduceIte, capVal_index_one]; simp

private lemma swapRate_index_two (st : BatterySwapStation) (hL : 1 ≤ st.gridSteps) :
    st.swapRate ⟨2, by omega⟩ = st.beta * (1 + st.eps / (1 - st.threshold)) := by
  have hs2 : (⟨2, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 :=
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  rw [st.swapRate_def]; simp only [hs2, ↓reduceIte, capVal_index_two st hL]; ring_nf

private lemma nextCap_index_one_cases (st : BatterySwapStation) (hL : 1 ≤ st.gridSteps)
    (a : ℤ × ℕ)
    (hlo0 : a.2 = 0 → -(1 / 2 : ℝ) ≤ (st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps ∧
      (st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps < 1 / 2)
    (hlo1 : a.2 ≠ 0 → (1 / 2 : ℝ) ≤ (st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps ∧
      (st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps < 3 / 2) :
    st.nextCap ⟨1, by omega⟩ a = if a.2 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩ := by
  have hne : (⟨1, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 :=
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  rw [st.nextCap_def]; simp only [hne, ↓reduceIte, st.roundGridIndex_def, round_eq]
  by_cases ha2 : a.2 = 0
  · have ⟨h1, h2⟩ := hlo0 ha2
    have hfl : ⌊(st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps + 1 / 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [ha2, hfl, ↓reduceIte]; exact Fin.ext (by simp)
  · have ⟨h1, h2⟩ := hlo1 ha2
    have hfl : ⌊(st.rawNextCap ⟨1, by omega⟩ a - st.threshold) / st.eps + 1 / 2⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [ha2, hfl, ↓reduceIte]; exact Fin.ext (by simp [min_eq_left hL])

private lemma absorbing_transition_counterexample (st : BatterySwapStation) :
    let s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, 0)
    let s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, ⟨1, by omega⟩)
    s ≤ s' ∧ (0, 0) ∈ st.feasActions s ∧ (0, 0) ∈ st.feasActions s' ∧
      ¬ (st.transitionMap s (0, 0) 1 ≤ st.transitionMap s' (0, 0) 1) := by
  let s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, 0)
  let s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, ⟨1, by omega⟩)
  have hfeas := st.zero_mem_feasActions s; have hfeas' := st.zero_mem_feasActions s'
  have hs2' : s'.2 ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; simp [s'] at hv
  have hd1 : (1 : Fin (st.batteries + 1)).1 = 1 :=
    Nat.mod_eq_of_lt (Nat.succ_lt_succ st.batteries_pos)
  have h1 : (st.transitionMap s (0, 0) 1).1.1 = 1 := by
    rw [transitionMap_fst, hd1, st.nextCharge_absorbing]; exact hd1
  have h1' : (st.transitionMap s' (0, 0) 1).1.1 = 0 := by
    rw [transitionMap_fst, hd1, st.nextCharge_val_of_feas hs2' hfeas' 1]
    simp only [posAction_zero, negAction_zero, add_zero, tsub_zero, hd1]; omega
  exact ⟨⟨le_rfl, Fin.zero_le _⟩, hfeas, hfeas', fun hle ↦ by
    have hle1 : (st.transitionMap s (0, 0) 1).1.1 ≤ (st.transitionMap s' (0, 0) 1).1.1 :=
      (stateLe_iff st _ _).mp hle |>.1
    omega⟩

/-! ### Deterministic Counterexample to Theorems 3 and 4 -/

/-- Concrete valid `BatterySwapStation` ($M = 1, \Phi = 1, N = 2, \theta = \frac{4}{5},
L = 1, \varepsilon = \frac{1}{5}, \delta^C = 0, \beta = 25, L_t = 10, K_t = J_t = 0,
D_t \equiv 0$) exhibiting non-monotonicity of $V_1^*$ in $s^1_1$ and $(s^1_1, s^2_1)$. -/
def counterexampleStation : BatterySwapStation :=
  { batteries := 1, batteries_pos := (by decide), plugins := 1,
    horizon := 2, horizon_pos := (by decide),
    threshold := 4 / 5, threshold_pos := (by norm_num), threshold_lt_one := (by norm_num),
    gridSteps := 1, gridSteps_pos := (by decide), eps := 1 / 5, eps_pos := (by norm_num),
    grid_end := (by norm_num), degradation := 0, degradation_nonneg := le_rfl,
    degradation_le_one := (by norm_num), beta := 25, beta_nonneg := (by norm_num),
    chargeCost := fun _ ↦ 0, chargeCost_nonneg := fun _ ↦ le_rfl,
    dischargeRev := fun _ ↦ 0, dischargeRev_nonneg := fun _ ↦ le_rfl,
    dischargeRev_le_beta := fun _ ↦ (by norm_num),
    replaceCost := fun _ ↦ 10, replaceCost_nonneg := fun _ ↦ (by norm_num),
    demand := fun _ ↦ PMF.pure 0 }

private lemma fhActionVal_of_demand_pure_zero (st : BatterySwapStation) {t : ℕ}
    (hD : st.demand t = PMF.pure 0)
    (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    {s1 : Fin (st.batteries + 1)} {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a : ℤ × ℕ) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t v (s1, s2) a =
      -st.chargeCost t * (posAction a.1 : ℝ) + st.dischargeRev t * (negAction a.1 : ℝ) -
        st.replaceCost t * (a.2 : ℝ) + v (st.transitionMap (s1, s2) a 0) := by
  have hcap : st.cappedDemand t = PMF.pure 0 := by
    change (st.demand t).map _ = _; rw [hD, PMF.pure_map]
    exact congrArg PMF.pure (Fin.ext (by simp))
  rw [fhActionVal_sairp_eq, hcap, Finset.sum_eq_single 0
      (fun d _ hd ↦ by simp [PMF.pure_apply, hd]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, Fin.val_zero,
    st.realizedReward_def, hs2, Nat.zero_min, Nat.cast_zero, mul_zero, zero_sub]
  ring

private lemma ce_q_eval (s1 : Fin (counterexampleStation.batteries + 1)) (a : ℤ × ℕ)
    (ha : a ∈ counterexampleStation.feasActions
      (s1, ⟨1, by norm_num [counterexampleStation]⟩))
    (hcase : (a.2 = 0 ∧ (a.1 = -1 ∨ a.1 = 0 ∨ a.1 = 1)) ∨ (a.2 = 1 ∧ a.1 = 0)) :
    let n0 := s1.1 + a.2 + posAction a.1 - negAction a.1
    let rate : ℝ := if a.2 = 0 then 25 else 50
    ProbabilityTheory.fhActionVal counterexampleStation.transitionPMF
      counterexampleStation.expectedReward 1 counterexampleStation.terminalReward
      (s1, ⟨1, by norm_num [counterexampleStation]⟩) a =
      -(10 : ℝ) * (a.2 : ℝ) + rate * (n0 : ℝ) := by
  dsimp only
  have hs2 : (⟨1, by norm_num [counterexampleStation]⟩ :
      Fin (counterexampleStation.gridSteps + 2)) ≠ 0 := by decide
  have hs2_2 : (⟨2, by norm_num [counterexampleStation]⟩ :
      Fin (counterexampleStation.gridSteps + 2)) ≠ 0 := by decide
  have hnc : counterexampleStation.nextCap ⟨1, by norm_num [counterexampleStation]⟩ a =
      if a.2 = 0 then ⟨1, by norm_num [counterexampleStation]⟩
      else ⟨2, by norm_num [counterexampleStation]⟩ := by
    refine nextCap_index_one_cases counterexampleStation counterexampleStation.gridSteps_pos a
        ?_ ?_ <;>
      · intro h; rcases a with ⟨a1, a2⟩; dsimp only at hcase h ⊢
        rw [counterexampleStation.rawNextCap_eq_simplified, capVal_index_one]
        rcases hcase with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp_all [posAction_def, negAction_def] <;> norm_num [counterexampleStation]
  have hrate1 : counterexampleStation.swapRate ⟨1, by norm_num [counterexampleStation]⟩ = 25 := by
    rw [swapRate_index_one]; rfl
  have hrate2 : counterexampleStation.swapRate ⟨2, by norm_num [counterexampleStation]⟩ = 50 := by
    rw [swapRate_index_two counterexampleStation counterexampleStation.gridSteps_pos]
    norm_num [counterexampleStation]
  rw [fhActionVal_of_demand_pure_zero counterexampleStation rfl
      counterexampleStation.terminalReward hs2 a,
    counterexampleStation.terminalReward_def, transitionMap_fst, transitionMap_snd,
    counterexampleStation.nextCharge_val_of_feas hs2 ha, hnc]
  split_ifs <;>
    (simp only [hrate1, hrate2, Fin.val_zero, Nat.zero_min, tsub_zero]
     change -(0 : ℝ) * _ + 0 * _ - 10 * _ + _ = _; ring)

private lemma feasActions_index_one_bounds (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) {a1 : ℤ} {a2 : ℕ}
    (ha : (a1, a2) ∈ st.feasActions (s1, ⟨1, by omega⟩)) :
    a2 ≤ st.batteries - s1.1 ∧
      -(s1.1 : ℤ) ≤ a1 ∧ -(st.plugins : ℤ) ≤ a1 ∧
      a1 ≤ ((st.batteries - s1.1 - a2 : ℕ) : ℤ) := by
  have hs2 : (⟨1, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 :=
    fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  obtain ⟨ha2, hlo, hhi⟩ := (st.mem_feasActions_pos_iff hs2).mp ha
  exact ⟨ha2, (le_max_left _ _).trans hlo, (le_max_right _ _).trans hlo,
    hhi.trans (min_le_left _ _)⟩

private lemma ce_q_bound (s1 : Fin (counterexampleStation.batteries + 1)) (a : ℤ × ℕ)
    (ha : a ∈ counterexampleStation.feasActions
      (s1, ⟨1, by norm_num [counterexampleStation]⟩)) :
    ProbabilityTheory.fhActionVal counterexampleStation.transitionPMF
      counterexampleStation.expectedReward 1 counterexampleStation.terminalReward
      (s1, ⟨1, by norm_num [counterexampleStation]⟩) a ≤ if s1 = 0 then 40 else 25 := by
  rcases a with ⟨a1, a2⟩
  have hs1_cases : s1 = 0 ∨ s1 = 1 := by
    rcases s1 with ⟨v, hv⟩; change v < 1 + 1 at hv; interval_cases v <;> [left; right] <;> rfl
  rcases hs1_cases with rfl | rfl
  · obtain ⟨ha2, ha1_lo, _, ha1_hi⟩ := feasActions_index_one_bounds counterexampleStation 0 ha
    change a2 ≤ 1 - 0 at ha2; change -(0 : ℤ) ≤ a1 at ha1_lo
    change a1 ≤ ((1 - 0 - a2 : ℕ) : ℤ) at ha1_hi
    have : a2 ≤ 1 ∧ a1 ≤ (1 - a2 : ℤ) := by omega
    rcases this with ⟨ha2', ha1_hi'⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    interval_cases a2 <;> interval_cases a1 <;>
      (rw [ce_q_eval 0 _ ha (by omega)]
       simp only [Fin.val_zero, posAction_def, negAction_def, ↓reduceIte]; norm_num)
  · obtain ⟨ha2, ha1_lo, _, ha1_hi⟩ := feasActions_index_one_bounds counterexampleStation 1 ha
    have h1v : (1 : Fin (counterexampleStation.batteries + 1)).1 = 1 := rfl
    change a2 ≤ 1 - 1 at ha2; change -(1 : ℤ) ≤ a1 at ha1_lo
    change a1 ≤ ((1 - 1 - a2 : ℕ) : ℤ) at ha1_hi
    have ha2' : a2 = 0 := by omega
    subst ha2'
    have ha1_hi' : a1 ≤ 0 := by omega
    have h1ne : (1 : Fin (counterexampleStation.batteries + 1)) ≠ 0 :=
      fun h ↦ by have hv := congrArg Fin.val h; revert hv; decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1ne]
    interval_cases a1 <;>
      (rw [ce_q_eval 1 _ ha (by omega)]
       simp only [h1v, posAction_def, negAction_def, ↓reduceIte]; norm_num)

private lemma optValue_one_eq_of_bound (st : BatterySwapStation) (hH : st.horizon = 2)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a0 : ℤ × ℕ)
    (ha0 : a0 ∈ st.feasActions s) (v : ℝ)
    (hq0 : ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
      s a0 = v)
    (hub : ∀ a ∈ st.feasActions s,
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
        s a ≤ v) :
    st.optValue 1 s = v := by
  change ProbabilityTheory.fhOptValue _ _ _ _ _ _ _ _ = v
  rw [ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ (by omega : 1 < st.horizon),
    ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega : st.horizon ≤ 2)]
  refine le_antisymm ?_ (hq0 ▸ ProbabilityTheory.fhActionVal_le_fhOptBellmanOp
    (fun _ u ↦ st.feasActions u) (fun _ u ↦ st.feasActions_nonempty u)
    st.transitionPMF st.expectedReward 1 st.terminalReward s ha0)
  rw [ProbabilityTheory.fhOptBellmanOp_apply]
  exact Finset.sup'_le _ _ hub

/-- Counterexample disproving Theorems 3 and 4 (`\label{Thm4}`,
`TS_Manuscript.tex:459, 464, 1534, 1625`) as stated: on `counterexampleStation`, $(0, \theta)
\preceq (1, \theta)$, yet $V_1^*(0, \theta) = 40 > 25 = V_1^*(1, \theta)$ because replacing the
depleted battery at $s^1_1 = 0$ upgrades capacity to $1$, whereas replacement is infeasible at
$s^1_1 = 1$. -/
theorem thm4_thm5_counterexample :
    let st := counterexampleStation
    let s2 : Fin (st.gridSteps + 2) := ⟨1, by norm_num [st, counterexampleStation]⟩
    st.optValue 1 (0, s2) = 40 ∧
      st.optValue 1 (1, s2) = 25 ∧
      ¬ Monotone (fun s1 ↦ st.optValue 1 (s1, s2)) ∧
      ¬ Monotone (st.optValue 1) := by
  dsimp only
  let s2 : Fin (counterexampleStation.gridSteps + 2) :=
    ⟨1, by norm_num [counterexampleStation]⟩
  have hs2 : s2 ≠ 0 := by decide
  have hfeas01 : ((0 : ℤ), 1) ∈ counterexampleStation.feasActions (0, s2) :=
    (counterexampleStation.mem_feasActions_pos_iff hs2).mpr (by norm_num [counterexampleStation])
  have hfeas10 : ((0 : ℤ), 0) ∈ counterexampleStation.feasActions (1, s2) :=
    counterexampleStation.zero_mem_feasActions (1, s2)
  have hv0 : counterexampleStation.optValue 1 (0, s2) = 40 :=
    optValue_one_eq_of_bound counterexampleStation rfl (0, s2) (0, 1) hfeas01 40
      (by rw [ce_q_eval 0 (0, 1) hfeas01 (Or.inr ⟨rfl, rfl⟩)]
          simp only [posAction_zero, negAction_zero]; norm_num [counterexampleStation])
      fun a ha ↦ (ce_q_bound 0 a ha).trans (by simp)
  have hv1 : counterexampleStation.optValue 1 (1, s2) = 25 :=
    optValue_one_eq_of_bound counterexampleStation rfl (1, s2) (0, 0) hfeas10 25
      (by rw [ce_q_eval 1 (0, 0) hfeas10 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)]
          simp only [posAction_zero, negAction_zero]; norm_num [counterexampleStation])
      fun a ha ↦ (ce_q_bound 1 a ha).trans
        (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)])
  refine ⟨hv0, hv1, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hle := hm (by decide : (0 : Fin (counterexampleStation.batteries + 1)) ≤ 1); linarith
  · have hle := hm (by decide : ((0 : Fin (counterexampleStation.batteries + 1)), s2) ≤ (1, s2))
    linarith

/-- Concrete counterexample to the absorbing-boundary claim in the proof of `\label{Thm5}`
(`TS_Manuscript.tex:1639–1640`): `(1, 0) ≤ (1, ⟨1, _⟩)` and `(0, 0)` is feasible in both states,
yet under demand `d = 1`, `transitionMap` strictly decreases. -/
theorem thm5_cond1_absorbing_counterexample :
    let st := counterexampleStation
    let s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, 0)
    let s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) :=
      (1, ⟨1, by norm_num [st, counterexampleStation]⟩)
    s ≤ s' ∧ (0, 0) ∈ st.feasActions s ∧ (0, 0) ∈ st.feasActions s' ∧
      ¬ (st.transitionMap s (0, 0) 1 ≤ st.transitionMap s' (0, 0) 1) :=
  absorbing_transition_counterexample counterexampleStation

/-! ### Non-Degenerate Counterexample, Disproofs, and Non-Vacuity Witness -/

private lemma fhActionVal_twoPoint_eq (st : BatterySwapStation)
    (hD : st.demand = twoPointDemand) (t : ℕ)
    (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (a : ℤ × ℕ) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t v s a =
      (1 / 2 : ℝ) * (st.realizedReward t s a 0 + v (st.transitionMap s a 0)) +
        (1 / 2 : ℝ) * (st.realizedReward t s a 1 +
          v (st.transitionMap s a ⟨1, Nat.lt_succ_of_le st.batteries_pos⟩)) := by
  classical
  have hM : 1 ≤ st.batteries := st.batteries_pos
  have hcap : ∀ d : Fin (st.batteries + 1),
      (st.cappedDemand t d).toReal = if d.1 = 0 ∨ d.1 = 1 then (1 / 2 : ℝ) else 0 := fun d ↦ by
    have hmap : st.cappedDemand t = (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
        (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
        (fun b : Bool ↦ if b then (⟨1, Nat.lt_succ_of_le hM⟩ : Fin (st.batteries + 1))
          else (0 : Fin (st.batteries + 1))) := by
      change (st.demand t).map _ = _
      rw [hD, show twoPointDemand t = (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
        (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
        (fun b : Bool ↦ if b then (1 : ℕ) else 0) from rfl, PMF.map_comp]
      congr 1; funext b; cases b <;> ext <;> simp [min_eq_left hM]
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    rcases d with ⟨_ | _ | d, hd⟩ <;> simp [Fin.ext_iff, PMF.ofFintype_apply]
  rw [fhActionVal_sairp_eq]
  have h01 : (0 : Fin (st.batteries + 1)) ≠ ⟨1, Nat.lt_succ_of_le hM⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add (0 : Fin (st.batteries + 1)) ⟨1, Nat.lt_succ_of_le hM⟩ h01
      (fun d _ hne ↦ by
        have hv0 : d.1 ≠ 0 := fun h ↦ hne.1 (Fin.ext h)
        have hv1 : d.1 ≠ 1 := fun h ↦ hne.2 (Fin.ext h)
        rw [hcap d]; simp [hv0, hv1])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
    hcap 0, hcap ⟨1, Nat.lt_succ_of_le hM⟩]
  simp only [Fin.val_zero, true_or, or_true, ↓reduceIte]

/-- Non-degenerate counterexample station ($M = 2, \Phi = 1, H = 2, L = 2, \theta = \frac{4}{5},
\varepsilon = \frac{1}{10}, \delta^C = \frac{1}{100}, \beta = 30, K_t = 1, J_t = 1, L_t = 10$,
2-point demand on $\{0, 1\}$) with strictly positive costs, revenues, degradation, and stochastic
demand. -/
def nondegenerateCounterexampleStation : BatterySwapStation :=
  { batteries := 2, batteries_pos := (by decide), plugins := 1,
    horizon := 2, horizon_pos := (by decide),
    threshold := 4 / 5, threshold_pos := (by norm_num), threshold_lt_one := (by norm_num),
    gridSteps := 2, gridSteps_pos := (by decide), eps := 1 / 10, eps_pos := (by norm_num),
    grid_end := (by norm_num), degradation := 1 / 100, degradation_nonneg := (by norm_num),
    degradation_le_one := (by norm_num), beta := 30, beta_nonneg := (by norm_num),
    chargeCost := fun _ ↦ 1, chargeCost_nonneg := fun _ ↦ (by norm_num),
    dischargeRev := fun _ ↦ 1, dischargeRev_nonneg := fun _ ↦ (by norm_num),
    dischargeRev_le_beta := fun _ ↦ (by norm_num),
    replaceCost := fun _ ↦ 10, replaceCost_nonneg := fun _ ↦ (by norm_num),
    demand := twoPointDemand }

private lemma nondeg_q_eval
    (s1 : Fin (nondegenerateCounterexampleStation.batteries + 1)) (a : ℤ × ℕ)
    (ha : a ∈ nondegenerateCounterexampleStation.feasActions
      (s1, ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩))
    (ha2 : a.2 = 0 ∨ a.2 = 1) (ha1 : a.1 = -1 ∨ a.1 = 0 ∨ a.1 = 1) :
    let n0 := s1.1 + a.2 + posAction a.1 - negAction a.1
    let n1 := s1.1 + a.2 + posAction a.1 - negAction a.1 - min 1 (s1.1 - negAction a.1)
    let rate : ℝ := if a.2 = 0 then 30 else 45
    ProbabilityTheory.fhActionVal nondegenerateCounterexampleStation.transitionPMF
      nondegenerateCounterexampleStation.expectedReward 1
      nondegenerateCounterexampleStation.terminalReward
      (s1, ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩) a =
      (1 / 2 : ℝ) * (30 * ((min 0 (s1.1 - negAction a.1) : ℕ) : ℝ) -
          (posAction a.1 : ℝ) + (negAction a.1 : ℝ) - 10 * (a.2 : ℝ) + rate * (n0 : ℝ)) +
      (1 / 2 : ℝ) * (30 * ((min 1 (s1.1 - negAction a.1) : ℕ) : ℝ) -
          (posAction a.1 : ℝ) + (negAction a.1 : ℝ) - 10 * (a.2 : ℝ) + rate * (n1 : ℝ)) := by
  dsimp only
  let s2 : Fin (nondegenerateCounterexampleStation.gridSteps + 2) :=
    ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩
  let s2_2 : Fin (nondegenerateCounterexampleStation.gridSteps + 2) :=
    ⟨2, by norm_num [nondegenerateCounterexampleStation]⟩
  have hs2 : s2 ≠ 0 := by decide
  have hs2_2 : s2_2 ≠ 0 := by decide
  have hnc : nondegenerateCounterexampleStation.nextCap s2 a =
      if a.2 = 0 then s2 else s2_2 := by
    refine nextCap_index_one_cases nondegenerateCounterexampleStation
      nondegenerateCounterexampleStation.gridSteps_pos a ?_ ?_ <;>
      · intro h; rcases a with ⟨a1, a2⟩; dsimp only at ha2 ha1 h ⊢
        rw [nondegenerateCounterexampleStation.rawNextCap_eq_simplified, capVal_index_one]
        rcases ha2 with rfl | rfl <;> rcases ha1 with rfl | rfl | rfl <;>
          simp_all [posAction_def, negAction_def] <;> norm_num [nondegenerateCounterexampleStation]
  have hrate1 : nondegenerateCounterexampleStation.swapRate s2 = 30 := by
    rw [show s2 = ⟨1, by omega⟩ from rfl, swapRate_index_one]; rfl
  have hrate2 : nondegenerateCounterexampleStation.swapRate s2_2 = 45 := by
    rw [show s2_2 = ⟨2, by norm_num [nondegenerateCounterexampleStation]⟩ from rfl,
      swapRate_index_two nondegenerateCounterexampleStation (by decide)]
    norm_num [nondegenerateCounterexampleStation]
  rw [fhActionVal_twoPoint_eq nondegenerateCounterexampleStation rfl,
    nondegenerateCounterexampleStation.realizedReward_def,
    nondegenerateCounterexampleStation.realizedReward_def,
    nondegenerateCounterexampleStation.terminalReward_def,
    nondegenerateCounterexampleStation.terminalReward_def]
  simp only [s2, hs2, ↓reduceIte, hrate1]
  rw [transitionMap_fst, transitionMap_snd, transitionMap_fst, transitionMap_snd,
    nondegenerateCounterexampleStation.nextCharge_val_of_feas hs2 ha,
    nondegenerateCounterexampleStation.nextCharge_val_of_feas hs2 ha, hnc]
  split_ifs <;>
    (simp only [hrate1, hrate2, Fin.val_zero]; dsimp only [nondegenerateCounterexampleStation]
     norm_num)

private lemma nondeg_q_bound
    (s1 : Fin (nondegenerateCounterexampleStation.batteries + 1)) (a : ℤ × ℕ)
    (ha : a ∈ nondegenerateCounterexampleStation.feasActions
      (s1, ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩))
    (hs1 : s1 = 1 ∨ s1 = 2) :
    ProbabilityTheory.fhActionVal nondegenerateCounterexampleStation.transitionPMF
      nondegenerateCounterexampleStation.expectedReward 1
      nondegenerateCounterexampleStation.terminalReward
      (s1, ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩) a ≤
      if s1 = 1 then 145 / 2 else 60 := by
  rcases a with ⟨a1, a2⟩
  rcases hs1 with rfl | rfl
  · obtain ⟨ha2, ha1_lo, _, ha1_hi⟩ :=
      feasActions_index_one_bounds nondegenerateCounterexampleStation 1 ha
    have h1 : (1 : Fin (nondegenerateCounterexampleStation.batteries + 1)).1 = 1 := rfl
    change a2 ≤ 2 - 1 at ha2; change -(1 : ℤ) ≤ a1 at ha1_lo
    change a1 ≤ ((2 - 1 - a2 : ℕ) : ℤ) at ha1_hi
    have : a2 ≤ 1 ∧ a1 ≤ (1 - a2 : ℤ) := by omega
    rcases this with ⟨ha2', ha1_hi'⟩
    interval_cases a2 <;> interval_cases a1 <;>
      (rw [nondeg_q_eval 1 _ ha (by omega) (by omega)]
       simp only [h1, posAction_def, negAction_def, ↓reduceIte]; norm_num)
  · obtain ⟨ha2, _, ha1_lo, ha1_hi⟩ :=
      feasActions_index_one_bounds nondegenerateCounterexampleStation 2 ha
    have h2 : (2 : Fin (nondegenerateCounterexampleStation.batteries + 1)).1 = 2 := rfl
    change a2 ≤ 2 - 2 at ha2; change -(1 : ℕ) ≤ a1 at ha1_lo
    change a1 ≤ ((2 - 2 - a2 : ℕ) : ℤ) at ha1_hi
    have ha2' : a2 = 0 := by omega
    subst ha2'
    have ha1_hi' : a1 ≤ 0 := by omega
    interval_cases a1 <;>
      (rw [nondeg_q_eval 2 _ ha (Or.inl rfl) (by omega)]
       simp only [h2, posAction_def, negAction_def, ↓reduceIte]; norm_num)

/-- Non-degenerate counterexample to `\label{Thm4}` and `\label{Thm5}`: on
`nondegenerateCounterexampleStation`, $V_1^*(1, \theta) = \frac{145}{2} > 60 = V_1^*(2, \theta)$,
so $V_1^*$ is neither monotone in $s^1_1$ nor jointly monotone in $(s^1_1, s^2_1)$. -/
theorem thm4_thm5_counterexample_nondegenerate :
    let st := nondegenerateCounterexampleStation
    let s2 : Fin (st.gridSteps + 2) := ⟨1, by norm_num [st, nondegenerateCounterexampleStation]⟩
    st.optValue 1 (1, s2) = 145 / 2 ∧ st.optValue 1 (2, s2) = 60 ∧
      st.optValue 1 (1, s2) > st.optValue 1 (2, s2) ∧
      ¬ Monotone (fun s1 ↦ st.optValue 1 (s1, s2)) ∧ ¬ Monotone (st.optValue 1) := by
  dsimp only
  let s2 : Fin (nondegenerateCounterexampleStation.gridSteps + 2) :=
    ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩
  have hs2 : s2 ≠ 0 := by decide
  have hfeas_01 : ((0 : ℤ), 1) ∈ nondegenerateCounterexampleStation.feasActions (1, s2) :=
    (nondegenerateCounterexampleStation.mem_feasActions_pos_iff hs2).mpr
      (by norm_num [nondegenerateCounterexampleStation])
  have hfeas_00 : ((0 : ℤ), 0) ∈ nondegenerateCounterexampleStation.feasActions (2, s2) :=
    nondegenerateCounterexampleStation.zero_mem_feasActions (2, s2)
  have hv1 : nondegenerateCounterexampleStation.optValue 1 (1, s2) = 145 / 2 :=
    optValue_one_eq_of_bound nondegenerateCounterexampleStation rfl (1, s2) (0, 1) hfeas_01
      (145 / 2)
      (by rw [nondeg_q_eval 1 (0, 1) hfeas_01 (Or.inr rfl) (Or.inr (Or.inl rfl))]
          simp only [posAction_zero, negAction_zero, Nat.cast_zero]
          norm_num [nondegenerateCounterexampleStation])
      fun a ha ↦ (nondeg_q_bound 1 a ha (Or.inl rfl)).trans (by simp)
  have hv2 : nondegenerateCounterexampleStation.optValue 1 (2, s2) = 60 :=
    optValue_one_eq_of_bound nondegenerateCounterexampleStation rfl (2, s2) (0, 0) hfeas_00
      60
      (by rw [nondeg_q_eval 2 (0, 0) hfeas_00 (Or.inl rfl) (Or.inr (Or.inl rfl))]
          simp only [posAction_zero, negAction_zero, Nat.cast_zero]
          norm_num [nondegenerateCounterexampleStation])
      fun a ha ↦ (nondeg_q_bound 2 a ha (Or.inr rfl)).trans (by simp)
  refine ⟨hv1, hv2, by linarith, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hle := hm (show (1 : Fin (nondegenerateCounterexampleStation.batteries + 1)) ≤ 2 from
      Fin.mk_le_mk.mpr (by decide : 1 ≤ 2))
    linarith
  · have hle := hm (show ((1 : Fin (nondegenerateCounterexampleStation.batteries + 1)), s2) ≤
        (2, s2) from ⟨Fin.mk_le_mk.mpr (by decide : 1 ≤ 2), le_rfl⟩)
    linarith

/-- Non-degenerate counterexample to the absorbing-boundary claim in `\label{Thm5}`
(`TS_Manuscript.tex:1639–1640`) on `nondegenerateCounterexampleStation`: `(1, 0) ≤ (1, ⟨1, _⟩)`
and `(0, 0)` is feasible in both states, yet under demand `d = 1`, `transitionMap` strictly
decreases. -/
theorem thm5_cond1_absorbing_counterexample_nondegenerate :
    let st := nondegenerateCounterexampleStation
    let s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) := (1, 0)
    let s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) :=
      (1, ⟨1, by norm_num [st, nondegenerateCounterexampleStation]⟩)
    s ≤ s' ∧ (0, 0) ∈ st.feasActions s ∧ (0, 0) ∈ st.feasActions s' ∧
      ¬ (st.transitionMap s (0, 0) 1 ≤ st.transitionMap s' (0, 0) 1) :=
  absorbing_transition_counterexample nondegenerateCounterexampleStation

/-- Case-2 disproof of Theorem 3 (`\label{Thm4}`, `TS_Manuscript.tex:459`): it is false that
for every valid SAIRP station `st`, epoch `t`, and capacity level `s2`, `st.optValue t (·, s2)`
is monotone non-decreasing in the battery inventory `s1`. -/
theorem thm4_disproof :
    ¬ ∀ (st : BatterySwapStation) (t : ℕ) (s2 : Fin (st.gridSteps + 2)),
      Monotone (fun s1 ↦ st.optValue t (s1, s2)) := fun h ↦
  thm4_thm5_counterexample_nondegenerate.2.2.2.1
    (h nondegenerateCounterexampleStation 1 ⟨1, by norm_num [nondegenerateCounterexampleStation]⟩)

/-- Case-2 disproof of Theorem 4 (`\label{Thm5}`, `TS_Manuscript.tex:464`): it is false that
for every valid SAIRP station `st` and epoch `t`, `st.optValue t` is jointly monotone
non-decreasing in `(s1, s2)`. -/
theorem thm5_disproof :
    ¬ ∀ (st : BatterySwapStation) (t : ℕ), Monotone (st.optValue t) := fun h ↦
  thm4_thm5_counterexample_nondegenerate.2.2.2.2 (h nondegenerateCounterexampleStation 1)

/-- Non-vacuity witness for the Section 3 SAIRP model: there exists a
`BatterySwapStation` satisfying every standing structural and strict positivity condition of
Section 3 (`M > 0`, `\Phi > 0`, `H > 0`, `0 < \theta < 1`, `L > 0`, `\varepsilon > 0`,
`\theta + L\varepsilon = 1`, `0 < \delta^C < 1`, `\beta > 0`, `K_t > 0`, `0 < J_t \le \beta`,
`L_t > 0`, and non-degenerate two-point stochastic demand at every epoch). -/
theorem standing_hypotheses_nonvacuity :
    ∃ st : BatterySwapStation,
      0 < st.batteries ∧ 0 < st.plugins ∧ 0 < st.horizon ∧
      0 < st.threshold ∧ st.threshold < 1 ∧ 0 < st.gridSteps ∧
      0 < st.eps ∧ st.threshold + (st.gridSteps : ℝ) * st.eps = 1 ∧
      0 < st.degradation ∧ st.degradation < 1 ∧ 0 < st.beta ∧
      (∀ t, 0 < st.chargeCost t ∧ 0 < st.dischargeRev t ∧
        st.dischargeRev t ≤ st.beta ∧ 0 < st.replaceCost t) ∧
      (∀ t, ∃ d1 d2 : ℕ, d1 ≠ d2 ∧ 0 < st.demand t d1 ∧ 0 < st.demand t d2) := by
  refine ⟨nondegenerateCounterexampleStation, by decide, by decide, by decide,
    ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, fun t ↦ ⟨0, 1, by decide, ?_, ?_⟩⟩
  all_goals try (norm_num [nondegenerateCounterexampleStation]; done)
  all_goals
    change 0 < ((PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal)) _).map
      (fun b : Bool ↦ if b then (1 : ℕ) else 0)) _
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [PMF.ofFintype_apply]

end Papers.arxiv_2105_07026

end
end
