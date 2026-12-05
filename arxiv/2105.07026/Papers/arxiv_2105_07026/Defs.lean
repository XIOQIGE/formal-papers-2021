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

public import Papers.arxiv_2105_07026.StationModel

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic SAIRP Markov Decision Process Formulation

Core formalization of Section 3 (`\label{ProblemStatement}`, Equations `(6)`–`(11)`) of Asadi and
Nurre Pinkley (`arXiv:2105.07026v1`): the finite-horizon Markov Decision Process (MDP) model for
the stochastic Scheduling, Allocation, and Inventory Replenishment Problem (SAIRP) at a battery
swap station, built on `Papers.arxiv_2105_07026.StationModel`,
`ProbabilityTheory.fhDisturbanceKernel`, `ProbabilityTheory.fhPolicyValue`,
`ProbabilityTheory.fhDisturbanceReward`, and `ProbabilityTheory.fhOptValue`.

## Main declarations

- `Papers.arxiv_2105_07026.BatterySwapStation.cappedDemand`,
  `Papers.arxiv_2105_07026.BatterySwapStation.transitionMap`,
  `Papers.arxiv_2105_07026.BatterySwapStation.transitionPMF`: truncated demand disturbance and
  piecewise transition probability kernel.
- `Papers.arxiv_2105_07026.BatterySwapStation.swapRate`,
  `Papers.arxiv_2105_07026.BatterySwapStation.realizedReward`,
  `Papers.arxiv_2105_07026.BatterySwapStation.expectedReward`,
  `Papers.arxiv_2105_07026.BatterySwapStation.terminalReward`,
  `Papers.arxiv_2105_07026.BatterySwapStation.policyValue`,
  `Papers.arxiv_2105_07026.BatterySwapStation.optValue`: swap revenue, immediate/expected/terminal
  rewards, and MDP value functions.
- `Papers.arxiv_2105_07026.benchmarkStation`,
  `Papers.arxiv_2105_07026.benchmarkStation_example`: Section 3 benchmark instance ($M = 100,
  s^1 = 80, s^2 = 0.85, a^1 = 10, a^2 = 5$).

## Source correspondence

- `TS_Manuscript.tex` Section 3 (`\label{ProblemStatement}`, lines 223–400): state space
  $S = S^1 \times S^2$, action sets $A_{s_t}$, Equations `(1)`–`(11)`, and Section 3 numerical
  example (`TS_Manuscript.tex:356`).

## Modeling notes

In the absorbing state $s^2_t = 0$, swapping is explicitly disallowed per
`TS_Manuscript.tex:233,319,1639`, so `nextCharge` leaves $s^1_t$ unchanged and `swapRate 0 = 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_07026

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-! ### Transition Probability Kernel (Equation 6) -/

/-- Truncated demand disturbance distribution $\min(D_t, M)$ on `Fin (st.batteries + 1)`. -/
def cappedDemand (t : ℕ) : PMF (Fin (st.batteries + 1)) :=
  (st.demand t).map (fun d ↦ ⟨min d st.batteries, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Realized two-dimensional next-state map driven by truncated demand disturbance `d`. -/
def transitionMap (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : Fin (st.batteries + 1)) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) :=
  (st.nextCharge s a d.1, st.nextCap s.2 a)

/-- MDP state transition kernel $p_t(j \mid s, a)$ defined as the pushforward of
`st.cappedDemand t` via `ProbabilityTheory.fhDisturbanceKernel`. -/
def transitionPMF (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) : PMF (Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :=
  ProbabilityTheory.fhDisturbanceKernel (st.cappedDemand t) (fun s a d ↦ st.transitionMap s a d)
    s a

lemma transitionPMF_def (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) :
    st.transitionPMF t s a =
      ProbabilityTheory.fhDisturbanceKernel (st.cappedDemand t)
        (fun s a d ↦ st.transitionMap s a d) s a := (rfl)

@[simp, grind =]
lemma transitionPMF_absorbing (t : ℕ) (s1 : Fin (st.batteries + 1)) (a : ℤ × ℕ) :
    st.transitionPMF t (s1, 0) a = PMF.pure (s1, 0) := by
  rw [transitionPMF_def, ProbabilityTheory.fhDisturbanceKernel_def]
  have hconst : (fun d : Fin (st.batteries + 1) ↦ st.transitionMap (s1, 0) a d) =
      fun _ ↦ (s1, 0) := by
    ext d <;> simp [transitionMap]
  rw [hconst]
  exact PMF.map_const _ _

/-- Exact piecewise transition formula matching Equation `(6)` in `ℝ≥0∞`. -/
theorem transitionPMF_apply_eq (t : ℕ) {s1 : Fin (st.batteries + 1)}
    {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) {a1 : ℤ} {a2 : ℕ}
    (ha : (a1, a2) ∈ st.feasActions (s1, s2))
    (j : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.transitionPMF t (s1, s2) (a1, a2) j =
      if j.2 = st.nextCap s2 (a1, a2) then
        if a2 + posAction a1 < j.1.1 ∧
            j.1.1 ≤ s1.1 + a2 + posAction a1 - negAction a1 then
          st.demand t (s1.1 + a2 + posAction a1 - negAction a1 - j.1.1)
        else if j.1.1 = a2 + posAction a1 then
          ∑' d : ℕ, if s1.1 - negAction a1 ≤ d then st.demand t d else 0
        else 0
      else 0 := by
  classical
  obtain ⟨_, ha1m, _, _, _⟩ := st.mem_feasActions_bounds ha
  dsimp only at ha1m
  rw [transitionPMF_def, ProbabilityTheory.fhDisturbanceKernel_def, cappedDemand, PMF.map_comp,
    PMF.map_apply]
  dsimp only [Function.comp_apply]
  have hstep : ∀ d : ℕ,
      (j = st.transitionMap (s1, s2) (a1, a2)
        ⟨min d st.batteries, Nat.lt_succ_of_le (min_le_right _ _)⟩) ↔
      (j.2 = st.nextCap s2 (a1, a2) ∧
        j.1.1 = s1.1 + a2 + posAction a1 - negAction a1 - min d (s1.1 - negAction a1)) := by
    intro d
    rw [Prod.ext_iff, Fin.ext_iff]
    simp only [transitionMap, st.nextCharge_val_of_feas hs2 ha]
    have hmin : min (min d st.batteries) (s1.1 - negAction a1) = min d (s1.1 - negAction a1) := by
      have : s1.1 ≤ st.batteries := by omega
      omega
    rw [hmin]
    tauto
  simp_rw [hstep]
  by_cases hj2 : j.2 = st.nextCap s2 (a1, a2)
  · simp only [hj2, true_and, ↓reduceIte]
    by_cases hmid : a2 + posAction a1 < j.1.1 ∧
        j.1.1 ≤ s1.1 + a2 + posAction a1 - negAction a1
    · simp only [hmid, and_self, ↓reduceIte]
      let u := s1.1 + a2 + posAction a1 - negAction a1 - j.1.1
      have hsingle : ∀ d : ℕ,
          (j.1.1 = s1.1 + a2 + posAction a1 - negAction a1 - min d (s1.1 - negAction a1)) ↔
            d = u := fun d ↦ by
        dsimp [u]; omega
      simp only [hsingle]
      exact tsum_ite_eq u (st.demand t)
    · simp only [hmid, ↓reduceIte]
      by_cases hbot : j.1.1 = a2 + posAction a1
      · simp only [hbot, ↓reduceIte]
        refine tsum_congr fun d ↦ ?_
        have hcond : (a2 + posAction a1 =
            s1.1 + a2 + posAction a1 - negAction a1 - min d (s1.1 - negAction a1)) ↔
            s1.1 - negAction a1 ≤ d := by omega
        by_cases hc : s1.1 - negAction a1 ≤ d
        · simp only [hc, hcond.mpr hc, ↓reduceIte]
        · simp only [hc, mt hcond.mp hc, ↓reduceIte]
      · simp only [hbot, ↓reduceIte]
        have hzero : ∀ d : ℕ, ¬ (j.1.1 = s1.1 + a2 + posAction a1 - negAction a1 -
            min d (s1.1 - negAction a1)) := fun d hd ↦ by
          apply hbot
          by_cases hlt : j.1.1 < a2 + posAction a1
          · omega
          · have hgt : s1.1 + a2 + posAction a1 - negAction a1 < j.1.1 := by omega
            omega
        simp [hzero]
  · simp [hj2]

/-! ### Immediate, Expected, and Terminal Rewards and Value Functions (Equations 7–11) -/

/-- Capacity-dependent revenue per battery swap:
$\rho_{s^2} = \beta \left(1 + \frac{s^2 - \theta}{1 - \theta}\right)$ for $s^2 \ge \theta$, and
$0$ in the absorbing state $s^2 = 0$. -/
def swapRate (s2 : Fin (st.gridSteps + 2)) : ℝ :=
  if s2 = 0 then 0
  else st.beta * (1 + (st.capVal s2 - st.threshold) / (1 - st.threshold))

lemma swapRate_def (s2 : Fin (st.gridSteps + 2)) :
    st.swapRate s2 = if s2 = 0 then 0
      else st.beta * (1 + (st.capVal s2 - st.threshold) / (1 - st.threshold)) := (rfl)

@[simp, grind =]
lemma swapRate_absorbing : st.swapRate 0 = 0 := by simp [swapRate]

lemma swapRate_eq_simplified {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) :
    st.swapRate s2 = st.beta * (1 + st.capVal s2 - 2 * st.threshold) / (1 - st.threshold) := by
  have hne : 1 - st.threshold ≠ 0 := sub_ne_zero.mpr st.threshold_lt_one.ne'
  simp only [swapRate_def, hs2, ↓reduceIte]
  field_simp
  ring

lemma beta_le_swapRate {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) :
    st.beta ≤ st.swapRate s2 := by
  simp only [swapRate_def, hs2, ↓reduceIte]
  have h1 : st.threshold ≤ st.capVal s2 := (st.threshold_le_capVal_iff s2).mpr hs2
  have hden : 0 < 1 - st.threshold := sub_pos.mpr st.threshold_lt_one
  have hfrac : 0 ≤ (st.capVal s2 - st.threshold) / (1 - st.threshold) :=
    div_nonneg (sub_nonneg.mpr h1) hden.le
  nlinarith [st.beta_nonneg]

lemma swapRate_le_two_beta (s2 : Fin (st.gridSteps + 2)) :
    st.swapRate s2 ≤ 2 * st.beta := by
  by_cases hs2 : s2 = 0
  · subst hs2; rw [swapRate_absorbing]; linarith [st.beta_nonneg]
  · simp only [swapRate_def, hs2, ↓reduceIte]
    have h1 : st.capVal s2 ≤ 1 := st.capVal_le_one s2
    have hden : 0 < 1 - st.threshold := sub_pos.mpr st.threshold_lt_one
    have hfrac : (st.capVal s2 - st.threshold) / (1 - st.threshold) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    nlinarith [st.beta_nonneg]

lemma swapRate_nonneg (s2 : Fin (st.gridSteps + 2)) : 0 ≤ st.swapRate s2 := by
  by_cases hs2 : s2 = 0
  · subst hs2; rw [swapRate_absorbing]
  · exact st.beta_nonneg.trans (st.beta_le_swapRate hs2)

lemma swapRate_mono : Monotone st.swapRate := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi; rw [swapRate_absorbing]; exact st.swapRate_nonneg j
  · have hj : j ≠ 0 := fun h ↦ hi (Fin.le_zero_iff.mp (h ▸ hij))
    simp only [swapRate_def, hi, hj, ↓reduceIte]
    have hden : 0 < 1 - st.threshold := sub_pos.mpr st.threshold_lt_one
    have hcap : st.capVal i ≤ st.capVal j := st.capVal_mono hij
    gcongr
    exact st.beta_nonneg

/-- Demand-realized one-period profit $r_t(s_t, a_t, D_t)$, equal to $0$ in the
absorbing state $s^2_t = 0$. -/
def realizedReward (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : ℕ) : ℝ :=
  if s.2 = 0 then 0
  else
    st.swapRate s.2 * ((min d (s.1.1 - negAction a.1) : ℕ) : ℝ) -
      st.chargeCost t * (posAction a.1 : ℝ) +
      st.dischargeRev t * (negAction a.1 : ℝ) -
      st.replaceCost t * (a.2 : ℝ)

lemma realizedReward_def (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) (d : ℕ) :
    st.realizedReward t s a d =
      if s.2 = 0 then 0
      else st.swapRate s.2 * ((min d (s.1.1 - negAction a.1) : ℕ) : ℝ) -
        st.chargeCost t * (posAction a.1 : ℝ) +
        st.dischargeRev t * (negAction a.1 : ℝ) -
        st.replaceCost t * (a.2 : ℝ) := (rfl)

@[simp, grind =]
lemma realizedReward_absorbing (t : ℕ) (s1 : Fin (st.batteries + 1)) (a : ℤ × ℕ) (d : ℕ) :
    st.realizedReward t (s1, 0) a d = 0 := by
  simp [realizedReward]

/-- Expected immediate reward $r_t(s_t, a_t) = \mathbb{E}[r_t(s_t, a_t, D_t)]$. -/
def expectedReward (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) : ℝ :=
  ProbabilityTheory.fhDisturbanceReward (st.cappedDemand t)
    (fun s a d ↦ st.realizedReward t s a d.1) s a

lemma expectedReward_def (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2))
    (a : ℤ × ℕ) :
    st.expectedReward t s a =
      ProbabilityTheory.fhDisturbanceReward (st.cappedDemand t)
        (fun s a d ↦ st.realizedReward t s a d.1) s a := (rfl)

@[simp, grind =]
lemma expectedReward_absorbing (t : ℕ) (s1 : Fin (st.batteries + 1)) (a : ℤ × ℕ) :
    st.expectedReward t (s1, 0) a = 0 := by
  simp [expectedReward_def, ProbabilityTheory.fhDisturbanceReward_def]

/-- Exact equivalence between `expectedReward` and the state-transition sum in Equation `(10)`. -/
theorem expectedReward_eq_sum_nextState (t : ℕ) {s1 : Fin (st.batteries + 1)}
    {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) {a : ℤ × ℕ}
    (ha : a ∈ st.feasActions (s1, s2)) :
    st.expectedReward t (s1, s2) a =
      ∑ j : Fin (st.batteries + 1) × Fin (st.gridSteps + 2),
        (st.transitionPMF t (s1, s2) a j).toReal *
          (st.swapRate s2 *
            (((s1.1 + a.2 + posAction a.1 - negAction a.1 : ℕ) : ℝ) - (j.1.1 : ℝ))) -
        st.chargeCost t * (posAction a.1 : ℝ) +
        st.dischargeRev t * (negAction a.1 : ℝ) -
        st.replaceCost t * (a.2 : ℝ) := by
  have hq := ProbabilityTheory.fhActionVal_disturbance_eq
    st.cappedDemand (fun _ ↦ st.transitionMap)
    (fun _ _ _ _ ↦ 0) t
    (fun j ↦ st.swapRate s2 *
      (((s1.1 + a.2 + posAction a.1 - negAction a.1 : ℕ) : ℝ) - (j.1.1 : ℝ)))
    (s1, s2) a
  simp only [ProbabilityTheory.fhActionVal_def, ProbabilityTheory.fhDisturbanceReward_def,
    mul_zero, Finset.sum_const_zero, zero_add] at hq
  have hfiber : ∀ d : Fin (st.batteries + 1),
      ((s1.1 + a.2 + posAction a.1 - negAction a.1 : ℕ) : ℝ) -
        ((st.transitionMap (s1, s2) a d).1.1 : ℝ) =
      ((min d.1 (s1.1 - negAction a.1) : ℕ) : ℝ) := fun d ↦ by
    simp only [transitionMap]
    rw [st.nextCharge_val_of_feas hs2 ha d.1]
    obtain ⟨_, ha1m, _, _, _⟩ := st.mem_feasActions_bounds ha
    dsimp only at ha1m
    have hle : min d.1 (s1.1 - negAction a.1) ≤ s1.1 + a.2 + posAction a.1 - negAction a.1 := by
      omega
    rw [Nat.cast_sub hle]
    ring
  have hsum_eq : ∑ j : Fin (st.batteries + 1) × Fin (st.gridSteps + 2),
      (st.transitionPMF t (s1, s2) a j).toReal *
        (st.swapRate s2 *
          (((s1.1 + a.2 + posAction a.1 - negAction a.1 : ℕ) : ℝ) - (j.1.1 : ℝ))) =
      ∑ d : Fin (st.batteries + 1),
        (st.cappedDemand t d).toReal *
          (st.swapRate s2 * ((min d.1 (s1.1 - negAction a.1) : ℕ) : ℝ)) := by
    rw [transitionPMF_def, hq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hfiber d]
  rw [hsum_eq, expectedReward_def, ProbabilityTheory.fhDisturbanceReward_def]
  simp_rw [realizedReward_def]
  simp only [hs2, ↓reduceIte]
  have hsum1 : ∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal = 1 :=
    PMF.sum_toReal_eq_one _
  simp_rw [sub_eq_add_neg, mul_add]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]

/-- Terminal reward $r_N(s_N)$: $\rho_{s^2_N} s^1_N$ if
$s^2_N \ge \theta$, and $0$ otherwise. -/
def terminalReward (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) : ℝ :=
  if s.2 = 0 then 0 else st.swapRate s.2 * (s.1.1 : ℝ)

lemma terminalReward_def (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.terminalReward s = if s.2 = 0 then 0 else st.swapRate s.2 * (s.1.1 : ℝ) := (rfl)

@[simp, grind =]
lemma terminalReward_absorbing (s1 : Fin (st.batteries + 1)) :
    st.terminalReward (s1, 0) = 0 := by
  simp [terminalReward]

lemma terminalReward_nonneg (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    0 ≤ st.terminalReward s := by
  by_cases hs2 : s.2 = 0
  · simp [terminalReward, hs2]
  · simp only [terminalReward_def, hs2, ↓reduceIte]
    exact mul_nonneg (st.swapRate_nonneg s.2) (Nat.cast_nonneg _)

/-- Policy evaluation value function $\upsilon_t^\pi$ instantiated via
`ProbabilityTheory.fhPolicyValue`. -/
def policyValue (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ) (t : ℕ) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward st.horizon
    π t

/-- Optimal backward-induction value function $V_t^*$ instantiated via
`ProbabilityTheory.fhOptValue`. -/
def optValue (t : ℕ) : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s) (fun _ s ↦ st.feasActions_nonempty s)
    st.transitionPMF st.expectedReward st.terminalReward st.horizon t

@[simp, grind =]
lemma optValue_absorbing (s1 : Fin (st.batteries + 1)) (t : ℕ) :
    st.optValue t (s1, 0) = 0 := by
  suffices h : ∀ d k : ℕ, k ≤ st.horizon → st.horizon - k = d → st.optValue k (s1, 0) = 0 by
    by_cases hle : t ≤ st.horizon
    · exact h (st.horizon - t) t hle rfl
    · rw [optValue, ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ (by omega),
        terminalReward_absorbing]
  intro d
  induction d with
  | zero =>
    intro k hk h0
    have hkeq : k = st.horizon := by omega
    subst hkeq
    rw [optValue, ProbabilityTheory.fhOptValue_terminal, terminalReward_absorbing]
  | succ d ih =>
    intro k hk hmd
    have hlt : k < st.horizon := by omega
    rw [optValue, ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ hlt,
      ProbabilityTheory.fhOptBellmanOp_apply]
    simp only [feasActions_absorbing, Finset.sup'_singleton, ProbabilityTheory.fhActionVal_def,
      expectedReward_absorbing, transitionPMF_absorbing, zero_add]
    have hsum : ∑ s' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2),
        (PMF.pure (s1, (0 : Fin (st.gridSteps + 2))) s').toReal *
          ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s)
            (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
            st.terminalReward st.horizon (k + 1) s' =
        st.optValue (k + 1) (s1, 0) := by
      rw [Finset.sum_eq_single (s1, 0)
        (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [PMF.pure_apply, optValue]
    rw [hsum]
    exact ih (k + 1) (by omega) (by omega)

lemma optValue_nonneg (t : ℕ) (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    0 ≤ st.optValue t s := by
  let zeroPol : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ :=
    fun _ _ ↦ (0, 0)
  have hfeas : ProbabilityTheory.IsFhFeasiblePolicy (fun _ s ↦ st.feasActions s)
      st.horizon zeroPol :=
    fun _ _ s' ↦ st.zero_mem_feasActions s'
  have hpol_nn : ∀ k s', 0 ≤ st.policyValue zeroPol k s' := by
    intro k s'
    suffices h : ∀ d m : ℕ, m ≤ st.horizon → st.horizon - m = d →
        ∀ u, 0 ≤ st.policyValue zeroPol m u by
      by_cases hle : k ≤ st.horizon
      · exact h (st.horizon - k) k hle rfl s'
      · rw [policyValue, ProbabilityTheory.fhPolicyValue_of_le _ _ _ _ _ (by omega)]
        exact st.terminalReward_nonneg s'
    intro d
    induction d with
    | zero =>
      intro m hm h0 u
      have hmeq : m = st.horizon := by omega
      subst hmeq
      rw [policyValue, ProbabilityTheory.fhPolicyValue_terminal]
      exact st.terminalReward_nonneg u
    | succ d ih =>
      intro m hm hmd u
      have hlt : m < st.horizon := by omega
      rw [policyValue, ProbabilityTheory.fhPolicyValue_step _ _ _ _ _ hlt,
        ProbabilityTheory.fhPolicyBellmanOp_apply, ProbabilityTheory.fhActionVal_def]
      have hrew : 0 ≤ st.expectedReward m u (0, 0) := by
        rw [expectedReward_def, ProbabilityTheory.fhDisturbanceReward_def]
        refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        rw [realizedReward_def]
        split_ifs with hu
        · exact le_rfl
        · simp only [posAction_zero, negAction_zero, Nat.cast_zero, mul_zero, sub_zero, add_zero]
          exact mul_nonneg (st.swapRate_nonneg u.2) (Nat.cast_nonneg _)
      have hexp : 0 ≤ ∑ s'' : Fin (st.batteries + 1) × Fin (st.gridSteps + 2),
          (st.transitionPMF m u (0, 0) s'').toReal *
            ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
              st.horizon zeroPol (m + 1) s'' :=
        Finset.sum_nonneg fun s'' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (ih (m + 1) (by omega) (by omega) s'')
      exact add_nonneg hrew hexp
  exact (hpol_nn t s).trans
    (ProbabilityTheory.fhPolicyValue_le_fhOptValue (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward st.terminalReward
      st.horizon hfeas t s)

end BatterySwapStation

/-! ### Section 3 Numerical Benchmark Example (`TS_Manuscript.tex:356`) -/

/-- Concrete SAIRP benchmark instance from Section 3 (`TS_Manuscript.tex:356`) with $M = 100$,
$\theta = 0.80$, $\varepsilon = 0.01$, $\delta^C = 0.01$. -/
def benchmarkStation (D : ℕ → PMF ℕ) : BatterySwapStation where
  batteries := 100
  batteries_pos := by decide
  plugins := 100
  horizon := 10
  horizon_pos := by decide
  threshold := 4 / 5
  threshold_pos := by norm_num
  threshold_lt_one := by norm_num
  gridSteps := 20
  gridSteps_pos := by decide
  eps := 1 / 100
  eps_pos := by norm_num
  grid_end := by norm_num
  degradation := 1 / 100
  degradation_nonneg := by norm_num
  degradation_le_one := by norm_num
  beta := 1
  beta_nonneg := by norm_num
  chargeCost := fun _ ↦ 0
  chargeCost_nonneg := fun _ ↦ le_rfl
  dischargeRev := fun _ ↦ 0
  dischargeRev_nonneg := fun _ ↦ le_rfl
  dischargeRev_le_beta := fun _ ↦ by norm_num
  replaceCost := fun _ ↦ 0
  replaceCost_nonneg := fun _ ↦ le_rfl
  demand := D

/-- Verification of the Section 3 benchmark transition (`M = 100, s^1 = 80, s^2 = 0.85, a^1 = 10,
a^2 = 5`): the next average capacity equals $0.86$ and transition probabilities at $j^1 \in
\{95, 30, 15\}$ equal $p_0$, $p_{65}$, and $q_{80}$ respectively. -/
theorem benchmarkStation_example (D : ℕ → PMF ℕ) (t : ℕ) :
    let st := benchmarkStation D
    let s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) :=
      (⟨80, by norm_num [st, benchmarkStation]⟩, ⟨6, by norm_num [st, benchmarkStation]⟩)
    let a : ℤ × ℕ := (10, 5)
    st.capVal s.2 = (85 / 100 : ℝ) ∧
      a ∈ st.feasActions s ∧
      st.rawNextCap s.2 a = (8565 / 10000 : ℝ) ∧
      st.nextCap s.2 a = ⟨7, by norm_num [st, benchmarkStation]⟩ ∧
      st.capVal (st.nextCap s.2 a) = (86 / 100 : ℝ) ∧
      st.transitionPMF t s a
          (⟨95, by norm_num [st, benchmarkStation]⟩,
            ⟨7, by norm_num [st, benchmarkStation]⟩) = D t 0 ∧
      st.transitionPMF t s a
          (⟨30, by norm_num [st, benchmarkStation]⟩,
            ⟨7, by norm_num [st, benchmarkStation]⟩) = D t 65 ∧
      st.transitionPMF t s a
          (⟨15, by norm_num [st, benchmarkStation]⟩,
            ⟨7, by norm_num [st, benchmarkStation]⟩) =
        ∑' d : ℕ, if 80 ≤ d then D t d else 0 := by
  intro st s a
  have hcap6 : st.capVal s.2 = (85 / 100 : ℝ) := by
    have hs2 : s.2 = ⟨5 + 1, by norm_num [st, benchmarkStation]⟩ := rfl
    rw [hs2, BatterySwapStation.capVal_succ]
    norm_num [st, benchmarkStation]
  have hfeas : a ∈ st.feasActions s := by
    refine (st.mem_feasActions_pos_iff (by simp [Fin.ext_iff])).mpr ?_
    norm_num [st, benchmarkStation, s, a]
  have hraw : st.rawNextCap s.2 a = (8565 / 10000 : ℝ) := by
    rw [BatterySwapStation.rawNextCap_def, hcap6]
    have hp : posAction (10 : ℤ) = 10 := by simp [posAction_def]
    have hn : negAction (10 : ℤ) = 0 := by simp [negAction_def]
    simp only [a, hp, hn]
    norm_num [st, benchmarkStation]
  have hnext : st.nextCap s.2 a = ⟨7, by norm_num [st, benchmarkStation]⟩ := by
    have hs2ne : s.2 ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num [s])
    have hidx : st.roundGridIndex (st.rawNextCap s.2 a) = 6 := by
      rw [hraw, BatterySwapStation.roundGridIndex_def, round_eq]
      have hval : ((8565 / 10000 : ℝ) - st.threshold) / st.eps + 1 / 2 = (615 / 100 : ℝ) := by
        norm_num [st, benchmarkStation]
      rw [hval]
      exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [BatterySwapStation.nextCap_def]
    simp only [hs2ne, ↓reduceIte, hidx]
    simp [st, benchmarkStation]
  have hcap7 : st.capVal (st.nextCap s.2 a) = (86 / 100 : ℝ) := by
    rw [hnext]
    have h7 : (⟨7, by norm_num [st, benchmarkStation]⟩ : Fin (st.gridSteps + 2)) =
        ⟨6 + 1, by norm_num [st, benchmarkStation]⟩ := rfl
    rw [h7, BatterySwapStation.capVal_succ]
    norm_num [st, benchmarkStation]
  have hp95 := st.transitionPMF_apply_eq t (by simp [Fin.ext_iff]) hfeas
    (⟨95, by norm_num [st, benchmarkStation]⟩, ⟨7, by norm_num [st, benchmarkStation]⟩)
  have hp30 := st.transitionPMF_apply_eq t (by simp [Fin.ext_iff]) hfeas
    (⟨30, by norm_num [st, benchmarkStation]⟩, ⟨7, by norm_num [st, benchmarkStation]⟩)
  have hp15 := st.transitionPMF_apply_eq t (by simp [Fin.ext_iff]) hfeas
    (⟨15, by norm_num [st, benchmarkStation]⟩, ⟨7, by norm_num [st, benchmarkStation]⟩)
  have hp : posAction (10 : ℤ) = 10 := by simp [posAction_def]
  have hn : negAction (10 : ℤ) = 0 := by simp [negAction_def]
  simp only [hnext, ↓reduceIte, hp, hn, s, a] at hp95 hp30 hp15
  norm_num [st, benchmarkStation] at hp95 hp30 hp15
  exact ⟨hcap6, hfeas, hraw, hnext, hcap7, hp95, hp30, hp15⟩

end Papers.arxiv_2105_07026

end
end
