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

public import Papers.arxiv_2105_07026.MonotonePolicy
public import Papers.arxiv_2105_07026.MetricsAndInit

import Mathlib.Tactic.Positivity

/-!
# Backward Induction, Monotone Backward Induction, and Policy Evaluation Metrics

Formalization of Sections 5.1 and 6.2 (`\label{sec:Sol}`,
Equations `(20)`–`(23)`, `TS_Manuscript.tex:474–545, 746–887`) of Asadi and Nurre Pinkley
(`arXiv:2105.07026v1`): exact Backward Induction (BI), operational-slice Monotone Backward
Induction (MBI), sample-path policy action counts, horizon-agreement invariance, and optimality-gap
/ policy-difference theorems building on `MonotonePolicy.lean` and `MetricsAndInit.lean`.

## Main declarations

- `Papers.arxiv_2105_07026.BatterySwapStation.biValue`,
  `Papers.arxiv_2105_07026.BatterySwapStation.biGreedyRule`,
  `Papers.arxiv_2105_07026.BatterySwapStation.biPolicy`,
  `Papers.arxiv_2105_07026.BatterySwapStation.biPolicy_optimal`: exact BI value, greedy rule,
  and optimal policy.
- `Papers.arxiv_2105_07026.BatterySwapStation.mbiSliceOptValue`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiSliceRule`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiSliceMinRule`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiSlicePolicy`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiSliceMinPolicy`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiSlicePolicyValue`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiGap_eq_zero_of_monotoneOptimal`,
  `Papers.arxiv_2105_07026.BatterySwapStation.mbiGap_zeroCharge_eq_zero`: operational-slice MBI
  rules and zero optimality gap.
- `Papers.arxiv_2105_07026.BatterySwapStation.samplePathOfPolicy`,
  `Papers.arxiv_2105_07026.BatterySwapStation.samplePathOfPolicy_eqOn`,
  `Papers.arxiv_2105_07026.BatterySwapStation.totalChargeActions`,
  `Papers.arxiv_2105_07026.BatterySwapStation.totalChargeActions_eqOn`,
  `Papers.arxiv_2105_07026.BatterySwapStation.totalReplaceActions`,
  `Papers.arxiv_2105_07026.BatterySwapStation.totalReplaceActions_eqOn`,
  `Papers.arxiv_2105_07026.policyRelDiffPct_samplePath_self`,
  `Papers.arxiv_2105_07026.policyRelDiffPct_samplePath_eq_zero_of_eqOn`: sample-path policy
  action counts, horizon-agreement invariance, and zero relative policy difference
  (`\label{ReleativeDiff}`, Equation `(23)`).
- `Papers.arxiv_2105_07026.optGapPct_biPolicy_eq_zero`,
  `Papers.arxiv_2105_07026.optGapPct_mbi_eq_zero_of_monotoneOptimal`,
  `Papers.arxiv_2105_07026.optGapPct_mbi_zeroCharge_eq_zero`: zero optimality gap theorems for
  BI and operational-slice MBI.

## Source correspondence

- `TS_Manuscript.tex` Section 5.1 (`\label{sec:Sol}`, lines 474–545) and Section 6.2
  (`\label{LHS}`, lines 746–887): Equations `(12)`–`(13)` and `(20)`–`(23)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

private lemma optValue_eq_fhOptValue (st : BatterySwapStation) (t : ℕ) :
    st.optValue t = ProbabilityTheory.fhOptValue (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
      st.terminalReward st.horizon t := rfl

private lemma policyValue_eq_fhPolicyValue (st : BatterySwapStation)
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ) (t : ℕ) :
    st.policyValue π t = ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward
      st.terminalReward st.horizon π t := rfl

/-! ### 1. Backward Induction (BI) and Monotone Backward Induction (MBI) (Section 5.1) -/

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-- Backward-induction optimal value function $V_t(s_t)$. -/
def biValue (t : ℕ) : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ :=
  st.optValue t

lemma biValue_def (t : ℕ) : st.biValue t = st.optValue t := rfl

@[simp, grind =]
lemma biValue_of_le {t : ℕ} (ht : st.horizon ≤ t) :
    st.biValue t = st.terminalReward := by
  rw [biValue_def, optValue_eq_fhOptValue]
  exact ProbabilityTheory.fhOptValue_of_le _ _ _ _ _ _ ht

lemma biValue_step {t : ℕ} (ht : t < st.horizon)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.biValue t s = (st.feasActions s).sup' (st.feasActions_nonempty s)
      (fun a ↦ ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward t
        (st.biValue (t + 1)) s a) := by
  rw [biValue_def, biValue_def, optValue_eq_fhOptValue,
    ProbabilityTheory.fhOptValue_step _ _ _ _ _ _ ht, ProbabilityTheory.fhOptBellmanOp_apply]
  rfl

/-- Backward-induction greedy decision rule selecting an action maximizing Bellman $Q$-value
over `st.feasActions s`. -/
def biGreedyRule (t : ℕ) (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ :=
  ProbabilityTheory.fhGreedyRule (fun _ s ↦ st.feasActions s)
    (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward t v

lemma biGreedyRule_def (t : ℕ) (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ) :
    st.biGreedyRule t v = ProbabilityTheory.fhGreedyRule (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward t v := rfl

lemma biGreedyRule_mem (t : ℕ) (v : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℝ)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    st.biGreedyRule t v s ∈ st.feasActions s :=
  ProbabilityTheory.fhGreedyRule_mem _ _ _ _ t v s

/-- Backward-induction optimal Markovian policy $\pi^*$. -/
def biPolicy (t : ℕ) : Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ :=
  st.biGreedyRule t (st.optValue (t + 1))

lemma biPolicy_def (t : ℕ) :
    st.biPolicy t = st.biGreedyRule t (st.optValue (t + 1)) := rfl

/-- `biPolicy` is feasible at every decision epoch. -/
lemma biPolicy_feasible :
    ProbabilityTheory.IsFhFeasiblePolicy (fun _ s ↦ st.feasActions s) st.horizon st.biPolicy :=
  fun t _ s ↦ st.biGreedyRule_mem t (st.optValue (t + 1)) s

/-- `biPolicy` is stagewise Bellman-greedy with respect to `st.optValue`. -/
theorem biPolicy_greedy :
    ProbabilityTheory.IsFhGreedyPolicy (fun _ s ↦ st.feasActions s)
      (fun _ s ↦ st.feasActions_nonempty s) st.transitionPMF st.expectedReward
      st.terminalReward st.horizon st.biPolicy := fun t _ ↦ by
  rw [biPolicy_def, biGreedyRule_def, optValue_eq_fhOptValue]
  exact ProbabilityTheory.isFhStageGreedy_fhGreedyRule _ _ _ _ t _

/-- Exact optimality of backward induction (`\label{eq:u}`–`\label{eq:Arg}`): `biPolicy` attains
`st.optValue t` at every epoch $t \le N$. -/
theorem biPolicy_optimal :
    ∀ t ≤ st.horizon, st.policyValue st.biPolicy t = st.optValue t := by
  intro t ht
  rw [policyValue_eq_fhPolicyValue, optValue_eq_fhOptValue]
  exact ((ProbabilityTheory.fhPolicyValue_eq_fhOptValue_iff_greedy _ _ _ _ _ _).mpr
    st.biPolicy_greedy).2 t ht

/-- Optimal backward-induction value function on the operational capacity slice
$\{s^2 \neq 0\}$ with fixed $(s^1, a^1)$ and bounded replacement set $\{0, \dots, U\}$. -/
def mbiSliceOptValue (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U t : ℕ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ :=
  ProbabilityTheory.fhOptValue (fun _ _ ↦ Finset.range (U + 1))
    (fun _ _ ↦ ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩)
    (fun _ ↦ st.opCapKernel a1) (fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (a1, a2))
    (fun s2 ↦ st.terminalReward (s1, s2.1)) st.horizon t

/-- Monotone Backward Induction (MBI) greatest maximizer rule on the operational capacity slice
for action set $A' = \{0, \dots, U\}$. -/
def mbiSliceRule (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U t : ℕ)
    (v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ :=
  ProbabilityTheory.topkisMaxRule (Finset.range (U + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩
    (ProbabilityTheory.fhActionVal (fun _ ↦ st.opCapKernel a1)
      (fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (a1, a2)) t v)

/-- Monotone Backward Induction (MBI) least maximizer rule on the operational capacity slice
for action set $A' = \{0, \dots, U\}$. -/
def mbiSliceMinRule (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U t : ℕ)
    (v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ :=
  ProbabilityTheory.topkisMinRule (Finset.range (U + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩
    (ProbabilityTheory.fhActionVal (fun _ ↦ st.opCapKernel a1)
      (fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (a1, a2)) t v)

/-- MBI policy induced by `mbiSliceRule` on the operational slice. -/
def mbiSlicePolicy (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U t : ℕ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ :=
  st.mbiSliceRule s1 a1 U t (st.mbiSliceOptValue s1 a1 U (t + 1))

/-- MBI policy induced by `mbiSliceMinRule` on the operational slice. -/
def mbiSliceMinPolicy (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U t : ℕ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ :=
  st.mbiSliceMinRule s1 a1 U t (st.mbiSliceOptValue s1 a1 U (t + 1))

/-- Value of an operational-slice policy under `opCapKernel a1`. -/
def mbiSlicePolicyValue (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    (π : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ) (t : ℕ) :
    {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ :=
  ProbabilityTheory.fhPolicyValue (fun _ ↦ st.opCapKernel a1)
    (fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (a1, a2))
    (fun s2 ↦ st.terminalReward (s1, s2.1)) st.horizon π t

/-- Zero optimality gap for Monotone Backward Induction (`TS_Manuscript.tex:759`): whenever the
operational slice satisfies closure and `nextCap` invariance across $\{0, \dots, U\}$, both MBI
policies `mbiSlicePolicy` and `mbiSliceMinPolicy` are antitone in $s^2_t$ and attain zero gap
against `mbiSliceOptValue`. -/
theorem mbiGap_eq_zero_of_monotoneOptimal (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    (U : ℕ) (hU : U ≤ st.batteries - s1.1)
    (hnonabs : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), st.nextCap s2.1 (a1, a2) ≠ 0)
    (hinv : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), ∀ a2' ∈ Finset.range (U + 1),
        st.nextCap s2.1 (a1, a2) = st.nextCap s2.1 (a1, a2')) :
    (∀ t ≤ st.horizon,
      st.mbiSlicePolicyValue s1 a1 (st.mbiSlicePolicy s1 a1 U) t =
        st.mbiSliceOptValue s1 a1 U t ∧
      st.mbiSlicePolicyValue s1 a1 (st.mbiSliceMinPolicy s1 a1 U) t =
        st.mbiSliceOptValue s1 a1 U t ∧
      ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
        |st.mbiSliceOptValue s1 a1 U t s2 -
          st.mbiSlicePolicyValue s1 a1 (st.mbiSlicePolicy s1 a1 U) t s2| = 0) ∧
      (∀ t < st.horizon,
        Antitone (st.mbiSlicePolicy s1 a1 U t) ∧ Antitone (st.mbiSliceMinPolicy s1 a1 U t)) := by
  have hthm := st.thm2_repaired_of_nextCap_invariant s1 a1 U hU hnonabs hinv
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ hthm.2.2.2.2.2 t ht⟩
  obtain ⟨hmax, hmin⟩ := hthm.2.2.2.2.1 t ht
  refine ⟨hmax, hmin, fun s2 ↦ ?_⟩
  rw [show st.mbiSlicePolicyValue s1 a1 (st.mbiSlicePolicy s1 a1 U) t s2 =
    st.mbiSliceOptValue s1 a1 U t s2 from congrFun hmax s2, sub_self, abs_zero]

/-- Zero-charge instantiation of `mbiGap_eq_zero_of_monotoneOptimal` via
`thm2_repaired_zeroChargeAction` (`TS_Manuscript.tex:759`): when $a^1 = 0$ and
$U < M \varepsilon / (2(1 - \theta))$, MBI has exact zero optimality gap and antitone rules. -/
theorem mbiGap_zeroCharge_eq_zero (s1 : Fin (st.batteries + 1)) (U : ℕ)
    (hU : U ≤ st.batteries - s1.1)
    (hUbound : (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold))) :
    (∀ t ≤ st.horizon,
      st.mbiSlicePolicyValue s1 0 (st.mbiSlicePolicy s1 0 U) t =
        st.mbiSliceOptValue s1 0 U t ∧
      st.mbiSlicePolicyValue s1 0 (st.mbiSliceMinPolicy s1 0 U) t =
        st.mbiSliceOptValue s1 0 U t) ∧
      (∀ t < st.horizon,
        Antitone (st.mbiSlicePolicy s1 0 U t) ∧ Antitone (st.mbiSliceMinPolicy s1 0 U t)) := by
  have hthm := st.thm2_repaired_zeroChargeAction s1 U hU hUbound
  exact ⟨fun t ht ↦ hthm.2.2.2.2.1 t ht, fun t ht ↦ hthm.2.2.2.2.2 t ht⟩

/-! ### 2. Sample-Path Action Counts and Optimality-Gap Metrics (Equations 20–23) -/

/-- Sample path of visited states generated by executing Markovian policy `π` from initial state
`sStart` along realized demand sample path `dPath` (`TS_Manuscript.tex:492, 881`). -/
def samplePathOfPolicy
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2)
  | 0 => sStart
  | t + 1 =>
    let s := samplePathOfPolicy π sStart dPath t
    let a := π t s
    (st.nextCharge s a (dPath t), st.nextCap s.2 a)

@[simp, grind =]
lemma samplePathOfPolicy_zero
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.samplePathOfPolicy π sStart dPath 0 = sStart := rfl

lemma samplePathOfPolicy_succ
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) (t : ℕ) :
    st.samplePathOfPolicy π sStart dPath (t + 1) =
      let s := st.samplePathOfPolicy π sStart dPath t
      let a := π t s
      (st.nextCharge s a (dPath t), st.nextCap s.2 a) := rfl

/-- Sample paths generated by two policies `π₁` and `π₂` coincide through epoch `t ≤ st.horizon`
whenever `π₁` and `π₂` agree at every decision epoch `< st.horizon`. -/
lemma samplePathOfPolicy_eqOn
    (π₁ π₂ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ)
    (hπ : ∀ t < st.horizon, ∀ x, π₁ t x = π₂ t x) {t : ℕ} (ht : t ≤ st.horizon) :
    st.samplePathOfPolicy π₁ sStart dPath t = st.samplePathOfPolicy π₂ sStart dPath t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < st.horizon := Nat.lt_of_succ_le ht
    rw [samplePathOfPolicy_succ, samplePathOfPolicy_succ]
    dsimp only
    rw [ih hlt.le, hπ t hlt]

/-- Total number of recharging/discharging battery actions
$\sum_{t=0}^{H-1} (a_t^{1+} + a_t^{1-})$ executed by policy `π` from initial state `sStart`
along demand sample path `dPath` (`TS_Manuscript.tex:881`, Equation `(23)`). -/
def totalChargeActions
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range st.horizon,
    let s := st.samplePathOfPolicy π sStart dPath t
    posAction (π t s).1 + negAction (π t s).1

lemma totalChargeActions_def
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.totalChargeActions π sStart dPath =
      ∑ t ∈ Finset.range st.horizon,
        (posAction (π t (st.samplePathOfPolicy π sStart dPath t)).1 +
          negAction (π t (st.samplePathOfPolicy π sStart dPath t)).1) := rfl

lemma totalChargeActions_eq_sum_natAbs
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.totalChargeActions π sStart dPath =
      ∑ t ∈ Finset.range st.horizon,
        (π t (st.samplePathOfPolicy π sStart dPath t)).1.natAbs := by
  rw [totalChargeActions_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [posAction_def, negAction_def]
  split_ifs <;> omega

/-- Total recharging/discharging action counts coincide whenever `π₁` and `π₂` agree at every
decision epoch `< st.horizon`. -/
lemma totalChargeActions_eqOn
    (π₁ π₂ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ)
    (hπ : ∀ t < st.horizon, ∀ x, π₁ t x = π₂ t x) :
    st.totalChargeActions π₁ sStart dPath = st.totalChargeActions π₂ sStart dPath := by
  rw [totalChargeActions_def, totalChargeActions_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < st.horizon := Finset.mem_range.mp ht
  rw [st.samplePathOfPolicy_eqOn π₁ π₂ sStart dPath hπ hlt.le, hπ t hlt]

/-- Total number of replacement actions $\sum_{t=0}^{H-1} a_t^2$ executed by policy `π` from
initial state `sStart` along demand sample path `dPath` (`TS_Manuscript.tex:881`,
Equation `(23)`). -/
def totalReplaceActions
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range st.horizon,
    let s := st.samplePathOfPolicy π sStart dPath t
    (π t s).2

lemma totalReplaceActions_def
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ) :
    st.totalReplaceActions π sStart dPath =
      ∑ t ∈ Finset.range st.horizon,
        (π t (st.samplePathOfPolicy π sStart dPath t)).2 := rfl

/-- Total replacement action counts coincide whenever `π₁` and `π₂` agree at every decision
epoch `< st.horizon`. -/
lemma totalReplaceActions_eqOn
    (π₁ π₂ : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (sStart : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) (dPath : ℕ → ℕ)
    (hπ : ∀ t < st.horizon, ∀ x, π₁ t x = π₂ t x) :
    st.totalReplaceActions π₁ sStart dPath = st.totalReplaceActions π₂ sStart dPath := by
  rw [totalReplaceActions_def, totalReplaceActions_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < st.horizon := Finset.mem_range.mp ht
  rw [st.samplePathOfPolicy_eqOn π₁ π₂ sStart dPath hπ hlt.le, hπ t hlt]

end BatterySwapStation

/-- Zero relative policy difference (`0.00%`, Equation `(23)`) when
comparing any policy's sample-path recharging/discharging and replacement action counts against
themselves across scenarios. -/
theorem policyRelDiffPct_samplePath_self {ι : Type*} [Fintype ι]
    (st : ι → BatterySwapStation)
    (π : ∀ s : ι, ℕ → Fin ((st s).batteries + 1) × Fin ((st s).gridSteps + 2) → ℤ × ℕ)
    (sStart : ∀ s : ι, Fin ((st s).batteries + 1) × Fin ((st s).gridSteps + 2))
    (dPath : ι → ℕ → ℕ) :
    policyRelDiffPct
      (fun s ↦ ((st s).totalChargeActions (π s) (sStart s) (dPath s) : ℝ))
      (fun s ↦ ((st s).totalChargeActions (π s) (sStart s) (dPath s) : ℝ)) = 0 ∧
    policyRelDiffPct
      (fun s ↦ ((st s).totalReplaceActions (π s) (sStart s) (dPath s) : ℝ))
      (fun s ↦ ((st s).totalReplaceActions (π s) (sStart s) (dPath s) : ℝ)) = 0 :=
  ⟨policyRelDiffPct_self _, policyRelDiffPct_self _⟩

/-- Relative policy difference (`\label{ReleativeDiff}`, Equation `(23)`) vanishes (`0.00%`)
whenever, in each scenario `s`, policies `π₁ s` and `π₂ s` agree on all decision epochs
`t < (st s).horizon`. -/
theorem policyRelDiffPct_samplePath_eq_zero_of_eqOn {ι : Type*} [Fintype ι]
    (st : ι → BatterySwapStation)
    (π₁ π₂ : ∀ s : ι, ℕ → Fin ((st s).batteries + 1) × Fin ((st s).gridSteps + 2) → ℤ × ℕ)
    (sStart : ∀ s : ι, Fin ((st s).batteries + 1) × Fin ((st s).gridSteps + 2))
    (dPath : ι → ℕ → ℕ)
    (hπ : ∀ s, ∀ t < (st s).horizon, ∀ x, π₁ s t x = π₂ s t x) :
    policyRelDiffPct
      (fun s ↦ ((st s).totalChargeActions (π₁ s) (sStart s) (dPath s) : ℝ))
      (fun s ↦ ((st s).totalChargeActions (π₂ s) (sStart s) (dPath s) : ℝ)) = 0 ∧
    policyRelDiffPct
      (fun s ↦ ((st s).totalReplaceActions (π₁ s) (sStart s) (dPath s) : ℝ))
      (fun s ↦ ((st s).totalReplaceActions (π₂ s) (sStart s) (dPath s) : ℝ)) = 0 := by
  have hc : (fun s ↦ ((st s).totalChargeActions (π₂ s) (sStart s) (dPath s) : ℝ)) =
      (fun s ↦ ((st s).totalChargeActions (π₁ s) (sStart s) (dPath s) : ℝ)) := by
    funext s
    exact congrArg Nat.cast
      ((st s).totalChargeActions_eqOn (π₁ s) (π₂ s) (sStart s) (dPath s) (hπ s)).symm
  have hr : (fun s ↦ ((st s).totalReplaceActions (π₂ s) (sStart s) (dPath s) : ℝ)) =
      (fun s ↦ ((st s).totalReplaceActions (π₁ s) (sStart s) (dPath s) : ℝ)) := by
    funext s
    exact congrArg Nat.cast
      ((st s).totalReplaceActions_eqOn (π₁ s) (π₂ s) (sStart s) (dPath s) (hπ s)).symm
  rw [hc, hr]
  exact policyRelDiffPct_samplePath_self st π₁ sStart dPath

/-- Zero optimality gap of `biPolicy` against `biValue` (`\label{eq:u}`–`\label{eq:Arg}`). -/
theorem optGapPct_biPolicy_eq_zero (st : BatterySwapStation) {t : ℕ} (ht : t ≤ st.horizon)
    (s : Fin (st.batteries + 1) × Fin (st.gridSteps + 2)) :
    optGapPct (st.biValue t s) (st.policyValue st.biPolicy t s) = 0 := by
  rw [st.biValue_def, congrFun (st.biPolicy_optimal t ht) s, optGapPct_self]

/-- Zero optimality gap (`0.00%`) for MBI under monotone-optimal slice conditions
(`TS_Manuscript.tex:759`). -/
theorem optGapPct_mbi_eq_zero_of_monotoneOptimal (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (U : ℕ) (hU : U ≤ st.batteries - s1.1)
    (hnonabs : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), st.nextCap s2.1 (a1, a2) ≠ 0)
    (hinv : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), ∀ a2' ∈ Finset.range (U + 1),
        st.nextCap s2.1 (a1, a2) = st.nextCap s2.1 (a1, a2'))
    {t : ℕ} (ht : t ≤ st.horizon) (s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) :
    optGapPct (st.mbiSliceOptValue s1 a1 U t s2)
      (st.mbiSlicePolicyValue s1 a1 (st.mbiSlicePolicy s1 a1 U) t s2) = 0 := by
  have hgap := (st.mbiGap_eq_zero_of_monotoneOptimal s1 a1 U hU hnonabs hinv).1 t ht
  rw [congrFun hgap.1 s2, optGapPct_self]

/-- Zero-charge MBI optimality gap equals `0` (`TS_Manuscript.tex:759`). -/
theorem optGapPct_mbi_zeroCharge_eq_zero (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (U : ℕ) (hU : U ≤ st.batteries - s1.1)
    (hUbound : (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)))
    {t : ℕ} (ht : t ≤ st.horizon) (s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) :
    optGapPct (st.mbiSliceOptValue s1 0 U t s2)
      (st.mbiSlicePolicyValue s1 0 (st.mbiSlicePolicy s1 0 U) t s2) = 0 := by
  have hgap := (st.mbiGap_zeroCharge_eq_zero s1 U hU hUbound).1 t ht
  rw [congrFun hgap.1 s2, optGapPct_self]

end Papers.arxiv_2105_07026

end
end
