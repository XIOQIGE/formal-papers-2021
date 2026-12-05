module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibault Gauthier, "Learned Provability
   Likelihood for Tactical Search", arXiv:2109.03234v1, https://arxiv.org/abs/2109.03234, DOI:
   https://doi.org/10.4204/EPTCS.342.7. Copyright (c) 2021 Thibault Gauthier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Cslib.Probability.PMF
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Value-Guided MCTS Selection, Backup, and Probabilistic Analysis

Formal definitions and analysis of the tactical Monte Carlo Tree Search selection and backup
rules from Section 2 of Thibault Gauthier, *Learned Provability Likelihood for Tactical Search*
(`arXiv:2109.03234`, `main.tex:235-504`).

## Main definitions

- `priorPolicy`, `puctLiteral`, `puctStandard` (`main.tex:425-453`).
- `GoalNodeState`, `GoalNodeState.init`, `IsBalancedUnproven`, `IsLeastVisitedUnproven`,
  `visitGoal`, `markProved`, and `GoalNodeStep` (`main.tex:467-473`).
- `effectiveAvg`, `backupReward`, `updateAverage`, `foldAverage`, `leafReward`, and
  `fig1InductState` (`main.tex:476-504`, Fig. 1).

## Main results

- **Prior policy distribution (`main.tex:445-447`)**: `priorPolicy_pos`,
  `priorPolicy_strictAnti`, `sum_priorPolicy_range`, and `hasSum_priorPolicy`.
- **PUCT exploration dynamics and Figure 1 discrepancy (`main.tex:425-453`, Fig. 1)**:
  `puctStandard_tendsto_avg`, `puctStandard_fig1_level4_selects_mult_clauses`, and the
  compiling counterexample `puctLiteral_counterexample_fig1_level4` documenting the inverted
  fraction printed in `main.tex:437-439`.
- **Balanced goal selection (`main.tex:467-473`)**: `exists_leastVisitedUnproven`,
  `isBalancedUnproven_visitGoal`, `isBalancedUnproven_markProved`, and
  `isBalancedUnproven_of_steps`.
- **Backup reward and running averages (`main.tex:476-504`, Fig. 1)**: `updateAverage_mem_Icc`,
  `foldAverage_eq_mean`, `backupReward_mem_Icc`, `backupReward_le_selected`,
  `backupReward_le_sibling`, `backupReward_eq_selected_of_siblings_proved`,
  `backupReward_eq_zero_of_zero_sibling`, `backupReward_mono`, `leafReward_mem_Icc`, and
  `fig1_iteration22_backup_checks`.
- **Independence product and lower-bound note (`main.tex:502-503`)**:
  `prob_iInter_eq_prod_of_iIndepSet`, `backupReward_le_prob_iInter_of_posAssoc`, and the
  compiling counterexample `backup_product_not_unconditional_lower_bound`.
-/

public section

namespace Papers.arxiv_2109_03234

open Filter Topology

/-! ### Core MCTS Definitions (`main.tex:425-504`) -/

/-- Prior tactic policy value `Policy(t_j) = 0.5^(n + 1)` (`main.tex:445-447`), where `n` is the
number of open tactic branches with parent goal `g` and higher nearest-neighbor score. -/
@[expose] noncomputable def priorPolicy (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Literal PUCT formula printed in `main.tex:437-439`:
`AverageRewards(t_r) + c * Policy(t_r) * sqrt(Visits(t_r)) / Visits(g)`. -/
@[expose] noncomputable def puctLiteral (avg c pol : ℝ) (visitsT visitsG : ℕ) : ℝ :=
  avg + c * pol * Real.sqrt (visitsT : ℝ) / (visitsG : ℝ)

/-- Standard PUCT formula (Auger et al. 2013; Silver et al. 2017) consistent with
`main.tex:425-427` (initializing tactic visits to 1 to avoid dividing by 0) and Figure 1:
`AverageRewards(t_r) + c * Policy(t_r) * sqrt(Visits(g)) / Visits(t_r)`. -/
@[expose] noncomputable def puctStandard (avg c pol : ℝ) (visitsT visitsG : ℕ) : ℝ :=
  avg + c * pol * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ)

/-- State of an MCTS output node with `n` subgoal branches (`main.tex:467-504`), tracking for
each subgoal its visit count, proved flag, and current average reward. -/
@[ext] structure GoalNodeState (n : ℕ) where
  /-- Number of visits to each subgoal branch. -/
  visits : Fin n → ℕ
  /-- Whether each subgoal branch has been proved. -/
  proved : Fin n → Bool
  /-- Current running average reward of each subgoal branch. -/
  avgReward : Fin n → ℝ

/-- Uniform initial output node state with `n` unproven subgoals, initial visit count `v₀`, and
initial average rewards `a₀`. -/
@[expose, simps] def GoalNodeState.init {n : ℕ} (v₀ : ℕ) (a₀ : Fin n → ℝ) : GoalNodeState n where
  visits := fun _ ↦ v₀
  proved := fun _ ↦ false
  avgReward := a₀

/-- Balance invariant for goal selection (`main.tex:471-473`): any two unproven goal branches
differ in visit count by at most `1`. -/
@[expose] def IsBalancedUnproven {n : ℕ} (st : GoalNodeState n) : Prop :=
  ∀ i j : Fin n, st.proved i = false → st.proved j = false → st.visits i ≤ st.visits j + 1

/-- Index `i` is a least-visited unproven subgoal in `st` (`main.tex:472-473`). -/
@[expose] def IsLeastVisitedUnproven {n : ℕ} (st : GoalNodeState n) (i : Fin n) : Prop :=
  st.proved i = false ∧ ∀ j : Fin n, st.proved j = false → st.visits i ≤ st.visits j

/-- Update an output node state after visiting subgoal `i` and updating its average reward to
`newAvg`. -/
@[expose, simps] def visitGoal {n : ℕ} (st : GoalNodeState n) (i : Fin n) (newAvg : ℝ) :
    GoalNodeState n where
  visits := Function.update st.visits i (st.visits i + 1)
  proved := st.proved
  avgReward := Function.update st.avgReward i newAvg

/-- Mark subgoal `i` as proved in an output node state. -/
@[expose, simps] def markProved {n : ℕ} (st : GoalNodeState n) (i : Fin n) : GoalNodeState n where
  visits := st.visits
  proved := Function.update st.proved i true
  avgReward := st.avgReward

/-- Single transition step in the goal-selection layer of an output node: either visit a
least-visited unproven subgoal, or mark a subgoal as proved. -/
inductive GoalNodeStep (n : ℕ) : GoalNodeState n → GoalNodeState n → Prop
  | visit {st : GoalNodeState n} {i : Fin n} (hmin : IsLeastVisitedUnproven st i) (newAvg : ℝ) :
      GoalNodeStep n st (visitGoal st i newAvg)
  | prove {st : GoalNodeState n} (i : Fin n) :
      GoalNodeStep n st (markProved st i)

/-- Effective sibling average reward used in the backup product (`main.tex:495-496`):
overridden to `1` when goal `g_r` is proved, and `st.avgReward r` otherwise. -/
@[expose] def effectiveAvg {n : ℕ} (st : GoalNodeState n) (r : Fin n) : ℝ :=
  if st.proved r then 1 else st.avgReward r

/-- Goal-selection backup reward (`main.tex:491-496`):
`Reward_k(p) = Reward_k(g_i) * ∏_{r ≠ i} effectiveAvg(g_r)`. -/
@[expose] def backupReward {n : ℕ} (st : GoalNodeState n) (i : Fin n) (rSelected : ℝ) : ℝ :=
  rSelected * ∏ r ∈ Finset.univ.erase i, effectiveAvg st r

/-- Incremental running-average update when a node with `visits` prior visits and average `avg`
receives a new backed-up reward `reward` (Figure 1, `main.tex:308-420`). -/
@[expose] noncomputable def updateAverage (visits : ℕ) (avg reward : ℝ) : ℝ :=
  ((visits : ℝ) * avg + reward) / ((visits : ℝ) + 1)

/-- Reward assigned to a newly created output leaf (`main.tex:480-482`): the product of the
value-network provability estimates on its subgoals. -/
@[expose] def leafReward {n : ℕ} (vals : Fin n → ℝ) : ℝ :=
  ∏ r : Fin n, vals r

/-! ### Prior Policy Distribution (`main.tex:445-447`) -/

/-- Every prior policy value `0.5^(n + 1)` is strictly positive. -/
theorem priorPolicy_pos (n : ℕ) : 0 < priorPolicy n := by
  dsimp only [priorPolicy]
  positivity

/-- Higher-ranked tactic branches strictly dominate lower-ranked ones in prior policy. -/
theorem priorPolicy_strictAnti : StrictAnti priorPolicy := by
  intro a b hab
  dsimp only [priorPolicy]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hab 1)

/-- Exact partial sum of the top `k` open tactic prior policies:
`∑_{n < k} 0.5^(n + 1) = 1 - 0.5^k`. -/
theorem sum_priorPolicy_range (k : ℕ) :
    ∑ n ∈ Finset.range k, priorPolicy n = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [priorPolicy]
      ring

/-- The infinite geometric prior policy `n ↦ 0.5^(n + 1)` sums to `1`. -/
theorem hasSum_priorPolicy : HasSum priorPolicy 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by norm_num)
  have hmul : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) := hgeom.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  dsimp only [priorPolicy]
  ring

/-! ### PUCT Formula Analysis and Figure 1 Discrepancy (`main.tex:425-453`) -/

/-- As the visit count of a tactic branch grows to infinity, the standard PUCT exploration term
vanishes and the score converges to the branch's average reward (`main.tex:448-450`). -/
theorem puctStandard_tendsto_avg (avg c pol : ℝ) (visitsG : ℕ) :
    Tendsto (fun k : ℕ ↦ puctStandard avg c pol k visitsG) atTop (𝓝 avg) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun k : ℕ ↦ (c * pol * Real.sqrt (visitsG : ℝ)) * ((k : ℝ)⁻¹))
      atTop (𝓝 ((c * pol * Real.sqrt (visitsG : ℝ)) * 0)) := hinv.const_mul _
  rw [mul_zero] at hmul
  have hadd := hmul.const_add avg
  rw [add_zero] at hadd
  refine hadd.congr fun k ↦ ?_
  dsimp only [puctStandard]
  rw [div_eq_mul_inv]

/-- `puctStandard` is strictly monotone in the average reward. -/
theorem puctStandard_strictMono_avg {avg₁ avg₂ c pol : ℝ} {visitsT visitsG : ℕ}
    (havg : avg₁ < avg₂) :
    puctStandard avg₁ c pol visitsT visitsG < puctStandard avg₂ c pol visitsT visitsG := by
  dsimp only [puctStandard]
  linarith

/-- `puctStandard` is monotone in the prior policy whenever `0 ≤ c`. -/
theorem puctStandard_mono_pol {avg c pol₁ pol₂ : ℝ} {visitsT visitsG : ℕ}
    (hc : 0 ≤ c) (hpol : pol₁ ≤ pol₂) :
    puctStandard avg c pol₁ visitsT visitsG ≤ puctStandard avg c pol₂ visitsT visitsG := by
  dsimp only [puctStandard]
  have hfac : 0 ≤ c * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ) := by positivity
  have hmul : pol₁ * (c * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ)) ≤
      pol₂ * (c * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ)) :=
    mul_le_mul_of_nonneg_right hpol hfac
  have heq : ∀ p : ℝ, c * p * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ) =
      p * (c * Real.sqrt (visitsG : ℝ) / (visitsT : ℝ)) := fun p ↦ by ring
  rw [heq pol₁, heq pol₂]
  linarith

/-- On the exact Level-4 node values in Figure 1 (`main.tex:356-383`: parent `rewrite_tac X`
has `3` visits, `[numeral_distrib]` has `3` visits, average `2.1 × 10⁻⁴`, policy `0.5`, and
`[MULT_CLAUSES]` has `1` visit, average `0`, policy `0.25`, with `c = 2.0`), the standard PUCT
formula strictly selects `[MULT_CLAUSES]`, matching Figure 1's bold selection path. -/
theorem puctStandard_fig1_level4_selects_mult_clauses :
    puctStandard (21 / 100000 : ℝ) 2 (1 / 2) 3 3 <
      puctStandard 0 2 (1 / 4) 1 3 := by
  dsimp only [puctStandard]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : (1 : ℝ) < Real.sqrt 3 := by
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  norm_num
  linarith

/-- Formalization Note counterexample (`main.tex:437-439` vs. `425-427` and Fig. 1):
on the exact Level-4 values of Figure 1, the literal formula printed in `main.tex:437-439`
(`sqrt(Visits(t_r)) / Visits(g)`) strictly favors `[numeral_distrib]` over `[MULT_CLAUSES]`,
contradicting Figure 1's selection path (and placing `Visits(t_r)` in the numerator rather than
the denominator referenced in `main.tex:425-427`). -/
theorem puctLiteral_counterexample_fig1_level4 :
    puctLiteral 0 2 (1 / 4) 1 3 <
      puctLiteral (21 / 100000 : ℝ) 2 (1 / 2) 3 3 := by
  dsimp only [puctLiteral]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : (1 : ℝ) < Real.sqrt 3 := by
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  norm_num
  linarith

/-! ### Balanced Least-Visited Unproven Goal Selection (`main.tex:467-473`) -/

/-- Whenever an output node has at least one unproven subgoal, there exists a least-visited
unproven subgoal (`main.tex:472-473`). -/
theorem exists_leastVisitedUnproven {n : ℕ} (st : GoalNodeState n)
    (hunp : ∃ i : Fin n, st.proved i = false) :
    ∃ i : Fin n, IsLeastVisitedUnproven st i := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ st.proved j = false
  have hs : s.Nonempty := by
    rcases hunp with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rcases Finset.exists_min_image s st.visits hs with ⟨i, hi, hmin⟩
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hj ↦ ?_⟩
  exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- A uniformly initialized output node satisfies the balance invariant `IsBalancedUnproven`. -/
theorem isBalancedUnproven_init {n : ℕ} (v₀ : ℕ) (a₀ : Fin n → ℝ) :
    IsBalancedUnproven (GoalNodeState.init v₀ a₀) := by
  intro i j _ _
  simp only [GoalNodeState.init_visits]
  omega

/-- Visiting any least-visited unproven goal preserves the balance invariant
`∀ i j, proved i = false → proved j = false → visits i ≤ visits j + 1` (`main.tex:471-473`). -/
theorem isBalancedUnproven_visitGoal {n : ℕ} {st : GoalNodeState n} {i : Fin n}
    (hbal : IsBalancedUnproven st) (hmin : IsLeastVisitedUnproven st i) (newAvg : ℝ) :
    IsBalancedUnproven (visitGoal st i newAvg) := by
  intro a b ha hb
  simp only [visitGoal_proved] at ha hb
  simp only [visitGoal_visits]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi
      simp
    · rw [Function.update_self, Function.update_of_ne hbi]
      have hle := hmin.2 b hb
      omega
  · rw [Function.update_of_ne hai]
    by_cases hbi : b = i
    · subst hbi
      rw [Function.update_self]
      have hle := hbal a b ha hmin.1
      omega
    · rw [Function.update_of_ne hbi]
      exact hbal a b ha hb

/-- Marking a subgoal as proved preserves `IsBalancedUnproven` over the remaining unproven
subgoals. -/
theorem isBalancedUnproven_markProved {n : ℕ} {st : GoalNodeState n}
    (hbal : IsBalancedUnproven st) (i : Fin n) :
    IsBalancedUnproven (markProved st i) := by
  intro a b ha hb
  simp only [markProved_proved] at ha hb
  have hai : a ≠ i := by
    intro h
    subst h
    simp at ha
  have hbi : b ≠ i := by
    intro h
    subst h
    simp at hb
  rw [Function.update_of_ne hai] at ha
  rw [Function.update_of_ne hbi] at hb
  exact hbal a b ha hb

/-- Any finite sequence of least-visited unproven goal selections and subgoal completions
starting from a balanced state preserves the balance invariant (`main.tex:471-473`). -/
theorem isBalancedUnproven_of_steps {n : ℕ} {st₀ st₁ : GoalNodeState n}
    (hbal : IsBalancedUnproven st₀)
    (hsteps : Relation.ReflTransGen (GoalNodeStep n) st₀ st₁) :
    IsBalancedUnproven st₁ := by
  induction hsteps with
  | refl => exact hbal
  | tail _ hstep ih =>
      cases hstep with
      | visit hmin newAvg => exact isBalancedUnproven_visitGoal ih hmin newAvg
      | prove i => exact isBalancedUnproven_markProved ih i

/-! ### Running Averages and Goal-Selection Backup Product (`main.tex:476-504`) -/

/-- The incremental running-average update preserves the unit interval `[0, 1]`. -/
theorem updateAverage_mem_Icc {n : ℕ} {a r : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    updateAverage n a r ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [updateAverage]
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · exact div_nonneg (by nlinarith [ha.1, hr.1]) hden.le
  · rw [div_le_one hden]
    nlinarith [ha.2, hr.2]

/-- Fold `updateAverage` across a sequence of observed rewards starting from `(v₀, a₀)`. -/
@[expose] noncomputable def foldAverage : ℕ → ℝ → List ℝ → ℝ
  | _, a₀, [] => a₀
  | v₀, a₀, r :: rs => foldAverage (v₀ + 1) (updateAverage v₀ a₀ r) rs

/-- Iterating `updateAverage` over a list of rewards `rs` from `(v₀, a₀)` computes the exact
weighted arithmetic mean `(v₀ * a₀ + rs.sum) / (v₀ + rs.length)` whenever `v₀ + rs.length > 0`. -/
theorem foldAverage_eq_mean (v₀ : ℕ) (a₀ : ℝ) (rs : List ℝ) (hpos : 0 < v₀ + rs.length) :
    foldAverage v₀ a₀ rs = ((v₀ : ℝ) * a₀ + rs.sum) / ((v₀ : ℝ) + (rs.length : ℝ)) := by
  induction rs generalizing v₀ a₀ with
  | nil =>
      simp only [foldAverage, List.sum_nil, List.length_nil, Nat.cast_zero, add_zero]
      have hv : (v₀ : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hv]
  | cons r rs ih =>
      simp only [foldAverage]
      have hpos' : 0 < (v₀ + 1) + rs.length := by omega
      rw [ih (v₀ + 1) (updateAverage v₀ a₀ r) hpos']
      dsimp only [updateAverage]
      have hden1 : (v₀ : ℝ) + 1 ≠ 0 := by positivity
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hnum : ((v₀ : ℝ) + 1) * (((v₀ : ℝ) * a₀ + r) / ((v₀ : ℝ) + 1)) =
          (v₀ : ℝ) * a₀ + r := mul_div_cancel₀ _ hden1
      rw [hnum]
      ring

/-- Every `effectiveAvg` lies in `[0, 1]` whenever all unproven subgoals have averages in
`[0, 1]`. -/
theorem effectiveAvg_mem_Icc {n : ℕ} {st : GoalNodeState n}
    (havg : ∀ r : Fin n, st.proved r = false → st.avgReward r ∈ Set.Icc (0 : ℝ) 1) (r : Fin n) :
    effectiveAvg st r ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [effectiveAvg]
  cases hp : st.proved r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact havg r hp
  · simp

/-- Auxiliary lemma: product of two values in `[0, 1]` lies in `[0, 1]`. -/
private lemma mul_mem_Icc_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  calc
    a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha.2 hb.1
    _ ≤ 1 := by linarith [hb.2]

/-- Auxiliary lemma: a finite product of values in `[0, 1]` lies in `[0, 1]`. -/
private lemma prod_mem_Icc_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_mem_Icc_of_mem_Icc
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Auxiliary lemma: finite product monotonicity for nonnegative real factors. -/
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hih hps (hfa.trans hga)

/-- The backed-up reward of an output node lies in `[0, 1]` whenever the selected subgoal's
reward and all unproven siblings' average rewards lie in `[0, 1]` (`main.tex:491-496`). -/
theorem backupReward_mem_Icc {n : ℕ} {st : GoalNodeState n} {i : Fin n} {rSelected : ℝ}
    (hr : rSelected ∈ Set.Icc (0 : ℝ) 1)
    (havg : ∀ r : Fin n, st.proved r = false → st.avgReward r ∈ Set.Icc (0 : ℝ) 1) :
    backupReward st i rSelected ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [backupReward]
  have hprod := prod_mem_Icc_of_mem_Icc (Finset.univ.erase i) (effectiveAvg st)
    fun r _ ↦ effectiveAvg_mem_Icc havg r
  exact mul_mem_Icc_of_mem_Icc hr hprod

/-- The backed-up output-node reward never exceeds the selected subgoal's reward. -/
theorem backupReward_le_selected {n : ℕ} {st : GoalNodeState n} {i : Fin n} {rSelected : ℝ}
    (hr : 0 ≤ rSelected)
    (havg : ∀ r : Fin n, st.proved r = false → st.avgReward r ∈ Set.Icc (0 : ℝ) 1) :
    backupReward st i rSelected ≤ rSelected := by
  dsimp only [backupReward]
  have hprod := prod_mem_Icc_of_mem_Icc (Finset.univ.erase i) (effectiveAvg st)
    fun r _ ↦ effectiveAvg_mem_Icc havg r
  exact mul_le_of_le_one_right hr hprod.2

/-- The backed-up output-node reward never exceeds any sibling's effective average reward. -/
theorem backupReward_le_sibling {n : ℕ} {st : GoalNodeState n} {i r : Fin n} {rSelected : ℝ}
    (hri : r ≠ i) (hr : rSelected ∈ Set.Icc (0 : ℝ) 1)
    (havg : ∀ k : Fin n, st.proved k = false → st.avgReward k ∈ Set.Icc (0 : ℝ) 1) :
    backupReward st i rSelected ≤ effectiveAvg st r := by
  dsimp only [backupReward]
  have hmem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hrest := prod_mem_Icc_of_mem_Icc ((Finset.univ.erase i).erase r) (effectiveAvg st)
    fun k _ ↦ effectiveAvg_mem_Icc havg k
  have heff := effectiveAvg_mem_Icc havg r
  have hmul : rSelected * ∏ x ∈ (Finset.univ.erase i).erase r, effectiveAvg st x ≤ 1 :=
    (mul_mem_Icc_of_mem_Icc hr hrest).2
  calc
    rSelected * (effectiveAvg st r * ∏ x ∈ (Finset.univ.erase i).erase r, effectiveAvg st x)
        = effectiveAvg st r *
            (rSelected * ∏ x ∈ (Finset.univ.erase i).erase r, effectiveAvg st x) := by ring
    _ ≤ effectiveAvg st r * 1 := mul_le_mul_of_nonneg_left hmul heff.1
    _ = effectiveAvg st r := mul_one _

/-- When every sibling subgoal `r ≠ i` is already proved, `backupReward` reduces to the
selected subgoal's reward `rSelected` (`main.tex:495-496`). -/
theorem backupReward_eq_selected_of_siblings_proved {n : ℕ} {st : GoalNodeState n} {i : Fin n}
    (rSelected : ℝ) (hprov : ∀ r : Fin n, r ≠ i → st.proved r = true) :
    backupReward st i rSelected = rSelected := by
  dsimp only [backupReward]
  have hprod : ∏ r ∈ Finset.univ.erase i, effectiveAvg st r = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hri : r ≠ i := (Finset.mem_erase.mp hr).1
    simp only [effectiveAvg, hprov r hri, ↓reduceIte]
  rw [hprod, mul_one]

/-- If any unproven sibling subgoal has average reward `0`, then `backupReward` is `0`. -/
theorem backupReward_eq_zero_of_zero_sibling {n : ℕ} {st : GoalNodeState n} {i r : Fin n}
    (rSelected : ℝ) (hri : r ≠ i) (hunp : st.proved r = false) (hzero : st.avgReward r = 0) :
    backupReward st i rSelected = 0 := by
  dsimp only [backupReward]
  have hmem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
  have hprod : ∏ k ∈ Finset.univ.erase i, effectiveAvg st k = 0 := by
    refine Finset.prod_eq_zero hmem ?_
    simp only [effectiveAvg, hunp, Bool.false_eq_true, ↓reduceIte, hzero]
  rw [hprod, mul_zero]

/-- `backupReward` is monotone in the selected reward and in every sibling's effective
average. -/
theorem backupReward_mono {n : ℕ} {st₁ st₂ : GoalNodeState n} {i : Fin n} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hnonneg : ∀ r : Fin n, r ≠ i → 0 ≤ effectiveAvg st₁ r)
    (hle : ∀ r : Fin n, r ≠ i → effectiveAvg st₁ r ≤ effectiveAvg st₂ r) :
    backupReward st₁ i r₁ ≤ backupReward st₂ i r₂ := by
  dsimp only [backupReward]
  have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.univ.erase i, effectiveAvg st₁ r :=
    Finset.prod_nonneg fun r hr' ↦ hnonneg r (Finset.mem_erase.mp hr').1
  have hprod_le :
      ∏ r ∈ Finset.univ.erase i, effectiveAvg st₁ r ≤
        ∏ r ∈ Finset.univ.erase i, effectiveAvg st₂ r :=
    prod_le_prod_nonneg (Finset.univ.erase i) (effectiveAvg st₁) (effectiveAvg st₂)
      (fun r hr' ↦ hnonneg r (Finset.mem_erase.mp hr').1)
      (fun r hr' ↦ hle r (Finset.mem_erase.mp hr').1)
  exact mul_le_mul hr hprod_le hprod_nonneg (hr₁.trans hr)

/-- The initial reward of a newly created output leaf lies in `[0, 1]` whenever all inferred
subgoal provability estimates lie in `[0, 1]` (`main.tex:480-482`). -/
theorem leafReward_mem_Icc {n : ℕ} {vals : Fin n → ℝ}
    (hvals : ∀ r : Fin n, vals r ∈ Set.Icc (0 : ℝ) 1) :
    leafReward vals ∈ Set.Icc (0 : ℝ) 1 :=
  prod_mem_Icc_of_mem_Icc Finset.univ vals fun r _ ↦ hvals r

/-- The two-subgoal output-node state below `Induct` at Iteration 22 of Figure 1
(`main.tex:334-354`): base case (`6` visits, average `0.049`) and inductive case (`6` visits,
average `3.0 × 10⁻⁵`), both unproven. -/
@[expose] noncomputable def fig1InductState : GoalNodeState 2 where
  visits := ![6, 6]
  proved := ![false, false]
  avgReward := ![49 / 1000, 3 / 100000]

/-- Exact rational verification of the Figure 1 Iteration 22 backup updates (`main.tex:308-405`):
(1) `[MULT_CLAUSES]` updates from `(1, 0)` with reward `0.95` to `0.475` (printed `0.48`);
(2) the output node below `Induct` receives backed-up reward `0.95 × 3.0 × 10⁻⁵ = 2.85 × 10⁻⁵`;
(3) `Induct` updates from `(12, 8.7 × 10⁻⁷)` to `(12 × 8.7 × 10⁻⁷ + 2.85 × 10⁻⁵) / 13`, which
lies within `10⁻⁸` of `3.0 × 10⁻⁶`. -/
theorem fig1_iteration22_backup_checks :
    updateAverage 1 0 (95 / 100) = 19 / 40 ∧
      backupReward fig1InductState 0 (95 / 100) = 57 / 2000000 ∧
      |updateAverage 12 (87 / 100000000) (backupReward fig1InductState 0 (95 / 100)) -
        3 / 1000000| < 1 / 100000000 := by
  have hprod : backupReward fig1InductState 0 (95 / 100) = 57 / 2000000 := by
    dsimp only [backupReward, effectiveAvg, fig1InductState]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.prod_singleton]
    norm_num
  refine ⟨by norm_num [updateAverage], hprod, ?_⟩
  rw [hprod]
  dsimp only [updateAverage]
  norm_num

/-! ### Probabilistic Independence Product and Formalization Note (`main.tex:502-503`) -/

/-- Under mutual independence of measurable subgoal provability events `E : Fin n → Set Ω` on a
measure space `(Ω, μ)` (note `iIndepSet` on `∅` forces `μ Set.univ = 1`), the joint provability
equals the exact product of marginal probabilities (`main.tex:502-503`). -/
theorem prob_iInter_eq_prod_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {n : ℕ} {E : Fin n → Set Ω}
    (hmeas : ∀ r : Fin n, MeasurableSet (E r))
    (hindep : ProbabilityTheory.iIndepSet E μ) :
    μ.real (⋂ r : Fin n, E r) = ∏ r : Fin n, μ.real (E r) := by
  have hmul := (ProbabilityTheory.iIndepSet_iff_meas_biInter hmeas).mp hindep Finset.univ
  have hinter : (⋂ r ∈ (Finset.univ : Finset (Fin n)), E r) = ⋂ r : Fin n, E r := by
    simp
  rw [hinter] at hmul
  simp only [MeasureTheory.Measure.real, hmul, ENNReal.toReal_prod]

/-- Under positive association (`∏ r, μ.real (E r) ≤ μ.real (⋂ r, E r)`), the goal-selection
backup reward evaluated with `rSelected = μ.real (E i)` and sibling averages `μ.real (E r)` is
indeed a lower bound on the joint probability `μ.real (⋂ r, E r)`. -/
theorem backupReward_le_prob_iInter_of_posAssoc {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {n : ℕ} {st : GoalNodeState n} {i : Fin n} {E : Fin n → Set Ω}
    (hunp : ∀ r : Fin n, st.proved r = false)
    (havg : ∀ r : Fin n, st.avgReward r = μ.real (E r))
    (hposAssoc : ∏ r : Fin n, μ.real (E r) ≤ μ.real (⋂ r : Fin n, E r)) :
    backupReward st i (μ.real (E i)) ≤ μ.real (⋂ r : Fin n, E r) := by
  have hEq : backupReward st i (μ.real (E i)) = ∏ r : Fin n, μ.real (E r) := by
    dsimp only [backupReward]
    have hprod : ∏ r ∈ Finset.univ.erase i, effectiveAvg st r =
        ∏ r ∈ Finset.univ.erase i, μ.real (E r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [effectiveAvg, hunp r, Bool.false_eq_true, ↓reduceIte, havg r]
    rw [hprod, Finset.mul_prod_erase Finset.univ (fun r ↦ μ.real (E r)) (Finset.mem_univ i)]
  rw [hEq]
  exact hposAssoc

/-- Formalization Note counterexample (`main.tex:502-503`): without a positive-dependence
assumption, multiplying marginal provabilities is not in general a lower bound on the joint
provability of subgoals. Witnessed on the uniform probability space over `Fin 2` (via
`Cslib.Probability.PMF.uniformOfFintype`) with complementary events `E 0 = {0}` and `E 1 = {1}`,
where `μ.real (E 0 ∩ E 1) = 0 < 1/4 = μ.real (E 0) * μ.real (E 1)`. -/
theorem backup_product_not_unconditional_lower_bound :
    ∃ (m : MeasurableSpace (Fin 2)) (μ : @MeasureTheory.Measure (Fin 2) m)
      (E : Fin 2 → Set (Fin 2)),
      @MeasureTheory.IsProbabilityMeasure (Fin 2) m μ ∧
      (∀ r : Fin 2, @MeasurableSet (Fin 2) m (E r)) ∧
      @MeasureTheory.Measure.real (Fin 2) m μ (⋂ r : Fin 2, E r) <
        ∏ r : Fin 2, @MeasureTheory.Measure.real (Fin 2) m μ (E r) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let p : PMF (Fin 2) := Cslib.Probability.PMF.uniformOfFintype (Fin 2)
  let μ : MeasureTheory.Measure (Fin 2) := p.toMeasure
  let E : Fin 2 → Set (Fin 2) := ![{0}, {1}]
  have hprob : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  have hmeas : ∀ r : Fin 2, MeasurableSet (E r) := fun _ ↦ trivial
  have hdisj : (⋂ r : Fin 2, E r) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    fin_cases x
    · refine ⟨1, ?_⟩
      simp [E]
    · refine ⟨0, ?_⟩
      simp [E]
  have h0 : μ.real (E 0) = 1 / 2 := by
    have happly : μ {0} = p 0 := p.toMeasure_apply_singleton 0 trivial
    have hp0 : p 0 = (2 : ENNReal)⁻¹ := by
      dsimp only [p]
      rw [Cslib.Probability.PMF.uniformOfFintype_apply]
      norm_num
    simp only [MeasureTheory.Measure.real, E, Matrix.cons_val_zero, happly, hp0]
    norm_num
  have h1 : μ.real (E 1) = 1 / 2 := by
    have happly : μ {1} = p 1 := p.toMeasure_apply_singleton 1 trivial
    have hp1 : p 1 = (2 : ENNReal)⁻¹ := by
      dsimp only [p]
      rw [Cslib.Probability.PMF.uniformOfFintype_apply]
      norm_num
    simp only [MeasureTheory.Measure.real, E, Matrix.cons_val_one, Matrix.cons_val_zero,
      happly, hp1]
    norm_num
  refine ⟨⊤, μ, E, hprob, hmeas, ?_⟩
  rw [hdisj, MeasureTheory.measureReal_empty, Fin.prod_univ_two, h0, h1]
  norm_num

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness inhabiting `GoalNodeState 2`, `IsBalancedUnproven`,
`IsLeastVisitedUnproven`, unit-interval preservation of `backupReward`, and multi-step balance
preservation on Figure 1's two-branch `Induct` output node. -/
theorem mcts_nonvacuity_witness :
    ∃ (st : GoalNodeState 2),
      IsBalancedUnproven st ∧
      IsLeastVisitedUnproven st 0 ∧
      (∀ r : Fin 2, st.proved r = false → st.avgReward r ∈ Set.Icc (0 : ℝ) 1) ∧
      backupReward st 0 (95 / 100) ∈ Set.Icc (0 : ℝ) 1 ∧
      IsBalancedUnproven (visitGoal st 0 (updateAverage 6 (49 / 1000) (95 / 100))) := by
  let st : GoalNodeState 2 := fig1InductState
  have hbal : IsBalancedUnproven st := by
    intro i j _ _
    fin_cases i <;> fin_cases j <;> simp [st, fig1InductState]
  have hmin : IsLeastVisitedUnproven st 0 := by
    refine ⟨rfl, fun j _ ↦ ?_⟩
    fin_cases j <;> simp [st, fig1InductState]
  have havg : ∀ r : Fin 2, st.proved r = false → st.avgReward r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r _
    fin_cases r <;> simp [st, fig1InductState] <;> norm_num
  exact ⟨st, hbal, hmin, havg,
    backupReward_mem_Icc (by norm_num) havg,
    isBalancedUnproven_visitGoal hbal hmin _⟩

end Papers.arxiv_2109_03234

end
