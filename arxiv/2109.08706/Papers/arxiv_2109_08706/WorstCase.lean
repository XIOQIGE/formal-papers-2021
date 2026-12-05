module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2109_08706.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Competitive Analysis of Deterministic Online Traffic Routing

This module formalizes under standard Lean axioms the worst-case competitive analysis of causal
deterministic online traffic routing algorithms on capacity-constrained parallel road networks
from Devansh Jalota, Dario Paccagnan, Maximilian Schiffer, and Marco Pavone, *Online Traffic
Routing: Deterministic Limits and Data-driven Enhancements* (`arXiv:2109.08706v1`).

## Main declarations

- `Papers.arxiv_2109_08706.twoArcCounterexampleNet`,
  `Papers.arxiv_2109_08706.greedyInfeasibleSeq`, `Papers.arxiv_2109_08706.altInfeasibleSeq`,
  `Papers.arxiv_2109_08706.errata_greedy_infeasible_two_arc`, and
  `Papers.arxiv_2109_08706.errata_no_online_feasible_two_arc`: finite-capacity two-arc
  counterexamples showing that offline feasibility implies neither greedy online feasibility nor
  existence of a universally online-feasible causal deterministic algorithm.
- `Papers.arxiv_2109_08706.assignmentCost_le_of_prefix_majorization`,
  `Papers.arxiv_2109_08706.algCost_eq_optCost_of_prefix_majorization`, and
  `Papers.arxiv_2109_08706.competitiveRatioOn_eq_one_of_prefix_majorization`: summation-by-parts
  majorization criterion for unit competitive ratio on `M`-arc networks with identical users.
- `Papers.arxiv_2109_08706.greedyAlg_arcUserCount_one_le`,
  `Papers.arxiv_2109_08706.greedyAlg_arcUserCount_zero_ge`,
  `Papers.arxiv_2109_08706.greedyAlg_algCost_eq_optCost_two_arc`,
  `Papers.arxiv_2109_08706.greedyAlg_competitiveRatio_two_arc`, and
  `Papers.arxiv_2109_08706.greedyAlg_competitiveRatio_two_arc_slack`: exact optimality and
  competitive ratio `1` of greedy routing for identical users on two-arc parallel networks.
- `Papers.arxiv_2109_08706.advParallelNetwork`,
  `Papers.arxiv_2109_08706.exists_instance_ratio_ge_three_or_more_arcs`, and
  `Papers.arxiv_2109_08706.unbounded_competitive_ratio_three_or_more_arcs`: adversarial lower
  bound `1 + (t₃ - t₂) / (2 * t₁ + 2 * t₂)` and unbounded worst-case competitive ratio for `M ≥ 3`
  parallel arcs with identical users.
- `Papers.arxiv_2109_08706.twoArcUnitCapNet`,
  `Papers.arxiv_2109_08706.exists_instance_ratio_ge_two_arc_nonidentical`,
  `Papers.arxiv_2109_08706.greedyAlg_ratio_le_two_arc_nonidentical`, and
  `Papers.arxiv_2109_08706.greedyAlg_competitiveRatio_two_arc_nonidentical`: tight deterministic
  competitive ratio `(θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁)` for non-identical users on
  two-arc parallel networks and optimality of greedy routing among deterministic algorithms.
- `Papers.arxiv_2109_08706.worst_case_dichotomy_otr`: complete worst-case dichotomy between
  unbounded competitive ratios (`M ≥ 3` arcs or non-identical users) and competitive ratio `1`
  (two-arc networks with identical users).

## Source correspondence

- Section 3.1 and
  Appendices A.1–A.2:
  `assignmentCost_le_of_prefix_majorization`, `algCost_eq_optCost_of_prefix_majorization`,
  `competitiveRatioOn_eq_one_of_prefix_majorization`, `greedyAlg_arcUserCount_one_le`,
  `greedyAlg_arcUserCount_zero_ge`, `greedyAlg_algCost_eq_optCost_two_arc`,
  `greedyAlg_competitiveRatio_two_arc`, `greedyAlg_competitiveRatio_two_arc_slack`.
- Section 3.2.1 and Appendices A.3–A.4: `advParallelNetwork`,
  `exists_instance_ratio_ge_three_or_more_arcs`, `unbounded_competitive_ratio_three_or_more_arcs`,
  `twoArcUnitCapNet`, `isGreedyFeasible_of_le_two`,
  `exists_instance_ratio_ge_two_arc_nonidentical`, `greedyAlg_ratio_le_two_arc_nonidentical`,
  `greedyAlg_competitiveRatio_two_arc_nonidentical`,
  `greedyAlg_competitiveRatio_two_arc_nonidentical_slack`,
  `unbounded_competitive_ratio_two_arc_nonidentical`, `worst_case_dichotomy_otr`.

## Formalization Notes

- Section 3.1 (`arXiv:2109.08706v1`, p. 6 and Appendix A.2, p. 22) states without an explicit
  slack capacity hypothesis that `greedyAlg` satisfies the capacity constraints on every
  offline-feasible instance. On finite-capacity two-arc networks (`twoArcCounterexampleNet` with
  capacities `![1, 1]` and travel times `![2, 10]`), `errata_greedy_infeasible_two_arc` proves
  that the 4-user arrival sequence `(0, 1, 9, 10.5)` is offline feasible (`![1, 0, 0, 1]`) yet
  greedy routing leaves both arcs at capacity when the fourth user arrives, and
  `errata_no_online_feasible_two_arc` proves by pairing `(0, 1, 9, 10.5)` and `(0, 8.5, 9.5)`
  that no causal deterministic online algorithm is feasible across all offline-feasible
  identical-user sequences on that network. Optimality of greedy routing holds sharply on all
  greedy-feasible instances (`greedyAlg_competitiveRatio_two_arc`) and unconditionally whenever
  `N ≤ S.capacity 1` (`greedyAlg_competitiveRatio_two_arc_slack`), as well as for `n ≤ 2` when
  both arcs have positive capacity (`isGreedyFeasible_of_le_two`).
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2109_08706

/-! ### Finite-capacity feasibility helpers and two-arc online impossibility counterexamples -/

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Pairwise non-overlapping traversal windows on positive-capacity arcs guarantee discrete
assignment feasibility. -/
private lemma isFeasibleAssignment_of_disjoint_windows {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) (hcap : ∀ i, 0 < S.capacity (σ i))
    (hdisj : ∀ i j : Fin n, j < i → σ j = σ i →
      I.arrivalTime j + S.travelTime (σ i) < I.arrivalTime i) :
    IsFeasibleAssignment S I σ := by
  rw [isFeasibleAssignment_iff_priorArcLoad_lt]
  intro i
  suffices h0 : priorArcLoad S I σ i (σ i) = 0 by rw [h0]; exact hcap i
  rw [priorArcLoad_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro j _ ⟨hji, hjσ, hle⟩
  exact absurd hle (not_le_of_gt (hdisj i j hji hjσ))

/-- Under any capacity-feasible assignment, if an earlier user `j < i` on a unit-capacity arc `a`
is still traversing `a` when user `i` arrives, user `i` cannot also be assigned to `a`. -/
private lemma not_same_arc_of_overlap_cap_one {M n : ℕ} {S : ParallelNetwork M}
    {I : InputSequence n} {σ : Fin n → Fin M} (hfeas : IsFeasibleAssignment S I σ)
    {j i : Fin n} {a : Fin M} (hji : j < i) (hj : σ j = a) (hcap : S.capacity a ≤ 1)
    (hov : I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a) :
    σ i ≠ a := by
  intro hi
  have hlt := (isFeasibleAssignment_iff_priorArcLoad_lt S I σ).mp hfeas i
  rw [hi] at hlt
  have hpos : 1 ≤ priorArcLoad S I σ i a := by
    rw [priorArcLoad_def]
    exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hj, hov⟩⟩
  omega

/-- Ratio lower bound from an upper bound on a witness feasible offline assignment and a lower
bound on the online algorithm's cost. -/
private lemma ratio_ge_of_bounds {M n : ℕ} {S : ParallelNetwork M} {A : OnlineRoutingAlg M}
    {I : InputSequence n} {σ : Fin n → Fin M} {L U : ℝ} (hn : 0 < n)
    (hσ : IsFeasibleAssignment S I σ) (hU : assignmentCost S I σ ≤ U)
    (hL : L ≤ algCost S A I) (hL_nn : 0 ≤ L) :
    L / U ≤ algCost S A I / optCost S I := by
  have hopt_pos : 0 < optCost S I := optCost_pos hn ((isOfflineFeasible_iff S I).mpr ⟨σ, hσ⟩)
  have hopt_le : optCost S I ≤ U := (optCost_le_assignmentCost hσ).trans hU
  exact (div_le_div_of_nonneg_left hL_nn hopt_pos hopt_le).trans
    (div_le_div_of_nonneg_right hL hopt_pos.le)

private noncomputable def singleUnitArrival : InputSequence 1 where
  valueOfTime := ![1]
  arrivalTime := ![0]
  valueOfTime_pos i := by fin_cases i; norm_num
  arrivalTime_strictMono i j hij := by fin_cases i; fin_cases j; simp at hij
  arrivalTime_zero _ := rfl

private lemma isUnitValueOfTime_singleUnitArrival : IsUnitValueOfTime singleUnitArrival := by
  rw [isUnitValueOfTime_iff]; intro i; fin_cases i; rfl

/-- Two-arc parallel network with unit capacities `![1, 1]` and travel times `![2, 10]`. -/
noncomputable def twoArcCounterexampleNet : ParallelNetwork 2 where
  capacity := ![1, 1]
  travelTime := ![2, 10]
  travelTime_pos a := by fin_cases a <;> norm_num
  travelTime_mono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num

@[simp]
theorem twoArcCounterexampleNet_capacity (a : Fin 2) :
    twoArcCounterexampleNet.capacity a = 1 := by fin_cases a <;> rfl

@[simp]
theorem twoArcCounterexampleNet_travelTime_zero :
    twoArcCounterexampleNet.travelTime 0 = 2 := by rfl

@[simp]
theorem twoArcCounterexampleNet_travelTime_one :
    twoArcCounterexampleNet.travelTime 1 = 10 := by rfl

/-- Four-user unit-value-of-time arrival sequence with arrival times `(0, 1, 9, 10.5)` on which
offline routing is feasible (`![1, 0, 0, 1]`) while greedy routing saturates both arcs before the
fourth arrival. -/
noncomputable def greedyInfeasibleSeq : InputSequence 4 where
  valueOfTime := ![1, 1, 1, 1]
  arrivalTime := ![0, 1, 9, 21 / 2]
  valueOfTime_pos i := by fin_cases i <;> norm_num
  arrivalTime_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢
    all_goals norm_num
  arrivalTime_zero _ := rfl

/-- Three-user unit-value-of-time arrival sequence with arrival times `(0, 8.5, 9.5)` on which
offline routing is feasible (`![0, 0, 1]`), whereas routing the initial user to the slow arc
blocks both arcs at time `9.5`. -/
noncomputable def altInfeasibleSeq : InputSequence 3 where
  valueOfTime := ![1, 1, 1]
  arrivalTime := ![0, 17 / 2, 19 / 2]
  valueOfTime_pos i := by fin_cases i <;> norm_num
  arrivalTime_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢; norm_num
  arrivalTime_zero _ := rfl

/-- Whenever arc `0` has positive capacity and no earlier user routed to arc `0` is still active
at `τ_i`, `greedyAlg` assigns user `i` to arc `0`. -/
private lemma greedyAlg_route_eq_zero_of_no_active {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n) (i : Fin n) (hcap : 0 < S.capacity ⟨0, NeZero.pos M⟩)
    (hno : ∀ j : Fin n, j < i → (greedyAlg S).route I j = ⟨0, NeZero.pos M⟩ →
      I.arrivalTime j + S.travelTime ⟨0, NeZero.pos M⟩ < I.arrivalTime i) :
    (greedyAlg S).route I i = ⟨0, NeZero.pos M⟩ := by
  rw [greedyRoute_step]
  let avail : Finset (Fin M) :=
    {a : Fin M | #{j : Fin n |
      j < i ∧ (greedyAlg S).route I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
      S.capacity a}
  have h0_mem : (⟨0, NeZero.pos M⟩ : Fin M) ∈ avail := by
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
    have hemp :
        Finset.univ.filter (fun j : Fin n ↦
          j < i ∧ (greedyAlg S).route I j = ⟨0, NeZero.pos M⟩ ∧
            I.arrivalTime i ≤ I.arrivalTime j + S.travelTime ⟨0, NeZero.pos M⟩) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro j _ ⟨hji, hj0, hle⟩
      exact absurd hle (not_le_of_gt (hno j hji hj0))
    rw [hemp, Finset.card_empty]
    exact hcap
  have hne : avail.Nonempty := ⟨⟨0, NeZero.pos M⟩, h0_mem⟩
  simp only [avail, hne, ↓reduceDIte]
  have hle : avail.min' hne ≤ ⟨0, NeZero.pos M⟩ := Finset.min'_le avail _ h0_mem
  exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hle))

/-- Finite-capacity counterexample separating offline feasibility from greedy online feasibility
on two parallel arcs: `greedyInfeasibleSeq` has unit values of time and admits the
capacity-feasible offline assignment `![1, 0, 0, 1]`, yet `greedyAlg` fails to produce a
capacity-feasible assignment. -/
theorem errata_greedy_infeasible_two_arc :
    IsUnitValueOfTime greedyInfeasibleSeq ∧
      IsOfflineFeasible twoArcCounterexampleNet greedyInfeasibleSeq ∧
      ¬ IsGreedyFeasible twoArcCounterexampleNet greedyInfeasibleSeq := by
  refine ⟨by rw [isUnitValueOfTime_iff]; intro i; fin_cases i <;> rfl, ?_, ?_⟩
  · rw [isOfflineFeasible_iff]
    refine ⟨![1, 0, 0, 1], isFeasibleAssignment_of_disjoint_windows _ _ _
      (fun _ ↦ by simp) fun i j hji hσ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.lt_def, greedyInfeasibleSeq, twoArcCounterexampleNet] at hji hσ ⊢
    all_goals norm_num
  · intro hG
    have hfeas := (isGreedyFeasible_iff _ _).mp hG
    let g := (greedyAlg twoArcCounterexampleNet).route greedyInfeasibleSeq
    have hg0 : g 0 = 0 :=
      greedyAlg_route_eq_zero_of_no_active _ _ 0 (by simp) fun j hj _ ↦ by simp at hj
    have hg1 : g 1 = 1 := (fin2_eq_zero_or_one (g 1)).resolve_left <|
      not_same_arc_of_overlap_cap_one hfeas (j := 0) (i := 1) (a := 0) (by decide) hg0
        (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    have hg2 : g 2 = 0 := by
      refine greedyAlg_route_eq_zero_of_no_active _ _ 2 (by simp) fun j hj hj0 ↦ ?_
      rcases j with ⟨_ | _ | _ | _, _⟩
      · norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet]
      · exact absurd (hj0.symm.trans hg1) (by decide)
      · simp at hj
      · rw [Fin.lt_def] at hj; dsimp at hj; omega
    have hg3_ne0 : g 3 ≠ 0 :=
      not_same_arc_of_overlap_cap_one hfeas (j := 2) (i := 3) (a := 0) (by decide) hg2
        (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    have hg3_ne1 : g 3 ≠ 1 :=
      not_same_arc_of_overlap_cap_one hfeas (j := 1) (i := 3) (a := 1) (by decide) hg1
        (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    exact (fin2_eq_zero_or_one (g 3)).elim hg3_ne0 hg3_ne1

/-- Online feasibility impossibility on `twoArcCounterexampleNet`: no causal deterministic online
routing algorithm produces capacity-feasible assignments across all offline-feasible
identical-user arrival sequences. -/
theorem errata_no_online_feasible_two_arc :
    ¬ ∃ A : OnlineRoutingAlg 2,
      IsOnlineFeasibleOn twoArcCounterexampleNet A (fun _ ↦ {I | IsIdenticalUsers I}) := by
  rintro ⟨A, hOn⟩
  rw [isOnlineFeasibleOn_iff] at hOn
  have hI₃_unit : IsUnitValueOfTime altInfeasibleSeq := by
    rw [isUnitValueOfTime_iff]; intro i; fin_cases i <;> rfl
  have hI₃_off : IsOfflineFeasible twoArcCounterexampleNet altInfeasibleSeq := by
    rw [isOfflineFeasible_iff]
    refine ⟨![0, 0, 1], isFeasibleAssignment_of_disjoint_windows _ _ _
      (fun _ ↦ by simp) fun i j hji hσ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.lt_def, altInfeasibleSeq, twoArcCounterexampleNet] at hji hσ ⊢
    norm_num
  have hA₄ := hOn 4 greedyInfeasibleSeq errata_greedy_infeasible_two_arc.1.isIdenticalUsers
    errata_greedy_infeasible_two_arc.2.1
  have hA₃ := hOn 3 altInfeasibleSeq hI₃_unit.isIdenticalUsers hI₃_off
  have h0_eq : A.route greedyInfeasibleSeq 0 = A.route altInfeasibleSeq 0 :=
    A.route_zero_eq greedyInfeasibleSeq altInfeasibleSeq (by decide) (by decide) rfl
  rcases fin2_eq_zero_or_one (A.route greedyInfeasibleSeq 0) with ha0 | ha1
  · have hr1 : A.route greedyInfeasibleSeq 1 = 1 :=
      (fin2_eq_zero_or_one _).resolve_left <|
        not_same_arc_of_overlap_cap_one hA₄ (j := 0) (i := 1) (a := 0) (by decide) ha0
          (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    have hr2 : A.route greedyInfeasibleSeq 2 = 0 :=
      (fin2_eq_zero_or_one _).resolve_right <|
        not_same_arc_of_overlap_cap_one hA₄ (j := 1) (i := 2) (a := 1) (by decide) hr1
          (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    have hr3_ne0 := not_same_arc_of_overlap_cap_one hA₄ (j := 2) (i := 3) (a := 0) (by decide) hr2
      (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    have hr3_ne1 := not_same_arc_of_overlap_cap_one hA₄ (j := 1) (i := 3) (a := 1) (by decide) hr1
      (by simp) (by norm_num [greedyInfeasibleSeq, twoArcCounterexampleNet])
    exact (fin2_eq_zero_or_one (A.route greedyInfeasibleSeq 3)).elim hr3_ne0 hr3_ne1
  · have hb0 : A.route altInfeasibleSeq 0 = 1 := h0_eq.symm.trans ha1
    have hb1 : A.route altInfeasibleSeq 1 = 0 :=
      (fin2_eq_zero_or_one _).resolve_right <|
        not_same_arc_of_overlap_cap_one hA₃ (j := 0) (i := 1) (a := 1) (by decide) hb0
          (by simp) (by norm_num [altInfeasibleSeq, twoArcCounterexampleNet])
    have hb2_ne0 := not_same_arc_of_overlap_cap_one hA₃ (j := 1) (i := 2) (a := 0) (by decide) hb1
      (by simp) (by norm_num [altInfeasibleSeq, twoArcCounterexampleNet])
    have hb2_ne1 := not_same_arc_of_overlap_cap_one hA₃ (j := 0) (i := 2) (a := 1) (by decide) hb0
      (by simp) (by norm_num [altInfeasibleSeq, twoArcCounterexampleNet])
    exact (fin2_eq_zero_or_one (A.route altInfeasibleSeq 2)).elim hb2_ne0 hb2_ne1

/-! ### Prefix-sum majorization optimality condition for identical users on `M` parallel arcs -/

/-- Summation-by-parts step on `Fin (m + 1)`: nonnegative prefix differences weighted by a
monotone travel-time vector are bounded above by the total prefix difference times the current
arc travel time. -/
private lemma prefix_weighted_diff_le {m : ℕ} (d t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hd : ∀ k : Fin (m + 1), 0 ≤ ∑ a with a ≤ k, d a) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (∑ a with a ≤ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)), d a * t a) ≤
        (∑ a with a ≤ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)), d a) *
          t ⟨r, Nat.lt_succ_of_le hr⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr
    let k₀ : Fin (m + 1) := ⟨0, Nat.lt_succ_of_le hr⟩
    have hset : (Finset.univ.filter fun a : Fin (m + 1) ↦ a ≤ k₀) = {k₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, k₀]
      exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by subst h; exact le_rfl⟩
    rw [hset, Finset.sum_singleton, Finset.sum_singleton]
  | succ r ih =>
    intro hr
    let k₀ : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
    let k₁ : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
    have hnotMem : k₁ ∉ Finset.univ.filter (fun a : Fin (m + 1) ↦ a ≤ k₀) := by
      simp [Fin.le_iff_val_le_val, k₀, k₁]
    have hins :
        (Finset.univ.filter fun a : Fin (m + 1) ↦ a ≤ k₁) =
          insert k₁ (Finset.univ.filter fun a : Fin (m + 1) ↦ a ≤ k₀) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, k₀, k₁]
      omega
    have hk₀₁ : k₀ ≤ k₁ := Fin.le_iff_val_le_val.mpr (Nat.le_succ r)
    rw [hins, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem]
    calc
      d k₁ * t k₁ + ∑ a with a ≤ k₀, d a * t a
          ≤ d k₁ * t k₁ + (∑ a with a ≤ k₀, d a) * t k₀ :=
        add_le_add_right (ih (Nat.le_of_succ_le hr)) _
      _ ≤ d k₁ * t k₁ + (∑ a with a ≤ k₀, d a) * t k₁ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ht hk₀₁) (hd k₀)) _
      _ = (d k₁ + ∑ a with a ≤ k₀, d a) * t k₁ := by ring

/-- Prefix-majorization inequality for identical-user travel costs: if assignment `σ` places at
least as many users on the `k` lowest-cost arcs `{0, …, k}` as `σ'` for every `k : Fin M`, then
`assignmentCost S I σ ≤ assignmentCost S I σ'`. -/
theorem assignmentCost_le_of_prefix_majorization {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (hI : IsIdenticalUsers I) {σ σ' : Fin n → Fin M}
    (hmaj : ∀ k : Fin M,
      (∑ a with a ≤ k, arcUserCount σ' a) ≤ ∑ a with a ≤ k, arcUserCount σ a) :
    assignmentCost S I σ ≤ assignmentCost S I σ' := by
  rcases hI.exists_const with ⟨θ, hθ_pos, hθ⟩
  rw [assignmentCost_eq_sum_arcUserCount_of_const S I σ hθ,
    assignmentCost_eq_sum_arcUserCount_of_const S I σ' hθ]
  refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
  cases M with
  | zero => simp
  | succ m =>
    let d : Fin (m + 1) → ℝ := fun a ↦ (arcUserCount σ a : ℝ) - (arcUserCount σ' a : ℝ)
    have hd : ∀ k : Fin (m + 1), 0 ≤ ∑ a with a ≤ k, d a := by
      intro k
      simp only [d, Finset.sum_sub_distrib]
      have hk : ((∑ a with a ≤ k, arcUserCount σ' a : ℕ) : ℝ) ≤
          ((∑ a with a ≤ k, arcUserCount σ a : ℕ) : ℝ) := by exact_mod_cast hmaj k
      push_cast at hk; linarith
    let km : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have huniv : (Finset.univ.filter fun a : Fin (m + 1) ↦ a ≤ km) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, km]
      exact iff_true_intro (Nat.le_of_lt_succ a.isLt)
    have hstep := prefix_weighted_diff_le d S.travelTime S.travelTime_mono hd m le_rfl
    change (∑ a with a ≤ km, d a * S.travelTime a) ≤
      (∑ a with a ≤ km, d a) * S.travelTime km at hstep
    rw [huniv] at hstep
    have hsum_zero : ∑ a : Fin (m + 1), d a = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have h1 : (∑ a : Fin (m + 1), (arcUserCount σ a : ℝ)) = n := by
        exact_mod_cast sum_arcUserCount σ
      have h2 : (∑ a : Fin (m + 1), (arcUserCount σ' a : ℝ)) = n := by
        exact_mod_cast sum_arcUserCount σ'
      linarith
    rw [hsum_zero, zero_mul] at hstep
    simp only [d, sub_mul, Finset.sum_sub_distrib] at hstep
    linarith

/-- If a feasible online algorithm `A` prefix-majorizes every feasible discrete assignment on
lower travel-time arcs across an identical-user family `Ω`, then `A` achieves the exact offline
optimal cost `optCost S I` on every offline-feasible instance `I ∈ Ω n`. -/
theorem algCost_eq_optCost_of_prefix_majorization {M : ℕ} (S : ParallelNetwork M)
    (A : OnlineRoutingAlg M) (Ω : ∀ n, Set (InputSequence n))
    (hId : ∀ n (I : InputSequence n), I ∈ Ω n → IsIdenticalUsers I)
    (hFeas : IsOnlineFeasibleOn S A Ω)
    (hMaj : ∀ n (I : InputSequence n), I ∈ Ω n → IsOfflineFeasible S I →
      ∀ σ', IsFeasibleAssignment S I σ' →
        ∀ k : Fin M,
          (∑ a with a ≤ k, arcUserCount σ' a) ≤ ∑ a with a ≤ k, arcUserCount (A.route I) a)
    {n : ℕ} {I : InputSequence n} (hI : I ∈ Ω n) (hOff : IsOfflineFeasible S I) :
    algCost S A I = optCost S I := by
  have hA : IsFeasibleAssignment S I (A.route I) :=
    (isOnlineFeasibleOn_iff S A Ω).mp hFeas n I hI hOff
  rw [algCost_def]
  refine le_antisymm ?_ (optCost_le_assignmentCost hA)
  rw [le_optCost_iff hOff]
  exact fun σ' hσ' ↦ assignmentCost_le_of_prefix_majorization S I (hId n I hI)
    (hMaj n I hI hOff σ' hσ')

/-- Sufficient optimality condition for identical-user online traffic routing on `M` parallel
arcs: any online-feasible algorithm `A` that allocates at least as many users to the `k`
lowest-cost arcs `{0, …, k}` as every feasible offline assignment is `1`-competitive on `Ω`, and
achieves `competitiveRatioOn S A Ω = 1` whenever `Ω` contains a nonempty offline-feasible
instance. -/
theorem competitiveRatioOn_eq_one_of_prefix_majorization {M : ℕ} (S : ParallelNetwork M)
    (A : OnlineRoutingAlg M) (Ω : ∀ n, Set (InputSequence n))
    (hId : ∀ n (I : InputSequence n), I ∈ Ω n → IsIdenticalUsers I)
    (hFeas : IsOnlineFeasibleOn S A Ω)
    (hMaj : ∀ n (I : InputSequence n), I ∈ Ω n → IsOfflineFeasible S I →
      ∀ σ', IsFeasibleAssignment S I σ' →
        ∀ k : Fin M,
          (∑ a with a ≤ k, arcUserCount σ' a) ≤ ∑ a with a ≤ k, arcUserCount (A.route I) a) :
    IsCompetitiveOn S A Ω 1 ∧
      ((∃ (n : ℕ) (I : InputSequence n), 0 < n ∧ I ∈ Ω n ∧ IsOfflineFeasible S I) →
        competitiveRatioOn S A Ω = 1) := by
  have hcomp : IsCompetitiveOn S A Ω 1 := by
    rw [isCompetitiveOn_iff]
    intro n I _ hI hOff
    rw [algCost_eq_optCost_of_prefix_majorization S A Ω hId hFeas hMaj hI hOff, one_mul]
  refine ⟨hcomp, fun ⟨n, I, hn, hI, hOff⟩ ↦ le_antisymm ?_ ?_⟩
  · simpa using (competitiveRatioOn_le_iff S A Ω zero_le_one).mpr hcomp
  · exact one_le_competitiveRatioOn
      ⟨n, I, hn, hI, (isOnlineFeasibleOn_iff S A Ω).mp hFeas n I hI hOff⟩

/-! ### Two-arc greedy user-count dominance and competitive ratio `1` for identical users -/

/-- Prefix induction on `i.val`: for any two-arc parallel network and any greedy-feasible arrival
sequence `I`, up to every arrival index `i` the greedy algorithm routes no more users to the
higher travel-time arc `1` than any capacity-feasible assignment `σ'`. -/
private lemma greedyAlg_prefix_count_one_le {n : ℕ} (S : ParallelNetwork 2)
    (I : InputSequence n) (hG : IsGreedyFeasible S I) {σ' : Fin n → Fin 2}
    (hσ' : IsFeasibleAssignment S I σ') (i : Fin n) :
    #{q : Fin n | q ≤ i ∧ (greedyAlg S).route I q = 1} ≤
      #{j : Fin n | j ≤ i ∧ σ' j = 1} := by
  let g := (greedyAlg S).route I
  induction hm : i.val using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    subst hm
    rcases fin2_eq_zero_or_one (g i) with hgi0 | hgi1
    · by_cases hi0 : i.val = 0
      · have hemp : Finset.univ.filter (fun q : Fin n ↦ q ≤ i ∧ g q = 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro q _ ⟨hqi, hgq⟩
          have hq0 : q.val = 0 :=
            Nat.eq_zero_of_le_zero ((Fin.le_iff_val_le_val.mp hqi).trans_eq hi0)
          have hq_eq : q = i := Fin.ext (hq0.trans hi0.symm)
          subst hq_eq
          exact absurd (hgi0.symm.trans hgq) (by decide)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · let i' : Fin n := ⟨i.val - 1, by omega⟩
        have hflt :
            Finset.univ.filter (fun q : Fin n ↦ q ≤ i ∧ g q = 1) =
              Finset.univ.filter (fun q : Fin n ↦ q ≤ i' ∧ g q = 1) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, i']
          refine ⟨fun ⟨hle, hgq⟩ ↦ ⟨?_, hgq⟩, fun ⟨hle, hgq⟩ ↦ ⟨by omega, hgq⟩⟩
          have hne_val : q.val ≠ i.val := fun hv ↦ by
            have hq : q = i := Fin.ext hv
            subst hq; exact absurd (hgi0.symm.trans hgq) (by decide)
          omega
        rw [hflt]
        refine (ih i'.val (by simp [i']; omega) i' rfl).trans (Finset.card_le_card fun j hj ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val, i'] at hj ⊢
        exact ⟨by omega, hj.2⟩
    · let E : Finset (Fin n) :=
        Finset.univ.filter fun j ↦ j ≤ i ∧ I.arrivalTime j + S.travelTime 0 < I.arrivalTime i
      let U : Finset (Fin n) :=
        Finset.univ.filter fun j ↦ j ≤ i ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime 0
      have hdecomp : ∀ f : Fin n → Fin 2,
          #{j : Fin n | j ≤ i ∧ f j = 1} =
            #(E.filter fun j ↦ f j = 1) + #(U.filter fun j ↦ f j = 1) := by
        intro f
        have hdisj : Disjoint (E.filter fun j ↦ f j = 1) (U.filter fun j ↦ f j = 1) := by
          rw [Finset.disjoint_left]
          intro j hjE hjU
          simp only [E, U, Finset.mem_filter, Finset.mem_univ, true_and] at hjE hjU
          linarith
        have hunion :
            Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ f j = 1) =
              E.filter (fun j ↦ f j = 1) ∪ U.filter (fun j ↦ f j = 1) := by
          ext j
          simp only [E, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hji, hfj⟩ ↦ (lt_or_ge (I.arrivalTime j + S.travelTime 0)
            (I.arrivalTime i)).elim (fun h ↦ Or.inl ⟨⟨hji, h⟩, hfj⟩)
            (fun h ↦ Or.inr ⟨⟨hji, h⟩, hfj⟩),
            fun h ↦ h.elim (fun ⟨⟨hji, _⟩, hfj⟩ ↦ ⟨hji, hfj⟩)
              (fun ⟨⟨hji, _⟩, hfj⟩ ↦ ⟨hji, hfj⟩)⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hE_le : #(E.filter fun j ↦ g j = 1) ≤ #(E.filter fun j ↦ σ' j = 1) := by
        by_cases hE : E.Nonempty
        · let e : Fin n := E.max' hE
          have he_mem : e ∈ E := Finset.max'_mem E hE
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
          have he_ne_i : e ≠ i := fun hei ↦ by
            rw [hei] at he_mem; linarith [S.travelTime_pos 0]
          have he_lt : e.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne he_mem.1 he_ne_i)
          have hE_eq : E = Finset.univ.filter (fun j : Fin n ↦ j ≤ e) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hj ↦ Finset.le_max' E j hj, fun hje ↦ ?_⟩
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hje.trans he_mem.1,
              by linarith [I.arrivalTime_strictMono.monotone hje, he_mem.2]⟩
          have hfE : ∀ f : Fin n → Fin 2,
              E.filter (fun j ↦ f j = 1) = Finset.univ.filter (fun j ↦ j ≤ e ∧ f j = 1) := by
            intro f; rw [hE_eq, Finset.filter_filter]
          rw [hfE g, hfE σ']
          exact ih e.val he_lt e rfl
        · rw [Finset.not_nonempty_iff_eq_empty] at hE; simp [hE]
      have hU_part : ∀ f : Fin n → Fin 2,
          #(U.filter fun j ↦ f j = 0) + #(U.filter fun j ↦ f j = 1) = #U := by
        intro f
        have hdisj : Disjoint (U.filter fun j ↦ f j = 0) (U.filter fun j ↦ f j = 1) := by
          rw [Finset.disjoint_left]
          intro j h0 h1
          simp only [Finset.mem_filter] at h0 h1
          exact absurd (h0.2.symm.trans h1.2) (by decide)
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hj ↦ (fin2_eq_zero_or_one (f j)).elim (fun h0 ↦ Or.inl ⟨hj, h0⟩)
            (fun h1 ↦ Or.inr ⟨hj, h1⟩)⟩
      have hUg0 : #(U.filter fun j ↦ g j = 0) = S.capacity 0 := by
        have hflt :
            U.filter (fun j ↦ g j = 0) =
              Finset.univ.filter (fun j : Fin n ↦
                j < i ∧ g j = 0 ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime 0) := by
          ext j
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨⟨hji, hdep⟩, hgj⟩ ↦ ⟨lt_of_le_of_ne hji ?_, hgj, hdep⟩,
            fun ⟨hji, hgj, hdep⟩ ↦ ⟨⟨hji.le, hdep⟩, hgj⟩⟩
          intro hjeq; rw [hjeq] at hgj
          exact absurd (hgj.symm.trans hgi1) (by decide)
        rw [hflt, ← priorArcLoad_def]
        exact (greedyRoute_priorLoad_lt_of_isGreedyFeasible hG i).2 0
          (by change (0 : Fin 2) < g i; rw [hgi1]; decide)
      have hUσ0 : #(U.filter fun j ↦ σ' j = 0) ≤ S.capacity 0 := by
        have hflt :
            U.filter (fun j ↦ σ' j = 0) =
              Finset.univ.filter (fun j : Fin n ↦
                σ' j = 0 ∧ I.arrivalTime i ∈
                  Set.Icc (I.arrivalTime j) (I.arrivalTime j + S.travelTime 0)) := by
          ext j
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc,
            I.arrivalTime_le_iff]
          tauto
        rw [hflt, ← arcLoadAt_def]
        exact (isFeasibleAssignment_iff S I σ').mp hσ' 0 i
      have hU_le : #(U.filter fun j ↦ g j = 1) ≤ #(U.filter fun j ↦ σ' j = 1) := by
        have hg_tot := hU_part g
        have hσ_tot := hU_part σ'
        omega
      rw [hdecomp g, hdecomp σ']
      exact Nat.add_le_add hE_le hU_le

/-- On any two-arc parallel road network and any greedy-feasible arrival sequence `I`, `greedyAlg`
allocates no more users to the higher-cost arc `1` than any capacity-feasible assignment `σ'`. -/
theorem greedyAlg_arcUserCount_one_le {n : ℕ} (S : ParallelNetwork 2) (I : InputSequence n)
    (hG : IsGreedyFeasible S I) {σ' : Fin n → Fin 2} (hσ' : IsFeasibleAssignment S I σ') :
    arcUserCount ((greedyAlg S).route I) 1 ≤ arcUserCount σ' 1 := by
  by_cases hn : 0 < n
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hlast : ∀ f : Fin n → Fin 2,
        #{j : Fin n | j ≤ last ∧ f j = 1} = arcUserCount f 1 := by
      intro f
      rw [arcUserCount_def]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, last]
      exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨by omega, hf⟩⟩
    simpa only [hlast] using greedyAlg_prefix_count_one_le S I hG hσ' last
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp [arcUserCount_def]

/-- On any two-arc parallel road network and any greedy-feasible arrival sequence `I`, `greedyAlg`
allocates at least as many users to the lower-cost arc `0` as any capacity-feasible assignment
`σ'`. -/
theorem greedyAlg_arcUserCount_zero_ge {n : ℕ} (S : ParallelNetwork 2) (I : InputSequence n)
    (hG : IsGreedyFeasible S I) {σ' : Fin n → Fin 2} (hσ' : IsFeasibleAssignment S I σ') :
    arcUserCount σ' 0 ≤ arcUserCount ((greedyAlg S).route I) 0 := by
  have h1 := greedyAlg_arcUserCount_one_le S I hG hσ'
  have hsum_g := sum_arcUserCount ((greedyAlg S).route I)
  have hsum_σ := sum_arcUserCount σ'
  rw [Fin.sum_univ_two] at hsum_g hsum_σ
  omega

/-- Prefix majorization of `greedyAlg` over every feasible discrete assignment on a two-arc
parallel road network. -/
theorem greedyAlg_prefix_majorization_two_arc {n : ℕ} (S : ParallelNetwork 2)
    (I : InputSequence n) (hG : IsGreedyFeasible S I) {σ' : Fin n → Fin 2}
    (hσ' : IsFeasibleAssignment S I σ') (k : Fin 2) :
    (∑ a with a ≤ k, arcUserCount σ' a) ≤
      ∑ a with a ≤ k, arcUserCount ((greedyAlg S).route I) a := by
  rcases fin2_eq_zero_or_one k with rfl | rfl
  · have h0 : (Finset.univ.filter fun a : Fin 2 ↦ a ≤ 0) = {0} := by decide
    rw [h0, Finset.sum_singleton, Finset.sum_singleton]
    exact greedyAlg_arcUserCount_zero_ge S I hG hσ'
  · have h1 : (Finset.univ.filter fun a : Fin 2 ↦ a ≤ 1) = Finset.univ := by decide
    rw [h1, sum_arcUserCount, sum_arcUserCount]

/-- On any two-arc parallel road network, `greedyAlg` achieves the exact offline optimal travel
cost `optCost S I` on every greedy-feasible identical-user arrival sequence `I`. -/
theorem greedyAlg_algCost_eq_optCost_two_arc {n : ℕ} (S : ParallelNetwork 2)
    (I : InputSequence n) (hId : IsIdenticalUsers I) (hG : IsGreedyFeasible S I) :
    algCost S (greedyAlg S) I = optCost S I := by
  have hfeas := (isGreedyFeasible_iff S I).mp hG
  rw [algCost_def]
  refine le_antisymm ?_ (optCost_le_assignmentCost hfeas)
  rw [le_optCost_iff hG.isOfflineFeasible]
  exact fun _ hσ' ↦ assignmentCost_le_of_prefix_majorization S I hId
    (greedyAlg_prefix_majorization_two_arc S I hG hσ')

/-- On any two-arc parallel network with at least one positive-capacity arc, `greedyAlg` achieves
worst-case competitive ratio `1` over the family of all greedy-feasible identical-user arrival
sequences. -/
theorem greedyAlg_competitiveRatio_two_arc (S : ParallelNetwork 2)
    (hcap : 0 < S.capacity 0 ∨ 0 < S.capacity 1) :
    competitiveRatioOn S (greedyAlg S)
      (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ IsGreedyFeasible S I}) = 1 := by
  let Ω : ∀ n, Set (InputSequence n) :=
    fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ IsGreedyFeasible S I}
  have hOn : IsOnlineFeasibleOn S (greedyAlg S) Ω :=
    (isOnlineFeasibleOn_iff S (greedyAlg S) Ω).mpr fun _ I hI _ ↦
      (isGreedyFeasible_iff S I).mp hI.2
  have hslack : ∃ a : Fin 2, 1 ≤ S.capacity a :=
    hcap.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)
  have hG1 : IsGreedyFeasible S singleUnitArrival :=
    isGreedyFeasible_of_slack_capacity S singleUnitArrival hslack
  exact (competitiveRatioOn_eq_one_of_prefix_majorization S (greedyAlg S) Ω
    (fun _ _ hI ↦ hI.1) hOn
    (fun _ I hI _ _ hσ' k ↦ greedyAlg_prefix_majorization_two_arc S I hI.2 hσ' k)).2
    ⟨1, singleUnitArrival, Nat.one_pos,
      ⟨isUnitValueOfTime_singleUnitArrival.isIdenticalUsers, hG1⟩, hG1.isOfflineFeasible⟩

/-- Unconditional slack-capacity optimality on two parallel arcs: whenever `1 ≤ N ≤ S.capacity 1`,
`greedyAlg` is online-feasible on every arrival sequence of length `n ≤ N` and achieves worst-case
competitive ratio `1` across all identical-user sequences of length at most `N`. -/
theorem greedyAlg_competitiveRatio_two_arc_slack (S : ParallelNetwork 2) (N : ℕ)
    (hN : 1 ≤ N) (hcap : N ≤ S.capacity 1) :
    IsOnlineFeasibleOn S (greedyAlg S)
        (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ N}) ∧
      competitiveRatioOn S (greedyAlg S)
        (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ N}) = 1 := by
  let Ω : ∀ n, Set (InputSequence n) :=
    fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ N}
  have hG_all : ∀ n (I : InputSequence n), n ≤ N → IsGreedyFeasible S I :=
    fun _ I hn ↦ isGreedyFeasible_of_slack_capacity S I ⟨1, hn.trans hcap⟩
  have hOn : IsOnlineFeasibleOn S (greedyAlg S) Ω :=
    (isOnlineFeasibleOn_iff S (greedyAlg S) Ω).mpr fun n I hI _ ↦
      (isGreedyFeasible_iff S I).mp (hG_all n I hI.2)
  refine ⟨hOn, (competitiveRatioOn_eq_one_of_prefix_majorization S (greedyAlg S) Ω
    (fun _ _ hI ↦ hI.1) hOn
    (fun n I hI _ _ hσ' k ↦ greedyAlg_prefix_majorization_two_arc S I (hG_all n I hI.2) hσ' k)).2
    ⟨1, singleUnitArrival, Nat.one_pos,
      ⟨isUnitValueOfTime_singleUnitArrival.isIdenticalUsers, hN⟩,
      (hG_all 1 singleUnitArrival hN).isOfflineFeasible⟩⟩

/-! ### Adversarial lower bound and unbounded competitive ratio for `M ≥ 3` parallel arcs -/

/-- Adversarial `M`-arc parallel road network (`3 ≤ M`) with capacities `(1, 1, 10, …, 10)` and
monotone travel times `(5, 1001 / 100, t₃, …, t₃)` where `1001 / 100 < t₃`. -/
noncomputable def advParallelNetwork (M : ℕ) (hM : 3 ≤ M) (t₃ : ℝ) (ht₃ : 1001 / 100 < t₃) :
    ParallelNetwork M where
  capacity a :=
    if a = ⟨0, by omega⟩ then 1 else if a = ⟨1, by omega⟩ then 1 else 10
  travelTime a :=
    if a = ⟨0, by omega⟩ then 5 else if a = ⟨1, by omega⟩ then 1001 / 100 else t₃
  travelTime_pos _ := by split_ifs <;> linarith
  travelTime_mono a b hab := by
    rw [Fin.le_iff_val_le_val] at hab
    dsimp only
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' hb0'' hb1'' <;>
      simp only [Fin.ext_iff] at * <;> first | omega | linarith

@[simp]
theorem advParallelNetwork_capacity_zero {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ) (ht₃ : 1001 / 100 < t₃) :
    (advParallelNetwork M hM t₃ ht₃).capacity ⟨0, by omega⟩ = 1 := by simp [advParallelNetwork]

@[simp]
theorem advParallelNetwork_capacity_one {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ) (ht₃ : 1001 / 100 < t₃) :
    (advParallelNetwork M hM t₃ ht₃).capacity ⟨1, by omega⟩ = 1 := by simp [advParallelNetwork]

@[simp]
theorem advParallelNetwork_capacity_of_two_le {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) {a : Fin M} (ha : 2 ≤ a.val) :
    (advParallelNetwork M hM t₃ ht₃).capacity a = 10 := by
  have h0 : a ≠ ⟨0, by omega⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have h1 : a ≠ ⟨1, by omega⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  simp [advParallelNetwork, h0, h1]

@[simp]
theorem advParallelNetwork_travelTime_zero {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) :
    (advParallelNetwork M hM t₃ ht₃).travelTime ⟨0, by omega⟩ = 5 := by simp [advParallelNetwork]

@[simp]
theorem advParallelNetwork_travelTime_one {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) :
    (advParallelNetwork M hM t₃ ht₃).travelTime ⟨1, by omega⟩ = 1001 / 100 := by
  simp [advParallelNetwork]

@[simp]
theorem advParallelNetwork_travelTime_of_two_le {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) {a : Fin M} (ha : 2 ≤ a.val) :
    (advParallelNetwork M hM t₃ ht₃).travelTime a = t₃ := by
  have h0 : a ≠ ⟨0, by omega⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have h1 : a ≠ ⟨1, by omega⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  simp [advParallelNetwork, h0, h1]

private lemma advParallelNetwork_travelTime_ge_five {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) (a : Fin M) :
    5 ≤ (advParallelNetwork M hM t₃ ht₃).travelTime a := by
  simpa using (advParallelNetwork M hM t₃ ht₃).travelTime_zero_le (by omega) a

private lemma advParallelNetwork_travelTime_ge_second {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) {a : Fin M} (ha : a ≠ ⟨0, by omega⟩) :
    1001 / 100 ≤ (advParallelNetwork M hM t₃ ht₃).travelTime a := by
  have hle : (⟨1, by omega⟩ : Fin M) ≤ a := by
    rw [Fin.le_iff_val_le_val, Fin.val_mk]
    have hval : a.val ≠ 0 := fun hv ↦ ha (Fin.ext hv)
    omega
  simpa using (advParallelNetwork M hM t₃ ht₃).travelTime_mono hle

private lemma two_le_val_of_ne {M : ℕ} (hM : 3 ≤ M) {a : Fin M}
    (h0 : a ≠ ⟨0, by omega⟩) (h1 : a ≠ ⟨1, by omega⟩) : 2 ≤ a.val := by
  have hv0 : a.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv1 : a.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  omega

/-- Non-vacuity of online feasibility on `advParallelNetwork`: because arc `2` has capacity `10`,
`greedyAlg` is online-feasible across all arrival sequences of length `n ≤ 10`. -/
theorem advParallelNetwork_greedy_onlineFeasible {M : ℕ} [NeZero M] (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) :
    IsOnlineFeasibleOn (advParallelNetwork M hM t₃ ht₃)
      (greedyAlg (advParallelNetwork M hM t₃ ht₃))
      (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10}) := by
  rw [isOnlineFeasibleOn_iff]
  intro n I hI _
  refine (isGreedyFeasible_iff _ _).mp
    (isGreedyFeasible_of_slack_capacity _ I ⟨⟨2, by omega⟩, ?_⟩)
  rw [advParallelNetwork_capacity_of_two_le hM t₃ ht₃ le_rfl]
  exact hI.2

private noncomputable def advSeqThree : InputSequence 3 where
  valueOfTime := ![1, 1, 1]
  arrivalTime := ![0, 10, 10001 / 1000]
  valueOfTime_pos i := by fin_cases i <;> norm_num
  arrivalTime_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢; norm_num
  arrivalTime_zero _ := rfl

private noncomputable def advSeqFour : InputSequence 4 where
  valueOfTime := ![1, 1, 1, 1]
  arrivalTime := ![0, 3 / 20, 26 / 5, 101 / 10]
  valueOfTime_pos i := by fin_cases i <;> norm_num
  arrivalTime_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢
    all_goals norm_num
  arrivalTime_zero _ := rfl

/-- Three-case adversarial lower bound for `M ≥ 3` parallel arcs with identical users: on
`S = advParallelNetwork M hM t₃ ht₃`, for every causal deterministic algorithm `A` there exists an
offline-feasible unit-value-of-time arrival sequence `I` of length `n ∈ {1, 3, 4}` on which any
capacity-feasible routing decision `A.route I` incurs cost ratio at least
`1 + (t₃ - 1001 / 100) / (2 * 5 + 2 * (1001 / 100))`. -/
theorem exists_instance_ratio_ge_three_or_more_arcs {M : ℕ} (hM : 3 ≤ M) (t₃ : ℝ)
    (ht₃ : 1001 / 100 < t₃) (A : OnlineRoutingAlg M) :
    ∃ n ∈ ({1, 3, 4} : Set ℕ), ∃ I : InputSequence n,
      IsUnitValueOfTime I ∧
        IsOfflineFeasible (advParallelNetwork M hM t₃ ht₃) I ∧
        (IsFeasibleAssignment (advParallelNetwork M hM t₃ ht₃) I (A.route I) →
          1 + (t₃ - 1001 / 100) / (2 * 5 + 2 * (1001 / 100)) ≤
            algCost (advParallelNetwork M hM t₃ ht₃) A I /
              optCost (advParallelNetwork M hM t₃ ht₃) I) := by
  let S := advParallelNetwork M hM t₃ ht₃
  let a₀ : Fin M := ⟨0, by omega⟩
  let a₁ : Fin M := ⟨1, by omega⟩
  let r₀ : Fin M := A.route singleUnitArrival 0
  by_cases hr₀_two : 2 ≤ r₀.val
  · have hσ₁ : IsFeasibleAssignment S singleUnitArrival (fun _ ↦ a₀) :=
      isFeasibleAssignment_of_disjoint_windows S _ _
        (fun _ ↦ by simp [S, a₀]) fun i j hji _ ↦ by fin_cases i; fin_cases j; simp at hji
    refine ⟨1, by simp, singleUnitArrival, isUnitValueOfTime_singleUnitArrival,
      (isOfflineFeasible_iff S _).mpr ⟨_, hσ₁⟩, fun _ ↦ ?_⟩
    have halg : algCost S A singleUnitArrival = t₃ := by
      rw [algCost_def, assignmentCost_def, Fin.sum_univ_one]
      change 1 * S.travelTime r₀ = t₃
      rw [one_mul, advParallelNetwork_travelTime_of_two_le hM t₃ ht₃ hr₀_two]
    have hdiv := ratio_ge_of_bounds (A := A) (U := 5) Nat.one_pos hσ₁
      (by simp [assignmentCost_def, singleUnitArrival, S, a₀]) halg.symm.le (by linarith)
    exact (by norm_num; linarith :
      1 + (t₃ - 1001 / 100) / (2 * 5 + 2 * (1001 / 100)) ≤ t₃ / 5).trans hdiv
  · by_cases hr₀_one : r₀.val = 1
    · have hσ₃ : IsFeasibleAssignment S advSeqThree ![a₀, a₀, a₁] := by
        refine isFeasibleAssignment_of_disjoint_windows S advSeqThree ![a₀, a₀, a₁]
          (fun i ↦ by fin_cases i <;> simp [S, a₀, a₁]) fun i j hji hσ ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Fin.lt_def, Fin.ext_iff, a₀, a₁, advSeqThree, S] at hji hσ ⊢
        norm_num
      have hunit₃ : IsUnitValueOfTime advSeqThree := by
        rw [isUnitValueOfTime_iff]; intro i; fin_cases i <;> rfl
      refine ⟨3, by simp, advSeqThree, hunit₃, (isOfflineFeasible_iff S _).mpr ⟨_, hσ₃⟩,
        fun hA ↦ ?_⟩
      have h0_eq : A.route advSeqThree 0 = a₁ :=
        (A.route_zero_eq advSeqThree singleUnitArrival (by decide) (by decide) rfl).trans
          (Fin.ext hr₀_one)
      have h1_ne1 := not_same_arc_of_overlap_cap_one hA (j := 0) (i := 1) (a := a₁) (by decide)
        h0_eq (by simp [a₁]) (by norm_num [advSeqThree, S, a₁])
      have h2_ne1 := not_same_arc_of_overlap_cap_one hA (j := 0) (i := 2) (a := a₁) (by decide)
        h0_eq (by simp [a₁]) (by norm_num [advSeqThree, S, a₁])
      have halg_ge : 5 + 1001 / 100 + t₃ ≤ algCost S A advSeqThree := by
        rw [algCost_def, assignmentCost_def, Fin.sum_univ_three]
        have hv : ∀ i : Fin 3, advSeqThree.valueOfTime i = 1 := isUnitValueOfTime_iff.mp hunit₃
        simp only [hv, one_mul, h0_eq]
        have ht0 : S.travelTime a₁ = 1001 / 100 := advParallelNetwork_travelTime_one hM t₃ ht₃
        by_cases h1_zero : A.route advSeqThree 1 = a₀
        · have h2_ne0 := not_same_arc_of_overlap_cap_one hA (j := 1) (i := 2) (a := a₀)
            (by decide) h1_zero (by simp [a₀]) (by norm_num [advSeqThree, S, a₀])
          have ht1 : S.travelTime (A.route advSeqThree 1) = 5 :=
            h1_zero ▸ advParallelNetwork_travelTime_zero hM t₃ ht₃
          have ht2 : S.travelTime (A.route advSeqThree 2) = t₃ :=
            advParallelNetwork_travelTime_of_two_le hM t₃ ht₃ (two_le_val_of_ne hM h2_ne0 h2_ne1)
          linarith
        · have ht1 : S.travelTime (A.route advSeqThree 1) = t₃ :=
            advParallelNetwork_travelTime_of_two_le hM t₃ ht₃
              (two_le_val_of_ne hM h1_zero h1_ne1)
          have ht2 := advParallelNetwork_travelTime_ge_five hM t₃ ht₃ (A.route advSeqThree 2)
          linarith
      have hU₃ : assignmentCost S advSeqThree ![a₀, a₀, a₁] ≤ 2 * 5 + 1001 / 100 := by
        rw [assignmentCost_def, Fin.sum_univ_three]
        simp [advSeqThree, S, a₀, a₁]; norm_num
      have hdiv := ratio_ge_of_bounds (A := A) (by decide) hσ₃ hU₃ halg_ge (by linarith)
      exact (by norm_num; linarith :
        1 + (t₃ - 1001 / 100) / (2 * 5 + 2 * (1001 / 100)) ≤
          (5 + 1001 / 100 + t₃) / (2 * 5 + 1001 / 100)).trans hdiv
    · have hr₀_zero : r₀.val = 0 := by omega
      have hσ₄ : IsFeasibleAssignment S advSeqFour ![a₁, a₀, a₀, a₁] := by
        refine isFeasibleAssignment_of_disjoint_windows S advSeqFour ![a₁, a₀, a₀, a₁]
          (fun i ↦ by fin_cases i <;> simp [S, a₀, a₁]) fun i j hji hσ ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Fin.lt_def, Fin.ext_iff, a₀, a₁, advSeqFour, S] at hji hσ ⊢
        all_goals norm_num
      have hunit₄ : IsUnitValueOfTime advSeqFour := by
        rw [isUnitValueOfTime_iff]; intro i; fin_cases i <;> rfl
      refine ⟨4, by simp, advSeqFour, hunit₄, (isOfflineFeasible_iff S _).mpr ⟨_, hσ₄⟩,
        fun hA ↦ ?_⟩
      have h0_eq : A.route advSeqFour 0 = a₀ :=
        (A.route_zero_eq advSeqFour singleUnitArrival (by decide) (by decide) rfl).trans
          (Fin.ext hr₀_zero)
      have h1_ne0 := not_same_arc_of_overlap_cap_one hA (j := 0) (i := 1) (a := a₀) (by decide)
        h0_eq (by simp [a₀]) (by norm_num [advSeqFour, S, a₀])
      have h23_not_both0 : A.route advSeqFour 2 = a₀ → A.route advSeqFour 3 ≠ a₀ :=
        fun h2 ↦ not_same_arc_of_overlap_cap_one hA (j := 2) (i := 3) (a := a₀) (by decide) h2
          (by simp [a₀]) (by norm_num [advSeqFour, S, a₀])
      have halg_ge : 2 * 5 + 1001 / 100 + t₃ ≤ algCost S A advSeqFour := by
        rw [algCost_def, assignmentCost_def, Fin.sum_univ_four]
        have hv : ∀ i : Fin 4, advSeqFour.valueOfTime i = 1 := isUnitValueOfTime_iff.mp hunit₄
        simp only [hv, one_mul, h0_eq]
        have ht0 : S.travelTime a₀ = 5 := advParallelNetwork_travelTime_zero hM t₃ ht₃
        by_cases h1_eq1 : A.route advSeqFour 1 = a₁
        · have ht1 : S.travelTime (A.route advSeqFour 1) = 1001 / 100 :=
            h1_eq1 ▸ advParallelNetwork_travelTime_one hM t₃ ht₃
          have h2_ne1 := not_same_arc_of_overlap_cap_one hA (j := 1) (i := 2) (a := a₁)
            (by decide) h1_eq1 (by simp [a₁]) (by norm_num [advSeqFour, S, a₁])
          have h3_ne1 := not_same_arc_of_overlap_cap_one hA (j := 1) (i := 3) (a := a₁)
            (by decide) h1_eq1 (by simp [a₁]) (by norm_num [advSeqFour, S, a₁])
          by_cases h2_eq0 : A.route advSeqFour 2 = a₀
          · have ht2 : S.travelTime (A.route advSeqFour 2) = 5 := h2_eq0 ▸ ht0
            have ht3 : S.travelTime (A.route advSeqFour 3) = t₃ :=
              advParallelNetwork_travelTime_of_two_le hM t₃ ht₃
                (two_le_val_of_ne hM (h23_not_both0 h2_eq0) h3_ne1)
            linarith
          · have ht2 : S.travelTime (A.route advSeqFour 2) = t₃ :=
              advParallelNetwork_travelTime_of_two_le hM t₃ ht₃
                (two_le_val_of_ne hM h2_eq0 h2_ne1)
            have ht3 := advParallelNetwork_travelTime_ge_five hM t₃ ht₃ (A.route advSeqFour 3)
            linarith
        · have ht1 : S.travelTime (A.route advSeqFour 1) = t₃ :=
            advParallelNetwork_travelTime_of_two_le hM t₃ ht₃ (two_le_val_of_ne hM h1_ne0 h1_eq1)
          by_cases h2_eq0 : A.route advSeqFour 2 = a₀
          · have ht2 : S.travelTime (A.route advSeqFour 2) = 5 := h2_eq0 ▸ ht0
            have ht3 := advParallelNetwork_travelTime_ge_second hM t₃ ht₃ (h23_not_both0 h2_eq0)
            linarith
          · have ht2 := advParallelNetwork_travelTime_ge_second hM t₃ ht₃ h2_eq0
            have ht3 := advParallelNetwork_travelTime_ge_five hM t₃ ht₃ (A.route advSeqFour 3)
            linarith
      have hU₄ : assignmentCost S advSeqFour ![a₁, a₀, a₀, a₁] ≤ 2 * 5 + 2 * (1001 / 100) := by
        rw [assignmentCost_def, Fin.sum_univ_four]
        simp [advSeqFour, S, a₀, a₁]; norm_num
      have hdiv := ratio_ge_of_bounds (A := A) (by decide) hσ₄ hU₄ halg_ge (by linarith)
      exact (by norm_num; linarith :
        1 + (t₃ - 1001 / 100) / (2 * 5 + 2 * (1001 / 100)) ≤
          (2 * 5 + 1001 / 100 + t₃) / (2 * 5 + 2 * (1001 / 100))).trans hdiv

private lemma competitiveRatioOn_mono {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    {Ω₁ Ω₂ : ∀ n, Set (InputSequence n)} (hsub : ∀ n, Ω₁ n ⊆ Ω₂ n) :
    competitiveRatioOn S A Ω₁ ≤ competitiveRatioOn S A Ω₂ := by
  rw [competitiveRatioOn_def]
  exact iSup_le fun n ↦ iSup_le fun I ↦ iSup_le fun ⟨hn, hI, hOff⟩ ↦
    le_competitiveRatioOn_of_instance hn (hsub n hI) hOff

private lemma ofReal_lt_ofReal_of_lt_of_pos {B r : ℝ} (hBr : B < r) (hr : 0 < r) :
    ENNReal.ofReal B < ENNReal.ofReal r := by
  by_cases hB : 0 ≤ B
  · exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hBr
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hB)]
    exact ENNReal.ofReal_pos.mpr hr

/-- Unbounded worst-case competitive ratio for `M ≥ 3` parallel arcs with identical users: for
every `M ≥ 3` and every real bound `B`, there exists `S : ParallelNetwork M` (inhabited for online
feasibility up to `n ≤ 10` by `greedyAlg S`) such that every causal deterministic algorithm `A`
feasible on `{I | IsIdenticalUsers I ∧ n ≤ 4}` incurs `B < algCost S A I / optCost S I` on an
offline-feasible identical-user instance (`n ≤ 4`) and satisfies
`ENNReal.ofReal B < competitiveRatioOn S A` on both `{I | IsIdenticalUsers I ∧ n ≤ 10}` and
`{I | IsIdenticalUsers I}`. -/
theorem unbounded_competitive_ratio_three_or_more_arcs {M : ℕ} [NeZero M] (hM : 3 ≤ M) (B : ℝ) :
    ∃ S : ParallelNetwork M,
      IsOnlineFeasibleOn S (greedyAlg S)
        (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10}) ∧
      ∀ A : OnlineRoutingAlg M,
        IsOnlineFeasibleOn S A
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 4}) →
        (∃ (n : ℕ) (I : InputSequence n),
          0 < n ∧ n ≤ 4 ∧ IsIdenticalUsers I ∧ IsOfflineFeasible S I ∧
            B < algCost S A I / optCost S I) ∧
        ENNReal.ofReal B <
          competitiveRatioOn S A
            (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10}) ∧
        ENNReal.ofReal B <
          competitiveRatioOn S A (fun n ↦ {I : InputSequence n | IsIdenticalUsers I}) := by
  have hB'_pos : 0 < max B 0 + 1 := by linarith [le_max_right B 0]
  have hB_lt : B < max B 0 + 1 := by linarith [le_max_left B 0]
  let D : ℝ := 2 * 5 + 2 * (1001 / 100)
  have hD_pos : 0 < D := by norm_num [D]
  let t₃ : ℝ := 1001 / 100 + (max B 0 + 1) * D
  have ht₃ : 1001 / 100 < t₃ := by
    have hmul : 0 < (max B 0 + 1) * D := mul_pos hB'_pos hD_pos
    dsimp only [t₃]; linarith
  refine ⟨advParallelNetwork M hM t₃ ht₃, advParallelNetwork_greedy_onlineFeasible hM t₃ ht₃,
    fun A hA_on ↦ ?_⟩
  rcases exists_instance_ratio_ge_three_or_more_arcs hM t₃ ht₃ A with
    ⟨n, hn_mem, I, hUnit, hOff, hRatio⟩
  have hn_pos : 0 < n := by rcases hn_mem with rfl | rfl | rfl <;> decide
  have hn_le4 : n ≤ 4 := by rcases hn_mem with rfl | rfl | rfl <;> decide
  have hn_le10 : n ≤ 10 := hn_le4.trans (by decide)
  have hA_feas :=
    (isOnlineFeasibleOn_iff _ _ _).mp hA_on n I ⟨hUnit.isIdenticalUsers, hn_le4⟩ hOff
  have hge := hRatio hA_feas
  have hlb : 1 + (max B 0 + 1) ≤
      algCost (advParallelNetwork M hM t₃ ht₃) A I /
        optCost (advParallelNetwork M hM t₃ ht₃) I := by
    have heq : 1 + (t₃ - 1001 / 100) / D = 1 + (max B 0 + 1) := by
      have hsub : t₃ - 1001 / 100 = (max B 0 + 1) * D := by dsimp only [t₃]; ring
      rw [hsub, mul_div_cancel_right₀ _ hD_pos.ne']
    exact heq ▸ hge
  have hr_gt_B : B <
      algCost (advParallelNetwork M hM t₃ ht₃) A I /
        optCost (advParallelNetwork M hM t₃ ht₃) I := by linarith
  have hr_pos : 0 <
      algCost (advParallelNetwork M hM t₃ ht₃) A I /
        optCost (advParallelNetwork M hM t₃ ht₃) I := by linarith
  have hlt10 :
      ENNReal.ofReal B <
        competitiveRatioOn (advParallelNetwork M hM t₃ ht₃) A
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10}) :=
    (ofReal_lt_ofReal_of_lt_of_pos hr_gt_B hr_pos).trans_le
      (le_competitiveRatioOn_of_instance hn_pos ⟨hUnit.isIdenticalUsers, hn_le10⟩ hOff)
  exact ⟨⟨n, I, hn_pos, hn_le4, hUnit.isIdenticalUsers, hOff, hr_gt_B⟩, hlt10,
    hlt10.trans_le (competitiveRatioOn_mono _ A fun _ _ h ↦ h.1)⟩

/-! ### Exact deterministic competitive ratio for two-arc networks with non-identical users -/

/-- Two-arc parallel road network with unit capacities `![1, 1]` and monotone travel times
`![t₀, t₁]`. -/
noncomputable def twoArcUnitCapNet (t₀ t₁ : ℝ) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    ParallelNetwork 2 where
  capacity := ![1, 1]
  travelTime := ![t₀, t₁]
  travelTime_pos a := by fin_cases a <;> simp <;> linarith
  travelTime_mono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢; linarith

@[simp]
theorem twoArcUnitCapNet_capacity (t₀ t₁ : ℝ) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (a : Fin 2) :
    (twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁).capacity a = 1 := by fin_cases a <;> rfl

@[simp]
theorem twoArcUnitCapNet_travelTime_zero (t₀ t₁ : ℝ) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    (twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁).travelTime 0 = t₀ := by rfl

@[simp]
theorem twoArcUnitCapNet_travelTime_one (t₀ t₁ : ℝ) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    (twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁).travelTime 1 = t₁ := by rfl

/-- On any two-arc parallel network where both arcs have positive capacity (in particular
`capacity = ![1, 1]`), every arrival sequence of length `n ≤ 2` is greedy-feasible. -/
theorem isGreedyFeasible_of_le_two {n : ℕ} (S : ParallelNetwork 2)
    (hcap0 : 0 < S.capacity 0) (hcap1 : 0 < S.capacity 1) (I : InputSequence n) (hn : n ≤ 2) :
    IsGreedyFeasible S I := by
  rw [isGreedyFeasible_iff_forall_avail]
  intro i
  by_cases hi0 : i.val = 0
  · refine ⟨0, ?_⟩
    have hemp :
        Finset.univ.filter (fun j : Fin n ↦
          j < i ∧ (greedyAlg S).route I j = 0 ∧
            I.arrivalTime i ≤ I.arrivalTime j + S.travelTime 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro j _ ⟨hji, _⟩
      exact absurd (Fin.lt_def.mp hji) (by omega)
    rw [hemp, Finset.card_empty]
    exact hcap0
  · have hi1 : i.val = 1 := by omega
    let j₀ : Fin n := ⟨0, by omega⟩
    let a : Fin 2 := if (greedyAlg S).route I j₀ = 0 then 1 else 0
    have ha_ne : (greedyAlg S).route I j₀ ≠ a := by
      rcases fin2_eq_zero_or_one ((greedyAlg S).route I j₀) with h | h <;> simp [a, h]
    refine ⟨a, ?_⟩
    have hemp :
        Finset.univ.filter (fun j : Fin n ↦
          j < i ∧ (greedyAlg S).route I j = a ∧
            I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro j _ ⟨hji, hja, _⟩
      have hj_val : j.val = 0 := by
        have hlt : j.val < 1 := (Fin.lt_def.mp hji).trans_eq hi1
        omega
      have hj_eq : j = j₀ := Fin.ext hj_val
      subst hj_eq
      exact ha_ne hja
    rw [hemp, Finset.card_empty]
    rcases fin2_eq_zero_or_one a with ha | ha <;> rw [ha] <;> assumption

/-- Adversarial lower bound for two-arc networks with non-identical users: on any two-arc network
`S` with `S.capacity 0 = 1` and `1 ≤ S.capacity 1` (in particular `twoArcUnitCapNet`), for any
`0 < θMin ≤ θMax` and every causal deterministic algorithm `A`, there exists an offline-feasible
instance `I` of length `n ∈ {1, 2}` with user values of time in `{θMin, θMax}` on which any
feasible routing decision `A.route I` incurs cost ratio at least
`(θMax * S.travelTime 1 + θMin * S.travelTime 0) /
  (θMax * S.travelTime 0 + θMin * S.travelTime 1)`. -/
theorem exists_instance_ratio_ge_two_arc_nonidentical (S : ParallelNetwork 2)
    (hcap0 : S.capacity 0 = 1) (hcap1 : 1 ≤ S.capacity 1) (θMin θMax : ℝ)
    (hθMin : 0 < θMin) (hθle : θMin ≤ θMax) (A : OnlineRoutingAlg 2) :
    ∃ n ∈ ({1, 2} : Set ℕ), ∃ I : InputSequence n,
      HasValueOfTimeBounds I θMin θMax ∧
        (∀ i, I.valueOfTime i ∈ ({θMin, θMax} : Set ℝ)) ∧
        IsOfflineFeasible S I ∧
        (IsFeasibleAssignment S I (A.route I) →
          (θMax * S.travelTime 1 + θMin * S.travelTime 0) /
              (θMax * S.travelTime 0 + θMin * S.travelTime 1) ≤
            algCost S A I / optCost S I) := by
  let t₀ := S.travelTime 0
  let t₁ := S.travelTime 1
  have ht₀ : 0 < t₀ := S.travelTime_pos 0
  have ht₁ : 0 < t₁ := S.travelTime_pos 1
  have ht₀₁ : t₀ ≤ t₁ := S.travelTime_mono (by decide : (0 : Fin 2) ≤ 1)
  have hθMax : 0 < θMax := hθMin.trans_le hθle
  let I₁ : InputSequence 1 :=
    { valueOfTime := ![θMin]
      arrivalTime := ![0]
      valueOfTime_pos := fun i ↦ by fin_cases i; exact hθMin
      arrivalTime_strictMono := fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
      arrivalTime_zero := fun _ ↦ rfl }
  let I₂ : InputSequence 2 :=
    { valueOfTime := ![θMin, θMax]
      arrivalTime := ![0, t₀ / 2]
      valueOfTime_pos := fun i ↦ by fin_cases i <;> simp [hθMin, hθMax]
      arrivalTime_strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢; linarith
      arrivalTime_zero := fun _ ↦ rfl }
  rcases fin2_eq_zero_or_one (A.route I₁ 0) with hr0 | hr1
  · have hσ₂ : IsFeasibleAssignment S I₂ ![1, 0] := by
      refine isFeasibleAssignment_of_disjoint_windows S I₂ ![1, 0]
        (fun i ↦ by fin_cases i <;> simp <;> omega) fun i j hji hσ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hji hσ
    have hbds₂ : HasValueOfTimeBounds I₂ θMin θMax :=
      hasValueOfTimeBounds_iff.mpr ⟨hθMin, hθle, fun i ↦ by fin_cases i <;> simp [I₂, hθle]⟩
    refine ⟨2, by simp, I₂, hbds₂, fun i ↦ by fin_cases i <;> simp [I₂],
      (isOfflineFeasible_iff S I₂).mpr ⟨![1, 0], hσ₂⟩, fun hA ↦ ?_⟩
    have h2_0 : A.route I₂ 0 = 0 :=
      (A.route_zero_eq I₂ I₁ (by decide) (by decide) rfl).trans hr0
    have h2_1 : A.route I₂ 1 = 1 :=
      (fin2_eq_zero_or_one _).resolve_left <|
        not_same_arc_of_overlap_cap_one hA (j := 0) (i := 1) (a := 0) (by decide) h2_0
          (by omega) (by change t₀ / 2 ≤ 0 + t₀; linarith)
    have hcost_σ : assignmentCost S I₂ ![1, 0] ≤ θMax * t₀ + θMin * t₁ := by
      rw [assignmentCost_def, Fin.sum_univ_two]
      change θMin * t₁ + θMax * t₀ ≤ θMax * t₀ + θMin * t₁; linarith
    have halg : θMax * t₁ + θMin * t₀ ≤ algCost S A I₂ := by
      rw [algCost_def, assignmentCost_def, Fin.sum_univ_two, h2_0, h2_1]
      change θMax * t₁ + θMin * t₀ ≤ θMin * t₀ + θMax * t₁; linarith
    exact ratio_ge_of_bounds (by decide) hσ₂ hcost_σ halg (by positivity)
  · have hσ₁ : IsFeasibleAssignment S I₁ ![0] := by
      refine isFeasibleAssignment_of_disjoint_windows S I₁ ![0]
        (fun i ↦ by fin_cases i; simp; omega) fun i j hji _ ↦ ?_
      fin_cases i; fin_cases j; simp at hji
    have hbds₁ : HasValueOfTimeBounds I₁ θMin θMax :=
      hasValueOfTimeBounds_iff.mpr ⟨hθMin, hθle, fun i ↦ by fin_cases i; simp [I₁, hθle]⟩
    refine ⟨1, by simp, I₁, hbds₁, fun i ↦ by fin_cases i; simp [I₁],
      (isOfflineFeasible_iff S I₁).mpr ⟨![0], hσ₁⟩, fun _ ↦ ?_⟩
    have hstep1 :
        (θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁) ≤ (θMin * t₁) / (θMin * t₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          θMin * t₁ * (θMax * t₀ + θMin * t₁) - (θMax * t₁ + θMin * t₀) * (θMin * t₀) =
            θMin ^ 2 * (t₁ - t₀) * (t₁ + t₀) := by ring
      have hnn : 0 ≤ θMin ^ 2 * (t₁ - t₀) * (t₁ + t₀) :=
        mul_nonneg (mul_nonneg (sq_nonneg θMin) (sub_nonneg.mpr ht₀₁)) (by positivity)
      linarith
    have hstep2 : (θMin * t₁) / (θMin * t₀) ≤ algCost S A I₁ / optCost S I₁ :=
      ratio_ge_of_bounds Nat.one_pos hσ₁
        (by rw [assignmentCost_def, Fin.sum_univ_one]; exact le_rfl)
        (by rw [algCost_def, assignmentCost_def, Fin.sum_univ_one, hr1]; exact le_rfl)
        (by positivity)
    exact hstep1.trans hstep2

/-- Tight greedy upper bound for non-identical users on any two-arc parallel road network: on
every nonempty greedy-feasible arrival sequence `I` whose values of time lie in `[θMin, θMax]`,
the cost ratio of `greedyAlg S` to `optCost S I` is at most
`(θMax * S.travelTime 1 + θMin * S.travelTime 0) /
  (θMax * S.travelTime 0 + θMin * S.travelTime 1)`. -/
theorem greedyAlg_ratio_le_two_arc_nonidentical {n : ℕ} (S : ParallelNetwork 2)
    {θMin θMax : ℝ} {I : InputSequence n} (hn : 0 < n)
    (hθ : HasValueOfTimeBounds I θMin θMax) (hG : IsGreedyFeasible S I) :
    algCost S (greedyAlg S) I / optCost S I ≤
      (θMax * S.travelTime 1 + θMin * S.travelTime 0) /
        (θMax * S.travelTime 0 + θMin * S.travelTime 1) := by
  rcases hasValueOfTimeBounds_iff.mp hθ with ⟨hθMin, hθle, hbds⟩
  have hθMax : 0 < θMax := hθMin.trans_le hθle
  let t₀ := S.travelTime 0
  let t₁ := S.travelTime 1
  have ht₀ : 0 < t₀ := S.travelTime_pos 0
  have ht₁ : 0 < t₁ := S.travelTime_pos 1
  have ht₀₁ : t₀ ≤ t₁ := S.travelTime_mono (by decide : (0 : Fin 2) ≤ 1)
  rcases exists_opt_assignment hG.isOfflineFeasible with ⟨σ, hσ, hopt⟩
  let g := (greedyAlg S).route I
  let D_AO : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 1 ∧ σ i = 0
  let D_OA : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 0 ∧ σ i = 1
  let D_cap : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 1 ∧ σ i = 1
  let D_out : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 0 ∧ σ i = 0
  have hcard_g : #D_AO + #D_cap = arcUserCount g 1 := by
    rw [arcUserCount_def]
    have hdisj : Disjoint D_AO D_cap := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [D_AO, D_cap, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [D_AO, D_cap, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (σ i) with h | h <;> simp [h]
  have hcard_σ : #D_OA + #D_cap = arcUserCount σ 1 := by
    rw [arcUserCount_def]
    have hdisj : Disjoint D_OA D_cap := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [D_OA, D_cap, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [D_OA, D_cap, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (g i) with h | h <;> simp [h]
  have hcard_le : #D_AO ≤ #D_OA := by
    have h1 : arcUserCount g 1 ≤ arcUserCount σ 1 := greedyAlg_arcUserCount_one_le S I hG hσ
    omega
  let S_AO : ℝ := ∑ i ∈ D_AO, I.valueOfTime i
  let S_OA : ℝ := ∑ i ∈ D_OA, I.valueOfTime i
  let S_cap : ℝ := ∑ i ∈ D_cap, I.valueOfTime i
  let S_out : ℝ := ∑ i ∈ D_out, I.valueOfTime i
  have hcost_g : assignmentCost S I g = S_AO * t₁ + S_OA * t₀ + S_cap * t₁ + S_out * t₀ := by
    rw [assignmentCost_def]
    have hpt : ∀ i : Fin n,
        I.valueOfTime i * S.travelTime (g i) =
          (if g i = 1 ∧ σ i = 0 then I.valueOfTime i else 0) * t₁ +
          (if g i = 0 ∧ σ i = 1 then I.valueOfTime i else 0) * t₀ +
          (if g i = 1 ∧ σ i = 1 then I.valueOfTime i else 0) * t₁ +
          (if g i = 0 ∧ σ i = 0 then I.valueOfTime i else 0) * t₀ := by
      intro i
      rcases fin2_eq_zero_or_one (g i) with ha | ha <;>
        rcases fin2_eq_zero_or_one (σ i) with hb | hb <;> simp [ha, hb, t₀, t₁]
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
    rfl
  have hcost_σ : assignmentCost S I σ = S_AO * t₀ + S_OA * t₁ + S_cap * t₁ + S_out * t₀ := by
    rw [assignmentCost_def]
    have hpt : ∀ i : Fin n,
        I.valueOfTime i * S.travelTime (σ i) =
          (if g i = 1 ∧ σ i = 0 then I.valueOfTime i else 0) * t₀ +
          (if g i = 0 ∧ σ i = 1 then I.valueOfTime i else 0) * t₁ +
          (if g i = 1 ∧ σ i = 1 then I.valueOfTime i else 0) * t₁ +
          (if g i = 0 ∧ σ i = 0 then I.valueOfTime i else 0) * t₀ := by
      intro i
      rcases fin2_eq_zero_or_one (g i) with ha | ha <;>
        rcases fin2_eq_zero_or_one (σ i) with hb | hb <;> simp [ha, hb, t₀, t₁]
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
    rfl
  have hS_AO_le : S_AO ≤ (#D_AO : ℝ) * θMax :=
    (Finset.sum_le_sum fun i _ ↦ (hbds i).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hS_OA_ge : (#D_OA : ℝ) * θMin ≤ S_OA :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (#D_OA : ℝ) * θMin = ∑ _i ∈ D_OA, θMin).trans_le
      (Finset.sum_le_sum fun i _ ↦ (hbds i).1)
  have hcross_term : 0 ≤ θMax * S_OA - θMin * S_AO := by
    have hcast : (#D_AO : ℝ) ≤ (#D_OA : ℝ) := by exact_mod_cast hcard_le
    have h1 := mul_le_mul_of_nonneg_left hS_AO_le hθMin.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcast hθMax.le) hθMin.le
    have h3 := mul_le_mul_of_nonneg_left hS_OA_ge hθMax.le
    linarith
  have hS_out_nn : 0 ≤ S_out := Finset.sum_nonneg fun i _ ↦ I.valueOfTime_nonneg i
  have hS_cap_nn : 0 ≤ S_cap := Finset.sum_nonneg fun i _ ↦ I.valueOfTime_nonneg i
  have hid :
      assignmentCost S I σ * (θMax * t₁ + θMin * t₀) -
          assignmentCost S I g * (θMax * t₀ + θMin * t₁) =
        (t₁ - t₀) * ((θMax - θMin) * (t₀ * S_out + t₁ * S_cap) +
          (t₁ + t₀) * (θMax * S_OA - θMin * S_AO)) := by
    rw [hcost_g, hcost_σ]; ring
  have hdiff_nn :
      0 ≤ (t₁ - t₀) * ((θMax - θMin) * (t₀ * S_out + t₁ * S_cap) +
        (t₁ + t₀) * (θMax * S_OA - θMin * S_AO)) :=
    mul_nonneg (sub_nonneg.mpr ht₀₁)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hθle) (by positivity))
        (mul_nonneg (by positivity) hcross_term))
  rw [algCost_def, div_le_div_iff₀ (optCost_pos hn hG.isOfflineFeasible) (by positivity), ← hopt]
  linarith

/-- Exact competitive ratio of `greedyAlg` and optimality among causal deterministic algorithms
on `twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁` across arrival sequences of length `n ≤ 2` with values of
time in `[θMin, θMax]`. -/
theorem greedyAlg_competitiveRatio_two_arc_nonidentical {t₀ t₁ θMin θMax : ℝ}
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (hθMin : 0 < θMin) (hθle : θMin ≤ θMax) :
    let S := twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁
    let Ω : ∀ n, Set (InputSequence n) :=
      fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}
    IsOnlineFeasibleOn S (greedyAlg S) Ω ∧
      (∀ A : OnlineRoutingAlg 2, IsOnlineFeasibleOn S A Ω →
        ENNReal.ofReal ((θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁)) ≤
          competitiveRatioOn S A Ω) ∧
      competitiveRatioOn S (greedyAlg S) Ω =
        ENNReal.ofReal ((θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁)) := by
  dsimp only
  let S := twoArcUnitCapNet t₀ t₁ ht₀ ht₀₁
  let Ω : ∀ n, Set (InputSequence n) :=
    fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}
  have hOn : IsOnlineFeasibleOn S (greedyAlg S) Ω :=
    (isOnlineFeasibleOn_iff S (greedyAlg S) Ω).mpr fun _ I hI _ ↦
      (isGreedyFeasible_iff S I).mp
        (isGreedyFeasible_of_le_two S (by simp [S]) (by simp [S]) I hI.2)
  have hLB : ∀ A : OnlineRoutingAlg 2, IsOnlineFeasibleOn S A Ω →
      ENNReal.ofReal ((θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁)) ≤
        competitiveRatioOn S A Ω := by
    intro A hA_on
    rcases exists_instance_ratio_ge_two_arc_nonidentical S (by simp [S]) (by simp [S])
        θMin θMax hθMin hθle A with ⟨n, hn_mem, I, hbds, _, hOff, hRatio⟩
    have hn_pos : 0 < n := by rcases hn_mem with rfl | rfl <;> decide
    have hn_le2 : n ≤ 2 := by rcases hn_mem with rfl | rfl <;> decide
    have hge := hRatio ((isOnlineFeasibleOn_iff S A Ω).mp hA_on n I ⟨hbds, hn_le2⟩ hOff)
    simp only [S, twoArcUnitCapNet_travelTime_zero, twoArcUnitCapNet_travelTime_one] at hge
    exact (ENNReal.ofReal_le_ofReal hge).trans
      (le_competitiveRatioOn_of_instance hn_pos ⟨hbds, hn_le2⟩ hOff)
  have hUB : competitiveRatioOn S (greedyAlg S) Ω ≤
      ENNReal.ofReal ((θMax * t₁ + θMin * t₀) / (θMax * t₀ + θMin * t₁)) := by
    have hθMax : 0 < θMax := hθMin.trans_le hθle
    have ht₁ : 0 < t₁ := ht₀.trans_le ht₀₁
    rw [competitiveRatioOn_le_iff S (greedyAlg S) Ω (by positivity), isCompetitiveOn_iff]
    intro n I hn hI hOff
    have hrat := greedyAlg_ratio_le_two_arc_nonidentical S hn hI.1
      (isGreedyFeasible_of_le_two S (by simp [S]) (by simp [S]) I hI.2)
    simp only [S, twoArcUnitCapNet_travelTime_zero, twoArcUnitCapNet_travelTime_one] at hrat
    exact (div_le_iff₀ (optCost_pos hn hOff)).mp hrat
  exact ⟨hOn, hLB, le_antisymm hUB (hLB (greedyAlg S) hOn)⟩

/-- Exact competitive ratio of `greedyAlg` on any slack-capacity two-arc network
(`S.capacity 0 = 1` and `2 ≤ N ≤ S.capacity 1`) across all arrival sequences of length `n ≤ N`
with values of time in `[θMin, θMax]`. -/
theorem greedyAlg_competitiveRatio_two_arc_nonidentical_slack (S : ParallelNetwork 2)
    (N : ℕ) (hN : 2 ≤ N) (hcap0 : S.capacity 0 = 1) (hcap1 : N ≤ S.capacity 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθle : θMin ≤ θMax) :
    let Ω : ∀ n, Set (InputSequence n) :=
      fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ N}
    IsOnlineFeasibleOn S (greedyAlg S) Ω ∧
      (∀ A : OnlineRoutingAlg 2, IsOnlineFeasibleOn S A Ω →
        ENNReal.ofReal
            ((θMax * S.travelTime 1 + θMin * S.travelTime 0) /
              (θMax * S.travelTime 0 + θMin * S.travelTime 1)) ≤
          competitiveRatioOn S A Ω) ∧
      competitiveRatioOn S (greedyAlg S) Ω =
        ENNReal.ofReal
          ((θMax * S.travelTime 1 + θMin * S.travelTime 0) /
            (θMax * S.travelTime 0 + θMin * S.travelTime 1)) := by
  dsimp only
  let Ω : ∀ n, Set (InputSequence n) :=
    fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ N}
  have hG_all : ∀ n (I : InputSequence n), n ≤ N → IsGreedyFeasible S I :=
    fun _ I hn ↦ isGreedyFeasible_of_slack_capacity S I ⟨1, hn.trans hcap1⟩
  have hOn : IsOnlineFeasibleOn S (greedyAlg S) Ω :=
    (isOnlineFeasibleOn_iff S (greedyAlg S) Ω).mpr fun n I hI _ ↦
      (isGreedyFeasible_iff S I).mp (hG_all n I hI.2)
  have hLB : ∀ A : OnlineRoutingAlg 2, IsOnlineFeasibleOn S A Ω →
      ENNReal.ofReal
          ((θMax * S.travelTime 1 + θMin * S.travelTime 0) /
            (θMax * S.travelTime 0 + θMin * S.travelTime 1)) ≤
        competitiveRatioOn S A Ω := by
    intro A hA_on
    rcases exists_instance_ratio_ge_two_arc_nonidentical S hcap0 (by omega)
        θMin θMax hθMin hθle A with ⟨n, hn_mem, I, hbds, _, hOff, hRatio⟩
    have hn_pos : 0 < n := by rcases hn_mem with rfl | rfl <;> decide
    have hn_leN : n ≤ N := by rcases hn_mem with rfl | rfl <;> omega
    exact (ENNReal.ofReal_le_ofReal
      (hRatio ((isOnlineFeasibleOn_iff S A Ω).mp hA_on n I ⟨hbds, hn_leN⟩ hOff))).trans
      (le_competitiveRatioOn_of_instance hn_pos ⟨hbds, hn_leN⟩ hOff)
  have hUB : competitiveRatioOn S (greedyAlg S) Ω ≤
      ENNReal.ofReal
        ((θMax * S.travelTime 1 + θMin * S.travelTime 0) /
          (θMax * S.travelTime 0 + θMin * S.travelTime 1)) := by
    have hθMax : 0 < θMax := hθMin.trans_le hθle
    have ht₀ : 0 < S.travelTime 0 := S.travelTime_pos 0
    have ht₁ : 0 < S.travelTime 1 := S.travelTime_pos 1
    rw [competitiveRatioOn_le_iff S (greedyAlg S) Ω (by positivity), isCompetitiveOn_iff]
    intro n I hn hI hOff
    exact (div_le_iff₀ (optCost_pos hn hOff)).mp
      (greedyAlg_ratio_le_two_arc_nonidentical S hn hI.1 (hG_all n I hI.2))
  exact ⟨hOn, hLB, le_antisymm hUB (hLB (greedyAlg S) hOn)⟩

/-- Unbounded worst-case competitive ratio for non-identical users on two parallel arcs: for every
real bound `B`, there exist a unit-capacity two-arc network `S` and value-of-time bounds
`0 < θMin < θMax` (with `greedyAlg S` online-feasible for `n ≤ 2`) such that every causal
deterministic algorithm `A` feasible on `{I | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}` incurs
cost ratio strictly greater than `B` on an offline-feasible two-type instance `I` (`n ≤ 2`). -/
theorem unbounded_competitive_ratio_two_arc_nonidentical (B : ℝ) :
    ∃ (S : ParallelNetwork 2) (θMin θMax : ℝ),
      S.capacity = ![1, 1] ∧
        0 < θMin ∧
        θMin < θMax ∧
        IsOnlineFeasibleOn S (greedyAlg S)
          (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}) ∧
        ∀ A : OnlineRoutingAlg 2,
          IsOnlineFeasibleOn S A
            (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}) →
          (∃ (n : ℕ) (I : InputSequence n),
            0 < n ∧ n ≤ 2 ∧ HasValueOfTimeBounds I θMin θMax ∧ IsOfflineFeasible S I ∧
              B < algCost S A I / optCost S I) ∧
          ENNReal.ofReal B <
            competitiveRatioOn S A
              (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}) := by
  have hB'_ge2 : 2 ≤ max B 1 + 1 := by linarith [le_max_right B 1]
  have hB_lt : B < max B 1 + 1 := by linarith [le_max_left B 1]
  let B' : ℝ := max B 1 + 1
  have hB'_eq : B' = max B 1 + 1 := rfl
  let S := twoArcUnitCapNet 1 (2 * B') zero_lt_one (by linarith)
  refine ⟨S, 1, 2 * B', rfl, zero_lt_one, by linarith,
    (greedyAlg_competitiveRatio_two_arc_nonidentical zero_lt_one (by linarith) zero_lt_one
      (by linarith)).1, fun A hA_on ↦ ?_⟩
  rcases exists_instance_ratio_ge_two_arc_nonidentical S (by simp [S]) (by simp [S])
      1 (2 * B') zero_lt_one (by linarith) A with ⟨n, hn_mem, I, hbds, _, hOff, hRatio⟩
  have hn_pos : 0 < n := by rcases hn_mem with rfl | rfl <;> decide
  have hn_le2 : n ≤ 2 := by rcases hn_mem with rfl | rfl <;> decide
  have hge := hRatio ((isOnlineFeasibleOn_iff S A _).mp hA_on n I ⟨hbds, hn_le2⟩ hOff)
  simp only [S, twoArcUnitCapNet_travelTime_zero, twoArcUnitCapNet_travelTime_one] at hge
  have hstrict : B' < (2 * B' * (2 * B') + 1 * 1) / (2 * B' * 1 + 1 * (2 * B')) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hr_gt_B : B < algCost S A I / optCost S I := (hB_lt.trans_eq hB'_eq.symm).trans
    (hstrict.trans_le hge)
  have hr_pos : 0 < algCost S A I / optCost S I :=
    (by linarith : (0 : ℝ) < B').trans (hstrict.trans_le hge)
  exact ⟨⟨n, I, hn_pos, hn_le2, hbds, hOff, hr_gt_B⟩,
    (ofReal_lt_ofReal_of_lt_of_pos hr_gt_B hr_pos).trans_le
      (le_competitiveRatioOn_of_instance hn_pos ⟨hbds, hn_le2⟩ hOff)⟩

/-! ### Complete worst-case competitive dichotomy for deterministic online traffic routing -/

/-- Worst-case dichotomy for deterministic online traffic routing on parallel road networks:
(i) for `M ≥ 3` parallel arcs, even with identical users, worst-case cost ratios of causal
deterministic algorithms are unbounded;
(ii) for `M = 2` parallel arcs with non-identical users, worst-case cost ratios of causal
deterministic algorithms are unbounded;
(iii) conversely, for `M = 2` parallel arcs with identical users, `greedyAlg` achieves the optimal
competitive ratio `1` on all greedy-feasible instances (and unconditionally on all instances of
length `n ≤ N` whenever `1 ≤ N ≤ S.capacity 1`). -/
theorem worst_case_dichotomy_otr :
    (∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ B : ℝ,
      ∃ S : ParallelNetwork M,
        IsOnlineFeasibleOn S (greedyAlg S)
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10}) ∧
        ∀ A : OnlineRoutingAlg M,
          IsOnlineFeasibleOn S A
            (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 4}) →
          (∃ (n : ℕ) (I : InputSequence n),
            0 < n ∧ n ≤ 4 ∧ IsIdenticalUsers I ∧ IsOfflineFeasible S I ∧
              B < algCost S A I / optCost S I) ∧
          ENNReal.ofReal B <
            competitiveRatioOn S A
              (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ 10})) ∧
    (∀ B : ℝ,
      ∃ (S : ParallelNetwork 2) (θMin θMax : ℝ),
        S.capacity = ![1, 1] ∧ 0 < θMin ∧ θMin < θMax ∧
          IsOnlineFeasibleOn S (greedyAlg S)
            (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}) ∧
          ∀ A : OnlineRoutingAlg 2,
            IsOnlineFeasibleOn S A
              (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2}) →
            (∃ (n : ℕ) (I : InputSequence n),
              0 < n ∧ n ≤ 2 ∧ HasValueOfTimeBounds I θMin θMax ∧ IsOfflineFeasible S I ∧
                B < algCost S A I / optCost S I) ∧
            ENNReal.ofReal B <
              competitiveRatioOn S A
                (fun n ↦ {I : InputSequence n | HasValueOfTimeBounds I θMin θMax ∧ n ≤ 2})) ∧
    (∀ S : ParallelNetwork 2,
      ((0 < S.capacity 0 ∨ 0 < S.capacity 1) →
        competitiveRatioOn S (greedyAlg S)
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ IsGreedyFeasible S I}) = 1) ∧
      (∀ N : ℕ, 1 ≤ N → N ≤ S.capacity 1 →
        IsOnlineFeasibleOn S (greedyAlg S)
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ N}) ∧
        competitiveRatioOn S (greedyAlg S)
          (fun n ↦ {I : InputSequence n | IsIdenticalUsers I ∧ n ≤ N}) = 1)) := by
  refine ⟨fun M _ hM B ↦ ?_, unbounded_competitive_ratio_two_arc_nonidentical, fun S ↦
    ⟨greedyAlg_competitiveRatio_two_arc S, greedyAlg_competitiveRatio_two_arc_slack S⟩⟩
  rcases unbounded_competitive_ratio_three_or_more_arcs (M := M) hM B with ⟨S, hOn, hAdv⟩
  exact ⟨S, hOn, fun A hA ↦ ⟨(hAdv A hA).1, (hAdv A hA).2.1⟩⟩

end Papers.arxiv_2109_08706
