module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.SafeStates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Counterexamples, Joint Non-Vacuity, and Errata Witnesses

Concrete railway networks, states, horizons, and schedules for Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`),
covering:

1. Joint intended-domain non-vacuity on a multi-node mixed single/double-track network with a
   2-slot passing siding and two terminal stations (`joint_nonvacuity_siding_network`).
2. Concrete witnesses demonstrating the phenomena of Examples 1–4 of the paper:
   deadlocking short horizons (`deadlocking_short_horizon_witness`), non-regressiveness violations
   (`nonregressive_violation_deadlock_witness`), warm-start failures without safe horizons
   (`warmstart_failure_without_safety_witness`), and train-wise decomposition failures under
   unsafe boundaries (`trainwise_unsafe_boundary_failure_witness`).
3. Compiling errata counterexamples on genuine networks satisfying all standing assumptions:
   insufficiency of the suggested Big-`M` bound (`erratum_bigM_departure_bound_insufficient`),
   unreduced edge travel time at `w_i > 0` (`erratum_edge_conflict_unreduced_time`),
   horizon-terminal slot collisions (`erratum_node_terminal_slot_collision`), and train-wise
   slot/precedence conflicts from unguarded initial conditions
   (`erratum_trainwise_partition_slot_collision`, `erratum_trainwise_incremental_infeasible`).

## Source correspondence

- `main.tex`, Section 3 (`\eqref{eq:edge_conflicts}`,
  `\eqref{eq:node_conflicts}`), Section 4 (Examples 1–2), and Section 5 (Examples 3–4,
  Section 5.4 procedures (i)–(ii)).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

private lemma slot_unique_of_eq {n : ℕ} (b : ℕ → Bool) (l₀ : ℕ) (hlt : l₀ < n)
    (hb : ∀ l, b l = true ↔ l = l₀) : ∃! l, l < n ∧ b l = true :=
  ⟨l₀, ⟨hlt, (hb l₀).mpr rfl⟩, fun _ hl ↦ (hb _).mp hl.2⟩

private lemma slot_eq_zero_of_cap_one {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (i : I) (k : ℕ)
    (hk : k ≤ f i) (hcap : net.slotCount (paths.nodeAt i (x.posIdx i + k)) = 1)
    (hnt : net.isTerminal (paths.nodeAt i (x.posIdx i + k)) = false) :
    sol.zSlot i (paths.nodeAt i (x.posIdx i + k)) 0 = true := by
  obtain ⟨l, ⟨hl_lt, hl_eq⟩, _⟩ := hsol.slot_unique i k hk hnt
  have : l = 0 := by omega
  subst this; exact hl_eq

private lemma totalCompletionTime_def {I N E : Type*} [Fintype I] (f : I → ℕ)
    (sol : Schedule I N E) :
    totalCompletionTime f sol = ∑ i : I, if f i = 0 then 0 else sol.y i (f i - 1) := rfl

/-- Restrict predetermined train paths to a subfleet `{i : I // P i}`. -/
def restrictPaths {I N E : Type*} {net : RailwayNetwork N E}
    (P : I → Prop) (paths : TrainPaths I N E net) : TrainPaths {i : I // P i} N E net where
  nodes i := paths.nodes i.1; edges i := paths.edges i.1
  travelTime i e := paths.travelTime i.1 e; nodes_nonempty i := paths.nodes_nonempty i.1
  edges_length i := paths.edges_length i.1; nodes_nodup i := paths.nodes_nodup i.1
  edges_nodup i := paths.edges_nodup i.1; edge_connects i := paths.edge_connects i.1
  terminal_last i := paths.terminal_last i.1; travelTime_pos i := paths.travelTime_pos i.1

/-- Restrict a system state `x` to a subfleet `{i : I // P i}`. -/
def restrictState {I : Type*} (P : I → Prop) (x : SystemState I) : SystemState {i : I // P i} where
  posIdx i := x.posIdx i.1; atNode i := x.atNode i.1
  edgeFrac i := x.edgeFrac i.1; slot i := x.slot i.1

private lemma sub3_lt {i j : {i : Fin 3 // i ≠ 0}} (hij : i < j) : i.1 = 1 ∧ j.1 = 2 := by
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact ⟨rfl, rfl⟩ |
      (exfalso; simp only [Subtype.mk_lt_mk, Fin.lt_def] at hij; omega)

private lemma feasible_unit_slotFn {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (htt : ∀ i e, paths.travelTime i e = 1)
    {x : SystemState I} (hat : ∀ i, x.atNode i = true) (hfrac : ∀ i, x.edgeFrac i = 0)
    {f : I → ℕ} (hhor : IsHorizonFor paths x f) {M : ℝ} (hM : 0 ≤ M)
    {sol : Schedule I N E} (slotOf : I → N → ℕ)
    (hzSlot : ∀ i n l, sol.zSlot i n l = decide (l = slotOf i n))
    (hslot_ok : ∀ i k, k ≤ f i → let n := paths.nodeAt i (x.posIdx i + k)
      net.isTerminal n = false → slotOf i n < net.slotCount n)
    (hinit_slot : ∀ i, net.isTerminal (x.currentNode paths i) = false →
      slotOf i (x.currentNode paths i) = x.slot i)
    (hinit_nl : ∀ i j, i < j → let n := x.currentNode paths i
      net.isTerminal n = false → ∀ kj ≤ f j, 0 < kj →
      paths.nodeAt j (x.posIdx j + kj) = n → sol.zNode i j n = true)
    (hinit_nr : ∀ i j, i < j → let n := x.currentNode paths j
      net.isTerminal n = false → ∀ ki ≤ f i, 0 < ki →
      paths.nodeAt i (x.posIdx i + ki) = n → sol.zNode i j n = false)
    (hntb : ∀ i j, i < j → let n := paths.nodeAt i (x.posIdx i + f i)
      paths.nodeAt j (x.posIdx j + f j) = n → net.isTerminal n = false →
      slotOf i n ≠ slotOf j n)
    (hy : ∀ i k, k < f i → 0 ≤ sol.y i k ∧ sol.y i k + 1 ≤ M)
    (hseq : ∀ i k, k + 1 < f i → sol.y i k + 1 ≤ sol.y i (k + 1))
    (hedge : ∀ i j, i < j → ∀ ki (hki : ki < f i) kj (hkj : kj < f j) e,
      have hki' : x.posIdx i + ki < paths.len i := by
        have := (hhor i).1; rw [remLen_def] at this; omega
      have hkj' : x.posIdx j + kj < paths.len j := by
        have := (hhor j).1; rw [remLen_def] at this; omega
      paths.edgesConflict i (x.posIdx i + ki) hki' j (x.posIdx j + kj) hkj' e →
      (sol.zEdge i j e = true → sol.y i ki + 1 ≤ sol.y j kj) ∧
      (sol.zEdge i j e = false → sol.y j kj + 1 ≤ sol.y i ki))
    (hnode_all : ∀ i j, i < j → ∀ ki, ki ≤ f i → ∀ kj, kj ≤ f j →
      let n := paths.nodeAt i (x.posIdx i + ki)
      paths.nodeAt j (x.posIdx j + kj) = n → net.isTerminal n = false →
      slotOf i n = slotOf j n →
      (ki = 0 → 0 < kj → kj < f j → 0 < f i ∧ sol.y i 0 ≤ sol.y j (kj - 1)) ∧
      (kj = 0 → 0 < ki → ki < f i → 0 < f j ∧ sol.y j 0 ≤ sol.y i (ki - 1)) ∧
      (ki = f i → 0 < f i → kj < f j →
        sol.zNode i j n = false ∧ sol.y j kj ≤ sol.y i (f i - 1)) ∧
      (kj = f j → 0 < f j → ki < f i →
        sol.zNode i j n = true ∧ sol.y i ki ≤ sol.y j (f j - 1)) ∧
      (0 < ki → ki < f i → 0 < kj → kj < f j →
        (sol.zNode i j n = true → sol.y i ki ≤ sol.y j (kj - 1)) ∧
        (sol.zNode i j n = false → sol.y j kj ≤ sol.y i (ki - 1)))) :
    IsFeasibleSchedule paths x f M sol := by
  have ht : ∀ i k hk, stageTravelTime paths x i k hk = 1 := fun i k hk ↦ by
    rw [stageTravelTime_of_edgeFrac_zero paths x i k (hfrac i) hk, htt]
  have hslotEq : ∀ i n l, sol.zSlot i n l = true ↔ l = slotOf i n := fun i n l ↦ by
    rw [hzSlot i n l, decide_eq_true_eq]
  refine isFeasibleSchedule_of_bigM_bound hhor (fun i k hk ↦ (hy i k hk).1)
    (fun i hi ↦ by simp [hat i] at hi) (fun i k hk ↦ by dsimp only; rw [ht]; exact hseq i k hk)
    (fun i j hij ki hki kj hkj e hc ↦ by
      rw [ht, ht]; obtain ⟨h1, h2⟩ := hedge i j hij ki hki kj hkj e hc
      exact ⟨h1, h2, (hy j kj hkj).2, (hy i ki hki).2⟩)
    (fun i _ _ hi ↦ by simp [hat i] at hi) (fun _ j _ hj ↦ by simp [hat j] at hj)
    (fun i k hk hnt ↦ slot_unique_of_eq _ (slotOf i _) (hslot_ok i k hk hnt) (hslotEq i _))
    (fun i _ hnt ↦ (hslotEq i _ _).mpr (hinit_slot i hnt).symm)
    (fun i j hij _ hnt kj hkj0 hkj hnd ↦ hinit_nl i j hij hnt kj hkj hkj0 hnd)
    (fun i j hij _ hnt ki hki0 hki hnd ↦ hinit_nr i j hij hnt ki hki hki0 hnd)
    (fun i j hij ki hki0 hki kj hkj0 hkj hnd hnt l _ ↦
      ⟨fun hzi hzj ↦ (hnode_all i j hij ki (le_of_lt hki) kj (le_of_lt hkj) hnd hnt
        (((hslotEq _ _ _).mp hzi).symm.trans ((hslotEq _ _ _).mp hzj))).2.2.2.2
          hki0 hki hkj0 hkj,
       by linarith [(hy i ki hki).2], by linarith [(hy j kj hkj).2]⟩)
    hM
    (fun i j hij _ hnt kj hkj0 hkj hnd l _ hzi hzj ↦
      (hnode_all i j hij 0 (Nat.zero_le _) kj (le_of_lt hkj)
        (by simpa [SystemState.currentNode_def] using hnd) hnt
        (((hslotEq _ _ _).mp hzi).symm.trans ((hslotEq _ _ _).mp hzj))).1 rfl hkj0 hkj)
    (fun i j hij _ hnt ki hki0 hki hnd l _ hzi hzj ↦ by
      rw [← hnd] at hzi hzj
      exact (hnode_all i j hij ki (le_of_lt hki) 0 (Nat.zero_le _)
        (by simpa [SystemState.currentNode_def] using hnd.symm)
        (by simpa [SystemState.currentNode_def, hnd] using hnt)
        (((hslotEq _ _ _).mp hzi).symm.trans ((hslotEq _ _ _).mp hzj))).2.1 rfl hki0 hki)
    (fun i j hij hfi hnt kj hkj hnd l _ hzi hzj ↦
      (hnode_all i j hij (f i) le_rfl kj (le_of_lt hkj) hnd hnt
        (((hslotEq _ _ _).mp hzi).symm.trans ((hslotEq _ _ _).mp hzj))).2.2.1 rfl hfi hkj)
    (fun i j hij hfj hnt ki hki hnd l _ hzi hzj ↦ by
      rw [← hnd] at hzi hzj
      have hsub := (hnode_all i j hij ki (le_of_lt hki) (f j) le_rfl hnd.symm
        (by simpa [hnd] using hnt)
        (((hslotEq _ _ _).mp hzi).symm.trans ((hslotEq _ _ _).mp hzj))).2.2.2.1 rfl hfj hki
      rwa [hnd] at hsub)
    (fun i j hij hnd hnt l _ hboth ↦
      hntb i j hij hnd hnt (((hslotEq _ _ _).mp hboth.1).symm.trans ((hslotEq _ _ _).mp hboth.2)))

/-! ### 1. Joint Intended-Domain Non-Vacuity -/

section JointNonVacuity

/-- Five-node mixed single/double-track network with two terminal stations (`0` and `4`),
single-slot junctions (`1` and `3`), and a 2-slot passing siding (`2`). -/
def sidingNet : RailwayNetwork (Fin 5) (Fin 4) where
  isDouble := fun | 0 => true | 1 => false | 2 => false | 3 => true
  endpoints := fun | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4)
  slotCount := fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 1
  isTerminal := fun | 0 => true | 1 => false | 2 => false | 3 => false | 4 => true
  slotCount_pos n _ := by fin_cases n <;> decide

/-- Three trains on `sidingNet`: `0` traverses `0 → 4`, `1` traverses `4 → 0`, and `2`
starts at the siding `2` heading to `4`. -/
def sidingPaths : TrainPaths (Fin 3) (Fin 5) (Fin 4) sidingNet where
  nodes := fun | 0 => [0, 1, 2, 3, 4] | 1 => [4, 3, 2, 1, 0] | 2 => [2, 3, 4]
  edges := fun | 0 => [0, 1, 2, 3] | 1 => [3, 2, 1, 0] | 2 => [2, 3]; travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> dsimp only at hk ⊢ <;>
      rcases k with _ | _ | _ | _ | k <;> (try (simp at hk; omega)) <;> decide +revert
  terminal_last i := (by fin_cases i <;> decide); travelTime_pos _ _ := one_pos

/-- Safe initial state on `sidingNet`: trains `0` and `1` at opposite terminals, train `2`
at slot `0` of the 2-slot passing siding `2`. -/
def sidingState : SystemState (Fin 3) where
  posIdx _ := 0; atNode _ := true; edgeFrac _ := 0; slot _ := 0

/-- Safe horizon `f = (2, 4, 2)` from `sidingState`: train `0` ends at siding `2`, while
trains `1` and `2` end at terminal stations `0` and `4`. -/
def sidingHorizon : Fin 3 → ℕ := fun | 0 => 2 | 1 => 4 | 2 => 2

/-- Explicit feasible schedule for `(sidingPaths, sidingState, sidingHorizon)` with `M = 10`,
scheduling train `2` first (`[0, 1]`), train `1` second (`[2, 3, 4, 5]`), and train `0`
third (`[6, 7]`). -/
def sidingSchedule : Schedule (Fin 3) (Fin 5) (Fin 4) where
  y i k := match i with | 0 => if k = 0 then 6 else 7 | 1 => (k : ℝ) + 2 | 2 => (k : ℝ)
  zEdge i j _ := decide (j < i); zNode i j _ := decide (j < i)
  zSlot i n l := decide (l = if i = 1 ∧ n = 2 then 1 else 0)

/-- Joint non-vacuity on `sidingNet`: `sidingState` is valid and safe, `sidingHorizon` is a
safe horizon, `sidingSchedule` is feasible with Big-`M = 10`, and `totalCompletionTime = 13`. -/
theorem joint_nonvacuity_siding_network :
    IsValidState sidingPaths sidingState ∧
    IsSafeState sidingPaths sidingState ∧
    IsSafeHorizon sidingPaths sidingState sidingHorizon ∧
    IsFeasibleSchedule sidingPaths sidingState sidingHorizon 10 sidingSchedule ∧
    totalCompletionTime sidingHorizon sidingSchedule = 13 := by
  have hvalid : IsValidState sidingPaths sidingState :=
    ⟨fun i ↦ by fin_cases i <;> decide,
     fun i _ ↦ ⟨rfl, fun hnt ↦ by fin_cases i <;> simp [sidingState, sidingNet, sidingPaths,
       TrainPaths.nodeAt_eq] at hnt ⊢⟩,
     fun _ hi ↦ by simp [sidingState] at hi,
     fun i j hij _ _ hnode _ ↦ by fin_cases i <;> fin_cases j <;> simp [sidingState, sidingPaths,
       TrainPaths.nodeAt_eq] at hij hnode ⊢,
     fun _ _ hi ↦ by simp [sidingState] at hi⟩
  have hsafe : IsSafeState sidingPaths sidingState :=
    ⟨hvalid, fun _ ↦ rfl, fun n hnt ↦ by
      fin_cases n <;> simp [sidingNet] at hnt
      · exact ⟨0, by decide, fun i hi ↦ by fin_cases i <;>
          simp [sidingState, sidingPaths, TrainPaths.nodeAt_eq] at hi⟩
      · exact ⟨1, by decide, fun _ ↦ by simp [sidingState]⟩
      · exact ⟨0, by decide, fun i hi ↦ by fin_cases i <;>
          simp [sidingState, sidingPaths, TrainPaths.nodeAt_eq] at hi⟩⟩
  have hhor : IsSafeHorizon sidingPaths sidingState sidingHorizon :=
    ⟨fun i ↦ by fin_cases i <;> simp [remLen_def, sidingHorizon, sidingState, sidingPaths,
      TrainPaths.len_def],
     fun n hnt ↦ by
       fin_cases n <;> first | exact absurd hnt (by decide) | (clear hnt; decide)⟩
  have hfeas : IsFeasibleSchedule sidingPaths sidingState sidingHorizon 10 sidingSchedule := by
    refine feasible_unit_slotFn sidingPaths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor.horizon_valid (by norm_num) (fun i n ↦ if i = 1 ∧ n = 2 then 1 else 0)
      (fun _ _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i k hk ↦ by fin_cases i <;> dsimp [sidingHorizon] at hk <;> interval_cases k <;>
        norm_num [sidingSchedule])
      (fun i k hk ↦ by
        fin_cases i <;> dsimp [sidingHorizon] at hk <;> (have : k < 3 := by omega) <;>
          interval_cases k <;> first | (exfalso; omega) | norm_num [sidingSchedule])
      (fun i j hij ki hki kj hkj _ _ ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals dsimp [sidingHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          simp [sidingSchedule] <;> norm_num)
      (fun i j hij ki hki kj hkj hnd hnt hslot ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals dsimp [sidingHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          first
          | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnt; decide +revert)
          | (exfalso; revert hnd; decide +revert)
          | refine ⟨fun h0 _ h1 ↦ by simp only [sidingHorizon] at h1; exfalso; omega,
              fun h0 _ h1 ↦ by simp only [sidingHorizon] at h1; exfalso; omega,
              fun h0 _ _ ↦ by first | (simp only [sidingHorizon] at h0; exfalso; omega) |
                exact ⟨by decide, by norm_num [sidingHorizon, sidingSchedule]⟩,
              fun h0 _ _ ↦ by exfalso; simp [sidingHorizon] at h0,
              fun h0 _ h2 _ ↦ by first | (exfalso; omega) |
                exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by norm_num [sidingSchedule]⟩⟩)
  exact ⟨hvalid, hsafe, hhor, hfeas,
    by simp [totalCompletionTime_def, Fin.sum_univ_three, sidingHorizon, sidingSchedule]; norm_num⟩

end JointNonVacuity

/-! ### 2. Concrete Witnesses for Examples 1–4 Phenomena -/

section Examples1to4

/-- Six-node single-track line network with terminal endpoints `0, 5` and configurable
intermediate slot counts `s₁, s₂, s₃, s₄`. -/
def lineNet6 (s₁ s₂ s₃ s₄ : ℕ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hs₃ : 0 < s₃) (hs₄ : 0 < s₄) : RailwayNetwork (Fin 6) (Fin 5) where
  isDouble _ := false
  endpoints := fun | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4) | 4 => (4, 5)
  slotCount := fun | 0 => 1 | 1 => s₁ | 2 => s₂ | 3 => s₃ | 4 => s₄ | 5 => 1
  isTerminal := fun | 0 => true | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true
  slotCount_pos n hnt := by fin_cases n <;> first | exact absurd hnt (by decide) | assumption

/-- Standard 6-node network for Examples 1–3 (`1` slot at `1, 3, 4`, `2` slots at siding `2`). -/
abbrev exLineNet : RailwayNetwork (Fin 6) (Fin 5) :=
  lineNet6 1 2 1 1 Nat.one_pos (by decide) Nat.one_pos Nat.one_pos

/-- Opposing pair of trains on `exLineNet`: train `0` traverses `0 → 5`, train `1` traverses
`5 → 0`. -/
def ex2Paths : TrainPaths (Fin 2) (Fin 6) (Fin 5) exLineNet where
  nodes := fun | 0 => [0, 1, 2, 3, 4, 5] | 1 => [5, 4, 3, 2, 1, 0]
  edges := fun | 0 => [0, 1, 2, 3, 4] | 1 => [4, 3, 2, 1, 0]; travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> dsimp only at hk ⊢ <;>
      rcases k with _ | _ | _ | _ | _ | k <;> (try (simp at hk; omega)) <;> decide +revert
  terminal_last i := (by fin_cases i <;> decide); travelTime_pos _ _ := one_pos

/-- Initial safe state on `ex2Paths`: trains `0` and `1` start at terminals `0` and `5`. -/
def ex2State : SystemState (Fin 2) where
  posIdx _ := 0; atNode _ := true; edgeFrac _ := 0; slot _ := 0

/-- Short unsafe horizon `f = (3, 1)` from `ex2State`: train `0` ends at 1-slot node `3` and
train `1` ends at 1-slot node `4`. -/
def ex2ShortHorizon : Fin 2 → ℕ := fun | 0 => 3 | 1 => 1

/-- Feasible schedule for `(ex2Paths, ex2State, ex2ShortHorizon)` under which `0` reaches `3`
and `1` reaches `4`, setting `zEdge 0 1 2 = true`. -/
def ex2ShortSchedule : Schedule (Fin 2) (Fin 6) (Fin 5) where
  y _ k := (k : ℝ); zEdge _ _ _ := true; zNode _ _ _ := true; zSlot _ _ l := decide (l = 0)

private lemma ex2_stageTravelTime {x : SystemState (Fin 2)} (hf : ∀ i, x.edgeFrac i = 0)
    {i : Fin 2} {k : ℕ} (hk : x.posIdx i + k < ex2Paths.len i) :
    stageTravelTime ex2Paths x i k hk = 1 := by
  rw [stageTravelTime_of_edgeFrac_zero ex2Paths x i k (hf i) hk]; rfl

private lemma ex2State_safe : IsSafeState ex2Paths ex2State :=
  ⟨⟨by decide, fun i _ ↦ ⟨rfl, fun hnt ↦ by revert hnt; decide +revert⟩,
    fun _ hi ↦ by simp [ex2State] at hi, by decide,
    fun _ _ hi ↦ by simp [ex2State] at hi⟩, by decide, by decide⟩

private lemma ex2ShortSchedule_feasible :
    IsFeasibleSchedule ex2Paths ex2State ex2ShortHorizon 10 ex2ShortSchedule := by
  have hhor : IsHorizonFor ex2Paths ex2State ex2ShortHorizon := fun i ↦ by fin_cases i <;> decide
  refine feasible_unit_slotFn ex2Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hhor (by norm_num) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i k hk ↦ by fin_cases i <;> dsimp [ex2ShortHorizon] at hk <;> interval_cases k <;>
      norm_num [ex2ShortSchedule])
    (fun i k _ ↦ by fin_cases i <;> simp [ex2ShortSchedule])
    (fun i j hij ki hki kj hkj e hc ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [ex2ShortHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        (exfalso; rw [TrainPaths.edgesConflict_iff] at hc
         simp only [TrainPaths.edgeAt_def, ex2State, ex2Paths, lineNet6] at hc
         exact absurd (hc.1.trans hc.2.1.symm) (by simp)))
    (fun i j hij ki hki kj hkj hnd _ _ ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [ex2ShortHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        (exfalso; revert hnd; decide +revert))

/-- **Example 1 phenomenon**: `ex2State` is valid and non-deadlocked, `ex2ShortHorizon` is a
valid non-safe horizon with feasible schedule `ex2ShortSchedule`, yet advancing to
`terminalStateOfSchedule` produces a deadlocked state (`¬ IsNotDeadlocked`). -/
theorem deadlocking_short_horizon_witness :
    IsValidState ex2Paths ex2State ∧
    IsNotDeadlocked ex2Paths ex2State ∧
    IsHorizonFor ex2Paths ex2State ex2ShortHorizon ∧
    ¬ IsSafeHorizon ex2Paths ex2State ex2ShortHorizon ∧
    IsFeasibleSchedule ex2Paths ex2State ex2ShortHorizon 10 ex2ShortSchedule ∧
    ¬ IsNotDeadlocked ex2Paths
      (terminalStateOfSchedule ex2Paths ex2State ex2ShortHorizon ex2ShortSchedule) := by
  have hnotdl := exists_schedule_safe_to_safe ex2Paths ex2State_safe
    (isSafeHorizon_remLen ex2Paths ex2State_safe.valid)
  have hunsafe : ¬ IsSafeHorizon ex2Paths ex2State ex2ShortHorizon := fun hsafe ↦
    absurd (hsafe.terminal_cap 3 (by decide)) (by decide)
  have hdead : ¬ IsNotDeadlocked ex2Paths
      (terminalStateOfSchedule ex2Paths ex2State ex2ShortHorizon ex2ShortSchedule) := by
    rintro ⟨M, sol, hsol⟩
    set x' := terminalStateOfSchedule ex2Paths ex2State ex2ShortHorizon ex2ShortSchedule
    have hrem0 : remLen ex2Paths x' 0 = 2 := by
      simp [x', remLen_def, ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.len_def]
    have hrem1 : remLen ex2Paths x' 1 = 4 := by
      simp [x', remLen_def, ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.len_def]
    have hx0 : x'.slot 0 = 0 := by
      have h := (terminalStateOfSchedule_slot_spec ex2ShortSchedule_feasible 0 (by decide)).1
      change x'.slot 0 < 1 at h; omega
    have hx1 : x'.slot 1 = 0 := by
      have h := (terminalStateOfSchedule_slot_spec ex2ShortSchedule_feasible 1 (by decide)).1
      change x'.slot 1 < 1 at h; omega
    have hs03 : sol.zSlot 0 3 0 = true := by
      have h := hsol.init_slot 0 rfl (by decide); rw [hx0] at h
      simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using h
    have hs14 : sol.zSlot 1 4 0 = true := by
      have h := hsol.init_slot 1 rfl (by decide); rw [hx1] at h
      simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using h
    have hs04 : sol.zSlot 0 4 0 = true := by
      simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 0 1 (by omega) (by decide) (by decide)
    have hs13 : sol.zSlot 1 3 0 = true := by
      simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 1 1 (by omega) (by decide) (by decide)
    have hec := hsol.edge_conflicts 0 1 (by decide) 0 (by omega) 0 (by omega) 3
      (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
    rw [ex2_stageTravelTime (fun _ ↦ rfl) _, ex2_stageTravelTime (fun _ ↦ rfl) _] at hec
    have hnil := hsol.node_init_left 0 1 (by decide) rfl (by decide) 1 (by decide) (by omega)
      (by decide) 0 (by decide)
      (by simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using hs03)
      (by simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using hs13)
    have hnir := hsol.node_init_right 0 1 (by decide) rfl (by decide) 1 (by decide) (by omega)
      (by decide) 0 (by decide)
      (by simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using hs04)
      (by simpa [x', ex2State, ex2ShortHorizon, ex2Paths, TrainPaths.nodeAt_eq] using hs14)
    cases hz : sol.zEdge 0 1 3 <;>
      simp only [hz, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
        sub_zero, sub_self] at hec <;> linarith [hnil.2, hnir.2]
  exact ⟨ex2State_safe.valid, hnotdl, ex2ShortSchedule_feasible.horizon_valid, hunsafe,
    ex2ShortSchedule_feasible, hdead⟩

/-- Three-train fleet on `exLineNet`: trains `0` and `1` go `0 → 5`, train `2` goes `5 → 0`. -/
def ex3Paths : TrainPaths (Fin 3) (Fin 6) (Fin 5) exLineNet where
  nodes := fun | 0 => [0, 1, 2, 3, 4, 5] | 1 => [0, 1, 2, 3, 4, 5] | 2 => [5, 4, 3, 2, 1, 0]
  edges := fun | 0 => [0, 1, 2, 3, 4] | 1 => [0, 1, 2, 3, 4] | 2 => [4, 3, 2, 1, 0]
  travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> dsimp only at hk ⊢ <;>
      rcases k with _ | _ | _ | _ | _ | k <;> (try (simp at hk; omega)) <;> decide +revert
  terminal_last i := (by fin_cases i <;> decide); travelTime_pos _ _ := one_pos

/-- Safe initial state for Example 2: all trains at terminals `0` and `5`. -/
def ex3State₀ : SystemState (Fin 3) := ⟨fun _ ↦ 0, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Full safe horizon `f₀ = (5, 5, 5)` from `ex3State₀`. -/
def ex3Horizon₀ : Fin 3 → ℕ := fun _ ↦ 5
/-- Non-regressive intermediate state `x₁`: `0` at siding `2`, `1` at `1`, `2` at `3`. -/
def ex3State₁ : SystemState (Fin 3) :=
  ⟨fun | 0 => 2 | 1 => 1 | 2 => 2, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Safe regressive horizon `f₁ = (0, 4, 3)` at `ex3State₁`: `0` stops at `2`. -/
def ex3Horizon₁ : Fin 3 → ℕ := fun | 0 => 0 | 1 => 4 | 2 => 3

/-- **Example 2 phenomenon**: starting from safe state `ex3State₀` and feasible safe horizon
`ex3Horizon₀`, selecting the safe but regressive horizon `ex3Horizon₁` at `ex3State₁` yields an
infeasible MILP (`¬ IsFeasible`). -/
theorem nonregressive_violation_deadlock_witness :
    IsSafeState ex3Paths ex3State₀ ∧
    IsSafeHorizon ex3Paths ex3State₀ ex3Horizon₀ ∧
    IsFeasible ex3Paths ex3State₀ ex3Horizon₀ ∧
    NonRegressiveState ex3State₀ ex3State₁ ∧
    IsSafeHorizon ex3Paths ex3State₁ ex3Horizon₁ ∧
    ¬ NonRegressiveHorizon ex3State₀ ex3Horizon₀ ex3State₁ ex3Horizon₁ ∧
    ¬ IsFeasible ex3Paths ex3State₁ ex3Horizon₁ := by
  have hsafe₀ : IsSafeState ex3Paths ex3State₀ :=
    ⟨⟨by decide, fun i _ ↦ ⟨rfl, fun hnt ↦ by revert hnt; decide +revert⟩,
      fun _ hi ↦ by simp [ex3State₀] at hi, by decide,
      fun _ _ hi ↦ by simp [ex3State₀] at hi⟩, by decide, by decide⟩
  have hhor₀ : IsSafeHorizon ex3Paths ex3State₀ ex3Horizon₀ :=
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hfeas₀ := exists_schedule_safe_to_safe ex3Paths hsafe₀ hhor₀
  have hhor₁ : IsSafeHorizon ex3Paths ex3State₁ ex3Horizon₁ :=
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hinfeas₁ : ¬ IsFeasible ex3Paths ex3State₁ ex3Horizon₁ := by
    rintro ⟨M, sol, hsol⟩
    have hs02 : sol.zSlot 0 2 0 = true := by
      simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 0 rfl (by decide)
    have hslot2 : ∀ i : Fin 3, 0 < i → ex3Paths.nodeAt i (ex3State₁.posIdx i + 1) = 2 →
        sol.zSlot i 2 1 = true := by
      intro i hi hnd
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · obtain ⟨l, ⟨hl_lt, hl_eq⟩, _⟩ := hsol.slot_unique 1 1 (by decide) (by rw [hnd]; decide)
        have : l < 2 := by simpa [hnd, lineNet6] using hl_lt
        have hl' : sol.zSlot 1 2 l = true := by rwa [hnd] at hl_eq
        rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
        · exfalso
          have h := hsol.node_init_left 0 1 hi rfl (by decide) 1 (by decide) (by decide)
            (by simp [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq]) 0 (by decide)
            (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs02)
            (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hl')
          simp [ex3Horizon₁] at h
        · exact hl'
      · obtain ⟨l, ⟨hl_lt, hl_eq⟩, _⟩ := hsol.slot_unique 2 1 (by decide) (by rw [hnd]; decide)
        have : l < 2 := by simpa [hnd, lineNet6] using hl_lt
        have hl' : sol.zSlot 2 2 l = true := by rwa [hnd] at hl_eq
        rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
        · exfalso
          have h := hsol.node_init_left 0 2 hi rfl (by decide) 1 (by decide) (by decide)
            (by simp [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq]) 0 (by decide)
            (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs02)
            (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hl')
          simp [ex3Horizon₁] at h
        · exact hl'
    have hs12 := hslot2 1 (by decide) (by simp [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq])
    have hs22 := hslot2 2 (by decide) (by simp [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq])
    have hnc := hsol.node_conflicts 1 2 (by decide) 1 (by decide) (by decide) 1 (by decide)
      (by decide) (by decide) (by decide) 1 (by decide)
    have hnode2 : ex3Paths.nodeAt 1 (ex3State₁.posIdx 1 + 1) = 2 := by
      simp [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq]
    rw [hnode2, hs12, hs22] at hnc
    have hs11 : sol.zSlot 1 1 0 = true := by
      simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 1 rfl (by decide)
    have hs23 : sol.zSlot 2 3 0 = true := by
      simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 2 rfl (by decide)
    have hs21 : sol.zSlot 2 1 0 = true := by
      simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 2 2 (by decide) (by decide) (by decide)
    have hs13 : sol.zSlot 1 3 0 = true := by
      simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 1 2 (by decide) (by decide) (by decide)
    cases hzn : sol.zNode 1 2 2
    · simp only [hzn, boolToReal_def, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_zero,
        sub_self] at hnc
      have hec := hsol.edge_conflicts 1 2 (by decide) 0 (by decide) 1 (by decide) 1
        (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
      rw [stageTravelTime_of_edgeFrac_zero ex3Paths ex3State₁ 1 0 rfl (by decide),
          stageTravelTime_of_edgeFrac_zero ex3Paths ex3State₁ 2 1 rfl (by decide)] at hec
      simp only [ex3Paths] at hec
      have hnil := hsol.node_init_left 1 2 (by decide) rfl (by decide) 2 (by decide) (by decide)
        (by decide) 0 (by decide)
        (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs11)
        (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs21)
      cases hze : sol.zEdge 1 2 1 <;>
        simp only [hze, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          sub_zero, sub_self] at hec <;> linarith [hnc.2, hnil.2]
    · simp only [hzn, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hnc
      have hec := hsol.edge_conflicts 1 2 (by decide) 1 (by decide) 0 (by decide) 2
        (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
      rw [stageTravelTime_of_edgeFrac_zero ex3Paths ex3State₁ 1 1 rfl (by decide),
          stageTravelTime_of_edgeFrac_zero ex3Paths ex3State₁ 2 0 rfl (by decide)] at hec
      simp only [ex3Paths] at hec
      have hnir := hsol.node_init_right 1 2 (by decide) rfl (by decide) 2 (by decide) (by decide)
        (by decide) 0 (by decide)
        (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs13)
        (by simpa [ex3State₁, ex3Paths, TrainPaths.nodeAt_eq] using hs23)
      cases hze : sol.zEdge 1 2 2 <;>
        simp only [hze, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          sub_zero, sub_self] at hec <;> linarith [hnc.1, hnir.2]
  exact ⟨hsafe₀, hhor₀, hfeas₀, fun i ↦ by fin_cases i <;> decide, hhor₁,
    fun h ↦ by have h0 := h 0; simp [ex3State₀, ex3Horizon₀, ex3State₁, ex3Horizon₁] at h0,
    hinfeas₁⟩

/-- Intermediate state for Example 3: train `0` at 1-slot node `1`, train `1` at 1-slot node
`4`. -/
def ex2NextState : SystemState (Fin 2) := ⟨fun _ ↦ 1, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Remaining safe full horizon `f₁ = (4, 4)` from `ex2NextState`. -/
def ex2NextHorizon : Fin 2 → ℕ := fun _ ↦ 4

/-- Feasible schedule for `(ex2Paths, ex2NextState, ex2NextHorizon)` using opposite precedence
`zEdge 0 1 2 = false` (`1` traverses `e₂` before `0`, passing at siding `2`). -/
def ex2NextSchedule : Schedule (Fin 2) (Fin 6) (Fin 5) where
  y i k := match i with | 0 => if k = 0 then 0 else (k : ℝ) + 3 | 1 => (k : ℝ)
  zEdge _ _ e := decide (e = 1); zNode _ _ n := decide (n = 1)
  zSlot i n l := decide (l = if i = 1 ∧ n = 2 then 1 else 0)

private lemma ex2NextSchedule_feasible :
    IsFeasibleSchedule ex2Paths ex2NextState ex2NextHorizon 10 ex2NextSchedule := by
  have hhor : IsHorizonFor ex2Paths ex2NextState ex2NextHorizon := fun i ↦ by fin_cases i <;> decide
  refine feasible_unit_slotFn ex2Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hhor (by norm_num) (fun i n ↦ if i = 1 ∧ n = 2 then 1 else 0) (fun _ _ _ ↦ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i k hk ↦ by fin_cases i <;> dsimp [ex2NextHorizon] at hk <;> interval_cases k <;>
      norm_num [ex2NextSchedule])
    (fun i k hk ↦ by
      fin_cases i <;> dsimp [ex2NextHorizon] at hk <;> (have : k < 3 := by omega) <;>
        interval_cases k <;> norm_num [ex2NextSchedule])
    (fun i j hij ki hki kj hkj e hc ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [ex2NextHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        (rw [TrainPaths.edgesConflict_iff] at hc
         simp only [TrainPaths.edgeAt_def, ex2NextState, ex2Paths, lineNet6] at hc
         rcases hc with ⟨rfl, h2, _⟩
         first | (exfalso; revert h2; simp; done) | norm_num [ex2NextSchedule]))
    (fun i j hij ki hki kj hkj hnd hnt hslot ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [ex2NextHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        first
        | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnt; decide +revert)
        | (exfalso; revert hnd; decide +revert)
        | refine ⟨fun h0 _ _ ↦ by first | (exfalso; omega) |
              exact ⟨by decide, by norm_num [ex2NextSchedule]⟩,
            fun h0 _ _ ↦ by first | (exfalso; omega) |
              exact ⟨by decide, by norm_num [ex2NextSchedule]⟩,
            fun h0 _ _ ↦ by exfalso; dsimp [ex2NextHorizon] at h0; omega,
            fun h0 _ _ ↦ by exfalso; dsimp [ex2NextHorizon] at h0; omega,
            fun h0 _ _ _ ↦ by first | (exfalso; omega) |
              exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by norm_num [ex2NextSchedule]⟩⟩)

/-- **Example 3 phenomenon**: without safe horizons, `ex2ShortSchedule` sets
`zEdge 0 1 2 = true`; after moving one step to `ex2NextState` with safe horizon
`ex2NextHorizon`, the MILP remains feasible (`ex2NextSchedule`), yet no feasible schedule
preserves `zEdge 0 1 2`. -/
theorem warmstart_failure_without_safety_witness :
    IsFeasibleSchedule ex2Paths ex2State ex2ShortHorizon 10 ex2ShortSchedule ∧
    ¬ IsSafeHorizon ex2Paths ex2State ex2ShortHorizon ∧
    NonRegressiveState ex2State ex2NextState ∧
    IsSafeHorizon ex2Paths ex2NextState ex2NextHorizon ∧
    IsFeasible ex2Paths ex2NextState ex2NextHorizon ∧
    ∀ M sol₁, IsFeasibleSchedule ex2Paths ex2NextState ex2NextHorizon M sol₁ →
      sol₁.zEdge 0 1 2 ≠ ex2ShortSchedule.zEdge 0 1 2 := by
  have hunsafe : ¬ IsSafeHorizon ex2Paths ex2State ex2ShortHorizon := fun hsafe ↦
    absurd (hsafe.terminal_cap 3 (by decide)) (by decide)
  have hsafe_next : IsSafeHorizon ex2Paths ex2NextState ex2NextHorizon :=
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  refine ⟨ex2ShortSchedule_feasible, hunsafe, fun i ↦ by fin_cases i <;> decide, hsafe_next,
    ⟨10, ex2NextSchedule, ex2NextSchedule_feasible⟩, fun M sol₁ hsol heq ↦ ?_⟩
  have hze2 : sol₁.zEdge 0 1 2 = true := by simpa [ex2ShortSchedule] using heq
  have hec2 := hsol.edge_conflicts 0 1 (by decide) 1 (by decide) 1 (by decide) 2
    (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
  rw [ex2_stageTravelTime (fun _ ↦ rfl) _, ex2_stageTravelTime (fun _ ↦ rfl) _, hze2] at hec2
  have hs14 : sol₁.zSlot 1 4 0 = true := by
    simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 1 rfl (by decide)
  have hs04 : sol₁.zSlot 0 4 0 = true := by
    simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using
      slot_eq_zero_of_cap_one hsol 0 3 (by decide) (by decide) (by decide)
  have hnir4 := hsol.node_init_right 0 1 (by decide) rfl (by decide) 3 (by decide) (by decide)
    (by decide) 0 (by decide) (by simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using hs04)
    (by simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using hs14)
  have hec3 := hsol.edge_conflicts 0 1 (by decide) 2 (by decide) 0 (by decide) 3
    (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
  rw [ex2_stageTravelTime (fun _ ↦ rfl) _, ex2_stageTravelTime (fun _ ↦ rfl) _] at hec3
  have h3_e : sol₁.y 1 0 + 1 ≤ sol₁.y 0 2 := by
    cases hze3 : sol₁.zEdge 0 1 3 <;>
      simp only [hze3, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
        sub_zero, sub_self] at hec3 <;> linarith [hnir4.2, hec3.1, hec3.2]
  have hs03 : sol₁.zSlot 0 3 0 = true := by
    simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using
      slot_eq_zero_of_cap_one hsol 0 2 (by decide) (by decide) (by decide)
  have hs13 : sol₁.zSlot 1 3 0 = true := by
    simpa [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq] using
      slot_eq_zero_of_cap_one hsol 1 1 (by decide) (by decide) (by decide)
  have hnc3 := hsol.node_conflicts 0 1 (by decide) 2 (by decide) (by decide) 1 (by decide)
    (by decide) (by decide) (by decide) 0 (by decide)
  have hnode3 : ex2Paths.nodeAt 0 (ex2NextState.posIdx 0 + 2) = 3 := by
    simp [ex2NextState, ex2Paths, TrainPaths.nodeAt_eq]
  rw [hnode3, hs03, hs13] at hnc3
  cases hzn3 : sol₁.zNode 0 1 3 <;>
    simp only [hzn3, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
      sub_zero, sub_self] at hnc3 hec2 <;> linarith [hec2.1, h3_e]

/-- Six-node single-track network for Example 4: 2-slot passing sidings at `2` and `4`,
1-slot bottlenecks at `1` and `3`, terminals at `0` and `5`. -/
abbrev ex4Net : RailwayNetwork (Fin 6) (Fin 5) :=
  lineNet6 1 2 1 2 Nat.one_pos (by decide) Nat.one_pos (by decide)

/-- Three trains on `ex4Net`: `0` (`3→4→5`), `1` (`1→2→3→4→5`), and `2` (`4→3→2→1→0`). -/
def ex4Paths : TrainPaths (Fin 3) (Fin 6) (Fin 5) ex4Net where
  nodes := fun | 0 => [3, 4, 5] | 1 => [1, 2, 3, 4, 5] | 2 => [4, 3, 2, 1, 0]
  edges := fun | 0 => [3, 4] | 1 => [1, 2, 3, 4] | 2 => [3, 2, 1, 0]; travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> dsimp only at hk ⊢ <;>
      rcases k with _ | _ | _ | _ | k <;> (try (simp at hk; omega)) <;> decide +revert
  terminal_last i := (by fin_cases i <;> decide); travelTime_pos _ _ := one_pos

/-- Initial state for Example 4: `0` at `3`, `1` at `1`, `2` at `4`. -/
def ex4State : SystemState (Fin 3) where
  posIdx _ := 0; atNode _ := true; edgeFrac _ := 0; slot _ := 0

/-- Unsafe horizon `f = (1, 3, 3)` for Example 4 (`0` and `1` both end at `4`, `2` at `1`). -/
def ex4UnsafeHorizon : Fin 3 → ℕ := fun | 0 => 1 | 1 => 3 | 2 => 3

/-- Safe horizon `fSafe = (2, 3, 4)` for Example 4 (`0` at `5`, `1` at `4`, `2` at `0`). -/
def ex4SafeHorizon : Fin 3 → ℕ := fun | 0 => 2 | 1 => 3 | 2 => 4

/-- Subfleet `{1, 2}` paths on `ex4Net`. -/
def ex4SubPaths : TrainPaths {i : Fin 3 // i ≠ 0} (Fin 6) (Fin 5) ex4Net :=
  restrictPaths (· ≠ 0) ex4Paths

/-- Restricted state on `{1, 2}`. -/
def ex4SubState : SystemState {i : Fin 3 // i ≠ 0} := restrictState (· ≠ 0) ex4State

/-- Restricted horizon `(3, 3)` on `{1, 2}`. -/
def ex4SubHorizon : {i : Fin 3 // i ≠ 0} → ℕ := fun i ↦ ex4UnsafeHorizon i.1

/-- Feasible subfleet schedule on `{1, 2}` where `1` precedes `2` on edge `2`. -/
def ex4SubSchedule : Schedule {i : Fin 3 // i ≠ 0} (Fin 6) (Fin 5) where
  y i k := if i.1 = 1 then (k : ℝ) else (k : ℝ) + 3
  zEdge _ _ _ := true; zNode _ _ n := decide (n ≠ 4)
  zSlot i n l := decide (l = if i.1 = 1 ∧ n = 4 then 1 else 0)

/-- Full-fleet schedule for `(ex4Paths, ex4State, ex4UnsafeHorizon)`. -/
def ex4FullSchedule : Schedule (Fin 3) (Fin 6) (Fin 5) where
  y i k := match i with | 0 => 0 | 1 => if k = 0 then 0 else (k : ℝ) + 2 | 2 => (k : ℝ) + 1
  zEdge i j e := match i, j with | 1, 2 => decide (e = 1) | _, _ => true
  zNode i j n := match i, j with
    | 0, 1 => true | 0, 2 => decide (n = 3) | 1, 2 => decide (n = 1) | _, _ => true
  zSlot i n l := decide (l = match i with
    | 0 => if n = 4 then 1 else 0 | 1 => 0 | 2 => if n = 2 then 1 else 0)

/-- Safe-boundary full-fleet schedule compatible with `ex4SubSchedule.zEdge 1 2 2 = true`. -/
def ex4SafeSchedule : Schedule (Fin 3) (Fin 6) (Fin 5) where
  y i k := match i with | 0 => (k : ℝ) | 1 => (k : ℝ) + 2 | 2 => (k : ℝ) + 5
  zEdge _ _ _ := true; zNode _ j n := decide (j < 2 ∨ n ≠ 4)
  zSlot i n l := decide (l = match i with
    | 0 => if n = 4 then 1 else 0 | 1 => if n = 4 then 1 else 0 | 2 => if n = 2 then 1 else 0)

private lemma ex4_stageTravelTime {i : Fin 3} {k : ℕ}
    (hk : ex4State.posIdx i + k < ex4Paths.len i) :
    stageTravelTime ex4Paths ex4State i k hk = 1 := by
  rw [stageTravelTime_of_edgeFrac_zero ex4Paths ex4State i k rfl hk]; rfl

private lemma ex4SubSchedule_feasible :
    IsFeasibleSchedule ex4SubPaths ex4SubState ex4SubHorizon 20 ex4SubSchedule := by
  have hhor : IsHorizonFor ex4SubPaths ex4SubState ex4SubHorizon := fun ⟨i, hi⟩ ↦ by
    fin_cases i; · exact absurd rfl hi
    · simp [remLen_def, ex4SubHorizon, ex4UnsafeHorizon, ex4SubState, restrictState, ex4State,
        ex4SubPaths, restrictPaths, ex4Paths, TrainPaths.len_def]
    · simp [remLen_def, ex4SubHorizon, ex4UnsafeHorizon, ex4SubState, restrictState, ex4State,
        ex4SubPaths, restrictPaths, ex4Paths, TrainPaths.len_def]
  refine feasible_unit_slotFn ex4SubPaths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hhor (by norm_num) (fun i n ↦ if i.1 = 1 ∧ n = 4 then 1 else 0) (fun _ _ _ ↦ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun ⟨i, hi⟩ k hk ↦ by
      fin_cases i
      · exact absurd rfl hi
      · dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hk; interval_cases k <;>
          norm_num [ex4SubSchedule]
      · dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hk; interval_cases k <;>
          norm_num [ex4SubSchedule])
    (fun ⟨i, hi⟩ k hk ↦ by
      fin_cases i
      · exact absurd rfl hi
      · dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hk; have : k < 2 := by omega
        interval_cases k <;> norm_num [ex4SubSchedule]
      · dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hk; have : k < 2 := by omega
        interval_cases k <;> norm_num [ex4SubSchedule])
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ki hki kj hkj _ _ ↦ by
      obtain ⟨rfl, rfl⟩ := sub3_lt hij
      dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hki hkj
      interval_cases ki <;> interval_cases kj <;> norm_num [ex4SubSchedule])
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ki hki kj hkj hnd hnt hslot ↦ by
      obtain ⟨rfl, rfl⟩ := sub3_lt hij
      dsimp [ex4SubHorizon, ex4UnsafeHorizon] at hki hkj
      interval_cases ki <;> interval_cases kj <;>
        first
        | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnd; decide +revert)
        | refine ⟨fun _ _ _ ↦ ⟨by simp [ex4SubHorizon, ex4UnsafeHorizon],
              by norm_num [ex4SubSchedule]⟩,
            fun _ _ _ ↦ by exfalso; omega,
            fun h0 _ _ ↦ by exfalso; simp [ex4SubHorizon, ex4UnsafeHorizon] at h0,
            fun _ _ _ ↦ ⟨by simp [ex4SubSchedule, ex4SubPaths, restrictPaths, ex4Paths,
              ex4State, ex4SubState, restrictState, TrainPaths.nodeAt_eq],
              by dsimp [ex4SubHorizon, ex4UnsafeHorizon, ex4SubSchedule]; norm_num⟩,
            fun _ _ _ _ ↦ ⟨fun _ ↦ by norm_num [ex4SubSchedule], fun h ↦ by
              exfalso; simp [ex4SubSchedule, ex4SubPaths, restrictPaths, ex4Paths, ex4State,
                ex4SubState, restrictState, TrainPaths.nodeAt_eq] at h⟩⟩)

private lemma ex4FullSchedule_feasible :
    IsFeasibleSchedule ex4Paths ex4State ex4UnsafeHorizon 10 ex4FullSchedule := by
  have hhor : IsHorizonFor ex4Paths ex4State ex4UnsafeHorizon := fun i ↦ by fin_cases i <;> decide
  refine feasible_unit_slotFn ex4Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hhor (by norm_num)
    (fun i n ↦ match i with | 0 => if n = 4 then 1 else 0 | 1 => 0 | 2 => if n = 2 then 1 else 0)
    (fun _ _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i k hk ↦ by fin_cases i <;> dsimp [ex4UnsafeHorizon] at hk <;> interval_cases k <;>
      norm_num [ex4FullSchedule])
    (fun i k hk ↦ by
      fin_cases i <;> dsimp [ex4UnsafeHorizon] at hk <;> (have : k < 2 := by omega) <;>
        interval_cases k <;> first | (exfalso; omega) | norm_num [ex4FullSchedule])
    (fun i j hij ki hki kj hkj e hc ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals dsimp [ex4UnsafeHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        (rw [TrainPaths.edgesConflict_iff] at hc
         simp only [TrainPaths.edgeAt_def, ex4State, ex4Paths, lineNet6] at hc
         rcases hc with ⟨rfl, h2, _⟩
         first | (exfalso; revert h2; simp; done) | norm_num [ex4FullSchedule]))
    (fun i j hij ki hki kj hkj hnd _ hslot ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals dsimp [ex4UnsafeHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        first
        | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnd; decide +revert)
        | refine ⟨fun h0 _ _ ↦ by first | (exfalso; omega) |
              exact ⟨by decide, by norm_num [ex4FullSchedule]⟩,
            fun h0 _ _ ↦ by first | (exfalso; omega) |
              exact ⟨by decide, by norm_num [ex4FullSchedule]⟩,
            fun h0 _ _ ↦ by first | (exfalso; dsimp [ex4UnsafeHorizon] at h0; omega) |
              exact ⟨by decide, by norm_num [ex4UnsafeHorizon, ex4FullSchedule]⟩,
            fun h0 _ _ ↦ by first | (exfalso; dsimp [ex4UnsafeHorizon] at h0; omega) |
              exact ⟨by decide, by norm_num [ex4UnsafeHorizon, ex4FullSchedule]⟩,
            fun h0 _ h2 _ ↦ by first | (exfalso; omega) |
              exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by norm_num [ex4FullSchedule]⟩⟩)

private lemma ex4SafeSchedule_feasible :
    IsFeasibleSchedule ex4Paths ex4State ex4SafeHorizon 20 ex4SafeSchedule := by
  have hhor : IsHorizonFor ex4Paths ex4State ex4SafeHorizon := fun i ↦ by fin_cases i <;> decide
  refine feasible_unit_slotFn ex4Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hhor (by norm_num)
    (fun i n ↦ match i with
      | 0 => if n = 4 then 1 else 0 | 1 => if n = 4 then 1 else 0 | 2 => if n = 2 then 1 else 0)
    (fun _ _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i k hk ↦ by fin_cases i <;> dsimp [ex4SafeHorizon] at hk <;> interval_cases k <;>
      norm_num [ex4SafeSchedule])
    (fun i k hk ↦ by
      fin_cases i <;> dsimp [ex4SafeHorizon] at hk <;> (have : k < 3 := by omega) <;>
        interval_cases k <;> first | (exfalso; omega) | norm_num [ex4SafeSchedule])
    (fun i j hij ki hki kj hkj e _ ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals dsimp [ex4SafeHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        exact ⟨fun _ ↦ by norm_num [ex4SafeSchedule], fun h ↦ absurd h (by simp [ex4SafeSchedule])⟩)
    (fun i j hij ki hki kj hkj hnd _ hslot ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals dsimp [ex4SafeHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        first
        | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnd; decide +revert)
        | refine ⟨fun h0 _ _ ↦ by first | (exfalso; omega) |
              exact ⟨by decide, by norm_num [ex4SafeSchedule]⟩,
            fun h0 _ _ ↦ by exfalso; omega,
            fun h0 _ _ ↦ by exfalso; dsimp [ex4SafeHorizon] at h0; omega,
            fun h0 _ _ ↦ by first | (exfalso; dsimp [ex4SafeHorizon] at h0; omega) |
              exact ⟨by decide, by norm_num [ex4SafeHorizon, ex4SafeSchedule]⟩,
            fun h0 _ h2 _ ↦ by first | (exfalso; omega) |
              exact ⟨fun _ ↦ by norm_num [ex4SafeSchedule], fun h ↦ absurd h (by decide)⟩⟩)

/-- **Example 4 phenomenon**: under unsafe horizon `ex4UnsafeHorizon`, freezing subfleet
`{1, 2}`'s feasible edge precedence `ex4SubSchedule.zEdge 1 2 2 = true` renders the full-fleet
MILP infeasible even though `ex4FullSchedule` is feasible; extending to safe horizon
`ex4SafeHorizon` recovers compatibility (`ex4SafeSchedule`). -/
theorem trainwise_unsafe_boundary_failure_witness :
    ¬ IsSafeHorizon ex4Paths ex4State ex4UnsafeHorizon ∧
    IsFeasibleSchedule ex4SubPaths ex4SubState ex4SubHorizon 20 ex4SubSchedule ∧
    IsFeasible ex4Paths ex4State ex4UnsafeHorizon ∧
    (¬ ∃ M sol, IsFeasibleSchedule ex4Paths ex4State ex4UnsafeHorizon M sol ∧
      sol.zEdge 1 2 2 = ex4SubSchedule.zEdge ⟨1, by decide⟩ ⟨2, by decide⟩ 2) ∧
    (IsSafeHorizon ex4Paths ex4State ex4SafeHorizon ∧
      ∃ M sol, IsFeasibleSchedule ex4Paths ex4State ex4SafeHorizon M sol ∧
        sol.zEdge 1 2 2 = ex4SubSchedule.zEdge ⟨1, by decide⟩ ⟨2, by decide⟩ 2) := by
  have hunsafe : ¬ IsSafeHorizon ex4Paths ex4State ex4UnsafeHorizon := fun hsafe ↦
    absurd (hsafe.terminal_cap 4 (by decide)) (by decide)
  have hincompat : ¬ ∃ M sol, IsFeasibleSchedule ex4Paths ex4State ex4UnsafeHorizon M sol ∧
      sol.zEdge 1 2 2 = ex4SubSchedule.zEdge ⟨1, by decide⟩ ⟨2, by decide⟩ 2 := by
    rintro ⟨M, sol, hsol, heq⟩
    have hze122 : sol.zEdge 1 2 2 = true := by simpa [ex4SubSchedule] using heq
    have hec122 := hsol.edge_conflicts 1 2 (by decide) 1 (by decide) 1 (by decide) 2
      (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
    rw [ex4_stageTravelTime, ex4_stageTravelTime, hze122] at hec122
    have h4slot : ∀ (i : Fin 3) (k : ℕ), k ≤ ex4UnsafeHorizon i →
        ex4Paths.nodeAt i (ex4State.posIdx i + k) = 4 →
        sol.zSlot i 4 1 = true ∨ sol.zSlot i 4 0 = true := by
      intro i k hk hnd
      obtain ⟨l, ⟨hl_lt, hl_eq⟩, _⟩ := hsol.slot_unique i k hk (by rw [hnd]; decide)
      have : l < 2 := by simpa [hnd, lineNet6] using hl_lt
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
        [exact Or.inr (by rwa [hnd] at hl_eq); exact Or.inl (by rwa [hnd] at hl_eq)]
    have hs24 : sol.zSlot 2 4 0 = true := by
      simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 2 rfl (by decide)
    have hs03 : sol.zSlot 0 3 0 = true := by
      simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 0 rfl (by decide)
    have hs23 : sol.zSlot 2 3 0 = true := by
      simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 2 1 (by decide) (by decide) (by decide)
    have h02_3 := hsol.node_init_left 0 2 (by decide) rfl (by decide) 1 (by decide) (by decide)
      (by decide) 0 (by decide)
      (by simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using hs03)
      (by simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using hs23)
    have hec023 := hsol.edge_conflicts 0 2 (by decide) 0 (by decide) 0 (by decide) 3
      (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
    rw [ex4_stageTravelTime, ex4_stageTravelTime] at hec023
    have h02_e3 : sol.y 0 0 + 1 ≤ sol.y 2 0 := by
      cases hze023 : sol.zEdge 0 2 3 <;>
        simp only [hze023, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          sub_zero, sub_self] at hec023 <;> linarith [h02_3.2, hec023.1, hec023.2]
    have hs04 : sol.zSlot 0 4 1 = true := by
      rcases h4slot 0 1 (by decide) (by simp [ex4State, ex4Paths, TrainPaths.nodeAt_eq]) with
        h1 | h0
      · exact h1
      · exfalso
        have hntl := hsol.node_term_left 0 2 (by decide) (by decide) (by decide) 0 (by decide)
          (by decide) 0 (by decide)
          (by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using h0)
          (by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using hs24)
        dsimp [ex4UnsafeHorizon] at hntl; linarith [h02_e3, hntl.2]
    have h14_0 : sol.zSlot 1 4 0 = true := by
      rcases h4slot 1 3 (by decide) (by simp [ex4State, ex4Paths, TrainPaths.nodeAt_eq]) with
        h1 | h0
      · exfalso; exact hsol.node_term_both 0 1 (by decide) (by decide) (by decide) 1 (by decide)
          ⟨by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using hs04,
           by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using h1⟩
      · exact h0
    have h12_4 := hsol.node_term_left 1 2 (by decide) (by decide) (by decide) 0 (by decide)
      (by decide) 0 (by decide)
      (by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using h14_0)
      (by simpa [ex4State, ex4UnsafeHorizon, ex4Paths, TrainPaths.nodeAt_eq] using hs24)
    dsimp [ex4UnsafeHorizon] at h12_4
    have hec123 := hsol.edge_conflicts 1 2 (by decide) 2 (by decide) 0 (by decide) 3
      (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
    rw [ex4_stageTravelTime, ex4_stageTravelTime] at hec123
    have h12_e3 : sol.y 2 0 + 1 ≤ sol.y 1 2 := by
      cases hze123 : sol.zEdge 1 2 3 <;>
        simp only [hze123, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
          sub_zero, sub_self] at hec123 <;> linarith [h12_4.2, hec123.1, hec123.2]
    have hs13 : sol.zSlot 1 3 0 = true := by
      simpa [ex4State, ex4Paths, TrainPaths.nodeAt_eq] using
        slot_eq_zero_of_cap_one hsol 1 2 (by decide) (by decide) (by decide)
    have hnc123 := hsol.node_conflicts 1 2 (by decide) 2 (by decide) (by decide) 1 (by decide)
      (by decide) (by decide) (by decide) 0 (by decide)
    have hnode3 : ex4Paths.nodeAt 1 (ex4State.posIdx 1 + 2) = 3 := by
      simp [ex4State, ex4Paths, TrainPaths.nodeAt_eq]
    rw [hnode3, hs13, hs23] at hnc123
    cases hzn123 : sol.zNode 1 2 3 <;>
      simp only [hzn123, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
        sub_zero, sub_self] at hnc123 hec122 <;> linarith [hec122.1, hec122.2, h12_e3]
  exact ⟨hunsafe, ex4SubSchedule_feasible, ⟨10, ex4FullSchedule, ex4FullSchedule_feasible⟩,
    hincompat, ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩,
    20, ex4SafeSchedule, ex4SafeSchedule_feasible, rfl⟩

end Examples1to4

/-! ### 3. Source Discrepancy Counterexamples -/

section SourceErrata

/-- Two-node single-track line network (`0` non-terminal with `s₀` slots, `1` terminal). -/
def errLineNet2 (s₀ : ℕ) (hs₀ : 0 < s₀) : RailwayNetwork (Fin 2) (Fin 1) where
  isDouble _ := false; endpoints _ := (0, 1)
  slotCount := fun | 0 => s₀ | 1 => 1; isTerminal := fun | 0 => false | 1 => true
  slotCount_pos n hnt := by fin_cases n <;> first | assumption | exact absurd hnt (by decide)

/-- Four-node single-track line network (`0, 3` terminals; `1, 2` non-terminals). -/
def errLineNet4 (s₁ s₂ : ℕ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) : RailwayNetwork (Fin 4) (Fin 3) where
  isDouble _ := false; endpoints := fun | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3)
  slotCount := fun | 0 => 1 | 1 => s₁ | 2 => s₂ | 3 => 1
  isTerminal := fun | 0 => true | 1 => false | 2 => false | 3 => true
  slotCount_pos n hnt := by fin_cases n <;> first | exact absurd hnt (by decide) | assumption

/-- Two trains traversing `[0, 1]` on `errLineNet2` with uniform travel time `τ`. -/
def line2TwoPaths (s₀ : ℕ) (hs₀ : 0 < s₀) (τ : ℝ) (hτ : 0 < τ) :
    TrainPaths (Fin 2) (Fin 2) (Fin 1) (errLineNet2 s₀ hs₀) where
  nodes _ := [0, 1]; edges _ := [0]; travelTime _ _ := τ
  nodes_nonempty _ := (by decide); edges_length _ := (by decide)
  nodes_nodup _ := (by decide); edges_nodup _ := (by decide)
  edge_connects _ k hk := (by cases k with | zero => exact Or.inl rfl | succ => simp at hk)
  terminal_last _ := rfl; travelTime_pos _ _ := hτ

/-- Opposing two-train paths on `errLineNet4`: train `0` goes `0 → 3`, train `1` goes `3 → 0`. -/
def line4TwoPaths (s₁ s₂ : ℕ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    TrainPaths (Fin 2) (Fin 4) (Fin 3) (errLineNet4 s₁ s₂ hs₁ hs₂) where
  nodes := fun | 0 => [0, 1, 2, 3] | 1 => [3, 2, 1, 0]
  edges := fun | 0 => [0, 1, 2] | 1 => [2, 1, 0]; travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> rcases k with _ | _ | _ | k <;>
      first | (simp at hk; omega) | simp [errLineNet4]
  terminal_last i := (by fin_cases i <;> rfl); travelTime_pos _ _ := one_pos

private lemma err5Sub_lt {i j : {i : Fin 3 // i ≠ 2}} (hij : i < j) : i.1 = 0 ∧ j.1 = 1 := by
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact ⟨rfl, rfl⟩ |
      (exfalso; simp only [Subtype.mk_lt_mk, Fin.lt_def] at hij; omega)

/-! #### Erratum 1: Insufficient Big-`M` Bound -/

/-- Erratum 1 network (`2` slots at non-terminal `0`, terminal `1`). -/
abbrev err1Net : RailwayNetwork (Fin 2) (Fin 1) := errLineNet2 2 (by decide)
/-- Erratum 1 paths: two trains traversing edge `0` with unit travel time. -/
def err1Paths : TrainPaths (Fin 2) (Fin 2) (Fin 1) err1Net :=
  line2TwoPaths 2 (by decide) 1 one_pos
/-- Erratum 1 state: train `0` at `(0, slot 0)` and train `1` at `(0, slot 1)`. -/
def err1State : SystemState (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ true, fun _ ↦ 0, fun i ↦ i.1⟩

/-- Erratum 1 horizon `f = (1, 1)`. -/
def err1Horizon : Fin 2 → ℕ := fun _ ↦ 1
/-- Erratum 1 schedule with `y 0 0 = 0`, `y 1 0 = 1`, `zEdge 0 1 0 = true`. -/
def err1Schedule : Schedule (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun i _ ↦ (i : ℝ), fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun i _ l ↦ decide (l = i.1)⟩

/-- **Erratum 1 counterexample**: `err1Schedule` is valid and feasible at `M = 2`, yet fails
at the paper's bound `M_paper = max_i y_i[F_i - 1] = 1` because `1 + 1 - 1 > 0`. -/
theorem erratum_bigM_departure_bound_insufficient :
    IsValidState err1Paths err1State ∧
    IsFeasibleSchedule err1Paths err1State err1Horizon 2 err1Schedule ∧
    let M_paper := max (err1Schedule.y 0 (err1Horizon 0 - 1))
      (err1Schedule.y 1 (err1Horizon 1 - 1))
    (∀ i, err1Schedule.y i (err1Horizon i - 1) ≤ M_paper) ∧
    ¬ IsFeasibleSchedule err1Paths err1State err1Horizon M_paper err1Schedule := by
  have hvalid : IsValidState err1Paths err1State :=
    ⟨by decide, fun i _ ↦ ⟨rfl, fun _ ↦ by fin_cases i <;> decide⟩,
     fun _ hi ↦ by simp [err1State] at hi,
     fun i j hij _ _ _ _ ↦ by fin_cases i <;> fin_cases j <;> simp [err1State] at hij ⊢,
     fun _ _ hi ↦ by simp [err1State] at hi⟩
  have hfeas : IsFeasibleSchedule err1Paths err1State err1Horizon 2 err1Schedule := by
    refine feasible_unit_slotFn err1Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ by fin_cases i <;> decide) (by norm_num) (fun i _ ↦ i.1) (fun _ _ _ ↦ rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i k hk ↦ by fin_cases i <;> dsimp [err1Horizon] at hk <;> interval_cases k <;>
        norm_num [err1Schedule])
      (fun _ k hk ↦ by dsimp [err1Horizon] at hk; omega)
      (fun i j hij ki hki kj hkj _ _ ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        dsimp [err1Horizon] at hki hkj; interval_cases ki; interval_cases kj
        norm_num [err1Schedule])
      (fun i j hij ki hki kj hkj _ _ hslot ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        dsimp [err1Horizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          (exfalso; revert hslot; decide +revert))
  refine ⟨hvalid, hfeas, fun i ↦ by fin_cases i <;> norm_num [err1Schedule, err1Horizon],
    fun hbad ↦ ?_⟩
  have hec := hbad.edge_conflicts 0 1 (by decide) 0 (by decide) 0 (by decide) 0
    (by rw [TrainPaths.edgesConflict_iff, TrainPaths.edgeAt_def, TrainPaths.edgeAt_def]
        simp [err1State, err1Paths, line2TwoPaths, errLineNet2])
  rw [stageTravelTime_of_edgeFrac_zero err1Paths err1State 1 0 rfl (by decide)] at hec
  simp [err1Schedule, err1Horizon, err1Paths, line2TwoPaths, boolToReal_def] at hec; linarith

/-! #### Erratum 2: Unreduced Travel Time in Edge-Conflict Disjunction -/

/-- Erratum 2 network (`1` slot at `0`, terminal `1`). -/
abbrev err2EdgeNet : RailwayNetwork (Fin 2) (Fin 1) := errLineNet2 1 Nat.one_pos
/-- Erratum 2 paths: two trains traversing edge `0` with full travel time `τ = 2`. -/
def err2EdgePaths : TrainPaths (Fin 2) (Fin 2) (Fin 1) err2EdgeNet :=
  line2TwoPaths 1 Nat.one_pos 2 (by norm_num)
/-- Erratum 2 state: train `0` midway along edge `0` (`edgeFrac = 1/2`), train `1` at `0`. -/
noncomputable def err2EdgeState : SystemState (Fin 2) :=
  ⟨fun _ ↦ 0, fun i ↦ decide (i = 1), fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0, fun _ ↦ 0⟩
/-- Erratum 2 horizon `f = (1, 1)`. -/
def err2EdgeHorizon : Fin 2 → ℕ := fun _ ↦ 1
/-- Erratum 2 schedule with `y 0 0 = 0`, `y 1 0 = 1` (optimal completion time `1`). -/
def err2EdgeSchedule : Schedule (Fin 2) (Fin 2) (Fin 1) :=
  ⟨fun i _ ↦ (i : ℝ), fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun _ _ l ↦ decide (l = 0)⟩

/-- **Erratum 2 counterexample**: `err2EdgeSchedule` is feasible (`totalCompletionTime = 1`)
using reduced time `τ * (1 - w_0) = 1`, whereas the unreduced paper constraint forces
`totalCompletionTime ≥ 2`. -/
theorem erratum_edge_conflict_unreduced_time :
    IsValidState err2EdgePaths err2EdgeState ∧
    IsFeasibleSchedule err2EdgePaths err2EdgeState err2EdgeHorizon 10 err2EdgeSchedule ∧
    totalCompletionTime err2EdgeHorizon err2EdgeSchedule = 1 ∧
    (∀ M sol, IsFeasibleSchedule err2EdgePaths err2EdgeState err2EdgeHorizon M sol →
      sol.y 0 0 + err2EdgePaths.travelTime 0 0 - M * (1 - boolToReal (sol.zEdge 0 1 0)) ≤
        sol.y 1 0 →
      2 ≤ totalCompletionTime err2EdgeHorizon sol) := by
  have hvalid : IsValidState err2EdgePaths err2EdgeState :=
    ⟨by decide,
     fun i hi ↦ by
       fin_cases i
       · simp [err2EdgeState] at hi
       · exact ⟨rfl, fun _ ↦ by decide⟩,
     fun i _ ↦ by fin_cases i <;> exact ⟨by decide, by norm_num [err2EdgeState]⟩,
     fun i j hij hi hj ↦ by fin_cases i <;> fin_cases j <;> simp [err2EdgeState] at hij hi hj,
     fun i j hij hi hj ↦ by fin_cases i <;> fin_cases j <;> simp [err2EdgeState] at hij hi hj⟩
  have hfeas :
      IsFeasibleSchedule err2EdgePaths err2EdgeState err2EdgeHorizon 10 err2EdgeSchedule := by
    refine isFeasibleSchedule_of_bigM_bound (fun i ↦ by fin_cases i <;> decide)
      (fun i _ _ ↦ by fin_cases i <;> dsimp [err2EdgeSchedule] <;> positivity)
      (fun i hi _ ↦ by fin_cases i <;> simp [err2EdgeState, err2EdgeSchedule] at hi ⊢)
      (fun _ k hk ↦ by dsimp [err2EdgeHorizon] at hk; omega)
      (fun i j hij ki hki kj hkj _ _ ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        dsimp [err2EdgeHorizon] at hki hkj; interval_cases ki; interval_cases kj
        rw [stageTravelTime_zero,
          stageTravelTime_of_edgeFrac_zero err2EdgePaths err2EdgeState _ 0 rfl (by decide)]
        simp [err2EdgeState, err2EdgePaths, line2TwoPaths, err2EdgeSchedule]; norm_num)
      (fun i j hij _ _ _ _ _ ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact fun _ ↦ rfl)
      (fun i j hij hj ↦ by fin_cases i <;> fin_cases j <;> simp [err2EdgeState] at hij hj)
      (fun i k hk hnt ↦ by
        fin_cases i <;> dsimp [err2EdgeHorizon] at hk <;> interval_cases k <;>
          (try (exfalso; revert hnt; decide +revert)) <;>
          (apply slot_unique_of_eq _ 0 (by decide +revert)
           simp [err2EdgeState, err2EdgePaths, line2TwoPaths, TrainPaths.nodeAt_eq,
             err2EdgeSchedule]))
      (fun i hi _ ↦ by fin_cases i <;> simp [err2EdgeState, err2EdgePaths, line2TwoPaths,
        TrainPaths.nodeAt_eq, err2EdgeSchedule] at hi ⊢)
      (fun i j hij hi ↦ by fin_cases i <;> fin_cases j <;> simp [err2EdgeState] at hij hi)
      (fun i j hij _ _ ki hki0 hki hnode ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        rcases ki with _ | _ | ki
        · omega
        · simp [err2EdgeState, err2EdgePaths, line2TwoPaths, TrainPaths.nodeAt_eq] at hnode
        · dsimp [err2EdgeHorizon] at hki; omega)
      (fun _ _ _ _ _ hki _ _ _ _ _ _ _ ↦ by dsimp [err2EdgeHorizon] at hki; omega) (by norm_num)
      (fun _ _ _ _ _ _ _ hkj _ _ _ _ ↦ by dsimp [err2EdgeHorizon] at hkj; omega)
      (fun _ _ _ _ _ _ _ hki _ _ _ _ ↦ by dsimp [err2EdgeHorizon] at hki; omega)
      (fun i _ _ _ hnt _ _ _ _ _ _ _ ↦ by
        exfalso; fin_cases i <;>
          (rw [show err2EdgeState.posIdx _ + err2EdgeHorizon _ = 1 from rfl] at hnt
           rw [TrainPaths.nodeAt_eq] at hnt
           · simp [err2EdgePaths, line2TwoPaths, errLineNet2] at hnt
           · simp [err2EdgePaths, line2TwoPaths]))
      (fun _ j _ _ hnt _ _ _ _ _ _ _ ↦ by
        exfalso; fin_cases j <;>
          (rw [show err2EdgeState.posIdx _ + err2EdgeHorizon _ = 1 from rfl] at hnt
           rw [TrainPaths.nodeAt_eq] at hnt
           · simp [err2EdgePaths, line2TwoPaths, errLineNet2] at hnt
           · simp [err2EdgePaths, line2TwoPaths]))
      (fun i _ _ _ hnt _ _ _ ↦ by
        exfalso; fin_cases i <;>
          (rw [show err2EdgeState.posIdx _ + err2EdgeHorizon _ = 1 from rfl] at hnt
           rw [TrainPaths.nodeAt_eq] at hnt
           · simp [err2EdgePaths, line2TwoPaths, errLineNet2] at hnt
           · simp [err2EdgePaths, line2TwoPaths]))
  refine ⟨hvalid, hfeas,
    by simp [totalCompletionTime_def, Fin.sum_univ_two, err2EdgeHorizon, err2EdgeSchedule],
    fun M sol hsol hunred ↦ ?_⟩
  have hy00 : sol.y 0 0 = 0 := hsol.init_y0 0 rfl (by decide)
  have hz : sol.zEdge 0 1 0 = true := hsol.init_edge_left 0 1 (by decide) rfl (by decide) 0
    (by decide) 0
    (by rw [TrainPaths.edgesConflict_iff, TrainPaths.edgeAt_def, TrainPaths.edgeAt_def]
        simp [err2EdgeState, err2EdgePaths, line2TwoPaths, errLineNet2])
  rw [hy00, hz] at hunred
  simp only [err2EdgePaths, line2TwoPaths, boolToReal_def, ↓reduceIte, sub_self, mul_zero,
    sub_zero, zero_add] at hunred
  have hy01 : 0 ≤ sol.y 0 0 := hsol.y_nonneg 0 0 (by decide)
  simp [totalCompletionTime_def, Fin.sum_univ_two, err2EdgeHorizon]; linarith

/-! #### Erratum 3: Missing Horizon-Terminal Slot Constraints -/

/-- Erratum 3 network (`1` slot at intermediate nodes `1` and `2`, terminals `0` and `3`). -/
abbrev err3Net : RailwayNetwork (Fin 4) (Fin 3) := errLineNet4 1 1 Nat.one_pos Nat.one_pos
/-- Erratum 3 paths: `0` traverses `0 → 3`, `1` traverses `3 → 0`. -/
def err3Paths : TrainPaths (Fin 2) (Fin 4) (Fin 3) err3Net :=
  line4TwoPaths 1 1 Nat.one_pos Nat.one_pos
/-- Erratum 3 state: trains at terminals `0` and `3`. -/
def err3State : SystemState (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Erratum 3 horizon `f = (2, 1)`: both trains terminate their horizon at 1-slot node `2`. -/
def err3Horizon : Fin 2 → ℕ := fun | 0 => 2 | 1 => 1
/-- Erratum 3 schedule assigning both trains to slot `0` at node `2`. -/
def err3BadSchedule : Schedule (Fin 2) (Fin 4) (Fin 3) :=
  ⟨fun _ k ↦ (k : ℝ), fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun _ _ l ↦ decide (l = 0)⟩

/-- **Erratum 3 counterexample**: `err3BadSchedule` satisfies all interior timing, edge, and
slot-uniqueness constraints, yet `terminalStateOfSchedule` is invalid (slot collision at `2`),
and repaired `IsFeasibleSchedule` rejects it via `node_term_both`. -/
theorem erratum_node_terminal_slot_collision :
    IsValidState err3Paths err3State ∧ IsHorizonFor err3Paths err3State err3Horizon ∧
    (∀ i k, k < err3Horizon i → 0 ≤ err3BadSchedule.y i k) ∧
    (∀ i k (hk : k + 1 < err3Horizon i),
      have hlt : err3State.posIdx i + k < err3Paths.len i := by
        fin_cases i <;> dsimp [err3Horizon] at hk <;>
          (simp [err3State, err3Paths, line4TwoPaths, TrainPaths.len_def]; omega)
      err3BadSchedule.y i k + stageTravelTime err3Paths err3State i k hlt ≤
        err3BadSchedule.y i (k + 1)) ∧
    (∀ i j, i < j → ∀ ki (hki : ki < err3Horizon i) kj (hkj : kj < err3Horizon j) e,
      have hki' : err3State.posIdx i + ki < err3Paths.len i := by
        fin_cases i <;> dsimp [err3Horizon] at hki <;>
          (simp [err3State, err3Paths, line4TwoPaths, TrainPaths.len_def]; omega)
      have hkj' : err3State.posIdx j + kj < err3Paths.len j := by
        fin_cases j <;> dsimp [err3Horizon] at hkj <;>
          (simp [err3State, err3Paths, line4TwoPaths, TrainPaths.len_def]; omega)
      err3Paths.edgesConflict i (err3State.posIdx i + ki) hki'
        j (err3State.posIdx j + kj) hkj' e → False) ∧
    (∀ i k, k ≤ err3Horizon i → let n := err3Paths.nodeAt i (err3State.posIdx i + k)
      err3Net.isTerminal n = false →
      ∃! l, l < err3Net.slotCount n ∧ err3BadSchedule.zSlot i n l = true) ∧
    (∀ i j, i < j → ∀ ki, 0 < ki → ki < err3Horizon i →
      ∀ kj, 0 < kj → kj < err3Horizon j → False) ∧
    ¬ IsValidState err3Paths
      (terminalStateOfSchedule err3Paths err3State err3Horizon err3BadSchedule) ∧
    ¬ ∃ M, IsFeasibleSchedule err3Paths err3State err3Horizon M err3BadSchedule := by
  refine ⟨⟨by decide, fun i _ ↦ ⟨rfl, fun _ ↦ by fin_cases i <;> decide⟩,
      fun _ hi ↦ by simp [err3State] at hi,
      fun i j hij _ _ h _ ↦ by fin_cases i <;> fin_cases j <;>
        simp [err3State, err3Paths, line4TwoPaths, TrainPaths.nodeAt_eq] at hij h ⊢,
      fun _ _ hi ↦ by simp [err3State] at hi⟩,
    fun i ↦ by fin_cases i <;> decide,
    fun _ _ _ ↦ by dsimp [err3BadSchedule]; positivity,
    fun i k hk ↦ by
      rcases i with ⟨_ | _ | i, hi⟩
      · rcases k with _ | k
        · dsimp only; rw [stageTravelTime_of_edgeFrac_zero err3Paths err3State ⟨0, hi⟩ 0 rfl]
          simp [err3Paths, line4TwoPaths, err3BadSchedule]
        · simp [err3Horizon] at hk; omega
      · simp [err3Horizon] at hk
      · omega,
    fun i j hij ki hki kj hkj e hc ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [err3Horizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
        (rw [TrainPaths.edgesConflict_iff, TrainPaths.edgeAt_def, TrainPaths.edgeAt_def] at hc
         simp only [err3State, err3Paths, line4TwoPaths, errLineNet4] at hc
         rcases hc with ⟨h1, h2, _⟩; simp at h1 h2
         exact absurd (h1.trans h2.symm) (by decide)),
    fun i k hk hnt ↦ by
      fin_cases i <;> dsimp [err3Horizon] at hk <;> interval_cases k <;>
        (try (exfalso; revert hnt; decide +revert)) <;>
        (apply slot_unique_of_eq _ 0 (by decide +revert); simp [err3BadSchedule]),
    fun i j hij ki _ hki kj _ hkj ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      dsimp [err3Horizon] at hki hkj; omega,
    fun hv ↦ ?_,
    fun ⟨M, hsol⟩ ↦ hsol.node_term_both 0 1 (by decide) (by decide) (by decide) 0 (by decide)
      ⟨rfl, rfl⟩⟩
  set x' := terminalStateOfSchedule err3Paths err3State err3Horizon err3BadSchedule
  have hcn0 : x'.currentNode err3Paths 0 = 2 := by
    rw [terminalStateOfSchedule_currentNode, show err3State.posIdx 0 + err3Horizon 0 = 2 from rfl,
      err3Paths.nodeAt_eq (by decide)]
    rfl
  have hcn1 : x'.currentNode err3Paths 1 = 2 := by
    rw [terminalStateOfSchedule_currentNode, show err3State.posIdx 1 + err3Horizon 1 = 1 from rfl,
      err3Paths.nodeAt_eq (by decide)]
    rfl
  have hs0 : x'.slot 0 < 1 := by
    have h := (hv.atNode_spec 0 rfl).2 (by rw [hcn0]; decide)
    rw [hcn0] at h; exact h
  have hs1 : x'.slot 1 < 1 := by
    have h := (hv.atNode_spec 1 rfl).2 (by rw [hcn1]; decide)
    rw [hcn1] at h; exact h
  exact absurd (by omega : x'.slot 0 = x'.slot 1)
    (hv.slots_disjoint 0 1 (by decide) rfl rfl (hcn0.trans hcn1.symm) (by rw [hcn0]; decide))

/-! #### Erratum 4: Trainwise Partitioning Collision at Safe Horizon Terminals -/

/-- Erratum 4 network (`3` slots at node `1`, `1` slot at `2`, terminals `0` and `3`). -/
abbrev err4PartNet : RailwayNetwork (Fin 4) (Fin 3) := errLineNet4 3 1 (by decide) Nat.one_pos

/-- Erratum 4 paths (`0 → 3` and `3 → 0`), state, and safe horizon `(1, 2)` ending at `1`. -/
def err4PartPaths : TrainPaths (Fin 2) (Fin 4) (Fin 3) err4PartNet :=
  line4TwoPaths 3 1 (by decide) Nat.one_pos
/-- Erratum 4 state: trains at terminals `0` and `3`. -/
def err4PartState : SystemState (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Erratum 4 safe horizon `f = (1, 2)`: both trains terminate at 3-slot node `1`. -/
def err4PartHorizon : Fin 2 → ℕ := fun | 0 => 1 | 1 => 2
/-- Singleton subfleet `{0}` paths, state, and horizon. -/
def err4PartPaths₀ : TrainPaths {i : Fin 2 // i = 0} (Fin 4) (Fin 3) err4PartNet :=
  restrictPaths (· = 0) err4PartPaths
/-- Singleton subfleet `{0}` state. -/
def err4PartState₀ : SystemState {i : Fin 2 // i = 0} := restrictState (· = 0) err4PartState
/-- Singleton subfleet `{0}` horizon. -/
def err4PartHorizon₀ : {i : Fin 2 // i = 0} → ℕ := fun i ↦ err4PartHorizon i.1
/-- Singleton schedule for `{0}` selecting slot `0` at node `1`. -/
def err4PartSched0 : Schedule {i : Fin 2 // i = 0} (Fin 4) (Fin 3) :=
  ⟨fun _ _ ↦ 0, fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun _ _ l ↦ decide (l = 0)⟩
/-- Singleton subfleet `{1}` paths, state, and horizon. -/
def err4PartPaths₁ : TrainPaths {i : Fin 2 // i = 1} (Fin 4) (Fin 3) err4PartNet :=
  restrictPaths (· = 1) err4PartPaths
/-- Singleton subfleet `{1}` state. -/
def err4PartState₁ : SystemState {i : Fin 2 // i = 1} := restrictState (· = 1) err4PartState
/-- Singleton subfleet `{1}` horizon. -/
def err4PartHorizon₁ : {i : Fin 2 // i = 1} → ℕ := fun i ↦ err4PartHorizon i.1
/-- Singleton schedule for `{1}` also selecting slot `0` at node `1`. -/
def err4PartSched1 : Schedule {i : Fin 2 // i = 1} (Fin 4) (Fin 3) :=
  ⟨fun _ k ↦ (k : ℝ), fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun _ _ l ↦ decide (l = 0)⟩

/-- Full-fleet compatible schedule assigning `0` to slot `0` and `1` to slot `1` at `1`. -/
def err4PartFullSched : Schedule (Fin 2) (Fin 4) (Fin 3) where
  y i k := if i = 0 then 0 else (k : ℝ)
  zEdge _ _ _ := true; zNode _ _ _ := true
  zSlot i n l := decide (l = if i = 1 ∧ n = 1 then 1 else 0)

/-- **Erratum 4 counterexample**: although `err4PartState` and `err4PartHorizon` are safe and the
full fleet is feasible, both singleton subproblems independently accept slot `0` at node `1`,
whose simultaneous freezing violates `node_term_both`. -/
theorem erratum_trainwise_partition_slot_collision :
    IsSafeState err4PartPaths err4PartState ∧
    IsSafeHorizon err4PartPaths err4PartState err4PartHorizon ∧
    IsFeasibleSchedule err4PartPaths₀ err4PartState₀ err4PartHorizon₀ 10 err4PartSched0 ∧
    IsFeasibleSchedule err4PartPaths₁ err4PartState₁ err4PartHorizon₁ 10 err4PartSched1 ∧
    IsFeasible err4PartPaths err4PartState err4PartHorizon ∧
    ¬ ∃ M sol, IsFeasibleSchedule err4PartPaths err4PartState err4PartHorizon M sol ∧
      sol.zSlot 0 1 0 = err4PartSched0.zSlot ⟨0, rfl⟩ 1 0 ∧
      sol.zSlot 1 1 0 = err4PartSched1.zSlot ⟨1, rfl⟩ 1 0 := by
  have hsafe : IsSafeState err4PartPaths err4PartState :=
    ⟨⟨by decide, fun i _ ↦ ⟨rfl, fun _ ↦ by fin_cases i <;> decide⟩,
      fun _ hi ↦ by simp [err4PartState] at hi, by decide,
      fun _ _ hi ↦ by simp [err4PartState] at hi⟩, by decide, by decide⟩
  have hhor : IsSafeHorizon err4PartPaths err4PartState err4PartHorizon :=
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hhor0 : IsHorizonFor err4PartPaths₀ err4PartState₀ err4PartHorizon₀ := fun ⟨_, hi⟩ ↦ by
    subst hi; simp [remLen_def, err4PartHorizon₀, err4PartHorizon, err4PartState₀, restrictState,
      err4PartState, err4PartPaths₀, restrictPaths, err4PartPaths, line4TwoPaths,
      TrainPaths.len_def]
  have h0 :
      IsFeasibleSchedule err4PartPaths₀ err4PartState₀ err4PartHorizon₀ 10 err4PartSched0 := by
    refine feasible_unit_slotFn err4PartPaths₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor0 (by norm_num) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ _ ↦ by dsimp [err4PartSched0]; norm_num)
      (fun ⟨_, hi⟩ k hk ↦ by subst hi; simp [err4PartHorizon₀, err4PartHorizon] at hk)
      (fun ⟨_, ha⟩ ⟨_, hb⟩ h ↦ by exfalso; subst ha hb; exact lt_irrefl _ h)
      (fun ⟨_, ha⟩ ⟨_, hb⟩ h ↦ by exfalso; subst ha hb; exact lt_irrefl _ h)
  have hhor1 : IsHorizonFor err4PartPaths₁ err4PartState₁ err4PartHorizon₁ := fun ⟨_, hi⟩ ↦ by
    subst hi; simp [remLen_def, err4PartHorizon₁, err4PartHorizon, err4PartState₁, restrictState,
      err4PartState, err4PartPaths₁, restrictPaths, err4PartPaths, line4TwoPaths,
      TrainPaths.len_def]
  have h1 :
      IsFeasibleSchedule err4PartPaths₁ err4PartState₁ err4PartHorizon₁ 10 err4PartSched1 := by
    refine feasible_unit_slotFn err4PartPaths₁ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor1 (by norm_num) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun ⟨_, hi⟩ k hk ↦ by
        subst hi; dsimp [err4PartHorizon₁, err4PartHorizon] at hk
        interval_cases k <;> norm_num [err4PartSched1])
      (fun _ k _ ↦ by dsimp [err4PartSched1]; push_cast; rfl)
      (fun ⟨_, ha⟩ ⟨_, hb⟩ h ↦ by exfalso; subst ha hb; exact lt_irrefl _ h)
      (fun ⟨_, ha⟩ ⟨_, hb⟩ h ↦ by exfalso; subst ha hb; exact lt_irrefl _ h)
  have hfull :
      IsFeasibleSchedule err4PartPaths err4PartState err4PartHorizon 10 err4PartFullSched := by
    refine feasible_unit_slotFn err4PartPaths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor.horizon_valid (by norm_num) (fun i n ↦ if i = 1 ∧ n = 1 then 1 else 0)
      (fun _ _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i k hk ↦ by fin_cases i <;> dsimp [err4PartHorizon] at hk <;> interval_cases k <;>
        norm_num [err4PartFullSched])
      (fun i k hk ↦ by
        fin_cases i
        · simp [err4PartHorizon] at hk
        · simp [err4PartHorizon] at hk; simp [err4PartFullSched])
      (fun i j hij ki hki kj hkj e hc ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        dsimp [err4PartHorizon] at hki hkj
        (interval_cases ki; interval_cases kj) <;>
          (exfalso
           rw [TrainPaths.edgesConflict_iff, TrainPaths.edgeAt_def, TrainPaths.edgeAt_def] at hc
           simp only [err4PartState, err4PartPaths, line4TwoPaths, errLineNet4] at hc
           rcases hc with ⟨h1, h2, _⟩; simp at h1 h2
           exact absurd (h1.trans h2.symm) (by decide)))
      (fun i j hij ki hki kj hkj _ hnt hslot ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        dsimp [err4PartHorizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          first | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnt; decide +revert))
  refine ⟨hsafe, hhor, h0, h1, ⟨10, err4PartFullSched, hfull⟩, ?_⟩
  rintro ⟨M, sol, hsol, hs0, hs1⟩
  exact hsol.node_term_both 0 1 (by decide) (by decide) (by decide) 0 (by decide)
    ⟨by simpa [err4PartState, err4PartHorizon, err4PartPaths, line4TwoPaths, TrainPaths.nodeAt_eq,
      err4PartSched0] using hs0,
     by simpa [err4PartState, err4PartHorizon, err4PartPaths, line4TwoPaths, TrainPaths.nodeAt_eq,
      err4PartSched1] using hs1⟩

/-! #### Erratum 5: Infeasible Incremental Trainwise Step Even Under Safe Horizons -/

/-- Erratum 5 network (`2` slots at nodes `1` and `2`, terminals `0` and `3`). -/
abbrev err5Net : RailwayNetwork (Fin 4) (Fin 3) := errLineNet4 2 2 (by decide) (by decide)

/-- Erratum 5 paths: trains `0, 1` traverse `0 → 3`, train `2` starts at `2` heading `2 → 0`. -/
def err5Paths : TrainPaths (Fin 3) (Fin 4) (Fin 3) err5Net where
  nodes := fun | 0 => [0, 1, 2, 3] | 1 => [0, 1, 2, 3] | 2 => [2, 1, 0]
  edges := fun | 0 => [0, 1, 2] | 1 => [0, 1, 2] | 2 => [1, 0]; travelTime _ _ := 1
  nodes_nonempty i := (by fin_cases i <;> decide); edges_length i := (by fin_cases i <;> decide)
  nodes_nodup i := (by fin_cases i <;> decide); edges_nodup i := (by fin_cases i <;> decide)
  edge_connects i k hk := by
    fin_cases i <;> dsimp only at hk ⊢ <;>
      rcases k with _ | _ | _ | k <;> (try (simp at hk; omega)) <;> decide +revert
  terminal_last i := (by fin_cases i <;> decide); travelTime_pos _ _ := one_pos

/-- Erratum 5 safe initial state (`0, 1` at `0`, `2` at `2`) and horizon `(2, 3, 1)`. -/
def err5State : SystemState (Fin 3) := ⟨fun _ ↦ 0, fun _ ↦ true, fun _ ↦ 0, fun _ ↦ 0⟩
/-- Erratum 5 safe horizon `f = (2, 3, 1)` (`0` ends at `2`, `1` at `3`, `2` at `1`). -/
def err5Horizon : Fin 3 → ℕ := fun | 0 => 2 | 1 => 3 | 2 => 1
/-- Subfleet `{0, 1}` paths, state, and horizon for Erratum 5. -/
def err5SubPaths : TrainPaths {i : Fin 3 // i ≠ 2} (Fin 4) (Fin 3) err5Net :=
  restrictPaths (· ≠ 2) err5Paths
/-- Subfleet `{0, 1}` state. -/
def err5SubState : SystemState {i : Fin 3 // i ≠ 2} := restrictState (· ≠ 2) err5State
/-- Subfleet `{0, 1}` horizon. -/
def err5SubHorizon : {i : Fin 3 // i ≠ 2} → ℕ := fun i ↦ err5Horizon i.1
/-- Feasible subfleet schedule on `{0, 1}` routing `0` via slot `0` and `1` via slot `1`. -/
def err5SubSchedule : Schedule {i : Fin 3 // i ≠ 2} (Fin 4) (Fin 3) :=
  ⟨fun i k ↦ if i.1 = 0 then (k : ℝ) else (k : ℝ) + 2,
   fun _ _ _ ↦ true, fun _ _ _ ↦ true, fun i _ l ↦ decide (l = i.1)⟩

/-- Full-fleet schedule where `2` clears before `0` and `1` (using `zSlot 0 2 1 = true`). -/
def err5FullSchedule : Schedule (Fin 3) (Fin 4) (Fin 3) where
  y i k := match i with | 0 => (k : ℝ) + 1 | 1 => (k : ℝ) + 3 | 2 => 0
  zEdge i j _ := decide (j < i ∨ (i = 0 ∧ j = 1))
  zNode i j _ := decide (j < i ∨ (i = 0 ∧ j = 1))
  zSlot i n l := decide (l = match i with
    | 0 => if n = 2 then 1 else 0 | 1 => 0 | 2 => if n = 1 then 1 else 0)

/-- **Erratum 5 counterexample**: `err5State` and `err5Horizon` are both safe, `err5SubSchedule`
is feasible on `{0, 1}`, and the full fleet is feasible (`err5FullSchedule`), yet freezing all
binary decisions of `err5SubSchedule` makes the full-fleet MILP infeasible. -/
theorem erratum_trainwise_incremental_infeasible :
    IsSafeState err5Paths err5State ∧
    IsSafeHorizon err5Paths err5State err5Horizon ∧
    IsFeasibleSchedule err5SubPaths err5SubState err5SubHorizon 10 err5SubSchedule ∧
    IsFeasible err5Paths err5State err5Horizon ∧
    ¬ ∃ M sol, IsFeasibleSchedule err5Paths err5State err5Horizon M sol ∧
      (∀ (i j : {i : Fin 3 // i ≠ 2}) e,
        sol.zEdge i.1 j.1 e = err5SubSchedule.zEdge i j e) ∧
      (∀ (i j : {i : Fin 3 // i ≠ 2}) n,
        sol.zNode i.1 j.1 n = err5SubSchedule.zNode i j n) ∧
      (∀ (i : {i : Fin 3 // i ≠ 2}) n l,
        sol.zSlot i.1 n l = err5SubSchedule.zSlot i n l) := by
  have hsafe : IsSafeState err5Paths err5State :=
    ⟨⟨by decide, fun i _ ↦ ⟨rfl, fun _ ↦ by fin_cases i <;> decide⟩,
      fun _ hi ↦ by simp [err5State] at hi,
      fun i j hij _ _ hnode hnt ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
          (exfalso; revert hnt; decide +revert) | (exfalso; revert hnode; decide +revert),
      fun _ _ hi ↦ by simp [err5State] at hi⟩,
     fun _ ↦ rfl,
     fun n hnt ↦ by
       fin_cases n <;> try exact absurd hnt (by decide)
       · exact ⟨0, by decide, fun i hi ↦ by fin_cases i <;>
           simp [err5State, err5Paths, TrainPaths.nodeAt_eq] at hi⟩
       · exact ⟨1, by decide, fun _ ↦ by simp [err5State]⟩⟩
  have hhor : IsSafeHorizon err5Paths err5State err5Horizon :=
    ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hhor_sub : IsHorizonFor err5SubPaths err5SubState err5SubHorizon := fun ⟨i, hi⟩ ↦ by
    fin_cases i <;> first | exact absurd rfl hi |
      simp [remLen_def, err5SubHorizon, err5Horizon, err5SubState, restrictState, err5State,
        err5SubPaths, restrictPaths, err5Paths, TrainPaths.len_def]
  have hsub : IsFeasibleSchedule err5SubPaths err5SubState err5SubHorizon 10 err5SubSchedule := by
    refine feasible_unit_slotFn err5SubPaths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor_sub (by norm_num) (fun i _ ↦ i.1) (fun _ _ _ ↦ rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun ⟨i, hi⟩ k hk ↦ by
        rcases i with _ | _ | _ | i
        · simp [err5SubHorizon, err5Horizon] at hk; interval_cases k <;> norm_num [err5SubSchedule]
        · simp [err5SubHorizon, err5Horizon] at hk; interval_cases k <;> norm_num [err5SubSchedule]
        · exact absurd rfl hi
        · omega)
      (fun ⟨i, hi⟩ k hk ↦ by
        rcases i with _ | _ | _ | i
        · simp [err5SubHorizon, err5Horizon] at hk; rcases k with _ | k
          · simp [err5SubSchedule]
          · omega
        · simp [err5SubHorizon, err5Horizon] at hk; have : k < 2 := by omega
          interval_cases k <;> norm_num [err5SubSchedule]
        · exact absurd rfl hi
        · omega)
      (fun i j hij ki hki kj hkj _ _ ↦ by
        rcases err5Sub_lt hij with ⟨hi0, hj1⟩
        simp only [err5SubHorizon, err5Horizon, hi0, hj1] at hki hkj
        interval_cases ki <;> interval_cases kj <;> simp [err5SubSchedule, hi0, hj1] <;> norm_num)
      (fun i j hij _ _ _ _ _ _ hslot ↦ by
        rcases err5Sub_lt hij with ⟨h0, h1⟩; dsimp at hslot; rw [h0, h1] at hslot
        exact absurd hslot (by decide))
  have hfull : IsFeasibleSchedule err5Paths err5State err5Horizon 10 err5FullSchedule := by
    refine feasible_unit_slotFn err5Paths (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hhor.horizon_valid (by norm_num)
      (fun i n ↦ match i with | 0 => if n = 2 then 1 else 0 | 1 => 0 | 2 => if n = 1 then 1 else 0)
      (fun _ _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i k hk ↦ by fin_cases i <;> dsimp [err5Horizon] at hk <;> interval_cases k <;>
        norm_num [err5FullSchedule])
      (fun i k hk ↦ by
        fin_cases i <;> dsimp [err5Horizon] at hk <;> (have : k < 2 := by omega) <;>
          interval_cases k <;> first | (exfalso; omega) | norm_num [err5FullSchedule])
      (fun i j hij ki hki kj hkj e hc ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals dsimp [err5Horizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          (rw [TrainPaths.edgesConflict_iff] at hc
           simp only [TrainPaths.edgeAt_def, err5State, err5Paths, errLineNet4] at hc
           rcases hc with ⟨rfl, h2, _⟩
           first | (exfalso; revert h2; simp; done) | norm_num [err5FullSchedule]))
      (fun i j hij ki hki kj hkj hnd hnt hslot ↦ by
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        all_goals dsimp [err5Horizon] at hki hkj; interval_cases ki <;> interval_cases kj <;>
          first
          | (exfalso; revert hslot; decide +revert) | (exfalso; revert hnt; decide +revert)
          | (exfalso; revert hnd; decide +revert)
          | refine ⟨fun h0 _ _ ↦ by exfalso; omega,
              fun h0 _ _ ↦ by first | (exfalso; omega) |
                exact ⟨by decide, by norm_num [err5FullSchedule]⟩,
              fun h0 _ _ ↦ by exfalso; dsimp [err5Horizon] at h0; omega,
              fun h0 _ _ ↦ by exfalso; dsimp [err5Horizon] at h0; omega,
              fun h0 _ h2 _ ↦ by first | (exfalso; omega) |
                exact ⟨fun _ ↦ by norm_num [err5FullSchedule], fun h ↦ absurd h (by decide)⟩⟩)
  refine ⟨hsafe, hhor, hsub, ⟨10, err5FullSchedule, hfull⟩, ?_⟩
  rintro ⟨M, sol, hsol, hze, _, hzs⟩
  have hze01 : sol.zEdge 0 1 1 = true := by
    simpa [err5SubSchedule] using hze ⟨0, by decide⟩ ⟨1, by decide⟩ 1
  have hs02 : sol.zSlot 0 2 0 = true := by simpa [err5SubSchedule] using hzs ⟨0, by decide⟩ 2 0
  have hs01 : sol.zSlot 0 1 0 = true := by simpa [err5SubSchedule] using hzs ⟨0, by decide⟩ 1 0
  have hs11 : sol.zSlot 1 1 1 = true := by simpa [err5SubSchedule] using hzs ⟨1, by decide⟩ 1 1
  have hs22 : sol.zSlot 2 2 0 = true := by
    simpa [err5State, err5Paths, TrainPaths.nodeAt_eq] using hsol.init_slot 2 rfl (by decide)
  have h02_2 := hsol.node_term_left 0 2 (by decide) (by decide) (by decide) 0 (by decide)
    (by decide) 0 (by decide)
    (by simpa [err5State, err5Horizon, err5Paths, TrainPaths.nodeAt_eq] using hs02)
    (by simpa [err5State, err5Horizon, err5Paths, TrainPaths.nodeAt_eq] using hs22)
  dsimp [err5Horizon] at h02_2
  have hec02 := hsol.edge_conflicts 0 2 (by decide) 1 (by decide) 0 (by decide) 1
    (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
  rw [stageTravelTime_of_edgeFrac_zero err5Paths err5State 0 1 rfl (by decide),
      stageTravelTime_of_edgeFrac_zero err5Paths err5State 2 0 rfl (by decide)] at hec02
  simp only [err5Paths] at hec02
  have h20_e1 : sol.y 2 0 + 1 ≤ sol.y 0 1 := by
    cases hze02 : sol.zEdge 0 2 1 <;>
      simp only [hze02, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
        sub_zero, sub_self] at hec02 <;> linarith [h02_2.2, hec02.1, hec02.2]
  have hec01 := hsol.edge_conflicts 0 1 (by decide) 1 (by decide) 1 (by decide) 1
    (by rw [TrainPaths.edgesConflict_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩)
  rw [stageTravelTime_of_edgeFrac_zero err5Paths err5State 0 1 rfl (by decide),
      stageTravelTime_of_edgeFrac_zero err5Paths err5State 1 1 rfl (by decide), hze01] at hec01
  simp only [err5Paths, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hec01
  obtain ⟨l, ⟨hl_lt, hl_eq⟩, _⟩ := hsol.slot_unique 2 1 (by decide) (by decide)
  have hl2 : l < 2 := by
    simpa [err5State, err5Paths, TrainPaths.nodeAt_eq, errLineNet4] using hl_lt
  have hs21 : sol.zSlot 2 1 l = true := by
    simpa [err5State, err5Paths, TrainPaths.nodeAt_eq] using hl_eq
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · have h02_1 := hsol.node_term_right 0 2 (by decide) (by decide) (by decide) 1 (by decide)
      (by decide) 0 (by decide) (by simpa [err5State, err5Horizon, err5Paths,
        TrainPaths.nodeAt_eq] using hs01) (by simpa [err5State, err5Horizon, err5Paths,
        TrainPaths.nodeAt_eq] using hs21)
    dsimp [err5Horizon] at h02_1; linarith [h20_e1, h02_1.2]
  · have h12_1 := hsol.node_term_right 1 2 (by decide) (by decide) (by decide) 1 (by decide)
      (by decide) 1 (by decide) (by simpa [err5State, err5Horizon, err5Paths,
        TrainPaths.nodeAt_eq] using hs11) (by simpa [err5State, err5Horizon, err5Paths,
        TrainPaths.nodeAt_eq] using hs21)
    dsimp [err5Horizon] at h12_1; linarith [h20_e1, hec01.2, h12_1.2]

end SourceErrata

end Papers.arxiv_2105_03924
