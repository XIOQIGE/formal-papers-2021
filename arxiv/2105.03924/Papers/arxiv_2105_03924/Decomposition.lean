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

public import Papers.arxiv_2105_03924.RecursiveFeasibility
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Computational Ramifications: Warm Starting, Anytime Extension, and Decompositions

Formalization of Section 5 (``) of Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`),
covering warm-started safe-horizon computation (Algorithm 3), anytime extension, time-wise
problem decomposition, and train-wise problem decomposition under terminal and slot-compatibility
boundary provisions.

## Main declarations

- `Papers.arxiv_2105_03924.alg3Horizon`,
  `Papers.arxiv_2105_03924.alg3Horizon_warmStart_feasible`: warm-started horizon update
  (Algorithm 3) without feasibility-check backtracking.
- `Papers.arxiv_2105_03924.anytime_safe_extension`: anytime schedule extension from a safe
  horizon to any non-regressive safe horizon at the evolved state.
- `Papers.arxiv_2105_03924.timewise_freeze_binary_only`,
  `Papers.arxiv_2105_03924.timewise_freeze_partial_y`,
  `Papers.arxiv_2105_03924.timewise_decomposition_chain`: time-wise problem decomposition
  freezing prefix binary (and optional departure-time) decisions along monotone safe horizons.
- `Papers.arxiv_2105_03924.TrainPaths.restrict`, `Papers.arxiv_2105_03924.SystemState.restrict`,
  `Papers.arxiv_2105_03924.Schedule.restrict`: sub-fleet restriction API.
- `Papers.arxiv_2105_03924.exists_schedule_safe_to_safe_avoid_slots`: slot-avoiding safe-to-safe
  schedule construction via compressed slot capacities.
- `Papers.arxiv_2105_03924.trainwise_subset_extend_of_terminal`,
  `Papers.arxiv_2105_03924.trainwise_incremental_chain_terminal`,
  `Papers.arxiv_2105_03924.trainwise_partition_slot_compatible`,
  `Papers.arxiv_2105_03924.trainwise_suffix_from_valid_state`: incremental and partitioned
  train-wise decomposition under terminal/slot-compatibility boundary conditions and suffix
  decomposition from arbitrary valid non-deadlocked states.

## Source correspondence

- `main.tex`, Section 5
  (``): Sections 5.1 (``,
  Algorithm 3 ``), 5.2, 5.3 (``),
  and 5.4 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-! ### 5.1 Warm Starting and Algorithm 3 -/

/-- Warm-started greedy safe-horizon update adjusting the remaining horizon `evolveRem x f x'`
at `x'` without feasibility-check backtracking. -/
def alg3Horizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (x' : SystemState I) : I → ℕ := adjustToSafeHorizon paths x' (evolveRem x f x')

lemma alg3Horizon_def {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (x' : SystemState I) :
    alg3Horizon paths x f x' = adjustToSafeHorizon paths x' (evolveRem x f x') := rfl

/-- The remaining horizon `evolveRem x f x'` is valid for the evolved state `x'`. -/
lemma isHorizonFor_evolveRem {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) :
    IsHorizonFor paths (evolveState paths hsol Δt)
      (evolveRem x f (evolveState paths hsol Δt)) := fun i ↦ by
  have hrem := (hsol.horizon_valid i).1; have hle := evolveState_posIdx_le paths hsol Δt i
  have hge := evolveState_posIdx_ge paths hsol Δt i; have hadd := evolveRem_add paths hsol Δt i
  rw [remLen_def] at hrem ⊢; refine ⟨by omega, fun hat ↦ ?_⟩
  obtain ⟨hk, _, _, _⟩ := evolveState_onEdge_spec paths hsol hat; omega

/-- The warm-start horizon update `alg3Horizon` produces a safe horizon at `evolveState`. -/
lemma isSafeHorizon_alg3Horizon {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsSafeHorizon paths (evolveState paths hsol Δt)
      (alg3Horizon paths x f (evolveState paths hsol Δt)) :=
  isSafeHorizon_adjustToSafeHorizon paths (evolveState_valid paths hx hsol hΔt)
    (isHorizonFor_evolveRem paths hsol Δt)

/-- The warm-start horizon update `alg3Horizon` is non-regressive with respect to `(x, f)`. -/
lemma nonRegressiveHorizon_alg3Horizon {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) :
    NonRegressiveHorizon x f (evolveState paths hsol Δt)
      (alg3Horizon paths x f (evolveState paths hsol Δt)) := fun i ↦ by
  set x' := evolveState paths hsol Δt
  have hge : x.posIdx i + f i = x'.posIdx i + evolveRem x f x' i :=
    (evolveRem_add paths hsol Δt i).symm
  have hadj := adjustToSafeHorizon_ge paths x' (evolveRem x f x') i
  dsimp only [alg3Horizon]; omega

/-- Warm-start feasibility guarantee: from a valid state `x`, safe horizon `f`, and feasible
schedule `sol`, after any `Δt ≥ 0` the greedy horizon `f' := alg3Horizon paths x f x'` gives
feasibility of `\mathcal{P}(x', f')`, equality `computeSafeHorizon paths x' (evolveRem x f x') =
f'`, and a feasible schedule extending `shiftSchedule` on `< evolveRem x f x' i` and prefix binary
variables. -/
theorem alg3Horizon_warmStart_feasible {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) {f : I → ℕ}
    (hf : IsSafeHorizon paths x f) {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let x' := evolveState paths hsol Δt; let f' := alg3Horizon paths x f x'
    let f_rem := evolveRem x f x'; let sol_shift := shiftSchedule paths x x' sol Δt
    IsFeasible paths x' f' ∧ computeSafeHorizon paths x' f_rem = f' ∧
      ∃ M' : ℝ, ∃ sol' : Schedule I N E, IsFeasibleSchedule paths x' f' M' sol' ∧
        (∀ i k, k < f_rem i → sol'.y i k = sol_shift.y i k) ∧
        (∀ i j e, prefixUsesEdge paths x' f_rem i e → prefixUsesEdge paths x' f_rem j e →
          sol'.zEdge i j e = sol_shift.zEdge i j e) ∧
        (∀ i j n, prefixUsesNode paths x' f_rem i n → prefixUsesNode paths x' f_rem j n →
          sol'.zNode i j n = sol_shift.zNode i j n) ∧
        (∀ i n l, prefixUsesNode paths x' f_rem i n →
          sol'.zSlot i n l = sol_shift.zSlot i n l) := by
  intro x' f' f_rem sol_shift
  have hws := recursive_feasibility_warmStart paths hx hf hsol hΔt
    (isHorizonFor_evolveRem paths hsol Δt) (fun i ↦ by rw [evolveRem_add paths hsol Δt i])
  exact ⟨hws.1, hws.2, (recursive_feasibility_step paths hx hf hsol hΔt).2 f'
    (isSafeHorizon_alg3Horizon paths hx hsol hΔt) (nonRegressiveHorizon_alg3Horizon paths hsol Δt)⟩

/-! ### 5.2 Anytime Approaches -/

/-- Anytime safe extension: given a valid state `x`, safe horizon `f`, feasible schedule `sol`,
and `Δt ≥ 0`, any non-regressive safe horizon `f'` at `x' = evolveState paths hsol Δt` admits an
explicit feasible schedule for `\mathcal{P}(x', f')` extending `shiftSchedule` on `[0, f_rem)`
and all prefix binary decisions. -/
theorem anytime_safe_extension {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) {f : I → ℕ}
    (hf : IsSafeHorizon paths x f) {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {f' : I → ℕ} (hf' : IsSafeHorizon paths (evolveState paths hsol Δt) f')
    (hnr : NonRegressiveHorizon x f (evolveState paths hsol Δt) f') :
    let x' := evolveState paths hsol Δt
    let f_rem := evolveRem x f x'; let sol_shift := shiftSchedule paths x x' sol Δt
    ∃ M' : ℝ, ∃ sol' : Schedule I N E, IsFeasibleSchedule paths x' f' M' sol' ∧
      (∀ i k, k < f_rem i → sol'.y i k = sol_shift.y i k) ∧
      (∀ i j e, prefixUsesEdge paths x' f_rem i e → prefixUsesEdge paths x' f_rem j e →
        sol'.zEdge i j e = sol_shift.zEdge i j e) ∧
      (∀ i j n, prefixUsesNode paths x' f_rem i n → prefixUsesNode paths x' f_rem j n →
        sol'.zNode i j n = sol_shift.zNode i j n) ∧
      (∀ i n l, prefixUsesNode paths x' f_rem i n → sol'.zSlot i n l = sol_shift.zSlot i n l) :=
  (recursive_feasibility_step paths hx hf hsol hΔt).2 f' hf' hnr

/-! ### 5.3 Time-Wise Problem Decomposition -/

/-- Time-wise decomposition freezing only the prefix binary decisions `(zEdge, zNode, zSlot)` of
a feasible schedule on a safe horizon `f` inside any extended safe horizon `f' ≥ f`. -/
theorem timewise_freeze_binary_only {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) {f f' : I → ℕ}
    (hf : IsSafeHorizon paths x f) (hf' : IsSafeHorizon paths x f') (hle : ∀ i, f i ≤ f' i)
    {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) :
    ∃ M' : ℝ, ∃ sol' : Schedule I N E, IsFeasibleSchedule paths x f' M' sol' ∧
      (∀ i j e, prefixUsesEdge paths x f i e → prefixUsesEdge paths x f j e →
        sol'.zEdge i j e = sol.zEdge i j e) ∧
      (∀ i j n, prefixUsesNode paths x f i n → prefixUsesNode paths x f j n →
        sol'.zNode i j n = sol.zNode i j n) ∧
      (∀ i n l, prefixUsesNode paths x f i n → sol'.zSlot i n l = sol.zSlot i n l) := by
  obtain ⟨M', sol', hfeas, _, hze, hzn, hzs⟩ :=
    isFeasible_of_safeHorizon_le paths hx hf hf' hle hsol
  exact ⟨M', sol', hfeas, hze, hzn, hzs⟩

/-- Time-wise decomposition with relaxed continuous departure-time cutoff `g ≤ f`, freezing
`sol.y` on `[0, g)` together with all prefix binary decisions `(zEdge, zNode, zSlot)` on `f`. -/
theorem timewise_freeze_partial_y {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) {f f' : I → ℕ}
    (hf : IsSafeHorizon paths x f) (hf' : IsSafeHorizon paths x f') (hle : ∀ i, f i ≤ f' i)
    (g : I → ℕ) (hg : ∀ i, g i ≤ f i) {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) :
    ∃ M' : ℝ, ∃ sol' : Schedule I N E, IsFeasibleSchedule paths x f' M' sol' ∧
      (∀ i k, k < g i → sol'.y i k = sol.y i k) ∧
      (∀ i j e, prefixUsesEdge paths x f i e → prefixUsesEdge paths x f j e →
        sol'.zEdge i j e = sol.zEdge i j e) ∧
      (∀ i j n, prefixUsesNode paths x f i n → prefixUsesNode paths x f j n →
        sol'.zNode i j n = sol.zNode i j n) ∧
      (∀ i n l, prefixUsesNode paths x f i n → sol'.zSlot i n l = sol.zSlot i n l) := by
  obtain ⟨M', sol', hfeas, hy, hze, hzn, hzs⟩ :=
    isFeasible_of_safeHorizon_le paths hx hf hf' hle hsol
  exact ⟨M', sol', hfeas, fun i k hk ↦ hy i k (lt_of_lt_of_le hk (hg i)), hze, hzn, hzs⟩

/-- Time-wise decomposition over a finite monotone chain `fSeq` of safe horizons at `x`,
producing a feasible schedule at `fSeq ⟨m, _⟩` agreeing with `sol₀` on `[0, fSeq 0)` and all
initial prefix binary decisions. -/
theorem timewise_decomposition_chain {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) {m : ℕ} (fSeq : Fin (m + 1) → I → ℕ)
    (hfSeq : ∀ r, IsSafeHorizon paths x (fSeq r))
    (hmono : ∀ (r : Fin m) (i : I), fSeq r.castSucc i ≤ fSeq r.succ i)
    {M₀ : ℝ} {sol₀ : Schedule I N E} (hsol₀ : IsFeasibleSchedule paths x (fSeq 0) M₀ sol₀) :
    ∃ M : ℝ, ∃ sol : Schedule I N E,
      IsFeasibleSchedule paths x (fSeq ⟨m, Nat.lt_succ_self m⟩) M sol ∧
      (∀ i k, k < fSeq 0 i → sol.y i k = sol₀.y i k) ∧
      (∀ i j e, prefixUsesEdge paths x (fSeq 0) i e → prefixUsesEdge paths x (fSeq 0) j e →
        sol.zEdge i j e = sol₀.zEdge i j e) ∧
      (∀ i j n, prefixUsesNode paths x (fSeq 0) i n → prefixUsesNode paths x (fSeq 0) j n →
        sol.zNode i j n = sol₀.zNode i j n) ∧
      (∀ i n l, prefixUsesNode paths x (fSeq 0) i n → sol.zSlot i n l = sol₀.zSlot i n l) := by
  have hchain : ∀ (k : ℕ) (hk : k ≤ m), (∀ i, fSeq 0 i ≤ fSeq ⟨k, Nat.lt_succ_of_le hk⟩ i) ∧
      ∃ M : ℝ, ∃ sol : Schedule I N E,
        IsFeasibleSchedule paths x (fSeq ⟨k, Nat.lt_succ_of_le hk⟩) M sol ∧
        (∀ i t, t < fSeq 0 i → sol.y i t = sol₀.y i t) ∧
        (∀ i j e, prefixUsesEdge paths x (fSeq 0) i e → prefixUsesEdge paths x (fSeq 0) j e →
          sol.zEdge i j e = sol₀.zEdge i j e) ∧
        (∀ i j n, prefixUsesNode paths x (fSeq 0) i n → prefixUsesNode paths x (fSeq 0) j n →
          sol.zNode i j n = sol₀.zNode i j n) ∧
        (∀ i n l, prefixUsesNode paths x (fSeq 0) i n → sol.zSlot i n l = sol₀.zSlot i n l) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ le_rfl, M₀, sol₀, hsol₀, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    | succ k ih =>
      intro hk; obtain ⟨hk_le, M_k, sol_k, hfeas_k, ihy, ihze, ihzn, ihzs⟩ := ih (by omega)
      have hstep_le := hmono ⟨k, by omega⟩
      obtain ⟨M_n, sol_n, hfeas_n, hy, hze, hzn, hzs⟩ := isFeasible_of_safeHorizon_le paths hx
        (hfSeq ⟨k, by omega⟩) (hfSeq ⟨k + 1, Nat.lt_succ_of_le hk⟩) hstep_le hfeas_k
      refine ⟨fun i ↦ (hk_le i).trans (hstep_le i), M_n, sol_n, hfeas_n,
        fun i t ht ↦ by rw [hy i t (lt_of_lt_of_le ht (hk_le i)), ihy i t ht],
        fun i j e ⟨ki, hki, hki', hei⟩ ⟨kj, hkj, hkj', hej⟩ ↦ by
          rw [hze i j e ⟨ki, lt_of_lt_of_le hki (hk_le i), hki', hei⟩
            ⟨kj, lt_of_lt_of_le hkj (hk_le j), hkj', hej⟩,
            ihze i j e ⟨ki, hki, hki', hei⟩ ⟨kj, hkj, hkj', hej⟩],
        fun i j n ⟨ki, hki, hni⟩ ⟨kj, hkj, hnj⟩ ↦ by
          rw [hzn i j n ⟨ki, le_trans hki (hk_le i), hni⟩ ⟨kj, le_trans hkj (hk_le j), hnj⟩,
            ihzn i j n ⟨ki, hki, hni⟩ ⟨kj, hkj, hnj⟩],
        fun i n l ⟨ki, hki, hni⟩ ↦ by
          rw [hzs i n l ⟨ki, le_trans hki (hk_le i), hni⟩, ihzs i n l ⟨ki, hki, hni⟩]⟩
  exact (hchain m le_rfl).2

/-! ### 5.4 Train-Wise Problem Decomposition -/

section SubfleetRestriction

/-- Restrict predetermined train paths to a sub-fleet `{i : I // i ∈ S}`. -/
def TrainPaths.restrict {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (S : Set I) : TrainPaths {i : I // i ∈ S} N E net where
  nodes i := paths.nodes i.1; edges i := paths.edges i.1; travelTime i := paths.travelTime i.1
  nodes_nonempty i := paths.nodes_nonempty i.1; edges_length i := paths.edges_length i.1
  nodes_nodup i := paths.nodes_nodup i.1; edges_nodup i := paths.edges_nodup i.1
  edge_connects i := paths.edge_connects i.1; terminal_last i := paths.terminal_last i.1
  travelTime_pos i := paths.travelTime_pos i.1

/-- Restrict a system state to a sub-fleet `{i : I // i ∈ S}`. -/
def SystemState.restrict {I : Type*} (x : SystemState I) (S : Set I) :
    SystemState {i : I // i ∈ S} where
  posIdx i := x.posIdx i.1; atNode i := x.atNode i.1; edgeFrac i := x.edgeFrac i.1
  slot i := x.slot i.1

/-- Restrict a schedule to a sub-fleet `{i : I // i ∈ S}`. -/
def Schedule.restrict {I N E : Type*} (sol : Schedule I N E) (S : Set I) :
    Schedule {i : I // i ∈ S} N E where
  y i := sol.y i.1; zEdge i j := sol.zEdge i.1 j.1; zNode i j := sol.zNode i.1 j.1
  zSlot i := sol.zSlot i.1

@[simp] lemma TrainPaths.restrict_nodeAt {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (S : Set I) (i : {i : I // i ∈ S}) (k : ℕ) :
    (paths.restrict S).nodeAt i k = paths.nodeAt i.1 k := rfl
@[simp] lemma SystemState.restrict_posIdx {I : Type*} (x : SystemState I) (S : Set I)
    (i : {i : I // i ∈ S}) : (x.restrict S).posIdx i = x.posIdx i.1 := rfl
@[simp] lemma SystemState.restrict_slot {I : Type*} (x : SystemState I) (S : Set I)
    (i : {i : I // i ∈ S}) : (x.restrict S).slot i = x.slot i.1 := rfl
lemma SystemState.restrict_currentNode {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (S : Set I) (i : {i : I // i ∈ S}) :
    (x.restrict S).currentNode (paths.restrict S) i = x.currentNode paths i.1 := rfl
@[simp] lemma Schedule.restrict_y {I N E : Type*} (sol : Schedule I N E) (S : Set I)
    (i : {i : I // i ∈ S}) (k : ℕ) : (sol.restrict S).y i k = sol.y i.1 k := rfl
@[simp] lemma Schedule.restrict_zEdge {I N E : Type*} (sol : Schedule I N E) (S : Set I)
    (i j : {i : I // i ∈ S}) (e : E) : (sol.restrict S).zEdge i j e = sol.zEdge i.1 j.1 e := rfl
@[simp] lemma Schedule.restrict_zNode {I N E : Type*} (sol : Schedule I N E) (S : Set I)
    (i j : {i : I // i ∈ S}) (n : N) : (sol.restrict S).zNode i j n = sol.zNode i.1 j.1 n := rfl
@[simp] lemma Schedule.restrict_zSlot {I N E : Type*} (sol : Schedule I N E) (S : Set I)
    (i : {i : I // i ∈ S}) (n : N) (l : ℕ) : (sol.restrict S).zSlot i n l = sol.zSlot i.1 n l := rfl

lemma isHorizonFor_restrict {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ} (S : Set I)
    (hf : IsHorizonFor paths x f) :
    IsHorizonFor (paths.restrict S) (x.restrict S) (fun i ↦ f i.1) := fun i ↦ hf i.1

lemma isValidState_restrict {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (S : Set I) (hx : IsValidState paths x) :
    IsValidState (paths.restrict S) (x.restrict S) where
  posIdx_le i := hx.posIdx_le i.1; atNode_spec i hi := hx.atNode_spec i.1 hi
  onEdge_spec i hi := hx.onEdge_spec i.1 hi
  slots_disjoint i j hij := hx.slots_disjoint i.1 j.1 (fun h ↦ hij (Subtype.ext h))
  edges_disjoint i j hi hj hij e := hx.edges_disjoint i.1 j.1 hi hj (fun h ↦ hij (Subtype.ext h)) e

lemma isSafeState_restrict {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (S : Set I) (hx : IsSafeState paths x) :
    IsSafeState (paths.restrict S) (x.restrict S) where
  valid := isValidState_restrict S hx.valid; all_atNode i := hx.all_atNode i.1
  free_slot n hn := by obtain ⟨l, hl, hf⟩ := hx.free_slot n hn; exact ⟨l, hl, fun i ↦ hf i.1⟩

lemma isSafeHorizon_restrict {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ}
    (S : Set I) [Fintype {i : I // i ∈ S}] (hf : IsSafeHorizon paths x f) :
    IsSafeHorizon (paths.restrict S) (x.restrict S) (fun i ↦ f i.1) where
  horizon_valid := isHorizonFor_restrict S hf.horizon_valid
  terminal_cap n hn := by
    classical
    set sub := Finset.univ.filter (fun i : {i : I // i ∈ S} ↦
      (paths.restrict S).nodeAt i ((x.restrict S).posIdx i + f i.1) = n)
    set full := Finset.univ.filter (fun i : I ↦ paths.nodeAt i (x.posIdx i + f i) = n)
    have hle : sub.card ≤ full.card := Finset.card_le_card_of_injOn Subtype.val
      (fun i hi ↦ by
        simp only [sub, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        change paths.nodeAt i.1 (x.posIdx i.1 + f i.1) = n at hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h)
    exact hle.trans_lt (hf.terminal_cap n hn)

lemma isFeasibleSchedule_restrict {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (S : Set I) (hsol : IsFeasibleSchedule paths x f M sol) :
    IsFeasibleSchedule (paths.restrict S) (x.restrict S) (fun i ↦ f i.1) M (sol.restrict S) where
  horizon_valid := isHorizonFor_restrict S hsol.horizon_valid; y_nonneg i := hsol.y_nonneg i.1
  init_y0 i := hsol.init_y0 i.1; sequentiality i := hsol.sequentiality i.1
  edge_conflicts i j := hsol.edge_conflicts i.1 j.1
  init_edge_left i j := hsol.init_edge_left i.1 j.1
  init_edge_right i j := hsol.init_edge_right i.1 j.1; slot_unique i := hsol.slot_unique i.1
  init_slot i := hsol.init_slot i.1; init_node_left i j := hsol.init_node_left i.1 j.1
  init_node_right i j := hsol.init_node_right i.1 j.1
  node_conflicts i j := hsol.node_conflicts i.1 j.1
  node_init_left i j := hsol.node_init_left i.1 j.1
  node_init_right i j := hsol.node_init_right i.1 j.1
  node_term_left i j := hsol.node_term_left i.1 j.1
  node_term_right i j := hsol.node_term_right i.1 j.1
  node_term_both i j := hsol.node_term_both i.1 j.1

private lemma isFeasibleSchedule_of_equiv {I I' N E : Type*} [LT I] [LT I']
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net} {paths' : TrainPaths I' N E net}
    {x : SystemState I} {x' : SystemState I'} {f : I → ℕ} {f' : I' → ℕ}
    {M : ℝ} {sol : Schedule I N E} (sol' : Schedule I' N E) (e : I' ≃ I)
    (hfeas : IsFeasibleSchedule paths x f M sol) (hmono : ∀ {a b : I'}, a < b → e a < e b)
    (hnodes : ∀ i, paths'.nodes i = paths.nodes (e i))
    (hedges : ∀ i, paths'.edges i = paths.edges (e i))
    (htt : ∀ i edge, paths'.travelTime i edge = paths.travelTime (e i) edge)
    (hxpos : ∀ i, x'.posIdx i = x.posIdx (e i)) (hxat : ∀ i, x'.atNode i = x.atNode (e i))
    (hxfrac : ∀ i, x'.edgeFrac i = x.edgeFrac (e i)) (hxslot : ∀ i, x'.slot i = x.slot (e i))
    (hf : ∀ i, f' i = f (e i)) (hsol_y : ∀ i k, sol'.y i k = sol.y (e i) k)
    (hsol_ze : ∀ i j edge, sol'.zEdge i j edge = sol.zEdge (e i) (e j) edge)
    (hsol_zn : ∀ i j n, sol'.zNode i j n = sol.zNode (e i) (e j) n)
    (hsol_zs : ∀ i n l, sol'.zSlot i n l = sol.zSlot (e i) n l) :
    IsFeasibleSchedule paths' x' f' M sol' := by
  have hlen : ∀ i, paths'.len i = paths.len (e i) := fun i ↦ by
    rw [TrainPaths.len_def, TrainPaths.len_def, hedges]
  have hnodeAt : ∀ i k, paths'.nodeAt i k = paths.nodeAt (e i) k := fun i k ↦ by
    have hl : ∀ (l₁ l₂ : List N) (hne₁ : 1 ≤ l₁.length) (hne₂ : 1 ≤ l₂.length), l₁ = l₂ →
        (if hk : k < l₁.length then l₁[k]'hk else l₁[l₁.length - 1]'(by omega)) =
        (if hk : k < l₂.length then l₂[k]'hk else l₂[l₂.length - 1]'(by omega)) := by
      rintro l₁ _ _ _ rfl; rfl
    exact hl _ _ (paths'.nodes_nonempty i) (paths.nodes_nonempty (e i)) (hnodes i)
  have hcur : ∀ i, x'.currentNode paths' i = x.currentNode paths (e i) := fun i ↦ by
    simp [SystemState.currentNode_def, hnodeAt, hxpos]
  have hedgeAt : ∀ i {k1 k2} {hk1 : k1 < paths'.len i} {hk2 : k2 < paths.len (e i)},
      k1 = k2 → paths'.edgeAt i k1 hk1 = paths.edgeAt (e i) k2 hk2 := by
    rintro i k _ hk1 hk2 rfl
    have hl : ∀ (l₁ l₂ : List E), l₁ = l₂ → ∀ h1 h2, l₁[k]'h1 = l₂[k]'h2 := by
      rintro l₁ _ rfl _ _; rfl
    simp only [TrainPaths.edgeAt_def]; exact hl _ _ (hedges i) hk1 hk2
  have hstt : ∀ i k hk1 hk2,
      stageTravelTime paths' x' i k hk1 = stageTravelTime paths x (e i) k hk2 := by
    intro i k hk1 hk2; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [stageTravelTime_zero, stageTravelTime_zero, htt, hxfrac, hedgeAt i (hxpos i)]
    · rw [stageTravelTime_of_pos _ _ _ hk_pos, stageTravelTime_of_pos _ _ _ hk_pos, htt,
        hedgeAt i (by rw [hxpos])]
  have hec : ∀ i j {k1 k2 k3 k4} {hk1 hk2 hk3 hk4}, k1 = k3 → k2 = k4 → ∀ edge,
      paths'.edgesConflict i k1 hk1 j k2 hk2 edge →
      paths.edgesConflict (e i) k3 hk3 (e j) k4 hk4 edge := by
    rintro i j k1 k2 _ _ hk1 hk2 hk3 hk4 rfl rfl edge hc
    rw [TrainPaths.edgesConflict_iff] at hc ⊢
    refine ⟨(hedgeAt i rfl).symm.trans hc.1, (hedgeAt j rfl).symm.trans hc.2.1, ?_⟩
    rcases hc.2.2 with h | ⟨hn1, hn2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simpa [hnodeAt] using hn1, by simpa [hnodeAt] using hn2⟩
  have hlt_i : ∀ i k, k < f' i → x.posIdx (e i) + k < paths.len (e i) := fun i k hk ↦ by
    have := (hfeas.horizon_valid (e i)).1; rw [remLen_def] at this; have := hf i ▸ hk; omega
  refine {
    horizon_valid := fun i ↦ by
      have h := hfeas.horizon_valid (e i); rw [remLen_def] at h ⊢; rw [hf, hlen, hxpos]
      exact ⟨h.1, fun hi ↦ h.2 (hxat i ▸ hi)⟩
    y_nonneg := fun i k hk ↦ by rw [hsol_y]; exact hfeas.y_nonneg (e i) k (hf i ▸ hk)
    init_y0 := fun i hi hfi ↦ by rw [hsol_y]; exact hfeas.init_y0 (e i) (hxat i ▸ hi) (hf i ▸ hfi)
    sequentiality := fun i k hk ↦ by
      have hk1 := hlt_i i k (by omega)
      linarith [hfeas.sequentiality (e i) k (hf i ▸ hk),
        hstt i k (by rw [hlen, hxpos]; exact hk1) hk1, hsol_y i k, hsol_y i (k + 1)]
    edge_conflicts := fun i j hij ki hki kj hkj edge hc ↦ by
      have hk1 := hlt_i i ki hki; have hk2 := hlt_i j kj hkj
      have h1 := hfeas.edge_conflicts (e i) (e j) (hmono hij) ki (hf i ▸ hki) kj (hf j ▸ hkj)
        edge (hec i j (hk3 := hk1) (hk4 := hk2) (by rw [hxpos]) (by rw [hxpos]) edge hc)
      rw [hsol_y, hsol_y, hsol_ze]
      exact ⟨by linarith [h1.1, hstt j kj (by rw [hlen, hxpos]; exact hk2) hk2],
        by linarith [h1.2, hstt i ki (by rw [hlen, hxpos]; exact hk1) hk1]⟩
    init_edge_left := fun i j hij hi hfi kj hkj edge hc ↦ by
      rw [hsol_ze]; exact hfeas.init_edge_left (e i) (e j) (hmono hij) (hxat i ▸ hi) (hf i ▸ hfi)
        kj (hf j ▸ hkj) edge (hec i j (hk3 := hlt_i i 0 hfi) (hk4 := hlt_i j kj hkj) (hxpos i)
        (by rw [hxpos]) edge hc)
    init_edge_right := fun i j hij hj hfj ki hki edge hc ↦ by
      rw [hsol_ze]; exact hfeas.init_edge_right (e i) (e j) (hmono hij) (hxat j ▸ hj) (hf j ▸ hfj)
        ki (hf i ▸ hki) edge (hec i j (hk3 := hlt_i i ki hki) (hk4 := hlt_i j 0 hfj)
        (by rw [hxpos]) (hxpos j) edge hc)
    slot_unique := fun i k hk hnt ↦ by
      simp only [hnodeAt, hxpos] at hnt ⊢
      simpa only [hsol_zs] using hfeas.slot_unique (e i) k (hf i ▸ hk) hnt
    init_slot := fun i hi hnt ↦ by
      simp only [hcur] at hnt ⊢; rw [hsol_zs, hxslot]; exact hfeas.init_slot (e i) (hxat i ▸ hi) hnt
    init_node_left := fun i j hij hi hnt kj hkj0 hkj hnode ↦ by
      simp only [hcur, hnodeAt, hxpos] at hnt hnode; rw [hsol_zn, hcur]
      exact hfeas.init_node_left (e i) (e j) (hmono hij) (hxat i ▸ hi) hnt kj hkj0
        (hf j ▸ hkj) hnode
    init_node_right := fun i j hij hj hnt ki hki0 hki hnode ↦ by
      simp only [hcur, hnodeAt, hxpos] at hnt hnode; rw [hsol_zn, hcur]
      exact hfeas.init_node_right (e i) (e j) (hmono hij) (hxat j ▸ hj) hnt ki hki0
        (hf i ▸ hki) hnode
    node_conflicts := fun i j hij ki hki0 hki kj hkj0 hkj hnode hnt l hl ↦ by
      simp only [hnodeAt, hxpos] at hnode hnt hl ⊢; simp only [hsol_y, hsol_zn, hsol_zs]
      exact hfeas.node_conflicts (e i) (e j) (hmono hij) ki hki0 (hf i ▸ hki) kj hkj0 (hf j ▸ hkj)
        hnode hnt l hl
    node_init_left := fun i j hij hi hnt kj hkj0 hkj hnode l hl hzi hzj ↦ by
      simp only [hcur, hnodeAt, hxpos] at hnt hl hnode hzi hzj; rw [hsol_zs] at hzi hzj
      simp only [hf, hsol_y]; exact hfeas.node_init_left (e i) (e j) (hmono hij) (hxat i ▸ hi) hnt
        kj hkj0 (hf j ▸ hkj) hnode l hl hzi hzj
    node_init_right := fun i j hij hj hnt ki hki0 hki hnode l hl hzi hzj ↦ by
      simp only [hcur, hnodeAt, hxpos] at hnt hl hnode hzi hzj; rw [hsol_zs] at hzi hzj
      simp only [hf, hsol_y]; exact hfeas.node_init_right (e i) (e j) (hmono hij) (hxat j ▸ hj) hnt
        ki hki0 (hf i ▸ hki) hnode l hl hzi hzj
    node_term_left := fun i j hij hfi hnt kj hkj hnode l hl hzi hzj ↦ by
      simp only [hnodeAt, hxpos, hf] at hnt hl hnode hzi hzj ⊢; rw [hsol_zs] at hzi hzj
      simp only [hsol_zn, hsol_y]; exact hfeas.node_term_left (e i) (e j) (hmono hij) (hf i ▸ hfi)
        hnt kj (hf j ▸ hkj) hnode l hl hzi hzj
    node_term_right := fun i j hij hfj hnt ki hki hnode l hl hzi hzj ↦ by
      simp only [hnodeAt, hxpos, hf] at hnt hl hnode hzi hzj ⊢; rw [hsol_zs] at hzi hzj
      simp only [hsol_zn, hsol_y]; exact hfeas.node_term_right (e i) (e j) (hmono hij) (hf j ▸ hfj)
        hnt ki (hf i ▸ hki) hnode l hl hzi hzj
    node_term_both := fun i j hij hnode hnt l hl hboth ↦ by
      simp only [hnodeAt, hxpos, hf] at hnode hnt hl hboth; rw [hsol_zs, hsol_zs] at hboth
      exact hfeas.node_term_both (e i) (e j) (hmono hij) hnode hnt l hl hboth
  }

end SubfleetRestriction

/-! #### Slot-Avoiding Safe-to-Safe Extension -/

/-- Available (non-forbidden) slot indices at node `n` in network `net`. -/
noncomputable def availSlots {N E : Type*} (net : RailwayNetwork N E)
    (forbid : N → ℕ → Prop) (n : N) : Finset ℕ := by
  classical exact (Finset.range (net.slotCount n)).filter (fun l ↦ ¬ forbid n l)

lemma mem_availSlots {N E : Type*} (net : RailwayNetwork N E) (forbid : N → ℕ → Prop)
    (n : N) (l : ℕ) : l ∈ availSlots net forbid n ↔ l < net.slotCount n ∧ ¬ forbid n l := by
  classical simp only [availSlots, Finset.mem_filter, Finset.mem_range]

/-- If strictly fewer trains initially occupy node `n` than `(availSlots net forbid n).card`,
there exists an available slot at `n` unoccupied by all trains in `x_a`. -/
lemma exists_free_availSlot_of_card_lt {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) (x_a : SystemState I)
    (forbid : N → ℕ → Prop) (n : N)
    (hcard : (Finset.univ.filter (fun i ↦ x_a.currentNode paths i = n)).card <
      (availSlots net forbid n).card) :
    ∃ l ∈ availSlots net forbid n, ∀ i, x_a.currentNode paths i = n → x_a.slot i ≠ l := by
  classical
  obtain ⟨l, hl_mem, hl_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_image_le.trans_lt hcard)
  exact ⟨l, hl_mem, fun i hi hEq ↦ hl_nmem
    (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hEq⟩)⟩

/-- Slot-avoiding safe-to-safe schedule construction: compressing non-terminal slot counts via
`availSlots net forbid n` yields a feasible schedule for `\mathcal{P}(x_a, f)` whose `zSlot`
avoids every forbidden slot `(n, l)`. -/
theorem exists_schedule_safe_to_safe_avoid_slots {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f) (forbid : N → ℕ → Prop)
    (hno_forbid : ∀ i, net.isTerminal (x_a.currentNode paths i) = false →
      ¬ forbid (x_a.currentNode paths i) (x_a.slot i))
    (hfree_avail : ∀ n, net.isTerminal n = false →
      ∃ l ∈ availSlots net forbid n, ∀ i, x_a.currentNode paths i = n → x_a.slot i ≠ l)
    (hterm_avail : ∀ n, net.isTerminal n = false →
      (Finset.univ.filter (fun i ↦ paths.nodeAt i (x_a.posIdx i + f i) = n)).card <
        (availSlots net forbid n).card) :
    ∃ M : ℝ, ∃ sol : Schedule I N E,
      IsFeasibleSchedule paths x_a f M sol ∧ ∀ i n l, forbid n l → sol.zSlot i n l = false := by
  classical
  let net' : RailwayNetwork N E := {
    isDouble := net.isDouble, endpoints := net.endpoints, isTerminal := net.isTerminal
    slotCount := fun n ↦ (availSlots net forbid n).card
    slotCount_pos := fun n hn ↦ by
      obtain ⟨l, hl, _⟩ := hfree_avail n hn; exact Finset.card_pos.mpr ⟨l, hl⟩
  }
  let paths' : TrainPaths I N E net' := {
    nodes := paths.nodes, edges := paths.edges, travelTime := paths.travelTime
    nodes_nonempty := paths.nodes_nonempty, edges_length := paths.edges_length
    nodes_nodup := paths.nodes_nodup, edges_nodup := paths.edges_nodup
    edge_connects := paths.edge_connects, terminal_last := paths.terminal_last
    travelTime_pos := paths.travelTime_pos
  }
  let iso : ∀ n, Fin (availSlots net forbid n).card ≃o availSlots net forbid n :=
    fun n ↦ (availSlots net forbid n).orderIsoOfFin rfl
  let enc : N → ℕ → ℕ := fun n l ↦
    if h : l ∈ availSlots net forbid n then ((iso n).symm ⟨l, h⟩).1 else 0
  let dec : N → ℕ → ℕ := fun n l' ↦
    if h : l' < (availSlots net forbid n).card then (iso n ⟨l', h⟩).1 else 0
  have henc_lt : ∀ {n l}, l ∈ availSlots net forbid n → enc n l < (availSlots net forbid n).card :=
    fun {n l} h ↦ by change (if h : _ then _ else _) < _; split_ifs; exact ((iso n).symm ⟨l, h⟩).2
  have hdec_mem : ∀ {n l'}, l' < (availSlots net forbid n).card →
      dec n l' ∈ availSlots net forbid n := fun {n l'} h ↦ by
    change (if h : _ then _ else _) ∈ _; split_ifs; exact (iso n ⟨l', h⟩).2
  have hdec_enc : ∀ {n l}, l ∈ availSlots net forbid n → dec n (enc n l) = l := fun {n l} h ↦ by
    have hlt := henc_lt h; dsimp only [dec, enc]; split_ifs
    · exact congrArg Subtype.val ((iso n).apply_symm_apply ⟨l, h⟩)
    · exfalso; apply ‹¬ _ < _›; dsimp only [enc] at *; split_ifs at *; exact ((iso n).symm ⟨l, h⟩).2
  have henc_dec : ∀ {n l'}, l' < (availSlots net forbid n).card → enc n (dec n l') = l' :=
    fun {n l'} h ↦ by
      have hm := hdec_mem h; dsimp only [enc, dec]; split_ifs
      · exact congrArg Fin.val ((iso n).symm_apply_apply ⟨l', h⟩)
      · exfalso; apply ‹¬ _ ∈ _›; dsimp only [dec] at *; split_ifs at *; exact (iso n ⟨l', h⟩).2
  have henc_inj : ∀ {n l₁ l₂}, l₁ ∈ availSlots net forbid n → l₂ ∈ availSlots net forbid n →
      enc n l₁ = enc n l₂ → l₁ = l₂ := fun {n l₁ l₂} h1 h2 heq ↦ by
    have := congrArg (dec n) heq; rwa [hdec_enc h1, hdec_enc h2] at this
  have hinit_mem : ∀ i, net.isTerminal (x_a.currentNode paths i) = false →
      x_a.slot i ∈ availSlots net forbid (x_a.currentNode paths i) := fun i hnt ↦
    (mem_availSlots net forbid _ _).mpr
      ⟨(hx_a.valid.atNode_spec i (hx_a.all_atNode i)).2 hnt, hno_forbid i hnt⟩
  let x_a' : SystemState I := {
    posIdx := x_a.posIdx, atNode := x_a.atNode, edgeFrac := x_a.edgeFrac
    slot := fun i ↦ enc (x_a.currentNode paths i) (x_a.slot i)
  }
  have hx_a'_valid : IsValidState paths' x_a' := {
    posIdx_le := hx_a.valid.posIdx_le, onEdge_spec := hx_a.valid.onEdge_spec
    edges_disjoint := hx_a.valid.edges_disjoint
    atNode_spec := fun i hi ↦ ⟨(hx_a.valid.atNode_spec i hi).1, fun hnt ↦ henc_lt (hinit_mem i hnt)⟩
    slots_disjoint := fun i j hij hi hj hnode hnt hslot ↦ by
      have hmi := hinit_mem i hnt
      have hmj : x_a.slot j ∈ availSlots net forbid (x_a.currentNode paths i) := by
        change x_a.currentNode paths i = x_a.currentNode paths j at hnode
        rw [hnode]; exact hinit_mem j (by rw [← hnode]; exact hnt)
      change enc (x_a.currentNode paths i) (x_a.slot i) =
        enc (x_a.currentNode paths j) (x_a.slot j) at hslot
      change x_a.currentNode paths i = x_a.currentNode paths j at hnode; rw [← hnode] at hslot
      exact hx_a.valid.slots_disjoint i j hij hi hj hnode hnt (henc_inj hmi hmj hslot)
  }
  have hx_a'_safe : IsSafeState paths' x_a' := {
    valid := hx_a'_valid, all_atNode := hx_a.all_atNode
    free_slot := fun n hn ↦ by
      obtain ⟨l, hl_mem, hfree⟩ := hfree_avail n hn
      refine ⟨enc n l, henc_lt hl_mem, fun i hi hslot ↦ ?_⟩
      have hcur : x_a.currentNode paths i = n := hi; have hmi := hinit_mem i (hcur ▸ hn)
      change enc (x_a.currentNode paths i) (x_a.slot i) = enc n l at hslot
      rw [hcur] at hslot hmi; exact hfree i hcur (henc_inj hmi hl_mem hslot)
  }
  obtain ⟨M', sol', hsol'⟩ := exists_schedule_safe_to_safe paths' hx_a'_safe
    ⟨hf.horizon_valid, fun n hn ↦ hterm_avail n hn⟩
  obtain ⟨T, hT0, hT⟩ := y_le_arr_of_isFeasible hx_a'_valid hsol'
  let sol : Schedule I N E := {
    y := sol'.y, zEdge := sol'.zEdge, zNode := sol'.zNode
    zSlot := fun i n l ↦ if l ∈ availSlots net forbid n then sol'.zSlot i n (enc n l) else false
  }
  have hz_iff : ∀ i n l, sol.zSlot i n l = true ↔
      l ∈ availSlots net forbid n ∧ sol'.zSlot i n (enc n l) = true := fun i n l ↦ by
    dsimp only [sol]; split_ifs with hm <;> simp [hm]
  have hbt : boolToReal true = 1 := rfl; have hbf : boolToReal false = 0 := rfl
  have hfeas_sol : IsFeasibleSchedule paths x_a f T sol :=
    isFeasibleSchedule_of_bigM_bound hf.horizon_valid hsol'.y_nonneg hsol'.init_y0
      hsol'.sequentiality
      (fun i j hij ki hki kj hkj e hc ↦ by
        obtain ⟨hec1, hec2⟩ := hsol'.edge_conflicts i j hij ki hki kj hkj e hc
        have hTi : sol'.y i ki + stageTravelTime paths x_a i ki _ ≤ T := hT i ki hki
        have hTj : sol'.y j kj + stageTravelTime paths x_a j kj _ ≤ T := hT j kj hkj
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_, hTj, hTi⟩
        · change sol'.y i ki + stageTravelTime paths x_a i ki _ -
              M' * (1 - boolToReal (sol'.zEdge i j e)) ≤ sol'.y j kj at hec2
          change sol'.zEdge i j e = true at hz; rw [hz, hbt] at hec2; linarith
        · change sol'.y j kj + stageTravelTime paths x_a j kj _ -
              M' * boolToReal (sol'.zEdge i j e) ≤ sol'.y i ki at hec1
          change sol'.zEdge i j e = false at hz; rw [hz, hbf] at hec1; linarith)
      hsol'.init_edge_left hsol'.init_edge_right
      (fun i k hk hnt ↦ by
        obtain ⟨l', ⟨hl', hzl'⟩, huniq⟩ := hsol'.slot_unique i k hk hnt
        set n := paths.nodeAt i (x_a.posIdx i + k)
        change l' < (availSlots net forbid n).card at hl'
        refine ⟨dec n l', ⟨((mem_availSlots net forbid n _).mp (hdec_mem hl')).1, ?_⟩, ?_⟩
        · change sol'.zSlot i n l' = true at hzl'; dsimp only [sol]; split_ifs with hm
          · rw [henc_dec hl']; exact hzl'
          · exact absurd (hdec_mem hl') hm
        · intro l ⟨_, hzl⟩; obtain ⟨hm, hze⟩ := (hz_iff i n l).mp hzl
          rw [← huniq (enc n l) ⟨henc_lt hm, hze⟩, hdec_enc hm])
      (fun i hi hnt ↦ by
        dsimp only [sol]; split_ifs with hm
        · exact hsol'.init_slot i hi hnt
        · exact absurd (hinit_mem i hnt) hm)
      hsol'.init_node_left hsol'.init_node_right
      (fun i j hij ki hki0 hki kj hkj0 hkj hnode hnt l _ ↦ by
        set n := paths.nodeAt i (x_a.posIdx i + ki)
        have hki' : x_a.posIdx i + ki < paths.len i := by
          have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega
        have hkj' : x_a.posIdx j + kj < paths.len j := by
          have := (hf.horizon_valid j).1; rw [remLen_def] at this; omega
        have hBi : sol.y i ki ≤ T := by
          have hTi : sol.y i ki + stageTravelTime paths x_a i ki hki' ≤ T := hT i ki hki
          linarith [stageTravelTime_pos hx_a.valid hki']
        have hBj : sol.y j kj ≤ T := by
          have hTj : sol.y j kj + stageTravelTime paths x_a j kj hkj' ≤ T := hT j kj hkj
          linarith [stageTravelTime_pos hx_a.valid hkj']
        refine ⟨fun hzi hzj ↦ ?_, hBi, hBj⟩
        obtain ⟨hmi, hzi'⟩ := (hz_iff i n l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j n l).mp hzj
        have hnc := hsol'.node_conflicts i j hij ki hki0 hki kj hkj0 hkj hnode hnt (enc n l)
          (henc_lt hmi)
        have hn' : paths'.nodeAt i (x_a'.posIdx i + ki) = n := rfl
        rw [hn'] at hnc
        refine ⟨fun hzn ↦ ?_, fun hzn ↦ ?_⟩
        · have hle := hnc.1; change sol'.zNode i j n = true at hzn
          rw [hzn, hzi', hzj', hbt] at hle; linarith
        · have hle := hnc.2; change sol'.zNode i j n = false at hzn
          rw [hzn, hzi', hzj', hbt, hbf] at hle; linarith)
      hT0
      (fun i j hij hi hnt kj hkj0 hkj hnode l _ hzi hzj ↦ by
        obtain ⟨hm, hzi'⟩ := (hz_iff i _ l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j _ l).mp hzj
        exact hsol'.node_init_left i j hij hi hnt kj hkj0 hkj hnode (enc _ l) (henc_lt hm)
          hzi' hzj')
      (fun i j hij hj hnt ki hki0 hki hnode l _ hzi hzj ↦ by
        obtain ⟨hm, hzi'⟩ := (hz_iff i _ l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j _ l).mp hzj
        exact hsol'.node_init_right i j hij hj hnt ki hki0 hki hnode (enc _ l) (henc_lt hm)
          hzi' hzj')
      (fun i j hij hfi hnt kj hkj hnode l _ hzi hzj ↦ by
        obtain ⟨hm, hzi'⟩ := (hz_iff i _ l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j _ l).mp hzj
        exact hsol'.node_term_left i j hij hfi hnt kj hkj hnode (enc _ l) (henc_lt hm) hzi' hzj')
      (fun i j hij hfj hnt ki hki hnode l _ hzi hzj ↦ by
        obtain ⟨hm, hzi'⟩ := (hz_iff i _ l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j _ l).mp hzj
        exact hsol'.node_term_right i j hij hfj hnt ki hki hnode (enc _ l) (henc_lt hm) hzi' hzj')
      (fun i j hij hnode hnt l _ ⟨hzi, hzj⟩ ↦ by
        obtain ⟨hm, hzi'⟩ := (hz_iff i _ l).mp hzi; obtain ⟨_, hzj'⟩ := (hz_iff j _ l).mp hzj
        exact hsol'.node_term_both i j hij hnode hnt (enc _ l) (henc_lt hm) ⟨hzi', hzj'⟩)
  exact ⟨T, sol, hfeas_sol, fun i n l hforb ↦ by
    dsimp only [sol]
    have hnot : l ∉ availSlots net forbid n :=
      fun h ↦ ((mem_availSlots net forbid n l).mp h).2 hforb
    simp [hnot]⟩

/-! #### Incremental Subset Decomposition and Partition Decomposition -/

private lemma trainwise_ordered_partition {I N E ι : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] [Finite ι] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f)
    (P : ι → Set I) (rk : ι → ℕ) (hrk : Function.Injective rk)
    (hdisj : ∀ p q, p ≠ q → Disjoint (P p) (P q)) (hcover : ⋃ p, P p = Set.univ)
    {M_p : ι → ℝ} {sol_p : (p : ι) → Schedule {i : I // i ∈ P p} N E}
    (hsol_p : ∀ p, IsFeasibleSchedule (paths.restrict (P p)) (x_a.restrict (P p))
      (fun i ↦ f i.1) (M_p p) (sol_p p))
    (hterm_lt : ∀ p q, rk p < rk q → ∀ i ∈ P p,
      net.isTerminal (paths.nodeAt i (x_a.posIdx i + f i)) = true)
    (hcompat_lt : ∀ p q, rk p < rk q → ∀ (i : {i : I // i ∈ P p}) (j : {j : I // j ∈ P q}),
      ∀ k ≤ f i.1, paths.nodeAt i.1 (x_a.posIdx i.1 + k) = x_a.currentNode paths j.1 →
      net.isTerminal (x_a.currentNode paths j.1) = false →
      (sol_p p).zSlot i (x_a.currentNode paths j.1) (x_a.slot j.1) = false) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x_a f M sol ∧
      ∀ p, (∀ (i j : {i : I // i ∈ P p}) e, sol.zEdge i.1 j.1 e = (sol_p p).zEdge i j e) ∧
        (∀ (i j : {i : I // i ∈ P p}) n, sol.zNode i.1 j.1 n = (sol_p p).zNode i j n) ∧
        (∀ (i : {i : I // i ∈ P p}) n l, sol.zSlot i.1 n l = (sol_p p).zSlot i n l) := by
  classical
  let instFι : Fintype ι := Fintype.ofFinite ι
  have hex_part : ∀ i : I, ∃ p, i ∈ P p := fun i ↦ Set.mem_iUnion.mp (hcover ▸ Set.mem_univ i)
  let partOf : I → ι := fun i ↦ Classical.choose (hex_part i)
  have hmem_part : ∀ i : I, i ∈ P (partOf i) := fun i ↦ Classical.choose_spec (hex_part i)
  have hpart_eq : ∀ {i : I} {p : ι}, i ∈ P p → partOf i = p := fun {i p} hip ↦ by
    by_contra hne; exact (hdisj (partOf i) p hne).le_bot ⟨hmem_part i, hip⟩
  have hy_part : ∀ {a : I} {p q : ι} (hp : a ∈ P p) (hq : p = q) k,
      (sol_p p).y ⟨a, hp⟩ k = (sol_p q).y ⟨a, hq ▸ hp⟩ k := by rintro a p _ hp rfl k; rfl
  have hze_part : ∀ {a b : I} {p q : ι} (ha : a ∈ P p) (hb : b ∈ P p) (hq : p = q) ed,
      (sol_p p).zEdge ⟨a, ha⟩ ⟨b, hb⟩ ed = (sol_p q).zEdge ⟨a, hq ▸ ha⟩ ⟨b, hq ▸ hb⟩ ed := by
    rintro a b p _ ha hb rfl ed; rfl
  have hzn_part : ∀ {a b : I} {p q : ι} (ha : a ∈ P p) (hb : b ∈ P p) (hq : p = q) n,
      (sol_p p).zNode ⟨a, ha⟩ ⟨b, hb⟩ n = (sol_p q).zNode ⟨a, hq ▸ ha⟩ ⟨b, hq ▸ hb⟩ n := by
    rintro a b p _ ha hb rfl n; rfl
  have hzs_part : ∀ {a : I} {p q : ι} (ha : a ∈ P p) (hq : p = q) n l,
      (sol_p p).zSlot ⟨a, ha⟩ n l = (sol_p q).zSlot ⟨a, hq ▸ ha⟩ n l := by
    rintro a p _ ha rfl n l; rfl
  have hlen_i : ∀ i {k}, k < f i → x_a.posIdx i + k < paths.len i := fun i {k} hk ↦ by
    have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega
  have hex_T : ∀ p : ι, ∃ T : ℝ, 0 ≤ T ∧ ∀ (i : {i : I // i ∈ P p}) k (hk : k < f i.1),
      (sol_p p).y i k + stageTravelTime paths x_a i.1 k (hlen_i i.1 hk) ≤ T := fun p ↦
    y_le_arr_of_isFeasible (isValidState_restrict (P p) hx_a.valid) (hsol_p p)
  let T : ι → ℝ := fun p ↦ Classical.choose (hex_T p)
  have hT_nonneg : ∀ p, 0 ≤ T p := fun p ↦ (Classical.choose_spec (hex_T p)).1
  have hT_bound : ∀ p (i : {i : I // i ∈ P p}) k (hk : k < f i.1),
      (sol_p p).y i k + stageTravelTime paths x_a i.1 k (hlen_i i.1 hk) ≤ T p :=
    fun p ↦ (Classical.choose_spec (hex_T p)).2
  let B : ℝ := ∑ p : ι, T p
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun p _ ↦ hT_nonneg p
  have hT_le_B : ∀ p, T p ≤ B := fun p ↦
    Finset.single_le_sum (fun q _ ↦ hT_nonneg q) (Finset.mem_univ p)
  let sol : Schedule I N E := {
    y := fun i k ↦ (rk (partOf i) : ℝ) * B + (sol_p (partOf i)).y ⟨i, hmem_part i⟩ k
    zEdge := fun i j ed ↦ if h : partOf i = partOf j then
      (sol_p (partOf i)).zEdge ⟨i, hmem_part i⟩ ⟨j, h ▸ hmem_part j⟩ ed
      else decide (rk (partOf i) < rk (partOf j))
    zNode := fun i j n ↦ if h : partOf i = partOf j then
      (sol_p (partOf i)).zNode ⟨i, hmem_part i⟩ ⟨j, h ▸ hmem_part j⟩ n
      else if x_a.currentNode paths i = n then true
      else if x_a.currentNode paths j = n then false else decide (rk (partOf i) < rk (partOf j))
    zSlot := fun i n l ↦ (sol_p (partOf i)).zSlot ⟨i, hmem_part i⟩ n l
  }
  have hzNode_eq : ∀ {i j n} (hp : partOf i = partOf j),
      sol.zNode i j n = (sol_p (partOf i)).zNode ⟨i, hmem_part i⟩ ⟨j, hp ▸ hmem_part j⟩ n :=
    fun hp ↦ by dsimp only [sol]; split_ifs; rfl
  have hzNode_initL : ∀ {i j}, partOf i ≠ partOf j →
      sol.zNode i j (x_a.currentNode paths i) = true := fun {i j} hp ↦ by
    dsimp only [sol]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hp),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hzNode_initR : ∀ {i j}, partOf i ≠ partOf j →
      x_a.currentNode paths i ≠ x_a.currentNode paths j →
      sol.zNode i j (x_a.currentNode paths j) = false := fun {i j} hp hneq ↦ by
    dsimp only [sol]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hp),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hzNode_ne : ∀ {i j n}, partOf i ≠ partOf j → x_a.currentNode paths i ≠ n →
      x_a.currentNode paths j ≠ n → sol.zNode i j n = decide (rk (partOf i) < rk (partOf j)) := by
    intro i j n hp hni hnj; dsimp only [sol]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hp),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hni), ite_eq_right_iff.mpr (fun h ↦ absurd h hnj)]
  let R : ℕ := Finset.univ.sup rk + 1
  have hrk_lt_R : ∀ p, rk p < R := fun p ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))
  let M : ℝ := (R : ℝ) * B
  have hy_bound_all : ∀ i k (hk : k < f i),
      sol.y i k + stageTravelTime paths x_a i k (hlen_i i hk) ≤
        ((rk (partOf i) + 1 : ℕ) : ℝ) * B := by
    intro i k hk; have hTi := hT_bound (partOf i) ⟨i, hmem_part i⟩ k hk
    have hTB := hT_le_B (partOf i); dsimp only [sol]; push_cast; linarith
  have hy_bound_M : ∀ i k (hk : k < f i),
      sol.y i k + stageTravelTime paths x_a i k (hlen_i i hk) ≤ M := fun i k hk ↦ by
    have h1 := hy_bound_all i k hk
    have hle : ((rk (partOf i) + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrk_lt_R (partOf i)
    linarith [mul_le_mul_of_nonneg_right hle hB_nonneg]
  have hcross_le : ∀ {i j} (hrk_lt : rk (partOf i) < rk (partOf j))
      {ki} (hki : ki < f i) {kj} (hkj : kj < f j),
      sol.y i ki + stageTravelTime paths x_a i ki (hlen_i i hki) ≤ sol.y j kj := by
    intro i j hrk_lt ki hki kj hkj; have h1 := hy_bound_all i ki hki
    have h2 : ((rk (partOf i) + 1 : ℕ) : ℝ) * B ≤ (rk (partOf j) : ℝ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hrk_lt) hB_nonneg
    have h0j := (hsol_p (partOf j)).y_nonneg ⟨j, hmem_part j⟩ kj hkj
    dsimp only [sol] at h1 ⊢; linarith
  have hbt : boolToReal true = 1 := rfl; have hbf : boolToReal false = 0 := rfl
  have hfeas_sol : IsFeasibleSchedule paths x_a f M sol := isFeasibleSchedule_of_bigM_bound
    hf.horizon_valid
    (fun i k hk ↦ by
      dsimp only [sol]
      have h1 : 0 ≤ (rk (partOf i) : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB_nonneg
      linarith [(hsol_p (partOf i)).y_nonneg ⟨i, hmem_part i⟩ k hk])
    (fun i hi ↦ by exfalso; rw [hx_a.all_atNode i] at hi; cases hi)
    (fun i k hk ↦ by
      dsimp only [sol]; have hs := (hsol_p (partOf i)).sequentiality ⟨i, hmem_part i⟩ k hk
      change _ + stageTravelTime paths x_a i k _ ≤ _ at hs; linarith)
    (fun i j hij ki hki kj hkj ed hc ↦ by
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_, hy_bound_M j kj hkj, hy_bound_M i ki hki⟩
      · dsimp only [sol] at hz; split_ifs at hz with hpart
        · obtain ⟨_, hec2⟩ := (hsol_p (partOf i)).edge_conflicts ⟨i, hmem_part i⟩
            ⟨j, hpart ▸ hmem_part j⟩ hij ki hki kj hkj ed hc
          change (sol_p (partOf i)).y ⟨i, hmem_part i⟩ ki +
              stageTravelTime paths x_a i ki (hlen_i i hki) - M_p (partOf i) * (1 - boolToReal
                ((sol_p (partOf i)).zEdge ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩ ed)) ≤
              (sol_p (partOf i)).y ⟨j, hpart ▸ hmem_part j⟩ kj at hec2
          rw [hz, hbt] at hec2; rw [← hy_part (hmem_part j) hpart.symm kj] at hec2
          have hj_rk : rk (partOf i) = rk (partOf j) := congrArg rk hpart
          dsimp only [sol]; rw [hj_rk]; linarith
        · exact hcross_le (by simpa using hz) hki hkj
      · dsimp only [sol] at hz; split_ifs at hz with hpart
        · obtain ⟨hec1, _⟩ := (hsol_p (partOf i)).edge_conflicts ⟨i, hmem_part i⟩
            ⟨j, hpart ▸ hmem_part j⟩ hij ki hki kj hkj ed hc
          change (sol_p (partOf i)).y ⟨j, hpart ▸ hmem_part j⟩ kj +
              stageTravelTime paths x_a j kj (hlen_i j hkj) - M_p (partOf i) * boolToReal
                ((sol_p (partOf i)).zEdge ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩ ed) ≤
              (sol_p (partOf i)).y ⟨i, hmem_part i⟩ ki at hec1
          rw [hz, hbf] at hec1; rw [← hy_part (hmem_part j) hpart.symm kj] at hec1
          have hj_rk : rk (partOf i) = rk (partOf j) := congrArg rk hpart
          dsimp only [sol]; rw [hj_rk]; linarith
        · have hnot : ¬ rk (partOf i) < rk (partOf j) := by simpa using hz
          have hne : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
          exact hcross_le (by omega) hkj hki)
    (fun i j _ hi ↦ by exfalso; rw [hx_a.all_atNode i] at hi; cases hi)
    (fun i j _ hj ↦ by exfalso; rw [hx_a.all_atNode j] at hj; cases hj)
    (fun i k hk hnt ↦ (hsol_p (partOf i)).slot_unique ⟨i, hmem_part i⟩ k hk hnt)
    (fun i hi hnt ↦ (hsol_p (partOf i)).init_slot ⟨i, hmem_part i⟩ hi hnt)
    (fun i j hij hi hnt kj hkj0 hkj hnode ↦ by
      by_cases hpart : partOf i = partOf j
      · rw [hzNode_eq hpart]; exact (hsol_p (partOf i)).init_node_left ⟨i, hmem_part i⟩
          ⟨j, hpart ▸ hmem_part j⟩ hij hi hnt kj hkj0 hkj hnode
      · exact hzNode_initL hpart)
    (fun i j hij hj hnt ki hki0 hki hnode ↦ by
      by_cases hpart : partOf i = partOf j
      · rw [hzNode_eq hpart]; exact (hsol_p (partOf i)).init_node_right ⟨i, hmem_part i⟩
          ⟨j, hpart ▸ hmem_part j⟩ hij hj hnt ki hki0 hki hnode
      · have hneq : x_a.currentNode paths i ≠ x_a.currentNode paths j := fun heq ↦ by
          have hle : x_a.posIdx i + ki ≤ paths.len i := by
            have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega
          have := paths.nodeAt_inj (hx_a.valid.posIdx_le i) hle (heq.trans hnode.symm); omega
        exact hzNode_initR hpart hneq)
    (fun i j hij ki hki0 hki kj hkj0 hkj hnode hnt l hl ↦ by
      set n := paths.nodeAt i (x_a.posIdx i + ki)
      have hBi : sol.y i ki ≤ M := by
        linarith [hy_bound_M i ki hki, stageTravelTime_pos hx_a.valid (hlen_i i hki)]
      have hBj : sol.y j kj ≤ M := by
        linarith [hy_bound_M j kj hkj, stageTravelTime_pos hx_a.valid (hlen_i j hkj)]
      refine ⟨fun hzi hzj ↦ ?_, hBi, hBj⟩
      have hnei : x_a.currentNode paths i ≠ n := fun heq ↦ by
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le i)
          (by have := hlen_i i hki; omega) heq; omega
      have hnej : x_a.currentNode paths j ≠ n := fun heq ↦ by
        have := paths.nodeAt_inj (hx_a.valid.posIdx_le j) (by have := hlen_i j hkj; omega)
          (heq.trans hnode.symm); omega
      dsimp only [sol] at hzi hzj; by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm n l ▸ hzj
        have hnc := (hsol_p (partOf i)).node_conflicts ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩
          hij ki hki0 hki kj hkj0 hkj hnode hnt l hl
        have hn' : (paths.restrict (P (partOf i))).nodeAt ⟨i, hmem_part i⟩
            ((x_a.restrict (P (partOf i))).posIdx ⟨i, hmem_part i⟩ + ki) = n := rfl
        rw [hn'] at hnc
        have hj_rk : rk (partOf i) = rk (partOf j) := congrArg rk hpart
        refine ⟨fun hzn ↦ ?_, fun hzn ↦ ?_⟩
        · have hle := hnc.1; rw [hzNode_eq hpart] at hzn; rw [hzn, hzi, hzj', hbt] at hle
          rw [← hy_part (hmem_part j) hpart.symm (kj - 1)] at hle
          dsimp only [sol]; rw [hj_rk]; linarith
        · have hle := hnc.2; rw [hzNode_eq hpart] at hzn; rw [hzn, hzi, hzj', hbt, hbf] at hle
          rw [← hy_part (hmem_part j) hpart.symm kj] at hle
          dsimp only [sol]; rw [hj_rk]; linarith
      · have hzn_eq := hzNode_ne hpart hnei hnej
        have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        refine ⟨fun hzn ↦ ?_, fun hzn ↦ ?_⟩
        · rw [hzn_eq] at hzn
          have hc := hcross_le (by simpa using hzn : rk (partOf i) < rk (partOf j)) hki
            (by omega : kj - 1 < f j)
          linarith [stageTravelTime_pos hx_a.valid (hlen_i i hki)]
        · rw [hzn_eq] at hzn; have hnot : ¬ rk (partOf i) < rk (partOf j) := by simpa using hzn
          have hc := hcross_le (by omega : rk (partOf j) < rk (partOf i)) hkj
            (by omega : ki - 1 < f i)
          linarith [stageTravelTime_pos hx_a.valid (hlen_i j hkj)])
    (mul_nonneg (Nat.cast_nonneg _) hB_nonneg)
    (fun i j hij hi hnt kj hkj0 hkj hnode l hl hzi hzj ↦ by
      by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm (x_a.currentNode paths i) l ▸ hzj
        have hnil := (hsol_p (partOf i)).node_init_left ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩
          hij hi hnt kj hkj0 hkj hnode l hl hzi hzj'
        have hj_rk : rk (partOf i) = rk (partOf j) := congrArg rk hpart
        have hle := hnil.2; rw [← hy_part (hmem_part j) hpart.symm (kj - 1)] at hle
        exact ⟨hnil.1, by dsimp only [sol]; rw [hj_rk]; linarith⟩
      · have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        rcases lt_or_gt_of_ne hne_rk with hrk_lt | hrk_gt
        · have hfi_pos : 0 < f i := by
            by_contra h0; have h0' : f i = 0 := by omega
            have ht := hterm_lt (partOf i) (partOf j) hrk_lt i (hmem_part i)
            rw [h0', Nat.add_zero] at ht
            change net.isTerminal (x_a.currentNode paths i) = true at ht; rw [hnt] at ht; cases ht
          have hc := hcross_le hrk_lt hfi_pos (by omega : kj - 1 < f j)
          exact ⟨hfi_pos, by linarith [stageTravelTime_pos hx_a.valid (hlen_i i hfi_pos)]⟩
        · exfalso
          have huniq := (hsol_p (partOf i)).slot_unique ⟨i, hmem_part i⟩ 0 (Nat.zero_le _) hnt
          have hl_eq := huniq.unique ⟨hl, hzi⟩ ⟨(hx_a.valid.atNode_spec i hi).2 hnt,
            (hsol_p (partOf i)).init_slot ⟨i, hmem_part i⟩ hi hnt⟩
          have hbad := hcompat_lt (partOf j) (partOf i) hrk_gt ⟨j, hmem_part j⟩ ⟨i, hmem_part i⟩ kj
            hkj.le hnode hnt
          rw [← hl_eq] at hbad
          change (sol_p (partOf j)).zSlot ⟨j, hmem_part j⟩ (x_a.currentNode paths i) l = true at hzj
          rw [hzj] at hbad; cases hbad)
    (fun i j hij hj hnt ki hki0 hki hnode l hl hzi hzj ↦ by
      by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm (x_a.currentNode paths j) l ▸ hzj
        have hnir := (hsol_p (partOf i)).node_init_right ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩
          hij hj hnt ki hki0 hki hnode l hl hzi hzj'
        have hj_rk : rk (partOf i) = rk (partOf j) := congrArg rk hpart
        have hle := hnir.2; rw [← hy_part (hmem_part j) hpart.symm 0] at hle
        exact ⟨hnir.1, by dsimp only [sol]; rw [hj_rk]; linarith⟩
      · have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        rcases lt_or_gt_of_ne hne_rk with hrk_lt | hrk_gt
        · exfalso
          have huniq := (hsol_p (partOf j)).slot_unique ⟨j, hmem_part j⟩ 0 (Nat.zero_le _) hnt
          have hl_eq := huniq.unique ⟨hl, hzj⟩ ⟨(hx_a.valid.atNode_spec j hj).2 hnt,
            (hsol_p (partOf j)).init_slot ⟨j, hmem_part j⟩ hj hnt⟩
          have hbad := hcompat_lt (partOf i) (partOf j) hrk_lt ⟨i, hmem_part i⟩ ⟨j, hmem_part j⟩ ki
            hki.le hnode hnt
          rw [← hl_eq] at hbad
          change (sol_p (partOf i)).zSlot ⟨i, hmem_part i⟩ (x_a.currentNode paths j) l = true at hzi
          rw [hzi] at hbad; cases hbad
        · have hfj_pos : 0 < f j := by
            by_contra h0; have h0' : f j = 0 := by omega
            have ht := hterm_lt (partOf j) (partOf i) hrk_gt j (hmem_part j)
            rw [h0', Nat.add_zero] at ht
            change net.isTerminal (x_a.currentNode paths j) = true at ht; rw [hnt] at ht; cases ht
          have hc := hcross_le hrk_gt hfj_pos (by omega : ki - 1 < f i)
          exact ⟨hfj_pos, by linarith [stageTravelTime_pos hx_a.valid (hlen_i j hfj_pos)]⟩)
    (fun i j hij hfi hnt kj hkj hnode l hl hzi hzj ↦ by
      by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm (paths.nodeAt i (x_a.posIdx i + f i)) l ▸ hzj
        obtain ⟨hzn, hle⟩ := (hsol_p (partOf i)).node_term_left ⟨i, hmem_part i⟩
          ⟨j, hpart ▸ hmem_part j⟩ hij hfi hnt kj hkj hnode l hl hzi hzj'
        rw [← hy_part (hmem_part j) hpart.symm kj] at hle
        exact ⟨by rw [hzNode_eq hpart]; exact hzn,
          by dsimp only [sol]; rw [congrArg rk hpart]; linarith⟩
      · have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        rcases lt_or_gt_of_ne hne_rk with hrk_lt | hrk_gt
        · exfalso; have ht := hterm_lt (partOf i) (partOf j) hrk_lt i (hmem_part i); rw [hnt] at ht
          cases ht
        · have hnei : x_a.currentNode paths i ≠ paths.nodeAt i (x_a.posIdx i + f i) := fun heq ↦ by
            have := paths.nodeAt_inj (hx_a.valid.posIdx_le i)
              (by have := (hf.horizon_valid i).1; rw [remLen_def] at this; omega) heq; omega
          have hc := hcross_le hrk_gt hkj (by omega : f i - 1 < f i)
          refine ⟨?_, by linarith [stageTravelTime_pos hx_a.valid (hlen_i j hkj)]⟩
          by_cases hnj : x_a.currentNode paths j = paths.nodeAt i (x_a.posIdx i + f i)
          · rw [← hnj]; exact hzNode_initR hpart (by rw [hnj]; exact hnei)
          · rw [hzNode_ne hpart hnei hnj]; exact decide_eq_false (Nat.not_lt_of_gt hrk_gt))
    (fun i j hij hfj hnt ki hki hnode l hl hzi hzj ↦ by
      by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm (paths.nodeAt j (x_a.posIdx j + f j)) l ▸ hzj
        obtain ⟨hzn, hle⟩ := (hsol_p (partOf i)).node_term_right ⟨i, hmem_part i⟩
          ⟨j, hpart ▸ hmem_part j⟩ hij hfj hnt ki hki hnode l hl hzi hzj'
        rw [← hy_part (hmem_part j) hpart.symm (f j - 1)] at hle
        exact ⟨by rw [hzNode_eq hpart]; exact hzn,
          by dsimp only [sol]; rw [congrArg rk hpart]; linarith⟩
      · have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        rcases lt_or_gt_of_ne hne_rk with hrk_lt | hrk_gt
        · have hnej : x_a.currentNode paths j ≠ paths.nodeAt j (x_a.posIdx j + f j) := fun heq ↦ by
            have := paths.nodeAt_inj (hx_a.valid.posIdx_le j)
              (by have := (hf.horizon_valid j).1; rw [remLen_def] at this; omega) heq; omega
          have hc := hcross_le hrk_lt hki (by omega : f j - 1 < f j)
          refine ⟨?_, by linarith [stageTravelTime_pos hx_a.valid (hlen_i i hki)]⟩
          by_cases hni : x_a.currentNode paths i = paths.nodeAt j (x_a.posIdx j + f j)
          · rw [← hni]; exact hzNode_initL hpart
          · rw [hzNode_ne hpart hni hnej]; exact decide_eq_true hrk_lt
        · exfalso; have ht := hterm_lt (partOf j) (partOf i) hrk_gt j (hmem_part j); rw [hnt] at ht
          cases ht)
    (fun i j hij hnode hnt l hl ⟨hzi, hzj⟩ ↦ by
      by_cases hpart : partOf i = partOf j
      · have hzj' := hzs_part (hmem_part j) hpart.symm (paths.nodeAt i (x_a.posIdx i + f i)) l ▸ hzj
        exact (hsol_p (partOf i)).node_term_both ⟨i, hmem_part i⟩ ⟨j, hpart ▸ hmem_part j⟩ hij
          hnode hnt l hl ⟨hzi, hzj'⟩
      · have hne_rk : rk (partOf i) ≠ rk (partOf j) := fun h ↦ hpart (hrk h)
        rcases lt_or_gt_of_ne hne_rk with hrk_lt | hrk_gt
        · have ht := hterm_lt (partOf i) (partOf j) hrk_lt i (hmem_part i); rw [hnt] at ht; cases ht
        · have ht := hterm_lt (partOf j) (partOf i) hrk_gt j (hmem_part j)
          rw [hnode, hnt] at ht; cases ht)
  exact ⟨M, sol, hfeas_sol, fun p ↦ ⟨
    fun i j ed ↦ by
      have hij := (hpart_eq i.2).trans (hpart_eq j.2).symm; dsimp only [sol]; split_ifs
      exact hze_part (hmem_part i.1) (‹_› ▸ hmem_part j.1) (hpart_eq i.2) ed,
    fun i j n ↦ by
      rw [hzNode_eq ((hpart_eq i.2).trans (hpart_eq j.2).symm)]
      exact hzn_part (hmem_part i.1) _ (hpart_eq i.2) n,
    fun i n l ↦ hzs_part (hmem_part i.1) (hpart_eq i.2) n l⟩⟩

/-- Valid subset extension with terminal-ending complement: given a safe state `x_a`, safe
horizon `f`, subset `S` whose complement `I \ S` ends at terminal nodes, and any feasible
sub-schedule `sol_S` for `\mathcal{P}_S(x_a|_S, f|_S)`, there exists a global feasible schedule
for `\mathcal{P}(x_a, f)` preserving all `(zEdge, zNode, zSlot)` decisions of `sol_S` on `S`. -/
theorem trainwise_subset_extend_of_terminal {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f) (S : Set I)
    (hterm : ∀ j, j ∉ S → net.isTerminal (paths.nodeAt j (x_a.posIdx j + f j)) = true)
    {M_S : ℝ} {sol_S : Schedule {i : I // i ∈ S} N E}
    (hsol_S : IsFeasibleSchedule (paths.restrict S) (x_a.restrict S) (fun i ↦ f i.1) M_S sol_S) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x_a f M sol ∧
      (∀ (i j : {i : I // i ∈ S}) e, sol.zEdge i.1 j.1 e = sol_S.zEdge i j e) ∧
      (∀ (i j : {i : I // i ∈ S}) n, sol.zNode i.1 j.1 n = sol_S.zNode i j n) ∧
      (∀ (i : {i : I // i ∈ S}) n l, sol.zSlot i.1 n l = sol_S.zSlot i n l) := by
  classical
  let T : Set I := {j : I | j ∉ S}
  let forbid : N → ℕ → Prop := fun n l ↦ ∃ i ∈ S, x_a.currentNode paths i = n ∧ x_a.slot i = l
  have hx_T := isSafeState_restrict T hx_a
  have hno_forbid : ∀ j : {j : I // j ∈ T},
      net.isTerminal ((x_a.restrict T).currentNode (paths.restrict T) j) = false →
      ¬ forbid ((x_a.restrict T).currentNode (paths.restrict T) j) ((x_a.restrict T).slot j) := by
    rintro ⟨j, hj⟩ hnt ⟨i, hi, hnode, hslot⟩
    change x_a.currentNode paths i = x_a.currentNode paths j at hnode
    change net.isTerminal (x_a.currentNode paths j) = false at hnt; rw [← hnode] at hnt
    exact hx_a.valid.slots_disjoint i j (fun h ↦ hj (h ▸ hi)) (hx_a.all_atNode i)
      (hx_a.all_atNode j) hnode hnt hslot
  have hfree_avail : ∀ n, net.isTerminal n = false →
      ∃ l ∈ availSlots net forbid n, ∀ j : {j : I // j ∈ T},
        (x_a.restrict T).currentNode (paths.restrict T) j = n → (x_a.restrict T).slot j ≠ l := by
    intro n hn; obtain ⟨l, hl, hfree⟩ := hx_a.free_slot n hn
    exact ⟨l, (mem_availSlots net forbid n l).mpr
      ⟨hl, fun ⟨i, _, hnode, hslot⟩ ↦ hfree i hnode hslot⟩, fun j hj ↦ hfree j.1 hj⟩
  have hterm_avail : ∀ n, net.isTerminal n = false →
      (Finset.univ.filter (fun j : {j : I // j ∈ T} ↦
        (paths.restrict T).nodeAt j ((x_a.restrict T).posIdx j + f j.1) = n)).card <
        (availSlots net forbid n).card := by
    intro n hn
    have hempty : Finset.univ.filter (fun j : {j : I // j ∈ T} ↦
        (paths.restrict T).nodeAt j ((x_a.restrict T).posIdx j + f j.1) = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro ⟨j, hj⟩ _ hEq
      have ht := hterm j hj; change paths.nodeAt j (x_a.posIdx j + f j) = n at hEq
      rw [hEq, hn] at ht; cases ht
    rw [hempty, Finset.card_empty]; obtain ⟨l, hl, _⟩ := hfree_avail n hn
    exact Finset.card_pos.mpr ⟨l, hl⟩
  obtain ⟨M_T, sol_T, hsol_T, havoid_T⟩ := exists_schedule_safe_to_safe_avoid_slots
    (paths.restrict T) hx_T (isSafeHorizon_restrict T hf) forbid hno_forbid hfree_avail hterm_avail
  let P : Bool → Set I := fun b ↦ if b then S else T
  let rk : Bool → ℕ := fun b ↦ if b then 1 else 0
  let M_p : Bool → ℝ := fun b ↦ if b then M_S else M_T
  let sol_p : (b : Bool) → Schedule {i : I // i ∈ P b} N E := fun | true => sol_S | false => sol_T
  have hfeas_p : ∀ b, IsFeasibleSchedule (paths.restrict (P b)) (x_a.restrict (P b))
      (fun i ↦ f i.1) (M_p b) (sol_p b) := by rintro (_ | _) <;> [exact hsol_T; exact hsol_S]
  have hrk_inj : Function.Injective rk := by rintro (_ | _) (_ | _) h <;> simp_all [rk]
  have hdisj : ∀ p q, p ≠ q → Disjoint (P p) (P q) := by
    rintro (_ | _) (_ | _) hpq <;> first | exact absurd rfl hpq |
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2 |
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
  have hcover : ⋃ p, P p = Set.univ := by
    ext i; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hi : i ∈ S <;> [exact ⟨true, hi⟩; exact ⟨false, hi⟩]
  obtain ⟨M, sol, hfeas, hagree⟩ := trainwise_ordered_partition paths hx_a hf P rk hrk_inj hdisj
    hcover hfeas_p
    (by
      rintro (_ | _) (_ | _) hlt i hi <;> [exact absurd hlt (by simp [rk]); exact hterm i hi;
        exact absurd hlt (by simp [rk]); exact absurd hlt (by simp [rk])])
    (by
      rintro (_ | _) (_ | _) hlt i j _ _ _ _ <;> [exact absurd hlt (by simp [rk]);
        exact havoid_T i (x_a.currentNode paths j.1) (x_a.slot j.1) ⟨j.1, j.2, rfl, rfl⟩;
        exact absurd hlt (by simp [rk]); exact absurd hlt (by simp [rk])])
  exact ⟨M, sol, hfeas, hagree true⟩

/-- Incremental train-wise decomposition along a finite monotone chain `S_seq` exhausting `I`:
extending frozen `(zEdge, zNode, zSlot)` decisions step-by-step from `S_seq 0` to a globally
feasible schedule for `\mathcal{P}(x_a, f)`. -/
theorem trainwise_incremental_chain_terminal {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f)
    (hterm : ∀ i, net.isTerminal (paths.nodeAt i (x_a.posIdx i + f i)) = true)
    {m : ℕ} (S_seq : Fin (m + 1) → Set I)
    (hmono : ∀ r : Fin m, S_seq r.castSucc ⊆ S_seq r.succ)
    (huniv : S_seq ⟨m, Nat.lt_succ_self m⟩ = Set.univ)
    {M₀ : ℝ} {sol₀ : Schedule {i : I // i ∈ S_seq 0} N E}
    (hsol₀ : IsFeasibleSchedule (paths.restrict (S_seq 0)) (x_a.restrict (S_seq 0))
      (fun i ↦ f i.1) M₀ sol₀) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x_a f M sol ∧
      (∀ (i j : {i : I // i ∈ S_seq 0}) e, sol.zEdge i.1 j.1 e = sol₀.zEdge i j e) ∧
      (∀ (i j : {i : I // i ∈ S_seq 0}) n, sol.zNode i.1 j.1 n = sol₀.zNode i j n) ∧
      (∀ (i : {i : I // i ∈ S_seq 0}) n l, sol.zSlot i.1 n l = sol₀.zSlot i n l) := by
  classical
  have hchain : ∀ (k : ℕ) (hk : k ≤ m), S_seq 0 ⊆ S_seq ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      ∃ M : ℝ, ∃ sol : Schedule {i : I // i ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩} N E,
        IsFeasibleSchedule (paths.restrict (S_seq ⟨k, Nat.lt_succ_of_le hk⟩))
          (x_a.restrict (S_seq ⟨k, Nat.lt_succ_of_le hk⟩)) (fun i ↦ f i.1) M sol ∧
        (∀ (i j : {i : I // i ∈ S_seq 0}) (hi : i.1 ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩)
          (hj : j.1 ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩) e,
          sol.zEdge ⟨i.1, hi⟩ ⟨j.1, hj⟩ e = sol₀.zEdge i j e) ∧
        (∀ (i j : {i : I // i ∈ S_seq 0}) (hi : i.1 ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩)
          (hj : j.1 ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩) n,
          sol.zNode ⟨i.1, hi⟩ ⟨j.1, hj⟩ n = sol₀.zNode i j n) ∧
        (∀ (i : {i : I // i ∈ S_seq 0}) (hi : i.1 ∈ S_seq ⟨k, Nat.lt_succ_of_le hk⟩) n l,
          sol.zSlot ⟨i.1, hi⟩ n l = sol₀.zSlot i n l) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ h ↦ h, M₀, sol₀, hsol₀,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    | succ k ih =>
      intro hk; let S_prev := S_seq ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      let S_next := S_seq ⟨k + 1, Nat.lt_succ_of_le hk⟩
      obtain ⟨hsub0, M_k, sol_k, hfeas_k, ihze, ihzn, ihzs⟩ := ih (Nat.le_of_succ_le hk)
      have hsub : S_prev ⊆ S_next := hmono ⟨k, by omega⟩
      let S' : Set {i : I // i ∈ S_next} := {i | i.1 ∈ S_prev}
      let e : {i : {i : I // i ∈ S_next} // i ∈ S'} ≃ {i : I // i ∈ S_prev} :=
        ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun i ↦ ⟨⟨i.1, hsub i.2⟩, i.2⟩,
          fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      let sol_prev' : Schedule {i : {i : I // i ∈ S_next} // i ∈ S'} N E :=
        ⟨fun i r ↦ sol_k.y (e i) r, fun i j ed ↦ sol_k.zEdge (e i) (e j) ed,
          fun i j n ↦ sol_k.zNode (e i) (e j) n, fun i n l ↦ sol_k.zSlot (e i) n l⟩
      have hfeas_prev' : IsFeasibleSchedule ((paths.restrict S_next).restrict S')
          ((x_a.restrict S_next).restrict S') (fun i ↦ f i.1.1) M_k sol_prev' :=
        isFeasibleSchedule_of_equiv sol_prev' e hfeas_k (fun h ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      obtain ⟨M_n, sol_n, hfeas_n, hze_n, hzn_n, hzs_n⟩ := trainwise_subset_extend_of_terminal
        (paths.restrict S_next) (isSafeState_restrict S_next hx_a)
        (isSafeHorizon_restrict S_next hf) S' (fun j _ ↦ hterm j.1) hfeas_prev'
      refine ⟨fun i hi ↦ hsub (hsub0 hi), M_n, sol_n, hfeas_n,
        fun i j hi hj ed ↦ (hze_n ⟨⟨i.1, hi⟩, hsub0 i.2⟩ ⟨⟨j.1, hj⟩, hsub0 j.2⟩ ed).trans
          (ihze i j (hsub0 i.2) (hsub0 j.2) ed),
        fun i j hi hj n ↦ (hzn_n ⟨⟨i.1, hi⟩, hsub0 i.2⟩ ⟨⟨j.1, hj⟩, hsub0 j.2⟩ n).trans
          (ihzn i j (hsub0 i.2) (hsub0 j.2) n),
        fun i hi n l ↦ (hzs_n ⟨⟨i.1, hi⟩, hsub0 i.2⟩ n l).trans (ihzs i (hsub0 i.2) n l)⟩
  obtain ⟨hsubm, M_m, sol_m, hfeas_m, hze_m, hzn_m, hzs_m⟩ := hchain m le_rfl
  let e : I ≃ {i : I // i ∈ S_seq ⟨m, Nat.lt_succ_self m⟩} :=
    ⟨fun i ↦ ⟨i, huniv ▸ Set.mem_univ i⟩, fun i ↦ i.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let sol : Schedule I N E := ⟨fun i k ↦ sol_m.y (e i) k, fun i j ed ↦ sol_m.zEdge (e i) (e j) ed,
    fun i j n ↦ sol_m.zNode (e i) (e j) n, fun i n l ↦ sol_m.zSlot (e i) n l⟩
  have hfull : IsFeasibleSchedule paths x_a f M_m sol := isFeasibleSchedule_of_equiv sol e hfeas_m
    (fun h ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨M_m, sol, hfull, fun i j ed ↦ hze_m i j (hsubm i.2) (hsubm j.2) ed,
    fun i j n ↦ hzn_m i j (hsubm i.2) (hsubm j.2) n, fun i n l ↦ hzs_m i (hsubm i.2) n l⟩

/-- Partitioned train-wise decomposition under terminal-ending horizons and initial-slot
compatibility: given a finite partition `P` of `I` on a safe state `x_a` and terminal-ending safe
horizon `f`, if each partition sub-schedule `sol_p` avoids the initial slots `x_a.slot j` of
trains `j ∉ P p`, then there exists a global feasible schedule for `\mathcal{P}(x_a, f)`
simultaneously agreeing with every `sol_p` on `(zEdge, zNode, zSlot)`. -/
theorem trainwise_partition_slot_compatible {I N E ι : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] [Finite ι] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x_a : SystemState I} (hx_a : IsSafeState paths x_a)
    {f : I → ℕ} (hf : IsSafeHorizon paths x_a f)
    (hterm : ∀ i, net.isTerminal (paths.nodeAt i (x_a.posIdx i + f i)) = true)
    (P : ι → Set I) (hdisj : ∀ p q, p ≠ q → Disjoint (P p) (P q)) (hcover : ⋃ p, P p = Set.univ)
    {M_p : ι → ℝ} {sol_p : (p : ι) → Schedule {i : I // i ∈ P p} N E}
    (hsol_p : ∀ p, IsFeasibleSchedule (paths.restrict (P p)) (x_a.restrict (P p))
      (fun i ↦ f i.1) (M_p p) (sol_p p))
    (hcompat : ∀ p (i : {i : I // i ∈ P p}) j, j ∉ P p → ∀ k ≤ f i.1,
      paths.nodeAt i.1 (x_a.posIdx i.1 + k) = x_a.currentNode paths j →
      net.isTerminal (x_a.currentNode paths j) = false →
      (sol_p p).zSlot i (x_a.currentNode paths j) (x_a.slot j) = false) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x_a f M sol ∧
      ∀ p, (∀ (i j : {i : I // i ∈ P p}) e, sol.zEdge i.1 j.1 e = (sol_p p).zEdge i j e) ∧
        (∀ (i j : {i : I // i ∈ P p}) n, sol.zNode i.1 j.1 n = (sol_p p).zNode i j n) ∧
        (∀ (i : {i : I // i ∈ P p}) n l, sol.zSlot i.1 n l = (sol_p p).zSlot i n l) := by
  classical
  let instFι : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  exact trainwise_ordered_partition paths hx_a hf P (fun p ↦ (e p).1)
    (fun p q h ↦ e.injective (Fin.ext h)) hdisj hcover hsol_p (fun p _ _ i _ ↦ hterm i)
    (fun p q hlt i j k hk hnode hnt ↦ hcompat p i j.1
      (fun hm ↦ (hdisj p q (fun h ↦ by subst h; exact lt_irrefl _ hlt)).le_bot ⟨hm, j.2⟩)
      k hk hnode hnt)

/-! #### Suffix Train-Wise Decomposition from Any Valid Non-Deadlocked State -/

/-- Agreement of a global schedule `sol` with a prefix schedule `sol_pre` on `[0, f)`. -/
def PreservesPrefix {I N E : Type*} {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) (sol_pre sol : Schedule I N E) : Prop :=
  (∀ i k, k < f i → sol.y i k = sol_pre.y i k) ∧
  (∀ i j e, prefixUsesEdge paths x f i e → prefixUsesEdge paths x f j e →
    sol.zEdge i j e = sol_pre.zEdge i j e) ∧
  (∀ i j n, prefixUsesNode paths x f i n → prefixUsesNode paths x f j n →
    sol.zNode i j n = sol_pre.zNode i j n) ∧
  (∀ i n l, prefixUsesNode paths x f i n → sol.zSlot i n l = sol_pre.zSlot i n l)

lemma preservesPrefix_def {I N E : Type*} {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) (sol_pre sol : Schedule I N E) :
    PreservesPrefix paths x f sol_pre sol ↔ (∀ i k, k < f i → sol.y i k = sol_pre.y i k) ∧
      (∀ i j e, prefixUsesEdge paths x f i e → prefixUsesEdge paths x f j e →
        sol.zEdge i j e = sol_pre.zEdge i j e) ∧
      (∀ i j n, prefixUsesNode paths x f i n → prefixUsesNode paths x f j n →
        sol.zNode i j n = sol_pre.zNode i j n) ∧
      (∀ i n l, prefixUsesNode paths x f i n → sol.zSlot i n l = sol_pre.zSlot i n l) := Iff.rfl

/-- Agreement of a global schedule `sol` with a suffix sub-fleet schedule `sol_S` on edges and
nodes outside the prefix `[0, f)`. -/
def PreservesSuffixSub {I N E : Type*} {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) (S : Set I) (sol_S : Schedule {i : I // i ∈ S} N E)
    (sol : Schedule I N E) : Prop :=
  (∀ (i j : {i : I // i ∈ S}) e, ¬ prefixUsesEdge paths x f i.1 e →
    ¬ prefixUsesEdge paths x f j.1 e → sol.zEdge i.1 j.1 e = sol_S.zEdge i j e) ∧
  (∀ (i j : {i : I // i ∈ S}) n, ¬ prefixUsesNode paths x f i.1 n →
    ¬ prefixUsesNode paths x f j.1 n → sol.zNode i.1 j.1 n = sol_S.zNode i j n) ∧
  (∀ (i : {i : I // i ∈ S}) n l, ¬ prefixUsesNode paths x f i.1 n →
    sol.zSlot i.1 n l = sol_S.zSlot i n l)

lemma preservesSuffixSub_def {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ) (S : Set I)
    (sol_S : Schedule {i : I // i ∈ S} N E) (sol : Schedule I N E) :
    PreservesSuffixSub paths x f S sol_S sol ↔
      (∀ (i j : {i : I // i ∈ S}) e, ¬ prefixUsesEdge paths x f i.1 e →
        ¬ prefixUsesEdge paths x f j.1 e → sol.zEdge i.1 j.1 e = sol_S.zEdge i j e) ∧
      (∀ (i j : {i : I // i ∈ S}) n, ¬ prefixUsesNode paths x f i.1 n →
        ¬ prefixUsesNode paths x f j.1 n → sol.zNode i.1 j.1 n = sol_S.zNode i j n) ∧
      (∀ (i : {i : I // i ∈ S}) n l, ¬ prefixUsesNode paths x f i.1 n →
        sol.zSlot i.1 n l = sol_S.zSlot i n l) := Iff.rfl

private lemma extendSchedule_preservesPrefix {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (sol_pre sol_suf : Schedule I N E) (shift : ℝ) :
    PreservesPrefix paths x f sol_pre (extendSchedule paths x f sol_pre sol_suf shift) :=
  ⟨fun _ _ hk ↦ extendSchedule_y_lt _ _ _ _ _ _ hk,
   fun _ _ _ hi hj ↦ extendSchedule_zEdge_both_prefix _ _ _ _ _ _ hi hj,
   fun _ _ _ hi hj ↦ extendSchedule_zNode_both_prefix _ _ _ _ _ _ hi hj,
   fun _ _ _ hi ↦ extendSchedule_zSlot_prefix _ _ _ _ _ _ hi⟩

private lemma isSafeHorizon_suffix {I N E : Type*} [Fintype I] [DecidableEq N]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net} {x : SystemState I}
    {f f_ext : I → ℕ} (sol_pre : Schedule I N E) (hf_ext : IsSafeHorizon paths x f_ext)
    (hle : ∀ i, f i ≤ f_ext i)
    (hterm_ext : ∀ i, net.isTerminal (paths.nodeAt i (x.posIdx i + f_ext i)) = true) :
    let x_mid := terminalStateOfSchedule paths x f sol_pre
    let f_suf : I → ℕ := fun i ↦ f_ext i - f i
    IsSafeHorizon paths x_mid f_suf ∧
      ∀ i, net.isTerminal (paths.nodeAt i (x_mid.posIdx i + f_suf i)) = true := by
  intro x_mid f_suf
  refine ⟨{
    horizon_valid := fun i ↦ by
      have hrem := (hf_ext.horizon_valid i).1; rw [remLen_def] at hrem ⊢
      simp only [x_mid, terminalStateOfSchedule_posIdx, terminalStateOfSchedule_atNode]
      exact ⟨by dsimp [f_suf]; have := hle i; omega, fun h ↦ by cases h⟩
    terminal_cap := fun n hn ↦ by
      have heq : Finset.univ.filter (fun i ↦ paths.nodeAt i (x_mid.posIdx i + f_suf i) = n) =
          Finset.univ.filter (fun i ↦ paths.nodeAt i (x.posIdx i + f_ext i) = n) :=
        Finset.filter_congr fun i _ ↦ by
          have hpos : x_mid.posIdx i + f_suf i = x.posIdx i + f_ext i := by
            simp only [x_mid, terminalStateOfSchedule_posIdx, f_suf]; have := hle i; omega
          rw [hpos]
      rw [heq]; exact hf_ext.terminal_cap n hn
  }, fun i ↦ by
    have hpos : x_mid.posIdx i + f_suf i = x.posIdx i + f_ext i := by
      simp only [x_mid, terminalStateOfSchedule_posIdx, f_suf]; have := hle i; omega
    rw [hpos]; exact hterm_ext i⟩

/-- Suffix incremental train-wise decomposition from a prefix schedule `sol_pre` on safe horizon
`f` to any terminal-ending safe horizon `f_ext ≥ f`. -/
theorem trainwise_suffix_incremental {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f f_ext : I → ℕ} (hf : IsSafeHorizon paths x f)
    (hf_ext : IsSafeHorizon paths x f_ext) (hle : ∀ i, f i ≤ f_ext i)
    (hterm_ext : ∀ i, net.isTerminal (paths.nodeAt i (x.posIdx i + f_ext i)) = true)
    {M_pre : ℝ} {sol_pre : Schedule I N E} (hpre : IsFeasibleSchedule paths x f M_pre sol_pre)
    {m : ℕ} (S_seq : Fin (m + 1) → Set I) (hmono : ∀ r : Fin m, S_seq r.castSucc ⊆ S_seq r.succ)
    (huniv : S_seq ⟨m, Nat.lt_succ_self m⟩ = Set.univ)
    {M₀ : ℝ} {sol_S₀ : Schedule {i : I // i ∈ S_seq 0} N E}
    (hsol_S₀ : IsFeasibleSchedule (paths.restrict (S_seq 0))
      ((terminalStateOfSchedule paths x f sol_pre).restrict (S_seq 0))
      (fun i ↦ f_ext i.1 - f i.1) M₀ sol_S₀) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x f_ext M sol ∧
      PreservesPrefix paths x f sol_pre sol ∧
      PreservesSuffixSub paths x f (S_seq 0) sol_S₀ sol := by
  set f_suf : I → ℕ := fun i ↦ f_ext i - f i
  obtain ⟨hf_suf, hterm_suf⟩ := isSafeHorizon_suffix sol_pre hf_ext hle hterm_ext
  obtain ⟨M_suf, sol_suf, hsol_suf, hsuf_ze, hsuf_zn, hsuf_zs⟩ :=
    trainwise_incremental_chain_terminal paths (isSafeState_terminalStateOfSchedule hx hf hpre)
      hf_suf hterm_suf S_seq hmono huniv hsol_S₀
  obtain ⟨M, shift, _, _, hfeas⟩ := isFeasibleSchedule_extendSchedule hx hpre hsol_suf
  rw [show (fun i ↦ f i + f_suf i) = f_ext from
    funext fun i ↦ by dsimp [f_suf]; have := hle i; omega] at hfeas
  exact ⟨M, extendSchedule paths x f sol_pre sol_suf shift, hfeas,
    extendSchedule_preservesPrefix paths x f sol_pre sol_suf shift,
    ⟨fun i j e hi hj ↦ by
       rw [extendSchedule_zEdge_neither_prefix _ _ _ _ _ _ hi hj]; exact hsuf_ze i j e,
     fun i j n hi hj ↦ by
       rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hi hj]; exact hsuf_zn i j n,
     fun i n l hi ↦ by rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hi]; exact hsuf_zs i n l⟩⟩

/-- Suffix partitioned train-wise decomposition from a prefix schedule `sol_pre` on safe horizon
`f` to any terminal-ending safe horizon `f_ext ≥ f`. -/
theorem trainwise_suffix_partition {I N E ι : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    [Finite ι] {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f f_ext : I → ℕ} (hf : IsSafeHorizon paths x f)
    (hf_ext : IsSafeHorizon paths x f_ext) (hle : ∀ i, f i ≤ f_ext i)
    (hterm_ext : ∀ i, net.isTerminal (paths.nodeAt i (x.posIdx i + f_ext i)) = true)
    {M_pre : ℝ} {sol_pre : Schedule I N E} (hpre : IsFeasibleSchedule paths x f M_pre sol_pre)
    (P : ι → Set I) (hdisj : ∀ p q, p ≠ q → Disjoint (P p) (P q)) (hcover : ⋃ p, P p = Set.univ)
    {M_p : ι → ℝ} {sol_p : (p : ι) → Schedule {i : I // i ∈ P p} N E}
    (hsol_p : ∀ p, IsFeasibleSchedule (paths.restrict (P p))
      ((terminalStateOfSchedule paths x f sol_pre).restrict (P p))
      (fun i ↦ f_ext i.1 - f i.1) (M_p p) (sol_p p))
    (hcompat : ∀ p (i : {i : I // i ∈ P p}) j, j ∉ P p → ∀ k ≤ f_ext i.1 - f i.1,
      paths.nodeAt i.1 ((terminalStateOfSchedule paths x f sol_pre).posIdx i.1 + k) =
        (terminalStateOfSchedule paths x f sol_pre).currentNode paths j →
      net.isTerminal ((terminalStateOfSchedule paths x f sol_pre).currentNode paths j) = false →
      (sol_p p).zSlot i ((terminalStateOfSchedule paths x f sol_pre).currentNode paths j)
        ((terminalStateOfSchedule paths x f sol_pre).slot j) = false) :
    ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x f_ext M sol ∧
      PreservesPrefix paths x f sol_pre sol ∧
      ∀ p, PreservesSuffixSub paths x f (P p) (sol_p p) sol := by
  set f_suf : I → ℕ := fun i ↦ f_ext i - f i
  obtain ⟨hf_suf, hterm_suf⟩ := isSafeHorizon_suffix sol_pre hf_ext hle hterm_ext
  obtain ⟨M_suf, sol_suf, hsol_suf, hpart⟩ := trainwise_partition_slot_compatible paths
    (isSafeState_terminalStateOfSchedule hx hf hpre) hf_suf hterm_suf P hdisj hcover hsol_p hcompat
  obtain ⟨M, shift, _, _, hfeas⟩ := isFeasibleSchedule_extendSchedule hx hpre hsol_suf
  rw [show (fun i ↦ f i + f_suf i) = f_ext from
    funext fun i ↦ by dsimp [f_suf]; have := hle i; omega] at hfeas
  refine ⟨M, extendSchedule paths x f sol_pre sol_suf shift, hfeas,
    extendSchedule_preservesPrefix paths x f sol_pre sol_suf shift, fun p ↦ ?_⟩
  obtain ⟨hze, hzn, hzs⟩ := hpart p
  exact ⟨fun i j e hi hj ↦ by
      rw [extendSchedule_zEdge_neither_prefix _ _ _ _ _ _ hi hj]; exact hze i j e,
    fun i j n hi hj ↦ by
      rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hi hj]; exact hzn i j n,
    fun i n l hi ↦ by rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hi]; exact hzs i n l⟩

/-- End-to-end suffix train-wise decomposition from any valid non-deadlocked state `x`:
computing `f = alg2Horizon paths x` and a prefix schedule `sol_pre` reaching the safe
intermediate state `x_mid = terminalStateOfSchedule paths x f sol_pre`, every terminal-ending
safe extension `f_ext ≥ f` (such as `remLen paths x`) admits both incremental and
slot-compatible partitioned train-wise decompositions on `[f, f_ext]` preserving `sol_pre` on
`[0, f)`. -/
theorem trainwise_suffix_from_valid_state {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x) (hnd : IsNotDeadlocked paths x) :
    let f := alg2Horizon paths x
    IsSafeHorizon paths x f ∧
      ∃ M_pre : ℝ, ∃ sol_pre : Schedule I N E, IsFeasibleSchedule paths x f M_pre sol_pre ∧
        let x_mid := terminalStateOfSchedule paths x f sol_pre; IsSafeState paths x_mid ∧
        ∀ f_ext : I → ℕ, IsSafeHorizon paths x f_ext → (∀ i, f i ≤ f_ext i) →
          (∀ i, net.isTerminal (paths.nodeAt i (x.posIdx i + f_ext i)) = true) →
          (∀ (m : ℕ) (S_seq : Fin (m + 1) → Set I),
            (∀ r : Fin m, S_seq r.castSucc ⊆ S_seq r.succ) →
            S_seq ⟨m, Nat.lt_succ_self m⟩ = Set.univ →
            ∀ {M₀ : ℝ} {sol_S₀ : Schedule {i : I // i ∈ S_seq 0} N E},
              IsFeasibleSchedule (paths.restrict (S_seq 0)) (x_mid.restrict (S_seq 0))
                (fun i ↦ f_ext i.1 - f i.1) M₀ sol_S₀ →
              ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x f_ext M sol ∧
                PreservesPrefix paths x f sol_pre sol ∧
                PreservesSuffixSub paths x f (S_seq 0) sol_S₀ sol) ∧
          (∀ (k : ℕ) (P : Fin k → Set I), (∀ p q, p ≠ q → Disjoint (P p) (P q)) →
            ⋃ p, P p = Set.univ →
            ∀ {M_p : Fin k → ℝ} {sol_p : (p : Fin k) → Schedule {i : I // i ∈ P p} N E},
              (∀ p, IsFeasibleSchedule (paths.restrict (P p)) (x_mid.restrict (P p))
                (fun i ↦ f_ext i.1 - f i.1) (M_p p) (sol_p p)) →
              (∀ p (i : {i : I // i ∈ P p}) j, j ∉ P p → ∀ r ≤ f_ext i.1 - f i.1,
                paths.nodeAt i.1 (x_mid.posIdx i.1 + r) = x_mid.currentNode paths j →
                net.isTerminal (x_mid.currentNode paths j) = false →
                (sol_p p).zSlot i (x_mid.currentNode paths j) (x_mid.slot j) = false) →
              ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x f_ext M sol ∧
                PreservesPrefix paths x f sol_pre sol ∧
                ∀ p, PreservesSuffixSub paths x f (P p) (sol_p p) sol) := by
  intro f; have hf := isSafeHorizon_alg2Horizon paths hx
  obtain ⟨M_pre, sol_pre, hpre⟩ := (alg2Horizon_feasible_iff paths hx).mp hnd
  refine ⟨hf, M_pre, sol_pre, hpre, isSafeState_terminalStateOfSchedule hx hf hpre,
    fun f_ext hf_ext hle hterm_ext ↦
      ⟨fun m S_seq hmono huniv M₀ sol_S₀ hsol_S₀ ↦
          trainwise_suffix_incremental paths hx hf hf_ext hle hterm_ext hpre S_seq hmono huniv
            hsol_S₀,
       fun k P hdisj hcover M_p sol_p hsol_p hcompat ↦
          trainwise_suffix_partition paths hx hf hf_ext hle hterm_ext hpre P hdisj hcover hsol_p
            hcompat⟩⟩

end Papers.arxiv_2105_03924
