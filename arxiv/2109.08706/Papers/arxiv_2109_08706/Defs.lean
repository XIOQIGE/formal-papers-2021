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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Online Traffic Routing on Parallel Road Networks: Model, Relaxations, and Greedy Routing

This module formalizes under standard Lean axioms the foundational model of capacity-constrained
online traffic routing (OTR) on parallel road networks from Devansh Jalota, Dario Paccagnan,
Maximilian Schiffer, and Marco Pavone, *Online Traffic Routing: Deterministic Limits and
Data-driven Enhancements* (`arXiv:2109.08706v1`).

## Main declarations

- `Papers.arxiv_2109_08706.ParallelNetwork` and `Papers.arxiv_2109_08706.InputSequence`:
  capacity-constrained `M`-arc parallel networks with positive monotone travel times and `n`-user
  arrival sequences with positive values of time and strictly increasing arrival times starting at
  `0`.
- `Papers.arxiv_2109_08706.IsIdenticalUsers`, `Papers.arxiv_2109_08706.IsUnitValueOfTime`,
  and `Papers.arxiv_2109_08706.HasValueOfTimeBounds`: identical-user (`OTR-I`), unit-normalized,
  and bounded heterogeneous value-of-time regimes.
- `Papers.arxiv_2109_08706.IsFeasibleBinaryMatrix`,
  `Papers.arxiv_2109_08706.IsFeasibleAssignment`, and
  `Papers.arxiv_2109_08706.isFeasibleAssignment_iff_forall_time`: equivalence between the binary
  integer program, discrete arc assignments, and continuous-time arc capacity satisfaction across
  all `t : ℝ`.
- `Papers.arxiv_2109_08706.assignmentCost`, `Papers.arxiv_2109_08706.matrixCost`,
  `Papers.arxiv_2109_08706.arcUserCount`, and `Papers.arxiv_2109_08706.optCost`: travel cost
  objectives, arc user counts, optimal offline cost attainment, strict positivity, and scaling
  invariance.
- `Papers.arxiv_2109_08706.IsFeasibleFractional` and `Papers.arxiv_2109_08706.optFracCost`:
  fractional linear programming relaxation, continuous-time capacity equivalence, compact
  attainment, and lower bound `optFracCost_le_optCost`.
- `Papers.arxiv_2109_08706.OnlineRoutingAlg`, `Papers.arxiv_2109_08706.IsCompetitiveOn`,
  `Papers.arxiv_2109_08706.competitiveRatioOn`, and `Papers.arxiv_2109_08706.greedyAlg`:
  causal deterministic online routing algorithms, competitive ratio in `ℝ≥0∞`, and the greedy
  lowest-cost below-capacity routing algorithm together with its step characterization and
  slack-capacity feasibility guarantee.

## Source correspondence

- Section 1.1: `ParallelNetwork`,
  `InputSequence`, `IsIdenticalUsers`, `IsCompetitiveOn`, `competitiveRatioOn`.
- Section 1.1: `matrixCost`,
  `IsFeasibleBinaryMatrix`, `IsFeasibleAssignment`, `isFeasibleBinaryMatrix_binaryOfAssignment_iff`,
  `exists_assignment_of_isFeasibleBinaryMatrix`, `isFeasibleAssignment_iff_forall_time`, `optCost`.
- Section 3.1 and Appendix A.1: `arcUserCount`,
  `sum_arcUserCount`, `assignmentCost_eq_sum_arcUserCount_of_const`, `greedyRoute`, `greedyAlg`,
  `IsGreedyFeasible`, `isGreedyFeasible_iff_forall_avail`,
  `greedyRoute_priorLoad_lt_of_isGreedyFeasible`.
- Section 4.2: `IsFeasibleFractional`,
  `isFeasibleFractional_iff_forall_time`, `optFracCost`, `exists_opt_fractional`,
  `optFracCost_le_optCost`.
- Section 5.2: scaling homogeneity (`assignmentCost_scale`,
  `optCost_scale`, `ratio_scale_eq`) and slack-capacity feasibility
  (`isGreedyFeasible_of_slack_capacity`).

## Formalization Notes

- Offline feasibility (`IsOfflineFeasible`) and greedy online feasibility (`IsGreedyFeasible`) are
  kept distinct: on arbitrary finite-capacity networks, an offline-feasible arrival sequence need
  not leave an arc below capacity at every arrival step under greedy routing unless an available
  arc exists at each step (`isGreedyFeasible_iff_forall_avail`), such as when some arc has capacity
  at least `n` (`isGreedyFeasible_of_slack_capacity`). Concrete finite-capacity counterexamples are
  established in `Papers/arxiv_2109_08706/WorstCase.lean`.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2109_08706

/-! ### Parallel road network and user input sequence carriers -/

/-- A capacity-constrained parallel road network with `M` parallel arcs ordered by nondecreasing
travel time. -/
@[ext]
structure ParallelNetwork (M : ℕ) where
  /-- Maximum number of users that may concurrently traverse each arc. -/
  capacity : Fin M → ℕ
  /-- Constant travel time required to traverse each arc. -/
  travelTime : Fin M → ℝ
  /-- Every arc has strictly positive travel time. -/
  travelTime_pos : ∀ a, 0 < travelTime a
  /-- Arcs are indexed in nondecreasing order of travel time. -/
  travelTime_mono : Monotone travelTime

/-- Every arc in a parallel road network has nonnegative travel time. -/
theorem ParallelNetwork.travelTime_nonneg {M : ℕ} (S : ParallelNetwork M) (a : Fin M) :
    0 ≤ S.travelTime a :=
  (S.travelTime_pos a).le

/-- The first arc in a nonempty parallel road network achieves the minimum travel time. -/
theorem ParallelNetwork.travelTime_zero_le {M : ℕ} (S : ParallelNetwork M) (hm : 0 < M)
    (a : Fin M) : S.travelTime ⟨0, hm⟩ ≤ S.travelTime a :=
  S.travelTime_mono (Fin.le_iff_val_le_val.mpr (Nat.zero_le a.val))

/-- Rescales all arc travel times of a parallel network by a positive factor `c_t > 0`, leaving arc
capacities unchanged. -/
noncomputable def ParallelNetwork.scale {M : ℕ} (S : ParallelNetwork M) (c_t : ℝ)
    (hc_t : 0 < c_t) : ParallelNetwork M where
  capacity := S.capacity
  travelTime a := c_t * S.travelTime a
  travelTime_pos a := mul_pos hc_t (S.travelTime_pos a)
  travelTime_mono _ _ hab := mul_le_mul_of_nonneg_left (S.travelTime_mono hab) hc_t.le

@[simp, grind =]
theorem ParallelNetwork.scale_capacity {M : ℕ} (S : ParallelNetwork M) (c_t : ℝ)
    (hc_t : 0 < c_t) : (S.scale c_t hc_t).capacity = S.capacity := by rfl

@[simp, grind =]
theorem ParallelNetwork.scale_travelTime {M : ℕ} (S : ParallelNetwork M) (c_t : ℝ)
    (hc_t : 0 < c_t) (a : Fin M) :
    (S.scale c_t hc_t).travelTime a = c_t * S.travelTime a := by rfl

/-- An arrival sequence of `n` users with strictly positive values of time and strictly increasing
arrival times starting at zero. -/
@[ext]
structure InputSequence (n : ℕ) where
  /-- Value of time of each arriving user. -/
  valueOfTime : Fin n → ℝ
  /-- Arrival time of each user into the network. -/
  arrivalTime : Fin n → ℝ
  /-- Every user has strictly positive value of time. -/
  valueOfTime_pos : ∀ i, 0 < valueOfTime i
  /-- Users arrive at strictly increasing points in time. -/
  arrivalTime_strictMono : StrictMono arrivalTime
  /-- When at least one user arrives, the first user arrives at time zero. -/
  arrivalTime_zero : ∀ h : 0 < n, arrivalTime ⟨0, h⟩ = 0

/-- Every user in an input sequence has nonnegative value of time. -/
theorem InputSequence.valueOfTime_nonneg {n : ℕ} (I : InputSequence n) (i : Fin n) :
    0 ≤ I.valueOfTime i :=
  (I.valueOfTime_pos i).le

/-- Every user in an input sequence arrives at a nonnegative time `0 ≤ τ_i`. -/
theorem InputSequence.arrivalTime_nonneg {n : ℕ} (I : InputSequence n) (i : Fin n) :
    0 ≤ I.arrivalTime i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [← I.arrivalTime_zero hn]
  exact I.arrivalTime_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))

@[simp, grind =]
theorem InputSequence.arrivalTime_lt_iff {n : ℕ} (I : InputSequence n) {i j : Fin n} :
    I.arrivalTime i < I.arrivalTime j ↔ i < j :=
  I.arrivalTime_strictMono.lt_iff_lt

@[simp, grind =]
theorem InputSequence.arrivalTime_le_iff {n : ℕ} (I : InputSequence n) {i j : Fin n} :
    I.arrivalTime i ≤ I.arrivalTime j ↔ i ≤ j :=
  I.arrivalTime_strictMono.le_iff_le

@[simp, grind =]
theorem InputSequence.arrivalTime_eq_iff {n : ℕ} (I : InputSequence n) {i j : Fin n} :
    I.arrivalTime i = I.arrivalTime j ↔ i = j :=
  I.arrivalTime_strictMono.injective.eq_iff

/-- Rescales an input sequence's values of time by `c_θ > 0` and arrival times by `c_t > 0`. -/
noncomputable def InputSequence.scale {n : ℕ} (I : InputSequence n) (c_θ c_t : ℝ)
    (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) : InputSequence n where
  valueOfTime i := c_θ * I.valueOfTime i
  arrivalTime i := c_t * I.arrivalTime i
  valueOfTime_pos i := mul_pos hc_θ (I.valueOfTime_pos i)
  arrivalTime_strictMono _ _ hij := mul_lt_mul_of_pos_left (I.arrivalTime_strictMono hij) hc_t
  arrivalTime_zero h := by simp [I.arrivalTime_zero h]

@[simp, grind =]
theorem InputSequence.scale_valueOfTime {n : ℕ} (I : InputSequence n) (c_θ c_t : ℝ)
    (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (i : Fin n) :
    (I.scale c_θ c_t hc_θ hc_t).valueOfTime i = c_θ * I.valueOfTime i := by rfl

@[simp, grind =]
theorem InputSequence.scale_arrivalTime {n : ℕ} (I : InputSequence n) (c_θ c_t : ℝ)
    (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (i : Fin n) :
    (I.scale c_θ c_t hc_θ hc_t).arrivalTime i = c_t * I.arrivalTime i := by rfl

/-- Replaces all user values of time in `I` with `1`, preserving all arrival times. -/
noncomputable def InputSequence.withUnitValueOfTime {n : ℕ} (I : InputSequence n) :
    InputSequence n where
  valueOfTime _ := 1
  arrivalTime := I.arrivalTime
  valueOfTime_pos _ := zero_lt_one
  arrivalTime_strictMono := I.arrivalTime_strictMono
  arrivalTime_zero := I.arrivalTime_zero

@[simp, grind =]
theorem InputSequence.withUnitValueOfTime_valueOfTime {n : ℕ} (I : InputSequence n) (i : Fin n) :
    I.withUnitValueOfTime.valueOfTime i = 1 := by rfl

@[simp, grind =]
theorem InputSequence.withUnitValueOfTime_arrivalTime {n : ℕ} (I : InputSequence n) :
    I.withUnitValueOfTime.arrivalTime = I.arrivalTime := by rfl

/-- Predicate stating that all arriving users share an identical value of time. -/
def IsIdenticalUsers {n : ℕ} (I : InputSequence n) : Prop :=
  ∀ i j, I.valueOfTime i = I.valueOfTime j

@[simp, grind =]
theorem isIdenticalUsers_iff {n : ℕ} {I : InputSequence n} :
    IsIdenticalUsers I ↔ ∀ i j, I.valueOfTime i = I.valueOfTime j := by rfl

/-- Every identical-user input sequence admits a single positive value of time shared by all
users. -/
theorem IsIdenticalUsers.exists_const {n : ℕ} {I : InputSequence n} (h : IsIdenticalUsers I) :
    ∃ θ > 0, ∀ i, I.valueOfTime i = θ := by
  by_cases hn : 0 < n
  · exact ⟨I.valueOfTime ⟨0, hn⟩, I.valueOfTime_pos ⟨0, hn⟩, fun i ↦ h i ⟨0, hn⟩⟩
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hn (Nat.zero_lt_of_lt i.isLt))⟩

/-- Predicate stating that every arriving user has normalized unit value of time `θ_i = 1`. -/
def IsUnitValueOfTime {n : ℕ} (I : InputSequence n) : Prop :=
  ∀ i, I.valueOfTime i = 1

theorem isUnitValueOfTime_iff {n : ℕ} {I : InputSequence n} :
    IsUnitValueOfTime I ↔ ∀ i, I.valueOfTime i = 1 := by rfl

/-- Unit value-of-time normalization implies that all users have identical values of time. -/
theorem IsUnitValueOfTime.isIdenticalUsers {n : ℕ} {I : InputSequence n}
    (h : IsUnitValueOfTime I) : IsIdenticalUsers I :=
  fun i j ↦ by rw [h i, h j]

/-- Applying `InputSequence.withUnitValueOfTime` produces a unit value-of-time sequence. -/
theorem InputSequence.isUnitValueOfTime_withUnitValueOfTime {n : ℕ} (I : InputSequence n) :
    IsUnitValueOfTime I.withUnitValueOfTime :=
  fun _ ↦ by simp

/-- Predicate stating that all user values of time lie within positive bounds `[θMin, θMax]`. -/
def HasValueOfTimeBounds {n : ℕ} (I : InputSequence n) (θMin θMax : ℝ) : Prop :=
  0 < θMin ∧ θMin ≤ θMax ∧ ∀ i, θMin ≤ I.valueOfTime i ∧ I.valueOfTime i ≤ θMax

@[simp, grind =]
theorem hasValueOfTimeBounds_iff {n : ℕ} {I : InputSequence n} {θMin θMax : ℝ} :
    HasValueOfTimeBounds I θMin θMax ↔
      0 < θMin ∧ θMin ≤ θMax ∧ ∀ i, θMin ≤ I.valueOfTime i ∧ I.valueOfTime i ≤ θMax := by rfl

/-! ### Arc occupancy, discrete and binary-matrix allocations, and continuous-time equivalence -/

/-- User `i` occupies arc `a` at time `t` when `t` belongs to the closed traversal window
`[τ_i, τ_i + t_a]`. -/
def IsArcActiveAt {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) (i : Fin n) (a : Fin M)
    (t : ℝ) : Prop :=
  I.arrivalTime i ≤ t ∧ t ≤ I.arrivalTime i + S.travelTime a

theorem isArcActiveAt_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) (i : Fin n)
    (a : Fin M) (t : ℝ) :
    IsArcActiveAt S I i a t ↔ I.arrivalTime i ≤ t ∧ t ≤ I.arrivalTime i + S.travelTime a := by rfl

theorem isArcActiveAt_iff_mem_Icc {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (i : Fin n) (a : Fin M) (t : ℝ) :
    IsArcActiveAt S I i a t ↔
      t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a) := by rfl

/-- Discrete assignment of each arriving user `i : Fin n` to an arc `a : Fin M`. -/
abbrev ArcAssignment (n M : ℕ) := Fin n → Fin M

/-- Binary indicator matrix `x_{ia} ∈ {0, 1}` associated with a discrete arc assignment `σ`. -/
def binaryOfAssignment {n M : ℕ} (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) : ℝ :=
  if σ i = a then 1 else 0

@[simp, grind =]
theorem binaryOfAssignment_apply {n M : ℕ} (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) :
    binaryOfAssignment σ i a = if σ i = a then 1 else 0 := by
  rfl

/-- Row sums of `binaryOfAssignment σ` equal `1` for every user `i`. -/
theorem sum_binaryOfAssignment {n M : ℕ} (σ : Fin n → Fin M) (i : Fin n) :
    ∑ a, binaryOfAssignment σ i a = 1 := by
  simp [binaryOfAssignment]

/-- Every entry of `binaryOfAssignment σ` is either `0` or `1`. -/
theorem binaryOfAssignment_eq_zero_or_one {n M : ℕ} (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) :
    binaryOfAssignment σ i a = 0 ∨ binaryOfAssignment σ i a = 1 := by
  by_cases h : σ i = a <;> simp [binaryOfAssignment, h]

/-- The map sending a discrete assignment `σ` to its `{0, 1}` matrix is injective. -/
theorem binaryOfAssignment_injective {n M : ℕ} :
    Function.Injective (@binaryOfAssignment n M) := by
  intro σ₁ σ₂ h
  funext i
  have hval := congr_fun (congr_fun h i) (σ₁ i)
  simp only [binaryOfAssignment_apply, ↓reduceIte] at hval
  by_contra hne
  have hne' : σ₂ i ≠ σ₁ i := Ne.symm hne
  simp only [hne', ↓reduceIte] at hval
  exact one_ne_zero hval

/-- Feasibility of a real matrix `x : Fin n → Fin M → ℝ` for the offline binary integer program:
unit row sums, `{0, 1}` entries, and arc capacity satisfaction at all user arrival times. -/
def IsFeasibleBinaryMatrix {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) : Prop :=
  (∀ i, ∑ a, x i a = 1) ∧
    (∀ i a, x i a = 0 ∨ x i a = 1) ∧
    (∀ a (k : Fin n),
      (∑ i, if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then x i a else 0) ≤ S.capacity a)

theorem isFeasibleBinaryMatrix_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) :
    IsFeasibleBinaryMatrix S I x ↔
      (∀ i, ∑ a, x i a = 1) ∧
        (∀ i a, x i a = 0 ∨ x i a = 1) ∧
        (∀ a (k : Fin n),
          (∑ i, if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then x i a else 0) ≤ S.capacity a) := by
  rfl

/-- Number of users assigned to arc `a` under `σ` that are concurrently traversing `a` at time
`t`. -/
noncomputable def arcLoadAt {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) (a : Fin M) (t : ℝ) : ℕ :=
  #{i : Fin n | σ i = a ∧ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)}

theorem arcLoadAt_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) (a : Fin M) (t : ℝ) :
    arcLoadAt S I σ a t =
      #{i : Fin n |
        σ i = a ∧ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)} := by
  rfl

/-- Real cast of `arcLoadAt` expressed as the indicator-weighted sum of `binaryOfAssignment σ`. -/
theorem cast_arcLoadAt_eq_sum_binaryOfAssignment {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) (a : Fin M) (t : ℝ) :
    (arcLoadAt S I σ a t : ℝ) =
      ∑ i, if t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then binaryOfAssignment σ i a else 0 := by
  have hterm : ∀ i : Fin n,
      (if t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then binaryOfAssignment σ i a else 0) =
        if σ i = a ∧ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
          then (1 : ℝ) else 0 := by
    intro i
    by_cases hσ : σ i = a <;>
      by_cases ht : t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a) <;>
      simp [binaryOfAssignment_apply, hσ, ht]
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, arcLoadAt_def]

/-- Discrete capacity feasibility of an arc assignment `σ` at every user arrival time `τ_k`. -/
def IsFeasibleAssignment {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) : Prop :=
  ∀ a (k : Fin n), arcLoadAt S I σ a (I.arrivalTime k) ≤ S.capacity a

theorem isFeasibleAssignment_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) :
    IsFeasibleAssignment S I σ ↔
      ∀ a (k : Fin n), arcLoadAt S I σ a (I.arrivalTime k) ≤ S.capacity a := by
  rfl

/-- Discrete assignment feasibility depends only on user arrival times and not on values of
time. -/
theorem isFeasibleAssignment_congr_arrivalTime {M n : ℕ} (S : ParallelNetwork M)
    {I₁ I₂ : InputSequence n} (hτ : I₁.arrivalTime = I₂.arrivalTime) (σ : Fin n → Fin M) :
    IsFeasibleAssignment S I₁ σ ↔ IsFeasibleAssignment S I₂ σ := by
  simp only [isFeasibleAssignment_iff, arcLoadAt_def, hτ]

@[simp, grind =]
theorem isFeasibleAssignment_withUnitValueOfTime_iff {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) :
    IsFeasibleAssignment S I.withUnitValueOfTime σ ↔ IsFeasibleAssignment S I σ :=
  isFeasibleAssignment_congr_arrivalTime S I.withUnitValueOfTime_arrivalTime σ

@[simp, grind =]
theorem isFeasibleBinaryMatrix_binaryOfAssignment_iff {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) :
    IsFeasibleBinaryMatrix S I (binaryOfAssignment σ) ↔ IsFeasibleAssignment S I σ := by
  rw [isFeasibleBinaryMatrix_iff, isFeasibleAssignment_iff]
  refine ⟨fun ⟨_, _, hcap⟩ a k ↦ ?_, fun hfeas ↦ ⟨sum_binaryOfAssignment σ,
    binaryOfAssignment_eq_zero_or_one σ, fun a k ↦ ?_⟩⟩
  · exact_mod_cast (cast_arcLoadAt_eq_sum_binaryOfAssignment S I σ a (I.arrivalTime k)).trans_le
      (hcap a k)
  · rw [← cast_arcLoadAt_eq_sum_binaryOfAssignment]
    exact_mod_cast hfeas a k

/-- Every feasible `{0, 1}` matrix arises from a unique feasible discrete assignment `σ`. -/
theorem exists_assignment_of_isFeasibleBinaryMatrix {M n : ℕ} {S : ParallelNetwork M}
    {I : InputSequence n} {x : Fin n → Fin M → ℝ} (hx : IsFeasibleBinaryMatrix S I x) :
    ∃! σ : Fin n → Fin M, IsFeasibleAssignment S I σ ∧ x = binaryOfAssignment σ := by
  rcases hx with ⟨hsum, hbin, hcap⟩
  have hex : ∀ i : Fin n, ∃ a : Fin M, x i a = 1 := by
    intro i
    by_contra! hno
    have hzero : ∀ a : Fin M, x i a = 0 := fun a ↦ (hbin i a).resolve_right (hno a)
    have h0 : ∑ a, x i a = 0 := Finset.sum_eq_zero (fun a _ ↦ hzero a)
    linarith [hsum i]
  let σ : Fin n → Fin M := fun i ↦ (hex i).choose
  have hσ_one : ∀ i : Fin n, x i (σ i) = 1 := fun i ↦ (hex i).choose_spec
  have hnonneg : ∀ i a, 0 ≤ x i a := by
    intro i a
    rcases hbin i a with h0 | h1 <;> linarith
  have hx_eq : x = binaryOfAssignment σ := by
    ext i a
    by_cases ha : σ i = a
    · subst ha
      simp [hσ_one i]
    · simp only [binaryOfAssignment_apply, ha, ↓reduceIte]
      rcases hbin i a with h0 | h1
      · exact h0
      · exfalso
        have hpair : x i (σ i) + x i a ≤ ∑ b, x i b :=
          Finset.add_le_sum (fun b _ ↦ hnonneg i b) (Finset.mem_univ _) (Finset.mem_univ _) ha
        linarith [hσ_one i, hsum i]
  have hσ_feas : IsFeasibleAssignment S I σ := by
    rw [← isFeasibleBinaryMatrix_binaryOfAssignment_iff, ← hx_eq]
    exact ⟨hsum, hbin, hcap⟩
  refine ⟨σ, ⟨hσ_feas, hx_eq⟩, ?_⟩
  rintro σ' ⟨_, hσ'⟩
  exact binaryOfAssignment_injective (hσ'.symm.trans hx_eq)

/-- Key interval-nesting helper: at any time `t : ℝ`, if the set of users whose traversal window on
arc `a` contains `t` is nonempty, its maximum-index user `k` has `τ_k` contained in the traversal
window of every user in that set. -/
private lemma activeWindow_subset_at_max {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (a : Fin M) (t : ℝ)
    (hne : (Finset.univ.filter fun i : Fin n ↦
      t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)).Nonempty) :
    ∃ k : Fin n,
      ∀ i : Fin n,
        t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a) →
          I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a) := by
  let B : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
  let k : Fin n := B.max' hne
  have hk_mem : k ∈ B := Finset.max'_mem B hne
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hk_mem
  refine ⟨k, fun i hi ↦ ?_⟩
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hik : i ≤ k := Finset.le_max' B i hiB
  exact ⟨I.arrivalTime_strictMono.monotone hik, hk_mem.1.trans hi.2⟩

/-- Continuous-time equivalence for discrete assignments: checking arc capacity constraints at the
finite set of user arrival times `{τ_1, …, τ_n}` is equivalent to satisfying capacity constraints
at every real time `t : ℝ`. -/
theorem isFeasibleAssignment_iff_forall_time {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) :
    IsFeasibleAssignment S I σ ↔ ∀ a (t : ℝ), arcLoadAt S I σ a t ≤ S.capacity a := by
  refine ⟨fun hfeas a t ↦ ?_, fun hall a k ↦ hall a (I.arrivalTime k)⟩
  let B : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
  by_cases hB : B.Nonempty
  · rcases activeWindow_subset_at_max S I a t hB with ⟨k, hk⟩
    rw [arcLoadAt_def]
    refine (Finset.card_le_card ?_).trans (by rw [← arcLoadAt_def]; exact hfeas a k)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hk i hi.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hzero : arcLoadAt S I σ a t = 0 := by
      rw [arcLoadAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
      rw [hB] at hiB
      exact absurd hiB (Finset.notMem_empty i)
    rw [hzero]
    exact Nat.zero_le _

/-- Offline feasibility of a problem instance `(S, I)`: existence of at least one capacity-feasible
discrete arc assignment. -/
def IsOfflineFeasible {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) : Prop :=
  ∃ σ, IsFeasibleAssignment S I σ

theorem isOfflineFeasible_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    IsOfflineFeasible S I ↔ ∃ σ, IsFeasibleAssignment S I σ := by rfl

/-! ### Travel cost objectives, arc user counts, optimal offline cost, and scaling invariance -/

/-- Total value-of-time weighted travel cost incurred under discrete assignment `σ`. -/
noncomputable def assignmentCost {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) : ℝ :=
  ∑ i, I.valueOfTime i * S.travelTime (σ i)

theorem assignmentCost_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) :
    assignmentCost S I σ = ∑ i, I.valueOfTime i * S.travelTime (σ i) := by rfl

/-- Total value-of-time weighted travel cost of a decision matrix `x : Fin n → Fin M → ℝ`. -/
noncomputable def matrixCost {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) : ℝ :=
  ∑ i, ∑ a, x i a * S.travelTime a * I.valueOfTime i

theorem matrixCost_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) :
    matrixCost S I x = ∑ i, ∑ a, x i a * S.travelTime a * I.valueOfTime i := by rfl

@[simp, grind =]
theorem matrixCost_binaryOfAssignment {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) :
    matrixCost S I (binaryOfAssignment σ) = assignmentCost S I σ := by
  simp only [matrixCost_def, assignmentCost_def, binaryOfAssignment_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      (∑ a, (if σ i = a then (1 : ℝ) else 0) * S.travelTime a * I.valueOfTime i) =
        ∑ a, if σ i = a then I.valueOfTime i * S.travelTime a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  rw [hinner, Finset.sum_ite_eq]
  simp

/-- Total number of users assigned to arc `a` across the entire sequence under `σ`. -/
def arcUserCount {n M : ℕ} (σ : Fin n → Fin M) (a : Fin M) : ℕ :=
  #{i : Fin n | σ i = a}

theorem arcUserCount_def {n M : ℕ} (σ : Fin n → Fin M) (a : Fin M) :
    arcUserCount σ a = #{i : Fin n | σ i = a} := by rfl

/-- Every user is assigned to exactly one arc, so the arc user counts sum to `n`. -/
theorem sum_arcUserCount {n M : ℕ} (σ : Fin n → Fin M) :
    ∑ a, arcUserCount σ a = n := by
  simpa [arcUserCount_def] using
    (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin M)))
      (f := σ) (fun i _ ↦ Finset.mem_univ (σ i))).symm

/-- When every user shares a constant value of time `θ`, total assignment cost decomposes over arcs
as `θ * ∑ a, arcUserCount σ a * t_a`. -/
theorem assignmentCost_eq_sum_arcUserCount_of_const {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) {θ : ℝ} (hθ : ∀ i, I.valueOfTime i = θ) :
    assignmentCost S I σ = θ * ∑ a, (arcUserCount σ a : ℝ) * S.travelTime a := by
  rw [assignmentCost_def]
  have hconst : (∑ i, I.valueOfTime i * S.travelTime (σ i)) = θ * ∑ i, S.travelTime (σ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ i]
  rw [hconst]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := σ)
    (fun i _ ↦ Finset.mem_univ (σ i))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfib :
      (∑ i ∈ Finset.univ with σ i = a, S.travelTime (σ i)) =
        ∑ i ∈ Finset.univ with σ i = a, S.travelTime a :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hfib, Finset.sum_const, nsmul_eq_mul, arcUserCount_def]

/-- Under unit value-of-time normalization, total assignment cost equals
`∑ a, arcUserCount σ a * t_a`. -/
theorem assignmentCost_eq_sum_arcUserCount_of_isUnitValueOfTime {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) (hI : IsUnitValueOfTime I) :
    assignmentCost S I σ = ∑ a, (arcUserCount σ a : ℝ) * S.travelTime a := by
  simpa using assignmentCost_eq_sum_arcUserCount_of_const S I σ hI

/-- Every discrete assignment has nonnegative total travel cost. -/
theorem assignmentCost_nonneg {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) : 0 ≤ assignmentCost S I σ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (I.valueOfTime_nonneg i) (S.travelTime_nonneg (σ i))

/-- Every discrete assignment for a nonempty user sequence (`0 < n`) has strictly positive total
travel cost. -/
theorem assignmentCost_pos {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (hn : 0 < n) (σ : Fin n → Fin M) : 0 < assignmentCost S I σ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (I.valueOfTime_pos i) (S.travelTime_pos (σ i))) hne

/-- Optimal offline travel cost `OPT(I)`, defined as the infimum of `assignmentCost S I` over all
feasible discrete assignments. -/
noncomputable def optCost {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) : ℝ :=
  sInf ((assignmentCost S I) '' {σ | IsFeasibleAssignment S I σ})

theorem optCost_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    optCost S I = sInf ((assignmentCost S I) '' {σ | IsFeasibleAssignment S I σ}) := by
  rfl

/-- Optimal offline travel cost is nonnegative. -/
theorem optCost_nonneg {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    0 ≤ optCost S I := by
  rw [optCost_def]
  apply Real.sInf_nonneg
  rintro _ ⟨σ, _, rfl⟩
  exact assignmentCost_nonneg S I σ

/-- The optimal offline travel cost is at most the cost of any feasible assignment. -/
theorem optCost_le_assignmentCost {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    {σ : Fin n → Fin M} (hσ : IsFeasibleAssignment S I σ) :
    optCost S I ≤ assignmentCost S I σ := by
  rw [optCost_def]
  exact csInf_le (Set.toFinite _).bddBelow ⟨σ, hσ, rfl⟩

/-- Every offline-feasible instance admits an optimal discrete assignment attaining `optCost`. -/
theorem exists_opt_assignment {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hfeas : IsOfflineFeasible S I) :
    ∃ σ, IsFeasibleAssignment S I σ ∧ assignmentCost S I σ = optCost S I := by
  let T : Set ℝ := (assignmentCost S I) '' {σ | IsFeasibleAssignment S I σ}
  have hfin : T.Finite := Set.toFinite T
  have hset : ({σ | IsFeasibleAssignment S I σ} : Set (Fin n → Fin M)).Nonempty := hfeas
  have hne : T.Nonempty := hset.image (assignmentCost S I)
  rcases hfin.isCompact.sInf_mem hne with ⟨σ, hσ, hcost⟩
  exact ⟨σ, hσ, hcost.trans (optCost_def S I).symm⟩

/-- Lower-bound characterization of `optCost` on any offline-feasible instance. -/
theorem le_optCost_iff {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hfeas : IsOfflineFeasible S I) {c : ℝ} :
    c ≤ optCost S I ↔ ∀ σ, IsFeasibleAssignment S I σ → c ≤ assignmentCost S I σ := by
  have hset : ({σ | IsFeasibleAssignment S I σ} : Set (Fin n → Fin M)).Nonempty := hfeas
  rw [optCost_def, le_csInf_iff (Set.toFinite _).bddBelow (hset.image _), Set.forall_mem_image]
  rfl

/-- For any nonempty offline-feasible user sequence (`0 < n`), the optimal offline cost is strictly
positive. -/
theorem optCost_pos {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hn : 0 < n) (hfeas : IsOfflineFeasible S I) : 0 < optCost S I := by
  rcases exists_opt_assignment hfeas with ⟨σ, _, hcost⟩
  rw [← hcost]
  exact assignmentCost_pos S I hn σ

/-- Rescaling time units by `c_t > 0` and values of time by `c_θ > 0` preserves arc loads at
corresponding scaled times. -/
theorem arcLoadAt_scale {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (σ : Fin n → Fin M) (a : Fin M) (t : ℝ) :
    arcLoadAt (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ a (c_t * t) =
      arcLoadAt S I σ a t := by
  simp only [arcLoadAt_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc,
    InputSequence.scale_arrivalTime, ParallelNetwork.scale_travelTime]
  refine and_congr_right fun _ ↦ ?_
  rw [← mul_add, mul_le_mul_iff_right₀ hc_t, mul_le_mul_iff_right₀ hc_t]

/-- Rescaling time units by `c_t > 0` and values of time by `c_θ > 0` preserves assignment
feasibility. -/
@[simp, grind =]
theorem isFeasibleAssignment_scale_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (σ : Fin n → Fin M) :
    IsFeasibleAssignment (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ ↔
      IsFeasibleAssignment S I σ := by
  simp only [isFeasibleAssignment_iff, InputSequence.scale_arrivalTime,
    arcLoadAt_scale S I c_θ c_t hc_θ hc_t, ParallelNetwork.scale_capacity]

/-- Rescaling time units by `c_t > 0` and values of time by `c_θ > 0` preserves offline
feasibility. -/
@[simp, grind =]
theorem isOfflineFeasible_scale_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) :
    IsOfflineFeasible (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) ↔ IsOfflineFeasible S I := by
  simp [isOfflineFeasible_iff]

/-- Bilinear scaling homogeneity of `assignmentCost` under positive rescaling of travel times and
values of time. -/
theorem assignmentCost_scale {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (σ : Fin n → Fin M) :
    assignmentCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ =
      (c_θ * c_t) * assignmentCost S I σ := by
  rw [assignmentCost_def, assignmentCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [InputSequence.scale_valueOfTime, ParallelNetwork.scale_travelTime]
  ring

/-- Bilinear scaling homogeneity of `optCost` under positive rescaling of travel times and values
of time. -/
theorem optCost_scale {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) :
    optCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) = (c_θ * c_t) * optCost S I := by
  by_cases hfeas : IsOfflineFeasible S I
  · have hfeas' : IsOfflineFeasible (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) :=
      (isOfflineFeasible_scale_iff S I c_θ c_t hc_θ hc_t).mpr hfeas
    have hc : 0 < c_θ * c_t := mul_pos hc_θ hc_t
    apply le_antisymm
    · rcases exists_opt_assignment hfeas with ⟨σ, hσ, hcost⟩
      have hσ' : IsFeasibleAssignment (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ :=
        (isFeasibleAssignment_scale_iff S I c_θ c_t hc_θ hc_t σ).mpr hσ
      calc
        optCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t)
            ≤ assignmentCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ :=
          optCost_le_assignmentCost hσ'
        _ = (c_θ * c_t) * optCost S I := by rw [assignmentCost_scale, hcost]
    · rw [le_optCost_iff hfeas']
      intro σ hσ'
      have hσ : IsFeasibleAssignment S I σ :=
        (isFeasibleAssignment_scale_iff S I c_θ c_t hc_θ hc_t σ).mp hσ'
      rw [assignmentCost_scale]
      exact mul_le_mul_of_nonneg_left (optCost_le_assignmentCost hσ) hc.le
  · have hemp : {σ | IsFeasibleAssignment S I σ} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hσ ↦ hfeas ⟨σ, hσ⟩
    simp [optCost_def, hemp]

/-- Scale invariance of the cost ratio `assignmentCost / optCost` under positive rescaling of
travel times and values of time. -/
theorem ratio_scale_eq {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (c_θ c_t : ℝ) (hc_θ : 0 < c_θ) (hc_t : 0 < c_t) (σ : Fin n → Fin M) :
    assignmentCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) σ /
        optCost (S.scale c_t hc_t) (I.scale c_θ c_t hc_θ hc_t) =
      assignmentCost S I σ / optCost S I := by
  rw [assignmentCost_scale, optCost_scale, mul_div_mul_left _ _ (mul_pos hc_θ hc_t).ne']

/-! ### Fractional linear programming relaxation -/

/-- Feasibility of a real matrix `x : Fin n → Fin M → ℝ` for the fractional LP relaxation: unit row
sums, nonnegative entries, and arc capacity bounds at all user arrival times. -/
def IsFeasibleFractional {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) : Prop :=
  (∀ i, ∑ a, x i a = 1) ∧
    (∀ i a, 0 ≤ x i a) ∧
    (∀ a (k : Fin n),
      (∑ i, if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then x i a else 0) ≤ S.capacity a)

theorem isFeasibleFractional_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (x : Fin n → Fin M → ℝ) :
    IsFeasibleFractional S I x ↔
      (∀ i, ∑ a, x i a = 1) ∧
        (∀ i a, 0 ≤ x i a) ∧
        (∀ a (k : Fin n),
          (∑ i, if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then x i a else 0) ≤ S.capacity a) := by
  rfl

/-- Every entry of a feasible fractional allocation matrix is at most `1`. -/
theorem IsFeasibleFractional.le_one {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    {x : Fin n → Fin M → ℝ} (hx : IsFeasibleFractional S I x) (i : Fin n) (a : Fin M) :
    x i a ≤ 1 := by
  rw [← hx.1 i]
  exact Finset.single_le_sum (fun b _ ↦ hx.2.1 i b) (Finset.mem_univ a)

/-- Every feasible binary allocation matrix is also feasible for the fractional LP relaxation. -/
theorem IsFeasibleBinaryMatrix.isFeasibleFractional {M n : ℕ} {S : ParallelNetwork M}
    {I : InputSequence n} {x : Fin n → Fin M → ℝ} (hx : IsFeasibleBinaryMatrix S I x) :
    IsFeasibleFractional S I x := by
  refine ⟨hx.1, fun i a ↦ ?_, hx.2.2⟩
  rcases hx.2.1 i a with h0 | h1 <;> linarith

/-- Continuous-time equivalence for the fractional LP relaxation: checking capacity constraints at
arrival times `{τ_1, …, τ_n}` is equivalent to satisfying capacity constraints at every real time
`t : ℝ`. -/
theorem isFeasibleFractional_iff_forall_time {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (x : Fin n → Fin M → ℝ) :
    IsFeasibleFractional S I x ↔
      (∀ i, ∑ a, x i a = 1) ∧
        (∀ i a, 0 ≤ x i a) ∧
        (∀ a (t : ℝ),
          (∑ i, if t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then x i a else 0) ≤ S.capacity a) := by
  rw [isFeasibleFractional_iff]
  refine ⟨fun ⟨hsum, hnonneg, hcap⟩ ↦ ⟨hsum, hnonneg, fun a t ↦ ?_⟩,
    fun ⟨hsum, hnonneg, hall⟩ ↦ ⟨hsum, hnonneg, fun a k ↦ hall a (I.arrivalTime k)⟩⟩
  let B : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
  by_cases hB : B.Nonempty
  · rcases activeWindow_subset_at_max S I a t hB with ⟨k, hk⟩
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hcap a k)
    by_cases hi : t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
    · simp [hi, hk i hi]
    · simp only [hi, ↓reduceIte]
      split_ifs
      · exact hnonneg i a
      · exact le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hzero :
        (∑ i, if t ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
          then x i a else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hB] at hiB
        exact absurd hiB (Finset.notMem_empty i)
      · rfl
    rw [hzero]
    positivity

/-- Existence of a feasible fractional allocation matrix for `(S, I)`. -/
def IsFractionalFeasible {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) : Prop :=
  ∃ x, IsFeasibleFractional S I x

theorem isFractionalFeasible_iff {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    IsFractionalFeasible S I ↔ ∃ x, IsFeasibleFractional S I x := by
  rfl

/-- Every offline-feasible instance is fractionally feasible. -/
theorem IsOfflineFeasible.isFractionalFeasible {M n : ℕ} {S : ParallelNetwork M}
    {I : InputSequence n} (hfeas : IsOfflineFeasible S I) : IsFractionalFeasible S I := by
  rcases hfeas with ⟨σ, hσ⟩
  exact ⟨binaryOfAssignment σ,
    ((isFeasibleBinaryMatrix_binaryOfAssignment_iff S I σ).mpr hσ).isFeasibleFractional⟩

/-- Optimal objective value of the fractional LP relaxation. -/
noncomputable def optFracCost {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) : ℝ :=
  sInf ((matrixCost S I) '' {x | IsFeasibleFractional S I x})

theorem optFracCost_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    optFracCost S I = sInf ((matrixCost S I) '' {x | IsFeasibleFractional S I x}) := by
  rfl

/-- Every feasible fractional allocation has nonnegative travel cost. -/
theorem IsFeasibleFractional.matrixCost_nonneg {M n : ℕ} {S : ParallelNetwork M}
    {I : InputSequence n} {x : Fin n → Fin M → ℝ} (hx : IsFeasibleFractional S I x) :
    0 ≤ matrixCost S I x := by
  rw [matrixCost_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hx.2.1 i a) (S.travelTime_nonneg a)) (I.valueOfTime_nonneg i)

/-- Every feasible fractional allocation incurs cost at least `t_0 * ∑ i, θ_i`. -/
theorem IsFeasibleFractional.travelTime_zero_mul_sum_le_matrixCost {M n : ℕ}
    {S : ParallelNetwork M} {I : InputSequence n} {x : Fin n → Fin M → ℝ}
    (hm : 0 < M) (hx : IsFeasibleFractional S I x) :
    S.travelTime ⟨0, hm⟩ * (∑ i, I.valueOfTime i) ≤ matrixCost S I x := by
  rw [Finset.mul_sum, matrixCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    S.travelTime ⟨0, hm⟩ * I.valueOfTime i
        = (∑ a, x i a) * S.travelTime ⟨0, hm⟩ * I.valueOfTime i := by rw [hx.1 i, one_mul]
    _ = ∑ a, x i a * S.travelTime ⟨0, hm⟩ * I.valueOfTime i := by simp only [Finset.sum_mul]
    _ ≤ ∑ a, x i a * S.travelTime a * I.valueOfTime i := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (S.travelTime_zero_le hm a) (hx.2.1 i a))
          (I.valueOfTime_nonneg i)

/-- The set of fractional objective values is bounded below by `0`. -/
theorem bddBelow_image_matrixCost_isFeasibleFractional {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) :
    BddBelow ((matrixCost S I) '' {x | IsFeasibleFractional S I x}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hx.matrixCost_nonneg

/-- Optimal fractional cost is nonnegative. -/
theorem optFracCost_nonneg {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n) :
    0 ≤ optFracCost S I := by
  rw [optFracCost_def]
  apply Real.sInf_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact hx.matrixCost_nonneg

/-- Optimal fractional cost is at most the cost of any feasible fractional matrix. -/
theorem optFracCost_le_matrixCost {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    {x : Fin n → Fin M → ℝ} (hx : IsFeasibleFractional S I x) :
    optFracCost S I ≤ matrixCost S I x := by
  rw [optFracCost_def]
  exact csInf_le (bddBelow_image_matrixCost_isFeasibleFractional S I) ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `optFracCost` on any fractionally feasible instance. -/
theorem le_optFracCost_iff {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hfeas : IsFractionalFeasible S I) {c : ℝ} :
    c ≤ optFracCost S I ↔ ∀ x, IsFeasibleFractional S I x → c ≤ matrixCost S I x := by
  have hset : ({x | IsFeasibleFractional S I x} : Set (Fin n → Fin M → ℝ)).Nonempty := hfeas
  rw [optFracCost_def,
    le_csInf_iff (bddBelow_image_matrixCost_isFeasibleFractional S I) (hset.image _),
    Set.forall_mem_image]
  rfl

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  | insert a s ha ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := ha_cont.add hs_cont
    simpa [Finset.sum_insert ha] using hadd

/-- Compactness attainment for the fractional LP relaxation: every fractionally feasible instance
admits an optimal fractional matrix `x` achieving `optFracCost S I`. -/
theorem exists_opt_fractional {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hfeas : IsFractionalFeasible S I) :
    ∃ x, IsFeasibleFractional S I x ∧ matrixCost S I x = optFracCost S I := by
  let F : Set (Fin n → Fin M → ℝ) := {x | IsFeasibleFractional S I x}
  let box : Set (Fin n → Fin M → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : F ⊆ box := fun x hx i _ a _ ↦ ⟨hx.2.1 i a, hx.le_one i a⟩
  have heval_cont : ∀ (i : Fin n) (a : Fin M), Continuous (fun x : Fin n → Fin M → ℝ ↦ x i a) :=
    fun i a ↦ (continuous_apply a).comp (continuous_apply i)
  have hterm_cont : ∀ (a : Fin M) (k i : Fin n),
      Continuous (fun x : Fin n → Fin M → ℝ ↦
        if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
          then x i a else 0) := by
    intro a k i
    by_cases hi : I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
    · convert heval_cont i a using 1; funext x; simp [hi]
    · convert (continuous_const : Continuous fun _ : Fin n → Fin M → ℝ ↦ (0 : ℝ)) using 1
      funext x; simp [hi]
  have hclosed1 : IsClosed {x : Fin n → Fin M → ℝ | ∀ i, ∑ a, x i a = 1} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i ↦
      isClosed_eq (continuous_sum_finset _ _ fun a _ ↦ heval_cont i a) continuous_const
  have hclosed2 : IsClosed {x : Fin n → Fin M → ℝ | ∀ i a, 0 ≤ x i a} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun i ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (heval_cont i a)
  have hclosed3 : IsClosed {x : Fin n → Fin M → ℝ | ∀ a (k : Fin n),
      (∑ i, if I.arrivalTime k ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then x i a else 0) ≤ (S.capacity a : ℝ)} := by
    simpa [Set.ofPred_forall] using isClosed_iInter fun a ↦ isClosed_iInter fun k ↦
      isClosed_le (continuous_sum_finset _ _ fun i _ ↦ hterm_cont a k i) continuous_const
  have hF_compact : IsCompact F := hbox_compact.of_isClosed_subset
    (hclosed1.inter (hclosed2.inter hclosed3)) hsub
  have hcost_cont : Continuous (matrixCost S I) := by
    rw [funext (matrixCost_def S I)]
    exact continuous_sum_finset _ _ fun i _ ↦ continuous_sum_finset _ _ fun a _ ↦
      ((heval_cont i a).mul continuous_const).mul continuous_const
  rcases hF_compact.exists_isMinOn hfeas hcost_cont.continuousOn with ⟨x, hx, hmin⟩
  exact ⟨x, hx, le_antisymm ((le_optFracCost_iff hfeas).mpr fun _ hy ↦ hmin hy)
    (optFracCost_le_matrixCost hx)⟩

/-- For any nonempty fractionally feasible user sequence (`0 < n`), the optimal fractional LP cost
is strictly positive. -/
theorem optFracCost_pos {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hn : 0 < n) (hfeas : IsFractionalFeasible S I) : 0 < optFracCost S I := by
  rcases exists_opt_fractional hfeas with ⟨x, hx, hcost⟩
  have hm : 0 < M := by
    by_contra hm0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos hm0
    subst hM0
    have hsum0 := hx.1 ⟨0, hn⟩
    simp at hsum0
  have hsum_pos : 0 < ∑ i, I.valueOfTime i :=
    Finset.sum_pos (fun i _ ↦ I.valueOfTime_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < S.travelTime ⟨0, hm⟩ * ∑ i, I.valueOfTime i :=
    mul_pos (S.travelTime_pos ⟨0, hm⟩) hsum_pos
  exact hpos.trans_le ((hx.travelTime_zero_mul_sum_le_matrixCost hm).trans_eq hcost)

/-- Fractional LP relaxation lower bound: the optimal fractional cost never exceeds the optimal
offline discrete cost. -/
theorem optFracCost_le_optCost {M n : ℕ} {S : ParallelNetwork M} {I : InputSequence n}
    (hfeas : IsOfflineFeasible S I) : optFracCost S I ≤ optCost S I := by
  rcases exists_opt_assignment hfeas with ⟨σ, hσ, hcost⟩
  have hx : IsFeasibleFractional S I (binaryOfAssignment σ) :=
    ((isFeasibleBinaryMatrix_binaryOfAssignment_iff S I σ).mpr hσ).isFeasibleFractional
  calc
    optFracCost S I ≤ matrixCost S I (binaryOfAssignment σ) := optFracCost_le_matrixCost hx
    _ = assignmentCost S I σ := matrixCost_binaryOfAssignment S I σ
    _ = optCost S I := hcost

/-! ### Causal deterministic online algorithms and competitive ratio -/

/-- A deterministic causal online routing algorithm on `M` parallel arcs: the arc assigned to user
`i` depends only on the arrival times and values of time of users `0, …, i`. -/
structure OnlineRoutingAlg (M : ℕ) where
  /-- Online routing map assigning each arriving user to an arc. -/
  route : ∀ {n : ℕ}, InputSequence n → Fin n → Fin M
  /-- Causality: identical observed prefixes up to user `i` induce identical routing decisions. -/
  causal : ∀ {n₁ n₂ : ℕ} (I₁ : InputSequence n₁) (I₂ : InputSequence n₂)
    (i₁ : Fin n₁) (i₂ : Fin n₂),
    i₁.val = i₂.val →
    (∀ (k₁ : Fin n₁) (k₂ : Fin n₂), k₁.val = k₂.val → k₁.val ≤ i₁.val →
      I₁.arrivalTime k₁ = I₂.arrivalTime k₂ ∧ I₁.valueOfTime k₁ = I₂.valueOfTime k₂) →
    route I₁ i₁ = route I₂ i₂

/-- The routing decision for the first arriving user (`i = 0`) depends only on that user's value of
time, since every input sequence starts at `τ_0 = 0`. -/
theorem OnlineRoutingAlg.route_zero_eq {M n₁ n₂ : ℕ} (A : OnlineRoutingAlg M)
    (I₁ : InputSequence n₁) (I₂ : InputSequence n₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (hθ : I₁.valueOfTime ⟨0, h₁⟩ = I₂.valueOfTime ⟨0, h₂⟩) :
    A.route I₁ ⟨0, h₁⟩ = A.route I₂ ⟨0, h₂⟩ := by
  refine A.causal I₁ I₂ ⟨0, h₁⟩ ⟨0, h₂⟩ rfl fun k₁ k₂ hk hk₀ ↦ ?_
  have hk₁ : k₁ = ⟨0, h₁⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk₀)
  have hk₂ : k₂ = ⟨0, h₂⟩ := Fin.ext (hk.symm.trans (Nat.eq_zero_of_le_zero hk₀))
  subst hk₁ hk₂
  exact ⟨(I₁.arrivalTime_zero h₁).trans (I₂.arrivalTime_zero h₂).symm, hθ⟩

/-- Constructs a causal online routing algorithm from any policy `f : List (ℝ × ℝ) → Fin M`
mapping the observed prefix `[(τ_0, θ_0), …, (τ_i, θ_i)]` to an arc. -/
def OnlineRoutingAlg.ofPrefixPolicy {M : ℕ} (f : List (ℝ × ℝ) → Fin M) : OnlineRoutingAlg M where
  route {n} I i :=
    f (List.ofFn fun k : Fin (i.val + 1) ↦
      let idx : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt i.isLt⟩
      (I.arrivalTime idx, I.valueOfTime idx))
  causal I₁ I₂ i₁ i₂ hi hpref := by
    congr 1
    refine List.ext_getElem (by simp [hi]) fun m hm₁ hm₂ ↦ ?_
    simp only [List.getElem_ofFn]
    have hm_le : m ≤ i₁.val := by
      simp only [List.length_ofFn] at hm₁
      exact Nat.lt_succ_iff.mp hm₁
    have hm_lt₁ : m < _ := Nat.lt_of_le_of_lt hm_le i₁.isLt
    have hm_lt₂ : m < _ := Nat.lt_of_le_of_lt (hi ▸ hm_le) i₂.isLt
    rcases hpref ⟨m, hm_lt₁⟩ ⟨m, hm_lt₂⟩ rfl hm_le with ⟨hτ, hθ⟩
    exact Prod.ext hτ hθ

@[simp, grind =]
theorem OnlineRoutingAlg.route_ofPrefixPolicy {M n : ℕ} (f : List (ℝ × ℝ) → Fin M)
    (I : InputSequence n) (i : Fin n) :
    (OnlineRoutingAlg.ofPrefixPolicy f).route I i =
      f (List.ofFn fun k : Fin (i.val + 1) ↦
        let idx : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt i.isLt⟩
        (I.arrivalTime idx, I.valueOfTime idx)) := by
  rfl

/-- Total travel cost incurred by online routing algorithm `A` on input sequence `I`. -/
noncomputable def algCost {M n : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (I : InputSequence n) : ℝ :=
  assignmentCost S I (A.route I)

@[simp, grind =]
theorem algCost_def {M n : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (I : InputSequence n) :
    algCost S A I = assignmentCost S I (A.route I) := by
  rfl

/-- Online feasibility of algorithm `A` across an instance family `Ω`: whenever an instance in `Ω`
is offline feasible, `A` produces a capacity-feasible assignment. -/
def IsOnlineFeasibleOn {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) : Prop :=
  ∀ (n : ℕ) (I : InputSequence n), I ∈ Ω n → IsOfflineFeasible S I →
    IsFeasibleAssignment S I (A.route I)

theorem isOnlineFeasibleOn_iff {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) :
    IsOnlineFeasibleOn S A Ω ↔
      ∀ (n : ℕ) (I : InputSequence n), I ∈ Ω n → IsOfflineFeasible S I →
        IsFeasibleAssignment S I (A.route I) := by
  rfl

/-- An online algorithm `A` is `α`-competitive on instance family `Ω` if
`algCost S A I ≤ α * OPT(I)` for every nonempty offline-feasible instance `I ∈ Ω n`. -/
def IsCompetitiveOn {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (I : InputSequence n), 0 < n → I ∈ Ω n → IsOfflineFeasible S I →
    algCost S A I ≤ α * optCost S I

theorem isCompetitiveOn_iff {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) (α : ℝ) :
    IsCompetitiveOn S A Ω α ↔
      ∀ (n : ℕ) (I : InputSequence n), 0 < n → I ∈ Ω n → IsOfflineFeasible S I →
        algCost S A I ≤ α * optCost S I := by
  rfl

/-- Worst-case competitive ratio of online algorithm `A` over instance family `Ω`, valued in the
extended nonnegative reals `ℝ≥0∞` so unbounded ratios take the value `⊤`. -/
noncomputable def competitiveRatioOn {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (I : InputSequence n) (_ : 0 < n ∧ I ∈ Ω n ∧ IsOfflineFeasible S I),
    ENNReal.ofReal (algCost S A I / optCost S I)

theorem competitiveRatioOn_def {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) :
    competitiveRatioOn S A Ω =
      ⨆ (n : ℕ) (I : InputSequence n) (_ : 0 < n ∧ I ∈ Ω n ∧ IsOfflineFeasible S I),
        ENNReal.ofReal (algCost S A I / optCost S I) := by
  rfl

/-- Single-instance lower bound on `competitiveRatioOn`. -/
theorem le_competitiveRatioOn_of_instance {M n : ℕ} {S : ParallelNetwork M}
    {A : OnlineRoutingAlg M} {Ω : ∀ k, Set (InputSequence k)} {I : InputSequence n}
    (hn : 0 < n) (hI : I ∈ Ω n) (hfeas : IsOfflineFeasible S I) :
    ENNReal.ofReal (algCost S A I / optCost S I) ≤ competitiveRatioOn S A Ω := by
  rw [competitiveRatioOn_def]
  exact le_iSup_of_le n <| le_iSup_of_le I <| le_iSup_of_le ⟨hn, hI, hfeas⟩ le_rfl

/-- Equivalence between `competitiveRatioOn S A Ω ≤ ENNReal.ofReal α` and `α`-competitiveness for
any `0 ≤ α`. -/
theorem competitiveRatioOn_le_iff {M : ℕ} (S : ParallelNetwork M) (A : OnlineRoutingAlg M)
    (Ω : ∀ n, Set (InputSequence n)) {α : ℝ} (hα : 0 ≤ α) :
    competitiveRatioOn S A Ω ≤ ENNReal.ofReal α ↔ IsCompetitiveOn S A Ω α := by
  simp only [competitiveRatioOn_def, isCompetitiveOn_iff, iSup_le_iff, and_imp]
  refine forall_congr' fun n ↦ forall_congr' fun I ↦ forall_congr' fun hn ↦
    forall_congr' fun _ ↦ forall_congr' fun hfeas ↦ ?_
  rw [ENNReal.ofReal_le_ofReal_iff hα, div_le_iff₀ (optCost_pos hn hfeas)]

/-- Whenever `Ω` contains a nonempty instance `I` on which `A` produces a feasible assignment, the
competitive ratio of `A` on `Ω` is at least `1`. -/
theorem one_le_competitiveRatioOn {M : ℕ} {S : ParallelNetwork M} {A : OnlineRoutingAlg M}
    {Ω : ∀ n, Set (InputSequence n)}
    (hex : ∃ (n : ℕ) (I : InputSequence n),
      0 < n ∧ I ∈ Ω n ∧ IsFeasibleAssignment S I (A.route I)) :
    (1 : ℝ≥0∞) ≤ competitiveRatioOn S A Ω := by
  rcases hex with ⟨n, I, hn, hI, hA⟩
  have hfeas : IsOfflineFeasible S I := ⟨A.route I, hA⟩
  have hpos : 0 < optCost S I := optCost_pos hn hfeas
  have hdiv : 1 ≤ algCost S A I / optCost S I :=
    (one_le_div hpos).mpr (by rw [algCost_def]; exact optCost_le_assignmentCost hA)
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (algCost S A I / optCost S I) := ENNReal.ofReal_le_ofReal hdiv
    _ ≤ competitiveRatioOn S A Ω := le_competitiveRatioOn_of_instance hn hI hfeas

/-! ### Prior active load decomposition and greedy online routing algorithm -/

/-- Number of strictly earlier users `j < i` assigned to arc `a` under `σ` that are still active on
arc `a` when user `i` arrives at time `τ_i`. -/
noncomputable def priorArcLoad {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) : ℕ :=
  #{j : Fin n | j < i ∧ σ j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a}

theorem priorArcLoad_def {M n : ℕ} (S : ParallelNetwork M) (I : InputSequence n)
    (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) :
    priorArcLoad S I σ i a =
      #{j : Fin n | j < i ∧ σ j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} := by
  rfl

/-- At arrival time `τ_i`, the total active load on arc `a` equals the active load from strictly
earlier users `j < i` plus `1` if user `i` is assigned to arc `a`. -/
theorem arcLoadAt_arrivalTime_eq_priorArcLoad_add {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) (i : Fin n) (a : Fin M) :
    arcLoadAt S I σ a (I.arrivalTime i) =
      priorArcLoad S I σ i a + if σ i = a then 1 else 0 := by
  classical
  let U : Finset (Fin n) :=
    Finset.univ.filter fun j ↦
      σ j = a ∧ I.arrivalTime i ∈ Set.Icc (I.arrivalTime j) (I.arrivalTime j + S.travelTime a)
  let P : Finset (Fin n) :=
    Finset.univ.filter fun j ↦
      j < i ∧ σ j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a
  rw [arcLoadAt_def, priorArcLoad_def]
  change #U = #P + if σ i = a then 1 else 0
  by_cases hσ : σ i = a
  · simp only [hσ, ↓reduceIte]
    have hi_notMem : i ∉ P := by simp [P]
    have hU_eq : U = insert i P := by
      ext j
      simp only [U, P, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_Icc, I.arrivalTime_le_iff]
      constructor
      · rintro ⟨hjσ, hj_le, hj_dep⟩
        rcases lt_or_eq_of_le hj_le with hj_lt | rfl
        · exact Or.inr ⟨hj_lt, hjσ, hj_dep⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hj_lt, hjσ, hj_dep⟩)
        · exact ⟨hσ, le_rfl, le_add_of_nonneg_right (S.travelTime_nonneg a)⟩
        · exact ⟨hjσ, hj_lt.le, hj_dep⟩
    rw [hU_eq, Finset.card_insert_of_notMem hi_notMem]
  · simp only [hσ, ↓reduceIte, Nat.add_zero]
    congr 1
    ext j
    simp only [U, P, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc,
      I.arrivalTime_le_iff]
    constructor
    · rintro ⟨hjσ, hj_le, hj_dep⟩
      refine ⟨lt_of_le_of_ne hj_le ?_, hjσ, hj_dep⟩
      rintro rfl
      exact hσ hjσ
    · rintro ⟨hj_lt, hjσ, hj_dep⟩
      exact ⟨hjσ, hj_lt.le, hj_dep⟩

/-- An arc assignment `σ` satisfies capacity constraints at all times if and only if each user `i`
is assigned to an arc whose prior active load at time `τ_i` is strictly below capacity. -/
theorem isFeasibleAssignment_iff_priorArcLoad_lt {M n : ℕ} (S : ParallelNetwork M)
    (I : InputSequence n) (σ : Fin n → Fin M) :
    IsFeasibleAssignment S I σ ↔ ∀ i : Fin n, priorArcLoad S I σ i (σ i) < S.capacity (σ i) := by
  refine ⟨fun hfeas i ↦ ?_, fun hprior a k ↦ ?_⟩
  · have hi := hfeas (σ i) i
    rw [arcLoadAt_arrivalTime_eq_priorArcLoad_add] at hi
    simp only [↓reduceIte] at hi
    omega
  · let U : Finset (Fin n) :=
      Finset.univ.filter fun j ↦
        σ j = a ∧ I.arrivalTime k ∈ Set.Icc (I.arrivalTime j) (I.arrivalTime j + S.travelTime a)
    rw [arcLoadAt_def]
    change #U ≤ S.capacity a
    by_cases hU : U.Nonempty
    · let m : Fin n := U.max' hU
      have hm_mem : m ∈ U := Finset.max'_mem U hU
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hm_mem
      have hsub : U ⊆
          Finset.univ.filter (fun j : Fin n ↦
            σ j = a ∧
              I.arrivalTime m ∈ Set.Icc (I.arrivalTime j) (I.arrivalTime j + S.travelTime a)) := by
        intro j hj
        have hj_le : j ≤ m := Finset.le_max' U j hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hj ⊢
        exact ⟨hj.1, I.arrivalTime_strictMono.monotone hj_le, hm_mem.2.1.trans hj.2.2⟩
      have hm_cap : arcLoadAt S I σ (σ m) (I.arrivalTime m) ≤ S.capacity (σ m) := by
        rw [arcLoadAt_arrivalTime_eq_priorArcLoad_add]
        simp only [↓reduceIte]
        exact Nat.succ_le_of_lt (hprior m)
      calc
        #U ≤ arcLoadAt S I σ a (I.arrivalTime m) := by
          rw [arcLoadAt_def]; exact Finset.card_le_card hsub
        _ = arcLoadAt S I σ (σ m) (I.arrivalTime m) := by rw [hm_mem.1]
        _ ≤ S.capacity (σ m) := hm_cap
        _ = S.capacity a := by rw [hm_mem.1]
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      rw [hU]
      exact Nat.zero_le _

/-- Well-founded recursive arc assignment of the greedy online algorithm: upon arrival of user `i`,
assigns `i` to the lowest-index (minimum-travel-time) arc whose currently active load from strictly
earlier users `j < i` is strictly below capacity, falling back to arc `0` if all arcs are full. -/
noncomputable def greedyRoute {M : ℕ} [NeZero M] (S : ParallelNetwork M) {n : ℕ}
    (I : InputSequence n) (i : Fin n) : Fin M :=
  let avail : Finset (Fin M) :=
    Finset.univ.filter fun a ↦
      #{k : Fin i.val |
        let j : Fin n := ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩
        greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
        S.capacity a
  if h : avail.Nonempty then avail.min' h else ⟨0, NeZero.pos M⟩
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

private lemma greedyRoute_unfold {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n) (i : Fin n) :
    greedyRoute S I i =
      let avail : Finset (Fin M) :=
        {a : Fin M | #{j : Fin n |
          j < i ∧ greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
          S.capacity a}
      if h : avail.Nonempty then avail.min' h else ⟨0, NeZero.pos M⟩ := by
  rw [greedyRoute]
  have hcard : ∀ a : Fin M,
      #{k : Fin i.val | let j : Fin n := ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩
        greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} =
      #{j : Fin n |
        j < i ∧ greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} := by
    intro a
    refine Finset.card_bij (fun k _ ↦ ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)
      (fun k hk ↦ ?_) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj_iff.mp heq)) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨Fin.lt_def.mpr k.isLt, hk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.ext rfl⟩
  have havail :
      (Finset.univ.filter fun a : Fin M ↦
        #{k : Fin i.val | let j : Fin n := ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩
          greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
          S.capacity a) =
      Finset.univ.filter fun a : Fin M ↦
        #{j : Fin n |
          j < i ∧ greedyRoute S I j = a ∧ I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
          S.capacity a := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard a]
  dsimp only; rw [havail]

/-- Prefix causality and value-of-time independence of `greedyRoute`: the arc assigned to user `i`
depends only on the arrival times `τ_0, …, τ_i`. -/
theorem greedyRoute_eq_of_arrivalTime_prefix_eq {M n₁ n₂ : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I₁ : InputSequence n₁) (I₂ : InputSequence n₂) (i₁ : Fin n₁) (i₂ : Fin n₂)
    (hi : i₁.val = i₂.val)
    (hτ : ∀ (k₁ : Fin n₁) (k₂ : Fin n₂), k₁.val = k₂.val → k₁.val ≤ i₁.val →
      I₁.arrivalTime k₁ = I₂.arrivalTime k₂) :
    greedyRoute S I₁ i₁ = greedyRoute S I₂ i₂ := by
  induction hm : i₁.val using Nat.strong_induction_on generalizing i₁ i₂ with
  | ind m ih =>
    subst hm
    rw [greedyRoute_unfold, greedyRoute_unfold]
    have hload : ∀ a : Fin M,
        #{j₁ : Fin n₁ | j₁ < i₁ ∧ greedyRoute S I₁ j₁ = a ∧
          I₁.arrivalTime i₁ ≤ I₁.arrivalTime j₁ + S.travelTime a} =
        #{j₂ : Fin n₂ | j₂ < i₂ ∧ greedyRoute S I₂ j₂ = a ∧
          I₂.arrivalTime i₂ ≤ I₂.arrivalTime j₂ + S.travelTime a} := by
      intro a
      refine Finset.card_bij
        (fun j₁ hj₁ ↦ ⟨j₁.val, Nat.lt_trans (hi ▸ (Finset.mem_filter.mp hj₁).2.1) i₂.isLt⟩)
        (fun j₁ hj₁ ↦ ?_) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj_iff.mp heq)) (fun j₂ hj₂ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ ⊢
        rcases hj₁ with ⟨hj₁_lt, hj₁_route, hj₁_dep⟩
        let j₂ : Fin n₂ := ⟨j₁.val, Nat.lt_trans (hi ▸ hj₁_lt) i₂.isLt⟩
        have hroute_eq := ih j₁.val hj₁_lt j₁ j₂ rfl
          (fun k₁ k₂ hk hk_le ↦ hτ k₁ k₂ hk (hk_le.trans (le_of_lt hj₁_lt))) rfl
        have hτ_i := hτ i₁ i₂ hi le_rfl
        have hτ_j := hτ j₁ j₂ rfl (le_of_lt hj₁_lt)
        exact ⟨Fin.lt_def.mpr (Nat.lt_of_lt_of_eq hj₁_lt hi),
          hroute_eq.symm.trans hj₁_route, by linarith⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₂
        rcases hj₂ with ⟨hj₂_lt, hj₂_route, hj₂_dep⟩
        have hj₂_lt_val : j₂.val < i₁.val := hi.symm ▸ hj₂_lt
        let j₁ : Fin n₁ := ⟨j₂.val, Nat.lt_trans hj₂_lt_val i₁.isLt⟩
        refine ⟨j₁, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hroute_eq := ih j₁.val hj₂_lt_val j₁ j₂ rfl
          (fun k₁ k₂ hk hk_le ↦ hτ k₁ k₂ hk (hk_le.trans (le_of_lt hj₂_lt_val))) rfl
        have hτ_i := hτ i₁ i₂ hi le_rfl
        have hτ_j := hτ j₁ j₂ rfl (le_of_lt hj₂_lt_val)
        exact ⟨Fin.lt_def.mpr hj₂_lt_val, hroute_eq.trans hj₂_route, by linarith⟩
    have havail :
        (Finset.univ.filter fun a : Fin M ↦
          #{j₁ : Fin n₁ | j₁ < i₁ ∧ greedyRoute S I₁ j₁ = a ∧
            I₁.arrivalTime i₁ ≤ I₁.arrivalTime j₁ + S.travelTime a} < S.capacity a) =
        Finset.univ.filter fun a : Fin M ↦
          #{j₂ : Fin n₂ | j₂ < i₂ ∧ greedyRoute S I₂ j₂ = a ∧
            I₂.arrivalTime i₂ ≤ I₂.arrivalTime j₂ + S.travelTime a} < S.capacity a := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hload a]
    dsimp only; rw [havail]

/-- The greedy online routing algorithm on a nonempty parallel network `S`: allocates each arriving
user to the lowest-index (minimum-travel-time) arc currently strictly below capacity. -/
noncomputable def greedyAlg {M : ℕ} [NeZero M] (S : ParallelNetwork M) : OnlineRoutingAlg M where
  route := greedyRoute S
  causal I₁ I₂ i₁ i₂ hi hpref :=
    greedyRoute_eq_of_arrivalTime_prefix_eq S I₁ I₂ i₁ i₂ hi fun k₁ k₂ hk hk_le ↦
      (hpref k₁ k₂ hk hk_le).1

theorem greedyAlg_route {M n : ℕ} [NeZero M] (S : ParallelNetwork M) (I : InputSequence n) :
    (greedyAlg S).route I = greedyRoute S I := by
  rfl

/-- Unfolding characterization of `(greedyAlg S).route I i` in terms of the set of arcs strictly
below capacity at user `i`'s arrival time. -/
theorem greedyRoute_step {M n : ℕ} [NeZero M] (S : ParallelNetwork M) (I : InputSequence n)
    (i : Fin n) :
    (greedyAlg S).route I i =
      let avail : Finset (Fin M) :=
        {a : Fin M |
          #{j : Fin n |
            j < i ∧ (greedyAlg S).route I j = a ∧
              I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} < S.capacity a}
      if h : avail.Nonempty then avail.min' h else ⟨0, NeZero.pos M⟩ :=
  greedyRoute_unfold S I i

/-- Greedy routing depends only on arrival times and is completely independent of user values of
time. -/
theorem greedyRoute_eq_of_arrivalTime_eq {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    {I₁ I₂ : InputSequence n} (hτ : I₁.arrivalTime = I₂.arrivalTime) :
    (greedyAlg S).route I₁ = (greedyAlg S).route I₂ := by
  funext i
  rw [greedyAlg_route, greedyAlg_route]
  exact greedyRoute_eq_of_arrivalTime_prefix_eq S I₁ I₂ i i rfl fun k₁ k₂ hk _ ↦ by
    have hk_eq : k₁ = k₂ := Fin.ext hk
    subst hk_eq
    exact congr_fun hτ k₁

@[simp, grind =]
theorem greedyRoute_withUnitValueOfTime {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n) :
    (greedyAlg S).route I.withUnitValueOfTime = (greedyAlg S).route I :=
  greedyRoute_eq_of_arrivalTime_eq S I.withUnitValueOfTime_arrivalTime

/-- Feasibility of the assignment produced by `greedyAlg S` on input sequence `I`. -/
def IsGreedyFeasible {M n : ℕ} [NeZero M] (S : ParallelNetwork M) (I : InputSequence n) : Prop :=
  IsFeasibleAssignment S I ((greedyAlg S).route I)

theorem isGreedyFeasible_iff {M n : ℕ} [NeZero M] (S : ParallelNetwork M) (I : InputSequence n) :
    IsGreedyFeasible S I ↔ IsFeasibleAssignment S I ((greedyAlg S).route I) := by
  rfl

/-- Every greedy-feasible instance is offline feasible. -/
theorem IsGreedyFeasible.isOfflineFeasible {M n : ℕ} [NeZero M] {S : ParallelNetwork M}
    {I : InputSequence n} (h : IsGreedyFeasible S I) : IsOfflineFeasible S I :=
  ⟨(greedyAlg S).route I, h⟩

/-- The greedy online algorithm produces a capacity-feasible assignment on `I` if and only if at
every user `i`'s arrival time there is at least one arc whose active load from earlier users is
strictly below capacity. -/
theorem isGreedyFeasible_iff_forall_avail {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n) :
    IsGreedyFeasible S I ↔
      ∀ i : Fin n, ∃ a : Fin M,
        #{j : Fin n |
          j < i ∧ (greedyAlg S).route I j = a ∧
            I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} < S.capacity a := by
  rw [isGreedyFeasible_iff, isFeasibleAssignment_iff_priorArcLoad_lt]
  refine ⟨fun h i ↦ ⟨(greedyAlg S).route I i, by rw [← priorArcLoad_def]; exact h i⟩,
    fun havail i ↦ ?_⟩
  let avail : Finset (Fin M) :=
    Finset.univ.filter fun a ↦
      #{j : Fin n |
        j < i ∧ (greedyAlg S).route I j = a ∧
          I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} < S.capacity a
  have hne : avail.Nonempty := by
    rcases havail i with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hstep : (greedyAlg S).route I i = avail.min' hne := by
    rw [greedyRoute_step]
    simp only [avail, hne, ↓reduceDIte]
  have hmem : (greedyAlg S).route I i ∈ avail := hstep ▸ Finset.min'_mem avail hne
  rw [priorArcLoad_def]
  exact (Finset.mem_filter.mp hmem).2

/-- When `greedyAlg S` is feasible on `I`, at each arrival `i` the chosen arc
`a = (greedyAlg S).route I i` has prior active load strictly below `S.capacity a`, and every
lower-index arc `b < a` is at full capacity (`priorArcLoad = S.capacity b`). -/
theorem greedyRoute_priorLoad_lt_of_isGreedyFeasible {M n : ℕ} [NeZero M]
    {S : ParallelNetwork M} {I : InputSequence n} (hfeas : IsGreedyFeasible S I) (i : Fin n) :
    priorArcLoad S I ((greedyAlg S).route I) i ((greedyAlg S).route I i) <
        S.capacity ((greedyAlg S).route I i) ∧
      ∀ b : Fin M, b < (greedyAlg S).route I i →
        priorArcLoad S I ((greedyAlg S).route I) i b = S.capacity b := by
  have hfeas' := (isGreedyFeasible_iff S I).mp hfeas
  have hprior := (isFeasibleAssignment_iff_priorArcLoad_lt S I ((greedyAlg S).route I)).mp hfeas' i
  refine ⟨hprior, fun b hb ↦ ?_⟩
  let avail : Finset (Fin M) :=
    Finset.univ.filter fun c ↦
      #{j : Fin n |
        j < i ∧ (greedyAlg S).route I j = c ∧
          I.arrivalTime i ≤ I.arrivalTime j + S.travelTime c} < S.capacity c
  have hne : avail.Nonempty :=
    ⟨(greedyAlg S).route I i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← priorArcLoad_def]; exact hprior⟩⟩
  have hstep : (greedyAlg S).route I i = avail.min' hne := by
    rw [greedyRoute_step]
    simp only [avail, hne, ↓reduceDIte]
  have hb_notMem : b ∉ avail := by
    intro hb_mem
    have hmin_le : avail.min' hne ≤ b := Finset.min'_le avail b hb_mem
    exact not_lt_of_ge (hstep ▸ hmin_le) hb
  have hge : S.capacity b ≤ priorArcLoad S I ((greedyAlg S).route I) i b := by
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      ← priorArcLoad_def] at hb_notMem
    exact hb_notMem
  have hne_arc : (greedyAlg S).route I i ≠ b := ne_of_gt hb
  have hle : priorArcLoad S I ((greedyAlg S).route I) i b ≤ S.capacity b := by
    have hload := (isFeasibleAssignment_iff S I ((greedyAlg S).route I)).mp hfeas' b i
    rw [arcLoadAt_arrivalTime_eq_priorArcLoad_add] at hload
    simp only [hne_arc, ↓reduceIte, Nat.add_zero] at hload
    exact hload
  exact le_antisymm hle hge

/-- Slack-capacity sufficiency: if at least one arc in `S` has capacity `n ≤ S.capacity a`, then
`greedyAlg S` is feasible on every `n`-user input sequence `I`. -/
theorem isGreedyFeasible_of_slack_capacity {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n) (hslack : ∃ a : Fin M, n ≤ S.capacity a) :
    IsGreedyFeasible S I := by
  rcases hslack with ⟨a, ha⟩
  rw [isGreedyFeasible_iff_forall_avail]
  intro i
  refine ⟨a, ?_⟩
  have hlt :
      #{j : Fin n |
        j < i ∧ (greedyAlg S).route I j = a ∧
          I.arrivalTime i ≤ I.arrivalTime j + S.travelTime a} <
      #(Finset.univ : Finset (Fin n)) := by
    refine Finset.card_lt_card ⟨Finset.subset_univ _, ?_⟩
    intro hsub
    have hi_mem := hsub (Finset.mem_univ i)
    simp at hi_mem
  rw [Finset.card_fin] at hlt
  exact hlt.trans_le ha

/-- In particular, if the slowest arc `M - 1` has capacity at least `n`, then both greedy routing
and the offline problem are feasible on `I`. -/
theorem isGreedyFeasible_of_last_arc_capacity {M n : ℕ} [NeZero M] (S : ParallelNetwork M)
    (I : InputSequence n)
    (hlast : n ≤ S.capacity ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩) :
    IsGreedyFeasible S I :=
  isGreedyFeasible_of_slack_capacity S I ⟨⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩, hlast⟩

/-- Three-arc parallel highway network with capacities `(20, 24, 100)` and monotone travel times
`(20, 24, 130)`, instantiating `ParallelNetwork 3` on the Bay Area highway parameters. -/
noncomputable def bayAreaHighwayNetwork : ParallelNetwork 3 where
  capacity := ![20, 24, 100]
  travelTime := ![20, 24, 130]
  travelTime_pos a := by fin_cases a <;> norm_num
  travelTime_mono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num
@[simp, grind =] theorem bayAreaHighwayNetwork_capacity_zero :
    bayAreaHighwayNetwork.capacity 0 = 20 := by rfl
@[simp, grind =] theorem bayAreaHighwayNetwork_capacity_one :
    bayAreaHighwayNetwork.capacity 1 = 24 := by rfl
@[simp, grind =] theorem bayAreaHighwayNetwork_capacity_two :
    bayAreaHighwayNetwork.capacity 2 = 100 := by rfl

/-- Three-user heterogeneous arrival sequence with values of time `(1, 9, 20)` and strictly
increasing arrival times `(0, 1, 2)`, instantiating `InputSequence 3`. -/
noncomputable def bayAreaSampleArrivals : InputSequence 3 where
  valueOfTime := ![1, 9, 20]
  arrivalTime := ![0, 1, 2]
  valueOfTime_pos i := by fin_cases i <;> norm_num
  arrivalTime_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢
  arrivalTime_zero _ := rfl

/-- Both greedy routing and offline discrete routing are feasible on `bayAreaHighwayNetwork` and
`bayAreaSampleArrivals`, with strictly positive optimal offline and fractional costs. -/
theorem bayAreaBenchmark_feasible_and_pos :
    IsGreedyFeasible bayAreaHighwayNetwork bayAreaSampleArrivals ∧
      0 < optFracCost bayAreaHighwayNetwork bayAreaSampleArrivals ∧
      optFracCost bayAreaHighwayNetwork bayAreaSampleArrivals ≤
        optCost bayAreaHighwayNetwork bayAreaSampleArrivals := by
  have hg : IsGreedyFeasible bayAreaHighwayNetwork bayAreaSampleArrivals :=
    isGreedyFeasible_of_last_arc_capacity bayAreaHighwayNetwork bayAreaSampleArrivals (by
      simp [bayAreaHighwayNetwork])
  exact ⟨hg, optFracCost_pos (by decide) hg.isOfflineFeasible.isFractionalFeasible,
    optFracCost_le_optCost hg.isOfflineFeasible⟩

end Papers.arxiv_2109_08706
