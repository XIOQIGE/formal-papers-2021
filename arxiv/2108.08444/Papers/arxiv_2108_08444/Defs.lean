module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traveling Tournament Problem `TTP(2)`: Core Definitions

This module defines the problem objects for Shinji Imahori's paper
*"A `1 + O(1/n)` approximation algorithm for TTP(2)"* (`arXiv:2108.08444`, Sections 1–2):

* `DRRSchedule n`: a double round-robin tournament on `n` teams over `2 * (n - 1)` slots.
* `TTP2Schedule n`: a double round-robin tournament satisfying the `TTP(2)` constraints
  (at most two consecutive away games, at most two consecutive home games, and no repeaters).
* `teamDist` and `totalDist`: traveling distances of teams starting and ending at their home
  venues under a distance matrix `d : Fin n → Fin n → ℝ`.
* `starWeight` (`s(i)`), `totalStarWeight` (`Δ`), `matchingWeight` (`d(M)`),
  `IsMinPerfectMatching`, and `realCycleCost` (real-valued closed-walk length on a list of
  vertices), reusing `TauCeti.PerfectMatching` and `SimpleGraph.IsMST`.

## Main definitions

* `Papers.arxiv_2108_08444.stepDist`: zero-diagonal step cost derived from a distance matrix.
* `Papers.arxiv_2108_08444.DRRSchedule`: double round-robin schedule on `Fin n`.
* `Papers.arxiv_2108_08444.TTP2Schedule`: feasible `TTP(2)` schedule on `Fin n`.
* `Papers.arxiv_2108_08444.teamDist`, `Papers.arxiv_2108_08444.totalDist`: traveling distances.
* `Papers.arxiv_2108_08444.starWeight`, `Papers.arxiv_2108_08444.totalStarWeight`: `s(i)` and
  `Δ`.
* `Papers.arxiv_2108_08444.matchingWeight`, `Papers.arxiv_2108_08444.IsMinPerfectMatching`:
  perfect matching weight and minimality on `TauCeti.PerfectMatching`.
* `Papers.arxiv_2108_08444.realCycleCost`: closed-walk length for real edge weights.

## Main results

* `Papers.arxiv_2108_08444.exists_optimal_ttp2Schedule`: finiteness of `TTP2Schedule n` implies
  existence of a minimum-distance schedule whenever a feasible schedule exists (`main.tex:670-672`).
* `Papers.arxiv_2108_08444.exists_isMinPerfectMatching`: existence of a minimum-weight perfect
  matching on any finite type of even cardinality.
* `Papers.arxiv_2108_08444.teamDist_le_blocks_add_singles`: return-home upper bound decomposing
  a team's traveling distance into 4-slot Phase 1 blocks and single-slot Phase 2 trips
  (`main.tex:559-561`).
-/

public section

namespace Papers.arxiv_2108_08444

/-! ### Step distance and metric helper lemmas -/

/-- Step distance between two venues: `0` when staying at the same venue, and `d u v` when
traveling between distinct venues (`main.tex:82-104`). -/
def stepDist {V : Type*} [DecidableEq V] (d : V → V → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else d u v

@[simp]
theorem stepDist_self {V : Type*} [DecidableEq V] (d : V → V → ℝ) (u : V) :
    stepDist d u u = 0 := by
  simp [stepDist]

theorem stepDist_of_ne {V : Type*} [DecidableEq V] (d : V → V → ℝ) {u v : V} (h : u ≠ v) :
    stepDist d u v = d u v := by
  simp [stepDist, h]

theorem stepDist_nonneg {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (u v : V) : 0 ≤ stepDist d u v := by
  unfold stepDist
  split_ifs
  · exact le_rfl
  · exact hnonneg u v

theorem stepDist_symm {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (u v : V) : stepDist d u v = stepDist d v u := by
  unfold stepDist
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', hsymm u v]

theorem stepDist_triangle {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w) (u v w : V) :
    stepDist d u w ≤ stepDist d u v + stepDist d v w := by
  by_cases huw : u = w
  · subst huw
    rw [stepDist_self]
    exact add_nonneg (stepDist_nonneg hnonneg u v) (stepDist_nonneg hnonneg v u)
  · by_cases huv : u = v
    · subst huv
      rw [stepDist_self, zero_add]
    · by_cases hvw : v = w
      · subst hvw
        rw [stepDist_self, add_zero]
      · rw [stepDist_of_ne d huw, stepDist_of_ne d huv, stepDist_of_ne d hvw]
        exact htri u v w

theorem stepDist_le {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (u v : V) : stepDist d u v ≤ d u v := by
  unfold stepDist
  split_ifs
  · exact hnonneg u v
  · exact le_rfl

/-! ### Double round-robin and `TTP(2)` schedules -/

/-- A double round-robin tournament on `n` teams over `2 * (n - 1)` slots (`main.tex:88-93`).
In each slot `r`, team `i` plays opponent `opp i r` at home (`isHome i r = true`) or away
(`isHome i r = false`), and every ordered pair of distinct teams meets once at home and once away.
-/
@[ext]
structure DRRSchedule (n : ℕ) where
  /-- Opponent of team `i` in slot `r`. -/
  opp : Fin n → Fin (2 * (n - 1)) → Fin n
  /-- Whether team `i` plays at home (`true`) or away (`false`) in slot `r`. -/
  isHome : Fin n → Fin (2 * (n - 1)) → Bool
  /-- No team plays itself. -/
  no_self : ∀ i r, opp i r ≠ i
  /-- Opponent assignment is symmetric in every slot. -/
  opp_symm : ∀ i r, opp (opp i r) r = i
  /-- In every game, one team is home and the other is away. -/
  home_symm : ∀ i r, isHome (opp i r) r = !(isHome i r)
  /-- Every ordered pair of distinct teams plays once at `i`'s home and once at `j`'s home. -/
  double_round_robin : ∀ i j, i ≠ j →
    (∃! r, opp i r = j ∧ isHome i r = true) ∧
    (∃! r, opp i r = j ∧ isHome i r = false)

/-- A feasible schedule for the Traveling Tournament Problem `TTP(2)` (`main.tex:120-137`):
a double round-robin tournament satisfying C1 (at most two consecutive away games), C2 (at most
two consecutive home games), and C3 (no-repeater). -/
@[ext]
structure TTP2Schedule (n : ℕ) extends DRRSchedule n where
  /-- C1: No team plays three consecutive away games. -/
  no_three_away : ∀ (i : Fin n) (r : ℕ) (hr : r + 2 < 2 * (n - 1)),
    ¬(isHome i ⟨r, by omega⟩ = false ∧
      isHome i ⟨r + 1, by omega⟩ = false ∧
      isHome i ⟨r + 2, by omega⟩ = false)
  /-- C2: No team plays three consecutive home games. -/
  no_three_home : ∀ (i : Fin n) (r : ℕ) (hr : r + 2 < 2 * (n - 1)),
    ¬(isHome i ⟨r, by omega⟩ = true ∧
      isHome i ⟨r + 1, by omega⟩ = true ∧
      isHome i ⟨r + 2, by omega⟩ = true)
  /-- C3: No pair of teams plays in two consecutive slots. -/
  no_repeater : ∀ (i : Fin n) (r : ℕ) (hr : r + 1 < 2 * (n - 1)),
    opp i ⟨r, by omega⟩ ≠ opp i ⟨r + 1, by omega⟩

/-- Relabeling a `DRRSchedule` by a permutation `σ` of teams: new team `i` plays the schedule of
`σ i` with opponents mapped back via `σ.symm`. -/
def DRRSchedule.relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : DRRSchedule n) : DRRSchedule n where
  opp i r := σ.symm (S.opp (σ i) r)
  isHome i r := S.isHome (σ i) r
  no_self i r h := S.no_self (σ i) r (by simpa [Equiv.symm_apply_eq] using h)
  opp_symm i r := by simp [S.opp_symm]
  home_symm i r := by simp [S.home_symm]
  double_round_robin i j hij := by
    have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    obtain ⟨⟨r₁, hr₁, huniq₁⟩, ⟨r₂, hr₂, huniq₂⟩⟩ := S.double_round_robin (σ i) (σ j) hne
    refine ⟨⟨r₁, ⟨?_, hr₁.2⟩, fun r hr => huniq₁ r ⟨?_, hr.2⟩⟩,
            ⟨r₂, ⟨?_, hr₂.2⟩, fun r hr => huniq₂ r ⟨?_, hr.2⟩⟩⟩
    · simp [hr₁.1]
    · exact (σ.symm_apply_eq).mp hr.1
    · simp [hr₂.1]
    · exact (σ.symm_apply_eq).mp hr.1

/-- Relabeling a `TTP2Schedule` by a permutation `σ` of teams preserves feasibility. -/
def TTP2Schedule.relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : TTP2Schedule n) :
    TTP2Schedule n where
  toDRRSchedule := S.toDRRSchedule.relabel σ
  no_three_away i r hr := S.no_three_away (σ i) r hr
  no_three_home i r hr := S.no_three_home (σ i) r hr
  no_repeater i r hr h := S.no_repeater (σ i) r hr (σ.symm.injective h)

@[simp]
theorem DRRSchedule.opp_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : DRRSchedule n)
    (i : Fin n) (r : Fin (2 * (n - 1))) :
    (S.relabel σ).opp i r = σ.symm (S.opp (σ i) r) := by rfl

@[simp]
theorem DRRSchedule.isHome_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : DRRSchedule n)
    (i : Fin n) (r : Fin (2 * (n - 1))) :
    (S.relabel σ).isHome i r = S.isHome (σ i) r := by rfl

@[simp]
theorem TTP2Schedule.toDRRSchedule_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : TTP2Schedule n) :
    (S.relabel σ).toDRRSchedule = S.toDRRSchedule.relabel σ := by rfl

/-- The finite type of `TTP2Schedule n` embeds into `(Fin n → Fin (2 * (n - 1)) → Fin n × Bool)`,
so `TTP2Schedule n` is finite. -/
theorem finite_ttp2Schedule (n : ℕ) : Finite (TTP2Schedule n) := by
  refine Finite.of_injective
    (fun S : TTP2Schedule n => fun i r => (S.opp i r, S.isHome i r)) ?_
  intro S₁ S₂ h
  apply TTP2Schedule.ext
  · funext i r
    exact congrArg Prod.fst (congrFun (congrFun h i) r)
  · funext i r
    exact congrArg Prod.snd (congrFun (congrFun h i) r)

/-! ### Venue sequences and traveling distances -/

/-- The venue (identified with its home team) where team `i` plays in slot `r`. -/
def DRRSchedule.venue {n : ℕ} (S : DRRSchedule n) (i : Fin n) (r : Fin (2 * (n - 1))) : Fin n :=
  if S.isHome i r then i else S.opp i r

@[simp]
theorem DRRSchedule.venue_of_isHome {n : ℕ} (S : DRRSchedule n) (i : Fin n)
    (r : Fin (2 * (n - 1))) (h : S.isHome i r = true) : S.venue i r = i := by
  simp [DRRSchedule.venue, h]

@[simp]
theorem DRRSchedule.venue_of_isAway {n : ℕ} (S : DRRSchedule n) (i : Fin n)
    (r : Fin (2 * (n - 1))) (h : S.isHome i r = false) : S.venue i r = S.opp i r := by
  simp [DRRSchedule.venue, h]

/-- Location of team `i` at time index `t : ℕ`: at home venue `i` before slot `0` (`t = 0`),
at `S.venue i ⟨t - 1, _⟩` during slot `t - 1` (`1 ≤ t ≤ 2 * (n - 1)`), and back at home venue
`i` after the last slot (`t > 2 * (n - 1)`). -/
def DRRSchedule.loc {n : ℕ} (S : DRRSchedule n) (i : Fin n) (t : ℕ) : Fin n :=
  if h0 : t = 0 then i
  else if h1 : t ≤ 2 * (n - 1) then S.venue i ⟨t - 1, by omega⟩
  else i

@[simp]
theorem DRRSchedule.loc_zero {n : ℕ} (S : DRRSchedule n) (i : Fin n) :
    S.loc i 0 = i := by
  simp [DRRSchedule.loc]

theorem DRRSchedule.loc_slot {n : ℕ} (S : DRRSchedule n) (i : Fin n) (r : ℕ)
    (hr : r < 2 * (n - 1)) : S.loc i (r + 1) = S.venue i ⟨r, hr⟩ := by
  unfold DRRSchedule.loc
  have h2 : r + 1 ≤ 2 * (n - 1) := by omega
  simp [h2]

theorem DRRSchedule.loc_after {n : ℕ} (S : DRRSchedule n) (i : Fin n) (t : ℕ)
    (ht : 2 * (n - 1) < t) : S.loc i t = i := by
  unfold DRRSchedule.loc
  have h1 : t ≠ 0 := by omega
  have h2 : ¬(t ≤ 2 * (n - 1)) := by omega
  simp [h1, h2]

/-- Traveling distance of team `i` in schedule `S` (`main.tex:95-104`): sum of step distances
between consecutive locations from before slot `0` through returning home after the last slot. -/
def teamDist {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) (i : Fin n) : ℝ :=
  ∑ t ∈ Finset.range (2 * (n - 1) + 1), stepDist d (S.loc i t) (S.loc i (t + 1))

theorem teamDist_eq_sum {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) (i : Fin n) :
    teamDist d S i =
      ∑ t ∈ Finset.range (2 * (n - 1) + 1), stepDist d (S.loc i t) (S.loc i (t + 1)) := by rfl

/-- Total traveling distance of all `n` teams in schedule `S` (`main.tex:106-107`). -/
def totalDist {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) : ℝ :=
  ∑ i : Fin n, teamDist d S i

theorem totalDist_eq_sum {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) :
    totalDist d S = ∑ i : Fin n, teamDist d S i := by rfl

theorem teamDist_nonneg {n : ℕ} {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v)
    (S : DRRSchedule n) (i : Fin n) : 0 ≤ teamDist d S i :=
  Finset.sum_nonneg fun _ _ => stepDist_nonneg hnonneg _ _

theorem totalDist_nonneg {n : ℕ} {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v)
    (S : DRRSchedule n) : 0 ≤ totalDist d S :=
  Finset.sum_nonneg fun i _ => teamDist_nonneg hnonneg S i

/-- Relabeling teams and distance matrix simultaneously preserves `teamDist`. -/
theorem teamDist_relabel {n : ℕ} (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : DRRSchedule n) (i : Fin n) :
    teamDist (fun u v => d (σ u) (σ v)) (S.relabel σ) i = teamDist d S (σ i) := by
  unfold teamDist
  refine Finset.sum_congr rfl fun t _ => ?_
  have hloc : ∀ k : ℕ, σ ((S.relabel σ).loc i k) = S.loc (σ i) k := by
    intro k
    unfold DRRSchedule.loc DRRSchedule.venue DRRSchedule.relabel
    split_ifs <;> simp
  unfold stepDist
  rw [← hloc t, ← hloc (t + 1)]
  simp [σ.injective.eq_iff]

/-- Relabeling teams and distance matrix simultaneously preserves `totalDist`. -/
theorem totalDist_relabel {n : ℕ} (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : DRRSchedule n) :
    totalDist (fun u v => d (σ u) (σ v)) (S.relabel σ) = totalDist d S := by
  unfold totalDist
  simp_rw [teamDist_relabel]
  exact Equiv.sum_comp σ (fun j => teamDist d S j)

/-- Existence of an optimal `TTP(2)` schedule whenever the set of feasible schedules is nonempty
(finite enumeration for constant `n < 30`, `main.tex:670-672`). -/
theorem exists_optimal_ttp2Schedule {n : ℕ} (d : Fin n → Fin n → ℝ)
    (hne : Nonempty (TTP2Schedule n)) :
    ∃ S : TTP2Schedule n, ∀ S' : TTP2Schedule n, totalDist d S.toDRRSchedule ≤
      totalDist d S'.toDRRSchedule := by
  classical
  have _ : Finite (TTP2Schedule n) := finite_ttp2Schedule n
  let _ : Fintype (TTP2Schedule n) := Fintype.ofFinite (TTP2Schedule n)
  obtain ⟨S, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun S : TTP2Schedule n => totalDist d S.toDRRSchedule) Finset.univ_nonempty
  exact ⟨S, fun S' => hmin S' (Finset.mem_univ S')⟩

/-! ### Return-home segment upper bound (`main.tex:559-561`) -/

/-- Traveling distance of team `i` within a 4-slot block starting at slot `4 * b`, assuming team
`i` starts at its home venue before the block and returns home after the block. -/
def blockReturnDist {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) (i : Fin n)
    (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1)) : ℝ :=
  let v0 := S.venue i ⟨4 * b, by omega⟩
  let v1 := S.venue i ⟨4 * b + 1, by omega⟩
  let v2 := S.venue i ⟨4 * b + 2, by omega⟩
  let v3 := S.venue i ⟨4 * b + 3, by omega⟩
  stepDist d i v0 + stepDist d v0 v1 + stepDist d v1 v2 + stepDist d v2 v3 + stepDist d v3 i

theorem blockReturnDist_eq {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) (i : Fin n)
    (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1)) :
    blockReturnDist d S i b hb =
      let v0 := S.venue i ⟨4 * b, by omega⟩
      let v1 := S.venue i ⟨4 * b + 1, by omega⟩
      let v2 := S.venue i ⟨4 * b + 2, by omega⟩
      let v3 := S.venue i ⟨4 * b + 3, by omega⟩
      stepDist d i v0 + stepDist d v0 v1 + stepDist d v1 v2 +
        stepDist d v2 v3 + stepDist d v3 i := by
  rfl

/-- Round-trip cost of a single slot `r` for team `i`: `2 * d i (S.opp i r)` if away, `0` if home.
-/
def slotRoundTripDist {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n) (i : Fin n)
    (r : Fin (2 * (n - 1))) : ℝ :=
  stepDist d i (S.venue i r) + stepDist d (S.venue i r) i

theorem slotRoundTripDist_eq {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (S : DRRSchedule n) (i : Fin n) (r : Fin (2 * (n - 1))) :
    slotRoundTripDist d S i r = if S.isHome i r then 0 else 2 * d i (S.opp i r) := by
  unfold slotRoundTripDist
  cases h : S.isHome i r
  · simp only [DRRSchedule.venue_of_isAway S i r h, Bool.false_eq_true, ↓reduceIte]
    rw [stepDist_of_ne d (S.no_self i r).symm, stepDist_of_ne d (S.no_self i r),
      hsymm (S.opp i r) i]
    ring
  · simp [DRRSchedule.venue_of_isHome S i r h]

private theorem sum_range_stepDist_le_blocks_aux {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : DRRSchedule n) (i : Fin n) (B : ℕ) (hB : 4 * B ≤ 2 * (n - 1)) :
    (∑ t ∈ Finset.range (4 * B), stepDist d (S.loc i t) (S.loc i (t + 1))) +
      stepDist d (S.loc i (4 * B)) i ≤
    ∑ b : Fin B, blockReturnDist d S i b.val (by omega) := by
  induction B with
  | zero =>
    simp
  | succ B ih =>
    have hB' : 4 * B ≤ 2 * (n - 1) := by omega
    have h4 : 4 * (B + 1) = 4 * B + 4 := by omega
    rw [Fin.sum_univ_castSucc, h4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have htri0 := stepDist_triangle hnonneg htri (S.loc i (4 * B)) i (S.loc i (4 * B + 1))
    have hloc1 := S.loc_slot i (4 * B) (by omega)
    have hloc2 := S.loc_slot i (4 * B + 1) (by omega)
    have hloc3 := S.loc_slot i (4 * B + 2) (by omega)
    have hloc4 := S.loc_slot i (4 * B + 3) (by omega)
    have hblk : blockReturnDist d S i (Fin.last B).val (by omega) =
        stepDist d i (S.loc i (4 * B + 1)) +
        stepDist d (S.loc i (4 * B + 1)) (S.loc i (4 * B + 2)) +
        stepDist d (S.loc i (4 * B + 2)) (S.loc i (4 * B + 3)) +
        stepDist d (S.loc i (4 * B + 3)) (S.loc i (4 * B + 4)) +
        stepDist d (S.loc i (4 * B + 4)) i := by
      simp only [Fin.val_last, blockReturnDist, hloc1, hloc2, hloc3, hloc4]
    have hih := ih hB'
    have hcongr : ∑ b : Fin B, blockReturnDist d S i (Fin.castSucc b).val (by omega) =
        ∑ b : Fin B, blockReturnDist d S i b.val (by omega) := rfl
    rw [hcongr, hblk]
    linarith

private theorem sum_tail_stepDist_le_roundTrips {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : DRRSchedule n) (i : Fin n) (K M : ℕ) (hKM : K + M = 2 * (n - 1)) :
    ∑ t ∈ Finset.range (M + 1), stepDist d (S.loc i (K + t)) (S.loc i (K + t + 1)) ≤
    stepDist d (S.loc i K) i +
      ∑ s : Fin M, slotRoundTripDist d S i ⟨K + s.val, by omega⟩ := by
  induction M generalizing K with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    rw [S.loc_after i (K + 1) (by omega)]
  | succ M ih =>
    have hstep : ∑ t ∈ Finset.range (M + 1 + 1),
        stepDist d (S.loc i (K + t)) (S.loc i (K + t + 1)) =
      stepDist d (S.loc i K) (S.loc i (K + 1)) +
      ∑ t ∈ Finset.range (M + 1),
        stepDist d (S.loc i (K + 1 + t)) (S.loc i (K + 1 + t + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, add_comm _ (stepDist d _ _)]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show K + (t + 1) = K + 1 + t by omega]
    rw [hstep, Fin.sum_univ_succ]
    have htri0 := stepDist_triangle hnonneg htri (S.loc i K) i (S.loc i (K + 1))
    have hlocK1 := S.loc_slot i K (by omega)
    have hih := ih (K + 1) (by omega)
    have hcongr : ∑ s : Fin M, slotRoundTripDist d S i ⟨K + (Fin.succ s).val, by omega⟩ =
        ∑ s : Fin M, slotRoundTripDist d S i ⟨K + 1 + s.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; ext; dsimp; omega
    rw [hcongr]
    have hrt0 : slotRoundTripDist d S i ⟨K + (0 : Fin (M + 1)).val, by omega⟩ =
        stepDist d i (S.loc i (K + 1)) + stepDist d (S.loc i (K + 1)) i := by
      simp only [Fin.val_zero, Nat.add_zero, slotRoundTripDist, hlocK1]
    rw [hrt0]
    linarith

/-- Return-home upper bound (`main.tex:559-561`): if the `2 * (n - 1)` slots split into `B`
4-slot blocks (`4 * B` slots) followed by `M` single slots (`4 * B + M = 2 * (n - 1)`), then
team `i`'s actual traveling distance is at most the sum of its 4-slot block return distances plus
the single-slot round-trip distances in the remaining `M` slots. -/
theorem teamDist_le_blocks_add_singles {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : DRRSchedule n) (i : Fin n) (B M : ℕ) (hBM : 4 * B + M = 2 * (n - 1)) :
    teamDist d S i ≤
      (∑ b : Fin B, blockReturnDist d S i b.val (by omega)) +
      (∑ s : Fin M, slotRoundTripDist d S i ⟨4 * B + s.val, by omega⟩) := by
  have h1 := sum_range_stepDist_le_blocks_aux hnonneg htri S i B (by omega)
  have h2 := sum_tail_stepDist_le_roundTrips hnonneg htri S i (4 * B) M hBM
  have htot : teamDist d S i =
      (∑ t ∈ Finset.range (4 * B), stepDist d (S.loc i t) (S.loc i (t + 1))) +
      (∑ t ∈ Finset.range (M + 1), stepDist d (S.loc i (4 * B + t)) (S.loc i (4 * B + t + 1))) := by
    unfold teamDist
    rw [show 2 * (n - 1) + 1 = 4 * B + (M + 1) by omega, Finset.sum_range_add]
  linarith

/-! ### Star weights, matchings, spanning trees, and real cycle costs -/

/-- Sum of distances from team `i` to all other teams (`s(i) := ∑_{j ≠ i} d_{ij}`,
`main.tex:165`). -/
def starWeight {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, d i j

theorem starWeight_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (i : V) :
    starWeight d i = ∑ j ∈ Finset.univ.erase i, d i j := by rfl

/-- Sum of all star weights (`Δ := ∑_i s(i)`, `main.tex:166`). -/
def totalStarWeight {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) : ℝ :=
  ∑ i : V, starWeight d i

theorem totalStarWeight_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → ℝ) :
    totalStarWeight d = ∑ i : V, starWeight d i := by rfl

theorem starWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (i : V) : 0 ≤ starWeight d i :=
  Finset.sum_nonneg fun j _ => hnonneg i j

theorem totalStarWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) : 0 ≤ totalStarWeight d :=
  Finset.sum_nonneg fun i _ => starWeight_nonneg hnonneg i

theorem starWeight_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (σ : Equiv.Perm V) (i : V) :
    starWeight (fun u v => d (σ u) (σ v)) i = starWeight d (σ i) := by
  unfold starWeight
  refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun h => hj.1 (σ.injective h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro y hy
    rw [Finset.mem_erase] at hy
    refine ⟨σ.symm y, Finset.mem_erase.mpr ⟨fun h => hy.1 (by simpa using congrArg σ h),
      Finset.mem_univ _⟩, by simp⟩
  · intro _ _; rfl

theorem totalStarWeight_relabel {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (σ : Equiv.Perm V) :
    totalStarWeight (fun u v => d (σ u) (σ v)) = totalStarWeight d := by
  unfold totalStarWeight
  simp_rw [starWeight_relabel]
  exact Equiv.sum_comp σ (fun j => starWeight d j)

/-- Weight `d(M)` of a perfect matching `M : TauCeti.PerfectMatching V` (`main.tex:167`).
Each matched unordered pair `{i, M i}` is counted once via `(1 / 2) * ∑ i, d i (M i)`. -/
noncomputable def matchingWeight {V : Type*} [Fintype V] (d : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, d i (M.val i)

theorem matchingWeight_eq_half_sum {V : Type*} [Fintype V] (d : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) :
    matchingWeight d M = (1 / 2 : ℝ) * ∑ i : V, d i (M.val i) := by rfl

theorem matchingWeight_nonneg {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (M : TauCeti.PerfectMatching V) : 0 ≤ matchingWeight d M :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnonneg i (M.val i))

/-- `M` is a minimum-weight perfect matching on `V` with respect to `d` (`main.tex:160-167`). -/
def IsMinPerfectMatching {V : Type*} [Fintype V] (d : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) : Prop :=
  ∀ M' : TauCeti.PerfectMatching V, matchingWeight d M ≤ matchingWeight d M'

theorem IsMinPerfectMatching.le {V : Type*} [Fintype V] {d : V → V → ℝ}
    {M : TauCeti.PerfectMatching V} (hM : IsMinPerfectMatching d M)
    (M' : TauCeti.PerfectMatching V) : matchingWeight d M ≤ matchingWeight d M' :=
  hM M'

theorem isMinPerfectMatching_of_forall_le {V : Type*} [Fintype V] {d : V → V → ℝ}
    {M : TauCeti.PerfectMatching V}
    (h : ∀ M' : TauCeti.PerfectMatching V, matchingWeight d M ≤ matchingWeight d M') :
    IsMinPerfectMatching d M := h

theorem matchingWeight_congr {V : Type*} [Fintype V]
    (d : V → V → ℝ) (σ : Equiv.Perm V) (M : TauCeti.PerfectMatching V) :
    matchingWeight (fun u v => d (σ u) (σ v)) (TauCeti.PerfectMatching.congr σ.symm M) =
      matchingWeight d M := by
  unfold matchingWeight
  congr 1
  have happly : ∀ i : V, σ ((TauCeti.PerfectMatching.congr σ.symm M).val i) = M.val (σ i) := by
    intro i
    simp [TauCeti.PerfectMatching.congr_val]
  simp_rw [happly]
  exact Equiv.sum_comp σ (fun j => d j (M.val j))

theorem isMinPerfectMatching_congr {V : Type*} [Fintype V]
    {d : V → V → ℝ} (σ : Equiv.Perm V) {M : TauCeti.PerfectMatching V}
    (hM : IsMinPerfectMatching d M) :
    IsMinPerfectMatching (fun u v => d (σ u) (σ v)) (TauCeti.PerfectMatching.congr σ.symm M) := by
  intro M'
  rw [matchingWeight_congr]
  have hback : matchingWeight (fun u v => d (σ u) (σ v)) M' =
      matchingWeight d (TauCeti.PerfectMatching.congr σ M') := by
    have h1 := matchingWeight_congr (fun u v => d (σ u) (σ v)) σ.symm M'
    have hsym : σ.symm.symm = σ := rfl
    rw [hsym] at h1
    simpa using h1.symm
  rw [hback]
  exact hM (TauCeti.PerfectMatching.congr σ M')

/-- Every finite type of even cardinality admits a minimum-weight perfect matching. -/
theorem exists_isMinPerfectMatching {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) (d : V → V → ℝ) :
    ∃ M : TauCeti.PerfectMatching V, IsMinPerfectMatching d M := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card (TauCeti.PerfectMatching V) = Nat.doubleFactorial (2 * m - 1) :=
    TauCeti.card_perfectMatching V (by omega)
  have hpos : 0 < Fintype.card (TauCeti.PerfectMatching V) := by
    rw [hcard]
    have : ∀ k : ℕ, 0 < Nat.doubleFactorial k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k with
        | 0 => simp
        | 1 => simp
        | k + 2 =>
          rw [Nat.doubleFactorial_add_two]
          exact Nat.mul_pos (by omega) (ih k (by omega))
    exact this (2 * m - 1)
  have _ : Nonempty (TauCeti.PerfectMatching V) := Fintype.card_pos_iff.mp hpos
  obtain ⟨M, -, hmin⟩ := Finset.exists_min_image Finset.univ (matchingWeight d) Finset.univ_nonempty
  exact ⟨M, fun M' => hmin M' (Finset.mem_univ M')⟩

/-- Symmetric distance lifted to unordered pairs `Sym2 V` for `SimpleGraph.IsMST`. -/
def edgeWeight {V : Type*} (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u) : Sym2 V → ℝ :=
  Sym2.lift ⟨d, hsymm⟩

@[simp]
theorem edgeWeight_mk {V : Type*} (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u) (u v : V) :
    edgeWeight d hsymm s(u, v) = d u v := by
  simp [edgeWeight]

/-- Real-valued closed-walk cost along a list of vertices `t`, summing `stepDist d` over
consecutive pairs wrapping from the last vertex back to the first. -/
def realCycleCost {V : Type*} [DecidableEq V] (d : V → V → ℝ) (t : List V) : ℝ :=
  (List.zipWith (stepDist d) t (t.rotate 1)).sum

@[simp]
theorem realCycleCost_nil {V : Type*} [DecidableEq V] (d : V → V → ℝ) :
    realCycleCost d [] = 0 := by
  simp [realCycleCost]

theorem realCycleCost_eq_sum_zipWith {V : Type*} [DecidableEq V] (d : V → V → ℝ) (t : List V) :
    realCycleCost d t = (List.zipWith (stepDist d) t (t.rotate 1)).sum := by rfl

private theorem list_sum_zipWith_nonneg {V : Type*} {f : V → V → ℝ} (hf : ∀ u v, 0 ≤ f u v) :
    ∀ (l₁ l₂ : List V), 0 ≤ (List.zipWith f l₁ l₂).sum
  | [], _ => by simp
  | _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact add_nonneg (hf a b) (list_sum_zipWith_nonneg hf l₁ l₂)

theorem realCycleCost_nonneg {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (t : List V) : 0 ≤ realCycleCost d t :=
  list_sum_zipWith_nonneg (stepDist_nonneg hnonneg) t (t.rotate 1)

theorem realCycleCost_rotate {V : Type*} [DecidableEq V] (d : V → V → ℝ) (t : List V) (k : ℕ) :
    realCycleCost d (t.rotate k) = realCycleCost d t := by
  unfold realCycleCost
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
    ← List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate t 1).symm]
  exact (List.rotate_perm _ _).sum_eq

theorem realCycleCost_append_comm {V : Type*} [DecidableEq V] (d : V → V → ℝ)
    (A X : List V) : realCycleCost d (A ++ X) = realCycleCost d (X ++ A) := by
  rw [← realCycleCost_rotate d (A ++ X) A.length, List.rotate_append_length_eq]

theorem realCycleCost_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (d : W → W → ℝ) (f : V ≃ W) (t : List V) :
    realCycleCost d (t.map f) = realCycleCost (fun u v => d (f u) (f v)) t := by
  unfold realCycleCost
  rw [← List.map_rotate, List.zipWith_map]
  congr 1
  have hfn : (fun a b => stepDist d (f a) (f b)) = stepDist (fun u v => d (f u) (f v)) := by
    funext a b
    unfold stepDist
    simp [f.injective.eq_iff]
  rw [hfn]

end Papers.arxiv_2108_08444
