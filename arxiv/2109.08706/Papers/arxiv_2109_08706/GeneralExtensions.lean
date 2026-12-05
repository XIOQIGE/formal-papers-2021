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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extensions to General Road Networks and Congestion Cost Functions

Formalizes under standard Lean axioms the two model extensions and deterministic impossibility
results from `arXiv:2109.08706v1` (Section 3.2.2, Appendices A.5–A.6 and B.1–B.2):

1. **General directed road networks**: directed multigraphs via `Quiver V` and `Quiver.Path`,
   continuous-time arc capacity (`IsRoadFeasible`) and edge-entry timestamp equivalence
   (`isRoadFeasible_iff_entryTimes`), origin-arrival-only capacity (`IsOriginTimeRoadFeasible`) and
   counterexample (`errata_eq22_originTime_counterexample`), causal online routing
   (`OnlineRoadAlg`), offline optimum (`roadOptCost`), instance-family competitive ratio
   (`roadCompetitiveRatioOn`), and unbounded OTR-I competitive ratio on the four-arc
   series-parallel network (`spNetwork`, `unbounded_competitive_ratio_series_parallel`,
   `lt_roadCompetitiveRatio_series_parallel`).
2. **Parallel networks with load-dependent congestion costs**: monotone
   arc cost functions (`CongestionNetwork`), well-founded recursive active loads
   (`activeUsersAtArrival`), arrival-timestamp capacity (`IsCongestionFeasible`), causal online arc
   selection (`OnlineCongestionAlg`), offline optimum (`congestionOptCost`), instance-family
   competitive ratio (`congestionCompetitiveRatioOn`), and unbounded OTR-I competitive ratio
   (`unbounded_competitive_ratio_general_cost`, `lt_congestionCompetitiveRatio_general_cost`).
-/

public section

open scoped ENNReal Finset

namespace Papers.arxiv_2109_08706

private lemma finite_sInf_mem {S : Set ℝ} (hFin : S.Finite) (hNe : S.Nonempty) : sInf S ∈ S := by
  classical
  obtain ⟨m, hmF, hmMin⟩ :=
    Finset.exists_min_image hFin.toFinset id (hFin.toFinset_nonempty.mpr hNe)
  have hmS : m ∈ S := hFin.mem_toFinset.mp hmF
  have hLow : ∀ x ∈ S, m ≤ x := fun x hx ↦ hmMin x (hFin.mem_toFinset.mpr hx)
  exact (le_antisymm (csInf_le ⟨m, hLow⟩ hmS) (le_csInf hNe hLow)).symm ▸ hmS

private lemma finite_sInf_le {S : Set ℝ} (hFin : S.Finite) {x : ℝ} (hx : x ∈ S) : sInf S ≤ x := by
  classical
  obtain ⟨m, _, hmMin⟩ := Finset.exists_min_image hFin.toFinset id
    (hFin.toFinset_nonempty.mpr ⟨x, hx⟩)
  exact csInf_le ⟨m, fun y hy ↦ hmMin y (hFin.mem_toFinset.mpr hy)⟩ hx

private lemma ratio_gt_of_bounds {B alg opt lb ub : ℝ} (hlb_pos : 0 < lb) (_hub_pos : 0 < ub)
    (hopt_pos : 0 < opt) (hopt_ub : opt ≤ ub) (halg_lb : lb ≤ alg) (hB : ub * max B 0 < lb) :
    B < alg / opt := by
  rw [lt_div_iff₀ hopt_pos]
  by_cases hB0 : B ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hB0 (le_of_lt hopt_pos)]
  · push Not at hB0; rw [max_eq_left (le_of_lt hB0)] at hB
    linarith [mul_le_mul_of_nonneg_left hopt_ub (le_of_lt hB0)]

private lemma strictMono_vec2 {a b : ℝ} (h1 : a < b) : StrictMono ![a, b] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma strictMono_vec3 {a b c : ℝ} (h1 : a < b) (h2 : b < c) : StrictMono ![a, b, c] := by
  have h13 : a < c := lt_trans h1 h2
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma strictMono_vec4 {a b c d : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    StrictMono ![a, b, c, d] := by
  have h13 : a < c := lt_trans h1 h2
  have h24 : b < d := lt_trans h2 h3
  have h14 : a < d := lt_trans h13 h3
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-! ### Part 1: General (Non-Parallel) Directed Road Networks -/

/-- Bundled directed arc in a quiver `V`. -/
structure RoadEdge (V : Type*) [Quiver V] where
  /-- Source vertex of the directed arc. -/
  src : V
  /-- Destination vertex of the directed arc. -/
  dst : V
  /-- Directed arrow from `src` to `dst`. -/
  hom : src ⟶ dst

/-- Directed road network on quiver `V` with positive arc traversal times and integer capacities. -/
structure GeneralRoadNetwork (V : Type*) [Quiver V] where
  /-- Fixed traversal time required to cross a directed arc. -/
  edgeTime : ∀ {u v : V}, (u ⟶ v) → ℝ
  /-- Maximum number of users allowed to traverse a directed arc simultaneously. -/
  edgeCap : ∀ {u v : V}, (u ⟶ v) → ℕ
  /-- Every directed arc has strictly positive traversal time. -/
  edgeTime_pos : ∀ {u v : V} (e : u ⟶ v), 0 < edgeTime e

/-- Finite nonempty menu of non-trivial directed paths for each active OD pair `w : W`. -/
structure RouteMenu (V : Type*) [Quiver V] (W : Type*) where
  /-- Origin vertex of an origin-destination pair. -/
  orig : W → V
  /-- Destination vertex of an origin-destination pair. -/
  dst : W → V
  /-- Number of admissible routes for an origin-destination pair. -/
  numRoutes : W → ℕ
  /-- Each active origin-destination pair admits at least one route. -/
  numRoutes_pos : ∀ w : W, 0 < numRoutes w
  /-- Indexed route path from `orig w` to `dst w`. -/
  route : ∀ w : W, Fin (numRoutes w) → Quiver.Path (orig w) (dst w)
  /-- Each admissible route traverses at least one directed arc. -/
  route_length_pos : ∀ (w : W) (r : Fin (numRoutes w)), 0 < (route w r).length

/-- Sequential arrival instance of `n` users on a road network with active OD-pair type `W`. -/
structure RoadInputSequence (W : Type*) (n : ℕ) where
  /-- Strictly positive value-of-time weight of each arriving user. -/
  valueOfTime : Fin n → ℝ
  /-- Arrival timestamp of each user at their origin node. -/
  arrivalTime : Fin n → ℝ
  /-- Origin-destination pair requested by each arriving user. -/
  odPair : Fin n → W
  /-- Every user has strictly positive value of time. -/
  valueOfTime_pos : ∀ i : Fin n, 0 < valueOfTime i
  /-- User arrival timestamps are strictly increasing. -/
  arrivalTime_strictMono : StrictMono arrivalTime
  /-- When at least one user arrives, the first user arrives at time `0`. -/
  arrivalTime_zero : ∀ h : 0 < n, arrivalTime ⟨0, h⟩ = 0

/-- All user arrival times in a `RoadInputSequence` are nonnegative. -/
lemma RoadInputSequence.arrivalTime_nonneg {W : Type*} {n : ℕ} (I : RoadInputSequence W n)
    (i : Fin n) : 0 ≤ I.arrivalTime i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hle : (⟨0, hn⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
  linarith [I.arrivalTime_zero hn, I.arrivalTime_strictMono.monotone hle]

section GeneralRoadModel

variable {V : Type*} [Quiver V] {W : Type*}

/-- Total traversal time along a directed quiver path `p`, summing `G.edgeTime` over its arcs. -/
def pathTravelTime (G : GeneralRoadNetwork V) {u : V} : ∀ {v : V}, Quiver.Path u v → ℝ
  | _, .nil => 0
  | _, .cons p e => pathTravelTime G p + G.edgeTime e

@[simp] lemma pathTravelTime_nil (G : GeneralRoadNetwork V) (u : V) :
    pathTravelTime G (.nil : Quiver.Path u u) = 0 := by rfl

@[simp] lemma pathTravelTime_cons (G : GeneralRoadNetwork V) {u b c : V}
    (p : Quiver.Path u b) (e : b ⟶ c) :
    pathTravelTime G (p.cons e) = pathTravelTime G p + G.edgeTime e := by rfl

/-- Total traversal time along any directed path in `G` is nonnegative. -/
lemma pathTravelTime_nonneg (G : GeneralRoadNetwork V) {u v : V} (p : Quiver.Path u v) :
    0 ≤ pathTravelTime G p := by
  induction p with
  | nil => simp
  | cons p e ih => simp only [pathTravelTime_cons]; linarith [G.edgeTime_pos e]

/-- Any directed path of positive edge length has strictly positive traversal time. -/
lemma pathTravelTime_pos_of_length_pos (G : GeneralRoadNetwork V) {u v : V}
    {p : Quiver.Path u v} (hp : 0 < p.length) : 0 < pathTravelTime G p := by
  cases p with
  | nil => simp at hp
  | cons q e =>
    simp only [pathTravelTime_cons]; linarith [pathTravelTime_nonneg G q, G.edgeTime_pos e]

/-- Ordered list of `(edge, entryTime, exitTime)` triples traversed along `p` starting at `τ`. -/
def pathEdgeIntervals (G : GeneralRoadNetwork V) (τ : ℝ) {u : V} :
    ∀ {v : V}, Quiver.Path u v → List (RoadEdge V × ℝ × ℝ)
  | _, .nil => []
  | _, @Quiver.Path.cons _ _ _ b c p e =>
    pathEdgeIntervals G τ p ++
      [(⟨b, c, e⟩, τ + pathTravelTime G p, τ + pathTravelTime G p + G.edgeTime e)]

@[simp] lemma pathEdgeIntervals_nil (G : GeneralRoadNetwork V) (τ : ℝ) (u : V) :
    pathEdgeIntervals G τ (.nil : Quiver.Path u u) = [] := by rfl

@[simp] lemma pathEdgeIntervals_cons (G : GeneralRoadNetwork V) (τ : ℝ) {u b c : V}
    (p : Quiver.Path u b) (e : b ⟶ c) :
    pathEdgeIntervals G τ (p.cons e) = pathEdgeIntervals G τ p ++
      [(⟨b, c, e⟩, τ + pathTravelTime G p, τ + pathTravelTime G p + G.edgeTime e)] := by rfl

/-- Predicate stating that a user departing at `τ` along `p` traverses arc `e` at real time `t`. -/
def IsTraversingEdgeAt (G : GeneralRoadNetwork V) (τ : ℝ) {u v : V}
    (p : Quiver.Path u v) (e : RoadEdge V) (t : ℝ) : Prop :=
  ∃ tIn tOut : ℝ, (e, tIn, tOut) ∈ pathEdgeIntervals G τ p ∧ t ∈ Set.Icc tIn tOut

/-- Explicit unfolding of `IsTraversingEdgeAt` in terms of `pathEdgeIntervals`. -/
lemma isTraversingEdgeAt_def (G : GeneralRoadNetwork V) (τ : ℝ) {u v : V}
    (p : Quiver.Path u v) (e : RoadEdge V) (t : ℝ) :
    IsTraversingEdgeAt G τ p e t ↔
      ∃ tIn tOut : ℝ, (e, tIn, tOut) ∈ pathEdgeIntervals G τ p ∧ t ∈ Set.Icc tIn tOut := by rfl

@[simp] lemma isTraversingEdgeAt_nil (G : GeneralRoadNetwork V) (τ : ℝ) (u : V)
    (e : RoadEdge V) (t : ℝ) : ¬ IsTraversingEdgeAt G τ (.nil : Quiver.Path u u) e t := by
  rintro ⟨_, _, hmem, _⟩; simp at hmem

@[simp] lemma isTraversingEdgeAt_cons (G : GeneralRoadNetwork V) (τ : ℝ) {u b c : V}
    (p : Quiver.Path u b) (f : b ⟶ c) (e : RoadEdge V) (t : ℝ) :
    IsTraversingEdgeAt G τ (p.cons f) e t ↔
      IsTraversingEdgeAt G τ p e t ∨
        (e = ⟨b, c, f⟩ ∧
          t ∈ Set.Icc (τ + pathTravelTime G p) (τ + pathTravelTime G p + G.edgeTime f)) := by
  rw [isTraversingEdgeAt_def]
  constructor
  · rintro ⟨tIn, tOut, hmem, ht⟩
    rw [pathEdgeIntervals_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hEq
    · exact Or.inl ⟨tIn, tOut, hmem, ht⟩
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact Or.inr ⟨rfl, ht⟩
  · rintro (⟨tIn, tOut, hmem, ht⟩ | ⟨rfl, ht⟩)
    · exact ⟨tIn, tOut, List.mem_append_left _ hmem, ht⟩
    · exact ⟨_, _, List.mem_append_right _ (List.mem_singleton.mpr rfl), ht⟩

/-- Discrete route assignment mapping each user `i` to a route index for `I.odPair i`. -/
abbrev RoadAssignment (menu : RouteMenu V W) {n : ℕ} (I : RoadInputSequence W n) : Type :=
  ∀ i : Fin n, Fin (menu.numRoutes (I.odPair i))

/-- Continuous-time arc-capacity feasibility across all directed arcs `e` and real times `t : ℝ`. -/
def IsRoadFeasible (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (σ : RoadAssignment menu I) : Prop :=
  ∀ (e : RoadEdge V) (t : ℝ),
    ({i : Fin n |
      IsTraversingEdgeAt G (I.arrivalTime i) (menu.route (I.odPair i) (σ i)) e t}).ncard ≤
      G.edgeCap e.hom

/-- Origin-departure-only arc-capacity condition checking occupancy only at `I.arrivalTime k`. -/
def IsOriginTimeRoadFeasible (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (σ : RoadAssignment menu I) : Prop :=
  ∀ (e : RoadEdge V) (k : Fin n),
    ({i : Fin n |
      IsTraversingEdgeAt G (I.arrivalTime i) (menu.route (I.odPair i) (σ i)) e
        (I.arrivalTime k)}).ncard ≤ G.edgeCap e.hom

/-- Continuous-time arc-capacity feasibility implies origin-departure-only feasibility. -/
lemma IsRoadFeasible.isOriginTimeRoadFeasible {G : GeneralRoadNetwork V}
    {menu : RouteMenu V W} {n : ℕ} {I : RoadInputSequence W n} {σ : RoadAssignment menu I}
    (h : IsRoadFeasible G menu I σ) : IsOriginTimeRoadFeasible G menu I σ :=
  fun e k ↦ h e (I.arrivalTime k)

/-- Continuous-time arc-capacity feasibility is equivalent to checking arc occupancy only at the
finitely many edge-entry timestamps `(e, tIn, tOut)` occurring along assigned user routes. -/
theorem isRoadFeasible_iff_entryTimes (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (σ : RoadAssignment menu I) :
    IsRoadFeasible G menu I σ ↔
      ∀ (e : RoadEdge V) (k : Fin n) (tIn tOut : ℝ),
        (e, tIn, tOut) ∈
            pathEdgeIntervals G (I.arrivalTime k) (menu.route (I.odPair k) (σ k)) →
          ({i : Fin n |
            IsTraversingEdgeAt G (I.arrivalTime i) (menu.route (I.odPair i) (σ i)) e
              tIn}).ncard ≤ G.edgeCap e.hom := by
  refine ⟨fun h e _ tIn _ _ ↦ h e tIn, fun hEntry e t ↦ ?_⟩
  classical
  let S : Set (Fin n) :=
    {i : Fin n | IsTraversingEdgeAt G (I.arrivalTime i) (menu.route (I.odPair i) (σ i)) e t}
  change S.ncard ≤ G.edgeCap e.hom
  by_cases hS : S.Nonempty
  · let entryOf : Fin n → ℝ := fun i ↦ if hi : i ∈ S then hi.choose else 0
    obtain ⟨k, hkF, hkMax⟩ :=
      Finset.exists_max_image S.toFinset entryOf (Set.toFinset_nonempty.mpr hS)
    have hkS : k ∈ S := Set.mem_toFinset.mp hkF
    have hkEntry : entryOf k = hkS.choose := by simp [entryOf, hkS]
    obtain ⟨tOutK, hkMem, hkIcc⟩ := hkS.choose_spec
    have hSub : S ⊆ {i : Fin n |
        IsTraversingEdgeAt G (I.arrivalTime i) (menu.route (I.odPair i) (σ i)) e hkS.choose} := by
      intro i hiS
      have hiEntry : entryOf i = hiS.choose := by simp [entryOf, hiS]
      obtain ⟨tOutI, hiMem, hiIcc⟩ := hiS.choose_spec
      have hle1 : hiS.choose ≤ hkS.choose := by linarith [hkMax i (Set.mem_toFinset.mpr hiS)]
      exact ⟨hiS.choose, tOutI, hiMem, ⟨hle1, le_trans hkIcc.1 hiIcc.2⟩⟩
    exact le_trans (Set.ncard_le_ncard hSub) (hEntry e k hkS.choose tOutK hkMem)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]; exact Nat.zero_le _

/-- Value-of-time weighted total route traversal cost of a discrete route assignment `σ`. -/
def roadAssignmentCost (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (σ : RoadAssignment menu I) : ℝ :=
  ∑ i : Fin n, I.valueOfTime i * pathTravelTime G (menu.route (I.odPair i) (σ i))

/-- Every route assignment has nonnegative weighted total cost. -/
lemma roadAssignmentCost_nonneg (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (σ : RoadAssignment menu I) :
    0 ≤ roadAssignmentCost G menu I σ :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_of_lt (I.valueOfTime_pos i)) (pathTravelTime_nonneg G _)

/-- On any nonempty arrival sequence, every route assignment has strictly positive weighted cost. -/
lemma roadAssignmentCost_pos (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (hn : 0 < n) (I : RoadInputSequence W n) (σ : RoadAssignment menu I) :
    0 < roadAssignmentCost G menu I σ := by
  unfold roadAssignmentCost
  have h0 : 0 < I.valueOfTime ⟨0, hn⟩ *
      pathTravelTime G (menu.route (I.odPair ⟨0, hn⟩) (σ ⟨0, hn⟩)) :=
    mul_pos (I.valueOfTime_pos ⟨0, hn⟩)
      (pathTravelTime_pos_of_length_pos G (menu.route_length_pos (I.odPair ⟨0, hn⟩) (σ ⟨0, hn⟩)))
  refine lt_of_lt_of_le h0 ?_
  exact Finset.single_le_sum
    (f := fun i : Fin n ↦ I.valueOfTime i * pathTravelTime G (menu.route (I.odPair i) (σ i)))
    (fun i _ ↦ mul_nonneg (le_of_lt (I.valueOfTime_pos i)) (pathTravelTime_nonneg G _))
    (Finset.mem_univ (⟨0, hn⟩ : Fin n))

/-- Existence of at least one continuous-time arc-capacity feasible route assignment for `I`. -/
def IsRoadOfflineFeasible (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) : Prop :=
  ∃ σ : RoadAssignment menu I, IsRoadFeasible G menu I σ

/-- Offline minimum total travel cost over all continuous-time feasible route assignments. -/
noncomputable def roadOptCost (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) : ℝ :=
  sInf (roadAssignmentCost G menu I '' {σ : RoadAssignment menu I | IsRoadFeasible G menu I σ})

/-- When `I` is offline feasible, `roadOptCost G menu I` is attained by a feasible assignment. -/
theorem exists_roadOptCost_eq (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) (hFeas : IsRoadOfflineFeasible G menu I) :
    ∃ σ : RoadAssignment menu I,
      IsRoadFeasible G menu I σ ∧ roadAssignmentCost G menu I σ = roadOptCost G menu I := by
  let S : Set ℝ :=
    roadAssignmentCost G menu I '' {σ : RoadAssignment menu I | IsRoadFeasible G menu I σ}
  obtain ⟨σ₀, hσ₀⟩ := hFeas
  rcases finite_sInf_mem (Set.toFinite S) ⟨_, σ₀, hσ₀, rfl⟩ with ⟨σ, hσ, hCost⟩
  exact ⟨σ, hσ, hCost⟩

/-- Any continuous-time feasible route assignment upper-bounds `roadOptCost`. -/
lemma roadOptCost_le_of_feasible (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ}
    (I : RoadInputSequence W n) {σ : RoadAssignment menu I} (hσ : IsRoadFeasible G menu I σ) :
    roadOptCost G menu I ≤ roadAssignmentCost G menu I σ :=
  finite_sInf_le (Set.toFinite _) ⟨σ, hσ, rfl⟩

/-- On any nonempty offline-feasible arrival sequence, `roadOptCost` is strictly positive. -/
theorem roadOptCost_pos (G : GeneralRoadNetwork V) (menu : RouteMenu V W) {n : ℕ} (hn : 0 < n)
    (I : RoadInputSequence W n) (hFeas : IsRoadOfflineFeasible G menu I) :
    0 < roadOptCost G menu I := by
  obtain ⟨σ, _, hEq⟩ := exists_roadOptCost_eq G menu I hFeas
  exact hEq ▸ roadAssignmentCost_pos G menu hn I σ

/-- Deterministic prefix-causal online routing algorithm on `menu`. -/
structure OnlineRoadAlg (menu : RouteMenu V W) where
  /-- Route assignment produced by the online algorithm on an `n`-user arrival sequence. -/
  run : ∀ {n : ℕ} (I : RoadInputSequence W n), RoadAssignment menu I
  /-- Prefix causality on observed `(valueOfTime, arrivalTime, odPair)` prefixes. -/
  causal : ∀ {n₁ n₂ : ℕ} (I₁ : RoadInputSequence W n₁) (I₂ : RoadInputSequence W n₂)
    (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
    (∀ (j : ℕ) (hj : j ≤ k),
      I₁.valueOfTime ⟨j, Nat.lt_of_le_of_lt hj hk₁⟩ =
        I₂.valueOfTime ⟨j, Nat.lt_of_le_of_lt hj hk₂⟩ ∧
      I₁.arrivalTime ⟨j, Nat.lt_of_le_of_lt hj hk₁⟩ =
        I₂.arrivalTime ⟨j, Nat.lt_of_le_of_lt hj hk₂⟩ ∧
      I₁.odPair ⟨j, Nat.lt_of_le_of_lt hj hk₁⟩ =
        I₂.odPair ⟨j, Nat.lt_of_le_of_lt hj hk₂⟩) →
    (run I₁ ⟨k, hk₁⟩).val = (run I₂ ⟨k, hk₂⟩).val

/-- Canonical inhabitant of `OnlineRoadAlg menu` selecting route index `0`. -/
instance instInhabitedOnlineRoadAlg (menu : RouteMenu V W) : Inhabited (OnlineRoadAlg menu) :=
  ⟨{ run := fun I i ↦ ⟨0, menu.numRoutes_pos (I.odPair i)⟩
     causal := fun _ _ _ _ _ _ ↦ rfl }⟩

/-- Total travel cost incurred by an online routing algorithm `A` on arrival sequence `I`. -/
def roadAlgCost (G : GeneralRoadNetwork V) (menu : RouteMenu V W) (A : OnlineRoadAlg menu)
    {n : ℕ} (I : RoadInputSequence W n) : ℝ :=
  roadAssignmentCost G menu I (A.run I)

/-- Identical-user predicate on `RoadInputSequence W n`: all users share a common value of time. -/
def IsRoadIdenticalUsers {W : Type*} {n : ℕ} (I : RoadInputSequence W n) : Prop :=
  ∀ i j : Fin n, I.valueOfTime i = I.valueOfTime j

theorem isRoadIdenticalUsers_iff {W : Type*} {n : ℕ} {I : RoadInputSequence W n} :
    IsRoadIdenticalUsers I ↔ ∀ i j : Fin n, I.valueOfTime i = I.valueOfTime j := Iff.rfl

/-- Online capacity feasibility of `A` across an arrival-sequence family `Ω`. -/
def IsRoadOnlineFeasibleOn (G : GeneralRoadNetwork V) (menu : RouteMenu V W)
    (A : OnlineRoadAlg menu) (Ω : ∀ n, Set (RoadInputSequence W n)) : Prop :=
  ∀ (n : ℕ) (I : RoadInputSequence W n),
    I ∈ Ω n → IsRoadOfflineFeasible G menu I → IsRoadFeasible G menu I (A.run I)

theorem isRoadOnlineFeasibleOn_iff (G : GeneralRoadNetwork V) (menu : RouteMenu V W)
    (A : OnlineRoadAlg menu) (Ω : ∀ n, Set (RoadInputSequence W n)) :
    IsRoadOnlineFeasibleOn G menu A Ω ↔ ∀ (n : ℕ) (I : RoadInputSequence W n),
      I ∈ Ω n → IsRoadOfflineFeasible G menu I → IsRoadFeasible G menu I (A.run I) := Iff.rfl

/-- Worst-case competitive ratio in `ℝ≥0∞` of `A` on nonempty offline-feasible sequences in `Ω`. -/
noncomputable def roadCompetitiveRatioOn (G : GeneralRoadNetwork V) (menu : RouteMenu V W)
    (A : OnlineRoadAlg menu) (Ω : ∀ n, Set (RoadInputSequence W n)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (I : RoadInputSequence W n) (_ : I ∈ Ω n)
    (_ : IsRoadOfflineFeasible G menu I),
    ENNReal.ofReal (roadAlgCost G menu A I / roadOptCost G menu I)

end GeneralRoadModel

/-! ### Series-Parallel Counterexample Network and Unbounded Competitive Ratio -/

/-- Vertex set `Fin 3` (`0` = origin, `1` = intermediate node, `2` = destination). -/
abbrev SPVertex : Type := Fin 3

/-- Directed arcs of the four-arc series-parallel network (`l1, l2 : 0 ⟶ 1`; `l3, l4 : 1 ⟶ 2`). -/
inductive SPEdge : SPVertex → SPVertex → Type
  /-- Fast unit-capacity upstream arc from `0` to `1`. -/
  | l1 : SPEdge 0 1
  /-- Slower high-capacity upstream arc from `0` to `1`. -/
  | l2 : SPEdge 0 1
  /-- Fast unit-capacity downstream arc from `1` to `2`. -/
  | l3 : SPEdge 1 2
  /-- Adversarially parameterized high-capacity downstream arc from `1` to `2`. -/
  | l4 : SPEdge 1 2

/-- Scoped quiver structure on `SPVertex` whose arrows are `SPEdge`. -/
scoped instance instQuiverSPVertex : Quiver SPVertex := ⟨SPEdge⟩

/-- Route `(l1, l3)` from `0` to `2` in the series-parallel network. -/
def spRoute13 : Quiver.Path (0 : SPVertex) 2 := (Quiver.Path.nil.cons SPEdge.l1).cons SPEdge.l3

/-- Route `(l1, l4)` from `0` to `2` in the series-parallel network. -/
def spRoute14 : Quiver.Path (0 : SPVertex) 2 := (Quiver.Path.nil.cons SPEdge.l1).cons SPEdge.l4

/-- Route `(l2, l3)` from `0` to `2` in the series-parallel network. -/
def spRoute23 : Quiver.Path (0 : SPVertex) 2 := (Quiver.Path.nil.cons SPEdge.l2).cons SPEdge.l3

/-- Route `(l2, l4)` from `0` to `2` in the series-parallel network. -/
def spRoute24 : Quiver.Path (0 : SPVertex) 2 := (Quiver.Path.nil.cons SPEdge.l2).cons SPEdge.l4

/-- Single-OD-pair route menu indexing `spRoute13, spRoute14, spRoute23, spRoute24`. -/
@[expose]
def spMenu : RouteMenu SPVertex Unit where
  orig _ := 0
  dst _ := 2
  numRoutes _ := 4
  numRoutes_pos _ := by decide
  route _ r := match r with | 0 => spRoute13 | 1 => spRoute14 | 2 => spRoute23 | 3 => spRoute24
  route_length_pos _ r := by fin_cases r <;> decide

/-- Series-parallel road network with `t(l1) = 2, c(l1) = 1`, `t(l2) = 61/20, c(l2) = 10`,
`t(l3) = 1, c(l3) = 1`, and `t(l4) = t4, c(l4) = 10`. -/
noncomputable def spNetwork (t4 : ℝ) (ht4 : 0 < t4) : GeneralRoadNetwork SPVertex where
  edgeTime e := match e with | .l1 => 2 | .l2 => 61 / 20 | .l3 => 1 | .l4 => t4
  edgeCap e := match e with | .l1 => 1 | .l2 => 10 | .l3 => 1 | .l4 => 10
  edgeTime_pos e := match e with
    | .l1 | .l2 | .l3 => by norm_num
    | .l4 => ht4

private lemma ncard_fin_le {n : ℕ} (s : Set (Fin n)) : s.ncard ≤ n := by
  simpa using Set.ncard_le_card s

private lemma ncard_le_one_of_eq {α : Type*} [Finite α] {s : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.ncard ≤ 1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx⟩ := hs
    exact le_trans (Set.ncard_le_ncard fun y hy ↦ Set.mem_singleton_iff.mpr (h y hy x hx)) (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.ncard_empty]; exact Nat.zero_le 1

private lemma two_le_ncard_of_mem {α : Type*} [Finite α] {s : Set α} {a b : α}
    (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : 2 ≤ s.ncard :=
  Set.ncard_pair hab ▸ Set.ncard_le_ncard fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'; · exact ha
    · exact Set.mem_singleton_iff.mp hx' ▸ hb

private def spEdgePred (t4 τ : ℝ) (r : Fin 4) : ∀ {u v : SPVertex}, SPEdge u v → ℝ → Prop
  | _, _, .l1, t => (r = 0 ∨ r = 1) ∧ t ∈ Set.Icc τ (τ + 2)
  | _, _, .l2, t => (r = 2 ∨ r = 3) ∧ t ∈ Set.Icc τ (τ + 61 / 20)
  | _, _, .l3, t =>
    (r = 0 ∧ t ∈ Set.Icc (τ + 2) (τ + 3)) ∨ (r = 2 ∧ t ∈ Set.Icc (τ + 61 / 20) (τ + 81 / 20))
  | _, _, .l4, t =>
    (r = 1 ∧ t ∈ Set.Icc (τ + 2) (τ + 2 + t4)) ∨
      (r = 3 ∧ t ∈ Set.Icc (τ + 61 / 20) (τ + 61 / 20 + t4))

private lemma roadEdge_sp_eq_iff {u v : SPVertex} (h₁ h₂ : SPEdge u v) :
    (⟨u, v, h₁⟩ : RoadEdge SPVertex) = ⟨u, v, h₂⟩ ↔ h₁ = h₂ := by simp

private lemma roadEdge_sp_01_eq_12 (h₁ : SPEdge 0 1) (h₂ : SPEdge 1 2) :
    ((⟨0, 1, h₁⟩ : RoadEdge SPVertex) = ⟨1, 2, h₂⟩) ↔ False :=
  iff_false_intro fun h ↦ by
    have h01 : (0 : SPVertex) = 1 := congrArg RoadEdge.src h; exact absurd h01 (by decide)

private lemma roadEdge_sp_12_eq_01 (h₁ : SPEdge 1 2) (h₂ : SPEdge 0 1) :
    ((⟨1, 2, h₁⟩ : RoadEdge SPVertex) = ⟨0, 1, h₂⟩) ↔ False :=
  iff_false_intro fun h ↦ by
    have h10 : (1 : SPVertex) = 0 := congrArg RoadEdge.src h; exact absurd h10 (by decide)

private lemma isTraversingEdgeAt_spMenu_iff (t4 : ℝ) (ht4 : 0 < t4) (τ : ℝ)
    (r : Fin 4) {u v : SPVertex} (h : SPEdge u v) (t : ℝ) :
    IsTraversingEdgeAt (spNetwork t4 ht4) τ (spMenu.route () r) ⟨u, v, h⟩ t ↔
      spEdgePred t4 τ r h t := by
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases r <;> cases h <;>
    dsimp only [spMenu, spRoute13, spRoute14, spRoute23, spRoute24, spEdgePred] <;>
    rw [isTraversingEdgeAt_cons, isTraversingEdgeAt_cons] <;>
    dsimp only [pathTravelTime, spNetwork] <;>
    constructor <;> intro hIn
  all_goals
    simp only [isTraversingEdgeAt_nil, roadEdge_sp_eq_iff, roadEdge_sp_01_eq_12,
      roadEdge_sp_12_eq_01, reduceCtorEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      h3val, Set.mem_Icc, false_and, true_and, false_or, or_false] at hIn ⊢
    first | done | (norm_num at hIn; first | done |
      (norm_num; first | done | exact ⟨by linarith, by linarith⟩))

private lemma pathTravelTime_spMenu (t4 : ℝ) (ht4 : 0 < t4) (r : Fin 4) :
    pathTravelTime (spNetwork t4 ht4) (spMenu.route () r) =
      match r with | 0 => 3 | 1 => 2 + t4 | 2 => 81 / 20 | 3 => 61 / 20 + t4 := by
  fin_cases r <;>
    dsimp [spMenu, spRoute13, spRoute14, spRoute23, spRoute24, pathTravelTime, spNetwork] <;> ring

private lemma spNetwork_feasible_of_unit_arcs (t4 : ℝ) (ht4 : 0 < t4) {n : ℕ} (hn : n ≤ 10)
    (I : RoadInputSequence Unit n) (σ : RoadAssignment spMenu I)
    (hl1 : ∀ t i j, spEdgePred t4 (I.arrivalTime i) (σ i) .l1 t →
      spEdgePred t4 (I.arrivalTime j) (σ j) .l1 t → i = j)
    (hl3 : ∀ t i j, spEdgePred t4 (I.arrivalTime i) (σ i) .l3 t →
      spEdgePred t4 (I.arrivalTime j) (σ j) .l3 t → i = j) :
    IsRoadFeasible (spNetwork t4 ht4) spMenu I σ := by
  rintro ⟨u, v, h⟩ t
  cases h with
  | l1 =>
    change _ ≤ 1; refine ncard_le_one_of_eq fun i hi j hj ↦ hl1 t i j ?_ ?_
    · exact (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ .l1 t).mp hi
    · exact (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ .l1 t).mp hj
  | l2 => exact le_trans (ncard_fin_le _) (by simpa [spNetwork] using hn)
  | l3 =>
    change _ ≤ 1; refine ncard_le_one_of_eq fun i hi j hj ↦ hl3 t i j ?_ ?_
    · exact (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ .l3 t).mp hi
    · exact (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ .l3 t).mp hj
  | l4 => exact le_trans (ncard_fin_le _) (by simpa [spNetwork] using hn)

/-- One-user identical-user arrival sequence at `τ = ![0]` on `spMenu`. -/
def spSeq1 : RoadInputSequence Unit 1 where
  valueOfTime _ := 1
  arrivalTime := ![0]
  odPair _ := ()
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono _ _ hij := by omega
  arrivalTime_zero _ := rfl

/-- Two-user identical-user arrival sequence at `τ = ![0, 19/20]` (`0, 0.95`) on `spMenu`. -/
noncomputable def spSeq2 : RoadInputSequence Unit 2 where
  valueOfTime _ := 1
  arrivalTime := ![0, 19 / 20]
  odPair _ := ()
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono := strictMono_vec2 (by norm_num)
  arrivalTime_zero _ := rfl

/-- Three-user identical-user arrival sequence at `τ = ![0, 3/100, 101/100]` on `spMenu`. -/
noncomputable def spSeq3 : RoadInputSequence Unit 3 where
  valueOfTime _ := 1
  arrivalTime := ![0, 3 / 100, 101 / 100]
  odPair _ := ()
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono := strictMono_vec3 (by norm_num) (by norm_num)
  arrivalTime_zero _ := rfl

@[simp] private lemma spSeq2_vot (i : Fin 2) : spSeq2.valueOfTime i = 1 := rfl
@[simp] private lemma spSeq3_vot (i : Fin 3) : spSeq3.valueOfTime i = 1 := rfl
@[simp] private lemma spSeq2_od (i : Fin 2) : spSeq2.odPair i = () := rfl
@[simp] private lemma spSeq3_od (i : Fin 3) : spSeq3.odPair i = () := rfl

/-- Route assignment on `spSeq2` sending both users along `spRoute23` (`r = 2`). -/
def spBoth23 : RoadAssignment spMenu spSeq2 := fun _ ↦ (2 : Fin 4)

/-- Counterexample separating origin-departure-only capacity checks from continuous-time arc
capacity on `spNetwork`: on `spSeq2` (`τ = ![0, 19/20]`), `spBoth23` satisfies
`IsOriginTimeRoadFeasible` yet violates `IsRoadFeasible` on `l3` at `t = 4`. -/
theorem errata_eq22_originTime_counterexample (t4 : ℝ) (ht4 : 0 < t4) :
    IsOriginTimeRoadFeasible (spNetwork t4 ht4) spMenu spSeq2 spBoth23 ∧
      ¬ IsRoadFeasible (spNetwork t4 ht4) spMenu spSeq2 spBoth23 := by
  constructor
  · rintro ⟨u, v, h⟩ k; cases h with
    | l1 =>
      change _ ≤ 1; refine ncard_le_one_of_eq fun i hi _ _ ↦ ?_
      have hi' := (isTraversingEdgeAt_spMenu_iff t4 ht4 _ (spBoth23 i) .l1 _).mp hi
      simp [spBoth23, spEdgePred] at hi'
    | l2 => exact le_trans (ncard_fin_le _) (by simp [spNetwork])
    | l3 =>
      change _ ≤ 1; refine ncard_le_one_of_eq fun i hi _ _ ↦ ?_
      have hi' := (isTraversingEdgeAt_spMenu_iff t4 ht4 _ (spBoth23 i) .l3 _).mp hi
      fin_cases i <;> fin_cases k <;>
        simp [spBoth23, spSeq2, spEdgePred, Set.mem_Icc] at hi' <;> linarith
    | l4 => exact le_trans (ncard_fin_le _) (by simp [spNetwork])
  · intro hFeas; have hCap := hFeas ⟨1, 2, SPEdge.l3⟩ 4
    let S2 : Set (Fin 2) := {i | IsTraversingEdgeAt (spNetwork t4 ht4) (spSeq2.arrivalTime i)
      (spMenu.route () (spBoth23 i)) ⟨1, 2, SPEdge.l3⟩ 4}
    change S2.ncard ≤ 1 at hCap
    have h0 : (0 : Fin 2) ∈ S2 := (isTraversingEdgeAt_spMenu_iff t4 ht4 _ (spBoth23 0) .l3 4).mpr
      (by simp [spBoth23, spSeq2, spEdgePred]; norm_num)
    have h1 : (1 : Fin 2) ∈ S2 := (isTraversingEdgeAt_spMenu_iff t4 ht4 _ (spBoth23 1) .l3 4).mpr
      (by simp [spBoth23, spSeq2, spEdgePred]; norm_num)
    have hTwo := two_le_ncard_of_mem (by decide) h0 h1; omega

/-- Causal online algorithm on `spMenu` routing every arriving user along `spRoute24` (`r = 3`). -/
def spFallbackOnlineAlg : OnlineRoadAlg spMenu :=
  { run := fun _ _ ↦ (3 : Fin 4), causal := fun _ _ _ _ _ _ ↦ rfl }

/-- On any arrival sequence of length `n ≤ 10`, `spFallbackOnlineAlg` is continuous-time feasible
on `spNetwork t4 ht4`. -/
theorem spFallbackOnlineAlg_feasible (t4 : ℝ) (ht4 : 0 < t4) {n : ℕ} (hn : n ≤ 10)
    (I : RoadInputSequence Unit n) :
    IsRoadFeasible (spNetwork t4 ht4) spMenu I (spFallbackOnlineAlg.run I) :=
  spNetwork_feasible_of_unit_arcs t4 ht4 hn I (spFallbackOnlineAlg.run I)
    (fun _ _ _ hi _ ↦ by simp [spFallbackOnlineAlg, spEdgePred] at hi)
    (fun _ _ _ hi _ ↦ by simp [spFallbackOnlineAlg, spEdgePred] at hi)
private lemma spSeq1_feasible_r13 (t4 : ℝ) (ht4 : 0 < t4) :
    IsRoadFeasible (spNetwork t4 ht4) spMenu spSeq1 (![0] : Fin 1 → Fin 4) :=
  spNetwork_feasible_of_unit_arcs t4 ht4 (by decide) spSeq1 (![0] : Fin 1 → Fin 4)
    (fun _ i j _ _ ↦ Subsingleton.elim i j) (fun _ i j _ _ ↦ Subsingleton.elim i j)
private lemma spSeq2_feasible_off (t4 : ℝ) (ht4 : 0 < t4) :
    IsRoadFeasible (spNetwork t4 ht4) spMenu spSeq2 (![0, 2] : Fin 2 → Fin 4) :=
  spNetwork_feasible_of_unit_arcs t4 ht4 (by decide) spSeq2 (![0, 2] : Fin 2 → Fin 4)
    (fun _ i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp [spEdgePred] at hi hj ⊢)
    (fun _ i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [spSeq2, spEdgePred, Set.mem_Icc] at hi hj ⊢ <;> linarith)
private lemma spSeq3_feasible_off (t4 : ℝ) (ht4 : 0 < t4) :
    IsRoadFeasible (spNetwork t4 ht4) spMenu spSeq3 (![2, 0, 2] : Fin 3 → Fin 4) :=
  spNetwork_feasible_of_unit_arcs t4 ht4 (by decide) spSeq3 (![2, 0, 2] : Fin 3 → Fin 4)
    (fun _ i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp [spEdgePred] at hi hj ⊢)
    (fun _ i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [spSeq3, spEdgePred, Set.mem_Icc] at hi hj ⊢ <;> linarith)

private lemma onlineRoadAlg_first_eq (A : OnlineRoadAlg spMenu) {n : ℕ} (hn : 0 < n)
    (I : RoadInputSequence Unit n) (hUnit : ∀ i : Fin n, I.valueOfTime i = 1) :
    A.run I ⟨0, hn⟩ = (A.run spSeq1 ⟨0, Nat.zero_lt_one⟩ : Fin 4) := by
  apply Fin.ext
  refine A.causal I spSeq1 0 hn Nat.zero_lt_one fun j hj ↦ ?_
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  exact ⟨by simp [hUnit, spSeq1], by simp [I.arrivalTime_zero hn, spSeq1], rfl⟩

private lemma sp_edge_conflict {n : ℕ} {t4 : ℝ} {ht4 : 0 < t4}
    {I : RoadInputSequence Unit n} {σ : RoadAssignment spMenu I}
    (hFeas : IsRoadFeasible (spNetwork t4 ht4) spMenu I σ)
    {u v : SPVertex} (h : SPEdge u v) (hCap : (spNetwork t4 ht4).edgeCap h = 1)
    {i j : Fin n} (hij : i ≠ j) (t : ℝ)
    (hi : spEdgePred t4 (I.arrivalTime i) (σ i) h t)
    (hj : spEdgePred t4 (I.arrivalTime j) (σ j) h t) : False := by
  have hBound := hFeas ⟨u, v, h⟩ t
  change ({k : Fin n | IsTraversingEdgeAt (spNetwork t4 ht4) (I.arrivalTime k)
    (spMenu.route () (σ k)) ⟨u, v, h⟩ t}).ncard ≤ (spNetwork t4 ht4).edgeCap h at hBound
  rw [hCap] at hBound
  have hiMem : i ∈ {k : Fin n | IsTraversingEdgeAt (spNetwork t4 ht4) (I.arrivalTime k)
      (spMenu.route () (σ k)) ⟨u, v, h⟩ t} :=
    (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ h t).mpr hi
  have hjMem : j ∈ {k : Fin n | IsTraversingEdgeAt (spNetwork t4 ht4) (I.arrivalTime k)
      (spMenu.route () (σ k)) ⟨u, v, h⟩ t} :=
    (isTraversingEdgeAt_spMenu_iff t4 ht4 _ _ h t).mpr hj
  have hTwo := two_le_ncard_of_mem hij hiMem hjMem
  omega

private lemma sp_l1_blocks {n : ℕ} {t4 : ℝ} {ht4 : 0 < t4} {hn : 0 < n}
    {I : RoadInputSequence Unit n} {σ : RoadAssignment spMenu I}
    (hFeas : IsRoadFeasible (spNetwork t4 ht4) spMenu I σ)
    (h0 : σ ⟨0, hn⟩ = (0 : Fin 4)) {j : Fin n} (hj0 : ⟨0, hn⟩ ≠ j)
    (ht : I.arrivalTime j ≤ 2) : σ j ≠ (0 : Fin 4) ∧ σ j ≠ (1 : Fin 4) := by
  have hτ0 : I.arrivalTime ⟨0, hn⟩ = 0 := I.arrivalTime_zero hn
  have hτj : 0 ≤ I.arrivalTime j := I.arrivalTime_nonneg j
  constructor <;> intro hEq
  · exact sp_edge_conflict hFeas .l1 rfl hj0 (I.arrivalTime j)
      ⟨Or.inl h0, ⟨by linarith, by linarith⟩⟩ ⟨Or.inl hEq, ⟨le_rfl, by linarith⟩⟩
  · exact sp_edge_conflict hFeas .l1 rfl hj0 (I.arrivalTime j)
      ⟨Or.inl h0, ⟨by linarith, by linarith⟩⟩ ⟨Or.inr hEq, ⟨le_rfl, by linarith⟩⟩

private lemma spSeq1_ratio_gt {B t4 : ℝ} (ht4 : 0 < t4) (ht4_bound : 12 * max B 0 + 1 ≤ t4)
    (A : OnlineRoadAlg spMenu) (hCost : 2 + t4 ≤
      pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq1 ⟨0, Nat.zero_lt_one⟩))) :
    B < roadAlgCost (spNetwork t4 ht4) spMenu A spSeq1 /
      roadOptCost (spNetwork t4 ht4) spMenu spSeq1 := by
  have hOff1 : IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu spSeq1 :=
    ⟨_, spSeq1_feasible_r13 t4 ht4⟩
  have hOptPos := roadOptCost_pos (spNetwork t4 ht4) spMenu Nat.zero_lt_one spSeq1 hOff1
  have hOptLe : roadOptCost (spNetwork t4 ht4) spMenu spSeq1 ≤ 3 := by
    refine le_trans (roadOptCost_le_of_feasible _ _ _ (spSeq1_feasible_r13 t4 ht4)) ?_
    simp [roadAssignmentCost, spSeq1, pathTravelTime_spMenu]
  have hAlgGe : 2 + t4 ≤ roadAlgCost (spNetwork t4 ht4) spMenu A spSeq1 := by
    rw [roadAlgCost, roadAssignmentCost, Finset.univ_unique]
    dsimp only [Fin.default_eq_zero, spSeq1]
    rwa [Finset.sum_singleton, one_mul]
  exact ratio_gt_of_bounds (by linarith) (by norm_num) hOptPos hOptLe hAlgGe (by linarith)

/-- Core adversarial dichotomy on `spNetwork`: for every bound `B : ℝ`, choosing `t4 > 0`
sufficiently large ensures that for every causal deterministic online algorithm `A`, there is an
offline-feasible identical-user instance `I` of `n ∈ {1, 2, 3}` users on which `A` either violates
continuous-time arc capacity or incurs cost ratio strictly greater than `B`. -/
theorem exists_adversarial_sp_instance (B : ℝ) :
    ∃ (t4 : ℝ) (ht4 : 0 < t4),
      ∀ A : OnlineRoadAlg spMenu,
        ∃ (n : ℕ) (_ : n ∈ ({1, 2, 3} : Set ℕ)) (I : RoadInputSequence Unit n),
          (∀ i : Fin n, I.valueOfTime i = 1) ∧
          IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu I ∧
          (IsRoadFeasible (spNetwork t4 ht4) spMenu I (A.run I) →
            B < roadAlgCost (spNetwork t4 ht4) spMenu A I /
              roadOptCost (spNetwork t4 ht4) spMenu I) := by
  let t4 : ℝ := max 1 (12 * max B 0 + 1)
  have ht4 : 0 < t4 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht4_bound : 12 * max B 0 + 1 ≤ t4 := le_max_right _ _
  have hOff1 : IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu spSeq1 :=
    ⟨_, spSeq1_feasible_r13 t4 ht4⟩
  have hOff2 : IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu spSeq2 :=
    ⟨_, spSeq2_feasible_off t4 ht4⟩
  have hOff3 : IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu spSeq3 :=
    ⟨_, spSeq3_feasible_off t4 ht4⟩
  refine ⟨t4, ht4, fun A ↦ ?_⟩
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 4, A.run spSeq1 ⟨0, Nat.zero_lt_one⟩ = r0 :=
    ⟨A.run spSeq1 ⟨0, Nat.zero_lt_one⟩, rfl⟩
  fin_cases r0
  · refine ⟨3, by simp, spSeq3, fun _ ↦ rfl, hOff3, fun hFeas ↦ ?_⟩
    have hOptPos := roadOptCost_pos (spNetwork t4 ht4) spMenu (by decide) spSeq3 hOff3
    have hOptLe : roadOptCost (spNetwork t4 ht4) spMenu spSeq3 ≤ 111 / 10 := by
      refine le_trans (roadOptCost_le_of_feasible _ _ _ (spSeq3_feasible_off t4 ht4)) ?_
      unfold roadAssignmentCost; rw [Fin.sum_univ_three]
      simp only [spSeq3_vot, spSeq3_od, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, pathTravelTime_spMenu]; norm_num
    have hRun0 : A.run spSeq3 0 = (0 : Fin 4) :=
      (onlineRoadAlg_first_eq A (by decide) spSeq3 (fun _ ↦ rfl)).trans hr0
    have hNot1 := sp_l1_blocks (hn := by decide) hFeas hRun0 (j := 1) (by decide)
      (by simp [spSeq3]; norm_num)
    have hNot2 := sp_l1_blocks (hn := by decide) hFeas hRun0 (j := 2) (by decide)
      (by simp [spSeq3]; norm_num)
    have hOneTakes3 : A.run spSeq3 1 = (3 : Fin 4) ∨ A.run spSeq3 2 = (3 : Fin 4) := by
      by_contra hNeither; push Not at hNeither
      have h1eq2 : A.run spSeq3 1 = (2 : Fin 4) := by
        obtain ⟨x, hx⟩ : ∃ x : Fin 4, A.run spSeq3 1 = x := ⟨A.run spSeq3 1, rfl⟩
        rcases hNot1 with ⟨h10, h11⟩; have h13 := hNeither.1
        rw [hx] at h10 h11 h13 ⊢; fin_cases x <;> first | rfl | contradiction
      have h2eq2 : A.run spSeq3 2 = (2 : Fin 4) := by
        obtain ⟨x, hx⟩ : ∃ x : Fin 4, A.run spSeq3 2 = x := ⟨A.run spSeq3 2, rfl⟩
        rcases hNot2 with ⟨h20, h21⟩; have h23 := hNeither.2
        rw [hx] at h20 h21 h23 ⊢; fin_cases x <;> first | rfl | contradiction
      exact sp_edge_conflict hFeas .l3 rfl (by decide : (1 : Fin 3) ≠ 2) (407 / 100)
        (Or.inr ⟨h1eq2, by simp [spSeq3]; norm_num⟩) (Or.inr ⟨h2eq2, by simp [spSeq3]; norm_num⟩)
    have hAlgGe : 2 + t4 ≤ roadAlgCost (spNetwork t4 ht4) spMenu A spSeq3 := by
      have hNN : ∀ i : Fin 3,
          0 ≤ pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq3 i)) :=
        fun _ ↦ pathTravelTime_nonneg _ _
      rw [roadAlgCost]; unfold roadAssignmentCost; rw [Fin.sum_univ_three]
      simp only [spSeq3_vot, spSeq3_od, one_mul]
      rcases hOneTakes3 with h13 | h23
      · have hC1 : pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq3 1)) =
            61 / 20 + t4 := by rw [h13, pathTravelTime_spMenu]
        linarith [hNN 0, hNN 2]
      · have hC2 : pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq3 2)) =
            61 / 20 + t4 := by rw [h23, pathTravelTime_spMenu]
        linarith [hNN 0, hNN 1]
    exact ratio_gt_of_bounds (by linarith) (by norm_num) hOptPos hOptLe hAlgGe (by linarith)
  · refine ⟨1, by simp, spSeq1, fun _ ↦ rfl, hOff1, fun _ ↦ spSeq1_ratio_gt ht4 ht4_bound A ?_⟩
    rw [hr0, pathTravelTime_spMenu]
  · refine ⟨2, by simp, spSeq2, fun _ ↦ rfl, hOff2, fun hFeas ↦ ?_⟩
    have hOptPos := roadOptCost_pos (spNetwork t4 ht4) spMenu (by decide) spSeq2 hOff2
    have hOptLe : roadOptCost (spNetwork t4 ht4) spMenu spSeq2 ≤ 141 / 20 := by
      refine le_trans (roadOptCost_le_of_feasible _ _ _ (spSeq2_feasible_off t4 ht4)) ?_
      unfold roadAssignmentCost; rw [Fin.sum_univ_two]
      simp only [spSeq2_vot, spSeq2_od, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        pathTravelTime_spMenu]; norm_num
    have hRun0 : A.run spSeq2 0 = (2 : Fin 4) :=
      (onlineRoadAlg_first_eq A (by decide) spSeq2 (fun _ ↦ rfl)).trans hr0
    obtain ⟨x, hx⟩ : ∃ x : Fin 4, A.run spSeq2 1 = x := ⟨A.run spSeq2 1, rfl⟩
    have hx0 : x ≠ 0 := fun hEq ↦
      sp_edge_conflict hFeas .l3 rfl (by decide : (0 : Fin 2) ≠ 1) (7 / 2)
        (Or.inr ⟨hRun0, by simp [spSeq2]; norm_num⟩)
        (Or.inl ⟨hx.trans hEq, by simp [spSeq2]; norm_num⟩)
    have hx2 : x ≠ 2 := fun hEq ↦
      sp_edge_conflict hFeas .l3 rfl (by decide : (0 : Fin 2) ≠ 1) 4
        (Or.inr ⟨hRun0, by simp [spSeq2]; norm_num⟩)
        (Or.inr ⟨hx.trans hEq, by simp [spSeq2]; norm_num⟩)
    have hx1or3 : x = 1 ∨ x = 3 := by fin_cases x <;> simp at hx0 hx2 ⊢
    have h1UsesL4 : A.run spSeq2 1 = (1 : Fin 4) ∨ A.run spSeq2 1 = (3 : Fin 4) := by
      rcases hx1or3 with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]
    have hAlgGe : 2 + t4 ≤ roadAlgCost (spNetwork t4 ht4) spMenu A spSeq2 := by
      have hNN0 := pathTravelTime_nonneg (spNetwork t4 ht4) (spMenu.route () (A.run spSeq2 0))
      rw [roadAlgCost]; unfold roadAssignmentCost; rw [Fin.sum_univ_two]
      simp only [spSeq2_vot, spSeq2_od, one_mul]
      rcases h1UsesL4 with h11 | h13
      · have hC : pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq2 1)) = 2 + t4 :=
          by rw [h11, pathTravelTime_spMenu]
        linarith
      · have hC : pathTravelTime (spNetwork t4 ht4) (spMenu.route () (A.run spSeq2 1)) =
            61 / 20 + t4 := by rw [h13, pathTravelTime_spMenu]
        linarith
    exact ratio_gt_of_bounds (by linarith) (by norm_num) hOptPos hOptLe hAlgGe (by linarith)
  · refine ⟨1, by simp, spSeq1, fun _ ↦ rfl, hOff1, fun _ ↦ spSeq1_ratio_gt ht4 ht4_bound A ?_⟩
    rw [hr0, pathTravelTime_spMenu]; linarith

/-- Unbounded worst-case competitive ratio for deterministic online routing on series-parallel road
networks with identical users: for every bound `B : ℝ`, there exists `t4 > 0` such that
`spFallbackOnlineAlg` is online-feasible for all `n ≤ 10` while every causal online algorithm `A`
feasible on identical-user sequences of length `n ≤ 3` incurs ratio `> B` on an offline-feasible
`n ∈ {1, 2, 3}` instance and has `roadCompetitiveRatioOn > ENNReal.ofReal B`. -/
theorem unbounded_competitive_ratio_series_parallel (B : ℝ) :
    ∃ (t4 : ℝ) (ht4 : 0 < t4),
      IsRoadOnlineFeasibleOn (spNetwork t4 ht4) spMenu spFallbackOnlineAlg
        (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 10}) ∧
      ∀ A : OnlineRoadAlg spMenu,
        IsRoadOnlineFeasibleOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 3}) →
        (∃ (n : ℕ) (_ : n ∈ ({1, 2, 3} : Set ℕ)) (I : RoadInputSequence Unit n),
          (∀ i : Fin n, I.valueOfTime i = 1) ∧
          IsRoadIdenticalUsers I ∧
          IsRoadOfflineFeasible (spNetwork t4 ht4) spMenu I ∧
          B < roadAlgCost (spNetwork t4 ht4) spMenu A I /
            roadOptCost (spNetwork t4 ht4) spMenu I) ∧
        ENNReal.ofReal B < roadCompetitiveRatioOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 3}) ∧
        ENNReal.ofReal B < roadCompetitiveRatioOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 10}) := by
  obtain ⟨t4, ht4, hAdv⟩ := exists_adversarial_sp_instance (max B 0)
  refine ⟨t4, ht4, fun _ I ⟨_, hn⟩ _ ↦ spFallbackOnlineAlg_feasible t4 ht4 hn I, fun A hFeas ↦ ?_⟩
  obtain ⟨n, hnMem, I, hUnit, hOff, hImp⟩ := hAdv A
  have hId : IsRoadIdenticalUsers I := fun i j ↦ (hUnit i).trans (hUnit j).symm
  have hnLe3 : n ≤ 3 := by rcases hnMem with rfl | rfl | rfl <;> omega
  have hnLe10 : n ≤ 10 := hnLe3.trans (by decide)
  have hnPos : 0 < n := by rcases hnMem with rfl | rfl | rfl <;> omega
  have hMax := hImp (hFeas n I ⟨hId, hnLe3⟩ hOff)
  have hRatio : B < roadAlgCost (spNetwork t4 ht4) spMenu A I /
      roadOptCost (spNetwork t4 ht4) spMenu I := lt_of_le_of_lt (le_max_left B 0) hMax
  have hOfReal : ENNReal.ofReal B <
      ENNReal.ofReal (roadAlgCost (spNetwork t4 ht4) spMenu A I /
        roadOptCost (spNetwork t4 ht4) spMenu I) :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left B 0))
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right B 0) hMax)).mpr hMax)
  refine ⟨⟨n, hnMem, I, hUnit, hId, hOff, hRatio⟩, lt_of_lt_of_le hOfReal ?_,
    lt_of_lt_of_le hOfReal ?_⟩ <;> unfold roadCompetitiveRatioOn
  · exact le_iSup_of_le n <| le_iSup_of_le hnPos <| le_iSup_of_le I <|
      le_iSup_of_le ⟨hId, hnLe3⟩ <| le_iSup_of_le hOff le_rfl
  · exact le_iSup_of_le n <| le_iSup_of_le hnPos <| le_iSup_of_le I <|
      le_iSup_of_le ⟨hId, hnLe10⟩ <| le_iSup_of_le hOff le_rfl

/-- Extended-nonnegative-real formulation of Lemma 5 on bounded-horizon identical-user arrival
families (`n ≤ 3` and `n ≤ 10`), bundled with `spFallbackOnlineAlg` non-vacuity. -/
theorem lt_roadCompetitiveRatio_series_parallel (B : ℝ) :
    ∃ (t4 : ℝ) (ht4 : 0 < t4),
      IsRoadOnlineFeasibleOn (spNetwork t4 ht4) spMenu spFallbackOnlineAlg
        (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 10}) ∧
      ∀ A : OnlineRoadAlg spMenu,
        IsRoadOnlineFeasibleOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 3}) →
        ENNReal.ofReal B < roadCompetitiveRatioOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 3}) ∧
        ENNReal.ofReal B < roadCompetitiveRatioOn (spNetwork t4 ht4) spMenu A
          (fun n ↦ {I : RoadInputSequence Unit n | IsRoadIdenticalUsers I ∧ n ≤ 10}) := by
  obtain ⟨t4, ht4, hFb, hAll⟩ := unbounded_competitive_ratio_series_parallel B
  exact ⟨t4, ht4, hFb, fun A hA ↦ (hAll A hA).2⟩

/-! ### Part 2: Parallel Networks with Load-Dependent Congestion Cost Functions -/

/-- Parallel network of `M` arcs with nonnegative, nondecreasing congestion cost functions
`costFn a : ℝ → ℝ` that are strictly positive at load `1`. -/
structure CongestionNetwork (M : ℕ) where
  /-- Maximum number of users allowed to traverse each parallel arc concurrently. -/
  capacity : Fin M → ℕ
  /-- Load-dependent traversal-time function `f_a` of each parallel arc. -/
  costFn : Fin M → ℝ → ℝ
  /-- Each arc cost function is nonnegative on `[0, ∞)`. -/
  costFn_nonneg : ∀ (a : Fin M) {y : ℝ}, 0 ≤ y → 0 ≤ costFn a y
  /-- Each arc cost function is nondecreasing on `[0, ∞)`. -/
  costFn_mono : ∀ a : Fin M, MonotoneOn (costFn a) (Set.Ici 0)
  /-- Traversing any arc with a single user requires strictly positive time. -/
  costFn_one_pos : ∀ a : Fin M, 0 < costFn a 1

/-- Sequential arrival instance of `n` users for a parallel network with congestion costs. -/
structure CongestionInput (n : ℕ) where
  /-- Strictly positive value-of-time weight of each user. -/
  valueOfTime : Fin n → ℝ
  /-- Arrival timestamp of each user at the origin. -/
  arrivalTime : Fin n → ℝ
  /-- Every user has strictly positive value of time. -/
  valueOfTime_pos : ∀ i : Fin n, 0 < valueOfTime i
  /-- User arrival timestamps are strictly increasing. -/
  arrivalTime_strictMono : StrictMono arrivalTime
  /-- When at least one user arrives, the first user arrives at time `0`. -/
  arrivalTime_zero : ∀ h : 0 < n, arrivalTime ⟨0, h⟩ = 0

/-- Number of prior users `k < i` assigned to arc `a` under `σ` still traversing `a` at `τ_i`. -/
noncomputable def activeUsersAtArrival {M n : ℕ} (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (a : Fin M) (i : Fin n) : ℕ :=
  (@Finset.filter _
    (fun ⟨k, _hk⟩ ↦ σ k = a ∧
      I.arrivalTime k + C.costFn a (1 + (activeUsersAtArrival C I σ a k : ℝ)) > I.arrivalTime i)
    (Classical.decPred _) (Finset.Iio i).attach).card
termination_by i.val
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp _hk)

/-- Unfolding characterization of `activeUsersAtArrival` as a cardinality over `Fin n`. -/
lemma activeUsersAtArrival_eq {M n : ℕ} (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (a : Fin M) (i : Fin n) :
    activeUsersAtArrival C I σ a i =
      #{k : Fin n | k < i ∧ σ k = a ∧
        I.arrivalTime k + C.costFn a (1 + (activeUsersAtArrival C I σ a k : ℝ)) >
          I.arrivalTime i} := by
  rw [activeUsersAtArrival]
  apply Finset.card_bij (fun k _ ↦ k.1)
  · rintro ⟨k, hkIio⟩ hk
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_univ] at hk ⊢
    exact ⟨Finset.mem_Iio.mp hkIio, hk⟩
  · exact fun _ _ _ _ hEq ↦ Subtype.ext hEq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k, Finset.mem_Iio.mpr hk.1⟩, by simp [hk.2], rfl⟩

@[simp] lemma activeUsersAtArrival_zero {M n : ℕ} (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (a : Fin M) (hn : 0 < n) :
    activeUsersAtArrival C I σ a ⟨0, hn⟩ = 0 := by
  rw [activeUsersAtArrival_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ hk ↦ absurd (Fin.lt_def.mp hk.1) (Nat.not_lt_zero k.val)

section CongestionModel
variable {M n : ℕ}

/-- Traversal time experienced by user `i` under arc assignment `σ`. -/
noncomputable def userTraversalTime (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (i : Fin n) : ℝ :=
  C.costFn (σ i) (1 + (activeUsersAtArrival C I σ (σ i) i : ℝ))

/-- Every user's traversal time is bounded below by the single-user arc cost `C.costFn (σ i) 1`. -/
lemma costFn_one_le_userTraversalTime (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (i : Fin n) :
    C.costFn (σ i) 1 ≤ userTraversalTime C I σ i := by
  unfold userTraversalTime
  have hy : (0 : ℝ) ≤ (activeUsersAtArrival C I σ (σ i) i : ℝ) := Nat.cast_nonneg _
  exact C.costFn_mono (σ i) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by change 0 ≤ _; linarith) (by linarith)

/-- Every user's traversal time under `C` is strictly positive. -/
lemma userTraversalTime_pos (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (i : Fin n) :
    0 < userTraversalTime C I σ i :=
  lt_of_lt_of_le (C.costFn_one_pos (σ i)) (costFn_one_le_userTraversalTime C I σ i)

/-- Arrival-timestamp arc-capacity feasibility for load-dependent congestion costs. -/
def IsCongestionFeasible (C : CongestionNetwork M) (I : CongestionInput n)
    (σ : Fin n → Fin M) : Prop :=
  ∀ (a : Fin M) (k : Fin n), #{i : Fin n | σ i = a ∧ I.arrivalTime k ∈
    Set.Icc (I.arrivalTime i)
      (I.arrivalTime i + C.costFn a (1 + (activeUsersAtArrival C I σ a i : ℝ)))} ≤ C.capacity a

/-- Value-of-time weighted total traversal cost of an arc assignment `σ` on `C`. -/
noncomputable def congestionAssignmentCost (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) : ℝ :=
  ∑ i : Fin n, I.valueOfTime i * C.costFn (σ i) (1 + (activeUsersAtArrival C I σ (σ i) i : ℝ))

/-- Every arc assignment has nonnegative weighted total congestion cost. -/
lemma congestionAssignmentCost_nonneg (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) :
    0 ≤ congestionAssignmentCost C I σ :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (le_of_lt (I.valueOfTime_pos i)) (le_of_lt (userTraversalTime_pos C I σ i))

/-- On any nonempty arrival sequence, every arc assignment has strictly positive congestion cost. -/
lemma congestionAssignmentCost_pos (C : CongestionNetwork M) (hn : 0 < n)
    (I : CongestionInput n) (σ : Fin n → Fin M) :
    0 < congestionAssignmentCost C I σ := by
  unfold congestionAssignmentCost
  refine lt_of_lt_of_le (mul_pos (I.valueOfTime_pos ⟨0, hn⟩)
    (userTraversalTime_pos C I σ ⟨0, hn⟩)) (Finset.single_le_sum
      (f := fun i : Fin n ↦ I.valueOfTime i *
        C.costFn (σ i) (1 + (activeUsersAtArrival C I σ (σ i) i : ℝ)))
      (fun i _ ↦ mul_nonneg (le_of_lt (I.valueOfTime_pos i))
        (le_of_lt (userTraversalTime_pos C I σ i))) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

/-- Existence of at least one capacity-feasible arc assignment for `I` on `C`. -/
def IsCongestionOfflineFeasible (C : CongestionNetwork M) (I : CongestionInput n) : Prop :=
  ∃ σ : Fin n → Fin M, IsCongestionFeasible C I σ

/-- Offline minimum total travel cost over all capacity-feasible arc assignments for `I` on `C`. -/
noncomputable def congestionOptCost (C : CongestionNetwork M) (I : CongestionInput n) : ℝ :=
  sInf (congestionAssignmentCost C I '' {σ : Fin n → Fin M | IsCongestionFeasible C I σ})

/-- When `I` is offline feasible on `C`, `congestionOptCost C I` is attained by a feasible `σ`. -/
theorem exists_congestionOptCost_eq (C : CongestionNetwork M)
    (I : CongestionInput n) (hFeas : IsCongestionOfflineFeasible C I) :
    ∃ σ : Fin n → Fin M,
      IsCongestionFeasible C I σ ∧ congestionAssignmentCost C I σ = congestionOptCost C I := by
  let S : Set ℝ := congestionAssignmentCost C I '' {σ : Fin n → Fin M | IsCongestionFeasible C I σ}
  obtain ⟨σ₀, hσ₀⟩ := hFeas
  rcases finite_sInf_mem (Set.toFinite S) ⟨_, σ₀, hσ₀, rfl⟩ with ⟨σ, hσ, hCost⟩
  exact ⟨σ, hσ, hCost⟩

/-- Any capacity-feasible arc assignment upper-bounds `congestionOptCost`. -/
lemma congestionOptCost_le_of_feasible (C : CongestionNetwork M)
    (I : CongestionInput n) {σ : Fin n → Fin M} (hσ : IsCongestionFeasible C I σ) :
    congestionOptCost C I ≤ congestionAssignmentCost C I σ :=
  finite_sInf_le (Set.toFinite _) ⟨σ, hσ, rfl⟩

/-- On any nonempty offline-feasible arrival sequence, `congestionOptCost` is strictly positive. -/
theorem congestionOptCost_pos (C : CongestionNetwork M) (hn : 0 < n)
    (I : CongestionInput n) (hFeas : IsCongestionOfflineFeasible C I) :
    0 < congestionOptCost C I := by
  obtain ⟨σ, _, hEq⟩ := exists_congestionOptCost_eq C I hFeas
  exact hEq ▸ congestionAssignmentCost_pos C hn I σ

end CongestionModel

/-- Deterministic prefix-causal online arc-selection algorithm on `M` parallel arcs. -/
structure OnlineCongestionAlg (M : ℕ) where
  /-- Arc assignment produced by the online algorithm on an `n`-user arrival sequence. -/
  run : ∀ {n : ℕ}, CongestionInput n → Fin n → Fin M
  /-- Prefix causality on observed `(valueOfTime, arrivalTime)` prefixes. -/
  causal : ∀ {n₁ n₂ : ℕ} (I₁ : CongestionInput n₁) (I₂ : CongestionInput n₂)
    (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂),
    (∀ (j : ℕ) (hj : j ≤ k),
      I₁.valueOfTime ⟨j, Nat.lt_of_le_of_lt hj hk₁⟩ =
        I₂.valueOfTime ⟨j, Nat.lt_of_le_of_lt hj hk₂⟩ ∧
      I₁.arrivalTime ⟨j, Nat.lt_of_le_of_lt hj hk₁⟩ =
        I₂.arrivalTime ⟨j, Nat.lt_of_le_of_lt hj hk₂⟩) →
    run I₁ ⟨k, hk₁⟩ = run I₂ ⟨k, hk₂⟩

/-- Canonical inhabitant of `OnlineCongestionAlg (M + 1)` selecting arc `0`. -/
instance instInhabitedOnlineCongestionAlg (M : ℕ) : Inhabited (OnlineCongestionAlg (M + 1)) :=
  ⟨{ run := fun _ _ ↦ 0, causal := fun _ _ _ _ _ _ ↦ rfl }⟩

/-- Total travel cost incurred by an online congestion-routing algorithm `A` on input `I`. -/
noncomputable def congestionAlgCost {M : ℕ} (C : CongestionNetwork M)
    (A : OnlineCongestionAlg M) {n : ℕ} (I : CongestionInput n) : ℝ :=
  congestionAssignmentCost C I (A.run I)

/-- Identical-user predicate on `CongestionInput n`: all users share a common value of time. -/
def IsCongestionIdenticalUsers {n : ℕ} (I : CongestionInput n) : Prop :=
  ∀ i j : Fin n, I.valueOfTime i = I.valueOfTime j

theorem isCongestionIdenticalUsers_iff {n : ℕ} {I : CongestionInput n} :
    IsCongestionIdenticalUsers I ↔ ∀ i j : Fin n, I.valueOfTime i = I.valueOfTime j := Iff.rfl

/-- Online capacity feasibility of `A` across an arrival-input family `Ω`. -/
def IsCongestionOnlineFeasibleOn {M : ℕ} (C : CongestionNetwork M) (A : OnlineCongestionAlg M)
    (Ω : ∀ n, Set (CongestionInput n)) : Prop :=
  ∀ (n : ℕ) (I : CongestionInput n),
    I ∈ Ω n → IsCongestionOfflineFeasible C I → IsCongestionFeasible C I (A.run I)

theorem isCongestionOnlineFeasibleOn_iff {M : ℕ} (C : CongestionNetwork M)
    (A : OnlineCongestionAlg M) (Ω : ∀ n, Set (CongestionInput n)) :
    IsCongestionOnlineFeasibleOn C A Ω ↔ ∀ (n : ℕ) (I : CongestionInput n),
      I ∈ Ω n → IsCongestionOfflineFeasible C I → IsCongestionFeasible C I (A.run I) := Iff.rfl

/-- Worst-case competitive ratio in `ℝ≥0∞` of `A` over nonempty offline-feasible inputs in `Ω`. -/
noncomputable def congestionCompetitiveRatioOn {M : ℕ} (C : CongestionNetwork M)
    (A : OnlineCongestionAlg M) (Ω : ∀ n, Set (CongestionInput n)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (I : CongestionInput n) (_ : I ∈ Ω n) (_ : IsCongestionOfflineFeasible C I),
    ENNReal.ofReal (congestionAlgCost C A I / congestionOptCost C I)

/-! ### Two-Arc Congestion Counterexample Family and Unbounded Competitive Ratio -/

/-- Two-arc parallel network with capacities `![2, 1]`, piecewise-linear congestion cost
`f_0(y) = max(5, 5 + (dBar - 5)(y - 1))` on arc `0`, and constant cost `1001/100` on arc `1`. -/
noncomputable def advCongestionNetwork (dBar : ℝ) (hdBar : 5 ≤ dBar) : CongestionNetwork 2 where
  capacity := ![2, 1]
  costFn := ![fun y ↦ max 5 (5 + (dBar - 5) * (y - 1)), fun _ ↦ 1001 / 100]
  costFn_nonneg a {y} _ := by
    fin_cases a
    · dsimp only [Matrix.cons_val_zero]
      exact le_trans (by norm_num : (0 : ℝ) ≤ 5) (le_max_left _ _)
    · dsimp only [Matrix.cons_val_one]; norm_num
  costFn_mono a := by
    fin_cases a
    · intro x _ y _ hxy
      dsimp only [Matrix.cons_val_zero]
      have hSub : 5 + (dBar - 5) * (x - 1) ≤ 5 + (dBar - 5) * (y - 1) := by nlinarith
      exact max_le_max le_rfl hSub
    · intro _ _ _ _ _; simp
  costFn_one_pos a := by fin_cases a <;> norm_num

private lemma advCongestion_cost0_ge_five {dBar : ℝ} (hdBar : 5 ≤ dBar) (y : ℝ) :
    5 ≤ (advCongestionNetwork dBar hdBar).costFn 0 y := by simp [advCongestionNetwork]

private lemma advCongestion_cost0_one {dBar : ℝ} (hdBar : 5 ≤ dBar) :
    (advCongestionNetwork dBar hdBar).costFn 0 1 = 5 := by simp [advCongestionNetwork]

private lemma advCongestion_cost0_ge_dBar {dBar : ℝ} (hdBar : 5 ≤ dBar) {y : ℕ} (hy : 1 ≤ y) :
    dBar ≤ (advCongestionNetwork dBar hdBar).costFn 0 (1 + (y : ℝ)) := by
  dsimp only [advCongestionNetwork, Matrix.cons_val_zero]
  refine le_trans ?_ (le_max_right 5 _)
  have hyR : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr hy
  have hmul : dBar - 5 ≤ (dBar - 5) * ((1 + (y : ℝ)) - 1) := by nlinarith
  linarith

private lemma activeUsersAtArrival_eq_zero_of_le {M n : ℕ} (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) (a : Fin M) (i : Fin n)
    (h : ∀ k : Fin n, k < i → σ k = a →
      I.arrivalTime k + C.costFn a (1 + (activeUsersAtArrival C I σ a k : ℝ)) ≤
        I.arrivalTime i) :
    activeUsersAtArrival C I σ a i = 0 := by
  rw [activeUsersAtArrival_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k _ ⟨hki, hσ, hgt⟩; linarith [h k hki hσ]

private lemma one_le_activeUsersAtArrival {M n : ℕ} (C : CongestionNetwork M)
    (I : CongestionInput n) (σ : Fin n → Fin M) {a : Fin M} {k i : Fin n}
    (hki : k < i) (hσ : σ k = a)
    (hgt : I.arrivalTime i <
      I.arrivalTime k + C.costFn a (1 + (activeUsersAtArrival C I σ a k : ℝ))) :
    1 ≤ activeUsersAtArrival C I σ a i := by
  rw [activeUsersAtArrival_eq, Finset.one_le_card]; exact ⟨k, by simp [hki, hσ, hgt]⟩

private lemma advCongestion_arc0_le_two {n : ℕ} {dBar : ℝ} (hdBar : 5 ≤ dBar)
    (I : CongestionInput n) (σ : Fin n → Fin 2) (hTwo : #{i : Fin n | σ i = 0} ≤ 2)
    (k : Fin n) :
    #{i : Fin n | σ i = 0 ∧
      I.arrivalTime k ∈ Set.Icc (I.arrivalTime i)
        (I.arrivalTime i + (advCongestionNetwork dBar hdBar).costFn 0
          (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σ 0 i : ℝ)))} ≤ 2 := by
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hTwo
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

private lemma advCongestion_force_arc0 {n : ℕ} {dBar : ℝ} {hdBar : 5 ≤ dBar}
    {I : CongestionInput n} {σ : Fin n → Fin 2}
    (hFeas : IsCongestionFeasible (advCongestionNetwork dBar hdBar) I σ)
    {i j : Fin n} (hij : i < j) (hσi : σ i = 1)
    (hOverlap : I.arrivalTime j ≤ I.arrivalTime i + 1001 / 100) : σ j = 0 := by
  by_contra hne
  have hσj : σ j = 1 := by generalize σ j = x at hne; fin_cases x <;> simp at hne ⊢
  have hBound := hFeas 1 j
  have hCap1 : (advCongestionNetwork dBar hdBar).capacity 1 = 1 := rfl
  change #{m : Fin n | σ m = 1 ∧
    I.arrivalTime j ∈ Set.Icc (I.arrivalTime m)
      (I.arrivalTime m + (advCongestionNetwork dBar hdBar).costFn 1
        (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σ 1 m : ℝ)))} ≤
    (advCongestionNetwork dBar hdBar).capacity 1 at hBound
  rw [hCap1] at hBound
  have hiLe : I.arrivalTime i ≤ I.arrivalTime j := I.arrivalTime_strictMono.monotone (le_of_lt hij)
  have hTwo : 1 < #{m : Fin n | σ m = 1 ∧
      I.arrivalTime j ∈ Set.Icc (I.arrivalTime m)
        (I.arrivalTime m + (advCongestionNetwork dBar hdBar).costFn 1
          (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σ 1 m : ℝ)))} := by
    rw [Finset.one_lt_card_iff]
    exact ⟨i, j, by simp [hσi, advCongestionNetwork, hiLe, hOverlap],
      by simp [hσj, advCongestionNetwork]; norm_num, ne_of_lt hij⟩
  omega

/-- One-user identical-user congestion arrival input at `τ = ![0]`. -/
def congSeq1 : CongestionInput 1 where
  valueOfTime _ := 1
  arrivalTime := ![0]
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono _ _ hij := by omega
  arrivalTime_zero _ := rfl

/-- Three-user identical-user congestion arrival input at `τ = ![0, 10, 10001/1000]`. -/
noncomputable def congSeq3 : CongestionInput 3 where
  valueOfTime _ := 1
  arrivalTime := ![0, 10, 10001 / 1000]
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono := strictMono_vec3 (by norm_num) (by norm_num)
  arrivalTime_zero _ := rfl

/-- Four-user identical-user congestion input at `τ = ![0, 15/1000, 502/100, 10011/1000]`. -/
noncomputable def congSeq4 : CongestionInput 4 where
  valueOfTime _ := 1
  arrivalTime := ![0, 15 / 1000, 502 / 100, 10011 / 1000]
  valueOfTime_pos _ := by norm_num
  arrivalTime_strictMono := strictMono_vec4 (by norm_num) (by norm_num) (by norm_num)
  arrivalTime_zero _ := rfl

@[simp] private lemma congSeq3_vot (i : Fin 3) : congSeq3.valueOfTime i = 1 := rfl
@[simp] private lemma congSeq3_arr : congSeq3.arrivalTime = ![0, 10, 10001 / 1000] := rfl
@[simp] private lemma congSeq4_vot (i : Fin 4) : congSeq4.valueOfTime i = 1 := rfl
@[simp] private lemma congSeq4_arr :
    congSeq4.arrivalTime = ![0, 15 / 1000, 502 / 100, 10011 / 1000] := rfl

/-- Causal online algorithm assigning the second user (`i.val = 1`) to arc `1` and all others to
arc `0`, witnessing non-vacuity of feasibility on all offline-feasible inputs of length `n ≤ 4`. -/
def congestionSecondToArc1Alg : OnlineCongestionAlg 2 where
  run _ i := if i.val = 1 then 1 else 0
  causal _ _ _ _ _ _ := rfl

private lemma card_secondToArc1_le_two :
    ∀ {n : ℕ}, n ≤ 3 → #{i : Fin n | (if i.val = 1 then (1 : Fin 2) else 0) = 0} ≤ 2
  | 0, _ | 1, _ | 2, _ | 3, _ => by decide
  | _ + 4, h => by omega

/-- For every `dBar ≥ 5` and `n ≤ 4`, `congestionSecondToArc1Alg` produces a capacity-feasible
assignment on every offline-feasible `CongestionInput n` for `advCongestionNetwork dBar hdBar`. -/
theorem congestionSecondToArc1Alg_feasible (dBar : ℝ) (hdBar : 5 ≤ dBar) {n : ℕ} (hn : n ≤ 4)
    (I : CongestionInput n)
    (hOff : IsCongestionOfflineFeasible (advCongestionNetwork dBar hdBar) I) :
    IsCongestionFeasible (advCongestionNetwork dBar hdBar) I (congestionSecondToArc1Alg.run I) := by
  intro a k; fin_cases a
  · change _ ≤ 2
    by_cases hn3 : n ≤ 3
    · exact advCongestion_arc0_le_two hdBar I _ (card_secondToArc1_le_two hn3) k
    · obtain rfl : n = 4 := by omega
      by_contra hGt; push Not at hGt
      let F := Finset.univ.filter fun i : Fin 4 ↦ congestionSecondToArc1Alg.run I i = 0 ∧
        I.arrivalTime k ∈ Set.Icc (I.arrivalTime i)
          (I.arrivalTime i + (advCongestionNetwork dBar hdBar).costFn 0
            (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I
              (congestionSecondToArc1Alg.run I) 0 i : ℝ)))
      have hSub : F ⊆ ({0, 2, 3} : Finset (Fin 4)) := fun i hi ↦ by
        have hi' := (Finset.mem_filter.mp hi).2.1
        dsimp only [congestionSecondToArc1Alg] at hi'; fin_cases i <;> simp at hi' ⊢
      have hCard3 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
      have hGt' : 3 ≤ F.card := hGt
      have hEq : F = {0, 2, 3} := Finset.eq_of_subset_of_card_le hSub (by omega)
      have h0Mem : (0 : Fin 4) ∈ F := hEq ▸ by decide
      have h3Mem : (3 : Fin 4) ∈ F := hEq ▸ by decide
      have h0Icc := (Finset.mem_filter.mp h0Mem).2.2
      have h3Icc := (Finset.mem_filter.mp h3Mem).2.2
      have hτ0 : I.arrivalTime 0 = 0 := I.arrivalTime_zero (by decide)
      have hy0 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) I
          (congestionSecondToArc1Alg.run I) 0 0 = 0 :=
        activeUsersAtArrival_zero _ I _ 0 (by decide)
      have hf0 : (advCongestionNetwork dBar hdBar).costFn 0
          (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I
            (congestionSecondToArc1Alg.run I) 0 0 : ℝ)) = 5 := by
        rw [hy0]; simpa using advCongestion_cost0_one hdBar
      have hτ3_le_5 : I.arrivalTime 3 ≤ 5 := by linarith [h3Icc.1, h0Icc.2]
      obtain ⟨σOff, hFeasOff⟩ := hOff
      have hAll : ∀ i : Fin 4, I.arrivalTime 3 ∈ Set.Icc (I.arrivalTime i)
          (I.arrivalTime i + (advCongestionNetwork dBar hdBar).costFn (σOff i)
            (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σOff
              (σOff i) i : ℝ))) := fun i ↦ by
        have hOne := costFn_one_le_userTraversalTime (advCongestionNetwork dBar hdBar) I σOff i
        unfold userTraversalTime at hOne
        have hGe5 : 5 ≤ (advCongestionNetwork dBar hdBar).costFn (σOff i)
            (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σOff
              (σOff i) i : ℝ)) := by
          generalize σOff i = b at hOne ⊢; fin_cases b
          · exact le_trans (by simp [advCongestionNetwork]) hOne
          · exact le_trans (by simp [advCongestionNetwork]; norm_num) hOne
        have hτi0 : 0 ≤ I.arrivalTime i :=
          hτ0 ▸ I.arrivalTime_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _))
        exact ⟨I.arrivalTime_strictMono.monotone (Fin.le_last i), by linarith⟩
      have hCap0 := hFeasOff 0 3; have hCap1 := hFeasOff 1 3
      let A0 := Finset.univ.filter fun i : Fin 4 ↦ σOff i = 0 ∧ I.arrivalTime 3 ∈
        Set.Icc (I.arrivalTime i) (I.arrivalTime i + (advCongestionNetwork dBar hdBar).costFn 0
          (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σOff 0 i : ℝ)))
      let A1 := Finset.univ.filter fun i : Fin 4 ↦ σOff i = 1 ∧ I.arrivalTime 3 ∈
        Set.Icc (I.arrivalTime i) (I.arrivalTime i + (advCongestionNetwork dBar hdBar).costFn 1
          (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I σOff 1 i : ℝ)))
      have hUniv : (Finset.univ : Finset (Fin 4)) ⊆ A0 ∪ A1 := fun i _ ↦ by
        simp only [Finset.mem_union, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hAll i; generalize σOff i = b at hi ⊢
        fin_cases b <;> [exact Or.inl ⟨rfl, hi⟩; exact Or.inr ⟨rfl, hi⟩]
      have h4 : 4 ≤ A0.card + A1.card :=
        le_trans (by simpa using Finset.card_le_card hUniv) (Finset.card_union_le A0 A1)
      change A0.card ≤ (advCongestionNetwork dBar hdBar).capacity 0 at hCap0
      change A1.card ≤ (advCongestionNetwork dBar hdBar).capacity 1 at hCap1
      have hc0 : (advCongestionNetwork dBar hdBar).capacity 0 = 2 := rfl
      have hc1 : (advCongestionNetwork dBar hdBar).capacity 1 = 1 := rfl
      rw [hc0] at hCap0; rw [hc1] at hCap1; omega
  · change #{i : Fin n | congestionSecondToArc1Alg.run I i = 1 ∧ _} ≤ 1
    rw [Finset.card_le_one]; intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2.1; have hj' := (Finset.mem_filter.mp hj).2.1
    dsimp only [congestionSecondToArc1Alg] at hi' hj'
    have hi1 : i.val = 1 := by by_contra hne; simp [hne] at hi'
    have hj1 : j.val = 1 := by by_contra hne; simp [hne] at hj'
    exact Fin.ext (hi1.trans hj1.symm)

private lemma congSeq3_feasible_off (dBar : ℝ) (hdBar : 5 ≤ dBar) :
    IsCongestionFeasible (advCongestionNetwork dBar hdBar) congSeq3 ![0, 0, 1] ∧
      congestionAssignmentCost (advCongestionNetwork dBar hdBar) congSeq3 ![0, 0, 1] =
        2001 / 100 := by
  have hy00 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq3 ![0, 0, 1] 0 0 = 0 :=
    activeUsersAtArrival_zero _ congSeq3 _ 0 (by decide)
  have hy01 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq3 ![0, 0, 1] 0 1 = 0 :=
    activeUsersAtArrival_eq_zero_of_le _ congSeq3 _ 0 1 fun k hk _ ↦ by
      fin_cases k <;> [skip; simp at hk; simp at hk]
      change congSeq3.arrivalTime 0 + (advCongestionNetwork dBar hdBar).costFn 0
        (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq3
          ![0, 0, 1] 0 0 : ℝ)) ≤ congSeq3.arrivalTime 1
      rw [hy00, congSeq3_arr]; norm_num [advCongestionNetwork]
  have hy12 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq3 ![0, 0, 1] 1 2 = 0 :=
    activeUsersAtArrival_eq_zero_of_le _ congSeq3 _ 1 2 fun k hk hσk ↦ by
      fin_cases k <;> [simp at hσk; simp at hσk; simp at hk]
  refine ⟨fun a k ↦ ?_, ?_⟩
  · fin_cases a
    · exact advCongestion_arc0_le_two hdBar congSeq3 ![0, 0, 1] (by decide) k
    · change _ ≤ 1; rw [Finset.card_le_one]; intro i hi j hj; rw [Finset.mem_filter] at hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  · rw [congestionAssignmentCost, Fin.sum_univ_three]
    simp only [congSeq3_vot, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy00, hy01, hy12]; norm_num [advCongestionNetwork]

private lemma congSeq4_feasible_off (dBar : ℝ) (hdBar : 5 ≤ dBar) :
    IsCongestionFeasible (advCongestionNetwork dBar hdBar) congSeq4 ![1, 0, 0, 1] ∧
      congestionAssignmentCost (advCongestionNetwork dBar hdBar) congSeq4 ![1, 0, 0, 1] =
        1501 / 50 := by
  have hy10 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq4
      ![1, 0, 0, 1] 1 0 = 0 := activeUsersAtArrival_zero _ congSeq4 _ 1 (by decide)
  have hy01 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq4
      ![1, 0, 0, 1] 0 1 = 0 :=
    activeUsersAtArrival_eq_zero_of_le _ congSeq4 _ 0 1 fun k hk hσk ↦ by
      fin_cases k <;> [simp at hσk; simp at hk; simp at hk; simp at hk]
  have hy02 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq4
      ![1, 0, 0, 1] 0 2 = 0 :=
    activeUsersAtArrival_eq_zero_of_le _ congSeq4 _ 0 2 fun k hk hσk ↦ by
      fin_cases k <;> [simp at hσk; skip; simp at hk; simp at hk]
      change congSeq4.arrivalTime 1 + (advCongestionNetwork dBar hdBar).costFn 0
        (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq4
          ![1, 0, 0, 1] 0 1 : ℝ)) ≤ congSeq4.arrivalTime 2
      rw [hy01, congSeq4_arr]; norm_num [advCongestionNetwork]
  have hy13 : activeUsersAtArrival (advCongestionNetwork dBar hdBar) congSeq4
      ![1, 0, 0, 1] 1 3 = 0 :=
    activeUsersAtArrival_eq_zero_of_le _ congSeq4 _ 1 3 fun k hk hσk ↦ by
      fin_cases k <;> [skip; simp at hσk; simp at hσk; simp at hk]
      rw [congSeq4_arr]; norm_num [advCongestionNetwork]
  refine ⟨fun a k ↦ ?_, ?_⟩
  · fin_cases a
    · exact advCongestion_arc0_le_two hdBar congSeq4 ![1, 0, 0, 1] (by decide) k
    · change _ ≤ 1; rw [Finset.card_le_one]; intro i hi j hj; rw [Finset.mem_filter] at hi hj
      fin_cases i <;> fin_cases j <;>
        simp [Set.mem_Icc, advCongestionNetwork] at hi hj ⊢ <;> linarith
  · rw [congestionAssignmentCost, Fin.sum_univ_four]
    simp only [congSeq4_vot, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy10, hy01, hy02, hy13]; norm_num [advCongestionNetwork]

private lemma onlineCongestionAlg_first_eq (A : OnlineCongestionAlg 2) {n : ℕ} (hn : 0 < n)
    (I : CongestionInput n) (hUnit : ∀ i : Fin n, I.valueOfTime i = 1) :
    A.run I ⟨0, hn⟩ = A.run congSeq1 ⟨0, Nat.zero_lt_one⟩ := by
  refine A.causal I congSeq1 0 hn Nat.zero_lt_one fun j hj ↦ ?_
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  exact ⟨by simp [hUnit, congSeq1], by simp [I.arrivalTime_zero hn, congSeq1]⟩

private lemma congestionAlgCost_ge_user {M n : ℕ} (C : CongestionNetwork M)
    (A : OnlineCongestionAlg M) (I : CongestionInput n)
    (hUnit : ∀ i : Fin n, I.valueOfTime i = 1) (i : Fin n) :
    C.costFn (A.run I i) (1 + (activeUsersAtArrival C I (A.run I) (A.run I i) i : ℝ)) ≤
      congestionAlgCost C A I := by
  unfold congestionAlgCost congestionAssignmentCost
  have hi : C.costFn (A.run I i) (1 + (activeUsersAtArrival C I (A.run I) (A.run I i) i : ℝ)) =
      I.valueOfTime i *
        C.costFn (A.run I i) (1 + (activeUsersAtArrival C I (A.run I) (A.run I i) i : ℝ)) := by
    rw [hUnit i, one_mul]
  rw [hi]
  exact Finset.single_le_sum
    (f := fun j : Fin n ↦ I.valueOfTime j *
      C.costFn (A.run I j) (1 + (activeUsersAtArrival C I (A.run I) (A.run I j) j : ℝ)))
    (fun j _ ↦ mul_nonneg (le_of_lt (I.valueOfTime_pos j))
      (le_of_lt (userTraversalTime_pos C I (A.run I) j)))
    (Finset.mem_univ i)

private lemma advCongestion_algCost_ge_dBar {n : ℕ} {dBar : ℝ} (hdBar : 5 ≤ dBar)
    (A : OnlineCongestionAlg 2) (I : CongestionInput n)
    (hUnit : ∀ j : Fin n, I.valueOfTime j = 1) {k i : Fin n} (hki : k < i)
    (hk0 : A.run I k = 0) (hi0 : A.run I i = 0) (ht : I.arrivalTime i < I.arrivalTime k + 5) :
    dBar ≤ congestionAlgCost (advCongestionNetwork dBar hdBar) A I := by
  have hf := advCongestion_cost0_ge_five hdBar
    (1 + (activeUsersAtArrival (advCongestionNetwork dBar hdBar) I (A.run I) 0 k : ℝ))
  have hy := one_le_activeUsersAtArrival _ I (A.run I) hki hk0 (by linarith)
  have hU := congestionAlgCost_ge_user (advCongestionNetwork dBar hdBar) A I hUnit i
  rw [hi0] at hU; exact le_trans (advCongestion_cost0_ge_dBar hdBar hy) hU

/-- Core adversarial dichotomy on `advCongestionNetwork`: for every bound `B : ℝ`, choosing
`dBar ≥ 5` sufficiently large ensures that for every causal deterministic online algorithm `A`,
there is an offline-feasible identical-user input `I` of `n ∈ {3, 4}` users on which `A` either
violates capacity feasibility or incurs cost ratio strictly greater than `B`. -/
theorem exists_adversarial_congestion_instance (B : ℝ) :
    ∃ (dBar : ℝ) (hdBar : 5 ≤ dBar),
      ∀ A : OnlineCongestionAlg 2,
        ∃ (n : ℕ) (_ : n ∈ ({3, 4} : Set ℕ)) (I : CongestionInput n),
          (∀ i : Fin n, I.valueOfTime i = 1) ∧
          IsCongestionOfflineFeasible (advCongestionNetwork dBar hdBar) I ∧
          (IsCongestionFeasible (advCongestionNetwork dBar hdBar) I (A.run I) →
            B < congestionAlgCost (advCongestionNetwork dBar hdBar) A I /
              congestionOptCost (advCongestionNetwork dBar hdBar) I) := by
  let dBar : ℝ := max 6 (31 * max B 0 + 1)
  have hdBar6 : 6 ≤ dBar := le_max_left _ _
  have hdBar : 5 ≤ dBar := by linarith
  have hdBar_bound : 31 * max B 0 + 1 ≤ dBar := le_max_right _ _
  refine ⟨dBar, hdBar, fun A ↦ ?_⟩
  generalize ha0 : A.run congSeq1 ⟨0, Nat.zero_lt_one⟩ = a0
  fin_cases a0
  · obtain ⟨hOff4, hCost4⟩ := congSeq4_feasible_off dBar hdBar
    refine ⟨4, by simp, congSeq4, congSeq4_vot, ⟨![1, 0, 0, 1], hOff4⟩, fun hFeas ↦ ?_⟩
    have hOptPos := congestionOptCost_pos (advCongestionNetwork dBar hdBar) (by decide) congSeq4
      ⟨![1, 0, 0, 1], hOff4⟩
    have hOptLe : congestionOptCost (advCongestionNetwork dBar hdBar) congSeq4 ≤ 1501 / 50 :=
      le_trans (congestionOptCost_le_of_feasible _ congSeq4 hOff4) (le_of_eq hCost4)
    have hRun0 : A.run congSeq4 0 = 0 :=
      (onlineCongestionAlg_first_eq A (by decide) congSeq4 congSeq4_vot).trans ha0
    have hAlgGe : dBar ≤ congestionAlgCost (advCongestionNetwork dBar hdBar) A congSeq4 := by
      by_cases hRun1 : A.run congSeq4 1 = 0
      · exact advCongestion_algCost_ge_dBar hdBar A congSeq4 congSeq4_vot
          (by decide : (0 : Fin 4) < 1) hRun0 hRun1 (by rw [congSeq4_arr]; norm_num)
      · have hRun1' : A.run congSeq4 1 = 1 := by
          generalize A.run congSeq4 1 = x at hRun1; fin_cases x <;> simp at hRun1 ⊢
        have hRun2 := advCongestion_force_arc0 hFeas (by decide : (1 : Fin 4) < 2) hRun1'
          (by rw [congSeq4_arr]; norm_num)
        have hRun3 := advCongestion_force_arc0 hFeas (by decide : (1 : Fin 4) < 3) hRun1'
          (by rw [congSeq4_arr]; norm_num)
        exact advCongestion_algCost_ge_dBar hdBar A congSeq4 congSeq4_vot
          (by decide : (2 : Fin 4) < 3) hRun2 hRun3 (by rw [congSeq4_arr]; norm_num)
    exact ratio_gt_of_bounds (by linarith) (by norm_num : (0 : ℝ) < 31) hOptPos
      (by linarith) hAlgGe (by linarith)
  · obtain ⟨hOff3, hCost3⟩ := congSeq3_feasible_off dBar hdBar
    refine ⟨3, by simp, congSeq3, congSeq3_vot, ⟨![0, 0, 1], hOff3⟩, fun hFeas ↦ ?_⟩
    have hOptPos := congestionOptCost_pos (advCongestionNetwork dBar hdBar) (by decide) congSeq3
      ⟨![0, 0, 1], hOff3⟩
    have hOptLe : congestionOptCost (advCongestionNetwork dBar hdBar) congSeq3 ≤ 2001 / 100 :=
      le_trans (congestionOptCost_le_of_feasible _ congSeq3 hOff3) (le_of_eq hCost3)
    have hRun0 : A.run congSeq3 0 = 1 :=
      (onlineCongestionAlg_first_eq A (by decide) congSeq3 congSeq3_vot).trans ha0
    have hRun1 := advCongestion_force_arc0 hFeas (by decide : (0 : Fin 3) < 1) hRun0
      (by rw [congSeq3_arr]; norm_num)
    have hRun2 := advCongestion_force_arc0 hFeas (by decide : (0 : Fin 3) < 2) hRun0
      (by rw [congSeq3_arr]; norm_num)
    have hAlgGe := advCongestion_algCost_ge_dBar hdBar A congSeq3 congSeq3_vot
      (by decide : (1 : Fin 3) < 2) hRun1 hRun2 (by rw [congSeq3_arr]; norm_num)
    exact ratio_gt_of_bounds (by linarith) (by norm_num : (0 : ℝ) < 31) hOptPos
      (by linarith) hAlgGe (by linarith)

private lemma advCongestion_unbounded_aux (B : ℝ) :
    ∃ (dBar : ℝ) (hdBar : 5 ≤ dBar),
      IsCongestionOnlineFeasibleOn (advCongestionNetwork dBar hdBar) congestionSecondToArc1Alg
        (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) ∧
      ∀ A : OnlineCongestionAlg 2,
        IsCongestionOnlineFeasibleOn (advCongestionNetwork dBar hdBar) A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) →
        (∃ (n : ℕ) (_ : n ∈ ({1, 3, 4} : Set ℕ)) (I : CongestionInput n),
          (∀ i : Fin n, I.valueOfTime i = 1) ∧
          IsCongestionIdenticalUsers I ∧
          IsCongestionOfflineFeasible (advCongestionNetwork dBar hdBar) I ∧
          B < congestionAlgCost (advCongestionNetwork dBar hdBar) A I /
            congestionOptCost (advCongestionNetwork dBar hdBar) I) ∧
        ENNReal.ofReal B < congestionCompetitiveRatioOn (advCongestionNetwork dBar hdBar) A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) := by
  obtain ⟨dBar, hdBar, hAdv⟩ := exists_adversarial_congestion_instance (max B 0)
  refine ⟨dBar, hdBar,
    fun _ I ⟨_, hn⟩ hOff ↦ congestionSecondToArc1Alg_feasible dBar hdBar hn I hOff,
    fun A hFeas ↦ ?_⟩
  obtain ⟨n, hnMem, I, hUnit, hOff, hImp⟩ := hAdv A
  have hId : IsCongestionIdenticalUsers I := fun i j ↦ (hUnit i).trans (hUnit j).symm
  have hnMem' : n ∈ ({1, 3, 4} : Set ℕ) := by rcases hnMem with rfl | rfl <;> simp
  have hnLe4 : n ≤ 4 := by rcases hnMem with rfl | rfl <;> omega
  have hnPos : 0 < n := by rcases hnMem with rfl | rfl <;> omega
  have hMax := hImp (hFeas n I ⟨hId, hnLe4⟩ hOff)
  have hRatio : B < congestionAlgCost (advCongestionNetwork dBar hdBar) A I /
      congestionOptCost (advCongestionNetwork dBar hdBar) I := lt_of_le_of_lt (le_max_left B 0) hMax
  have hOfReal := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left B 0))
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right B 0) hMax)).mpr hMax)
  refine ⟨⟨n, hnMem', I, hUnit, hId, hOff, hRatio⟩, lt_of_lt_of_le hOfReal ?_⟩
  unfold congestionCompetitiveRatioOn
  exact le_iSup_of_le n <| le_iSup_of_le hnPos <| le_iSup_of_le I <|
    le_iSup_of_le ⟨hId, hnLe4⟩ <| le_iSup_of_le hOff le_rfl

/-- Unbounded worst-case competitive ratio for deterministic online routing on two-arc parallel
networks with load-dependent congestion cost functions and identical users: for every bound `B : ℝ`,
there exists `C : CongestionNetwork 2` with capacities `![2, 1]` on which
`congestionSecondToArc1Alg` is online-feasible for `n ≤ 4` while every causal online algorithm `A`
feasible on identical-user inputs of length `n ≤ 4` incurs ratio `> B` on an offline-feasible
`n ∈ {1, 3, 4}` input and has `congestionCompetitiveRatioOn > ENNReal.ofReal B`. -/
theorem unbounded_competitive_ratio_general_cost (B : ℝ) :
    ∃ C : CongestionNetwork 2,
      C.capacity = ![2, 1] ∧
      IsCongestionOnlineFeasibleOn C congestionSecondToArc1Alg
        (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) ∧
      ∀ A : OnlineCongestionAlg 2,
        IsCongestionOnlineFeasibleOn C A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) →
        (∃ (n : ℕ) (_ : n ∈ ({1, 3, 4} : Set ℕ)) (I : CongestionInput n),
          (∀ i : Fin n, I.valueOfTime i = 1) ∧
          IsCongestionIdenticalUsers I ∧
          IsCongestionOfflineFeasible C I ∧
          B < congestionAlgCost C A I / congestionOptCost C I) ∧
        ENNReal.ofReal B < congestionCompetitiveRatioOn C A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) := by
  obtain ⟨dBar, hdBar, hAlg, hAll⟩ := advCongestion_unbounded_aux B
  exact ⟨advCongestionNetwork dBar hdBar, rfl, hAlg, hAll⟩

/-- Explicit `advCongestionNetwork dBar hdBar` formulation of Lemma 6 in `ℝ≥0∞` on identical-user
inputs of length at most `4`, bundled with `congestionSecondToArc1Alg` non-vacuity. -/
theorem lt_congestionCompetitiveRatio_general_cost (B : ℝ) :
    ∃ (dBar : ℝ) (hdBar : 5 ≤ dBar),
      IsCongestionOnlineFeasibleOn (advCongestionNetwork dBar hdBar) congestionSecondToArc1Alg
        (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) ∧
      ∀ A : OnlineCongestionAlg 2,
        IsCongestionOnlineFeasibleOn (advCongestionNetwork dBar hdBar) A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) →
        ENNReal.ofReal B < congestionCompetitiveRatioOn (advCongestionNetwork dBar hdBar) A
          (fun n ↦ {I : CongestionInput n | IsCongestionIdenticalUsers I ∧ n ≤ 4}) := by
  obtain ⟨dBar, hdBar, hAlg, hAll⟩ := advCongestion_unbounded_aux B
  exact ⟨dBar, hdBar, hAlg, fun A hA ↦ (hAll A hA).2⟩

end Papers.arxiv_2109_08706
