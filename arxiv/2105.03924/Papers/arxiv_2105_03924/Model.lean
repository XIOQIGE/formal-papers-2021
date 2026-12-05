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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith

/-!
# Railway Network Model and MILP Formulation

Formalization of Section 3 (``) and the state/horizon definitions
of Section 4 (``) of Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.RailwayNetwork`: railway graph with single/double tracks, node slot
  capacities, and infinite-capacity terminal markers.
- `Papers.arxiv_2105_03924.TrainPaths`: predetermined simple node/edge paths and positive edge
  travel times for a fleet of trains.
- `Papers.arxiv_2105_03924.SystemState`, `Papers.arxiv_2105_03924.IsValidState`:
  instantaneous state `x_t = (n_i[0], w_i, l_i)` and physical validity invariants.
- `Papers.arxiv_2105_03924.IsHorizonFor`, `Papers.arxiv_2105_03924.NonRegressiveState`,
  `Papers.arxiv_2105_03924.NonRegressiveHorizon`: finite horizons and non-regressiveness
  (``).
- `Papers.arxiv_2105_03924.Schedule`, `Papers.arxiv_2105_03924.IsFeasibleSchedule`,
  `Papers.arxiv_2105_03924.IsFeasible`, `Papers.arxiv_2105_03924.IsNotDeadlocked`,
  `Papers.arxiv_2105_03924.totalCompletionTime`: the MILP feasibility model `\mathcal{P}`
  and objective (`\eqref{eq:sequentiality}`–`\eqref{eq:obj_function}`).

## Source correspondence

- `main.tex`, Section 3 (``),
  equations `\eqref{eq:nodes_and_edges_in_path}`–`\eqref{eq:obj_function}`, and Section 4
  (``).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2105_03924/Counterexamples.lean` for
formalization notes and compiling witnesses covering `\eqref{eq:edge_conflicts}` (Big-`M` bound
and first-stage edge fraction), `\eqref{eq:node_conflicts}` / `\eqref{eq:node_conflict_ii}` /
`\eqref{eq:init_for_nodes}` (boundary indices, node priority symmetry, and horizon-terminal slot
exclusivity), and Section 5.4 (train-wise binary freezing).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-! ### Railway Network and Train Paths -/

/-- A railway network graph with nodes `N`, edges `E` partitioned into single and double tracks,
slot counts `slotCount n` at each node, and a terminal marker `isTerminal n` indicating
infinite-capacity terminal stations. -/
@[ext]
structure RailwayNetwork (N E : Type*) where
  /-- `true` for double-track edges, `false` for single-track edges. -/
  isDouble : E → Bool
  /-- Ordered pair of endpoint nodes of an edge. -/
  endpoints : E → N × N
  /-- Number of track slots at each node. -/
  slotCount : N → ℕ
  /-- `true` for terminal stations modeled with infinite slot capacity. -/
  isTerminal : N → Bool
  /-- Every non-terminal node has at least one slot. -/
  slotCount_pos : ∀ n, isTerminal n = false → 0 < slotCount n

/-- Predetermined paths and positive edge travel times for a fleet `I` of trains on `net`. -/
@[ext]
structure TrainPaths (I N E : Type*) (net : RailwayNetwork N E) where
  /-- Sequence of nodes visited by train `i` from its initial node to its destination. -/
  nodes : I → List N
  /-- Sequence of edges traversed by train `i`. -/
  edges : I → List E
  /-- Positive travel time of train `i` over edge `e`. -/
  travelTime : I → E → ℝ
  /-- Every train's node path is nonempty. -/
  nodes_nonempty : ∀ i, 1 ≤ (nodes i).length
  /-- Each train has one fewer edge than nodes along its path. -/
  edges_length : ∀ i, (edges i).length + 1 = (nodes i).length
  /-- Each train visits each node along its path at most once. -/
  nodes_nodup : ∀ i, (nodes i).Nodup
  /-- Each train traverses each edge along its path at most once. -/
  edges_nodup : ∀ i, (edges i).Nodup
  /-- Each edge `e_i[k]` connects `n_i[k]` and `n_i[k + 1]`. -/
  edge_connects : ∀ i (k : ℕ) (hk : k < (edges i).length),
    let u := (nodes i)[k]'(by have := edges_length i; omega)
    let v := (nodes i)[k + 1]'(by have := edges_length i; omega)
    let e := (edges i)[k]'hk
    net.endpoints e = (u, v) ∨ net.endpoints e = (v, u)
  /-- Every train's destination node is a terminal node. -/
  terminal_last : ∀ i,
    net.isTerminal ((nodes i)[(nodes i).length - 1]'(by have := nodes_nonempty i; omega)) = true
  /-- All edge travel times are strictly positive. -/
  travelTime_pos : ∀ i e, 0 < travelTime i e

namespace TrainPaths

variable {I N E : Type*} {net : RailwayNetwork N E} (paths : TrainPaths I N E net)

/-- Total number of stages along train `i`'s full path. -/
def len (i : I) : ℕ := (paths.edges i).length

lemma len_def (i : I) : paths.len i = (paths.edges i).length := rfl

lemma len_add_one (i : I) : paths.len i + 1 = (paths.nodes i).length :=
  paths.edges_length i

/-- The node of train `i` at path index `k` (clamped at the last node if out of bounds). -/
def nodeAt (i : I) (k : ℕ) : N :=
  if hk : k < (paths.nodes i).length then (paths.nodes i)[k]'hk
  else (paths.nodes i)[(paths.nodes i).length - 1]'(by have := paths.nodes_nonempty i; omega)

lemma nodeAt_eq {i : I} {k : ℕ} (hk : k < (paths.nodes i).length) :
    paths.nodeAt i k = (paths.nodes i)[k]'hk := by
  unfold nodeAt; split_ifs; rfl

/-- Injectivity of `nodeAt` on valid indices `≤ paths.len i`. -/
lemma nodeAt_inj {i : I} {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ paths.len i) (hk₂ : k₂ ≤ paths.len i)
    (heq : paths.nodeAt i k₁ = paths.nodeAt i k₂) : k₁ = k₂ := by
  have h1 : k₁ < (paths.nodes i).length := by have := paths.len_add_one i; omega
  have h2 : k₂ < (paths.nodes i).length := by have := paths.len_add_one i; omega
  rw [paths.nodeAt_eq h1, paths.nodeAt_eq h2] at heq
  exact Fin.val_eq_of_eq ((paths.nodes_nodup i).get_inj_iff.mp heq)

/-- The edge of train `i` at stage `k` (assuming `k < paths.len i`). -/
def edgeAt (i : I) (k : ℕ) (hk : k < paths.len i) : E :=
  (paths.edges i)[k]'hk

@[simp]
lemma edgeAt_def (i : I) (k : ℕ) (hk : k < paths.len i) :
    paths.edgeAt i k hk = (paths.edges i)[k]'hk := rfl

lemma edgeAt_inj {i : I} {k₁ k₂ : ℕ} (hk₁ : k₁ < paths.len i) (hk₂ : k₂ < paths.len i)
    (heq : paths.edgeAt i k₁ hk₁ = paths.edgeAt i k₂ hk₂) : k₁ = k₂ :=
  Fin.val_eq_of_eq ((paths.edges_nodup i).get_inj_iff.mp heq)

/-- The destination (terminal) node of train `i`. -/
def destNode (i : I) : N := paths.nodeAt i (paths.len i)

@[simp]
lemma destNode_def (i : I) : paths.destNode i = paths.nodeAt i (paths.len i) := rfl

lemma isTerminal_destNode (i : I) : net.isTerminal (paths.destNode i) = true := by
  rw [destNode_def]
  have hlt : paths.len i < (paths.nodes i).length := by have := paths.len_add_one i; omega
  rw [paths.nodeAt_eq hlt]
  have heq : paths.len i = (paths.nodes i).length - 1 := by have := paths.len_add_one i; omega
  simp_rw [heq]
  exact paths.terminal_last i

/-- Whether two trains `i` and `j` traverse edge `e` at stages `ki` and `kj` in conflict
(either `e` is single-track, or `e` is double-track and they move in the same direction). -/
def edgesConflict (i : I) (ki : ℕ) (hki : ki < paths.len i)
    (j : I) (kj : ℕ) (hkj : kj < paths.len j) (e : E) : Prop :=
  paths.edgeAt i ki hki = e ∧ paths.edgeAt j kj hkj = e ∧
    (net.isDouble e = false ∨
      (paths.nodeAt i ki = paths.nodeAt j kj ∧
        paths.nodeAt i (ki + 1) = paths.nodeAt j (kj + 1)))

@[simp]
lemma edgesConflict_iff {i j : I} {ki kj : ℕ} {hki : ki < paths.len i}
    {hkj : kj < paths.len j} {e : E} :
    paths.edgesConflict i ki hki j kj hkj e ↔
      paths.edgeAt i ki hki = e ∧ paths.edgeAt j kj hkj = e ∧
        (net.isDouble e = false ∨
          (paths.nodeAt i ki = paths.nodeAt j kj ∧
            paths.nodeAt i (ki + 1) = paths.nodeAt j (kj + 1))) := Iff.rfl

lemma edgesConflict_symm {i j : I} {ki kj : ℕ} {hki : ki < paths.len i}
    {hkj : kj < paths.len j} {e : E} :
    paths.edgesConflict i ki hki j kj hkj e ↔
      paths.edgesConflict j kj hkj i ki hki e := by
  simp only [edgesConflict]
  tauto

end TrainPaths

/-! ### System State, Validity, and Non-Regressiveness -/

/-- Instantaneous physical state `x_t` of the railway system: for each train `i`, its current
path node index `posIdx i`, whether it is stopped/dwelling at that node (`atNode i = true`) or
transiting its outgoing edge (`atNode i = false`), the edge fraction `edgeFrac i ∈ [0, 1)`,
and its occupied node slot `slot i`. -/
@[ext]
structure SystemState (I : Type*) where
  /-- Index of the most recent node visited by train `i` along its full path. -/
  posIdx : I → ℕ
  /-- `true` if train `i` is currently at node `posIdx i`; `false` if transiting `e_i[0]`. -/
  atNode : I → Bool
  /-- Traversed fraction `w_i ∈ [0, 1)` of the current edge (`0` when `atNode i = true`). -/
  edgeFrac : I → ℝ
  /-- Slot index occupied by train `i` when `atNode i = true`. -/
  slot : I → ℕ

/-- Current node `n_i[0]` (most recent visited node) of train `i` in state `x`. -/
def SystemState.currentNode {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) : N :=
  paths.nodeAt i (x.posIdx i)

@[simp]
lemma SystemState.currentNode_def {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) :
    x.currentNode paths i = paths.nodeAt i (x.posIdx i) := rfl

/-- Physical consistency invariants for a system state `x`. -/
structure IsValidState {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) : Prop where
  /-- Each train's position index lies along its path. -/
  posIdx_le : ∀ i, x.posIdx i ≤ paths.len i
  /-- Trains at a node have `edgeFrac = 0` and occupy a valid slot if non-terminal. -/
  atNode_spec : ∀ i, x.atNode i = true →
    x.edgeFrac i = 0 ∧
      (net.isTerminal (x.currentNode paths i) = false →
        x.slot i < net.slotCount (x.currentNode paths i))
  /-- Trains on an edge have a next node (`posIdx < len`) and `edgeFrac ∈ [0, 1)`. -/
  onEdge_spec : ∀ i, x.atNode i = false →
    x.posIdx i < paths.len i ∧ 0 ≤ x.edgeFrac i ∧ x.edgeFrac i < 1
  /-- Distinct trains at the same non-terminal node occupy distinct slots. -/
  slots_disjoint : ∀ i j, i ≠ j → x.atNode i = true → x.atNode j = true →
    x.currentNode paths i = x.currentNode paths j →
    net.isTerminal (x.currentNode paths i) = false →
    x.slot i ≠ x.slot j
  /-- Distinct trains currently on edges do not conflict on the same edge. -/
  edges_disjoint : ∀ i j (hi : x.atNode i = false) (hj : x.atNode j = false),
    i ≠ j →
    ∀ e, ¬ paths.edgesConflict i (x.posIdx i) (onEdge_spec i hi).1
      j (x.posIdx j) (onEdge_spec j hj).1 e

/-- Remaining stages `F_i` from state `x` to train `i`'s destination. -/
def remLen {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) : ℕ :=
  paths.len i - x.posIdx i

@[simp]
lemma remLen_def {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) :
    remLen paths x i = paths.len i - x.posIdx i := rfl

/-- A finite horizon vector `f : I → ℕ` is valid for state `x` if `f i ≤ remLen paths x i` for
every train and `1 ≤ f i` whenever train `i` is currently transiting an edge. -/
def IsHorizonFor {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ) : Prop :=
  ∀ i, f i ≤ remLen paths x i ∧ (x.atNode i = false → 1 ≤ f i)

lemma isHorizonFor_remLen {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x) :
    IsHorizonFor paths x (remLen paths x) := fun i ↦
  ⟨le_rfl, fun hi ↦ Nat.sub_pos_of_lt (hx.onEdge_spec i hi).1⟩

/-- State `x₂` is non-regressive with respect to `x₁` (``) if every
train's node index in `x₂` is at or ahead of its node index in `x₁` (and if equal while `x₁` was
on an edge, `x₂` does not jump backward onto the node). -/
def NonRegressiveState {I : Type*} (x₁ x₂ : SystemState I) : Prop :=
  ∀ i, x₁.posIdx i ≤ x₂.posIdx i ∧
    (x₁.posIdx i = x₂.posIdx i → x₁.atNode i = false →
      x₂.atNode i = false ∧ x₁.edgeFrac i ≤ x₂.edgeFrac i)

/-- Horizon `f₂` at state `x₂` is non-regressive with respect to horizon `f₁` at state `x₁`
(``) if every train's horizon terminal node in `(x₂, f₂)` is at
or ahead of its horizon terminal node in `(x₁, f₁)`. -/
def NonRegressiveHorizon {I : Type*} (x₁ : SystemState I) (f₁ : I → ℕ)
    (x₂ : SystemState I) (f₂ : I → ℕ) : Prop :=
  ∀ i, x₁.posIdx i + f₁ i ≤ x₂.posIdx i + f₂ i

lemma nonRegressiveHorizon_refl {I : Type*} (x : SystemState I) (f : I → ℕ) :
    NonRegressiveHorizon x f x f := fun _ ↦ le_rfl

lemma nonRegressiveHorizon_trans {I : Type*} {x₁ x₂ x₃ : SystemState I} {f₁ f₂ f₃ : I → ℕ}
    (h₁₂ : NonRegressiveHorizon x₁ f₁ x₂ f₂) (h₂₃ : NonRegressiveHorizon x₂ f₂ x₃ f₃) :
    NonRegressiveHorizon x₁ f₁ x₃ f₃ := fun i ↦ (h₁₂ i).trans (h₂₃ i)

/-! ### MILP Variables, Constraints, and Objective -/

/-- Remaining travel time for train `i` starting from state `x` at relative stage `k`. -/
noncomputable def stageTravelTime {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) (k : ℕ)
    (hk : x.posIdx i + k < paths.len i) : ℝ :=
  if k = 0 then
    paths.travelTime i (paths.edgeAt i (x.posIdx i) (by omega)) * (1 - x.edgeFrac i)
  else
    paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk)

lemma stageTravelTime_zero {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I)
    (hk : x.posIdx i + 0 < paths.len i) :
    stageTravelTime paths x i 0 hk =
      paths.travelTime i (paths.edgeAt i (x.posIdx i) (by omega)) * (1 - x.edgeFrac i) := by
  simp [stageTravelTime]

lemma stageTravelTime_of_pos {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) {k : ℕ}
    (hk0 : 0 < k) (hk : x.posIdx i + k < paths.len i) :
    stageTravelTime paths x i k hk =
      paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk) := by
  simp [stageTravelTime, hk0.ne']

lemma stageTravelTime_of_edgeFrac_zero {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) (k : ℕ)
    (hfrac : x.edgeFrac i = 0) (hk : x.posIdx i + k < paths.len i) :
    stageTravelTime paths x i k hk =
      paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk) := by
  unfold stageTravelTime
  split_ifs with h0
  · subst h0
    simp [hfrac]
  · rfl

lemma stageTravelTime_shift_zero {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x x' : SystemState I} {f₁ : I → ℕ} (i : I) (r : ℕ)
    (hxpos : x'.posIdx i = x.posIdx i + f₁ i)
    (hfrac : f₁ i = 0 → x.edgeFrac i = 0) (hfrac' : x'.edgeFrac i = 0)
    (h1 : x'.posIdx i + r < paths.len i) (h2 : x.posIdx i + (f₁ i + r) < paths.len i) :
    stageTravelTime paths x' i r h1 = stageTravelTime paths x i (f₁ i + r) h2 := by
  rw [stageTravelTime_of_edgeFrac_zero paths x' i r hfrac' h1]
  have hedge : paths.edgeAt i (x'.posIdx i + r) h1 =
      paths.edgeAt i (x.posIdx i + (f₁ i + r)) h2 := by
    simp only [TrainPaths.edgeAt_def, hxpos, Nat.add_assoc]
  rw [hedge]
  by_cases hsum : f₁ i + r = 0
  · have hfi0 : f₁ i = 0 := by omega
    simp_rw [hsum]
    exact (stageTravelTime_of_edgeFrac_zero paths x i 0 (hfrac hfi0)
      (by simpa only [hsum] using h2)).symm
  · exact (stageTravelTime_of_pos paths x i (Nat.pos_of_ne_zero hsum) h2).symm

lemma stageTravelTime_pos {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {i : I} {k : ℕ} (hk : x.posIdx i + k < paths.len i) :
    0 < stageTravelTime paths x i k hk := by
  unfold stageTravelTime
  split_ifs with h0
  · have hpos := paths.travelTime_pos i (paths.edgeAt i (x.posIdx i) (by omega))
    have hfrac : x.edgeFrac i < 1 := by
      cases h : x.atNode i
      · exact (hx.onEdge_spec i h).2.2
      · rw [(hx.atNode_spec i h).1]; norm_num
    exact mul_pos hpos (sub_pos.mpr hfrac)
  · exact paths.travelTime_pos i (paths.edgeAt i (x.posIdx i + k) hk)

/-- Decision variables `(y, z^edge, z^node, z^slot)` of the traffic optimization MILP `\mathcal{P}`.
For binary variables we use `Bool` (`true` ↔ `1`, `false` ↔ `0`). -/
@[ext]
structure Schedule (I N E : Type*) where
  /-- Departure time `y_i[k]` of train `i` from relative stage `k`. -/
  y : I → ℕ → ℝ
  /-- `z^edge_{i,j,e}`: `true` (`1`) iff `i` transits edge `e` before `j`. -/
  zEdge : I → I → E → Bool
  /-- `z^node_{i,j,n}`: `true` (`1`) iff `i` transits node `n` before `j`. -/
  zNode : I → I → N → Bool
  /-- `z^slot_{i,n,l}`: `true` (`1`) iff `i` occupies slot `l` at node `n`. -/
  zSlot : I → N → ℕ → Bool

/-- Conversion from `Bool` to `{0, 1} ⊆ ℝ` for Big-`M` inequalities. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp]
lemma boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := rfl

/-- Objective function `\eqref{eq:obj_function}`: sum of final stage departure times
`\sum_{i \in I} y_i[f_i - 1]` (contributing `0` for trains with `f_i = 0`). -/
noncomputable def totalCompletionTime {I N E : Type*} [Fintype I] (f : I → ℕ)
    (sol : Schedule I N E) : ℝ :=
  ∑ i : I, if f i = 0 then 0 else sol.y i (f i - 1)

/-- Arrival time of train `i` at its horizon endpoint `n_i[f_i]` under schedule `sol`
(returning `0` if `f_i = 0`). -/
noncomputable def horizonArrivalTime {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ) (hf : IsHorizonFor paths x f)
    (sol : Schedule I N E) (i : I) : ℝ :=
  if h0 : f i = 0 then 0
  else
    have hlt : x.posIdx i + (f i - 1) < paths.len i := by
      have := (hf i).1; unfold remLen at this; omega
    sol.y i (f i - 1) + stageTravelTime paths x i (f i - 1) hlt

/-- Feasibility of schedule `sol` for the MILP `\mathcal{P}(x, f)` with Big-`M` constant `M`,
implementing sequentiality `\eqref{eq:sequentiality}`, initial conditions `\eqref{eq:init_for_y0}`,
edge conflicts `\eqref{eq:edge_conflicts}`–`\eqref{eq:init_for_xedge}`, and node/slot conflicts
`\eqref{eq:node_conflicts}`–`\eqref{eq:init_for_nodes}` (including symmetric initial priorities and
slot retention at horizon endpoints). -/
structure IsFeasibleSchedule {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f : I → ℕ) (M : ℝ) (sol : Schedule I N E) : Prop where
  /-- `f` is a valid horizon for `x`. -/
  horizon_valid : IsHorizonFor paths x f
  /-- Departure times are nonnegative (`y ≥ 0`). -/
  y_nonneg : ∀ i k, k < f i → 0 ≤ sol.y i k
  /-- Trains currently on an edge start their stage `0` at `t = 0` (`\eqref{eq:init_for_y0}`). -/
  init_y0 : ∀ i, x.atNode i = false → 0 < f i → sol.y i 0 = 0
  /-- Temporal sequentiality along each train's path (`\eqref{eq:sequentiality}`). -/
  sequentiality : ∀ i k (hk : k + 1 < f i),
    have hlt : x.posIdx i + k < paths.len i := by
      have := (horizon_valid i).1; unfold remLen at this; omega
    sol.y i k + stageTravelTime paths x i k hlt ≤ sol.y i (k + 1)
  /-- Disjunctive Big-`M` edge conflict constraints (`\eqref{eq:edge_conflicts}`). -/
  edge_conflicts : ∀ i j, i < j →
    ∀ ki (hki : ki < f i) kj (hkj : kj < f j) e,
      have hki' : x.posIdx i + ki < paths.len i := by
        have := (horizon_valid i).1; unfold remLen at this; omega
      have hkj' : x.posIdx j + kj < paths.len j := by
        have := (horizon_valid j).1; unfold remLen at this; omega
      paths.edgesConflict i (x.posIdx i + ki) hki' j (x.posIdx j + kj) hkj' e →
      sol.y j kj + stageTravelTime paths x j kj hkj' -
        M * boolToReal (sol.zEdge i j e) ≤ sol.y i ki ∧
      sol.y i ki + stageTravelTime paths x i ki hki' -
        M * (1 - boolToReal (sol.zEdge i j e)) ≤ sol.y j kj
  /-- Initial edge priority for trains currently on an edge (`\eqref{eq:init_for_xedge}`). -/
  init_edge_left : ∀ i j, i < j → x.atNode i = false → (hfi : 0 < f i) →
    ∀ kj (hkj : kj < f j) e,
      have hi' : x.posIdx i < paths.len i := by
        have := (horizon_valid i).1; unfold remLen at this; omega
      have hj' : x.posIdx j + kj < paths.len j := by
        have := (horizon_valid j).1; unfold remLen at this; omega
      paths.edgesConflict i (x.posIdx i) hi' j (x.posIdx j + kj) hj' e →
      sol.zEdge i j e = true
  /-- Symmetric initial edge priority when `j` is currently on an edge. -/
  init_edge_right : ∀ i j, i < j → x.atNode j = false → (hfj : 0 < f j) →
    ∀ ki (hki : ki < f i) e,
      have hi' : x.posIdx i + ki < paths.len i := by
        have := (horizon_valid i).1; unfold remLen at this; omega
      have hj' : x.posIdx j < paths.len j := by
        have := (horizon_valid j).1; unfold remLen at this; omega
      paths.edgesConflict i (x.posIdx i + ki) hi' j (x.posIdx j) hj' e →
      sol.zEdge i j e = false
  /-- Each train occupies a unique valid slot at every non-terminal node on its horizon
  (`\eqref{eq:node_conflict_ii}`). -/
  slot_unique : ∀ i k, k ≤ f i →
    let n := paths.nodeAt i (x.posIdx i + k)
    net.isTerminal n = false →
    ∃! l, l < net.slotCount n ∧ sol.zSlot i n l = true
  /-- Trains initially at a non-terminal node occupy their measured slot
  (`\eqref{eq:init_for_nodes}`). -/
  init_slot : ∀ i, x.atNode i = true →
    let n := x.currentNode paths i
    net.isTerminal n = false →
    sol.zSlot i n (x.slot i) = true
  /-- Initial node priority for `i ∈ I^node` (`\eqref{eq:init_for_nodes}`). -/
  init_node_left : ∀ i j, i < j → x.atNode i = true →
    let n := x.currentNode paths i
    net.isTerminal n = false →
    ∀ kj, 0 < kj → kj ≤ f j → paths.nodeAt j (x.posIdx j + kj) = n →
    sol.zNode i j n = true
  /-- Symmetric initial node priority for `j ∈ I^node`. -/
  init_node_right : ∀ i j, i < j → x.atNode j = true →
    let n := x.currentNode paths j
    net.isTerminal n = false →
    ∀ ki, 0 < ki → ki ≤ f i → paths.nodeAt i (x.posIdx i + ki) = n →
    sol.zNode i j n = false
  /-- Interior node Big-`M` conflicts (`\eqref{eq:node_conflicts}`). -/
  node_conflicts : ∀ i j, i < j →
    ∀ ki, 0 < ki → ki < f i → ∀ kj, 0 < kj → kj < f j →
    let n := paths.nodeAt i (x.posIdx i + ki)
    paths.nodeAt j (x.posIdx j + kj) = n → net.isTerminal n = false →
    ∀ l, l < net.slotCount n →
      sol.y i ki - M * (1 - boolToReal (sol.zNode i j n)) -
        M * (1 - boolToReal (sol.zSlot i n l)) -
        M * (1 - boolToReal (sol.zSlot j n l)) ≤ sol.y j (kj - 1) ∧
      sol.y j kj - M * boolToReal (sol.zNode i j n) -
        M * (1 - boolToReal (sol.zSlot i n l)) -
        M * (1 - boolToReal (sol.zSlot j n l)) ≤ sol.y i (ki - 1)
  /-- Entry conflict against a train starting at `n` (`k_i = 0`, `i ∈ I^node`). -/
  node_init_left : ∀ i j, i < j → x.atNode i = true →
    let n := x.currentNode paths i
    net.isTerminal n = false →
    ∀ kj, 0 < kj → kj < f j → paths.nodeAt j (x.posIdx j + kj) = n →
    ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
      (0 < f i ∧ sol.y i 0 ≤ sol.y j (kj - 1))
  /-- Symmetric entry conflict against a train starting at `n` (`k_j = 0`, `j ∈ I^node`). -/
  node_init_right : ∀ i j, i < j → x.atNode j = true →
    let n := x.currentNode paths j
    net.isTerminal n = false →
    ∀ ki, 0 < ki → ki < f i → paths.nodeAt i (x.posIdx i + ki) = n →
    ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
      (0 < f j ∧ sol.y j 0 ≤ sol.y i (ki - 1))
  /-- Horizon-terminal slot retention when train `i` ends its horizon at `n` (`k_i = f_i`) and
  train `j` passes through `n` (`k_j < f_j`): if they share a slot, `j` clears `n` before `i`
  begins entering `n`. -/
  node_term_left : ∀ i j, i < j → 0 < f i →
    let n := paths.nodeAt i (x.posIdx i + f i)
    net.isTerminal n = false →
    ∀ kj, kj < f j → paths.nodeAt j (x.posIdx j + kj) = n →
    ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
      sol.zNode i j n = false ∧ sol.y j kj ≤ sol.y i (f i - 1)
  /-- Symmetric horizon-terminal slot retention when train `j` ends its horizon at `n`. -/
  node_term_right : ∀ i j, i < j → 0 < f j →
    let n := paths.nodeAt j (x.posIdx j + f j)
    net.isTerminal n = false →
    ∀ ki, ki < f i → paths.nodeAt i (x.posIdx i + ki) = n →
    ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
      sol.zNode i j n = true ∧ sol.y i ki ≤ sol.y j (f j - 1)
  /-- Two trains ending their horizons at the same non-terminal node cannot share a slot. -/
  node_term_both : ∀ i j, i < j →
    let n := paths.nodeAt i (x.posIdx i + f i)
    paths.nodeAt j (x.posIdx j + f j) = n → net.isTerminal n = false →
    ∀ l, l < net.slotCount n → ¬ (sol.zSlot i n l = true ∧ sol.zSlot j n l = true)

/-- Existence of a feasible schedule for `\mathcal{P}(x, f)` for sufficiently large Big-`M`. -/
def IsFeasible {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ) : Prop :=
  ∃ M : ℝ, ∃ sol : Schedule I N E, IsFeasibleSchedule paths x f M sol

/-- State `x` is not deadlocked iff the full-horizon model `\mathcal{P}(x, F)` is feasible. -/
def IsNotDeadlocked {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) : Prop :=
  IsFeasible paths x (remLen paths x)

/-! ### Basic API Lemmas -/

section BasicAPI

variable {I N E : Type*} {net : RailwayNetwork N E} {paths : TrainPaths I N E net}

/-- Equivalence between `∃! l, l < S ∧ b l = true` and `Finset.sum = 1`. -/
lemma slot_existsUnique_iff_sum_eq_one {S : ℕ} (b : ℕ → Bool) :
    (∃! l, l < S ∧ b l = true) ↔
      (∑ l ∈ Finset.range S, boolToReal (b l)) = 1 := by
  classical
  have hsum : ∑ l ∈ Finset.range S, boolToReal (b l) =
      ((Finset.filter (fun l ↦ b l = true) (Finset.range S)).card : ℝ) := by
    induction S with
    | zero => simp
    | succ S ih =>
      rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hb : b S = true <;> simp [hb]
  rw [hsum]
  constructor
  · rintro ⟨l, ⟨hlS, hbl⟩, huniq⟩
    have hcard : (Finset.filter (fun l ↦ b l = true) (Finset.range S)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨l, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun l' hl' ↦ ?_⟩⟩
      · simp [hlS, hbl]
      · simp only [Finset.mem_filter, Finset.mem_range] at hl'
        exact huniq l' hl'
    simp [hcard]
  · intro hcardR
    have hcard : (Finset.filter (fun l ↦ b l = true) (Finset.range S)).card = 1 := by
      exact_mod_cast hcardR
    rcases Finset.card_eq_one.mp hcard with ⟨l, hl⟩
    refine ⟨l, ?_, ?_⟩
    · have hm : l ∈ Finset.filter (fun l ↦ b l = true) (Finset.range S) := by
        rw [hl]; exact Finset.mem_singleton_self l
      simpa using hm
    · intro l' ⟨hl'S, hbl'⟩
      have hm : l' ∈ Finset.filter (fun l ↦ b l = true) (Finset.range S) := by
        simp [hl'S, hbl']
      rw [hl, Finset.mem_singleton] at hm
      exact hm

/-- Increasing Big-`M` preserves schedule feasibility (when `M₁ ≤ M₂`). -/
lemma IsFeasibleSchedule.mono_M [LT I] {x : SystemState I} {f : I → ℕ}
    {M₁ M₂ : ℝ} {sol : Schedule I N E} (hM : M₁ ≤ M₂)
    (hsol : IsFeasibleSchedule paths x f M₁ sol) :
    IsFeasibleSchedule paths x f M₂ sol where
  horizon_valid := hsol.horizon_valid
  y_nonneg := hsol.y_nonneg
  init_y0 := hsol.init_y0
  sequentiality := hsol.sequentiality
  edge_conflicts i j hij ki hki kj hkj e hc := by
    obtain ⟨h1, h2⟩ := hsol.edge_conflicts i j hij ki hki kj hkj e hc
    cases hz : sol.zEdge i j e
    · simp only [hz, boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero,
        sub_zero, mul_one] at h1 h2 ⊢
      exact ⟨h1, by linarith⟩
    · simp only [hz, boolToReal, ↓reduceIte, mul_one, sub_self, mul_zero,
        sub_zero] at h1 h2 ⊢
      exact ⟨by linarith, h2⟩
  init_edge_left := hsol.init_edge_left
  init_edge_right := hsol.init_edge_right
  slot_unique := hsol.slot_unique
  init_slot := hsol.init_slot
  init_node_left := hsol.init_node_left
  init_node_right := hsol.init_node_right
  node_conflicts i j hij ki hki_pos hki kj hkj_pos hkj hn hterm l hl := by
    obtain ⟨h1, h2⟩ := hsol.node_conflicts i j hij ki hki_pos hki kj hkj_pos hkj hn hterm l hl
    have hcoeff1 : 0 ≤ 1 - boolToReal (sol.zNode i j (paths.nodeAt i (x.posIdx i + ki))) +
        (1 - boolToReal (sol.zSlot i (paths.nodeAt i (x.posIdx i + ki)) l)) +
        (1 - boolToReal (sol.zSlot j (paths.nodeAt i (x.posIdx i + ki)) l)) := by
      simp only [boolToReal]; split_ifs <;> norm_num
    have hcoeff2 : 0 ≤ boolToReal (sol.zNode i j (paths.nodeAt i (x.posIdx i + ki))) +
        (1 - boolToReal (sol.zSlot i (paths.nodeAt i (x.posIdx i + ki)) l)) +
        (1 - boolToReal (sol.zSlot j (paths.nodeAt i (x.posIdx i + ki)) l)) := by
      simp only [boolToReal]; split_ifs <;> norm_num
    constructor
    · nlinarith
    · nlinarith
  node_init_left := hsol.node_init_left
  node_init_right := hsol.node_init_right
  node_term_left := hsol.node_term_left
  node_term_right := hsol.node_term_right
  node_term_both := hsol.node_term_both

/-- If `sol` satisfies all Big-`M`-free timing and binary constraints and `M` bounds all active
stage departure and arrival times, then `IsFeasibleSchedule` holds at `M`. -/
lemma isFeasibleSchedule_of_bigM_bound [LT I] {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E}
    (hvalid : IsHorizonFor paths x f)
    (hy0 : ∀ i k, k < f i → 0 ≤ sol.y i k)
    (hinit_y : ∀ i, x.atNode i = false → 0 < f i → sol.y i 0 = 0)
    (hseq : ∀ i k (hk : k + 1 < f i),
      have hlt : x.posIdx i + k < paths.len i := by
        have := (hvalid i).1; unfold remLen at this; omega
      sol.y i k + stageTravelTime paths x i k hlt ≤ sol.y i (k + 1))
    (hM_edge : ∀ i j, i < j → ∀ ki (hki : ki < f i) kj (hkj : kj < f j) e,
      have hki' : x.posIdx i + ki < paths.len i := by
        have := (hvalid i).1; unfold remLen at this; omega
      have hkj' : x.posIdx j + kj < paths.len j := by
        have := (hvalid j).1; unfold remLen at this; omega
      paths.edgesConflict i (x.posIdx i + ki) hki' j (x.posIdx j + kj) hkj' e →
      (sol.zEdge i j e = true → sol.y i ki + stageTravelTime paths x i ki hki' ≤ sol.y j kj) ∧
      (sol.zEdge i j e = false → sol.y j kj + stageTravelTime paths x j kj hkj' ≤ sol.y i ki) ∧
      sol.y j kj + stageTravelTime paths x j kj hkj' ≤ M ∧
      sol.y i ki + stageTravelTime paths x i ki hki' ≤ M)
    (hinit_el : ∀ i j, i < j → x.atNode i = false → (hfi : 0 < f i) →
      ∀ kj (hkj : kj < f j) e,
        have hi' : x.posIdx i < paths.len i := by
          have := (hvalid i).1; unfold remLen at this; omega
        have hj' : x.posIdx j + kj < paths.len j := by
          have := (hvalid j).1; unfold remLen at this; omega
        paths.edgesConflict i (x.posIdx i) hi' j (x.posIdx j + kj) hj' e →
        sol.zEdge i j e = true)
    (hinit_er : ∀ i j, i < j → x.atNode j = false → (hfj : 0 < f j) →
      ∀ ki (hki : ki < f i) e,
        have hi' : x.posIdx i + ki < paths.len i := by
          have := (hvalid i).1; unfold remLen at this; omega
        have hj' : x.posIdx j < paths.len j := by
          have := (hvalid j).1; unfold remLen at this; omega
        paths.edgesConflict i (x.posIdx i + ki) hi' j (x.posIdx j) hj' e →
        sol.zEdge i j e = false)
    (hslot : ∀ i k, k ≤ f i →
      let n := paths.nodeAt i (x.posIdx i + k)
      net.isTerminal n = false →
      ∃! l, l < net.slotCount n ∧ sol.zSlot i n l = true)
    (hinit_slot : ∀ i, x.atNode i = true →
      let n := x.currentNode paths i
      net.isTerminal n = false → sol.zSlot i n (x.slot i) = true)
    (hinit_nl : ∀ i j, i < j → x.atNode i = true →
      let n := x.currentNode paths i
      net.isTerminal n = false →
      ∀ kj, 0 < kj → kj ≤ f j → paths.nodeAt j (x.posIdx j + kj) = n →
      sol.zNode i j n = true)
    (hinit_nr : ∀ i j, i < j → x.atNode j = true →
      let n := x.currentNode paths j
      net.isTerminal n = false →
      ∀ ki, 0 < ki → ki ≤ f i → paths.nodeAt i (x.posIdx i + ki) = n →
      sol.zNode i j n = false)
    (hnode : ∀ i j, i < j →
      ∀ ki, 0 < ki → ki < f i → ∀ kj, 0 < kj → kj < f j →
      let n := paths.nodeAt i (x.posIdx i + ki)
      paths.nodeAt j (x.posIdx j + kj) = n → net.isTerminal n = false →
      ∀ l, l < net.slotCount n →
        (sol.zSlot i n l = true → sol.zSlot j n l = true →
          (sol.zNode i j n = true → sol.y i ki ≤ sol.y j (kj - 1)) ∧
          (sol.zNode i j n = false → sol.y j kj ≤ sol.y i (ki - 1))) ∧
        sol.y i ki ≤ M ∧ sol.y j kj ≤ M)
    (hM_nonneg : 0 ≤ M)
    (hnil : ∀ i j, i < j → x.atNode i = true →
      let n := x.currentNode paths i
      net.isTerminal n = false →
      ∀ kj, 0 < kj → kj < f j → paths.nodeAt j (x.posIdx j + kj) = n →
      ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
        0 < f i ∧ sol.y i 0 ≤ sol.y j (kj - 1))
    (hnir : ∀ i j, i < j → x.atNode j = true →
      let n := x.currentNode paths j
      net.isTerminal n = false →
      ∀ ki, 0 < ki → ki < f i → paths.nodeAt i (x.posIdx i + ki) = n →
      ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
        0 < f j ∧ sol.y j 0 ≤ sol.y i (ki - 1))
    (hntl : ∀ i j, i < j → 0 < f i →
      let n := paths.nodeAt i (x.posIdx i + f i)
      net.isTerminal n = false →
      ∀ kj, kj < f j → paths.nodeAt j (x.posIdx j + kj) = n →
      ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
        sol.zNode i j n = false ∧ sol.y j kj ≤ sol.y i (f i - 1))
    (hntr : ∀ i j, i < j → 0 < f j →
      let n := paths.nodeAt j (x.posIdx j + f j)
      net.isTerminal n = false →
      ∀ ki, ki < f i → paths.nodeAt i (x.posIdx i + ki) = n →
      ∀ l, l < net.slotCount n → sol.zSlot i n l = true → sol.zSlot j n l = true →
        sol.zNode i j n = true ∧ sol.y i ki ≤ sol.y j (f j - 1))
    (hntb : ∀ i j, i < j →
      let n := paths.nodeAt i (x.posIdx i + f i)
      paths.nodeAt j (x.posIdx j + f j) = n → net.isTerminal n = false →
      ∀ l, l < net.slotCount n → ¬ (sol.zSlot i n l = true ∧ sol.zSlot j n l = true)) :
    IsFeasibleSchedule paths x f M sol where
  horizon_valid := hvalid
  y_nonneg := hy0
  init_y0 := hinit_y
  sequentiality := hseq
  edge_conflicts i j hij ki hki kj hkj e hc := by
    obtain ⟨ht, hf, hMj, hMi⟩ := hM_edge i j hij ki hki kj hkj e hc
    have h0i := hy0 i ki hki
    have h0j := hy0 j kj hkj
    cases hz : sol.zEdge i j e
    · simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, mul_one]
      exact ⟨hf hz, by linarith⟩
    · simp only [boolToReal, ↓reduceIte, mul_one, sub_self, mul_zero, sub_zero]
      exact ⟨by linarith, ht hz⟩
  init_edge_left := hinit_el
  init_edge_right := hinit_er
  slot_unique := hslot
  init_slot := hinit_slot
  init_node_left := hinit_nl
  init_node_right := hinit_nr
  node_conflicts i j hij ki hki_pos hki kj hkj_pos hkj hn hterm l hl := by
    obtain ⟨hactive, hMi, hMj⟩ := hnode i j hij ki hki_pos hki kj hkj_pos hkj hn hterm l hl
    have h0i := hy0 i (ki - 1) (by omega)
    have h0j := hy0 j (kj - 1) (by omega)
    set n := paths.nodeAt i (x.posIdx i + ki)
    by_cases hzi : sol.zSlot i n l = true <;> by_cases hzj : sol.zSlot j n l = true
    · obtain ⟨ht, hf⟩ := hactive hzi hzj
      by_cases hzn : sol.zNode i j n = true
      · simp only [hzi, hzj, hzn, boolToReal, ↓reduceIte, sub_self, mul_zero, sub_zero, mul_one]
        exact ⟨ht hzn, by linarith⟩
      · have hznf : sol.zNode i j n = false := Bool.eq_false_iff.mpr hzn
        simp only [hzi, hzj, hznf, boolToReal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one,
          mul_zero, sub_self]
        exact ⟨by linarith, hf hznf⟩
    · have hzj' : sol.zSlot j n l = false := Bool.eq_false_iff.mpr hzj
      have hge1 : 1 ≤ (if sol.zNode i j n = true then (1 : ℝ) else 0) +
          (1 - (if sol.zSlot i n l = true then 1 else 0)) + 1 := by
        split_ifs <;> norm_num
      have hge2 : 1 ≤ 1 - (if sol.zNode i j n = true then (1 : ℝ) else 0) +
          (1 - (if sol.zSlot i n l = true then 1 else 0)) + 1 := by
        split_ifs <;> norm_num
      simp only [hzj', boolToReal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
      constructor <;> nlinarith
    · have hzi' : sol.zSlot i n l = false := Bool.eq_false_iff.mpr hzi
      have hge1 : 1 ≤ 1 - (if sol.zNode i j n = true then (1 : ℝ) else 0) + 1 +
          (1 - (if sol.zSlot j n l = true then 1 else 0)) := by
        split_ifs <;> norm_num
      have hge2 : 1 ≤ (if sol.zNode i j n = true then (1 : ℝ) else 0) + 1 +
          (1 - (if sol.zSlot j n l = true then 1 else 0)) := by
        split_ifs <;> norm_num
      simp only [hzi', boolToReal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
      constructor <;> nlinarith
    · have hzi' : sol.zSlot i n l = false := Bool.eq_false_iff.mpr hzi
      have hzj' : sol.zSlot j n l = false := Bool.eq_false_iff.mpr hzj
      simp only [hzi', hzj', boolToReal, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
      cases sol.zNode i j n <;> simp <;> constructor <;> linarith
  node_init_left := hnil
  node_init_right := hnir
  node_term_left := hntl
  node_term_right := hntr
  node_term_both := hntb

end BasicAPI

end Papers.arxiv_2105_03924
