module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Yashina, A. G. Tatashev, M. J.
   Fomina, "Discrete two-contour system with co-directional movement", arXiv:2104.09544,
   https://arxiv.org/abs/2104.09544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System with Co-Directional Movement: Definitions and Basic Properties

This module defines the discrete dynamical system of Yashina, Tatashev, and Fomina
(`arXiv:2104.09544`, Sections 2–3): two closed contours of `n` cells (`ZMod n`) sharing two
nodes—node 1 between cells `n - 1` and `0`, and node 2 between cells `d - 1` and `d` (`0 < d`,
`2 * d ≤ n`)—with co-directional clusters of `l₁` and `l₂` adjacent particles (`0 < l₁ ≤ l₂ < n`).

## Main declarations

- `Papers.«arxiv-2104.09544».State`: State space `ZMod n × ZMod n` of leading particle cells.
- `Papers.«arxiv-2104.09544».ValidParams`: Parameter constraints `0 < d`, `2 * d ≤ n`, `0 < l₁`,
  `l₁ ≤ l₂`, `l₂ < n`.
- `Papers.«arxiv-2104.09544».atNode1`, `Papers.«arxiv-2104.09544».atNode2`: Leading-cell predicates
  for being immediately before node 1 or node 2.
- `Papers.«arxiv-2104.09544».occupiesNode1`, `Papers.«arxiv-2104.09544».occupiesNode2`: Node
  occupation predicates (the node lies strictly between two adjacent particles of the cluster).
- `Papers.«arxiv-2104.09544».IsAdmissible`: Admissibility predicate (no node is occupied by both
  clusters simultaneously).
- `Papers.«arxiv-2104.09544».delayed1`, `Papers.«arxiv-2104.09544».delayed2`: Conflict delay
  predicates at nodes 1 and 2 (with priority for cluster 1 on simultaneous arrival).
- `Papers.«arxiv-2104.09544».step`, `Papers.«arxiv-2104.09544».traj`: One-step deterministic
  transition map and discrete trajectory `x(t)`.
- `Papers.«arxiv-2104.09544».dist1`, `Papers.«arxiv-2104.09544».dist2`: Cumulative distance
  traveled by each cluster over `[0, t)`.
- `Papers.«arxiv-2104.09544».IsLimitCycle`, `Papers.«arxiv-2104.09544».ResultsInFreeMovement`,
  `Papers.«arxiv-2104.09544».ResultsInCollapse`, `Papers.«arxiv-2104.09544».IsCollapseState`:
  Dynamical regime predicates.
- `Papers.«arxiv-2104.09544».isAdmissible_step`, `Papers.«arxiv-2104.09544».isAdmissible_traj`:
  Invariance of admissibility under the system dynamics.

## Source correspondence

- Section 2 (`archiv-2-CM.tex:50-69`): system geometry, node locations, conflict resolution,
  state vector `x(t) = (x₁(t), x₂(t))`, admissibility, and parameter ordering `l₁ ≤ l₂`.
- Section 3 (`archiv-2-CM.tex:70-84`): limit cycles, cumulative distance `H_i(t)`, free
  movement, and collapse.

## Formalization notes

None in the definitions; parameter-boundary notes for Lemma 3, Theorem 2, and Theorem 3 are
documented under `## Formalization Notes` in `Papers/arxiv-2104.09544/README.md`.
-/

namespace Papers.arxiv_2104_09544

public section

/-- State of the two-contour system: `(x₁, x₂)` where `xᵢ ∈ ZMod n` is the cell index of the
leading particle of cluster `i`. -/
abbrev State (n : ℕ) := ZMod n × ZMod n

/-- Parameter assumptions of the two-contour system: `n` cells per contour, node 2 at `d` with
`0 < d` and `2 * d ≤ n` (distinct nodes, `d ≤ n / 2`), and cluster lengths `0 < l₁ ≤ l₂ < n`. -/
structure ValidParams (n d l₁ l₂ : ℕ) : Prop where
  /-- Distance `d` from node 1 to node 2 is positive. -/
  d_pos : 0 < d
  /-- Node 2 lies in the first half of the contour (`d ≤ n / 2`). -/
  two_d_le : 2 * d ≤ n
  /-- Cluster 1 is non-empty. -/
  l₁_pos : 0 < l₁
  /-- Ordering `l₁ ≤ l₂` assumed without loss of generality. -/
  l₁_le_l₂ : l₁ ≤ l₂
  /-- Cluster 2 has fewer particles than the total number of cells `n`. -/
  l₂_lt_n : l₂ < n

lemma ValidParams.n_pos {n d l₁ l₂ : ℕ} (h : ValidParams n d l₁ l₂) : 0 < n := by
  have := h.d_pos
  have := h.two_d_le
  omega

lemma ValidParams.two_le_n {n d l₁ l₂ : ℕ} (h : ValidParams n d l₁ l₂) : 2 ≤ n := by
  have := h.d_pos
  have := h.two_d_le
  omega

lemma ValidParams.d_lt_n {n d l₁ l₂ : ℕ} (h : ValidParams n d l₁ l₂) : d < n := by
  have := h.d_pos
  have := h.two_d_le
  omega

lemma ValidParams.d_le_n_sub_d {n d l₁ l₂ : ℕ} (h : ValidParams n d l₁ l₂) : d ≤ n - d := by
  have := h.two_d_le
  omega

/-- A cluster with leading cell `x` is at node 1 (between `n - 1` and `0`) iff `x = -1`. -/
def atNode1 {n : ℕ} (x : ZMod n) : Prop :=
  x = -1

@[simp]
lemma atNode1_iff {n : ℕ} (x : ZMod n) : atNode1 x ↔ x = -1 :=
  Iff.rfl

/-- Decidability of `atNode1`. -/
instance instDecidableAtNode1 {n : ℕ} (x : ZMod n) : Decidable (atNode1 x) :=
  decidable_of_iff' _ (atNode1_iff x)

/-- A cluster with leading cell `x` is at node 2 (between `d - 1` and `d`) iff `x = d - 1`. -/
def atNode2 {n : ℕ} (d : ℕ) (x : ZMod n) : Prop :=
  x = (d : ZMod n) - 1

@[simp]
lemma atNode2_iff {n : ℕ} (d : ℕ) (x : ZMod n) : atNode2 d x ↔ x = (d : ZMod n) - 1 :=
  Iff.rfl

/-- Decidability of `atNode2`. -/
instance instDecidableAtNode2 {n : ℕ} (d : ℕ) (x : ZMod n) : Decidable (atNode2 d x) :=
  decidable_of_iff' _ (atNode2_iff d x)

/-- A cluster of length `l` with leading cell `x` occupies node 1 (node 1 lies strictly between
two particles of the cluster) iff `x.val + 1 < l`. -/
def occupiesNode1 {n : ℕ} (l : ℕ) (x : ZMod n) : Prop :=
  x.val + 1 < l

@[simp]
lemma occupiesNode1_iff {n : ℕ} (l : ℕ) (x : ZMod n) : occupiesNode1 l x ↔ x.val + 1 < l :=
  Iff.rfl

/-- Decidability of `occupiesNode1`. -/
instance instDecidableOccupiesNode1 {n : ℕ} (l : ℕ) (x : ZMod n) : Decidable (occupiesNode1 l x) :=
  decidable_of_iff' _ (occupiesNode1_iff l x)

/-- A cluster of length `l` with leading cell `x` occupies node 2 (node 2 lies strictly between
two particles of the cluster) iff `(x - d).val + 1 < l`. -/
def occupiesNode2 {n : ℕ} (d l : ℕ) (x : ZMod n) : Prop :=
  (x - (d : ZMod n)).val + 1 < l

@[simp]
lemma occupiesNode2_iff {n : ℕ} (d l : ℕ) (x : ZMod n) :
    occupiesNode2 d l x ↔ (x - (d : ZMod n)).val + 1 < l :=
  Iff.rfl

/-- Decidability of `occupiesNode2`. -/
instance instDecidableOccupiesNode2 {n : ℕ} (d l : ℕ) (x : ZMod n) :
    Decidable (occupiesNode2 d l x) :=
  decidable_of_iff' _ (occupiesNode2_iff d l x)

/-- A system state `(x₁, x₂)` is admissible iff neither node 1 nor node 2 is occupied by both
clusters simultaneously. -/
def IsAdmissible {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) : Prop :=
  ¬(occupiesNode1 l₁ x.1 ∧ occupiesNode1 l₂ x.2) ∧
    ¬(occupiesNode2 d l₁ x.1 ∧ occupiesNode2 d l₂ x.2)

@[simp]
lemma isAdmissible_iff {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) :
    IsAdmissible d l₁ l₂ x ↔
      ¬(occupiesNode1 l₁ x.1 ∧ occupiesNode1 l₂ x.2) ∧
        ¬(occupiesNode2 d l₁ x.1 ∧ occupiesNode2 d l₂ x.2) :=
  Iff.rfl

/-- Decidability of `IsAdmissible`. -/
instance instDecidableIsAdmissible {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) :
    Decidable (IsAdmissible d l₁ l₂ x) :=
  decidable_of_iff' _ (isAdmissible_iff d l₁ l₂ x)

/-- Cluster 1 is delayed at the current step iff it is at node 1 while cluster 2 occupies node 1,
or it is at node 2 while cluster 2 occupies node 2. -/
def delayed1 {n : ℕ} (d l₂ : ℕ) (x : State n) : Prop :=
  (atNode1 x.1 ∧ occupiesNode1 l₂ x.2) ∨ (atNode2 d x.1 ∧ occupiesNode2 d l₂ x.2)

@[simp]
lemma delayed1_iff {n : ℕ} (d l₂ : ℕ) (x : State n) :
    delayed1 d l₂ x ↔
      (atNode1 x.1 ∧ occupiesNode1 l₂ x.2) ∨ (atNode2 d x.1 ∧ occupiesNode2 d l₂ x.2) :=
  Iff.rfl

/-- Decidability of `delayed1`. -/
instance instDecidableDelayed1 {n : ℕ} (d l₂ : ℕ) (x : State n) :
    Decidable (delayed1 d l₂ x) :=
  decidable_of_iff' _ (delayed1_iff d l₂ x)

/-- Cluster 2 is delayed at the current step iff it is at node 1 while cluster 1 occupies or is at
node 1, or it is at node 2 while cluster 1 occupies or is at node 2. -/
def delayed2 {n : ℕ} (d l₁ : ℕ) (x : State n) : Prop :=
  (atNode1 x.2 ∧ (occupiesNode1 l₁ x.1 ∨ atNode1 x.1)) ∨
    (atNode2 d x.2 ∧ (occupiesNode2 d l₁ x.1 ∨ atNode2 d x.1))

@[simp]
lemma delayed2_iff {n : ℕ} (d l₁ : ℕ) (x : State n) :
    delayed2 d l₁ x ↔
      (atNode1 x.2 ∧ (occupiesNode1 l₁ x.1 ∨ atNode1 x.1)) ∨
        (atNode2 d x.2 ∧ (occupiesNode2 d l₁ x.1 ∨ atNode2 d x.1)) :=
  Iff.rfl

/-- Decidability of `delayed2`. -/
instance instDecidableDelayed2 {n : ℕ} (d l₁ : ℕ) (x : State n) :
    Decidable (delayed2 d l₁ x) :=
  decidable_of_iff' _ (delayed2_iff d l₁ x)

/-- One-step deterministic transition map of the two-contour system. -/
def step {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) : State n :=
  (if delayed1 d l₂ x then x.1 else x.1 + 1, if delayed2 d l₁ x then x.2 else x.2 + 1)

/-- Trajectory `x(t)` of the system starting from initial state `x₀`. -/
def traj {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) : State n :=
  (step d l₁ l₂)^[t] x₀

/-- Cumulative distance `H₁(t)` traveled by cluster 1 over steps `0, 1, ..., t - 1`. -/
def dist1 {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if delayed1 d l₂ (traj d l₁ l₂ x₀ s) then 0 else 1

/-- Cumulative distance `H₂(t)` traveled by cluster 2 over steps `0, 1, ..., t - 1`. -/
def dist2 {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if delayed2 d l₁ (traj d l₁ l₂ x₀ s) then 0 else 1

/-- From moment `t₀`, the trajectory is periodic with positive period `T`. -/
def IsLimitCycle {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ T : ℕ) : Prop :=
  0 < T ∧ ∀ t ≥ t₀, traj d l₁ l₂ x₀ (t + T) = traj d l₁ l₂ x₀ t

/-- From moment `t₀`, both clusters advance at every step (state of free movement). -/
def InFreeMovementFrom {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ : ℕ) : Prop :=
  ∀ t ≥ t₀, ¬delayed1 d l₂ (traj d l₁ l₂ x₀ t) ∧ ¬delayed2 d l₁ (traj d l₁ l₂ x₀ t)

/-- The system eventually enters a state of free movement from `x₀`. -/
def ResultsInFreeMovement {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) : Prop :=
  ∃ t₀, InFreeMovementFrom d l₁ l₂ x₀ t₀

/-- From moment `t₀`, neither cluster ever moves again (state of collapse). -/
def InCollapseFrom {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ : ℕ) : Prop :=
  ∀ t ≥ t₀, delayed1 d l₂ (traj d l₁ l₂ x₀ t) ∧ delayed2 d l₁ (traj d l₁ l₂ x₀ t)

/-- The system eventually enters a state of collapse from `x₀`. -/
def ResultsInCollapse {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) : Prop :=
  ∃ t₀, InCollapseFrom d l₁ l₂ x₀ t₀

/-- An admissible state `x` is a collapse state if both clusters are delayed at `x`. -/
def IsCollapseState {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) : Prop :=
  IsAdmissible d l₁ l₂ x ∧ delayed1 d l₂ x ∧ delayed2 d l₁ x

@[simp]
lemma isLimitCycle_iff {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ T : ℕ) :
    IsLimitCycle d l₁ l₂ x₀ t₀ T ↔ 0 < T ∧ ∀ t ≥ t₀, traj d l₁ l₂ x₀ (t + T) = traj d l₁ l₂ x₀ t :=
  Iff.rfl

@[simp]
lemma inFreeMovementFrom_iff {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ : ℕ) :
    InFreeMovementFrom d l₁ l₂ x₀ t₀ ↔
      ∀ t ≥ t₀, ¬delayed1 d l₂ (traj d l₁ l₂ x₀ t) ∧ ¬delayed2 d l₁ (traj d l₁ l₂ x₀ t) :=
  Iff.rfl

@[simp]
lemma resultsInFreeMovement_iff {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) :
    ResultsInFreeMovement d l₁ l₂ x₀ ↔ ∃ t₀, InFreeMovementFrom d l₁ l₂ x₀ t₀ :=
  Iff.rfl

@[simp]
lemma inCollapseFrom_iff {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ : ℕ) :
    InCollapseFrom d l₁ l₂ x₀ t₀ ↔
      ∀ t ≥ t₀, delayed1 d l₂ (traj d l₁ l₂ x₀ t) ∧ delayed2 d l₁ (traj d l₁ l₂ x₀ t) :=
  Iff.rfl

@[simp]
lemma resultsInCollapse_iff {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) :
    ResultsInCollapse d l₁ l₂ x₀ ↔ ∃ t₀, InCollapseFrom d l₁ l₂ x₀ t₀ :=
  Iff.rfl

@[simp]
lemma isCollapseState_def_iff {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) :
    IsCollapseState d l₁ l₂ x ↔ IsAdmissible d l₁ l₂ x ∧ delayed1 d l₂ x ∧ delayed2 d l₁ x :=
  Iff.rfl

lemma step_def {n : ℕ} (d l₁ l₂ : ℕ) (x : State n) :
    step d l₁ l₂ x =
      (if delayed1 d l₂ x then x.1 else x.1 + 1, if delayed2 d l₁ x then x.2 else x.2 + 1) := by
  rfl

lemma step_fst_of_delayed1 {n : ℕ} {d l₁ l₂ : ℕ} {x : State n} (h : delayed1 d l₂ x) :
    (step d l₁ l₂ x).1 = x.1 := by
  simp only [step]
  split_ifs
  rfl

lemma step_fst_of_not_delayed1 {n : ℕ} {d l₁ l₂ : ℕ} {x : State n} (h : ¬delayed1 d l₂ x) :
    (step d l₁ l₂ x).1 = x.1 + 1 := by
  simp only [step]
  split_ifs
  rfl

lemma step_snd_of_delayed2 {n : ℕ} {d l₁ l₂ : ℕ} {x : State n} (h : delayed2 d l₁ x) :
    (step d l₁ l₂ x).2 = x.2 := by
  simp only [step]
  split_ifs
  rfl

lemma step_snd_of_not_delayed2 {n : ℕ} {d l₁ l₂ : ℕ} {x : State n} (h : ¬delayed2 d l₁ x) :
    (step d l₁ l₂ x).2 = x.2 + 1 := by
  simp only [step]
  split_ifs
  rfl

lemma traj_def {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    traj d l₁ l₂ x₀ t = (step d l₁ l₂)^[t] x₀ := by
  rfl

@[simp]
lemma traj_zero {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) : traj d l₁ l₂ x₀ 0 = x₀ :=
  Function.iterate_zero_apply (step d l₁ l₂) x₀

@[simp]
lemma traj_succ {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    traj d l₁ l₂ x₀ (t + 1) = step d l₁ l₂ (traj d l₁ l₂ x₀ t) :=
  Function.iterate_succ_apply' (step d l₁ l₂) t x₀

lemma traj_add {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (s t : ℕ) :
    traj d l₁ l₂ x₀ (s + t) = traj d l₁ l₂ (traj d l₁ l₂ x₀ s) t := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply (step d l₁ l₂) t s x₀

@[simp]
lemma dist1_zero {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) : dist1 d l₁ l₂ x₀ 0 = 0 := by
  simp only [dist1, Finset.range_zero, Finset.sum_empty]

@[simp]
lemma dist2_zero {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) : dist2 d l₁ l₂ x₀ 0 = 0 := by
  simp only [dist2, Finset.range_zero, Finset.sum_empty]

lemma dist1_succ {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    dist1 d l₁ l₂ x₀ (t + 1) =
      dist1 d l₁ l₂ x₀ t + if delayed1 d l₂ (traj d l₁ l₂ x₀ t) then 0 else 1 := by
  simp only [dist1, Finset.sum_range_succ]

lemma dist2_succ {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    dist2 d l₁ l₂ x₀ (t + 1) =
      dist2 d l₁ l₂ x₀ t + if delayed2 d l₁ (traj d l₁ l₂ x₀ t) then 0 else 1 := by
  simp only [dist2, Finset.sum_range_succ]

lemma dist1_add {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (s t : ℕ) :
    dist1 d l₁ l₂ x₀ (s + t) =
      dist1 d l₁ l₂ x₀ s + dist1 d l₁ l₂ (traj d l₁ l₂ x₀ s) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, dist1_succ, ih, dist1_succ, traj_add, Nat.add_assoc]

lemma dist2_add {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (s t : ℕ) :
    dist2 d l₁ l₂ x₀ (s + t) =
      dist2 d l₁ l₂ x₀ s + dist2 d l₁ l₂ (traj d l₁ l₂ x₀ s) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, dist2_succ, ih, dist2_succ, traj_add, Nat.add_assoc]

lemma dist1_mono {n : ℕ} {d l₁ l₂ : ℕ} {x₀ : State n} {s t : ℕ} (hst : s ≤ t) :
    dist1 d l₁ l₂ x₀ s ≤ dist1 d l₁ l₂ x₀ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [dist1_add]
  exact Nat.le_add_right _ _

lemma dist2_mono {n : ℕ} {d l₁ l₂ : ℕ} {x₀ : State n} {s t : ℕ} (hst : s ≤ t) :
    dist2 d l₁ l₂ x₀ s ≤ dist2 d l₁ l₂ x₀ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [dist2_add]
  exact Nat.le_add_right _ _

lemma traj_fst_eq_add_dist1 {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    (traj d l₁ l₂ x₀ t).1 = x₀.1 + (dist1 d l₁ l₂ x₀ t : ZMod n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [traj_succ, dist1_succ]
    split_ifs with h
    · rw [step_fst_of_delayed1 h, Nat.add_zero, ih]
    · rw [step_fst_of_not_delayed1 h, ih]
      push_cast
      ring

lemma traj_snd_eq_add_dist2 {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    (traj d l₁ l₂ x₀ t).2 = x₀.2 + (dist2 d l₁ l₂ x₀ t : ZMod n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [traj_succ, dist2_succ]
    split_ifs with h
    · rw [step_snd_of_delayed2 h, Nat.add_zero, ih]
    · rw [step_snd_of_not_delayed2 h, ih]
      push_cast
      ring

/-! ### Arithmetic on `ZMod n` for node predicates -/

lemma zmod_val_one {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma zmod_val_neg_one {n : ℕ} (hn : 2 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma zmod_val_add_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := by
  have hlt := ZMod.val_lt x
  have hcast : x + 1 = ((x.val + 1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  split_ifs with heq
  · rw [heq, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma zmod_eq_neg_one_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) :
    x = -1 ↔ x.val + 1 = n := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro rfl
    rw [zmod_val_neg_one hn]
    omega
  · intro h
    apply ZMod.val_injective
    rw [zmod_val_neg_one hn]
    omega

lemma zmod_val_add_one_lt_iff {n : ℕ} (hn : 2 ≤ n) {l : ℕ} (x : ZMod n) :
    (x + 1).val < l ↔ (0 < l ∧ x = -1) ∨ x.val + 1 < l := by
  have : NeZero n := ⟨by omega⟩
  rw [zmod_val_add_one, zmod_eq_neg_one_iff hn]
  split_ifs with heq <;> omega

lemma occupiesNode1_add_one_iff {n : ℕ} (hn : 2 ≤ n) (l : ℕ) (x : ZMod n) :
    occupiesNode1 l (x + 1) ↔
      (2 ≤ l ∧ atNode1 x) ∨ (occupiesNode1 l x ∧ x.val + 2 < l) := by
  have : NeZero n := ⟨by omega⟩
  simp only [occupiesNode1_iff, atNode1_iff, zmod_eq_neg_one_iff hn, zmod_val_add_one]
  split_ifs with heq <;> omega

lemma occupiesNode2_add_one_iff {n : ℕ} (hn : 2 ≤ n) (d l : ℕ) (x : ZMod n) :
    occupiesNode2 d l (x + 1) ↔
      (2 ≤ l ∧ atNode2 d x) ∨ (occupiesNode2 d l x ∧ (x - (d : ZMod n)).val + 2 < l) := by
  have hsub : x + 1 - (d : ZMod n) = (x - (d : ZMod n)) + 1 := by ring
  simp only [occupiesNode2_iff, atNode2_iff, hsub]
  have h1 := occupiesNode1_add_one_iff hn l (x - (d : ZMod n))
  simp only [occupiesNode1_iff, atNode1_iff] at h1
  rw [h1]
  constructor
  · rintro (⟨h2, heq⟩ | hrest)
    · left
      refine ⟨h2, ?_⟩
      exact (sub_eq_iff_eq_add'.mp heq).trans (by ring)
    · exact Or.inr hrest
  · rintro (⟨h2, heq⟩ | hrest)
    · left
      refine ⟨h2, ?_⟩
      rw [heq]
      ring
    · exact Or.inr hrest

lemma not_atNode1_and_atNode2 {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd1 : 0 < d) (hd2 : d < n)
    (x : ZMod n) : ¬(atNode1 x ∧ atNode2 d x) := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨h1, h2⟩
  rw [atNode1_iff] at h1
  rw [atNode2_iff] at h2
  have h3 : (d : ZMod n) = 0 := by
    calc
      (d : ZMod n) = ((d : ZMod n) - 1) + 1 := by ring
      _ = (-1) + 1 := by rw [← h2, ← h1]
      _ = 0 := by ring
  have hval := congrArg ZMod.val h3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd2, ZMod.val_zero] at hval
  omega

/-- Admissibility is invariant under `step`. -/
theorem isAdmissible_step {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) {x : State n}
    (hx : IsAdmissible d l₁ l₂ x) : IsAdmissible d l₁ l₂ (step d l₁ l₂ x) := by
  have hn := hp.two_le_n
  rcases hx with ⟨hadm1, hadm2⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨ho1, ho2⟩
    have ho1' : occupiesNode1 l₁ x.1 ∨ atNode1 x.1 := by
      by_cases hd1 : delayed1 d l₂ x
      · rw [step_fst_of_delayed1 hd1] at ho1
        exact Or.inl ho1
      · rw [step_fst_of_not_delayed1 hd1, occupiesNode1_add_one_iff hn] at ho1
        rcases ho1 with ⟨_, ha1⟩ | ⟨ho1'', _⟩
        · exact Or.inr ha1
        · exact Or.inl ho1''
    have ho2' : occupiesNode1 l₂ x.2 ∨ atNode1 x.2 := by
      by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact Or.inl ho2
      · rw [step_snd_of_not_delayed2 hd2, occupiesNode1_add_one_iff hn] at ho2
        rcases ho2 with ⟨_, ha2⟩ | ⟨ho2'', _⟩
        · exact Or.inr ha2
        · exact Or.inl ho2''
    rcases ho1' with h1 | h1 <;> rcases ho2' with h2 | h2
    · exact hadm1 ⟨h1, h2⟩
    · by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact hadm1 ⟨h1, ho2⟩
      · exact hd2 (Or.inl ⟨h2, Or.inl h1⟩)
    · by_cases hd1 : delayed1 d l₂ x
      · rw [step_fst_of_delayed1 hd1] at ho1
        exact hadm1 ⟨ho1, h2⟩
      · exact hd1 (Or.inl ⟨h1, h2⟩)
    · by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact hadm1 ⟨by
          by_cases hd1 : delayed1 d l₂ x
          · rw [step_fst_of_delayed1 hd1] at ho1
            exact ho1
          · exact False.elim (hd1 (Or.inl ⟨h1, ho2⟩)), ho2⟩
      · exact hd2 (Or.inl ⟨h2, Or.inr h1⟩)
  · rintro ⟨ho1, ho2⟩
    have ho1' : occupiesNode2 d l₁ x.1 ∨ atNode2 d x.1 := by
      by_cases hd1 : delayed1 d l₂ x
      · rw [step_fst_of_delayed1 hd1] at ho1
        exact Or.inl ho1
      · rw [step_fst_of_not_delayed1 hd1, occupiesNode2_add_one_iff hn d] at ho1
        rcases ho1 with ⟨_, ha1⟩ | ⟨ho1'', _⟩
        · exact Or.inr ha1
        · exact Or.inl ho1''
    have ho2' : occupiesNode2 d l₂ x.2 ∨ atNode2 d x.2 := by
      by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact Or.inl ho2
      · rw [step_snd_of_not_delayed2 hd2, occupiesNode2_add_one_iff hn d] at ho2
        rcases ho2 with ⟨_, ha2⟩ | ⟨ho2'', _⟩
        · exact Or.inr ha2
        · exact Or.inl ho2''
    rcases ho1' with h1 | h1 <;> rcases ho2' with h2 | h2
    · exact hadm2 ⟨h1, h2⟩
    · by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact hadm2 ⟨h1, ho2⟩
      · exact hd2 (Or.inr ⟨h2, Or.inl h1⟩)
    · by_cases hd1 : delayed1 d l₂ x
      · rw [step_fst_of_delayed1 hd1] at ho1
        exact hadm2 ⟨ho1, h2⟩
      · exact hd1 (Or.inr ⟨h1, h2⟩)
    · by_cases hd2 : delayed2 d l₁ x
      · rw [step_snd_of_delayed2 hd2] at ho2
        exact hadm2 ⟨by
          by_cases hd1 : delayed1 d l₂ x
          · rw [step_fst_of_delayed1 hd1] at ho1
            exact ho1
          · exact False.elim (hd1 (Or.inr ⟨h1, ho2⟩)), ho2⟩
      · exact hd2 (Or.inr ⟨h2, Or.inr h1⟩)

/-- Admissibility holds at all times `t` along any trajectory starting from an admissible state. -/
theorem isAdmissible_traj {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) {x₀ : State n}
    (hx₀ : IsAdmissible d l₁ l₂ x₀) (t : ℕ) : IsAdmissible d l₁ l₂ (traj d l₁ l₂ x₀ t) := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    rw [traj_succ]
    exact isAdmissible_step hp ih

/-- Cell index occupied by the `j`-th particle (`j = 0` is leading particle) of a cluster with
leading cell `x`. -/
@[expose] def clusterCell {n : ℕ} (x : ZMod n) (j : ℕ) : ZMod n :=
  x - (j : ZMod n)

@[simp]
lemma clusterCell_apply {n : ℕ} (x : ZMod n) (j : ℕ) : clusterCell x j = x - (j : ZMod n) :=
  rfl

/-- Geometric equivalence for node 1 (`archiv-2-CM.tex:54`): a cluster of `l < n` particles
occupies node 1 (between `n - 1` and `0`) iff two adjacent particles `j` and `j + 1` of the cluster
sit at `0` and `-1` respectively. -/
theorem occupiesNode1_iff_exists_adjacent {n l : ℕ} (hn : 0 < n) (hl : l < n) (x : ZMod n) :
    occupiesNode1 l x ↔
      ∃ j : ℕ, j + 1 < l ∧ clusterCell x j = 0 ∧ clusterCell x (j + 1) = -1 := by
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    rw [occupiesNode1_iff] at h
    refine ⟨x.val, h, ?_, ?_⟩
    · simp only [clusterCell_apply, ZMod.natCast_zmod_val, sub_self]
    · simp only [clusterCell_apply, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      ring
  · rintro ⟨j, hj, hj0, _⟩
    have hj_lt : j < n := by omega
    have hx : x = (j : ZMod n) := sub_eq_zero.mp hj0
    rw [occupiesNode1_iff, hx, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt]
    exact hj

/-- Geometric equivalence for node 2 (`archiv-2-CM.tex:54`): a cluster of `l < n` particles
occupies node 2 (between `d - 1` and `d`) iff two adjacent particles `j` and `j + 1` of the cluster
sit at `d` and `d - 1` respectively. -/
theorem occupiesNode2_iff_exists_adjacent {n d l : ℕ} (hn : 0 < n) (hl : l < n)
    (x : ZMod n) :
    occupiesNode2 d l x ↔
      ∃ j : ℕ, j + 1 < l ∧
        clusterCell x j = (d : ZMod n) ∧ clusterCell x (j + 1) = (d : ZMod n) - 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    rw [occupiesNode2_iff] at h
    refine ⟨(x - (d : ZMod n)).val, h, ?_, ?_⟩
    · simp only [clusterCell_apply, ZMod.natCast_zmod_val]
      ring
    · simp only [clusterCell_apply, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      ring
  · rintro ⟨j, hj, hjd, _⟩
    have hj_lt : j < n := by omega
    have hxd : x - (d : ZMod n) = (j : ZMod n) := by
      calc
        x - (d : ZMod n) = (x - (j : ZMod n)) - (d : ZMod n) + (j : ZMod n) := by ring
        _ = (d : ZMod n) - (d : ZMod n) + (j : ZMod n) := by
          rw [clusterCell_apply] at hjd
          rw [hjd]
        _ = (j : ZMod n) := by ring
    rw [occupiesNode2_iff, hxd, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt]
    exact hj

end

end Papers.arxiv_2104_09544
