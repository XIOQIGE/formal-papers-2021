module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales Ponce, "The Pony Express Communication Problem", arXiv:2105.03545,
   https://arxiv.org/abs/2105.03545. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fin.Basic
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The Pony Express Communication Problem: Core Model and Definitions

This module defines the mathematical model of Section 1.1 of *The Pony Express Communication
Problem* (`arXiv:2105.03545`, `main.tex:141-173`): mobile robots
with positive speeds on a finite line segment, continuous speed-bounded trajectories (`Schedule`),
inductive face-to-face message propagation (`HasMessage`), causal relay chains (`RelayChain`),
optimal delivery times for the Pony Express, Half-Broadcast, and Broadcast variants, and
face-to-face online algorithms.

## Main definitions

- `Robot`: a mobile robot with initial position `pos : ℝ` and positive speed `speed : ℝ`.
- `Schedule`: a family of `LipschitzWith` trajectories initialized at each robot's starting
  position.
- `HasMessage`: inductive face-to-face message acquisition from the origin `0` or another carrier.
- `RelayChain`: explicit finite causal handover chain equivalent to `HasMessage`.
- `optPonyExpress`, `optHalfBroadcast`, `optBroadcast`: infimal delivery times over valid schedules.
- `OnlinePonyExpressAlg`, `OnlineHalfBroadcastAlg`, `OnlineBroadcastAlg`: deterministic F2F online
  algorithms obeying causal solo-trajectory locality prior to first contact.

## Main results

- `hasMessage_iff_exists_relayChain`: exact equivalence between `HasMessage` and `RelayChain`.
- `optHalfBroadcast_reflect`, `optBroadcast_reflect`: reflection symmetry about the origin.
- `inv_maxSpeed_le_optBroadcast`, `optBroadcast_le_four_div_maxSpeed`: exact speed-scale bounds
  for Broadcast makespan.
-/

public section

namespace Papers.arxiv_2105_03545

/-- A mobile robot on the real line with initial position `pos` and strictly positive speed. -/
@[ext]
structure Robot where
  /-- Initial position of the robot at time `0`. -/
  pos : ℝ
  /-- Maximum movement speed of the robot. -/
  speed : ℝ
  /-- Every robot has strictly positive speed. -/
  speed_pos : 0 < speed

/-- The nonnegative real speed of a robot, suitable as a `LipschitzWith` constant. -/
@[expose] def Robot.nnSpeed (rb : Robot) : NNReal :=
  ⟨rb.speed, le_of_lt rb.speed_pos⟩

@[simp]
theorem Robot.coe_nnSpeed (rb : Robot) : (rb.nnSpeed : ℝ) = rb.speed := rfl

/-- Reflection of a robot across the origin `0`. -/
@[expose] def Robot.reflect (rb : Robot) : Robot where
  pos := -rb.pos
  speed := rb.speed
  speed_pos := rb.speed_pos

@[simp]
theorem Robot.reflect_pos (rb : Robot) : rb.reflect.pos = -rb.pos := rfl

@[simp]
theorem Robot.reflect_speed (rb : Robot) : rb.reflect.speed = rb.speed := rfl

@[simp]
theorem Robot.reflect_reflect (rb : Robot) : rb.reflect.reflect = rb := by
  ext <;> simp [Robot.reflect]

/-- All robots start in the Pony Express interval `[0, 1]`. -/
def OnUnitInterval {n : ℕ} (r : Fin n → Robot) : Prop :=
  ∀ i, (r i).pos ∈ Set.Icc (0 : ℝ) 1

theorem onUnitInterval_iff {n : ℕ} {r : Fin n → Robot} :
    OnUnitInterval r ↔ ∀ i, 0 ≤ (r i).pos ∧ (r i).pos ≤ 1 := Iff.rfl

theorem OnUnitInterval.nonneg {n : ℕ} {r : Fin n → Robot} (h : OnUnitInterval r) (i : Fin n) :
    0 ≤ (r i).pos := (h i).1

theorem OnUnitInterval.le_one {n : ℕ} {r : Fin n → Robot} (h : OnUnitInterval r) (i : Fin n) :
    (r i).pos ≤ 1 := (h i).2

/-- All robots start in the symmetric broadcast interval `[-1, 1]`. -/
def OnSymmInterval {n : ℕ} (r : Fin n → Robot) : Prop :=
  ∀ i, (r i).pos ∈ Set.Icc (-1 : ℝ) 1

theorem onSymmInterval_iff {n : ℕ} {r : Fin n → Robot} :
    OnSymmInterval r ↔ ∀ i, -1 ≤ (r i).pos ∧ (r i).pos ≤ 1 := Iff.rfl

theorem OnSymmInterval.neg_one_le {n : ℕ} {r : Fin n → Robot} (h : OnSymmInterval r) (i : Fin n) :
    -1 ≤ (r i).pos := (h i).1

theorem OnSymmInterval.le_one {n : ℕ} {r : Fin n → Robot} (h : OnSymmInterval r) (i : Fin n) :
    (r i).pos ≤ 1 := (h i).2

theorem OnSymmInterval.abs_le_one {n : ℕ} {r : Fin n → Robot} (h : OnSymmInterval r) (i : Fin n) :
    |(r i).pos| ≤ 1 := abs_le.mpr (h i)

/-- All robots have pairwise distinct initial positions. -/
def DistinctPos {n : ℕ} (r : Fin n → Robot) : Prop :=
  Function.Injective (fun i ↦ (r i).pos)

theorem distinctPos_iff {n : ℕ} {r : Fin n → Robot} :
    DistinctPos r ↔ Function.Injective (fun i ↦ (r i).pos) := Iff.rfl

/-- Reflect an entire robot configuration across the origin. -/
@[expose] def reflectRobots {n : ℕ} (r : Fin n → Robot) : Fin n → Robot :=
  fun i ↦ (r i).reflect

@[simp]
theorem reflectRobots_apply {n : ℕ} (r : Fin n → Robot) (i : Fin n) :
    reflectRobots r i = (r i).reflect := rfl

@[simp]
theorem reflectRobots_reflectRobots {n : ℕ} (r : Fin n → Robot) :
    reflectRobots (reflectRobots r) = r := by
  funext i
  exact (r i).reflect_reflect

theorem OnSymmInterval.reflect {n : ℕ} {r : Fin n → Robot} (h : OnSymmInterval r) :
    OnSymmInterval (reflectRobots r) := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  exact ⟨by simp [reflectRobots]; linarith, by simp [reflectRobots]; linarith⟩

theorem DistinctPos.reflect {n : ℕ} {r : Fin n → Robot} (h : DistinctPos r) :
    DistinctPos (reflectRobots r) := by
  intro i j hij
  apply h
  simp only [reflectRobots_apply, Robot.reflect_pos] at hij
  linarith

/-- Helper to construct `LipschitzWith` on `ℝ` from a direct absolute-value inequality. -/
theorem lipschitzWith_of_abs_sub_le {K : NNReal} {f : ℝ → ℝ}
    (h : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ (K : ℝ) * |t₁ - t₂|) :
    LipschitzWith K f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  simpa only [Real.dist_eq] using h t₁ t₂

/-- A valid continuous-time schedule for a system of `n` robots: each robot `i` follows a
`v(i)`-Lipschitz trajectory starting at its initial position `p(i)`. -/
@[ext]
structure Schedule {n : ℕ} (r : Fin n → Robot) where
  /-- Trajectory `traj i t` giving the position of robot `i` at time `t`. -/
  traj : Fin n → ℝ → ℝ
  /-- Each robot begins at its initial position at time `0`. -/
  init : ∀ i, traj i 0 = (r i).pos
  /-- Each robot moves at speed at most `(r i).speed`. -/
  speed_bound : ∀ i, LipschitzWith (r i).nnSpeed (traj i)

namespace Schedule

variable {n : ℕ} {r : Fin n → Robot}

/-- Continuity of each robot trajectory. -/
@[fun_prop]
theorem continuous_traj (s : Schedule r) (i : Fin n) : Continuous (s.traj i) :=
  (s.speed_bound i).continuous

/-- Absolute displacement bound for robot `i` between times `t₁` and `t₂`. -/
theorem abs_sub_le (s : Schedule r) (i : Fin n) (t₁ t₂ : ℝ) :
    |s.traj i t₁ - s.traj i t₂| ≤ (r i).speed * |t₁ - t₂| := by
  have h := (s.speed_bound i).dist_le_mul t₁ t₂
  simpa only [Real.dist_eq, Robot.coe_nnSpeed] using h

/-- Directed displacement bound for `t₁ ≤ t₂`. -/
theorem sub_le_mul (s : Schedule r) (i : Fin n) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    s.traj i t₂ - s.traj i t₁ ≤ (r i).speed * (t₂ - t₁) := by
  have habs := s.abs_sub_le i t₂ t₁
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at habs
  exact le_trans (le_abs_self _) habs

/-- Reverse directed displacement bound for `t₁ ≤ t₂`. -/
theorem sub_le_mul' (s : Schedule r) (i : Fin n) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    s.traj i t₁ - s.traj i t₂ ≤ (r i).speed * (t₂ - t₁) := by
  have habs := s.abs_sub_le i t₁ t₂
  rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)] at habs
  exact le_trans (le_abs_self _) habs

/-- Absolute displacement from initial position at time `t ≥ 0`. -/
theorem abs_sub_init_le (s : Schedule r) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    |s.traj i t - (r i).pos| ≤ (r i).speed * t := by
  have h := s.abs_sub_le i t 0
  rw [s.init i, sub_zero, abs_of_nonneg ht] at h
  exact h

/-- Upper bound on a robot's position at time `t ≥ 0`. -/
theorem traj_le_init_add (s : Schedule r) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    s.traj i t ≤ (r i).pos + (r i).speed * t := by
  have h := s.abs_sub_init_le i ht
  linarith [(abs_le.mp h).2]

/-- Lower bound on a robot's position at time `t ≥ 0`. -/
theorem init_sub_le_traj (s : Schedule r) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (r i).pos - (r i).speed * t ≤ s.traj i t := by
  have h := s.abs_sub_init_le i ht
  linarith [(abs_le.mp h).1]

/-- Reflect a schedule across the origin. -/
def reflect (s : Schedule r) : Schedule (reflectRobots r) where
  traj i t := -s.traj i t
  init i := by simp [s.init i, reflectRobots]
  speed_bound i := by
    apply lipschitzWith_of_abs_sub_le
    intro t₁ t₂
    have h := s.abs_sub_le i t₁ t₂
    have heq : |-s.traj i t₁ - -s.traj i t₂| = |s.traj i t₁ - s.traj i t₂| := by
      rw [← abs_neg]; ring_nf
    rw [heq]
    exact h

@[simp]
theorem reflect_traj (s : Schedule r) (i : Fin n) (t : ℝ) :
    s.reflect.traj i t = -s.traj i t := by
  rfl

/-- Unreflect a schedule on `reflectRobots r` back to `r`. -/
def unreflect (s : Schedule (reflectRobots r)) : Schedule r where
  traj i t := -s.traj i t
  init i := by
    have h := s.init i
    simp only [reflectRobots_apply, Robot.reflect_pos] at h
    linarith
  speed_bound i := by
    apply lipschitzWith_of_abs_sub_le
    intro t₁ t₂
    have h := s.abs_sub_le i t₁ t₂
    have heq : |-s.traj i t₁ - -s.traj i t₂| = |s.traj i t₁ - s.traj i t₂| := by
      rw [← abs_neg]; ring_nf
    rw [heq]
    simpa [reflectRobots] using h

@[simp]
theorem unreflect_traj (s : Schedule (reflectRobots r)) (i : Fin n) (t : ℝ) :
    s.unreflect.traj i t = -s.traj i t := by
  rfl

/-- The stationary schedule where every robot remains at its initial position forever. -/
def stationary (r : Fin n → Robot) : Schedule r where
  traj i _ := (r i).pos
  init _ := rfl
  speed_bound i := by
    apply lipschitzWith_of_abs_sub_le
    intro t₁ t₂
    simp only [sub_self, abs_zero]
    positivity

/-- Construct a schedule where a single robot `i₀` follows a `v(i₀)`-Lipschitz trajectory `f`
and all other robots remain stationary. -/
def singleActive (r : Fin n → Robot) (i₀ : Fin n) (f : ℝ → ℝ)
    (h0 : f 0 = (r i₀).pos) (hlip : LipschitzWith (r i₀).nnSpeed f) : Schedule r where
  traj i t := by
    classical
    exact if i = i₀ then f t else (r i).pos
  init i := by
    classical
    by_cases hi : i = i₀
    · subst hi; simp [h0]
    · simp [hi]
  speed_bound i := by
    classical
    by_cases hi : i = i₀
    · subst hi
      simpa using hlip
    · simp only [hi, ↓reduceIte]
      apply lipschitzWith_of_abs_sub_le
      intro t₁ t₂
      simp only [sub_self, abs_zero]
      positivity

theorem singleActive_traj_self (r : Fin n → Robot) (i₀ : Fin n) (f : ℝ → ℝ)
    (h0 : f 0 = (r i₀).pos) (hlip : LipschitzWith (r i₀).nnSpeed f) (t : ℝ) :
    (singleActive r i₀ f h0 hlip).traj i₀ t = f t := by
  classical
  simp [singleActive]

end Schedule

/-- Face-to-face message propagation under a schedule `s`: a robot holds the message at time `t`
if it visited the origin `0` at some nonnegative time, retained the message from an earlier time,
or met another robot carrying the message at the same location and time. -/
inductive HasMessage {n : ℕ} {r : Fin n → Robot} (s : Schedule r) : Fin n → ℝ → Prop
  | source (i : Fin n) (t : ℝ) (ht : 0 ≤ t) (h0 : s.traj i t = 0) : HasMessage s i t
  | wait (i : Fin n) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (h : HasMessage s i t₁) : HasMessage s i t₂
  | relay {i j : Fin n} {t : ℝ} (h : HasMessage s i t) (hmeet : s.traj i t = s.traj j t) :
      HasMessage s j t

theorem HasMessage.nonneg_time {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {i : Fin n} {t : ℝ} (h : HasMessage s i t) : 0 ≤ t := by
  induction h with
  | source _ _ ht _ => exact ht
  | wait _ hle _ ih => exact le_trans ih hle
  | relay _ _ ih => exact ih

theorem HasMessage.reflect {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {i : Fin n} {t : ℝ} (h : HasMessage s i t) : HasMessage s.reflect i t := by
  induction h with
  | source i t ht h0 => exact .source i t ht (by simp [h0])
  | wait i hle _ ih => exact .wait i hle ih
  | relay _ hmeet ih => exact .relay ih (by simp [hmeet])

theorem HasMessage.unreflect {n : ℕ} {r : Fin n → Robot} {s : Schedule (reflectRobots r)}
    {i : Fin n} {t : ℝ} (h : HasMessage s i t) : HasMessage s.unreflect i t := by
  induction h with
  | source i t ht h0 => exact .source i t ht (by simp [h0])
  | wait i hle _ ih => exact .wait i hle ih
  | relay _ hmeet ih => exact .relay ih (by simp [hmeet])

theorem hasMessage_reflect_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {i : Fin n} {t : ℝ} : HasMessage s.reflect i t ↔ HasMessage s i t := by
  constructor
  · intro h
    induction h with
    | source i t ht h0 =>
      exact .source i t ht (by simpa [Schedule.reflect_traj] using h0)
    | wait i hle _ ih => exact .wait i hle ih
    | relay _ hmeet ih =>
      exact .relay ih (by simpa [Schedule.reflect_traj] using hmeet)
  · exact HasMessage.reflect

/-- A finite causal relay chain witnessing message delivery under schedule `s`. -/
structure RelayChain {n : ℕ} {r : Fin n → Robot} (s : Schedule r) where
  /-- Number of handovers (`len + 1` robot legs). -/
  len : ℕ
  /-- Robot active on each leg. -/
  rob : Fin (len + 1) → Fin n
  /-- Start time of each leg. -/
  tStart : Fin (len + 1) → ℝ
  /-- End time of each leg. -/
  tEnd : Fin (len + 1) → ℝ
  /-- The first robot acquires the message at nonnegative time. -/
  start_nonneg : 0 ≤ tStart 0
  /-- The first robot is at the source `0` at `tStart 0`. -/
  start_at_zero : s.traj (rob 0) (tStart 0) = 0
  /-- Each leg has nondecreasing start and end times. -/
  leg_le : ∀ k : Fin (len + 1), tStart k ≤ tEnd k
  /-- Adjacent legs meet at the exact same handover time. -/
  time_link : ∀ k : Fin len, tEnd k.castSucc = tStart k.succ
  /-- Adjacent legs meet at the exact same spatial position. -/
  pos_link : ∀ k : Fin len,
    s.traj (rob k.castSucc) (tEnd k.castSucc) = s.traj (rob k.succ) (tStart k.succ)

namespace RelayChain

variable {n : ℕ} {r : Fin n → Robot} {s : Schedule r}

/-- The final robot in the relay chain. -/
@[expose] def lastRobot (c : RelayChain s) : Fin n := c.rob (Fin.last c.len)

/-- Semantic characterization of `lastRobot`. -/
theorem lastRobot_eq_rob_last (c : RelayChain s) : c.lastRobot = c.rob (Fin.last c.len) := rfl

/-- The completion time of the relay chain. -/
@[expose] def endTime (c : RelayChain s) : ℝ := c.tEnd (Fin.last c.len)

/-- Semantic characterization of `endTime`. -/
theorem endTime_eq_tEnd_last (c : RelayChain s) : c.endTime = c.tEnd (Fin.last c.len) := rfl

/-- Every leg time is nonnegative. -/
theorem tStart_nonneg (c : RelayChain s) (k : Fin (c.len + 1)) : 0 ≤ c.tStart k := by
  induction k using Fin.induction with
  | zero => exact c.start_nonneg
  | succ k ih =>
    rw [← c.time_link k]
    exact le_trans ih (c.leg_le k.castSucc)

/-- Every leg end time is nonnegative. -/
theorem tEnd_nonneg (c : RelayChain s) (k : Fin (c.len + 1)) : 0 ≤ c.tEnd k :=
  le_trans (c.tStart_nonneg k) (c.leg_le k)

/-- Start times are monotone along the chain. -/
theorem tStart_mono (c : RelayChain s) {k₁ k₂ : Fin (c.len + 1)} (h : k₁ ≤ k₂) :
    c.tStart k₁ ≤ c.tStart k₂ := by
  induction k₂ using Fin.induction with
  | zero =>
    have : k₁ = 0 := Fin.le_zero_iff.mp h
    subst this; exact le_rfl
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle : k₁ ≤ k₂.castSucc := Fin.le_castSucc_iff.mpr hlt
      calc c.tStart k₁ ≤ c.tStart k₂.castSucc := ih hle
        _ ≤ c.tEnd k₂.castSucc := c.leg_le k₂.castSucc
        _ = c.tStart k₂.succ := c.time_link k₂

/-- End times are monotone along the chain. -/
theorem tEnd_mono (c : RelayChain s) {k₁ k₂ : Fin (c.len + 1)} (h : k₁ ≤ k₂) :
    c.tEnd k₁ ≤ c.tEnd k₂ := by
  induction k₂ using Fin.induction with
  | zero =>
    have : k₁ = 0 := Fin.le_zero_iff.mp h
    subst this; exact le_rfl
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle : k₁ ≤ k₂.castSucc := Fin.le_castSucc_iff.mpr hlt
      calc c.tEnd k₁ ≤ c.tEnd k₂.castSucc := ih hle
        _ = c.tStart k₂.succ := c.time_link k₂
        _ ≤ c.tEnd k₂.succ := c.leg_le k₂.succ

/-- Every robot in a relay chain holds the message at the end of its leg. -/
theorem hasMessage_at (c : RelayChain s) (k : Fin (c.len + 1)) :
    HasMessage s (c.rob k) (c.tEnd k) := by
  induction k using Fin.induction with
  | zero =>
    exact .wait (c.rob 0) (c.leg_le 0)
      (.source (c.rob 0) (c.tStart 0) c.start_nonneg c.start_at_zero)
  | succ k ih =>
    have h1 : HasMessage s (c.rob k.castSucc) (c.tStart k.succ) := by
      rwa [← c.time_link k]
    have h2 : HasMessage s (c.rob k.succ) (c.tStart k.succ) := by
      refine .relay h1 ?_
      have hpos := c.pos_link k
      rw [c.time_link k] at hpos
      exact hpos
    exact .wait (c.rob k.succ) (c.leg_le k.succ) h2

/-- A relay chain certifies `HasMessage` for its final robot at its completion time. -/
theorem hasMessage (c : RelayChain s) : HasMessage s c.lastRobot c.endTime :=
  c.hasMessage_at (Fin.last c.len)

/-- Extend the final leg of a relay chain to a later time `t₂ ≥ c.endTime`. -/
def extendEnd (c : RelayChain s) (t₂ : ℝ) (hle : c.endTime ≤ t₂) : RelayChain s where
  len := c.len
  rob := c.rob
  tStart := c.tStart
  tEnd k := if k = Fin.last c.len then t₂ else c.tEnd k
  start_nonneg := c.start_nonneg
  start_at_zero := c.start_at_zero
  leg_le k := by
    by_cases hk : k = Fin.last c.len
    · subst hk; simp only [↓reduceIte]; exact le_trans (c.leg_le _) hle
    · simp only [hk, ↓reduceIte]; exact c.leg_le k
  time_link k := by
    have hne : k.castSucc ≠ Fin.last c.len := (Fin.castSucc_lt_last k).ne
    simp only [hne, ↓reduceIte]
    exact c.time_link k
  pos_link k := by
    have hne : k.castSucc ≠ Fin.last c.len := (Fin.castSucc_lt_last k).ne
    simp only [hne, ↓reduceIte]
    exact c.pos_link k

/-- Append a zero-duration handover to robot `j` at the end of a relay chain. -/
def snocRelay (c : RelayChain s) (j : Fin n)
    (hmeet : s.traj c.lastRobot c.endTime = s.traj j c.endTime) : RelayChain s where
  len := c.len + 1
  rob := Fin.snoc c.rob j
  tStart := Fin.snoc c.tStart c.endTime
  tEnd := Fin.snoc c.tEnd c.endTime
  start_nonneg := by
    simpa [Fin.snoc] using c.start_nonneg
  start_at_zero := by
    simpa [Fin.snoc] using c.start_at_zero
  leg_le k := by
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last, le_rfl]
    · intro k'
      simp only [Fin.snoc_castSucc]
      exact c.leg_le k'
  time_link k := by
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, endTime]
    · intro k'
      simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
      exact c.time_link k'
  pos_link k := by
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hmeet
    · intro k'
      simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
      exact c.pos_link k'

/-- Truncate a relay chain to start at leg `k₀` when robot `c.rob k₀` visits `0` at time `t₀`. -/
def truncateAtZero (c : RelayChain s) (k₀ : Fin (c.len + 1)) (t₀ : ℝ)
    (ht0 : 0 ≤ t₀) (hle : t₀ ≤ c.tEnd k₀) (h0 : s.traj (c.rob k₀) t₀ = 0) : RelayChain s where
  len := c.len - k₀.val
  rob j := c.rob ⟨k₀.val + j.val, by omega⟩
  tStart j := if j.val = 0 then t₀ else c.tStart ⟨k₀.val + j.val, by omega⟩
  tEnd j := c.tEnd ⟨k₀.val + j.val, by omega⟩
  start_nonneg := by simp [ht0]
  start_at_zero := by simp [h0]
  leg_le j := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, add_zero]
      exact hle
    · simp only [hj, ↓reduceIte]
      exact c.leg_le ⟨k₀.val + j.val, by omega⟩
  time_link j := by
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castSucc]
    have hlt : k₀.val + j.val < c.len := by omega
    have h := c.time_link ⟨k₀.val + j.val, hlt⟩
    simpa [Nat.add_assoc] using h
  pos_link j := by
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castSucc]
    have hlt : k₀.val + j.val < c.len := by omega
    have h := c.pos_link ⟨k₀.val + j.val, hlt⟩
    simpa [Nat.add_assoc] using h

@[simp]
theorem truncateAtZero_lastRobot (c : RelayChain s) (k₀ : Fin (c.len + 1)) (t₀ : ℝ)
    (ht0 : 0 ≤ t₀) (hle : t₀ ≤ c.tEnd k₀) (h0 : s.traj (c.rob k₀) t₀ = 0) :
    (c.truncateAtZero k₀ t₀ ht0 hle h0).lastRobot = c.lastRobot := by
  simp only [lastRobot, truncateAtZero, Fin.val_last]
  congr 1
  ext
  simp only [Fin.val_last]
  omega

@[simp]
theorem truncateAtZero_endTime (c : RelayChain s) (k₀ : Fin (c.len + 1)) (t₀ : ℝ)
    (ht0 : 0 ≤ t₀) (hle : t₀ ≤ c.tEnd k₀) (h0 : s.traj (c.rob k₀) t₀ = 0) :
    (c.truncateAtZero k₀ t₀ ht0 hle h0).endTime = c.endTime := by
  simp only [endTime, truncateAtZero, Fin.val_last]
  congr 1
  ext
  simp only [Fin.val_last]
  omega

/-- Reflect a relay chain across the origin. -/
def reflect (c : RelayChain s) : RelayChain s.reflect where
  len := c.len
  rob := c.rob
  tStart := c.tStart
  tEnd := c.tEnd
  start_nonneg := c.start_nonneg
  start_at_zero := by simp [c.start_at_zero]
  leg_le := c.leg_le
  time_link := c.time_link
  pos_link k := by simp [c.pos_link k]

end RelayChain

/-- Exact equivalence between inductive `HasMessage` and finite causal `RelayChain`s. -/
theorem hasMessage_iff_exists_relayChain {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {i : Fin n} {T : ℝ} :
    HasMessage s i T ↔ ∃ c : RelayChain s, c.lastRobot = i ∧ c.endTime = T := by
  constructor
  · intro h
    induction h with
    | source i t ht h0 =>
      refine ⟨{
        len := 0
        rob := fun _ ↦ i
        tStart := fun _ ↦ t
        tEnd := fun _ ↦ t
        start_nonneg := ht
        start_at_zero := h0
        leg_le := fun _ ↦ le_rfl
        time_link := fun k ↦ Fin.elim0 k
        pos_link := fun k ↦ Fin.elim0 k
      }, rfl, rfl⟩
    | wait i hle _ ih =>
      rcases ih with ⟨c, hrob, hend⟩
      refine ⟨c.extendEnd _ (hend.symm ▸ hle), ?_, ?_⟩
      · exact hrob
      · simp [RelayChain.endTime, RelayChain.extendEnd]
    | @relay i' j' t' _ hmeet ih =>
      rcases ih with ⟨c, hrob, hend⟩
      refine ⟨c.snocRelay j' (by rw [hrob, hend]; exact hmeet), ?_, ?_⟩
      · simp [RelayChain.lastRobot, RelayChain.snocRelay]
      · simp only [RelayChain.endTime, RelayChain.snocRelay, Fin.snoc_last]
        exact hend
  · rintro ⟨c, rfl, rfl⟩
    exact c.hasMessage

/-- The message is delivered to point `d` at time `T` under schedule `s`. -/
def Delivered {n : ℕ} {r : Fin n → Robot} (s : Schedule r) (d T : ℝ) : Prop :=
  ∃ i : Fin n, HasMessage s i T ∧ s.traj i T = d

theorem delivered_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {d T : ℝ} :
    Delivered s d T ↔ ∃ i : Fin n, HasMessage s i T ∧ s.traj i T = d := Iff.rfl

theorem Delivered.nonneg_time {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {d T : ℝ} (h : Delivered s d T) : 0 ≤ T := by
  rcases h with ⟨_, hm, _⟩
  exact hm.nonneg_time

theorem Delivered.reflect {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {d T : ℝ} (h : Delivered s d T) : Delivered s.reflect (-d) T := by
  rcases h with ⟨i, hm, hx⟩
  exact ⟨i, hm.reflect, by simp [hx]⟩

theorem Delivered.unreflect {n : ℕ} {r : Fin n → Robot} {s : Schedule (reflectRobots r)}
    {d T : ℝ} (h : Delivered s d T) : Delivered s.unreflect (-d) T := by
  rcases h with ⟨i, hm, hx⟩
  exact ⟨i, hm.unreflect, by simp [hx]⟩

theorem delivered_reflect_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {d T : ℝ} : Delivered s.reflect (-d) T ↔ Delivered s d T := by
  constructor
  · rintro ⟨i, hm, hx⟩
    refine ⟨i, hasMessage_reflect_iff.mp hm, ?_⟩
    simp only [Schedule.reflect_traj, neg_inj] at hx
    exact hx
  · exact Delivered.reflect

/-- A schedule solves the Pony Express problem by time `T` if it delivers to `1` at time `T`. -/
def SolvesPonyExpress {n : ℕ} {r : Fin n → Robot} (s : Schedule r) (T : ℝ) : Prop :=
  0 ≤ T ∧ Delivered s 1 T

theorem solvesPonyExpress_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ} :
    SolvesPonyExpress s T ↔ 0 ≤ T ∧ Delivered s 1 T := Iff.rfl

/-- A schedule solves the Half-Broadcast problem by time `T` if it delivers to `1` or `-1`
at time `T`. -/
def SolvesHalfBroadcast {n : ℕ} {r : Fin n → Robot} (s : Schedule r) (T : ℝ) : Prop :=
  0 ≤ T ∧ (Delivered s 1 T ∨ Delivered s (-1) T)

theorem solvesHalfBroadcast_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ} :
    SolvesHalfBroadcast s T ↔ 0 ≤ T ∧ (Delivered s 1 T ∨ Delivered s (-1) T) := Iff.rfl

/-- A schedule solves the Broadcast problem by time `T` if it delivers to `1` at some time
`T₁ ≤ T` and to `-1` at some time `T₂ ≤ T`. -/
def SolvesBroadcast {n : ℕ} {r : Fin n → Robot} (s : Schedule r) (T : ℝ) : Prop :=
  0 ≤ T ∧ (∃ T₁ ≤ T, Delivered s 1 T₁) ∧ (∃ T₂ ≤ T, Delivered s (-1) T₂)

theorem solvesBroadcast_iff {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ} :
    SolvesBroadcast s T ↔
      0 ≤ T ∧ (∃ T₁ ≤ T, Delivered s 1 T₁) ∧ (∃ T₂ ≤ T, Delivered s (-1) T₂) := Iff.rfl

theorem SolvesHalfBroadcast.reflect {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {T : ℝ} (h : SolvesHalfBroadcast s T) : SolvesHalfBroadcast s.reflect T := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h1 | hm1
  · exact Or.inr h1.reflect
  · left
    have h' := hm1.reflect
    simpa using h'

theorem SolvesHalfBroadcast.unreflect {n : ℕ} {r : Fin n → Robot}
    {s : Schedule (reflectRobots r)} {T : ℝ} (h : SolvesHalfBroadcast s T) :
    SolvesHalfBroadcast s.unreflect T := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h1 | hm1
  · exact Or.inr h1.unreflect
  · left
    have h' := hm1.unreflect
    simpa using h'

theorem SolvesBroadcast.reflect {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {T : ℝ} (h : SolvesBroadcast s T) : SolvesBroadcast s.reflect T := by
  rcases h with ⟨hT, ⟨T₁, hT₁, hd₁⟩, ⟨T₂, hT₂, hd₂⟩⟩
  refine ⟨hT, ⟨T₂, hT₂, ?_⟩, ⟨T₁, hT₁, hd₁.reflect⟩⟩
  simpa using hd₂.reflect

theorem SolvesBroadcast.unreflect {n : ℕ} {r : Fin n → Robot}
    {s : Schedule (reflectRobots r)} {T : ℝ} (h : SolvesBroadcast s T) :
    SolvesBroadcast s.unreflect T := by
  rcases h with ⟨hT, ⟨T₁, hT₁, hd₁⟩, ⟨T₂, hT₂, hd₂⟩⟩
  refine ⟨hT, ⟨T₂, hT₂, ?_⟩, ⟨T₁, hT₁, hd₁.unreflect⟩⟩
  simpa using hd₂.unreflect

theorem SolvesBroadcast.mono {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {T T' : ℝ} (h : SolvesBroadcast s T) (hle : T ≤ T') : SolvesBroadcast s T' := by
  rcases h with ⟨hT, ⟨T₁, hT₁, hd₁⟩, ⟨T₂, hT₂, hd₂⟩⟩
  exact ⟨le_trans hT hle, ⟨T₁, le_trans hT₁ hle, hd₁⟩, ⟨T₂, le_trans hT₂ hle, hd₂⟩⟩

/-- Optimal delivery time for the Pony Express problem on `[0, 1]`. -/
noncomputable def optPonyExpress {n : ℕ} (r : Fin n → Robot) : ℝ :=
  sInf { T : ℝ | ∃ s : Schedule r, SolvesPonyExpress s T }

/-- Optimal delivery time for the Half-Broadcast problem on `[-1, 1]`. -/
noncomputable def optHalfBroadcast {n : ℕ} (r : Fin n → Robot) : ℝ :=
  sInf { T : ℝ | ∃ s : Schedule r, SolvesHalfBroadcast s T }

/-- Optimal delivery time for the Broadcast problem on `[-1, 1]`. -/
noncomputable def optBroadcast {n : ℕ} (r : Fin n → Robot) : ℝ :=
  sInf { T : ℝ | ∃ s : Schedule r, SolvesBroadcast s T }

/-- Helper: a single robot `rb` moving straight from `rb.pos` to `0` and then to `d ∈ {-1, 1}`
follows a `rb.speed`-Lipschitz trajectory reaching `0` at `|rb.pos| / rb.speed` and `d` at
`(|rb.pos| + |d|) / rb.speed`. -/
noncomputable def soloDeliverTraj (rb : Robot) (d : ℝ) (t : ℝ) : ℝ :=
  let t0 := |rb.pos| / rb.speed
  if t ≤ 0 then rb.pos
  else if t ≤ t0 then rb.pos * (1 - t / t0)
  else if t ≤ t0 + |d| / rb.speed then
    (if 0 ≤ d then 1 else -1) * rb.speed * (t - t0)
  else d

theorem soloDeliverTraj_init (rb : Robot) (d : ℝ) : soloDeliverTraj rb d 0 = rb.pos := by
  simp [soloDeliverTraj]

theorem soloDeliverTraj_at_zero (rb : Robot) (d : ℝ) :
    soloDeliverTraj rb d (|rb.pos| / rb.speed) = 0 := by
  have hv : 0 < rb.speed := rb.speed_pos
  unfold soloDeliverTraj
  dsimp only
  by_cases hp : rb.pos = 0
  · simp [hp]
  · have ht0_pos : 0 < |rb.pos| / rb.speed := div_pos (abs_pos.mpr hp) hv
    have hnot : ¬(|rb.pos| / rb.speed ≤ 0) := not_le.mpr ht0_pos
    simp only [hnot, le_rfl, ↓reduceIte, div_self ht0_pos.ne', sub_self, mul_zero]

theorem soloDeliverTraj_at_dest (rb : Robot) (d : ℝ) :
    soloDeliverTraj rb d ((|rb.pos| + |d|) / rb.speed) = d := by
  have hv : 0 < rb.speed := rb.speed_pos
  have hsplit : (|rb.pos| + |d|) / rb.speed = |rb.pos| / rb.speed + |d| / rb.speed := add_div _ _ _
  rw [hsplit]
  unfold soloDeliverTraj
  dsimp only
  have ht0 : 0 ≤ |rb.pos| / rb.speed := div_nonneg (abs_nonneg _) hv.le
  have htd : 0 ≤ |d| / rb.speed := div_nonneg (abs_nonneg _) hv.le
  by_cases hsum : |rb.pos| / rb.speed + |d| / rb.speed ≤ 0
  · have h1 : |rb.pos| / rb.speed = 0 := le_antisymm (by linarith) ht0
    have h2 : |d| / rb.speed = 0 := le_antisymm (by linarith) htd
    have hp : rb.pos = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hv.ne')
    have hd : d = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hv.ne')
    simp [hp, hd]
  · simp only [hsum, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp only [hd0, abs_zero, zero_div, add_zero, le_rfl, ↓reduceIte]
      have ht0_pos : 0 < |rb.pos| / rb.speed := by
        have hpos : 0 < |rb.pos| / rb.speed + |d| / rb.speed := not_le.mp hsum
        simpa [hd0] using hpos
      rw [div_self ht0_pos.ne', sub_self, mul_zero]
    · have htd_pos : 0 < |d| / rb.speed := div_pos (abs_pos.mpr hd0) hv
      have hnot : ¬(|rb.pos| / rb.speed + |d| / rb.speed ≤ |rb.pos| / rb.speed) := by linarith
      simp only [hnot, le_rfl, ↓reduceIte]
      have hdiff : |rb.pos| / rb.speed + |d| / rb.speed - |rb.pos| / rb.speed = |d| / rb.speed := by
        ring
      rw [hdiff]
      by_cases hds : 0 ≤ d
      · simp only [hds, ↓reduceIte, one_mul, abs_of_nonneg hds]; field_simp [hv.ne']
      · simp only [hds, ↓reduceIte, abs_of_neg (not_le.mp hds)]; field_simp [hv.ne']

/-- Helper: pasting two `K`-Lipschitz functions at a boundary point `a` where they agree. -/
theorem lipschitzWith_ite_le {K : NNReal} {f g : ℝ → ℝ} (a : ℝ)
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (ha : f a = g a) :
    LipschitzWith K (fun t ↦ if t ≤ a then f t else g t) := by
  apply lipschitzWith_of_abs_sub_le
  intro t₁ t₂
  have hf' : ∀ x y, |f x - f y| ≤ (K : ℝ) * |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hg' : ∀ x y, |g x - g y| ≤ (K : ℝ) * |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  by_cases h1 : t₁ ≤ a <;> by_cases h2 : t₂ ≤ a
  · simp only [h1, h2, ↓reduceIte]; exact hf' t₁ t₂
  · simp only [h1, h2, ↓reduceIte]
    have h2' : a < t₂ := not_le.mp h2
    calc |f t₁ - g t₂| = |(f t₁ - f a) + (g a - g t₂)| := by rw [ha]; ring_nf
      _ ≤ |f t₁ - f a| + |g a - g t₂| := abs_add_le _ _
      _ ≤ (K : ℝ) * |t₁ - a| + (K : ℝ) * |a - t₂| := add_le_add (hf' t₁ a) (hg' a t₂)
      _ = (K : ℝ) * (a - t₁) + (K : ℝ) * (t₂ - a) := by
          rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2'.le)]; ring
      _ = (K : ℝ) * (t₂ - t₁) := by ring
      _ = (K : ℝ) * |t₁ - t₂| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  · simp only [h1, h2, ↓reduceIte]
    have h1' : a < t₁ := not_le.mp h1
    calc |g t₁ - f t₂| = |(g t₁ - g a) + (f a - f t₂)| := by rw [ha]; ring_nf
      _ ≤ |g t₁ - g a| + |f a - f t₂| := abs_add_le _ _
      _ ≤ (K : ℝ) * |t₁ - a| + (K : ℝ) * |a - t₂| := add_le_add (hg' t₁ a) (hf' a t₂)
      _ = (K : ℝ) * (t₁ - a) + (K : ℝ) * (a - t₂) := by
          rw [abs_of_nonneg (sub_nonneg.mpr h1'.le), abs_of_nonneg (sub_nonneg.mpr h2)]
      _ = (K : ℝ) * (t₁ - t₂) := by ring
      _ = (K : ℝ) * |t₁ - t₂| := by rw [abs_of_nonneg (by linarith)]
  · simp only [h1, h2, ↓reduceIte]; exact hg' t₁ t₂

/-- An affine map `t ↦ a * t + b` is `K`-Lipschitz whenever `|a| ≤ K`. -/
theorem lipschitzWith_affine {K : NNReal} {a b : ℝ} (ha : |a| ≤ (K : ℝ)) :
    LipschitzWith K (fun t : ℝ ↦ a * t + b) := by
  apply lipschitzWith_of_abs_sub_le
  intro t₁ t₂
  calc |(a * t₁ + b) - (a * t₂ + b)| = |a * (t₁ - t₂)| := by ring_nf
    _ = |a| * |t₁ - t₂| := abs_mul a (t₁ - t₂)
    _ ≤ (K : ℝ) * |t₁ - t₂| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- A constant map is `K`-Lipschitz for any `K : NNReal`. -/
theorem lipschitzWith_const_real {K : NNReal} (c : ℝ) : LipschitzWith K (fun _ : ℝ ↦ c) := by
  apply lipschitzWith_of_abs_sub_le
  intro t₁ t₂
  simp only [sub_self, abs_zero]
  positivity

theorem soloDeliverTraj_lip (rb : Robot) (d : ℝ) :
    LipschitzWith rb.nnSpeed (soloDeliverTraj rb d) := by
  have hv : 0 < rb.speed := rb.speed_pos
  set t0 : ℝ := |rb.pos| / rb.speed
  set t1 : ℝ := t0 + |d| / rb.speed
  set sgn : ℝ := if 0 ≤ d then 1 else -1
  have hsgn : |sgn| = 1 := by
    by_cases h : 0 ≤ d <;> simp [sgn, h]
  have hseg3 : LipschitzWith rb.nnSpeed
      (fun t ↦ if t ≤ t1 then sgn * rb.speed * (t - t0) else d) := by
    have hl : LipschitzWith rb.nnSpeed (fun t ↦ sgn * rb.speed * t + (-sgn * rb.speed * t0)) := by
      apply lipschitzWith_affine
      rw [abs_mul, hsgn, one_mul, abs_of_pos hv]
      exact le_rfl
    have hl' : LipschitzWith rb.nnSpeed (fun t ↦ sgn * rb.speed * (t - t0)) := by
      convert hl using 1; ext t; ring
    apply lipschitzWith_ite_le t1 hl' (lipschitzWith_const_real d)
    have hdiff : t1 - t0 = |d| / rb.speed := by simp [t1]
    rw [hdiff]
    by_cases hd : 0 ≤ d
    · simp only [sgn, hd, ↓reduceIte, one_mul, abs_of_nonneg hd]; field_simp [hv.ne']
    · simp only [sgn, hd, ↓reduceIte, abs_of_neg (not_le.mp hd)]; field_simp [hv.ne']
  have hseg2 : LipschitzWith rb.nnSpeed
      (fun t ↦ if t ≤ t0 then rb.pos * (1 - t / t0)
               else if t ≤ t1 then sgn * rb.speed * (t - t0) else d) := by
    by_cases hp : rb.pos = 0
    · have hl : LipschitzWith rb.nnSpeed (fun t ↦ rb.pos * (1 - t / t0)) := by
        simpa [hp] using lipschitzWith_const_real (K := rb.nnSpeed) 0
      apply lipschitzWith_ite_le t0 hl hseg3
      have ht0_le : t0 ≤ t1 := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hv.le)
      simp [hp, ht0_le]
    · have ht0_pos : 0 < t0 := div_pos (abs_pos.mpr hp) hv
      have hl : LipschitzWith rb.nnSpeed (fun t ↦ (-rb.pos / t0) * t + rb.pos) := by
        apply lipschitzWith_affine
        rw [abs_div, abs_neg, abs_of_pos ht0_pos]
        simp only [t0, Robot.coe_nnSpeed]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (abs_pos.mpr hp).ne']
      have hl' : LipschitzWith rb.nnSpeed (fun t ↦ rb.pos * (1 - t / t0)) := by
        convert hl using 1; ext t; ring
      apply lipschitzWith_ite_le t0 hl' hseg3
      have ht0_le : t0 ≤ t1 := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hv.le)
      simp only [ht0_le, ↓reduceIte, div_self ht0_pos.ne', sub_self, mul_zero]
  have hfull : LipschitzWith rb.nnSpeed
      (fun t ↦ if t ≤ 0 then rb.pos
               else if t ≤ t0 then rb.pos * (1 - t / t0)
               else if t ≤ t1 then sgn * rb.speed * (t - t0) else d) := by
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real rb.pos) hseg2
    have ht0_nn : 0 ≤ t0 := div_nonneg (abs_nonneg _) hv.le
    simp only [ht0_nn, ↓reduceIte, zero_div, sub_zero, mul_one]
  exact hfull

/-- Any single robot `i` can deliver the message to `d` in time `(|p(i)| + |d|) / v(i)`. -/
theorem exists_solo_delivery {n : ℕ} (r : Fin n → Robot) (i : Fin n) (d : ℝ) :
    ∃ s : Schedule r, Delivered s d ((|(r i).pos| + |d|) / (r i).speed) := by
  let s := Schedule.singleActive r i (soloDeliverTraj (r i) d)
    (soloDeliverTraj_init (r i) d) (soloDeliverTraj_lip (r i) d)
  refine ⟨s, i, ?_, ?_⟩
  · have hv : 0 < (r i).speed := (r i).speed_pos
    have ht0 : 0 ≤ |(r i).pos| / (r i).speed := div_nonneg (abs_nonneg _) hv.le
    have hle : |(r i).pos| / (r i).speed ≤ (|(r i).pos| + |d|) / (r i).speed :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg d]) hv.le
    refine .wait i hle (.source i _ ht0 ?_)
    rw [Schedule.singleActive_traj_self]
    exact soloDeliverTraj_at_zero (r i) d
  · rw [Schedule.singleActive_traj_self]
    exact soloDeliverTraj_at_dest (r i) d

/-- A single robot `rb` visiting `0`, then `1`, then `-1` achieves Broadcast in
`(|rb.pos| + 3) / rb.speed`. -/
noncomputable def soloBroadcastTraj (rb : Robot) (t : ℝ) : ℝ :=
  let t1 := (|rb.pos| + 1) / rb.speed
  let t2 := (|rb.pos| + 3) / rb.speed
  if t ≤ t1 then soloDeliverTraj rb 1 t
  else if t ≤ t2 then 1 - rb.speed * (t - t1)
  else -1

theorem soloBroadcastTraj_init (rb : Robot) : soloBroadcastTraj rb 0 = rb.pos := by
  have ht1 : 0 ≤ (|rb.pos| + 1) / rb.speed :=
    div_nonneg (by linarith [abs_nonneg rb.pos]) rb.speed_pos.le
  simp [soloBroadcastTraj, ht1, soloDeliverTraj_init]

theorem soloBroadcastTraj_lip (rb : Robot) :
    LipschitzWith rb.nnSpeed (soloBroadcastTraj rb) := by
  have hv : 0 < rb.speed := rb.speed_pos
  set t1 : ℝ := (|rb.pos| + 1) / rb.speed
  set t2 : ℝ := (|rb.pos| + 3) / rb.speed
  have ht1_le : t1 ≤ t2 := div_le_div_of_nonneg_right (by linarith) hv.le
  have hright : LipschitzWith rb.nnSpeed
      (fun t ↦ if t ≤ t2 then 1 - rb.speed * (t - t1) else -1) := by
    have hl : LipschitzWith rb.nnSpeed (fun t ↦ (-rb.speed) * t + (1 + rb.speed * t1)) := by
      apply lipschitzWith_affine
      rw [abs_neg, abs_of_pos hv]; exact le_rfl
    have hl' : LipschitzWith rb.nnSpeed (fun t ↦ 1 - rb.speed * (t - t1)) := by
      convert hl using 1; ext t; ring
    apply lipschitzWith_ite_le t2 hl' (lipschitzWith_const_real (-1))
    have hdiff : t2 - t1 = 2 / rb.speed := by simp only [t1, t2]; ring
    rw [hdiff]; field_simp [hv.ne']; ring
  apply lipschitzWith_ite_le t1 (soloDeliverTraj_lip rb 1) hright
  simp only [ht1_le, ↓reduceIte, sub_self, mul_zero, sub_zero]
  have hdest := soloDeliverTraj_at_dest rb 1
  rw [abs_one] at hdest
  exact hdest

/-- Any single robot `i` can solve Broadcast alone in time `(|p(i)| + 3) / v(i)`. -/
theorem exists_solo_broadcast {n : ℕ} (r : Fin n → Robot) (i : Fin n) :
    ∃ s : Schedule r, SolvesBroadcast s ((|(r i).pos| + 3) / (r i).speed) := by
  have hv : 0 < (r i).speed := (r i).speed_pos
  set t0 : ℝ := |(r i).pos| / (r i).speed
  set t1 : ℝ := (|(r i).pos| + 1) / (r i).speed
  set t2 : ℝ := (|(r i).pos| + 3) / (r i).speed
  have ht0_nn : 0 ≤ t0 := div_nonneg (abs_nonneg _) hv.le
  have ht0_le : t0 ≤ t1 := div_le_div_of_nonneg_right (by linarith) hv.le
  have ht1_le : t1 ≤ t2 := div_le_div_of_nonneg_right (by linarith) hv.le
  let s := Schedule.singleActive r i (soloBroadcastTraj (r i))
    (soloBroadcastTraj_init (r i)) (soloBroadcastTraj_lip (r i))
  have hm0 : HasMessage s i t0 := by
    refine .source i t0 ht0_nn ?_
    rw [Schedule.singleActive_traj_self]
    simp only [soloBroadcastTraj, t0, t1] at ht0_le ⊢
    simp only [ht0_le, ↓reduceIte]
    exact soloDeliverTraj_at_zero (r i) 1
  refine ⟨s, le_trans ht0_nn (le_trans ht0_le ht1_le), ?_, ?_⟩
  · refine ⟨t1, ht1_le, i, .wait i ht0_le hm0, ?_⟩
    rw [Schedule.singleActive_traj_self]
    simp only [soloBroadcastTraj, t1, le_rfl, ↓reduceIte]
    have hdest := soloDeliverTraj_at_dest (r i) 1
    rw [abs_one] at hdest
    exact hdest
  · refine ⟨t2, le_rfl, i, .wait i (le_trans ht0_le ht1_le) hm0, ?_⟩
    rw [Schedule.singleActive_traj_self]
    have hlt : ¬(t2 ≤ t1) := by
      simp only [t1, t2, not_le]
      exact div_lt_div_of_pos_right (by linarith) hv
    simp only [soloBroadcastTraj, t1, t2] at hlt ⊢
    simp only [hlt, le_rfl, ↓reduceIte]
    have hdiff : (|(r i).pos| + 3) / (r i).speed - (|(r i).pos| + 1) / (r i).speed =
        2 / (r i).speed := by ring
    rw [hdiff]; field_simp [hv.ne']; ring

/-- Basic `sInf` API for `optPonyExpress`. -/
theorem optPonyExpress_le {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    (h : SolvesPonyExpress s T) : optPonyExpress r ≤ T :=
  csInf_le ⟨0, fun _ ⟨_, h'⟩ ↦ h'.1⟩ ⟨s, h⟩

theorem le_optPonyExpress {n : ℕ} {r : Fin n → Robot} (hn : 0 < n) {B : ℝ}
    (hB : ∀ (s : Schedule r) (T : ℝ), SolvesPonyExpress s T → B ≤ T) :
    B ≤ optPonyExpress r := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨s0, hd0⟩ := exists_solo_delivery r i0 1
  have hne : { T : ℝ | ∃ s : Schedule r, SolvesPonyExpress s T }.Nonempty :=
    ⟨_, s0, hd0.nonneg_time, hd0⟩
  exact le_csInf hne (fun _ ⟨s, hs⟩ ↦ hB s _ hs)

theorem optPonyExpress_nonneg {n : ℕ} (r : Fin n → Robot) : 0 ≤ optPonyExpress r := by
  by_cases hn : 0 < n
  · exact le_optPonyExpress hn (fun _ _ hs ↦ hs.1)
  · have he : { T : ℝ | ∃ s : Schedule r, SolvesPonyExpress s T } = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro s ⟨_, i, _, _⟩; exact hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp [optPonyExpress, he]

/-- Basic `sInf` API for `optHalfBroadcast`. -/
theorem optHalfBroadcast_le {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    (h : SolvesHalfBroadcast s T) : optHalfBroadcast r ≤ T :=
  csInf_le ⟨0, fun _ ⟨_, h'⟩ ↦ h'.1⟩ ⟨s, h⟩

theorem le_optHalfBroadcast {n : ℕ} {r : Fin n → Robot} (hn : 0 < n) {B : ℝ}
    (hB : ∀ (s : Schedule r) (T : ℝ), SolvesHalfBroadcast s T → B ≤ T) :
    B ≤ optHalfBroadcast r := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨s0, hd0⟩ := exists_solo_delivery r i0 1
  have hne : { T : ℝ | ∃ s : Schedule r, SolvesHalfBroadcast s T }.Nonempty :=
    ⟨_, s0, hd0.nonneg_time, Or.inl hd0⟩
  exact le_csInf hne (fun _ ⟨s, hs⟩ ↦ hB s _ hs)

theorem optHalfBroadcast_nonneg {n : ℕ} (r : Fin n → Robot) : 0 ≤ optHalfBroadcast r := by
  by_cases hn : 0 < n
  · exact le_optHalfBroadcast hn (fun _ _ hs ↦ hs.1)
  · have he : { T : ℝ | ∃ s : Schedule r, SolvesHalfBroadcast s T } = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro s ⟨_, ⟨i, _, _⟩ | ⟨i, _, _⟩⟩ <;> exact hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp [optHalfBroadcast, he]

theorem optHalfBroadcast_reflect {n : ℕ} (r : Fin n → Robot) :
    optHalfBroadcast (reflectRobots r) = optHalfBroadcast r := by
  unfold optHalfBroadcast
  congr 1
  ext T
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s.unreflect, hs.unreflect⟩
  · rintro ⟨s, hs⟩; exact ⟨s.reflect, hs.reflect⟩

/-- Basic `sInf` API for `optBroadcast`. -/
theorem optBroadcast_le {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    (h : SolvesBroadcast s T) : optBroadcast r ≤ T :=
  csInf_le ⟨0, fun _ ⟨_, h'⟩ ↦ h'.1⟩ ⟨s, h⟩

theorem le_optBroadcast {n : ℕ} {r : Fin n → Robot} (hn : 0 < n) {B : ℝ}
    (hB : ∀ (s : Schedule r) (T : ℝ), SolvesBroadcast s T → B ≤ T) :
    B ≤ optBroadcast r := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨s0, hs0⟩ := exists_solo_broadcast r i0
  have hne : { T : ℝ | ∃ s : Schedule r, SolvesBroadcast s T }.Nonempty := ⟨_, s0, hs0⟩
  exact le_csInf hne (fun _ ⟨s, hs⟩ ↦ hB s _ hs)

theorem optBroadcast_nonneg {n : ℕ} (r : Fin n → Robot) : 0 ≤ optBroadcast r := by
  by_cases hn : 0 < n
  · exact le_optBroadcast hn (fun _ _ hs ↦ hs.1)
  · have he : { T : ℝ | ∃ s : Schedule r, SolvesBroadcast s T } = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro s ⟨_, ⟨_, _, i, _, _⟩, _⟩; exact hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp [optBroadcast, he]

theorem optBroadcast_reflect {n : ℕ} (r : Fin n → Robot) :
    optBroadcast (reflectRobots r) = optBroadcast r := by
  unfold optBroadcast
  congr 1
  ext T
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s.unreflect, hs.unreflect⟩
  · rintro ⟨s, hs⟩; exact ⟨s.reflect, hs.reflect⟩

/-- Maximum speed among a nonempty finite family of robots. -/
noncomputable def maxSpeed {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (r i).speed)

theorem le_maxSpeed {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (i : Fin n) :
    (r i).speed ≤ maxSpeed r hn :=
  Finset.le_sup' (fun j ↦ (r j).speed) (Finset.mem_univ i)

theorem maxSpeed_pos {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : 0 < maxSpeed r hn :=
  lt_of_lt_of_le (r ⟨0, hn⟩).speed_pos (le_maxSpeed r hn ⟨0, hn⟩)

theorem exists_maxSpeed {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    ∃ i : Fin n, (r i).speed = maxSpeed r hn := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ (r j).speed)
  exact ⟨i, hi.symm⟩

/-- Universal kinematic lower bound: any message trajectory from `0` to `d` requires at least
`|d| / maxSpeed r hn` time. -/
theorem delivered_time_ge_div_maxSpeed {n : ℕ} {r : Fin n → Robot} (hn : 0 < n)
    {s : Schedule r} {d T : ℝ} (hd : Delivered s d T) :
    |d| / maxSpeed r hn ≤ T := by
  rcases hd with ⟨i, hm, hpos⟩
  have hbound : ∀ {j : Fin n} {t : ℝ}, HasMessage s j t → |s.traj j t| ≤ maxSpeed r hn * t := by
    intro j t h
    induction h with
    | source j t ht h0 =>
      rw [h0, abs_zero]
      exact mul_nonneg (maxSpeed_pos r hn).le ht
    | @wait j t₁ t₂ hle _ ih =>
      have hlip := s.abs_sub_le j t₂ t₁
      have hv : (r j).speed ≤ maxSpeed r hn := le_maxSpeed r hn j
      have habs : |s.traj j t₂ - s.traj j t₁| ≤ maxSpeed r hn * (t₂ - t₁) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
        exact le_trans hlip (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hle))
      calc |s.traj j t₂| = |(s.traj j t₂ - s.traj j t₁) + s.traj j t₁| := by ring_nf
        _ ≤ |s.traj j t₂ - s.traj j t₁| + |s.traj j t₁| := abs_add_le _ _
        _ ≤ maxSpeed r hn * (t₂ - t₁) + maxSpeed r hn * t₁ := add_le_add habs ih
        _ = maxSpeed r hn * t₂ := by ring
    | relay _ hmeet ih =>
      rwa [← hmeet]
  have hT := hbound hm
  rw [hpos] at hT
  exact (div_le_iff₀' (maxSpeed_pos r hn)).mpr hT

/-- Optimal Broadcast time is at least `1 / maxSpeed`. -/
theorem inv_maxSpeed_le_optBroadcast {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    1 / maxSpeed r hn ≤ optBroadcast r := by
  apply le_optBroadcast hn
  rintro s T ⟨_, ⟨T₁, hT₁, hd₁⟩, _⟩
  have h1 := delivered_time_ge_div_maxSpeed hn hd₁
  rw [abs_one] at h1
  exact le_trans h1 hT₁

/-- Optimal Broadcast time on `[-1, 1]` is at most `4 / maxSpeed`. -/
theorem optBroadcast_le_four_div_maxSpeed {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hi : OnSymmInterval r) :
    optBroadcast r ≤ 4 / maxSpeed r hn := by
  obtain ⟨i, hsp⟩ := exists_maxSpeed r hn
  obtain ⟨s, hs⟩ := exists_solo_broadcast r i
  have hopt := optBroadcast_le hs
  have habs : |(r i).pos| ≤ 1 := abs_le.mpr (hi i)
  have hms : 0 ≤ maxSpeed r hn := (maxSpeed_pos r hn).le
  calc optBroadcast r ≤ (|(r i).pos| + 3) / (r i).speed := hopt
    _ = (|(r i).pos| + 3) / maxSpeed r hn := by rw [hsp]
    _ ≤ 4 / maxSpeed r hn := div_le_div_of_nonneg_right (by linarith) hms

/-- Optimal Half-Broadcast time is at least `1 / maxSpeed`. -/
theorem inv_maxSpeed_le_optHalfBroadcast {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    1 / maxSpeed r hn ≤ optHalfBroadcast r := by
  apply le_optHalfBroadcast hn
  rintro s T ⟨_, hd₁ | hdm1⟩
  · simpa [abs_one] using delivered_time_ge_div_maxSpeed hn hd₁
  · simpa using delivered_time_ge_div_maxSpeed hn hdm1

theorem optHalfBroadcast_pos {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    0 < optHalfBroadcast r :=
  lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r hn)) (inv_maxSpeed_le_optHalfBroadcast r hn)

theorem optBroadcast_pos {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    0 < optBroadcast r :=
  lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r hn)) (inv_maxSpeed_le_optBroadcast r hn)

/-- Deterministic face-to-face online algorithm for the Pony Express problem on `[0, 1]`.
Causality requires that prior to meeting any other robot, each robot follows a fixed solo
trajectory determined solely by its own parameters. -/
structure OnlinePonyExpressAlg where
  /-- Schedule produced on any valid Pony Express instance. -/
  run : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnUnitInterval r → DistinctPos r → Schedule r
  /-- Delivery time achieved on each valid instance. -/
  time : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnUnitInterval r → DistinctPos r → ℝ
  /-- Soundness: the produced schedule delivers to `1` at `time`. -/
  solves : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnUnitInterval r)
    (hd : DistinctPos r), SolvesPonyExpress (run r hn hi hd) (time r hn hi hd)
  /-- Solo trajectory followed by a robot prior to meeting any other robot. -/
  solo : Robot → ℝ → ℝ
  /-- Solo trajectory starts at the robot's initial position. -/
  solo_init : ∀ rb, solo rb 0 = rb.pos
  /-- Solo trajectory respects the robot's speed limit. -/
  solo_lip : ∀ rb, LipschitzWith rb.nnSpeed (solo rb)
  /-- F2F locality: if robot `i` meets no other robot on `[0, T)`, it follows `solo (r i)` on
  `[0, T]`. -/
  causal : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnUnitInterval r)
    (hd : DistinctPos r) (i : Fin n) (T : ℝ), 0 ≤ T →
    (∀ j ≠ i, ∀ t ∈ Set.Ico (0 : ℝ) T, (run r hn hi hd).traj j t ≠ solo (r i) t) →
    ∀ t ∈ Set.Icc (0 : ℝ) T, (run r hn hi hd).traj i t = solo (r i) t

/-- Deterministic face-to-face online algorithm for the Half-Broadcast problem on `[-1, 1]`. -/
structure OnlineHalfBroadcastAlg where
  /-- Schedule produced on any valid Half-Broadcast instance. -/
  run : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnSymmInterval r → DistinctPos r → Schedule r
  /-- Delivery time achieved on each valid instance. -/
  time : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnSymmInterval r → DistinctPos r → ℝ
  /-- Soundness: the produced schedule delivers to `1` or `-1` at `time`. -/
  solves : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    (hd : DistinctPos r), SolvesHalfBroadcast (run r hn hi hd) (time r hn hi hd)
  /-- Solo trajectory followed by a robot prior to meeting any other robot. -/
  solo : Robot → ℝ → ℝ
  /-- Solo trajectory starts at the robot's initial position. -/
  solo_init : ∀ rb, solo rb 0 = rb.pos
  /-- Solo trajectory respects the robot's speed limit. -/
  solo_lip : ∀ rb, LipschitzWith rb.nnSpeed (solo rb)
  /-- F2F locality: if robot `i` meets no other robot on `[0, T)`, it follows `solo (r i)` on
  `[0, T]`. -/
  causal : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    (hd : DistinctPos r) (i : Fin n) (T : ℝ), 0 ≤ T →
    (∀ j ≠ i, ∀ t ∈ Set.Ico (0 : ℝ) T, (run r hn hi hd).traj j t ≠ solo (r i) t) →
    ∀ t ∈ Set.Icc (0 : ℝ) T, (run r hn hi hd).traj i t = solo (r i) t

/-- Deterministic face-to-face online algorithm for the Broadcast problem on `[-1, 1]`. -/
structure OnlineBroadcastAlg where
  /-- Schedule produced on any valid Broadcast instance. -/
  run : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnSymmInterval r → DistinctPos r → Schedule r
  /-- Delivery time achieved on each valid instance. -/
  time : ∀ {n : ℕ} (r : Fin n → Robot), 0 < n → OnSymmInterval r → DistinctPos r → ℝ
  /-- Soundness: the produced schedule delivers to both `1` and `-1` by `time`. -/
  solves : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    (hd : DistinctPos r), SolvesBroadcast (run r hn hi hd) (time r hn hi hd)
  /-- Solo trajectory followed by a robot prior to meeting any other robot. -/
  solo : Robot → ℝ → ℝ
  /-- Solo trajectory starts at the robot's initial position. -/
  solo_init : ∀ rb, solo rb 0 = rb.pos
  /-- Solo trajectory respects the robot's speed limit. -/
  solo_lip : ∀ rb, LipschitzWith rb.nnSpeed (solo rb)
  /-- F2F locality: if robot `i` meets no other robot on `[0, T)`, it follows `solo (r i)` on
  `[0, T]`. -/
  causal : ∀ {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    (hd : DistinctPos r) (i : Fin n) (T : ℝ), 0 ≤ T →
    (∀ j ≠ i, ∀ t ∈ Set.Ico (0 : ℝ) T, (run r hn hi hd).traj j t ≠ solo (r i) t) →
    ∀ t ∈ Set.Icc (0 : ℝ) T, (run r hn hi hd).traj i t = solo (r i) t

end Papers.arxiv_2105_03545
