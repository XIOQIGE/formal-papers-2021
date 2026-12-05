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

public import Papers.arxiv_2105_03545.BroadcastLower
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Foundations: Relay Plans, Sorting, and Backward Pony Express Fronts

This module builds the reusable algorithmic and geometric foundations for the exact Section 4.2
Broadcast decision procedure (`BroadcastDecision.lean`) and offline approximation scheme
(`BroadcastOffline.lean`):

## Main definitions

- `RelayLeg`, `ValidLeg`, `ValidPlan`: finite relay-plan representation of message-passing chains,
  together with single-leg and two-leg piecewise-linear trajectories (`oneLegTraj`, `twoLegTraj`).
- `insSortM`: `O(n^2)` insertion sort in `Cslib.Algorithms.Lean.TimeM ℕ`.
- `bpeStep`, `bpeScan`, `bpeChain`, `bpeTargetsM`: `O(n)` backward Pony Express front scan and
  equal-speed-tier target table.

## Main results

- `plans_disjoint_to_broadcast`, `plans_shared_to_broadcast`: converts disjoint or single-shared-
  robot relay plans into genuine Lipschitz `Schedule`s solving Broadcast by deadline `T`.
- `relayChain_to_validPlan`, `validPlan_strict_speeds`: extracts a `ValidPlan` from any
  `RelayChain` and simplifies any suffix plan to strictly increasing robot speeds.
- `insSortM_perm`, `insSortM_pairwise`, `insSortM_time`: correctness and `O(n^2)` runtime of
  `insSortM`.
- `bpeScan_bounds`, `bpeChain_spec`, `bpeScan_lower`, `bpeTargetsM_spec`, `bpeTargetsM_time`:
  exact soundness, active backward chain characterization, universal cone lower bound, and `O(n)`
  tier-target specification for `bpeScan` / `bpeTargetsM`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Part 1: Relay Legs, Relay Plans, and Schedule Reconstruction -/

/-- A single message-carrying leg performed by robot `rob` from `(t1, x1)` to `(t2, x2)`. -/
@[ext]
structure RelayLeg (n : ℕ) where
  /-- Robot executing the leg. -/
  rob : Fin n
  /-- Start time of the leg. -/
  t1 : ℝ
  /-- End time of the leg. -/
  t2 : ℝ
  /-- Position at `t1`. -/
  x1 : ℝ
  /-- Position at `t2`. -/
  x2 : ℝ

/-- Reflect a relay leg across the origin (`x ↦ -x`). -/
def RelayLeg.reflect {n : ℕ} (L : RelayLeg n) : RelayLeg n :=
  { rob := L.rob, t1 := L.t1, t2 := L.t2, x1 := -L.x1, x2 := -L.x2 }

/-- Feasibility of a single relay leg under the robot's initial position and speed bound. -/
def ValidLeg {n : ℕ} (r : Fin n → Robot) (L : RelayLeg n) : Prop :=
  0 ≤ L.t1 ∧ L.t1 ≤ L.t2 ∧
  |L.x1 - (r L.rob).pos| ≤ (r L.rob).speed * L.t1 ∧
  |L.x2 - L.x1| ≤ (r L.rob).speed * (L.t2 - L.t1)

/-- Explicit unfolding of `ValidLeg` for downstream modules. -/
theorem validLeg_iff {n : ℕ} {r : Fin n → Robot} {L : RelayLeg n} :
    ValidLeg r L ↔
      0 ≤ L.t1 ∧ L.t1 ≤ L.t2 ∧
      |L.x1 - (r L.rob).pos| ≤ (r L.rob).speed * L.t1 ∧
      |L.x2 - L.x1| ≤ (r L.rob).speed * (L.t2 - L.t1) :=
  Iff.rfl

/-- `ValidLeg` is preserved under spatial reflection across `0`. -/
theorem ValidLeg.reflect {n : ℕ} {r : Fin n → Robot} {L : RelayLeg n} (h : ValidLeg r L) :
    ValidLeg (reflectRobots r) L.reflect := by
  rcases h with ⟨ht1, h12, hinit, hmove⟩
  refine ⟨ht1, h12, ?_, ?_⟩
  · simp only [RelayLeg.reflect, reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed]
    have heq : |-L.x1 - -(r L.rob).pos| = |L.x1 - (r L.rob).pos| := by
      rw [← abs_neg]; ring_nf
    rw [heq]; exact hinit
  · simp only [RelayLeg.reflect, reflectRobots_apply, Robot.reflect_speed]
    have heq : |-L.x2 - -L.x1| = |L.x2 - L.x1| := by rw [← abs_neg]; ring_nf
    rw [heq]; exact hmove

/-- Inductive validity of a time-linked sequence of relay legs carrying a message from
`(xStart, tStart)` to `(xEnd, tEnd)`. -/
inductive ValidPlan {n : ℕ} (r : Fin n → Robot) :
    List (RelayLeg n) → ℝ → ℝ → ℝ → ℝ → Prop
  | nil {x₀ t₀ x₁ t₁ : ℝ} (hx : x₀ = x₁) (ht : t₀ = t₁) (hnn : 0 ≤ t₀) :
      ValidPlan r [] x₀ t₀ x₁ t₁
  | cons {L : RelayLeg n} {rest : List (RelayLeg n)} {x₀ t₀ xEnd tEnd : ℝ}
      (hx : L.x1 = x₀) (ht : L.t1 = t₀) (hleg : ValidLeg r L)
      (hrest : ValidPlan r rest L.x2 L.t2 xEnd tEnd) :
      ValidPlan r (L :: rest) x₀ t₀ xEnd tEnd

/-- `ValidPlan` implies `0 ≤ tStart ≤ tEnd`. -/
theorem ValidPlan.time_bounds {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) : 0 ≤ t₀ ∧ t₀ ≤ t₁ := by
  induction h with
  | nil _ ht hnn => exact ⟨hnn, le_of_eq ht⟩
  | cons _ ht hleg _ ih => rw [← ht]; exact ⟨hleg.1, le_trans hleg.2.1 ih.2⟩

/-- Concatenate two compatible `ValidPlan`s. -/
theorem ValidPlan.append {n : ℕ} {r : Fin n → Robot} {l₁ l₂ : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ x₂ t₂ : ℝ} (h₁ : ValidPlan r l₁ x₀ t₀ x₁ t₁)
    (h₂ : ValidPlan r l₂ x₁ t₁ x₂ t₂) : ValidPlan r (l₁ ++ l₂) x₀ t₀ x₂ t₂ := by
  induction h₁ with
  | nil hx ht _ => rw [hx, ht]; exact h₂
  | cons hx ht hleg _ ih => exact .cons hx ht hleg (ih h₂)

/-- Spatial reflection preserves `ValidPlan`. -/
theorem ValidPlan.reflect {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) :
    ValidPlan (reflectRobots r) (legs.map RelayLeg.reflect) (-x₀) t₀ (-x₁) t₁ := by
  induction h with
  | nil hx ht hnn => exact .nil (congrArg Neg.neg hx) ht hnn
  | cons hx ht hleg _ ih =>
    exact .cons (by simp [RelayLeg.reflect, hx]) ht hleg.reflect ih

/-- Every leg in a `ValidPlan` satisfies `ValidLeg`. -/
theorem ValidPlan.leg_valid {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) {L : RelayLeg n} (hL : L ∈ legs) :
    ValidLeg r L := by
  induction h with
  | nil => cases hL
  | cons _ _ hleg _ ih =>
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact hleg
    · exact ih hmem

/-- Every leg in a `ValidPlan` ends at or before `t₁`. -/
theorem ValidPlan.leg_t2_le {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) {L : RelayLeg n} (hL : L ∈ legs) :
    L.t2 ≤ t₁ := by
  induction h with
  | nil => cases hL
  | cons _ _ _ hrest ih =>
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact hrest.time_bounds.2
    · exact ih hmem

/-- Piecewise-linear trajectory moving at constant velocity from `(0, rb.pos)` to `(t1, x1)` and
then to `(t2, x2)`, staying constant outside `[0, t2]`. -/
noncomputable def oneLegTraj (rb : Robot) (t1 t2 x1 x2 t : ℝ) : ℝ :=
  if t ≤ 0 then rb.pos
  else if t ≤ t1 then rb.pos + (x1 - rb.pos) * (t / t1)
  else if t ≤ t2 then x1 + (x2 - x1) * ((t - t1) / (t2 - t1))
  else x2

private theorem oneLegTraj_init (rb : Robot) (t1 t2 x1 x2 : ℝ) :
    oneLegTraj rb t1 t2 x1 x2 0 = rb.pos := by
  simp [oneLegTraj]

private theorem oneLegTraj_t1 (rb : Robot) {t1 t2 x1 x2 : ℝ}
    (ht1 : 0 ≤ t1) (hinit : |x1 - rb.pos| ≤ rb.speed * t1) :
    oneLegTraj rb t1 t2 x1 x2 t1 = x1 := by
  unfold oneLegTraj
  by_cases h0 : t1 ≤ 0
  · have ht0 : t1 = 0 := le_antisymm h0 ht1
    rw [ht0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hinit
    simp [h0, hinit]
  · have hpos : 0 < t1 := not_le.mp h0
    simp only [h0, le_rfl, ↓reduceIte, div_self hpos.ne', mul_one]
    ring

private theorem oneLegTraj_t2 (rb : Robot) {t1 t2 x1 x2 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove : |x2 - x1| ≤ rb.speed * (t2 - t1)) :
    oneLegTraj rb t1 t2 x1 x2 t2 = x2 := by
  by_cases heq : t2 ≤ t1
  · have ht : t2 = t1 := le_antisymm heq h12
    rw [ht, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hmove
    rw [ht, oneLegTraj_t1 rb ht1 hinit, hmove]
  · have hlt : t1 < t2 := not_le.mp heq
    have hpos : 0 < t2 := lt_of_le_of_lt ht1 hlt
    have hsub : t2 - t1 ≠ 0 := (sub_pos.mpr hlt).ne'
    unfold oneLegTraj
    simp only [not_le.mpr hpos, heq, le_rfl, ↓reduceIte, div_self hsub, mul_one]
    ring

private theorem lipschitzWith_segment (rb : Robot) {a b xa xb : ℝ}
    (hab : a < b) (hbd : |xb - xa| ≤ rb.speed * (b - a)) :
    LipschitzWith rb.nnSpeed (fun t : ℝ ↦ xa + (xb - xa) * ((t - a) / (b - a))) := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hslope : |(xb - xa) / (b - a)| ≤ rb.speed := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hbd
  have hl : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ ((xb - xa) / (b - a)) * t + (xa - ((xb - xa) / (b - a)) * a)) :=
    lipschitzWith_affine hslope
  convert hl using 1
  ext t
  field_simp [hpos.ne']
  ring

private theorem oneLegTraj_lip (rb : Robot) {t1 t2 x1 x2 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove : |x2 - x1| ≤ rb.speed * (t2 - t1)) :
    LipschitzWith rb.nnSpeed (oneLegTraj rb t1 t2 x1 x2) := by
  have htail : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t2 then x1 + (x2 - x1) * ((t - t1) / (t2 - t1)) else x2) := by
    by_cases hlt : t1 < t2
    · apply lipschitzWith_ite_le t2 (lipschitzWith_segment rb hlt hmove)
        (lipschitzWith_const_real x2)
      have hne : t2 - t1 ≠ 0 := (sub_pos.mpr hlt).ne'
      simp [div_self hne]
    · have heq : t1 = t2 := le_antisymm h12 (not_lt.mp hlt)
      rw [heq, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hmove
      have hconst : (fun t : ℝ ↦ if t ≤ t2 then x1 + (x2 - x1) * ((t - t1) / (t2 - t1)) else x2) =
          fun _ ↦ x2 := by ext t; simp [heq, hmove]
      rw [hconst]; exact lipschitzWith_const_real x2
  have hmid : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t1 then rb.pos + (x1 - rb.pos) * (t / t1)
                   else if t ≤ t2 then x1 + (x2 - x1) * ((t - t1) / (t2 - t1)) else x2) := by
    by_cases hpos : 0 < t1
    · have hseg : LipschitzWith rb.nnSpeed (fun t : ℝ ↦ rb.pos + (x1 - rb.pos) * (t / t1)) := by
        have h := lipschitzWith_segment rb hpos (by simpa using hinit)
        convert h using 1; ext t; simp
      apply lipschitzWith_ite_le t1 hseg htail
      simp only [div_self hpos.ne', mul_one, h12, ↓reduceIte, sub_self, zero_div, mul_zero,
        add_zero]
      ring
    · have ht0 : t1 = 0 := le_antisymm (not_lt.mp hpos) ht1
      rw [ht0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hinit
      apply lipschitzWith_ite_le t1 (by
        have : (fun t : ℝ ↦ rb.pos + (x1 - rb.pos) * (t / t1)) = fun _ ↦ x1 := by
          ext t; simp [ht0, hinit]
        rw [this]; exact lipschitzWith_const_real x1) htail
      have h02 : 0 ≤ t2 := by linarith
      simp [ht0, hinit, h02]
  apply lipschitzWith_ite_le 0 (lipschitzWith_const_real rb.pos) hmid
  simp [ht1]

/-- Piecewise-linear trajectory visiting leg 1 `(t1, x1) → (t2, x2)` and then leg 2
`(t3, x3) → (t4, x4)` when `t2 ≤ t3` and `|x3 - x2| ≤ rb.speed * (t3 - t2)`. -/
noncomputable def twoLegTraj (rb : Robot) (t1 t2 x1 x2 t3 t4 x3 x4 t : ℝ) : ℝ :=
  if t ≤ t2 then oneLegTraj rb t1 t2 x1 x2 t
  else if t ≤ t3 then x2 + (x3 - x2) * ((t - t2) / (t3 - t2))
  else if t ≤ t4 then x3 + (x4 - x3) * ((t - t3) / (t4 - t3))
  else x4

private theorem twoLegTraj_init (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4 0 = rb.pos := by
  simp [twoLegTraj, le_trans ht1 h12, oneLegTraj_init]

private theorem twoLegTraj_t1 (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (hinit : |x1 - rb.pos| ≤ rb.speed * t1) :
    twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4 t1 = x1 := by
  simp [twoLegTraj, h12, oneLegTraj_t1 rb ht1 hinit]

private theorem twoLegTraj_t2 (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove1 : |x2 - x1| ≤ rb.speed * (t2 - t1)) :
    twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4 t2 = x2 := by
  simp [twoLegTraj, oneLegTraj_t2 rb ht1 h12 hinit hmove1]

private theorem twoLegTraj_t3 (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove1 : |x2 - x1| ≤ rb.speed * (t2 - t1))
    (hbridge : |x3 - x2| ≤ rb.speed * (t3 - t2)) :
    twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4 t3 = x3 := by
  by_cases hle : t3 ≤ t2
  · have ht : t3 = t2 := le_antisymm hle h23
    rw [ht, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hbridge
    rw [ht, twoLegTraj_t2 rb ht1 h12 hinit hmove1, hbridge]
  · have hsub : t3 - t2 ≠ 0 := (sub_pos.mpr (not_le.mp hle)).ne'
    unfold twoLegTraj
    simp only [hle, le_rfl, ↓reduceIte, div_self hsub, mul_one]
    ring

private theorem twoLegTraj_t4 (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4)
    (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove1 : |x2 - x1| ≤ rb.speed * (t2 - t1))
    (hbridge : |x3 - x2| ≤ rb.speed * (t3 - t2))
    (hmove2 : |x4 - x3| ≤ rb.speed * (t4 - t3)) :
    twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4 t4 = x4 := by
  by_cases hle : t4 ≤ t3
  · have ht : t4 = t3 := le_antisymm hle h34
    rw [ht, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hmove2
    rw [ht, twoLegTraj_t3 rb ht1 h12 h23 hinit hmove1 hbridge, hmove2]
  · have hlt : t3 < t4 := not_le.mp hle
    have hgt2 : ¬(t4 ≤ t2) := not_le.mpr (lt_of_le_of_lt h23 hlt)
    have hsub : t4 - t3 ≠ 0 := (sub_pos.mpr hlt).ne'
    unfold twoLegTraj
    simp only [hgt2, hle, le_rfl, ↓reduceIte, div_self hsub, mul_one]
    ring

private theorem twoLegTraj_lip (rb : Robot) {t1 t2 x1 x2 t3 t4 x3 x4 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h34 : t3 ≤ t4)
    (hinit : |x1 - rb.pos| ≤ rb.speed * t1)
    (hmove1 : |x2 - x1| ≤ rb.speed * (t2 - t1))
    (hbridge : |x3 - x2| ≤ rb.speed * (t3 - t2))
    (hmove2 : |x4 - x3| ≤ rb.speed * (t4 - t3)) :
    LipschitzWith rb.nnSpeed (twoLegTraj rb t1 t2 x1 x2 t3 t4 x3 x4) := by
  have htail : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t4 then x3 + (x4 - x3) * ((t - t3) / (t4 - t3)) else x4) := by
    by_cases hlt : t3 < t4
    · apply lipschitzWith_ite_le t4 (lipschitzWith_segment rb hlt hmove2)
        (lipschitzWith_const_real x4)
      have hne : t4 - t3 ≠ 0 := (sub_pos.mpr hlt).ne'
      simp [div_self hne]
    · have heq : t3 = t4 := le_antisymm h34 (not_lt.mp hlt)
      rw [heq, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hmove2
      have hconst : (fun t : ℝ ↦ if t ≤ t4 then x3 + (x4 - x3) * ((t - t3) / (t4 - t3)) else x4) =
          fun _ ↦ x4 := by ext t; simp [heq, hmove2]
      rw [hconst]; exact lipschitzWith_const_real x4
  have hmid : LipschitzWith rb.nnSpeed
      (fun t : ℝ ↦ if t ≤ t3 then x2 + (x3 - x2) * ((t - t2) / (t3 - t2))
                   else if t ≤ t4 then x3 + (x4 - x3) * ((t - t3) / (t4 - t3)) else x4) := by
    by_cases hlt : t2 < t3
    · apply lipschitzWith_ite_le t3 (lipschitzWith_segment rb hlt hbridge) htail
      have hne : t3 - t2 ≠ 0 := (sub_pos.mpr hlt).ne'
      simp [div_self hne, h34]
    · have heq : t2 = t3 := le_antisymm h23 (not_lt.mp hlt)
      rw [heq, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hbridge
      apply lipschitzWith_ite_le t3 (by
        have : (fun t : ℝ ↦ x2 + (x3 - x2) * ((t - t2) / (t3 - t2))) = fun _ ↦ x3 := by
          ext t; simp [heq, hbridge]
        rw [this]; exact lipschitzWith_const_real x3) htail
      simp [heq, hbridge, h34]
  apply lipschitzWith_ite_le t2 (oneLegTraj_lip rb ht1 h12 hinit hmove1) hmid
  rw [oneLegTraj_t2 rb ht1 h12 hinit hmove1]
  simp [h23]

private theorem unique_mem_of_nodup_map_rob {n : ℕ} {l : List (RelayLeg n)}
    (hnd : (l.map (·.rob)).Nodup) {L M : RelayLeg n} (hL : L ∈ l) (hM : M ∈ l)
    (hrob : L.rob = M.rob) : L = M := by
  induction l with
  | nil => cases hL
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hL with rfl | hL' <;> rcases List.mem_cons.mp hM with rfl | hM'
    · rfl
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨M, hM', hrob.symm⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨L, hL', hrob⟩))
    · exact ih hnd.2 hL' hM'

private theorem find?_rob_eq_some {n : ℕ} {l : List (RelayLeg n)}
    (hnd : (l.map (·.rob)).Nodup) {L : RelayLeg n} (hL : L ∈ l) :
    l.find? (fun M ↦ decide (M.rob = L.rob)) = some L := by
  cases h : l.find? (fun M ↦ decide (M.rob = L.rob)) with
  | none =>
    have hfalse := List.find?_eq_none.mp h L hL
    simp at hfalse
  | some M =>
    have hMmem : M ∈ l := List.mem_of_find?_eq_some h
    have hMrob : M.rob = L.rob :=
      of_decide_eq_true (List.find?_some (p := fun M : RelayLeg n ↦ decide (M.rob = L.rob)) h)
    rw [unique_mem_of_nodup_map_rob hnd hMmem hL hMrob]

/-- If a schedule realizes every leg of a nonempty `ValidPlan` from `0` to `(x₁, t₁)`, then it
delivers to `x₁` at time `t₁`. -/
theorem validPlan_delivered_of_traj {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {legs : List (RelayLeg n)} {t₀ x₁ t₁ : ℝ}
    (hplan : ValidPlan r legs 0 t₀ x₁ t₁) (hne : legs ≠ [])
    (htraj : ∀ L ∈ legs, s.traj L.rob L.t1 = L.x1 ∧ s.traj L.rob L.t2 = L.x2) :
    Delivered s x₁ t₁ := by
  have haux : ∀ {l : List (RelayLeg n)} {x₀ t₀ x₁ t₁ : ℝ},
      ValidPlan r l x₀ t₀ x₁ t₁ →
      (∀ L ∈ l, s.traj L.rob L.t1 = L.x1 ∧ s.traj L.rob L.t2 = L.x2) →
      (∃ i, HasMessage s i t₀ ∧ s.traj i t₀ = x₀) →
      Delivered s x₁ t₁ := by
    intro l x₀ t₀ x₁ t₁ hp
    induction hp with
    | nil hx ht _ =>
      intro _ ⟨i, hmi, hxi⟩
      rw [← hx, ← ht]; exact delivered_iff.mpr ⟨i, hmi, hxi⟩
    | @cons L rest _ _ _ _ hx ht hleg _ ih =>
      intro htr ⟨i, hmi, hxi⟩
      have hL := htr L List.mem_cons_self
      rw [← ht] at hmi hxi
      have hmL1 : HasMessage s L.rob L.t1 := .relay hmi (hxi.trans (hx.symm.trans hL.1.symm))
      have hmL2 : HasMessage s L.rob L.t2 := .wait L.rob hleg.2.1 hmL1
      exact ih (fun M hM ↦ htr M (List.mem_cons_of_mem _ hM)) ⟨L.rob, hmL2, hL.2⟩
  cases hplan with
  | nil => exact False.elim (hne rfl)
  | @cons L rest _ _ _ _ hx _ hleg hrest =>
    have hL := htraj L List.mem_cons_self
    have hmL1 : HasMessage s L.rob L.t1 := .source L.rob L.t1 hleg.1 (hL.1.trans hx)
    have hmL2 : HasMessage s L.rob L.t2 := .wait L.rob hleg.2.1 hmL1
    exact haux hrest (fun M hM ↦ htraj M (List.mem_cons_of_mem _ hM)) ⟨L.rob, hmL2, hL.2⟩

/-- Convert two robot-disjoint `ValidPlan`s (one to `+1`, one reflected to `+1`, i.e., to `-1`)
into a genuine `Schedule` solving Broadcast by deadline `T`. -/
theorem plans_disjoint_to_broadcast {n : ℕ} {r : Fin n → Robot} {T tP₀ tN₀ tP₁ tN₁ : ℝ}
    {legsP legsN : List (RelayLeg n)}
    (hP : ValidPlan r legsP 0 tP₀ 1 tP₁) (hN : ValidPlan (reflectRobots r) legsN 0 tN₀ 1 tN₁)
    (hP_le : tP₁ ≤ T) (hN_le : tN₁ ≤ T)
    (hP_nodup : (legsP.map (·.rob)).Nodup) (hN_nodup : (legsN.map (·.rob)).Nodup)
    (hdisj : ∀ L ∈ legsP, ∀ M ∈ legsN, L.rob ≠ M.rob) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  classical
  have hP_ne : legsP ≠ [] := by
    rintro rfl; cases hP with | nil hx _ _ => norm_num at hx
  have hN_ne : legsN ≠ [] := by
    rintro rfl; cases hN with | nil hx _ _ => norm_num at hx
  have hT_nn : 0 ≤ T := le_trans (le_trans hP.time_bounds.1 hP.time_bounds.2) hP_le
  let legsN' : List (RelayLeg n) := legsN.map RelayLeg.reflect
  have hN' : ValidPlan r legsN' 0 tN₀ (-1) tN₁ := by
    have hr := hN.reflect
    simpa [reflectRobots_reflectRobots, neg_zero] using hr
  have hN'_nodup : (legsN'.map (·.rob)).Nodup := by
    simpa [legsN', List.map_map, Function.comp_def, RelayLeg.reflect] using hN_nodup
  let allLegs : List (RelayLeg n) := legsP ++ legsN'
  have hall_nodup : (allLegs.map (·.rob)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hP_nodup, hN'_nodup, ?_⟩
    intro a ha b hb heq
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
    obtain ⟨M', hM', hMb⟩ := List.mem_map.mp hb
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hM'
    exact hdisj L hL M hM (heq.trans hMb.symm)
  have hall_valid : ∀ L ∈ allLegs, ValidLeg r L := fun L hL ↦ by
    rcases List.mem_append.mp hL with h1 | h2
    · exact hP.leg_valid h1
    · exact hN'.leg_valid h2
  let s : Schedule r := {
    traj := fun i t ↦
      match allLegs.find? (fun L ↦ decide (L.rob = i)) with
      | some L => oneLegTraj (r i) L.t1 L.t2 L.x1 L.x2 t
      | none => (r i).pos
    init := fun i ↦ by
      cases h : allLegs.find? (fun L ↦ decide (L.rob = i)) with
      | none => rfl
      | some L => exact oneLegTraj_init (r i) L.t1 L.t2 L.x1 L.x2
    speed_bound := fun i ↦ by
      cases h : allLegs.find? (fun L ↦ decide (L.rob = i)) with
      | none => exact lipschitzWith_const_real (r i).pos
      | some L =>
        have hmem : L ∈ allLegs := List.mem_of_find?_eq_some h
        have hrob : L.rob = i :=
          of_decide_eq_true (List.find?_some (p := fun L : RelayLeg n ↦ decide (L.rob = i)) h)
        have hv := hall_valid L hmem
        subst hrob
        exact oneLegTraj_lip (r L.rob) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 }
  have htraj_all : ∀ L ∈ allLegs, s.traj L.rob L.t1 = L.x1 ∧ s.traj L.rob L.t2 = L.x2 := by
    intro L hL
    have hv := hall_valid L hL
    have hf := find?_rob_eq_some hall_nodup hL
    simp only [s, hf]
    exact ⟨oneLegTraj_t1 (r L.rob) hv.1 hv.2.2.1,
           oneLegTraj_t2 (r L.rob) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2⟩
  refine ⟨s, solvesBroadcast_iff.mpr ⟨hT_nn, ?_, ?_⟩⟩
  · refine ⟨tP₁, hP_le, validPlan_delivered_of_traj hP hP_ne ?_⟩
    intro L hL; exact htraj_all L (List.mem_append_left _ hL)
  · refine ⟨tN₁, hN_le, validPlan_delivered_of_traj hN' ?_ ?_⟩
    · simp [legsN', hN_ne]
    · intro L hL; exact htraj_all L (List.mem_append_right _ hL)

/-- Convert two `ValidPlan`s sharing a single robot `w` (appearing as `LP ∈ legsP` and
`LN ∈ legsN`, with `LP` finishing before `LN` begins and Lipschitz bridge between `LP.x2` and
`-LN.x1`) into a genuine `Schedule` solving Broadcast by deadline `T`. -/
theorem plans_shared_to_broadcast {n : ℕ} {r : Fin n → Robot} {T tP₀ tN₀ tP₁ tN₁ : ℝ}
    {legsP legsN : List (RelayLeg n)} {w : Fin n} {LP LN : RelayLeg n}
    (hP : ValidPlan r legsP 0 tP₀ 1 tP₁) (hN : ValidPlan (reflectRobots r) legsN 0 tN₀ 1 tN₁)
    (hP_le : tP₁ ≤ T) (hN_le : tN₁ ≤ T)
    (hP_nodup : (legsP.map (·.rob)).Nodup) (hN_nodup : (legsN.map (·.rob)).Nodup)
    (hLP_mem : LP ∈ legsP) (hLP_rob : LP.rob = w)
    (hLN_mem : LN ∈ legsN) (hLN_rob : LN.rob = w)
    (hdisj : ∀ L ∈ legsP, ∀ M ∈ legsN, L.rob = M.rob → L.rob = w)
    (h23 : LP.t2 ≤ LN.t1) (hbridge : |-LN.x1 - LP.x2| ≤ (r w).speed * (LN.t1 - LP.t2)) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  classical
  have hP_ne : legsP ≠ [] := List.ne_nil_of_mem hLP_mem
  have hN_ne : legsN ≠ [] := List.ne_nil_of_mem hLN_mem
  have hT_nn : 0 ≤ T := le_trans (le_trans hP.time_bounds.1 hP.time_bounds.2) hP_le
  let legsN' : List (RelayLeg n) := legsN.map RelayLeg.reflect
  have hN' : ValidPlan r legsN' 0 tN₀ (-1) tN₁ := by
    have hr := hN.reflect
    simpa [reflectRobots_reflectRobots, neg_zero] using hr
  have hN'_nodup : (legsN'.map (·.rob)).Nodup := by
    simpa [legsN', List.map_map, Function.comp_def, RelayLeg.reflect] using hN_nodup
  have hvLP : ValidLeg r LP := hP.leg_valid hLP_mem
  have hvLN' : ValidLeg r LN.reflect := hN'.leg_valid (List.mem_map.mpr ⟨LN, hLN_mem, rfl⟩)
  let otherLegs : List (RelayLeg n) :=
    (legsP.filter (fun L ↦ decide (L.rob ≠ w))) ++ (legsN'.filter (fun L ↦ decide (L.rob ≠ w)))
  have hother_nodup : (otherLegs.map (·.rob)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have hsub : (legsP.filter (fun L ↦ decide (L.rob ≠ w))).Sublist legsP := List.filter_sublist
      exact hP_nodup.sublist (hsub.map _)
    · have hsub : (legsN'.filter (fun L ↦ decide (L.rob ≠ w))).Sublist legsN' := List.filter_sublist
      exact hN'_nodup.sublist (hsub.map _)
    · intro a ha b hb heq
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
      obtain ⟨M', hM', hMb⟩ := List.mem_map.mp hb
      have hLf := List.mem_filter.mp hL
      have hM'f := List.mem_filter.mp hM'
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hM'f.1
      have hneq : L.rob ≠ w := of_decide_eq_true hLf.2
      exact hneq (hdisj L hLf.1 M hM (heq.trans hMb.symm))
  have hother_valid : ∀ L ∈ otherLegs, ValidLeg r L := fun L hL ↦ by
    rcases List.mem_append.mp hL with h1 | h2
    · exact hP.leg_valid (List.mem_filter.mp h1).1
    · exact hN'.leg_valid (List.mem_filter.mp h2).1
  have hv1 : 0 ≤ LP.t1 ∧ LP.t1 ≤ LP.t2 ∧ |LP.x1 - (r w).pos| ≤ (r w).speed * LP.t1 ∧
      |LP.x2 - LP.x1| ≤ (r w).speed * (LP.t2 - LP.t1) := by rwa [← hLP_rob]
  have hv2 : LN.t1 ≤ LN.t2 ∧ |-LN.x2 - -LN.x1| ≤ (r w).speed * (LN.t2 - LN.t1) := by
    have := hvLN'; simp only [RelayLeg.reflect, hLN_rob] at this
    exact ⟨this.2.1, this.2.2.2⟩
  let s : Schedule r := {
    traj := fun i t ↦
      if i = w then
        twoLegTraj (r w) LP.t1 LP.t2 LP.x1 LP.x2 LN.t1 LN.t2 (-LN.x1) (-LN.x2) t
      else
        match otherLegs.find? (fun L ↦ decide (L.rob = i)) with
        | some L => oneLegTraj (r i) L.t1 L.t2 L.x1 L.x2 t
        | none => (r i).pos
    init := fun i ↦ by
      by_cases hiw : i = w
      · simp only [hiw, ↓reduceIte]
        exact twoLegTraj_init (r w) hv1.1 hv1.2.1
      · simp only [hiw, ↓reduceIte]
        cases h : otherLegs.find? (fun L ↦ decide (L.rob = i)) with
        | none => rfl
        | some L => exact oneLegTraj_init (r i) L.t1 L.t2 L.x1 L.x2
    speed_bound := fun i ↦ by
      by_cases hiw : i = w
      · simp only [hiw, ↓reduceIte]
        exact twoLegTraj_lip (r w) hv1.1 hv1.2.1 h23 hv2.1 hv1.2.2.1 hv1.2.2.2 hbridge hv2.2
      · simp only [hiw, ↓reduceIte]
        cases h : otherLegs.find? (fun L ↦ decide (L.rob = i)) with
        | none => exact lipschitzWith_const_real (r i).pos
        | some L =>
          have hmem : L ∈ otherLegs := List.mem_of_find?_eq_some h
          have hrob : L.rob = i :=
            of_decide_eq_true (List.find?_some (p := fun L : RelayLeg n ↦ decide (L.rob = i)) h)
          have hv := hother_valid L hmem
          subst hrob
          exact oneLegTraj_lip (r L.rob) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 }
  refine ⟨s, solvesBroadcast_iff.mpr ⟨hT_nn, ?_, ?_⟩⟩
  · refine ⟨tP₁, hP_le, validPlan_delivered_of_traj hP hP_ne ?_⟩
    intro L hL
    by_cases hLw : L.rob = w
    · have hLeq : L = LP := unique_mem_of_nodup_map_rob hP_nodup hL hLP_mem (hLw.trans hLP_rob.symm)
      subst hLeq
      simp only [s, hLP_rob, ↓reduceIte]
      exact ⟨twoLegTraj_t1 (r w) hv1.1 hv1.2.1 hv1.2.2.1,
             twoLegTraj_t2 (r w) hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2⟩
    · have hmem : L ∈ otherLegs :=
        List.mem_append_left _ (List.mem_filter.mpr ⟨hL, decide_eq_true hLw⟩)
      have hv := hother_valid L hmem
      simp only [s, hLw, ↓reduceIte, find?_rob_eq_some hother_nodup hmem]
      exact ⟨oneLegTraj_t1 (r L.rob) hv.1 hv.2.2.1,
             oneLegTraj_t2 (r L.rob) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2⟩
  · refine ⟨tN₁, hN_le, validPlan_delivered_of_traj hN' (by simp [legsN', hN_ne]) ?_⟩
    intro L hL
    by_cases hLw : L.rob = w
    · have hLeq : L = LN.reflect :=
        unique_mem_of_nodup_map_rob hN'_nodup hL (List.mem_map.mpr ⟨LN, hLN_mem, rfl⟩)
          (hLw.trans hLN_rob.symm)
      subst hLeq
      simp only [s, RelayLeg.reflect, hLN_rob, ↓reduceIte]
      exact ⟨twoLegTraj_t3 (r w) hv1.1 hv1.2.1 h23 hv1.2.2.1 hv1.2.2.2 hbridge,
             twoLegTraj_t4 (r w) hv1.1 hv1.2.1 h23 hv2.1 hv1.2.2.1 hv1.2.2.2 hbridge hv2.2⟩
    · have hmem : L ∈ otherLegs :=
        List.mem_append_right _ (List.mem_filter.mpr ⟨hL, decide_eq_true hLw⟩)
      have hv := hother_valid L hmem
      simp only [s, hLw, ↓reduceIte, find?_rob_eq_some hother_nodup hmem]
      exact ⟨oneLegTraj_t1 (r L.rob) hv.1 hv.2.2.1,
             oneLegTraj_t2 (r L.rob) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2⟩

/-- Extract a `ValidPlan` from any `RelayChain` `c` on a schedule `s`. -/
theorem relayChain_to_validPlan {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) :
    ∃ legs : List (RelayLeg n),
      ValidPlan r legs 0 (c.tStart 0) (s.traj c.lastRobot c.endTime) c.endTime ∧
      legs.map (·.rob) = (List.finRange (c.len + 1)).map c.rob ∧
      ∀ k : Fin (c.len + 1),
        ∃ L ∈ legs, L.rob = c.rob k ∧ L.t1 = c.tStart k ∧ L.t2 = c.tEnd k ∧
          L.x1 = s.traj (c.rob k) (c.tStart k) ∧ L.x2 = s.traj (c.rob k) (c.tEnd k) := by
  let legOf : Fin (c.len + 1) → RelayLeg n := fun k ↦
    { rob := c.rob k, t1 := c.tStart k, t2 := c.tEnd k,
      x1 := s.traj (c.rob k) (c.tStart k), x2 := s.traj (c.rob k) (c.tEnd k) }
  have hleg_valid : ∀ k : Fin (c.len + 1), ValidLeg r (legOf k) := fun k ↦ by
    refine ⟨le_trans c.start_nonneg (c.tStart_mono (Fin.zero_le k)), c.leg_le k, ?_, ?_⟩
    · exact s.abs_sub_init_le (c.rob k) (le_trans c.start_nonneg (c.tStart_mono (Fin.zero_le k)))
    · have h := (s.speed_bound (c.rob k)).dist_le_mul (c.tEnd k) (c.tStart k)
      rw [Real.dist_eq, Real.dist_eq, Robot.coe_nnSpeed,
        abs_of_nonneg (sub_nonneg.mpr (c.leg_le k))] at h
      exact h
  -- Build plans from index `k` to `c.len` by downward induction on `c.len - k`.
  have haux : ∀ d (k : Fin (c.len + 1)), k.val + d = c.len →
      ∃ legs : List (RelayLeg n),
        ValidPlan r legs (s.traj (c.rob k) (c.tStart k)) (c.tStart k)
          (s.traj c.lastRobot c.endTime) c.endTime ∧
        legs = ((List.finRange (c.len + 1)).drop k.val).map legOf := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkl : k = Fin.last c.len := Fin.ext (by simp [Fin.last]; omega)
      have hdrop : (List.finRange (c.len + 1)).drop k.val = [k] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          simp only [List.getElem_drop, List.getElem_finRange, List.getElem_singleton]
          exact Fin.ext (by simp)
      refine ⟨[legOf k], ?_, by rw [hdrop]; rfl⟩
      rw [hkl]
      exact .cons rfl rfl (hleg_valid (Fin.last c.len))
        (.nil rfl rfl (c.tEnd_nonneg (Fin.last c.len)))
    | succ d ih =>
      intro k hk
      let k' : Fin (c.len + 1) := ⟨k.val + 1, by omega⟩
      obtain ⟨rest, hrest, hrest_eq⟩ := ih k' (by simp [k']; omega)
      have hlt : k.val < c.len := by omega
      have htl : c.tStart k' = c.tEnd k := (c.time_link ⟨k.val, hlt⟩).symm
      have hpl : s.traj (c.rob k') (c.tStart k') = s.traj (c.rob k) (c.tEnd k) := by
        have hp := c.pos_link ⟨k.val, hlt⟩
        have hc1 : (⟨k.val, hlt⟩ : Fin c.len).castSucc = k := Fin.ext rfl
        have hc2 : (⟨k.val, hlt⟩ : Fin c.len).succ = k' := Fin.ext rfl
        rw [hc1, hc2] at hp
        exact hp.symm
      have hdrop : (List.finRange (c.len + 1)).drop k.val =
          k :: (List.finRange (c.len + 1)).drop k'.val := by
        have hlen : k.val < (List.finRange (c.len + 1)).length := by
          rw [List.length_finRange]; exact k.isLt
        rw [List.drop_eq_getElem_cons hlen]
        have hget : (List.finRange (c.len + 1))[k.val] = k := by
          simp only [List.getElem_finRange]
          exact Fin.ext rfl
        rw [hget]
      refine ⟨legOf k :: rest, ?_, by rw [hdrop, List.map_cons, hrest_eq]⟩
      rw [hpl, htl] at hrest
      exact .cons rfl rfl (hleg_valid k) hrest
  obtain ⟨legs, hplan, hlegs_eq⟩ := haux c.len 0 (by simp)
  rw [c.start_at_zero] at hplan
  refine ⟨legs, hplan, ?_, ?_⟩
  · rw [hlegs_eq, Fin.val_zero, List.drop_zero, List.map_map]
    rfl
  · intro k
    refine ⟨legOf k, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [hlegs_eq, Fin.val_zero, List.drop_zero]
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

/-- Simplify any `ValidPlan` to a `ValidPlan` on a subset of its robots whose speeds are strictly
increasing: if `L₁` hands off to a no-faster robot `L₂` (`v(L₂) ≤ v(L₁)`), `L₁` absorbs `L₂`. -/
theorem validPlan_strict_speeds {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ x₁ t₁ : ℝ} (h : ValidPlan r legs x₀ t₀ x₁ t₁) :
    ∃ legs' : List (RelayLeg n),
      ValidPlan r legs' x₀ t₀ x₁ t₁ ∧
      (∀ L ∈ legs', ∃ M ∈ legs, L.rob = M.rob) ∧
      (legs'.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) := by
  induction legs generalizing x₀ t₀ with
  | nil =>
    cases h with
    | nil hx ht hnn => exact ⟨[], .nil hx ht hnn, (fun _ hM ↦ nomatch hM), List.Pairwise.nil⟩
  | cons L rest ih =>
    cases h with
    | cons hx ht hleg hrest =>
      obtain ⟨rest', hrest', hsub, hpw⟩ := ih hrest
      have habsorb : ∀ (L₀ : RelayLeg n) (l : List (RelayLeg n)),
          ValidLeg r L₀ → ValidPlan r l L₀.x2 L₀.t2 x₁ t₁ →
          (∀ M ∈ l, ∃ N ∈ rest, M.rob = N.rob) →
          (l.map (fun M ↦ (r M.rob).speed)).Pairwise (· < ·) →
          (L₀.rob = L.rob) →
          ∃ legs' : List (RelayLeg n),
            ValidPlan r legs' L₀.x1 L₀.t1 x₁ t₁ ∧
            (∀ M ∈ legs', ∃ N ∈ L :: rest, M.rob = N.rob) ∧
            (legs'.map (fun M ↦ (r M.rob).speed)).Pairwise (· < ·) := by
        intro L₀ l
        induction l generalizing L₀ with
        | nil =>
          intro hL₀ hl _ _ hrob
          cases hl with
          | nil hx' ht' _ =>
            refine ⟨[L₀], .cons rfl rfl hL₀ (.nil hx' ht' (le_trans hL₀.1 hL₀.2.1)), ?_, by simp⟩
            intro M hM
            rcases List.mem_singleton.mp hM with rfl
            exact ⟨L, List.mem_cons_self, hrob⟩
        | cons M tl ih_a =>
          intro hL₀ hl hsub' hpw' hrob
          cases hl with
          | cons hxM htM hM htl =>
            by_cases hv : (r L₀.rob).speed < (r M.rob).speed
            · refine ⟨L₀ :: M :: tl, .cons rfl rfl hL₀ (.cons hxM htM hM htl), ?_, ?_⟩
              · intro K hK
                rcases List.mem_cons.mp hK with rfl | hK'
                · exact ⟨L, List.mem_cons_self, hrob⟩
                · obtain ⟨N, hN, hKN⟩ := hsub' K hK'
                  exact ⟨N, List.mem_cons_of_mem _ hN, hKN⟩
              · rw [List.map_cons, List.pairwise_cons]
                refine ⟨?_, hpw'⟩
                intro y hy
                rw [List.map_cons, List.pairwise_cons] at hpw'
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hv
                · exact lt_trans hv (hpw'.1 y hy')
            · have hle : (r M.rob).speed ≤ (r L₀.rob).speed := not_lt.mp hv
              let L₁ : RelayLeg n :=
                { rob := L₀.rob, t1 := L₀.t1, t2 := M.t2, x1 := L₀.x1, x2 := M.x2 }
              have hL₁ : ValidLeg r L₁ := by
                refine ⟨hL₀.1, le_trans hL₀.2.1 (htM ▸ hM.2.1), hL₀.2.2.1, ?_⟩
                have htri : |M.x2 - L₀.x1| ≤ |M.x2 - M.x1| + |M.x1 - L₀.x1| := by
                  have : M.x2 - L₀.x1 = (M.x2 - M.x1) + (M.x1 - L₀.x1) := by ring
                  rw [this]; exact abs_add_le _ _
                have hMmove : |M.x2 - M.x1| ≤ (r L₀.rob).speed * (M.t2 - M.t1) :=
                  le_trans hM.2.2.2 (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hM.2.1))
                have h1 : |M.x1 - L₀.x1| ≤ (r L₀.rob).speed * (M.t1 - L₀.t1) := by
                  rw [hxM, htM]; exact hL₀.2.2.2
                have : (r L₀.rob).speed * (M.t2 - L₀.t1) =
                    (r L₀.rob).speed * (M.t2 - M.t1) + (r L₀.rob).speed * (M.t1 - L₀.t1) := by ring
                linarith
              rw [List.map_cons, List.pairwise_cons] at hpw'
              exact ih_a L₁ hL₁ htl (fun K hK ↦ hsub' K (List.mem_cons_of_mem _ hK)) hpw'.2 hrob
      rw [← hx, ← ht]
      exact habsorb L rest' hleg hrest' hsub hpw rfl

/-! ### Part 2: `O(n^2)` Insertion Sort in `TimeM ℕ` -/

/-- Insert an element into a sorted list using comparator `le`, ticking 1 per comparison. -/
def insM {α : Type*} (le : α → α → Bool) (x : α) : List α → TimeM ℕ (List α)
  | [] => TimeM.tick 1 >>= fun _ ↦ pure [x]
  | y :: ys =>
    TimeM.tick 1 >>= fun _ ↦
    if le x y then pure (x :: y :: ys)
    else insM le x ys >>= fun zs ↦ pure (y :: zs)

/-- Insertion sort in `TimeM ℕ`. -/
def insSortM {α : Type*} (le : α → α → Bool) : List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: xs => insSortM le xs >>= fun ys ↦ insM le x ys

private theorem insM_perm {α : Type*} (le : α → α → Bool) (x : α) (l : List α) :
    (insM le x l).ret.Perm (x :: l) := by
  induction l with
  | nil => simp [insM]
  | cons y ys ih =>
    unfold insM
    by_cases h : le x y = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

/-- `insSortM` returns a permutation of the input list. -/
theorem insSortM_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (insSortM le l).ret.Perm l := by
  induction l with
  | nil => simp [insSortM]
  | cons x xs ih =>
    simp only [insSortM, TimeM.ret_bind]
    exact (insM_perm le x (insSortM le xs).ret).trans (ih.cons x)

private theorem insM_time {α : Type*} (le : α → α → Bool) (x : α) (l : List α) :
    (insM le x l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [insM]
  | cons y ys ih =>
    unfold insM
    by_cases h : le x y = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, List.length_cons]
      omega

/-- `insSortM` runs in `O(n^2)` time (`≤ l.length * l.length + l.length`). -/
theorem insSortM_time {α : Type*} (le : α → α → Bool) (l : List α) :
    (insSortM le l).time ≤ l.length * l.length + l.length := by
  induction l with
  | nil => simp [insSortM]
  | cons x xs ih =>
    simp only [insSortM, TimeM.time_bind, List.length_cons]
    have hlen : (insSortM le xs).ret.length = xs.length := (insSortM_perm le xs).length_eq
    have h1 := insM_time le x (insSortM le xs).ret
    rw [hlen] at h1
    nlinarith

private theorem insM_pairwise {α : Type*} {le : α → α → Bool}
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (x : α) {l : List α} (hl : l.Pairwise (fun a b ↦ le a b = true)) :
    (insM le x l).ret.Pairwise (fun a b ↦ le a b = true) := by
  induction l with
  | nil => simp [insM]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insM
    by_cases h : le x y = true
    · simp only [h, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
      refine ⟨?_, hl.1, hl.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact htrans x y z h (hl.1 z hz')
    · simp only [h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hmem : z ∈ x :: ys := (insM_perm le x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hz'
      · exact (htot z y).resolve_left h
      · exact hl.1 z hz'

/-- `insSortM` produces a pairwise-sorted list for any total transitive comparator `le`. -/
theorem insSortM_pairwise {α : Type*} {le : α → α → Bool}
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (l : List α) :
    (insSortM le l).ret.Pairwise (fun a b ↦ le a b = true) := by
  induction l with
  | nil => simp [insSortM]
  | cons x xs ih =>
    simp only [insSortM, TimeM.ret_bind]
    exact insM_pairwise htot htrans x ih

/-! ### Part 3: Backward Pony Express Front (`bpeStep`, `bpeScan`, `bpeChain`, `bpeTargetsM`) -/

/-- One backward Pony Express update step for robot `rb` on `[0, 1]` given current backward front
target `(x, t)`. -/
noncomputable def bpeStep (rb : Robot) (st : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < st.1 ∧ rb.pos - rb.speed * st.2 ≤ st.1 ∧ st.1 ≤ rb.pos + rb.speed * st.2 then
    let tNew := (rb.pos - st.1 + rb.speed * st.2) / (2 * rb.speed)
    let xNew := (rb.pos + st.1 - rb.speed * st.2) / 2
    if xNew ≤ 0 then (0, st.2 - st.1 / rb.speed) else (xNew, tNew)
  else st

/-- Pure backward Pony Express scan over an ordered list of robot indices. -/
noncomputable def bpeScan {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) (T : ℝ) : ℝ × ℝ :=
  ord.foldl (fun st i ↦ bpeStep (r i) st) (1, T)

theorem bpeScan_nil {n : ℕ} (r : Fin n → Robot) (T : ℝ) : bpeScan r [] T = (1, T) := by
  rfl

theorem bpeScan_append {n : ℕ} (r : Fin n → Robot) (l₁ l₂ : List (Fin n)) (T : ℝ) :
    bpeScan r (l₁ ++ l₂) T = l₂.foldl (fun st i ↦ bpeStep (r i) st) (bpeScan r l₁ T) := by
  simp [bpeScan, List.foldl_append]

theorem bpeScan_concat {n : ℕ} (r : Fin n → Robot) (l : List (Fin n)) (i : Fin n) (T : ℝ) :
    bpeScan r (l ++ [i]) T = bpeStep (r i) (bpeScan r l T) := by
  simp [bpeScan]

private theorem bpeStep_bounds (rb : Robot) {st : ℝ × ℝ} {T : ℝ}
    (hx0 : 0 ≤ st.1) (hx1 : st.1 ≤ 1) (ht0 : 0 ≤ st.2) (htT : st.2 ≤ T) :
    let st' := bpeStep rb st
    0 ≤ st'.1 ∧ st'.1 ≤ st.1 ∧ st'.1 ≤ 1 ∧ 0 ≤ st'.2 ∧ st'.2 ≤ st.2 ∧ st'.2 ≤ T := by
  have hv := rb.speed_pos
  unfold bpeStep
  by_cases hcond : 0 < st.1 ∧ rb.pos - rb.speed * st.2 ≤ st.1 ∧ st.1 ≤ rb.pos + rb.speed * st.2
  · simp only [hcond, and_self, ↓reduceIte]
    set tNew := (rb.pos - st.1 + rb.speed * st.2) / (2 * rb.speed)
    set xNew := (rb.pos + st.1 - rb.speed * st.2) / 2
    by_cases hxle : xNew ≤ 0
    · simp only [hxle, ↓reduceIte]
      have hdiv_le : st.1 / rb.speed ≤ st.2 := by
        rw [div_le_iff₀ hv]; simp only [xNew] at hxle; linarith
      have hdiv_nn : 0 ≤ st.1 / rb.speed := div_nonneg hx0 hv.le
      exact ⟨le_rfl, hx0, zero_le_one, by linarith, by linarith, by linarith⟩
    · simp only [hxle, ↓reduceIte]
      have hxNew_pos : 0 < xNew := not_le.mp hxle
      have htNew_nn : 0 ≤ tNew := div_nonneg (by linarith) (by linarith)
      have htNew_le : tNew ≤ st.2 := by
        rw [show tNew = (rb.pos - st.1 + rb.speed * st.2) / (2 * rb.speed) from rfl,
          div_le_iff₀ (by linarith)]
        linarith
      have hxNew_le : xNew ≤ st.1 := by simp only [xNew]; linarith
      exact ⟨hxNew_pos.le, hxNew_le, le_trans hxNew_le hx1, htNew_nn, htNew_le,
        le_trans htNew_le htT⟩
  · simp only [hcond, ↓reduceIte]
    exact ⟨hx0, le_rfl, hx1, ht0, le_rfl, htT⟩

/-- Basic range bounds for `bpeScan`: `0 ≤ x ≤ 1` and `0 ≤ t ≤ T`. -/
theorem bpeScan_bounds {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    (hT : 0 ≤ T) :
    let st := bpeScan r ord T
    0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ T := by
  induction ord using List.reverseRecOn with
  | nil => exact ⟨zero_le_one, le_rfl, hT, le_rfl⟩
  | append_singleton l i ih =>
    rw [bpeScan_concat]
    have hstep := bpeStep_bounds (r i) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
    exact ⟨hstep.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.2⟩

/-- Active backward relay chain built in lockstep with `bpeScan`, replacing the head leg whenever
a same-speed robot improves `(x, t)` so that speeds remain strictly increasing. -/
noncomputable def bpeChainStep {n : ℕ} (r : Fin n → Robot)
    (acc : (ℝ × ℝ) × List (RelayLeg n)) (i : Fin n) : (ℝ × ℝ) × List (RelayLeg n) :=
  let st := acc.1
  let legs := acc.2
  let rb := r i
  if 0 < st.1 ∧ rb.pos - rb.speed * st.2 ≤ st.1 ∧ st.1 ≤ rb.pos + rb.speed * st.2 then
    let tNew := (rb.pos - st.1 + rb.speed * st.2) / (2 * rb.speed)
    let xNew := (rb.pos + st.1 - rb.speed * st.2) / 2
    let st' := if xNew ≤ 0 then (0, st.2 - st.1 / rb.speed) else (xNew, tNew)
    match legs with
    | L :: rest =>
      if (r L.rob).speed = rb.speed then
        (st', { rob := i, t1 := st'.2, t2 := L.t2, x1 := st'.1, x2 := L.x2 } :: rest)
      else
        (st', { rob := i, t1 := st'.2, t2 := st.2, x1 := st'.1, x2 := st.1 } :: L :: rest)
    | [] => (st', [{ rob := i, t1 := st'.2, t2 := st.2, x1 := st'.1, x2 := st.1 }])
  else acc

/-- Full backward chain computed along `ord`. -/
noncomputable def bpeChain {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) (T : ℝ) :
    List (RelayLeg n) :=
  (ord.foldl (bpeChainStep r) ((1, T), [])).2

private theorem bpeChain_fst {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) (T : ℝ) :
    (ord.foldl (bpeChainStep r) ((1, T), [])).1 = bpeScan r ord T := by
  induction ord using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bpeScan_concat, ← ih]
    set acc := l.foldl (bpeChainStep r) ((1, T), [])
    unfold bpeChainStep bpeStep
    by_cases hcond : 0 < acc.1.1 ∧ (r i).pos - (r i).speed * acc.1.2 ≤ acc.1.1 ∧
        acc.1.1 ≤ (r i).pos + (r i).speed * acc.1.2
    · simp only [hcond, and_self, ↓reduceIte]
      cases acc.2 with
      | nil => rfl
      | cons L rest => by_cases hv : (r L.rob).speed = (r i).speed <;> simp [hv]
    · simp only [hcond, ↓reduceIte]

private theorem bpeChain_concat {n : ℕ} (r : Fin n → Robot) (l : List (Fin n))
    (i : Fin n) (T : ℝ) :
    bpeChain r (l ++ [i]) T = (bpeChainStep r (bpeScan r l T, bpeChain r l T) i).2 := by
  simp only [bpeChain, List.foldl_append, List.foldl_cons, List.foldl_nil, ← bpeChain_fst]

/-- Exact specification of `bpeChain` when `ord` is `Nodup` and sorted by decreasing speed:
it forms a `ValidPlan` from `(x, t) = bpeScan r ord T` to `(1, T)` on distinct robots of `ord`
with strictly increasing speeds, exact rightward velocity `x2 - x1 = v * (t2 - t1)`, and every
leg's endpoint `(L.x2, L.t2)` equals `bpeScan r (ord.filter (v(L.rob) < v_·)) T`. -/
theorem bpeChain_spec {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    (hpos : ∀ i ∈ ord, 0 ≤ (r i).pos) (hnodup : ord.Nodup)
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) (hT : 0 ≤ T) :
    let st := bpeScan r ord T
    let legs := bpeChain r ord T
    ValidPlan r legs st.1 st.2 1 T ∧
    (∀ L ∈ legs, L.rob ∈ ord) ∧
    (legs.map (·.rob)).Nodup ∧
    (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) ∧
    (∀ L ∈ legs,
      L.x2 - L.x1 = (r L.rob).speed * (L.t2 - L.t1) ∧
      0 ≤ L.x1 ∧ (L.x1 = 0 ∨ L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1) ∧
      L.x2 = (bpeScan r (ord.filter (fun j ↦ (r L.rob).speed < (r j).speed)) T).1 ∧
      L.t2 = (bpeScan r (ord.filter (fun j ↦ (r L.rob).speed < (r j).speed)) T).2) ∧
    (∀ v : ℝ, (∀ L ∈ legs, v < (r L.rob).speed) →
      bpeScan r ord T = bpeScan r (ord.filter (fun j ↦ v < (r j).speed)) T) := by
  induction ord using List.reverseRecOn with
  | nil =>
    refine ⟨.nil rfl rfl hT, (fun _ h ↦ nomatch h), List.nodup_nil, List.Pairwise.nil,
      (fun _ h ↦ nomatch h), fun _ _ ↦ rfl⟩
  | append_singleton l i ih =>
    have hl_pos : ∀ j ∈ l, 0 ≤ (r j).pos := fun j hj ↦ hpos j (List.mem_append_left _ hj)
    have hi_pos : 0 ≤ (r i).pos := hpos i (List.mem_append_right _ List.mem_cons_self)
    have hl_nodup : l.Nodup := (List.nodup_append.mp hnodup).1
    have hi_not_l : i ∉ l := fun hmem ↦
      (List.nodup_append.mp hnodup).2.2 i hmem i List.mem_cons_self rfl
    have hsort_app := List.pairwise_append.mp hsort
    have hl_sort : l.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hsort_app.1
    have hi_le_l : ∀ j ∈ l, (r i).speed ≤ (r j).speed := fun j hj ↦
      hsort_app.2.2 j hj i List.mem_cons_self
    obtain ⟨hplan, hmem, hnd, hpw, hlegs_eq, hfilt_all⟩ := ih hl_pos hl_nodup hl_sort
    have hfilt_eq : ∀ j ∈ l, (l ++ [i]).filter (fun k ↦ (r j).speed < (r k).speed) =
        l.filter (fun k ↦ (r j).speed < (r k).speed) := by
      intro j hj
      rw [List.filter_append, List.filter_cons, List.filter_nil]
      have hnot : ¬((r j).speed < (r i).speed) := not_lt.mpr (hi_le_l j hj)
      simp [hnot]
    have hst_bd := bpeScan_bounds (r := r) (ord := l) hT
    dsimp only
    rw [bpeChain_concat, bpeScan_concat]
    set st := bpeScan r l T
    set legs := bpeChain r l T
    have hv := (r i).speed_pos
    unfold bpeChainStep bpeStep
    dsimp only
    by_cases hcond : 0 < st.1 ∧ (r i).pos - (r i).speed * st.2 ≤ st.1 ∧
        st.1 ≤ (r i).pos + (r i).speed * st.2
    · simp only [hcond, and_self, ↓reduceIte]
      set tNew := ((r i).pos - st.1 + (r i).speed * st.2) / (2 * (r i).speed)
      set xNew := ((r i).pos + st.1 - (r i).speed * st.2) / 2
      set st' := if xNew ≤ 0 then (0, st.2 - st.1 / (r i).speed) else (xNew, tNew)
      have hst'_spec : 0 ≤ st'.2 ∧ st'.2 ≤ st.2 ∧
          |st'.1 - (r i).pos| ≤ (r i).speed * st'.2 ∧
          st.1 - st'.1 = (r i).speed * (st.2 - st'.2) ∧
          0 ≤ st'.1 ∧ (st'.1 = 0 ∨ st'.1 = (r i).pos - (r i).speed * st'.2) := by
        by_cases hxle : xNew ≤ 0
        · simp only [st', hxle, ↓reduceIte]
          have hdiv_le : st.1 / (r i).speed ≤ st.2 := by
            rw [div_le_iff₀ hv]; simp only [xNew] at hxle; linarith
          have hdiv_nn : 0 ≤ st.1 / (r i).speed := div_nonneg hst_bd.1 hv.le
          have hmul : (r i).speed * (st.2 - st.1 / (r i).speed) =
              (r i).speed * st.2 - st.1 := by field_simp [hv.ne']
          refine ⟨by linarith, by linarith, ?_, ?_, le_rfl, Or.inl trivial⟩
          · rw [zero_sub, abs_neg, abs_of_nonneg hi_pos, hmul]
            simp only [xNew] at hxle; linarith
          · field_simp [hv.ne']; ring
        · simp only [st', hxle, ↓reduceIte]
          have ht_nn : 0 ≤ tNew := div_nonneg (by linarith) (by linarith)
          have ht_le : tNew ≤ st.2 := by
            rw [show tNew = ((r i).pos - st.1 + (r i).speed * st.2) / (2 * (r i).speed) from rfl,
              div_le_iff₀ (by linarith)]
            linarith
          have h1 : xNew - (r i).pos = -((r i).speed * tNew) := by
            simp only [xNew, tNew]; field_simp [hv.ne']; ring
          have h2 : st.1 - xNew = (r i).speed * (st.2 - tNew) := by
            simp only [xNew, tNew]; field_simp [hv.ne']; ring
          refine ⟨ht_nn, ht_le, ?_, h2, (not_le.mp hxle).le, Or.inr (by linarith)⟩
          rw [h1, abs_neg, abs_of_nonneg (mul_nonneg hv.le ht_nn)]
      have hLnew_leg : ValidLeg r { rob := i, t1 := st'.2, t2 := st.2, x1 := st'.1, x2 := st.1 } :=
        ⟨hst'_spec.1, hst'_spec.2.1, hst'_spec.2.2.1, by
          rw [hst'_spec.2.2.2.1, abs_of_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hst'_spec.2.1))]⟩
      have hi_filt : (l ++ [i]).filter (fun j ↦ (r i).speed < (r j).speed) =
          l.filter (fun j ↦ (r i).speed < (r j).speed) := by
        rw [List.filter_append, List.filter_cons, List.filter_nil]; simp
      have hfilt_gt : ∀ v : ℝ, v < (r i).speed →
          (l ++ [i]).filter (fun j ↦ v < (r j).speed) = l ++ [i] := by
        intro v hvlt
        apply List.filter_eq_self.mpr
        intro j hj
        simp only [decide_eq_true_eq]
        rcases List.mem_append.mp hj with hjl | hjr
        · exact lt_of_lt_of_le hvlt (hi_le_l j hjl)
        · rw [List.mem_singleton.mp hjr]; exact hvlt
      cases hlegs_case : legs with
      | nil =>
        have hst_filt : st = bpeScan r (l.filter (fun j ↦ (r i).speed < (r j).speed)) T :=
          hfilt_all (r i).speed (fun _ h ↦ by rw [hlegs_case] at h; cases h)
        refine ⟨.cons rfl rfl hLnew_leg (hlegs_case ▸ hplan), ?_, by simp, by simp, ?_, ?_⟩
        · intro L hL
          rw [List.mem_singleton.mp hL]
          exact List.mem_append_right _ List.mem_cons_self
        · intro L hL
          rw [List.mem_singleton.mp hL, hi_filt]
          exact ⟨hst'_spec.2.2.2.1, hst'_spec.2.2.2.2.1, hst'_spec.2.2.2.2.2,
            congrArg Prod.fst hst_filt, congrArg Prod.snd hst_filt⟩
        · intro v hv_all
          have hvlt : v < (r i).speed := hv_all _ List.mem_cons_self
          rw [hfilt_gt v hvlt, bpeScan_concat, show bpeScan r l T = st from rfl]
          simp only [bpeStep, hcond, and_self, ↓reduceIte, st']; rfl
      | cons L rest =>
        rw [hlegs_case] at hplan hmem hnd hpw hlegs_eq hfilt_all
        have hL_in_l : L.rob ∈ l := hmem L List.mem_cons_self
        have hL_ge : (r i).speed ≤ (r L.rob).speed := hi_le_l L.rob hL_in_l
        by_cases hveq : (r L.rob).speed = (r i).speed
        · simp only [hveq, ↓reduceIte]
          cases hplan with
          | cons hxL htL hL_leg hrest_plan =>
            have hL_spec := hlegs_eq L List.mem_cons_self
            let L' : RelayLeg n := { rob := i, t1 := st'.2, t2 := L.t2, x1 := st'.1, x2 := L.x2 }
            have hL'_vel : L'.x2 - L'.x1 = (r i).speed * (L'.t2 - L'.t1) := by
              have h1 := hL_spec.1; rw [hveq, hxL, htL] at h1
              have h2 := hst'_spec.2.2.2.1
              simp only [L']; linarith
            have hL'_t12 : L'.t1 ≤ L'.t2 := le_trans hst'_spec.2.1 (htL ▸ hL_leg.2.1)
            have hL'_leg : ValidLeg r L' :=
              ⟨hst'_spec.1, hL'_t12, hst'_spec.2.2.1, by
                rw [hL'_vel, abs_of_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hL'_t12))]⟩
            refine ⟨.cons rfl rfl hL'_leg hrest_plan, ?_, ?_, ?_, ?_, ?_⟩
            · intro M hM
              rcases List.mem_cons.mp hM with rfl | hM'
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ (hmem M (List.mem_cons_of_mem _ hM'))
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, (List.nodup_cons.mp (by simpa using hnd)).2⟩
              intro hmem_i
              obtain ⟨M, hM, hMi⟩ := List.mem_map.mp hmem_i
              dsimp only at hMi
              exact hi_not_l (by rw [← hMi]; exact hmem M (List.mem_cons_of_mem _ hM))
            · rw [List.map_cons, List.pairwise_cons] at hpw ⊢
              refine ⟨?_, hpw.2⟩
              intro y hy; rw [← hveq]; exact hpw.1 y hy
            · intro M hM
              rcases List.mem_cons.mp hM with rfl | hM'
              · rw [hi_filt, ← hveq]
                exact ⟨by simpa [hveq] using hL'_vel, hst'_spec.2.2.2.2.1,
                  by simpa [L', hveq] using hst'_spec.2.2.2.2.2,
                  hL_spec.2.2.2.1, hL_spec.2.2.2.2⟩
              · have hMs := hlegs_eq M (List.mem_cons_of_mem _ hM')
                rw [hfilt_eq M.rob (hmem M (List.mem_cons_of_mem _ hM'))]
                exact hMs
            · intro v hv_all
              have hvlt : v < (r i).speed := hv_all L' List.mem_cons_self
              rw [hfilt_gt v hvlt, bpeScan_concat, show bpeScan r l T = st from rfl]
              simp only [bpeStep, hcond, and_self, ↓reduceIte, st']; rfl
        · simp only [hveq, ↓reduceIte]
          have hvlt : (r i).speed < (r L.rob).speed := lt_of_le_of_ne hL_ge (Ne.symm hveq)
          have hall_gt : ∀ M ∈ L :: rest, (r i).speed < (r M.rob).speed := by
            intro M hM
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact hvlt
            · rw [List.map_cons, List.pairwise_cons] at hpw
              exact lt_trans hvlt (hpw.1 _ (List.mem_map.mpr ⟨M, hM', rfl⟩))
          have hst_filt : st = bpeScan r (l.filter (fun j ↦ (r i).speed < (r j).speed)) T :=
            hfilt_all (r i).speed hall_gt
          refine ⟨.cons rfl rfl hLnew_leg hplan, ?_, ?_, ?_, ?_, ?_⟩
          · intro M hM
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ (hmem M hM')
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hnd⟩
            intro hmem_i
            obtain ⟨M, hM, hMi⟩ := List.mem_map.mp hmem_i
            dsimp only at hMi
            exact hi_not_l (by rw [← hMi]; exact hmem M hM)
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro y hy
            obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hy
            exact hall_gt M hM
          · intro M hM
            rcases List.mem_cons.mp hM with rfl | hM'
            · rw [hi_filt]
              exact ⟨hst'_spec.2.2.2.1, hst'_spec.2.2.2.2.1, hst'_spec.2.2.2.2.2,
                congrArg Prod.fst hst_filt, congrArg Prod.snd hst_filt⟩
            · have hMs := hlegs_eq M hM'
              rw [hfilt_eq M.rob (hmem M hM')]
              exact hMs
          · intro v hv_all
            have hvlt' : v < (r i).speed := hv_all _ List.mem_cons_self
            rw [hfilt_gt v hvlt', bpeScan_concat, show bpeScan r l T = st from rfl]
            simp only [bpeStep, hcond, and_self, ↓reduceIte, st']; rfl
    · simp only [hcond, ↓reduceIte]
      refine ⟨hplan, fun L hL ↦ List.mem_append_left _ (hmem L hL), hnd, hpw, ?_, ?_⟩
      · intro L hL
        have hle := hlegs_eq L hL
        rw [hfilt_eq L.rob (hmem L hL)]
        exact hle
      · intro v hv_all
        have hprev := hfilt_all v hv_all
        rw [List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hvi : v < (r i).speed
        · simp only [hvi, decide_true, ↓reduceIte, bpeScan_concat]
          rw [← hprev]
          simp only [bpeStep, hcond, ↓reduceIte]
        · simp only [hvi, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact hprev

/-- Universal lower bound for `bpeScan`: if `ord` is sorted by decreasing speed, `0 < x`, and
every robot in `ord` has speed `≥ vStar > 0`, then any strictly-increasing-speed `ValidPlan`
using robots in `ord` delivering from `(x₀, t₀)` to `(1, tEnd ≤ T)` satisfies BOTH `x ≤ x₀` and
`x + vStar * (t₀ - t) ≤ x₀`. -/
theorem bpeScan_lower {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) {vStar : ℝ} (hvStar_pos : 0 < vStar)
    (hvStar_le : ∀ i ∈ ord, vStar ≤ (r i).speed)
    (hxPos : 0 < (bpeScan r ord T).1)
    {legs : List (RelayLeg n)} {x₀ t₀ tEnd : ℝ}
    (hplan : ValidPlan r legs x₀ t₀ 1 tEnd) (htEnd : tEnd ≤ T)
    (hmem : ∀ L ∈ legs, L.rob ∈ ord)
    (hstrict : (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·)) :
    (bpeScan r ord T).1 ≤ x₀ ∧
    (bpeScan r ord T).1 + vStar * (t₀ - (bpeScan r ord T).2) ≤ x₀ := by
  induction ord using List.reverseRecOn generalizing vStar legs x₀ t₀ with
  | nil =>
    cases legs with
    | nil =>
      cases hplan with
      | nil hx ht _ =>
        simp only [bpeScan_nil]
        exact ⟨le_of_eq hx.symm, by nlinarith⟩
    | cons L _ => exact False.elim (List.not_mem_nil (hmem L List.mem_cons_self))
  | append_singleton l i ih =>
    have hsort_app := List.pairwise_append.mp hsort
    have hl_sort : l.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hsort_app.1
    have hi_le_l : ∀ j ∈ l, (r i).speed ≤ (r j).speed := fun j hj ↦
      hsort_app.2.2 j hj i List.mem_cons_self
    have hv_le : vStar ≤ (r i).speed := hvStar_le i (List.mem_append_right _ List.mem_cons_self)
    have hv := (r i).speed_pos
    have hst_bd := bpeScan_bounds (r := r) (ord := l) hT
    rw [bpeScan_concat] at hxPos ⊢
    set st := bpeScan r l T
    have hstep_bd := bpeStep_bounds (r i) hst_bd.1 hst_bd.2.1 hst_bd.2.2.1 hst_bd.2.2.2
    have hst_pos : 0 < st.1 := by linarith [hstep_bd.2.1]
    have hstep_mono : (bpeStep (r i) st).1 ≤ st.1 ∧
        (bpeStep (r i) st).1 - vStar * (bpeStep (r i) st).2 ≤ st.1 - vStar * st.2 := by
      refine ⟨hstep_bd.2.1, ?_⟩
      unfold bpeStep at hxPos ⊢
      by_cases hcond : 0 < st.1 ∧ (r i).pos - (r i).speed * st.2 ≤ st.1 ∧
          st.1 ≤ (r i).pos + (r i).speed * st.2
      · simp only [hcond, and_self, ↓reduceIte] at hxPos ⊢
        set tNew := ((r i).pos - st.1 + (r i).speed * st.2) / (2 * (r i).speed)
        set xNew := ((r i).pos + st.1 - (r i).speed * st.2) / 2
        by_cases hxle : xNew ≤ 0
        · simp only [hxle, ↓reduceIte] at hxPos; linarith
        · simp only [hxle, ↓reduceIte]
          have hvel : st.1 - xNew = (r i).speed * (st.2 - tNew) := by
            simp only [xNew, tNew]; field_simp [hv.ne']; ring
          have htle : tNew ≤ st.2 := by
            rw [show tNew = ((r i).pos - st.1 + (r i).speed * st.2) / (2 * (r i).speed) from rfl,
              div_le_iff₀ (by linarith)]
            linarith
          nlinarith
      · simp only [hcond, ↓reduceIte]
        exact le_rfl
    by_cases hi_in : ∀ L ∈ legs, L.rob ∈ l
    · have hih := ih hl_sort hvStar_pos
        (fun j hj ↦ hvStar_le j (List.mem_append_left _ hj)) hst_pos hplan hi_in hstrict
      exact ⟨le_trans hstep_mono.1 hih.1, by linarith [hstep_mono.2, hih.2]⟩
    · cases legs with
      | nil => exact False.elim (hi_in (fun _ h ↦ nomatch h))
      | cons L rest =>
        have hL_rob : L.rob = i := by
          by_contra hne
          have hL_l : L.rob ∈ l := by
            rcases List.mem_append.mp (hmem L List.mem_cons_self) with h1 | h2
            · exact h1
            · exact False.elim (hne (List.mem_singleton.mp h2))
          apply hi_in
          intro M hM
          rcases List.mem_cons.mp hM with rfl | hM'
          · exact hL_l
          · rcases List.mem_append.mp (hmem M (List.mem_cons_of_mem _ hM')) with h1 | h2
            · exact h1
            · have hMi : M.rob = i := List.mem_singleton.mp h2
              rw [List.map_cons, List.pairwise_cons] at hstrict
              have hlt : (r L.rob).speed < (r M.rob).speed :=
                hstrict.1 _ (List.mem_map.mpr ⟨M, hM', rfl⟩)
              rw [hMi] at hlt
              linarith [hi_le_l L.rob hL_l]
        have hrest_l : ∀ M ∈ rest, M.rob ∈ l := by
          intro M hM
          rcases List.mem_append.mp (hmem M (List.mem_cons_of_mem _ hM)) with h1 | h2
          · exact h1
          · have hMi : M.rob = i := List.mem_singleton.mp h2
            rw [List.map_cons, List.pairwise_cons] at hstrict
            have hlt : (r L.rob).speed < (r M.rob).speed :=
              hstrict.1 _ (List.mem_map.mpr ⟨M, hM, rfl⟩)
            rw [hL_rob, hMi] at hlt
            exact False.elim (lt_irrefl _ hlt)
        cases hplan with
        | cons hxL htL hL_leg hrest_plan =>
          rw [← hxL, ← htL]
          rw [List.map_cons, List.pairwise_cons] at hstrict
          have hih := ih hl_sort hv hi_le_l hst_pos hrest_plan hrest_l hstrict.2
          have hL_init : (r i).pos - (r i).speed * L.t1 ≤ L.x1 ∧
              L.x1 ≤ (r i).pos + (r i).speed * L.t1 := by
            have h := abs_le.mp (hL_rob ▸ hL_leg.2.2.1)
            exact ⟨by linarith, by linarith⟩
          have hL_move : L.x2 - L.x1 ≤ (r i).speed * (L.t2 - L.t1) := by
            have h := (abs_le.mp (hL_rob ▸ hL_leg.2.2.2)).2
            linarith
          have hray : st.1 + (r i).speed * (L.t1 - st.2) ≤ L.x1 := by linarith [hih.2]
          have hcond_hi : st.1 ≤ (r i).pos + (r i).speed * st.2 := by linarith [hL_init.2, hray]
          unfold bpeStep at hxPos ⊢
          by_cases hcond_lo : (r i).pos - (r i).speed * st.2 ≤ st.1
          · have hcond : 0 < st.1 ∧ (r i).pos - (r i).speed * st.2 ≤ st.1 ∧
                st.1 ≤ (r i).pos + (r i).speed * st.2 := ⟨hst_pos, hcond_lo, hcond_hi⟩
            simp only [hcond, and_self, ↓reduceIte] at hxPos ⊢
            set tNew := ((r i).pos - st.1 + (r i).speed * st.2) / (2 * (r i).speed)
            set xNew := ((r i).pos + st.1 - (r i).speed * st.2) / 2
            by_cases hxle : xNew ≤ 0
            · simp only [hxle, ↓reduceIte] at hxPos; linarith
            · simp only [hxle, ↓reduceIte]
              have hvel : st.1 - xNew = (r i).speed * (st.2 - tNew) := by
                simp only [xNew, tNew]; field_simp [hv.ne']; ring
              have hleft : xNew = (r i).pos - (r i).speed * tNew := by
                simp only [xNew, tNew]; field_simp [hv.ne']; ring
              rcases le_total tNew L.t1 with hle | hle
              · have h1 : xNew + (r i).speed * (L.t1 - tNew) ≤ L.x1 := by linarith
                have h2 : xNew + vStar * (L.t1 - tNew) ≤ xNew + (r i).speed * (L.t1 - tNew) := by
                  nlinarith
                exact ⟨by nlinarith, le_trans h2 h1⟩
              · have h1 : xNew ≤ L.x1 := by nlinarith [hL_init.1, hleft]
                have h2 : xNew + vStar * (L.t1 - tNew) ≤ xNew := by nlinarith
                exact ⟨h1, le_trans h2 h1⟩
          · have hnot : ¬(0 < st.1 ∧ (r i).pos - (r i).speed * st.2 ≤ st.1 ∧
                st.1 ≤ (r i).pos + (r i).speed * st.2) := fun h ↦ hcond_lo h.2.1
            simp only [hnot, ↓reduceIte]
            have hgt : st.1 < (r i).pos - (r i).speed * st.2 := not_le.mp hcond_lo
            rcases le_total st.2 L.t1 with hle | hle
            · exact ⟨by nlinarith, by nlinarith⟩
            · have h1 : st.1 ≤ L.x1 := by nlinarith [hL_init.1]
              exact ⟨h1, by nlinarith⟩

/-- Helper loop for `bpeTargetsM`: walks a decreasing-speed list in `O(n)` ticks, recording for
each robot `i` the backward front `(X_i, T_i)` strictly BEFORE `i`'s speed tier. -/
noncomputable def bpeTargetsLoopM {n : ℕ} (r : Fin n → Robot) :
    List (Fin n) → ℝ × ℝ → Option ℝ → ℝ × ℝ →
      TimeM ℕ ((ℝ × ℝ) × List (Fin n × ℝ × ℝ))
  | [], curSt, _, _ => pure (curSt, [])
  | i :: rest, curSt, tierSpeed, tierSt =>
    TimeM.tick 1 >>= fun _ ↦
    let sameTier := match tierSpeed with | some v => decide (v = (r i).speed) | none => false
    let tgt := if sameTier then tierSt else curSt
    let nextTierSpeed := some (r i).speed
    let nextTierSt := if sameTier then tierSt else curSt
    let nextCurSt := bpeStep (r i) curSt
    bpeTargetsLoopM r rest nextCurSt nextTierSpeed nextTierSt >>= fun (finSt, tail) ↦
    pure (finSt, (i, tgt) :: tail)

/-- `O(n)` single-pass backward Pony Express scan returning the final `(x, t)` together with the
strict-faster-tier target `(i, X_i, T_i)` for every `i ∈ ord`. -/
noncomputable def bpeTargetsM {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) (T : ℝ) :
    TimeM ℕ ((ℝ × ℝ) × List (Fin n × ℝ × ℝ)) :=
  bpeTargetsLoopM r ord (1, T) none (1, T)

private theorem bpeTargetsLoopM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n))
    (curSt : ℝ × ℝ) (tierSpeed : Option ℝ) (tierSt : ℝ × ℝ) :
    (bpeTargetsLoopM r ord curSt tierSpeed tierSt).time = ord.length := by
  induction ord generalizing curSt tierSpeed tierSt with
  | nil => simp [bpeTargetsLoopM]
  | cons i rest ih =>
    simp only [bpeTargetsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons, ih]
    omega

/-- `bpeTargetsM` executes in exactly `ord.length` ticks. -/
theorem bpeTargetsM_time {n : ℕ} (r : Fin n → Robot) (ord : List (Fin n)) (T : ℝ) :
    (bpeTargetsM r ord T).time = ord.length :=
  bpeTargetsLoopM_time r ord (1, T) none (1, T)

private theorem bpeTargetsLoopM_spec {n : ℕ} (r : Fin n → Robot) (T : ℝ)
    (pref rest : List (Fin n)) (tierSpeed : Option ℝ) (tierSt : ℝ × ℝ)
    (hsort : (pref ++ rest).Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (htier : match tierSpeed with
      | none => pref = [] ∧ tierSt = (1, T)
      | some v =>
        (∀ j ∈ pref, v ≤ (r j).speed) ∧
        (∀ j ∈ rest, (r j).speed ≤ v) ∧
        tierSt = bpeScan r (pref.filter (fun j ↦ v < (r j).speed)) T) :
    let res := (bpeTargetsLoopM r rest (bpeScan r pref T) tierSpeed tierSt).ret
    res.1 = bpeScan r (pref ++ rest) T ∧
    res.2.map Prod.fst = rest ∧
    ∀ p ∈ res.2,
      p.2 = bpeScan r ((pref ++ rest).filter (fun j ↦ (r p.1).speed < (r j).speed)) T := by
  induction rest generalizing pref tierSpeed tierSt with
  | nil =>
    simp only [bpeTargetsLoopM, TimeM.ret_pure, List.append_nil, List.map_nil,
      List.not_mem_nil, false_implies, implies_true, and_self]
  | cons i tl ih =>
    have hsort_split := List.pairwise_append.mp hsort
    have hpref_ge_i : ∀ j ∈ pref, (r i).speed ≤ (r j).speed := fun j hj ↦
      hsort_split.2.2 j hj i List.mem_cons_self
    have hi_ge_tl : ∀ j ∈ tl, (r j).speed ≤ (r i).speed :=
      (List.pairwise_cons.mp hsort_split.2.1).1
    have hfilt_i : (pref ++ i :: tl).filter (fun j ↦ (r i).speed < (r j).speed) =
        pref.filter (fun j ↦ (r i).speed < (r j).speed) := by
      rw [List.filter_append, List.filter_cons]
      have hnil : tl.filter (fun j ↦ (r i).speed < (r j).speed) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj; simp only [decide_eq_true_eq, not_lt]; exact hi_ge_tl j hj
      simp [hnil]
    let sameTier := match tierSpeed with | some v => decide (v = (r i).speed) | none => false
    have htgt_eq : (if sameTier then tierSt else bpeScan r pref T) =
        bpeScan r (pref.filter (fun j ↦ (r i).speed < (r j).speed)) T := by
      cases tierSpeed with
      | none =>
        simp only [sameTier, Bool.false_eq_true, ↓reduceIte]
        rw [htier.1]; rfl
      | some v =>
        by_cases hveq : v = (r i).speed
        · have hs : sameTier = true := by simp [sameTier, hveq]
          simp only [hs, ↓reduceIte]
          rw [← hveq]; exact htier.2.2
        · have hs : sameTier = false := by simp [sameTier, hveq]
          simp only [hs, Bool.false_eq_true, ↓reduceIte]
          have hiv : (r i).speed < v :=
            lt_of_le_of_ne (htier.2.1 i List.mem_cons_self) (Ne.symm hveq)
          have hself : pref.filter (fun j ↦ (r i).speed < (r j).speed) = pref :=
            List.filter_eq_self.mpr (fun j hj ↦
              decide_eq_true (lt_of_lt_of_le hiv (htier.1 j hj)))
          rw [hself]
    have hnext_st : bpeStep (r i) (bpeScan r pref T) = bpeScan r (pref ++ [i]) T :=
      (bpeScan_concat r pref i T).symm
    have hassoc : (pref ++ [i]) ++ tl = pref ++ i :: tl := by simp
    have hnext_tier : (∀ j ∈ pref ++ [i], (r i).speed ≤ (r j).speed) ∧
        (∀ j ∈ tl, (r j).speed ≤ (r i).speed) ∧
        (if sameTier then tierSt else bpeScan r pref T) =
          bpeScan r ((pref ++ [i]).filter (fun j ↦ (r i).speed < (r j).speed)) T := by
      refine ⟨?_, hi_ge_tl, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with h1 | h2
        · exact hpref_ge_i j h1
        · rw [List.mem_singleton.mp h2]
      · rw [List.filter_append, List.filter_cons, List.filter_nil]; simp [htgt_eq]
    have hih := ih (pref ++ [i]) (some (r i).speed)
      (if sameTier then tierSt else bpeScan r pref T) (hassoc ▸ hsort) hnext_tier
    rw [hassoc] at hih
    dsimp only [sameTier] at hih htgt_eq
    unfold bpeTargetsLoopM
    simp only [TimeM.ret_bind, TimeM.ret_pure, hnext_st]
    refine ⟨hih.1, by simp [hih.2.1], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [hfilt_i]; exact htgt_eq
    · exact hih.2.2 p hp'

/-- Exact specification of `bpeTargetsM`: returns `bpeScan r ord T` and, for every `i ∈ ord`,
the target `bpeScan r (ord.filter (fun j ↦ (r i).speed < (r j).speed)) T`. -/
theorem bpeTargetsM_spec {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) :
    let res := (bpeTargetsM r ord T).ret
    res.1 = bpeScan r ord T ∧
    res.2.map Prod.fst = ord ∧
    ∀ p ∈ res.2, p.2 = bpeScan r (ord.filter (fun j ↦ (r p.1).speed < (r j).speed)) T := by
  simpa [bpeTargetsM, bpeScan_nil] using
    bpeTargetsLoopM_spec r T [] ord none (1, T) hsort ⟨rfl, rfl⟩

end Papers.arxiv_2105_03545
