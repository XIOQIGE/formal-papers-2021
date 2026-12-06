module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-Time AoI, Slot Evolution, and Energy-Age Tradeoff

Formalization of the continuous-time Age of Information (AoI) definitions, discrete-time slot
transition dynamics, trapezoid time-average AoI integral identity, and constrained energy-age
Lagrangian optimality for status-update systems with sleep, sense, and transmit actions.

## Main declarations

- **Continuous-time AoI and piecewise-linear slot trajectories**:
  `aoiAt`, `aoiAt_def`, `aoiAt_apply`, `aoiAt_nonneg`, `aoiT`, `aoiT_def`, `aoiT_apply`, `aoiR`,
  `aoiR_def`, `aoiR_apply`, `aoiT_le_aoiR`, `slotGenTime`, `slotGenTime_def`, `slotGenTime_apply`,
  `slotLinearAge`, `slotLinearAge_def`, `slotLinearAge_apply`, `slotLinearAge_eq_aoiAt`,
  `slotLinearAge_eq_aoiT`, `slotLinearAge_eq_aoiR`, `slotLinearAge_eq_on_slot`,
  `slotLinearAge_natCast`, `slotLinearAge_mono`.
- **Slot-boundary AoI evolution and invariants**:
  `nextSlotAges`, `nextSlotAges_def`, `nextSlotAges_sleep`, `nextSlotAges_retransmit_fail`,
  `nextSlotAges_retransmit_success`, `nextSlotAges_sense_only`, `nextSlotAges_sense_transmit_fail`,
  `nextSlotAges_sense_transmit_success`, `one_le_nextSlotAges_fst`, `nextSlotAges_fst_le_snd`,
  `nextSlotAges_invariant`, `nextSlotAges_snd_le`, `slotAgesAt`, `slotAgesAt_def`,
  `slotAgesAt_zero`, `slotAgesAt_succ`, `slotAgesAt_invariant`, `slotAgesAt_snd_le`.
- **Trapezoid integral identity and energy-age tradeoff**:
  `trapezoidArea_eq`, `trapezoidArea_eq_add_half`, `integral_slotLinearAge_eq_sum`,
  `timeAvgAoIR_eq_slotAvg_add_half`, `slotEnergy`, `slotEnergy_def`, `slotEnergy_apply`,
  `slotEnergy_nonneg`, `weightedSlotAvg_eq_continuous_sub_half`,
  `pareto_constrained_of_weighted_min`, `pareto_constrained_of_two_weighted_mins`,
  `aoi_slot_trajectory_witness`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section II, lines 124–192):

- **Section II.A (`Definitions of AoI`)**:
  - Definition 1 & Eq. (1): `aoiAt`, `aoiAt_nonneg`.
  - Definition 2 & Definition 3: `aoiT`, `aoiR`, `aoiT_le_aoiR`.
  - Fig. 2 (`AoIcurve.eps`) & continuous-time unit-slope slot trajectory:
    `slotGenTime`, `slotLinearAge`, `slotLinearAge_eq_aoiAt`, `slotLinearAge_eq_on_slot`.
  - Eq. (2) (slot-boundary transition across all four actions and channel outcomes):
    `nextSlotAges` and its six `@[simp, grind =]` branch identities, plus state invariant
    `nextSlotAges_invariant` and linear AoIR growth `nextSlotAges_snd_le` / `slotAgesAt_snd_le`.
- **Section II.B (`Energy-Age Tradeoff Problem`)**:
  - Eqs. (3)–(4) (trapezoid decomposition of the continuous-time AoIR integral):
    `trapezoidArea_eq`, `trapezoidArea_eq_add_half`, `integral_slotLinearAge_eq_sum`,
    `timeAvgAoIR_eq_slotAvg_add_half`.
  - Eqs. (5)–(6) (Problem (6), weighted energy-age objective and `+ 1 / 2` offset):
    `slotEnergy`, `weightedSlotAvg_eq_continuous_sub_half`.
  - Remark 2 (constrained energy-age optimality via weighted-sum minimization):
    `pareto_constrained_of_weighted_min` and `pareto_constrained_of_two_weighted_mins`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory

/-! ### Continuous-Time AoI and Piecewise-Linear Slot Trajectories -/

/-- Instantaneous Age of Information (AoI) at time `t` when the latest observed packet was
generated at time `genTime t`, given by `t - genTime t`. -/
@[expose]
def aoiAt (genTime : ℝ → ℝ) (t : ℝ) : ℝ := t - genTime t

theorem aoiAt_def (genTime : ℝ → ℝ) (t : ℝ) : aoiAt genTime t = t - genTime t := rfl

@[simp, grind =]
theorem aoiAt_apply (genTime : ℝ → ℝ) (t : ℝ) : aoiAt genTime t = t - genTime t := rfl

/-- If the latest observed packet at time `t` was generated at or before `t`, then the
instantaneous AoI is nonnegative. -/
theorem aoiAt_nonneg {genTime : ℝ → ℝ} {t : ℝ} (h : genTime t ≤ t) : 0 ≤ aoiAt genTime t := by
  rw [aoiAt_def]
  linarith

/-- Instantaneous AoI observed at the transmitter side (AoIT) when the transmitter's latest packet
at time `t` was generated at time `genTimeT t`. -/
@[expose]
def aoiT (genTimeT : ℝ → ℝ) (t : ℝ) : ℝ := aoiAt genTimeT t

theorem aoiT_def (genTimeT : ℝ → ℝ) (t : ℝ) : aoiT genTimeT t = t - genTimeT t := rfl

@[simp, grind =]
theorem aoiT_apply (genTimeT : ℝ → ℝ) (t : ℝ) : aoiT genTimeT t = t - genTimeT t := rfl

/-- Instantaneous AoI observed at the receiver side (AoIR) when the receiver's latest packet at
time `t` was generated at time `genTimeR t`. -/
@[expose]
def aoiR (genTimeR : ℝ → ℝ) (t : ℝ) : ℝ := aoiAt genTimeR t

theorem aoiR_def (genTimeR : ℝ → ℝ) (t : ℝ) : aoiR genTimeR t = t - genTimeR t := rfl

@[simp, grind =]
theorem aoiR_apply (genTimeR : ℝ → ℝ) (t : ℝ) : aoiR genTimeR t = t - genTimeR t := rfl

/-- Whenever the receiver's latest packet was generated no later than the transmitter's latest
packet at time `t`, the transmitter AoI is at most the receiver AoI. -/
theorem aoiT_le_aoiR {genTimeT genTimeR : ℝ → ℝ} {t : ℝ} (h : genTimeR t ≤ genTimeT t) :
    aoiT genTimeT t ≤ aoiR genTimeR t := by
  rw [aoiT_def, aoiR_def]
  linarith

/-- Effective packet generation time during slot `⌊t⌋` for a trajectory whose age at the start of
slot `k` is `a k`. -/
@[expose]
noncomputable def slotGenTime (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  (Nat.floor t : ℝ) - a (Nat.floor t)

theorem slotGenTime_def (a : ℕ → ℝ) (t : ℝ) :
    slotGenTime a t = (Nat.floor t : ℝ) - a (Nat.floor t) := rfl

@[simp, grind =]
theorem slotGenTime_apply (a : ℕ → ℝ) (t : ℝ) :
    slotGenTime a t = (Nat.floor t : ℝ) - a (Nat.floor t) := rfl

/-- Continuous-time piecewise-linear AoI trajectory on `[0, ∞)` growing linearly with unit slope
on each unit time slot `[k, k + 1)` from slot-start value `a k`. -/
@[expose]
noncomputable def slotLinearAge (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  a (Nat.floor t) + (t - Nat.floor t)

theorem slotLinearAge_def (a : ℕ → ℝ) (t : ℝ) :
    slotLinearAge a t = a (Nat.floor t) + (t - Nat.floor t) := rfl

@[simp, grind =]
theorem slotLinearAge_apply (a : ℕ → ℝ) (t : ℝ) :
    slotLinearAge a t = a (Nat.floor t) + (t - Nat.floor t) := rfl

/-- The piecewise-linear slot trajectory equals `aoiAt` applied to the piecewise-constant slot
generation-time process `slotGenTime a`. -/
theorem slotLinearAge_eq_aoiAt (a : ℕ → ℝ) (t : ℝ) :
    slotLinearAge a t = aoiAt (slotGenTime a) t := by
  rw [slotLinearAge_def, aoiAt_def, slotGenTime_def]
  ring

/-- The piecewise-linear transmitter trajectory equals `aoiT` applied to `slotGenTime aT`. -/
theorem slotLinearAge_eq_aoiT (aT : ℕ → ℝ) (t : ℝ) :
    slotLinearAge aT t = aoiT (slotGenTime aT) t :=
  slotLinearAge_eq_aoiAt aT t

/-- The piecewise-linear receiver trajectory equals `aoiR` applied to `slotGenTime aR`. -/
theorem slotLinearAge_eq_aoiR (aR : ℕ → ℝ) (t : ℝ) :
    slotLinearAge aR t = aoiR (slotGenTime aR) t :=
  slotLinearAge_eq_aoiAt aR t

/-- On each unit slot `[k, k + 1)` (`k : ℕ`), `slotLinearAge a t` grows linearly with slope `1`
from `a k`. -/
theorem slotLinearAge_eq_on_slot (a : ℕ → ℝ) {k : ℕ} {t : ℝ}
    (hk : (k : ℝ) ≤ t) (ht : t < (k : ℝ) + 1) :
    slotLinearAge a t = a k + (t - k) := by
  have hfloor : Nat.floor t = k :=
    (Nat.floor_eq_iff (a := t) (n := k) ((Nat.cast_nonneg k).trans hk)).mpr ⟨hk, ht⟩
  rw [slotLinearAge_def, hfloor]

/-- At each integer slot boundary `k : ℕ`, `slotLinearAge a k` equals `a k`. -/
theorem slotLinearAge_natCast (a : ℕ → ℝ) (k : ℕ) :
    slotLinearAge a k = a k := by
  rw [slotLinearAge_def, Nat.floor_natCast, sub_self, add_zero]

/-- Pointwise dominance of piecewise-linear AoI trajectories when slot-start ages satisfy
`aT ⌊t⌋ ≤ aR ⌊t⌋`. -/
theorem slotLinearAge_mono {aT aR : ℕ → ℝ} {t : ℝ} (h : aT (Nat.floor t) ≤ aR (Nat.floor t)) :
    slotLinearAge aT t ≤ slotLinearAge aR t := by
  rw [slotLinearAge_def, slotLinearAge_def]
  linarith

/-! ### Slot-Boundary AoI Evolution and Invariants -/

/-- Deterministic one-slot update of `(AoIT, AoIR)` from slot-start ages `(aT, aR)` given sensing
indicator `sense`, transmission indicator `transmit`, and transmission outcome `success`. -/
@[expose]
def nextSlotAges (aT aR : ℕ) (sense transmit success : Bool) : ℕ × ℕ :=
  let aT' := if sense then 1 else aT + 1
  (aT', if transmit && success then aT' else aR + 1)

theorem nextSlotAges_def (aT aR : ℕ) (sense transmit success : Bool) :
    nextSlotAges aT aR sense transmit success =
      (if sense then 1 else aT + 1,
        if transmit && success then (if sense then 1 else aT + 1) else aR + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_sleep (aT aR : ℕ) (success : Bool) :
    nextSlotAges aT aR false false success = (aT + 1, aR + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_retransmit_fail (aT aR : ℕ) :
    nextSlotAges aT aR false true false = (aT + 1, aR + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_retransmit_success (aT aR : ℕ) :
    nextSlotAges aT aR false true true = (aT + 1, aT + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_sense_only (aT aR : ℕ) (success : Bool) :
    nextSlotAges aT aR true false success = (1, aR + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_sense_transmit_fail (aT aR : ℕ) :
    nextSlotAges aT aR true true false = (1, aR + 1) := rfl

@[simp, grind =]
theorem nextSlotAges_sense_transmit_success (aT aR : ℕ) :
    nextSlotAges aT aR true true true = (1, 1) := rfl

/-- The updated transmitter AoI after any slot action is at least `1`. -/
theorem one_le_nextSlotAges_fst (aT aR : ℕ) (sense transmit success : Bool) :
    1 ≤ (nextSlotAges aT aR sense transmit success).1 := by
  cases sense <;> cases transmit <;> cases success <;> simp

/-- If `aT ≤ aR`, then the updated transmitter AoI does not exceed the updated receiver AoI. -/
theorem nextSlotAges_fst_le_snd {aT aR : ℕ} (h : aT ≤ aR) (sense transmit success : Bool) :
    (nextSlotAges aT aR sense transmit success).1 ≤
      (nextSlotAges aT aR sense transmit success).2 := by
  cases sense <;> cases transmit <;> cases success <;> simp <;> omega

/-- State-space invariant preservation: if `1 ≤ aT ≤ aR`, then the updated state
`(aT', aR') = nextSlotAges aT aR sense transmit success` satisfies `1 ≤ aT' ≤ aR'`. -/
theorem nextSlotAges_invariant {aT aR : ℕ} (haT : 1 ≤ aT) (haTR : aT ≤ aR)
    (sense transmit success : Bool) :
    1 ≤ (nextSlotAges aT aR sense transmit success).1 ∧
      (nextSlotAges aT aR sense transmit success).1 ≤
        (nextSlotAges aT aR sense transmit success).2 := by
  refine ⟨?_, nextSlotAges_fst_le_snd haTR sense transmit success⟩
  cases sense
  · exact Nat.le_succ_of_le haT
  · exact le_rfl

/-- One-slot linear growth bound for AoIR: if `aT ≤ aR`, then the updated receiver AoI increases
by at most `1` per slot. -/
theorem nextSlotAges_snd_le {aT aR : ℕ} (haTR : aT ≤ aR) (sense transmit success : Bool) :
    (nextSlotAges aT aR sense transmit success).2 ≤ aR + 1 := by
  cases sense <;> cases transmit <;> cases success <;> simp ; omega

/-- Multi-slot deterministic `(AoIT, AoIR)` state at the beginning of slot `k` starting from
`(aT₀, aR₀)` under slot-by-slot `(sense, transmit, success)` realizations `step`. -/
@[expose]
def slotAgesAt (aT₀ aR₀ : ℕ) (step : ℕ → Bool × Bool × Bool) : ℕ → ℕ × ℕ
  | 0 => (aT₀, aR₀)
  | k + 1 =>
    let prev := slotAgesAt aT₀ aR₀ step k
    let act := step k
    nextSlotAges prev.1 prev.2 act.1 act.2.1 act.2.2

theorem slotAgesAt_def (aT₀ aR₀ : ℕ) (step : ℕ → Bool × Bool × Bool) (k : ℕ) :
    slotAgesAt aT₀ aR₀ step k = match k with
      | 0 => (aT₀, aR₀)
      | m + 1 =>
        let prev := slotAgesAt aT₀ aR₀ step m
        let act := step m
        nextSlotAges prev.1 prev.2 act.1 act.2.1 act.2.2 := by
  cases k
  · rfl
  · rfl

@[simp, grind =]
theorem slotAgesAt_zero (aT₀ aR₀ : ℕ) (step : ℕ → Bool × Bool × Bool) :
    slotAgesAt aT₀ aR₀ step 0 = (aT₀, aR₀) := rfl

@[simp, grind =]
theorem slotAgesAt_succ (aT₀ aR₀ : ℕ) (step : ℕ → Bool × Bool × Bool) (k : ℕ) :
    slotAgesAt aT₀ aR₀ step (k + 1) =
      nextSlotAges (slotAgesAt aT₀ aR₀ step k).1 (slotAgesAt aT₀ aR₀ step k).2
        (step k).1 (step k).2.1 (step k).2.2 := rfl

private lemma slotAgesAt_fst_le_snd {aT₀ aR₀ : ℕ} (haTR : aT₀ ≤ aR₀)
    (step : ℕ → Bool × Bool × Bool) (k : ℕ) :
    (slotAgesAt aT₀ aR₀ step k).1 ≤ (slotAgesAt aT₀ aR₀ step k).2 := by
  induction k with
  | zero => exact haTR
  | succ m ih =>
    rw [slotAgesAt_succ]
    exact nextSlotAges_fst_le_snd ih (step m).1 (step m).2.1 (step m).2.2

/-- Multi-slot state-space invariant: if `1 ≤ aT₀ ≤ aR₀`, then `1 ≤ AoIT_k ≤ AoIR_k` for all
slots `k : ℕ`. -/
theorem slotAgesAt_invariant {aT₀ aR₀ : ℕ} (haT : 1 ≤ aT₀) (haTR : aT₀ ≤ aR₀)
    (step : ℕ → Bool × Bool × Bool) (k : ℕ) :
    1 ≤ (slotAgesAt aT₀ aR₀ step k).1 ∧
      (slotAgesAt aT₀ aR₀ step k).1 ≤ (slotAgesAt aT₀ aR₀ step k).2 := by
  induction k with
  | zero => exact ⟨haT, haTR⟩
  | succ m ih =>
    rw [slotAgesAt_succ]
    exact nextSlotAges_invariant ih.1 ih.2 (step m).1 (step m).2.1 (step m).2.2

/-- Multi-slot linear growth bound for AoIR: if `aT₀ ≤ aR₀`, then `AoIR_k ≤ aR₀ + k` for all
slots `k : ℕ`. -/
theorem slotAgesAt_snd_le {aT₀ aR₀ : ℕ} (haTR : aT₀ ≤ aR₀)
    (step : ℕ → Bool × Bool × Bool) (k : ℕ) :
    (slotAgesAt aT₀ aR₀ step k).2 ≤ aR₀ + k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [slotAgesAt_succ]
    have hstep := nextSlotAges_snd_le (slotAgesAt_fst_le_snd haTR step m)
      (step m).1 (step m).2.1 (step m).2.2
    omega

/-! ### Trapezoid Integral Identity and Energy-Age Tradeoff -/

private lemma intervalIntegrable_slotLinearAge_unit (a : ℕ → ℝ) (k : ℕ) :
    IntervalIntegrable (slotLinearAge a) volume (k : ℝ) (k + 1 : ℝ) := by
  have hcont : Continuous (fun t : ℝ ↦ a k + (t - k)) := by fun_prop
  refine (hcont.intervalIntegrable (k : ℝ) (k + 1 : ℝ)).congr_uIoo ?_
  intro t ht
  rw [Set.uIoo_of_le (by linarith : (k : ℝ) ≤ k + 1)] at ht
  exact (slotLinearAge_eq_on_slot a ht.1.le ht.2).symm

private lemma intervalIntegrable_slotLinearAge (a : ℕ → ℝ) (K : ℕ) :
    IntervalIntegrable (slotLinearAge a) volume 0 (K : ℝ) := by
  induction K with
  | zero => simp
  | succ m ih =>
    push_cast
    exact ih.trans (intervalIntegrable_slotLinearAge_unit a m)

/-- **Trapezoid area identity on a unit slot**: the integral of `slotLinearAge aR` over `[k, k + 1]`
equals the trapezoid area `(aR k + (aR k + 1)) / 2`. -/
theorem trapezoidArea_eq (aR : ℕ → ℝ) (k : ℕ) :
    ∫ t in (k : ℝ)..(k + 1 : ℝ), slotLinearAge aR t = (aR k + (aR k + 1)) / 2 := by
  have hcongr :
      ∫ t in (k : ℝ)..(k + 1 : ℝ), slotLinearAge aR t =
        ∫ t in (k : ℝ)..(k + 1 : ℝ), (aR k + (t - k)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) ?_
    intro t ht
    exact slotLinearAge_eq_on_slot aR ht.1.le ht.2
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ aR k) volume (k : ℝ) (k + 1 : ℝ) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t - k) volume (k : ℝ) (k + 1 : ℝ) :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have hintId : IntervalIntegrable (fun t : ℝ ↦ t) volume (k : ℝ) (k + 1 : ℝ) :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_sub hintId intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Unit-slot integral identity in slope-intercept form `aR k + 1 / 2`. -/
theorem trapezoidArea_eq_add_half (aR : ℕ → ℝ) (k : ℕ) :
    ∫ t in (k : ℝ)..(k + 1 : ℝ), slotLinearAge aR t = aR k + 1 / 2 := by
  rw [trapezoidArea_eq]
  ring

/-- Cumulative continuous-time AoIR integral over `K : ℕ` unit slots `[0, K]`. -/
theorem integral_slotLinearAge_eq_sum (aR : ℕ → ℝ) (K : ℕ) :
    ∫ t in (0 : ℝ)..(K : ℝ), slotLinearAge aR t = (∑ k ∈ Finset.range K, aR k) + K / 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_slotLinearAge aR m) (intervalIntegrable_slotLinearAge_unit aR m)
    push_cast
    rw [← hadj, ih, trapezoidArea_eq_add_half, Finset.sum_range_succ]
    ring

/-- **Time-average AoIR trapezoid identity**: over `K ≥ 1` unit slots, the continuous-time average
AoIR over `[0, K]` equals the discrete slot-beginning average plus `1 / 2`. -/
theorem timeAvgAoIR_eq_slotAvg_add_half (aR : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (∫ t in (0 : ℝ)..(K : ℝ), slotLinearAge aR t) / K =
      (∑ k ∈ Finset.range K, aR k) / K + 1 / 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [integral_slotLinearAge_eq_sum]
  field_simp

/-- Per-slot energy consumption for sensing cost `eS` and transmission cost `eT`. -/
@[expose]
def slotEnergy (eS eT : ℝ) (sense transmit : Bool) : ℝ :=
  (if sense then eS else 0) + (if transmit then eT else 0)

theorem slotEnergy_def (eS eT : ℝ) (sense transmit : Bool) :
    slotEnergy eS eT sense transmit =
      (if sense then eS else 0) + (if transmit then eT else 0) := rfl

@[simp, grind =]
theorem slotEnergy_apply (eS eT : ℝ) (sense transmit : Bool) :
    slotEnergy eS eT sense transmit =
      (if sense then eS else 0) + (if transmit then eT else 0) := rfl

/-- When sensing and transmission energy costs are nonnegative, per-slot energy consumption is
nonnegative. -/
theorem slotEnergy_nonneg {eS eT : ℝ} (heS : 0 ≤ eS) (heT : 0 ≤ eT) (sense transmit : Bool) :
    0 ≤ slotEnergy eS eT sense transmit := by
  cases sense <;> cases transmit <;> simp <;> linarith

/-- Finite-horizon weighted average cost over `K ≥ 1` slots equals the continuous-time average
AoIR plus `ω` times the average slot energy, minus `1 / 2`. -/
theorem weightedSlotAvg_eq_continuous_sub_half (eS eT ω : ℝ) (aR : ℕ → ℝ)
    (sense transmit : ℕ → Bool) {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K, (aR k + ω * slotEnergy eS eT (sense k) (transmit k))) / K =
      (∫ t in (0 : ℝ)..(K : ℝ), slotLinearAge aR t) / K +
        ω * ((∑ k ∈ Finset.range K, slotEnergy eS eT (sense k) (transmit k)) / K) - 1 / 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [timeAvgAoIR_eq_slotAvg_add_half aR hK, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- **Constrained energy-age Lagrangian optimality**: for any policy space `Policy`, average age
objective `avgAge : Policy → ℝ`, average energy consumption `avgEnergy : Policy → ℝ`, and weight
`ω > 0`, if `πStar` minimizes `π ↦ avgAge π + ω * avgEnergy π` over `Policy` and attains the energy
budget `avgEnergy πStar = Emax`, then `πStar` minimizes `avgAge` over all policies `π` satisfying
`avgEnergy π ≤ Emax`. -/
theorem pareto_constrained_of_weighted_min {Policy : Type*} (avgAge avgEnergy : Policy → ℝ)
    {ω Emax : ℝ} (hω : 0 < ω) (πStar : Policy)
    (hmin : ∀ π : Policy, avgAge πStar + ω * avgEnergy πStar ≤ avgAge π + ω * avgEnergy π)
    (henergy : avgEnergy πStar = Emax) :
    ∀ π : Policy, avgEnergy π ≤ Emax → avgAge πStar ≤ avgAge π := by
  intro π hπ
  have hweighted := hmin π
  rw [henergy] at hweighted
  have hmul : ω * avgEnergy π ≤ ω * Emax := mul_le_mul_of_nonneg_left hπ hω.le
  linarith

/-- **Constrained energy-age optimality via convex randomization of two weighted-sum minimizers**:
if two policies `π₁` and `π₂` both minimize `π ↦ avgAge π + ω * avgEnergy π` for some `ω > 0`
and straddle the budget `avgEnergy π₁ ≤ Emax ≤ avgEnergy π₂` with `avgEnergy π₁ < avgEnergy π₂`,
then there exists a randomization weight `θ ∈ [0, 1]` whose convex mixture achieves energy
`Emax` and minimizes `avgAge` over all policies satisfying `avgEnergy π ≤ Emax`. -/
theorem pareto_constrained_of_two_weighted_mins {Policy : Type*} (avgAge avgEnergy : Policy → ℝ)
    {ω Emax : ℝ} (hω : 0 < ω) (π₁ π₂ : Policy)
    (hmin₁ : ∀ π : Policy, avgAge π₁ + ω * avgEnergy π₁ ≤ avgAge π + ω * avgEnergy π)
    (hmin₂ : ∀ π : Policy, avgAge π₂ + ω * avgEnergy π₂ ≤ avgAge π + ω * avgEnergy π)
    (hle₁ : avgEnergy π₁ ≤ Emax) (hle₂ : Emax ≤ avgEnergy π₂)
    (hlt : avgEnergy π₁ < avgEnergy π₂) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 - θ) * avgEnergy π₁ + θ * avgEnergy π₂ = Emax ∧
      ∀ π : Policy, avgEnergy π ≤ Emax → (1 - θ) * avgAge π₁ + θ * avgAge π₂ ≤ avgAge π := by
  set θ := (Emax - avgEnergy π₁) / (avgEnergy π₂ - avgEnergy π₁)
  have hpos : 0 < avgEnergy π₂ - avgEnergy π₁ := sub_pos.mpr hlt
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle₁) hpos.le
  have hle_one : θ ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hle₂ _)
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hle_one
  have henergy : (1 - θ) * avgEnergy π₁ + θ * avgEnergy π₂ = Emax := by
    have hne : avgEnergy π₂ - avgEnergy π₁ ≠ 0 := hpos.ne'
    dsimp [θ]
    field_simp
    ring
  refine ⟨θ, hθ0, hle_one, henergy, fun π hπ ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hmin₁ π) hθ1
  have h2 := mul_le_mul_of_nonneg_left (hmin₂ π) hθ0
  have hmul : ω * avgEnergy π ≤ ω * Emax := mul_le_mul_of_nonneg_left hπ hω.le
  nlinarith

/-- Non-vacuity witness on a concrete multi-slot trajectory (`(aT₀, aR₀) = (2, 3)` followed by
failed sense-transmit, failed retransmit, and successful retransmit): verifies the invariant
`1 ≤ AoIT ≤ AoIR`, the AoIR drop upon retransmission success, and the 3-slot continuous-time
average AoIR integral. -/
theorem aoi_slot_trajectory_witness :
    let step : ℕ → Bool × Bool × Bool
      | 0 => (true, true, false)
      | 1 => (false, true, false)
      | _ => (false, true, true)
    let aR : ℕ → ℝ := fun k ↦ ((slotAgesAt 2 3 step k).2 : ℝ)
    slotAgesAt 2 3 step 1 = (1, 4) ∧
      slotAgesAt 2 3 step 2 = (2, 5) ∧
      slotAgesAt 2 3 step 3 = (3, 3) ∧
      (∫ t in (0 : ℝ)..(3 : ℝ), slotLinearAge aR t) / 3 = 9 / 2 := by
  intro step aR
  refine ⟨rfl, rfl, rfl, ?_⟩
  have havg := timeAvgAoIR_eq_slotAvg_add_half aR (K := 3) (by omega)
  norm_num [aR, step, Finset.sum_range_succ] at havg ⊢
  linarith

end Papers.arxiv_2108_06007
