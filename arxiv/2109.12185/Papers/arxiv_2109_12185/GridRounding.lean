module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12185.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectilinear Comparison, Grid Rounding, and Claim 1

Formalization of Lemma 3.1 (`\label{lm:sqrt2}`, `main.tex:839-847`), the axis-aligned `ε`-grid
rounding primitives, counterexamples to the literal `(n - 1) ε` rounding bound in Claim 1
(`main.tex:1035-1038`), and the sharp repaired rounding bound `optGrid ≤ optRect + (2 * n - 1) * ε`
for Section 3 (`sec:sqrt2`) of *Message Delivery in the Plane by Robots with Different Speeds*
(`arXiv:2109.12185`).

## Main definitions

* `gridPoint`, `IsGridPoint`, `nearestGridCoord`, `nearestGridPoint`: `ε`-spaced axis-aligned grid
  aligned at `S`.
* `GridDeliverySchedule`, `optGrid`: rectilinear delivery schedules whose handovers occur at grid
  vertices.

## Main results

* `lm_sqrt2` (Lemma 3.1, `\label{lm:sqrt2}`, `main.tex:839-847`):
  `optRect I ≤ √2 * optEucl I`.
* `exists_grid_schedule_of_chain`: realizability of distinct-robot grid handover chains.
* `claim1_literal_counterexample_one`, `claim1_literal_counterexample_two`: counterexamples showing
  the literal `Opt_Rect + (n - 1) ε` bound in Claim 1 (`main.tex:1035-1038`) fails for `n = 1` and
  `n = 2`.
* `claim1_repaired`: sharp repaired Claim 1 (`optGrid S ε I' ≤ optRect I + (2 * n - 1) * ε`).
-/

public section

namespace Papers.arxiv_2109_12185

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Section 1: Lemma 3.1 (`Opt_Rect ≤ √2 · Opt_Eucl`) -/

/-- **Lemma 3.1** (`\label{lm:sqrt2}`, `main.tex:839-847`):
For any `n` robots with at least one positive-speed robot, the optimal rectilinear delivery time is
at most `√2` times the optimal Euclidean delivery time. -/
theorem lm_sqrt2 {n : ℕ} (I : Instance n) (hpos : ∃ i, 0 < I.speed i) :
    optRect I ≤ Real.sqrt 2 * optEucl I := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← div_le_iff₀' hsq2]
  refine le_optEucl hpos fun s ↦ ?_
  rw [div_le_iff₀' hsq2]
  simpa using optRect_le_of_schedule s.toRectScaleSqrtTwo

/-! ### Section 2: Axis-Aligned `ε`-Grid and Nearest-Vertex Rounding -/

/-- Grid vertex `(S.0 + ix * ε, S.1 + iy * ε)` on the `ε`-grid aligned at `S`. -/
noncomputable def gridPoint (S : Plane) (ε : ℝ) (ix iy : ℤ) : Plane :=
  mkPlane (S 0 + (ix : ℝ) * ε) (S 1 + (iy : ℝ) * ε)

/-- Coordinate formula for `gridPoint` at index `0`. -/
@[simp]
theorem gridPoint_zero (S : Plane) (ε : ℝ) (ix iy : ℤ) :
    gridPoint S ε ix iy 0 = S 0 + (ix : ℝ) * ε := by
  simp [gridPoint]

/-- Coordinate formula for `gridPoint` at index `1`. -/
@[simp]
theorem gridPoint_one (S : Plane) (ε : ℝ) (ix iy : ℤ) :
    gridPoint S ε ix iy 1 = S 1 + (iy : ℝ) * ε := by
  simp [gridPoint]

/-- A point lies on the `ε`-grid aligned at `S` if it equals `gridPoint S ε ix iy` for some
integers `ix, iy`. -/
def IsGridPoint (S : Plane) (ε : ℝ) (p : Plane) : Prop :=
  ∃ ix iy : ℤ, p = gridPoint S ε ix iy

/-- Characterization of `IsGridPoint` in terms of integer grid coordinates. -/
theorem isGridPoint_iff (S : Plane) (ε : ℝ) (p : Plane) :
    IsGridPoint S ε p ↔ ∃ ix iy : ℤ, p = gridPoint S ε ix iy := by
  rfl

/-- Rectilinear distance between two grid vertices is `ε * (|ix₁ - ix₂| + |iy₁ - iy₂|)`. -/
theorem rectDist_gridPoint (S : Plane) {ε : ℝ} (hε : 0 ≤ ε) (ix₁ iy₁ ix₂ iy₂ : ℤ) :
    rectDist (gridPoint S ε ix₁ iy₁) (gridPoint S ε ix₂ iy₂) =
      (|(ix₁ : ℝ) - (ix₂ : ℝ)| + |(iy₁ : ℝ) - (iy₂ : ℝ)|) * ε := by
  unfold gridPoint
  rw [rectDist_mkPlane]
  have h0 : S 0 + (ix₁ : ℝ) * ε - (S 0 + (ix₂ : ℝ) * ε) = ((ix₁ : ℝ) - (ix₂ : ℝ)) * ε := by ring
  have h1 : S 1 + (iy₁ : ℝ) * ε - (S 1 + (iy₂ : ℝ) * ε) = ((iy₁ : ℝ) - (iy₂ : ℝ)) * ε := by ring
  rw [h0, h1, abs_mul, abs_mul, abs_of_nonneg hε, add_mul]

/-- The source `S` is always a grid vertex `(0, 0)`. -/
theorem isGridPoint_origin (S : Plane) (ε : ℝ) : IsGridPoint S ε S := by
  refine ⟨0, 0, plane_ext ?_ ?_⟩ <;> simp [gridPoint]

/-- Nearest integer grid coordinate along a single axis. -/
noncomputable def nearestGridCoord (s0 ε x : ℝ) : ℤ :=
  round ((x - s0) / ε)

/-- Nearest grid vertex to `p` on the `ε`-grid aligned at `S`. -/
noncomputable def nearestGridPoint (S : Plane) (ε : ℝ) (p : Plane) : Plane :=
  gridPoint S ε (nearestGridCoord (S 0) ε (p 0)) (nearestGridCoord (S 1) ε (p 1))

/-- Characterization of `nearestGridPoint` as `gridPoint` at the rounded coordinates. -/
theorem nearestGridPoint_eq (S : Plane) (ε : ℝ) (p : Plane) :
    nearestGridPoint S ε p =
      gridPoint S ε (nearestGridCoord (S 0) ε (p 0)) (nearestGridCoord (S 1) ε (p 1)) := by
  rfl

/-- `nearestGridPoint S ε p` is a grid point. -/
theorem isGridPoint_nearestGridPoint (S : Plane) (ε : ℝ) (p : Plane) :
    IsGridPoint S ε (nearestGridPoint S ε p) :=
  ⟨nearestGridCoord (S 0) ε (p 0), nearestGridCoord (S 1) ε (p 1), rfl⟩

/-- `nearestGridPoint` fixes points already on the grid when `ε > 0`. -/
theorem nearestGridPoint_of_isGridPoint {S : Plane} {ε : ℝ} (hε : 0 < ε) {p : Plane}
    (hp : IsGridPoint S ε p) : nearestGridPoint S ε p = p := by
  obtain ⟨ix, iy, rfl⟩ := hp
  unfold nearestGridPoint nearestGridCoord gridPoint
  apply plane_ext
  · simp only [mkPlane_zero, add_sub_cancel_left, mul_div_cancel_right₀ _ hε.ne', round_intCast]
  · simp only [mkPlane_one, add_sub_cancel_left, mul_div_cancel_right₀ _ hε.ne', round_intCast]

/-- Rounding error along a single coordinate is at most `ε / 2`. -/
private theorem abs_sub_nearestGridCoord_le (s0 : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |x - (s0 + (nearestGridCoord s0 ε x : ℝ) * ε)| ≤ ε / 2 := by
  have h1 : |(x - s0) / ε - (round ((x - s0) / ε) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round ((x - s0) / ε)
  have h2 : x - (s0 + (nearestGridCoord s0 ε x : ℝ) * ε) =
      ((x - s0) / ε - (round ((x - s0) / ε) : ℝ)) * ε := by
    dsimp [nearestGridCoord]
    field_simp [hε.ne']
    ring
  rw [h2, abs_mul, abs_of_pos hε]
  linarith [mul_le_mul_of_nonneg_right h1 hε.le]

/-- Nearest grid rounding moves any point by rectilinear distance at most `ε`. -/
theorem rectDist_nearestGridPoint_le (S : Plane) {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    rectDist p (nearestGridPoint S ε p) ≤ ε := by
  have hp : p = mkPlane (p 0) (p 1) := plane_ext (by simp) (by simp)
  have hrew : rectDist p (nearestGridPoint S ε p) =
      rectDist (mkPlane (p 0) (p 1))
        (mkPlane (S 0 + (nearestGridCoord (S 0) ε (p 0) : ℝ) * ε)
          (S 1 + (nearestGridCoord (S 1) ε (p 1) : ℝ) * ε)) := by
    rw [← hp, nearestGridPoint_eq, gridPoint]
  rw [hrew, rectDist_mkPlane]
  have h0 := abs_sub_nearestGridCoord_le (S 0) hε (p 0)
  have h1 := abs_sub_nearestGridCoord_le (S 1) hε (p 1)
  linarith

/-- Nearest grid rounding moves any point by Euclidean distance at most `ε`. -/
theorem dist_nearestGridPoint_le (S : Plane) {ε : ℝ} (hε : 0 < ε) (p : Plane) :
    dist p (nearestGridPoint S ε p) ≤ ε :=
  le_trans (dist_le_rectDist _ _) (rectDist_nearestGridPoint_le S hε p)

/-! ### Section 3: Grid Delivery Schedules and Optimal Grid Time -/

/-- A delivery schedule on the `ε`-grid aligned at `S`: a rectilinear delivery schedule whose
handover points all lie on the grid vertices. -/
structure GridDeliverySchedule (S : Plane) (ε : ℝ) {n : ℕ} (I : Instance n) where
  /-- Underlying rectilinear delivery schedule. -/
  sched : DeliverySchedule rectDist I
  /-- Every pickup, handover, and delivery point lies on the grid. -/
  points_on_grid : ∀ j : Fin (sched.hops + 1), IsGridPoint S ε (sched.point j)

/-- Optimal delivery time on the `ε`-grid aligned at `S`. -/
noncomputable def optGrid (S : Plane) (ε : ℝ) {n : ℕ} (I : Instance n) : ℝ :=
  sInf {T : ℝ | ∃ s : GridDeliverySchedule S ε I, s.sched.totalTime = T}

/-- Any grid delivery schedule upper-bounds `optGrid`. -/
theorem optGrid_le_of_schedule {S : Plane} {ε : ℝ} {n : ℕ} {I : Instance n}
    (s : GridDeliverySchedule S ε I) : optGrid S ε I ≤ s.sched.totalTime := by
  refine csInf_le ⟨0, ?_⟩ ⟨s, rfl⟩
  rintro T ⟨g, rfl⟩
  exact g.sched.totalTime_nonneg

/-- `optRect I ≤ optGrid S ε I` whenever a grid schedule exists (in particular when `S`, `D` are
grid vertices and some robot has positive speed). -/
theorem optRect_le_optGrid {S : Plane} {ε : ℝ} {n : ℕ} {I : Instance n}
    (hne : ({T : ℝ | ∃ s : GridDeliverySchedule S ε I, s.sched.totalTime = T}).Nonempty) :
    optRect I ≤ optGrid S ε I := by
  refine le_csInf hne ?_
  rintro T ⟨g, rfl⟩
  exact optRect_le_of_schedule g.sched

/-- Lower-bound principle for `optGrid`. -/
theorem le_optGrid {S : Plane} {ε : ℝ} {n : ℕ} {I : Instance n} {B : ℝ}
    (hne : ({T : ℝ | ∃ s : GridDeliverySchedule S ε I, s.sched.totalTime = T}).Nonempty)
    (hB : ∀ s : GridDeliverySchedule S ε I, B ≤ s.sched.totalTime) :
    B ≤ optGrid S ε I := by
  refine le_csInf hne ?_
  rintro T ⟨g, rfl⟩
  exact hB g

/-- Realizability of a distinct-robot grid handover chain as a `GridDeliverySchedule`. -/
theorem exists_grid_schedule_of_chain {S : Plane} {ε : ℝ} {n k : ℕ} (I : Instance n) (hk : 0 < k)
    (c : Fin k → Fin n) (hc : Function.Injective c)
    (q : Fin (k + 1) → Plane) (t : Fin (k + 1) → ℝ)
    (hq_grid : ∀ j, IsGridPoint S ε (q j))
    (ht0 : 0 ≤ t 0) (ht_mono : Monotone t)
    (hq0 : q 0 = I.source) (hqk : q ⟨k, Nat.lt_succ_self k⟩ = I.dest)
    (hstart : ∀ j : Fin k, rectDist (I.pos (c j)) (q j.castSucc) ≤ I.speed (c j) * t j.castSucc)
    (hleg : ∀ j : Fin k, rectDist (q j.castSucc) (q j.succ) ≤
      I.speed (c j) * (t j.succ - t j.castSucc)) :
    ∃ g : GridDeliverySchedule S ε I, g.sched.totalTime = t ⟨k, Nat.lt_succ_self k⟩ := by
  classical
  let f : Fin n → ℝ → Plane := fun i ↦
    if h : ∃ j : Fin k, c j = i then
      let j := Classical.choose h
      twoSegmentTraj (I.pos i) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ)
    else
      fun _ ↦ I.pos i
  have hf_eq : ∀ j : Fin k, f (c j) =
      twoSegmentTraj (I.pos (c j)) (q j.castSucc) (q j.succ) (t j.castSucc) (t j.succ) := by
    intro j
    have hex : ∃ j' : Fin k, c j' = c j := ⟨j, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    rw [hc (Classical.choose_spec hex)]
  have hvalid : ∀ i, IsValidTrajectory rectDist (I.pos i) (I.speed i) (f i) := by
    intro i
    by_cases hex : ∃ j : Fin k, c j = i
    · obtain ⟨j, rfl⟩ := hex
      rw [hf_eq j]
      exact isValidTrajectory_twoSegment_rect (I.speed_nonneg (c j))
        (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
        (ht_mono (Fin.castSucc_le_succ j)) (hstart j) (hleg j)
    · simp only [f, hex, ↓reduceDIte]
      exact isValidTrajectory_const rectDist_self (I.pos i) (I.speed_nonneg i)
  have hAtStart : ∀ j : Fin k, f (c j) (t j.castSucc) = q j.castSucc := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t1 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc))) fun h0 ↦ ?_
    have hd : rectDist (I.pos (c j)) (q j.castSucc) ≤ 0 := by simpa [h0] using hstart j
    exact (rectDist_eq_zero_iff _ _).mp (le_antisymm hd (rectDist_nonneg _ _))
  have hAtEnd : ∀ j : Fin k, f (c j) (t j.succ) = q j.succ := by
    intro j
    rw [hf_eq j]
    refine twoSegmentTraj_at_t2 (le_trans ht0 (ht_mono (Fin.zero_le j.castSucc)))
      (ht_mono (Fin.castSucc_le_succ j))
      (fun h0 ↦ (rectDist_eq_zero_iff _ _).mp
        (le_antisymm (by simpa [h0] using hstart j) (rectDist_nonneg _ _)))
      (fun h12 ↦ (rectDist_eq_zero_iff _ _).mp
        (le_antisymm (by simpa [h12] using hleg j) (rectDist_nonneg _ _)))
  let sched : DeliverySchedule rectDist I :=
    { traj := f
      valid_traj := hvalid
      hops := k
      hops_pos := hk
      carriers := c
      times := t
      t0_nonneg := ht0
      times_mono := ht_mono
      pickup := by simpa [hq0] using hAtStart ⟨0, hk⟩
      handover := fun j hj ↦ (hAtEnd ⟨j, Nat.lt_of_succ_lt hj⟩).trans
        (hAtStart ⟨j + 1, hj⟩).symm
      deliver := by
        have hlast : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k).succ =
            ⟨k, Nat.lt_succ_self k⟩ := by ext; simp; omega
        have h1 := hAtEnd ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
        rw [hlast, hqk] at h1
        exact h1 }
  refine ⟨⟨sched, fun j ↦ ?_⟩, sched.totalTime_eq⟩
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : sched.point (Fin.last k) = I.dest := sched.point_last
    rw [hlast, ← hqk]
    exact hq_grid ⟨k, Nat.lt_succ_self k⟩
  · have hpt : sched.point j'.castSucc = q j'.castSucc := by
      rw [← sched.traj_start_eq_point j']
      exact hAtStart j'
    rw [hpt]
    exact hq_grid j'.castSucc

/-! ### Section 4: Claim 1 Counterexamples and Sharp Repaired Bound -/

/-- Counterexample to the literal `Grid(p') ≤ Opt_Rect(p) + (n - 1) ε` bound in Claim 1
(`main.tex:1035-1038`) for `n = 1`, `ε = 1`, `S = (0, 0)`, `D = (1, 0)`, `p₁ = (3/5, 3/5)` with
`v₁ = 1` and nearest grid vertex `p₁' = (1, 1)`: `Opt_Rect = 11/5` while `Grid(p₁') = 3 > 11/5`. -/
theorem claim1_literal_counterexample_one :
    let S : Plane := mkPlane 0 0
    let D : Plane := mkPlane 1 0
    let I : Instance 1 :=
      { source := S, dest := D, pos := ![mkPlane (3 / 5) (3 / 5)], speed := ![1],
        speed_nonneg := fun i ↦ by fin_cases i; norm_num }
    let I' : Instance 1 :=
      { source := S, dest := D, pos := ![nearestGridPoint S 1 (mkPlane (3 / 5) (3 / 5))],
        speed := ![1], speed_nonneg := fun i ↦ by fin_cases i; norm_num }
    IsGridPoint S 1 S ∧ IsGridPoint S 1 D ∧
      rectDist (I.pos 0) (I'.pos 0) ≤ 1 ∧
      optRect I + ((1 : ℕ) - 1 : ℝ) * 1 < optGrid S 1 I' := by
  let S : Plane := mkPlane 0 0
  let D : Plane := mkPlane 1 0
  let p1 : Plane := mkPlane (3 / 5) (3 / 5)
  let I : Instance 1 :=
    { source := S, dest := D, pos := ![p1], speed := ![1],
      speed_nonneg := fun i ↦ by fin_cases i; norm_num }
  let I' : Instance 1 :=
    { source := S, dest := D, pos := ![nearestGridPoint S 1 p1], speed := ![1],
      speed_nonneg := fun i ↦ by fin_cases i; norm_num }
  have hp1' : nearestGridPoint S 1 p1 = mkPlane 1 1 := by
    unfold nearestGridPoint nearestGridCoord gridPoint S p1
    have hr : round (3 / 5 : ℝ) = 1 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    apply plane_ext <;> simp [hr]
  refine ⟨isGridPoint_origin S 1,
    ⟨1, 0, by apply plane_ext <;> simp [gridPoint]⟩,
    rectDist_nearestGridPoint_le S zero_lt_one p1, ?_⟩
  have hoptI : optRect I ≤ 11 / 5 := by
    have h := optRect_le_solo I 0 (by simp [I])
    have hd1 : rectDist p1 S = 6 / 5 := by simp [p1, S]; norm_num
    have hd2 : rectDist S D = 1 := by simp [S, D]
    simpa [I, hd1, hd2] using le_trans h (by norm_num [I, hd1, hd2])
  have hgrid_ge : (3 : ℝ) ≤ optGrid S 1 I' := by
    have hpos : ∃ i, 0 < I'.speed i := ⟨0, by simp [I']⟩
    have hne : ({T : ℝ | ∃ s : GridDeliverySchedule S 1 I', s.sched.totalTime = T}).Nonempty := by
      obtain ⟨g, _⟩ := exists_grid_schedule_of_chain (S := S) (ε := 1) I' Nat.one_pos (fun _ ↦ 0)
        (fun a b _ ↦ Subsingleton.elim a b) ![S, D] ![2, 3]
        (fun j ↦ by
          fin_cases j
          · exact isGridPoint_origin S 1
          · exact ⟨1, 0, by apply plane_ext <;> simp [gridPoint, S, D]⟩)
        (by norm_num)
        (fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · norm_num
          · exact absurd hab (by decide)
          · exact le_rfl)
        rfl rfl
        (fun j ↦ by
          fin_cases j; change rectDist (nearestGridPoint S 1 p1) S ≤ 1 * 2
          rw [hp1']; simp [S]; norm_num)
        (fun j ↦ by fin_cases j; change rectDist S D ≤ 1 * (3 - 2); simp [S, D]; norm_num)
      exact ⟨g.sched.totalTime, g, rfl⟩
    have hrect_ge : (3 : ℝ) ≤ optRect I' := by
      refine le_optRect hpos fun s ↦ ?_
      have h0 := s.dist_start_le ⟨0, s.hops_pos⟩
      have hc0 : s.carriers ⟨0, s.hops_pos⟩ = 0 := Subsingleton.elim _ _
      have h0c : (⟨0, s.hops_pos⟩ : Fin s.hops).castSucc = 0 := rfl
      rw [hc0, h0c, s.point_zero] at h0
      have hd1 : rectDist (I'.pos 0) S = 2 := by
        change rectDist (nearestGridPoint S 1 p1) S = 2
        rw [hp1']; simp [S]; norm_num
      have ht0 : 2 ≤ s.times 0 := by
        change rectDist (I'.pos 0) S ≤ 1 * s.times 0 at h0
        linarith
      have htele : ∀ m (hm : m ≤ s.hops),
          rectDist (s.point 0) (s.point ⟨m, Nat.lt_succ_of_le hm⟩) ≤
            s.times ⟨m, Nat.lt_succ_of_le hm⟩ - s.times 0 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hprev := ihm (Nat.le_of_succ_le hm)
          let j : Fin s.hops := ⟨m, hm⟩
          have hleg := s.dist_leg_le j
          have hcj : s.carriers j = 0 := Subsingleton.elim _ _
          rw [hcj] at hleg
          change rectDist (s.point j.castSucc) (s.point j.succ) ≤
            1 * (s.times j.succ - s.times j.castSucc) at hleg
          have htri := rectDist_triangle (s.point 0) (s.point j.castSucc) (s.point j.succ)
          have hprev' : rectDist (s.point 0) (s.point j.castSucc) ≤
              s.times j.castSucc - s.times 0 := hprev
          change rectDist (s.point 0) (s.point j.succ) ≤ s.times j.succ - s.times 0
          linarith
      have hfull := htele s.hops le_rfl
      rw [s.point_zero, s.point_last, ← s.totalTime_eq] at hfull
      have hd2 : rectDist S D = 1 := by simp [S, D]
      change rectDist S D ≤ s.totalTime - s.times 0 at hfull
      linarith
    exact le_trans hrect_ge (optRect_le_optGrid hne)
  linarith

/-- Counterexample to the literal `Grid(p') ≤ Opt_Rect(p) + (n - 1) ε` bound in Claim 1
(`main.tex:1035-1038`) for `n = 2`, `ε = 1`, `S = (0, 0)`, `D = (2, 0)`,
`p₁ = (151/100, 51/100)` (`v₁ = 1`), `p₂ = (351/100, -51/100)` (`v₂ = 3/2`):
`p₁' = (2, 1)`, `p₂' = (4, -1)`, `Opt_Rect(p) ≤ 349/100`, while `Grid(p') ≥ 14/3 > 349/100 + 1`. -/
theorem claim1_literal_counterexample_two :
    let S : Plane := mkPlane 0 0
    let D : Plane := mkPlane 2 0
    let p1 : Plane := mkPlane (151 / 100) (51 / 100)
    let p2 : Plane := mkPlane (351 / 100) (-51 / 100)
    let I : Instance 2 :=
      { source := S, dest := D, pos := ![p1, p2], speed := ![1, 3 / 2],
        speed_nonneg := fun i ↦ by fin_cases i <;> norm_num }
    let I' : Instance 2 :=
      { source := S, dest := D,
        pos := ![nearestGridPoint S 1 p1, nearestGridPoint S 1 p2],
        speed := ![1, 3 / 2],
        speed_nonneg := fun i ↦ by fin_cases i <;> norm_num }
    IsGridPoint S 1 S ∧ IsGridPoint S 1 D ∧
      (∀ i, rectDist (I.pos i) (I'.pos i) ≤ 1) ∧
      optRect I + ((2 : ℕ) - 1 : ℝ) * 1 < optGrid S 1 I' := by
  let S : Plane := mkPlane 0 0
  let D : Plane := mkPlane 2 0
  let p1 : Plane := mkPlane (151 / 100) (51 / 100)
  let p2 : Plane := mkPlane (351 / 100) (-51 / 100)
  let I : Instance 2 :=
    { source := S, dest := D, pos := ![p1, p2], speed := ![1, 3 / 2],
      speed_nonneg := fun i ↦ by fin_cases i <;> norm_num }
  let I' : Instance 2 :=
    { source := S, dest := D,
      pos := ![nearestGridPoint S 1 p1, nearestGridPoint S 1 p2],
      speed := ![1, 3 / 2],
      speed_nonneg := fun i ↦ by fin_cases i <;> norm_num }
  have hp1' : nearestGridPoint S 1 p1 = mkPlane 2 1 := by
    unfold nearestGridPoint nearestGridCoord gridPoint S p1
    have hr1 : round (151 / 100 : ℝ) = 2 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    have hr2 : round (51 / 100 : ℝ) = 1 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    apply plane_ext
    · simp [hr1]
    · simp [hr2]
  have hp2' : nearestGridPoint S 1 p2 = mkPlane 4 (-1) := by
    unfold nearestGridPoint nearestGridCoord gridPoint S p2
    have hr1 : round (351 / 100 : ℝ) = 4 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    have hr2 : round (-51 / 100 : ℝ) = -1 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num
    apply plane_ext
    · simp [hr1]
    · simp [hr2]
  refine ⟨isGridPoint_origin S 1,
    ⟨2, 0, by apply plane_ext <;> simp [gridPoint]⟩,
    fun i ↦ by fin_cases i <;> exact rectDist_nearestGridPoint_le S zero_lt_one _, ?_⟩
  -- Upper bound `optRect I ≤ 349 / 100` via handover at `M = (41/100, 0)` at time `243/100`
  have hoptI : optRect I ≤ 349 / 100 := by
    let c : Fin 2 → Fin 2 := ![0, 1]
    have hc : Function.Injective c := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
    let M : Plane := mkPlane (41 / 100) 0
    let q : Fin 3 → Plane := ![S, M, D]
    let t : Fin 3 → ℝ := ![202 / 100, 243 / 100, 349 / 100]
    have hmono : Monotone t := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · norm_num [t]
      · norm_num [t]
      · exact absurd hab (by decide)
      · exact le_rfl
      · norm_num [t]
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact le_rfl
    obtain ⟨s, hs⟩ := exists_schedule_of_chain_rect I (by decide : 0 < 2) c hc q t
      (by norm_num [t]) hmono rfl rfl
      (fun j ↦ by
        fin_cases j
        · change rectDist p1 S ≤ 1 * (202 / 100); simp [p1, S]; norm_num
        · change rectDist p2 M ≤ (3 / 2) * (243 / 100); simp [p2, M]; norm_num)
      (fun j ↦ by
        fin_cases j
        · change rectDist S M ≤ 1 * (243 / 100 - 202 / 100); simp [S, M]; norm_num
        · change rectDist M D ≤ (3 / 2) * (349 / 100 - 243 / 100); simp [M, D]; norm_num)
    simpa [hs, t] using optRect_le_of_schedule s
  -- Lower bound `optGrid S 1 I' ≥ 14 / 3`
  have hgrid_ge : (14 / 3 : ℝ) ≤ optGrid S 1 I' := by
    have hne : ({T : ℝ | ∃ s : GridDeliverySchedule S 1 I', s.sched.totalTime = T}).Nonempty := by
      obtain ⟨g, _⟩ := exists_grid_schedule_of_chain (S := S) (ε := 1) I' Nat.one_pos (fun _ ↦ 1)
        (fun a b _ ↦ Subsingleton.elim a b) ![S, D] ![10 / 3, 14 / 3]
        (fun j ↦ by
          fin_cases j
          · exact isGridPoint_origin S 1
          · exact ⟨2, 0, by apply plane_ext <;> simp [gridPoint, S, D]⟩)
        (by norm_num)
        (fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · exact le_rfl
          · norm_num
          · exact absurd hab (by decide)
          · exact le_rfl)
        rfl rfl
        (fun j ↦ by
          fin_cases j; change rectDist (nearestGridPoint S 1 p2) S ≤ (3 / 2) * (10 / 3)
          rw [hp2']; simp [S]; norm_num)
        (fun j ↦ by
          fin_cases j; change rectDist S D ≤ (3 / 2) * (14 / 3 - 10 / 3); simp [S, D]; norm_num)
      exact ⟨g.sched.totalTime, g, rfl⟩
    refine le_optGrid hne fun g ↦ ?_
    have h0c : (⟨0, g.sched.hops_pos⟩ : Fin g.sched.hops).castSucc = 0 := rfl
    by_cases hfirst1 : g.sched.carriers ⟨0, g.sched.hops_pos⟩ = 1
    · -- Robot 1 picks up at `S`; max speed is `3/2`, total path `p2' → S → D` has `L¹` length `7`
      have h0 := g.sched.dist_start_le ⟨0, g.sched.hops_pos⟩
      rw [hfirst1, h0c, g.sched.point_zero] at h0
      have hd1 : rectDist (I'.pos 1) S = 5 := by
        change rectDist (nearestGridPoint S 1 p2) S = 5; rw [hp2']; simp [S]; norm_num
      have htele : ∀ m (hm : m ≤ g.sched.hops),
          rectDist (g.sched.point 0) (g.sched.point ⟨m, Nat.lt_succ_of_le hm⟩) ≤
            (3 / 2 : ℝ) * (g.sched.times ⟨m, Nat.lt_succ_of_le hm⟩ - g.sched.times 0) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hprev := ihm (Nat.le_of_succ_le hm)
          let j : Fin g.sched.hops := ⟨m, hm⟩
          have hleg := g.sched.dist_leg_le j
          have hvle : I'.speed (g.sched.carriers j) ≤ 3 / 2 := by
            rcases fin2_eq_zero_or_one (g.sched.carriers j) with h | h
            · simp [h, I']; norm_num
            · simp [h, I']
          have hdt : 0 ≤ g.sched.times j.succ - g.sched.times j.castSucc :=
            sub_nonneg.mpr (g.sched.times_mono (Fin.castSucc_le_succ j))
          have hstep := le_trans hleg (mul_le_mul_of_nonneg_right hvle hdt)
          have htri := rectDist_triangle (g.sched.point 0) (g.sched.point j.castSucc)
            (g.sched.point j.succ)
          have hprev' : rectDist (g.sched.point 0) (g.sched.point j.castSucc) ≤
              (3 / 2 : ℝ) * (g.sched.times j.castSucc - g.sched.times 0) := hprev
          change rectDist (g.sched.point 0) (g.sched.point j.succ) ≤
            (3 / 2 : ℝ) * (g.sched.times j.succ - g.sched.times 0)
          linarith
      have hfull := htele g.sched.hops le_rfl
      rw [g.sched.point_zero, g.sched.point_last, ← g.sched.totalTime_eq] at hfull
      have hd2 : rectDist S D = 2 := by simp [S, D]
      change rectDist (I'.pos 1) S ≤ (3 / 2 : ℝ) * g.sched.times 0 at h0
      change rectDist S D ≤ (3 / 2 : ℝ) * (g.sched.totalTime - g.sched.times 0) at hfull
      linarith
    · have hfirst0 : g.sched.carriers ⟨0, g.sched.hops_pos⟩ = 0 :=
        (fin2_eq_zero_or_one _).resolve_right hfirst1
      by_cases hall0 : ∀ j : Fin g.sched.hops, g.sched.carriers j = 0
      · -- Only robot 0 ever carries: `L¹` length `3 + 2 = 5` at speed `1`
        have h0 := g.sched.dist_start_le ⟨0, g.sched.hops_pos⟩
        rw [hfirst0, h0c, g.sched.point_zero] at h0
        have hd1 : rectDist (I'.pos 0) S = 3 := by
          change rectDist (nearestGridPoint S 1 p1) S = 3; rw [hp1']; simp [S]; norm_num
        have htele : ∀ m (hm : m ≤ g.sched.hops),
            rectDist (g.sched.point 0) (g.sched.point ⟨m, Nat.lt_succ_of_le hm⟩) ≤
              g.sched.times ⟨m, Nat.lt_succ_of_le hm⟩ - g.sched.times 0 := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hprev := ihm (Nat.le_of_succ_le hm)
            let j : Fin g.sched.hops := ⟨m, hm⟩
            have hleg := g.sched.dist_leg_le j
            rw [hall0 j] at hleg
            change rectDist (g.sched.point j.castSucc) (g.sched.point j.succ) ≤
              1 * (g.sched.times j.succ - g.sched.times j.castSucc) at hleg
            have htri := rectDist_triangle (g.sched.point 0) (g.sched.point j.castSucc)
              (g.sched.point j.succ)
            have hprev' : rectDist (g.sched.point 0) (g.sched.point j.castSucc) ≤
                g.sched.times j.castSucc - g.sched.times 0 := hprev
            change rectDist (g.sched.point 0) (g.sched.point j.succ) ≤
              g.sched.times j.succ - g.sched.times 0
            linarith
        have hfull := htele g.sched.hops le_rfl
        rw [g.sched.point_zero, g.sched.point_last, ← g.sched.totalTime_eq] at hfull
        have hd2 : rectDist S D = 2 := by simp [S, D]
        change rectDist (I'.pos 0) S ≤ 1 * g.sched.times 0 at h0
        change rectDist S D ≤ g.sched.totalTime - g.sched.times 0 at hfull
        linarith
      · -- Robot 0 picks up at `S` and first hands over to robot 1 at a grid vertex `Q = (ix, iy)`
        push Not at hall0
        classical
        have hex : ∃ m : ℕ, ∃ hm : m < g.sched.hops, g.sched.carriers ⟨m, hm⟩ = 1 := by
          obtain ⟨j, hj⟩ := hall0
          exact ⟨j.val, j.isLt, (fin2_eq_zero_or_one _).resolve_left hj⟩
        let m₀ := Nat.find hex
        obtain ⟨hm₀, hcm₀⟩ := Nat.find_spec hex
        have hbefore : ∀ r < m₀, ∀ hr : r < g.sched.hops, g.sched.carriers ⟨r, hr⟩ = 0 := by
          intro r hr hrb
          by_contra hne
          exact Nat.find_min hex hr ⟨hrb, (fin2_eq_zero_or_one _).resolve_left hne⟩
        let j₀ : Fin g.sched.hops := ⟨m₀, hm₀⟩
        obtain ⟨ix, iy, hQeq⟩ := g.points_on_grid j₀.castSucc
        have h0 := g.sched.dist_start_le ⟨0, g.sched.hops_pos⟩
        rw [hfirst0, h0c, g.sched.point_zero] at h0
        have hd1 : rectDist (I'.pos 0) S = 3 := by
          change rectDist (nearestGridPoint S 1 p1) S = 3; rw [hp1']; simp [S]; norm_num
        have htele1 : ∀ m (hm : m ≤ m₀),
            rectDist (g.sched.point 0) (g.sched.point ⟨m, by omega⟩) ≤
              g.sched.times ⟨m, by omega⟩ - g.sched.times 0 := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hprev := ihm (Nat.le_of_succ_le hm)
            let j : Fin g.sched.hops := ⟨m, by omega⟩
            have hleg := g.sched.dist_leg_le j
            rw [hbefore m (by omega) (by omega)] at hleg
            change rectDist (g.sched.point j.castSucc) (g.sched.point j.succ) ≤
              1 * (g.sched.times j.succ - g.sched.times j.castSucc) at hleg
            have htri := rectDist_triangle (g.sched.point 0) (g.sched.point j.castSucc)
              (g.sched.point j.succ)
            have hprev' : rectDist (g.sched.point 0) (g.sched.point j.castSucc) ≤
                g.sched.times j.castSucc - g.sched.times 0 := hprev
            change rectDist (g.sched.point 0) (g.sched.point j.succ) ≤
              g.sched.times j.succ - g.sched.times 0
            linarith
        have hSQ : 3 + rectDist S (g.sched.point j₀.castSucc) ≤ g.sched.times j₀.castSucc := by
          have h1 := htele1 m₀ le_rfl
          rw [g.sched.point_zero] at h1
          have h1' : rectDist S (g.sched.point j₀.castSucc) ≤
              g.sched.times j₀.castSucc - g.sched.times 0 := h1
          change rectDist (I'.pos 0) S ≤ 1 * g.sched.times 0 at h0
          linarith
        have hp2Q : rectDist (mkPlane 4 (-1)) (g.sched.point j₀.castSucc) ≤
            (3 / 2 : ℝ) * g.sched.times j₀.castSucc := by
          have h := g.sched.dist_start_le j₀
          rw [hcm₀] at h
          change rectDist (nearestGridPoint S 1 p2) (g.sched.point j₀.castSucc) ≤
            (3 / 2 : ℝ) * g.sched.times j₀.castSucc at h
          rwa [hp2'] at h
        have htele2 : ∀ d (hd : m₀ + d ≤ g.sched.hops),
            rectDist (g.sched.point j₀.castSucc) (g.sched.point ⟨m₀ + d, by omega⟩) ≤
              (3 / 2 : ℝ) * (g.sched.times ⟨m₀ + d, by omega⟩ - g.sched.times j₀.castSucc) := by
          intro d
          induction d with
          | zero => intro _; simp [j₀]
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            let j : Fin g.sched.hops := ⟨m₀ + d, by omega⟩
            have hleg := g.sched.dist_leg_le j
            have hvle : I'.speed (g.sched.carriers j) ≤ 3 / 2 := by
              rcases fin2_eq_zero_or_one (g.sched.carriers j) with h | h
              · simp [h, I']; norm_num
              · simp [h, I']
            have hdt : 0 ≤ g.sched.times j.succ - g.sched.times j.castSucc :=
              sub_nonneg.mpr (g.sched.times_mono (Fin.castSucc_le_succ j))
            have hstep := le_trans hleg (mul_le_mul_of_nonneg_right hvle hdt)
            have htri := rectDist_triangle (g.sched.point j₀.castSucc)
              (g.sched.point j.castSucc) (g.sched.point j.succ)
            have hprev' : rectDist (g.sched.point j₀.castSucc) (g.sched.point j.castSucc) ≤
                (3 / 2 : ℝ) * (g.sched.times j.castSucc - g.sched.times j₀.castSucc) := hprev
            change rectDist (g.sched.point j₀.castSucc) (g.sched.point j.succ) ≤
              (3 / 2 : ℝ) * (g.sched.times j.succ - g.sched.times j₀.castSucc)
            linarith
        have hQD : rectDist (g.sched.point j₀.castSucc) D ≤
            (3 / 2 : ℝ) * (g.sched.totalTime - g.sched.times j₀.castSucc) := by
          have h1 := htele2 (g.sched.hops - m₀) (by omega)
          have hidx : (⟨m₀ + (g.sched.hops - m₀), by omega⟩ : Fin (g.sched.hops + 1)) =
              ⟨g.sched.hops, Nat.lt_succ_self g.sched.hops⟩ := by ext; simp; omega
          rw [hidx, g.sched.point_last, ← g.sched.totalTime_eq] at h1
          exact h1
        rw [hQeq] at hSQ hp2Q hQD
        have hQ_coords : gridPoint S 1 ix iy = mkPlane (ix : ℝ) (iy : ℝ) := by
          apply plane_ext <;> simp [gridPoint, S]
        rw [hQ_coords] at hSQ hp2Q hQD
        simp only [S, D, rectDist_mkPlane, zero_sub, sub_zero, abs_neg] at hSQ hp2Q hQD
        rcases le_or_gt ix 0 with hix | hix
        · have hixr : (ix : ℝ) ≤ 0 := Int.cast_nonpos.mpr hix
          have h1 : 4 - (ix : ℝ) ≤ |4 - (ix : ℝ)| := le_abs_self _
          have h2 : 2 - (ix : ℝ) ≤ |(ix : ℝ) - 2| := by rw [abs_sub_comm]; exact le_abs_self _
          have h3 : (1 : ℝ) ≤ |-1 - (iy : ℝ)| + |(iy : ℝ)| := by
            have := abs_sub_le (-1 : ℝ) (iy : ℝ) 0
            simp at this
            linarith
          linarith
        · have hix1 : (1 : ℝ) ≤ (ix : ℝ) := by exact_mod_cast hix
          have h1 : (ix : ℝ) ≤ |(ix : ℝ)| := le_abs_self _
          have h2 : 2 - (ix : ℝ) ≤ |(ix : ℝ) - 2| := by rw [abs_sub_comm]; exact le_abs_self _
          have h3 : (0 : ℝ) ≤ |(iy : ℝ)| := abs_nonneg _
          linarith
  have h21 : ((2 : ℕ) - 1 : ℝ) * 1 = 1 := by norm_num
  have hbound : optRect I + ((2 : ℕ) - 1 : ℝ) * 1 ≤ 449 / 100 := by linarith
  exact lt_of_le_of_lt hbound (lt_of_lt_of_le (by norm_num) hgrid_ge)

/-- **Sharp Repaired Claim 1** (`main.tex:1035-1054`):
If `n ≥ 1`, `ε > 0`, every robot has speed at least `1`, `I.source` and `I.dest` are vertices of
the `ε`-grid aligned at `S`, and `I'` moves each starting position `I.pos i` to a grid vertex
`I'.pos i` within rectilinear distance `ε`, then `optGrid S ε I' ≤ optRect I + (2 * n - 1) * ε`. -/
theorem claim1_repaired {n : ℕ} (hn : 0 < n) {S : Plane} {ε : ℝ} (hε : 0 < ε)
    (I I' : Instance n)
    (hS : I'.source = I.source) (hD : I'.dest = I.dest) (hspd : I'.speed = I.speed)
    (hge1 : ∀ i, 1 ≤ I.speed i)
    (hS_grid : IsGridPoint S ε I.source) (hD_grid : IsGridPoint S ε I.dest)
    (hpos_near : ∀ i, rectDist (I.pos i) (I'.pos i) ≤ ε) :
    optGrid S ε I' ≤ optRect I + (2 * (n : ℝ) - 1) * ε := by
  have hpos : ∃ i, 0 < I.speed i := ⟨⟨0, hn⟩, by linarith [hge1 ⟨0, hn⟩]⟩
  suffices h : optGrid S ε I' - (2 * (n : ℝ) - 1) * ε ≤ optRect I by linarith
  refine le_optRect hpos fun s_raw ↦ ?_
  obtain ⟨s, hinj, hk_le_n, htime_eq⟩ := s_raw.exists_injective_carriers
  rw [← htime_eq]
  let k : ℕ := s.hops
  have hk : 0 < k := s.hops_pos
  let q' : Fin (k + 1) → Plane := fun j ↦ nearestGridPoint S ε (s.point j)
  let shift : Fin (k + 1) → ℝ := fun j ↦
    if j.val = 0 then ε
    else if j.val < k then (2 * (j.val : ℝ)) * ε
    else (2 * (k : ℝ) - 1) * ε
  have hshift_zero : shift 0 = ε := by simp [shift]
  have hshift_mid : ∀ a : Fin (k + 1), a.val ≠ 0 → a.val < k → shift a = 2 * (a.val : ℝ) * ε := by
    intro a ha0 hak
    have hne : a ≠ 0 := fun h ↦ ha0 (by simp [h])
    simp [shift, hne, hak]
  have hshift_last : shift ⟨k, Nat.lt_succ_self k⟩ = (2 * (k : ℝ) - 1) * ε := by
    simp [shift, hk.ne']
  let t' : Fin (k + 1) → ℝ := fun j ↦ s.times j + shift j
  have hshift_mono : Monotone shift := by
    intro a b hab
    dsimp [shift]
    have hab' : a.val ≤ b.val := hab
    split_ifs with ha0 hb0 hbk hak hbk2
    · exact le_rfl
    · have hb1 : (1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast (show 1 ≤ b.val by omega)
      nlinarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    · exfalso; omega
    · have hle : (a.val : ℝ) ≤ (b.val : ℝ) := Nat.cast_le.mpr hab'
      nlinarith
    · have ha_lt : (a.val : ℝ) ≤ (k : ℝ) - 1 := by
        have : a.val + 1 ≤ k := hak
        exact_mod_cast (show (a.val : ℤ) ≤ (k : ℤ) - 1 by omega)
      nlinarith
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl
  have ht'_mono : Monotone t' := fun a b hab ↦ add_le_add (s.times_mono hab) (hshift_mono hab)
  have ht'0 : 0 ≤ t' 0 := by
    dsimp [t']; rw [hshift_zero]
    linarith [s.t0_nonneg]
  have hq'0 : q' 0 = I'.source := by
    dsimp [q']
    rw [s.point_zero, nearestGridPoint_of_isGridPoint hε hS_grid, hS]
  have hq'k : q' ⟨k, Nat.lt_succ_self k⟩ = I'.dest := by
    dsimp [q']
    rw [s.point_last, nearestGridPoint_of_isGridPoint hε hD_grid, hD]
  have hq'_near : ∀ j, rectDist (s.point j) (q' j) ≤ ε := fun j ↦
    rectDist_nearestGridPoint_le S hε (s.point j)
  have hstart' : ∀ j : Fin k,
      rectDist (I'.pos (s.carriers j)) (q' j.castSucc) ≤
        I'.speed (s.carriers j) * t' j.castSucc := by
    intro j
    rw [hspd]
    have hv1 : 1 ≤ I.speed (s.carriers j) := hge1 (s.carriers j)
    have hst := s.dist_start_le j
    have hp := hpos_near (s.carriers j)
    rw [rectDist_comm] at hp
    by_cases hj0 : j.val = 0
    · have hj_eq : j.castSucc = 0 := Fin.ext hj0
      rw [hj_eq, hq'0, hS]
      have hst0 :
          rectDist (I.pos (s.carriers j)) I.source ≤ I.speed (s.carriers j) * s.times 0 := by
        simpa [hj_eq, s.point_zero] using hst
      have htri := rectDist_triangle (I'.pos (s.carriers j)) (I.pos (s.carriers j)) I.source
      dsimp [t']; rw [hshift_zero]
      nlinarith
    · have htri1 := rectDist_triangle (I'.pos (s.carriers j)) (I.pos (s.carriers j))
        (s.point j.castSucc)
      have htri2 := rectDist_triangle (I'.pos (s.carriers j)) (s.point j.castSucc) (q' j.castSucc)
      have hqn := hq'_near j.castSucc
      have hsh_eq : shift j.castSucc = 2 * (j.val : ℝ) * ε :=
        hshift_mid j.castSucc hj0 j.isLt
      have hj1 : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show 1 ≤ j.val by omega)
      have hsh_ge : 2 * ε ≤ shift j.castSucc := by rw [hsh_eq]; nlinarith
      dsimp [t']
      nlinarith
  have hleg' : ∀ j : Fin k,
      rectDist (q' j.castSucc) (q' j.succ) ≤
        I'.speed (s.carriers j) * (t' j.succ - t' j.castSucc) := by
    intro j
    rw [hspd]
    have hv1 : 1 ≤ I.speed (s.carriers j) := hge1 (s.carriers j)
    have hlg := s.dist_leg_le j
    by_cases hk1 : k = 1
    · have hj_val0 : j.val = 0 := by have := j.isLt; omega
      have hj0 : j.castSucc = 0 := Fin.ext hj_val0
      have hj1 : j.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [hj_val0, hk1])
      rw [hj0, hj1] at hlg
      rw [s.point_zero, s.point_last] at hlg
      rw [hj0, hj1, hq'0, hq'k, hS, hD]
      have hsh1 : shift ⟨k, Nat.lt_succ_self k⟩ = ε := by
        rw [hshift_last, hk1]; norm_num
      dsimp [t']
      rw [hshift_zero, hsh1]
      linarith
    · by_cases hj0 : j.val = 0
      · have hj_eq : j.castSucc = 0 := Fin.ext hj0
        have hj1_lt : j.succ.val < k := by simp [hj0]; omega
        have hsh0 : shift j.castSucc = ε := by rw [hj_eq, hshift_zero]
        have hsh1 : shift j.succ = 2 * ε := by
          rw [hshift_mid j.succ (by simp) hj1_lt]
          simp [hj0]
        have hpt0 : q' j.castSucc = s.point j.castSucc := by
          rw [hj_eq, hq'0, hS, s.point_zero]
        rw [hpt0]
        have htri := rectDist_triangle (s.point j.castSucc) (s.point j.succ) (q' j.succ)
        have hqn := hq'_near j.succ
        dsimp [t']; rw [hsh0, hsh1]
        nlinarith
      · by_cases hjlast : j.val + 1 = k
        · have hj_end : j.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [hjlast])
          have hsh0 : shift j.castSucc = 2 * (j.val : ℝ) * ε :=
            hshift_mid j.castSucc hj0 j.isLt
          have hsh1 : shift j.succ = (2 * (k : ℝ) - 1) * ε := by rw [hj_end, hshift_last]
          have hpt1 : q' j.succ = s.point j.succ := by
            rw [hj_end, hq'k, hD, s.point_last]
          rw [hpt1]
          have htri := rectDist_triangle (q' j.castSucc) (s.point j.castSucc) (s.point j.succ)
          have hqn := hq'_near j.castSucc
          rw [rectDist_comm] at hqn
          have hk_eq : (k : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hjlast.symm
          dsimp [t']; rw [hsh0, hsh1, hk_eq]
          nlinarith
        · have hj1_lt : j.succ.val < k := by simp; omega
          have hsh0 : shift j.castSucc = 2 * (j.val : ℝ) * ε :=
            hshift_mid j.castSucc hj0 j.isLt
          have hsh1 : shift j.succ = 2 * ((j.val : ℝ) + 1) * ε := by
            rw [hshift_mid j.succ (by simp) hj1_lt]
            simp
          have htri1 := rectDist_triangle (q' j.castSucc) (s.point j.castSucc) (q' j.succ)
          have htri2 := rectDist_triangle (s.point j.castSucc) (s.point j.succ) (q' j.succ)
          have hqn0 := hq'_near j.castSucc
          rw [rectDist_comm] at hqn0
          have hqn1 := hq'_near j.succ
          dsimp [t']; rw [hsh0, hsh1]
          nlinarith
  obtain ⟨g, hg⟩ := exists_grid_schedule_of_chain (S := S) (ε := ε) I' hk s.carriers hinj
    q' t' (fun j ↦ isGridPoint_nearestGridPoint S ε _) ht'0 ht'_mono hq'0 hq'k hstart' hleg'
  have hle := optGrid_le_of_schedule g
  rw [hg] at hle
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le_n
  dsimp [t'] at hle
  rw [hshift_last, ← s.totalTime_eq] at hle
  nlinarith

end Papers.arxiv_2109_12185
