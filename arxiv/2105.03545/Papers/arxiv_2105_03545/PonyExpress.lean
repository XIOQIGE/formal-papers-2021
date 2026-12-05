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

public import Papers.arxiv_2105_03545.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 2.1: The Pony Express Online Algorithm

This module formalizes Section 2.1 of *The Pony Express Communication Problem*
(`arXiv:2105.03545`, `main.tex:214-298`): Algorithm 1
(`alg:pony_online`) and Theorem 2.1 (`thm:pony_online`), proving that the online relay
algorithm delivers the message to `1` in exact optimal time `optPonyExpress r`.

## Main definitions

- `PonyFrontStep`: one active segment `(rob, tStart, mStart)` of the message front.
- `ponyChain`: finite sequence of strictly faster handovers produced by Algorithm 1.
- `ponyFront`: continuous piecewise-linear rightmost message position `M(t)` under Algorithm 1.
- `ponyTime`: exact delivery time of Algorithm 1 to destination `1`.
- `ponyOnlineSchedule`, `ponyOnlineAlg`: explicit valid `Schedule` and `OnlinePonyExpressAlg`
  realizing Algorithm 1.

## Main results

- `optPonyExpress_eq_of_front`: general kinematic optimality criterion via message fronts.
- `thm_pony_online`: Algorithm 1 delivers the message in optimal time
  (`ponyTime r hn hpos = optPonyExpress r`, `thm:pony_online`).
-/

public section

namespace Papers.arxiv_2105_03545

/-- Universal front-based lower bound for any Pony Express schedule: if a function `F : ℝ → ℝ`
dominates `0` whenever some robot can reach `0` and grows at least as fast as every robot that
has already met `F`, then every message-carrying robot stays at or to the left of `F t`. -/
theorem hasMessage_le_of_front {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    {F : ℝ → ℝ}
    (hzero : ∀ i (t : ℝ), 0 ≤ t → (r i).pos - (r i).speed * t ≤ 0 → 0 ≤ F t)
    (hslope : ∀ i {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (r i).pos - (r i).speed * t₁ ≤ F t₁ → F t₁ + (r i).speed * (t₂ - t₁) ≤ F t₂)
    {i : Fin n} {t : ℝ} (hm : HasMessage s i t) :
    s.traj i t ≤ F t := by
  induction hm with
  | source i t ht h0 =>
    have hinit := s.init_sub_le_traj i ht
    rw [h0] at hinit ⊢
    exact hzero i t ht hinit
  | @wait i t₁ t₂ hle hm' ih =>
    have ht₁ : 0 ≤ t₁ := hm'.nonneg_time
    have hinit := s.init_sub_le_traj i ht₁
    have hmeet : (r i).pos - (r i).speed * t₁ ≤ F t₁ := le_trans hinit ih
    have hgrow := hslope i ht₁ hle hmeet
    have hmove := s.sub_le_mul i hle
    linarith
  | relay _ hmeet ih =>
    rwa [← hmeet]

/-- General front optimality criterion: if a valid schedule achieves time `T*` while a front `F`
satisfies the kinematic front inequalities and stays strictly below `1` before `T*`, then
`optPonyExpress r = T*`. -/
theorem optPonyExpress_eq_of_front {n : ℕ} {r : Fin n → Robot} (hn : 0 < n) {Tstar : ℝ}
    {F : ℝ → ℝ}
    (hach : ∃ s : Schedule r, SolvesPonyExpress s Tstar)
    (hzero : ∀ i (t : ℝ), 0 ≤ t → (r i).pos - (r i).speed * t ≤ 0 → 0 ≤ F t)
    (hslope : ∀ i {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (r i).pos - (r i).speed * t₁ ≤ F t₁ → F t₁ + (r i).speed * (t₂ - t₁) ≤ F t₂)
    (hstrict : ∀ t : ℝ, 0 ≤ t → t < Tstar → F t < 1) :
    optPonyExpress r = Tstar := by
  apply le_antisymm
  · rcases hach with ⟨s, hs⟩
    exact optPonyExpress_le hs
  · apply le_optPonyExpress hn
    intro s T hsol
    rcases solvesPonyExpress_iff.mp hsol with ⟨hT, hd⟩
    rcases delivered_iff.mp hd with ⟨i, hm, hx⟩
    by_contra hlt
    push Not at hlt
    have hle := hasMessage_le_of_front hzero hslope hm
    have hlt1 := hstrict T hT hlt
    linarith

/-- One handover segment of the Pony Express message front: robot `rob` takes over the front at
time `tStart` and position `mStart`, moving rightward at speed `(r rob).speed`. -/
structure PonySegment (n : ℕ) where
  /-- Robot carrying the message front on this segment. -/
  rob : Fin n
  /-- Start time of this segment. -/
  tStart : ℝ
  /-- Spatial position of the message front at `tStart`. -/
  mStart : ℝ

/-- Time at which a left-moving robot `rb` meets a rightward ray starting at `(m, t)` with
speed `v`. -/
@[expose] noncomputable def meetRayTime (rb : Robot) (m t v : ℝ) : ℝ :=
  (rb.pos - m + v * t) / (rb.speed + v)

theorem meetRayTime_eq {rb : Robot} {m t v : ℝ} (hv : 0 < v) :
    rb.pos - rb.speed * meetRayTime rb m t v = m + v * (meetRayTime rb m t v - t) := by
  have hden : rb.speed + v ≠ 0 := ne_of_gt (add_pos rb.speed_pos hv)
  unfold meetRayTime
  field_simp [hden]
  ring

theorem le_meetRayTime_iff {rb : Robot} {m t v : ℝ} (hv : 0 < v) {s : ℝ} :
    s ≤ meetRayTime rb m t v ↔ m + v * (s - t) ≤ rb.pos - rb.speed * s := by
  have hden : 0 < rb.speed + v := add_pos rb.speed_pos hv
  unfold meetRayTime
  rw [le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem meetRayTime_le_iff {rb : Robot} {m t v : ℝ} (hv : 0 < v) {s : ℝ} :
    meetRayTime rb m t v ≤ s ↔ rb.pos - rb.speed * s ≤ m + v * (s - t) := by
  have hden : 0 < rb.speed + v := add_pos rb.speed_pos hv
  unfold meetRayTime
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- First arrival time at `0` among a nonempty family of robots on `[0, ∞)`. -/
noncomputable def firstZeroTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (r i).pos / (r i).speed)

theorem firstZeroTime_le {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (i : Fin n) :
    firstZeroTime r hn ≤ (r i).pos / (r i).speed :=
  Finset.inf'_le (fun j ↦ (r j).pos / (r j).speed) (Finset.mem_univ i)

theorem firstZeroTime_nonneg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : 0 ≤ firstZeroTime r hn := by
  unfold firstZeroTime
  exact Finset.le_inf' _ _ (fun i _ ↦ div_nonneg (hpos i) (r i).speed_pos.le)

/-- Select a fastest robot among those arriving at `0` at `firstZeroTime r hn`. -/
noncomputable def firstRobot {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : Fin n := by
  classical
  have hne : (Finset.univ.filter (fun i : Fin n ↦
      (r i).pos / (r i).speed = firstZeroTime r hn)).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ (r j).pos / (r j).speed)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  let vmax := (Finset.univ.filter (fun i : Fin n ↦
    (r i).pos / (r i).speed = firstZeroTime r hn)).sup' hne (fun i ↦ (r i).speed)
  exact (Finset.exists_mem_eq_sup' hne (fun i ↦ (r i).speed)).choose

theorem firstRobot_arrival {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    (r (firstRobot r hn)).pos / (r (firstRobot r hn)).speed = firstZeroTime r hn := by
  classical
  unfold firstRobot
  dsimp only
  have hne : (Finset.univ.filter (fun i : Fin n ↦
      (r i).pos / (r i).speed = firstZeroTime r hn)).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ (r j).pos / (r j).speed)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hmem := (Finset.exists_mem_eq_sup' hne (fun i ↦ (r i).speed)).choose_spec.1
  exact (Finset.mem_filter.mp hmem).2

theorem firstRobot_fastest {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) {i : Fin n}
    (hi : (r i).pos / (r i).speed = firstZeroTime r hn) :
    (r i).speed ≤ (r (firstRobot r hn)).speed := by
  classical
  unfold firstRobot
  dsimp only
  have hne : (Finset.univ.filter (fun j : Fin n ↦
      (r j).pos / (r j).speed = firstZeroTime r hn)).Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ (r k).pos / (r k).speed)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hspec := (Finset.exists_mem_eq_sup' hne (fun j ↦ (r j).speed)).choose_spec.2
  rw [← hspec]
  exact Finset.le_sup' (fun j ↦ (r j).speed) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Choose the next handover segment from current segment `seg` among strictly faster robots,
breaking ties in meeting time by maximum speed. Returns `none` when no strictly faster robot
exists. -/
noncomputable def nextPonySegment {n : ℕ} (r : Fin n → Robot) (seg : PonySegment n) :
    Option (PonySegment n) := by
  classical
  let faster := Finset.univ.filter (fun j : Fin n ↦ (r seg.rob).speed < (r j).speed)
  if hne : faster.Nonempty then
    let tNext := faster.inf' hne (fun j ↦ meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed)
    let best := faster.filter (fun j ↦
      meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed = tNext)
    have hbest : best.Nonempty := by
      obtain ⟨j, hj, hjt⟩ := Finset.exists_mem_eq_inf' hne
        (fun k ↦ meetRayTime (r k) seg.mStart seg.tStart (r seg.rob).speed)
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjt.symm⟩⟩
    let jNext := (Finset.exists_mem_eq_sup' hbest (fun j ↦ (r j).speed)).choose
    let mNext := seg.mStart + (r seg.rob).speed * (tNext - seg.tStart)
    exact some ⟨jNext, tNext, mNext⟩
  else
    exact none

private theorem nextPonySegment_spec {n : ℕ} (r : Fin n → Robot) (seg : PonySegment n) :
    match nextPonySegment r seg with
    | none => ∀ j : Fin n, (r j).speed ≤ (r seg.rob).speed
    | some seg' =>
      (r seg.rob).speed < (r seg'.rob).speed ∧
      seg'.tStart = meetRayTime (r seg'.rob) seg.mStart seg.tStart (r seg.rob).speed ∧
      seg'.mStart = seg.mStart + (r seg.rob).speed * (seg'.tStart - seg.tStart) ∧
      (∀ j : Fin n, (r seg.rob).speed < (r j).speed →
        seg'.tStart ≤ meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed) ∧
      (∀ j : Fin n, (r seg.rob).speed < (r j).speed →
        meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed = seg'.tStart →
        (r j).speed ≤ (r seg'.rob).speed) := by
  classical
  unfold nextPonySegment
  dsimp only
  split_ifs with hne
  · set faster := Finset.univ.filter (fun j : Fin n ↦ (r seg.rob).speed < (r j).speed)
    set tNext := faster.inf' hne (fun j ↦ meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed)
    set best := faster.filter (fun j ↦
      meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed = tNext)
    have hbest : best.Nonempty := by
      obtain ⟨j, hj, hjt⟩ := Finset.exists_mem_eq_inf' hne
        (fun k ↦ meetRayTime (r k) seg.mStart seg.tStart (r seg.rob).speed)
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjt.symm⟩⟩
    set hpick := Finset.exists_mem_eq_sup' hbest (fun j ↦ (r j).speed)
    have hmem : hpick.choose ∈ best := hpick.choose_spec.1
    have hsup : best.sup' hbest (fun j ↦ (r j).speed) = (r hpick.choose).speed :=
      hpick.choose_spec.2
    have hfast : hpick.choose ∈ faster := (Finset.mem_filter.mp hmem).1
    have hteq : meetRayTime (r hpick.choose) seg.mStart seg.tStart (r seg.rob).speed = tNext :=
      (Finset.mem_filter.mp hmem).2
    refine ⟨(Finset.mem_filter.mp hfast).2, hteq.symm, rfl, ?_, ?_⟩
    · intro j hj
      exact Finset.inf'_le (fun k ↦ meetRayTime (r k) seg.mStart seg.tStart (r seg.rob).speed)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · intro j hj hjeq
      rw [← hsup]
      exact Finset.le_sup' (fun k ↦ (r k).speed)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hjeq⟩)
  · intro j
    by_contra hlt
    push Not at hlt
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩

/-- Build the finite list of handover segments recursively using fuel bounded by the number of
strictly faster robots remaining. -/
noncomputable def buildPonyChainAux {n : ℕ} (r : Fin n → Robot) :
    ℕ → PonySegment n → List (PonySegment n)
  | 0, seg => [seg]
  | k + 1, seg =>
    match nextPonySegment r seg with
    | none => [seg]
    | some seg' => seg :: buildPonyChainAux r k seg'

/-- The full handover sequence of Algorithm 1 on `r`. -/
noncomputable def ponyChain {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : List (PonySegment n) :=
  buildPonyChainAux r n ⟨firstRobot r hn, firstZeroTime r hn, 0⟩

/-- Invariant satisfied by a suffix `segs` of `ponyChain`: nonempty, strictly increasing speeds,
continuous handover linking, nondecreasing times, and domination of all robots at each segment
start. -/
@[expose] def ChainValid {n : ℕ} (r : Fin n → Robot) : List (PonySegment n) → Prop
  | [] => False
  | [seg] =>
    0 ≤ seg.tStart ∧ 0 ≤ seg.mStart ∧
    (r seg.rob).pos - (r seg.rob).speed * seg.tStart = seg.mStart ∧
    (∀ j : Fin n, (r j).speed ≤ (r seg.rob).speed)
  | seg :: seg' :: rest =>
    0 ≤ seg.tStart ∧ 0 ≤ seg.mStart ∧
    (r seg.rob).pos - (r seg.rob).speed * seg.tStart = seg.mStart ∧
    seg.tStart ≤ seg'.tStart ∧
    seg'.mStart = seg.mStart + (r seg.rob).speed * (seg'.tStart - seg.tStart) ∧
    (r seg.rob).speed < (r seg'.rob).speed ∧
    (∀ j : Fin n, (r seg.rob).speed < (r j).speed →
      seg'.tStart ≤ meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed) ∧
    (∀ j : Fin n, (r seg.rob).speed < (r j).speed →
      meetRayTime (r j) seg.mStart seg.tStart (r seg.rob).speed = seg'.tStart →
      (r j).speed ≤ (r seg'.rob).speed) ∧
    ChainValid r (seg' :: rest)

private theorem buildPonyChainAux_valid {n : ℕ} (r : Fin n → Robot) :
    ∀ (k : ℕ) (seg : PonySegment n),
      (Finset.univ.filter (fun j : Fin n ↦ (r seg.rob).speed < (r j).speed)).card ≤ k →
      0 ≤ seg.tStart →
      0 ≤ seg.mStart →
      (r seg.rob).pos - (r seg.rob).speed * seg.tStart = seg.mStart →
      (∀ j : Fin n, (r seg.rob).speed < (r j).speed →
        seg.mStart ≤ (r j).pos - (r j).speed * seg.tStart) →
      ChainValid r (buildPonyChainAux r k seg) := by
  intro k
  induction k with
  | zero =>
    intro seg hcard ht hm hpos _
    simp only [buildPonyChainAux, ChainValid]
    refine ⟨ht, hm, hpos, ?_⟩
    intro j
    by_contra hlt
    push Not at hlt
    have hmem : j ∈ Finset.univ.filter (fun x : Fin n ↦ (r seg.rob).speed < (r x).speed) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
    have hpos_card : 0 < (Finset.univ.filter
        (fun x : Fin n ↦ (r seg.rob).speed < (r x).speed)).card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  | succ k ih =>
    intro seg hcard ht hm hpos hdom
    have hspec := nextPonySegment_spec r seg
    unfold buildPonyChainAux
    cases hnext : nextPonySegment r seg with
    | none =>
      rw [hnext] at hspec
      exact ⟨ht, hm, hpos, hspec⟩
    | some seg' =>
      rw [hnext] at hspec
      rcases hspec with ⟨hvlt, hteq, hmeq, hmin, htie⟩
      have htle : seg.tStart ≤ seg'.tStart := by
        rw [hteq, le_meetRayTime_iff (r seg.rob).speed_pos]
        simpa using hdom seg'.rob hvlt
      have ht' : 0 ≤ seg'.tStart := le_trans ht htle
      have hm' : 0 ≤ seg'.mStart := by
        rw [hmeq]
        have h1 : 0 ≤ (r seg.rob).speed * (seg'.tStart - seg.tStart) :=
          mul_nonneg (r seg.rob).speed_pos.le (sub_nonneg.mpr htle)
        linarith
      have hpos' : (r seg'.rob).pos - (r seg'.rob).speed * seg'.tStart = seg'.mStart := by
        rw [hmeq, hteq]
        exact meetRayTime_eq (r seg.rob).speed_pos
      have hdom' : ∀ j : Fin n, (r seg'.rob).speed < (r j).speed →
          seg'.mStart ≤ (r j).pos - (r j).speed * seg'.tStart := by
        intro j hj
        have hj' : (r seg.rob).speed < (r j).speed := lt_trans hvlt hj
        have hle := hmin j hj'
        rw [le_meetRayTime_iff (r seg.rob).speed_pos] at hle
        rwa [hmeq]
      have hcard' : (Finset.univ.filter
          (fun j : Fin n ↦ (r seg'.rob).speed < (r j).speed)).card ≤ k := by
        have hss : Finset.univ.filter (fun j : Fin n ↦ (r seg'.rob).speed < (r j).speed) ⊂
            Finset.univ.filter (fun j : Fin n ↦ (r seg.rob).speed < (r j).speed) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              lt_trans hvlt (Finset.mem_filter.mp hj).2⟩
          · have hmem : seg'.rob ∈
                Finset.univ.filter (fun j : Fin n ↦ (r seg.rob).speed < (r j).speed) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩
            rw [← heq] at hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hlt_card := Finset.card_lt_card hss
        omega
      have htail := ih seg' hcard' ht' hm' hpos' hdom'
      cases hbuild : buildPonyChainAux r k seg' with
      | nil =>
        rw [hbuild] at htail
        exact False.elim htail
      | cons hd tl =>
        have hhd : hd = seg' := by
          cases k <;> simp only [buildPonyChainAux] at hbuild
          · exact (List.cons.inj hbuild).1.symm
          · split at hbuild <;> exact (List.cons.inj hbuild).1.symm
        subst hhd
        rw [hbuild] at htail
        simp only [hbuild]
        exact ⟨ht, hm, hpos, htle, hmeq, hvlt, hmin, htie, htail⟩

/-- `ponyChain r hn` satisfies the `ChainValid` invariant. -/
theorem ponyChain_valid {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) :
    ChainValid r (ponyChain r hn) := by
  apply buildPonyChainAux_valid
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · exact firstZeroTime_nonneg r hn hpos
  · exact le_rfl
  · have h := firstRobot_arrival r hn
    have hv : (r (firstRobot r hn)).speed ≠ 0 := (r (firstRobot r hn)).speed_pos.ne'
    have hmul : (r (firstRobot r hn)).speed * firstZeroTime r hn = (r (firstRobot r hn)).pos := by
      rw [← h]; field_simp [hv]
    linarith
  · intro j _
    have hle := firstZeroTime_le r hn j
    have hv := (r j).speed_pos
    rw [le_div_iff₀ hv] at hle
    linarith

/-- Evaluate the piecewise-linear message front defined by a segment list at time `t`. -/
noncomputable def evalFront {n : ℕ} (r : Fin n → Robot) : List (PonySegment n) → ℝ → ℝ
  | [], _ => 0
  | [seg], t => if t < seg.tStart then 0 else seg.mStart + (r seg.rob).speed * (t - seg.tStart)
  | seg :: seg' :: rest, t =>
    if t < seg.tStart then 0
    else if t ≤ seg'.tStart then seg.mStart + (r seg.rob).speed * (t - seg.tStart)
    else evalFront r (seg' :: rest) t

/-- The rightmost message position at time `t` under Algorithm 1 (equal to `0` for `t < t₁`). -/
noncomputable def ponyFront {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (t : ℝ) : ℝ :=
  evalFront r (ponyChain r hn) t

/-- Equation lemma for `evalFront` on a singleton segment list. -/
theorem evalFront_singleton {n : ℕ} (r : Fin n → Robot) (seg : PonySegment n) (t : ℝ) :
    evalFront r [seg] t =
      if t < seg.tStart then 0 else seg.mStart + (r seg.rob).speed * (t - seg.tStart) := by rfl

/-- Equation lemma for `evalFront` on a segment list with at least two segments. -/
theorem evalFront_cons_cons {n : ℕ} (r : Fin n → Robot) (seg seg' : PonySegment n)
    (rest : List (PonySegment n)) (t : ℝ) :
    evalFront r (seg :: seg' :: rest) t =
      if t < seg.tStart then 0
      else if t ≤ seg'.tStart then seg.mStart + (r seg.rob).speed * (t - seg.tStart)
      else evalFront r (seg' :: rest) t := by rfl

/-- Equation lemma for `ponyFront`. -/
theorem ponyFront_eq_evalFront {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (t : ℝ) :
    ponyFront r hn t = evalFront r (ponyChain r hn) t := by rfl

/-- The message front on a valid segment list is everywhere nonnegative. -/
theorem evalFront_nonneg {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs → ∀ t : ℝ, 0 ≤ evalFront r segs t := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨_, hm, _, _⟩ t
      unfold evalFront
      by_cases ht : t < seg.tStart
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        have h1 : 0 ≤ (r seg.rob).speed * (t - seg.tStart) :=
          mul_nonneg (r seg.rob).speed_pos.le (sub_nonneg.mpr (not_lt.mp ht))
        linarith
    | cons seg' rest =>
      intro ⟨_, hm, _, _, _, _, _, _, htail⟩ t
      unfold evalFront
      by_cases ht : t < seg.tStart
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        by_cases ht' : t ≤ seg'.tStart
        · simp only [ht', ↓reduceIte]
          have h1 : 0 ≤ (r seg.rob).speed * (t - seg.tStart) :=
            mul_nonneg (r seg.rob).speed_pos.le (sub_nonneg.mpr (not_lt.mp ht))
          linarith
        · simp only [ht', ↓reduceIte]
          exact ih htail t

/-- At the start time of its first segment, `evalFront` equals `seg.mStart`. -/
theorem evalFront_at_start {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ => evalFront r segs seg.tStart = seg.mStart := by
  intro segs
  cases segs with
  | nil => intro h; exact False.elim h
  | cons seg tl =>
    cases tl with
    | nil =>
      intro _
      simp [evalFront]
    | cons seg' rest =>
      intro ⟨_, _, _, htle, _, _, _, _, _⟩
      simp [evalFront, htle]

/-- Key slope inequality on valid segment lists: if robot `i` satisfies `p_i - v_i * t₁ ≤ F(t₁)`
with `seg.tStart ≤ t₁ ≤ t₂`, then `F(t₂) ≥ F(t₁) + v_i * (t₂ - t₁)`. -/
private theorem evalFront_slope_from_start {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ =>
        ∀ i {t₁ t₂ : ℝ}, seg.tStart ≤ t₁ → t₁ ≤ t₂ →
          (r i).pos - (r i).speed * t₁ ≤ evalFront r segs t₁ →
          evalFront r segs t₁ + (r i).speed * (t₂ - t₁) ≤ evalFront r segs t₂ := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨_, _, _, hmax⟩ i t₁ t₂ hstart hle _
      have h1 : ¬(t₁ < seg.tStart) := not_lt.mpr hstart
      have h2 : ¬(t₂ < seg.tStart) := not_lt.mpr (le_trans hstart hle)
      simp only [evalFront, h1, h2, ↓reduceIte]
      have hv := hmax i
      nlinarith
    | cons seg' rest =>
      intro ⟨_, _, _, htle, hmeq, hvlt, hmin, htie, htail⟩ i t₁ t₂ hstart hle hmeet
      have iht := ih htail
      dsimp only at iht
      have hnot1 : ¬(t₁ < seg.tStart) := not_lt.mpr hstart
      have hnot2 : ¬(t₂ < seg.tStart) := not_lt.mpr (le_trans hstart hle)
      by_cases ht1 : t₁ ≤ seg'.tStart
      · have hev1 : evalFront r (seg :: seg' :: rest) t₁ =
            seg.mStart + (r seg.rob).speed * (t₁ - seg.tStart) := by
          simp only [evalFront, hnot1, ht1, ↓reduceIte]
        rw [hev1] at hmeet ⊢
        -- First show `(r i).speed ≤ (r seg.rob).speed` when `t₁ < seg'.tStart`; at equality
        -- we defer to `iht`.
        rcases lt_or_eq_of_le ht1 with ht1_lt | rfl
        · have hvi : (r i).speed ≤ (r seg.rob).speed := by
            by_contra hlt
            push Not at hlt
            have hle_meet := hmin i hlt
            have hlt_meet : t₁ < meetRayTime (r i) seg.mStart seg.tStart (r seg.rob).speed :=
              lt_of_lt_of_le ht1_lt hle_meet
            have hden : 0 < (r i).speed + (r seg.rob).speed :=
              add_pos (r i).speed_pos (r seg.rob).speed_pos
            unfold meetRayTime at hlt_meet
            rw [lt_div_iff₀ hden] at hlt_meet
            linarith
          by_cases ht2 : t₂ ≤ seg'.tStart
          · simp only [evalFront, hnot2, ht2, ↓reduceIte]
            nlinarith
          · have hseg'_lt : seg'.tStart < t₂ := not_le.mp ht2
            have hev2 : evalFront r (seg :: seg' :: rest) t₂ = evalFront r (seg' :: rest) t₂ := by
              simp only [evalFront, hnot2, ht2, ↓reduceIte]
            rw [hev2]
            have hmid_val : evalFront r (seg' :: rest) seg'.tStart = seg'.mStart :=
              evalFront_at_start r (seg' :: rest) htail
            have hmid_meet : (r i).pos - (r i).speed * seg'.tStart ≤
                evalFront r (seg' :: rest) seg'.tStart := by
              rw [hmid_val, hmeq]
              have hvi0 := (r i).speed_pos.le
              have hvs0 := (r seg.rob).speed_pos.le
              nlinarith
            have hstep2 := iht i le_rfl hseg'_lt.le hmid_meet
            rw [hmid_val, hmeq] at hstep2
            nlinarith
        · -- `t₁ = seg'.tStart`
          have hev_eq : evalFront r (seg' :: rest) seg'.tStart =
              seg.mStart + (r seg.rob).speed * (seg'.tStart - seg.tStart) := by
            rw [evalFront_at_start r (seg' :: rest) htail, hmeq]
          rw [← hev_eq] at hmeet ⊢
          rcases eq_or_lt_of_le hle with rfl | ht2_gt
          · simp only [evalFront, hnot2, le_rfl, ↓reduceIte, sub_self, mul_zero, add_zero]
            exact hev_eq.le
          · have hnot_le : ¬(t₂ ≤ seg'.tStart) := not_le.mpr ht2_gt
            simp only [evalFront, hnot2, hnot_le, ↓reduceIte]
            exact iht i le_rfl ht2_gt.le hmeet
      · -- `seg'.tStart < t₁`
        have ht1_gt : seg'.tStart < t₁ := not_le.mp ht1
        have hnot_le2 : ¬(t₂ ≤ seg'.tStart) := not_le.mpr (lt_of_lt_of_le ht1_gt hle)
        simp only [evalFront, hnot1, hnot2, ht1, hnot_le2, ↓reduceIte] at hmeet ⊢
        exact iht i ht1_gt.le hle hmeet

/-- Exact delivery time to `1` on a segment list. -/
noncomputable def evalDeliverTime {n : ℕ} (r : Fin n → Robot) : List (PonySegment n) → ℝ
  | [] => 0
  | [seg] => seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
  | seg :: seg' :: rest =>
    if 1 ≤ seg'.mStart then seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
    else evalDeliverTime r (seg' :: rest)

/-- Exact delivery time of Algorithm 1 on a nonempty Pony Express instance. -/
noncomputable def ponyTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  evalDeliverTime r (ponyChain r hn)

/-- `ponyChain` starts at `(firstRobot r hn, firstZeroTime r hn, 0)`. -/
theorem ponyChain_head {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    ∃ rest, ponyChain r hn = ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ :: rest := by
  unfold ponyChain
  cases n with
  | zero => omega
  | succ k =>
    simp only [buildPonyChainAux]
    split
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩

/-- Equation lemma for `ponyTime`. -/
theorem ponyTime_eq_evalDeliverTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    ponyTime r hn = evalDeliverTime r (ponyChain r hn) := by rfl

/-- Equation lemma for `evalDeliverTime` on a singleton chain. -/
theorem evalDeliverTime_singleton {n : ℕ} (r : Fin n → Robot) (seg : PonySegment n) :
    evalDeliverTime r [seg] = seg.tStart + (1 - seg.mStart) / (r seg.rob).speed := by rfl

/-- Equation lemma for `evalDeliverTime` on a chain of length at least two. -/
theorem evalDeliverTime_cons_cons {n : ℕ} (r : Fin n → Robot) (seg seg' : PonySegment n)
    (rest : List (PonySegment n)) :
    evalDeliverTime r (seg :: seg' :: rest) =
      if 1 ≤ seg'.mStart then seg.tStart + (1 - seg.mStart) / (r seg.rob).speed
      else evalDeliverTime r (seg' :: rest) := by rfl

/-- Exact front evaluation at `evalDeliverTime` on any valid chain. -/
theorem evalFront_at_deliverTime {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ =>
        seg.mStart ≤ 1 →
        seg.tStart ≤ evalDeliverTime r segs ∧
        evalFront r segs (evalDeliverTime r segs) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → t < evalDeliverTime r segs → evalFront r segs t < 1 := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨ht, hm, _, _⟩ hm1
      have hv := (r seg.rob).speed_pos
      have hge : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed := by
        linarith [div_nonneg (sub_nonneg.mpr hm1) hv.le]
      refine ⟨hge, ?_, ?_⟩
      · simp only [evalDeliverTime, evalFront, not_lt.mpr hge, ↓reduceIte]
        have hdiff : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed - seg.tStart =
            (1 - seg.mStart) / (r seg.rob).speed := by ring
        rw [hdiff]; field_simp [hv.ne']; ring
      · intro t _ hlt
        simp only [evalDeliverTime] at hlt
        unfold evalFront
        by_cases hts : t < seg.tStart
        · simp [hts]
        · simp only [hts, ↓reduceIte]
          have h1 : (r seg.rob).speed * (t - seg.tStart) < 1 - seg.mStart := by
            have hlt' : t - seg.tStart < (1 - seg.mStart) / (r seg.rob).speed := by linarith
            rwa [lt_div_iff₀ hv, mul_comm] at hlt'
          linarith
    | cons seg' rest =>
      intro ⟨ht, hm, _, htle, hmeq, _, _, _, htail⟩ hm1
      have hv := (r seg.rob).speed_pos
      by_cases hm'1 : 1 ≤ seg'.mStart
      · have hge : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed := by
          linarith [div_nonneg (sub_nonneg.mpr hm1) hv.le]
        have hle' : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed ≤ seg'.tStart := by
          have h1 : 1 - seg.mStart ≤ (r seg.rob).speed * (seg'.tStart - seg.tStart) := by linarith
          have h2 : (1 - seg.mStart) / (r seg.rob).speed ≤ seg'.tStart - seg.tStart :=
            (div_le_iff₀' hv).mpr h1
          linarith
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalDeliverTime, hm'1, ↓reduceIte]; exact hge
        · simp only [evalDeliverTime, hm'1, ↓reduceIte, evalFront, not_lt.mpr hge, hle']
          have hdiff : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed - seg.tStart =
              (1 - seg.mStart) / (r seg.rob).speed := by ring
          rw [hdiff]; field_simp [hv.ne']; ring
        · intro t _ hlt
          simp only [evalDeliverTime, hm'1, ↓reduceIte] at hlt
          unfold evalFront
          by_cases hts : t < seg.tStart
          · simp [hts]
          · have ht_le : t ≤ seg'.tStart := le_trans hlt.le hle'
            simp only [hts, ht_le, ↓reduceIte]
            have h1 : (r seg.rob).speed * (t - seg.tStart) < 1 - seg.mStart := by
              have hlt' : t - seg.tStart < (1 - seg.mStart) / (r seg.rob).speed := by linarith
              rwa [lt_div_iff₀ hv, mul_comm] at hlt'
            linarith
      · have hm'_lt : seg'.mStart < 1 := not_le.mp hm'1
        obtain ⟨hge', heq', hlt'⟩ := ih htail hm'_lt.le
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalDeliverTime, hm'1, ↓reduceIte]; exact le_trans htle hge'
        · simp only [evalDeliverTime, hm'1, ↓reduceIte]
          have hnot_lt : ¬(evalDeliverTime r (seg' :: rest) < seg.tStart) :=
            not_lt.mpr (le_trans htle hge')
          by_cases hle' : evalDeliverTime r (seg' :: rest) ≤ seg'.tStart
          · have heq_t : evalDeliverTime r (seg' :: rest) = seg'.tStart := le_antisymm hle' hge'
            rw [heq_t] at heq'
            have hval := evalFront_at_start r (seg' :: rest) htail
            linarith
          · simp only [evalFront, hnot_lt, hle', ↓reduceIte]
            exact heq'
        · intro t ht0 hlt
          simp only [evalDeliverTime, hm'1, ↓reduceIte] at hlt
          unfold evalFront
          by_cases hts : t < seg.tStart
          · simp [hts]
          · simp only [hts, ↓reduceIte]
            by_cases hts' : t ≤ seg'.tStart
            · simp only [hts', ↓reduceIte]
              have h1 : seg.mStart + (r seg.rob).speed * (t - seg.tStart) ≤ seg'.mStart := by
                rw [hmeq]
                have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hts' seg.tStart) hv.le
                linarith
              linarith
            · simp only [hts', ↓reduceIte]
              exact hlt' t ht0 hlt

/-- The trajectory of a robot `rb` that moves left toward `0` until time `tTurn` (where it sits at
`rb.pos - rb.speed * tTurn`), then moves right at speed `rb.speed`. For a non-participating robot
`tTurn = rb.pos / rb.speed` (turning at `0`), matching Algorithm 1's solo trajectory. -/
noncomputable def ponyRobotTraj (rb : Robot) (tTurn : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then rb.pos
  else if t ≤ tTurn then rb.pos - rb.speed * t
  else (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)

theorem ponyRobotTraj_init (rb : Robot) (tTurn : ℝ) : ponyRobotTraj rb tTurn 0 = rb.pos := by
  simp [ponyRobotTraj]

theorem ponyRobotTraj_lip (rb : Robot) (tTurn : ℝ) (ht : 0 ≤ tTurn) :
    LipschitzWith rb.nnSpeed (ponyRobotTraj rb tTurn) := by
  have hv := rb.speed_pos
  have hleft : LipschitzWith rb.nnSpeed (fun t ↦ rb.pos - rb.speed * t) := by
    have h := lipschitzWith_affine (K := rb.nnSpeed) (a := -rb.speed) (b := rb.pos)
      (by rw [abs_neg, abs_of_pos hv]; exact le_rfl)
    convert h using 1; ext t; ring
  have hright : LipschitzWith rb.nnSpeed
      (fun t ↦ (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)) := by
    have h := lipschitzWith_affine (K := rb.nnSpeed) (a := rb.speed)
      (b := rb.pos - 2 * rb.speed * tTurn) (by rw [abs_of_pos hv]; exact le_rfl)
    convert h using 1; ext t; ring
  have hseg : LipschitzWith rb.nnSpeed
      (fun t ↦ if t ≤ tTurn then rb.pos - rb.speed * t
               else (rb.pos - rb.speed * tTurn) + rb.speed * (t - tTurn)) := by
    apply lipschitzWith_ite_le tTurn hleft hright
    ring
  apply lipschitzWith_ite_le 0 (lipschitzWith_const_real rb.pos) hseg
  simp [ht]

/-- The solo trajectory of Algorithm 1: move left from `rb.pos` at speed `rb.speed` to `0`, then
move right at speed `rb.speed`. -/
noncomputable def ponySoloTraj (rb : Robot) (t : ℝ) : ℝ :=
  ponyRobotTraj rb (max 0 (rb.pos / rb.speed)) t

/-- Turnaround time for robot `i` in `ponyChain`: if `i` appears as a handover carrier in `segs`,
it turns at that handover time; otherwise it turns at `0` (time `p(i) / v(i)`). -/
noncomputable def turnTimeInChain {n : ℕ} (r : Fin n → Robot) :
    List (PonySegment n) → Fin n → ℝ
  | [], i => max 0 ((r i).pos / (r i).speed)
  | seg :: rest, i =>
    if seg.rob = i then seg.tStart else turnTimeInChain r rest i

private theorem turnTimeInChain_nonneg {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs → ∀ i, 0 ≤ turnTimeInChain r segs i := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨ht, _, _, _⟩ i
      unfold turnTimeInChain
      by_cases h : seg.rob = i
      · simp [h, ht]
      · simp only [h, ↓reduceIte, turnTimeInChain]
        exact le_max_left 0 _
    | cons seg' rest =>
      intro ⟨ht, _, _, _, _, _, _, _, htail⟩ i
      unfold turnTimeInChain
      by_cases h : seg.rob = i
      · simp [h, ht]
      · simp only [h, ↓reduceIte]; exact ih htail i

/-- Speeds strictly increase along any `ChainValid` segment list. -/
theorem chain_nodup_robs {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: rest => ∀ s' ∈ rest, (r seg.rob).speed < (r s'.rob).speed := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil => intro _ s' hs'; simp at hs'
    | cons seg' rest =>
      intro ⟨_, _, _, _, _, hvlt, _, _, htail⟩ s' hs'
      have iht := ih htail
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hvlt
      · exact lt_trans hvlt (iht s' hmem)

private theorem turnTimeInChain_mem {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs → ∀ seg ∈ segs,
      turnTimeInChain r segs seg.rob = seg.tStart := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons hd tl ih =>
    intro hval seg hmem
    rcases List.mem_cons.mp hmem with rfl | htail_mem
    · simp [turnTimeInChain]
    · have hlt := chain_nodup_robs r (hd :: tl) hval seg htail_mem
      have hne : hd.rob ≠ seg.rob := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
      simp only [turnTimeInChain, hne, ↓reduceIte]
      cases tl with
      | nil => simp at htail_mem
      | cons seg' rest =>
        exact ih hval.2.2.2.2.2.2.2.2 seg htail_mem

/-- The schedule executed by Algorithm 1 (`alg:pony_online`). -/
noncomputable def ponyOnlineSchedule {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : Schedule r where
  traj i t := ponyRobotTraj (r i) (turnTimeInChain r (ponyChain r hn) i) t
  init i := ponyRobotTraj_init (r i) _
  speed_bound i :=
    ponyRobotTraj_lip (r i) _
      (turnTimeInChain_nonneg r (ponyChain r hn) (ponyChain_valid r hn hpos) i)

/-- Every handover robot in `ponyChain` holds the message at its handover time and tracks the
front `ponyFront` on its active segment. -/
private theorem ponyOnlineSchedule_hasMessage_chain {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) :
    let s := ponyOnlineSchedule r hn hpos
    ∀ segs, ChainValid r segs →
      (∀ seg ∈ segs, turnTimeInChain r (ponyChain r hn) seg.rob = seg.tStart) →
      (match segs with
       | [] => True
       | seg :: _ => HasMessage s seg.rob seg.tStart) →
      ∀ seg ∈ segs, HasMessage s seg.rob seg.tStart := by
  intro s segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro _ _ hmsg x hx
      rw [List.mem_singleton.mp hx]
      exact hmsg
    | cons seg' rest =>
      intro ⟨ht, _, hpos_seg, htle, hmeq, _, _, _, htail⟩ hturn hmsg x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hmsg
      · have hturn_seg := hturn seg (List.mem_cons_self ..)
        have hturn_seg' := hturn seg' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ht' : 0 ≤ seg'.tStart := le_trans ht htle
        have hpos_seg' : (r seg'.rob).pos - (r seg'.rob).speed * seg'.tStart = seg'.mStart := by
          cases rest with
          | nil => exact htail.2.2.1
          | cons _ _ => exact htail.2.2.1
        have hmeet : s.traj seg.rob seg'.tStart = s.traj seg'.rob seg'.tStart := by
          simp only [s, ponyOnlineSchedule, hturn_seg, hturn_seg', ponyRobotTraj]
          by_cases h0 : seg'.tStart ≤ 0
          · have ht0 : seg'.tStart = 0 := le_antisymm h0 ht'
            have ht_seg0 : seg.tStart = 0 := le_antisymm (le_trans htle h0) ht
            simp only [ht0, le_rfl, ↓reduceIte]
            rw [ht0] at hpos_seg' hmeq
            rw [ht_seg0] at hpos_seg hmeq
            linarith
          · simp only [h0, le_rfl, ↓reduceIte]
            by_cases hle' : seg'.tStart ≤ seg.tStart
            · have heq : seg'.tStart = seg.tStart := le_antisymm hle' htle
              simp only [hle', ↓reduceIte]
              rw [heq] at hpos_seg' hmeq ⊢
              linarith
            · simp only [hle', ↓reduceIte]
              linarith
        have hmsg' : HasMessage s seg'.rob seg'.tStart :=
          .relay (.wait seg.rob htle hmsg) hmeet
        exact ih htail (fun u hu ↦ hturn u (List.mem_cons_of_mem _ hu)) hmsg' x hmem

private theorem ponyOnlineSchedule_solves_aux {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) :
    let s := ponyOnlineSchedule r hn hpos
    ∀ segs, ChainValid r segs →
      (∀ seg ∈ segs, turnTimeInChain r (ponyChain r hn) seg.rob = seg.tStart) →
      (∀ seg ∈ segs, HasMessage s seg.rob seg.tStart) →
      match segs with
      | [] => True
      | seg :: _ => seg.mStart ≤ 1 → SolvesPonyExpress s (evalDeliverTime r segs) := by
  intro s segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro ⟨ht, hm, hpos_seg, _⟩ hturn hmsg hm1
      have hv := (r seg.rob).speed_pos
      have hge : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed := by
        linarith [div_nonneg (sub_nonneg.mpr hm1) hv.le]
      have hTnn : 0 ≤ evalDeliverTime r [seg] := le_trans ht hge
      rw [solvesPonyExpress_iff, delivered_iff]
      refine ⟨hTnn, seg.rob, .wait seg.rob hge (hmsg seg (List.mem_cons_self ..)), ?_⟩
      have hturn_seg := hturn seg (List.mem_cons_self ..)
      simp only [s, ponyOnlineSchedule, hturn_seg, ponyRobotTraj, evalDeliverTime]
      by_cases h0 : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed ≤ 0
      · have h1 : seg.tStart = 0 := le_antisymm (le_trans hge h0) ht
        have h2 : (1 - seg.mStart) / (r seg.rob).speed = 0 :=
          le_antisymm (by linarith) (div_nonneg (sub_nonneg.mpr hm1) hv.le)
        have h3 : 1 - seg.mStart = 0 := (div_eq_zero_iff.mp h2).resolve_right hv.ne'
        simp only [h0, ↓reduceIte]
        rw [h1] at hpos_seg
        linarith
      · simp only [h0, ↓reduceIte]
        by_cases hle : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed ≤ seg.tStart
        · have heq : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed = seg.tStart :=
            le_antisymm hle hge
          have h2 : (1 - seg.mStart) / (r seg.rob).speed = 0 := by linarith
          have h3 : 1 - seg.mStart = 0 := (div_eq_zero_iff.mp h2).resolve_right hv.ne'
          simp only [heq, le_rfl, ↓reduceIte]
          linarith
        · simp only [hle, ↓reduceIte]
          rw [hpos_seg]
          have hdiff : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed - seg.tStart =
              (1 - seg.mStart) / (r seg.rob).speed := by ring
          rw [hdiff]; field_simp [hv.ne']; ring
    | cons seg' rest =>
      intro ⟨ht, hm, hpos_seg, htle, hmeq, _, _, _, htail⟩ hturn hmsg hm1
      by_cases hm'1 : 1 ≤ seg'.mStart
      · have hv := (r seg.rob).speed_pos
        have hge : seg.tStart ≤ seg.tStart + (1 - seg.mStart) / (r seg.rob).speed := by
          linarith [div_nonneg (sub_nonneg.mpr hm1) hv.le]
        have hTnn : 0 ≤ evalDeliverTime r (seg :: seg' :: rest) := by
          simp only [evalDeliverTime, hm'1, ↓reduceIte]; exact le_trans ht hge
        rw [solvesPonyExpress_iff, delivered_iff]
        refine ⟨hTnn, seg.rob, ?_, ?_⟩
        · simp only [evalDeliverTime, hm'1, ↓reduceIte]
          exact .wait seg.rob hge (hmsg seg (List.mem_cons_self ..))
        · have hturn_seg := hturn seg (List.mem_cons_self ..)
          simp only [s, ponyOnlineSchedule, hturn_seg, ponyRobotTraj, evalDeliverTime, hm'1,
            ↓reduceIte]
          by_cases h0 : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed ≤ 0
          · have h1 : seg.tStart = 0 := le_antisymm (le_trans hge h0) ht
            have h2 : (1 - seg.mStart) / (r seg.rob).speed = 0 :=
              le_antisymm (by linarith) (div_nonneg (sub_nonneg.mpr hm1) hv.le)
            have h3 : 1 - seg.mStart = 0 := (div_eq_zero_iff.mp h2).resolve_right hv.ne'
            simp only [h0, ↓reduceIte]
            rw [h1] at hpos_seg
            linarith
          · simp only [h0, ↓reduceIte]
            by_cases hle : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed ≤ seg.tStart
            · have heq : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed = seg.tStart :=
                le_antisymm hle hge
              have h2 : (1 - seg.mStart) / (r seg.rob).speed = 0 := by linarith
              have h3 : 1 - seg.mStart = 0 := (div_eq_zero_iff.mp h2).resolve_right hv.ne'
              simp only [heq, le_rfl, ↓reduceIte]
              linarith
            · simp only [hle, ↓reduceIte]
              rw [hpos_seg]
              have hdiff : seg.tStart + (1 - seg.mStart) / (r seg.rob).speed - seg.tStart =
                  (1 - seg.mStart) / (r seg.rob).speed := by ring
              rw [hdiff]; field_simp [hv.ne']; ring
      · simp only [evalDeliverTime, hm'1, ↓reduceIte]
        exact ih htail (fun u hu ↦ hturn u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hmsg u (List.mem_cons_of_mem _ hu)) (not_le.mp hm'1).le

/-- Algorithm 1 (`ponyOnlineSchedule`) is a valid Pony Express solution achieving
`ponyTime r hn`. -/
theorem ponyOnlineSchedule_solves {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) :
    SolvesPonyExpress (ponyOnlineSchedule r hn hpos) (ponyTime r hn) := by
  have hval := ponyChain_valid r hn hpos
  have hturn := turnTimeInChain_mem r (ponyChain r hn) hval
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  have hval' : ChainValid r (seg :: rest) := hch ▸ hval
  have hturn' : ∀ u ∈ seg :: rest, turnTimeInChain r (ponyChain r hn) u.rob = u.tStart :=
    fun u hu ↦ hturn u (hch ▸ hu)
  have hmsg0 : HasMessage (ponyOnlineSchedule r hn hpos) seg.rob seg.tStart := by
    refine .source seg.rob seg.tStart ?_ ?_
    · rw [hseg]; exact firstZeroTime_nonneg r hn hpos
    · have hts := hturn' seg (List.mem_cons_self ..)
      simp only [ponyOnlineSchedule, hts, ponyRobotTraj]
      rw [hseg]
      dsimp only
      have ht0 := firstZeroTime_nonneg r hn hpos
      have harr := firstRobot_arrival r hn
      have hv := (r (firstRobot r hn)).speed_pos
      have hmul : (r (firstRobot r hn)).speed * firstZeroTime r hn =
          (r (firstRobot r hn)).pos := by rw [← harr]; field_simp [hv.ne']
      by_cases h0 : firstZeroTime r hn ≤ 0
      · have heq : firstZeroTime r hn = 0 := le_antisymm h0 ht0
        simp only [h0, ↓reduceIte]
        rw [heq, mul_zero] at hmul
        exact hmul.symm
      · simp only [h0, le_rfl, ↓reduceIte]
        linarith
  have hmsg := ponyOnlineSchedule_hasMessage_chain r hn hpos (seg :: rest) hval' hturn' hmsg0
  have hsol := ponyOnlineSchedule_solves_aux r hn hpos (seg :: rest) hval' hturn' hmsg
    (by rw [hseg]; norm_num)
  simpa only [ponyTime, hch] using hsol

/-- **Theorem 2.1 (`thm:pony_online`, `main.tex:257-260`)**:
Algorithm 1 (`alg:pony_online`) delivers the message to `1` in exact optimal time
`optPonyExpress r` for every nonempty family of robots on `[0, ∞)` (in particular on `[0, 1]`). -/
theorem thm_pony_online {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos) :
    ponyTime r hn = optPonyExpress r := by
  symm
  have hval := ponyChain_valid r hn hpos
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  have hval' : ChainValid r (seg :: rest) := hch ▸ hval
  apply optPonyExpress_eq_of_front hn (F := ponyFront r hn)
  · exact ⟨ponyOnlineSchedule r hn hpos, ponyOnlineSchedule_solves r hn hpos⟩
  · intro i t _ _
    exact evalFront_nonneg r (ponyChain r hn) hval t
  · intro i t₁ t₂ ht₁ hle hmeet
    by_cases hbefore : t₁ < firstZeroTime r hn
    · -- Before `firstZeroTime`, `ponyFront t₁ = 0`, contradicting `p_i - v_i * t₁ ≤ 0`!
      have hlt : t₁ < (r i).pos / (r i).speed := lt_of_lt_of_le hbefore (firstZeroTime_le r hn i)
      rw [lt_div_iff₀ (r i).speed_pos] at hlt
      have hf0 : ponyFront r hn t₁ = 0 := by
        unfold ponyFront
        rw [hch]
        cases rest with
        | nil => simp [evalFront, hseg, hbefore]
        | cons _ _ => simp [evalFront, hseg, hbefore]
      rw [hf0] at hmeet
      linarith
    · have hge : seg.tStart ≤ t₁ := by rw [hseg]; exact not_lt.mp hbefore
      have hsl := evalFront_slope_from_start r (seg :: rest) hval' i hge hle
      simpa only [ponyFront, hch] using hsl (by simpa only [ponyFront, hch] using hmeet)
  · intro t ht0 hlt
    have hdel := evalFront_at_deliverTime r (seg :: rest) hval' (by rw [hseg]; norm_num)
    have hlt' : t < evalDeliverTime r (seg :: rest) := by simpa only [ponyTime, hch] using hlt
    simpa only [ponyFront, hch] using hdel.2.2 t ht0 hlt'

/-- Corollary: `ponyTime` is bounded above by the solo delivery time of any robot `i`. -/
theorem ponyTime_le_solo {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos)
    (i : Fin n) :
    ponyTime r hn ≤ ((r i).pos + 1) / (r i).speed := by
  rw [thm_pony_online r hn hpos]
  obtain ⟨s, hd⟩ := exists_solo_delivery r i 1
  have hle := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd.nonneg_time, hd⟩)
  rwa [abs_of_nonneg (hpos i), abs_one] at hle

/-- Corollary: `ponyTime` is strictly positive whenever `0 < n`. -/
theorem ponyTime_pos {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos) :
    0 < ponyTime r hn := by
  rw [thm_pony_online r hn hpos]
  have h1 : 1 / maxSpeed r hn ≤ optPonyExpress r := by
    apply le_optPonyExpress hn
    intro s T hsol
    rcases solvesPonyExpress_iff.mp hsol with ⟨_, hd⟩
    simpa [abs_one] using delivered_time_ge_div_maxSpeed hn hd
  exact lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r hn)) h1

/-- Helper lemma for causality of Algorithm 1: every non-first robot `seg'` in `ponyChain` meets
its predecessor at `seg'.tStart` while following `ponySoloTraj` on `[0, seg'.tStart]`. -/
private theorem ponyChain_causal_aux {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) :
    let s := ponyOnlineSchedule r hn hpos
    ∀ segs, ChainValid r segs →
      (∀ seg ∈ segs, turnTimeInChain r (ponyChain r hn) seg.rob = seg.tStart) →
      match segs with
      | [] => True
      | _ :: tl =>
        ∀ u ∈ tl, ∃ j ≠ u.rob, s.traj j u.tStart = ponySoloTraj (r u.rob) u.tStart := by
  intro s segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil => intro _ _ u hu; simp at hu
    | cons seg' rest =>
      intro ⟨ht, hm, hpos_seg, htle, hmeq, hvlt, _, _, htail⟩ hturn u hu
      have hturn_seg := hturn seg (List.mem_cons_self ..)
      rcases List.mem_cons.mp hu with hu_eq | hrest
      · subst hu_eq
        refine ⟨seg.rob, fun heq ↦ lt_irrefl _ (heq ▸ hvlt), ?_⟩
        have ht' : 0 ≤ u.tStart := le_trans ht htle
        have hpos_seg' : (r u.rob).pos - (r u.rob).speed * u.tStart = u.mStart := by
          cases rest with
          | nil => exact htail.2.2.1
          | cons _ _ => exact htail.2.2.1
        have hm' : 0 ≤ u.mStart := by
          cases rest with
          | nil => exact htail.2.1
          | cons _ _ => exact htail.2.1
        have hle_zero : u.tStart ≤ (r u.rob).pos / (r u.rob).speed := by
          rw [le_div_iff₀ (r u.rob).speed_pos]; linarith
        have hmax_eq : max 0 ((r u.rob).pos / (r u.rob).speed) =
            (r u.rob).pos / (r u.rob).speed :=
          max_eq_right (div_nonneg (hpos u.rob) (r u.rob).speed_pos.le)
        simp only [s, ponyOnlineSchedule, hturn_seg, ponySoloTraj, hmax_eq, ponyRobotTraj]
        by_cases h0 : u.tStart ≤ 0
        · have ht0 : u.tStart = 0 := le_antisymm h0 ht'
          have ht_seg0 : seg.tStart = 0 := le_antisymm (le_trans htle h0) ht
          simp only [ht0, le_rfl, ↓reduceIte]
          rw [ht0] at hpos_seg' hmeq
          rw [ht_seg0] at hpos_seg hmeq
          linarith
        · simp only [h0, hle_zero, ↓reduceIte]
          by_cases hle' : u.tStart ≤ seg.tStart
          · have heq : u.tStart = seg.tStart := le_antisymm hle' htle
            simp only [hle', ↓reduceIte]
            rw [heq] at hpos_seg' hmeq ⊢
            linarith
          · simp only [hle', ↓reduceIte]
            linarith
      · exact ih htail (fun v hv ↦ hturn v (List.mem_cons_of_mem _ hv)) u hrest

private theorem chainValid_pos_eq {n : ℕ} (r : Fin n → Robot) :
    ∀ l : List (PonySegment n), ChainValid r l → ∀ u ∈ l,
      0 ≤ u.mStart ∧ (r u.rob).pos - (r u.rob).speed * u.tStart = u.mStart := by
  intro l
  induction l with
  | nil => intro h; exact False.elim h
  | cons a b ih =>
    intro hvb u hu
    cases b with
    | nil =>
      rw [List.mem_singleton.mp hu]
      exact ⟨hvb.2.1, hvb.2.2.1⟩
    | cons a' b' =>
      rcases List.mem_cons.mp hu with rfl | hb
      · exact ⟨hvb.2.1, hvb.2.2.1⟩
      · exact ih hvb.2.2.2.2.2.2.2.2 u hb

/-- Algorithm 1 packaged as a genuine `OnlinePonyExpressAlg`, proving both optimality and
non-vacuity of the online algorithm model. -/
noncomputable def ponyOnlineAlg : OnlinePonyExpressAlg where
  run r hn hi _ := ponyOnlineSchedule r hn hi.nonneg
  time r hn _ _ := ponyTime r hn
  solves r hn hi _ := ponyOnlineSchedule_solves r hn hi.nonneg
  solo := ponySoloTraj
  solo_init rb := ponyRobotTraj_init rb _
  solo_lip rb := ponyRobotTraj_lip rb _ (le_max_left 0 _)
  causal := by
    intro n r hn hi _ i T hT hnomeet t ht
    have hpos : ∀ j, 0 ≤ (r j).pos := hi.nonneg
    have hval := ponyChain_valid r hn hpos
    have hturn := turnTimeInChain_mem r (ponyChain r hn) hval
    have hmax_eq : max 0 ((r i).pos / (r i).speed) = (r i).pos / (r i).speed :=
      max_eq_right (div_nonneg (hpos i) (r i).speed_pos.le)
    by_cases hmem : ∃ seg ∈ ponyChain r hn, seg.rob = i
    · rcases hmem with ⟨seg, hseg_mem, rfl⟩
      have hts := hturn seg hseg_mem
      obtain ⟨tl, hch⟩ := ponyChain_head r hn
      set hd : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hhd
      rw [hch] at hseg_mem
      rcases List.mem_cons.mp hseg_mem with rfl | htl_mem
      · have harr : hd.tStart = (r hd.rob).pos / (r hd.rob).speed := by
          rw [hhd]; exact (firstRobot_arrival r hn).symm
        simp only [ponyOnlineSchedule, hts, ponySoloTraj, hmax_eq, harr]
      · have hc := ponyChain_causal_aux r hn hpos (hd :: tl) (hch ▸ hval)
          (fun u hu ↦ hturn u (hch ▸ hu)) seg htl_mem
        rcases hc with ⟨j, hne, hmeet⟩
        have hTle : T ≤ seg.tStart := by
          by_contra hlt
          push Not at hlt
          have ht0 : 0 ≤ seg.tStart := by
            rw [← hts]
            exact turnTimeInChain_nonneg r (ponyChain r hn) hval seg.rob
          exact hnomeet j hne seg.tStart ⟨ht0, hlt⟩ hmeet
        have htle_turn : t ≤ seg.tStart := le_trans ht.2 hTle
        have ⟨hm0, hpeq⟩ := chainValid_pos_eq r (hd :: tl) (hch ▸ hval) seg
          (List.mem_cons_of_mem _ htl_mem)
        have hseg_le_zero : seg.tStart ≤ (r seg.rob).pos / (r seg.rob).speed := by
          rw [le_div_iff₀ (r seg.rob).speed_pos]; linarith
        have htle_zero : t ≤ (r seg.rob).pos / (r seg.rob).speed :=
          le_trans htle_turn hseg_le_zero
        simp only [ponyOnlineSchedule, hts, ponySoloTraj, hmax_eq, ponyRobotTraj]
        by_cases h0 : t ≤ 0
        · simp [h0]
        · simp [h0, htle_turn, htle_zero]
    · have hts : turnTimeInChain r (ponyChain r hn) i = max 0 ((r i).pos / (r i).speed) := by
        have haux : ∀ l : List (PonySegment n), (∀ seg ∈ l, seg.rob ≠ i) →
            turnTimeInChain r l i = max 0 ((r i).pos / (r i).speed) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a b ih =>
            have hne : a.rob ≠ i := hl a (List.mem_cons_self ..)
            simp only [turnTimeInChain, hne, ↓reduceIte]
            exact ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
        exact haux (ponyChain r hn) (fun seg hs heq ↦ hmem ⟨seg, hs, heq⟩)
      simp only [ponyOnlineSchedule, hts, ponySoloTraj]

/-- Theorem 2.1 restated directly on `ponyOnlineAlg : OnlinePonyExpressAlg`: competitive ratio 1. -/
theorem thm_pony_online_alg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hi : OnUnitInterval r) (hd : DistinctPos r) :
    ponyOnlineAlg.time r hn hi hd = optPonyExpress r :=
  thm_pony_online r hn hi.nonneg

/-- Accessor lemma: `ponyOnlineAlg.run` coincides with `ponyOnlineSchedule`. -/
theorem ponyOnlineAlg_run {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hi : OnUnitInterval r) (hd : DistinctPos r) :
    ponyOnlineAlg.run r hn hi hd = ponyOnlineSchedule r hn hi.nonneg := by rfl

/-- Accessor lemma: `ponyOnlineAlg.solo` coincides with `ponySoloTraj`. -/
theorem ponyOnlineAlg_solo (rb : Robot) : ponyOnlineAlg.solo rb = ponySoloTraj rb := by rfl

/-- Public API for `ponyFront`: nonnegativity, exact value at `ponyTime`, strict `< 1` before
`ponyTime`, and the front-slope growth property. -/
theorem ponyFront_nonneg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos)
    (t : ℝ) : 0 ≤ ponyFront r hn t :=
  evalFront_nonneg r (ponyChain r hn) (ponyChain_valid r hn hpos) t

theorem ponyFront_eq_zero_of_lt {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    {t : ℝ} (ht : t < firstZeroTime r hn) : ponyFront r hn t = 0 := by
  unfold ponyFront
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  rw [hch]
  cases rest with
  | nil => simp [evalFront, ht]
  | cons _ _ => simp [evalFront, ht]

theorem ponyFront_at_ponyTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : ponyFront r hn (ponyTime r hn) = 1 := by
  have hval := ponyChain_valid r hn hpos
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  have hdel := evalFront_at_deliverTime r (seg :: rest) (hch ▸ hval) (by rw [hseg]; norm_num)
  simpa only [ponyFront, ponyTime, hch] using hdel.2.1

theorem ponyFront_lt_one_of_lt {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) {t : ℝ} (ht0 : 0 ≤ t) (hlt : t < ponyTime r hn) :
    ponyFront r hn t < 1 := by
  have hval := ponyChain_valid r hn hpos
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  have hdel := evalFront_at_deliverTime r (seg :: rest) (hch ▸ hval) (by rw [hseg]; norm_num)
  have hlt' : t < evalDeliverTime r (seg :: rest) := by simpa only [ponyTime, hch] using hlt
  simpa only [ponyFront, hch] using hdel.2.2 t ht0 hlt'

theorem ponyFront_slope {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos)
    (i : Fin n) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hmeet : (r i).pos - (r i).speed * t₁ ≤ ponyFront r hn t₁) :
    ponyFront r hn t₁ + (r i).speed * (t₂ - t₁) ≤ ponyFront r hn t₂ := by
  have hval := ponyChain_valid r hn hpos
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  by_cases hbefore : t₁ < firstZeroTime r hn
  · have hlt : t₁ < (r i).pos / (r i).speed := lt_of_lt_of_le hbefore (firstZeroTime_le r hn i)
    rw [lt_div_iff₀ (r i).speed_pos] at hlt
    have hf0 : ponyFront r hn t₁ = 0 := ponyFront_eq_zero_of_lt r hn hbefore
    rw [hf0] at hmeet
    linarith
  · have hge : seg.tStart ≤ t₁ := by rw [hseg]; exact not_lt.mp hbefore
    have hsl := evalFront_slope_from_start r (seg :: rest) (hch ▸ hval) i hge hle
    simpa only [ponyFront, hch] using hsl (by simpa only [ponyFront, hch] using hmeet)

theorem ponyFront_mono {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hpos : ∀ i, 0 ≤ (r i).pos)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) : ponyFront r hn t₁ ≤ ponyFront r hn t₂ := by
  by_cases h1 : t₁ < firstZeroTime r hn
  · rw [ponyFront_eq_zero_of_lt r hn h1]
    exact ponyFront_nonneg r hn hpos t₂
  · have hge : firstZeroTime r hn ≤ t₁ := not_lt.mp h1
    have hi := firstRobot_arrival r hn
    have hv := (r (firstRobot r hn)).speed_pos
    have hmeet : (r (firstRobot r hn)).pos - (r (firstRobot r hn)).speed * t₁ ≤
        ponyFront r hn t₁ := by
      have hmul : (r (firstRobot r hn)).speed * firstZeroTime r hn =
          (r (firstRobot r hn)).pos := by rw [← hi]; field_simp [hv.ne']
      have h0 := ponyFront_nonneg r hn hpos t₁
      nlinarith
    have hsl := ponyFront_slope r hn hpos (firstRobot r hn) hle hmeet
    have hprod : 0 ≤ (r (firstRobot r hn)).speed * (t₂ - t₁) :=
      mul_nonneg hv.le (sub_nonneg.mpr hle)
    linarith

private theorem evalFront_ge_start_slope {n : ℕ} (r : Fin n → Robot) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ => ∀ t, seg.tStart ≤ t →
          seg.mStart + (r seg.rob).speed * (t - seg.tStart) ≤ evalFront r segs t := by
  intro segs hval
  cases segs with
  | nil => exact False.elim hval
  | cons seg tl =>
    intro t ht
    have hmeet : (r seg.rob).pos - (r seg.rob).speed * seg.tStart ≤
        evalFront r (seg :: tl) seg.tStart := by
      rw [evalFront_at_start r (seg :: tl) hval]
      cases tl with
      | nil => exact hval.2.2.1.le
      | cons _ _ => exact hval.2.2.1.le
    have hsl := evalFront_slope_from_start r (seg :: tl) hval seg.rob le_rfl ht hmeet
    rwa [evalFront_at_start r (seg :: tl) hval] at hsl

private theorem evalFront_le_linear_aux {n : ℕ} (r : Fin n → Robot) {v m₁ t₁ t₂ : ℝ}
    (hv : 0 ≤ v) (hm₁ : 0 ≤ m₁) (ht12 : t₁ ≤ t₂)
    (hahead : ∀ j : Fin n, v < (r j).speed →
      m₁ + v * (t₂ - t₁) ≤ (r j).pos - (r j).speed * t₂) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ =>
        (t₁ ≤ seg.tStart → seg.mStart ≤ m₁ + v * (seg.tStart - t₁)) →
        (seg.tStart ≤ t₁ → evalFront r segs t₁ ≤ m₁) →
        evalFront r segs t₂ ≤ m₁ + v * (t₂ - t₁) := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    intro hval hge_case hle_case
    by_cases ht2_lt : t₂ < seg.tStart
    · have h0 : evalFront r (seg :: tl) t₂ = 0 := by
        cases tl with
        | nil => simp [evalFront, ht2_lt]
        | cons _ _ => simp [evalFront, ht2_lt]
      rw [h0]
      nlinarith
    · have hseg_le_t2 : seg.tStart ≤ t₂ := not_lt.mp ht2_lt
      have hpos_seg : (r seg.rob).pos - (r seg.rob).speed * seg.tStart = seg.mStart := by
        cases tl with
        | nil => exact hval.2.2.1
        | cons _ _ => exact hval.2.2.1
      by_cases ht2_eq : t₂ = seg.tStart
      · rw [ht2_eq, evalFront_at_start r (seg :: tl) hval]
        exact hge_case (ht2_eq ▸ ht12)
      · have hseg_lt_t2 : seg.tStart < t₂ := lt_of_le_of_ne hseg_le_t2 (Ne.symm ht2_eq)
        have hspeed_le : (r seg.rob).speed ≤ v := by
          by_contra hlt
          push Not at hlt
          have hah := hahead seg.rob hlt
          have hrob_pos := (r seg.rob).speed_pos
          have hm_gt : m₁ + v * (t₂ - t₁) < seg.mStart := by
            nlinarith
          by_cases hcmp : t₁ ≤ seg.tStart
          · have h1 := hge_case hcmp
            nlinarith
          · have hseg_lt_t1 : seg.tStart < t₁ := not_le.mp hcmp
            have h1 := hle_case hseg_lt_t1.le
            have h2 := evalFront_ge_start_slope r (seg :: tl) hval t₁ hseg_lt_t1.le
            nlinarith
        -- Now `(r seg.rob).speed ≤ v`, so on this segment `evalFront` cannot outrun slope `v`.
        have hbase_t2 : seg.mStart + (r seg.rob).speed * (t₂ - seg.tStart) ≤
            m₁ + v * (t₂ - t₁) := by
          by_cases hcmp : t₁ ≤ seg.tStart
          · have h1 := hge_case hcmp
            nlinarith
          · have hseg_lt_t1 : seg.tStart < t₁ := not_le.mp hcmp
            have h1 := hle_case hseg_lt_t1.le
            have h2 := evalFront_ge_start_slope r (seg :: tl) hval t₁ hseg_lt_t1.le
            nlinarith
        cases tl with
        | nil =>
          simp only [evalFront, ht2_lt, ↓reduceIte]
          exact hbase_t2
        | cons seg' rest =>
          rcases hval with ⟨_, _, _, htle, hmeq, _, _, _, htail⟩
          by_cases ht2_le' : t₂ ≤ seg'.tStart
          · simp only [evalFront, ht2_lt, ht2_le', ↓reduceIte]
            exact hbase_t2
          · simp only [evalFront, ht2_lt, ht2_le', ↓reduceIte]
            apply ih htail
            · intro ht1_le'
              rw [hmeq]
              by_cases hcmp : t₁ ≤ seg.tStart
              · have h1 := hge_case hcmp
                nlinarith
              · have hseg_lt_t1 : seg.tStart < t₁ := not_le.mp hcmp
                have h1 := hle_case hseg_lt_t1.le
                have h2 : evalFront r (seg :: seg' :: rest) t₁ =
                    seg.mStart + (r seg.rob).speed * (t₁ - seg.tStart) := by
                  simp only [evalFront, not_lt.mpr hseg_lt_t1.le, ht1_le', ↓reduceIte]
                rw [h2] at h1
                nlinarith
            · intro hseg'_le_t1
              have h1 := hle_case (le_trans htle hseg'_le_t1)
              by_cases heq : t₁ = seg'.tStart
              · rw [heq, evalFront_at_start r (seg' :: rest) htail]
                rw [heq] at h1
                have h2 : evalFront r (seg :: seg' :: rest) seg'.tStart = seg'.mStart := by
                  simp only [evalFront, not_lt.mpr htle, le_rfl, ↓reduceIte]
                  exact hmeq.symm
                linarith
              · have hgt : seg'.tStart < t₁ := lt_of_le_of_ne hseg'_le_t1 (Ne.symm heq)
                have h2 : evalFront r (seg :: seg' :: rest) t₁ = evalFront r (seg' :: rest) t₁ := by
                  simp only [evalFront, not_lt.mpr (le_trans htle hseg'_le_t1),
                    not_le.mpr hgt, ↓reduceIte]
                linarith

/-- If every robot strictly faster than `v` remains at or to the right of `m₁ + v * (t₂ - t₁)` at
time `t₂`, then `ponyFront r hn t₂` cannot exceed `m₁ + v * (t₂ - t₁)`. -/
theorem ponyFront_le_linear_of_faster_ahead {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) {v m₁ t₁ t₂ : ℝ}
    (hv : 0 ≤ v) (hm₁ : 0 ≤ m₁) (ht12 : t₁ ≤ t₂)
    (hstart : ponyFront r hn t₁ ≤ m₁)
    (hahead : ∀ j : Fin n, v < (r j).speed →
      m₁ + v * (t₂ - t₁) ≤ (r j).pos - (r j).speed * t₂) :
    ponyFront r hn t₂ ≤ m₁ + v * (t₂ - t₁) := by
  have hval := ponyChain_valid r hn hpos
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  set seg : PonySegment n := ⟨firstRobot r hn, firstZeroTime r hn, 0⟩ with hseg
  have hres := evalFront_le_linear_aux r hv hm₁ ht12 hahead (seg :: rest) (hch ▸ hval)
  simpa only [ponyFront, hch] using hres
    (fun ht1_le ↦ by rw [hseg] at ht1_le ⊢; dsimp only at ht1_le ⊢; nlinarith)
    (fun _ ↦ by simpa only [ponyFront, hch] using hstart)

private theorem evalFront_lip_from_start {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    ∀ segs, ChainValid r segs →
      match segs with
      | [] => True
      | seg :: _ => ∀ u w : ℝ, seg.tStart ≤ u → u ≤ w →
          evalFront r segs w - evalFront r segs u ≤ maxSpeed r hn * (w - u) := by
  intro segs
  induction segs with
  | nil => intro h; exact False.elim h
  | cons seg tl ih =>
    cases tl with
    | nil =>
      intro _ u w hsu huw
      have hv_le := le_maxSpeed r hn seg.rob
      simp only [evalFront, not_lt.mpr hsu, not_lt.mpr (le_trans hsu huw), ↓reduceIte]
      nlinarith
    | cons seg' rest =>
      intro ⟨_, _, _, htle, hmeq, _, _, _, htail⟩ u w hsu huw
      have hv_le := le_maxSpeed r hn seg.rob
      have hnotu : ¬(u < seg.tStart) := not_lt.mpr hsu
      have hnotw : ¬(w < seg.tStart) := not_lt.mpr (le_trans hsu huw)
      by_cases hw_le : w ≤ seg'.tStart
      · simp only [evalFront, hnotu, hnotw, hw_le, le_trans huw hw_le, ↓reduceIte]; nlinarith
      · by_cases hu_le : u ≤ seg'.tStart
        · have h2 := ih htail seg'.tStart w le_rfl (not_le.mp hw_le).le
          have hval_s' := evalFront_at_start r (seg' :: rest) htail
          simp only [evalFront, hnotu, hnotw, hu_le, hw_le, ↓reduceIte]; nlinarith
        · simp only [evalFront, hnotu, hnotw, hu_le, hw_le, ↓reduceIte]
          exact ih htail u w (not_le.mp hu_le).le huw

/-- `ponyFront r hn` is continuous (indeed `maxSpeed r hn`-Lipschitz) when all positions are
nonnegative. -/
theorem ponyFront_continuous {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : Continuous (ponyFront r hn) := by
  obtain ⟨rest, hch⟩ := ponyChain_head r hn
  have hval := ponyChain_valid r hn hpos
  have hstep : ∀ a b : ℝ, a ≤ b →
      ponyFront r hn b - ponyFront r hn a ≤ maxSpeed r hn * (b - a) := by
    intro a b hab
    have hfz0 : ponyFront r hn (firstZeroTime r hn) = 0 := by
      rw [ponyFront_eq_evalFront, hch]; exact evalFront_at_start r _ (hch ▸ hval)
    have hfrom := evalFront_lip_from_start r hn _ (hch ▸ hval)
    by_cases ha : firstZeroTime r hn ≤ a
    · rw [ponyFront_eq_evalFront, ponyFront_eq_evalFront, hch]; exact hfrom a b ha hab
    · have ha0 : ponyFront r hn a = 0 := ponyFront_eq_zero_of_lt r hn (not_le.mp ha)
      by_cases hb : firstZeroTime r hn ≤ b
      · have h1 : ponyFront r hn b - ponyFront r hn (firstZeroTime r hn) ≤
            maxSpeed r hn * (b - firstZeroTime r hn) := by
          rw [ponyFront_eq_evalFront, ponyFront_eq_evalFront, hch]; exact hfrom _ b le_rfl hb
        have := maxSpeed_pos r hn; nlinarith
      · rw [ha0, ponyFront_eq_zero_of_lt r hn (not_le.mp hb), sub_self]
        exact mul_nonneg (maxSpeed_pos r hn).le (sub_nonneg.mpr hab)
  refine (lipschitzWith_of_abs_sub_le (K := ⟨maxSpeed r hn, (maxSpeed_pos r hn).le⟩)
    (fun a b ↦ ?_)).continuous
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm (ponyFront r hn a),
      abs_of_nonneg (sub_nonneg.mpr (ponyFront_mono r hn hpos hle))]
    exact hstep a b hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr (ponyFront_mono r hn hpos hle))]
    exact hstep b a hle

end Papers.arxiv_2105_03545
