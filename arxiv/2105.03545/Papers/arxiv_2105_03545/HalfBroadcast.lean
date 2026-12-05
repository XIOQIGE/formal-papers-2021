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

public import Papers.arxiv_2105_03545.PonyExpressOffline

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 3.1: Online Half-Broadcast

This module formalizes Section 3.1 of *The Pony Express Communication Problem* (`arXiv:2105.03545`,
`main.tex:408-626`): Theorem 3.1 (`thm:hb_lower`, `CR ≥ 3 / 2`),
Algorithm 3 (`alg:hb_online`, independent Pony Express on `[-1, 0)` and `[0, 1]`), Lemma 3.2
(`lemma:hb_upper`, `CR ≤ 3 / 2` for `n = 2`), and a complete refutation of Theorem 3.3
(`thm:hb_online`, `main.tex:580`) via an explicit 3-robot counterexample where Algorithm 3
incurs competitive ratio `875 / 582 > 3 / 2`. It also provides shared structural lemmas
(`optHalfBroadcast_eq_optPonyExpress_of_nonneg` and `exists_minimal_relayChain`) used by
`HalfBroadcastOffline` and `Broadcast`.

## Main definitions

- `rightIdxList`, `leftIdxList`, `subRobots`, `hbRightRobots`, `hbLeftRobotsRefl`: half-interval
  partition helpers.
- `hbOnlineTime`, `hbOnlineSchedule`, `hbOnlineAlg`: Algorithm 3 (`alg:hb_online`).
- `hbCounterexample`: 3-robot instance refuting `thm:hb_online`.

## Main results

- `thm_hb_lower`: every online Half-Broadcast algorithm has competitive ratio at least `3 / 2`.
- `lemma_hb_upper`: Algorithm 3 has competitive ratio at most `3 / 2` for `n = 2`.
- `hbCounterexample_spec`, `thm_hb_online_refuted`: refutation of `thm:hb_online` for `n ≥ 3`.
- `exists_minimal_relayChain`: minimal-length injective non-zero-revisiting `RelayChain`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean

/-! ### Section 3.1: Lower Bound (`thm:hb_lower`, `main.tex:416`) -/

private theorem hb_lower_time_ge_two {r : Fin 2 → Robot}
    (hr0p : (r 0).pos = 0) (hr0s : (r 0).speed = 1 / 2)
    (hr1p : (r 1).pos = -1) (hr1s : (r 1).speed = 1)
    (s : Schedule r) (T : ℝ) (hs : SolvesHalfBroadcast s T)
    (hx_nn : 0 ≤ s.traj 0 1) (hx_le : s.traj 0 1 ≤ 1 / 2)
    (hbefore : ∀ t ∈ Set.Ico (0 : ℝ) 1, s.traj 1 t < s.traj 0 t) : 2 ≤ T := by
  have h1_after_one : ∀ i t, HasMessage s i t → i = 1 → 1 ≤ t := by
    intro i t hm
    induction hm with
    | source i t ht h0 =>
      rintro rfl
      have hle := s.traj_le_init_add 1 ht
      rw [h0, hr1p, hr1s] at hle
      linarith
    | wait i hle _ ih => intro hi; exact le_trans (ih hi) hle
    | @relay i j t hm hmeet ih =>
      rintro rfl
      by_cases hi : i = 1
      · exact ih hi
      · have hi0 : i = 0 := by fin_cases i <;> simp_all
        subst hi0
        by_contra hlt
        have hlt' : t < 1 := not_le.mp hlt
        have hstrict := hbefore t ⟨hm.nonneg_time, hlt'⟩
        linarith
  have h1_lb : ∀ i t, HasMessage s i t → i = 1 → 1 - t ≤ s.traj 1 t := by
    intro i t hm
    induction hm with
    | source i t ht h0 =>
      rintro rfl
      have hle := s.traj_le_init_add 1 ht
      rw [h0, hr1p, hr1s] at hle
      linarith
    | @wait i t₁ t₂ hle _ ih =>
      rintro rfl
      have h1 := ih rfl
      have hsub := s.sub_le_mul' 1 hle
      rw [hr1s] at hsub
      linarith
    | @relay i j t hm hmeet ih =>
      rintro rfl
      by_cases hi : i = 1
      · exact ih hi
      · have hi0 : i = 0 := by fin_cases i <;> simp_all
        subst hi0
        have ht1 : 1 ≤ t := h1_after_one 1 t (.relay hm hmeet) rfl
        have hsub := s.sub_le_mul' 0 ht1
        rw [hr0s] at hsub
        linarith
  have hT_nn : 0 ≤ T := (solvesHalfBroadcast_iff.mp hs).1
  have hdel : ∀ d : ℝ, d = 1 ∨ d = -1 → Delivered s d T → 2 ≤ T := by
    intro d hd hdv
    rcases (delivered_iff.mp hdv) with ⟨i, hm, hpos⟩
    fin_cases i
    · change s.traj 0 T = d at hpos
      by_contra hlt
      have hT2 : T < 2 := not_le.mp hlt
      by_cases hT1 : T ≤ 1
      · have habs : |s.traj 0 T| ≤ (1 / 2) * T := by
          simpa [hr0p, hr0s] using s.abs_sub_init_le 0 hT_nn
        have hbd := abs_le.mp habs
        rcases hd with rfl | rfl <;> linarith
      · have hT1' : 1 < T := not_le.mp hT1
        have habs : |s.traj 0 T - s.traj 0 1| ≤ (1 / 2) * (T - 1) := by
          have h := s.abs_sub_le 0 T 1
          have hpos' : 0 ≤ T - 1 := by linarith
          rw [hr0s, abs_of_nonneg hpos'] at h
          exact h
        have hbd := abs_le.mp habs
        rcases hd with rfl | rfl <;> linarith
    · change s.traj 1 T = d at hpos
      change HasMessage s 1 T at hm
      rcases hd with rfl | rfl
      · have hle := s.traj_le_init_add 1 hT_nn
        rw [hr1p, hr1s, hpos] at hle
        linarith
      · have hlb := h1_lb 1 T hm rfl
        rw [hpos] at hlb
        linarith
  rcases (solvesHalfBroadcast_iff.mp hs).2 with h1 | hm1
  · exact hdel 1 (Or.inl rfl) h1
  · exact hdel (-1) (Or.inr rfl) hm1

private theorem hb_lower_opt_le :
    optHalfBroadcast (![⟨0, 1 / 2, by norm_num⟩, ⟨-1, 1, by norm_num⟩] : Fin 2 → Robot) ≤
      4 / 3 := by
  let r : Fin 2 → Robot := ![⟨0, 1 / 2, by norm_num⟩, ⟨-1, 1, by norm_num⟩]
  let f0 : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ 2 / 3 then -(1 / 2) * t else -(1 / 3)
  let f1 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then -1
    else if t ≤ 2 / 3 then -1 + t
    else if t ≤ 4 / 3 then -(1 / 3) - (t - 2 / 3)
    else -1
  have hf0_lip : LipschitzWith (r 0).nnSpeed f0 := by
    have h1 : LipschitzWith (r 0).nnSpeed
        (fun t : ℝ ↦ if t ≤ 2 / 3 then -(1 / 2) * t else -(1 / 3)) := by
      apply lipschitzWith_ite_le (2 / 3)
      · have hl : LipschitzWith (r 0).nnSpeed (fun t : ℝ ↦ (-(1 / 2)) * t + 0) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real 0) h1
    norm_num
  have hf1_lip : LipschitzWith (r 1).nnSpeed f1 := by
    have h2 : LipschitzWith (r 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ 4 / 3 then -(1 / 3) - (t - 2 / 3) else -1) := by
      apply lipschitzWith_ite_le (4 / 3)
      · have hl : LipschitzWith (r 1).nnSpeed (fun t : ℝ ↦ (-1) * t + 1 / 3) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · exact lipschitzWith_const_real _
      · norm_num
    have h1 : LipschitzWith (r 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ 2 / 3 then -1 + t
                     else if t ≤ 4 / 3 then -(1 / 3) - (t - 2 / 3) else -1) := by
      apply lipschitzWith_ite_le (2 / 3)
      · have hl : LipschitzWith (r 1).nnSpeed (fun t : ℝ ↦ 1 * t + (-1)) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · exact h2
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real (-1)) h1
    norm_num
  let s : Schedule r := {
    traj := fun i t ↦ match i with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t
    init := fun i ↦ by fin_cases i <;> simp [r, f0, f1]
    speed_bound := fun i ↦ by
      fin_cases i
      · exact hf0_lip
      · exact hf1_lip }
  have hm0 : HasMessage s 0 (2 / 3) :=
    .wait 0 (by norm_num) (.source 0 0 le_rfl (by simp [s, f0]))
  have hmeet : s.traj 0 (2 / 3) = s.traj 1 (2 / 3) := by simp [s, f0, f1]; norm_num
  have hm1 : HasMessage s 1 (4 / 3) := .wait 1 (by norm_num) (.relay hm0 hmeet)
  have hdel : Delivered s (-1) (4 / 3) :=
    delivered_iff.mpr ⟨1, hm1, by simp [s, f1]; norm_num⟩
  exact optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨by norm_num, Or.inr hdel⟩)

/-- **Theorem 3.1 (`thm:hb_lower`, `main.tex:416`)**: Every deterministic face-to-face online
algorithm for Half-Broadcast has competitive ratio at least `3 / 2`. -/
theorem thm_hb_lower (A : OnlineHalfBroadcastAlg) :
    ∃ (r : Fin 2 → Robot) (hn : 0 < 2) (hi : OnSymmInterval r) (hd : DistinctPos r),
      (3 / 2 : ℝ) * optHalfBroadcast r ≤ A.time r hn hi hd := by
  let r0 : Robot := ⟨0, 1 / 2, by norm_num⟩
  have hlip0 : ∀ t₁ t₂ : ℝ, |A.solo r0 t₁ - A.solo r0 t₂| ≤ (1 / 2) * |t₁ - t₂| := fun t₁ t₂ ↦ by
    simpa [Real.dist_eq, r0] using (A.solo_lip r0).dist_le_mul t₁ t₂
  have h0_eq : A.solo r0 0 = 0 := A.solo_init r0
  have hx_bd : |A.solo r0 1| ≤ 1 / 2 := by
    have h := hlip0 1 0; rw [h0_eq, sub_zero, sub_zero, abs_one, mul_one] at h; exact h
  by_cases hx_nn : 0 ≤ A.solo r0 1
  · let r : Fin 2 → Robot := ![r0, ⟨-1, 1, by norm_num⟩]
    have hi : OnSymmInterval r := by
      rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r, r0]
    have hd : DistinctPos r := by
      rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [r, r0]
    refine ⟨r, by omega, hi, hd, ?_⟩
    set s := A.run r (by omega) hi hd
    have hno : ∀ j ≠ (0 : Fin 2), ∀ t ∈ Set.Ico (0 : ℝ) 1, s.traj j t ≠ A.solo r0 t := by
      intro j hj t ht
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have h1 : s.traj 1 t ≤ -1 + t := by simpa [r] using s.traj_le_init_add 1 ht.1
      have hlt1 : t < 1 := ht.2
      have h0 : A.solo r0 1 - A.solo r0 t ≤ (1 / 2) * (1 - t) := by
        have h := hlip0 1 t
        rw [abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h
        exact le_trans (le_abs_self _) h
      linarith
    have hcausal := A.causal r (by omega) hi hd 0 1 zero_le_one hno
    have hge2 : 2 ≤ A.time r (by omega) hi hd :=
      hb_lower_time_ge_two (r := r) rfl rfl rfl rfl s (A.time r (by omega) hi hd)
        (A.solves r (by omega) hi hd)
        (by rw [hcausal 1 ⟨zero_le_one, le_rfl⟩]; exact hx_nn)
        (by rw [hcausal 1 ⟨zero_le_one, le_rfl⟩]; exact (abs_le.mp hx_bd).2)
        (fun t ht ↦ by
          rw [hcausal t ⟨ht.1, ht.2.le⟩]
          have h1 : s.traj 1 t ≤ -1 + t := by simpa [r] using s.traj_le_init_add 1 ht.1
          have hlt1 : t < 1 := ht.2
          have h0 : A.solo r0 1 - A.solo r0 t ≤ (1 / 2) * (1 - t) := by
            have h := hlip0 1 t
            rw [abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h
            exact le_trans (le_abs_self _) h
          change s.traj 1 t < A.solo r0 t
          linarith)
    have hopt := hb_lower_opt_le
    linarith
  · let r : Fin 2 → Robot := ![r0, ⟨1, 1, by norm_num⟩]
    have hi : OnSymmInterval r := by
      rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r, r0]
    have hd : DistinctPos r := by
      rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [r, r0]
    refine ⟨r, by omega, hi, hd, ?_⟩
    set s := A.run r (by omega) hi hd
    have hx_neg : A.solo r0 1 < 0 := not_le.mp hx_nn
    have hno : ∀ j ≠ (0 : Fin 2), ∀ t ∈ Set.Ico (0 : ℝ) 1, s.traj j t ≠ A.solo r0 t := by
      intro j hj t ht
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have h1 : 1 - t ≤ s.traj 1 t := by simpa [r] using s.init_sub_le_traj 1 ht.1
      have hlt1 : t < 1 := ht.2
      have h0 : A.solo r0 t - A.solo r0 1 ≤ (1 / 2) * (1 - t) := by
        have h := hlip0 t 1
        rw [abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h
        exact le_trans (le_abs_self _) h
      linarith
    have hcausal := A.causal r (by omega) hi hd 0 1 zero_le_one hno
    have hge2 : 2 ≤ A.time r (by omega) hi hd := by
      refine hb_lower_time_ge_two (r := reflectRobots r) (by simp [r, r0]) (by simp [r, r0])
        (by simp [r]) (by simp [r]) s.reflect (A.time r (by omega) hi hd)
        (A.solves r (by omega) hi hd).reflect ?_ ?_ ?_
      · rw [Schedule.reflect_traj, hcausal 1 ⟨zero_le_one, le_rfl⟩]
        change 0 ≤ -A.solo r0 1; linarith
      · rw [Schedule.reflect_traj, hcausal 1 ⟨zero_le_one, le_rfl⟩]
        change -A.solo r0 1 ≤ 1 / 2; linarith [(abs_le.mp hx_bd).1]
      · intro t ht
        rw [Schedule.reflect_traj, Schedule.reflect_traj, hcausal t ⟨ht.1, ht.2.le⟩]
        have h1 : 1 - t ≤ s.traj 1 t := by simpa [r] using s.init_sub_le_traj 1 ht.1
        have hlt1 : t < 1 := ht.2
        have h0 : A.solo r0 t - A.solo r0 1 ≤ (1 / 2) * (1 - t) := by
          have h := hlip0 t 1
          rw [abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.mpr hlt1.le)] at h
          exact le_trans (le_abs_self _) h
        change -s.traj 1 t < -A.solo r0 t
        linarith
    have hrefl_eq : reflectRobots r = ![⟨0, 1 / 2, by norm_num⟩, ⟨-1, 1, by norm_num⟩] := by
      funext i; fin_cases i <;> ext <;> simp [r, r0, reflectRobots_apply]
    have hopt : optHalfBroadcast r ≤ 4 / 3 := by
      rw [← optHalfBroadcast_reflect, hrefl_eq]; exact hb_lower_opt_le
    linarith

/-! ### Algorithm 3 (`alg:hb_online`, `main.tex:459`) -/

/-- Indices of robots starting in `[0, 1]`. -/
noncomputable def rightIdxList {n : ℕ} (r : Fin n → Robot) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i ↦ 0 ≤ (r i).pos)

/-- Indices of robots starting in `[-1, 0)`. -/
noncomputable def leftIdxList {n : ℕ} (r : Fin n → Robot) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i ↦ (r i).pos < 0)

/-- Sub-family of robots indexed by a list of indices. -/
@[expose] def subRobots {n : ℕ} (r : Fin n → Robot) (idxs : List (Fin n)) :
    Fin idxs.length → Robot :=
  fun k ↦ r (idxs.get k)

/-- Pointwise evaluation of `subRobots`. -/
theorem subRobots_apply {n : ℕ} (r : Fin n → Robot) (idxs : List (Fin n)) (k : Fin idxs.length) :
    subRobots r idxs k = r (idxs.get k) := rfl

/-- Membership criterion for `rightIdxList`. -/
theorem mem_rightIdxList_iff {n : ℕ} (r : Fin n → Robot) (i : Fin n) :
    i ∈ rightIdxList r ↔ 0 ≤ (r i).pos := by
  classical
  simp [rightIdxList]

/-- Membership criterion for `leftIdxList`. -/
theorem mem_leftIdxList_iff {n : ℕ} (r : Fin n → Robot) (i : Fin n) :
    i ∈ leftIdxList r ↔ (r i).pos < 0 := by
  classical
  simp [leftIdxList]

/-- `rightIdxList` has no duplicate robot indices. -/
theorem rightIdxList_nodup {n : ℕ} (r : Fin n → Robot) : (rightIdxList r).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

/-- `leftIdxList` has no duplicate robot indices. -/
theorem leftIdxList_nodup {n : ℕ} (r : Fin n → Robot) : (leftIdxList r).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

/-- The right and left index lists partition `Fin n`. -/
theorem rightIdxList_length_add_leftIdxList_length {n : ℕ} (r : Fin n → Robot) :
    (rightIdxList r).length + (leftIdxList r).length = n := by
  classical
  have haux : ∀ l : List (Fin n),
      (l.filter (fun i ↦ decide (0 ≤ (r i).pos))).length +
      (l.filter (fun i ↦ decide ((r i).pos < 0))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 ≤ (r x).pos
      · have hnot : ¬((r x).pos < 0) := not_lt.mpr h
        simp [h, hnot]; omega
      · have hlt : (r x).pos < 0 := not_le.mp h
        simp [h, hlt]; omega
  simpa [rightIdxList, leftIdxList, List.length_finRange] using haux (List.finRange n)

/-- Right-side Pony Express sub-instance (`p(i) ≥ 0`). -/
@[expose] noncomputable def hbRightRobots {n : ℕ} (r : Fin n → Robot) :
    Fin (rightIdxList r).length → Robot :=
  subRobots r (rightIdxList r)

/-- Pointwise evaluation of `hbRightRobots`. -/
theorem hbRightRobots_apply {n : ℕ} (r : Fin n → Robot) (k : Fin (rightIdxList r).length) :
    hbRightRobots r k = r ((rightIdxList r).get k) := rfl

/-- Reflected left-side Pony Express sub-instance (`p(i) < 0`, reflected to `(0, 1]`). -/
@[expose] noncomputable def hbLeftRobotsRefl {n : ℕ} (r : Fin n → Robot) :
    Fin (leftIdxList r).length → Robot :=
  subRobots (reflectRobots r) (leftIdxList r)

/-- Pointwise evaluation of `hbLeftRobotsRefl`. -/
theorem hbLeftRobotsRefl_apply {n : ℕ} (r : Fin n → Robot) (k : Fin (leftIdxList r).length) :
    hbLeftRobotsRefl r k = (r ((leftIdxList r).get k)).reflect := rfl

/-- Every robot in `hbRightRobots r` starts in `[0, ∞)`. -/
theorem hbRightRobots_nonneg {n : ℕ} (r : Fin n → Robot) :
    ∀ k : Fin (rightIdxList r).length, 0 ≤ (hbRightRobots r k).pos := fun k ↦
  (mem_rightIdxList_iff r ((rightIdxList r).get k)).mp (List.get_mem _ k)

/-- Every robot in `hbLeftRobotsRefl r` starts in `(0, ∞)`. -/
theorem hbLeftRobotsRefl_nonneg {n : ℕ} (r : Fin n → Robot) :
    ∀ k : Fin (leftIdxList r).length, 0 ≤ (hbLeftRobotsRefl r k).pos := fun k ↦ by
  have hneg := (mem_leftIdxList_iff r ((leftIdxList r).get k)).mp (List.get_mem _ k)
  simp only [hbLeftRobotsRefl, subRobots, reflectRobots_apply, Robot.reflect_pos]
  linarith

private theorem left_or_right_pos {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    0 < (rightIdxList r).length ∨ 0 < (leftIdxList r).length := by
  have hsum := rightIdxList_length_add_leftIdxList_length r
  omega

/-- Delivery time of Algorithm 3 (`alg:hb_online`): minimum of the independent Pony Express
delivery times on `[0, 1]` and `[-1, 0)`. -/
noncomputable def hbOnlineTime {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) : ℝ :=
  if hR : 0 < (rightIdxList r).length then
    if hL : 0 < (leftIdxList r).length then
      min (ponyTime (hbRightRobots r) hR) (ponyTime (hbLeftRobotsRefl r) hL)
    else
      ponyTime (hbRightRobots r) hR
  else
    ponyTime (hbLeftRobotsRefl r) ((left_or_right_pos r hn).resolve_left hR)

/-- Schedule produced by Algorithm 3 (`alg:hb_online`), running Algorithm 1 independently on
`[0, 1]` and (reflected) `[-1, 0)`. -/
noncomputable def hbOnlineSchedule {n : ℕ} (r : Fin n → Robot) (_hn : 0 < n) : Schedule r where
  traj i t :=
    @dite _ (0 ≤ (r i).pos) (Classical.propDecidable _)
      (fun h ↦
        have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
        (ponyOnlineSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
          (hbRightRobots_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem)) t)
      (fun h ↦
        have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h);
        -((ponyOnlineSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
          (hbLeftRobotsRefl_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem)) t))
  init i := by
    classical
    by_cases h : 0 ≤ (r i).pos
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hinit := (ponyOnlineSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
        (hbRightRobots_nonneg r)).init (Classical.choose (List.mem_iff_get.mp hmem))
      simp only [hbRightRobots, subRobots] at hinit
      rw [hspec] at hinit; exact hinit
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h)
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hinit := (ponyOnlineSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).init (Classical.choose (List.mem_iff_get.mp hmem))
      have hrhs : (hbLeftRobotsRefl r (Classical.choose (List.mem_iff_get.mp hmem))).pos =
          -(r i).pos := by
        simp only [hbLeftRobotsRefl, subRobots, reflectRobots_apply, Robot.reflect_pos, hspec]
      rw [hrhs] at hinit; linarith
  speed_bound i := by
    classical
    by_cases h : 0 ≤ (r i).pos
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr h
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hlip := (ponyOnlineSchedule (hbRightRobots r) (List.length_pos_of_mem hmem)
        (hbRightRobots_nonneg r)).speed_bound (Classical.choose (List.mem_iff_get.mp hmem))
      simp only [hbRightRobots, subRobots] at hlip
      rw [hspec] at hlip; exact hlip
    · simp only [h, ↓reduceDIte]
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp h)
      have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
      have hlip := (ponyOnlineSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).speed_bound (Classical.choose (List.mem_iff_get.mp hmem))
      apply lipschitzWith_of_abs_sub_le
      intro t₁ t₂
      have hdist := hlip.dist_le_mul t₁ t₂
      simp only [Real.dist_eq, hbLeftRobotsRefl, subRobots, reflectRobots_apply,
        Robot.coe_nnSpeed, Robot.reflect_speed] at hdist
      rw [hspec] at hdist
      set f := (ponyOnlineSchedule (hbLeftRobotsRefl r) (List.length_pos_of_mem hmem)
        (hbLeftRobotsRefl_nonneg r)).traj (Classical.choose (List.mem_iff_get.mp hmem))
      have heq : |-f t₁ - -f t₂| = |f t₁ - f t₂| := by rw [← abs_neg]; ring_nf
      rw [heq]
      exact hdist

/-- Lift `HasMessage` from a sub-schedule agreeing with `s` on `idxs`. -/
theorem embed_hasMessage_pos {n : ℕ} {r : Fin n → Robot} {idxs : List (Fin n)}
    {s : Schedule r} {sSub : Schedule (subRobots r idxs)}
    (hagree : ∀ (k : Fin idxs.length) (t : ℝ), s.traj (idxs.get k) t = sSub.traj k t)
    {k : Fin idxs.length} {t : ℝ} (hm : HasMessage sSub k t) :
    HasMessage s (idxs.get k) t := by
  induction hm with
  | source k t ht h0 => exact .source (idxs.get k) t ht (by rw [hagree]; exact h0)
  | wait k hle _ ih => exact .wait (idxs.get k) hle ih
  | relay _ hmeet ih => exact .relay ih (by rw [hagree, hagree]; exact hmeet)

private theorem embed_hasMessage_neg {n : ℕ} {r : Fin n → Robot} {idxs : List (Fin n)}
    {s : Schedule r} {sSub : Schedule (subRobots (reflectRobots r) idxs)}
    (hagree : ∀ (k : Fin idxs.length) (t : ℝ), s.traj (idxs.get k) t = -sSub.traj k t)
    {k : Fin idxs.length} {t : ℝ} (hm : HasMessage sSub k t) :
    HasMessage s (idxs.get k) t := by
  induction hm with
  | source k t ht h0 => exact .source (idxs.get k) t ht (by rw [hagree, h0, neg_zero])
  | wait k hle _ ih => exact .wait (idxs.get k) hle ih
  | relay _ hmeet ih => exact .relay ih (by rw [hagree, hagree, hmeet])

/-- On right-side robots, `hbOnlineSchedule` coincides with `ponyOnlineSchedule`. -/
theorem hbOnlineSchedule_traj_right {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hR : 0 < (rightIdxList r).length) (k : Fin (rightIdxList r).length) (t : ℝ) :
    (hbOnlineSchedule r hn).traj ((rightIdxList r).get k) t =
      (ponyOnlineSchedule (hbRightRobots r) hR (hbRightRobots_nonneg r)).traj k t := by
  classical
  have hmem : (rightIdxList r).get k ∈ rightIdxList r := List.get_mem ..
  have hpos : 0 ≤ (r ((rightIdxList r).get k)).pos := (mem_rightIdxList_iff r _).mp hmem
  simp only [hbOnlineSchedule, hpos, ↓reduceDIte]
  have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
  have hkeq : Classical.choose (List.mem_iff_get.mp hmem) = k :=
    List.nodup_iff_injective_get.mp (rightIdxList_nodup r) hspec
  rw [hkeq]

private theorem hbOnlineSchedule_traj_left {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hL : 0 < (leftIdxList r).length) (k : Fin (leftIdxList r).length) (t : ℝ) :
    (hbOnlineSchedule r hn).traj ((leftIdxList r).get k) t =
      -(ponyOnlineSchedule (hbLeftRobotsRefl r) hL (hbLeftRobotsRefl_nonneg r)).traj k t := by
  classical
  have hmem : (leftIdxList r).get k ∈ leftIdxList r := List.get_mem ..
  have hneg : (r ((leftIdxList r).get k)).pos < 0 := (mem_leftIdxList_iff r _).mp hmem
  have hnot : ¬(0 ≤ (r ((leftIdxList r).get k)).pos) := not_le.mpr hneg
  simp only [hbOnlineSchedule, hnot, ↓reduceDIte]
  have hspec := Classical.choose_spec (List.mem_iff_get.mp hmem)
  have hkeq : Classical.choose (List.mem_iff_get.mp hmem) = k :=
    List.nodup_iff_injective_get.mp (leftIdxList_nodup r) hspec
  rw [hkeq]

/-- Soundness of Algorithm 3: `hbOnlineSchedule` solves Half-Broadcast at time `hbOnlineTime`. -/
theorem hbOnlineSchedule_solves {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) :
    SolvesHalfBroadcast (hbOnlineSchedule r hn) (hbOnlineTime r hn) := by
  have hdelR : ∀ (hR : 0 < (rightIdxList r).length),
      0 ≤ ponyTime (hbRightRobots r) hR ∧
      Delivered (hbOnlineSchedule r hn) 1 (ponyTime (hbRightRobots r) hR) := by
    intro hR
    have hs := ponyOnlineSchedule_solves (hbRightRobots r) hR (hbRightRobots_nonneg r)
    rcases (solvesPonyExpress_iff.mp hs) with ⟨hnn, hd⟩
    rcases (delivered_iff.mp hd) with ⟨k, hm, hx⟩
    refine ⟨hnn, delivered_iff.mpr ⟨(rightIdxList r).get k, ?_, ?_⟩⟩
    · exact embed_hasMessage_pos (hbOnlineSchedule_traj_right r hn hR) hm
    · rw [hbOnlineSchedule_traj_right r hn hR]; exact hx
  have hdelL : ∀ (hL : 0 < (leftIdxList r).length),
      0 ≤ ponyTime (hbLeftRobotsRefl r) hL ∧
      Delivered (hbOnlineSchedule r hn) (-1) (ponyTime (hbLeftRobotsRefl r) hL) := by
    intro hL
    have hs := ponyOnlineSchedule_solves (hbLeftRobotsRefl r) hL (hbLeftRobotsRefl_nonneg r)
    rcases (solvesPonyExpress_iff.mp hs) with ⟨hnn, hd⟩
    rcases (delivered_iff.mp hd) with ⟨k, hm, hx⟩
    refine ⟨hnn, delivered_iff.mpr ⟨(leftIdxList r).get k, ?_, ?_⟩⟩
    · exact embed_hasMessage_neg (hbOnlineSchedule_traj_left r hn hL) hm
    · rw [hbOnlineSchedule_traj_left r hn hL, hx]
  unfold hbOnlineTime
  split_ifs with hR hL
  · rcases le_total (ponyTime (hbRightRobots r) hR) (ponyTime (hbLeftRobotsRefl r) hL) with h | h
    · rw [min_eq_left h]
      exact solvesHalfBroadcast_iff.mpr ⟨(hdelR hR).1, Or.inl (hdelR hR).2⟩
    · rw [min_eq_right h]
      exact solvesHalfBroadcast_iff.mpr ⟨(hdelL hL).1, Or.inr (hdelL hL).2⟩
  · exact solvesHalfBroadcast_iff.mpr ⟨(hdelR hR).1, Or.inl (hdelR hR).2⟩
  · have hL := (left_or_right_pos r hn).resolve_left hR
    exact solvesHalfBroadcast_iff.mpr ⟨(hdelL hL).1, Or.inr (hdelL hL).2⟩

/-- Algorithm 3 packaged as a causal `OnlineHalfBroadcastAlg`. -/
noncomputable def hbOnlineAlg : OnlineHalfBroadcastAlg where
  run r hn _ _ := hbOnlineSchedule r hn
  time r hn _ _ := hbOnlineTime r hn
  solves r hn _ _ := hbOnlineSchedule_solves r hn
  solo rb t := if 0 ≤ rb.pos then ponyOnlineAlg.solo rb t else -ponyOnlineAlg.solo rb.reflect t
  solo_init rb := by
    by_cases h : 0 ≤ rb.pos
    · simp [h, ponyOnlineAlg.solo_init]
    · simp [h, ponyOnlineAlg.solo_init]
  solo_lip rb := by
    by_cases h : 0 ≤ rb.pos
    · simp only [h, ↓reduceIte]; exact ponyOnlineAlg.solo_lip rb
    · simp only [h, ↓reduceIte]
      apply lipschitzWith_of_abs_sub_le
      intro t₁ t₂
      have hd := (ponyOnlineAlg.solo_lip rb.reflect).dist_le_mul t₁ t₂
      simp only [Real.dist_eq, Robot.coe_nnSpeed, Robot.reflect_speed] at hd
      have heq : |-ponyOnlineAlg.solo rb.reflect t₁ - -ponyOnlineAlg.solo rb.reflect t₂| =
          |ponyOnlineAlg.solo rb.reflect t₁ - ponyOnlineAlg.solo rb.reflect t₂| := by
        rw [← abs_neg]; ring_nf
      rw [heq]; exact hd
  causal r hn hi hd i T hT hno t ht := by
    by_cases hpos : 0 ≤ (r i).pos
    · simp only [hpos, ↓reduceIte] at hno ⊢
      have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr hpos
      have hR : 0 < (rightIdxList r).length := List.length_pos_of_mem hmem
      obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
      have hiR : OnUnitInterval (hbRightRobots r) := by
        rw [onUnitInterval_iff]; intro j
        exact ⟨hbRightRobots_nonneg r j, (onSymmInterval_iff.mp hi _).2⟩
      have hdR : DistinctPos (hbRightRobots r) := by
        rw [distinctPos_iff]; intro j₁ j₂ heq
        exact List.nodup_iff_injective_get.mp (rightIdxList_nodup r)
          (distinctPos_iff.mp hd heq)
      have hnoR : ∀ j ≠ k, ∀ τ ∈ Set.Ico (0 : ℝ) T,
          (ponyOnlineAlg.run (hbRightRobots r) hR hiR hdR).traj j τ ≠
            ponyOnlineAlg.solo (hbRightRobots r k) τ := by
        intro j hjk τ hτ
        have hne : (rightIdxList r).get j ≠ i := by
          rw [← hkeq]; intro heq
          exact hjk (List.nodup_iff_injective_get.mp (rightIdxList_nodup r) heq)
        have htr := hbOnlineSchedule_traj_right r hn hR j τ
        have hrob : hbRightRobots r k = r i := by simp only [hbRightRobots, subRobots, hkeq]
        rw [ponyOnlineAlg_run, hrob, ← htr]
        exact hno ((rightIdxList r).get j) hne τ hτ
      have hc := ponyOnlineAlg.causal (hbRightRobots r) hR hiR hdR k T hT hnoR t ht
      have htr := hbOnlineSchedule_traj_right r hn hR k t
      have hrob : hbRightRobots r k = r i := by simp only [hbRightRobots, subRobots, hkeq]
      rw [← hrob, ← hkeq, htr, ← ponyOnlineAlg_run (hbRightRobots r) hR hiR hdR]
      exact hc
    · simp only [hpos, ↓reduceIte] at hno ⊢
      have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp hpos)
      have hL : 0 < (leftIdxList r).length := List.length_pos_of_mem hmem
      obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
      have hiL : OnUnitInterval (hbLeftRobotsRefl r) := by
        rw [onUnitInterval_iff]; intro j
        refine ⟨hbLeftRobotsRefl_nonneg r j, ?_⟩
        have h1 := (onSymmInterval_iff.mp hi ((leftIdxList r).get j)).1
        simp only [hbLeftRobotsRefl, subRobots, reflectRobots_apply, Robot.reflect_pos]
        linarith
      have hdL : DistinctPos (hbLeftRobotsRefl r) := by
        rw [distinctPos_iff]; intro j₁ j₂ heq
        exact List.nodup_iff_injective_get.mp (leftIdxList_nodup r)
          (distinctPos_iff.mp hd.reflect heq)
      have hnoL : ∀ j ≠ k, ∀ τ ∈ Set.Ico (0 : ℝ) T,
          (ponyOnlineAlg.run (hbLeftRobotsRefl r) hL hiL hdL).traj j τ ≠
            ponyOnlineAlg.solo (hbLeftRobotsRefl r k) τ := by
        intro j hjk τ hτ heq
        have hne : (leftIdxList r).get j ≠ i := by
          rw [← hkeq]; intro heq'
          exact hjk (List.nodup_iff_injective_get.mp (leftIdxList_nodup r) heq')
        have htr := hbOnlineSchedule_traj_left r hn hL j τ
        have hrob : hbLeftRobotsRefl r k = (r i).reflect := by
          simp only [hbLeftRobotsRefl, subRobots, hkeq, reflectRobots_apply]
        rw [ponyOnlineAlg_run, hrob] at heq
        apply hno ((leftIdxList r).get j) hne τ hτ
        rw [htr, heq]
      have hc := ponyOnlineAlg.causal (hbLeftRobotsRefl r) hL hiL hdL k T hT hnoL t ht
      have htr := hbOnlineSchedule_traj_left r hn hL k t
      have hrob : hbLeftRobotsRefl r k = (r i).reflect := by
        simp only [hbLeftRobotsRefl, subRobots, hkeq, reflectRobots_apply]
      rw [← hrob, ← hkeq, htr, ← ponyOnlineAlg_run (hbLeftRobotsRefl r) hL hiL hdL]
      exact congrArg Neg.neg hc

/-! ### Helper Lemmas: `|s.traj|` Folding and Minimal `RelayChain`s -/

/-- If all robots start in `[0, 1]`, folding any schedule via `|s.traj i t|` preserves validity
and message delivery, so `optHalfBroadcast r = optPonyExpress r`. -/
theorem optHalfBroadcast_eq_optPonyExpress_of_nonneg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hpos : ∀ i, 0 ≤ (r i).pos) : optHalfBroadcast r = optPonyExpress r := by
  apply le_antisymm
  · apply le_optPonyExpress hn
    intro s T hs
    rcases solvesPonyExpress_iff.mp hs with ⟨hT, hd⟩
    exact optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr ⟨hT, Or.inl hd⟩)
  · apply le_optHalfBroadcast hn
    intro s T hs
    rcases solvesHalfBroadcast_iff.mp hs with ⟨hT, hd⟩
    let sAbs : Schedule r := {
      traj := fun i t ↦ |s.traj i t|
      init := fun i ↦ by rw [s.init i, abs_of_nonneg (hpos i)]
      speed_bound := fun i ↦ by
        apply lipschitzWith_of_abs_sub_le
        intro t₁ t₂
        exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) (s.abs_sub_le i t₁ t₂) }
    have hmsg : ∀ i t, HasMessage s i t → HasMessage sAbs i t := by
      intro i t hm
      induction hm with
      | source i t ht h0 => exact .source i t ht (by simp [sAbs, h0])
      | wait i hle _ ih => exact .wait i hle ih
      | relay _ hmeet ih => exact .relay ih (by simp [sAbs, hmeet])
    have hd1 : Delivered sAbs 1 T := by
      rcases hd with h1 | hm1
      · rcases delivered_iff.mp h1 with ⟨i, hm, hx⟩
        exact delivered_iff.mpr ⟨i, hmsg i T hm, by simp [sAbs, hx]⟩
      · rcases delivered_iff.mp hm1 with ⟨i, hm, hx⟩
        exact delivered_iff.mpr ⟨i, hmsg i T hm, by simp [sAbs, hx]⟩
    exact optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hT, hd1⟩)

/-- Splice out a repeated robot `c.rob k₁ = c.rob k₂` (`k₁ < k₂`) from a `RelayChain`, strictly
reducing its length while preserving `lastRobot` and `endTime`. -/
private def RelayChain.splice {n : ℕ} {r : Fin n → Robot} {s : Schedule r} (c : RelayChain s)
    {k₁ k₂ : Fin (c.len + 1)} (hlt : k₁ < k₂) (heq : c.rob k₁ = c.rob k₂) : RelayChain s where
  len := c.len - (k₂.val - k₁.val)
  rob j := if h : j.val ≤ k₁.val then c.rob ⟨j.val, by omega⟩
           else c.rob ⟨j.val + (k₂.val - k₁.val), by omega⟩
  tStart j := if h : j.val ≤ k₁.val then c.tStart ⟨j.val, by omega⟩
              else c.tStart ⟨j.val + (k₂.val - k₁.val), by omega⟩
  tEnd j := if h : j.val < k₁.val then c.tEnd ⟨j.val, by omega⟩
            else c.tEnd ⟨j.val + (k₂.val - k₁.val), by omega⟩
  start_nonneg := by simp [c.start_nonneg]
  start_at_zero := by simp [c.start_at_zero]
  leg_le j := by
    have hltv : k₁.val < k₂.val := hlt
    by_cases h1 : j.val < k₁.val
    · have h2 : j.val ≤ k₁.val := h1.le
      simp only [h1, h2, ↓reduceDIte]; exact c.leg_le _
    · by_cases h2 : j.val ≤ k₁.val
      · have hjeq : j.val = k₁.val := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hidx1 : (⟨j.val, by omega⟩ : Fin (c.len + 1)) = k₁ := Fin.ext hjeq
        have hidx2 : (⟨j.val + (k₂.val - k₁.val), by omega⟩ : Fin (c.len + 1)) = k₂ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact le_trans (c.tStart_mono hlt.le) (c.leg_le k₂)
      · simp only [h1, h2, ↓reduceDIte]; exact c.leg_le _
  time_link j := by
    have hltv : k₁.val < k₂.val := hlt
    by_cases h1 : j.val < k₁.val
    · have h2 : j.val + 1 ≤ k₁.val := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      exact c.time_link ⟨j.val, by omega⟩
    · have h2 : ¬(j.val + 1 ≤ k₁.val) := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      have hlink := c.time_link ⟨j.val + (k₂.val - k₁.val), by omega⟩
      have hsucc : (⟨j.val + (k₂.val - k₁.val), by omega⟩ : Fin c.len).succ =
          ⟨j.val + 1 + (k₂.val - k₁.val), by omega⟩ := Fin.ext (by simp; omega)
      rw [hsucc] at hlink
      exact hlink
  pos_link j := by
    have hltv : k₁.val < k₂.val := hlt
    by_cases h1 : j.val < k₁.val
    · have h2 : j.val ≤ k₁.val := h1.le
      have h3 : j.val + 1 ≤ k₁.val := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, h3, ↓reduceDIte]
      exact c.pos_link ⟨j.val, by omega⟩
    · by_cases h2 : j.val ≤ k₁.val
      · have hjeq : j.val = k₁.val := by omega
        have h3 : ¬(j.val + 1 ≤ k₁.val) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, h3, ↓reduceDIte]
        have hidx1 : (⟨j.val, by omega⟩ : Fin (c.len + 1)) = k₁ := Fin.ext hjeq
        have hidx2 : (⟨j.val + (k₂.val - k₁.val), by omega⟩ : Fin (c.len + 1)) = k₂ :=
          Fin.ext (by dsimp; omega)
        have hidx3 : (⟨j.val + 1 + (k₂.val - k₁.val), by omega⟩ : Fin (c.len + 1)) =
            (⟨k₂.val, by omega⟩ : Fin c.len).succ := Fin.ext (by simp; omega)
        rw [hidx1, heq, hidx2, hidx3]
        exact c.pos_link ⟨k₂.val, by omega⟩
      · have h3 : ¬(j.val + 1 ≤ k₁.val) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, h3, ↓reduceDIte]
        have hlink := c.pos_link ⟨j.val + (k₂.val - k₁.val), by omega⟩
        have hsucc : (⟨j.val + (k₂.val - k₁.val), by omega⟩ : Fin c.len).succ =
            ⟨j.val + 1 + (k₂.val - k₁.val), by omega⟩ := Fin.ext (by simp; omega)
        rw [hsucc] at hlink
        exact hlink

private def RelayChain.truncateAtZero' {n : ℕ} {r : Fin n → Robot} {s : Schedule r}
    (c : RelayChain s) (k₀ : Fin (c.len + 1)) (t₀ : ℝ)
    (ht0 : 0 ≤ t₀) (hle : t₀ ≤ c.tEnd k₀) (h0 : s.traj (c.rob k₀) t₀ = 0) : RelayChain s where
  len := c.len - k₀.val
  rob j := c.rob ⟨k₀.val + j.val, by omega⟩
  tStart j := if j.val = 0 then t₀ else c.tStart ⟨k₀.val + j.val, by omega⟩
  tEnd j := c.tEnd ⟨k₀.val + j.val, by omega⟩
  start_nonneg := by simp [ht0]
  start_at_zero := by simpa using h0
  leg_le j := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; exact hle
    · simp only [hj, ↓reduceIte]; exact c.leg_le _
  time_link j := by
    have hlink := c.time_link ⟨k₀.val + j.val, by omega⟩
    have hsucc : (⟨k₀.val + j.val, by omega⟩ : Fin c.len).succ =
        ⟨k₀.val + (j.val + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [hsucc] at hlink
    simpa [Fin.val_castSucc, Fin.val_succ] using hlink
  pos_link j := by
    have hlink := c.pos_link ⟨k₀.val + j.val, by omega⟩
    have hsucc : (⟨k₀.val + j.val, by omega⟩ : Fin c.len).succ =
        ⟨k₀.val + (j.val + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [hsucc] at hlink
    simpa [Fin.val_castSucc, Fin.val_succ] using hlink

/-- Every delivered message admits a minimal-length `RelayChain` whose robots are pairwise
distinct and whose legs `k ≥ 1` never revisit `0` (hence start strictly on the delivery side). -/
theorem exists_minimal_relayChain {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    (hd : Delivered s 1 T) :
    ∃ c : RelayChain s,
      s.traj c.lastRobot c.endTime = 1 ∧ c.endTime = T ∧
      Function.Injective c.rob ∧
      (∀ k : Fin (c.len + 1), 0 < k.val →
        ∀ t ∈ Set.Icc (0 : ℝ) (c.tEnd k), s.traj (c.rob k) t ≠ 0) ∧
      (∀ k : Fin (c.len + 1), 0 < s.traj (c.rob k) (c.tEnd k)) ∧
      (∀ k : Fin (c.len + 1), 0 < k.val → 0 < (r (c.rob k)).pos) := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ c : RelayChain s, c.len = m ∧ s.traj c.lastRobot c.endTime = 1 ∧ c.endTime = T
  have hex : ∃ m, P m := by
    rcases delivered_iff.mp hd with ⟨i, hm, hx⟩
    rcases (hasMessage_iff_exists_relayChain).mp hm with ⟨c, rfl, rfl⟩
    exact ⟨c.len, c, rfl, hx, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨c, hclen, hcpos, hcend⟩ := Nat.find_spec hex
  have hmin : ∀ c' : RelayChain s, s.traj c'.lastRobot c'.endTime = 1 → c'.endTime = T →
      c.len ≤ c'.len := fun c' hp he ↦ by
    rw [hclen]; exact Nat.find_min' hex ⟨c', rfl, hp, he⟩
  have hinj : Function.Injective c.rob := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltv : k₁.val < k₂.val := hlt
      let c' := c.splice hlt heq
      have hlast : c'.lastRobot = c.lastRobot := by
        simp only [RelayChain.lastRobot_eq_rob_last, c', RelayChain.splice, Fin.val_last]
        by_cases h : c.len - (k₂.val - k₁.val) ≤ k₁.val
        · have hk2 : k₂.val = c.len := by omega
          have heq' : (⟨c.len - (k₂.val - k₁.val), by omega⟩ : Fin (c.len + 1)) = k₁ :=
            Fin.ext (by dsimp; omega)
          simp only [h, ↓reduceDIte, heq', heq]
          congr 1; exact Fin.ext (by simp [hk2])
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
      have hend : c'.endTime = c.endTime := by
        simp only [RelayChain.endTime_eq_tEnd_last, c', RelayChain.splice, Fin.val_last]
        have hnot : ¬(c.len - (k₂.val - k₁.val) < k₁.val) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
      have hle := hmin c' (by rw [hlast, hend]; exact hcpos) (hend.trans hcend)
      have : c'.len < c.len := by dsimp [c', RelayChain.splice]; omega
      omega
    · have hgtv : k₂.val < k₁.val := hgt
      let c' := c.splice hgt heq.symm
      have hlast : c'.lastRobot = c.lastRobot := by
        simp only [RelayChain.lastRobot_eq_rob_last, c', RelayChain.splice, Fin.val_last]
        by_cases h : c.len - (k₁.val - k₂.val) ≤ k₂.val
        · have hk1 : k₁.val = c.len := by omega
          have heq' : (⟨c.len - (k₁.val - k₂.val), by omega⟩ : Fin (c.len + 1)) = k₂ :=
            Fin.ext (by dsimp; omega)
          simp only [h, ↓reduceDIte, heq', ← heq]
          congr 1; exact Fin.ext (by simp [hk1])
        · simp only [h, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
      have hend : c'.endTime = c.endTime := by
        simp only [RelayChain.endTime_eq_tEnd_last, c', RelayChain.splice, Fin.val_last]
        have hnot : ¬(c.len - (k₁.val - k₂.val) < k₂.val) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
      have hle := hmin c' (by rw [hlast, hend]; exact hcpos) (hend.trans hcend)
      have : c'.len < c.len := by dsimp [c', RelayChain.splice]; omega
      omega
  have hnozero : ∀ k : Fin (c.len + 1), 0 < k.val →
      ∀ t ∈ Set.Icc (0 : ℝ) (c.tEnd k), s.traj (c.rob k) t ≠ 0 := by
    intro k hk t ht h0
    let c' := c.truncateAtZero' k t ht.1 ht.2 h0
    have hlast : c'.lastRobot = c.lastRobot := by
      simp only [RelayChain.lastRobot_eq_rob_last, c', RelayChain.truncateAtZero', Fin.val_last]
      congr 1; exact Fin.ext (by simp; omega)
    have hend : c'.endTime = c.endTime := by
      simp only [RelayChain.endTime_eq_tEnd_last, c', RelayChain.truncateAtZero', Fin.val_last]
      congr 1; exact Fin.ext (by simp; omega)
    have hle := hmin c' (by rw [hlast, hend]; exact hcpos) (hend.trans hcend)
    have : c'.len < c.len := by dsimp [c', RelayChain.truncateAtZero']; omega
    omega
  have hend_pos : ∀ k : Fin (c.len + 1), 0 < s.traj (c.rob k) (c.tEnd k) := by
    intro k
    induction hrev : c.len - k.val generalizing k with
    | zero =>
      have hlast : k = Fin.last c.len := Fin.ext (by simp; omega)
      subst hlast
      have h1 : s.traj (c.rob (Fin.last c.len)) (c.tEnd (Fin.last c.len)) = 1 := hcpos
      linarith
    | succ d ih =>
      have hlt : k.val < c.len := by omega
      let k' : Fin c.len := ⟨k.val, hlt⟩
      have hnext := ih k'.succ (by simp [k']; omega)
      by_contra hle
      have hle0 : s.traj (c.rob k'.succ) (c.tStart k'.succ) ≤ 0 := by
        rw [← c.pos_link k']
        exact not_lt.mp hle
      have h0mem : (0 : ℝ) ∈ Set.Icc (s.traj (c.rob k'.succ) (c.tStart k'.succ))
          (s.traj (c.rob k'.succ) (c.tEnd k'.succ)) := ⟨hle0, hnext.le⟩
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
        intermediate_value_Icc (c.leg_le k'.succ) (s.continuous_traj _).continuousOn h0mem
      exact hnozero k'.succ (by simp [k']) t₀
        ⟨le_trans (c.tStart_nonneg k'.succ) ht₀_mem.1, ht₀_mem.2⟩ ht₀_eq
  have hinit_pos : ∀ k : Fin (c.len + 1), 0 < k.val → 0 < (r (c.rob k)).pos := by
    intro k hk
    by_contra hle
    have hle0 : s.traj (c.rob k) 0 ≤ 0 := by rw [s.init]; exact not_lt.mp hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (s.traj (c.rob k) 0) (s.traj (c.rob k) (c.tEnd k)) :=
      ⟨hle0, (hend_pos k).le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      intermediate_value_Icc (c.tEnd_nonneg k) (s.continuous_traj _).continuousOn h0mem
    exact hnozero k hk t₀ ht₀_mem ht₀_eq
  exact ⟨c, hcpos, hcend, hinj, hnozero, hend_pos, hinit_pos⟩

/-! ### Lemma 3.2 (`lemma:hb_upper`, `main.tex:481`): `CR ≤ 3 / 2` for `n = 2` -/

private theorem hbOnlineTime_le_solo {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (i : Fin n) :
    hbOnlineTime r hn ≤ (|(r i).pos| + 1) / (r i).speed := by
  by_cases hpos : 0 ≤ (r i).pos
  · have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr hpos
    have hR : 0 < (rightIdxList r).length := List.length_pos_of_mem hmem
    obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
    have hle_R : hbOnlineTime r hn ≤ ponyTime (hbRightRobots r) hR := by
      unfold hbOnlineTime
      simp only [hR, ↓reduceDIte]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    rw [thm_pony_online (hbRightRobots r) hR (hbRightRobots_nonneg r)] at hle_R
    obtain ⟨s0, hd0⟩ := exists_solo_delivery (hbRightRobots r) k 1
    have hopt := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd0.nonneg_time, hd0⟩)
    have heq : hbRightRobots r k = r i := by simp only [hbRightRobots, subRobots, hkeq]
    rw [heq, abs_one] at hopt
    exact le_trans hle_R hopt
  · have hmem : i ∈ leftIdxList r := (mem_leftIdxList_iff r i).mpr (not_le.mp hpos)
    have hL : 0 < (leftIdxList r).length := List.length_pos_of_mem hmem
    obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
    have hle_L : hbOnlineTime r hn ≤ ponyTime (hbLeftRobotsRefl r) hL := by
      unfold hbOnlineTime
      by_cases hR : 0 < (rightIdxList r).length
      · simp only [hR, hL, ↓reduceDIte]; exact min_le_right _ _
      · simp only [hR, ↓reduceDIte]; exact le_rfl
    rw [thm_pony_online (hbLeftRobotsRefl r) hL (hbLeftRobotsRefl_nonneg r)] at hle_L
    obtain ⟨s0, hd0⟩ := exists_solo_delivery (hbLeftRobotsRefl r) k 1
    have hopt := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd0.nonneg_time, hd0⟩)
    have heq : hbLeftRobotsRefl r k = (r i).reflect := by
      simp only [hbLeftRobotsRefl, subRobots, hkeq, reflectRobots_apply]
    rw [heq, Robot.reflect_pos, abs_neg, Robot.reflect_speed, abs_one] at hopt
    exact le_trans hle_L hopt

private theorem hb_two_algebra {a b m k T' : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hk : 1 < k)
    (hT1 : k * (a + m) + (1 - m) ≤ T') (hT2 : b + 1 - 2 * m ≤ T') :
    min (k * (a + 1)) (b + 1) ≤ (3 / 2) * T' := by
  by_contra hlt
  push Not at hlt
  have h1 : (3 / 2) * T' < k * (a + 1) := (lt_min_iff.mp hlt).1
  have h2 : (3 / 2) * T' < b + 1 := (lt_min_iff.mp hlt).2
  have hb_lt_6m : b + 1 < 6 * m := by linarith
  have hk_mul : 3 * (1 - m) < k * (2 - 3 * m) := by nlinarith
  have hden_pos : 0 < 2 - 3 * m := by nlinarith
  have hkey : 3 * (1 - m) < (b + 1) * (2 - 3 * m) := by
    have hstep1 : 3 * (k * m + (1 - m)) < 2 * (b + 1) := by nlinarith
    have hstep2 : 3 * (k * (2 - 3 * m) * m + (1 - m) * (2 - 3 * m)) <
        2 * (b + 1) * (2 - 3 * m) := by nlinarith
    have hid : 3 * (3 * (1 - m) * m + (1 - m) * (2 - 3 * m)) = 6 * (1 - m) := by ring
    nlinarith
  by_cases hm3 : 1 / 3 ≤ m
  · nlinarith
  · have hpoly : 3 * (1 - m) - 6 * m * (2 - 3 * m) = 3 * (1 - 3 * m) * (1 - 2 * m) := by ring
    nlinarith

/-- **Lemma 3.2 (`lemma:hb_upper`, `main.tex:481`)**: For `n = 2` robots on `[-1, 1]`,
Algorithm 3 achieves competitive ratio at most `3 / 2`. -/
theorem lemma_hb_upper (r : Fin 2 → Robot) (hi : OnSymmInterval r) :
    hbOnlineTime r (by omega) ≤ (3 / 2 : ℝ) * optHalfBroadcast r := by
  -- Same-side cases achieve competitive ratio 1!
  by_cases hallR : ∀ i : Fin 2, 0 ≤ (r i).pos
  · have hL0 : (leftIdxList r).length = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro i hm; exact not_lt.mpr (hallR i) ((mem_leftIdxList_iff r i).mp hm)
    have hR2 : (rightIdxList r).length = 2 := by
      have h1 : rightIdxList r = List.finRange 2 := by
        classical
        simp [rightIdxList, hallR]
      simp [h1]
    have hRpos : 0 < (rightIdxList r).length := by omega
    have hLnot : ¬(0 < (leftIdxList r).length) := by omega
    have htime : hbOnlineTime r (by omega) = ponyTime (hbRightRobots r) hRpos := by
      simp [hbOnlineTime, hRpos, hLnot]
    rw [htime, thm_pony_online (hbRightRobots r) hRpos (hbRightRobots_nonneg r),
      optHalfBroadcast_eq_optPonyExpress_of_nonneg r (by omega) hallR]
    have hopt_eq : optPonyExpress (hbRightRobots r) = optPonyExpress r := by
      have hlist : rightIdxList r = List.finRange 2 := by
        classical
        simp [rightIdxList, hallR]
      have hsub : ∀ s : Schedule r, ∃ s' : Schedule (hbRightRobots r),
          ∀ k t, s'.traj k t = s.traj ((rightIdxList r).get k) t := fun s ↦
        ⟨{ traj := fun k t ↦ s.traj ((rightIdxList r).get k) t
           init := fun k ↦ s.init _
           speed_bound := fun k ↦ s.speed_bound _ }, fun _ _ ↦ rfl⟩
      apply le_antisymm
      · apply le_optPonyExpress (by omega)
        intro s T hs
        obtain ⟨s', htr⟩ := hsub s
        rcases solvesPonyExpress_iff.mp hs with ⟨hT, hd⟩
        rcases delivered_iff.mp hd with ⟨i, hm, hx⟩
        have hmem : i ∈ rightIdxList r := (mem_rightIdxList_iff r i).mpr (hallR i)
        obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp hmem
        have hlift : ∀ j t, HasMessage s j t →
            ∀ k', (rightIdxList r).get k' = j → HasMessage s' k' t := by
          intro j t hmj
          induction hmj with
          | source j t ht h0 =>
            intro k' hk'; exact .source k' t ht (by rw [htr, hk', h0])
          | wait j hle _ ih => intro k' hk'; exact .wait k' hle (ih k' hk')
          | @relay j₁ j₂ t _ hmeet ih =>
            intro k' hk'
            obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.mp ((mem_rightIdxList_iff r j₁).mpr (hallR j₁))
            exact .relay (ih k₁ hk₁) (by rw [htr, htr, hk₁, hk', hmeet])
        exact optPonyExpress_le (solvesPonyExpress_iff.mpr
          ⟨hT, delivered_iff.mpr ⟨k, hlift i T hm k hkeq, by rw [htr, hkeq, hx]⟩⟩)
      · apply le_optPonyExpress hRpos
        intro s' T hs'
        rcases solvesPonyExpress_iff.mp hs' with ⟨hT, hd'⟩
        rcases delivered_iff.mp hd' with ⟨k, hm', hx'⟩
        let s : Schedule r := {
          traj := fun i t ↦ s'.traj (Classical.choose (List.mem_iff_get.mp
            ((mem_rightIdxList_iff r i).mpr (hallR i)))) t
          init := fun i ↦ by
            have hspec := Classical.choose_spec (List.mem_iff_get.mp
              ((mem_rightIdxList_iff r i).mpr (hallR i)))
            have h0 := s'.init (Classical.choose (List.mem_iff_get.mp
              ((mem_rightIdxList_iff r i).mpr (hallR i))))
            simp only [hbRightRobots, subRobots] at h0; rw [hspec] at h0; exact h0
          speed_bound := fun i ↦ by
            have hspec := Classical.choose_spec (List.mem_iff_get.mp
              ((mem_rightIdxList_iff r i).mpr (hallR i)))
            have h0 := s'.speed_bound (Classical.choose (List.mem_iff_get.mp
              ((mem_rightIdxList_iff r i).mpr (hallR i))))
            simp only [hbRightRobots, subRobots] at h0; rw [hspec] at h0; exact h0 }
        have htr : ∀ j t, s.traj ((rightIdxList r).get j) t = s'.traj j t := fun j t ↦ by
          dsimp [s]
          have hspec := Classical.choose_spec (List.mem_iff_get.mp
            ((mem_rightIdxList_iff r ((rightIdxList r).get j)).mpr (hallR _)))
          rw [List.nodup_iff_injective_get.mp (rightIdxList_nodup r) hspec]
        exact optPonyExpress_le (solvesPonyExpress_iff.mpr
          ⟨hT, delivered_iff.mpr ⟨(rightIdxList r).get k, embed_hasMessage_pos htr hm',
            by rw [htr, hx']⟩⟩)
    rw [hopt_eq]
    have hnn := optPonyExpress_nonneg r
    linarith
  · by_cases hallL : ∀ i : Fin 2, (r i).pos < 0
    · have hR0 : (rightIdxList r).length = 0 := by
        rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro i hm; exact not_lt.mpr ((mem_rightIdxList_iff r i).mp hm) (hallL i)
      have hRnot : ¬(0 < (rightIdxList r).length) := by omega
      have hLpos : 0 < (leftIdxList r).length := (left_or_right_pos r (by omega)).resolve_left hRnot
      have htime : hbOnlineTime r (by omega) = ponyTime (hbLeftRobotsRefl r) hLpos := by
        simp [hbOnlineTime, hRnot]
      have hrefl_nn : ∀ i : Fin 2, 0 ≤ (reflectRobots r i).pos := fun i ↦ by
        simp [reflectRobots_apply]; linarith [hallL i]
      rw [htime, thm_pony_online (hbLeftRobotsRefl r) hLpos (hbLeftRobotsRefl_nonneg r),
        ← optHalfBroadcast_reflect r,
        optHalfBroadcast_eq_optPonyExpress_of_nonneg (reflectRobots r) (by omega) hrefl_nn]
      have hopt_eq : optPonyExpress (hbLeftRobotsRefl r) = optPonyExpress (reflectRobots r) := by
        apply le_antisymm
        · apply le_optPonyExpress (by omega)
          intro s T hs
          let s' : Schedule (hbLeftRobotsRefl r) := {
            traj := fun k t ↦ s.traj ((leftIdxList r).get k) t
            init := fun k ↦ s.init _
            speed_bound := fun k ↦ s.speed_bound _ }
          rcases solvesPonyExpress_iff.mp hs with ⟨hT, hd⟩
          rcases delivered_iff.mp hd with ⟨i, hm, hx⟩
          obtain ⟨k, hkeq⟩ := List.mem_iff_get.mp ((mem_leftIdxList_iff r i).mpr (hallL i))
          have hlift : ∀ j t, HasMessage s j t →
              ∀ k', (leftIdxList r).get k' = j → HasMessage s' k' t := by
            intro j t hmj
            induction hmj with
            | source j t ht h0 =>
              intro k' hk'
              exact .source k' t ht (by change s.traj ((leftIdxList r).get k') t = 0; rw [hk', h0])
            | wait j hle _ ih => intro k' hk'; exact .wait k' hle (ih k' hk')
            | @relay j₁ j₂ t _ hmeet ih =>
              intro k' hk'
              obtain ⟨k₁, hk₁⟩ := List.mem_iff_get.mp ((mem_leftIdxList_iff r j₁).mpr (hallL j₁))
              exact .relay (ih k₁ hk₁)
                (by change s.traj ((leftIdxList r).get k₁) t = s.traj ((leftIdxList r).get k') t
                    rw [hk₁, hk', hmeet])
          exact optPonyExpress_le (solvesPonyExpress_iff.mpr
            ⟨hT, delivered_iff.mpr ⟨k, hlift i T hm k hkeq,
              by change s.traj ((leftIdxList r).get k) T = 1; rw [hkeq, hx]⟩⟩)
        · apply le_optPonyExpress hLpos
          intro s' T hs'
          rcases solvesPonyExpress_iff.mp hs' with ⟨hT, hd'⟩
          rcases delivered_iff.mp hd' with ⟨k, hm', hx'⟩
          let s : Schedule (reflectRobots r) := {
            traj := fun i t ↦ s'.traj (Classical.choose (List.mem_iff_get.mp
              ((mem_leftIdxList_iff r i).mpr (hallL i)))) t
            init := fun i ↦ by
              have hspec := Classical.choose_spec (List.mem_iff_get.mp
                ((mem_leftIdxList_iff r i).mpr (hallL i)))
              have h0 := s'.init (Classical.choose (List.mem_iff_get.mp
                ((mem_leftIdxList_iff r i).mpr (hallL i))))
              simp only [hbLeftRobotsRefl, subRobots] at h0; rw [hspec] at h0; exact h0
            speed_bound := fun i ↦ by
              have hspec := Classical.choose_spec (List.mem_iff_get.mp
                ((mem_leftIdxList_iff r i).mpr (hallL i)))
              have h0 := s'.speed_bound (Classical.choose (List.mem_iff_get.mp
                ((mem_leftIdxList_iff r i).mpr (hallL i))))
              simp only [hbLeftRobotsRefl, subRobots] at h0; rw [hspec] at h0; exact h0 }
          have htr : ∀ j t, s.traj ((leftIdxList r).get j) t = s'.traj j t := fun j t ↦ by
            dsimp [s]
            have hspec := Classical.choose_spec (List.mem_iff_get.mp
              ((mem_leftIdxList_iff r ((leftIdxList r).get j)).mpr (hallL _)))
            rw [List.nodup_iff_injective_get.mp (leftIdxList_nodup r) hspec]
          exact optPonyExpress_le (solvesPonyExpress_iff.mpr
            ⟨hT, delivered_iff.mpr ⟨(leftIdxList r).get k, embed_hasMessage_pos htr hm',
              by rw [htr, hx']⟩⟩)
      rw [hopt_eq]
      have hnn := optPonyExpress_nonneg (reflectRobots r)
      linarith
    · -- Opposite sides! Use `hbOnlineTime_le_solo` for both robots!
      have halg_le : hbOnlineTime r (by omega) ≤
          min ((|(r 0).pos| + 1) / (r 0).speed) ((|(r 1).pos| + 1) / (r 1).speed) :=
        le_min (hbOnlineTime_le_solo r (by omega) 0) (hbOnlineTime_le_solo r (by omega) 1)
      have hmain : ∀ (r' : Fin 2 → Robot), OnSymmInterval r' →
          (∀ s : Schedule r', ∀ T : ℝ, Delivered s 1 T →
            min ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed) ≤
              (3 / 2 : ℝ) * T) := by
        intro r' hi' s T hd1
        obtain ⟨c, hcpos, hcend, hinj, _, _, _⟩ := exists_minimal_relayChain hd1
        have hclen_le : c.len ≤ 1 := by
          have hcard := Fintype.card_le_of_injective c.rob hinj
          simp only [Fintype.card_fin] at hcard; omega
        have hT_nn : 0 ≤ T := hd1.nonneg_time
        have hsolo_le : ∀ i : Fin 2,
            min ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed) ≤
              (|(r' i).pos| + 1) / (r' i).speed := fun i ↦ by
          fin_cases i
          · exact min_le_left _ _
          · exact min_le_right _ _
        by_cases h0 : c.len = 0
        · let i := c.rob ⟨0, by omega⟩
          have hv := (r' i).speed_pos
          have ht0 : |(r' i).pos| / (r' i).speed ≤ c.tStart ⟨0, by omega⟩ := by
            rw [div_le_iff₀ hv]
            have h := s.abs_sub_init_le i c.start_nonneg
            have hidx : (0 : Fin (c.len + 1)) = ⟨0, by omega⟩ := rfl
            rw [hidx] at h
            have hz : s.traj i (c.tStart ⟨0, by omega⟩) = 0 := c.start_at_zero
            rw [hz, zero_sub, abs_neg] at h
            linarith
          have ht1 : 1 / (r' i).speed ≤ c.tEnd ⟨0, by omega⟩ - c.tStart ⟨0, by omega⟩ := by
            rw [div_le_iff₀ hv]
            have h := s.sub_le_mul i (c.leg_le ⟨0, by omega⟩)
            have hz : s.traj i (c.tStart ⟨0, by omega⟩) = 0 := c.start_at_zero
            have hlast : (⟨0, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len :=
              Fin.ext (by simp [h0])
            have h1 : s.traj i (c.tEnd ⟨0, by omega⟩) = 1 := by
              simpa [i, hlast, RelayChain.lastRobot_eq_rob_last,
                RelayChain.endTime_eq_tEnd_last] using hcpos
            rw [hz, h1, sub_zero] at h
            linarith
          have hlast : (⟨0, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len :=
            Fin.ext (by simp [h0])
          have hTeq : c.tEnd ⟨0, by omega⟩ = T := by
            simpa [hlast, RelayChain.endTime_eq_tEnd_last] using hcend
          have hTge : (|(r' i).pos| + 1) / (r' i).speed ≤ T := by
            rw [add_div]; linarith
          have hle := le_trans (hsolo_le i) hTge
          linarith
        · have hclen1 : c.len = 1 := by omega
          let j := c.rob ⟨0, by omega⟩
          let i := c.rob ⟨1, by omega⟩
          have hji : j ≠ i := fun h ↦ by
            have := hinj h; simp only [Fin.mk.injEq] at this; omega
          have hmin_ji :
              min ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed) =
              min ((|(r' j).pos| + 1) / (r' j).speed) ((|(r' i).pos| + 1) / (r' i).speed) := by
            have hgen : ∀ a b : Fin 2, a ≠ b →
                min ((|(r' 0).pos| + 1) / (r' 0).speed) ((|(r' 1).pos| + 1) / (r' 1).speed) =
                min ((|(r' a).pos| + 1) / (r' a).speed) ((|(r' b).pos| + 1) / (r' b).speed) := by
              intro a b hab
              fin_cases a <;> fin_cases b
              · exact False.elim (hab rfl)
              · rfl
              · exact min_comm _ _
              · exact False.elim (hab rfl)
            exact hgen j i hji
          rw [hmin_ji]
          set t0 := c.tStart ⟨0, by omega⟩
          set tm := c.tEnd ⟨0, by omega⟩
          set m := s.traj j tm
          have htm_eq : c.tStart ⟨1, by omega⟩ = tm := by
            have hlink := c.time_link ⟨0, by omega⟩
            exact hlink.symm
          have hm_eq : s.traj i tm = m := by
            have h := c.pos_link ⟨0, by omega⟩
            have hidx : (⟨0, by omega⟩ : Fin c.len).succ = ⟨1, by omega⟩ := rfl
            rw [hidx, htm_eq] at h
            exact h.symm
          have hlast : (⟨1, by omega⟩ : Fin (c.len + 1)) = Fin.last c.len :=
            Fin.ext (by simp [hclen1])
          have hTeq : c.tEnd ⟨1, by omega⟩ = T := by
            simpa [hlast, RelayChain.endTime_eq_tEnd_last] using hcend
          have h1eq : s.traj i T = 1 := by
            rw [← hTeq]
            simpa [i, hlast, RelayChain.lastRobot_eq_rob_last,
              RelayChain.endTime_eq_tEnd_last] using hcpos
          have ht0_nn : 0 ≤ t0 := c.start_nonneg
          have ht0_tm : t0 ≤ tm := c.leg_le ⟨0, by omega⟩
          have htm_T : tm ≤ T := by
            rw [← htm_eq, ← hTeq]; exact c.leg_le ⟨1, by omega⟩
          have hvj := (r' j).speed_pos
          have hvi := (r' i).speed_pos
          have hleg0a : |(r' j).pos| ≤ (r' j).speed * t0 := by
            have h := s.abs_sub_init_le j ht0_nn
            have hz : s.traj j t0 = 0 := c.start_at_zero
            rw [hz, zero_sub, abs_neg] at h; exact h
          have hleg0b : |m| ≤ (r' j).speed * (tm - t0) := by
            have h := s.abs_sub_le j tm t0
            have hz : s.traj j t0 = 0 := c.start_at_zero
            rw [hz, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht0_tm)] at h; exact h
          have hleg1a : |m - (r' i).pos| ≤ (r' i).speed * tm := by
            have h := s.abs_sub_init_le i (le_trans ht0_nn ht0_tm)
            rw [hm_eq] at h; exact h
          have hleg1b : |1 - m| ≤ (r' i).speed * (T - tm) := by
            have h := s.abs_sub_le i T tm
            rw [h1eq, hm_eq, abs_of_nonneg (sub_nonneg.mpr htm_T)] at h; exact h
          by_cases hv_le : (r' i).speed ≤ (r' j).speed
          · have htri : (1 : ℝ) ≤ |m| + |1 - m| := by
              calc (1 : ℝ) = |m + (1 - m)| := by norm_num
                _ ≤ |m| + |1 - m| := abs_add_le _ _
            have hTge : (|(r' j).pos| + 1) / (r' j).speed ≤ T := by
              rw [div_le_iff₀ hvj]; nlinarith
            exact le_trans (min_le_left _ _) (by linarith)
          · have hv_lt : (r' j).speed < (r' i).speed := not_le.mp hv_le
            by_cases hm0 : m ≤ 0
            · by_cases hpi : 0 ≤ (r' i).pos
              · have h1 : (r' i).pos + 1 ≤ |m - (r' i).pos| + |1 - m| := by
                  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
                have hTge : (|(r' i).pos| + 1) / (r' i).speed ≤ T := by
                  rw [abs_of_nonneg hpi, div_le_iff₀ hvi]; nlinarith
                exact le_trans (min_le_right _ _) (by linarith)
              · have h1 : |(r' i).pos| + 1 ≤ |m - (r' i).pos| + |1 - m| := by
                  rw [abs_of_neg (not_le.mp hpi)]
                  calc -(r' i).pos + 1 = |(1 - m) + (m - (r' i).pos)| := by
                        rw [show (1 - m) + (m - (r' i).pos) = 1 - (r' i).pos by ring,
                          abs_of_nonneg (by linarith)]
                        ring
                    _ ≤ |1 - m| + |m - (r' i).pos| := abs_add_le _ _
                    _ = |m - (r' i).pos| + |1 - m| := add_comm _ _
                have hTge : (|(r' i).pos| + 1) / (r' i).speed ≤ T := by
                  rw [div_le_iff₀ hvi]; nlinarith
                exact le_trans (min_le_right _ _) (by linarith)
            · have hm_pos : 0 < m := not_le.mp hm0
              by_cases hm1 : 1 ≤ m
              · have hTge : (|(r' j).pos| + 1) / (r' j).speed ≤ T := by
                  rw [div_le_iff₀ hvj]
                  have habsm : m ≤ |m| := le_abs_self m
                  nlinarith
                exact le_trans (min_le_left _ _) (by linarith)
              · have hm_lt1 : m < 1 := not_le.mp hm1
                by_cases hpi : (r' i).pos < 0
                · have h1 : |(r' i).pos| + 1 ≤ |m - (r' i).pos| + |1 - m| := by
                    rw [abs_of_neg hpi, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
                    linarith
                  have hTge : (|(r' i).pos| + 1) / (r' i).speed ≤ T := by
                    rw [div_le_iff₀ hvi]; nlinarith
                  exact le_trans (min_le_right _ _) (by linarith)
                · have hpi_nn : 0 ≤ (r' i).pos := not_lt.mp hpi
                  set k := (r' i).speed / (r' j).speed
                  have hk1 : 1 < k := (one_lt_div hvj).mpr hv_lt
                  have hT1 : k * (|(r' j).pos| + m) + (1 - m) ≤ (r' i).speed * T := by
                    have hmul : (r' j).speed * tm ≥ |(r' j).pos| + m := by
                      rw [abs_of_pos hm_pos] at hleg0b; linarith
                    have h1 : k * (|(r' j).pos| + m) ≤ (r' i).speed * tm := by
                      have : k * ((r' j).speed * tm) = (r' i).speed * tm := by
                        simp only [k]; field_simp [hvj.ne']
                      have hk_nn : 0 ≤ k := div_nonneg hvi.le hvj.le
                      nlinarith
                    rw [abs_of_pos (by linarith)] at hleg1b
                    linarith
                  have hT2 : (r' i).pos + 1 - 2 * m ≤ (r' i).speed * T := by
                    have h1 : (r' i).pos - m ≤ |m - (r' i).pos| := by
                      rw [abs_sub_comm]; exact le_abs_self _
                    rw [abs_of_pos (by linarith)] at hleg1b
                    linarith
                  have halg := hb_two_algebra (abs_nonneg _)
                    hpi_nn (hi'.le_one i) hm_pos hm_lt1 hk1 hT1 hT2
                  have heq_min : (r' i).speed *
                      min ((|(r' j).pos| + 1) / (r' j).speed)
                          ((|(r' i).pos| + 1) / (r' i).speed) =
                      min (k * (|(r' j).pos| + 1)) ((r' i).pos + 1) := by
                    rw [mul_min_of_nonneg _ _ hvi.le, abs_of_nonneg hpi_nn]
                    congr 1
                    · simp only [k]; field_simp [hvj.ne']
                    · field_simp [hvi.ne']
                  have hfin : (r' i).speed *
                      min ((|(r' j).pos| + 1) / (r' j).speed)
                          ((|(r' i).pos| + 1) / (r' i).speed) ≤
                      (r' i).speed * ((3 / 2 : ℝ) * T) := by
                    rw [heq_min]; linarith
                  exact le_of_mul_le_mul_left hfin hvi
      have hbound : (2 / 3 : ℝ) * hbOnlineTime r (by omega) ≤ optHalfBroadcast r := by
        apply le_optHalfBroadcast (by omega)
        intro s T hs
        rcases (solvesHalfBroadcast_iff.mp hs).2 with h1 | hm1
        · have h := hmain r hi s T h1
          linarith
        · have h := hmain (reflectRobots r) hi.reflect s.reflect T (by simpa using hm1.reflect)
          simp only [reflectRobots_apply, Robot.reflect_pos, abs_neg, Robot.reflect_speed] at h
          linarith
      linarith

/-! ### Case 2 Refutation of `thm:hb_online` (`main.tex:580`) -/

/-- Explicit 3-robot counterexample refuting Theorem 3.3 (`thm:hb_online`, `main.tex:580`):
`r₀ = (-1/100, 1)`, `r₁ = (19/25, 3/2)`, `r₂ = (1, 2)`. All standing hypotheses hold (`n = 3`,
positions distinct in `[-1, 1]`, strictly positive distinct speeds). -/
noncomputable def hbCounterexample : Fin 3 → Robot :=
  ![⟨-1 / 100, 1, by norm_num⟩, ⟨19 / 25, 3 / 2, by norm_num⟩, ⟨1, 2, by norm_num⟩]

/-- Concrete verification of `hbCounterexample`: standing hypotheses hold, Algorithm 3 takes
time `1`, an explicit offline schedule delivers to `+1` in time `582 / 875`, and the competitive
ratio exceeds `3 / 2` (`875 / 582 > 3 / 2`). -/
theorem hbCounterexample_spec :
    OnSymmInterval hbCounterexample ∧
    DistinctPos hbCounterexample ∧
    hbOnlineTime hbCounterexample (by omega) = 1 ∧
    optHalfBroadcast hbCounterexample ≤ 582 / 875 ∧
    (3 / 2 : ℝ) * optHalfBroadcast hbCounterexample < hbOnlineTime hbCounterexample (by omega) := by
  have hi : OnSymmInterval hbCounterexample := by
    rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [hbCounterexample]
  have hd : DistinctPos hbCounterexample := by
    rw [distinctPos_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; norm_num [hbCounterexample] at hij)
  -- Step 1: Compute `hbOnlineTime hbCounterexample = 1`.
  have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
  have hR_eq : rightIdxList hbCounterexample = [1, 2] := by
    classical
    simp only [rightIdxList, hfin3, List.filter_cons, List.filter_nil]
    have h0 : ¬(0 ≤ (hbCounterexample 0).pos) := by norm_num [hbCounterexample]
    have h1 : 0 ≤ (hbCounterexample 1).pos := by norm_num [hbCounterexample]
    have h2 : 0 ≤ (hbCounterexample 2).pos := by norm_num [hbCounterexample]
    simp [h0, h1, h2]
  have hL_eq : leftIdxList hbCounterexample = [0] := by
    classical
    simp only [leftIdxList, hfin3, List.filter_cons, List.filter_nil]
    have h0 : (hbCounterexample 0).pos < 0 := by norm_num [hbCounterexample]
    have h1 : ¬((hbCounterexample 1).pos < 0) := by norm_num [hbCounterexample]
    have h2 : ¬((hbCounterexample 2).pos < 0) := by norm_num [hbCounterexample]
    simp [h0, h1, h2]
  have hR_len : (rightIdxList hbCounterexample).length = 2 := by rw [hR_eq]; rfl
  have hL_len : (leftIdxList hbCounterexample).length = 1 := by rw [hL_eq]; rfl
  have hR_pos : 0 < (rightIdxList hbCounterexample).length := by omega
  have hL_pos : 0 < (leftIdxList hbCounterexample).length := by omega
  have hR0 : hbRightRobots hbCounterexample ⟨0, by omega⟩ = ⟨19 / 25, 3 / 2, by norm_num⟩ := by
    simp only [hbRightRobots, subRobots, List.get_eq_getElem, hR_eq]
    rfl
  have hR1 : hbRightRobots hbCounterexample ⟨1, by omega⟩ = ⟨1, 2, by norm_num⟩ := by
    simp only [hbRightRobots, subRobots, List.get_eq_getElem, hR_eq]
    rfl
  have hL0 : hbLeftRobotsRefl hbCounterexample ⟨0, by omega⟩ = ⟨1 / 100, 1, by norm_num⟩ := by
    ext
    · simp only [hbLeftRobotsRefl, subRobots, reflectRobots_apply, Robot.reflect_pos,
        List.get_eq_getElem, hL_eq]
      norm_num [hbCounterexample]
    · simp only [hbLeftRobotsRefl, subRobots, reflectRobots_apply, Robot.reflect_speed,
        List.get_eq_getElem, hL_eq]
      norm_num [hbCounterexample]
  have htimeR : ponyTime (hbRightRobots hbCounterexample) hR_pos = 1 := by
    rw [thm_pony_online (hbRightRobots hbCounterexample) hR_pos
      (hbRightRobots_nonneg hbCounterexample)]
    apply le_antisymm
    · obtain ⟨s0, hd0⟩ := exists_solo_delivery (hbRightRobots hbCounterexample)
        ⟨1, by omega⟩ 1
      have hle := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd0.nonneg_time, hd0⟩)
      rw [hR1] at hle
      norm_num at hle
      exact hle
    · apply le_optPonyExpress hR_pos
      intro s T hs
      have hbound : ∀ k t, HasMessage s k t → s.traj k t ≤ 2 * t - 1 := by
        intro k t hm
        induction hm with
        | source k t ht h0 =>
          have hinit := s.init_sub_le_traj k ht
          rw [h0] at hinit
          have hchk : 1 / 2 ≤ t := by
            have hk_lt : k.val < 2 := by have := k.isLt; omega
            have hk_cases : k.val = 0 ∨ k.val = 1 := by omega
            rcases hk_cases with h0' | h1'
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext h0'
              rw [hk_eq, hR0] at hinit; dsimp at hinit; linarith
            · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext h1'
              rw [hk_eq, hR1] at hinit; dsimp at hinit; linarith
          linarith
        | wait k hle _ ih =>
          have hsub := s.sub_le_mul k hle
          have hsp : (hbRightRobots hbCounterexample k).speed ≤ 2 := by
            have hk_lt : k.val < 2 := by have := k.isLt; omega
            have hk_cases : k.val = 0 ∨ k.val = 1 := by omega
            rcases hk_cases with h0' | h1'
            · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext h0'
              rw [hk_eq, hR0]; norm_num
            · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext h1'
              rw [hk_eq, hR1]
          nlinarith
        | relay _ hmeet ih => rwa [← hmeet]
      rcases delivered_iff.mp (solvesPonyExpress_iff.mp hs).2 with ⟨k, hm, hx⟩
      have hb := hbound k T hm
      rw [hx] at hb
      linarith
  have htimeL : ponyTime (hbLeftRobotsRefl hbCounterexample) hL_pos = 101 / 100 := by
    rw [thm_pony_online (hbLeftRobotsRefl hbCounterexample) hL_pos
      (hbLeftRobotsRefl_nonneg hbCounterexample)]
    apply le_antisymm
    · obtain ⟨s0, hd0⟩ := exists_solo_delivery (hbLeftRobotsRefl hbCounterexample)
        ⟨0, by omega⟩ 1
      have hle := optPonyExpress_le (solvesPonyExpress_iff.mpr ⟨hd0.nonneg_time, hd0⟩)
      rw [hL0] at hle; norm_num at hle; exact hle
    · apply le_optPonyExpress hL_pos
      intro s T hs
      have hbound : ∀ k t, HasMessage s k t → s.traj k t ≤ t - 1 / 100 := by
        intro k t hm
        induction hm with
        | source k t ht h0 =>
          have hinit := s.init_sub_le_traj k ht
          rw [h0] at hinit
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
          rw [hk0, hL0] at hinit; dsimp at hinit; linarith
        | wait k hle _ ih =>
          have hsub := s.sub_le_mul k hle
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
          rw [hk0] at hsub ih ⊢
          rw [hL0] at hsub; dsimp at hsub; linarith
        | relay _ hmeet ih => rwa [← hmeet]
      rcases delivered_iff.mp (solvesPonyExpress_iff.mp hs).2 with ⟨k, hm, hx⟩
      have hb := hbound k T hm; rw [hx] at hb; linarith
  have hAlg : hbOnlineTime hbCounterexample (by omega) = 1 := by
    unfold hbOnlineTime
    simp only [hR_pos, hL_pos, ↓reduceDIte, htimeR, htimeL]
    norm_num
  -- Step 2: Explicit 3-robot offline schedule delivering to `+1` at `582 / 875`.
  let f0 : ℝ → ℝ := fun t ↦ if t ≤ 0 then -1 / 100 else -1 / 100 + t
  let f1 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 19 / 25
    else if t ≤ 77 / 250 then 19 / 25 - (3 / 2) * t
    else 149 / 500 + (3 / 2) * (t - 77 / 250)
  let f2 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 1
    else if t ≤ 291 / 875 then 1 - 2 * t
    else 293 / 875 + 2 * (t - 291 / 875)
  have hf0 : LipschitzWith (hbCounterexample 0).nnSpeed f0 := by
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _)
    · have hl : LipschitzWith (hbCounterexample 0).nnSpeed (fun t : ℝ ↦ 1 * t + (-1 / 100)) :=
        lipschitzWith_affine (by simp [hbCounterexample])
      convert hl using 1; ext t; ring
    · norm_num
  have hf1 : LipschitzWith (hbCounterexample 1).nnSpeed f1 := by
    have hr : LipschitzWith (hbCounterexample 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ 77 / 250 then 19 / 25 - (3 / 2) * t
                     else 149 / 500 + (3 / 2) * (t - 77 / 250)) := by
      apply lipschitzWith_ite_le (77 / 250)
      · have hl : LipschitzWith (hbCounterexample 1).nnSpeed
            (fun t : ℝ ↦ (-(3 / 2)) * t + 19 / 25) :=
          lipschitzWith_affine (by simp [hbCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · have hl : LipschitzWith (hbCounterexample 1).nnSpeed
            (fun t : ℝ ↦ (3 / 2) * t + (149 / 500 - (3 / 2) * (77 / 250))) :=
          lipschitzWith_affine (by simp [hbCounterexample]; norm_num)
        convert hl using 1; ext t; ring
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) hr
    norm_num
  have hf2 : LipschitzWith (hbCounterexample 2).nnSpeed f2 := by
    have hr : LipschitzWith (hbCounterexample 2).nnSpeed
        (fun t : ℝ ↦ if t ≤ 291 / 875 then 1 - 2 * t else 293 / 875 + 2 * (t - 291 / 875)) := by
      apply lipschitzWith_ite_le (291 / 875)
      · have hl : LipschitzWith (hbCounterexample 2).nnSpeed (fun t : ℝ ↦ (-2) * t + 1) :=
          lipschitzWith_affine (by simp [hbCounterexample])
        convert hl using 1; ext t; ring
      · have hl : LipschitzWith (hbCounterexample 2).nnSpeed
            (fun t : ℝ ↦ 2 * t + (293 / 875 - 2 * (291 / 875))) :=
          lipschitzWith_affine (by simp [hbCounterexample])
        convert hl using 1; ext t; ring
      · norm_num
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) hr
    norm_num
  let s : Schedule hbCounterexample := {
    traj := fun i t ↦ match i with
      | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t | ⟨2, _⟩ => f2 t
    init := fun i ↦ by fin_cases i <;> simp [hbCounterexample, f0, f1, f2]
    speed_bound := fun i ↦ by
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2 }
  have hm0 : HasMessage s 0 (77 / 250) :=
    .wait 0 (by norm_num) (.source 0 (1 / 100) (by norm_num) (by simp [s, f0]; norm_num))
  have hmeet01 : s.traj 0 (77 / 250) = s.traj 1 (77 / 250) := by
    simp [s, f0, f1]; norm_num
  have hm1 : HasMessage s 1 (291 / 875) :=
    .wait 1 (by norm_num) (.relay hm0 hmeet01)
  have hmeet12 : s.traj 1 (291 / 875) = s.traj 2 (291 / 875) := by
    simp [s, f1, f2]; norm_num
  have hm2 : HasMessage s 2 (582 / 875) :=
    .wait 2 (by norm_num) (.relay hm1 hmeet12)
  have hopt_le : optHalfBroadcast hbCounterexample ≤ 582 / 875 :=
    optHalfBroadcast_le (solvesHalfBroadcast_iff.mpr
      ⟨by norm_num, Or.inl (delivered_iff.mpr ⟨2, hm2, by simp [s, f2]; norm_num⟩)⟩)
  exact ⟨hi, hd, hAlg, hopt_le, by linarith⟩

/-- **Refutation of Theorem 3.3 (`thm:hb_online`, `main.tex:580`)**: Algorithm 3 does *not*
achieve competitive ratio `≤ 3 / 2` for general `n` (even under all standing hypotheses
`0 < n`, `OnSymmInterval r`, `DistinctPos r`). -/
theorem thm_hb_online_refuted :
    ¬ (∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n),
      OnSymmInterval r → DistinctPos r →
      hbOnlineTime r hn ≤ (3 / 2 : ℝ) * optHalfBroadcast r) := by
  intro hall
  obtain ⟨hi, hd, _, _, hstrict⟩ := hbCounterexample_spec
  have h := hall 3 hbCounterexample (by omega) hi hd
  linarith

end Papers.arxiv_2105_03545
