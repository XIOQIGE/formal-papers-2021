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

public import Papers.arxiv_2105_03545.HalfBroadcast

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.1 (Part 1): Broadcast Helper Lemma and Online Lower Bound

This module formalizes the structural helper lemma (Lemma 4.1, `lemma:b_helper`, `main.tex:704`)
for arbitrary Broadcast schedules and the `9 / 5` online competitive-ratio lower bound
(Theorem 4.2, `thm:br_lower`, `main.tex:726`) for the Broadcast problem.

## Main definitions

- `OnlineBroadcastAlg.reflect`: spatial reflection symmetry on online Broadcast algorithms.

## Main results

- `lemma_b_helper_of_schedule`: every Broadcast schedule admits minimal delivery relay chains to
  `+1` and `-1` sharing at most one robot (`lemma:b_helper`).
- `thm_br_lower`: every deterministic face-to-face online Broadcast algorithm has competitive
  ratio at least `9 / 5` (`thm:br_lower`).
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Lemma 4.1 (`lemma:b_helper`, `main.tex:704`) -/

/-- **Lemma 4.1 (`lemma:b_helper`, `main.tex:704`, arbitrary-schedule form)**: For any schedule `s`
solving Broadcast by time `T`, there exist minimal injective `RelayChain`s `cPos` (delivering to
`+1` at some time `≤ T`) and `cNeg` (for `s.reflect`, delivering to `-1` at some time `≤ T`) such
that at most one robot participates in both chains. -/
theorem lemma_b_helper_of_schedule {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    (hs : SolvesBroadcast s T) :
    ∃ (cPos : RelayChain s) (cNeg : RelayChain s.reflect),
      s.traj cPos.lastRobot cPos.endTime = 1 ∧ cPos.endTime ≤ T ∧
      s.traj cNeg.lastRobot cNeg.endTime = -1 ∧ cNeg.endTime ≤ T ∧
      Function.Injective cPos.rob ∧ Function.Injective cNeg.rob ∧
      (∀ k : Fin (cPos.len + 1), 0 < k.val →
        ∀ t ∈ Set.Icc (0 : ℝ) (cPos.tEnd k), s.traj (cPos.rob k) t ≠ 0) ∧
      (∀ k : Fin (cNeg.len + 1), 0 < k.val →
        ∀ t ∈ Set.Icc (0 : ℝ) (cNeg.tEnd k), s.traj (cNeg.rob k) t ≠ 0) ∧
      (∀ k : Fin (cPos.len + 1), 0 < k.val → 0 < (r (cPos.rob k)).pos) ∧
      (∀ k : Fin (cNeg.len + 1), 0 < k.val → (r (cNeg.rob k)).pos < 0) ∧
      Set.Subsingleton {u : Fin n | (∃ k, cPos.rob k = u) ∧ (∃ j, cNeg.rob j = u)} := by
  rcases solvesBroadcast_iff.mp hs with ⟨_, ⟨T₁, hT1_le, hdPos⟩, ⟨T₂, hT2_le, hdNeg⟩⟩
  obtain ⟨cPos, hcPos_pos, hcPos_end, hinjPos, hnzPos, _, hinitPos⟩ :=
    exists_minimal_relayChain hdPos
  obtain ⟨cNeg, hcNeg_pos, hcNeg_end, hinjNeg, hnzNeg, _, hinitNeg⟩ :=
    exists_minimal_relayChain (by simpa using hdNeg.reflect)
  have hcNeg_pos' : s.traj cNeg.lastRobot cNeg.endTime = -1 := by
    simp only [Schedule.reflect_traj] at hcNeg_pos; linarith
  have hnzNeg' : ∀ k : Fin (cNeg.len + 1), 0 < k.val →
      ∀ t ∈ Set.Icc (0 : ℝ) (cNeg.tEnd k), s.traj (cNeg.rob k) t ≠ 0 := by
    intro k hk t ht h0
    exact hnzNeg k hk t ht (by simp [h0])
  have hinitNeg' : ∀ k : Fin (cNeg.len + 1), 0 < k.val → (r (cNeg.rob k)).pos < 0 := by
    intro k hk
    have h := hinitNeg k hk
    simp only [reflectRobots_apply, Robot.reflect_pos] at h; linarith
  refine ⟨cPos, cNeg, hcPos_pos, hcPos_end ▸ hT1_le, hcNeg_pos', hcNeg_end ▸ hT2_le,
    hinjPos, hinjNeg, hnzPos, hnzNeg', hinitPos, hinitNeg', ?_⟩
  intro u hu v hv
  rcases hu with ⟨⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩
  rcases hv with ⟨⟨k₂, hk₂⟩, ⟨j₂, hj₂⟩⟩
  have hnot_both : ∀ (k : Fin (cPos.len + 1)) (j : Fin (cNeg.len + 1)),
      cPos.rob k = cNeg.rob j → k.val = 0 ∨ j.val = 0 := by
    intro k j heq
    by_contra h
    push Not at h
    have h1 := hinitPos k (Nat.pos_of_ne_zero h.1)
    have h2 := hinitNeg' j (Nat.pos_of_ne_zero h.2)
    rw [heq] at h1; linarith
  have horder_pos : ∀ (k : Fin (cPos.len + 1)), 0 < k.val → cPos.rob k = cNeg.rob 0 →
      cPos.tStart 0 < cNeg.tStart 0 := by
    intro k hk heq
    have hlt : cPos.tEnd k < cNeg.tStart 0 := by
      by_contra hle
      have h0 : s.traj (cPos.rob k) (cNeg.tStart 0) = 0 := by
        rw [heq]
        have h := cNeg.start_at_zero
        simp only [Schedule.reflect_traj, neg_eq_zero] at h; exact h
      exact hnzPos k hk (cNeg.tStart 0) ⟨cNeg.start_nonneg, not_lt.mp hle⟩ h0
    exact lt_of_le_of_lt (le_trans (cPos.tStart_mono (Fin.zero_le k)) (cPos.leg_le k)) hlt
  have horder_neg : ∀ (j : Fin (cNeg.len + 1)), 0 < j.val → cNeg.rob j = cPos.rob 0 →
      cNeg.tStart 0 < cPos.tStart 0 := by
    intro j hj heq
    have hlt : cNeg.tEnd j < cPos.tStart 0 := by
      by_contra hle
      have h0 : s.traj (cNeg.rob j) (cPos.tStart 0) = 0 := by
        rw [heq]; exact cPos.start_at_zero
      exact hnzNeg' j hj (cPos.tStart 0) ⟨cPos.start_nonneg, not_lt.mp hle⟩ h0
    exact lt_of_le_of_lt (le_trans (cNeg.tStart_mono (Fin.zero_le j)) (cNeg.leg_le j)) hlt
  rcases hnot_both k₁ j₁ (hk₁.trans hj₁.symm) with hk10 | hj10
  · rcases hnot_both k₂ j₂ (hk₂.trans hj₂.symm) with hk20 | hj20
    · have hk12 : k₁ = k₂ := Fin.ext (hk10.trans hk20.symm)
      rw [← hk₁, ← hk₂, hk12]
    · by_cases hj1_pos : j₁.val = 0
      · have hj12 : j₁ = j₂ := Fin.ext (hj1_pos.trans hj20.symm)
        rw [← hj₁, ← hj₂, hj12]
      · by_cases hk2_pos : k₂.val = 0
        · have hk12 : k₁ = k₂ := Fin.ext (hk10.trans hk2_pos.symm)
          rw [← hk₁, ← hk₂, hk12]
        · have h1 := horder_neg j₁ (Nat.pos_of_ne_zero hj1_pos)
            (hj₁.trans (hk₁.symm.trans (by rw [show k₁ = 0 from Fin.ext hk10])))
          have h2 := horder_pos k₂ (Nat.pos_of_ne_zero hk2_pos)
            (hk₂.trans (hj₂.symm.trans (by rw [show j₂ = 0 from Fin.ext hj20])))
          linarith
  · rcases hnot_both k₂ j₂ (hk₂.trans hj₂.symm) with hk20 | hj20
    · by_cases hk1_pos : k₁.val = 0
      · have hk12 : k₁ = k₂ := Fin.ext (hk1_pos.trans hk20.symm)
        rw [← hk₁, ← hk₂, hk12]
      · by_cases hj2_pos : j₂.val = 0
        · have hj12 : j₁ = j₂ := Fin.ext (hj10.trans hj2_pos.symm)
          rw [← hj₁, ← hj₂, hj12]
        · have h1 := horder_pos k₁ (Nat.pos_of_ne_zero hk1_pos)
            (hk₁.trans (hj₁.symm.trans (by rw [show j₁ = 0 from Fin.ext hj10])))
          have h2 := horder_neg j₂ (Nat.pos_of_ne_zero hj2_pos)
            (hj₂.trans (hk₂.symm.trans (by rw [show k₂ = 0 from Fin.ext hk20])))
          linarith
    · have hj12 : j₁ = j₂ := Fin.ext (hj10.trans hj20.symm)
      rw [← hj₁, ← hj₂, hj12]

/-! ### Theorem 4.2 (`thm:br_lower`, `main.tex:726`): `CR ≥ 9 / 5` -/

/-- Spatial reflection of an online Broadcast algorithm: running `A` on reflected robots and
negating the resulting trajectories. -/
noncomputable def OnlineBroadcastAlg.reflect (A : OnlineBroadcastAlg) : OnlineBroadcastAlg where
  run r hn hi hd := (A.run (reflectRobots r) hn hi.reflect hd.reflect).unreflect
  time r hn hi hd := A.time (reflectRobots r) hn hi.reflect hd.reflect
  solo rb t := -(A.solo rb.reflect t)
  solo_init rb := by rw [A.solo_init rb.reflect, Robot.reflect_pos, neg_neg]
  solo_lip rb := by
    apply lipschitzWith_of_abs_sub_le
    intro t₁ t₂
    have h := (A.solo_lip rb.reflect).dist_le_mul t₁ t₂
    simp only [Real.dist_eq, Robot.coe_nnSpeed, Robot.reflect_speed] at h
    have heq : |-A.solo rb.reflect t₁ - -A.solo rb.reflect t₂| =
        |A.solo rb.reflect t₁ - A.solo rb.reflect t₂| := by rw [← abs_neg]; ring_nf
    rw [heq]; exact h
  solves r hn hi hd := (A.solves (reflectRobots r) hn hi.reflect hd.reflect).unreflect
  causal r hn hi hd i T hT hno t ht := by
    have hno' : ∀ j ≠ i, ∀ τ ∈ Set.Ico (0 : ℝ) T,
        (A.run (reflectRobots r) hn hi.reflect hd.reflect).traj j τ ≠
          A.solo (reflectRobots r i) τ := by
      intro j hj τ hτ heq
      apply hno j hj τ hτ
      rw [Schedule.unreflect_traj, heq]; rfl
    have hc := A.causal (reflectRobots r) hn hi.reflect hd.reflect i T hT hno' t ht
    rw [Schedule.unreflect_traj, hc]; rfl

/-- Offline upper bound for the 2-robot lower-bound family `![(0, 1), (1 - v, v)]`:
meeting at `m = (1 - v)/(1 + v)` yields Broadcast delivery time `(3 - v) / (1 + v)`. -/
private theorem br_lower_two_opt {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    optBroadcast (![⟨0, 1, by norm_num⟩, ⟨1 - v, v, hv0⟩] : Fin 2 → Robot) ≤
      (3 - v) / (1 + v) := by
  let r : Fin 2 → Robot := ![⟨0, 1, by norm_num⟩, ⟨1 - v, v, hv0⟩]
  set m : ℝ := (1 - v) / (1 + v)
  set T : ℝ := (3 - v) / (1 + v)
  have h1v : 0 < 1 + v := by linarith
  have hm_nn : 0 ≤ m := div_nonneg (by linarith) h1v.le
  have hm_le_T : m ≤ T := div_le_div_of_nonneg_right (by linarith) h1v.le
  have hT_nn : 0 ≤ T := le_trans hm_nn hm_le_T
  let f0 : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ m then t else m - (t - m)
  let f1 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 1 - v
    else if t ≤ m then (1 - v) - v * t
    else m + v * (t - m)
  have hf0 : LipschitzWith (r 0).nnSpeed f0 := by
    have h1 : LipschitzWith (r 0).nnSpeed (fun t : ℝ ↦ if t ≤ m then t else m - (t - m)) := by
      apply lipschitzWith_ite_le m
      · have hl : LipschitzWith (r 0).nnSpeed (fun t : ℝ ↦ 1 * t + 0) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · have hl : LipschitzWith (r 0).nnSpeed (fun t : ℝ ↦ (-1) * t + 2 * m) :=
          lipschitzWith_affine (by simp [r])
        convert hl using 1; ext t; ring
      · ring
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real 0) h1
    simp [hm_nn]
  have hf1 : LipschitzWith (r 1).nnSpeed f1 := by
    have h1 : LipschitzWith (r 1).nnSpeed
        (fun t : ℝ ↦ if t ≤ m then (1 - v) - v * t else m + v * (t - m)) := by
      apply lipschitzWith_ite_le m
      · have hl : LipschitzWith (r 1).nnSpeed (fun t : ℝ ↦ (-v) * t + (1 - v)) :=
          lipschitzWith_affine (by simp [r, abs_of_pos hv0])
        convert hl using 1; ext t; ring
      · have hl : LipschitzWith (r 1).nnSpeed (fun t : ℝ ↦ v * t + (m - v * m)) :=
          lipschitzWith_affine (by simp [r, abs_of_pos hv0])
        convert hl using 1; ext t; ring
      · simp only [m]; field_simp [h1v.ne']; ring
    apply lipschitzWith_ite_le 0 (lipschitzWith_const_real _) h1
    simp [hm_nn]
  let s : Schedule r := {
    traj := fun i t ↦ match i with | ⟨0, _⟩ => f0 t | ⟨1, _⟩ => f1 t
    init := fun i ↦ by fin_cases i <;> simp [r, f0, f1]
    speed_bound := fun i ↦ match i with | ⟨0, _⟩ => hf0 | ⟨1, _⟩ => hf1 }
  have hm0_m : HasMessage s 0 m :=
    .wait 0 hm_nn (.source 0 0 le_rfl (by simp [s, f0]))
  have hmeet : s.traj 0 m = s.traj 1 m := by
    change f0 m = f1 m
    by_cases hm0 : m ≤ 0
    · have hmeq : m = 0 := le_antisymm hm0 hm_nn
      have hv_eq : v = 1 := by
        have := (div_eq_zero_iff.mp hmeq).resolve_right h1v.ne'; linarith
      simp [f0, f1, hmeq, hv_eq]
    · simp only [f0, f1, hm0, le_rfl, ↓reduceIte, m]
      field_simp [h1v.ne']; ring
  have hm0_T : HasMessage s 0 T := .wait 0 hm_le_T hm0_m
  have hm1_T : HasMessage s 1 T := .wait 1 hm_le_T (.relay hm0_m hmeet)
  have hT_pos : 0 < T := div_pos (by linarith) h1v
  have hm_lt_T : m < T := div_lt_div_of_pos_right (by linarith) h1v
  have h0_neg1 : s.traj 0 T = -1 := by
    change f0 T = -1
    simp only [f0, not_le.mpr hT_pos, not_le.mpr hm_lt_T, ↓reduceIte, m, T]
    field_simp [h1v.ne']; ring
  have h1_pos1 : s.traj 1 T = 1 := by
    change f1 T = 1
    simp only [f1, not_le.mpr hT_pos, not_le.mpr hm_lt_T, ↓reduceIte, m, T]
    field_simp [h1v.ne']; ring
  exact optBroadcast_le (solvesBroadcast_iff.mpr
    ⟨hT_nn, ⟨T, le_rfl, delivered_iff.mpr ⟨1, hm1_T, h1_pos1⟩⟩,
      ⟨T, le_rfl, delivered_iff.mpr ⟨0, hm0_T, h0_neg1⟩⟩⟩)

/-- Right adversary lower bound: if `r₀ = (0, 1)` follows `x` on `[0, t₁]` hitting `-1` at `t₁`
without touching `1` or `1 - v(t + 1)` on `[0, t₁]`, then any Broadcast schedule on
`![(0, 1), (1 - v, v)]` takes time at least `min (t₁ + 2) (2 / v - 1)`. -/
private theorem br_lower_right_adv_time {v t₁ T : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (_ht1 : 1 ≤ t₁) {r : Fin 2 → Robot}
    (_hr0p : (r 0).pos = 0) (hr0s : (r 0).speed = 1)
    (hr1p : (r 1).pos = 1 - v) (hr1s : (r 1).speed = v)
    (s : Schedule r) (hs : SolvesBroadcast s T)
    (hx_end : s.traj 0 t₁ = -1)
    (hx_lt1 : ∀ t ∈ Set.Ico (0 : ℝ) t₁, s.traj 0 t < 1)
    (hsep : ∀ t ∈ Set.Icc (0 : ℝ) t₁, s.traj 0 t < 1 - v * (t + 1)) :
    min (t₁ + 2) (2 / v - 1) ≤ T := by
  have h1_inv : ∀ i t, HasMessage s i t → i = 1 →
      s.traj 1 t ≤ v * t - (1 - v) ∨ s.traj 1 t ≤ t - t₁ - 1 := by
    intro i t hm
    induction hm with
    | source i t ht h0 =>
      rintro rfl
      have hlb := s.init_sub_le_traj 1 ht
      rw [h0, hr1p, hr1s] at hlb
      exact Or.inl (by linarith)
    | @wait i t_a t_b hle _ ih =>
      rintro rfl
      have hsub := s.sub_le_mul 1 hle
      rw [hr1s] at hsub
      rcases ih rfl with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by nlinarith)
    | @relay i j t hm hmeet ih =>
      rintro rfl
      by_cases hi : i = 1
      · exact ih hi
      · have hi0 : i = 0 := by fin_cases i <;> simp_all
        subst hi0
        have ht_gt : t₁ < t := by
          by_contra hle
          have h1 := hsep t ⟨hm.nonneg_time, not_lt.mp hle⟩
          have h2 := s.init_sub_le_traj 1 hm.nonneg_time
          rw [hr1p, hr1s] at h2
          linarith
        have hsub := s.sub_le_mul 0 ht_gt.le
        rw [hr0s, hx_end] at hsub
        exact Or.inr (by linarith)
  rcases solvesBroadcast_iff.mp hs with ⟨_, ⟨T₁, hT1_le, hd1⟩, _⟩
  rcases delivered_iff.mp hd1 with ⟨i, hm, hpos⟩
  have hT1_nn : 0 ≤ T₁ := hm.nonneg_time
  fin_cases i
  · change s.traj 0 T₁ = 1 at hpos
    have hT1_ge : t₁ ≤ T₁ := by
      by_contra hlt
      have := hx_lt1 T₁ ⟨hT1_nn, not_le.mp hlt⟩
      linarith
    have hsub := s.sub_le_mul 0 hT1_ge
    rw [hr0s, hpos, hx_end] at hsub
    exact le_trans (min_le_left _ _) (by linarith)
  · change s.traj 1 T₁ = 1 at hpos
    change HasMessage s 1 T₁ at hm
    rcases h1_inv 1 T₁ hm rfl with h1 | h2
    · rw [hpos] at h1
      have hge : 2 / v - 1 ≤ T₁ := by
        have h2v : (2 - v) / v ≤ T₁ := (div_le_iff₀ hv0).mpr (by linarith)
        have heq : (2 - v) / v = 2 / v - 1 := by field_simp [hv0.ne']
        linarith
      exact le_trans (min_le_right _ _) (le_trans hge hT1_le)
    · rw [hpos] at h2
      exact le_trans (min_le_left _ _) (by linarith)

/-- Left adversary lower bound (Case 3b): if `r₀ = (0, 1)` follows `x` on `[0, t_c]` with
`t_c > 4 / 3`, `x(t_c) = (t_c - 1) / 2`, `|x(t)| < 1` on `[0, t_c]`, and `x(t) > (t - 1) / 2` on
`[0, t_c)`, then any Broadcast schedule on `![(0, 1), (-1/2, 1/2)]` takes time at least `3`. -/
private theorem br_lower_left_adv_time {tc T : ℝ} (htc : 4 / 3 < tc)
    {r : Fin 2 → Robot}
    (_hr0p : (r 0).pos = 0) (hr0s : (r 0).speed = 1)
    (hr1p : (r 1).pos = -(1 / 2)) (hr1s : (r 1).speed = 1 / 2)
    (s : Schedule r) (hs : SolvesBroadcast s T)
    (hxc : s.traj 0 tc = (tc - 1) / 2)
    (hx_lt1 : ∀ t ∈ Set.Icc (0 : ℝ) tc, |s.traj 0 t| < 1)
    (hsep : ∀ t ∈ Set.Ico (0 : ℝ) tc, (t - 1) / 2 < s.traj 0 t) :
    3 ≤ T := by
  rcases solvesBroadcast_iff.mp hs with ⟨_, ⟨T₁, hT1_le, hdPos⟩, ⟨T₂, hT2_le, hdNeg⟩⟩
  rcases delivered_iff.mp hdPos with ⟨iP, hmP, hxP⟩
  have hT1_nn : 0 ≤ T₁ := hmP.nonneg_time
  have hT2_nn : 0 ≤ T₂ := hdNeg.nonneg_time
  fin_cases iP
  · change s.traj 0 T₁ = 1 at hxP
    have hT1_gt_tc : tc < T₁ := by
      by_contra hle
      have := (abs_lt.mp (hx_lt1 T₁ ⟨hT1_nn, not_lt.mp hle⟩)).2
      linarith
    obtain ⟨cN, hcN_pos, hcN_end, hinjN, _, _, _⟩ :=
      exists_minimal_relayChain (by simpa using hdNeg.reflect)
    have hclen_le : cN.len ≤ 1 := by
      have hcard := Fintype.card_le_of_injective cN.rob hinjN
      simp only [Fintype.card_fin] at hcard; omega
    have hlast_eq : s.traj cN.lastRobot T₂ = -1 := by
      rw [← hcN_end]; simp only [Schedule.reflect_traj] at hcN_pos; linarith
    by_cases hlast0 : cN.lastRobot = 0
    · -- Robot `0` visits both `+1` (at `T₁ > tc`) and `-1` (at `T₂ > tc`).
      rw [hlast0] at hlast_eq
      have hT2_gt_tc : tc < T₂ := by
        by_contra hle
        have := (abs_lt.mp (hx_lt1 T₂ ⟨hT2_nn, not_lt.mp hle⟩)).1
        linarith
      rcases le_total T₁ T₂ with h12 | h21
      · have h1 := s.sub_le_mul 0 hT1_gt_tc.le; rw [hr0s, hxP, hxc] at h1
        have h2 := s.sub_le_mul' 0 h12; rw [hr0s, hxP, hlast_eq] at h2
        linarith
      · have h1 := s.sub_le_mul' 0 hT2_gt_tc.le; rw [hr0s, hxc, hlast_eq] at h1
        have h2 := s.sub_le_mul 0 h21; rw [hr0s, hxP, hlast_eq] at h2
        linarith
    · have hlast1 : cN.lastRobot = 1 := by
        generalize cN.lastRobot = x at hlast0 ⊢
        fin_cases x <;> simp_all
      by_cases hlen0 : cN.len = 0
      · have h0last : (0 : Fin (cN.len + 1)) = Fin.last cN.len := Fin.ext (by simp [hlen0])
        have hrob0 : cN.rob 0 = 1 := by
          simpa [RelayChain.lastRobot_eq_rob_last, ← h0last] using hlast1
        have h0_pos : s.traj 1 (cN.tStart 0) = 0 := by
          have h := cN.start_at_zero
          simp only [Schedule.reflect_traj, neg_eq_zero, hrob0] at h
          exact h
        have ht0_ge : 1 ≤ cN.tStart 0 := by
          have h := s.traj_le_init_add 1 cN.start_nonneg
          rw [h0_pos, hr1p, hr1s] at h; linarith
        have hleg : cN.tStart 0 ≤ T₂ := by
          rw [← hcN_end, RelayChain.endTime_eq_tEnd_last, ← h0last]; exact cN.leg_le 0
        have hsub := s.sub_le_mul' 1 hleg
        rw [hlast1] at hlast_eq
        rw [h0_pos, hlast_eq, hr1s] at hsub
        linarith
      · have hlen1 : cN.len = 1 := by omega
        have hrob_ne : cN.rob 0 ≠ cN.rob ⟨1, by omega⟩ := fun h ↦ by
          have := hinjN h; simp only [Fin.ext_iff, Fin.val_zero] at this; omega
        have hlast_idx : (⟨1, by omega⟩ : Fin (cN.len + 1)) = Fin.last cN.len :=
          Fin.ext (by simp [hlen1])
        have hrob1 : cN.rob ⟨1, by omega⟩ = 1 := by
          simpa [RelayChain.lastRobot_eq_rob_last, ← hlast_idx] using hlast1
        have hrob0 : cN.rob 0 = 0 := by
          by_contra hne
          have h1 : cN.rob 0 = 1 := by
            generalize cN.rob 0 = x at hne ⊢
            fin_cases x <;> simp_all
          exact hrob_ne (h1.trans hrob1.symm)
        set tm := cN.tEnd 0
        have htm_link : cN.tStart ⟨1, by omega⟩ = tm := (cN.time_link ⟨0, by omega⟩).symm
        have hmeet : s.traj 0 tm = s.traj 1 tm := by
          have hp := cN.pos_link ⟨0, by omega⟩
          have hi1 : (⟨0, by omega⟩ : Fin cN.len).castSucc = 0 := rfl
          have hi2 : (⟨0, by omega⟩ : Fin cN.len).succ = ⟨1, by omega⟩ := rfl
          rw [hi1, hi2, hrob0, hrob1, htm_link] at hp
          simp only [Schedule.reflect_traj, neg_inj] at hp
          exact hp
        have htm_nn : 0 ≤ tm := cN.tEnd_nonneg 0
        have htm_ge_tc : tc ≤ tm := by
          by_contra hlt
          have hsep' := hsep tm ⟨htm_nn, not_le.mp hlt⟩
          have h1 := s.traj_le_init_add 1 htm_nn
          rw [hr1p, hr1s] at h1
          linarith
        have htm_le_T2 : tm ≤ T₂ := by
          rw [← hcN_end, RelayChain.endTime_eq_tEnd_last, ← hlast_idx, ← htm_link]
          exact cN.leg_le ⟨1, by omega⟩
        set m := s.traj 0 tm
        rw [hlast1] at hlast_eq
        have h1_left : m - (-1) ≤ (1 / 2) * (T₂ - tm) := by
          have h := s.sub_le_mul' 1 htm_le_T2
          rw [hr1s, ← hmeet, hlast_eq] at h
          exact h
        rcases le_total T₁ tm with h1m | hm1
        · have h0_back : 1 - m ≤ tm - T₁ := by
            have h := s.sub_le_mul' 0 h1m; rw [hr0s, hxP] at h; linarith
          linarith
        · have h0_left : s.traj 0 tc - m ≤ tm - tc := by
            have h := s.sub_le_mul' 0 htm_ge_tc; rw [hr0s] at h; linarith
          have h0_right : 1 - m ≤ T₁ - tm := by
            have h := s.sub_le_mul 0 hm1; rw [hr0s, hxP] at h; linarith
          linarith
  · change s.traj 1 T₁ = 1 at hxP
    have h := s.traj_le_init_add 1 hT1_nn
    rw [hxP, hr1p, hr1s] at h
    linarith

/-- Case 3 (`vp < 1 / 7`) helper for `br_lower_of_hit_neg`. -/
private theorem br_lower_case3 (A : OnlineBroadcastAlg) (c : ℝ)
    (hc : ∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
      (hd : DistinctPos r), A.time r hn hi hd ≤ c * optBroadcast r)
    {t₁ tStar vp : ℝ} (ht1_ge : 1 ≤ t₁) (htStar_mem : tStar ∈ Set.Icc (0 : ℝ) t₁)
    (h1_eq : A.solo ⟨0, 1, by norm_num⟩ t₁ = -1)
    (hlt1 : ∀ t ∈ Set.Ico (0 : ℝ) t₁, |A.solo ⟨0, 1, by norm_num⟩ t| < 1)
    (hvp_pos : 0 < vp) (hvp_lt : vp < 1 / 7)
    (hxStar_eq : A.solo ⟨0, 1, by norm_num⟩ tStar = 1 - vp * (tStar + 1))
    (htStar_ge : (1 - vp) / (1 + vp) ≤ tStar)
    (hlimit : vp ≤ 1 / 2 →
      (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ min (t₁ + 2) (2 / vp - 1) → (9 / 5 : ℝ) ≤ c)
    (h2v_bound : vp ≤ 1 / 2 → (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ 2 / vp - 1) :
    (9 / 5 : ℝ) ≤ c := by
  let r0 : Robot := ⟨0, 1, by norm_num⟩
  set x : ℝ → ℝ := A.solo r0
  have hx0 : x 0 = 0 := A.solo_init r0
  have hxlip : ∀ a b : ℝ, |x a - x b| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq, r0, x] using (A.solo_lip r0).dist_le_mul a b
  have hxcont : Continuous x := (A.solo_lip r0).continuous
  have hvp_half : vp ≤ 1 / 2 := by linarith
  let Sc : Set ℝ := Set.Icc 0 t₁ ∩ {t : ℝ | x t ≤ (t - 1) / 2}
  have hlin_cont : Continuous (fun t : ℝ ↦ (t - 1) / 2) :=
    (continuous_id.sub continuous_const).div_const 2
  have hSc_closed : IsClosed Sc := isClosed_Icc.inter (isClosed_le hxcont hlin_cont)
  have hSc_ne : Sc.Nonempty :=
    ⟨t₁, ⟨by linarith, le_rfl⟩, by change x t₁ ≤ (t₁ - 1) / 2; rw [h1_eq]; linarith⟩
  have hSc_bdd : BddBelow Sc := ⟨0, fun t ht ↦ ht.1.1⟩
  set tc : ℝ := sInf Sc
  have htc_mem : tc ∈ Sc := hSc_closed.csInf_mem hSc_ne hSc_bdd
  have htc_ge_13 : 1 / 3 ≤ tc := by
    have hlip0 : -tc ≤ x tc := by
      have h := hxlip tc 0
      rw [hx0, sub_zero, sub_zero, abs_of_nonneg htc_mem.1.1] at h
      linarith [(abs_le.mp h).1]
    have hle : x tc ≤ (tc - 1) / 2 := htc_mem.2
    linarith
  have hsep_c : ∀ t ∈ Set.Ico (0 : ℝ) tc, (t - 1) / 2 < x t := by
    intro t ht
    by_contra hle
    have hmem : t ∈ Sc := ⟨⟨ht.1, le_trans ht.2.le htc_mem.1.2⟩, not_lt.mp hle⟩
    have := csInf_le hSc_bdd hmem
    linarith [ht.2]
  have hxc_eq : x tc = (tc - 1) / 2 := by
    apply le_antisymm htc_mem.2
    by_contra hlt
    have hopen : IsOpen {t : ℝ | x t < (t - 1) / 2} := isOpen_lt hxcont hlin_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen tc (not_le.mp hlt)
    set t' : ℝ := tc - min (ε / 2) (tc / 2)
    have ht'_lt : t' < tc := by
      have : 0 < min (ε / 2) (tc / 2) := lt_min (by linarith) (by linarith)
      simp only [t']; linarith
    have ht'_nn : 0 ≤ t' := by
      have : min (ε / 2) (tc / 2) ≤ tc / 2 := min_le_right _ _
      simp only [t']; linarith
    have hdist : dist t' tc < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (ε / 2) (tc / 2) ≤ ε / 2 := min_le_left _ _
      simp only [t']; linarith
    have h1 : x t' < (t' - 1) / 2 := hball hdist
    have h2 := hsep_c t' ⟨ht'_nn, ht'_lt⟩
    linarith
  by_cases htc_lt : tc < tStar
  · apply hlimit hvp_half
    apply le_min _ (h2v_bound hvp_half)
    have hlip_up : x tStar - x tc ≤ tStar - tc := by
      have h := hxlip tStar tc
      rw [abs_of_nonneg (sub_nonneg.mpr htc_lt.le)] at h
      exact le_trans (le_abs_self _) h
    have hlip_dn : x tStar - (-1) ≤ t₁ - tStar := by
      have h := hxlip tStar t₁
      rw [h1_eq, abs_sub_comm tStar t₁, abs_of_nonneg (sub_nonneg.mpr htStar_mem.2)] at h
      exact le_trans (le_abs_self _) h
    have h1vp : 0 < 1 + vp := by linarith
    rw [mul_div_assoc', div_le_iff₀ h1vp]
    have hts : (5 / 3 : ℝ) - vp ≤ (1 + vp) * tStar := by
      have : x tStar = 1 - vp * (tStar + 1) := hxStar_eq
      linarith
    have ht1' : 2 - vp + (1 - vp) * tStar ≤ t₁ := by
      have : x tStar = 1 - vp * (tStar + 1) := hxStar_eq
      linarith
    have hmul : (1 + vp) * (2 - vp) + (1 - vp) * ((1 + vp) * tStar) ≤ (1 + vp) * t₁ := by
      have h1 := mul_le_mul_of_nonneg_left ht1' h1vp.le
      linarith
    have hstep : (1 - vp) * (5 / 3 - vp) ≤ (1 - vp) * ((1 + vp) * tStar) :=
      mul_le_mul_of_nonneg_left hts (by linarith)
    have hquad : (0 : ℝ) ≤ (1 - vp) * (5 / 3 - vp) + (1 + vp) * (2 - vp) -
        ((11 / 3 : ℝ) - (5 / 3) * vp) := by
      have : (1 - vp) * (5 / 3 - vp) + (1 + vp) * (2 - vp) -
          ((11 / 3 : ℝ) - (5 / 3) * vp) = 0 := by ring
      linarith
    linarith
  · have htc_ge_star : tStar ≤ tc := not_lt.mp htc_lt
    have hlip_c : x tStar - x tc ≤ tc - tStar := by
      have h := hxlip tStar tc
      rw [abs_sub_comm tStar tc, abs_of_nonneg (sub_nonneg.mpr htc_ge_star)] at h
      exact le_trans (le_abs_self _) h
    have htc_gt : 4 / 3 < tc := by
      have h1vp : 0 < 1 + vp := by linarith
      have h1 : (1 + vp) * tStar ≥ 1 - vp := by
        rwa [div_le_iff₀ h1vp, mul_comm] at htStar_ge
      have h2 : (3 / 2 : ℝ) * tc ≥ (3 / 2 : ℝ) - vp * (tStar + 1) + tStar := by
        have : x tStar = 1 - vp * (tStar + 1) := hxStar_eq
        linarith
      nlinarith [h1, h2]
    have htc_lt_t1 : tc < t₁ := by
      by_contra hge
      have heq : tc = t₁ := le_antisymm htc_mem.1.2 (not_lt.mp hge)
      rw [heq, h1_eq] at hxc_eq
      linarith
    let r : Fin 2 → Robot := ![r0, ⟨-(1 / 2), 1 / 2, by norm_num⟩]
    have hi : OnSymmInterval r := by
      rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r, r0]
    have hd : DistinctPos r := by
      rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; norm_num [r, r0] at hij)
    set s := A.run r (by omega) hi hd
    have hno : ∀ j ≠ (0 : Fin 2), ∀ t ∈ Set.Ico (0 : ℝ) tc, s.traj j t ≠ x t := by
      intro j hj t ht
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have h1 : s.traj 1 t ≤ (t - 1) / 2 := by
        have htr := s.traj_le_init_add 1 ht.1
        change s.traj 1 t ≤ -(1 / 2) + (1 / 2) * t at htr
        linarith
      have h2 := hsep_c t ht
      linarith
    have hcausal := A.causal r (by omega) hi hd 0 tc htc_mem.1.1 hno
    have hge3 : 3 ≤ A.time r (by omega) hi hd :=
      br_lower_left_adv_time htc_gt rfl rfl rfl rfl s (A.solves r (by omega) hi hd)
        (by rw [hcausal tc ⟨htc_mem.1.1, le_rfl⟩]; exact hxc_eq)
        (fun t ht ↦ by
          rw [hcausal t ht]
          exact hlt1 t ⟨ht.1, lt_of_le_of_lt ht.2 htc_lt_t1⟩)
        (fun t ht ↦ by rw [hcausal t ⟨ht.1, ht.2.le⟩]; exact hsep_c t ht)
    have hopt : optBroadcast r ≤ 5 / 3 := by
      have hrefl : reflectRobots r = ![⟨0, 1, by norm_num⟩, ⟨1 - 1 / 2, 1 / 2, by norm_num⟩] := by
        funext i; fin_cases i <;> ext <;> norm_num [r, r0, reflectRobots_apply]
      rw [← optBroadcast_reflect, hrefl]
      exact le_trans (br_lower_two_opt (v := 1 / 2) (by norm_num) (by norm_num)) (by norm_num)
    have hc_le := hc 2 r (by omega) hi hd
    have hopt_pos : 0 < optBroadcast r :=
      lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r (by omega)))
        (inv_maxSpeed_le_optBroadcast r (by omega))
    have hc_nn : 0 ≤ c := by
      by_contra hcn
      have : c * optBroadcast r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hcn).le hopt_pos.le
      linarith
    have : c * optBroadcast r ≤ c * (5 / 3) := mul_le_mul_of_nonneg_left hopt hc_nn
    linarith

/-- Core of `thm_br_lower` assuming `A.solo r₀` first hits `±1` at `t₁ ∈ [1, 6]` with
`A.solo r₀ t₁ = -1`. -/
private theorem br_lower_of_hit_neg (A : OnlineBroadcastAlg) (c : ℝ)
    (hc : ∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
      (hd : DistinctPos r), A.time r hn hi hd ≤ c * optBroadcast r)
    {t₁ : ℝ} (ht1_ge : 1 ≤ t₁)
    (h1_eq : A.solo ⟨0, 1, by norm_num⟩ t₁ = -1)
    (hlt1 : ∀ t ∈ Set.Ico (0 : ℝ) t₁, |A.solo ⟨0, 1, by norm_num⟩ t| < 1) :
    (9 / 5 : ℝ) ≤ c := by
  let r0 : Robot := ⟨0, 1, by norm_num⟩
  set x : ℝ → ℝ := A.solo r0
  have hx0 : x 0 = 0 := A.solo_init r0
  have hxlip : ∀ a b : ℝ, |x a - x b| ≤ |a - b| := fun a b ↦ by
    simpa [Real.dist_eq, r0, x] using (A.solo_lip r0).dist_le_mul a b
  have hxcont : Continuous x := (A.solo_lip r0).continuous
  have hrun_right : ∀ v : ℝ, 0 < v → v ≤ 1 / 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) t₁, x t < 1 - v * (t + 1)) →
      min (t₁ + 2) (2 / v - 1) ≤ c * ((3 - v) / (1 + v)) := by
    intro v hv0 hvhalf hsep
    let r : Fin 2 → Robot := ![r0, ⟨1 - v, v, hv0⟩]
    have hi : OnSymmInterval r := by
      rw [onSymmInterval_iff]; intro i; fin_cases i
      · norm_num [r, r0]
      · change -1 ≤ 1 - v ∧ 1 - v ≤ 1; constructor <;> linarith
    have hd : DistinctPos r := by
      rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; simp [r, r0] at hij; linarith)
    set s := A.run r (by omega) hi hd
    have hno : ∀ j ≠ (0 : Fin 2), ∀ t ∈ Set.Ico (0 : ℝ) t₁, s.traj j t ≠ x t := by
      intro j hj t ht
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have h1 : 1 - v - v * t ≤ s.traj 1 t := by simpa [r] using s.init_sub_le_traj 1 ht.1
      have h2 := hsep t ⟨ht.1, ht.2.le⟩
      linarith
    have hcausal := A.causal r (by omega) hi hd 0 t₁ (by linarith) hno
    have hlb : min (t₁ + 2) (2 / v - 1) ≤ A.time r (by omega) hi hd :=
      br_lower_right_adv_time hv0 (by linarith) ht1_ge rfl rfl rfl rfl s
        (A.solves r (by omega) hi hd)
        (by rw [hcausal t₁ ⟨by linarith, le_rfl⟩]; exact h1_eq)
        (fun t ht ↦ by
          rw [hcausal t ⟨ht.1, ht.2.le⟩]
          exact (abs_lt.mp (hlt1 t ht)).2)
        (fun t ht ↦ by rw [hcausal t ht]; exact hsep t ht)
    have hopt : optBroadcast r ≤ (3 - v) / (1 + v) := br_lower_two_opt hv0 (by linarith)
    have hc_le := hc 2 r (by omega) hi hd
    have hc_nn : 0 ≤ c := by
      have hopt_pos : 0 < optBroadcast r :=
        lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r (by omega)))
          (inv_maxSpeed_le_optBroadcast r (by omega))
      have hA_nn : 0 ≤ A.time r (by omega) hi hd := (solvesBroadcast_iff.mp (A.solves _ _ _ _)).1
      nlinarith
    exact le_trans hlb (le_trans hc_le (mul_le_mul_of_nonneg_left hopt hc_nn))
  -- Define `g(t) = (1 - x t) / (t + 1)` and find its minimum `v_+ > 0` on compact `[0, t₁]`.
  let g : ℝ → ℝ := fun t ↦ (1 - x t) / (t + 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 t₁) := by
    apply ContinuousOn.div₀ (continuousOn_const.sub hxcont.continuousOn)
      (continuousOn_id.add continuousOn_const)
    intro t ht; change t + 1 ≠ 0; linarith [ht.1]
  have hIcc_ne : (Set.Icc (0 : ℝ) t₁).Nonempty := ⟨0, le_rfl, by linarith⟩
  obtain ⟨tStar, htStar_mem, htStar_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont
  set vp : ℝ := g tStar
  have hvp_pos : 0 < vp := by
    apply div_pos _ (by linarith [htStar_mem.1])
    rcases eq_or_lt_of_le htStar_mem.2 with heq | hlt
    · rw [heq, h1_eq]; norm_num
    · linarith [(abs_lt.mp (hlt1 tStar ⟨htStar_mem.1, hlt⟩)).2]
  have hvp_le1 : vp ≤ 1 := by
    have h0 := htStar_min ⟨le_rfl, by linarith⟩
    simpa [g, hx0] using h0
  have hvp_dom : ∀ t ∈ Set.Icc (0 : ℝ) t₁, x t ≤ 1 - vp * (t + 1) := by
    intro t ht
    have hle : vp ≤ g t := htStar_min ht
    have hden : 0 < t + 1 := by linarith [ht.1]
    have hmul : vp * (t + 1) ≤ 1 - x t := (le_div_iff₀ hden).mp hle
    linarith
  have hxStar_eq : x tStar = 1 - vp * (tStar + 1) := by
    have hden : tStar + 1 ≠ 0 := by linarith [htStar_mem.1]
    simp only [vp, g]; field_simp [hden]; ring
  have htStar_ge : (1 - vp) / (1 + vp) ≤ tStar := by
    have hlip0 : x tStar ≤ tStar := by
      have h := hxlip tStar 0
      rw [hx0, sub_zero, sub_zero, abs_of_nonneg htStar_mem.1] at h
      exact le_trans (le_abs_self _) h
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + vp)]
    nlinarith
  have ht1_ge_vp : (3 - vp) / (1 + vp) ≤ t₁ := by
    have hlip1 : x tStar - (-1) ≤ t₁ - tStar := by
      have h := hxlip tStar t₁
      rw [h1_eq, abs_sub_comm tStar t₁, abs_of_nonneg (sub_nonneg.mpr htStar_mem.2)] at h
      exact le_trans (le_abs_self _) h
    have h1 : (1 + vp) * tStar ≥ 1 - vp := by
      rwa [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + vp), mul_comm] at htStar_ge
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + vp)]
    nlinarith
  -- If `vp ≤ 1/2` and `(9/5) * (3 - vp)/(1 + vp) ≤ min (t₁ + 2) (2 / vp - 1)`, then `9/5 ≤ c`.
  have hlimit : vp ≤ 1 / 2 →
      (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ min (t₁ + 2) (2 / vp - 1) → (9 / 5 : ℝ) ≤ c := by
    intro hvp_half hratio
    by_contra hlt_c
    have hc_lt : c < 9 / 5 := not_le.mp hlt_c
    set η : ℝ := 9 / 5 - c
    have hη : 0 < η := sub_pos.mpr hc_lt
    set δ : ℝ := min (vp / 2) (η / 9)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set v : ℝ := vp - δ
    have hv_pos : 0 < v := by
      have : δ ≤ vp / 2 := min_le_left _ _
      simp only [v]; linarith
    have hv_lt_vp : v < vp := by simp only [v]; linarith
    have hsep : ∀ t ∈ Set.Icc (0 : ℝ) t₁, x t < 1 - v * (t + 1) := by
      intro t ht
      have h1 := hvp_dom t ht
      have hden : 0 < t + 1 := by linarith [ht.1]
      nlinarith
    have hrun := hrun_right v hv_pos (by linarith) hsep
    have hmon : min (t₁ + 2) (2 / vp - 1) ≤ min (t₁ + 2) (2 / v - 1) := by
      apply min_le_min_left
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hv_pos hv_lt_vp
      linarith
    have hmain : (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ c * ((3 - v) / (1 + v)) :=
      le_trans hratio (le_trans hmon hrun)
    have h1v : 0 < 1 + v := by linarith
    have h1vp : 0 < 1 + vp := by linarith
    have hmul : (9 / 5 : ℝ) * (3 - vp) * (1 + v) ≤ c * (3 - v) * (1 + vp) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmain h1vp.le) h1v.le
      have hl : (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) * (1 + vp) * (1 + v) =
          (9 / 5 : ℝ) * (3 - vp) * (1 + v) := by field_simp [h1vp.ne']
      have hr : c * ((3 - v) / (1 + v)) * (1 + vp) * (1 + v) =
          c * (3 - v) * (1 + vp) := by field_simp [h1v.ne']
      linarith
    have hδ_le : δ ≤ η / 9 := min_le_right _ _
    have hc_nn : 0 ≤ c := by
      have hpos_lhs : 0 < (9 / 5 : ℝ) * (3 - vp) * (1 + v) :=
        mul_pos (mul_pos (by norm_num) (by linarith)) h1v
      have hpos_rhs : 0 < (3 - v) * (1 + vp) := mul_pos (by linarith) h1vp
      by_contra hcn
      have hneg : c * (3 - v) * (1 + vp) ≤ 0 := by
        rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hcn).le hpos_rhs.le
      linarith
    have hident : (9 / 5 : ℝ) * (3 - vp) * (1 + v) - c * (3 - v) * (1 + vp) =
        η * (3 - vp) * (1 + vp) - δ * ((9 / 5 : ℝ) * (3 - vp) + c * (1 + vp)) := by
      simp only [η, v]; ring
    have hterm1 : (5 / 2 : ℝ) * η ≤ η * (3 - vp) * (1 + vp) := by
      have h1 : (5 / 2 : ℝ) ≤ (3 - vp) * (1 + vp) := by
        have : (5 / 2 : ℝ) * 1 ≤ (3 - vp) * (1 + vp) :=
          mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
        linarith
      rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left h1 hη.le]
    have hterm2 : δ * ((9 / 5 : ℝ) * (3 - vp) + c * (1 + vp)) < η := by
      have hc1 : c * (1 + vp) ≤ (9 / 5 : ℝ) * (3 / 2) :=
        mul_le_mul hc_lt.le (by linarith) h1vp.le (by norm_num)
      have hsum : (9 / 5 : ℝ) * (3 - vp) + c * (1 + vp) < 9 := by linarith
      have h1 : δ * ((9 / 5 : ℝ) * (3 - vp) + c * (1 + vp)) < δ * 9 :=
        mul_lt_mul_of_pos_left hsum hδ_pos
      linarith
    linarith
  have h2v_bound : vp ≤ 1 / 2 → (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ 2 / vp - 1 := by
    intro hvp_half
    have h1vp : 0 < 1 + vp := by linarith
    rw [show (2 / vp - 1 : ℝ) = (2 - vp) / vp by field_simp [hvp_pos.ne']]
    rw [mul_div_assoc', div_le_div_iff₀ h1vp hvp_pos]
    have hprod : (0 : ℝ) ≤ (1 - 2 * vp) * (5 - vp) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (2 - vp) * (1 + vp) - (9 / 5 : ℝ) * (3 - vp) * vp =
        (2 / 5 : ℝ) * ((1 - 2 * vp) * (5 - vp)) := by ring
    linarith
  -- Case 1: `1 / 2 < vp`
  by_cases h12 : 1 / 2 < vp
  · have hsep : ∀ t ∈ Set.Icc (0 : ℝ) t₁, x t < 1 - (1 / 2) * (t + 1) := by
      intro t ht
      have h1 := hvp_dom t ht
      have hden : 0 < t + 1 := by linarith [ht.1]
      nlinarith
    have hrun := hrun_right (1 / 2) (by norm_num) le_rfl hsep
    have hmin : min (t₁ + 2) (2 / (1 / 2 : ℝ) - 1) = 3 := by
      rw [show (2 / (1 / 2 : ℝ) - 1 : ℝ) = 3 by norm_num]
      exact min_eq_right (by linarith)
    rw [hmin] at hrun
    norm_num at hrun
    linarith
  · have hvp_half : vp ≤ 1 / 2 := not_lt.mp h12
    -- Case 2: `1 / 7 ≤ vp ≤ 1 / 2`
    by_cases h17 : 1 / 7 ≤ vp
    · apply hlimit hvp_half
      apply le_min _ (h2v_bound hvp_half)
      have h1vp : 0 < 1 + vp := by linarith
      have hstep : (9 / 5 : ℝ) * ((3 - vp) / (1 + vp)) ≤ (3 - vp) / (1 + vp) + 2 := by
        rw [show (3 - vp) / (1 + vp) + 2 = (5 + vp) / (1 + vp) by field_simp [h1vp.ne']; ring]
        rw [mul_div_assoc', div_le_div_iff_of_pos_right h1vp]
        linarith
      linarith
    · -- Case 3: `vp < 1 / 7`.
      exact br_lower_case3 A c hc ht1_ge htStar_mem h1_eq hlt1 hvp_pos (not_le.mp h17)
        hxStar_eq htStar_ge hlimit h2v_bound

/-- **Theorem 4.2 (`thm:br_lower`, `main.tex:726`)**: Every deterministic face-to-face online
algorithm solving Broadcast has competitive ratio at least `9 / 5`. -/
theorem thm_br_lower (A : OnlineBroadcastAlg) (c : ℝ)
    (hc : ∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
      (hd : DistinctPos r), A.time r hn hi hd ≤ c * optBroadcast r) :
    (9 / 5 : ℝ) ≤ c := by
  let r0 : Robot := ⟨0, 1, by norm_num⟩
  set x : ℝ → ℝ := A.solo r0
  have hx0 : x 0 = 0 := A.solo_init r0
  have hxcont : Continuous x := (A.solo_lip r0).continuous
  have hxabs : Continuous (fun t ↦ |x t|) := Real.uniformContinuous_abs.continuous.comp hxcont
  by_cases hstay : ∀ t ∈ Set.Icc (0 : ℝ) 6, |x t| < 1
  · -- Case 0: `r₀` never hits `±1` on `[0, 6]`; place a slow robot at `+1` that stays above `M`.
    have hIcc_ne : (Set.Icc (0 : ℝ) 6).Nonempty := ⟨0, le_rfl, by norm_num⟩
    obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hxabs.continuousOn
    set M : ℝ := |x tM|
    have hM_lt1 : M < 1 := hstay tM htM_mem
    have hM_nn : 0 ≤ M := abs_nonneg _
    set v1 : ℝ := (1 - M) / 12
    have hv1_pos : 0 < v1 := by simp only [v1]; linarith
    let r : Fin 2 → Robot := ![r0, ⟨1, v1, hv1_pos⟩]
    have hi : OnSymmInterval r := by
      rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r, r0]
    have hd : DistinctPos r := by
      rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; norm_num [r, r0] at hij)
    set s := A.run r (by omega) hi hd
    have hno : ∀ j ≠ (0 : Fin 2), ∀ t ∈ Set.Ico (0 : ℝ) 6, s.traj j t ≠ x t := by
      intro j hj t ht
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      have h1 : 1 - v1 * t ≤ s.traj 1 t := by simpa [r] using s.init_sub_le_traj 1 ht.1
      have h2 : |x t| ≤ M := htM_max ⟨ht.1, ht.2.le⟩
      have h3 := (abs_le.mp h2).2
      have hv1t : v1 * t ≤ (1 - M) / 2 := by simp only [v1]; nlinarith [ht.1, ht.2]
      linarith
    have hcausal := A.causal r (by omega) hi hd 0 6 (by norm_num) hno
    have h1_nomsg : ∀ i t, HasMessage s i t → t ≤ 6 → i ≠ 1 := by
      intro i t hm
      induction hm with
      | source i t ht h0 =>
        intro ht6 hi1; subst hi1
        have h1 : 1 - v1 * t ≤ s.traj 1 t := by simpa [r] using s.init_sub_le_traj 1 ht
        have hv1t : v1 * t ≤ (1 - M) / 2 := by simp only [v1]; nlinarith
        rw [h0] at h1; linarith
      | wait i hle _ ih => intro ht6; exact ih (le_trans hle ht6)
      | @relay i j t hm hmeet ih =>
        intro ht6 hj1; subst hj1
        by_cases hi1 : i = 1
        · exact ih ht6 hi1
        · have hi0 : i = 0 := by fin_cases i <;> simp_all
          subst hi0
          have h1 : 1 - v1 * t ≤ s.traj 1 t := by
            simpa [r] using s.init_sub_le_traj 1 hm.nonneg_time
          rw [← hmeet, hcausal t ⟨hm.nonneg_time, ht6⟩] at h1
          change 1 - v1 * t ≤ x t at h1
          have h2 : |x t| ≤ M := htM_max ⟨hm.nonneg_time, ht6⟩
          have h3 := (abs_le.mp h2).2
          have hv1t : v1 * t ≤ (1 - M) / 2 := by simp only [v1]; nlinarith [hm.nonneg_time]
          linarith
    have hge6 : 6 ≤ A.time r (by omega) hi hd := by
      by_contra hlt
      have hT6 : A.time r (by omega) hi hd ≤ 6 := (not_le.mp hlt).le
      rcases solvesBroadcast_iff.mp (A.solves r (by omega) hi hd) with ⟨_, ⟨T₁, hT1_le, hd1⟩, _⟩
      rcases delivered_iff.mp hd1 with ⟨i, hm, hx1⟩
      have hT1_nn : 0 ≤ T₁ := hm.nonneg_time
      have hT1_6 : T₁ ≤ 6 := le_trans hT1_le hT6
      have hi0 : i = 0 := by
        have hne := h1_nomsg i T₁ hm hT1_6
        fin_cases i <;> simp_all
      rw [hi0, hcausal T₁ ⟨hT1_nn, hT1_6⟩] at hx1
      change x T₁ = 1 at hx1
      have hlt' := hstay T₁ ⟨hT1_nn, hT1_6⟩
      rw [hx1, abs_one] at hlt'; linarith
    have hopt_le3 : optBroadcast r ≤ 3 := by
      obtain ⟨s0, hs0⟩ := exists_solo_broadcast r 0
      have hopt := optBroadcast_le hs0
      norm_num [r, r0] at hopt; exact hopt
    have hc_le := hc 2 r (by omega) hi hd
    have hc_nn : 0 ≤ c := by
      have hopt_pos : 0 < optBroadcast r :=
        lt_of_lt_of_le (div_pos one_pos (maxSpeed_pos r (by omega)))
          (inv_maxSpeed_le_optBroadcast r (by omega))
      nlinarith
    nlinarith
  · push Not at hstay
    obtain ⟨tHit, htHit_mem, htHit_ge⟩ := hstay
    let S : Set ℝ := Set.Icc 0 6 ∩ {t : ℝ | |x t| = 1}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hxabs continuous_const)
    have hS_ne : S.Nonempty := by
      have hmem : (1 : ℝ) ∈ Set.Icc |x 0| |x tHit| := ⟨by simp [hx0], htHit_ge⟩
      obtain ⟨t0, ht0_mem, ht0_eq⟩ := intermediate_value_Icc htHit_mem.1 hxabs.continuousOn hmem
      exact ⟨t0, ⟨ht0_mem.1, le_trans ht0_mem.2 htHit_mem.2⟩, ht0_eq⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₁ : ℝ := sInf S
    have ht1_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht1_ge1 : 1 ≤ t₁ := by
      have h := (A.solo_lip r0).dist_le_mul t₁ 0
      simp only [Real.dist_eq, r0, Robot.coe_nnSpeed, one_mul, sub_zero] at h
      change |x t₁ - x 0| ≤ |t₁| at h
      rw [hx0, sub_zero, ht1_mem.2, abs_of_nonneg ht1_mem.1.1] at h
      exact h
    have hlt1 : ∀ t ∈ Set.Ico (0 : ℝ) t₁, |x t| < 1 := by
      intro t ht
      by_contra hge
      have hmem : (1 : ℝ) ∈ Set.Icc |x 0| |x t| := ⟨by simp [hx0], not_lt.mp hge⟩
      obtain ⟨t0, ht0_mem, ht0_eq⟩ := intermediate_value_Icc ht.1 hxabs.continuousOn hmem
      have h0S : t0 ∈ S := ⟨⟨ht0_mem.1, le_trans ht0_mem.2 (le_trans ht.2.le ht1_mem.1.2)⟩, ht0_eq⟩
      have := csInf_le hS_bdd h0S
      linarith [ht0_mem.2, ht.2]
    rcases eq_or_eq_neg_of_abs_eq ht1_mem.2 with hpos1 | hneg1
    · have hcr : ∀ (n : ℕ) (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
          (hd : DistinctPos r), A.reflect.time r hn hi hd ≤ c * optBroadcast r := by
        intro n r hn hi hd
        change A.time (reflectRobots r) hn hi.reflect hd.reflect ≤ c * optBroadcast r
        rw [← optBroadcast_reflect r]
        exact hc n (reflectRobots r) hn hi.reflect hd.reflect
      have hr0_refl : r0.reflect = r0 := by ext <;> simp [r0]
      exact br_lower_of_hit_neg A.reflect c hcr ht1_ge1
        (by change -(A.solo r0.reflect t₁) = -1; rw [hr0_refl]; exact congrArg Neg.neg hpos1)
        (fun t ht ↦ by
          change |-(A.solo r0.reflect t)| < 1
          rw [hr0_refl, abs_neg]; exact hlt1 t ht)
    · exact br_lower_of_hit_neg A c hc ht1_ge1 hneg1 hlt1

end Papers.arxiv_2105_03545
