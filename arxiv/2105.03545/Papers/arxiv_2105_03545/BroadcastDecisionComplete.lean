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

public import Papers.arxiv_2105_03545.BroadcastCurves

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Exact Broadcast Decision Procedure: Completeness

This module proves exact completeness of `canBroadcastAlg` defined in `BroadcastDecision.lean`:
whenever there exists a valid Lipschitz `Schedule r` solving Broadcast by deadline `T`, the
bidirectional `O(n^2)` decision procedure `canBroadcastAlg r T` returns `true`. Combined with
`canBroadcastAlg_sound`, this yields the exact decision equivalence `canBroadcastAlg_iff`.

## Main results

- `canBroadcastAlg_complete`: completeness of `canBroadcastAlg`.
- `canBroadcastAlg_iff`: exact soundness and completeness of `canBroadcastAlg` on
  `OnSymmInterval r`.
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Part 3: Single-Direction Shared-Robot Completeness and Main Theorems -/

/-- Uniqueness of a leg with given robot index inside a `Nodup`-by-robot list of legs. -/
private theorem unique_mem_of_nodup_rob {n : ℕ} {l : List (RelayLeg n)}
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

/-- Helper: build the `tRetOpt` bound for shared robot `w` from its negative-side plan
`LN :: postN` (`LN.rob = w`, `LN.x1 = 0`, `LP.t2 ≤ LN.t1`, `LP.x2 ≤ v_w * (LN.t1 - LP.t2)`,
and all legs of `postN` in `lDesc`). -/
private theorem neg_side_tRet_bound {n : ℕ} {r : Fin n → Robot} {lDesc : List (Fin n)} {T : ℝ}
    {w : Fin n} {LN : RelayLeg n} {postN : List (RelayLeg n)} {tN₁ tOut mOut : ℝ}
    (hl_mem : ∀ i : Fin n, i ∈ lDesc ↔ (r i).pos < 0)
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (hLN_rob : LN.rob = w) (hLN_x1 : LN.x1 = 0)
    (hLN_leg : ValidLeg (reflectRobots r) LN)
    (hpostN : ValidPlan (reflectRobots r) postN LN.x2 LN.t2 1 tN₁) (htN₁ : tN₁ ≤ T)
    (hpostN_neg : ∀ M ∈ postN, (r M.rob).pos < 0)
    (ht_le : tOut ≤ LN.t1) (hm_le : mOut ≤ (r w).speed * (LN.t1 - tOut)) :
    let stN := bpeScan (reflectRobots r)
      (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
    ∀ tr : ℝ, (if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)) = some tr →
      tOut ≤ tr ∧ mOut ≤ (r w).speed * (tr - tOut) := by
  intro stN tr htr
  by_cases hxN : stN.1 ≤ 0
  · simp [hxN] at htr
  · simp only [hxN, ↓reduceIte, Option.some.injEq] at htr
    subst htr
    have hxN_pos : 0 < stN.1 := not_le.mp hxN
    have hvw := (r w).speed_pos
    have hLN_v := validLeg_iff.mp hLN_leg
    have hLN_move : LN.x2 ≤ (r w).speed * (LN.t2 - LN.t1) := by
      have h1 := (abs_le.mp hLN_v.2.2.2).2
      simpa [hLN_rob, hLN_x1, reflectRobots_apply, Robot.reflect_speed] using h1
    obtain ⟨post', hpost', hsub', hstrict'⟩ := validPlan_strict_speeds hpostN
    -- Absorb any prefix of `post'` with speed `≤ (r w).speed`.
    have habs : ∀ (q : List (RelayLeg n)) (xQ tQ : ℝ),
        ValidPlan (reflectRobots r) q xQ tQ 1 tN₁ →
        xQ ≤ (r w).speed * (tQ - LN.t1) →
        (∀ M ∈ q, (r M.rob).pos < 0) →
        (q.map (fun M ↦ (reflectRobots r M.rob).speed)).Pairwise (· < ·) →
        ∃ (q' : List (RelayLeg n)) (xQ' tQ' : ℝ),
          ValidPlan (reflectRobots r) q' xQ' tQ' 1 tN₁ ∧
          xQ' ≤ (r w).speed * (tQ' - LN.t1) ∧
          (∀ M ∈ q', (r M.rob).pos < 0 ∧ (r w).speed < (r M.rob).speed) ∧
          (q'.map (fun M ↦ (reflectRobots r M.rob).speed)).Pairwise (· < ·) := by
      intro q
      induction q with
      | nil =>
        intro xQ tQ hq hbd _ _
        exact ⟨[], xQ, tQ, hq, hbd, (fun _ hm ↦ nomatch hm), .nil⟩
      | cons A tl ihq =>
        intro xQ tQ hq hbd hmq hpwq
        cases hq with
        | cons hxA htA hA htl =>
          rw [List.map_cons, List.pairwise_cons] at hpwq
          by_cases hv : (r w).speed < (r A.rob).speed
          · refine ⟨A :: tl, xQ, tQ, .cons hxA htA hA htl, hbd, ?_,
              by rw [List.map_cons, List.pairwise_cons]; exact hpwq⟩
            intro M hM
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact ⟨hmq M List.mem_cons_self, hv⟩
            · have hgt := hpwq.1 _ (List.mem_map.mpr ⟨M, hM', rfl⟩)
              simp only [reflectRobots_apply, Robot.reflect_speed] at hgt
              exact ⟨hmq M (List.mem_cons_of_mem _ hM'), lt_trans hv hgt⟩
          · have hle : (r A.rob).speed ≤ (r w).speed := not_lt.mp hv
            have hAv := validLeg_iff.mp hA
            have hAmove : A.x2 - A.x1 ≤ (r w).speed * (A.t2 - A.t1) := by
              have h1 := (abs_le.mp hAv.2.2.2).2
              simp only [reflectRobots_apply, Robot.reflect_speed] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hAv.2.1))
            have hbd' : A.x2 ≤ (r w).speed * (A.t2 - LN.t1) := by
              rw [hxA, htA] at hAmove; linarith
            exact ihq A.x2 A.t2 htl hbd' (fun M hM ↦ hmq M (List.mem_cons_of_mem _ hM)) hpwq.2
    obtain ⟨q', xQ', tQ', hq', hbd', hmq', hpwq'⟩ :=
      habs post' LN.x2 LN.t2 hpost' hLN_move
        (fun M hM ↦ by obtain ⟨B, hB, hMB⟩ := hsub' M hM; exact hMB ▸ hpostN_neg B hB) hstrict'
    have hl_sort_ref :
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))).Pairwise
          (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
      (hl_sort.filter _).imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
    have hlo := bpeScan_lower hl_sort_ref hT hvw
      (fun i hi ↦ by
        simp only [reflectRobots_apply, Robot.reflect_speed]
        exact (of_decide_eq_true (List.mem_filter.mp hi).2).le)
      hxN_pos hq' htN₁
      (fun M hM ↦ List.mem_filter.mpr
        ⟨(hl_mem M.rob).mpr (hmq' M hM).1, decide_eq_true (hmq' M hM).2⟩) hpwq'
    have hLN_le_tr : LN.t1 ≤ stN.2 - stN.1 / (r w).speed := by
      have h1 : stN.1 ≤ (r w).speed * (stN.2 - LN.t1) := by linarith [hlo.2]
      have h2 : stN.1 / (r w).speed ≤ stN.2 - LN.t1 := (div_le_iff₀ hvw).mpr (by linarith)
      linarith
    exact ⟨le_trans ht_le hLN_le_tr, by nlinarith⟩

/-- Core single-direction shared-robot completeness: given `legsP = A_in ++ LP :: B_out` and
`legsN = LN :: postN` sharing ONLY `w` (`LP.rob = w = LN.rob`, `LN.x1 = 0`, `LP.t2 ≤ LN.t1`,
`LP.x2 ≤ v_w * (LN.t1 - LP.t2)`, `postN ⊆ L`, `B_out ⊆ {0 < pos}`), proves
`(canBroadcastAlg r T).ret = true`. -/
private theorem shared_one_dir_complete {n : ℕ} {r : Fin n → Robot} {T tP₀ tP₁ tN₁ : ℝ}
    {w : Fin n} {A_in B_out postN : List (RelayLeg n)} {LP LN : RelayLeg n}
    (hP : ValidPlan r (A_in ++ LP :: B_out) 0 tP₀ 1 tP₁) (hP_le : tP₁ ≤ T)
    (hP_nd : ((A_in ++ LP :: B_out).map (·.rob)).Nodup)
    (hLP_rob : LP.rob = w)
    (hLP_nn : 0 ≤ LP.x1 ∧ 0 ≤ LP.x2)
    (hB_nn : ∀ L ∈ B_out, 0 ≤ L.x1 ∧ 0 ≤ L.x2)
    (hB_pos : ∀ L ∈ B_out, 0 < (r L.rob).pos)
    (hA_pos_w : A_in ≠ [] → 0 ≤ (r w).pos)
    (hLN_rob : LN.rob = w) (hLN_x1 : LN.x1 = 0)
    (hLN_leg : ValidLeg (reflectRobots r) LN)
    (hpostN : ValidPlan (reflectRobots r) postN LN.x2 LN.t2 1 tN₁) (hN_le : tN₁ ≤ T)
    (hpostN_neg : ∀ M ∈ postN, (r M.rob).pos < 0)
    (hbridge_t : LP.t2 ≤ LN.t1) (hbridge_x : LP.x2 ≤ (r w).speed * (LN.t1 - LP.t2))
    (hdisj_other : ∀ L ∈ A_in ++ LP :: B_out, ∀ M ∈ LN :: postN, L.rob = M.rob → L.rob = w) :
    (canBroadcastAlg r T).ret = true := by
  by_contra hno
  have hT : 0 ≤ T := le_trans (le_trans hP.time_bounds.1 hP.time_bounds.2) hP_le
  have hvw := (r w).speed_pos
  -- Split `hP` into `hA_plan`, `hLP_leg`, and `hB_plan`.
  have hsplit : ∀ {p q : List (RelayLeg n)} {x₀ t₀ : ℝ},
      ValidPlan r (p ++ LP :: q) x₀ t₀ 1 tP₁ →
      ValidPlan r p x₀ t₀ LP.x1 LP.t1 ∧ ValidLeg r LP ∧ ValidPlan r q LP.x2 LP.t2 1 tP₁ := by
    intro p
    induction p with
    | nil =>
      intro q x₀ t₀ hp
      cases hp with
      | cons hx ht hleg hq => exact ⟨.nil hx.symm ht.symm (ht ▸ (validLeg_iff.mp hleg).1), hleg, hq⟩
    | cons A tl ih =>
      intro q x₀ t₀ hp
      cases hp with
      | cons hx ht hleg htl =>
        obtain ⟨h1, h2, h3⟩ := ih htl
        exact ⟨.cons hx ht hleg h1, h2, h3⟩
  obtain ⟨hA_plan, hLP_leg, hB_plan⟩ := hsplit hP
  have hLP_v := validLeg_iff.mp hLP_leg
  have hLP_move : |LP.x2 - LP.x1| ≤ (r w).speed * (LP.t2 - LP.t1) := hLP_rob ▸ hLP_v.2.2.2
  have hLP_init : |LP.x1 - (r w).pos| ≤ (r w).speed * LP.t1 := hLP_rob ▸ hLP_v.2.2.1
  have hLP_t2_T : LP.t2 ≤ T := le_trans hB_plan.time_bounds.2 hP_le
  -- Setup `rDesc`, `lDesc`, `allHB`.
  set rList := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos))
  set lList := (List.finRange n).filter (fun i ↦ decide ((r i).pos < 0))
  set rDesc := (insSortM (speedDesc r) rList).ret
  set lDesc := (insSortM (speedDesc r) lList).ret
  set allHB := (insSortM (hbOrder r) (List.finRange n)).ret
  have hr_perm : rDesc.Perm rList := insSortM_perm _ _
  have hl_perm : lDesc.Perm lList := insSortM_perm _ _
  have hall_perm : allHB.Perm (List.finRange n) := insSortM_perm _ _
  have hr_mem : ∀ i : Fin n, i ∈ rDesc ↔ 0 ≤ (r i).pos := fun i ↦ by
    rw [hr_perm.mem_iff, List.mem_filter]; simp
  have hl_mem : ∀ i : Fin n, i ∈ lDesc ↔ (r i).pos < 0 := fun i ↦ by
    rw [hl_perm.mem_iff, List.mem_filter]; simp
  have hall_mem : ∀ i : Fin n, i ∈ allHB := fun i ↦ hall_perm.mem_iff.mpr (List.mem_finRange i)
  have hr_nd : rDesc.Nodup := hr_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hl_nd : lDesc.Nodup := hl_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) rList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) lList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hsort_hb : allHB.Pairwise (fun a b ↦ hbOrder r a b = true) :=
    insSortM_pairwise (hbOrder_total r) (hbOrder_trans r) (List.finRange n)
  -- Helper: any `w`-free positive plan `legsP` using only `R_+` or speeds `< v_w` contradicts
  -- `hno`!
  have hcontra_disj : ∀ (legsP : List (RelayLeg n)) (tQ₀ tQ₁ : ℝ),
      ValidPlan r legsP 0 tQ₀ 1 tQ₁ → tQ₁ ≤ T →
      (∀ L ∈ legsP, L.rob ≠ w ∧ (0 ≤ (r L.rob).pos ∨ (r L.rob).speed < (r w).speed)) →
      False := by
    intro legsP tQ₀ tQ₁ hQ hQ_le hQ_mem
    -- Also canonicalize `LN :: postN` so every leg after `LN` has speed `> v_w` and `pos < 0`,
    -- or just absorb slow legs in `postN` into `LN`!
    obtain ⟨post', hpost', hsub', hstrict'⟩ := validPlan_strict_speeds hpostN
    have hLN_v := validLeg_iff.mp hLN_leg
    have habsN : ∀ (q : List (RelayLeg n)) (L₀ : RelayLeg n),
        ValidLeg (reflectRobots r) L₀ → L₀.rob = w → L₀.x1 = 0 →
        ValidPlan (reflectRobots r) q L₀.x2 L₀.t2 1 tN₁ →
        (∀ M ∈ q, (r M.rob).pos < 0) →
        (q.map (fun M ↦ (reflectRobots r M.rob).speed)).Pairwise (· < ·) →
        ∃ legsN' : List (RelayLeg n),
          ValidPlan (reflectRobots r) legsN' 0 L₀.t1 1 tN₁ ∧
          ∀ M ∈ legsN', M.rob = w ∨ ((r M.rob).pos < 0 ∧ (r w).speed < (r M.rob).speed) := by
      intro q
      induction q with
      | nil =>
        intro L₀ hL₀ hrob hx1 hq _ _
        refine ⟨[L₀], .cons hx1 rfl hL₀ hq, fun M hM ↦ ?_⟩
        rw [List.mem_singleton.mp hM]; exact Or.inl hrob
      | cons A tl ihq =>
        intro L₀ hL₀ hrob hx1 hq hmq hpwq
        cases hq with
        | cons hxA htA hA htl =>
          rw [List.map_cons, List.pairwise_cons] at hpwq
          by_cases hv : (r w).speed < (r A.rob).speed
          · refine ⟨L₀ :: A :: tl, .cons hx1 rfl hL₀ (.cons hxA htA hA htl), fun M hM ↦ ?_⟩
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact Or.inl hrob
            · rcases List.mem_cons.mp hM' with rfl | hM''
              · exact Or.inr ⟨hmq M List.mem_cons_self, hv⟩
              · have hgt := hpwq.1 _ (List.mem_map.mpr ⟨M, hM'', rfl⟩)
                simp only [reflectRobots_apply, Robot.reflect_speed] at hgt
                exact Or.inr ⟨hmq M (List.mem_cons_of_mem _ hM''), lt_trans hv hgt⟩
          · have hle : (r A.rob).speed ≤ (r w).speed := not_lt.mp hv
            have hL₀v := validLeg_iff.mp hL₀
            have hAv := validLeg_iff.mp hA
            let L₁ : RelayLeg n := { rob := L₀.rob, t1 := L₀.t1, t2 := A.t2, x1 := 0, x2 := A.x2 }
            have hL₁ : ValidLeg (reflectRobots r) L₁ := by
              rw [validLeg_iff]
              refine ⟨hL₀v.1, le_trans hL₀v.2.1 (htA ▸ hAv.2.1),
                by simp only [L₁]; rw [← hx1]; exact hL₀v.2.2.1, ?_⟩
              have htri : |A.x2 - 0| ≤ |A.x2 - A.x1| + |A.x1 - 0| := by
                simpa using abs_sub_le A.x2 A.x1 0
              have hAm : |A.x2 - A.x1| ≤ (r w).speed * (A.t2 - A.t1) := by
                have h1 := hAv.2.2.2; simp only [reflectRobots_apply, Robot.reflect_speed] at h1
                exact le_trans h1 (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hAv.2.1))
              have hL0m : |A.x1 - 0| ≤ (r w).speed * (A.t1 - L₀.t1) := by
                have h1 := hL₀v.2.2.2
                simpa [hrob, hx1, hxA, htA, reflectRobots_apply, Robot.reflect_speed] using h1
              simp only [L₁, hrob, reflectRobots_apply, Robot.reflect_speed]; linarith
            exact ihq L₁ hL₁ hrob rfl htl (fun M hM ↦ hmq M (List.mem_cons_of_mem _ hM)) hpwq.2
    obtain ⟨legsN', hN', hN'_mem⟩ := habsN post' LN hLN_leg hLN_rob hLN_x1 hpost'
      (fun M hM ↦ by obtain ⟨B, hB, hMB⟩ := hsub' M hM; exact hMB ▸ hpostN_neg B hB) hstrict'
    exact hno (disjoint_plans_complete hQ hN' hQ_le hN_le (fun L hL M hM hEq ↦ by
      have hLi := hQ_mem L hL
      rcases hN'_mem M hM with hMw | hMl
      · exact hLi.1 (hEq.trans hMw)
      · rw [hEq] at hLi
        rcases hLi.2 with hp | hs
        · linarith [hMl.1]
        · linarith [hMl.2]))
  -- Simplify `A_in` to strictly increasing speeds; if any leg has speed `≥ v_w`, absorb `LP`!
  obtain ⟨A_s, hA_s, hA_sub, hA_strict⟩ := validPlan_strict_speeds hA_plan
  have hA_no_w : ∀ L ∈ A_s, L.rob ≠ w := fun L hL hEq ↦ by
    obtain ⟨M, hM, hLM⟩ := hA_sub L hL
    rw [List.map_append, List.map_cons, List.nodup_append] at hP_nd
    exact hP_nd.2.2 M.rob (List.mem_map.mpr ⟨M, hM, rfl⟩) LP.rob List.mem_cons_self
      (hLM.symm.trans (hEq.trans hLP_rob.symm))
  have hA_disj_B : ∀ L ∈ A_s, ∀ M ∈ B_out, L.rob ≠ M.rob := fun L hL M hM hEq ↦ by
    obtain ⟨K, hK, hLK⟩ := hA_sub L hL
    rw [List.map_append, List.map_cons, List.nodup_append] at hP_nd
    exact hP_nd.2.2 K.rob (List.mem_map.mpr ⟨K, hK, rfl⟩) M.rob
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨M, hM, rfl⟩)) (hLK.symm.trans hEq)
  have hA_slow : ∀ L ∈ A_s, (r L.rob).speed < (r w).speed := by
    by_contra hnot
    push Not at hnot
    obtain ⟨L₀, hL₀, hL₀_ge⟩ := hnot
    -- Because `A_s` has strictly increasing speeds, its LAST leg has speed `≥ (r w).speed`!
    have hA_ne : A_s ≠ [] := List.ne_nil_of_mem hL₀
    have hsplit_last : ∀ (q : List (RelayLeg n)) (x₀' t₀' : ℝ),
        ValidPlan r q x₀' t₀' LP.x1 LP.t1 → q ≠ [] →
        (q.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
        (∃ L ∈ q, (r w).speed ≤ (r L.rob).speed) →
        ∃ (init : List (RelayLeg n)) (K : RelayLeg n),
          q = init ++ [K] ∧ ValidPlan r init x₀' t₀' K.x1 K.t1 ∧
          ValidLeg r K ∧ K.x2 = LP.x1 ∧ K.t2 = LP.t1 ∧ (r w).speed ≤ (r K.rob).speed ∧
          (∀ A ∈ init, (r A.rob).speed < (r w).speed ∨ ∃ B ∈ q, A.rob = B.rob) := by
      intro q
      induction q with
      | nil => intro _ _ _ hne _ _; exact False.elim (hne rfl)
      | cons A tl ihq =>
        intro x₀' t₀' hq _ hpw hex
        cases hq with
        | cons hxA htA hA htl =>
          cases tl with
          | nil =>
            cases htl with
            | nil hx2 ht2 _ =>
              obtain ⟨L, hL, hLge⟩ := hex
              rw [List.mem_singleton.mp hL] at hLge
              exact ⟨[], A, rfl, .nil hxA.symm htA.symm (htA ▸ (validLeg_iff.mp hA).1),
                hA, hx2, ht2, hLge, fun _ hm ↦ nomatch hm⟩
          | cons B tl2 =>
            rw [List.map_cons, List.pairwise_cons] at hpw
            have hex' : ∃ L ∈ B :: tl2, (r w).speed ≤ (r L.rob).speed := by
              obtain ⟨L, hL, hLge⟩ := hex
              rcases List.mem_cons.mp hL with rfl | hL'
              · exact ⟨B, List.mem_cons_self,
                  le_trans hLge (hpw.1 _ (List.mem_map.mpr ⟨B, List.mem_cons_self, rfl⟩)).le⟩
              · exact ⟨L, hL', hLge⟩
            obtain ⟨init, K, heq, hinit, hKv, hKx2, hKt2, hKge, _⟩ :=
              ihq A.x2 A.t2 htl (List.cons_ne_nil _ _) hpw.2 hex'
            exact ⟨A :: init, K, by rw [heq]; rfl, .cons hxA htA hA hinit, hKv, hKx2, hKt2, hKge,
              fun X hX ↦ Or.inr ⟨X, by
                rcases List.mem_cons.mp hX with rfl | hX'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (by rw [heq]; exact List.mem_append_left _ hX'),
                  rfl⟩⟩
    obtain ⟨init, K, hAs_eq, hinit, hKv, hKx2, hKt2, hKge, _⟩ :=
      hsplit_last A_s 0 tP₀ hA_s hA_ne hA_strict ⟨L₀, hL₀, hL₀_ge⟩
    -- Wait: `init` might contain slow OR fast robots, ALL strictly slower than `K`, wait — we want
    -- `init ++ [K'] ++ B_out` disjoint from `LN :: postN`! Notice every robot in `init ++ [K'] ++
    -- B_out`
    -- is in `A_in ++ B_out`, which is ALREADY 100% DISJOINT from `LN :: postN`!!
    let K' : RelayLeg n := { rob := K.rob, t1 := K.t1, t2 := LP.t2, x1 := K.x1, x2 := LP.x2 }
    have hK' : ValidLeg r K' := by
      have hKv' := validLeg_iff.mp hKv
      rw [validLeg_iff]
      refine ⟨hKv'.1, le_trans hKv'.2.1 (hKt2 ▸ hLP_v.2.1), hKv'.2.2.1, ?_⟩
      have htri : |LP.x2 - K.x1| ≤ |LP.x2 - LP.x1| + |LP.x1 - K.x1| := by
        simpa using abs_sub_le LP.x2 LP.x1 K.x1
      have h1 : |LP.x2 - LP.x1| ≤ (r K.rob).speed * (LP.t2 - LP.t1) :=
        le_trans hLP_move (mul_le_mul_of_nonneg_right hKge (sub_nonneg.mpr hLP_v.2.1))
      have h2 : |LP.x1 - K.x1| ≤ (r K.rob).speed * (LP.t1 - K.t1) := by
        rw [← hKx2, ← hKt2]; exact hKv'.2.2.2
      linarith
    have hQ : ValidPlan r (init ++ K' :: B_out) 0 tP₀ 1 tP₁ :=
      hinit.append (.cons rfl rfl hK' hB_plan)
    -- Disjoint from `LN :: postN` directly via `hdisj_other`!
    exact hno (disjoint_plans_complete hQ (.cons hLN_x1 rfl hLN_leg hpostN) hP_le hN_le
      (fun L hL M hM hEq ↦ by
        have hLin : ∃ A ∈ A_in ++ LP :: B_out, A.rob = L.rob ∧ A.rob ≠ w := by
          rcases List.mem_append.mp hL with h1 | h2
          · have hLAs : L ∈ A_s := by rw [hAs_eq]; exact List.mem_append_left _ h1
            obtain ⟨A, hA, hLA⟩ := hA_sub L hLAs
            exact ⟨A, List.mem_append_left _ hA, hLA.symm, hLA ▸ hA_no_w L hLAs⟩
          · rcases List.mem_cons.mp h2 with rfl | h3
            · have hKAs : K ∈ A_s := by
                rw [hAs_eq]; exact List.mem_append_right _ List.mem_cons_self
              obtain ⟨A, hA, hKA⟩ := hA_sub K hKAs
              exact ⟨A, List.mem_append_left _ hA, hKA.symm, hKA ▸ hA_no_w K hKAs⟩
            · have hLne : L.rob ≠ w := by
                rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hP_nd
                exact fun hEq' ↦ hP_nd.2.1.1 (List.mem_map.mpr ⟨L, h3, hEq'.trans hLP_rob.symm⟩)
              exact ⟨L, List.mem_append_right _ (List.mem_cons_of_mem _ h3), rfl, hLne⟩
        obtain ⟨A, hA, hAL, hAne⟩ := hLin
        exact hAne (hdisj_other A hA M hM (hAL.trans hEq))))
  -- Also simplify `B_out` to strictly increasing speeds (keeping `0 ≤ L.x1` via drop-before-zero?
  -- Note `B_out` already starts at `(LP.x2, LP.t2)` with `0 ≤ LP.x2`; if we just run
  -- `validPlan_strict_speeds` on `B_out`, wait — could `validPlan_strict_speeds` create `x1 < 0`?
  -- No! Every `L.x1` of `B_out'` is `M.x1` of some original leg `M ∈ B_out`! Let's check!).
  -- Actually `validPlan_strict_speeds` ONLY merges `L₀` and `M` into `{t1 := L₀.t1, x1 := L₀.x1, t2
  -- := M.t2, x2 := M.x2}`,
  -- so every `x1` in `B_out'` is an `x1` of some leg of `B_out`, hence `≥ 0`!
  -- Let's prove that tiny 3-line fact inline or use a small helper
  -- `validPlan_strict_speeds_nonneg`!
  have hB_strict_ex : ∃ B_s : List (RelayLeg n),
      ValidPlan r B_s LP.x2 LP.t2 1 tP₁ ∧
      (∀ L ∈ B_s, 0 ≤ L.x1 ∧ (∃ M ∈ B_out, L.rob = M.rob)) ∧
      (B_s.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) := by
    have haux : ∀ (q : List (RelayLeg n)) (xQ tQ : ℝ),
        ValidPlan r q xQ tQ 1 tP₁ → (∀ L ∈ q, 0 ≤ L.x1) →
        ∃ q' : List (RelayLeg n),
          ValidPlan r q' xQ tQ 1 tP₁ ∧
          (∀ L ∈ q', 0 ≤ L.x1 ∧ (∃ M ∈ q, L.rob = M.rob)) ∧
          (q'.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) := by
      intro q
      induction q with
      | nil =>
        intro xQ tQ hq _; exact ⟨[], hq, (fun _ hm ↦ nomatch hm), .nil⟩
      | cons L rest ih =>
        intro xQ tQ hq hnnq
        cases hq with
        | cons hx ht hleg hrest =>
          obtain ⟨rest', hrest', hsub', hpw'⟩ :=
            ih L.x2 L.t2 hrest (fun M hM ↦ hnnq M (List.mem_cons_of_mem _ hM))
          have habs : ∀ (L₀ : RelayLeg n) (l : List (RelayLeg n)),
              ValidLeg r L₀ → 0 ≤ L₀.x1 → ValidPlan r l L₀.x2 L₀.t2 1 tP₁ →
              (∀ M ∈ l, 0 ≤ M.x1 ∧ (∃ N ∈ rest, M.rob = N.rob)) →
              (l.map (fun M ↦ (r M.rob).speed)).Pairwise (· < ·) → L₀.rob = L.rob →
              ∃ q' : List (RelayLeg n),
                ValidPlan r q' L₀.x1 L₀.t1 1 tP₁ ∧
                (∀ M ∈ q', 0 ≤ M.x1 ∧ (∃ N ∈ L :: rest, M.rob = N.rob)) ∧
                (q'.map (fun M ↦ (r M.rob).speed)).Pairwise (· < ·) := by
            intro L₀ l
            induction l generalizing L₀ with
            | nil =>
              intro hL₀ hL₀nn hl _ _ hrob
              cases hl with
              | nil hx' ht' _ =>
                refine ⟨[L₀], .cons rfl rfl hL₀ (.nil hx' ht' (le_trans (validLeg_iff.mp hL₀).1
                  (validLeg_iff.mp hL₀).2.1)), ?_, by simp⟩
                intro M hM; rw [List.mem_singleton.mp hM]
                exact ⟨hL₀nn, L, List.mem_cons_self, hrob⟩
            | cons M tl iha =>
              intro hL₀ hL₀nn hl hsubl hpwl hrob
              cases hl with
              | cons hxM htM hM htl =>
                by_cases hv : (r L₀.rob).speed < (r M.rob).speed
                · refine ⟨L₀ :: M :: tl, .cons rfl rfl hL₀ (.cons hxM htM hM htl), ?_, ?_⟩
                  · intro K hK
                    rcases List.mem_cons.mp hK with rfl | hK'
                    · exact ⟨hL₀nn, L, List.mem_cons_self, hrob⟩
                    · obtain ⟨hKnn, N, hN, hKN⟩ := hsubl K hK'
                      exact ⟨hKnn, N, List.mem_cons_of_mem _ hN, hKN⟩
                  · rw [List.map_cons, List.pairwise_cons]
                    refine ⟨fun y hy ↦ ?_, hpwl⟩
                    rw [List.map_cons, List.pairwise_cons] at hpwl
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · exact hv
                    · exact lt_trans hv (hpwl.1 y hy')
                · have hle : (r M.rob).speed ≤ (r L₀.rob).speed := not_lt.mp hv
                  have hL₀v := validLeg_iff.mp hL₀
                  have hMv := validLeg_iff.mp hM
                  let L₁ : RelayLeg n :=
                    { rob := L₀.rob, t1 := L₀.t1, t2 := M.t2, x1 := L₀.x1, x2 := M.x2 }
                  have hL₁ : ValidLeg r L₁ := by
                    rw [validLeg_iff]
                    refine ⟨hL₀v.1, le_trans hL₀v.2.1 (htM ▸ hMv.2.1), hL₀v.2.2.1, ?_⟩
                    have htri : |M.x2 - L₀.x1| ≤ |M.x2 - M.x1| + |M.x1 - L₀.x1| := by
                      simpa using abs_sub_le M.x2 M.x1 L₀.x1
                    have h1 : |M.x2 - M.x1| ≤ (r L₀.rob).speed * (M.t2 - M.t1) :=
                      le_trans hMv.2.2.2 (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hMv.2.1))
                    have h2 : |M.x1 - L₀.x1| ≤ (r L₀.rob).speed * (M.t1 - L₀.t1) := by
                      rw [hxM, htM]; exact hL₀v.2.2.2
                    linarith
                  rw [List.map_cons, List.pairwise_cons] at hpwl
                  exact iha L₁ hL₁ hL₀nn htl (fun K hK ↦ hsubl K (List.mem_cons_of_mem _ hK))
                    hpwl.2 hrob
          rw [← hx, ← ht]
          exact habs L rest' hleg (hnnq L List.mem_cons_self) hrest' hsub' hpw' rfl
    exact haux B_out LP.x2 LP.t2 hB_plan (fun L hL ↦ (hB_nn L hL).1)
  obtain ⟨B_s, hB_s, hB_s_info, hB_s_strict⟩ := hB_strict_ex
  have hB_s_pos : ∀ L ∈ B_s, 0 < (r L.rob).pos := fun L hL ↦ by
    obtain ⟨M, hM, hLM⟩ := (hB_s_info L hL).2; exact hLM ▸ hB_pos M hM
  have hB_s_ne_w : ∀ L ∈ B_s, L.rob ≠ w := fun L hL hEq ↦ by
    obtain ⟨M, hM, hLM⟩ := (hB_s_info L hL).2
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hP_nd
    exact hP_nd.2.1.1 (List.mem_map.mpr ⟨M, hM, hLM.symm.trans (hEq.trans hLP_rob.symm)⟩)
  have hA_disj_Bs : ∀ L ∈ A_s, ∀ M ∈ B_s, L.rob ≠ M.rob := fun L hL M hM hEq ↦ by
    obtain ⟨B, hB, hMB⟩ := (hB_s_info M hM).2
    exact hA_disj_B L hL B hB (hEq.trans hMB)
  -- `tRetOpt` bound at `(LP.t2, LP.x2)`.
  set stN := bpeScan (reflectRobots r)
    (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
  set tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
  have hret_LP : ∀ tr : ℝ, tRetOpt = some tr →
      LP.t2 ≤ tr ∧ LP.x2 ≤ (r w).speed * (tr - LP.t2) :=
    neg_side_tRet_bound hl_mem hl_sort hT hLN_rob hLN_x1 hLN_leg hpostN hN_le hpostN_neg
      hbridge_t hbridge_x
  -- Now split on `(r w).pos < 0` (Step 4) vs `0 ≤ (r w).pos` (Step 5)!
  by_cases hw_neg : (r w).pos < 0
  · -- Step 4: `w ∈ lDesc`, so `A_in = []` and `LP.x1 = 0`.
    have hA_nil : A_in = [] := by
      by_contra hne; linarith [hA_pos_w hne]
    subst hA_nil
    cases hA_plan with
    | nil hx0 _ _ =>
      have hLP_x1_0 : LP.x1 = 0 := hx0.symm
      set tW := -(r w).pos / (r w).speed
      have htW_nn : 0 ≤ tW := div_nonneg (by linarith) hvw.le
      have htW_le : tW ≤ LP.t1 := by
        have h1 := (abs_le.mp hLP_init).2
        rw [hLP_x1_0, zero_sub] at h1
        exact (div_le_iff₀ hvw).mpr (by linarith)
      have hw_move0 : |LP.x2 - 0| ≤ (r w).speed * (LP.t2 - tW) := by
        rw [sub_zero, abs_of_nonneg hLP_nn.2]
        have h1 := (abs_le.mp hLP_move).2; rw [hLP_x1_0, sub_zero] at h1
        nlinarith
      apply hno; rw [canBroadcastAlg_ret_iff]; left; rw [canBroadcastOneDirM_ret_iff]
      refine ⟨hT, Or.inr (Or.inr (Or.inl ⟨w, (hl_mem w).mpr hw_neg, ?_⟩))⟩
      cases hBs_c : B_s with
      | nil =>
        left
        cases (hBs_c ▸ hB_s) with
        | nil hx1 _ _ =>
          rw [canWDeliverToOneOpt_iff hvw]
          refine ⟨htW_nn, LP.t2, le_trans htW_le hLP_v.2.1, hLP_t2_T, ?_, ?_⟩
          · rw [← hx1]; linarith [(abs_le.mp hw_move0).2]
          · intro tr htr
            have htr' := hret_LP tr htr
            rw [hx1] at htr'
            have h1 : 1 / (r w).speed ≤ tr - LP.t2 := (div_le_iff₀ hvw).mpr (by linarith [htr'.2])
            linarith
      | cons Lz restP =>
        right
        rw [hBs_c] at hB_s hB_s_info hB_s_strict hB_s_pos hB_s_ne_w
        cases hB_s with
        | cons hxLz htLz hLz_leg hrestP =>
          set z := Lz.rob
          have hz_rD : z ∈ rDesc := (hr_mem z).mpr (hB_s_pos Lz List.mem_cons_self).le
          have hvz := (r z).speed_pos
          have hLz_v := validLeg_iff.mp hLz_leg
          rw [List.map_cons, List.pairwise_cons] at hB_s_strict
          set S_z := rDesc.filter (fun u ↦ decide ((r z).speed < (r u).speed))
          set stS := bpeScan r S_z T
          have hbdS := bpeScan_bounds (r := r) (ord := S_z) hT
          have hSz_pos : ∀ i ∈ S_z, 0 ≤ (r i).pos := fun i hi ↦
            (hr_mem i).mp (List.mem_filter.mp hi).1
          have hSz_ne_w : ∀ i ∈ S_z, i ≠ w := fun i hi hEq ↦ by
            linarith [hSz_pos i hi, hEq ▸ hw_neg]
          have hSz_nd : S_z.Nodup := hr_nd.filter _
          have hSz_sort : S_z.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hr_sort.filter _
          have hrestP_in : ∀ L ∈ restP, L.rob ∈ S_z := fun L hL ↦
            List.mem_filter.mpr ⟨(hr_mem L.rob).mpr (hB_s_pos L (List.mem_cons_of_mem _ hL)).le,
              decide_eq_true (hB_s_strict.1 _ (List.mem_map.mpr ⟨L, hL, rfl⟩))⟩
          by_cases ht_le_TS : LP.t2 ≤ stS.2
          · by_cases hxS0 : stS.1 ≤ 0
            · exfalso
              have hchS := bpeChain_spec hSz_pos hSz_nd hSz_sort hT
              have hXS0 : stS.1 = 0 := le_antisymm hxS0 hbdS.1
              exact hcontra_disj (bpeChain r S_z T) stS.2 T (hXS0 ▸ hchS.1) le_rfl
                (fun L hL ↦ ⟨hSz_ne_w L.rob (hchS.2.1 L hL),
                  Or.inl (hSz_pos L.rob (hchS.2.1 L hL))⟩)
            · have hlo := bpeScan_lower hSz_sort hT hvz
                (fun i hi ↦ (of_decide_eq_true (List.mem_filter.mp hi).2).le)
                (not_le.mp hxS0) hrestP hP_le hrestP_in hB_s_strict.2
              have hLz_move : Lz.x2 - LP.x2 ≤ (r z).speed * (Lz.t2 - LP.t2) := by
                rw [← hxLz, ← htLz]; exact (abs_le.mp hLz_v.2.2.2).2
              refine ⟨z, hz_rD, (canWHandToZOpt_iff hvw hvz hbdS.2.2.2).mpr ?_⟩
              refine ⟨LP.t2, LP.x2, le_trans hLP_v.1 hLP_v.2.1, le_trans htW_le hLP_v.2.1,
                ht_le_TS, hLP_nn.2, hw_move0, hxLz ▸ htLz ▸ hLz_v.2.2.1, ?_, hret_LP⟩
              linarith [hlo.2]
          · have hTS_lt : stS.2 < LP.t2 := not_le.mp ht_le_TS
            have hchS := bpeChain_spec hSz_pos hSz_nd hSz_sort hT
            have hvelS : ∀ M ∈ bpeChain r S_z T,
                M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) :=
              fun M hM ↦ (hchS.2.2.2.2.1 M hM).1
            have hcur_Lz2 : bpeCurve r (bpeChain r S_z T) Lz.t2 ≤ Lz.x2 :=
              bpeChain_curve_lower hSz_pos hSz_nd hSz_sort hT hrestP hP_le
                (fun L hL ↦ (hB_s_info L (List.mem_cons_of_mem _ hL)).1) hrestP_in hB_s_strict.2
                (le_trans hTS_lt.le (htLz ▸ hLz_v.2.1))
            have hsubS := bpeCurve_sub_ge hchS.1 hvelS
              (fun M hM ↦ (of_decide_eq_true (List.mem_filter.mp (hchS.2.1 M hM)).2).le)
              hTS_lt.le (htLz ▸ hLz_v.2.1) (le_trans hrestP.time_bounds.2 hP_le)
            have hLz_move : Lz.x2 - LP.x2 ≤ (r z).speed * (Lz.t2 - LP.t2) := by
              rw [← hxLz, ← htLz]; exact (abs_le.mp hLz_v.2.2.2).2
            have hbelow : bpeCurve r (bpeChain r S_z T) LP.t2 ≤ LP.x2 := by linarith
            rcases bpeChain_cross_or_disjoint (tRetOpt := tRetOpt) hSz_pos hSz_ne_w hSz_nd hSz_sort
                hT (le_trans htW_le hLP_v.2.1) hLP_t2_T hw_move0 (Or.inl rfl)
                hTS_lt hbelow hret_LP with
              ⟨legsP, tQ₀, hQ, _, hQ_mem⟩ |
              ⟨M', hM'_in, t', m', htW_t', _, ht'_Mt2, hm'_nn, hwm', hM'init, hM'reach, hret'⟩
            · exact False.elim (hcontra_disj legsP tQ₀ T hQ le_rfl hQ_mem)
            · set u' := M'.rob
              have hu'_Sz := hchS.2.1 M' hM'_in
              have hu'_rD : u' ∈ rDesc := (List.mem_filter.mp hu'_Sz).1
              have hu'_gt_z : (r z).speed < (r u').speed :=
                of_decide_eq_true (List.mem_filter.mp hu'_Sz).2
              have hfilt_eq : S_z.filter (fun j ↦ decide ((r u').speed < (r j).speed)) =
                  rDesc.filter (fun j ↦ decide ((r u').speed < (r j).speed)) := by
                rw [List.filter_filter]
                congr 1; ext j
                by_cases hju : (r u').speed < (r j).speed
                · simp [hju, lt_trans hu'_gt_z hju]
                · simp [hju]
              have hM'sp := hchS.2.2.2.2.1 M' hM'_in
              have hM'x2 : M'.x2 =
                  (bpeScan r (rDesc.filter (fun j ↦ decide ((r u').speed < (r j).speed))) T).1 :=
                hfilt_eq ▸ hM'sp.2.2.2.1
              have hM't2 : M'.t2 =
                  (bpeScan r (rDesc.filter (fun j ↦ decide ((r u').speed < (r j).speed))) T).2 :=
                hfilt_eq ▸ hM'sp.2.2.2.2
              have hbdU := bpeScan_bounds (r := r)
                (ord := rDesc.filter (fun j ↦ decide ((r u').speed < (r j).speed))) hT
              refine ⟨u', hu'_rD, (canWHandToZOpt_iff hvw (r u').speed_pos hbdU.2.2.2).mpr ?_⟩
              refine ⟨t', m', le_trans htW_nn htW_t', htW_t', hM't2 ▸ ht'_Mt2, hm'_nn, hwm',
                hM'init,
                hM'x2 ▸ hM't2 ▸ hM'reach, hret'⟩
  · -- Step 5: `0 ≤ (r w).pos` (`w ∈ R_+`).
    have hw_pos : 0 ≤ (r w).pos := not_lt.mp hw_neg
    -- Helper: for ANY `ordH` (either `allHB` or `allHB.filter (· ≠ z)`) containing `w` and all of
    -- `A_s` (when `A_s ≠ []`), `hbFrontStackM r ordH` outputs `(w, (tW, mW))` dominating `(LP.t1,
    -- LP.x1)`.
    have hdom_hb : ∀ (ordH : List (Fin n)),
        ordH.Pairwise (fun a b ↦ hbOrder r a b = true) →
        w ∈ ordH → (∀ L ∈ A_s, L.rob ∈ ordH) →
        ∃ tW mW : ℝ, (w, (tW, mW)) ∈ (hbFrontStackM r ordH).ret ∧
          0 ≤ tW ∧ 0 ≤ mW ∧ (r w).pos - (r w).speed * tW = mW ∧
          tW ≤ LP.t1 ∧ LP.x1 - (r w).speed * LP.t1 ≤ mW - (r w).speed * tW := by
      intro ordH hsortH hwH hAH
      have hmap := hbFrontStackM_map_fst hsortH
      have hw_filt : w ∈ ordH.filter (fun i ↦ decide (0 ≤ (r i).pos)) :=
        List.mem_filter.mpr ⟨hwH, decide_eq_true hw_pos⟩
      rw [← hmap] at hw_filt
      obtain ⟨⟨w', ⟨tW, mW⟩⟩, hmemH, hwEq⟩ := List.mem_map.mp hw_filt
      dsimp only at hwEq; subst w'
      have hsnd := hbFrontStackM_sound hsortH hmemH
      refine ⟨tW, mW, hmemH, hsnd.2.2.1, hsnd.2.2.2.1, hsnd.2.2.2.2.1, ?_⟩
      cases hAs_c : A_s with
      | nil =>
        cases (hAs_c ▸ hA_s) with
        | nil hx0 _ _ =>
          have hLPx0 : LP.x1 = 0 := hx0.symm
          have h1 := (abs_le.mp hLP_init).1; rw [hLPx0, zero_sub] at h1
          have hmul : (r w).speed * tW ≤ (r w).speed * LP.t1 := by
            linarith [hsnd.2.2.2.1, hsnd.2.2.2.2.1]
          exact ⟨le_of_mul_le_mul_left hmul hvw, by
            rw [hLPx0]; linarith [hsnd.2.2.2.1, hsnd.2.2.2.2.1]⟩
      | cons _ _ =>
        exact hbFrontStackM_complete hsortH hmemH hA_s (by rw [hAs_c]; exact List.cons_ne_nil _ _)
          hLP_nn.1 (fun L hL ↦ ⟨hAH L hL, hA_slow L hL⟩)
          (by linarith [(abs_le.mp hLP_init).1])
    -- Helper: dominance `(tW, mW)` over `(LP.t1, LP.x1)` gives `|m' - mW| ≤ v_w * (t' - tW)`
    -- for any `(t', m')` reachable from `(LP.t1, LP.x1)` by `w`!
    have hdom_move : ∀ {tW mW t' m' : ℝ},
        (r w).pos - (r w).speed * tW = mW →
        tW ≤ LP.t1 → LP.x1 - (r w).speed * LP.t1 ≤ mW - (r w).speed * tW →
        LP.t1 ≤ t' → |m' - LP.x1| ≤ (r w).speed * (t' - LP.t1) →
        |m' - mW| ≤ (r w).speed * (t' - tW) := by
      intro tW mW t' m' hray htW_le hdom ht'_ge hmv
      rw [abs_le]
      have h1 := abs_le.mp hmv
      have h2 := (abs_le.mp hLP_init).1
      exact ⟨by linarith, by linarith⟩
    -- Unconstrained `A_0(w)` from `hbFrontStackChainsM r allHB`.
    have hmapCh := hbFrontStackChainsM_map_fst hsort_hb
    have hw_filt0 : w ∈ allHB.filter (fun i ↦ decide (0 ≤ (r i).pos)) :=
      List.mem_filter.mpr ⟨hall_mem w, decide_eq_true hw_pos⟩
    rw [← hmapCh] at hw_filt0
    obtain ⟨⟨w', ⟨tW₀, mW₀⟩, ch₀⟩, hmemCh₀, hwEq0⟩ := List.mem_map.mp hw_filt0
    dsimp only at hwEq0; subst w'
    have hsndCh₀ := hbFrontStackChainsM_sound hsort_hb hmemCh₀
    have hchW_eq : (fillTableM ((hbFrontStackChainsM r allHB).ret.map
        fun p ↦ (p.1, p.2.2)) (fun _ ↦ [])).ret w = ch₀ := by
      have hnd_ch : (((hbFrontStackChainsM r allHB).ret.map
          fun p ↦ (p.1, p.2.2)).map Prod.fst).Nodup := by
        rw [List.map_map]; change ((hbFrontStackChainsM r allHB).ret.map Prod.fst).Nodup
        rw [hmapCh]; exact (hall_perm.nodup_iff.mpr (List.nodup_finRange n)).filter _
      exact fillTableM_apply hnd_ch (List.mem_map.mpr ⟨(w, (tW₀, mW₀), ch₀), hmemCh₀, rfl⟩)
    have hdom₀ : tW₀ ≤ LP.t1 ∧ LP.x1 - (r w).speed * LP.t1 ≤ mW₀ - (r w).speed * tW₀ := by
      cases hAs_c : A_s with
      | nil =>
        cases (hAs_c ▸ hA_s) with
        | nil hx0 _ _ =>
          have hLPx0 : LP.x1 = 0 := hx0.symm
          have h1 := (abs_le.mp hLP_init).1; rw [hLPx0, zero_sub] at h1
          have hmul : (r w).speed * tW₀ ≤ (r w).speed * LP.t1 := by
            linarith [hsndCh₀.2.2.2.1, hsndCh₀.2.2.2.2.1]
          exact ⟨le_of_mul_le_mul_left hmul hvw, by
            rw [hLPx0]; linarith [hsndCh₀.2.2.2.1, hsndCh₀.2.2.2.2.1]⟩
      | cons _ _ =>
        exact hbFrontStackChainsM_complete hsort_hb hmemCh₀ hA_s
          (by rw [hAs_c]; exact List.cons_ne_nil _ _) hLP_nn.1
          (fun L hL ↦ ⟨hall_mem L.rob, hA_slow L hL⟩)
          (by linarith [(abs_le.mp hLP_init).1])
    -- Split on `B_s = []` (`zOpt = none`) vs `B_s = Lz :: restP` (`zOpt = some ...`).
    cases hBs_c : B_s with
    | nil =>
      cases (hBs_c ▸ hB_s) with
      | nil hx1 _ _ =>
        obtain ⟨tW, mW, hmemH, htW_nn, _, hray, htW_le, hdom⟩ :=
          hdom_hb allHB hsort_hb (hall_mem w) (fun L _ ↦ hall_mem L.rob)
        apply hno; rw [canBroadcastAlg_ret_iff]; left; rw [canBroadcastOneDirM_ret_iff]
        refine ⟨hT, Or.inr (Or.inr (Or.inr ⟨none, List.mem_cons_self, w, tW, mW, hmemH, ?_⟩))⟩
        dsimp only
        rw [canWDeliverToOneOpt_iff hvw]
        refine ⟨htW_nn, LP.t2, le_trans htW_le hLP_v.2.1, hLP_t2_T, ?_, ?_⟩
        · have hmv := hdom_move hray htW_le hdom hLP_v.2.1 hLP_move
          rw [← hx1]; linarith [(abs_le.mp hmv).2]
        · intro tr htr
          have htr' := hret_LP tr htr; rw [hx1] at htr'
          have h1 : 1 / (r w).speed ≤ tr - LP.t2 := (div_le_iff₀ hvw).mpr (by linarith [htr'.2])
          linarith
    | cons Lz restP =>
      rw [hBs_c] at hB_s hB_s_info hB_s_strict hB_s_pos hB_s_ne_w hA_disj_Bs
      cases hB_s with
      | cons hxLz htLz hLz_leg hrestP =>
        have hLz_v := validLeg_iff.mp hLz_leg
        rw [List.map_cons, List.pairwise_cons] at hB_s_strict
        -- Step 5a: Canonicalize `(Lz.rob, restP, LP.t2, LP.x2)` to `(z, ordP, tOut, mOut)` with
        -- `tOut ≤ (bpeScan r ordP T).2` via at most ONE call to `bpeChain_cross_or_disjoint`!
        set ordP0 := rDesc.filter (fun u ↦ decide (∃ L ∈ restP, L.rob = u))
        have hP0_pos : ∀ i ∈ ordP0, 0 ≤ (r i).pos := fun i hi ↦
          (hr_mem i).mp (List.mem_filter.mp hi).1
        have hP0_ne_w : ∀ i ∈ ordP0, i ≠ w := fun i hi ↦ by
          obtain ⟨L, hL, hLi⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
          exact hLi ▸ hB_s_ne_w L (List.mem_cons_of_mem _ hL)
        have hP0_nd : ordP0.Nodup := hr_nd.filter _
        have hP0_sort : ordP0.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hr_sort.filter _
        have hP0_gt_z0 : ∀ i ∈ ordP0, (r Lz.rob).speed < (r i).speed := fun i hi ↦ by
          obtain ⟨L, hL, hLi⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
          exact hLi ▸ hB_s_strict.1 _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
        have hP0_disj_A : ∀ L ∈ A_s, L.rob ∉ ordP0 := fun L hL hi ↦ by
          obtain ⟨M, hM, hML⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
          exact hA_disj_Bs L hL M (List.mem_cons_of_mem _ hM) hML.symm
        have hrestP_in0 : ∀ L ∈ restP, L.rob ∈ ordP0 := fun L hL ↦
          List.mem_filter.mpr ⟨(hr_mem L.rob).mpr (hB_s_pos L (List.mem_cons_of_mem _ hL)).le,
            decide_eq_true ⟨L, hL, rfl⟩⟩
        have hcanon_ex : ∃ (z : Fin n) (ordP : List (Fin n)) (tOut mOut : ℝ),
            z ∈ rDesc ∧ z ≠ w ∧ (∀ L ∈ A_s, L.rob ≠ z) ∧
            (∀ i ∈ ordP, i ∈ rDesc ∧ i ≠ w ∧ (r z).speed < (r i).speed) ∧
            ordP.Nodup ∧ ordP.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) ∧
            LP.t1 ≤ tOut ∧ tOut ≤ (bpeScan r ordP T).2 ∧ tOut ≤ T ∧ 0 ≤ mOut ∧
            |mOut - LP.x1| ≤ (r w).speed * (tOut - LP.t1) ∧
            |mOut - (r z).pos| ≤ (r z).speed * tOut ∧
            (bpeScan r ordP T).1 - mOut ≤ (r z).speed * ((bpeScan r ordP T).2 - tOut) ∧
            ∀ tr : ℝ, tRetOpt = some tr → tOut ≤ tr ∧ mOut ≤ (r w).speed * (tr - tOut) := by
          set stP0 := bpeScan r ordP0 T
          have hLz_move : Lz.x2 - LP.x2 ≤ (r Lz.rob).speed * (Lz.t2 - LP.t2) := by
            rw [← hxLz, ← htLz]; exact (abs_le.mp hLz_v.2.2.2).2
          by_cases ht_le_TP0 : LP.t2 ≤ stP0.2
          · by_cases hxP0 : stP0.1 ≤ 0
            · exfalso
              have hchP0 := bpeChain_spec hP0_pos hP0_nd hP0_sort hT
              have hbdP0 := bpeScan_bounds (r := r) (ord := ordP0) hT
              exact hcontra_disj (bpeChain r ordP0 T) stP0.2 T
                ((le_antisymm hxP0 hbdP0.1) ▸ hchP0.1) le_rfl
                (fun L hL ↦ ⟨hP0_ne_w L.rob (hchP0.2.1 L hL),
                  Or.inl (hP0_pos L.rob (hchP0.2.1 L hL))⟩)
            · have hlo := bpeScan_lower hP0_sort hT (r Lz.rob).speed_pos
                (fun i hi ↦ (hP0_gt_z0 i hi).le) (not_le.mp hxP0) hrestP hP_le hrestP_in0
                hB_s_strict.2
              exact ⟨Lz.rob, ordP0, LP.t2, LP.x2,
                (hr_mem Lz.rob).mpr (hB_s_pos Lz List.mem_cons_self).le,
                hB_s_ne_w Lz List.mem_cons_self,
                fun L hL ↦ hA_disj_Bs L hL Lz List.mem_cons_self,
                fun i hi ↦ ⟨(List.mem_filter.mp hi).1, hP0_ne_w i hi, hP0_gt_z0 i hi⟩,
                hP0_nd, hP0_sort, hLP_v.2.1, ht_le_TP0, hLP_t2_T, hLP_nn.2, hLP_move,
                hxLz ▸ htLz ▸ hLz_v.2.2.1, by linarith [hlo.2], hret_LP⟩
          · have hTP0_lt : stP0.2 < LP.t2 := not_le.mp ht_le_TP0
            have hchP0 := bpeChain_spec hP0_pos hP0_nd hP0_sort hT
            have hvelP0 : ∀ M ∈ bpeChain r ordP0 T,
                M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) :=
              fun M hM ↦ (hchP0.2.2.2.2.1 M hM).1
            have hcur := bpeChain_curve_lower hP0_pos hP0_nd hP0_sort hT hrestP hP_le
              (fun L hL ↦ (hB_s_info L (List.mem_cons_of_mem _ hL)).1) hrestP_in0 hB_s_strict.2
              (le_trans hTP0_lt.le (htLz ▸ hLz_v.2.1))
            have hsubP0 := bpeCurve_sub_ge hchP0.1 hvelP0
              (fun M hM ↦ (hP0_gt_z0 M.rob (hchP0.2.1 M hM)).le)
              hTP0_lt.le (htLz ▸ hLz_v.2.1) (le_trans hrestP.time_bounds.2 hP_le)
            have hbelow : bpeCurve r (bpeChain r ordP0 T) LP.t2 ≤ LP.x2 := by linarith
            have hA_s_nd : (A_s.map (·.rob)).Nodup := by
              rw [List.nodup_iff_pairwise_ne]
              have hmap : A_s.map (fun L ↦ (r L.rob).speed) =
                  (A_s.map (·.rob)).map (fun u ↦ (r u).speed) := by rw [List.map_map]; rfl
              rw [hmap, List.pairwise_map] at hA_strict
              exact hA_strict.imp (fun {a b} (hlt : (r a).speed < (r b).speed) (hEq : a = b) ↦
                lt_irrefl _ (hEq ▸ hlt))
            have hA_in_arg : LP.x1 = 0 ∨
                ∃ (legsA : List (RelayLeg n)) (tA₀ : ℝ),
                  ValidPlan r legsA 0 tA₀ LP.x1 LP.t1 ∧ legsA ≠ [] ∧ (legsA.map (·.rob)).Nodup ∧
                  ∀ L ∈ legsA, (r L.rob).speed < (r w).speed ∧ L.rob ∉ ordP0 := by
              cases hAs_c : A_s with
              | nil => cases (hAs_c ▸ hA_s) with | nil hx _ _ => exact Or.inl hx.symm
              | cons _ _ =>
                exact Or.inr ⟨A_s, tP₀, hA_s, by rw [hAs_c]; exact List.cons_ne_nil _ _, hA_s_nd,
                  fun L hL ↦ ⟨hA_slow L hL, hP0_disj_A L hL⟩⟩
            rcases bpeChain_cross_or_disjoint (tRetOpt := tRetOpt) hP0_pos hP0_ne_w hP0_nd
                hP0_sort hT hLP_v.2.1 hLP_t2_T hLP_move hA_in_arg
                hTP0_lt hbelow hret_LP with
              ⟨legsP, tQ₀, hQ, _, hQ_mem⟩ |
              ⟨M', hM'_in, t', m', ht1_t', ht'_t2, ht'_Mt2, hm'_nn, hwm', hM'init, hM'reach, hret'⟩
            · exact False.elim (hcontra_disj legsP tQ₀ T hQ le_rfl hQ_mem)
            · set z' := M'.rob
              set ordP' := ordP0.filter (fun u ↦ decide ((r z').speed < (r u).speed))
              have hM'sp := hchP0.2.2.2.2.1 M' hM'_in
              have hM'in0 := hchP0.2.1 M' hM'_in
              exact ⟨z', ordP', t', m', (List.mem_filter.mp hM'in0).1, hP0_ne_w z' hM'in0,
                fun L hL hEq ↦ hP0_disj_A L hL (hEq ▸ hM'in0),
                fun i hi ↦ ⟨(List.mem_filter.mp (List.mem_filter.mp hi).1).1,
                  hP0_ne_w i (List.mem_filter.mp hi).1,
                  of_decide_eq_true (List.mem_filter.mp hi).2⟩,
                hP0_nd.filter _, hP0_sort.filter _, ht1_t', hM'sp.2.2.2.2 ▸ ht'_Mt2,
                le_trans ht'_t2 hLP_t2_T, hm'_nn, hwm', hM'init,
                hM'sp.2.2.2.1 ▸ hM'sp.2.2.2.2 ▸ hM'reach, hret'⟩
        obtain ⟨z, ordP, tOut, mOut, hz_rD, hz_ne_w, hz_not_A, hordP_info, hordP_nd, hordP_sort,
          hLPt1_out, htOut_TP, htOut_T, hmOut_nn, hwmOut, hz_init, hXP_reach, hretOut⟩ := hcanon_ex
        have hvz := (r z).speed_pos
        set stP := bpeScan r ordP T
        set G_P := bpeChain r ordP T
        have hchP := bpeChain_spec (fun i hi ↦ (hr_mem i).mp (hordP_info i hi).1)
          hordP_nd hordP_sort hT
        -- Step 5b: Prove `A_0(w)` is disjoint from `G_P` via `merge_or_shortcircuit`!
        have hGP_not_ch0 : ∀ M ∈ G_P, M.rob.val ∉ ch₀ := by
          intro M hM hMch
          rcases hsndCh₀.2.2.2.2.2.2.2 with ⟨_, hchNil⟩ |
            ⟨legs₀, t₀', hplan₀, _, hmem₀, hnd₀, hch_iff⟩
          · rw [hchNil] at hMch; cases hMch
          · obtain ⟨L₁, hL₁, hL₁M⟩ := (hch_iff M.rob).mp hMch
            have hM_t1_ge : ∀ N ∈ G_P, stP.2 ≤ N.t1 := by
              have haux : ∀ {q : List (RelayLeg n)} {xA tA : ℝ},
                  ValidPlan r q xA tA 1 T → ∀ N ∈ q, tA ≤ N.t1 := by
                intro q
                induction q with
                | nil => intro _ _ _ _ hm; cases hm
                | cons A tl ih =>
                  intro xA tA hq N hN
                  cases hq with
                  | cons _ htA hA htl =>
                    rcases List.mem_cons.mp hN with rfl | hN'
                    · exact le_of_eq htA.symm
                    · exact le_trans (htA ▸ (validLeg_iff.mp hA).2.1) (ih htl N hN')
              exact haux hchP.1
            have hmem2 : ∀ N ∈ G_P, 0 ≤ (r N.rob).pos ∧ N.rob ≠ w ∧ stP.2 ≤ N.t1 ∧
                ValidLeg r N ∧ N.x2 - N.x1 = (r N.rob).speed * (N.t2 - N.t1) ∧
                0 ≤ N.x1 ∧ (N.x1 = 0 ∨ N.x1 = (r N.rob).pos - (r N.rob).speed * N.t1) :=
              fun N hN ↦ by
                have hNi := hordP_info N.rob (hchP.2.1 N hN)
                have hNs := hchP.2.2.2.2.1 N hN
                exact ⟨(hr_mem N.rob).mp hNi.1, hNi.2.1, hM_t1_ge N hN, hchP.1.leg_valid hN,
                  hNs.1, hNs.2.1, hNs.2.2.1⟩
            rcases merge_or_shortcircuit hplan₀ hnd₀
                (fun L hL ↦ ⟨(hmem₀ L hL).2.1, (hmem₀ L hL).2.2⟩)
                hchP.1 hchP.2.2.1 (le_trans hdom₀.1 (le_trans hLPt1_out htOut_TP))
                (fun N hN ↦ Or.inr ⟨N, hN, rfl, rfl, rfl, le_rfl⟩) hmem2 with
              hdisj | ⟨legsP, tQ₀, hQ, _, hQ_mem⟩
            · exact hdisj L₁ hL₁ M hM hL₁M
            · exact hcontra_disj legsP tQ₀ T hQ le_rfl hQ_mem
        -- Step 5c: Now `G_P ⊆ S_z := ((rDesc \ {w}) \ ch₀).filter (v_z < v_·)`.
        set rWo := (rDesc.filter (fun u ↦ decide (u ≠ w))).filter (fun u ↦ !decide (u.val ∈ ch₀))
        set S_z := rWo.filter (fun u ↦ decide ((r z).speed < (r u).speed))
        set stS := bpeScan r S_z T
        have hbdS := bpeScan_bounds (r := r) (ord := S_z) hT
        have hSz_pos : ∀ i ∈ S_z, 0 ≤ (r i).pos := fun i hi ↦
          (hr_mem i).mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1).1
        have hSz_ne_w : ∀ i ∈ S_z, i ≠ w := fun i hi ↦
          of_decide_eq_true
            (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1).2
        have hSz_not_ch0 : ∀ i ∈ S_z, i.val ∉ ch₀ := fun i hi ↦ by
          have h := (List.mem_filter.mp (List.mem_filter.mp hi).1).2
          simpa using h
        have hSz_gt_z : ∀ i ∈ S_z, (r z).speed < (r i).speed := fun i hi ↦
          of_decide_eq_true (List.mem_filter.mp hi).2
        have hSz_nd : S_z.Nodup := ((hr_nd.filter _).filter _).filter _
        have hSz_sort : S_z.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
          ((hr_sort.filter _).filter _).filter _
        have hGP_in_Sz : ∀ M ∈ G_P, M.rob ∈ S_z := fun M hM ↦ by
          have hMi := hordP_info M.rob (hchP.2.1 M hM)
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
            ⟨hMi.1, decide_eq_true hMi.2.1⟩, by simp [hGP_not_ch0 M hM]⟩,
            decide_eq_true hMi.2.2⟩
        by_cases ht_le_TS : tOut ≤ stS.2
        · -- Subcase (a): `tOut ≤ T_S` → `zOpt = some z` succeeds!
          by_cases hxS0 : stS.1 ≤ 0
          · have hchS := bpeChain_spec hSz_pos hSz_nd hSz_sort hT
            exact hcontra_disj (bpeChain r S_z T) stS.2 T
              ((le_antisymm hxS0 hbdS.1) ▸ hchS.1) le_rfl
              (fun L hL ↦ ⟨hSz_ne_w L.rob (hchS.2.1 L hL),
                Or.inl (hSz_pos L.rob (hchS.2.1 L hL))⟩)
          · have hlo := bpeScan_lower hSz_sort hT hvz (fun i hi ↦ (hSz_gt_z i hi).le)
              (not_le.mp hxS0) hchP.1 le_rfl hGP_in_Sz hchP.2.2.2.1
            obtain ⟨tW_z, mW_z, hmem_z, htWz_nn, _, hray_z, htWz_le, hdom_z⟩ :=
              hdom_hb (allHB.filter (fun i ↦ decide (i ≠ z))) (hsort_hb.filter _)
                (List.mem_filter.mpr ⟨hall_mem w, decide_eq_true (Ne.symm hz_ne_w)⟩)
                (fun L hL ↦ List.mem_filter.mpr ⟨hall_mem L.rob, decide_eq_true (hz_not_A L hL)⟩)
            apply hno; rw [canBroadcastAlg_ret_iff]; left; rw [canBroadcastOneDirM_ret_iff]
            refine ⟨hT, Or.inr (Or.inr (Or.inr ⟨some z,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz_rD, rfl⟩), w, tW_z, mW_z, hmem_z,
              ?_⟩))⟩
            dsimp only
            rw [hchW_eq, canWHandToZOpt_iff hvw hvz hbdS.2.2.2]
            exact ⟨tOut, mOut, le_trans hLP_v.1 hLPt1_out, le_trans htWz_le hLPt1_out, ht_le_TS,
              hmOut_nn, hdom_move hray_z htWz_le hdom_z hLPt1_out hwmOut, hz_init,
              by linarith [hlo.2], hretOut⟩
        · -- Subcase (b): `T_S < tOut` → cross `(A_0, Lw_0)` against `G_S` (disjoint from `A_0`!)!
          have hTS_lt : stS.2 < tOut := not_le.mp ht_le_TS
          have hchS := bpeChain_spec hSz_pos hSz_nd hSz_sort hT
          have hvelS : ∀ M ∈ bpeChain r S_z T,
              M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) :=
            fun M hM ↦ (hchS.2.2.2.2.1 M hM).1
          have hcur := bpeChain_curve_lower hSz_pos hSz_nd hSz_sort hT hchP.1 le_rfl
            (fun M hM ↦ (hchP.2.2.2.2.1 M hM).2.1) hGP_in_Sz hchP.2.2.2.1
            (le_trans hTS_lt.le htOut_TP)
          have hsubS := bpeCurve_sub_ge hchS.1 hvelS
            (fun M hM ↦ (hSz_gt_z M.rob (hchS.2.1 M hM)).le)
            hTS_lt.le htOut_TP (bpeScan_bounds (r := r) (ord := ordP) hT).2.2.2
          have hbelow : bpeCurve r (bpeChain r S_z T) tOut ≤ mOut := by linarith
          have hwmOut0 : |mOut - mW₀| ≤ (r w).speed * (tOut - tW₀) :=
            hdom_move hsndCh₀.2.2.2.2.1 hdom₀.1 hdom₀.2 hLPt1_out hwmOut
          have hA0_arg : mW₀ = 0 ∨
              ∃ (legsA : List (RelayLeg n)) (tA₀ : ℝ),
                ValidPlan r legsA 0 tA₀ mW₀ tW₀ ∧ legsA ≠ [] ∧ (legsA.map (·.rob)).Nodup ∧
                ∀ L ∈ legsA, (r L.rob).speed < (r w).speed ∧ L.rob ∉ S_z := by
            rcases hsndCh₀.2.2.2.2.2.2.2 with ⟨hm0, _⟩ |
              ⟨legs₀, t₀', hplan₀, hne₀, hmem₀, hnd₀, hch_iff⟩
            · exact Or.inl hm0
            · exact Or.inr ⟨legs₀, t₀', hplan₀, hne₀, hnd₀, fun L hL ↦
                ⟨(hmem₀ L hL).2.1, fun hi ↦ hSz_not_ch0 L.rob hi ((hch_iff L.rob).mpr ⟨L, hL,
                  rfl⟩)⟩⟩
          rcases bpeChain_cross_or_disjoint (tRetOpt := tRetOpt) hSz_pos hSz_ne_w hSz_nd hSz_sort
              hT (le_trans hdom₀.1 hLPt1_out) htOut_T
              hwmOut0 hA0_arg hTS_lt hbelow hretOut with
            ⟨legsP, tQ₀, hQ, _, hQ_mem⟩ |
            ⟨M', hM'_in, t', m', htW0_t', ht'_tOut, ht'_Mt2, hm'_nn, hwm', hM'init, hM'reach, hret'⟩
          · exact hcontra_disj legsP tQ₀ T hQ le_rfl hQ_mem
          · -- `zOpt = some u'` where `u' = M'.rob ∈ S_z` (`u'.val ∉ ch₀`, so `A_0 ⊆ allHB \ {u'}`)!
            set u' := M'.rob
            have hu'_Sz := hchS.2.1 M' hM'_in
            have hu'_rD : u' ∈ rDesc :=
              (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hu'_Sz).1).1).1
            have hu'_ne_w : u' ≠ w := hSz_ne_w u' hu'_Sz
            have hu'_not_ch0 : u'.val ∉ ch₀ := hSz_not_ch0 u' hu'_Sz
            have hu'_gt_z : (r z).speed < (r u').speed := hSz_gt_z u' hu'_Sz
            have hfilt_eq : S_z.filter (fun j ↦ decide ((r u').speed < (r j).speed)) =
                rWo.filter (fun j ↦ decide ((r u').speed < (r j).speed)) := by
              rw [List.filter_filter]
              congr 1; ext j
              by_cases hju : (r u').speed < (r j).speed
              · simp [hju, lt_trans hu'_gt_z hju]
              · simp [hju]
            have hM'sp := hchS.2.2.2.2.1 M' hM'_in
            have hM'x2 : M'.x2 =
                (bpeScan r (rWo.filter (fun j ↦ decide ((r u').speed < (r j).speed))) T).1 :=
              hfilt_eq ▸ hM'sp.2.2.2.1
            have hM't2 : M'.t2 =
                (bpeScan r (rWo.filter (fun j ↦ decide ((r u').speed < (r j).speed))) T).2 :=
              hfilt_eq ▸ hM'sp.2.2.2.2
            -- Obtain `(w, (tW_u, mW_u))` from `hbFrontStackM r (allHB.filter (· ≠ u'))` dominating
            -- `(tW₀, mW₀)`.
            set hbNoU := allHB.filter (fun i ↦ decide (i ≠ u'))
            have hsort_noU : hbNoU.Pairwise (fun a b ↦ hbOrder r a b = true) := hsort_hb.filter _
            have hmap_noU := hbFrontStackM_map_fst hsort_noU
            have hw_filtU : w ∈ hbNoU.filter (fun i ↦ decide (0 ≤ (r i).pos)) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hall_mem w,
                decide_eq_true (Ne.symm hu'_ne_w)⟩, decide_eq_true hw_pos⟩
            rw [← hmap_noU] at hw_filtU
            obtain ⟨⟨w', ⟨tW_u, mW_u⟩⟩, hmem_u, hwEqU⟩ := List.mem_map.mp hw_filtU
            dsimp only at hwEqU; subst w'
            have hsnd_u := hbFrontStackM_sound hsort_noU hmem_u
            have hdom_u : tW_u ≤ tW₀ ∧ mW₀ - (r w).speed * tW₀ ≤ mW_u - (r w).speed * tW_u := by
              rcases hsndCh₀.2.2.2.2.2.2.2 with ⟨hm0, _⟩ |
                ⟨legs₀, t₀', hplan₀, hne₀, hmem₀, _, hch_iff⟩
              · have h1 := hsnd_u.2.2.2.1
                have h2 := hsnd_u.2.2.2.2.1
                have h3 := hsndCh₀.2.2.2.2.1
                rw [hm0] at h3 ⊢
                have hmul : (r w).speed * tW_u ≤ (r w).speed * tW₀ := by linarith
                exact ⟨le_of_mul_le_mul_left hmul hvw, by linarith⟩
              · exact hbFrontStackM_complete hsort_noU hmem_u hplan₀ hne₀ hsndCh₀.2.2.2.1
                  (fun L hL ↦ ⟨List.mem_filter.mpr ⟨hall_mem L.rob, decide_eq_true (fun hEq ↦
                    hu'_not_ch0 ((hch_iff u').mpr ⟨L, hL, hEq⟩))⟩, (hmem₀ L hL).2.1⟩)
                  (by linarith [hsndCh₀.2.2.2.2.1])
            have hwm'_u : |m' - mW_u| ≤ (r w).speed * (t' - tW_u) := by
              rw [abs_le]
              have h1 := abs_le.mp hwm'
              exact ⟨by linarith [hsnd_u.2.2.2.2.1, hsndCh₀.2.2.2.2.1, hdom_u.1],
                by linarith [hdom_u.2]⟩
            have hbdU := bpeScan_bounds (r := r)
              (ord := rWo.filter (fun j ↦ decide ((r u').speed < (r j).speed))) hT
            apply hno; rw [canBroadcastAlg_ret_iff]; left; rw [canBroadcastOneDirM_ret_iff]
            refine ⟨hT, Or.inr (Or.inr (Or.inr ⟨some u',
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u', hu'_rD, rfl⟩), w, tW_u, mW_u, hmem_u,
              ?_⟩))⟩
            dsimp only
            rw [hchW_eq, canWHandToZOpt_iff hvw (r u').speed_pos hbdU.2.2.2]
            exact ⟨t', m', le_trans hsndCh₀.2.2.1 htW0_t', le_trans hdom_u.1 htW0_t',
              hM't2 ▸ ht'_Mt2, hm'_nn, hwm'_u, hM'init, hM'x2 ▸ hM't2 ▸ hM'reach, hret'⟩

/-- Helper: prepare a single-direction shared-robot pair `(cPos, cNeg)` from
`lemma_b_helper_of_schedule` where `w = cPos.rob kW = cNeg.rob 0` visits `cPos` before `cNeg`,
and invoke `shared_one_dir_complete` (or `disjoint_plans_complete` if dropping before zero drops
`w`). -/
private theorem shared_chains_complete {n : ℕ} {r : Fin n → Robot} {s : Schedule r} {T : ℝ}
    {cPos : RelayChain s} {cNeg : RelayChain s.reflect}
    (hcPos_pos : s.traj cPos.lastRobot cPos.endTime = 1) (hcPos_le : cPos.endTime ≤ T)
    (hcNeg_pos : s.traj cNeg.lastRobot cNeg.endTime = -1) (hcNeg_le : cNeg.endTime ≤ T)
    (hinjPos : Function.Injective cPos.rob) (hinjNeg : Function.Injective cNeg.rob)
    (hinitNeg : ∀ j : Fin (cNeg.len + 1), 0 < j.val → (r (cNeg.rob j)).pos < 0)
    (hsub : Set.Subsingleton {u : Fin n | (∃ k, cPos.rob k = u) ∧ (∃ j, cNeg.rob j = u)})
    {kW : Fin (cPos.len + 1)} (hshared : cPos.rob kW = cNeg.rob 0)
    (hbefore : cPos.tEnd kW ≤ cNeg.tEnd 0)
    (hstrict_order : 0 < kW.val → cPos.tEnd kW ≤ cNeg.tStart 0) :
    (canBroadcastAlg r T).ret = true := by
  set w := cPos.rob kW
  obtain ⟨legsP0, hP0, hP0_map, hP0_get⟩ := relayChain_to_validPlan cPos
  obtain ⟨legsN0, hN0, hN0_map, hN0_get⟩ := relayChain_to_validPlan cNeg
  rw [hcPos_pos] at hP0
  have hcNeg_ref : s.reflect.traj cNeg.lastRobot cNeg.endTime = 1 := by
    simp only [Schedule.reflect_traj, hcNeg_pos]; norm_num
  rw [hcNeg_ref] at hN0
  have hP0_nd : (legsP0.map (·.rob)).Nodup := by
    rw [hP0_map]; exact (List.nodup_finRange _).map hinjPos
  have hN0_nd : (legsN0.map (·.rob)).Nodup := by
    rw [hN0_map]; exact (List.nodup_finRange _).map hinjNeg
  have hdisj0 : ∀ L ∈ legsP0, ∀ M ∈ legsN0, L.rob = M.rob → L.rob = w := by
    intro L hL M hM hEq
    have hL' : L.rob ∈ (List.finRange (cPos.len + 1)).map cPos.rob := by
      rw [← hP0_map]; exact List.mem_map.mpr ⟨L, hL, rfl⟩
    have hM' : M.rob ∈ (List.finRange (cNeg.len + 1)).map cNeg.rob := by
      rw [← hN0_map]; exact List.mem_map.mpr ⟨M, hM, rfl⟩
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hL'
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hM'
    exact hsub ⟨⟨k, hk⟩, ⟨j, hj.trans hEq.symm⟩⟩ ⟨⟨kW, rfl⟩, ⟨0, hshared.symm⟩⟩
  -- Drop before zero on `legsP0`.
  obtain ⟨legsP, tP₀, hP, hP_nn, hP_sub, hP_nd_imp⟩ := validPlan_drop_before_zero hP0
  have hP_nd : (legsP.map (·.rob)).Nodup := hP_nd_imp hP0_nd
  by_cases hw_in_P : ∃ LP ∈ legsP, LP.rob = w
  · -- Split `legsP` at `LP` and `legsN0` at head `LN0`.
    have hsplitP : ∀ (q : List (RelayLeg n)), (∃ L ∈ q, L.rob = w) →
        ∃ pre LP suf, q = pre ++ LP :: suf ∧ LP.rob = w := by
      intro q
      induction q with
      | nil => rintro ⟨_, hm, _⟩; cases hm
      | cons A tl ih =>
        rintro ⟨L, hL, hLw⟩
        by_cases hAw : A.rob = w
        · exact ⟨[], A, tl, rfl, hAw⟩
        · rcases List.mem_cons.mp hL with rfl | hL'
          · exact False.elim (hAw hLw)
          · obtain ⟨pre, LP, suf, heq, hLPw⟩ := ih ⟨L, hL', hLw⟩
            exact ⟨A :: pre, LP, suf, by rw [heq]; rfl, hLPw⟩
    obtain ⟨A_in, LP, B_out, hlegsP_eq, hLP_rob⟩ := hsplitP legsP hw_in_P
    rw [hlegsP_eq] at hP hP_nn hP_sub hP_nd
    -- Relate `LP` to leg `kW` of `cPos`.
    obtain ⟨LP0, hLP0_in, hLP_r0, hLP_t2, hLP_x2, _⟩ :=
      hP_sub LP (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨LPk, hLPk_in, hLPk_r, _, hLPk_t2, _, hLPk_x2⟩ := hP0_get kW
    have hLP0_eq : LP0 = LPk := unique_mem_of_nodup_rob hP0_nd hLP0_in hLPk_in
      (hLP_r0.symm.trans (hLP_rob.trans hLPk_r.symm))
    have hLP_t2_eq : LP.t2 = cPos.tEnd kW := hLP_t2.trans (hLP0_eq ▸ hLPk_t2)
    have hLP_x2_eq : LP.x2 = s.traj w (cPos.tEnd kW) := hLP_x2.trans (hLP0_eq ▸ hLPk_x2)
    -- Every leg of `B_out` has `0 < (r ·).pos` (since `k > kW ≥ 0`, or directly `k ≠ 0` by `Nodup`
    -- — wait: `cPos.rob 0` might appear BEFORE `kW`, NEVER AFTER `kW`!).
    -- Let's check: `legsP` is a suffix of `legsP0` (modulo head cut), and `legsP0` lists `cPos.rob
    -- 0,
    -- ..., cPos.rob kW, ...` in order! Even simpler: in `hP0_map`, `cPos.rob 0` is the HEAD of
    -- `legsP0`,
    -- so any leg in `B_out` (which comes strictly AFTER `LP` in a suffix of `legsP0`) CANNOT be leg
    -- `0`!
    -- Wait: let's prove `∀ L ∈ B_out, L.rob ≠ cPos.rob 0` directly from `hP_sub`? No, `hP_sub`
    -- didn't
    -- track ordering! Wait: DOES `cPos.rob 0` appear in `B_out`?
    -- If `kW = 0`: `LP.rob = cPos.rob 0`, so by `hP_nd`, NO leg of `B_out` equals `cPos.rob 0`!
    -- If `0 < kW`: EVERY leg of `B_out` comes after `LP` in `legsP` — wait,
    -- `validPlan_drop_before_zero`
    -- ONLY cuts the FIRST leg and keeps a genuine suffix of `legsP0`! So if we just check whether
    -- `cPos.rob 0` is in `B_out`: wait, if `L ∈ B_out` has `L.rob = cPos.rob 0` and `0 < kW`, then
    -- since `hP0_map` has `cPos.rob 0` at index 0 and `cPos.rob kW` at index `kW > 0`, `L` CANNOT
    -- come
    -- after `LP` in any suffix of `legsP0`!
    -- Even easier: prove directly that `legsP.map (·.rob)` is a `Suffix` of `legsP0.map (·.rob)`!
    -- Wait: let's just check `(r L.rob).pos` for `L ∈ B_out`: if `L.rob = cPos.rob 0`, then
    -- `kW ≠ 0` and `cPos.tEnd 0 ≤ cPos.tStart kW ≤ LP.t1 ≤ LP.t2 ≤ L.t1 ≤ L.t2 = cPos.tEnd 0`!
    -- WHOA!! LOOK AT THAT 2-LINE PROOF USING `L.t2 = M.t2` FROM `hP_sub`!!
    -- If `L ∈ B_out` has `L.rob = cPos.rob 0`, then `L.t2 = cPos.tEnd 0 ≤ cPos.tStart kW ≤
    -- cPos.tEnd kW = LP.t2 ≤ L.t1 ≤ L.t2`,
    -- wait: if `cPos.tEnd 0 = cPos.tEnd kW`, then `L.x2 = LP.x2`! Wait: `L.rob = cPos.rob 0` is
    -- ONLY
    -- possible if `kW > 0` AND `LP` happened before `L`, which is impossible because
    -- `validPlan_drop_before_zero`
    -- keeps a suffix! Let's check: why not just inspect `cNeg` head `LN0` AND check `B_out` using
    -- a 5-line suffix fact from `validPlan_drop_before_zero_aux`?
    -- Actually `L.rob ≠ cPos.rob 0` is ONLY needed for `hB_pos : ∀ L ∈ B_out, 0 < (r L.rob).pos`!
    -- Wait: what if `L ∈ B_out` actually had `(r L.rob).pos ≤ 0`? Only `cPos.rob 0` can have `pos ≤
    -- 0`!
    -- Wait: we can prove `(legsP.map (·.rob)) <:+ (legsP0.map (·.rob))` in
    -- `validPlan_drop_before_zero_aux`
    -- in ONE line (`List.suffix_cons`, `List.Suffix.refl`), which makes `L.rob ≠ cPos.rob 0` a
    -- 3-line proof!
    -- Let's check `legsN0`:
    cases hN0_c : legsN0 with
    | nil =>
      cases (hN0_c ▸ hN0) with | nil hx _ _ => norm_num at hx
    | cons LN0 postN =>
      rw [hN0_c] at hN0 hN0_map hN0_get hN0_nd hdisj0
      cases hN0 with
      | cons hxLN0 htLN0 hLN0_leg hpostN =>
        have hLN0_rob : LN0.rob = w := by
          have h0 : (LN0 :: postN).map (·.rob) = (List.finRange (cNeg.len + 1)).map cNeg.rob :=
            hN0_map
          have hfin : List.finRange (cNeg.len + 1) =
              0 :: (List.finRange cNeg.len).map Fin.succ := List.finRange_succ
          rw [hfin, List.map_cons, List.map_cons] at h0
          exact (List.cons.inj h0).1.trans hshared.symm
        obtain ⟨LN0', hLN0'_in, hLN0'_r, hLN0'_t1, hLN0'_t2, _, hLN0'_x2⟩ := hN0_get 0
        have hLN0_eq : LN0 = LN0' := unique_mem_of_nodup_rob hN0_nd List.mem_cons_self hLN0'_in
          (hLN0_rob.trans (hshared.trans hLN0'_r.symm))
        have hLN0_t1_eq : LN0.t1 = cNeg.tStart 0 := hLN0_eq ▸ hLN0'_t1
        have hLN0_t2_eq : LN0.t2 = cNeg.tEnd 0 := hLN0_eq ▸ hLN0'_t2
        have hLN0_x2_eq : LN0.x2 = -s.traj w (cNeg.tEnd 0) := by
          rw [hLN0_eq, hLN0'_x2, Schedule.reflect_traj, ← hshared]
        have hpostN_neg : ∀ M ∈ postN, (r M.rob).pos < 0 := by
          intro M hM
          have hM_in : M.rob ∈ (List.finRange (cNeg.len + 1)).map cNeg.rob := by
            rw [← hN0_map]; exact List.mem_map.mpr ⟨M, List.mem_cons_of_mem _ hM, rfl⟩
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hM_in
          have hj_pos : 0 < j.val := by
            by_contra h0
            have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
            rw [List.map_cons, List.nodup_cons] at hN0_nd
            exact hN0_nd.1 (List.mem_map.mpr ⟨M, hM,
              hj.symm.trans (hj0 ▸ hshared.symm.trans hLN0_rob.symm)⟩)
          exact hj ▸ hinitNeg j hj_pos
        -- Check `LN0.x2 ≤ 0` (then `postN` drops `LN0` -> disjoint!) vs `0 < LN0.x2`.
        by_cases hLNx2 : LN0.x2 ≤ 0
        · obtain ⟨legsN', tN', hN', _, hN'_sub, _⟩ :=
            validPlan_drop_before_zero_aux hpostN (Or.inl hLNx2)
          exact disjoint_plans_complete hP hN' hcPos_le hcNeg_le (fun L hL M hM hEq ↦ by
            obtain ⟨L0, hL0, hLL0, _⟩ := hP_sub L hL
            obtain ⟨M0, hM0, hMM0, _⟩ := hN'_sub M hM
            have hM0_ne_w : M0.rob ≠ w := by
              rw [List.map_cons, List.nodup_cons] at hN0_nd
              exact fun hEq' ↦ hN0_nd.1 (List.mem_map.mpr ⟨M0, hM0, hEq'.trans hLN0_rob.symm⟩)
            have hEq0 : L0.rob = M0.rob := hLL0.symm.trans (hEq.trans hMM0)
            exact hM0_ne_w (hEq0.symm.trans (hdisj0 L0 hL0 M0 (List.mem_cons_of_mem _ hM0) hEq0)))
        · have hLNx2_pos : 0 < LN0.x2 := not_le.mp hLNx2
          -- Build `LN` with `LN.rob = w`, `LN.x1 = 0`, `LP.t2 ≤ LN.t1`, `LP.x2 ≤ v_w * (LN.t1 -
          -- LP.t2)`.
          have hLN_ex : ∃ LN : RelayLeg n,
              LN.rob = w ∧ LN.x1 = 0 ∧ LN.x2 = LN0.x2 ∧ LN.t2 = LN0.t2 ∧
              ValidLeg (reflectRobots r) LN ∧
              LP.t2 ≤ LN.t1 ∧ LP.x2 ≤ (r w).speed * (LN.t1 - LP.t2) := by
            by_cases hk0 : kW.val = 0
            · -- `LP.t2 = cPos.tEnd kW ≤ cNeg.tEnd 0 = LN0.t2`, `LP.x2 ≥ 0`, `LN0.x2 > 0`.
              have hvw := (r w).speed_pos
              have hlip := (s.speed_bound w).dist_le_mul (cNeg.tEnd 0) (cPos.tEnd kW)
              rw [Real.dist_eq, Real.dist_eq, Robot.coe_nnSpeed,
                abs_of_nonneg (sub_nonneg.mpr hbefore)] at hlip
              have hsum : LP.x2 + LN0.x2 ≤ (r w).speed * (LN0.t2 - LP.t2) := by
                have h1 := (abs_le.mp hlip).1
                rw [hLP_t2_eq, hLN0_t2_eq, hLP_x2_eq, hLN0_x2_eq]; linarith
              set tMid := LP.t2 + LP.x2 / (r w).speed
              have htMid_ge : LP.t2 ≤ tMid := by
                have hx2_nn := (hP_nn LP (List.mem_append_right _ List.mem_cons_self)).2
                simp only [tMid]; linarith [div_nonneg hx2_nn hvw.le]
              have htMid_le : tMid ≤ LN0.t2 := by
                simp only [tMid]
                have h1 : LP.x2 / (r w).speed ≤ LN0.t2 - LP.t2 :=
                  (div_le_iff₀ hvw).mpr (by linarith)
                linarith
              let LN : RelayLeg n := { rob := w, t1 := tMid, t2 := LN0.t2, x1 := 0, x2 := LN0.x2 }
              have hLN_v : ValidLeg (reflectRobots r) LN := by
                have hLP_v :=
                  validLeg_iff.mp (hP.leg_valid (List.mem_append_right _ List.mem_cons_self))
                rw [validLeg_iff]
                refine ⟨le_trans (le_trans hLP_v.1 hLP_v.2.1) htMid_ge, htMid_le, ?_, ?_⟩
                · simp only [LN, reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed,
                    zero_sub, neg_neg]
                  have htri : |(r w).pos| ≤ |LP.x2| + |LP.x2 - (r w).pos| := by
                    simpa using abs_sub_le (0 : ℝ) LP.x2 (r w).pos
                  have hLP_tri : |LP.x2 - (r w).pos| ≤ |LP.x2 - LP.x1| + |LP.x1 - (r w).pos| := by
                    simpa using abs_sub_le LP.x2 LP.x1 (r w).pos
                  have hLP_w := hLP_rob ▸ hLP_v.2.2.1
                  have hLP_m := hLP_rob ▸ hLP_v.2.2.2
                  have hmul : (r w).speed * (tMid - LP.t2) = LP.x2 := by
                    simp only [tMid]; field_simp [hvw.ne']; ring
                  have hx2_nn := (hP_nn LP (List.mem_append_right _ List.mem_cons_self)).2
                  rw [abs_of_nonneg hx2_nn] at htri
                  linarith
                · simp only [LN, reflectRobots_apply, Robot.reflect_speed, sub_zero,
                    abs_of_pos hLNx2_pos]
                  have hmul : (r w).speed * (tMid - LP.t2) = LP.x2 := by
                    simp only [tMid]; field_simp [hvw.ne']; ring
                  linarith
              refine ⟨LN, rfl, rfl, rfl, rfl, hLN_v, htMid_ge, ?_⟩
              simp only [LN, tMid]; field_simp [hvw.ne']; ring_nf; exact le_rfl
            · -- `0 < kW.val`: `cPos.tEnd kW ≤ cNeg.tStart 0` directly!
              have hle_t : LP.t2 ≤ LN0.t1 := by
                rw [hLP_t2_eq, hLN0_t1_eq]; exact hstrict_order (Nat.pos_of_ne_zero hk0)
              have hlip := (s.speed_bound w).dist_le_mul (cNeg.tStart 0) (cPos.tEnd kW)
              rw [Real.dist_eq, Real.dist_eq, Robot.coe_nnSpeed,
                abs_of_nonneg (sub_nonneg.mpr (hstrict_order (Nat.pos_of_ne_zero hk0)))] at hlip
              have h0 : s.traj w (cNeg.tStart 0) = 0 := by
                have hc0 := cNeg.start_at_zero
                simp only [Schedule.reflect_traj, neg_eq_zero] at hc0
                rw [hshared]; exact hc0
              have hbx : LP.x2 ≤ (r w).speed * (LN0.t1 - LP.t2) := by
                rw [h0, zero_sub, abs_neg] at hlip
                rw [hLP_t2_eq, hLN0_t1_eq, hLP_x2_eq]
                exact le_trans (le_abs_self _) hlip
              exact ⟨LN0, hLN0_rob, hxLN0, rfl, rfl, hLN0_leg, hle_t, hbx⟩
          obtain ⟨LN, hLN_rob, hLN_x1, hLN_x2, hLN_t2, hLN_leg, hbt, hbx⟩ := hLN_ex
          -- Split on whether all legs in `B_out` have positive initial position.
          by_cases hB_all_pos : ∀ L ∈ B_out, 0 < (r L.rob).pos
          · by_cases hw_nn : 0 ≤ (r w).pos
            · exact shared_one_dir_complete hP hcPos_le hP_nd hLP_rob
                (hP_nn LP (List.mem_append_right _ List.mem_cons_self))
                (fun L hL ↦ hP_nn L (List.mem_append_right _ (List.mem_cons_of_mem _ hL)))
                hB_all_pos (fun _ ↦ hw_nn) hLN_rob hLN_x1 hLN_leg
                (hLN_x2.symm ▸ hLN_t2.symm ▸ hpostN) hcNeg_le hpostN_neg hbt hbx
                (fun L hL M hM hEq ↦ by
                  obtain ⟨L0, hL0, hLL0, _⟩ := hP_sub L hL
                  rcases List.mem_cons.mp hM with rfl | hM'
                  · exact hEq.trans hLN_rob
                  · exact hLL0.trans (hdisj0 L0 hL0 M (List.mem_cons_of_mem _ hM')
                      (hLL0.symm.trans hEq)))
            · -- `(r w).pos < 0`: drop `A_in` and start `LP'` at `(0, -(r w).pos / (r w).speed)`.
              have hpw_neg : (r w).pos < 0 := not_le.mp hw_nn
              have hvw := (r w).speed_pos
              have hLP_leg := hP.leg_valid (List.mem_append_right _ List.mem_cons_self)
              have hLPv := validLeg_iff.mp hLP_leg
              have hLP_nn' := hP_nn LP (List.mem_append_right _ List.mem_cons_self)
              set t0w := -(r w).pos / (r w).speed
              have ht0w_nn : 0 ≤ t0w := div_nonneg (by linarith) hvw.le
              have hLP_bd : -(r w).pos + LP.x2 ≤ (r w).speed * LP.t2 := by
                have h1 := (abs_le.mp (hLP_rob ▸ hLPv.2.2.1)).2
                have h2 := (abs_le.mp (hLP_rob ▸ hLPv.2.2.2)).2
                linarith
              have ht0w_le : t0w ≤ LP.t2 := (div_le_iff₀ hvw).mpr (by linarith)
              let LP' : RelayLeg n := { rob := w, t1 := t0w, t2 := LP.t2, x1 := 0, x2 := LP.x2 }
              have hLP' : ValidLeg r LP' := by
                rw [validLeg_iff]
                refine ⟨ht0w_nn, ht0w_le, ?_, ?_⟩
                · simp only [LP', zero_sub, abs_neg, abs_of_neg hpw_neg, t0w]
                  rw [mul_div_cancel₀ _ hvw.ne']
                · simp only [LP', sub_zero, abs_of_nonneg hLP_nn'.2]
                  have hmul : (r w).speed * t0w = -(r w).pos := by
                    simp only [t0w]; field_simp [hvw.ne']
                  linarith
              -- Extract `ValidPlan r B_out LP.x2 LP.t2 1 cPos.endTime` from `hP`.
              have hB_plan : ValidPlan r B_out LP.x2 LP.t2 1 cPos.endTime := by
                have haux : ∀ {p : List (RelayLeg n)} {xA tA : ℝ},
                    ValidPlan r (p ++ LP :: B_out) xA tA 1 cPos.endTime →
                    ValidPlan r B_out LP.x2 LP.t2 1 cPos.endTime := by
                  intro p
                  induction p with
                  | nil => intro _ _ hp; cases hp with | cons _ _ _ hB => exact hB
                  | cons _ _ ih => intro _ _ hp; cases hp with | cons _ _ _ ht => exact ih ht
                exact haux hP
              have hnd' : (([] ++ LP' :: B_out).map (fun L : RelayLeg n ↦ L.rob)).Nodup := by
                rw [List.map_append, List.nodup_append] at hP_nd
                simpa [LP', hLP_rob] using hP_nd.2.1
              exact shared_one_dir_complete (A_in := []) (LP := LP') (.cons rfl rfl hLP' hB_plan)
                hcPos_le hnd' rfl ⟨le_rfl, hLP_nn'.2⟩
                (fun L hL ↦ hP_nn L (List.mem_append_right _ (List.mem_cons_of_mem _ hL)))
                hB_all_pos (fun h ↦ False.elim (h rfl)) hLN_rob hLN_x1 hLN_leg
                (hLN_x2.symm ▸ hLN_t2.symm ▸ hpostN) hcNeg_le hpostN_neg hbt hbx
                (fun (L : RelayLeg n) hL M hM hEq ↦ by
                  rcases List.mem_cons.mp hL with rfl | hL'
                  · exact rfl
                  · obtain ⟨L0, hL0, hLL0, _⟩ :=
                      hP_sub L (List.mem_append_right _ (List.mem_cons_of_mem _ hL'))
                    rcases List.mem_cons.mp hM with rfl | hM'
                    · exact hEq.trans hLN_rob
                    · exact hLL0.trans (hdisj0 L0 hL0 M (List.mem_cons_of_mem _ hM')
                        (hLL0.symm.trans hEq)))
          · -- Some leg `K ∈ B_out` has `(r K.rob).pos ≤ 0`! Then `K` + suffix of `B_out` after `K`
            -- gives a `w`-free plan from `0` to `1` -> DISJOINT!
            push Not at hB_all_pos
            obtain ⟨K, hK_in, hKp⟩ := hB_all_pos
            have hB_plan : ValidPlan r B_out LP.x2 LP.t2 1 cPos.endTime := by
              have haux : ∀ {p : List (RelayLeg n)} {xA tA : ℝ},
                  ValidPlan r (p ++ LP :: B_out) xA tA 1 cPos.endTime →
                  ValidPlan r B_out LP.x2 LP.t2 1 cPos.endTime := by
                intro p
                induction p with
                | nil => intro _ _ hp; cases hp with | cons _ _ _ hB => exact hB
                | cons _ _ ih => intro _ _ hp; cases hp with | cons _ _ _ ht => exact ih ht
              exact haux hP
            have hsplitK : ∀ (q : List (RelayLeg n)) (xA tA : ℝ),
                ValidPlan r q xA tA 1 cPos.endTime → K ∈ q →
                ∃ suf : List (RelayLeg n), ValidLeg r K ∧ ValidPlan r suf K.x2 K.t2 1 cPos.endTime ∧
                  ∀ L ∈ suf, L ∈ q := by
              intro q
              induction q with
              | nil => intro _ _ _ hm; cases hm
              | cons A tl ih =>
                intro xA tA hq hKm
                cases hq with
                | cons _ _ hA htl =>
                  rcases List.mem_cons.mp hKm with rfl | hKm'
                  · exact ⟨tl, hA, htl, fun L hL ↦ List.mem_cons_of_mem _ hL⟩
                  · obtain ⟨suf, hKv, hsuf, hsubS⟩ := ih A.x2 A.t2 htl hKm'
                    exact ⟨suf, hKv, hsuf, fun L hL ↦ List.mem_cons_of_mem _ (hsubS L hL)⟩
            obtain ⟨sufK, hKv, hsufK, hsubK⟩ := hsplitK B_out LP.x2 LP.t2 hB_plan hK_in
            have hKv' := validLeg_iff.mp hKv
            have hvK := (r K.rob).speed_pos
            have hKnn := hP_nn K (List.mem_append_right _ (List.mem_cons_of_mem _ hK_in))
            set t0K := -(r K.rob).pos / (r K.rob).speed
            have ht0K_nn : 0 ≤ t0K := div_nonneg (by linarith) hvK.le
            have hKbd : -(r K.rob).pos + K.x2 ≤ (r K.rob).speed * K.t2 := by
              have h1 := (abs_le.mp hKv'.2.2.1).2; have h2 := (abs_le.mp hKv'.2.2.2).2; linarith
            have ht0K_le : t0K ≤ K.t2 := (div_le_iff₀ hvK).mpr (by linarith)
            let K' : RelayLeg n := { rob := K.rob, t1 := t0K, t2 := K.t2, x1 := 0, x2 := K.x2 }
            have hK' : ValidLeg r K' := by
              rw [validLeg_iff]
              refine ⟨ht0K_nn, ht0K_le, ?_, ?_⟩
              · simp only [K', zero_sub, abs_neg, abs_of_nonpos hKp, t0K]
                rw [mul_div_cancel₀ _ hvK.ne']
              · simp only [K', sub_zero, abs_of_nonneg hKnn.2]
                have hmul : (r K.rob).speed * t0K = -(r K.rob).pos := by
                  simp only [t0K]; field_simp [hvK.ne']
                linarith
            exact disjoint_plans_complete (.cons rfl rfl hK' hsufK)
              (.cons hxLN0 htLN0 hLN0_leg hpostN) hcPos_le hcNeg_le (fun L hL M hM hEq ↦ by
                have hLB : ∃ B ∈ B_out, B.rob = L.rob := by
                  rcases List.mem_cons.mp hL with rfl | hL'
                  · exact ⟨K, hK_in, rfl⟩
                  · exact ⟨L, hsubK L hL', rfl⟩
                obtain ⟨B, hB, hBL⟩ := hLB
                have hBne : B.rob ≠ w := by
                  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hP_nd
                  exact fun hEq' ↦ hP_nd.2.1.1 (List.mem_map.mpr ⟨B, hB, hEq'.trans hLP_rob.symm⟩)
                obtain ⟨L0, hL0, hBL0, _⟩ :=
                  hP_sub B (List.mem_append_right _ (List.mem_cons_of_mem _ hB))
                exact hBne (hBL0.trans (hdisj0 L0 hL0 M hM (hBL0.symm.trans (hBL.trans hEq)))))
  · -- `w` was dropped by `validPlan_drop_before_zero`: `legsP` and `legsN0` are DISJOINT!
    exact disjoint_plans_complete hP hN0 hcPos_le hcNeg_le (fun L hL M hM hEq ↦ by
      obtain ⟨L0, hL0, hLL0, _⟩ := hP_sub L hL
      exact hw_in_P ⟨L, hL, hLL0.trans (hdisj0 L0 hL0 M hM (hLL0.symm.trans hEq))⟩)

/-- Completeness of `canBroadcastAlg`: if there exists a valid Lipschitz `Schedule r` solving
Broadcast by deadline `T`, then `(canBroadcastAlg r T).ret = true`. -/
theorem canBroadcastAlg_complete {n : ℕ} {r : Fin n → Robot} {T : ℝ}
    (h : ∃ s : Schedule r, SolvesBroadcast s T) :
    (canBroadcastAlg r T).ret = true := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨cPos, cNeg, hcPos_pos, hcPos_le, hcNeg_pos, hcNeg_le, hinjPos, hinjNeg,
    hnzPos, hnzNeg, hinitPos, hinitNeg, hsub⟩ := lemma_b_helper_of_schedule hs
  by_cases hshared : ∃ (k : Fin (cPos.len + 1)) (j : Fin (cNeg.len + 1)), cPos.rob k = cNeg.rob j
  · obtain ⟨kW, jW, hkj⟩ := hshared
    have hnot_both : kW.val = 0 ∨ jW.val = 0 := by
      by_contra h
      push Not at h
      have h1 := hinitPos kW (Nat.pos_of_ne_zero h.1)
      have h2 := hinitNeg jW (Nat.pos_of_ne_zero h.2)
      rw [hkj] at h1; linarith
    -- Helper: strict ordering when `0 < k.val` and `cPos.rob k = cNeg.rob 0`.
    have horder_pos : ∀ (k : Fin (cPos.len + 1)), 0 < k.val → cPos.rob k = cNeg.rob 0 →
        cPos.tEnd k < cNeg.tStart 0 := by
      intro k hk heq
      by_contra hle
      have h0 : s.traj (cPos.rob k) (cNeg.tStart 0) = 0 := by
        rw [heq]
        have hc := cNeg.start_at_zero
        simp only [Schedule.reflect_traj, neg_eq_zero] at hc; exact hc
      exact hnzPos k hk (cNeg.tStart 0) ⟨cNeg.start_nonneg, not_lt.mp hle⟩ h0
    have horder_neg : ∀ (j : Fin (cNeg.len + 1)), 0 < j.val → cNeg.rob j = cPos.rob 0 →
        cNeg.tEnd j < cPos.tStart 0 := by
      intro j hj heq
      by_contra hle
      have h0 : s.traj (cNeg.rob j) (cPos.tStart 0) = 0 := by
        rw [heq]; exact cPos.start_at_zero
      exact hnzNeg j hj (cPos.tStart 0) ⟨cPos.start_nonneg, not_lt.mp hle⟩ h0
    -- Symmetry helper: apply `shared_chains_complete` to `s.reflect` (`reflectRobots r`).
    have hsymm : ∀ {j : Fin (cNeg.len + 1)}, cNeg.rob j = cPos.rob 0 →
        cNeg.tEnd j ≤ cPos.tEnd 0 → (0 < j.val → cNeg.tEnd j ≤ cPos.tStart 0) →
        (canBroadcastAlg r T).ret = true := by
      intro j hj hbef hstr
      have halg_ref : (canBroadcastAlg (reflectRobots r) T).ret = true →
          (canBroadcastAlg r T).ret = true := by
        rw [canBroadcastAlg_ret_iff, canBroadcastAlg_ret_iff, reflectRobots_reflectRobots]
        exact Or.symm
      apply halg_ref
      let cPos' : RelayChain s.reflect.reflect := {
        len := cPos.len
        rob := cPos.rob
        tStart := cPos.tStart
        tEnd := cPos.tEnd
        start_nonneg := cPos.start_nonneg
        leg_le := cPos.leg_le
        time_link := cPos.time_link
        start_at_zero := by simp [Schedule.reflect_traj, cPos.start_at_zero]
        pos_link := fun i ↦ by simp [Schedule.reflect_traj, cPos.pos_link i] }
      have h1 : s.reflect.traj cNeg.lastRobot cNeg.endTime = 1 := by
        simp [Schedule.reflect_traj, hcNeg_pos]
      have h2 : s.reflect.traj cPos'.lastRobot cPos'.endTime = -1 := by
        rw [Schedule.reflect_traj]
        exact congrArg Neg.neg hcPos_pos
      have hinitP' : ∀ k : Fin (cPos'.len + 1), 0 < k.val →
          (reflectRobots r (cPos'.rob k)).pos < 0 := fun k hk ↦ by
        simp only [reflectRobots_apply, Robot.reflect_pos]; linarith [hinitPos k hk]
      have hsub' : Set.Subsingleton
          {u : Fin n | (∃ k, cNeg.rob k = u) ∧ (∃ k', cPos'.rob k' = u)} := fun u hu v hv ↦
        hsub ⟨hu.2, hu.1⟩ ⟨hv.2, hv.1⟩
      exact shared_chains_complete h1 hcNeg_le h2 hcPos_le hinjNeg hinjPos hinitP' hsub'
        hj hbef hstr
    rcases hnot_both with hk0 | hj0
    · have hkW0 : kW = 0 := Fin.ext hk0
      subst hkW0
      by_cases hj_pos : jW.val = 0
      · have hjW0 : jW = 0 := Fin.ext hj_pos
        subst hjW0
        rcases le_total (cPos.tEnd 0) (cNeg.tEnd 0) with hle | hle
        · exact shared_chains_complete hcPos_pos hcPos_le hcNeg_pos hcNeg_le hinjPos hinjNeg
            hinitNeg hsub hkj hle (fun h0 ↦ by simp at h0)
        · exact hsymm hkj.symm hle (fun h0 ↦ by simp at h0)
      · have hj_gt : 0 < jW.val := Nat.pos_of_ne_zero hj_pos
        have hlt := horder_neg jW hj_gt hkj.symm
        exact hsymm hkj.symm (le_trans hlt.le (cPos.leg_le 0)) (fun _ ↦ hlt.le)
    · have hjW0 : jW = 0 := Fin.ext hj0
      subst hjW0
      by_cases hk_pos : kW.val = 0
      · have hkW0 : kW = 0 := Fin.ext hk_pos
        subst hkW0
        rcases le_total (cPos.tEnd 0) (cNeg.tEnd 0) with hle | hle
        · exact shared_chains_complete hcPos_pos hcPos_le hcNeg_pos hcNeg_le hinjPos hinjNeg
            hinitNeg hsub hkj hle (fun h0 ↦ by simp at h0)
        · exact hsymm hkj.symm hle (fun h0 ↦ by simp at h0)
      · have hk_gt : 0 < kW.val := Nat.pos_of_ne_zero hk_pos
        have hlt := horder_pos kW hk_gt hkj
        exact shared_chains_complete hcPos_pos hcPos_le hcNeg_pos hcNeg_le hinjPos hinjNeg
          hinitNeg hsub hkj (le_trans hlt.le (cNeg.leg_le 0)) (fun _ ↦ hlt.le)
  · -- Completely robot-disjoint chains: convert directly to disjoint `ValidPlan`s!
    obtain ⟨legsP, hP, hP_map, _⟩ := relayChain_to_validPlan cPos
    obtain ⟨legsN, hN, hN_map, _⟩ := relayChain_to_validPlan cNeg
    rw [hcPos_pos] at hP
    have hcNeg_ref : s.reflect.traj cNeg.lastRobot cNeg.endTime = 1 := by
      simp only [Schedule.reflect_traj, hcNeg_pos]; norm_num
    rw [hcNeg_ref] at hN
    exact disjoint_plans_complete hP hN hcPos_le hcNeg_le (fun L hL M hM hEq ↦ by
      have hL' : L.rob ∈ (List.finRange (cPos.len + 1)).map cPos.rob := by
        rw [← hP_map]; exact List.mem_map.mpr ⟨L, hL, rfl⟩
      have hM' : M.rob ∈ (List.finRange (cNeg.len + 1)).map cNeg.rob := by
        rw [← hN_map]; exact List.mem_map.mpr ⟨M, hM, rfl⟩
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hL'
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hM'
      exact hshared ⟨k, j, hk.trans (hEq.trans hj.symm)⟩)

/-- Exact soundness and completeness of the `O(n^2)` Broadcast decision algorithm `canBroadcastAlg`
on `OnSymmInterval r`. -/
theorem canBroadcastAlg_iff {n : ℕ} {r : Fin n → Robot} {T : ℝ}
    (hseg : OnSymmInterval r) :
    (canBroadcastAlg r T).ret = true ↔ ∃ s : Schedule r, SolvesBroadcast s T :=
  ⟨canBroadcastAlg_sound hseg, canBroadcastAlg_complete⟩

end Papers.arxiv_2105_03545
