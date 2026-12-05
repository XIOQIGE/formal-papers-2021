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

public import Papers.arxiv_2105_03545.BroadcastDecisionSound

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Broadcast Decision Completeness Foundations: Disjoint Plans and BPE Curves

This module develops the geometric foundations for completeness of the `O(n^2)` Broadcast decision
procedure `canBroadcastAlg` (`BroadcastDecision.lean`): plan canonicalization
(`validPlan_drop_before_zero`), disjoint-schedule completeness (`disjoint_plans_complete`),
piecewise-linear BPE curves (`bpeCurve`, `bpeChain_curve_lower`), and the unified IVT crossing
lemma (`bpeChain_cross_or_disjoint`).

## Main definitions

- `bpeCurve`: continuous piecewise-linear space-time curve of a full-speed rightward `ValidPlan`.

## Main results

- `validPlan_drop_before_zero`: drops legs before the last crossing of `0`.
- `disjoint_plans_complete`: completeness for any pair of robot-disjoint `ValidPlan`s.
- `bpeChain_curve_lower`: every nonnegative strictly-increasing-speed plan lies above `bpeCurve`.
- `bpeChain_cross_or_disjoint`: unified IVT crossing dichotomy against `bpeChain`.
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Part 1: Plan Canonicalization and Disjoint-Schedule Completeness -/

/-- Drop all legs before the last crossing of `0` in any `ValidPlan` reaching `(1, tEnd)`,
leaving a `ValidPlan` from `0` to `(1, tEnd)` whose every leg satisfies `0 ≤ L.x1 ∧ 0 ≤ L.x2`,
whose legs are a suffix (with the head cut at `x1 = 0` if needed), and preserving `Nodup`. -/
theorem validPlan_drop_before_zero_aux {n : ℕ} {r : Fin n → Robot} {tEnd : ℝ} :
    ∀ {l : List (RelayLeg n)} {xA tA : ℝ},
      ValidPlan r l xA tA 1 tEnd →
      (xA ≤ 0 ∨ ¬∀ M ∈ l, 0 ≤ M.x1 ∧ 0 ≤ M.x2) →
      ∃ (l' : List (RelayLeg n)) (t₀' : ℝ),
        ValidPlan r l' 0 t₀' 1 tEnd ∧
        (∀ L ∈ l', 0 ≤ L.x1 ∧ 0 ≤ L.x2) ∧
        (∀ L ∈ l', ∃ M ∈ l, L.rob = M.rob ∧ L.t2 = M.t2 ∧ L.x2 = M.x2 ∧ M.t1 ≤ L.t1) ∧
        ((l.map (·.rob)).Nodup → (l'.map (·.rob)).Nodup)
  | [], _, _, hp, hneed => by
    cases hp with
    | nil hx _ _ =>
      rcases hneed with hx0 | hnot
      · linarith
      · exact False.elim (hnot fun _ hm ↦ nomatch hm)
  | L :: rest, _, _, hp, hneed => by
    cases hp with
    | cons hxL htL hlegL hrest =>
      by_cases hrest_nn : ∀ M ∈ rest, 0 ≤ M.x1 ∧ 0 ≤ M.x2
      · have hLx2_nn : 0 ≤ L.x2 := by
          cases hrest with
          | nil hx _ _ => linarith
          | cons hxM _ _ _ => rw [← hxM]; exact (hrest_nn _ List.mem_cons_self).1
        have hLx1_le : L.x1 ≤ 0 := by
          rcases hneed with hxA | hnot
          · exact hxL ▸ hxA
          · by_contra hgt
            exact hnot fun M hM ↦ by
              rcases List.mem_cons.mp hM with rfl | hM'
              · exact ⟨(not_le.mp hgt).le, hLx2_nn⟩
              · exact hrest_nn M hM'
        have hL := validLeg_iff.mp hlegL
        have hv := (r L.rob).speed_pos
        have hmove : L.x2 - L.x1 ≤ (r L.rob).speed * (L.t2 - L.t1) := (abs_le.mp hL.2.2.2).2
        set t' := L.t1 + (-L.x1) / (r L.rob).speed
        have ht1_le : L.t1 ≤ t' := by
          simp only [t']; linarith [div_nonneg (show 0 ≤ -L.x1 by linarith) hv.le]
        have ht'_le : t' ≤ L.t2 := by
          simp only [t']
          have hdiv : (-L.x1) / (r L.rob).speed ≤ L.t2 - L.t1 := by
            rw [div_le_iff₀ hv]; linarith
          linarith
        let L' : RelayLeg n := { rob := L.rob, t1 := t', t2 := L.t2, x1 := 0, x2 := L.x2 }
        have hL' : ValidLeg r L' := by
          rw [validLeg_iff]
          refine ⟨le_trans hL.1 ht1_le, ht'_le, ?_, ?_⟩
          · simp only [L']
            have hdiff : 0 - L.x1 = (r L.rob).speed * (t' - L.t1) := by
              simp only [t']; field_simp [hv.ne']; ring
            have htri : |0 - (r L.rob).pos| ≤ |0 - L.x1| + |L.x1 - (r L.rob).pos| := by
              simpa using abs_sub_le (0 : ℝ) L.x1 (r L.rob).pos
            rw [hdiff, abs_of_nonneg (mul_nonneg hv.le (sub_nonneg.mpr ht1_le))] at htri
            linarith [hL.2.2.1]
          · simp only [L', sub_zero, abs_of_nonneg hLx2_nn]
            have hmul : (r L.rob).speed * (t' - L.t1) = -L.x1 := by
              simp only [t']; field_simp [hv.ne']; ring
            linarith
        refine ⟨L' :: rest, t', .cons rfl rfl hL' hrest, ?_, ?_, ?_⟩
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hA'
          · exact ⟨le_rfl, hLx2_nn⟩
          · exact hrest_nn A hA'
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hA'
          · exact ⟨L, List.mem_cons_self, rfl, rfl, rfl, ht1_le⟩
          · exact ⟨A, List.mem_cons_of_mem _ hA', rfl, rfl, rfl, le_rfl⟩
        · intro hnd; simpa [L'] using hnd
      · obtain ⟨l', t₀', hp', hnn', hsub', hnd'⟩ :=
          validPlan_drop_before_zero_aux hrest (Or.inr hrest_nn)
        refine ⟨l', t₀', hp', hnn', ?_, ?_⟩
        · intro A hA
          obtain ⟨M, hM, hinfo⟩ := hsub' A hA
          exact ⟨M, List.mem_cons_of_mem _ hM, hinfo⟩
        · intro hnd
          rw [List.map_cons, List.nodup_cons] at hnd
          exact hnd' hnd.2

/-- Drop all legs before the last crossing of `0` in a `ValidPlan` starting at `0`. -/
theorem validPlan_drop_before_zero {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {t₀ tEnd : ℝ} (hplan : ValidPlan r legs 0 t₀ 1 tEnd) :
    ∃ (legs' : List (RelayLeg n)) (t₀' : ℝ),
      ValidPlan r legs' 0 t₀' 1 tEnd ∧
      (∀ L ∈ legs', 0 ≤ L.x1 ∧ 0 ≤ L.x2) ∧
      (∀ L ∈ legs', ∃ M ∈ legs, L.rob = M.rob ∧ L.t2 = M.t2 ∧ L.x2 = M.x2 ∧ M.t1 ≤ L.t1) ∧
      ((legs.map (·.rob)).Nodup → (legs'.map (·.rob)).Nodup) :=
  validPlan_drop_before_zero_aux hplan (Or.inl le_rfl)

/-- Split a nonempty nonnegative `ValidPlan` at the last leg `K` with `(r K.rob).pos ≤ 0`. -/
private theorem validPlan_split_last_nonpos {n : ℕ} {r : Fin n → Robot} {tEnd : ℝ} :
    ∀ {l : List (RelayLeg n)} {x₀ t₀ : ℝ},
      ValidPlan r l x₀ t₀ 1 tEnd →
      (∀ L ∈ l, 0 < (r L.rob).pos) ∨
      ∃ (K : RelayLeg n) (post : List (RelayLeg n)),
        K ∈ l ∧ (r K.rob).pos ≤ 0 ∧
        ValidLeg r K ∧ ValidPlan r post K.x2 K.t2 1 tEnd ∧
        (∀ L ∈ post, L ∈ l ∧ 0 < (r L.rob).pos)
  | [], _, _, _ => Or.inl (fun _ hm ↦ nomatch hm)
  | L :: rest, _, _, hp => by
    cases hp with
    | cons _ _ hleg hrest =>
      rcases validPlan_split_last_nonpos hrest with hpos | ⟨K, post, hKm, hKp, hKv, hpost, hpm⟩
      · by_cases hLp : (r L.rob).pos ≤ 0
        · exact Or.inr ⟨L, rest, List.mem_cons_self, hLp, hleg, hrest,
            fun M hM ↦ ⟨List.mem_cons_of_mem _ hM, hpos M hM⟩⟩
        · exact Or.inl fun M hM ↦ by
            rcases List.mem_cons.mp hM with rfl | hM'
            · exact not_le.mp hLp
            · exact hpos M hM'
      · exact Or.inr ⟨K, post, List.mem_cons_of_mem _ hKm, hKp, hKv, hpost,
          fun M hM ↦ ⟨List.mem_cons_of_mem _ (hpm M hM).1, (hpm M hM).2⟩⟩

/-- Canonicalize any `ValidPlan` from `0` to `(1, tEnd)` into either:
- a strictly-increasing-speed plan using only robots with `0 ≤ (r ·).pos`, or
- a robot `k` with `(r k).pos < 0` handing off to a strictly-increasing-speed suffix `post` using
  only robots with `0 < (r ·).pos` and speed `> (r k).speed`, with
  `(-(r k).pos + xP) / v_k ≤ tP`. -/
private theorem validPlan_canonical_pos {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {t₀ tEnd : ℝ} (hplan : ValidPlan r legs 0 t₀ 1 tEnd) :
    (∃ (legs' : List (RelayLeg n)) (t₀' : ℝ),
      ValidPlan r legs' 0 t₀' 1 tEnd ∧
      (∀ L ∈ legs', (∃ M ∈ legs, L.rob = M.rob) ∧ 0 ≤ (r L.rob).pos) ∧
      (legs'.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·)) ∨
    (∃ (k : Fin n) (post : List (RelayLeg n)) (xP tP : ℝ),
      (∃ M ∈ legs, M.rob = k) ∧ (r k).pos < 0 ∧
      ValidPlan r post xP tP 1 tEnd ∧
      (-(r k).pos + xP) / (r k).speed ≤ tP ∧
      (∀ L ∈ post, (∃ M ∈ legs, L.rob = M.rob) ∧ 0 < (r L.rob).pos ∧
        (r k).speed < (r L.rob).speed) ∧
      (post.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·)) := by
  obtain ⟨l₁, t₁, hplan₁, hnn₁, hsub₁, _⟩ := validPlan_drop_before_zero hplan
  rcases validPlan_split_last_nonpos hplan₁ with hall_pos | ⟨K, post, hKm, hKp, hKv, hpost, hpm⟩
  · obtain ⟨legs', hplan', hsub', hstrict'⟩ := validPlan_strict_speeds hplan₁
    refine Or.inl ⟨legs', t₁, hplan', ?_, hstrict'⟩
    intro L hL
    obtain ⟨A, hA, hLA⟩ := hsub' L hL
    obtain ⟨M, hM, hAM, _⟩ := hsub₁ A hA
    exact ⟨⟨M, hM, hLA.trans hAM⟩, (hLA ▸ hall_pos A hA).le⟩
  · rcases eq_or_lt_of_le hKp with hK0 | hKneg
    · -- `(r K.rob).pos = 0`: `K` can start directly at `(0, 0)` and carry to `(K.x2, K.t2)`.
      have hKv' := validLeg_iff.mp hKv
      let K' : RelayLeg n := { rob := K.rob, t1 := 0, t2 := K.t2, x1 := 0, x2 := K.x2 }
      have hK' : ValidLeg r K' := by
        rw [validLeg_iff]
        refine ⟨le_rfl, le_trans hKv'.1 hKv'.2.1, by simp [K', hK0], ?_⟩
        simp only [K', sub_zero]
        have htri : |K.x2| ≤ |K.x2 - K.x1| + |K.x1 - (r K.rob).pos| := by
          rw [hK0, sub_zero]; simpa using abs_sub_le K.x2 K.x1 0
        linarith [hKv'.2.2.1, hKv'.2.2.2]
      obtain ⟨legs', hplan', hsub', hstrict'⟩ :=
        validPlan_strict_speeds (.cons rfl rfl hK' hpost)
      refine Or.inl ⟨legs', 0, hplan', ?_, hstrict'⟩
      intro L hL
      obtain ⟨A, hA, hLA⟩ := hsub' L hL
      rcases List.mem_cons.mp hA with rfl | hA'
      · obtain ⟨M, hM, hKM, _⟩ := hsub₁ K hKm
        exact ⟨⟨M, hM, hLA.trans hKM⟩, by rw [hLA]; simp [K', hK0]⟩
      · obtain ⟨M, hM, hAM, _⟩ := hsub₁ A (hpm A hA').1
        exact ⟨⟨M, hM, hLA.trans hAM⟩, (hLA ▸ (hpm A hA').2).le⟩
    · -- `(r K.rob).pos < 0`: simplify `post` to strictly increasing speeds, absorb legs `≤ v_K`.
      obtain ⟨post', hpost', hsubP, hstrictP⟩ := validPlan_strict_speeds hpost
      have hKv' := validLeg_iff.mp hKv
      have hvK := (r K.rob).speed_pos
      have hK_bound : -(r K.rob).pos + K.x2 ≤ (r K.rob).speed * K.t2 := by
        have h1 := (abs_le.mp hKv'.2.2.1).2
        have h2 := (abs_le.mp hKv'.2.2.2).2
        linarith
      -- Absorb any prefix of `post'` whose speed is `≤ (r K.rob).speed`.
      have habs : ∀ (q : List (RelayLeg n)) (xQ tQ : ℝ),
          ValidPlan r q xQ tQ 1 tEnd →
          -(r K.rob).pos + xQ ≤ (r K.rob).speed * tQ →
          (∀ L ∈ q, (∃ M ∈ legs, L.rob = M.rob) ∧ 0 < (r L.rob).pos) →
          (q.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) →
          ∃ (q' : List (RelayLeg n)) (xQ' tQ' : ℝ),
            ValidPlan r q' xQ' tQ' 1 tEnd ∧
            -(r K.rob).pos + xQ' ≤ (r K.rob).speed * tQ' ∧
            (∀ L ∈ q', (∃ M ∈ legs, L.rob = M.rob) ∧ 0 < (r L.rob).pos ∧
              (r K.rob).speed < (r L.rob).speed) ∧
            (q'.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·) := by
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
            by_cases hv : (r K.rob).speed < (r A.rob).speed
            · refine ⟨A :: tl, xQ, tQ, .cons hxA htA hA htl, hbd, ?_,
                by rw [List.map_cons, List.pairwise_cons]; exact hpwq⟩
              intro L hL
              rcases List.mem_cons.mp hL with rfl | hL'
              · exact ⟨(hmq L List.mem_cons_self).1, (hmq L List.mem_cons_self).2, hv⟩
              · exact ⟨(hmq L (List.mem_cons_of_mem _ hL')).1,
                  (hmq L (List.mem_cons_of_mem _ hL')).2,
                  lt_trans hv (hpwq.1 _ (List.mem_map.mpr ⟨L, hL', rfl⟩))⟩
            · have hle : (r A.rob).speed ≤ (r K.rob).speed := not_lt.mp hv
              have hAv := validLeg_iff.mp hA
              have hmove : A.x2 - A.x1 ≤ (r K.rob).speed * (A.t2 - A.t1) :=
                le_trans (abs_le.mp hAv.2.2.2).2
                  (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hAv.2.1))
              have hbd' : -(r K.rob).pos + A.x2 ≤ (r K.rob).speed * A.t2 := by
                rw [hxA, htA] at hmove; linarith
              exact ihq A.x2 A.t2 htl hbd' (fun L hL ↦ hmq L (List.mem_cons_of_mem _ hL)) hpwq.2
      have hpost'_mem : ∀ L ∈ post', (∃ M ∈ legs, L.rob = M.rob) ∧ 0 < (r L.rob).pos := by
        intro L hL
        obtain ⟨A, hA, hLA⟩ := hsubP L hL
        obtain ⟨M, hM, hAM, _⟩ := hsub₁ A (hpm A hA).1
        exact ⟨⟨M, hM, hLA.trans hAM⟩, hLA ▸ (hpm A hA).2⟩
      obtain ⟨q', xQ', tQ', hq', hbd', hmq', hpwq'⟩ :=
        habs post' K.x2 K.t2 hpost' hK_bound hpost'_mem hstrictP
      obtain ⟨MK, hMK, hKMK, _⟩ := hsub₁ K hKm
      exact Or.inr ⟨K.rob, q', xQ', tQ', ⟨MK, hMK, hKMK.symm⟩, hKneg, hq',
        (div_le_iff₀ hvK).mpr (by linarith), hmq', hpwq'⟩

/-- A strictly-increasing-speed `ValidPlan` from `0` to `(1, tEnd ≤ T)` in `ord` forces
`(bpeScan r ord T).1 ≤ 0`. -/
private theorem bpeScan_le_zero_of_plan {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    {legs : List (RelayLeg n)} {t₀ tEnd : ℝ}
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (hplan : ValidPlan r legs 0 t₀ 1 tEnd) (htEnd : tEnd ≤ T)
    (hmem : ∀ L ∈ legs, L.rob ∈ ord)
    (hstrict : (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·)) :
    (bpeScan r ord T).1 ≤ 0 := by
  by_contra hgt
  have hxPos : 0 < (bpeScan r ord T).1 := not_le.mp hgt
  -- Pick `vStar` as the minimum speed in `ord` (or `1` if `ord = []`).
  have hv_ex : ∃ vStar : ℝ, 0 < vStar ∧ ∀ i ∈ ord, vStar ≤ (r i).speed := by
    clear hsort hplan hmem hstrict hxPos hgt
    induction ord with
    | nil => exact ⟨1, one_pos, fun _ h ↦ nomatch h⟩
    | cons a tl ih =>
      obtain ⟨v, hv, hle⟩ := ih
      refine ⟨min v (r a).speed, lt_min hv (r a).speed_pos, fun i hi ↦ ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hle i hi')
  obtain ⟨vStar, hvStar_pos, hvStar_le⟩ := hv_ex
  have hlo := (bpeScan_lower hsort hT hvStar_pos hvStar_le hxPos hplan htEnd hmem hstrict).1
  linarith

/-- A crossing robot `k` with `(-(r k).pos + xP) / v_k ≤ tP` handing off to a strictly-increasing-
speed plan `post` in `ord.filter (v_k < v_·)` forces
`st.1 ≤ 0 ∨ (-(r k).pos + st.1) / v_k ≤ st.2`. -/
private theorem bpeScan_of_cross_plan {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    {k : Fin n} {post : List (RelayLeg n)} {xP tP tEnd : ℝ}
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (hplan : ValidPlan r post xP tP 1 tEnd) (htEnd : tEnd ≤ T)
    (hreach : (-(r k).pos + xP) / (r k).speed ≤ tP)
    (hmem : ∀ L ∈ post, L.rob ∈ ord ∧ (r k).speed < (r L.rob).speed)
    (hstrict : (post.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·)) :
    let st := bpeScan r (ord.filter (fun u ↦ decide ((r k).speed < (r u).speed))) T
    st.1 ≤ 0 ∨ (-(r k).pos + st.1) / (r k).speed ≤ st.2 := by
  intro st
  by_cases hx0 : st.1 ≤ 0
  · exact Or.inl hx0
  · right
    have hxPos : 0 < st.1 := not_le.mp hx0
    have hvk := (r k).speed_pos
    have hlo := bpeScan_lower (hsort.filter _) hT hvk
      (fun i hi ↦ (of_decide_eq_true (List.mem_filter.mp hi).2).le) hxPos hplan htEnd
      (fun L hL ↦ List.mem_filter.mpr ⟨(hmem L hL).1, decide_eq_true (hmem L hL).2⟩) hstrict
    have h1 := (div_le_iff₀ hvk).mp hreach
    rw [div_le_iff₀ hvk]
    linarith [hlo.2]

/-- Completeness for any pair of robot-disjoint `ValidPlan`s delivering to `+1` and `-1` by `T`. -/
theorem disjoint_plans_complete {n : ℕ} {r : Fin n → Robot} {T tP₀ tN₀ tP₁ tN₁ : ℝ}
    {legsP legsN : List (RelayLeg n)}
    (hP : ValidPlan r legsP 0 tP₀ 1 tP₁) (hN : ValidPlan (reflectRobots r) legsN 0 tN₀ 1 tN₁)
    (hP_le : tP₁ ≤ T) (hN_le : tN₁ ≤ T)
    (hdisj : ∀ L ∈ legsP, ∀ M ∈ legsN, L.rob ≠ M.rob) :
    (canBroadcastAlg r T).ret = true := by
  have hT : 0 ≤ T := le_trans (le_trans hP.time_bounds.1 hP.time_bounds.2) hP_le
  -- Setup `rDesc, lDesc` for `r` and `rDesc', lDesc'` for `reflectRobots r`.
  set rList := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos))
  set lList := (List.finRange n).filter (fun i ↦ decide ((r i).pos < 0))
  set rDesc := (insSortM (speedDesc r) rList).ret
  set lDesc := (insSortM (speedDesc r) lList).ret
  have hr_perm : rDesc.Perm rList := insSortM_perm _ _
  have hl_perm : lDesc.Perm lList := insSortM_perm _ _
  have hr_mem : ∀ i : Fin n, i ∈ rDesc ↔ 0 ≤ (r i).pos := fun i ↦ by
    rw [hr_perm.mem_iff, List.mem_filter]; simp
  have hl_mem : ∀ i : Fin n, i ∈ lDesc ↔ (r i).pos < 0 := fun i ↦ by
    rw [hl_perm.mem_iff, List.mem_filter]; simp
  have hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) rList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) lList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hl_sort_ref :
      lDesc.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
    hl_sort.imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
  -- Setup reflected lists for `r' = reflectRobots r`.
  let r' := reflectRobots r
  set rList' := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r' i).pos))
  set lList' := (List.finRange n).filter (fun i ↦ decide ((r' i).pos < 0))
  set rDesc' := (insSortM (speedDesc r') rList').ret
  set lDesc' := (insSortM (speedDesc r') lList').ret
  have hr'_perm : rDesc'.Perm rList' := insSortM_perm _ _
  have hl'_perm : lDesc'.Perm lList' := insSortM_perm _ _
  have hr'_mem : ∀ i : Fin n, i ∈ rDesc' ↔ (r i).pos ≤ 0 := fun i ↦ by
    rw [hr'_perm.mem_iff, List.mem_filter]
    simp [r', reflectRobots_apply, Robot.reflect_pos]
  have hl'_mem : ∀ i : Fin n, i ∈ lDesc' ↔ 0 < (r i).pos := fun i ↦ by
    rw [hl'_perm.mem_iff, List.mem_filter]
    simp [r', reflectRobots_apply, Robot.reflect_pos]
  have hr'_sort : rDesc'.Pairwise (fun a b ↦ (r' b).speed ≤ (r' a).speed) :=
    (insSortM_pairwise (speedDesc_total r') (speedDesc_trans r') rList').imp
      (fun h ↦ (speedDesc_eq_true r' _ _).mp h)
  have hl'_sort : lDesc'.Pairwise (fun a b ↦ (r' b).speed ≤ (r' a).speed) :=
    (insSortM_pairwise (speedDesc_total r') (speedDesc_trans r') lList').imp
      (fun h ↦ (speedDesc_eq_true r' _ _).mp h)
  have hl'_sort_ref :
      lDesc'.Pairwise (fun a b ↦ (reflectRobots r' b).speed ≤ (reflectRobots r' a).speed) :=
    hl'_sort.imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
  -- Canonicalize `legsP` on `r` and `legsN` on `r' = reflectRobots r`.
  -- For `legsN`, notice we split on `(r ·).pos < 0` vs `0 ≤ (r ·).pos` by canonicalizing `legsN`
  -- on `r'` AND checking if any `w` with `(r w).pos = 0` appears in the pure `r'`-side!
  have hN_canon :
      (∃ (legsN' : List (RelayLeg n)) (tN' : ℝ),
        ValidPlan r' legsN' 0 tN' 1 tN₁ ∧
        (∀ L ∈ legsN', (∃ M ∈ legsN, L.rob = M.rob) ∧ (r L.rob).pos < 0) ∧
        (legsN'.map (fun L ↦ (r' L.rob).speed)).Pairwise (· < ·)) ∨
      (∃ (w : Fin n) (postN : List (RelayLeg n)) (xN tN : ℝ),
        (∃ M ∈ legsN, M.rob = w) ∧ 0 ≤ (r w).pos ∧
        ValidPlan r' postN xN tN 1 tN₁ ∧
        ((r w).pos + xN) / (r w).speed ≤ tN ∧
        (∀ L ∈ postN, (∃ M ∈ legsN, L.rob = M.rob) ∧ (r L.rob).pos < 0 ∧
          (r w).speed < (r L.rob).speed) ∧
        (postN.map (fun L ↦ (r' L.rob).speed)).Pairwise (· < ·)) := by
    rcases validPlan_canonical_pos hN with
      ⟨lN, tN', hpN, hmN, hsN⟩ | ⟨w, postN, xN, tN, hwN, hwp, hpostN, hreachN, hmpN, hsN⟩
    · -- Every robot in `lN` has `0 ≤ (r' ·).pos`, i.e., `(r ·).pos ≤ 0`.
      -- Check if all have `(r ·).pos < 0`, or find the last one with `(r ·).pos = 0`.
      by_cases hall : ∀ L ∈ lN, (r L.rob).pos < 0
      · exact Or.inl ⟨lN, tN', hpN, fun L hL ↦ ⟨(hmN L hL).1, hall L hL⟩, hsN⟩
      · -- Split `lN` at the last leg `K` with `(r K.rob).pos = 0`.
        have hfind0 : ∀ (q : List (RelayLeg n)) (xQ tQ : ℝ),
            ValidPlan r' q xQ tQ 1 tN₁ → (∀ L ∈ q, (r L.rob).pos ≤ 0) →
            ¬(∀ L ∈ q, (r L.rob).pos < 0) →
            (q.map (fun L ↦ (r' L.rob).speed)).Pairwise (· < ·) →
            ∃ (K : RelayLeg n) (post : List (RelayLeg n)),
              K ∈ q ∧ (r K.rob).pos = 0 ∧ ValidLeg r' K ∧ ValidPlan r' post K.x2 K.t2 1 tN₁ ∧
              (∀ L ∈ post, L ∈ q ∧ (r L.rob).pos < 0 ∧ (r K.rob).speed < (r L.rob).speed) ∧
              (post.map (fun L ↦ (r' L.rob).speed)).Pairwise (· < ·) := by
          intro q
          induction q with
          | nil => intro _ _ _ _ h _; exact False.elim (h fun _ hm ↦ nomatch hm)
          | cons A tl ihq =>
            intro xQ tQ hq hle hnot hpw
            cases hq with
            | cons _ _ hA htl =>
              rw [List.map_cons, List.pairwise_cons] at hpw
              by_cases htl_lt : ∀ L ∈ tl, (r L.rob).pos < 0
              · have hA0 : (r A.rob).pos = 0 := by
                  have h1 := hle A List.mem_cons_self
                  by_contra hne
                  exact hnot fun L hL ↦ by
                    rcases List.mem_cons.mp hL with rfl | hL'
                    · exact lt_of_le_of_ne h1 hne
                    · exact htl_lt L hL'
                refine ⟨A, tl, List.mem_cons_self, hA0, hA, htl, ?_, hpw.2⟩
                intro L hL
                have hgt := hpw.1 _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
                simp only [r', reflectRobots_apply, Robot.reflect_speed] at hgt
                exact ⟨List.mem_cons_of_mem _ hL, htl_lt L hL, hgt⟩
              · obtain ⟨K, post, hKm, hK0, hKv, hpost, hpm, hpwp⟩ :=
                  ihq A.x2 A.t2 htl (fun L hL ↦ hle L (List.mem_cons_of_mem _ hL)) htl_lt hpw.2
                exact ⟨K, post, List.mem_cons_of_mem _ hKm, hK0, hKv, hpost,
                  fun L hL ↦ ⟨List.mem_cons_of_mem _ (hpm L hL).1, (hpm L hL).2⟩, hpwp⟩
        obtain ⟨K, post, hKm, hK0, hKv, hpost, hpm, hpwp⟩ := hfind0 lN 0 tN' hpN
          (fun L hL ↦ by
            have h1 := (hmN L hL).2
            simp only [reflectRobots_apply, Robot.reflect_pos] at h1; linarith)
          hall hsN
        have hKv' := validLeg_iff.mp hKv
        have hvK := (r K.rob).speed_pos
        have hbd : (r K.rob).pos + K.x2 ≤ (r K.rob).speed * K.t2 := by
          have h1 := (abs_le.mp hKv'.2.2.1).2
          have h2 := (abs_le.mp hKv'.2.2.2).2
          simp only [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed, hK0,
            neg_zero] at h1 h2
          linarith
        obtain ⟨MK, hMK, hKMK⟩ := (hmN K hKm).1
        refine Or.inr ⟨K.rob, post, K.x2, K.t2, ⟨MK, hMK, hKMK.symm⟩, by rw [hK0], hpost,
          (div_le_iff₀ hvK).mpr (by linarith),
          fun L hL ↦ ⟨(hmN L (hpm L hL).1).1, (hpm L hL).2⟩, hpwp⟩
    · simp only [reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed,
        neg_neg] at hwp hreachN hmpN
      exact Or.inr ⟨w, postN, xN, tN, hwN, by linarith, hpostN, hreachN,
        fun L hL ↦ ⟨(hmpN L hL).1, by linarith [(hmpN L hL).2.1], (hmpN L hL).2.2⟩, hsN⟩
  -- Now combine `validPlan_canonical_pos hP` with `hN_canon` (4 cases).
  rw [canBroadcastAlg_ret_iff]
  rcases validPlan_canonical_pos hP with
    ⟨lP, tP', hpP, hmP, hsP⟩ | ⟨l, postP, xP, tP, hlP, hlp, hpostP, hreachP, hmpP, hsP⟩
  · rcases hN_canon with
      ⟨lN, tN', hpN, hmN, hsN⟩ | ⟨w, postN, xN, tN, hwN, hwp, hpostN, hreachN, hmpN, hsN⟩
    · -- Case (P-pure, N-pure) -> Case A of `canBroadcastOneDirM r T`.
      left
      rw [canBroadcastOneDirM_ret_iff]
      refine ⟨hT, Or.inl ⟨?_, ?_⟩⟩
      · exact bpeScan_le_zero_of_plan hr_sort hT hpP hP_le
          (fun L hL ↦ (hr_mem L.rob).mpr (hmP L hL).2) hsP
      · exact bpeScan_le_zero_of_plan hl_sort_ref hT hpN hN_le
          (fun L hL ↦ (hl_mem L.rob).mpr (hmN L hL).2) hsN
    · -- Case (P-pure, N-cross) -> Case B of `canBroadcastOneDirM r T` with `w ∈ rDesc`.
      left
      rw [canBroadcastOneDirM_ret_iff]
      refine ⟨hT, Or.inr (Or.inl ⟨w, (hr_mem w).mpr hwp, ?_, ?_⟩)⟩
      · have hcr := bpeScan_of_cross_plan (r := r') (k := w) hl_sort_ref hT hpostN hN_le
          (by simpa [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed] using hreachN)
          (fun L hL ↦ ⟨(hl_mem L.rob).mpr (hmpN L hL).2.1,
            by simpa [r', reflectRobots_apply, Robot.reflect_speed] using (hmpN L hL).2.2⟩) hsN
        simp only [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed, neg_neg] at hcr
        rcases hcr with h1 | h2
        · exact Or.inl h1
        · right; rw [le_sub_iff_add_le, ← add_div]; exact h2
      · left
        refine bpeScan_le_zero_of_plan (hr_sort.filter _) hT hpP hP_le ?_ hsP
        intro L hL
        obtain ⟨MP, hMP, hLMP⟩ := (hmP L hL).1
        obtain ⟨MN, hMN, hWMN⟩ := hwN
        exact List.mem_filter.mpr ⟨(hr_mem L.rob).mpr (hmP L hL).2,
          decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN (hLMP.symm.trans (hEq.trans hWMN.symm)))⟩
  · rcases hN_canon with
      ⟨lN, tN', hpN, hmN, hsN⟩ | ⟨w, postN, xN, tN, hwN, hwp, hpostN, hreachN, hmpN, hsN⟩
    · -- Case (P-cross, N-pure) -> Case B of `canBroadcastOneDirM (reflectRobots r) T` with `l`.
      right
      rw [canBroadcastOneDirM_ret_iff]
      refine ⟨hT, Or.inr (Or.inl ⟨l, (hr'_mem l).mpr hlp.le, ?_, ?_⟩)⟩
      · have hcr := bpeScan_of_cross_plan (r := r) (k := l)
          (by simpa [r', reflectRobots_reflectRobots] using hl'_sort_ref) hT hpostP hP_le hreachP
          (fun L hL ↦ ⟨(hl'_mem L.rob).mpr (hmpP L hL).2.1, (hmpP L hL).2.2⟩) hsP
        simp only [reflectRobots_reflectRobots, reflectRobots_apply, Robot.reflect_pos,
          Robot.reflect_speed]
        rcases hcr with h1 | h2
        · exact Or.inl h1
        · right; rw [le_sub_iff_add_le, ← add_div]; exact h2
      · left
        refine bpeScan_le_zero_of_plan (hr'_sort.filter _) hT hpN hN_le ?_ hsN
        intro L hL
        obtain ⟨MN, hMN, hLMN⟩ := (hmN L hL).1
        obtain ⟨MP, hMP, hLMP⟩ := hlP
        exact List.mem_filter.mpr ⟨(hr'_mem L.rob).mpr (hmN L hL).2.le,
          decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN (hLMP.trans (hEq.symm.trans hLMN)))⟩
    · -- Case (P-cross, N-cross): compare `(r l).speed` and `(r w).speed`.
      by_cases hvw_ge : (r l).speed ≤ (r w).speed
      · -- Case B of `canBroadcastOneDirM r T` with `w ∈ rDesc` and `l ∈ lDesc`.
        left
        rw [canBroadcastOneDirM_ret_iff]
        refine ⟨hT, Or.inr (Or.inl ⟨w, (hr_mem w).mpr hwp, ?_, ?_⟩)⟩
        · have hcr := bpeScan_of_cross_plan (r := r') (k := w) hl_sort_ref hT hpostN hN_le
            (by simpa [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed]
              using hreachN)
            (fun L hL ↦ ⟨(hl_mem L.rob).mpr (hmpN L hL).2.1,
              by simpa [r', reflectRobots_apply, Robot.reflect_speed] using (hmpN L hL).2.2⟩) hsN
          simp only [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed,
            neg_neg] at hcr
          rcases hcr with h1 | h2
          · exact Or.inl h1
          · right; rw [le_sub_iff_add_le, ← add_div]; exact h2
        · right
          refine ⟨l, (hl_mem l).mpr hlp, hvw_ge, ?_⟩
          refine bpeScan_of_cross_plan (hr_sort.filter _) hT hpostP hP_le hreachP ?_ hsP
          intro L hL
          obtain ⟨MP, hMP, hLMP⟩ := (hmpP L hL).1
          obtain ⟨MN, hMN, hWMN⟩ := hwN
          refine ⟨List.mem_filter.mpr ⟨(hr_mem L.rob).mpr (hmpP L hL).2.1.le,
            decide_eq_true (fun hEq ↦
              hdisj MP hMP MN hMN (hLMP.symm.trans (hEq.trans hWMN.symm)))⟩,
            (hmpP L hL).2.2⟩
      · -- `(r w).speed < (r l).speed`: Case B of `canBroadcastOneDirM (reflectRobots r) T`!
        have hwl_lt : (r w).speed < (r l).speed := not_le.mp hvw_ge
        right
        rw [canBroadcastOneDirM_ret_iff]
        refine ⟨hT, Or.inr (Or.inl ⟨l, (hr'_mem l).mpr hlp.le, ?_, ?_⟩)⟩
        · have hcr := bpeScan_of_cross_plan (r := r) (k := l)
            (by simpa [r', reflectRobots_reflectRobots] using hl'_sort_ref) hT hpostP hP_le hreachP
            (fun L hL ↦ ⟨(hl'_mem L.rob).mpr (hmpP L hL).2.1, (hmpP L hL).2.2⟩) hsP
          simp only [reflectRobots_reflectRobots, reflectRobots_apply, Robot.reflect_pos,
            Robot.reflect_speed]
          rcases hcr with h1 | h2
          · exact Or.inl h1
          · right; rw [le_sub_iff_add_le, ← add_div]; exact h2
        · rcases eq_or_lt_of_le hwp with hw0 | hwpos
          · -- `(r w).pos = 0`, so `w ∈ rDesc' \ {l}` and `w :: postN` is a pure plan in `rWo'`!
            left
            have hvw := (r w).speed_pos
            have hreach0 : xN ≤ (r w).speed * tN := by
              have h1 := (div_le_iff₀ hvw).mp hreachN; linarith
            have htN_nn : 0 ≤ tN := hpostN.time_bounds.1
            by_cases hxN_le : xN ≤ 0
            · obtain ⟨lN', tN', hpN', _, hsubN', _⟩ :=
                validPlan_drop_before_zero_aux hpostN (Or.inl hxN_le)
              obtain ⟨lN'', hpN'', hsubN'', hsN''⟩ := validPlan_strict_speeds hpN'
              refine bpeScan_le_zero_of_plan (hr'_sort.filter _) hT hpN'' hN_le ?_ hsN''
              intro L hL
              obtain ⟨A, hA, hLA⟩ := hsubN'' L hL
              obtain ⟨B, hB, hAB, _⟩ := hsubN' A hA
              obtain ⟨MN, hMN, hBMN⟩ := (hmpN B hB).1
              obtain ⟨MP, hMP, hLMP⟩ := hlP
              exact List.mem_filter.mpr ⟨(hr'_mem L.rob).mpr
                (by rw [hLA, hAB]; exact (hmpN B hB).2.1.le),
                decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN
                  (hLMP.trans (hEq.symm.trans (hLA.trans (hAB.trans hBMN)))))⟩
            · have hxN_pos : 0 < xN := not_le.mp hxN_le
              let Lw0 : RelayLeg n := { rob := w, t1 := 0, t2 := tN, x1 := 0, x2 := xN }
              have hLw0 : ValidLeg r' Lw0 := by
                rw [validLeg_iff]
                refine ⟨le_rfl, htN_nn, by
                  simp only [Lw0, r', reflectRobots_apply, Robot.reflect_pos, ← hw0,
                    neg_zero, sub_self, abs_zero, mul_zero, le_rfl], ?_⟩
                simp only [Lw0, r', reflectRobots_apply, Robot.reflect_speed, sub_zero,
                  abs_of_pos hxN_pos]
                exact hreach0
              refine bpeScan_le_zero_of_plan (hr'_sort.filter _) hT
                (.cons rfl rfl hLw0 hpostN) hN_le ?_ ?_
              · intro L hL
                rcases List.mem_cons.mp hL with rfl | hL'
                · obtain ⟨MN, hMN, hWMN⟩ := hwN
                  obtain ⟨MP, hMP, hLMP⟩ := hlP
                  exact List.mem_filter.mpr ⟨(hr'_mem w).mpr (by rw [hw0]),
                    decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN
                      (hLMP.trans (hEq.symm.trans hWMN.symm)))⟩
                · obtain ⟨MN, hMN, hLMN⟩ := (hmpN L hL').1
                  obtain ⟨MP, hMP, hLMP⟩ := hlP
                  exact List.mem_filter.mpr ⟨(hr'_mem L.rob).mpr (hmpN L hL').2.1.le,
                    decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN
                      (hLMP.trans (hEq.symm.trans hLMN)))⟩
              · rw [List.map_cons, List.pairwise_cons]
                refine ⟨fun y hy ↦ ?_, hsN⟩
                obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hy
                simpa [Lw0, r', reflectRobots_apply, Robot.reflect_speed] using (hmpN A hA).2.2
          · -- `0 < (r w).pos`: `w ∈ lDesc'` with `(r' w).speed ≤ (r' l).speed`!
            right
            refine ⟨w, (hl'_mem w).mpr hwpos,
              by simpa [r', reflectRobots_apply, Robot.reflect_speed] using hwl_lt.le, ?_⟩
            refine bpeScan_of_cross_plan (r := r') (k := w) (hr'_sort.filter _) hT hpostN hN_le
              (by simpa [r', reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed] using
                hreachN) ?_ hsN
            intro L hL
            obtain ⟨MN, hMN, hLMN⟩ := (hmpN L hL).1
            obtain ⟨MP, hMP, hLMP⟩ := hlP
            exact ⟨List.mem_filter.mpr ⟨(hr'_mem L.rob).mpr (hmpN L hL).2.1.le,
              decide_eq_true (fun hEq ↦ hdisj MP hMP MN hMN
                (hLMP.trans (hEq.symm.trans hLMN)))⟩,
              by simpa [r', reflectRobots_apply, Robot.reflect_speed] using (hmpN L hL).2.2⟩

/-! ### Part 2: Continuous Piecewise-Linear Curves (`bpeCurve`, `planTraj`) and IVT Crossing -/

/-- Continuous piecewise-linear space-time curve of a full-speed rightward `ValidPlan`
(such as `bpeChain r ord T`), constant at `X₀` before `T₀` and constant at `1` after `T`. -/
noncomputable def bpeCurve {n : ℕ} (r : Fin n → Robot) :
    List (RelayLeg n) → ℝ → ℝ
  | [], _ => 1
  | M :: rest, t =>
      if t ≤ M.t1 then M.x1
      else if t ≤ M.t2 then M.x1 + (r M.rob).speed * (t - M.t1)
      else bpeCurve r rest t

private theorem bpeCurve_of_le {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd t : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd → t ≤ t₀ → bpeCurve r legs t = x₀
  | [], _, _, _, _, hp, _ => by
    cases hp with | nil hx _ _ => simp [bpeCurve, hx]
  | M :: rest, _, _, _, t, hp, hle => by
    cases hp with
    | cons hx ht _ _ =>
      simp only [bpeCurve, ht ▸ hle, ↓reduceIte, hx]

private theorem bpeCurve_of_ge {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd t : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd →
      (∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) →
      tEnd ≤ t → bpeCurve r legs t = 1
  | [], _, _, _, _, _, _, _ => rfl
  | M :: rest, _, _, tEnd, t, hp, hvel, hge => by
    cases hp with
    | cons _ _ hleg hrest =>
      have hMv := validLeg_iff.mp hleg
      have hMt2 : M.t2 ≤ t := le_trans hrest.time_bounds.2 hge
      have hMvel := hvel M List.mem_cons_self
      unfold bpeCurve
      by_cases h1 : t ≤ M.t1
      · have heq1 : M.t1 = M.t2 := le_antisymm hMv.2.1 (le_trans hMt2 h1)
        have heq2 : M.x1 = M.x2 := by rw [heq1, sub_self, mul_zero] at hMvel; linarith
        have hrest_ge : tEnd ≤ M.t2 := by linarith
        have hbc := bpeCurve_of_le hrest le_rfl
        have hbc1 := bpeCurve_of_ge hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA)) hrest_ge
        simp only [h1, ↓reduceIte]; linarith
      · simp only [h1, ↓reduceIte]
        by_cases h2 : t ≤ M.t2
        · have ht_eq : t = M.t2 := le_antisymm h2 hMt2
          have hrest_ge : tEnd ≤ M.t2 := by linarith
          have hbc := bpeCurve_of_le hrest le_rfl
          have hbc1 := bpeCurve_of_ge hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA)) hrest_ge
          simp only [h2, ↓reduceIte]
          rw [ht_eq]; linarith [hMvel, hbc, hbc1]
        · simp only [h2, ↓reduceIte]
          exact bpeCurve_of_ge hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA)) hge

private theorem bpeCurve_continuous {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd →
      (∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) →
      Continuous (bpeCurve r legs)
  | [], _, _, _, _, _ => continuous_const
  | M :: rest, _, _, _, hp, hvel => by
    cases hp with
    | cons _ _ hleg hrest =>
      have hMv := validLeg_iff.mp hleg
      have hMvel := hvel M List.mem_cons_self
      have ih := bpeCurve_continuous hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA))
      have hlin : Continuous (fun t : ℝ ↦ M.x1 + (r M.rob).speed * (t - M.t1)) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      have hg : Continuous (fun t : ℝ ↦
          if t ≤ M.t2 then M.x1 + (r M.rob).speed * (t - M.t1) else bpeCurve r rest t) := by
        apply Continuous.if_le hlin ih continuous_id continuous_const
        intro t ht
        change t = M.t2 at ht
        rw [ht, bpeCurve_of_le hrest le_rfl]
        linarith
      change Continuous (fun t : ℝ ↦
        if t ≤ M.t1 then M.x1
        else if t ≤ M.t2 then M.x1 + (r M.rob).speed * (t - M.t1) else bpeCurve r rest t)
      apply Continuous.if_le continuous_const hg continuous_id continuous_const
      intro t ht
      change t = M.t1 at ht
      simp only [ht, hMv.2.1, ↓reduceIte, sub_self, mul_zero, add_zero]

private theorem bpeCurve_mono {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd →
      (∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) →
      Monotone (bpeCurve r legs)
  | [], _, _, _, _, _ => monotone_const
  | M :: rest, _, _, _, hp, hvel => by
    cases hp with
    | cons _ _ hleg hrest =>
      have hMv := validLeg_iff.mp hleg
      have hMvel := hvel M List.mem_cons_self
      have hv := (r M.rob).speed_pos
      have ih := bpeCurve_mono hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA))
      have hge_x2 : ∀ t, M.x2 ≤ bpeCurve r rest t := fun t ↦ by
        rcases le_total t M.t2 with h | h
        · rw [bpeCurve_of_le hrest h]
        · rw [← bpeCurve_of_le hrest le_rfl]; exact ih h
      intro a b hab
      unfold bpeCurve
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact le_rfl
      · nlinarith
      · have := hge_x2 b; nlinarith [hMv.2.1]
      · linarith
      · nlinarith
      · have := hge_x2 b; nlinarith
      · linarith
      · linarith
      · exact ih hab

private theorem bpeCurve_le_one {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ tEnd : ℝ} (hp : ValidPlan r legs x₀ t₀ 1 tEnd)
    (hvel : ∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) (t : ℝ) :
    bpeCurve r legs t ≤ 1 := by
  rcases le_total t tEnd with h | h
  · rw [← bpeCurve_of_ge hp hvel le_rfl]
    exact bpeCurve_mono hp hvel h
  · rw [bpeCurve_of_ge hp hvel h]

/-- Lower bound on the increment of `bpeCurve` when every leg moves at speed `≥ v₀`. -/
theorem bpeCurve_sub_ge {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd v₀ t₁ t₂ : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd →
      (∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) →
      (∀ M ∈ legs, v₀ ≤ (r M.rob).speed) →
      t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ tEnd →
      v₀ * (t₂ - t₁) ≤ bpeCurve r legs t₂ - bpeCurve r legs t₁
  | [], _, _, _, _, t₁, t₂, hp, _, _, h1, h12, h2 => by
    cases hp with
    | nil _ ht _ =>
      have : t₁ = t₂ := by linarith
      simp [bpeCurve, this]
  | M :: rest, _, _, _, v₀, t₁, t₂, hp, hvel, hspd, h1, h12, h2 => by
    cases hp with
    | cons _ ht hleg hrest =>
      have hMv := validLeg_iff.mp hleg
      have hMvel := hvel M List.mem_cons_self
      have hvM : v₀ ≤ (r M.rob).speed := hspd M List.mem_cons_self
      have hMt1_le1 : M.t1 ≤ t₁ := ht ▸ h1
      have hMt1_le2 : M.t1 ≤ t₂ := le_trans hMt1_le1 h12
      have hval_in : ∀ t, M.t1 ≤ t → t ≤ M.t2 →
          bpeCurve r (M :: rest) t = M.x1 + (r M.rob).speed * (t - M.t1) := fun t ha hb ↦ by
        unfold bpeCurve
        by_cases hlt : t ≤ M.t1
        · have heq : t = M.t1 := le_antisymm hlt ha
          simp [heq]
        · simp [hlt, hb]
      have hval_out : ∀ t, M.t2 ≤ t → bpeCurve r (M :: rest) t = bpeCurve r rest t := fun t ha ↦ by
        rw [bpeCurve]
        by_cases hlt1 : t ≤ M.t1
        · have heq1 : M.t1 = M.t2 := le_antisymm hMv.2.1 (le_trans ha hlt1)
          have heq2 : t = M.t2 := le_antisymm (heq1 ▸ hlt1) ha
          have hx : M.x1 = M.x2 := by rw [heq1, sub_self, mul_zero] at hMvel; linarith
          simp only [hlt1, ↓reduceIte]
          rw [heq2, bpeCurve_of_le hrest le_rfl, hx]
        · by_cases hlt2 : t ≤ M.t2
          · have heq2 : t = M.t2 := le_antisymm hlt2 ha
            simp only [hlt1, hlt2, ↓reduceIte]
            rw [heq2, bpeCurve_of_le hrest le_rfl]
            linarith
          · simp only [hlt1, hlt2, ↓reduceIte]
      rcases le_total t₂ M.t2 with h2M | h2M
      · rw [hval_in t₁ hMt1_le1 (le_trans h12 h2M), hval_in t₂ hMt1_le2 h2M]
        nlinarith
      · rcases le_total t₁ M.t2 with h1M | h1M
        · rw [hval_in t₁ hMt1_le1 h1M, hval_out t₂ h2M]
          have hih := bpeCurve_sub_ge hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA))
            (fun A hA ↦ hspd A (List.mem_cons_of_mem _ hA)) le_rfl h2M h2
          rw [bpeCurve_of_le hrest le_rfl] at hih
          nlinarith
        · rw [hval_out t₁ h1M, hval_out t₂ h2M]
          exact bpeCurve_sub_ge hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA))
            (fun A hA ↦ hspd A (List.mem_cons_of_mem _ hA)) h1M h12 h2

private theorem bpeCurve_mem_leg {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ tEnd t : ℝ},
      ValidPlan r legs x₀ t₀ 1 tEnd →
      (∀ M ∈ legs, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1)) →
      legs ≠ [] → t₀ ≤ t → t ≤ tEnd →
      ∃ (pre : List (RelayLeg n)) (M : RelayLeg n) (suf : List (RelayLeg n)),
        legs = pre ++ M :: suf ∧
        ValidPlan r (M :: suf) M.x1 M.t1 1 tEnd ∧
        M.t1 ≤ t ∧ t ≤ M.t2 ∧
        bpeCurve r legs t = M.x1 + (r M.rob).speed * (t - M.t1) ∧
        (∀ τ, M.t1 ≤ τ → bpeCurve r legs τ = bpeCurve r (M :: suf) τ)
  | [], _, _, _, _, _, _, hne, _, _ => False.elim (hne rfl)
  | M :: rest, _, _, tEnd, t, hp, hvel, _, h0, hE => by
    cases hp with
    | cons hx ht hleg hrest =>
      have hMv := validLeg_iff.mp hleg
      have hMvel := hvel M List.mem_cons_self
      have hMt1 : M.t1 ≤ t := ht ▸ h0
      by_cases hle2 : t ≤ M.t2
      · refine ⟨[], M, rest, rfl, .cons rfl rfl hleg hrest, hMt1, hle2, ?_, fun _ _ ↦ rfl⟩
        unfold bpeCurve
        by_cases hlt1 : t ≤ M.t1
        · have heq : t = M.t1 := le_antisymm hlt1 hMt1
          simp [heq]
        · simp [hlt1, hle2]
      · have hgt2 : M.t2 < t := not_le.mp hle2
        have hrest_ne : rest ≠ [] := by
          rintro rfl
          cases hrest with | nil _ ht' _ => linarith
        obtain ⟨pre, K, suf, heq, hpK, hKt1, hKt2, hbcK, hsufEq⟩ :=
          bpeCurve_mem_leg hrest (fun A hA ↦ hvel A (List.mem_cons_of_mem _ hA))
            hrest_ne hgt2.le hE
        have hMt2_le_K : M.t2 ≤ K.t1 := by
          have : ValidPlan r (pre ++ K :: suf) M.x2 M.t2 1 tEnd := heq ▸ hrest
          have haux : ∀ {q : List (RelayLeg n)} {xA tA : ℝ},
              ValidPlan r q xA tA 1 tEnd → ∀ A ∈ q, tA ≤ A.t1 := by
            intro q
            induction q with
            | nil => intro _ _ _ _ hm; cases hm
            | cons B tl ih =>
              intro xA tA hq A hA
              cases hq with
              | cons _ htB hB htl =>
                rcases List.mem_cons.mp hA with rfl | hA'
                · exact le_of_eq htB.symm
                · exact le_trans (htB ▸ (validLeg_iff.mp hB).2.1) (ih htl A hA')
          exact haux this K (List.mem_append_right _ List.mem_cons_self)
        have hskip : ∀ τ, M.t2 ≤ τ → bpeCurve r (M :: rest) τ = bpeCurve r rest τ := fun τ hτ ↦ by
          rw [bpeCurve]
          by_cases h1 : τ ≤ M.t1
          · have heq1 : M.t1 = M.t2 := le_antisymm hMv.2.1 (le_trans hτ h1)
            have heq2 : τ = M.t2 := le_antisymm (heq1 ▸ h1) hτ
            have hx12 : M.x1 = M.x2 := by rw [heq1, sub_self, mul_zero] at hMvel; linarith
            simp only [h1, ↓reduceIte]
            rw [heq2, bpeCurve_of_le hrest le_rfl, hx12]
          · by_cases h2 : τ ≤ M.t2
            · have heq2 : τ = M.t2 := le_antisymm h2 hτ
              simp only [h1, h2, ↓reduceIte]
              rw [heq2, bpeCurve_of_le hrest le_rfl]
              linarith
            · simp only [h1, h2, ↓reduceIte]
        refine ⟨M :: pre, K, suf, by rw [heq]; rfl, hpK, hKt1, hKt2, ?_, ?_⟩
        · rw [hskip t hgt2.le]; exact hbcK
        · intro τ hτ
          rw [hskip τ (le_trans hMt2_le_K hτ)]
          exact hsufEq τ hτ

/-- Every nonnegative strictly-increasing-speed `ValidPlan` in `ord` reaching `(1, tEnd ≤ T)` lies
above `bpeCurve r (bpeChain r ord T)` at its start time `t₀ ≥ (bpeScan r ord T).2`. -/
theorem bpeChain_curve_lower {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)} {T : ℝ}
    (hr_pos : ∀ i ∈ ord, 0 ≤ (r i).pos) (hr_nd : ord.Nodup)
    (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) (hT : 0 ≤ T)
    {legs : List (RelayLeg n)} {x₀ t₀ tEnd : ℝ}
    (hplan : ValidPlan r legs x₀ t₀ 1 tEnd) (htEnd : tEnd ≤ T)
    (hnn : ∀ L ∈ legs, 0 ≤ L.x1)
    (hmem : ∀ L ∈ legs, L.rob ∈ ord)
    (hstrict : (legs.map (fun L ↦ (r L.rob).speed)).Pairwise (· < ·))
    (ht0_ge : (bpeScan r ord T).2 ≤ t₀) :
    bpeCurve r (bpeChain r ord T) t₀ ≤ x₀ := by
  have hch := bpeChain_spec hr_pos hr_nd hsort hT
  have hvelG : ∀ M ∈ bpeChain r ord T, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) :=
    fun M hM ↦ (hch.2.2.2.2.1 M hM).1
  induction legs generalizing x₀ t₀ with
  | nil =>
    cases hplan with
    | nil hx _ _ =>
      rw [hx]; exact bpeCurve_le_one hch.1 hvelG t₀
  | cons L rest ih =>
    cases hplan with
    | cons hxL htL hlegL hrest =>
      rw [← hxL, ← htL]
      have hLv := validLeg_iff.mp hlegL
      have ht1_leT : L.t1 ≤ T := le_trans hLv.2.1 (le_trans hrest.time_bounds.2 htEnd)
      by_cases hG_nil : bpeChain r ord T = []
      · have hst := hch.1
        rw [hG_nil] at hst
        cases hst with
        | nil hx1 ht1 _ =>
          have hT_eq : L.t1 = T := le_antisymm ht1_leT (ht1 ▸ htL ▸ ht0_ge)
          -- All remaining legs have duration 0, so `L.x1 = 1`.
          have hconst : ∀ {q : List (RelayLeg n)} {xA tA : ℝ},
              ValidPlan r q xA tA 1 tEnd → T ≤ tA → xA = 1 := by
            intro q
            induction q with
            | nil => intro _ _ hq _; cases hq with | nil hx _ _ => exact hx
            | cons A tl ihq =>
              intro xA tA hq hTA
              cases hq with
              | cons hxA htA hA htl =>
                have hAv := validLeg_iff.mp hA
                have hA12 : A.t1 = A.t2 :=
                  le_antisymm hAv.2.1 (le_trans (le_trans htl.time_bounds.2 htEnd) (htA ▸ hTA))
                have hAx : A.x2 = A.x1 := by
                  have h0 := hAv.2.2.2; rw [hA12, sub_self, mul_zero] at h0
                  linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
                rw [← hxA, ← hAx]
                exact ihq htl (hA12 ▸ htA ▸ hTA)
          rw [hconst (.cons rfl rfl hlegL hrest) (le_of_eq hT_eq.symm), hG_nil]
          simp [bpeCurve]
      · obtain ⟨pre, M, suf, hG_eq, hpM, hMt1, hMt2, hbcM, hsufEq⟩ :=
          bpeCurve_mem_leg hch.1 hvelG hG_nil (htL ▸ ht0_ge) ht1_leT
        have hM_in : M ∈ bpeChain r ord T := by
          rw [hG_eq]; exact List.mem_append_right _ List.mem_cons_self
        have hMspec := hch.2.2.2.2.1 M hM_in
        rw [List.map_cons, List.pairwise_cons] at hstrict
        by_cases hv : (r M.rob).speed < (r L.rob).speed
        · -- Every leg of `L :: rest` has speed `> (r M.rob).speed`, so lies in `ordGt`.
          set ordGt := ord.filter (fun j ↦ decide ((r M.rob).speed < (r j).speed))
          have hMgt_x : M.x2 = (bpeScan r ordGt T).1 := hMspec.2.2.2.1
          have hMgt_t : M.t2 = (bpeScan r ordGt T).2 := hMspec.2.2.2.2
          by_cases hMx2_pos : 0 < M.x2
          · have hlo := bpeScan_lower (hsort.filter _) hT (r M.rob).speed_pos
              (fun j hj ↦ (of_decide_eq_true (List.mem_filter.mp hj).2).le)
              (hMgt_x ▸ hMx2_pos) (.cons rfl rfl hlegL hrest) htEnd
              (fun A hA ↦ List.mem_filter.mpr ⟨hmem A hA, decide_eq_true (by
                rcases List.mem_cons.mp hA with rfl | hA'
                · exact hv
                · exact lt_trans hv (hstrict.1 _ (List.mem_map.mpr ⟨A, hA', rfl⟩)))⟩)
              (by rw [List.map_cons, List.pairwise_cons]; exact hstrict)
            rw [← hMgt_x, ← hMgt_t] at hlo
            rw [hbcM]
            linarith [hMspec.1, hlo.2]
          · have hMx2_nn : 0 ≤ M.x2 := by
              have h1 := hMspec.1; have h2 := hMspec.2.1
              have h3 := (validLeg_iff.mp (hch.1.leg_valid hM_in)).2.1
              nlinarith [(r M.rob).speed_pos]
            have hMx2_0 : M.x2 = 0 := le_antisymm (not_lt.mp hMx2_pos) hMx2_nn
            have hMx1_0 : M.x1 = 0 := by
              have h1 := hMspec.1; have h2 := hMspec.2.1
              have h3 := (validLeg_iff.mp (hch.1.leg_valid hM_in)).2.1
              nlinarith [(r M.rob).speed_pos]
            have hMt12 : M.t1 = M.t2 := by
              have h1 := hMspec.1; rw [hMx2_0, hMx1_0] at h1
              have hvM := (r M.rob).speed_pos
              nlinarith
            have hLt1_eq : L.t1 = M.t1 := le_antisymm (hMt12 ▸ hMt2) hMt1
            rw [hbcM, hMx1_0, hLt1_eq, sub_self, mul_zero, add_zero]
            exact hnn L List.mem_cons_self
        · -- `(r L.rob).speed ≤ (r M.rob).speed`: slope of `bpeCurve` on `M :: suf` is `≥ v_L`!
          have hvle : (r L.rob).speed ≤ (r M.rob).speed := not_lt.mp hv
          have hih := ih hrest (fun A hA ↦ hnn A (List.mem_cons_of_mem _ hA))
            (fun A hA ↦ hmem A (List.mem_cons_of_mem _ hA)) hstrict.2
            (le_trans (htL ▸ ht0_ge) hLv.2.1)
          have hMsuf_spd : ∀ K ∈ M :: suf, (r L.rob).speed ≤ (r K.rob).speed := by
            have hpwG := hch.2.2.2.1
            rw [hG_eq, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons]
              at hpwG
            intro K hK
            rcases List.mem_cons.mp hK with rfl | hK'
            · exact hvle
            · exact le_trans hvle (hpwG.2.1.1 _ (List.mem_map.mpr ⟨K, hK', rfl⟩)).le
          have hsub := bpeCurve_sub_ge hpM
            (fun K hK ↦ hvelG K (by rw [hG_eq]; exact List.mem_append_right _ hK))
            hMsuf_spd hMt1 hLv.2.1 (le_trans hrest.time_bounds.2 htEnd)
          rw [← hsufEq L.t1 hMt1, ← hsufEq L.t2 (le_trans hMt1 hLv.2.1)] at hsub
          have hLmove : L.x2 - L.x1 ≤ (r L.rob).speed * (L.t2 - L.t1) := (abs_le.mp hLv.2.2.2).2
          linarith

/-- Continuous piecewise-linear trajectory of an arbitrary `ValidPlan`. -/
private noncomputable def planTraj {n : ℕ} : List (RelayLeg n) → ℝ → ℝ → ℝ
  | [], xEnd, _ => xEnd
  | L :: rest, xEnd, t =>
      if t ≤ L.t1 then L.x1
      else if t ≤ L.t2 then
        if L.t1 = L.t2 then L.x2
        else L.x1 + (L.x2 - L.x1) / (L.t2 - L.t1) * (t - L.t1)
      else planTraj rest xEnd t

private theorem planTraj_of_le {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ xEnd tEnd t : ℝ},
      ValidPlan r legs x₀ t₀ xEnd tEnd → t ≤ t₀ → planTraj legs xEnd t = x₀
  | [], _, _, _, _, _, hp, _ => by cases hp with | nil hx _ _ => simp [planTraj, hx]
  | L :: rest, _, _, _, _, t, hp, hle => by
    cases hp with | cons hx ht _ _ => simp only [planTraj, ht ▸ hle, ↓reduceIte, hx]

private theorem planTraj_of_ge {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ xEnd tEnd t : ℝ},
      ValidPlan r legs x₀ t₀ xEnd tEnd → tEnd ≤ t → planTraj legs xEnd t = xEnd
  | [], _, _, _, _, _, _, _ => rfl
  | L :: rest, _, _, xEnd, tEnd, t, hp, hge => by
    cases hp with
    | cons _ _ hleg hrest =>
      have hLv := validLeg_iff.mp hleg
      have hLt2 : L.t2 ≤ t := le_trans hrest.time_bounds.2 hge
      unfold planTraj
      by_cases h1 : t ≤ L.t1
      · have heq1 : L.t1 = L.t2 := le_antisymm hLv.2.1 (le_trans hLt2 h1)
        have hLx : L.x1 = L.x2 := by
          have h0 := hLv.2.2.2; rw [heq1, sub_self, mul_zero] at h0
          linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
        have hbc1 := planTraj_of_ge hrest (show tEnd ≤ L.t2 by linarith)
        have hbc0 := planTraj_of_le hrest le_rfl
        simp only [h1, ↓reduceIte]; linarith
      · simp only [h1, ↓reduceIte]
        by_cases h2 : t ≤ L.t2
        · have ht_eq : t = L.t2 := le_antisymm h2 hLt2
          have hne : L.t1 ≠ L.t2 := fun h ↦ h1 (ht_eq ▸ h ▸ le_rfl)
          have hbc1 := planTraj_of_ge hrest (show tEnd ≤ L.t2 by linarith)
          have hbc0 := planTraj_of_le hrest le_rfl
          simp only [h2, hne, ↓reduceIte]
          have hne' : L.t2 - L.t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          rw [ht_eq, div_mul_cancel₀ _ hne']
          linarith [hbc0, hbc1]
        · simp only [h2, ↓reduceIte]
          exact planTraj_of_ge hrest hge

private theorem planTraj_continuous {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ xEnd tEnd : ℝ},
      ValidPlan r legs x₀ t₀ xEnd tEnd → Continuous (planTraj legs xEnd)
  | [], _, _, _, _, _ => continuous_const
  | L :: rest, _, _, xEnd, _, hp => by
    cases hp with
    | cons _ _ hleg hrest =>
      have hLv := validLeg_iff.mp hleg
      have ih := planTraj_continuous hrest
      by_cases heq : L.t1 = L.t2
      · have hLx : L.x1 = L.x2 := by
          have h0 := hLv.2.2.2; rw [heq, sub_self, mul_zero] at h0
          linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
        have hg : Continuous (fun t : ℝ ↦ if t ≤ L.t1 then L.x1 else planTraj rest xEnd t) := by
          apply Continuous.if_le continuous_const ih continuous_id continuous_const
          intro t ht
          change t = L.t1 at ht
          rw [ht, heq, planTraj_of_le hrest le_rfl, hLx]
        convert hg using 1
        ext t; rw [planTraj]; by_cases h1 : t ≤ L.t1
        · simp only [h1, ↓reduceIte]
        · have h2 : ¬t ≤ L.t2 := heq ▸ h1
          simp only [h1, h2, ↓reduceIte]
      · have hne : L.t2 - L.t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        have hlin : Continuous (fun t : ℝ ↦
            L.x1 + (L.x2 - L.x1) / (L.t2 - L.t1) * (t - L.t1)) :=
          continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
        have hg : Continuous (fun t : ℝ ↦
            if t ≤ L.t2 then L.x1 + (L.x2 - L.x1) / (L.t2 - L.t1) * (t - L.t1)
            else planTraj rest xEnd t) := by
          apply Continuous.if_le hlin ih continuous_id continuous_const
          intro t ht
          change t = L.t2 at ht
          rw [ht, div_mul_cancel₀ _ hne, planTraj_of_le hrest le_rfl]; ring
        have hf : Continuous (fun t : ℝ ↦
            if t ≤ L.t1 then L.x1
            else if t ≤ L.t2 then L.x1 + (L.x2 - L.x1) / (L.t2 - L.t1) * (t - L.t1)
            else planTraj rest xEnd t) := by
          apply Continuous.if_le continuous_const hg continuous_id continuous_const
          intro t ht
          change t = L.t1 at ht
          simp only [ht, hLv.2.1, ↓reduceIte, sub_self, mul_zero, add_zero]
        convert hf using 1
        ext t; rw [planTraj]; simp only [heq, ↓reduceIte]

/-- Truncate a nonempty `ValidPlan` at any time `tStar ∈ [t₀, tEnd]` to reach
`(planTraj legs xEnd tStar, tStar)`, preserving `Nodup` and robot membership. -/
private theorem planTraj_truncate {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ xEnd tEnd tStar : ℝ},
      ValidPlan r legs x₀ t₀ xEnd tEnd → legs ≠ [] → (legs.map (·.rob)).Nodup →
      t₀ ≤ tStar → tStar ≤ tEnd →
      ∃ pre : List (RelayLeg n),
        ValidPlan r pre x₀ t₀ (planTraj legs xEnd tStar) tStar ∧
        pre ≠ [] ∧ (pre.map (·.rob)).Nodup ∧
        ∀ A ∈ pre, ∃ L ∈ legs, A.rob = L.rob
  | [], _, _, _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | L :: rest, _, _, xEnd, tEnd, tStar, hp, _, hnd, h0, hE => by
    cases hp with
    | cons hxL htL hlegL hrest =>
      rw [List.map_cons, List.nodup_cons] at hnd
      have hLv := validLeg_iff.mp hlegL
      have hLt1 : L.t1 ≤ tStar := htL ▸ h0
      by_cases hle2 : tStar ≤ L.t2
      · set xStar := planTraj (L :: rest) xEnd tStar
        have hxStar_move : |xStar - L.x1| ≤ (r L.rob).speed * (tStar - L.t1) := by
          unfold xStar planTraj
          by_cases hle1 : tStar ≤ L.t1
          · have heq : tStar = L.t1 := le_antisymm hle1 hLt1
            simp [heq]
          · simp only [hle1, hle2, ↓reduceIte]
            have hlt1 : L.t1 < tStar := not_le.mp hle1
            have hne : L.t1 ≠ L.t2 := ne_of_lt (lt_of_lt_of_le hlt1 hle2)
            simp only [hne, ↓reduceIte]
            have hpos : 0 < L.t2 - L.t1 := sub_pos.mpr (lt_of_lt_of_le hlt1 hle2)
            have hfrac : L.x1 + (L.x2 - L.x1) / (L.t2 - L.t1) * (tStar - L.t1) - L.x1 =
                (L.x2 - L.x1) * ((tStar - L.t1) / (L.t2 - L.t1)) := by ring
            rw [hfrac, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hLt1) hpos.le)]
            have h1 := mul_le_mul_of_nonneg_right hLv.2.2.2
              (div_nonneg (sub_nonneg.mpr hLt1) hpos.le)
            have h2 : (r L.rob).speed * (L.t2 - L.t1) * ((tStar - L.t1) / (L.t2 - L.t1)) =
                (r L.rob).speed * (tStar - L.t1) := by field_simp [hpos.ne']
            linarith
        let L' : RelayLeg n := { rob := L.rob, t1 := L.t1, t2 := tStar, x1 := L.x1, x2 := xStar }
        have hL' : ValidLeg r L' := by
          rw [validLeg_iff]
          exact ⟨hLv.1, hLt1, hLv.2.2.1, hxStar_move⟩
        refine ⟨[L'], .cons hxL htL hL' (.nil rfl rfl (le_trans hLv.1 hLt1)),
          List.cons_ne_nil _ _, List.nodup_singleton _, fun A hA ↦ ?_⟩
        rw [List.mem_singleton.mp hA]; exact ⟨L, List.mem_cons_self, rfl⟩
      · have hgt2 : L.t2 < tStar := not_le.mp hle2
        have hrest_ne : rest ≠ [] := by
          rintro rfl; cases hrest with | nil _ ht' _ => linarith
        obtain ⟨pre, hpre, _, hndP, hsubP⟩ :=
          planTraj_truncate hrest hrest_ne hnd.2 hgt2.le hE
        have htraj_eq : planTraj (L :: rest) xEnd tStar = planTraj rest xEnd tStar := by
          rw [planTraj]
          have h1 : ¬tStar ≤ L.t1 := not_le.mpr (lt_of_le_of_lt hLv.2.1 hgt2)
          simp only [h1, hle2, ↓reduceIte]
        rw [htraj_eq]
        refine ⟨L :: pre, .cons hxL htL hlegL hpre, List.cons_ne_nil _ _, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, hndP⟩
          obtain ⟨A, hA, hAL⟩ := List.mem_map.mp hm
          obtain ⟨M, hM, hAM⟩ := hsubP A hA
          exact hnd.1 (List.mem_map.mpr ⟨M, hM, hAM.symm.trans hAL⟩)
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hA'
          · exact ⟨A, List.mem_cons_self, rfl⟩
          · obtain ⟨M, hM, hAM⟩ := hsubP A hA'
            exact ⟨M, List.mem_cons_of_mem _ hM, hAM⟩

/-- Extend the final leg of a nonempty `ValidPlan` by waiting at `xEnd` until `tWait ≥ tEnd`. -/
private theorem validPlan_wait_end {n : ℕ} {r : Fin n → Robot} :
    ∀ {legs : List (RelayLeg n)} {x₀ t₀ xEnd tEnd tWait : ℝ},
      ValidPlan r legs x₀ t₀ xEnd tEnd → legs ≠ [] → tEnd ≤ tWait →
      ∃ legs' : List (RelayLeg n),
        ValidPlan r legs' x₀ t₀ xEnd tWait ∧ legs'.map (·.rob) = legs.map (·.rob)
  | [], _, _, _, _, _, _, hne, _ => False.elim (hne rfl)
  | [L], _, _, xEnd, tEnd, tWait, hp, _, hle => by
    cases hp with
    | cons hxL htL hleg hrest =>
      cases hrest with
      | nil hx2 ht2 _ =>
        have hLv := validLeg_iff.mp hleg
        let L' : RelayLeg n := { rob := L.rob, t1 := L.t1, t2 := tWait, x1 := L.x1, x2 := L.x2 }
        have hL' : ValidLeg r L' := by
          rw [validLeg_iff]
          refine ⟨hLv.1, le_trans hLv.2.1 (ht2 ▸ hle), hLv.2.2.1, ?_⟩
          exact le_trans hLv.2.2.2
            (mul_le_mul_of_nonneg_left (by linarith) (r L.rob).speed_pos.le)
        refine ⟨[L'], .cons hxL htL hL'
          (.nil hx2 rfl (le_trans hLv.1 (le_trans hLv.2.1 (ht2 ▸ hle)))), rfl⟩
  | L :: K :: rest, _, _, xEnd, tEnd, tWait, hp, _, hle => by
    cases hp with
    | cons hxL htL hleg hrest =>
      obtain ⟨tail', htail', hmap⟩ :=
        validPlan_wait_end hrest (List.cons_ne_nil _ _) hle
      exact ⟨L :: tail', .cons hxL htL hleg htail', by simp [hmap]⟩

/-- Enter a `bpeChain` from any time `tStar ∈ [T_G, T]` at `(bpeCurve r G tStar, tStar)`,
producing a `Nodup` `ValidPlan` from `(bpeCurve r G tStar, tStar)` to `(1, T)` on a subset
of `G`. -/
private theorem bpeChain_suffix_at {n : ℕ} {r : Fin n → Robot} {G : List (RelayLeg n)}
    {X_G T_G T tStar : ℝ}
    (hplan : ValidPlan r G X_G T_G 1 T)
    (hvel : ∀ M ∈ G, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1))
    (hnd : (G.map (·.rob)).Nodup) (hG_ne : G ≠ [])
    (hT_le : T_G ≤ tStar) (ht_le : tStar ≤ T) :
    ∃ suf : List (RelayLeg n),
      ValidPlan r suf (bpeCurve r G tStar) tStar 1 T ∧
      (suf.map (·.rob)).Nodup ∧
      ∀ A ∈ suf, ∃ M ∈ G, A.rob = M.rob := by
  obtain ⟨pre, M, tail, hG_eq, hpM, hMt1, hMt2, hbcM, _⟩ :=
    bpeCurve_mem_leg hplan hvel hG_ne hT_le ht_le
  cases hpM with
  | cons _ _ hMleg htail =>
    have hMv := validLeg_iff.mp hMleg
    have hvM := (r M.rob).speed_pos
    have hM_in : M ∈ G := by rw [hG_eq]; exact List.mem_append_right _ List.mem_cons_self
    have hMvel := hvel M hM_in
    set xStar := M.x1 + (r M.rob).speed * (tStar - M.t1)
    let M' : RelayLeg n := { rob := M.rob, t1 := tStar, t2 := M.t2, x1 := xStar, x2 := M.x2 }
    have hM' : ValidLeg r M' := by
      rw [validLeg_iff]
      refine ⟨le_trans hMv.1 hMt1, hMt2, ?_, ?_⟩
      · simp only [M']
        have htri : |xStar - (r M.rob).pos| ≤ |xStar - M.x1| + |M.x1 - (r M.rob).pos| := by
          simpa using abs_sub_le xStar M.x1 (r M.rob).pos
        have hdiff : xStar - M.x1 = (r M.rob).speed * (tStar - M.t1) := by simp only [xStar]; ring
        rw [hdiff, abs_of_nonneg (mul_nonneg hvM.le (sub_nonneg.mpr hMt1))] at htri
        linarith [hMv.2.2.1]
      · simp only [M']
        have hdiff : M.x2 - xStar = (r M.rob).speed * (M.t2 - tStar) := by
          simp only [xStar]; linarith
        rw [hdiff, abs_of_nonneg (mul_nonneg hvM.le (sub_nonneg.mpr hMt2))]
    have hnd_suf : ((M' :: tail).map (·.rob)).Nodup := by
      rw [hG_eq, List.map_append, List.nodup_append] at hnd
      simpa [M'] using hnd.2.1
    refine ⟨M' :: tail, hbcM.symm ▸ (.cons rfl rfl hM' htail), hnd_suf, fun A hA ↦ ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ⟨M, hM_in, rfl⟩
    · exact ⟨A, by rw [hG_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hA'), rfl⟩

/-- Unified Branch A / Branch B crossing lemma: given an incoming `A_in` reaching `(mW, tW)`
(disjoint from `ord`), robot `w` moving from `(tW, mW)` to `(tOut, mOut)` (`T_G < tOut ≤ T`) with
`bpeCurve r G tOut ≤ mOut` (where `G = bpeChain r ord T`), either:
- (Branch A) `A_in` + `G` yields a `w`-free `Nodup` `ValidPlan` from `0` to `(1, T)` using only
  `R_+` and speeds `< v_w`, or
- (Branch B) `w` crosses `G` (or meets `G.head` at `(T_G, X_G)`), producing `M' ∈ G` and a handoff
  point `(t', m')` satisfying all `w`-to-`M'.rob` handoff inequalities (including `tRetOpt`). -/
theorem bpeChain_cross_or_disjoint {n : ℕ} {r : Fin n → Robot} {ord : List (Fin n)}
    {T tW mW tOut mOut : ℝ} {w : Fin n} {tRetOpt : Option ℝ}
    (hr_pos : ∀ i ∈ ord, 0 ≤ (r i).pos) (hr_ne_w : ∀ i ∈ ord, i ≠ w)
    (hr_nd : ord.Nodup) (hsort : ord.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (htW_out : tW ≤ tOut) (htOut_T : tOut ≤ T)
    (hw_move : |mOut - mW| ≤ (r w).speed * (tOut - tW))
    (hA_in : mW = 0 ∨
      ∃ (legsA : List (RelayLeg n)) (tA₀ : ℝ),
        ValidPlan r legsA 0 tA₀ mW tW ∧ legsA ≠ [] ∧ (legsA.map (·.rob)).Nodup ∧
        ∀ L ∈ legsA, (r L.rob).speed < (r w).speed ∧ L.rob ∉ ord)
    (hTG_lt : (bpeScan r ord T).2 < tOut)
    (hbelow : bpeCurve r (bpeChain r ord T) tOut ≤ mOut)
    (hret : ∀ tr : ℝ, tRetOpt = some tr → tOut ≤ tr ∧ mOut ≤ (r w).speed * (tr - tOut)) :
    (∃ (legsP : List (RelayLeg n)) (tP₀ : ℝ),
      ValidPlan r legsP 0 tP₀ 1 T ∧ (legsP.map (·.rob)).Nodup ∧
      ∀ L ∈ legsP, L.rob ≠ w ∧ (0 ≤ (r L.rob).pos ∨ (r L.rob).speed < (r w).speed)) ∨
    (∃ M' ∈ bpeChain r ord T, ∃ (t' m' : ℝ),
      tW ≤ t' ∧ t' ≤ tOut ∧ t' ≤ M'.t2 ∧ 0 ≤ m' ∧
      |m' - mW| ≤ (r w).speed * (t' - tW) ∧
      |m' - (r M'.rob).pos| ≤ (r M'.rob).speed * t' ∧
      M'.x2 - m' ≤ (r M'.rob).speed * (M'.t2 - t') ∧
      ∀ tr : ℝ, tRetOpt = some tr → t' ≤ tr ∧ m' ≤ (r w).speed * (tr - t')) := by
  set G := bpeChain r ord T
  set stG := bpeScan r ord T
  have hch := bpeChain_spec hr_pos hr_nd hsort hT
  have hbd := bpeScan_bounds (r := r) (ord := ord) hT
  have hvelG : ∀ M ∈ G, M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) :=
    fun M hM ↦ (hch.2.2.2.2.1 M hM).1
  have hG_ne : G ≠ [] := by
    rintro hnil
    have hp : ValidPlan r G stG.1 stG.2 1 T := hch.1
    rw [hnil] at hp
    cases hp with | nil _ ht _ => linarith
  have hG_cont : Continuous (bpeCurve r G) := bpeCurve_continuous hch.1 hvelG
  have hG_mono : Monotone (bpeCurve r G) := bpeCurve_mono hch.1 hvelG
  have hG_ge_X : ∀ t, stG.1 ≤ bpeCurve r G t := fun t ↦ by
    rcases le_total t stG.2 with h | h
    · rw [bpeCurve_of_le hch.1 h]
    · rw [← bpeCurve_of_le hch.1 le_rfl]; exact hG_mono h
  have hvw := (r w).speed_pos
  -- Branch A vs Branch B: compare `bpeCurve r G tW` with `mW`.
  by_cases hbrA : bpeCurve r G tW ≤ mW
  · -- Branch A: `A_in` + `G` gives a `w`-free `Nodup` `ValidPlan` from `0` to `(1, T)`.
    left
    rcases hA_in with hmW0 | ⟨legsA, tA₀, hplanA, hA_ne, hndA, hmemA⟩
    · have hXG0 : stG.1 = 0 := le_antisymm (le_trans (hG_ge_X tW) (hmW0 ▸ hbrA)) hbd.1
      refine ⟨G, stG.2, hXG0 ▸ hch.1, hch.2.2.1, fun L hL ↦ ?_⟩
      exact ⟨hr_ne_w L.rob (hch.2.1 L hL), Or.inl (hr_pos L.rob (hch.2.1 L hL))⟩
    · -- IVT on `[tA₀, tW]` for `planTraj legsA mW - bpeCurve r G`.
      have hcontA : Continuous (planTraj legsA mW) := planTraj_continuous hplanA
      have hdiff_cont : Continuous (fun t ↦ planTraj legsA mW t - bpeCurve r G t) :=
        hcontA.sub hG_cont
      have hf0 : planTraj legsA mW tA₀ - bpeCurve r G tA₀ ≤ 0 := by
        rw [planTraj_of_le hplanA le_rfl]; linarith [hG_ge_X tA₀, hbd.1]
      have hf1 : 0 ≤ planTraj legsA mW tW - bpeCurve r G tW := by
        rw [planTraj_of_ge hplanA le_rfl]; linarith
      obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc hplanA.time_bounds.2
        hdiff_cont.continuousOn ⟨hf0, hf1⟩
      have hxStar : planTraj legsA mW tStar = bpeCurve r G tStar := sub_eq_zero.mp htStar_eq
      obtain ⟨preA, hpreA, hpreA_ne, hndPre, hsubPre⟩ :=
        planTraj_truncate hplanA hA_ne hndA htStar_mem.1 htStar_mem.2
      rw [hxStar] at hpreA
      -- Build suffix `sufG` from `(bpeCurve r G tStar, tStar)` to `(1, T)`.
      by_cases htStar_TG : tStar ≤ stG.2
      · have hbc_eq : bpeCurve r G tStar = stG.1 := bpeCurve_of_le hch.1 htStar_TG
        rw [hbc_eq] at hpreA
        obtain ⟨preA', hpreA', hmapA'⟩ := validPlan_wait_end hpreA hpreA_ne htStar_TG
        refine ⟨preA' ++ G, tA₀, hpreA'.append hch.1, ?_, ?_⟩
        · rw [List.map_append, List.nodup_append, hmapA']
          refine ⟨hndPre, hch.2.2.1, fun a ha b hb hEq ↦ ?_⟩
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hb
          obtain ⟨L, hL, hAL⟩ := hsubPre A hA
          exact (hmemA L hL).2 (hAL ▸ hEq ▸ hch.2.1 M hM)
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · have hLmem : L.rob ∈ preA.map (·.rob) := by
              rw [← hmapA']; exact List.mem_map.mpr ⟨L, h1, rfl⟩
            obtain ⟨A, hA, hAL⟩ := List.mem_map.mp hLmem
            obtain ⟨B, hB, hAB⟩ := hsubPre A hA
            have hspd : (r L.rob).speed < (r w).speed := by
              rw [← hAL, hAB]; exact (hmemA B hB).1
            exact ⟨fun hEq ↦ lt_irrefl _ (hEq ▸ hspd), Or.inr hspd⟩
          · exact ⟨hr_ne_w L.rob (hch.2.1 L h2), Or.inl (hr_pos L.rob (hch.2.1 L h2))⟩
      · have hTG_le : stG.2 ≤ tStar := (not_le.mp htStar_TG).le
        have htStar_T : tStar ≤ T := le_trans htStar_mem.2 (le_trans htW_out htOut_T)
        obtain ⟨sufG, hsufG, hndSuf, hsubSuf⟩ :=
          bpeChain_suffix_at hch.1 hvelG hch.2.2.1 hG_ne hTG_le htStar_T
        refine ⟨preA ++ sufG, tA₀, hpreA.append hsufG, ?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hndPre, hndSuf, fun a ha b hb hEq ↦ ?_⟩
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
          obtain ⟨L, hL, hAL⟩ := hsubPre A hA
          obtain ⟨M, hM, hBM⟩ := hsubSuf B hB
          exact (hmemA L hL).2 (hAL ▸ hEq ▸ hBM ▸ hch.2.1 M hM)
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · obtain ⟨B, hB, hLB⟩ := hsubPre L h1
            have hspd : (r L.rob).speed < (r w).speed := hLB ▸ (hmemA B hB).1
            exact ⟨fun hEq ↦ lt_irrefl _ (hEq ▸ hspd), Or.inr hspd⟩
          · obtain ⟨M, hM, hLM⟩ := hsubSuf L h2
            exact ⟨hLM ▸ hr_ne_w M.rob (hch.2.1 M hM), Or.inl (hLM ▸ hr_pos M.rob (hch.2.1 M hM))⟩
  · -- Branch B: `mW < bpeCurve r G tW`.
    right
    have hmW_lt : mW < bpeCurve r G tW := not_le.mp hbrA
    have htW_lt_out : tW < tOut := by
      rcases eq_or_lt_of_le htW_out with heq | hlt
      · exfalso
        have hm_eq : mOut = mW := by
          rw [heq, sub_self, mul_zero] at hw_move
          linarith [(abs_le.mp hw_move).1, (abs_le.mp hw_move).2]
        rw [heq] at hmW_lt; linarith
      · exact hlt
    have hdt_pos : 0 < tOut - tW := sub_pos.mpr htW_lt_out
    let wLine : ℝ → ℝ := fun t ↦ mW + (mOut - mW) / (tOut - tW) * (t - tW)
    have hwLine_cont : Continuous wLine :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    have hwLine_tW : wLine tW = mW := by simp [wLine]
    have hwLine_tOut : wLine tOut = mOut := by
      simp only [wLine]; rw [div_mul_cancel₀ _ hdt_pos.ne']; ring
    have hwLine_step : ∀ t, tW ≤ t → t ≤ tOut →
        |wLine t - mW| ≤ (r w).speed * (t - tW) ∧
        |mOut - wLine t| ≤ (r w).speed * (tOut - t) := by
      intro t h1 h2
      constructor
      · have heq : wLine t - mW = (mOut - mW) * ((t - tW) / (tOut - tW)) := by simp [wLine]; ring
        rw [heq, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) hdt_pos.le)]
        have hmul := mul_le_mul_of_nonneg_right hw_move
          (div_nonneg (sub_nonneg.mpr h1) hdt_pos.le)
        have hsimp : (r w).speed * (tOut - tW) * ((t - tW) / (tOut - tW)) =
            (r w).speed * (t - tW) := by field_simp [hdt_pos.ne']
        linarith
      · have heq : mOut - wLine t = (mOut - mW) * ((tOut - t) / (tOut - tW)) := by
          simp only [wLine]; field_simp [hdt_pos.ne']; ring
        rw [heq, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h2) hdt_pos.le)]
        have hmul := mul_le_mul_of_nonneg_right hw_move
          (div_nonneg (sub_nonneg.mpr h2) hdt_pos.le)
        have hsimp : (r w).speed * (tOut - tW) * ((tOut - t) / (tOut - tW)) =
            (r w).speed * (tOut - t) := by field_simp [hdt_pos.ne']
        linarith
    -- Helper: once we have `tStar ∈ [max tW stG.2, tOut]` with `wLine tStar = bpeCurve r G tStar`,
    -- extract `M' ∈ G` and verify all handoff inequalities!
    have hfrom_cross : ∀ tStar : ℝ, tW ≤ tStar → stG.2 ≤ tStar → tStar ≤ tOut →
        wLine tStar = bpeCurve r G tStar →
        ∃ M' ∈ G, ∃ (t' m' : ℝ),
          tW ≤ t' ∧ t' ≤ tOut ∧ t' ≤ M'.t2 ∧ 0 ≤ m' ∧
          |m' - mW| ≤ (r w).speed * (t' - tW) ∧
          |m' - (r M'.rob).pos| ≤ (r M'.rob).speed * t' ∧
          M'.x2 - m' ≤ (r M'.rob).speed * (M'.t2 - t') ∧
          ∀ tr : ℝ, tRetOpt = some tr → t' ≤ tr ∧ m' ≤ (r w).speed * (tr - t') := by
      intro tStar h1 h2 h3 heq
      obtain ⟨pre, M', suf, hG_eq, _, hMt1, hMt2, hbcM, _⟩ :=
        bpeCurve_mem_leg hch.1 hvelG hG_ne h2 (le_trans h3 htOut_T)
      have hM'_in : M' ∈ G := by
        change M' ∈ bpeChain r ord T; rw [hG_eq]; exact List.mem_append_right _ List.mem_cons_self
      have hM'v := validLeg_iff.mp (hch.1.leg_valid hM'_in)
      have hM'vel := hvelG M' hM'_in
      have hvM' := (r M'.rob).speed_pos
      have hws := hwLine_step tStar h1 h3
      refine ⟨M', hM'_in, tStar, wLine tStar, h1, h3, hMt2, ?_, hws.1, ?_, ?_, ?_⟩
      · rw [heq]; exact le_trans hbd.1 (hG_ge_X tStar)
      · rw [heq, hbcM]
        have htri : |M'.x1 + (r M'.rob).speed * (tStar - M'.t1) - (r M'.rob).pos| ≤
            |(r M'.rob).speed * (tStar - M'.t1)| + |M'.x1 - (r M'.rob).pos| := by
          have : M'.x1 + (r M'.rob).speed * (tStar - M'.t1) - (r M'.rob).pos =
              (r M'.rob).speed * (tStar - M'.t1) + (M'.x1 - (r M'.rob).pos) := by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_of_nonneg (mul_nonneg hvM'.le (sub_nonneg.mpr hMt1))] at htri
        linarith [hM'v.2.2.1]
      · rw [heq, hbcM]; linarith
      · intro tr htr
        have htr' := hret tr htr
        have hlo := (abs_le.mp hws.2).1
        exact ⟨le_trans h3 htr'.1, by linarith⟩
    -- Compare `stG.2` with `tW`, and if `tW < stG.2`, compare `wLine stG.2` with `stG.1`.
    by_cases hTG_tW : stG.2 ≤ tW
    · have hdiff_cont : Continuous (fun t ↦ wLine t - bpeCurve r G t) := hwLine_cont.sub hG_cont
      have h0 : wLine tW - bpeCurve r G tW ≤ 0 := by rw [hwLine_tW]; linarith
      have h1 : 0 ≤ wLine tOut - bpeCurve r G tOut := by rw [hwLine_tOut]; linarith
      obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc htW_out
        hdiff_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h0, h1⟩)
      exact hfrom_cross tStar htStar_mem.1 (le_trans hTG_tW htStar_mem.1) htStar_mem.2
        (sub_eq_zero.mp htStar_eq)
    · have htW_lt_TG : tW < stG.2 := not_le.mp hTG_tW
      have hmW_lt_XG : mW < stG.1 := by rwa [bpeCurve_of_le hch.1 htW_lt_TG.le] at hmW_lt
      by_cases hwTG : wLine stG.2 ≤ stG.1
      · have hdiff_cont : Continuous (fun t ↦ wLine t - bpeCurve r G t) := hwLine_cont.sub hG_cont
        have h0 : wLine stG.2 - bpeCurve r G stG.2 ≤ 0 := by
          rw [bpeCurve_of_le hch.1 le_rfl]; linarith
        have h1 : 0 ≤ wLine tOut - bpeCurve r G tOut := by rw [hwLine_tOut]; linarith
        obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc hTG_lt.le
          hdiff_cont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h0, h1⟩)
        exact hfrom_cross tStar (le_trans htW_lt_TG.le htStar_mem.1) htStar_mem.1 htStar_mem.2
          (sub_eq_zero.mp htStar_eq)
      · -- `mW < stG.1 < wLine stG.2`: hand off directly to `G.head` at `(t' = stG.2, m' = stG.1)`!
        have hXG_lt : stG.1 < wLine stG.2 := not_le.mp hwTG
        cases hG_cases : G with
        | nil => exact False.elim (hG_ne hG_cases)
        | cons M₀ restG =>
          have hM₀_in : M₀ ∈ G := by rw [hG_cases]; exact List.mem_cons_self
          have hpG : ValidPlan r G stG.1 stG.2 1 T := hch.1
          rw [hG_cases] at hpG
          cases hpG with
          | cons hxM₀ htM₀ hM₀_leg _ =>
            have hM₀v := validLeg_iff.mp hM₀_leg
            have hM₀vel := hvelG M₀ hM₀_in
            have hws := hwLine_step stG.2 htW_lt_TG.le hTG_lt.le
            refine ⟨M₀, List.mem_cons_self, stG.2, stG.1, htW_lt_TG.le, hTG_lt.le,
              htM₀ ▸ hM₀v.2.1, hbd.1, ?_, ?_, ?_, ?_⟩
            · rw [abs_of_pos (sub_pos.mpr hmW_lt_XG)]
              linarith [(abs_le.mp hws.1).2]
            · rw [← hxM₀, ← htM₀]; exact hM₀v.2.2.1
            · rw [← hxM₀, ← htM₀]; linarith
            · intro tr htr
              have htr' := hret tr htr
              have hlo := (abs_le.mp hws.2).1
              exact ⟨le_trans hTG_lt.le htr'.1, by linarith⟩


end Papers.arxiv_2105_03545
