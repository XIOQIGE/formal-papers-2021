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

public import Papers.arxiv_2105_03545.BroadcastDecision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 Exact Broadcast Decision Procedure: Soundness

This module proves exact soundness of `canBroadcastOneDirM` and `canBroadcastAlg` defined in
`BroadcastDecision.lean`: returning `true` guarantees a genuine Lipschitz `Schedule` solving
Broadcast by deadline `T`.

## Main results

- `canBroadcastOneDirM_sound`: soundness of the single-direction decision pass.
- `canBroadcastAlg_sound`: soundness of the bidirectional `O(n^2)` Broadcast decision procedure.
-/

public section

namespace Papers.arxiv_2105_03545

/-! ### Part 3: Structural Soundness Helpers -/

/-- Truncate any `ValidPlan` from `0` to `(m, t)` with `1 ≤ m` to reach `1` at some `t₁ ≤ t`,
preserving `Nodup` and keeping robots a subset of the original plan. -/
private theorem validPlan_truncate_one {n : ℕ} {r : Fin n → Robot} {legs : List (RelayLeg n)}
    {x₀ t₀ m t : ℝ} (hplan : ValidPlan r legs x₀ t₀ m t) (hx0 : x₀ ≤ 1) (hm : 1 ≤ m)
    (hnd : (legs.map (·.rob)).Nodup) :
    ∃ (legs' : List (RelayLeg n)) (t₁ : ℝ),
      ValidPlan r legs' x₀ t₀ 1 t₁ ∧ t₁ ≤ t ∧
      (legs'.map (·.rob)).Nodup ∧ (∀ L ∈ legs', ∃ M ∈ legs, L.rob = M.rob) := by
  induction hplan with
  | @nil x₀ t₀ x₁ t₁ hx ht hnn =>
    have hx1 : x₀ = 1 := le_antisymm hx0 (hx ▸ hm)
    exact ⟨[], t₀, .nil hx1 rfl hnn, le_of_eq ht, List.nodup_nil, fun _ h ↦ nomatch h⟩
  | @cons L rest x₀ t₀ xEnd tEnd hx ht hleg hrest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hL := validLeg_iff.mp hleg
    by_cases h1 : 1 ≤ L.x2
    · have hv := (r L.rob).speed_pos
      have hmove : L.x2 - L.x1 ≤ (r L.rob).speed * (L.t2 - L.t1) := (abs_le.mp hL.2.2.2).2
      set t₁ := L.t1 + (1 - L.x1) / (r L.rob).speed
      have h1_ge : 0 ≤ 1 - L.x1 := by linarith
      have ht1_ge : L.t1 ≤ t₁ := by
        simp only [t₁]; linarith [div_nonneg h1_ge hv.le]
      have ht1_le : t₁ ≤ L.t2 := by
        simp only [t₁]
        have hdiv : (1 - L.x1) / (r L.rob).speed ≤ L.t2 - L.t1 := by
          rw [div_le_iff₀ hv]; linarith
        linarith
      let L' : RelayLeg n := { rob := L.rob, t1 := L.t1, t2 := t₁, x1 := L.x1, x2 := 1 }
      have hL' : ValidLeg r L' := by
        rw [validLeg_iff]
        refine ⟨hL.1, ht1_ge, hL.2.2.1, ?_⟩
        simp only [L']
        have hmul : (r L.rob).speed * (t₁ - L.t1) = 1 - L.x1 := by
          simp only [t₁]; field_simp [hv.ne']; ring
        rw [hmul, abs_of_nonneg h1_ge]
      refine ⟨[L'], t₁, .cons hx ht hL' (.nil rfl rfl (le_trans hL.1 ht1_ge)),
        le_trans ht1_le hrest.time_bounds.2, List.nodup_singleton _, ?_⟩
      intro A hA
      rw [List.mem_singleton.mp hA]
      exact ⟨L, List.mem_cons_self, rfl⟩
    · have hx2_le : L.x2 ≤ 1 := (not_le.mp h1).le
      obtain ⟨rest', t₁, hrest', ht1_le, hnd', hsub⟩ := ih hx2_le hm hnd.2
      refine ⟨L :: rest', t₁, .cons hx ht hleg hrest', ht1_le, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd'⟩
        intro hmem
        obtain ⟨A, hA, hArob⟩ := List.mem_map.mp hmem
        obtain ⟨M, hM, hAM⟩ := hsub A hA
        exact hnd.1 (List.mem_map.mpr ⟨M, hM, hAM.symm.trans hArob⟩)
      · intro A hA
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact ⟨A, List.mem_cons_self, rfl⟩
        · obtain ⟨M, hM, hAM⟩ := hsub A hA'
          exact ⟨M, List.mem_cons_of_mem _ hM, hAM⟩

/-- Enter a rightward-moving `bpeChain` plan `legs₂` from `(m, t)` via robot `z` (`z ∉ legs₂`) when
`0 ≤ t ≤ Tz`, `m ≤ 1`, `|m - (r z).pos| ≤ (r z).speed * t`, and `X - m ≤ (r z).speed * (Tz - t)`:
either `z` goes directly to `(X, Tz)`, or `z` waits at `m` until a leg of `legs₂` passes through
`m`. -/
private theorem bpeChain_enter_from {n : ℕ} {r : Fin n → Robot} {legs₂ : List (RelayLeg n)}
    {X Tz T : ℝ} {z : Fin n} {m t : ℝ}
    (hplan₂ : ValidPlan r legs₂ X Tz 1 T)
    (hvel₂ : ∀ L ∈ legs₂, L.x2 - L.x1 = (r L.rob).speed * (L.t2 - L.t1))
    (hnd₂ : (legs₂.map (·.rob)).Nodup)
    (hz_not : ∀ L ∈ legs₂, L.rob ≠ z)
    (ht0 : 0 ≤ t) (htTz : t ≤ Tz) (hm1 : m ≤ 1)
    (hz_init : |m - (r z).pos| ≤ (r z).speed * t)
    (hz_reach : X - m ≤ (r z).speed * (Tz - t)) :
    ∃ legsSuf : List (RelayLeg n),
      ValidPlan r legsSuf m t 1 T ∧
      (legsSuf.map (·.rob)).Nodup ∧
      ∀ L ∈ legsSuf,
        L.rob = z ∨ ∃ M ∈ legs₂, L.rob = M.rob ∧ L.t2 = M.t2 ∧ L.x2 = M.x2 ∧ M.t1 ≤ L.t1 := by
  by_cases hback : m - X ≤ (r z).speed * (Tz - t)
  · let Lz : RelayLeg n := { rob := z, t1 := t, t2 := Tz, x1 := m, x2 := X }
    have hLz : ValidLeg r Lz := by
      rw [validLeg_iff]
      exact ⟨ht0, htTz, hz_init, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    refine ⟨Lz :: legs₂, .cons rfl rfl hLz hplan₂, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm ↦ by
        obtain ⟨M, hM, hMz⟩ := List.mem_map.mp hm
        exact hz_not M hM hMz, hnd₂⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact Or.inl rfl
      · exact Or.inr ⟨L, hL', rfl, rfl, rfl, le_rfl⟩
  · -- Here `X < m ≤ 1`, so `legs₂` passes through `m` at some `t_* ≥ Tz ≥ t`; `z` waits at `m`.
    have hXm : X < m := by
      have hvz := (r z).speed_pos
      have hgt : (r z).speed * (Tz - t) < m - X := not_le.mp hback
      nlinarith
    have hfind : ∀ (l : List (RelayLeg n)) (xStart tStart : ℝ),
        ValidPlan r l xStart tStart 1 T →
        (∀ L ∈ l, L.x2 - L.x1 = (r L.rob).speed * (L.t2 - L.t1)) →
        (l.map (·.rob)).Nodup →
        xStart ≤ m → m ≤ 1 → t ≤ tStart →
        ∃ (tStar : ℝ) (suf : List (RelayLeg n)),
          tStart ≤ tStar ∧ ValidPlan r suf m tStar 1 T ∧
          (suf.map (·.rob)).Nodup ∧
          ∀ L ∈ suf, ∃ M ∈ l, L.rob = M.rob ∧ L.t2 = M.t2 ∧ L.x2 = M.x2 ∧ M.t1 ≤ L.t1 := by
      intro l
      induction l with
      | nil =>
        intro xStart tStart hp _ _ hxm hm1' _
        cases hp with
        | nil hx ht hnn =>
          have hm_eq : m = 1 := le_antisymm hm1' (hx ▸ hxm)
          exact ⟨tStart, [], le_rfl, .nil hm_eq ht hnn, List.nodup_nil, fun _ h ↦ nomatch h⟩
      | cons L rest ih =>
        intro xStart tStart hp hvel hnd hxm hm1' htS
        cases hp with
        | cons hxL htL hlegL hrest =>
          rw [List.map_cons, List.nodup_cons] at hnd
          have hLvel := hvel L List.mem_cons_self
          have hL := validLeg_iff.mp hlegL
          have hvL := (r L.rob).speed_pos
          by_cases hmL : m ≤ L.x2
          · set tStar := L.t1 + (m - L.x1) / (r L.rob).speed
            have hm_ge : 0 ≤ m - L.x1 := by linarith
            have htS_ge : L.t1 ≤ tStar := by
              simp only [tStar]; linarith [div_nonneg hm_ge hvL.le]
            have htS_le : tStar ≤ L.t2 := by
              simp only [tStar]
              have hdiv : (m - L.x1) / (r L.rob).speed ≤ L.t2 - L.t1 := by
                rw [div_le_iff₀ hvL]; linarith
              linarith
            let L' : RelayLeg n := { rob := L.rob, t1 := tStar, t2 := L.t2, x1 := m, x2 := L.x2 }
            have hL' : ValidLeg r L' := by
              rw [validLeg_iff]
              refine ⟨le_trans hL.1 htS_ge, htS_le, ?_, ?_⟩
              · simp only [L']
                have hdiff : m - L.x1 = (r L.rob).speed * (tStar - L.t1) := by
                  simp only [tStar]; field_simp [hvL.ne']; ring
                have htri : |m - (r L.rob).pos| ≤ |m - L.x1| + |L.x1 - (r L.rob).pos| := by
                  simpa using abs_sub_le m L.x1 (r L.rob).pos
                rw [hdiff, abs_of_nonneg (mul_nonneg hvL.le (sub_nonneg.mpr htS_ge))] at htri
                linarith [hL.2.2.1]
              · simp only [L']
                have hdiff : L.x2 - m = (r L.rob).speed * (L.t2 - tStar) := by
                  simp only [tStar]; field_simp [hvL.ne']; linarith
                rw [hdiff, abs_of_nonneg (mul_nonneg hvL.le (sub_nonneg.mpr htS_le))]
            refine ⟨tStar, L' :: rest, htL ▸ htS_ge, .cons rfl rfl hL' hrest,
              by simpa [L'] using List.nodup_cons.mpr hnd, ?_⟩
            intro A hA
            rcases List.mem_cons.mp hA with rfl | hA'
            · exact ⟨L, List.mem_cons_self, rfl, rfl, rfl, htS_ge⟩
            · exact ⟨A, List.mem_cons_of_mem _ hA', rfl, rfl, rfl, le_rfl⟩
          · obtain ⟨tStar, suf, htStar, hsuf, hndS, hsubS⟩ :=
              ih L.x2 L.t2 hrest (fun M hM ↦ hvel M (List.mem_cons_of_mem _ hM)) hnd.2
                (not_le.mp hmL).le hm1' (le_trans htS (htL ▸ hL.2.1))
            exact ⟨tStar, suf, le_trans (htL ▸ hL.2.1) htStar, hsuf, hndS, fun A hA ↦ by
              obtain ⟨M, hM, hrestM⟩ := hsubS A hA
              exact ⟨M, List.mem_cons_of_mem _ hM, hrestM⟩⟩
    obtain ⟨tStar, suf, hTz_le, hsuf, hndS, hsubS⟩ :=
      hfind legs₂ X Tz hplan₂ hvel₂ hnd₂ hXm.le hm1 htTz
    let Lz : RelayLeg n := { rob := z, t1 := t, t2 := tStar, x1 := m, x2 := m }
    have hLz : ValidLeg r Lz := by
      rw [validLeg_iff]
      refine ⟨ht0, le_trans htTz hTz_le, hz_init, ?_⟩
      simp only [Lz, sub_self, abs_zero]
      exact mul_nonneg (r z).speed_pos.le (sub_nonneg.mpr (le_trans htTz hTz_le))
    refine ⟨Lz :: suf, .cons rfl rfl hLz hsuf, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hndS⟩
      intro hm
      obtain ⟨A, hA, hAz⟩ := List.mem_map.mp hm
      obtain ⟨M, hM, hAM, _⟩ := hsubS A hA
      exact hz_not M hM (hAM.symm.trans hAz)
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact Or.inl rfl
      · exact Or.inr (hsubS L hL')

/-- Build a negative-side `ValidPlan` on `reflectRobots r` from `lFast` (and optionally `w` when
`tRetOpt = some tRet`). -/
private theorem negPlan_of_tRetOpt {n : ℕ} {r : Fin n → Robot} {lDesc : List (Fin n)} {T : ℝ}
    {w : Fin n}
    (hl_neg : ∀ l ∈ lDesc, (r l).pos < 0) (hl_nd : lDesc.Nodup)
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed)) (hT : 0 ≤ T) :
    let lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
    let st := bpeScan (reflectRobots r) lFast T
    (st.1 ≤ 0 →
      ∃ (legsN : List (RelayLeg n)) (tN : ℝ),
        ValidPlan (reflectRobots r) legsN 0 tN 1 T ∧
        (legsN.map (·.rob)).Nodup ∧
        ∀ L ∈ legsN, L.rob ∈ lDesc ∧ (r w).speed < (r L.rob).speed) ∧
    (0 < st.1 →
      let tRet := st.2 - st.1 / (r w).speed
      0 ≤ tRet → |(r w).pos| ≤ (r w).speed * tRet →
      ∃ (legsN : List (RelayLeg n)) (LN : RelayLeg n),
        ValidPlan (reflectRobots r) legsN 0 tRet 1 T ∧
        (legsN.map (·.rob)).Nodup ∧
        LN ∈ legsN ∧ LN.rob = w ∧ LN.t1 = tRet ∧ LN.x1 = 0 ∧
        ∀ L ∈ legsN, L.rob = w ∨ (L.rob ∈ lDesc ∧ (r w).speed < (r L.rob).speed)) := by
  intro lFast st
  have hlF_pos : ∀ l ∈ lFast, 0 ≤ (reflectRobots r l).pos := fun l hl ↦ by
    simp only [reflectRobots_apply, Robot.reflect_pos]
    linarith [hl_neg l (List.mem_filter.mp hl).1]
  have hlF_nd : lFast.Nodup := hl_nd.filter _
  have hlF_sort :
      lFast.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
    (hl_sort.filter _).imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
  have hspec := bpeChain_spec hlF_pos hlF_nd hlF_sort hT
  have hbd := bpeScan_bounds (r := reflectRobots r) (ord := lFast) hT
  constructor
  · intro hx0
    have hx_eq : st.1 = 0 := le_antisymm hx0 hbd.1
    refine ⟨bpeChain (reflectRobots r) lFast T, st.2, hx_eq ▸ hspec.1, hspec.2.2.1, ?_⟩
    intro L hL
    have hf := List.mem_filter.mp (hspec.2.1 L hL)
    exact ⟨hf.1, of_decide_eq_true hf.2⟩
  · intro hxpos tRet htRet_nn hw_init
    have hvw := (r w).speed_pos
    have htRet_le : tRet ≤ st.2 := by
      simp only [tRet]; linarith [div_pos hxpos hvw]
    let LN : RelayLeg n := { rob := w, t1 := tRet, t2 := st.2, x1 := 0, x2 := st.1 }
    have hLN : ValidLeg (reflectRobots r) LN := by
      rw [validLeg_iff]
      refine ⟨htRet_nn, htRet_le, ?_, ?_⟩
      · simp only [LN, reflectRobots_apply, Robot.reflect_pos, Robot.reflect_speed, zero_sub,
          neg_neg]
        exact hw_init
      · simp only [LN, reflectRobots_apply, Robot.reflect_speed, sub_zero,
          abs_of_pos hxpos]
        have hmul : (r w).speed * (st.2 - tRet) = st.1 := by
          simp only [tRet]; field_simp [hvw.ne']; ring
        rw [hmul]
    refine ⟨LN :: bpeChain (reflectRobots r) lFast T, LN, .cons rfl rfl hLN hspec.1, ?_,
      List.mem_cons_self, rfl, rfl, rfl, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hspec.2.2.1⟩
      intro hm
      obtain ⟨M, hM, hMw⟩ := List.mem_map.mp hm
      have hgt : (r w).speed < (r M.rob).speed :=
        of_decide_eq_true (List.mem_filter.mp (hspec.2.1 M hM)).2
      rw [hMw] at hgt
      exact lt_irrefl _ hgt
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · exact Or.inl rfl
      · have hf := List.mem_filter.mp (hspec.2.1 L hL')
        exact Or.inr ⟨hf.1, of_decide_eq_true hf.2⟩

/-- Short-circuit any robot overlap between an incoming half-broadcast chain `legs₁` and a
BPE-backed suffix `legsSuf` (drawn from `legs₂`, optionally with a disjoint first leg), yielding
either disjointness or a `Nodup` `ValidPlan` from `0` to `(1, T)` avoiding `w` and all robots
with speed `≥ (r w).speed` in `L`. -/
theorem merge_or_shortcircuit {n : ℕ} {r : Fin n → Robot}
    {legs₁ legsSuf legs₂ : List (RelayLeg n)} {t₀ mW tW m t T : ℝ} {w : Fin n}
    (hplan₁ : ValidPlan r legs₁ 0 t₀ mW tW) (hnd₁ : (legs₁.map (·.rob)).Nodup)
    (hmem₁ : ∀ L ∈ legs₁, (r L.rob).speed < (r w).speed ∧
      (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1))
    (hplanS : ValidPlan r legsSuf m t 1 T) (hndS : (legsSuf.map (·.rob)).Nodup)
    (htWt : tW ≤ t)
    (hmemS : ∀ L ∈ legsSuf,
      (L.rob ≠ w ∧ 0 ≤ (r L.rob).pos ∧ ∀ A ∈ legs₁, A.rob ≠ L.rob) ∨
      ∃ M ∈ legs₂, L.rob = M.rob ∧ L.t2 = M.t2 ∧ L.x2 = M.x2 ∧ M.t1 ≤ L.t1)
    (hmem₂ : ∀ M ∈ legs₂, 0 ≤ (r M.rob).pos ∧ M.rob ≠ w ∧ t ≤ M.t1 ∧
      ValidLeg r M ∧ M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) ∧
      0 ≤ M.x1 ∧ (M.x1 = 0 ∨ M.x1 = (r M.rob).pos - (r M.rob).speed * M.t1)) :
    (∀ L ∈ legs₁, ∀ K ∈ legsSuf, L.rob ≠ K.rob) ∨
    ∃ (legsP : List (RelayLeg n)) (tP₀ : ℝ),
      ValidPlan r legsP 0 tP₀ 1 T ∧ (legsP.map (·.rob)).Nodup ∧
      ∀ L ∈ legsP, L.rob ≠ w ∧ (0 ≤ (r L.rob).pos ∨ (r L.rob).speed < (r w).speed) := by
  classical
  by_cases hdisj : ∀ L ∈ legs₁, ∀ K ∈ legsSuf, L.rob ≠ K.rob
  · exact Or.inl hdisj
  · right
    push Not at hdisj
    have hsplit₁ : ∀ (l : List (RelayLeg n)) (xA tA : ℝ),
        ValidPlan r l xA tA mW tW →
        (∃ L ∈ l, ∃ K ∈ legsSuf, L.rob = K.rob) →
        ∃ (pre : List (RelayLeg n)) (L₁ : RelayLeg n) (rest₁ : List (RelayLeg n)),
          l = pre ++ L₁ :: rest₁ ∧
          ValidPlan r pre xA tA L₁.x1 L₁.t1 ∧
          ValidLeg r L₁ ∧
          (∀ A ∈ pre, ∀ K ∈ legsSuf, A.rob ≠ K.rob) ∧
          (∃ K ∈ legsSuf, L₁.rob = K.rob) := by
      intro l
      induction l with
      | nil => intro _ _ _ ⟨_, hm, _⟩; cases hm
      | cons L tl ih =>
        intro xA tA hp hex
        cases hp with
        | cons hxL htL hlegL htl =>
          by_cases hLhit : ∃ K ∈ legsSuf, L.rob = K.rob
          · exact ⟨[], L, tl, rfl, .nil hxL.symm htL.symm (htL ▸ (validLeg_iff.mp hlegL).1),
              hlegL, (fun _ hm ↦ nomatch hm), hLhit⟩
          · have hex' : ∃ A ∈ tl, ∃ K ∈ legsSuf, A.rob = K.rob := by
              obtain ⟨A, hA, K, hK, hEq⟩ := hex
              rcases List.mem_cons.mp hA with rfl | hA'
              · exact False.elim (hLhit ⟨K, hK, hEq⟩)
              · exact ⟨A, hA', K, hK, hEq⟩
            obtain ⟨pre, L₁, rest₁, heq, hpre, hL₁, hpre_disj, hhit⟩ := ih L.x2 L.t2 htl hex'
            refine ⟨L :: pre, L₁, rest₁, by rw [heq]; rfl, .cons hxL htL hlegL hpre, hL₁, ?_, hhit⟩
            intro A hA K hK
            rcases List.mem_cons.mp hA with rfl | hA'
            · exact fun hEq ↦ hLhit ⟨K, hK, hEq⟩
            · exact hpre_disj A hA' K hK
    have hsplitS : ∀ (l : List (RelayLeg n)) (xA tA : ℝ),
        ValidPlan r l xA tA 1 T → ∀ K ∈ l,
        ∃ (preS postS : List (RelayLeg n)),
          l = preS ++ K :: postS ∧ ValidPlan r postS K.x2 K.t2 1 T := by
      intro l
      induction l with
      | nil => intro _ _ _ _ hm; cases hm
      | cons A tl ih =>
        intro xA tA hp K hK
        cases hp with
        | cons _ _ _ htl =>
          rcases List.mem_cons.mp hK with rfl | hK'
          · exact ⟨[], tl, rfl, htl⟩
          · obtain ⟨pS, qS, heq, hq⟩ := ih A.x2 A.t2 htl K hK'
            exact ⟨A :: pS, qS, by rw [heq]; rfl, hq⟩
    obtain ⟨pre, L₁, rest₁, heq₁, hpre, hL₁_leg, hpre_disj, ⟨K, hK_mem, hLK_rob⟩⟩ :=
      hsplit₁ legs₁ 0 t₀ hplan₁ hdisj
    obtain ⟨preS, postS, heqS, hpostS⟩ := hsplitS legsSuf m t hplanS K hK_mem
    have hL₁_mem : L₁ ∈ legs₁ := by rw [heq₁]; exact List.mem_append_right _ List.mem_cons_self
    have hL₁_info := hmem₁ L₁ hL₁_mem
    have hK_info := hmemS K hK_mem
    have hK_not_disj : ¬(K.rob ≠ w ∧ 0 ≤ (r K.rob).pos ∧ ∀ A ∈ legs₁, A.rob ≠ K.rob) :=
      fun h ↦ h.2.2 L₁ hL₁_mem hLK_rob
    obtain ⟨M, hM_mem, hKM_rob, hKM_t2, hKM_x2, _⟩ := hK_info.resolve_left hK_not_disj
    have hM_info := hmem₂ M hM_mem
    have hrob_eq : L₁.rob = M.rob := hLK_rob.trans hKM_rob
    have hL₁_pos : 0 ≤ (r L₁.rob).pos := hrob_eq ▸ hM_info.1
    have hL₁_x1 : L₁.x1 = (r L₁.rob).pos - (r L₁.rob).speed * L₁.t1 := hL₁_info.2 hL₁_pos
    have hL₁_v := validLeg_iff.mp hL₁_leg
    have hM_v := validLeg_iff.mp hM_info.2.2.2.1
    have hL₁_t1_le_tW : L₁.t1 ≤ tW := le_trans hL₁_v.2.1 (hplan₁.leg_t2_le hL₁_mem)
    have ht1_le_Mt1 : L₁.t1 ≤ M.t1 := le_trans hL₁_t1_le_tW (le_trans htWt hM_info.2.2.1)
    have ht1_le_Mt2 : L₁.t1 ≤ M.t2 := le_trans ht1_le_Mt1 hM_v.2.1
    have hpost_nd : (postS.map (·.rob)).Nodup := by
      rw [heqS, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hndS
      exact hndS.2.1.2
    have hK_not_post : K.rob ∉ postS.map (·.rob) := by
      rw [heqS, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hndS
      exact hndS.2.1.1
    rcases hM_info.2.2.2.2.2.2 with hMx0 | hMxRay
    · -- `M` already starts at `0`, so `M :: postS` is a direct `w`-free plan from `0` to `1`!
      have hplanP : ValidPlan r (M :: postS) 0 M.t1 1 T :=
        .cons hMx0 rfl hM_info.2.2.2.1 (hKM_x2 ▸ hKM_t2 ▸ hpostS)
      have hndP : ((M :: postS).map (·.rob)).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hKM_rob ▸ hK_not_post, hpost_nd⟩
      refine ⟨M :: postS, M.t1, hplanP, hndP, ?_⟩
      intro L hL
      rcases List.mem_cons.mp hL with rfl | h3
      · exact ⟨hM_info.2.1, Or.inl hM_info.1⟩
      · have hS := hmemS L (by rw [heqS]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
        rcases hS with ⟨hne, hpos, _⟩ | ⟨N, hN_mem, hLN, _⟩
        · exact ⟨hne, Or.inl hpos⟩
        · have hNi := hmem₂ N hN_mem
          rw [hLN]
          exact ⟨hNi.2.1, Or.inl hNi.1⟩
    · let L' : RelayLeg n := { rob := L₁.rob, t1 := L₁.t1, t2 := K.t2, x1 := L₁.x1, x2 := K.x2 }
      have hL'_leg : ValidLeg r L' := by
        rw [validLeg_iff]
        have hM_vel : M.x2 - M.x1 = (r L₁.rob).speed * (M.t2 - M.t1) := by
          rw [hrob_eq]; exact hM_info.2.2.2.2.1
        have hM_init_lo : (r L₁.rob).pos - (r L₁.rob).speed * M.t1 ≤ M.x1 := by
          have h1 := (abs_le.mp hM_v.2.2.1).1; rw [← hrob_eq] at h1; linarith
        have hvw_pos := (r L₁.rob).speed_pos
        refine ⟨hL₁_v.1, hKM_t2 ▸ ht1_le_Mt2, hL₁_v.2.2.1, ?_⟩
        simp only [L', hKM_x2, hKM_t2]
        rw [abs_le]
        constructor
        · have hMx1_le_x2 : M.x1 ≤ M.x2 := by nlinarith [hM_v.2.1]
          nlinarith
        · rw [← hrob_eq] at hMxRay
          nlinarith
      have hplanP : ValidPlan r (pre ++ L' :: postS) 0 t₀ 1 T :=
        hpre.append (.cons rfl rfl hL'_leg hpostS)
      have hndP : ((pre ++ L' :: postS).map (·.rob)).Nodup := by
        have hpre_nd : (pre.map (·.rob)).Nodup := by
          rw [heq₁, List.map_append, List.nodup_append] at hnd₁; exact hnd₁.1
        have hL1_not_pre : L₁.rob ∉ pre.map (·.rob) := by
          rw [heq₁, List.map_append, List.nodup_append] at hnd₁
          exact fun hm ↦ hnd₁.2.2 _ hm _ List.mem_cons_self rfl
        rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
        refine ⟨hpre_nd, ⟨by simpa [L', hLK_rob] using hK_not_post, hpost_nd⟩, ?_⟩
        intro a ha b hb heq
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hL1_not_pre (heq ▸ ha)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb'
          exact hpre_disj A hA B
            (by rw [heqS]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)) heq
      refine ⟨pre ++ L' :: postS, t₀, hplanP, hndP, ?_⟩
      intro L hL
      rcases List.mem_append.mp hL with h1 | h2
      · have hm := hmem₁ L (by rw [heq₁]; exact List.mem_append_left _ h1)
        exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hm.1), Or.inr hm.1⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ⟨fun heq ↦ lt_irrefl _ (heq ▸ hL₁_info.1), Or.inr hL₁_info.1⟩
        · have hS := hmemS L (by
            rw [heqS]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
          rcases hS with ⟨hne, hpos, _⟩ | ⟨N, hN_mem, hLN, _⟩
          · exact ⟨hne, Or.inl hpos⟩
          · have hNi := hmem₂ N hN_mem
            rw [hLN]
            exact ⟨hNi.2.1, Or.inl hNi.1⟩

/-- Soundness of direct delivery to `+1` by shared robot `w` (both `w ∈ R_+` and `w ∈ L`). -/
private theorem shared_deliver_one_sound {n : ℕ} {r : Fin n → Robot} {lDesc : List (Fin n)} {T : ℝ}
    {w : Fin n} {tW mW : ℝ}
    (hseg : OnSymmInterval r)
    (hl_neg : ∀ i ∈ lDesc, (r i).pos < 0) (hl_nd : lDesc.Nodup)
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (htW_nn : 0 ≤ tW) (hmW_nn : 0 ≤ mW)
    (hray_w : |mW - (r w).pos| ≤ (r w).speed * tW ∧
      (0 ≤ (r w).pos → (r w).pos - (r w).speed * tW = mW) ∧
      ((r w).pos < 0 → tW = -(r w).pos / (r w).speed ∧ mW = 0))
    (hA_in : mW = 0 ∨
      ∃ (legs₁ : List (RelayLeg n)) (t₀ : ℝ),
        ValidPlan r legs₁ 0 t₀ mW tW ∧ legs₁ ≠ [] ∧
        (∀ L ∈ legs₁, (r L.rob).speed < (r w).speed) ∧ (legs₁.map (·.rob)).Nodup)
    (hdel : canWDeliverToOneOpt tW mW (r w).speed
      (let stN := bpeScan (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
       if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)) T = true) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  have hvw := (r w).speed_pos
  set lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
  set stN := bpeScan (reflectRobots r) lFast T
  set tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
  obtain ⟨_, t₁, htW_t1, ht1_T, hreach, hret_all⟩ := (canWDeliverToOneOpt_iff hvw).mp hdel
  have hneg := negPlan_of_tRetOpt (w := w) hl_neg hl_nd hl_sort hT
  -- Case 1: `mW ≥ 1`, so `A_in` already reaches `1` by `tW ≤ T` without `w`!
  by_cases hmW1 : 1 ≤ mW
  · rcases hA_in with hm0 | ⟨legs₁, t₀, hplan₁, _, hmem₁, hnd₁⟩
    · linarith
    · obtain ⟨legsP, tP₁, hplanP, htP_le, hndP, hsubP⟩ :=
        validPlan_truncate_one hplan₁ zero_le_one hmW1 hnd₁
      have hP_lt : ∀ L ∈ legsP, (r L.rob).speed < (r w).speed := fun L hL ↦ by
        obtain ⟨M, hM, hEq⟩ := hsubP L hL; rw [hEq]; exact hmem₁ M hM
      by_cases hxN : stN.1 ≤ 0
      · obtain ⟨legsN, tN, hplanN, hndN, hmemN⟩ := hneg.1 hxN
        exact plans_disjoint_to_broadcast hplanP hplanN (le_trans htP_le (le_trans htW_t1 ht1_T))
          le_rfl hndP hndN (fun L hL M hM hEq ↦ by
            have h1 := hP_lt L hL; have h2 := (hmemN M hM).2; rw [hEq] at h1; linarith)
      · have hxN_pos : 0 < stN.1 := not_le.mp hxN
        set tRet := stN.2 - stN.1 / (r w).speed
        have htRet_eq : tRetOpt = some tRet := by simp [tRetOpt, hxN, tRet]
        have ht1_ret : t₁ + 1 / (r w).speed ≤ tRet := hret_all tRet htRet_eq
        have htRet_nn : 0 ≤ tRet := by linarith [div_pos zero_lt_one hvw]
        have hw_init : |(r w).pos| ≤ (r w).speed * tRet := by
          rcases le_or_gt 0 (r w).pos with hp | hp
          · rw [abs_of_nonneg hp]
            have hmw := hray_w.2.1 hp
            have hmul : (r w).speed * (t₁ + 1 / (r w).speed) = (r w).speed * t₁ + 1 := by
              field_simp [hvw.ne']
            nlinarith [hseg.le_one w]
          · rw [abs_of_neg hp]
            have hmw := (hray_w.2.2 hp).1
            have hmul : (r w).speed * tW = -(r w).pos := by rw [hmw]; field_simp [hvw.ne']
            nlinarith [div_pos zero_lt_one hvw]
        obtain ⟨legsN, _, hplanN, hndN, _, _, _, _, hmemN⟩ := hneg.2 hxN_pos htRet_nn hw_init
        exact plans_disjoint_to_broadcast hplanP hplanN (le_trans htP_le (le_trans htW_t1 ht1_T))
          le_rfl hndP hndN (fun L hL M hM hEq ↦ by
            have h1 := hP_lt L hL
            rcases hmemN M hM with hMw | hMl
            · rw [hEq, hMw] at h1; exact lt_irrefl _ h1
            · rw [hEq] at h1; linarith [hMl.2])
  · -- Case 2: `mW < 1`, so `w` carries the message from `(tW, mW)` to `(t₁, 1)`.
    have hmW_lt : mW < 1 := not_le.mp hmW1
    let Lw : RelayLeg n := { rob := w, t1 := tW, t2 := t₁, x1 := mW, x2 := 1 }
    have hLw : ValidLeg r Lw := by
      rw [validLeg_iff]
      refine ⟨htW_nn, htW_t1, hray_w.1, ?_⟩
      simp only [Lw, abs_of_pos (sub_pos.mpr hmW_lt)]
      exact hreach
    -- Build `legsP` (`[Lw]` when `mW = 0`, else `legs₁ ++ [Lw]`).
    have hP_build : ∃ (legsP : List (RelayLeg n)) (tP₀ : ℝ),
        ValidPlan r legsP 0 tP₀ 1 t₁ ∧ (legsP.map (·.rob)).Nodup ∧ Lw ∈ legsP ∧
        ∀ L ∈ legsP, L.rob = w ∨ (r L.rob).speed < (r w).speed := by
      rcases hA_in with rfl | ⟨legs₁, t₀, hplan₁, _, hmem₁, hnd₁⟩
      · exact ⟨[Lw], tW, .cons rfl rfl hLw (.nil rfl rfl (le_trans htW_nn htW_t1)),
          List.nodup_singleton _, List.mem_cons_self,
          fun L hL ↦ Or.inl (by rw [List.mem_singleton.mp hL])⟩
      · refine ⟨legs₁ ++ [Lw], t₀,
          hplan₁.append (.cons rfl rfl hLw (.nil rfl rfl (le_trans htW_nn htW_t1))), ?_,
          List.mem_append_right _ List.mem_cons_self, ?_⟩
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd₁, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
          rw [List.mem_singleton.mp hb] at heq
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ha
          exact lt_irrefl _ (heq ▸ hmem₁ M hM)
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · exact Or.inr (hmem₁ L h1)
          · exact Or.inl (by rw [List.mem_singleton.mp h2])
    obtain ⟨legsP, tP₀, hplanP, hndP, hLw_mem, hmemP⟩ := hP_build
    by_cases hxN : stN.1 ≤ 0
    · obtain ⟨legsN, tN, hplanN, hndN, hmemN⟩ := hneg.1 hxN
      exact plans_disjoint_to_broadcast hplanP hplanN ht1_T le_rfl hndP hndN (fun L hL M hM hEq ↦ by
        have hMgt := (hmemN M hM).2
        rcases hmemP L hL with hLw' | hLlt
        · rw [hLw'] at hEq; rw [← hEq] at hMgt; exact lt_irrefl _ hMgt
        · rw [hEq] at hLlt; linarith)
    · have hxN_pos : 0 < stN.1 := not_le.mp hxN
      set tRet := stN.2 - stN.1 / (r w).speed
      have htRet_eq : tRetOpt = some tRet := by simp [tRetOpt, hxN, tRet]
      have ht1_ret : t₁ + 1 / (r w).speed ≤ tRet := hret_all tRet htRet_eq
      have htRet_nn : 0 ≤ tRet := by linarith [div_pos zero_lt_one hvw]
      have hw_init : |(r w).pos| ≤ (r w).speed * tRet := by
        rcases le_or_gt 0 (r w).pos with hp | hp
        · rw [abs_of_nonneg hp]
          have hmw := hray_w.2.1 hp
          have hmul : (r w).speed * (t₁ + 1 / (r w).speed) = (r w).speed * t₁ + 1 := by
            field_simp [hvw.ne']
          nlinarith
        · rw [abs_of_neg hp]
          have hmw := (hray_w.2.2 hp).1
          have hmul : (r w).speed * tW = -(r w).pos := by rw [hmw]; field_simp [hvw.ne']
          nlinarith [div_pos zero_lt_one hvw]
      obtain ⟨legsN, LN, hplanN, hndN, hLN_mem, hLN_rob, hLN_t1, hLN_x1, hmemN⟩ :=
        hneg.2 hxN_pos htRet_nn hw_init
      have hbridge : |-LN.x1 - Lw.x2| ≤ (r w).speed * (LN.t1 - Lw.t2) := by
        simp only [Lw, hLN_x1, hLN_t1, neg_zero, zero_sub, abs_neg, abs_one]
        have hmul : (r w).speed * (1 / (r w).speed) = 1 := by field_simp [hvw.ne']
        nlinarith
      exact plans_shared_to_broadcast hplanP hplanN ht1_T le_rfl hndP hndN hLw_mem rfl hLN_mem
        hLN_rob (fun L hL M hM hEq ↦ by
          rcases hmemP L hL with hLw' | hLlt
          · exact hLw'
          · rcases hmemN M hM with hMw | hMgt
            · exact hEq.trans hMw
            · exfalso; rw [hEq] at hLlt; linarith [hMgt.2])
        (by rw [hLN_t1]; simp only [Lw]; linarith [div_pos zero_lt_one hvw]) hbridge

/-- Soundness of shared-robot handoff from `w` to `z` over any `w`-free non-negative-position
available pool `rAvail` (covering both `w ∈ R_+` and `w ∈ L`, including `m > 1`, `mW > 1`,
`m > X + vz * (Tz - t)`, and any overlap `A_in(w) ∩ P_z`). -/
private theorem shared_hand_to_z_sound {n : ℕ} {r : Fin n → Robot} {rAvail lDesc : List (Fin n)}
    {T : ℝ} {w z : Fin n} {tW mW : ℝ}
    (hrA_pos : ∀ i ∈ rAvail, 0 ≤ (r i).pos) (hrA_ne_w : ∀ i ∈ rAvail, i ≠ w)
    (hrA_nd : rAvail.Nodup)
    (hrA_sort : rAvail.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hseg : OnSymmInterval r)
    (hl_neg : ∀ i ∈ lDesc, (r i).pos < 0) (hl_nd : lDesc.Nodup)
    (hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed))
    (hT : 0 ≤ T) (hz_pos : 0 ≤ (r z).pos) (hz_ne_w : z ≠ w)
    (htW_nn : 0 ≤ tW) (hmW_nn : 0 ≤ mW)
    (hray_w : |mW - (r w).pos| ≤ (r w).speed * tW ∧
      (0 ≤ (r w).pos → (r w).pos - (r w).speed * tW = mW) ∧
      ((r w).pos < 0 → tW = -(r w).pos / (r w).speed ∧ mW = 0))
    (hA_in : mW = 0 ∨
      ∃ (legs₁ : List (RelayLeg n)) (t₀ : ℝ),
        ValidPlan r legs₁ 0 t₀ mW tW ∧ legs₁ ≠ [] ∧
        (∀ L ∈ legs₁, (r L.rob).speed < (r w).speed ∧
          (0 ≤ (r L.rob).pos → L.x1 = (r L.rob).pos - (r L.rob).speed * L.t1) ∧ L.rob ≠ z) ∧
        (legs₁.map (·.rob)).Nodup)
    (hhand : canWHandToZOpt tW mW (r w).speed
      (let stN := bpeScan (reflectRobots r)
        (lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))) T
       if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed))
      (r z).pos (r z).speed
      (bpeScan r (rAvail.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T).1
      (bpeScan r (rAvail.filter (fun u ↦ decide ((r z).speed < (r u).speed))) T).2 T = true) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  have hvw := (r w).speed_pos
  have hvz := (r z).speed_pos
  set lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
  set stN := bpeScan (reflectRobots r) lFast T
  set tRetOpt : Option ℝ := if stN.1 ≤ 0 then none else some (stN.2 - stN.1 / (r w).speed)
  set rFastZ := rAvail.filter (fun u ↦ decide ((r z).speed < (r u).speed))
  set stZ := bpeScan r rFastZ T
  have hstZ_bd := bpeScan_bounds (r := r) (ord := rFastZ) hT
  obtain ⟨t, m, ht0, htWt, htTz, hm0, hwm, hzm, hXreach, hret_all⟩ :=
    (canWHandToZOpt_iff hvw hvz hstZ_bd.2.2.2).mp hhand
  have htT : t ≤ T := le_trans htTz hstZ_bd.2.2.2
  -- If `m ≥ 1`, then `w` already can deliver to `1` by `t ≤ T` and return by `tRet`!
  by_cases hm1 : 1 ≤ m
  · apply shared_deliver_one_sound hseg hl_neg hl_nd hl_sort hT htW_nn hmW_nn hray_w
    · rcases hA_in with h0 | ⟨legs₁, t₀, h1, h2, h3, h4⟩
      · exact Or.inl h0
      · exact Or.inr ⟨legs₁, t₀, h1, h2, fun L hL ↦ (h3 L hL).1, h4⟩
    · rw [canWDeliverToOneOpt_iff hvw]
      refine ⟨htW_nn, t, htWt, htT, ?_, ?_⟩
      · linarith [(abs_le.mp hwm).2]
      · intro tr htr
        have htr' := hret_all tr htr
        have h1 : 1 / (r w).speed ≤ tr - t := by
          rw [div_le_iff₀ hvw]; linarith [htr'.2]
        linarith
  · have hm_le1 : m ≤ 1 := (not_le.mp hm1).le
    have hrFZ_pos : ∀ i ∈ rFastZ, 0 ≤ (r i).pos := fun i hi ↦
      hrA_pos i (List.mem_filter.mp hi).1
    have hrFZ_nd : rFastZ.Nodup := hrA_nd.filter _
    have hrFZ_sort : rFastZ.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hrA_sort.filter _
    have hchZ := bpeChain_spec hrFZ_pos hrFZ_nd hrFZ_sort hT
    set legs₂ := bpeChain r rFastZ T
    have hz_not_2 : ∀ L ∈ legs₂, L.rob ≠ z := fun L hL hEq ↦ by
      have hgt : (r z).speed < (r L.rob).speed :=
        of_decide_eq_true (List.mem_filter.mp (hchZ.2.1 L hL)).2
      rw [hEq] at hgt; exact lt_irrefl _ hgt
    obtain ⟨legsSuf, hplanS, hndS, hmemS⟩ := bpeChain_enter_from hchZ.1
      (fun L hL ↦ (hchZ.2.2.2.2.1 L hL).1) hchZ.2.2.1 hz_not_2 ht0 htTz hm_le1 hzm hXreach
    have hneg := negPlan_of_tRetOpt (w := w) hl_neg hl_nd hl_sort hT
    -- Prove `|(r w).pos| ≤ (r w).speed * tr` whenever `tRetOpt = some tr`.
    have hw_init_ret : ∀ tr : ℝ, tRetOpt = some tr → 0 ≤ tr ∧ |(r w).pos| ≤ (r w).speed * tr := by
      intro tr htr
      have htr' := hret_all tr htr
      refine ⟨le_trans ht0 htr'.1, ?_⟩
      rcases le_or_gt 0 (r w).pos with hp | hp
      · rw [abs_of_nonneg hp]
        have hmw := hray_w.2.1 hp
        have hlo := (abs_le.mp hwm).1
        linarith [htr'.2]
      · rw [abs_of_neg hp]
        have hmw := (hray_w.2.2 hp).1
        have hmul : (r w).speed * tW = -(r w).pos := by rw [hmw]; field_simp [hvw.ne']
        nlinarith [htWt, htr'.1]
    have hmem₂_all : ∀ M ∈ legs₂, 0 ≤ (r M.rob).pos ∧ M.rob ≠ w ∧ t ≤ M.t1 ∧
        ValidLeg r M ∧ M.x2 - M.x1 = (r M.rob).speed * (M.t2 - M.t1) ∧
        0 ≤ M.x1 ∧ (M.x1 = 0 ∨ M.x1 = (r M.rob).pos - (r M.rob).speed * M.t1) := by
      intro M hM
      have hMf := List.mem_filter.mp (hchZ.2.1 M hM)
      have hMs := hchZ.2.2.2.2.1 M hM
      have hMt1 : stZ.2 ≤ M.t1 := by
        -- Every leg in `legs₂` starts at or after `stZ.2`.
        clear hmemS hndS hplanS hneg hw_init_ret hA_in hray_w
        have haux : ∀ {l : List (RelayLeg n)} {x₀ t₀ x₁ t₁ : ℝ},
            ValidPlan r l x₀ t₀ x₁ t₁ → ∀ A ∈ l, t₀ ≤ A.t1 := by
          intro l x₀ t₀ x₁ t₁ hp
          induction hp with
          | nil => intro _ hm; cases hm
          | cons _ ht hleg _ ih =>
            intro A hA
            rcases List.mem_cons.mp hA with rfl | hA'
            · exact le_of_eq ht.symm
            · exact le_trans (ht ▸ (validLeg_iff.mp hleg).2.1) (ih A hA')
        exact haux hchZ.1 M hM
      exact ⟨hrA_pos M.rob hMf.1, hrA_ne_w M.rob hMf.1, le_trans htTz hMt1,
        hchZ.1.leg_valid hM, hMs.1, hMs.2.1, hMs.2.2.1⟩
    let Lw : RelayLeg n := { rob := w, t1 := tW, t2 := t, x1 := mW, x2 := m }
    have hLw : ValidLeg r Lw := by
      rw [validLeg_iff]; exact ⟨htW_nn, htWt, hray_w.1, hwm⟩
    have hw_not_S : ∀ L ∈ legsSuf, L.rob ≠ w := fun L hL ↦ by
      rcases hmemS L hL with hLz | ⟨M, hM, hLM, _⟩
      · exact hLz ▸ hz_ne_w
      · exact hLM ▸ (hmem₂_all M hM).2.1
    have hS_pos : ∀ L ∈ legsSuf, 0 ≤ (r L.rob).pos := fun L hL ↦ by
      rcases hmemS L hL with hLz | ⟨M, hM, hLM, _⟩
      · exact hLz ▸ hz_pos
      · exact hLM ▸ (hmem₂_all M hM).1
    -- Helper: finish broadcast given a `w`-free positive plan `legsP` with all robots in `R_+` or
    -- speed `< (r w).speed`.
    have hfinish_disj : ∀ (legsP : List (RelayLeg n)) (tP₀ : ℝ),
        ValidPlan r legsP 0 tP₀ 1 T → (legsP.map (·.rob)).Nodup →
        (∀ L ∈ legsP, L.rob ≠ w ∧ (0 ≤ (r L.rob).pos ∨ (r L.rob).speed < (r w).speed)) →
        ∃ s : Schedule r, SolvesBroadcast s T := by
      intro legsP tP₀ hplanP hndP hmemP
      by_cases hxN : stN.1 ≤ 0
      · obtain ⟨legsN, tN, hplanN, hndN, hmemN⟩ := hneg.1 hxN
        exact plans_disjoint_to_broadcast hplanP hplanN le_rfl le_rfl hndP hndN
          (fun L hL M hM hEq ↦ by
            have hMl := hmemN M hM
            have hLinfo := (hmemP L hL).2
            rw [hEq] at hLinfo
            rcases hLinfo with hpos | hlt
            · linarith [hl_neg M.rob hMl.1]
            · linarith [hMl.2])
      · have hxN_pos : 0 < stN.1 := not_le.mp hxN
        set tRet := stN.2 - stN.1 / (r w).speed
        have htRet_eq : tRetOpt = some tRet := by simp [tRetOpt, hxN, tRet]
        have hwi := hw_init_ret tRet htRet_eq
        obtain ⟨legsN, _, hplanN, hndN, _, _, _, _, hmemN⟩ := hneg.2 hxN_pos hwi.1 hwi.2
        exact plans_disjoint_to_broadcast hplanP hplanN le_rfl le_rfl hndP hndN
          (fun L hL M hM hEq ↦ by
            have hLinfo := hmemP L hL
            rcases hmemN M hM with hMw | hMl
            · exact hLinfo.1 (hEq.trans hMw)
            · rw [hEq] at hLinfo
              rcases hLinfo.2 with hpos | hlt
              · linarith [hl_neg M.rob hMl.1]
              · linarith [hMl.2])
    -- Helper: finish broadcast given a `Nodup` positive plan `legsP` containing `Lw` with all
    -- other robots in `R_+` or speed `< (r w).speed`.
    have hfinish_shared : ∀ (legsP : List (RelayLeg n)) (tP₀ : ℝ),
        ValidPlan r legsP 0 tP₀ 1 T → (legsP.map (·.rob)).Nodup → Lw ∈ legsP →
        (∀ L ∈ legsP, L.rob = w ∨ 0 ≤ (r L.rob).pos ∨ (r L.rob).speed < (r w).speed) →
        ∃ s : Schedule r, SolvesBroadcast s T := by
      intro legsP tP₀ hplanP hndP hLw_mem hmemP
      by_cases hxN : stN.1 ≤ 0
      · obtain ⟨legsN, tN, hplanN, hndN, hmemN⟩ := hneg.1 hxN
        exact plans_disjoint_to_broadcast hplanP hplanN le_rfl le_rfl hndP hndN
          (fun L hL M hM hEq ↦ by
            have hMl := hmemN M hM
            rcases hmemP L hL with hLw' | hpos | hlt
            · rw [hLw'] at hEq; rw [← hEq] at hMl; exact lt_irrefl _ hMl.2
            · rw [hEq] at hpos; linarith [hl_neg M.rob hMl.1]
            · rw [hEq] at hlt; linarith [hMl.2])
      · have hxN_pos : 0 < stN.1 := not_le.mp hxN
        set tRet := stN.2 - stN.1 / (r w).speed
        have htRet_eq : tRetOpt = some tRet := by simp [tRetOpt, hxN, tRet]
        have hwi := hw_init_ret tRet htRet_eq
        have htr' := hret_all tRet htRet_eq
        obtain ⟨legsN, LN, hplanN, hndN, hLN_mem, hLN_rob, hLN_t1, hLN_x1, hmemN⟩ :=
          hneg.2 hxN_pos hwi.1 hwi.2
        have hbridge : |-LN.x1 - Lw.x2| ≤ (r w).speed * (LN.t1 - Lw.t2) := by
          simp only [Lw, hLN_x1, hLN_t1, neg_zero, zero_sub, abs_neg, abs_of_nonneg hm0]
          exact htr'.2
        exact plans_shared_to_broadcast hplanP hplanN le_rfl le_rfl hndP hndN hLw_mem rfl hLN_mem
          hLN_rob (fun L hL M hM hEq ↦ by
            rcases hmemP L hL with hLw' | hpos | hlt
            · exact hLw'
            · rcases hmemN M hM with hMw | hMl
              · exact hEq.trans hMw
              · exfalso; rw [hEq] at hpos; linarith [hl_neg M.rob hMl.1]
            · rcases hmemN M hM with hMw | hMl
              · exact hEq.trans hMw
              · exfalso; rw [hEq] at hlt; linarith [hMl.2])
          (by rw [hLN_t1]; exact htr'.1) hbridge
    rcases hA_in with rfl | ⟨legs₁, t₀, hplan₁, _, hmem₁, hnd₁⟩
    · refine hfinish_shared (Lw :: legsSuf) tW (.cons rfl rfl hLw hplanS) ?_ List.mem_cons_self ?_
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm ↦ by
          obtain ⟨A, hA, hAw⟩ := List.mem_map.mp hm
          exact hw_not_S A hA hAw, hndS⟩
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | hL'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hS_pos L hL'))
    · rcases merge_or_shortcircuit hplan₁ hnd₁ (fun L hL ↦ ⟨(hmem₁ L hL).1, (hmem₁ L hL).2.1⟩)
          hplanS hndS htWt (fun L hL ↦ by
            rcases hmemS L hL with hLz | hM
            · exact Or.inl ⟨hLz ▸ hz_ne_w, hLz ▸ hz_pos,
                fun A hA ↦ hLz ▸ (hmem₁ A hA).2.2⟩
            · exact Or.inr hM) hmem₂_all with hdisj | ⟨legsP, tP₀, hplanP, hndP, hmemP⟩
      · refine hfinish_shared (legs₁ ++ Lw :: legsSuf) t₀
          (hplan₁.append (.cons rfl rfl hLw hplanS)) ?_
          (List.mem_append_right _ List.mem_cons_self) ?_
        · rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
          refine ⟨hnd₁, ⟨fun hm ↦ by
            obtain ⟨A, hA, hAw⟩ := List.mem_map.mp hm
            exact hw_not_S A hA hAw, hndS⟩, ?_⟩
          intro a ha b hb heq
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact lt_irrefl _ (heq ▸ (hmem₁ L hL).1)
          · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hb'
            exact hdisj L hL K hK heq
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · exact Or.inr (Or.inr (hmem₁ L h1).1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (hS_pos L h3))
      · exact hfinish_disj legsP tP₀ hplanP hndP hmemP


/-- Soundness of `canBroadcastOneDirM`: returning `true` on `OnSymmInterval r` implies a valid
Broadcast schedule by deadline `T`. -/
theorem canBroadcastOneDirM_sound {n : ℕ} {r : Fin n → Robot} {T : ℝ}
    (hseg : OnSymmInterval r) (h : (canBroadcastOneDirM r T).ret = true) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  obtain ⟨hT, hcases⟩ := (canBroadcastOneDirM_ret_iff r T).mp h
  set rList := (List.finRange n).filter (fun i ↦ decide (0 ≤ (r i).pos))
  set lList := (List.finRange n).filter (fun i ↦ decide ((r i).pos < 0))
  set rDesc := (insSortM (speedDesc r) rList).ret
  set lDesc := (insSortM (speedDesc r) lList).ret
  set allHB := (insSortM (hbOrder r) (List.finRange n)).ret
  have hr_perm : rDesc.Perm rList := insSortM_perm _ _
  have hl_perm : lDesc.Perm lList := insSortM_perm _ _
  have hr_pos : ∀ i ∈ rDesc, 0 ≤ (r i).pos := fun i hi ↦
    of_decide_eq_true (List.mem_filter.mp (hr_perm.mem_iff.mp hi)).2
  have hl_neg : ∀ i ∈ lDesc, (r i).pos < 0 := fun i hi ↦
    of_decide_eq_true (List.mem_filter.mp (hl_perm.mem_iff.mp hi)).2
  have hr_nd : rDesc.Nodup := hr_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hl_nd : lDesc.Nodup := hl_perm.nodup_iff.mpr ((List.nodup_finRange n).filter _)
  have hr_sort : rDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) rList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hl_sort : lDesc.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
    (insSortM_pairwise (speedDesc_total r) (speedDesc_trans r) lList).imp
      (fun h ↦ (speedDesc_eq_true r _ _).mp h)
  have hl_sort_ref :
      lDesc.Pairwise (fun a b ↦ (reflectRobots r b).speed ≤ (reflectRobots r a).speed) :=
    hl_sort.imp (fun h ↦ by simpa [reflectRobots_apply, Robot.reflect_speed] using h)
  have hsort_hb : allHB.Pairwise (fun a b ↦ hbOrder r a b = true) :=
    insSortM_pairwise (hbOrder_total r) (hbOrder_trans r) (List.finRange n)
  rcases hcases with ⟨hxR, hxL⟩ | ⟨w, hw_rD, hw_neg, hw_pos⟩ | ⟨w, hw_lD, hw_cases⟩ |
    ⟨zOpt, hzOpt, w, tW, mW, hws_mem, hw_ok⟩
  · -- Case A: disjoint `bpeChain`s on `rDesc` and `lDesc`.
    have hchR := bpeChain_spec hr_pos hr_nd hr_sort hT
    have hbdR := bpeScan_bounds (r := r) (ord := rDesc) hT
    have hchL := bpeChain_spec (r := reflectRobots r)
      (fun l hl ↦ by simp only [reflectRobots_apply, Robot.reflect_pos]; linarith [hl_neg l hl])
      hl_nd hl_sort_ref hT
    have hbdL := bpeScan_bounds (r := reflectRobots r) (ord := lDesc) hT
    have hxR0 : (bpeScan r rDesc T).1 = 0 := le_antisymm hxR hbdR.1
    have hxL0 : (bpeScan (reflectRobots r) lDesc T).1 = 0 := le_antisymm hxL hbdL.1
    exact plans_disjoint_to_broadcast (hxR0 ▸ hchR.1) (hxL0 ▸ hchL.1) le_rfl le_rfl
      hchR.2.2.1 hchL.2.2.1 (fun L hL M hM hEq ↦ by
        have h1 := hr_pos L.rob (hchR.2.1 L hL)
        have h2 := hl_neg M.rob (hchL.2.1 M hM)
        rw [hEq] at h1; linarith)
  · -- Case B: disjoint `w` + `lFast` for `-1`, and `rWo` (or `l ∈ lLe` + `rWo_fast`) for `+1`.
    have hneg := negPlan_of_tRetOpt (w := w) hl_neg hl_nd hl_sort hT
    have hneg_plan : ∃ (legsN : List (RelayLeg n)) (tN : ℝ),
        ValidPlan (reflectRobots r) legsN 0 tN 1 T ∧ (legsN.map (·.rob)).Nodup ∧
        ∀ L ∈ legsN, L.rob = w ∨ (L.rob ∈ lDesc ∧ (r w).speed < (r L.rob).speed) := by
      set lFast := lDesc.filter (fun l ↦ decide ((r w).speed < (r l).speed))
      set stN := bpeScan (reflectRobots r) lFast T
      by_cases hxN : stN.1 ≤ 0
      · obtain ⟨legsN, tN, h1, h2, h3⟩ := hneg.1 hxN
        exact ⟨legsN, tN, h1, h2, fun L hL ↦ Or.inr (h3 L hL)⟩
      · have hxN_pos : 0 < stN.1 := not_le.mp hxN
        have hvw := (r w).speed_pos
        have hpw_nn : 0 ≤ (r w).pos := hr_pos w hw_rD
        have hle_ret : (r w).pos / (r w).speed ≤ stN.2 - stN.1 / (r w).speed :=
          hw_neg.resolve_left hxN
        have htRet_nn : 0 ≤ stN.2 - stN.1 / (r w).speed :=
          le_trans (div_nonneg hpw_nn hvw.le) hle_ret
        have hw_init : |(r w).pos| ≤ (r w).speed * (stN.2 - stN.1 / (r w).speed) := by
          rw [abs_of_nonneg hpw_nn]
          exact (div_le_iff₀ hvw).mp hle_ret |> fun h1 ↦ by linarith
        obtain ⟨legsN, _, h1, h2, _, _, _, _, h3⟩ := hneg.2 hxN_pos htRet_nn hw_init
        exact ⟨legsN, _, h1, h2, h3⟩
    obtain ⟨legsN, tN, hplanN, hndN, hmemN⟩ := hneg_plan
    set rWo := rDesc.filter (fun u ↦ decide (u ≠ w))
    have hrWo_pos : ∀ i ∈ rWo, 0 ≤ (r i).pos := fun i hi ↦ hr_pos i (List.mem_filter.mp hi).1
    have hrWo_nd : rWo.Nodup := hr_nd.filter _
    have hrWo_sort : rWo.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hr_sort.filter _
    rcases hw_pos with hxRw | ⟨l, hl_lD, hl_le_w, hl_ok⟩
    · have hchR := bpeChain_spec hrWo_pos hrWo_nd hrWo_sort hT
      have hbdR := bpeScan_bounds (r := r) (ord := rWo) hT
      have hx0 : (bpeScan r rWo T).1 = 0 := le_antisymm hxRw hbdR.1
      exact plans_disjoint_to_broadcast (hx0 ▸ hchR.1) hplanN le_rfl le_rfl
        hchR.2.2.1 hndN (fun L hL M hM hEq ↦ by
          have hf := List.mem_filter.mp (hchR.2.1 L hL)
          rcases hmemN M hM with hMw | hMl
          · exact of_decide_eq_true hf.2 (hEq.trans hMw)
          · have h1 := hr_pos L.rob hf.1; rw [hEq] at h1; linarith [hl_neg M.rob hMl.1])
    · set rWoFast := rWo.filter (fun u ↦ decide ((r l).speed < (r u).speed))
      have hrF_pos : ∀ i ∈ rWoFast, 0 ≤ (r i).pos := fun i hi ↦ hrWo_pos i (List.mem_filter.mp hi).1
      have hrF_nd : rWoFast.Nodup := hrWo_nd.filter _
      have hrF_sort : rWoFast.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) := hrWo_sort.filter _
      have hchR := bpeChain_spec hrF_pos hrF_nd hrF_sort hT
      have hbdR := bpeScan_bounds (r := r) (ord := rWoFast) hT
      set st := bpeScan r rWoFast T
      rcases hl_ok with hx0 | hreach
      · have hx_eq : st.1 = 0 := le_antisymm hx0 hbdR.1
        exact plans_disjoint_to_broadcast (hx_eq ▸ hchR.1) hplanN le_rfl le_rfl
          hchR.2.2.1 hndN (fun L hL M hM hEq ↦ by
            have hf := List.mem_filter.mp (List.mem_filter.mp (hchR.2.1 L hL)).1
            rcases hmemN M hM with hMw | hMl
            · exact of_decide_eq_true hf.2 (hEq.trans hMw)
            · have h1 := hr_pos L.rob hf.1; rw [hEq] at h1; linarith [hl_neg M.rob hMl.1])
      · have hvl := (r l).speed_pos
        have hpl_neg : (r l).pos < 0 := hl_neg l hl_lD
        set t0l := -(r l).pos / (r l).speed
        have ht0l_nn : 0 ≤ t0l := div_nonneg (by linarith) hvl.le
        have ht0l_le : t0l ≤ st.2 := by
          have h1 : -(r l).pos / (r l).speed ≤ (-(r l).pos + st.1) / (r l).speed :=
            div_le_div_of_nonneg_right (by linarith [hbdR.1]) hvl.le
          exact le_trans h1 hreach
        let Ll : RelayLeg n := { rob := l, t1 := t0l, t2 := st.2, x1 := 0, x2 := st.1 }
        have hLl : ValidLeg r Ll := by
          rw [validLeg_iff]
          refine ⟨ht0l_nn, ht0l_le, ?_, ?_⟩
          · simp only [Ll, zero_sub, abs_neg, abs_of_neg hpl_neg, t0l]
            rw [mul_div_cancel₀ _ hvl.ne']
          · simp only [Ll, sub_zero, abs_of_nonneg hbdR.1]
            have h1 := (div_le_iff₀ hvl).mp hreach
            have hmul : (r l).speed * t0l = -(r l).pos := by simp only [t0l]; field_simp [hvl.ne']
            linarith
        have hndP : ((Ll :: bpeChain r rWoFast T).map (·.rob)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, hchR.2.2.1⟩
          obtain ⟨M, hM, hMl⟩ := List.mem_map.mp hm
          have hposM := hrF_pos M.rob (hchR.2.1 M hM)
          rw [hMl] at hposM; linarith
        exact plans_disjoint_to_broadcast (.cons rfl rfl hLl hchR.1) hplanN le_rfl le_rfl
          hndP hndN (fun L hL M hM hEq ↦ by
            rcases List.mem_cons.mp hL with rfl | hL'
            · rcases hmemN M hM with hMw | hMl
              · have hpw := hr_pos w hw_rD; rw [← hMw, ← hEq] at hpw; linarith
              · rw [← hEq] at hMl; linarith [hMl.2]
            · have hf := List.mem_filter.mp (List.mem_filter.mp (hchR.2.1 L hL')).1
              rcases hmemN M hM with hMw | hMl
              · exact of_decide_eq_true hf.2 (hEq.trans hMw)
              · have h1 := hr_pos L.rob hf.1; rw [hEq] at h1; linarith [hl_neg M.rob hMl.1])
  · -- Step 4: `w ∈ lDesc` shared robot entering at `(-(r w).pos / (r w).speed, 0)`.
    have hpw_neg : (r w).pos < 0 := hl_neg w hw_lD
    have hvw := (r w).speed_pos
    set tW := -(r w).pos / (r w).speed
    have htW_nn : 0 ≤ tW := div_nonneg (by linarith) hvw.le
    have hray_w : |0 - (r w).pos| ≤ (r w).speed * tW ∧
        (0 ≤ (r w).pos → (r w).pos - (r w).speed * tW = 0) ∧
        ((r w).pos < 0 → tW = -(r w).pos / (r w).speed ∧ (0 : ℝ) = 0) := by
      refine ⟨?_, fun hp ↦ by linarith, fun _ ↦ ⟨rfl, rfl⟩⟩
      rw [zero_sub, abs_neg, abs_of_neg hpw_neg, show (r w).speed * tW = -(r w).pos by
        simp only [tW]; field_simp [hvw.ne']]
    rcases hw_cases with hdel | ⟨z, hz_rD, hhand⟩
    · exact shared_deliver_one_sound hseg hl_neg hl_nd hl_sort hT htW_nn le_rfl hray_w
        (Or.inl rfl) hdel
    · have hz_ne_w : z ≠ w := fun hEq ↦ by linarith [hr_pos z hz_rD, hEq ▸ hpw_neg]
      have hr_ne_w : ∀ u ∈ rDesc, u ≠ w := fun u hu hEq ↦ by
        linarith [hr_pos u hu, hEq ▸ hpw_neg]
      exact shared_hand_to_z_sound hr_pos hr_ne_w hr_nd hr_sort hseg hl_neg hl_nd hl_sort hT
        (hr_pos z hz_rD) hz_ne_w htW_nn le_rfl hray_w (Or.inl rfl) hhand
  · -- Step 5: `w ∈ R_+` via `hbFrontStackM`.
    set hbNoZ := match zOpt with
      | none => allHB
      | some z => allHB.filter (fun i ↦ decide (i ≠ z))
    have hsort_noZ : hbNoZ.Pairwise (fun a b ↦ hbOrder r a b = true) := by
      cases zOpt with | none => exact hsort_hb | some z => exact hsort_hb.filter _
    obtain ⟨hw_in, hw_pos, htW_nn, hmW_nn, hray_eq, hA_in⟩ :=
      hbFrontStackM_sound hsort_noZ hws_mem
    have hray_w : |mW - (r w).pos| ≤ (r w).speed * tW ∧
        (0 ≤ (r w).pos → (r w).pos - (r w).speed * tW = mW) ∧
        ((r w).pos < 0 → tW = -(r w).pos / (r w).speed ∧ mW = 0) := by
      refine ⟨?_, fun _ ↦ hray_eq, fun hneg ↦ by linarith⟩
      have hsub : mW - (r w).pos = -((r w).speed * tW) := by linarith
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (r w).speed_pos.le htW_nn)]
    cases zOpt with
    | none =>
      apply shared_deliver_one_sound hseg hl_neg hl_nd hl_sort hT htW_nn hmW_nn hray_w _ hw_ok
      rcases hA_in with h0 | ⟨legs₁, t₀, h1, h2, h3, h4⟩
      · exact Or.inl h0
      · exact Or.inr ⟨legs₁, t₀, h1, h2, fun L hL ↦ (h3 L hL).2.1, h4⟩
    | some z =>
      have hz_rD : z ∈ rDesc := by
        rcases List.mem_cons.mp hzOpt with h1 | h2
        · cases h1
        · obtain ⟨z', hz', hEq⟩ := List.mem_map.mp h2
          exact Option.some.inj hEq ▸ hz'
      have hz_ne_w : z ≠ w := Ne.symm (of_decide_eq_true (List.mem_filter.mp hw_in).2)
      set chW := (fillTableM ((hbFrontStackChainsM r allHB).ret.map
        fun p ↦ (p.1, p.2.2)) (fun _ ↦ [])).ret w
      set rAvail := (rDesc.filter (fun u ↦ decide (u ≠ w))).filter
        (fun u ↦ !decide (u.val ∈ chW))
      have hrA_pos : ∀ i ∈ rAvail, 0 ≤ (r i).pos := fun i hi ↦
        hr_pos i (List.mem_filter.mp (List.mem_filter.mp hi).1).1
      have hrA_ne_w : ∀ i ∈ rAvail, i ≠ w := fun i hi ↦
        of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hi).1).2
      have hrA_nd : rAvail.Nodup := (hr_nd.filter _).filter _
      have hrA_sort : rAvail.Pairwise (fun a b ↦ (r b).speed ≤ (r a).speed) :=
        (hr_sort.filter _).filter _
      apply shared_hand_to_z_sound hrA_pos hrA_ne_w hrA_nd hrA_sort hseg hl_neg hl_nd hl_sort hT
        (hr_pos z hz_rD) hz_ne_w htW_nn hmW_nn hray_w _ hw_ok
      rcases hA_in with h0 | ⟨legs₁, t₀, h1, h2, h3, h4⟩
      · exact Or.inl h0
      · exact Or.inr ⟨legs₁, t₀, h1, h2, fun L hL ↦
          ⟨(h3 L hL).2.1, (h3 L hL).2.2,
            of_decide_eq_true (List.mem_filter.mp (h3 L hL).1).2⟩, h4⟩

/-- Soundness of `canBroadcastAlg`: if `(canBroadcastAlg r T).ret = true` on `OnSymmInterval r`,
then there exists a valid `Schedule r` solving Broadcast by deadline `T`. -/
theorem canBroadcastAlg_sound {n : ℕ} {r : Fin n → Robot} {T : ℝ}
    (hseg : OnSymmInterval r) (h : (canBroadcastAlg r T).ret = true) :
    ∃ s : Schedule r, SolvesBroadcast s T := by
  rcases (canBroadcastAlg_ret_iff r T).mp h with h1 | h2
  · exact canBroadcastOneDirM_sound hseg h1
  · have hseg_ref : OnSymmInterval (reflectRobots r) := onSymmInterval_iff.mpr fun i ↦ by
      simp only [reflectRobots_apply, Robot.reflect_pos]
      exact ⟨by linarith [hseg.le_one i], by linarith [hseg.neg_one_le i]⟩
    obtain ⟨s, hs⟩ := canBroadcastOneDirM_sound hseg_ref h2
    rcases solvesBroadcast_iff.mp hs with ⟨hT, ⟨t₁, ht₁, hd₁⟩, ⟨t₂, ht₂, hd₂⟩⟩
    refine ⟨s.unreflect, solvesBroadcast_iff.mpr ⟨hT, ⟨t₂, ht₂, ?_⟩, ⟨t₁, ht₁, hd₁.unreflect⟩⟩⟩
    simpa using hd₂.unreflect

end Papers.arxiv_2105_03545

