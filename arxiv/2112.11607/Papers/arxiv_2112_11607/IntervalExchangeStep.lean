module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11607.IntervalExchangeInv

import Mathlib.Tactic.Linarith

namespace Papers.arxiv_2112_11607

private theorem rvStep_last_facts {T : WeightedIIET} {aId bId : ℕ}
    (hV : T.Valid) (htop : T.top.getLast? = some aId) (hbot : T.bot.getLast? = some bId) :
    aId ∈ T.top ∧ bId ∈ T.bot ∧ bId ∈ T.top ∧ T.bot.Nodup ∧
      T.top = dropLast T.top ++ [aId] ∧ T.bot = dropLast T.bot ++ [bId] ∧
      posInOrder T.lens T.top aId + T.lens.getD aId 0 =
        (T.top.map fun i => T.lens.getD i 0).sum ∧
      posInOrder T.lens T.bot bId + T.lens.getD bId 0 =
        (T.bot.map fun i => T.lens.getD i 0).sum ∧
      (T.bot.map fun i => T.lens.getD i 0).sum = T.totalLen ∧
      T.topPos aId = T.totalLen - T.lens.getD aId 0 ∧
      T.botPos bId = T.totalLen - T.lens.getD bId 0 := by
  have ha_mem : aId ∈ T.top := List.mem_of_getLast? htop
  have hb_mem_bot : bId ∈ T.bot := List.mem_of_getLast? hbot
  have hb_mem : bId ∈ T.top := hV.2.1.mem_iff.mp hb_mem_bot
  have hnd_bot : T.bot.Nodup := hV.2.1.nodup_iff.mpr hV.1
  have htop_last := posInOrder_last (lens := T.lens) htop hV.1
  have hbot_last := posInOrder_last (lens := T.lens) hbot hnd_bot
  have hsum_bot : (T.bot.map fun i => T.lens.getD i 0).sum = T.totalLen := sum_map_perm hV.2.1 _
  refine ⟨ha_mem, hb_mem_bot, hb_mem, hnd_bot, eq_dropLast_append_getLast htop,
    eq_dropLast_append_getLast hbot, htop_last, hbot_last, hsum_bot, ?_, ?_⟩
  · rw [WeightedIIET.topPos_def, WeightedIIET.totalLen_def]; omega
  · rw [WeightedIIET.botPos_def]; omega

private theorem rvInv_done_of_topLast {I₀ : IntIntervalExchange} {x₀ n₀ aId : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (ha_mem : aId ∈ st.iet.top)
    (htp_a : st.iet.topPos aId = st.iet.totalLen - st.iet.lens.getD aId 0)
    (hx_ge : st.iet.totalLen - st.iet.lens.getD aId 0 ≤ st.x)
    (hrem_lt : ¬ (st.iet.wts.getD aId 1 ≤ st.rem)) :
    RVInv I₀ x₀ n₀ { st with done := true } := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  have hev := st.iet.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
    (by rw [htp_a]; omega)
  exact ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt,
    (fun _ => by change st.rem < st.iet.weightAt st.x; rw [hev.2]; omega), hstack, hiter⟩

private theorem findInterval_mem_bounds {T' : WeightedIIET} (hV' : T'.Valid) {y : ℕ}
    (hy : y < T'.totalLen) :
    ∃ j ∈ T'.top, T'.topPos j ≤ y ∧ y < T'.topPos j + T'.lens.getD j 0 := by
  have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
    (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
  exact ⟨(findIntervalAux T'.lens T'.top y 0).1, hsp.1,
    by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1,
    by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2⟩

private theorem botPos_add_len_le_sub_last {T : WeightedIIET} {aId bId : ℕ}
    (hbot_eq : T.bot = dropLast T.bot ++ [bId]) (ha_in_dlB : aId ∈ dropLast T.bot)
    (hsum_bot : (T.bot.map fun i => T.lens.getD i 0).sum = T.totalLen) :
    T.botPos aId + T.lens.getD aId 0 ≤ T.totalLen - T.lens.getD bId 0 := by
  have h1 := posInOrder_add_len_le (lens := T.lens) ha_in_dlB
  have hbp_eq : T.botPos aId = posInOrder T.lens (dropLast T.bot) aId := by
    rw [WeightedIIET.botPos_def]; conv_lhs => rw [hbot_eq]
    exact posInOrder_append_left ha_in_dlB
  have hsum_dl : (T.bot.map fun i => T.lens.getD i 0).sum =
      ((dropLast T.bot).map fun i => T.lens.getD i 0).sum + T.lens.getD bId 0 := by
    conv_lhs => rw [hbot_eq]
    simp [List.map_append, List.sum_append]
  omega

private theorem rvStep_case_eq {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId bId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some bId)
    (hne : aId ≠ bId)
    (hnot_top : ¬ (st.iet.lens.getD aId 0 >
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (hnot_bot : ¬ (st.iet.lens.getD bId 0 >
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (heq : st.iet.lens.getD aId 0 = st.iet.lens.getD bId 0) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  obtain ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩ := hinv
  obtain ⟨ha_mem, hb_mem_bot, hb_mem, hnd_bot, htop_eq, hbot_eq, htop_last, hbot_last,
    hsum_bot, htp_a, hbp_b⟩ := rvStep_last_facts hV htop hbot
  set T := st.iet; set M := T.totalLen
  set a := T.lens.getD aId 0; set b := T.lens.getD bId 0
  set wA := T.wts.getD aId 1; set wB := T.wts.getD bId 1
  have ha_prop := hV.2.2 aId ha_mem
  have hb_prop := hV.2.2 bId hb_mem
  -- Unfold `rvStep`
  have hrv : rvStep st =
      if st.x ≥ M - a then
        if st.rem ≥ wA then
          let x' := st.x - T.topPos aId + T.botPos aId
          let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
          let T' : WeightedIIET :=
            { T with
              top := dropLast T.top
              bot := replaceElem (dropLast T.bot) aId bId
              wts := T.wts.set bId (wB + wA) }
          { iet := T', x := x', rem := st.rem - wA, done := false, stack := rec_ :: st.stack }
        else { st with done := true }
      else
        let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
        let T' : WeightedIIET :=
          { T with
            top := dropLast T.top
            bot := replaceElem (dropLast T.bot) aId bId
            wts := T.wts.set bId (wB + wA) }
        { iet := T', x := st.x, rem := st.rem, done := false, stack := rec_ :: st.stack } := by
    simp only [rvStep_def]
    rw [hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop, hbot]
    dsimp only
    rw [ite_eq_right hne, ite_eq_right hnot_top, ite_eq_right hnot_bot, ite_eq_left heq]
  rw [hrv]
  by_cases hstop : st.x ≥ M - a ∧ ¬ (st.rem ≥ wA)
  · rcases hstop with ⟨hx_ge, hrem_lt⟩
    simp only [hx_ge, hrem_lt, ↓reduceIte]
    exact rvInv_done_of_topLast ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt,
      by simp [hdone], hstack, hiter⟩ ha_mem htp_a hx_ge hrem_lt
  · -- Non-stopping branch: build `T'` and prove simulation + stack + weightedSum
    set T' : WeightedIIET :=
      { T with
        top := dropLast T.top
        bot := replaceElem (dropLast T.bot) aId bId
        wts := T.wts.set bId (wB + wA) }
    set rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
    have hnd_top' : T'.top.Nodup := (List.nodup_append.mp (htop_eq ▸ hV.1)).1
    have ha_not_dlT : aId ∉ dropLast T.top := by
      intro hm; exact (List.nodup_append.mp (htop_eq ▸ hV.1)).2.2 aId hm aId List.mem_cons_self rfl
    have hnd_dlB : (dropLast T.bot).Nodup := (List.nodup_append.mp (hbot_eq ▸ hnd_bot)).1
    have hb_not_dlB : bId ∉ dropLast T.bot := by
      intro hm
      exact (List.nodup_append.mp (hbot_eq ▸ hnd_bot)).2.2 bId hm bId List.mem_cons_self rfl
    have ha_in_dlB : aId ∈ dropLast T.bot := by
      have ha_bot : aId ∈ T.bot := hV.2.1.mem_iff.mpr ha_mem
      rw [hbot_eq] at ha_bot
      rcases List.mem_append.mp ha_bot with h | h
      · exact h
      · simp only [List.mem_singleton] at h; exact absurd h hne
    obtain ⟨preR, sufR, hdlB_eq, hrep_eq, ha_not_preR⟩ := replaceElem_spec ha_in_dlB hnd_dlB
    have hperm' : T'.top.Perm T'.bot := by
      have hp1 : T.top.Perm (aId :: dropLast T.top) := by
        conv_lhs => rw [htop_eq]
        exact List.perm_append_singleton aId _
      have hp2 : T.bot.Perm (bId :: dropLast T.bot) := by
        conv_lhs => rw [hbot_eq]
        exact List.perm_append_singleton bId _
      have hp3 : (dropLast T.bot).Perm (aId :: (preR ++ sufR)) := by
        rw [hdlB_eq]; exact List.perm_middle
      have hp4 : T'.bot.Perm (bId :: (preR ++ sufR)) := by
        dsimp only [T']; rw [hrep_eq]; exact List.perm_middle
      have htot_p : (aId :: dropLast T.top).Perm (bId :: aId :: (preR ++ sufR)) :=
        hp1.symm.trans (hV.2.1.symm.trans (hp2.trans (hp3.cons bId)))
      have htot_p' : (aId :: dropLast T.top).Perm (aId :: bId :: (preR ++ sufR)) :=
        htot_p.trans (List.Perm.swap aId bId _)
      exact ((List.perm_cons aId).mp htot_p').trans hp4.symm
    have hsub_top : ∀ i ∈ T'.top, i ∈ T.top := fun i hi => by
      rw [htop_eq]; exact List.mem_append_left _ hi
    have hV' : T'.Valid := by
      refine ⟨hnd_top', hperm'.symm, fun i hi => ?_⟩
      have hip := hV.2.2 i (hsub_top i hi)
      refine ⟨hip.1, by simp [T', hip.2.1], hip.2.2.1, ?_⟩
      by_cases hib : i = bId
      · rw [hib, show T'.wts.getD bId 0 = wB + wA from iet_getD_set_eq hb_prop.2.1]
        have : 0 < wB := by
          dsimp only [wB]; rw [getD_one_eq_getD_zero hb_prop.2.1]; exact hb_prop.2.2.2
        omega
      · rw [show T'.wts.getD i 0 = T.wts.getD i 0 from iet_getD_set_ne (Ne.symm hib)]
        exact hip.2.2.2
    have htot' : T'.totalLen = M - a := by
      dsimp only [T', M, WeightedIIET.totalLen_def]
      conv_rhs => rw [htop_eq]
      simp [List.map_append, List.sum_append, a]
    have htp' : ∀ j ∈ T'.top, T'.topPos j = T.topPos j := fun j hj => by
      dsimp only [WeightedIIET.topPos_def, T']
      conv_rhs => rw [htop_eq]
      exact (posInOrder_append_left hj).symm
    have hbp'_b : T'.botPos bId = T.botPos aId := by
      have hnd_app := List.nodup_append.mp (hdlB_eq ▸ hnd_dlB)
      have hb_not_preR : bId ∉ preR := fun hm =>
        hb_not_dlB (by rw [hdlB_eq]; exact List.mem_append_left _ hm)
      dsimp only [WeightedIIET.botPos_def, T']
      rw [hrep_eq, posInOrder_append_right hb_not_preR]
      conv_rhs => rw [hbot_eq, posInOrder_append_left ha_in_dlB, hdlB_eq,
        posInOrder_append_right ha_not_preR]
      simp [posInOrder_cons]
    have hbp'_ne : ∀ j ∈ T'.top, j ≠ bId → T'.botPos j = T.botPos j := by
      intro j hj hjb
      have hj_ne_a : j ≠ aId := fun h => ha_not_dlT (h ▸ hj)
      have hj_dlB : j ∈ dropLast T.bot := by
        have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr (hsub_top j hj)
        rw [hbot_eq] at hj_bot
        rcases List.mem_append.mp hj_bot with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h hjb
      dsimp only [WeightedIIET.botPos_def, T']
      rw [hrep_eq]
      conv_rhs => rw [hbot_eq, posInOrder_append_left hj_dlB, hdlB_eq]
      by_cases hj_pre : j ∈ preR
      · rw [posInOrder_append_left hj_pre, posInOrder_append_left hj_pre]
      · rw [posInOrder_append_right hj_pre, posInOrder_append_right hj_pre]
        have hab_len : T.lens.getD bId 0 = T.lens.getD aId 0 := heq.symm
        simp only [posInOrder_cons, Ne.symm hjb, Ne.symm hj_ne_a, ↓reduceIte,
          hab_len]
    -- Simulation
    have hsim' : Simulates I₀ T' := by
      refine ⟨hV', by omega, fun y hy => ?_⟩
      obtain ⟨j, hj, hlo', hhi'⟩ := findInterval_mem_bounds hV' hy
      have hj_prop := hV.2.2 j (hsub_top j hj)
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hev := T.eval_eq_of_mem hV (x := y) (hsub_top j hj) (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; exact hhi')
      by_cases hjb : j = bId
      · rw [hjb] at hj hlo' hhi' hev' hev
        have hw' : T'.wts.getD bId 1 = wB + wA := by
          rw [getD_one_eq_getD_zero (by simp [T', hb_prop.2.1])]
          exact iet_getD_set_eq hb_prop.2.1
        have hy1_eq : T.eval y = y - T.topPos bId + (M - a) := by rw [hev.1, hbp_b, heq]
        have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
        have hy1_ge : M - a ≤ T.eval y := by omega
        have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
          (by rw [htp_a]; dsimp only [a, M] at *; omega)
        have hw_b : T.weightAt y = wB := hev.2
        have hw_a : T.weightAt (T.eval y) = wA := hev_a.2
        rw [hev'.1, hev'.2, hw', Nat.add_comm wB wA, Function.iterate_add_apply,
          ← hw_b, hsim y (by omega), ← hw_a, hsim (T.eval y) hy1_lt, hev_a.1, hy1_eq,
          htp_a, htp' bId hj, hbp'_b]
        omega
      · have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hjb)
        rw [hev'.1, hev'.2, hw', htp' j hj, hbp'_ne j hj hjb, ← hev.1, ← hev.2]
        exact hsim y (by omega)
    -- Weighted sum conservation
    have hwsum' : weightedSum T' ≤ I₀.domainSize := by
      have hb_dlT : bId ∈ dropLast T.top := by
        rw [htop_eq] at hb_mem
        rcases List.mem_append.mp hb_mem with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h.symm hne
      obtain ⟨preB, hb_top_eq, hb_not_preB⟩ := suffixAfter_spec hb_dlT hnd_top'
      set sufB := suffixAfter (dropLast T.top) bId
      have hnd_dlT : (dropLast T.top).Nodup := hnd_top'
      have hnd_app := List.nodup_append.mp (hb_top_eq ▸ hnd_dlT)
      have hnd_cons := List.nodup_cons.mp hnd_app.2.1
      have hpre_eq : (preB.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
          (preB.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
        refine sum_map_congr fun i hi => ?_
        have hne_b : bId ≠ i := fun h => hb_not_preB (h ▸ hi)
        dsimp only [T']; rw [iet_getD_set_ne hne_b]
      have hsuf_eq : (sufB.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
          (sufB.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
        refine sum_map_congr fun i hi => ?_
        have hne_b : bId ≠ i := fun h => hnd_cons.1 (h ▸ hi)
        dsimp only [T']; rw [iet_getD_set_ne hne_b]
      have heq_ws : weightedSum T' = weightedSum T := by
        dsimp only [weightedSum_def]
        conv_rhs => rw [htop_eq, hb_top_eq]
        conv_lhs => rw [show T'.top = dropLast T.top from rfl, hb_top_eq]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero]
        rw [hpre_eq, hsuf_eq]
        have hwa_eq : T.wts.getD aId 0 = wA := by
          dsimp only [wA]; exact (getD_one_eq_getD_zero ha_prop.2.1).symm
        have hwb_eq : T.wts.getD bId 0 = wB := by
          dsimp only [wB]; exact (getD_one_eq_getD_zero hb_prop.2.1).symm
        have hwb' : T'.wts.getD bId 0 = wB + wA := iet_getD_set_eq hb_prop.2.1
        have hab_len : T.lens.getD aId 0 = b := heq
        rw [show T'.lens.getD bId 0 = b from rfl, hwb', hwa_eq, hwb_eq, hab_len, Nat.mul_add]
        dsimp only [b]; omega
      omega
    -- Stack invariant
    have hstack' : StackInv I₀ T' (rec_ :: st.stack) := by
      refine stackInv_cons hstack fun y rem hy hrem => ?_
      obtain ⟨j, hj, hlo', hhi'⟩ := findInterval_mem_bounds hV' hy
      have hj_prop := hV.2.2 j (hsub_top j hj)
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hev := T.eval_eq_of_mem hV (x := y) (hsub_top j hj) (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; exact hhi')
      dsimp only [applyUndo_def, rec_]
      by_cases hjb : j = bId
      · rw [hjb] at hj hlo' hhi' hev' hev
        have hlo_b : T.topPos bId ≤ y := by rw [← htp' bId hj]; exact hlo'
        have hhi_b : y < T.topPos bId + b := by rw [← htp' bId hj]; exact hhi'
        simp only [hlo_b, hhi_b, and_self, ↓reduceIte]
        have hw' : T'.wts.getD bId 1 = wB + wA := by
          rw [getD_one_eq_getD_zero (by simp [T', hb_prop.2.1])]
          exact iet_getD_set_eq hb_prop.2.1
        rw [hev'.2, hw'] at hrem
        split_ifs with hge_w
        · have hy1_eq : y - T.topPos bId + T.botPos bId = T.eval y := hev.1.symm
          have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
          have hy1_ge : M - a ≤ T.eval y := by rw [hev.1, hbp_b, heq]; omega
          have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
            (by rw [htp_a]; dsimp only [a, M] at *; omega)
          rw [hy1_eq]
          refine ⟨hy1_lt, by dsimp only; rw [hev_a.2]; omega, ?_⟩
          dsimp only
          rw [← hsim y (by omega), hev.2, ← Function.iterate_add_apply,
            show rem - wB + wB = rem by omega]
        · exact ⟨by omega, by dsimp only; rw [hev.2]; omega, rfl⟩
      · have hnot_in : ¬ (T.topPos bId ≤ y ∧ y < T.topPos bId + b) := by
          intro h
          have hu1 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
            hV.1 hb_mem (by simpa [WeightedIIET.topPos_def, zero_add] using h.1)
            (by simpa [WeightedIIET.topPos_def, zero_add, b] using h.2)
          have hu2 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
            hV.1 (hsub_top j hj)
            (by rw [zero_add]; change T.topPos j ≤ y; rw [← htp' j hj]; exact hlo')
            (by rw [zero_add]; change y < T.topPos j +
              T.lens.getD j 0; rw [← htp' j hj]; exact hhi')
          rw [hu1] at hu2; exact hjb (Prod.mk.inj hu2).1.symm
        simp only [hnot_in, ↓reduceIte]
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hjb)
        rw [hev'.2, hw', ← hev.2] at hrem
        have hy_lt_M : y < M := by omega
        exact ⟨hy_lt_M, hrem, trivial⟩
    have htop_le' : T'.top.length ≤ I₀.lens.length := by
      have : (dropLast T.top).length ≤ T.top.length := by
        conv_rhs => rw [htop_eq]
        simp
      change (dropLast T.top).length ≤ I₀.lens.length; omega
    by_cases hx_ge : st.x ≥ M - a
    · have hrem_ge : st.rem ≥ wA := by by_contra hc; exact hstop ⟨hx_ge, hc⟩
      simp only [hx_ge, hrem_ge, ↓reduceIte]
      have hev := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
        (by rw [htp_a]; dsimp only [a, M] at *; omega)
      have hx'_lt : st.x - T.topPos aId + T.botPos aId < T'.totalLen := by
        have hbp_le : T.botPos aId + a ≤ M - b :=
          botPos_add_len_le_sub_last hbot_eq ha_in_dlB hsum_bot
        rw [htot']; omega
      refine ⟨hsim', hwsum', hlenL, by simp [T', hlenW], htop_le',
        le_trans (Nat.sub_le _ _) hrem_le, hx'_lt, (fun h => by cases h), hstack', ?_⟩
      dsimp only
      rw [← hev.1, ← hsim st.x hx_lt, hev.2, ← Function.iterate_add_apply,
        show st.rem - wA + wA = st.rem by omega, hiter]
    · simp only [hx_ge, ↓reduceIte]
      have hx_lt' : st.x < T'.totalLen := by rw [htot']; omega
      exact ⟨hsim', hwsum', hlenL, by simp [T', hlenW], htop_le', hrem_le,
        hx_lt', (fun h => by cases h), hstack', hiter⟩

private theorem rvStep_case_blt {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId bId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some bId)
    (hne : aId ≠ bId)
    (hnot_top : ¬ (st.iet.lens.getD aId 0 >
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (hnot_bot : ¬ (st.iet.lens.getD bId 0 >
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (hblt : st.iet.lens.getD bId 0 < st.iet.lens.getD aId 0) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  set T := st.iet
  set M := T.totalLen
  set a := T.lens.getD aId 0
  set b := T.lens.getD bId 0
  set wA := T.wts.getD aId 1
  set wB := T.wts.getD bId 1
  obtain ⟨ha_mem, hb_mem_bot, hb_mem, hnd_bot, htop_eq, hbot_eq, htop_last, hbot_last,
    hsum_bot, htp_a, hbp_b⟩ := rvStep_last_facts hV htop hbot
  have ha_prop := hV.2.2 aId ha_mem
  have hb_prop := hV.2.2 bId hb_mem
  have hne_ab : a ≠ b := by omega
  have hrv : rvStep st =
      let (x', rem', stopNow) :=
        if st.x ≥ M - b then
          if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
          else (st.x, st.rem, true)
        else (st.x, st.rem, false)
      if stopNow then { st with x := x', rem := rem', done := true }
      else
        let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
        let T' : WeightedIIET :=
          { T with
            bot := insertAfter (dropLast T.bot) aId bId
            lens := T.lens.set aId (a - b)
            wts := T.wts.set bId (wB + wA) }
        { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack } := by
    simp only [rvStep_def]
    rw [hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop, hbot]
    dsimp only
    rw [ite_eq_right hne, ite_eq_right hnot_top, ite_eq_right hnot_bot,
      ite_eq_right hne_ab, ite_eq_left hblt]
  rw [hrv]
  by_cases hstop : st.x ≥ M - b ∧ ¬ (st.rem ≥ wA)
  · rcases hstop with ⟨hx_ge, hrem_lt⟩
    simp only [hx_ge, hrem_lt, ↓reduceIte]
    have hev := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
      (by rw [htp_a]; dsimp only [a, M] at *; omega)
    exact ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt,
      (fun _ => by change st.rem < T.weightAt st.x; rw [hev.2]; omega), hstack, hiter⟩
  · set x' := if st.x ≥ M - b then st.x - T.topPos aId + T.botPos aId else st.x
    set rem' := if st.x ≥ M - b then st.rem - wA else st.rem
    have hbr : (if st.x ≥ M - b then
        if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
        else (st.x, st.rem, true)
      else (st.x, st.rem, false)) = (x', rem', false) := by
      by_cases h1 : st.x ≥ M - b
      · have h2 : st.rem ≥ wA := by by_contra hc; exact hstop ⟨h1, hc⟩
        simp [h1, h2, x', rem']
      · simp [h1, x', rem']
    rw [hbr]; simp only [Bool.false_eq_true, ↓reduceIte]
    set rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
    set T' : WeightedIIET :=
      { T with
        bot := insertAfter (dropLast T.bot) aId bId
        lens := T.lens.set aId (a - b)
        wts := T.wts.set bId (wB + wA) }
    have hnd_dlB : (dropLast T.bot).Nodup := (List.nodup_append.mp (hbot_eq ▸ hnd_bot)).1
    have hb_not_dlB : bId ∉ dropLast T.bot := by
      intro hm
      exact (List.nodup_append.mp (hbot_eq ▸ hnd_bot)).2.2 bId hm bId List.mem_cons_self rfl
    have ha_in_dlB : aId ∈ dropLast T.bot := by
      have ha_bot : aId ∈ T.bot := hV.2.1.mem_iff.mpr ha_mem
      rw [hbot_eq] at ha_bot
      rcases List.mem_append.mp ha_bot with h | h
      · exact h
      · simp only [List.mem_singleton] at h; exact absurd h hne
    obtain ⟨preI, sufI, hdlB_eq, hins_eq, ha_not_preI⟩ := insertAfter_spec ha_in_dlB hnd_dlB
    have hperm_bot : T'.bot.Perm T.bot := by
      have h1 : T'.bot.Perm (bId :: dropLast T.bot) := by
        dsimp only [T']; rw [hins_eq, hdlB_eq]
        have hmid : (preI ++ aId :: bId :: sufI).Perm (bId :: (preI ++ aId :: sufI)) := by
          have := List.perm_middle (l₁ := preI ++ [aId]) (a := bId) (l₂ := sufI)
          simpa [List.append_assoc] using this
        exact hmid
      have h2 : (bId :: dropLast T.bot).Perm T.bot := by
        conv_rhs => rw [hbot_eq]
        exact (List.perm_append_singleton bId _).symm
      exact h1.trans h2
    have hV' : T'.Valid := by
      refine ⟨hV.1, hperm_bot.trans hV.2.1, fun i hi => ?_⟩
      have hip := hV.2.2 i hi
      refine ⟨by simp [T', hip.1], by simp [T', hip.2.1], ?_, ?_⟩
      · by_cases hia : i = aId
        · rw [hia, show T'.lens.getD aId 0 = a - b from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD i 0 = T.lens.getD i 0 from iet_getD_set_ne (Ne.symm hia)]
          exact hip.2.2.1
      · by_cases hib : i = bId
        · rw [hib, show T'.wts.getD bId 0 = wB + wA from iet_getD_set_eq hb_prop.2.1]
          have : 0 < wB := by
            dsimp only [wB]; rw [getD_one_eq_getD_zero hb_prop.2.1]; exact hb_prop.2.2.2
          omega
        · rw [show T'.wts.getD i 0 = T.wts.getD i 0 from iet_getD_set_ne (Ne.symm hib)]
          exact hip.2.2.2
    have htot' : T'.totalLen = M - b := by
      have hs := sum_map_set_eq (lens := T.lens) (l := T.top) (id := aId) (v := a - b)
        hV.1 ha_mem ha_prop.1
      dsimp only [T', WeightedIIET.totalLen_def, M]; omega
    have htp' : ∀ j ∈ T.top, T'.topPos j = T.topPos j := by
      intro j hj
      have hnot_dl : aId ∉ dropLast T.top := by
        intro hm
        exact (List.nodup_append.mp (htop_eq ▸ hV.1)).2.2 aId hm aId List.mem_cons_self rfl
      dsimp only [WeightedIIET.topPos_def, T']
      conv_lhs => rw [htop_eq]
      conv_rhs => rw [htop_eq]
      by_cases hja : j = aId
      · rw [hja]; exact posInOrder_set_self hnot_dl
      · have hj_dl : j ∈ dropLast T.top := by
          rw [htop_eq] at hj
          rcases List.mem_append.mp hj with h | h
          · exact h
          · simp only [List.mem_singleton] at h; exact absurd h hja
        exact posInOrder_set_eq_of_mem_before hj_dl hnot_dl
    have hnd_dlB_app := List.nodup_append.mp (hdlB_eq ▸ hnd_dlB)
    have hnd_dlB_cons := List.nodup_cons.mp hnd_dlB_app.2.1
    have hb_not_preI : bId ∉ preI := fun hm =>
      hb_not_dlB (by rw [hdlB_eq]; exact List.mem_append_left _ hm)
    have hbp'_b : T'.botPos bId = T.botPos aId + (a - b) := by
      dsimp only [WeightedIIET.botPos_def, T']
      rw [hins_eq, posInOrder_append_right hb_not_preI]
      simp only [posInOrder_cons, hne, ↓reduceIte, iet_getD_set_eq ha_prop.1,
        add_zero]
      have hpre : (preI.map fun i => (T.lens.set aId (a - b)).getD i 0).sum =
          (preI.map fun i => T.lens.getD i 0).sum := by
        refine sum_map_congr fun i hi => iet_getD_set_ne (fun h => ha_not_preI (h ▸ hi))
      have hbp_a : T.botPos aId = (preI.map fun i => T.lens.getD i 0).sum := by
        dsimp only [WeightedIIET.botPos_def]
        rw [hbot_eq, posInOrder_append_left ha_in_dlB, hdlB_eq,
          posInOrder_append_right ha_not_preI]
        simp [posInOrder_cons]
      rw [hpre, ← hbp_a]; rfl
    have hbp'_ne : ∀ j ∈ T.top, j ≠ bId → T'.botPos j = T.botPos j := by
      intro j hj hjb
      have hj_dlB : j ∈ dropLast T.bot := by
        have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr hj
        rw [hbot_eq] at hj_bot
        rcases List.mem_append.mp hj_bot with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h hjb
      dsimp only [WeightedIIET.botPos_def, T']
      rw [hins_eq]
      conv_rhs => rw [hbot_eq, posInOrder_append_left hj_dlB, hdlB_eq]
      by_cases hja : j = aId
      · rw [hja]
        rw [posInOrder_append_right ha_not_preI, posInOrder_append_right ha_not_preI]
        simp only [posInOrder_cons, ↓reduceIte, add_zero]
        exact sum_map_congr fun i hi => iet_getD_set_ne (fun h => ha_not_preI (h ▸ hi))
      · by_cases hj_pre : j ∈ preI
        · rw [posInOrder_append_left hj_pre, posInOrder_append_left hj_pre]
          exact posInOrder_congr fun i hi _ => iet_getD_set_ne (fun h => ha_not_preI (h ▸ hi))
        · have hj_suf : j ∈ sufI := by
            rw [hdlB_eq] at hj_dlB
            rcases List.mem_append.mp hj_dlB with h | h
            · exact absurd h hj_pre
            · rcases List.mem_cons.mp h with rfl | hs
              · exact absurd rfl hja
              · exact hs
          rw [posInOrder_append_right hj_pre, posInOrder_append_right hj_pre]
          simp only [posInOrder_cons, Ne.symm hja, Ne.symm hjb, ↓reduceIte,
            iet_getD_set_eq ha_prop.1, iet_getD_set_ne hne]
          have hpre : (preI.map fun i => (T.lens.set aId (a - b)).getD i 0).sum =
              (preI.map fun i => T.lens.getD i 0).sum :=
            sum_map_congr fun i hi => iet_getD_set_ne (fun h => ha_not_preI (h ▸ hi))
          have hsuf : posInOrder (T.lens.set aId (a - b)) sufI j = posInOrder T.lens sufI j :=
            posInOrder_congr fun i hi _ => iet_getD_set_ne (fun h => hnd_dlB_cons.1 (h ▸ hi))
          rw [hpre, hsuf]; dsimp only [a, b] at *; omega
    -- Simulation
    have hsim' : Simulates I₀ T' := by
      refine ⟨hV', by omega, fun y hy => ?_⟩
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj : j ∈ T.top := hsp.1
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hja : j = aId
        · rw [hja, show T'.lens.getD aId 0 = a - b from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hja)]
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; omega)
      by_cases hjb : j = bId
      · rw [hjb] at hj hlo' hhi' hev' hev
        have hw' : T'.wts.getD bId 1 = wB + wA := by
          rw [getD_one_eq_getD_zero (by simp [T', hb_prop.2.1])]
          exact iet_getD_set_eq hb_prop.2.1
        have hy1_eq : T.eval y = y - T.topPos bId + (M - b) := by rw [hev.1, hbp_b]
        have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
        have hy1_ge : M - a ≤ T.eval y := by omega
        have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
          (by rw [htp_a]; dsimp only [a, M] at *; omega)
        have hw_b : T.weightAt y = wB := hev.2
        have hw_a : T.weightAt (T.eval y) = wA := hev_a.2
        rw [hev'.1, hev'.2, hw', Nat.add_comm wB wA, Function.iterate_add_apply,
          ← hw_b, hsim y (by omega), ← hw_a, hsim (T.eval y) hy1_lt, hev_a.1, hy1_eq,
          htp_a, htp' bId hj, hbp'_b]
        rw [htp' bId hj] at hlo'
        dsimp only [M, WeightedIIET.totalLen_def, a, b] at *; omega
      · have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hjb)
        rw [hev'.1, hev'.2, hw', htp' j hj, hbp'_ne j hj hjb, ← hev.1, ← hev.2]
        exact hsim y (by omega)
    -- Weighted sum conservation
    have hwsum' : weightedSum T' ≤ I₀.domainSize := by
      have hnd_dlT : (dropLast T.top).Nodup := (List.nodup_append.mp (htop_eq ▸ hV.1)).1
      have ha_not_dlT : aId ∉ dropLast T.top := by
        intro hm
        exact (List.nodup_append.mp (htop_eq ▸ hV.1)).2.2 aId hm aId List.mem_cons_self rfl
      have hb_dlT : bId ∈ dropLast T.top := by
        rw [htop_eq] at hb_mem
        rcases List.mem_append.mp hb_mem with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h.symm hne
      obtain ⟨preB, hb_dl_eq, hb_not_preB⟩ := suffixAfter_spec hb_dlT hnd_dlT
      set sufB := suffixAfter (dropLast T.top) bId
      have hnd_app := List.nodup_append.mp (hb_dl_eq ▸ hnd_dlT)
      have hnd_cons := List.nodup_cons.mp hnd_app.2.1
      have hpre_eq : (preB.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
          (preB.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
        refine sum_map_congr fun i hi => ?_
        have hne_b : bId ≠ i := fun h => hb_not_preB (h ▸ hi)
        have hne_a : aId ≠ i :=
          fun h => ha_not_dlT (by rw [hb_dl_eq]; exact List.mem_append_left _ (h ▸ hi))
        dsimp only [T']; rw [iet_getD_set_ne hne_a, iet_getD_set_ne hne_b]
      have hsuf_eq : (sufB.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
          (sufB.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
        refine sum_map_congr fun i hi => ?_
        have hne_b : bId ≠ i := fun h => hnd_cons.1 (h ▸ hi)
        have hne_a : aId ≠ i := fun h => ha_not_dlT (by
          rw [hb_dl_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ hi)))
        dsimp only [T']; rw [iet_getD_set_ne hne_a, iet_getD_set_ne hne_b]
      have heq_ws : weightedSum T' = weightedSum T := by
        dsimp only [weightedSum_def]
        conv_lhs => rw [show T'.top = T.top from rfl, htop_eq, hb_dl_eq]
        conv_rhs => rw [htop_eq, hb_dl_eq]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero]
        rw [hpre_eq, hsuf_eq]
        have hwa_eq : T.wts.getD aId 0 = wA := (getD_one_eq_getD_zero ha_prop.2.1).symm
        have hwb_eq : T.wts.getD bId 0 = wB := (getD_one_eq_getD_zero hb_prop.2.1).symm
        have hla' : T'.lens.getD aId 0 = a - b := iet_getD_set_eq ha_prop.1
        have hwa' : T'.wts.getD aId 0 = wA := by
          dsimp only [T']; rw [iet_getD_set_ne (Ne.symm hne), hwa_eq]
        have hlb' : T'.lens.getD bId 0 = b := iet_getD_set_ne hne
        have hwb' : T'.wts.getD bId 0 = wB + wA := iet_getD_set_eq hb_prop.2.1
        rw [hla', hwa', hlb', hwb', hwa_eq, hwb_eq, Nat.sub_mul, Nat.mul_add]
        have : b * wA ≤ a * wA := Nat.mul_le_mul_right wA (le_of_lt hblt)
        change _ + (b * wB + b * wA + _) + (a * wA - b * wA) = _ + (b * wB + _) + a * wA
        omega
      omega
    -- Check `x'`, `rem'`
    have hx'_props : x' < T'.totalLen ∧ rem' ≤ st.rem ∧ I₀.eval^[rem'] x' = I₀.eval^[n₀] x₀ := by
      by_cases hx_ge : st.x ≥ M - b
      · have hrem_ge : st.rem ≥ wA := by by_contra hc; exact hstop ⟨hx_ge, hc⟩
        simp only [x', rem', hx_ge, ↓reduceIte, htot']
        have hev := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
          (by rw [htp_a]; dsimp only [a, M] at *; omega)
        have hx'_lt : st.x - T.topPos aId + T.botPos aId < M - b := by
          have h1 := posInOrder_add_len_le (lens := T.lens) ha_in_dlB
          have hbp_eq : T.botPos aId = posInOrder T.lens (dropLast T.bot) aId := by
            dsimp only [WeightedIIET.botPos_def]
            conv_lhs => rw [hbot_eq]
            exact posInOrder_append_left ha_in_dlB
          have hsum_dl : ((dropLast T.bot).map fun i => T.lens.getD i 0).sum = M - b := by
            have : (T.bot.map fun i => T.lens.getD i 0).sum =
                ((dropLast T.bot).map fun i => T.lens.getD i 0).sum + b := by
              conv_lhs => rw [hbot_eq]
              simp [List.map_append, List.sum_append, b]
            omega
          omega
        refine ⟨hx'_lt, Nat.sub_le _ _, ?_⟩
        rw [← hev.1, ← hsim st.x hx_lt, hev.2, ← Function.iterate_add_apply,
          show st.rem - wA + wA = st.rem by omega, hiter]
      · simp only [x', rem', hx_ge, ↓reduceIte, htot']
        exact ⟨by omega, le_rfl, hiter⟩
    -- Stack invariant
    have hstack' : StackInv I₀ T' (rec_ :: st.stack) := by
      refine stackInv_cons hstack fun y rem hy hrem => ?_
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj : j ∈ T.top := hsp.1
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj hlo' hhi'
      have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
        by_cases hja : j = aId
        · rw [hja, show T'.lens.getD aId 0 = a - b from iet_getD_set_eq ha_prop.1]; omega
        · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hja)]
      have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp' j hj]; exact hlo')
        (by rw [← htp' j hj]; omega)
      dsimp only [applyUndo_def, rec_]
      by_cases hjb : j = bId
      · rw [hjb] at hj hlo' hhi' hev' hev
        have hlo_b : T.topPos bId ≤ y := by rw [← htp' bId hj]; exact hlo'
        have hhi_b : y < T.topPos bId + b := by
          rw [htp' bId hj, show T'.lens.getD bId 0 = b from iet_getD_set_ne hne] at hhi'; exact hhi'
        simp only [hlo_b, hhi_b, and_self, ↓reduceIte]
        have hw' : T'.wts.getD bId 1 = wB + wA := by
          rw [getD_one_eq_getD_zero (by simp [T', hb_prop.2.1])]
          exact iet_getD_set_eq hb_prop.2.1
        rw [hev'.2, hw'] at hrem
        split_ifs with hge_w
        · have hy1_eq : y - T.topPos bId + T.botPos bId = T.eval y := hev.1.symm
          have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
          have hy1_ge : M - a ≤ T.eval y := by rw [hev.1, hbp_b]; omega
          have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
            (by rw [htp_a]; dsimp only [a, M] at *; omega)
          rw [hy1_eq]
          refine ⟨hy1_lt, by dsimp only; rw [hev_a.2]; omega, ?_⟩
          dsimp only
          rw [← hsim y (by omega), hev.2, ← Function.iterate_add_apply,
            show rem - wB + wB = rem by omega]
        · exact ⟨by omega, by dsimp only; rw [hev.2]; omega, rfl⟩
      · have hnot_in : ¬ (T.topPos bId ≤ y ∧ y < T.topPos bId + b) := by
          intro h
          have hu1 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
            hV.1 hb_mem (by simpa [WeightedIIET.topPos_def, zero_add] using h.1)
            (by simpa [WeightedIIET.topPos_def, zero_add, b] using h.2)
          have hu2 := findIntervalAux_unique (lens := T.lens) (ord := T.top) (x := y) (acc := 0)
            hV.1 hj
            (by rw [zero_add]; change T.topPos j ≤ y; rw [← htp' j hj]; exact hlo')
            (by rw [zero_add]; change y < T.topPos j + T.lens.getD j 0; rw [← htp' j hj]; omega)
          rw [hu1] at hu2; exact hjb (Prod.mk.inj hu2).1.symm
        simp only [hnot_in, ↓reduceIte]
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hjb)
        rw [hev'.2, hw', ← hev.2] at hrem
        have hy_lt_M : y < M := by omega
        exact ⟨hy_lt_M, hrem, trivial⟩
    exact ⟨hsim', hwsum', by simp [T', hlenL], by simp [T', hlenW], htop_le,
      le_trans hx'_props.2.1 hrem_le, hx'_props.1, (fun h => by cases h), hstack', hx'_props.2.2⟩

private theorem rvStep_case_alt {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (hdone : st.done = false)
    {aId bId : ℕ} (htop : st.iet.top.getLast? = some aId) (hbot : st.iet.bot.getLast? = some bId)
    (hne : aId ≠ bId)
    (hnot_top : ¬ (st.iet.lens.getD aId 0 >
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (hnot_bot : ¬ (st.iet.lens.getD bId 0 >
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
      ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum > 0))
    (halt : st.iet.lens.getD aId 0 < st.iet.lens.getD bId 0) :
    RVInv I₀ x₀ n₀ (rvStep st) := by
  rcases hinv with ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt, _, hstack,
    hiter⟩
  set T := st.iet
  set M := T.totalLen
  set a := T.lens.getD aId 0
  set b := T.lens.getD bId 0
  set wA := T.wts.getD aId 1
  set wB := T.wts.getD bId 1
  obtain ⟨ha_mem, hb_mem_bot, hb_mem, hnd_bot, htop_eq, hbot_eq, htop_last, hbot_last,
    hsum_bot, htp_a, hbp_b⟩ := rvStep_last_facts hV htop hbot
  have ha_prop := hV.2.2 aId ha_mem
  have hb_prop := hV.2.2 bId hb_mem
  have hne_ab : a ≠ b := by omega
  have hnot_blt : ¬ (b < a) := by omega
  have hrv : rvStep st =
      let (x', rem', stopNow) :=
        if st.x ≥ M - a then
          if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
          else (st.x, st.rem, true)
        else (st.x, st.rem, false)
      if stopNow then { st with x := x', rem := rem', done := true }
      else
        let newStart := T.topPos bId + b - a
        let rec_ := UndoRec.single newStart a (T.topPos bId) (T.botPos bId) wB
        let T' : WeightedIIET :=
          { T with
            top := insertAfter (dropLast T.top) bId aId
            lens := T.lens.set bId (b - a)
            wts := T.wts.set aId (wA + wB) }
        { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack } := by
    simp only [rvStep_def]
    rw [hdone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop, hbot]
    dsimp only
    rw [ite_eq_right hne, ite_eq_right hnot_top, ite_eq_right hnot_bot,
      ite_eq_right hne_ab, ite_eq_right hnot_blt]
  rw [hrv]
  by_cases hstop : st.x ≥ M - a ∧ ¬ (st.rem ≥ wA)
  · rcases hstop with ⟨hx_ge, hrem_lt⟩
    simp only [hx_ge, hrem_lt, ↓reduceIte]
    have hev := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
      (by rw [htp_a]; dsimp only [a, M] at *; omega)
    exact ⟨⟨hV, htot_le, hsim⟩, hwsum, hlenL, hlenW, htop_le, hrem_le, hx_lt,
      (fun _ => by change st.rem < T.weightAt st.x; rw [hev.2]; omega), hstack, hiter⟩
  · set x' := if st.x ≥ M - a then st.x - T.topPos aId + T.botPos aId else st.x
    set rem' := if st.x ≥ M - a then st.rem - wA else st.rem
    have hbr : (if st.x ≥ M - a then
        if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
        else (st.x, st.rem, true)
      else (st.x, st.rem, false)) = (x', rem', false) := by
      by_cases h1 : st.x ≥ M - a
      · have h2 : st.rem ≥ wA := by by_contra hc; exact hstop ⟨h1, hc⟩
        simp [h1, h2, x', rem']
      · simp [h1, x', rem']
    rw [hbr]; simp only [Bool.false_eq_true, ↓reduceIte]
    set newStart := T.topPos bId + b - a
    set rec_ := UndoRec.single newStart a (T.topPos bId) (T.botPos bId) wB
    set T' : WeightedIIET :=
      { T with
        top := insertAfter (dropLast T.top) bId aId
        lens := T.lens.set bId (b - a)
        wts := T.wts.set aId (wA + wB) }
    have hnd_dlT : (dropLast T.top).Nodup := (List.nodup_append.mp (htop_eq ▸ hV.1)).1
    have ha_not_dlT : aId ∉ dropLast T.top := by
      intro hm; exact (List.nodup_append.mp (htop_eq ▸ hV.1)).2.2 aId hm aId List.mem_cons_self rfl
    have hb_in_dlT : bId ∈ dropLast T.top := by
      rw [htop_eq] at hb_mem
      rcases List.mem_append.mp hb_mem with h | h
      · exact h
      · simp only [List.mem_singleton] at h; exact absurd h.symm hne
    obtain ⟨preI, sufI, hdlT_eq, hins_eq, hb_not_preI⟩ := insertAfter_spec hb_in_dlT hnd_dlT
    have hperm_top : T'.top.Perm T.top := by
      have h1 : T'.top.Perm (aId :: dropLast T.top) := by
        dsimp only [T']; rw [hins_eq, hdlT_eq]
        have := List.perm_middle (l₁ := preI ++ [bId]) (a := aId) (l₂ := sufI)
        simpa [List.append_assoc] using this
      have h2 : (aId :: dropLast T.top).Perm T.top := by
        conv_rhs => rw [htop_eq]
        exact (List.perm_append_singleton aId _).symm
      exact h1.trans h2
    have hV' : T'.Valid := by
      refine ⟨hperm_top.nodup_iff.mpr hV.1, hV.2.1.trans hperm_top.symm, fun i hi => ?_⟩
      have hiT : i ∈ T.top := hperm_top.mem_iff.mp hi
      have hip := hV.2.2 i hiT
      refine ⟨by simp [T', hip.1], by simp [T', hip.2.1], ?_, ?_⟩
      · by_cases hib : i = bId
        · rw [hib, show T'.lens.getD bId 0 = b - a from iet_getD_set_eq hb_prop.1]; omega
        · rw [show T'.lens.getD i 0 = T.lens.getD i 0 from iet_getD_set_ne (Ne.symm hib)]
          exact hip.2.2.1
      · by_cases hia : i = aId
        · rw [hia, show T'.wts.getD aId 0 = wA + wB from iet_getD_set_eq ha_prop.2.1]
          have : 0 < wA := by
            dsimp only [wA]; rw [getD_one_eq_getD_zero ha_prop.2.1]; exact ha_prop.2.2.2
          omega
        · rw [show T'.wts.getD i 0 = T.wts.getD i 0 from iet_getD_set_ne (Ne.symm hia)]
          exact hip.2.2.2
    have htot' : T'.totalLen = M - a := by
      dsimp only [T', WeightedIIET.totalLen_def, M]
      rw [sum_map_perm hperm_top]
      have hs := sum_map_set_eq (lens := T.lens) (l := T.top) (id := bId) (v := b - a)
        hV.1 hb_mem hb_prop.1
      omega
    have hbp' : ∀ j ∈ T.top, T'.botPos j = T.botPos j := by
      intro j hj
      have hnot_dl : bId ∉ dropLast T.bot := by
        intro hm
        exact (List.nodup_append.mp (hbot_eq ▸ hnd_bot)).2.2 bId hm bId List.mem_cons_self rfl
      dsimp only [WeightedIIET.botPos_def, T']
      conv_lhs => rw [hbot_eq]
      conv_rhs => rw [hbot_eq]
      by_cases hjb : j = bId
      · subst hjb; exact posInOrder_set_self hnot_dl
      · have hj_dl : j ∈ dropLast T.bot := by
          have hj_bot : j ∈ T.bot := hV.2.1.mem_iff.mpr hj
          rw [hbot_eq] at hj_bot
          rcases List.mem_append.mp hj_bot with h | h
          · exact h
          · simp only [List.mem_singleton] at h; exact absurd h hjb
        exact posInOrder_set_eq_of_mem_before hj_dl hnot_dl
    have hnd_dlT_app := List.nodup_append.mp (hdlT_eq ▸ hnd_dlT)
    have hnd_dlT_cons := List.nodup_cons.mp hnd_dlT_app.2.1
    have ha_not_preI : aId ∉ preI := fun hm =>
      ha_not_dlT (by rw [hdlT_eq]; exact List.mem_append_left _ hm)
    have htp'_a : T'.topPos aId = newStart := by
      dsimp only [WeightedIIET.topPos_def, T', newStart]
      rw [hins_eq, posInOrder_append_right ha_not_preI]
      simp only [posInOrder_cons, Ne.symm hne, ↓reduceIte,
        iet_getD_set_eq hb_prop.1, add_zero]
      have hpre : (preI.map fun i => (T.lens.set bId (b - a)).getD i 0).sum =
          (preI.map fun i => T.lens.getD i 0).sum :=
        sum_map_congr fun i hi => iet_getD_set_ne (fun h => hb_not_preI (h ▸ hi))
      have htp_b : T.topPos bId = (preI.map fun i => T.lens.getD i 0).sum := by
        dsimp only [WeightedIIET.topPos_def]
        rw [htop_eq, posInOrder_append_left hb_in_dlT, hdlT_eq,
          posInOrder_append_right hb_not_preI]
        simp [posInOrder_cons]
      rw [hpre, ← htp_b]; dsimp only [WeightedIIET.topPos_def]; omega
    have htp'_ne : ∀ j ∈ T.top, j ≠ aId → T'.topPos j = T.topPos j := by
      intro j hj hja
      have hj_dlT : j ∈ dropLast T.top := by
        rw [htop_eq] at hj
        rcases List.mem_append.mp hj with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h hja
      dsimp only [WeightedIIET.topPos_def, T']
      rw [hins_eq]
      conv_rhs => rw [htop_eq, posInOrder_append_left hj_dlT, hdlT_eq]
      by_cases hjb : j = bId
      · subst hjb
        rw [posInOrder_append_right hb_not_preI, posInOrder_append_right hb_not_preI]
        simp only [posInOrder_cons, ↓reduceIte, add_zero]
        exact sum_map_congr fun i hi => iet_getD_set_ne (fun h => hb_not_preI (h ▸ hi))
      · by_cases hj_pre : j ∈ preI
        · rw [posInOrder_append_left hj_pre, posInOrder_append_left hj_pre]
          exact posInOrder_congr fun i hi _ => iet_getD_set_ne (fun h => hb_not_preI (h ▸ hi))
        · have hj_suf : j ∈ sufI := by
            rw [hdlT_eq] at hj_dlT
            rcases List.mem_append.mp hj_dlT with h | h
            · exact absurd h hj_pre
            · rcases List.mem_cons.mp h with rfl | hs
              · exact absurd rfl hjb
              · exact hs
          rw [posInOrder_append_right hj_pre, posInOrder_append_right hj_pre]
          simp only [posInOrder_cons, Ne.symm hjb, Ne.symm hja, ↓reduceIte,
            iet_getD_set_eq hb_prop.1, iet_getD_set_ne (Ne.symm hne)]
          have hpre : (preI.map fun i => (T.lens.set bId (b - a)).getD i 0).sum =
              (preI.map fun i => T.lens.getD i 0).sum :=
            sum_map_congr fun i hi => iet_getD_set_ne (fun h => hb_not_preI (h ▸ hi))
          have hsuf : posInOrder (T.lens.set bId (b - a)) sufI j = posInOrder T.lens sufI j :=
            posInOrder_congr fun i hi _ => iet_getD_set_ne (fun h => hnd_dlT_cons.1 (h ▸ hi))
          rw [hpre, hsuf]; dsimp only [a, b] at *; omega
    -- Simulation
    have hsim' : Simulates I₀ T' := by
      refine ⟨hV', by omega, fun y hy => ?_⟩
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj' : j ∈ T'.top := hsp.1
      have hj : j ∈ T.top := hperm_top.mem_iff.mp hj'
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj' hlo' hhi'
      by_cases hja : j = aId
      · rw [hja] at hlo' hhi' hev'
        have hlen_a : T'.lens.getD aId 0 = a := iet_getD_set_ne (Ne.symm hne)
        have hw' : T'.wts.getD aId 1 = wA + wB := by
          rw [getD_one_eq_getD_zero (by simp [T', ha_prop.2.1])]
          exact iet_getD_set_eq ha_prop.2.1
        rw [htp'_a] at hlo' hhi'
        rw [hlen_a] at hhi'
        have hev_b := T.eval_eq_of_mem hV (x := y) hb_mem (by dsimp [newStart] at hlo'; omega)
          (by dsimp [newStart] at hhi'; omega)
        have hy1_eq : T.eval y = y - T.topPos bId + (M - b) := by rw [hev_b.1, hbp_b]
        have hy1_ge : M - a ≤ T.eval y := by dsimp [newStart] at hlo'; omega
        have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
        have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
          (by rw [htp_a]; dsimp only [a, M] at *; omega)
        have hw_b : T.weightAt y = wB := hev_b.2
        have hw_a : T.weightAt (T.eval y) = wA := hev_a.2
        rw [hev'.1, hev'.2, hw', Function.iterate_add_apply, ← hw_b, hsim y (by omega),
          ← hw_a, hsim (T.eval y) hy1_lt, hev_a.1, hy1_eq, htp_a, htp'_a, hbp' aId ha_mem]
        dsimp only [newStart]; omega
      · have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
          by_cases hjb : j = bId
          · rw [hjb, show T'.lens.getD bId 0 = b - a from iet_getD_set_eq hb_prop.1]; omega
          · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hjb)]
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hja)
        have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp'_ne j hj hja]; exact hlo')
          (by rw [← htp'_ne j hj hja]; omega)
        rw [hev'.1, hev'.2, hw', htp'_ne j hj hja, hbp' j hj, ← hev.1, ← hev.2]
        exact hsim y (by omega)
    -- Weighted sum conservation
    have hwsum' : weightedSum T' ≤ I₀.domainSize := by
      have heq_ws : weightedSum T' = weightedSum T := by
        change (T'.top.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
          (T.top.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum
        rw [sum_map_perm hperm_top]
        conv_lhs => rw [htop_eq, hdlT_eq]
        conv_rhs => rw [htop_eq, hdlT_eq]
        have hpre_eq : (preI.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
            (preI.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
          refine sum_map_congr fun i hi => ?_
          have hne_b : bId ≠ i := fun h => hb_not_preI (h ▸ hi)
          have hne_a : aId ≠ i := fun h => ha_not_preI (h ▸ hi)
          dsimp only [T']; rw [iet_getD_set_ne hne_b, iet_getD_set_ne hne_a]
        have hsuf_eq : (sufI.map fun i => T'.lens.getD i 0 * T'.wts.getD i 0).sum =
            (sufI.map fun i => T.lens.getD i 0 * T.wts.getD i 0).sum := by
          refine sum_map_congr fun i hi => ?_
          have hne_b : bId ≠ i := fun h => hnd_dlT_cons.1 (h ▸ hi)
          have hne_a : aId ≠ i := fun h => ha_not_dlT (by
            rw [hdlT_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ hi)))
          dsimp only [T']; rw [iet_getD_set_ne hne_b, iet_getD_set_ne hne_a]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero, hpre_eq, hsuf_eq]
        have hwa_eq : T.wts.getD aId 0 = wA := by
          dsimp only [wA]; exact (getD_one_eq_getD_zero ha_prop.2.1).symm
        have hwb_eq : T.wts.getD bId 0 = wB := by
          dsimp only [wB]; exact (getD_one_eq_getD_zero hb_prop.2.1).symm
        have hlb' : T'.lens.getD bId 0 = b - a := iet_getD_set_eq hb_prop.1
        have hwb' : T'.wts.getD bId 0 = wB := by
          dsimp only [T']; rw [iet_getD_set_ne hne, hwb_eq]
        have hla' : T'.lens.getD aId 0 = a := iet_getD_set_ne (Ne.symm hne)
        have hwa' : T'.wts.getD aId 0 = wA + wB := iet_getD_set_eq ha_prop.2.1
        rw [hlb', hwb', hla', hwa', hwa_eq, hwb_eq, Nat.sub_mul, Nat.mul_add]
        have : a * wB ≤ b * wB := Nat.mul_le_mul_right wB (le_of_lt halt)
        dsimp only [a, b] at *; omega
      omega
    -- Check `x'`, `rem'`
    have hx'_props : x' < T'.totalLen ∧ rem' ≤ st.rem ∧ I₀.eval^[rem'] x' = I₀.eval^[n₀] x₀ := by
      by_cases hx_ge : st.x ≥ M - a
      · have hrem_ge : st.rem ≥ wA := by by_contra hc; exact hstop ⟨hx_ge, hc⟩
        simp only [x', rem', hx_ge, ↓reduceIte, htot']
        have hev := T.eval_eq_of_mem hV (x := st.x) ha_mem (by rw [htp_a]; omega)
          (by rw [htp_a]; dsimp only [a, M] at *; omega)
        have ha_dlB : aId ∈ dropLast T.bot := by
          have ha_bot : aId ∈ T.bot := hV.2.1.mem_iff.mpr ha_mem
          rw [hbot_eq] at ha_bot
          rcases List.mem_append.mp ha_bot with h | h
          · exact h
          · simp only [List.mem_singleton] at h; exact absurd h hne
        have hx'_lt : st.x - T.topPos aId + T.botPos aId < M - a := by
          have h1 := posInOrder_add_len_le (lens := T.lens) ha_dlB
          have hbp_eq : T.botPos aId = posInOrder T.lens (dropLast T.bot) aId := by
            dsimp only [WeightedIIET.botPos_def]
            conv_lhs => rw [hbot_eq]
            exact posInOrder_append_left ha_dlB
          have hsum_dl : ((dropLast T.bot).map fun i => T.lens.getD i 0).sum = M - b := by
            have : (T.bot.map fun i => T.lens.getD i 0).sum =
                ((dropLast T.bot).map fun i => T.lens.getD i 0).sum + b := by
              conv_lhs => rw [hbot_eq]
              simp [List.map_append, List.sum_append, b]
            omega
          omega
        refine ⟨hx'_lt, Nat.sub_le _ _, ?_⟩
        rw [← hev.1, ← hsim st.x hx_lt, hev.2, ← Function.iterate_add_apply,
          show st.rem - wA + wA = st.rem by omega, hiter]
      · simp only [x', rem', hx_ge, ↓reduceIte, htot']
        exact ⟨by omega, le_rfl, hiter⟩
    -- Stack invariant
    have hstack' : StackInv I₀ T' (rec_ :: st.stack) := by
      refine stackInv_cons hstack fun y rem hy hrem => ?_
      have hsp := findIntervalAux_spec (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
        (Nat.zero_le y) (by simpa [WeightedIIET.totalLen_def] using hy) hV'.1
      set j := (findIntervalAux T'.lens T'.top y 0).1
      have hj' : j ∈ T'.top := hsp.1
      have hj : j ∈ T.top := hperm_top.mem_iff.mp hj'
      have hj_prop := hV.2.2 j hj
      have hlo' : T'.topPos j ≤ y := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.1
      have hhi' : y < T'.topPos j + T'.lens.getD j 0 := by
        simpa [WeightedIIET.topPos_def, hsp.2.1] using hsp.2.2.2
      have hev' := T'.eval_eq_of_mem hV' (x := y) hj' hlo' hhi'
      dsimp only [applyUndo_def, rec_]
      by_cases hja : j = aId
      · rw [hja] at hlo' hhi' hev'
        have hlen_a : T'.lens.getD aId 0 = a := iet_getD_set_ne (Ne.symm hne)
        rw [htp'_a] at hlo' hhi'
        rw [hlen_a] at hhi'
        simp only [hlo', hhi', and_self, ↓reduceIte]
        have hw' : T'.wts.getD aId 1 = wA + wB := by
          rw [getD_one_eq_getD_zero (by simp [T', ha_prop.2.1])]
          exact iet_getD_set_eq ha_prop.2.1
        rw [hev'.2, hw'] at hrem
        have hev_b := T.eval_eq_of_mem hV (x := y) hb_mem (by dsimp [newStart] at hlo'; omega)
          (by dsimp [newStart] at hhi'; omega)
        split_ifs with hge_w
        · have hy1_eq : y - T.topPos bId + T.botPos bId = T.eval y := hev_b.1.symm
          have hy1_lt : T.eval y < M := T.eval_lt hV (by omega)
          have hy1_ge : M - a ≤ T.eval y := by
            rw [hev_b.1, hbp_b]; dsimp [newStart] at hlo'; omega
          have hev_a := T.eval_eq_of_mem hV (x := T.eval y) ha_mem (by rw [htp_a]; omega)
            (by rw [htp_a]; dsimp only [a, M] at *; omega)
          rw [hy1_eq]
          refine ⟨hy1_lt, ?_, ?_⟩
          · dsimp only; rw [hev_a.2]; omega
          · dsimp only
            rw [← hsim y (by omega), hev_b.2, ← Function.iterate_add_apply,
              show rem - wB + wB = rem by omega]
        · have hy_lt_M : y < M := by omega
          refine ⟨hy_lt_M, ?_, rfl⟩
          dsimp only; rw [hev_b.2]; omega
      · have hnot_in : ¬ (newStart ≤ y ∧ y < newStart + a) := by
          intro h
          have ha_mem' : aId ∈ T'.top := hperm_top.mem_iff.mpr ha_mem
          have hlen_a : T'.lens.getD aId 0 = a := iet_getD_set_ne (Ne.symm hne)
          have hu1 := findIntervalAux_unique (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
            hV'.1 ha_mem'
            (by rw [zero_add]; change T'.topPos aId ≤ y; rw [htp'_a]; exact h.1)
            (by rw [zero_add]; change y < T'.topPos aId + T'.lens.getD aId 0
                rw [htp'_a, hlen_a]; exact h.2)
          have hu2 := findIntervalAux_unique (lens := T'.lens) (ord := T'.top) (x := y) (acc := 0)
            hV'.1 hj' (by simpa [WeightedIIET.topPos_def, zero_add] using hlo')
            (by simpa [WeightedIIET.topPos_def, zero_add] using hhi')
          rw [hu1] at hu2; exact hja (Prod.mk.inj hu2).1.symm
        simp only [hnot_in, ↓reduceIte]
        have hj_len_le : T'.lens.getD j 0 ≤ T.lens.getD j 0 := by
          by_cases hjb : j = bId
          · rw [hjb, show T'.lens.getD bId 0 = b - a from iet_getD_set_eq hb_prop.1]; omega
          · rw [show T'.lens.getD j 0 = T.lens.getD j 0 from iet_getD_set_ne (Ne.symm hjb)]
        have hw' : T'.wts.getD j 1 = T.wts.getD j 1 := by
          rw [getD_one_eq_getD_zero (by simp [T', hj_prop.2.1]),
            getD_one_eq_getD_zero hj_prop.2.1]
          exact iet_getD_set_ne (Ne.symm hja)
        have hev := T.eval_eq_of_mem hV (x := y) hj (by rw [← htp'_ne j hj hja]; exact hlo')
          (by rw [← htp'_ne j hj hja]; omega)
        rw [hev'.2, hw', ← hev.2] at hrem
        have hy_lt_M : y < M := by omega
        exact ⟨hy_lt_M, hrem, trivial⟩
    exact ⟨hsim', hwsum', by simp [T', hlenL], by simp [T', hlenW],
      by rw [hperm_top.length_eq]; exact htop_le,
      le_trans hx'_props.2.1 hrem_le, hx'_props.1, (fun h => by cases h), hstack', hx'_props.2.2⟩

/-- One step of `rvStep` preserves `RVInv`. -/
public theorem rvStep_preserves_inv {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) : RVInv I₀ x₀ n₀ (rvStep st) := by
  by_cases hdone : st.done = true
  · simpa [rvStep_def, hdone] using hinv
  · have hdone' : st.done = false := Bool.eq_false_iff.mpr hdone
    have hV := hinv.1.1
    have hne_top : st.iet.top ≠ [] := by
      intro hem; have hx := hinv.2.2.2.2.2.2.1
      simp [WeightedIIET.totalLen_def, hem] at hx
    have hne_bot : st.iet.bot ≠ [] :=
      fun hem => hne_top (List.eq_nil_of_length_eq_zero (by rw [← hV.2.1.length_eq, hem]; rfl))
    obtain ⟨aId, htop⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_top)
    obtain ⟨bId, hbot⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_bot)
    by_cases hsame : aId = bId
    · subst hsame; exact rvStep_case_same hinv hdone' htop hbot
    · by_cases htopA : st.iet.lens.getD aId 0 >
          ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
          ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum > 0
      · exact rvStep_case_topAcc hinv hdone' htop hbot hsame htopA
      · by_cases hbotA : st.iet.lens.getD bId 0 >
            ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
            ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum > 0
        · exact rvStep_case_botAcc hinv hdone' htop hbot hsame htopA hbotA
        · rcases lt_trichotomy (st.iet.lens.getD aId 0) (st.iet.lens.getD bId 0) with
            halt | heq | hblt
          · exact rvStep_case_alt hinv hdone' htop hbot hsame htopA hbotA halt
          · exact rvStep_case_eq hinv hdone' htop hbot hsame htopA hbotA heq
          · exact rvStep_case_blt hinv hdone' htop hbot hsame htopA hbotA hblt

public theorem rvStep_iterate_preserves_inv {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st : RVState}
    (hinv : RVInv I₀ x₀ n₀ st) (t : ℕ) : RVInv I₀ x₀ n₀ (rvStep^[t] st) := by
  induction t with
  | zero => exact hinv
  | succ t ih => rw [Function.iterate_succ_apply']; exact rvStep_preserves_inv ih

/-! ### Polynomial-step termination bound via epochs -/

end Papers.arxiv_2112_11607
