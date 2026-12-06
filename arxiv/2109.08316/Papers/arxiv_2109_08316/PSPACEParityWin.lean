module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.PSPACEController
import Mathlib.Data.List.GetD

/-!
# Theorem 3 (Part 3): Parity and Büchi Winning of the Adaptive Strategy

This module proves the parity and Büchi winning parts of Theorem 3 (`thm:rep_pspace`,
`main.tex:619-641`) of Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu,
*Adapting to the Behavior of Environments with Bounded Memory* (`arXiv:2109.08316`):
on every well-formed `k`-transducer live parity (or Büchi) game `G`, `adaptiveParityStrategy`
eventually locks onto an even-colored winning lasso and wins against every `k`-transducer `T`.

## Main results

* `Papers.arxiv_2109_08316.theorem3_liveParity_winning`: `adaptiveParityStrategy` wins against
  every `k`-transducer `T` on any `k`-transducer live parity game.
* `Papers.arxiv_2109_08316.theorem3_liveParity_p2Wins`: every `k`-transducer live parity game is
  winning for `P₂` against all `k`-transducers.
* `Papers.arxiv_2109_08316.theorem3_liveBuchi_winning`,
  `Papers.arxiv_2109_08316.theorem3_liveBuchi_p2Wins`: Büchi-game corollaries.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.ωSequence

/-! ### Parity Winning Proof (Theorem 3, Part A) -/

/-- Full invariant for parity mode against an arbitrary true `k`-transducer `T*` when `G` is
`k`-transducer live. -/
private structure ParityCtrlInv (g : FinGameInstance) (hwf : g.WellFormed)
    (Tstar : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k)
    (w : ωSequence (Fin g.numSigma × Fin g.numGamma)) (t : ℕ) (st : ControllerState) : Prop where
  u_eq : st.u = ((g.toParityGame hwf).runFrom₁ (g.toParityGame hwf).init (w.take t)).val
  digits_valid : DigitsValid st.digits (radicesOf g)
  candMask_len : st.candMask.length = g.k
  rank_le : mixedRadixRank st.digits (radicesOf g) ≤
    mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g)
  true_in_cand :
    mixedRadixRank st.digits (radicesOf g) =
      mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) →
    st.candMask.getD (Tstar.mtr Tstar.start ((w.take t).map Prod.snd)).val false = true
  plan_ok : st.hasPlan = true →
    ∀ htw : (codeOfDigits g st.digits).ValidFor g.numSigma g.numGamma g.k,
    ∃ (hmCur : st.mCur < g.k) (stem cycle : List (Fin g.numGamma)) (u₀ : Fin g.numV₁)
      (m₀ : Fin g.k),
      st.candMask.getD st.mCur false = true ∧
      stem.map Fin.val = st.stem ∧
      cycle.map Fin.val = st.cycle ∧
      1 ≤ cycle.length ∧
      let G := g.toParityGame hwf
      let T := (codeOfDigits g st.digits).toKTransducer htw
      let z := productRun G T (u₀, m₀) stem
      productRun G T z cycle = z ∧
      Even (productStepColor G T z) ∧
      (∀ j < cycle.length, productStepColor G T (productRun G T z (cycle.take j)) ≤
        productStepColor G T z) ∧
      (st.inCycle = false →
        st.pos < stem.length ∧
        (G.runFrom₁ G.init (w.take t), ⟨st.mCur, hmCur⟩) =
          productRun G T (u₀, m₀) (stem.take st.pos)) ∧
      (st.inCycle = true →
        st.pos < cycle.length ∧
        (G.runFrom₁ G.init (w.take t), ⟨st.mCur, hmCur⟩) =
          productRun G T z (cycle.take st.pos))

private theorem parityCtrlInv_step (g : FinGameInstance) (hwf : g.WellFormed)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveParity g.k)
    (Tstar : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) (t : ℕ) :
    let w := outcome Tstar.toStrategy (adaptiveParityStrategy g hwf)
    let st := fun n => runController false g ((w.take n).map fun p => (p.1.val, p.2.val))
    ParityCtrlInv g hwf Tstar w t (st t) →
    ParityCtrlInv g hwf Tstar w (t + 1) (st (t + 1)) ∧
    let tw := codeOfDigits g (st t).digits
    let cand₁ := filterCandMask false g tw (st t).u (st t).candMask (w t).1.val
    let follow := (st t).hasPlan && cand₁.getD (st t).mCur false
    (follow = true → ctrlPot g (st (t + 1)) ≤ ctrlPot g (st t)) ∧
    (follow = false → ctrlPot g (st (t + 1)) < ctrlPot g (st t)) := by
  intro w st hinv
  have hk : 0 < g.k := Fin.pos Tstar.start
  have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
  set G := g.toParityGame hwf
  have hst_eq : st (t + 1) = (stepController false g (st t) (w t).1.val).1 :=
    (outcomePrefix_runController_parity_step g hwf Tstar t).1
  have hb_eq : (w t).2.val = (stepController false g (st t) (w t).1.val).2 :=
    (outcomePrefix_runController_parity_step g hwf Tstar t).2
  have hwt_agree : (w t).1 = Tstar.label (Tstar.mtr Tstar.start ((w.take t).map Prod.snd)) :=
    (FiniteTransducer.agreesInf_iff _ _).mp
      (Tstar.agreesInf_outcome (adaptiveParityStrategy g hwf)) t
  let u_t : Fin g.numV₁ := G.runFrom₁ G.init (w.take t)
  let mStar_t : Fin g.k := Tstar.mtr Tstar.start ((w.take t).map Prod.snd)
  let tw := codeOfDigits g (st t).digits
  have htw : tw.ValidFor g.numSigma g.numGamma g.k := codeOfDigits_validFor g hk hinv.digits_valid
  let T := tw.toKTransducer htw
  let cand₁ := filterCandMask false g tw (st t).u (st t).candMask (w t).1.val
  let follow := (st t).hasPlan && cand₁.getD (st t).mCur false
  let mOpt := (List.range g.k).find? fun m => cand₁.getD m false
  have hu_next : ∀ b : Fin g.numGamma, (w t).2 = b →
      clampUnary g.numV₁ ((g.e₂.getD ((g.e₁.getD (st t).u []).getD (w t).1.val 0) []).getD
        b.val 0) = (G.runFrom₁ G.init (w.take (t + 1))).val := by
    intro b hb
    rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
      ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hb, hinv.u_eq]
    rw [← FinGameInstance.toParityGame_e₁_val g hwf u_t (w t).1,
      ← FinGameInstance.toParityGame_e₂_val g hwf (G.e₁ u_t (w t).1) b]
    exact clampUnary_eq (G.e₂ (G.e₁ u_t (w t).1) b).isLt
  have hstar_cand1 :
      mixedRadixRank (st t).digits (radicesOf g) =
        mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) →
      cand₁.getD mStar_t.val false = true := by
    intro hreq
    have hT_eq : T = Tstar := toKTransducer_eq_of_rank_eq hinv.digits_valid htw hreq
    have hm_in := hinv.true_in_cand hreq
    have hreach : ProductReachable G Tstar (u_t, mStar_t) := by
      rw [productReachable_iff]
      refine ⟨(w.take t).map Prod.snd, ?_⟩
      rw [productRun_eq_pair]
      have hag : Tstar.AgreesFin (w.take t) :=
        Tstar.agreesFin_of_agreesInf_take (Tstar.agreesInf_outcome (adaptiveParityStrategy g hwf)) t
      have hpw := productWordFin_eq_of_agreesFin Tstar hag
      exact Prod.ext (congrArg (G.runFrom₁ G.init) hpw.symm) rfl
    have hwin : ProductWinning G Tstar (u_t, mStar_t) :=
      (isKTransducerLiveParity_iff_forall_productWinning G g.k).mp hlive Tstar (u_t, mStar_t) hreach
    have hwinB : prodIsWinningParity g tw ((st t).u * g.k + mStar_t.val) = true := by
      have hidx : (st t).u * g.k + mStar_t.val = prodIdx g (u_t, mStar_t) := by
        rw [prodIdx_eq, hinv.u_eq]
      rw [hidx, prodIsWinningParity_eq_true_iff g hwf tw htw (u_t, mStar_t)]
      change ProductWinning G T (u_t, mStar_t)
      rw [hT_eq]
      exact hwin
    have hlab : tw.labels.getD mStar_t.val 0 = (w t).1.val := by
      rw [← TransducerCode.toKTransducer_label_val tw htw mStar_t]
      change (T.label mStar_t).val = (w t).1.val
      rw [hT_eq, hwt_agree]
    dsimp only [cand₁]
    rw [filterCandMask_getD false g tw (st t).u (st t).candMask (w t).1.val mStar_t.val
      mStar_t.isLt]
    have hm_in' : (st t).candMask.getD mStar_t.val false = true := hm_in
    simp only [hm_in', hlab, hwinB, decide_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  have hmStar_succ : Tstar.mtr Tstar.start ((w.take (t + 1)).map Prod.snd) =
      Tstar.tr mStar_t (w t).2 := by
    rw [ωSequence.take_succ', List.map_append, List.map_singleton, Cslib.FLTS.mtr_concat_eq]
  by_cases hfol : follow = true
  · -- Subcase A: follow active parity plan
    have hhp : (st t).hasPlan = true := (Bool.and_eq_true _ _).mp hfol |>.1
    have hcm : cand₁.getD (st t).mCur false = true := (Bool.and_eq_true _ _).mp hfol |>.2
    obtain ⟨hmCur, stem, cycle, u₀, m₀, _, hstem_map, hcyc_map, hcyc_pos,
      hcyc_ret, hcyc_even, hcyc_max, hnotInC, hinC⟩ := hinv.plan_ok hhp htw
    set z := productRun G T (u₀, m₀) stem
    have hlab_cur : (w t).1 = T.label ⟨(st t).mCur, hmCur⟩ := by
      dsimp only [cand₁] at hcm
      rw [filterCandMask_getD false g tw (st t).u (st t).candMask (w t).1.val (st t).mCur
        hmCur] at hcm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
      exact Fin.ext (by
        rw [TransducerCode.toKTransducer_label_val]
        exact hcm.1.2.symm)
    have hstep_st : st (t + 1) =
        let out := stepPlanParity g (st t).stem (st t).cycle (st t).inCycle (st t).pos
        let b := out.1.1
        let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
        let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
        let m' := clampUnary g.k ((tw.trans.getD (st t).mCur []).getD b 0)
        let cand' := advanceCandMask g tw cand₁ b
        { u := u', digits := (st t).digits, candMask := cand', mCur := m',
          stem := out.1.2.1, cycle := out.1.2.2,
          inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 } := by
      rw [hst_eq, stepController_parity_follow g (st t) (w t).1.val hfol]
    have hb_plan : (w t).2.val =
        (stepPlanParity g (st t).stem (st t).cycle (st t).inCycle (st t).pos).1.1 := by
      rw [hb_eq, stepController_parity_follow g (st t) (w t).1.val hfol]
    have hmc_le : maskCount g.k (advanceCandMask g tw cand₁ (w t).2.val) ≤
        maskCount g.k (st t).candMask :=
      (maskCount_advance_le g tw htw cand₁ (w t).2).trans
        (maskCount_filter_le false g tw (st t).u (st t).candMask (w t).1.val)
    have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
      rw [hstep_st]; dsimp only; rw [← hb_plan]; exact hu_next (w t).2 rfl
    have hnext_m : (st (t + 1)).mCur = (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).val := by
      rw [hstep_st]; dsimp only; rw [← hb_plan]
      rw [← TransducerCode.toKTransducer_tr_val tw htw ⟨(st t).mCur, hmCur⟩ (w t).2]
      exact clampUnary_eq (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt
    have hnext_pair :
        (G.runFrom₁ G.init (w.take (t + 1)), T.tr ⟨(st t).mCur, hmCur⟩ (w t).2) =
        productStep G T (u_t, ⟨(st t).mCur, hmCur⟩) (w t).2 := by
      rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
        ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hlab_cur]
      rfl
    have hnext_true :
        mixedRadixRank (st (t + 1)).digits (radicesOf g) =
          mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) →
        (st (t + 1)).candMask.getD (Tstar.mtr Tstar.start ((w.take (t + 1)).map Prod.snd)).val
          false = true := by
      intro hreq
      rw [hstep_st] at hreq ⊢
      dsimp only at hreq ⊢
      rw [← hb_plan, hmStar_succ]
      have hT_eq : T = Tstar := toKTransducer_eq_of_rank_eq hinv.digits_valid htw hreq
      have htr_eq : Tstar.tr mStar_t (w t).2 = T.tr mStar_t (w t).2 := by rw [hT_eq]
      rw [htr_eq]
      exact advanceCandMask_getD_true g tw htw cand₁ mStar_t (w t).2 (hstar_cand1 hreq)
    have hnext_cand_m :
        (st (t + 1)).candMask.getD (st (t + 1)).mCur false = true := by
      rw [hnext_m, hstep_st]; dsimp only; rw [← hb_plan]
      exact advanceCandMask_getD_true g tw htw cand₁ ⟨(st t).mCur, hmCur⟩ (w t).2 hcm
    refine ⟨⟨hnext_u, ?_, ?_, ?_, hnext_true, ?_⟩, fun _ => ?_,
      fun h => by change follow = false at h; rw [h] at hfol; exact Bool.noConfusion hfol⟩
    · rw [hstep_st]; exact hinv.digits_valid
    · rw [hstep_st]; exact advanceCandMask_length _ _ _ _
    · rw [hstep_st]; exact hinv.rank_le
    · intro _ htw'
      have hT' : (codeOfDigits g (st (t + 1)).digits).toKTransducer htw' = T :=
        toKTransducer_codeOfDigits_eq htw' htw (by rw [hstep_st])
      refine ⟨hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt, stem, cycle, u₀, m₀,
        hnext_cand_m, ?_, ?_, hcyc_pos, by rw [hT']; exact hcyc_ret,
        by rw [hT']; exact hcyc_even, by rw [hT']; exact hcyc_max, ?_, ?_⟩
      · rw [hstep_st]; dsimp only; rw [stepPlanParity_stem_field]; exact hstem_map
      · rw [hstep_st]; dsimp only; rw [stepPlanParity_cycle_field]; exact hcyc_map
      · intro hincF
        rw [hT']
        cases hprevC : (st t).inCycle
        · obtain ⟨hpos_lt, hpos_run⟩ := hnotInC hprevC
          have hstem_len : (st t).stem.length = stem.length := by rw [← hstem_map]; simp
          have hb_eq_elem : (w t).2 = stem[(st t).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_stem_eq]
            dsimp only
            rw [← hstem_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (stem[(st t).pos]'hpos_lt).isLt
          have hlt1 : (st t).pos + 1 < (st t).stem.length := by
            rw [hstep_st] at hincF
            dsimp only at hincF
            rw [hprevC, stepPlanParity_stem_eq] at hincF
            simpa only [Bool.not_eq_false', decide_eq_true_eq] using hincF
          have hpos_next : (st (t + 1)).pos = (st t).pos + 1 := by
            rw [hstep_st]; dsimp only; rw [hprevC, stepPlanParity_stem_eq]
            simp only [hlt1, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          have hpair_eq : (G.runFrom₁ G.init (w.take (t + 1)),
              (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt⟩ :
                Fin g.k)) =
              productStep G T (u_t, ⟨(st t).mCur, hmCur⟩) (w t).2 := by
            rw [← hnext_pair]
            exact Prod.ext rfl (Fin.ext hnext_m)
          rw [hpair_eq, hpos_run, hb_eq_elem, hpos_next, List.take_succ_eq_append_getElem hpos_lt,
            productRun_append, productRun_cons, productRun_nil]
        · rw [hstep_st] at hincF; dsimp only at hincF
          rw [hprevC, stepPlanParity_cycle_eq] at hincF
          exact Bool.noConfusion hincF
      · intro hincT
        rw [hT']
        cases hprevC : (st t).inCycle
        · obtain ⟨hpos_lt, hpos_run⟩ := hnotInC hprevC
          have hstem_len : (st t).stem.length = stem.length := by rw [← hstem_map]; simp
          have hnot_lt1 : ¬((st t).pos + 1 < (st t).stem.length) := by
            rw [hstep_st] at hincT; dsimp only at hincT
            rw [hprevC, stepPlanParity_stem_eq] at hincT
            simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hincT
          have hpos_last : (st t).pos + 1 = stem.length := by omega
          have hb_eq_elem : (w t).2 = stem[(st t).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_stem_eq]
            dsimp only
            rw [← hstem_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (stem[(st t).pos]'hpos_lt).isLt
          have hpos_next : (st (t + 1)).pos = 0 := by
            rw [hstep_st]; dsimp only; rw [hprevC, stepPlanParity_stem_eq]
            simp only [hnot_lt1, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          have hpair_eq : (G.runFrom₁ G.init (w.take (t + 1)),
              (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt⟩ :
                Fin g.k)) =
              productStep G T (u_t, ⟨(st t).mCur, hmCur⟩) (w t).2 := by
            rw [← hnext_pair]
            exact Prod.ext rfl (Fin.ext hnext_m)
          rw [hpos_next, List.take_zero, productRun_nil, hpair_eq, hpos_run, hb_eq_elem,
            ← productRun_nil G T (productStep _ _ _ _), ← productRun_cons, ← productRun_append,
            ← List.take_succ_eq_append_getElem hpos_lt, hpos_last, List.take_length]
        · obtain ⟨hpos_lt, hpos_run⟩ := hinC hprevC
          have hcyc_len : (st t).cycle.length = cycle.length := by rw [← hcyc_map]; simp
          have hb_eq_elem : (w t).2 = cycle[(st t).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_cycle_eq]
            dsimp only
            rw [← hcyc_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (cycle[(st t).pos]'hpos_lt).isLt
          have hpair_eq : (G.runFrom₁ G.init (w.take (t + 1)),
              (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt⟩ :
                Fin g.k)) =
              productStep G T (u_t, ⟨(st t).mCur, hmCur⟩) (w t).2 := by
            rw [← hnext_pair]
            exact Prod.ext rfl (Fin.ext hnext_m)
          by_cases hlt1 : (st t).pos + 1 < (st t).cycle.length
          · have hpos_next : (st (t + 1)).pos = (st t).pos + 1 := by
              rw [hstep_st]; dsimp only; rw [hprevC, stepPlanParity_cycle_eq]
              simp only [hlt1, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [hpos_next, hpair_eq, hpos_run, hb_eq_elem,
              List.take_succ_eq_append_getElem hpos_lt, productRun_append, productRun_cons,
              productRun_nil]
          · have hpos_last : (st t).pos + 1 = cycle.length := by omega
            have hpos_next : (st (t + 1)).pos = 0 := by
              rw [hstep_st]; dsimp only; rw [hprevC, stepPlanParity_cycle_eq]
              simp only [hlt1, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [hpos_next, List.take_zero, productRun_nil, hpair_eq, hpos_run, hb_eq_elem,
              ← productRun_nil G T (productStep _ _ _ _), ← productRun_cons, ← productRun_append,
              ← List.take_succ_eq_append_getElem hpos_lt, hpos_last, List.take_length, hcyc_ret]
    · rw [ctrlPot_eq, ctrlPot_eq]
      have hhp' : (st (t + 1)).hasPlan = true := by
        rw [hstep_st]; exact stepPlanParity_hasPlan_field _ _ _ _ _
      have hdig' : (st (t + 1)).digits = (st t).digits := by rw [hstep_st]
      have hc' : (st (t + 1)).candMask = advanceCandMask g tw cand₁ (w t).2.val := by
        rw [hstep_st]; dsimp only; rw [← hb_plan]
      rw [hdig', hhp', hhp, hc']
      simp only [↓reduceIte]
      omega
  · -- Subcase B or C (`follow = false`)
    have hfolF : follow = false := Bool.eq_false_iff.mpr hfol
    by_cases hopt : mOpt.isSome = true
    · -- Subcase B: pick `mNew` from `cand₁`, compute fresh winning lasso
      cases hmOpt_eq : mOpt with
      | none => simp [hmOpt_eq] at hopt
      | some mNew =>
        have hmNew_lt : mNew < g.k := List.mem_range.mp (List.mem_of_find?_eq_some hmOpt_eq)
        have hmNew_cand : cand₁.getD mNew false = true :=
          List.find?_some (p := fun m => cand₁.getD m false) hmOpt_eq
        have hmNew_ok :
            tw.labels.getD mNew 0 = (w t).1.val ∧
            prodIsWinningParity g tw ((st t).u * g.k + mNew) = true := by
          dsimp only [cand₁] at hmNew_cand
          rw [filterCandMask_getD false g tw (st t).u (st t).candMask (w t).1.val mNew
            hmNew_lt] at hmNew_cand
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmNew_cand
          exact ⟨hmNew_cand.1.2, hmNew_cand.2⟩
        have hidx_new : (st t).u * g.k + mNew = prodIdx g (u_t, ⟨mNew, hmNew_lt⟩) := by
          rw [prodIdx_eq, hinv.u_eq]
        have hwin_new : prodIsWinningParity g tw (prodIdx g (u_t, ⟨mNew, hmNew_lt⟩)) = true :=
          hidx_new ▸ hmNew_ok.2
        obtain ⟨stem, cycle, hstem_map, hcyc_map, _, hcyc_pos, _, hcyc_ret, hcyc_even, hcyc_max⟩ :=
          findWinningLasso_spec g hwf tw htw (u_t, ⟨mNew, hmNew_lt⟩) hwin_new
        set lasso := findWinningLasso g tw ((st t).u * g.k + mNew)
        have hstem_map' : stem.map Fin.val = lasso.1 := by simpa [lasso, hidx_new] using hstem_map
        have hcyc_map' : cycle.map Fin.val = lasso.2 := by simpa [lasso, hidx_new] using hcyc_map
        have hlab_new : (w t).1 = T.label ⟨mNew, hmNew_lt⟩ := Fin.ext (by
          rw [TransducerCode.toKTransducer_label_val]
          exact hmNew_ok.1.symm)
        have hstep_st : st (t + 1) =
            let out := stepPlanParity g lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0
            let b := out.1.1
            let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
            let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
            let m' := clampUnary g.k ((tw.trans.getD mNew []).getD b 0)
            let cand' := advanceCandMask g tw cand₁ b
            { u := u', digits := (st t).digits, candMask := cand', mCur := m',
              stem := out.1.2.1, cycle := out.1.2.2,
              inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 } := by
          rw [hst_eq, stepController_parity_replan g (st t) (w t).1.val mNew hfolF hmOpt_eq]
        have hb_plan : (w t).2.val =
            (stepPlanParity g lasso.1 lasso.2 (decide (lasso.1.length = 0)) 0).1.1 := by
          rw [hb_eq, stepController_parity_replan g (st t) (w t).1.val mNew hfolF hmOpt_eq]
        have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
          rw [hstep_st]; dsimp only; rw [← hb_plan]; exact hu_next (w t).2 rfl
        have hnext_m : (st (t + 1)).mCur = (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).val := by
          rw [hstep_st]; dsimp only; rw [← hb_plan]
          rw [← TransducerCode.toKTransducer_tr_val tw htw ⟨mNew, hmNew_lt⟩ (w t).2]
          exact clampUnary_eq (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt
        have hnext_pair :
            (G.runFrom₁ G.init (w.take (t + 1)), T.tr ⟨mNew, hmNew_lt⟩ (w t).2) =
            productStep G T (u_t, ⟨mNew, hmNew_lt⟩) (w t).2 := by
          rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
            ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hlab_new]
          rfl
        have hnext_cand_m : (st (t + 1)).candMask.getD (st (t + 1)).mCur false = true := by
          rw [hnext_m, hstep_st]; dsimp only; rw [← hb_plan]
          exact advanceCandMask_getD_true g tw htw cand₁ ⟨mNew, hmNew_lt⟩ (w t).2 hmNew_cand
        have hnext_true :
            mixedRadixRank (st (t + 1)).digits (radicesOf g) =
              mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) →
            (st (t + 1)).candMask.getD
              (Tstar.mtr Tstar.start ((w.take (t + 1)).map Prod.snd)).val false = true := by
          intro hreq
          rw [hstep_st] at hreq ⊢
          dsimp only at hreq ⊢
          rw [← hb_plan, hmStar_succ]
          have hT_eq : T = Tstar := toKTransducer_eq_of_rank_eq hinv.digits_valid htw hreq
          have htr_eq : Tstar.tr mStar_t (w t).2 = T.tr mStar_t (w t).2 := by rw [hT_eq]
          rw [htr_eq]
          exact advanceCandMask_getD_true g tw htw cand₁ mStar_t (w t).2 (hstar_cand1 hreq)
        refine ⟨⟨hnext_u, ?_, ?_, ?_, hnext_true, ?_⟩, fun h => absurd h hfol, fun _ => ?_⟩
        · rw [hstep_st]; exact hinv.digits_valid
        · rw [hstep_st]; exact advanceCandMask_length _ _ _ _
        · rw [hstep_st]; exact hinv.rank_le
        · intro _ htw'
          have hT' : (codeOfDigits g (st (t + 1)).digits).toKTransducer htw' = T :=
            toKTransducer_codeOfDigits_eq htw' htw (by rw [hstep_st])
          refine ⟨hnext_m.symm ▸ (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt, stem, cycle, u_t,
            ⟨mNew, hmNew_lt⟩, hnext_cand_m, ?_, ?_, hcyc_pos,
            by rw [hT']; exact hcyc_ret,
            by rw [hT']; exact hcyc_even,
            by rw [hT']; exact hcyc_max, ?_, ?_⟩
          · rw [hstep_st]; dsimp only; rw [stepPlanParity_stem_field]; exact hstem_map'
          · rw [hstep_st]; dsimp only; rw [stepPlanParity_cycle_field]; exact hcyc_map'
          · intro hincF
            rw [hT']
            have hstem_len : lasso.1.length = stem.length := by rw [← hstem_map']; simp
            cases hzero : decide (lasso.1.length = 0)
            · have hpos0 : 0 < stem.length := by
                have hne : lasso.1.length ≠ 0 := by simpa using hzero
                omega
              have hlt1 : 1 < lasso.1.length := by
                rw [hstep_st] at hincF; dsimp only at hincF
                rw [hzero, stepPlanParity_stem_eq] at hincF
                simp only [Bool.not_eq_false', decide_eq_true_eq] at hincF
                omega
              have hb0 : (w t).2 = stem[0]'hpos0 := by
                apply Fin.ext
                rw [hb_plan, hzero, stepPlanParity_stem_eq]
                dsimp only
                rw [← hstem_map',
                  List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos0),
                  List.getElem_map]
                exact clampUnary_eq (stem[0]'hpos0).isLt
              have hpos_next : (st (t + 1)).pos = 1 := by
                rw [hstep_st]; dsimp only; rw [hzero, stepPlanParity_stem_eq]
                simp only [Nat.zero_add, hlt1, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              have hpair_eq : (G.runFrom₁ G.init (w.take (t + 1)),
                  (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt⟩ :
                    Fin g.k)) =
                  productStep G T (u_t, ⟨mNew, hmNew_lt⟩) (w t).2 := by
                rw [← hnext_pair]
                exact Prod.ext rfl (Fin.ext hnext_m)
              rw [hpos_next, hpair_eq, hb0, List.take_one,
                List.head?_eq_some_head (List.ne_nil_of_length_pos hpos0)]
              simp [List.head_eq_getElem_zero]; rfl
            · rw [hstep_st] at hincF; dsimp only at hincF
              rw [hzero, stepPlanParity_cycle_eq] at hincF
              exact Bool.noConfusion hincF
          · intro hincT
            rw [hT']
            have hstem_len : lasso.1.length = stem.length := by rw [← hstem_map']; simp
            have hcyc_len : lasso.2.length = cycle.length := by rw [← hcyc_map']; simp
            have hpair_eq : (G.runFrom₁ G.init (w.take (t + 1)),
                (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt⟩ :
                  Fin g.k)) =
                productStep G T (u_t, ⟨mNew, hmNew_lt⟩) (w t).2 := by
              rw [← hnext_pair]
              exact Prod.ext rfl (Fin.ext hnext_m)
            cases hzero : decide (lasso.1.length = 0)
            · have hpos0 : 0 < stem.length := by
                have hne : lasso.1.length ≠ 0 := by simpa using hzero
                omega
              have hnot_lt1 : ¬(1 < lasso.1.length) := by
                rw [hstep_st] at hincT; dsimp only at hincT
                rw [hzero, stepPlanParity_stem_eq] at hincT
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hincT
                omega
              have hlen1 : stem.length = 1 := by omega
              have hstem_sing : stem = [stem[0]'hpos0] := by
                cases stem with
                | nil => simp at hlen1
                | cons b rest =>
                  simp only [List.length_cons] at hlen1
                  have hnil : rest = [] := List.length_eq_zero_iff.mp (by omega)
                  subst hnil; rfl
              have hb0 : (w t).2 = stem[0]'hpos0 := by
                apply Fin.ext
                rw [hb_plan, hzero, stepPlanParity_stem_eq]
                dsimp only
                rw [← hstem_map',
                  List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos0),
                  List.getElem_map]
                exact clampUnary_eq (stem[0]'hpos0).isLt
              have hpos_next : (st (t + 1)).pos = 0 := by
                rw [hstep_st]; dsimp only; rw [hzero, stepPlanParity_stem_eq]
                simp only [Nat.zero_add, hnot_lt1, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              rw [hpos_next, List.take_zero, productRun_nil, hpair_eq, hb0]
              conv_rhs => rw [hstem_sing]
              rfl
            · have hstem_nil : stem = [] := by
                have h0 : lasso.1.length = 0 := by simpa using hzero
                exact List.length_eq_zero_iff.mp (by omega)
              have hb0 : (w t).2 = cycle[0]'hcyc_pos := by
                apply Fin.ext
                rw [hb_plan, hzero, stepPlanParity_cycle_eq]
                dsimp only
                rw [← hcyc_map',
                  List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hcyc_pos),
                  List.getElem_map]
                exact clampUnary_eq (cycle[0]'hcyc_pos).isLt
              by_cases hlt1 : 1 < lasso.2.length
              · have hpos_next : (st (t + 1)).pos = 1 := by
                  rw [hstep_st]; dsimp only; rw [hzero, stepPlanParity_cycle_eq]
                  simp only [Nat.zero_add, hlt1, ↓reduceIte]
                refine ⟨by omega, ?_⟩
                rw [hpos_next, hpair_eq, hb0, hstem_nil, productRun_nil, List.take_one,
                  List.head?_eq_some_head (List.ne_nil_of_length_pos hcyc_pos)]
                simp [List.head_eq_getElem_zero]; rfl
              · have hlen1 : cycle.length = 1 := by omega
                have hcyc_sing : cycle = [cycle[0]'hcyc_pos] := by
                  cases cycle with
                  | nil => simp at hlen1
                  | cons b rest =>
                    simp only [List.length_cons] at hlen1
                    have hnil : rest = [] := List.length_eq_zero_iff.mp (by omega)
                    subst hnil; rfl
                have hpos_next : (st (t + 1)).pos = 0 := by
                  rw [hstep_st]; dsimp only; rw [hzero, stepPlanParity_cycle_eq]
                  simp only [Nat.zero_add, hlt1, ↓reduceIte]
                refine ⟨by omega, ?_⟩
                rw [hpos_next, List.take_zero, productRun_nil, hpair_eq, hb0]
                have hstep_ret : productStep G T (u_t, ⟨mNew, hmNew_lt⟩) (cycle[0]'hcyc_pos) =
                    (u_t, ⟨mNew, hmNew_lt⟩) := by
                  have hr := hcyc_ret
                  rw [hstem_nil, productRun_nil] at hr
                  conv_lhs at hr => rw [hcyc_sing]
                  simpa using hr
                rw [hstem_nil, productRun_nil, hstep_ret]
        · rw [ctrlPot_eq, ctrlPot_eq]
          have hhp' : (st (t + 1)).hasPlan = true := by
            rw [hstep_st]; exact stepPlanParity_hasPlan_field _ _ _ _ _
          have hdig' : (st (t + 1)).digits = (st t).digits := by rw [hstep_st]
          have hc' : (st (t + 1)).candMask = advanceCandMask g tw cand₁ (w t).2.val := by
            rw [hstep_st]; dsimp only; rw [← hb_plan]
          rw [hdig', hhp', hc']
          simp only [↓reduceIte]
          have hadv := maskCount_advance_le g tw htw cand₁ (w t).2
          cases hhpPrev : (st t).hasPlan
          · have hflt : maskCount g.k cand₁ ≤ maskCount g.k (st t).candMask :=
              maskCount_filter_le false g tw (st t).u (st t).candMask (w t).1.val
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · have hnotC : cand₁.getD (st t).mCur false = false := by
              simp only [follow, hhpPrev, Bool.true_and] at hfolF
              exact hfolF
            obtain ⟨hmCur, _, _, _, _, hwas, _⟩ := hinv.plan_ok hhpPrev htw
            have hflt : maskCount g.k cand₁ < maskCount g.k (st t).candMask :=
              maskCount_filter_lt false g tw (st t).u (st t).candMask (w t).1.val
                (m₀ := ⟨(st t).mCur, hmCur⟩) hwas hnotC
            simp only [↓reduceIte]
            omega
    · -- Subcase C: `cand₁` is empty; increment mixed-radix rank by `1`
      have hoptNone : mOpt = none := by
        cases h : mOpt with
        | none => rfl
        | some _ => simp [h] at hopt
      have hcand1_false : ∀ m < g.k, cand₁.getD m false = false := by
        intro m hm
        have hnone := List.find?_eq_none.mp hoptNone
        exact Bool.eq_false_iff.mpr fun ht => hnone m (List.mem_range.mpr hm) ht
      have hrank_lt_star :
          mixedRadixRank (st t).digits (radicesOf g) <
            mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) := by
        rcases lt_or_eq_of_le hinv.rank_le with hlt | heq
        · exact hlt
        · exfalso
          have htrue := hstar_cand1 heq
          rw [hcand1_false mStar_t.val mStar_t.isLt] at htrue
          exact Bool.noConfusion htrue
      have hstar_lt_prod :
          mixedRadixRank (digitsOfCode g (TransducerCode.ofKTransducer Tstar)) (radicesOf g) <
            (radicesOf g).prod :=
        mixedRadixRank_lt_prod
          (digitsOfCode_valid g (TransducerCode.validFor_ofKTransducer Tstar))
      obtain ⟨hinc_valid, hinc_rank⟩ := incMixedRadix_spec hinv.digits_valid (by omega)
      have hstep_st : st (t + 1) =
          let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
          let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD 0 0)
          { u := u', digits := incMixedRadix (st t).digits (radicesOf g),
            candMask := List.replicate g.k true, mCur := 0,
            stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false } := by
        rw [hst_eq, stepController_parity_advance g (st t) (w t).1.val hfolF hoptNone]
      have hb0 : (w t).2.val = 0 := by
        rw [hb_eq, stepController_parity_advance g (st t) (w t).1.val hfolF hoptNone]
      have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
        rw [hstep_st]; dsimp only
        have hu' := hu_next (w t).2 rfl
        rw [hb0] at hu'
        exact hu'
      refine ⟨⟨hnext_u, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h hfol, fun _ => ?_⟩
      · rw [hstep_st]; exact hinc_valid
      · rw [hstep_st]; simp
      · rw [hstep_st]; dsimp only; rw [hinc_rank]; omega
      · intro _
        rw [hstep_st]; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
      · intro hhp' _; rw [hstep_st] at hhp'; simp at hhp'
      · rw [ctrlPot_eq, ctrlPot_eq]
        rw [hstep_st]; dsimp only
        rw [hinc_rank]
        have htc_eq : (radicesOf g).prod = transducerCount g := radicesOf_prod g
        have hm' := maskCount_le g.k (List.replicate g.k true)
        have hsub :
            transducerCount g - 1 - mixedRadixRank (st t).digits (radicesOf g) =
              (transducerCount g - 1 - (mixedRadixRank (st t).digits (radicesOf g) + 1)) + 1 := by
          omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Theorem 3 (`thm:rep_pspace`, `main.tex:619-641`) for parity games**: on any well-formed
`k`-transducer live parity game `g`, `adaptiveParityStrategy g hwf` wins against every
`k`-transducer `T`. -/
theorem theorem3_liveParity_winning (g : FinGameInstance) (hwf : g.WellFormed)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveParity g.k)
    (T : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) :
    (g.toParityGame hwf).ParityWins
      ((g.toParityGame hwf).play (outcome T.toStrategy (adaptiveParityStrategy g hwf))) := by
  have hk : 0 < g.k := Fin.pos T.start
  set G := g.toParityGame hwf
  set w := outcome T.toStrategy (adaptiveParityStrategy g hwf)
  let st : ℕ → ControllerState :=
    fun n => runController false g ((w.take n).map fun p => (p.1.val, p.2.val))
  let followAt : ℕ → Bool := fun n =>
    let tw := codeOfDigits g (st n).digits
    let cand₁ := filterCandMask false g tw (st n).u (st n).candMask (w n).1.val
    (st n).hasPlan && cand₁.getD (st n).mCur false
  have hinv_all : ∀ n, ParityCtrlInv g hwf T w n (st n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, zeroDigits_valid g hwf hk,
        by
          change (runController false g []).candMask.length = g.k
          rw [runController_nil, initController_candMask_length],
        by
          rw [show (st 0).digits = zeroDigits g from rfl, mixedRadixRank_zeroDigits]
          exact Nat.zero_le _,
        fun _ => by
          change (List.replicate g.k true).getD _ false = true
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate],
        fun h _ => by
          have hf : (st 0).hasPlan = false := initController_hasPlan g
          rw [hf] at h
          exact Bool.noConfusion h⟩
      change clampUnary g.numV₁ g.init = G.init.val
      rw [FinGameInstance.toParityGame_init_val]
      exact clampUnary_eq hwf.init_lt
    | succ n ih =>
      exact (parityCtrlInv_step g hwf hlive T n ih).1
  have hpot_step : ∀ n,
      (followAt n = true → ctrlPot g (st (n + 1)) ≤ ctrlPot g (st n)) ∧
      (followAt n = false → ctrlPot g (st (n + 1)) < ctrlPot g (st n)) :=
    fun n => (parityCtrlInv_step g hwf hlive T n (hinv_all n)).2
  -- Because `ctrlPot` decreases strictly on every `followAt n = false`, there is a last such round.
  have heventually_follow : ∃ N₀ : ℕ, ∀ n ≥ N₀, followAt n = true := by
    by_contra hinf
    push Not at hinf
    have hdrop : ∀ m : ℕ, ∃ n : ℕ, ctrlPot g (st n) + m ≤ ctrlPot g (st 0) := by
      intro m
      induction m with
      | zero => exact ⟨0, le_rfl⟩
      | succ m ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨n', hn'_ge, hne⟩ := hinf n
        have hmono : ∀ a b, a ≤ b → ctrlPot g (st b) ≤ ctrlPot g (st a) := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
            rw [← Nat.add_assoc]
            have hstep := hpot_step (a + d)
            cases hf : followAt (a + d)
            · exact (hstep.2 hf).le.trans ihd
            · exact (hstep.1 hf).trans ihd
        have hfF : followAt n' = false := Bool.eq_false_iff.mpr hne
        have hlt := (hpot_step n').2 hfF
        have hle := hmono n n' hn'_ge
        exact ⟨n' + 1, by omega⟩
    obtain ⟨n, hn⟩ := hdrop (ctrlPot g (st 0) + 1)
    omega
  obtain ⟨N₀, hN₀⟩ := heventually_follow
  -- From `N₀` onward, `followAt` stays `true`, so `(digits, stem, cycle)` stays frozen and
  -- execution enters and repeats the even-colored winning cycle indefinitely.
  have hhp_N₀ : (st N₀).hasPlan = true := (Bool.and_eq_true _ _).mp (hN₀ N₀ le_rfl) |>.1
  set tw₀ := codeOfDigits g (st N₀).digits
  have htw₀ : tw₀.ValidFor g.numSigma g.numGamma g.k :=
    codeOfDigits_validFor g hk (hinv_all N₀).digits_valid
  obtain ⟨hmCur₀, stem, cycle, u₀, m₀, _, hstem_map, hcyc_map, hcyc_pos,
    hcyc_ret, hcyc_even, hcyc_max, hnotInC₀, hinC₀⟩ := (hinv_all N₀).plan_ok hhp_N₀ htw₀
  set T₀ := tw₀.toKTransducer htw₀
  set z := productRun G T₀ (u₀, m₀) stem
  set cMax := productStepColor G T₀ z
  have hfrozen : ∀ d : ℕ,
      (st (N₀ + d)).digits = (st N₀).digits ∧
      (st (N₀ + d)).stem = (st N₀).stem ∧
      (st (N₀ + d)).cycle = (st N₀).cycle ∧
      (st (N₀ + d)).hasPlan = true := by
    intro d
    induction d with
    | zero => exact ⟨rfl, rfl, rfl, hhp_N₀⟩
    | succ d ih =>
      have hf := hN₀ (N₀ + d) (Nat.le_add_right N₀ d)
      have hst_succ : st (N₀ + d + 1) =
          (stepController false g (st (N₀ + d)) (w (N₀ + d)).1.val).1 :=
        (outcomePrefix_runController_parity_step g hwf T (N₀ + d)).1
      have hdig : (st (N₀ + d + 1)).digits = (st (N₀ + d)).digits := by
        rw [hst_succ, stepController_parity_follow g (st (N₀ + d)) (w (N₀ + d)).1.val hf]
      have hst_sc : (st (N₀ + d + 1)).stem = (st (N₀ + d)).stem ∧
          (st (N₀ + d + 1)).cycle = (st (N₀ + d)).cycle ∧
          (st (N₀ + d + 1)).hasPlan = true := by
        rw [hst_succ, stepController_parity_follow g (st (N₀ + d)) (w (N₀ + d)).1.val hf]
        exact ⟨stepPlanParity_stem_field _ _ _ _ _, stepPlanParity_cycle_field _ _ _ _ _,
          stepPlanParity_hasPlan_field _ _ _ _ _⟩
      rw [← Nat.add_assoc]
      exact ⟨hdig.trans ih.1, hst_sc.1.trans ih.2.1, hst_sc.2.1.trans ih.2.2.1, hst_sc.2.2⟩
  -- Once inside `cycle`, `(st n).inCycle` stays `true` forever and `pos` cycles mod `cycle.length`.
  have hstep_inC : ∀ d : ℕ, (st (N₀ + d)).inCycle = true →
      (st (N₀ + d + 1)).inCycle = true ∧
      (st (N₀ + d + 1)).pos =
        if (st (N₀ + d)).pos + 1 < cycle.length then (st (N₀ + d)).pos + 1 else 0 := by
    intro d hin
    have hf := hN₀ (N₀ + d) (Nat.le_add_right N₀ d)
    have hst_succ : st (N₀ + d + 1) = (stepController false g (st (N₀ + d)) (w (N₀ + d)).1.val).1 :=
      (outcomePrefix_runController_parity_step g hwf T (N₀ + d)).1
    have hclen : (st (N₀ + d)).cycle.length = cycle.length := by
      rw [(hfrozen d).2.2.1, ← hcyc_map]; simp
    rw [hst_succ, stepController_parity_follow g (st (N₀ + d)) (w (N₀ + d)).1.val hf]
    dsimp only
    rw [hin, stepPlanParity_cycle_eq, hclen]
    exact ⟨rfl, rfl⟩
  have hreach_inC : ∃ N₁ ≥ N₀, (st N₁).inCycle = true := by
    cases hin0 : (st N₀).inCycle
    · have hloop : ∀ k : ℕ, (∀ j < k, (st (N₀ + j)).inCycle = false) →
          (st (N₀ + k)).inCycle = true ∨ (st (N₀ + k)).pos = (st N₀).pos + k := by
        intro k
        induction k with
        | zero => intro _; right; simp
        | succ k ih =>
          intro hall
          have hprev := hall k (Nat.lt_succ_self k)
          have hpos_prev : (st (N₀ + k)).pos = (st N₀).pos + k := by
            rcases ih (fun j hj => hall j (by omega)) with hT | hp
            · rw [hprev] at hT; exact Bool.noConfusion hT
            · exact hp
          have hf := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
          have hst_succ : st (N₀ + k + 1) =
              (stepController false g (st (N₀ + k)) (w (N₀ + k)).1.val).1 :=
            (outcomePrefix_runController_parity_step g hwf T (N₀ + k)).1
          rw [← Nat.add_assoc, hst_succ,
            stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
          dsimp only
          rw [hprev, stepPlanParity_stem_eq]
          by_cases hlt : (st (N₀ + k)).pos + 1 < (st (N₀ + k)).stem.length
          · right; simp only [hlt, ↓reduceIte]; omega
          · left; simp only [hlt, decide_false, Bool.not_false]
      by_contra hno
      push Not at hno
      have hallF : ∀ j, (st (N₀ + j)).inCycle = false := fun j =>
        Bool.eq_false_iff.mpr (hno (N₀ + j) (Nat.le_add_right N₀ j))
      have hbig := hloop (stem.length + 1) (fun j _ => hallF j)
      rcases hbig with hT | hpos_big
      · rw [hallF (stem.length + 1)] at hT; exact Bool.noConfusion hT
      · have hplan := (hinv_all (N₀ + (stem.length + 1))).plan_ok (hfrozen _).2.2.2
          (codeOfDigits_validFor g hk (hinv_all _).digits_valid)
        obtain ⟨_, stem', _, _, _, _, hsm', _, _, _, _, _, hnotC', _⟩ := hplan
        have hpos_lt := (hnotC' (hallF (stem.length + 1))).1
        have hlen_eq : stem'.length = stem.length := by
          have := congrArg List.length hsm'
          rw [(hfrozen (stem.length + 1)).2.1, ← hstem_map] at this
          simpa using this
        omega
    · exact ⟨N₀, le_rfl, hin0⟩
  obtain ⟨N₁, hN₁_ge, hN₁_inC⟩ := hreach_inC
  have hstay_inC : ∀ d : ℕ, (st (N₁ + d)).inCycle = true := by
    intro d
    induction d with
    | zero => simpa using hN₁_inC
    | succ d ih =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN₁_ge
      rw [show N₀ + e + (d + 1) = N₀ + (e + d) + 1 by omega]
      exact (hstep_inC (e + d) (by simpa [Nat.add_assoc] using ih)).1
  have hmod_succ : ∀ x m : ℕ, (x + 1) % m = (x % m + 1) % m := fun x m => by
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod]
  have hpos_mod : ∀ d : ℕ, (st (N₁ + d)).pos = ((st N₁).pos + d) % cycle.length := by
    intro d
    induction d with
    | zero =>
      have hplan := (hinv_all N₁).plan_ok ((Bool.and_eq_true _ _).mp (hN₀ N₁ hN₁_ge)).1
        (codeOfDigits_validFor g hk (hinv_all N₁).digits_valid)
      obtain ⟨_, _, cyc', _, _, _, _, hcm', _, _, _, _, _, hinC'⟩ := hplan
      have hlt := (hinC' hN₁_inC).1
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN₁_ge
      have hlen_eq : cyc'.length = cycle.length := by
        have := congrArg List.length hcm'
        rw [he, (hfrozen e).2.2.1, ← hcyc_map] at this
        simpa using this
      simp [Nat.mod_eq_of_lt (hlen_eq ▸ hlt)]
    | succ d ih =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN₁_ge
      have hst_in := hstep_inC (e + d) (by simpa [Nat.add_assoc] using hstay_inC d)
      rw [show N₀ + e + (d + 1) = N₀ + (e + d) + 1 by omega, hst_in.2]
      have ih' : (st (N₀ + (e + d))).pos = ((st (N₀ + e)).pos + d) % cycle.length := by
        simpa [Nat.add_assoc] using ih
      rw [ih']
      have hmod_lt : ((st (N₀ + e)).pos + d) % cycle.length < cycle.length :=
        Nat.mod_lt _ hcyc_pos
      rw [show (st (N₀ + e)).pos + (d + 1) = ((st (N₀ + e)).pos + d) + 1 by omega, hmod_succ]
      by_cases hlt : ((st (N₀ + e)).pos + d) % cycle.length + 1 < cycle.length
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · have heq_len : ((st (N₀ + e)).pos + d) % cycle.length + 1 = cycle.length := by omega
        simp only [heq_len, lt_irrefl, ↓reduceIte, Nat.mod_self]
  -- Track the product vertex `(u_n, mCur_n)` along the frozen lasso `(stem, cycle)` from `N₀`.
  have htrack : ∀ k : ℕ,
      ∃ hm : (st (N₀ + k)).mCur < g.k,
        ((st (N₀ + k)).inCycle = false →
          (st (N₀ + k)).pos < stem.length ∧
          (G.runFrom₁ G.init (w.take (N₀ + k)), ⟨(st (N₀ + k)).mCur, hm⟩) =
            productRun G T₀ (u₀, m₀) (stem.take (st (N₀ + k)).pos)) ∧
        ((st (N₀ + k)).inCycle = true →
          (st (N₀ + k)).pos < cycle.length ∧
          (G.runFrom₁ G.init (w.take (N₀ + k)), ⟨(st (N₀ + k)).mCur, hm⟩) =
            productRun G T₀ z (cycle.take (st (N₀ + k)).pos)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hmCur₀, hnotInC₀, hinC₀⟩
    | succ k ih =>
      obtain ⟨hm_k, hnc_k, hic_k⟩ := ih
      have hf := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      have hst_succ : st (N₀ + k + 1) =
          (stepController false g (st (N₀ + k)) (w (N₀ + k)).1.val).1 :=
        (outcomePrefix_runController_parity_step g hwf T (N₀ + k)).1
      have hb_eq : (w (N₀ + k)).2.val =
          (stepController false g (st (N₀ + k)) (w (N₀ + k)).1.val).2 :=
        (outcomePrefix_runController_parity_step g hwf T (N₀ + k)).2
      have hdig_n : (st (N₀ + k)).digits = (st N₀).digits := (hfrozen k).1
      have hstem_n : (st (N₀ + k)).stem = (st N₀).stem := (hfrozen k).2.1
      have hcyc_n : (st (N₀ + k)).cycle = (st N₀).cycle := (hfrozen k).2.2.1
      have htw_n : codeOfDigits g (st (N₀ + k)).digits = tw₀ := by rw [hdig_n]
      have hcm_n : (filterCandMask false g tw₀ (st (N₀ + k)).u (st (N₀ + k)).candMask
          (w (N₀ + k)).1.val).getD (st (N₀ + k)).mCur false = true := by
        have := (Bool.and_eq_true _ _).mp hf |>.2
        simpa [followAt, htw_n] using this
      have hlab_n : (w (N₀ + k)).1 = T₀.label ⟨(st (N₀ + k)).mCur, hm_k⟩ := by
        rw [filterCandMask_getD false g tw₀ (st (N₀ + k)).u (st (N₀ + k)).candMask
          (w (N₀ + k)).1.val (st (N₀ + k)).mCur hm_k] at hcm_n
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm_n
        exact Fin.ext (by rw [TransducerCode.toKTransducer_label_val]; exact hcm_n.1.2.symm)
      have hb_plan : (w (N₀ + k)).2.val =
          (stepPlanParity g (st (N₀ + k)).stem (st (N₀ + k)).cycle
            (st (N₀ + k)).inCycle (st (N₀ + k)).pos).1.1 := by
        rw [hb_eq, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
      have hnext_m : (st (N₀ + k + 1)).mCur =
          (T₀.tr ⟨(st (N₀ + k)).mCur, hm_k⟩ (w (N₀ + k)).2).val := by
        rw [hst_succ, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
        dsimp only
        rw [htw_n, ← hb_plan, ← TransducerCode.toKTransducer_tr_val tw₀ htw₀
          ⟨(st (N₀ + k)).mCur, hm_k⟩ (w (N₀ + k)).2]
        exact clampUnary_eq (T₀.tr ⟨(st (N₀ + k)).mCur, hm_k⟩ (w (N₀ + k)).2).isLt
      have hpair_step :
          (G.runFrom₁ G.init (w.take (N₀ + k + 1)),
            (⟨(st (N₀ + k + 1)).mCur,
              hnext_m.symm ▸ (T₀.tr ⟨(st (N₀ + k)).mCur, hm_k⟩ (w (N₀ + k)).2).isLt⟩ : Fin g.k)) =
          productStep G T₀ (G.runFrom₁ G.init (w.take (N₀ + k)),
            ⟨(st (N₀ + k)).mCur, hm_k⟩) (w (N₀ + k)).2 := by
        apply Prod.ext
        · rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
            ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hlab_n]; rfl
        · exact Fin.ext hnext_m
      rw [← Nat.add_assoc]
      refine ⟨hnext_m.symm ▸ (T₀.tr ⟨(st (N₀ + k)).mCur, hm_k⟩ (w (N₀ + k)).2).isLt, ?_, ?_⟩
      · intro hincF
        cases hprevC : (st (N₀ + k)).inCycle
        · obtain ⟨hpos_lt, hpos_run⟩ := hnc_k hprevC
          have hslen : (st (N₀ + k)).stem.length = stem.length := by rw [hstem_n, ← hstem_map]; simp
          have hlt1 : (st (N₀ + k)).pos + 1 < (st (N₀ + k)).stem.length := by
            rw [hst_succ,
              stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf] at hincF
            dsimp only at hincF
            rw [hprevC, stepPlanParity_stem_eq] at hincF
            simpa only [Bool.not_eq_false', decide_eq_true_eq] using hincF
          have hpos_next : (st (N₀ + k + 1)).pos = (st (N₀ + k)).pos + 1 := by
            rw [hst_succ, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
            dsimp only; rw [hprevC, stepPlanParity_stem_eq]
            simp only [hlt1, ↓reduceIte]
          have hb_elem : (w (N₀ + k)).2 = stem[(st (N₀ + k)).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_stem_eq]
            dsimp only
            rw [hstem_n, ← hstem_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (stem[(st (N₀ + k)).pos]'hpos_lt).isLt
          refine ⟨by omega, ?_⟩
          rw [hpair_step, hpos_run, hb_elem, hpos_next, List.take_succ_eq_append_getElem hpos_lt,
            productRun_append, productRun_cons, productRun_nil]
        · rw [hst_succ,
            stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf] at hincF
          dsimp only at hincF
          rw [hprevC, stepPlanParity_cycle_eq] at hincF
          exact Bool.noConfusion hincF
      · intro hincT
        cases hprevC : (st (N₀ + k)).inCycle
        · obtain ⟨hpos_lt, hpos_run⟩ := hnc_k hprevC
          have hslen : (st (N₀ + k)).stem.length = stem.length := by rw [hstem_n, ← hstem_map]; simp
          have hnot_lt1 : ¬((st (N₀ + k)).pos + 1 < (st (N₀ + k)).stem.length) := by
            rw [hst_succ,
              stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf] at hincT
            dsimp only at hincT
            rw [hprevC, stepPlanParity_stem_eq] at hincT
            simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hincT
          have hpos_last : (st (N₀ + k)).pos + 1 = stem.length := by omega
          have hpos_next : (st (N₀ + k + 1)).pos = 0 := by
            rw [hst_succ, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
            dsimp only; rw [hprevC, stepPlanParity_stem_eq]
            simp only [hnot_lt1, ↓reduceIte]
          have hb_elem : (w (N₀ + k)).2 = stem[(st (N₀ + k)).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_stem_eq]
            dsimp only
            rw [hstem_n, ← hstem_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (stem[(st (N₀ + k)).pos]'hpos_lt).isLt
          refine ⟨by omega, ?_⟩
          rw [hpos_next, List.take_zero, productRun_nil, hpair_step, hpos_run, hb_elem,
            ← productRun_nil G T₀ (productStep _ _ _ _), ← productRun_cons, ← productRun_append,
            ← List.take_succ_eq_append_getElem hpos_lt, hpos_last, List.take_length]
        · obtain ⟨hpos_lt, hpos_run⟩ := hic_k hprevC
          have hclen : (st (N₀ + k)).cycle.length = cycle.length := by rw [hcyc_n, ← hcyc_map]; simp
          have hb_elem : (w (N₀ + k)).2 = cycle[(st (N₀ + k)).pos]'hpos_lt := by
            apply Fin.ext
            rw [hb_plan, hprevC, stepPlanParity_cycle_eq]
            dsimp only
            rw [hcyc_n, ← hcyc_map,
              List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
              List.getElem_map]
            exact clampUnary_eq (cycle[(st (N₀ + k)).pos]'hpos_lt).isLt
          by_cases hlt1 : (st (N₀ + k)).pos + 1 < (st (N₀ + k)).cycle.length
          · have hpos_next : (st (N₀ + k + 1)).pos = (st (N₀ + k)).pos + 1 := by
              rw [hst_succ, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
              dsimp only; rw [hprevC, stepPlanParity_cycle_eq]
              simp only [hlt1, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [hpos_next, hpair_step, hpos_run, hb_elem,
              List.take_succ_eq_append_getElem hpos_lt, productRun_append, productRun_cons,
              productRun_nil]
          · have hpos_last : (st (N₀ + k)).pos + 1 = cycle.length := by omega
            have hpos_next : (st (N₀ + k + 1)).pos = 0 := by
              rw [hst_succ, stepController_parity_follow g (st (N₀ + k)) (w (N₀ + k)).1.val hf]
              dsimp only; rw [hprevC, stepPlanParity_cycle_eq]
              simp only [hlt1, ↓reduceIte]
            refine ⟨by omega, ?_⟩
            rw [hpos_next, List.take_zero, productRun_nil, hpair_step, hpos_run, hb_elem,
              ← productRun_nil G T₀ (productStep _ _ _ _), ← productRun_cons, ← productRun_append,
              ← List.take_succ_eq_append_getElem hpos_lt, hpos_last, List.take_length, hcyc_ret]
  have hcol_at : ∀ d : ℕ,
      G.stepColorSeq G.init w (N₁ + d) =
        productStepColor G T₀ (productRun G T₀ z (cycle.take (st (N₁ + d)).pos)) ∧
      (st (N₁ + d)).pos < cycle.length := by
    intro d
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hN₁_ge
    have htr := htrack (e + d)
    have hidx_eq : N₀ + (e + d) = N₁ + d := by omega
    rw [hidx_eq] at htr
    obtain ⟨hm_d, _, hic_d⟩ := htr
    obtain ⟨hpos_lt, hpos_run⟩ := hic_d (hstay_inC d)
    have hf := hN₀ (N₁ + d) (by omega)
    have hdig_d : (st (N₁ + d)).digits = (st N₀).digits := by
      have := (hfrozen (e + d)).1; rwa [hidx_eq] at this
    have htw_d : codeOfDigits g (st (N₁ + d)).digits = tw₀ := by rw [hdig_d]
    have hcm_d : (filterCandMask false g tw₀ (st (N₁ + d)).u (st (N₁ + d)).candMask
        (w (N₁ + d)).1.val).getD (st (N₁ + d)).mCur false = true := by
      have := (Bool.and_eq_true _ _).mp hf |>.2
      simpa [followAt, htw_d] using this
    have hlab_d : (w (N₁ + d)).1 = T₀.label ⟨(st (N₁ + d)).mCur, hm_d⟩ := by
      rw [filterCandMask_getD false g tw₀ (st (N₁ + d)).u (st (N₁ + d)).candMask
        (w (N₁ + d)).1.val (st (N₁ + d)).mCur hm_d] at hcm_d
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm_d
      exact Fin.ext (by rw [TransducerCode.toKTransducer_label_val]; exact hcm_d.1.2.symm)
    refine ⟨?_, hpos_lt⟩
    rw [ParityGame.stepColorSeq_apply, hlab_d]
    change productStepColor G T₀ (G.runFrom₁ G.init (w.take (N₁ + d)), ⟨(st (N₁ + d)).mCur, hm_d⟩) =
      _
    rw [hpos_run]
  rw [ParityGame.play_eq_playFrom, ParityGame.parityWins_playFrom_iff_stepColor]
  refine ⟨cMax, hcyc_even, ?_, ?_⟩
  · rw [mem_infOcc_iff, Filter.frequently_atTop]
    intro M
    let q := M + N₁ + (st N₁).pos + 1
    let d := q * cycle.length - (st N₁).pos
    have hd_add : (st N₁).pos + d = q * cycle.length := by
      have hmul : (st N₁).pos ≤ q * cycle.length :=
        le_trans (by omega) (Nat.le_mul_of_pos_right q hcyc_pos)
      omega
    have hpos0 : (st (N₁ + d)).pos = 0 := by
      rw [hpos_mod d, hd_add, Nat.mul_mod_left]
    refine ⟨N₁ + d, ?_, ?_⟩
    · have hmul : q * 1 ≤ q * cycle.length := Nat.mul_le_mul_left q hcyc_pos
      omega
    · rw [(hcol_at d).1, hpos0, List.take_zero, productRun_nil]
  · intro c' hc'
    obtain ⟨n, hn_ge, hn_eq⟩ := Filter.frequently_atTop.mp hc' N₁
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn_ge
    change G.stepColorSeq G.init w (N₁ + d) = c' at hn_eq
    rw [← hn_eq, (hcol_at d).1]
    exact hcyc_max (st (N₁ + d)).pos (hcol_at d).2

/-- **Theorem 3 (`thm:rep_pspace`)**: every `k`-transducer live parity game is winning for `P₂`
against all `k`-transducers. -/
theorem theorem3_liveParity_p2Wins (g : FinGameInstance) (hwf : g.WellFormed)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveParity g.k) :
    (g.toParityGame hwf).P2WinsAgainstKParity g.k :=
  (ParityGame.p2WinsAgainstKParity_iff _ _).mpr
    ⟨adaptiveParityStrategy g hwf, fun T => theorem3_liveParity_winning g hwf hlive T⟩

/-- **Theorem 3 (`thm:rep_pspace`) for Büchi games**: `adaptiveParityStrategy g hwf` wins against
every `k`-transducer `T`. -/
theorem theorem3_liveBuchi_winning (g : FinGameInstance) (hwf : g.WellFormed)
    (hB : (g.toParityGame hwf).IsBuchiGame)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveBuchi g.k)
    (T : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) :
    (g.toParityGame hwf).BuchiWins
      ((g.toParityGame hwf).play (outcome T.toStrategy (adaptiveParityStrategy g hwf))) :=
  ((g.toParityGame hwf).parityWins_iff_buchiWins_of_isBuchi hB _).mp
    (theorem3_liveParity_winning g hwf
      (((g.toParityGame hwf).isKTransducerLiveParity_iff_buchi hB g.k).mpr hlive) T)

/-- **Theorem 3 (`thm:rep_pspace`) for Büchi games**: every `k`-transducer live Büchi game is
winning for `P₂`. -/
theorem theorem3_liveBuchi_p2Wins (g : FinGameInstance) (hwf : g.WellFormed)
    (hB : (g.toParityGame hwf).IsBuchiGame)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveBuchi g.k) :
    (g.toParityGame hwf).P2WinsAgainstKBuchi g.k :=
  (ParityGame.p2WinsAgainstKBuchi_iff _ _).mpr
    ⟨adaptiveParityStrategy g hwf, fun T => theorem3_liveBuchi_winning g hwf hB hlive T⟩


end Papers.arxiv_2109_08316
