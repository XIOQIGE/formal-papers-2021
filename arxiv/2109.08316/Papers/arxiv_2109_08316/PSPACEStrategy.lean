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
public import Papers.arxiv_2109_08316.PSPACEParityWin
import Mathlib.Data.List.GetD

/-!
# Theorem 3: Reachability Exponential Step Bound and Intended-Domain Witness

This module completes the proof of Theorem 3 (`thm:rep_pspace`, `main.tex:619-641`) of Dhananjay
Raju, Rüdiger Ehlers, and Ufuk Topcu, *Adapting to the Behavior of Environments with Bounded
Memory* (`arXiv:2109.08316`):

1. On every well-formed Büchi-colored `k`-transducer live reachability game `G`,
   `adaptiveReachStrategy` reaches a color-`2` target vertex against every `k`-transducer `T` in at
   most `2 * (transducerCount g * (2 * g.k + 2) * (g.numV₁ * g.k + 1)) + 1` play positions
   (`Poly(n) · EXP(k)` steps).
2. `matchAdaptGame` and `witness_theorem3_live_game` provide a concrete non-degenerate `2`-vertex,
   `2`-action, `k = 2` witness jointly inhabiting all hypotheses of Theorem 3.

## Main definitions

* `Papers.arxiv_2109_08316.matchAdaptGame`: non-degenerate `2`-transducer live game witness.

## Main results

* `Papers.arxiv_2109_08316.theorem3_liveReach_winning_expSteps`: explicit `Poly(n) · EXP(k)`
  step bound for reaching color `2` in `k`-transducer live reachability games.
* `Papers.arxiv_2109_08316.theorem3_liveReach_p2Wins`: every `k`-transducer live reachability
  game is winning for `P₂` against all `k`-transducers.
* `Papers.arxiv_2109_08316.witness_theorem3_live_game`: non-degenerate intended-domain witness.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.ωSequence

/-! ### Reachability Winning & Exponential Step Bound (Theorem 3, Part B) -/

/-- Full invariant for reachability mode before the first color-`2` visit. -/
private structure ReachCtrlInv (g : FinGameInstance) (hwf : g.WellFormed)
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
    ∃ (hmCur : st.mCur < g.k) (stem : List (Fin g.numGamma)) (u₀ : Fin g.numV₁) (m₀ : Fin g.k),
      st.candMask.getD st.mCur false = true ∧
      stem.map Fin.val = st.stem ∧
      stem.length ≤ g.numV₁ * g.k ∧
      st.pos ≤ stem.length ∧
      let G := g.toParityGame hwf
      let T := (codeOfDigits g st.digits).toKTransducer htw
      productStepColor G T (productRun G T (u₀, m₀) stem) = 2 ∧
      (G.runFrom₁ G.init (w.take t), ⟨st.mCur, hmCur⟩) =
        productRun G T (u₀, m₀) (stem.take st.pos)

/-- Combined lexicographic potential for reachability mode: strictly decreases on every round that
does not hit color `2`. -/
private def reachPot (g : FinGameInstance) (st : ControllerState) : ℕ :=
  ctrlPot g st * (g.numV₁ * g.k + 1) + (if st.hasPlan then st.stem.length - st.pos else 0)

private theorem reachCtrlInv_step (g : FinGameInstance) (hwf : g.WellFormed)
    (hB : (g.toParityGame hwf).IsBuchiGame)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveReach g.k)
    (Tstar : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) (t : ℕ) :
    let w := outcome Tstar.toStrategy (adaptiveReachStrategy g hwf)
    let st := fun n => runController true g ((w.take n).map fun p => (p.1.val, p.2.val))
    (∀ i ≤ t, (g.toParityGame hwf).stepColorSeq (g.toParityGame hwf).init w i ≠ 2) →
    ReachCtrlInv g hwf Tstar w t (st t) →
    ReachCtrlInv g hwf Tstar w (t + 1) (st (t + 1)) ∧
      reachPot g (st (t + 1)) < reachPot g (st t) := by
  intro w st hno2 hinv
  have hk : 0 < g.k := Fin.pos Tstar.start
  have : Nonempty (Fin g.numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
  set G := g.toParityGame hwf
  have hst_eq : st (t + 1) = (stepController true g (st t) (w t).1.val).1 :=
    (outcomePrefix_runController_reach_step g hwf Tstar t).1
  have hb_eq : (w t).2.val = (stepController true g (st t) (w t).1.val).2 :=
    (outcomePrefix_runController_reach_step g hwf Tstar t).2
  have hwt_agree : (w t).1 = Tstar.label (Tstar.mtr Tstar.start ((w.take t).map Prod.snd)) :=
    (FiniteTransducer.agreesInf_iff _ _).mp
      (Tstar.agreesInf_outcome (adaptiveReachStrategy g hwf)) t
  let u_t : Fin g.numV₁ := G.runFrom₁ G.init (w.take t)
  let mStar_t : Fin g.k := Tstar.mtr Tstar.start ((w.take t).map Prod.snd)
  let tw := codeOfDigits g (st t).digits
  have htw : tw.ValidFor g.numSigma g.numGamma g.k := codeOfDigits_validFor g hk hinv.digits_valid
  let T := tw.toKTransducer htw
  let cand₁ := filterCandMask true g tw (st t).u (st t).candMask (w t).1.val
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
    have hunseen : ProductReachableUnseen G Tstar (u_t, mStar_t) := by
      rw [productReachableUnseen_iff]
      refine ⟨(w.take t).map Prod.snd, ?_, ?_⟩
      · rw [productRun_eq_pair]
        have hag : Tstar.AgreesFin (w.take t) :=
          Tstar.agreesFin_of_agreesInf_take (Tstar.agreesInf_outcome (adaptiveReachStrategy g hwf))
            t
        have hpw := productWordFin_eq_of_agreesFin Tstar hag
        exact Prod.ext (congrArg (G.runFrom₁ G.init) hpw.symm) rfl
      · intro i hi
        simp only [List.length_map, ωSequence.length_take] at hi
        have htake_i : ((w.take t).map Prod.snd).take i = (w.take i).map Prod.snd := by
          rw [← List.map_take, ωSequence.take_take, Nat.min_eq_right hi.le]
        rw [htake_i, productRun_eq_pair]
        have hag_i : Tstar.AgreesFin (w.take i) :=
          Tstar.agreesFin_of_agreesInf_take (Tstar.agreesInf_outcome (adaptiveReachStrategy g hwf))
            i
        have hpw_i := productWordFin_eq_of_agreesFin Tstar hag_i
        have hwi_agree : (w i).1 = Tstar.label (Tstar.mtr Tstar.start ((w.take i).map Prod.snd)) :=
          (FiniteTransducer.agreesInf_iff _ _).mp
            (Tstar.agreesInf_outcome (adaptiveReachStrategy g hwf)) i
        have hcol_eq : productStepColor G Tstar
            (G.runFrom₁ G.init (productWordFin Tstar Tstar.start ((w.take i).map Prod.snd)),
              Tstar.mtr Tstar.start ((w.take i).map Prod.snd)) = G.stepColorSeq G.init w i := by
          rw [productStepColor_eq, ParityGame.stepColorSeq_apply, ← hpw_i, ← hwi_agree]
        rw [hcol_eq]
        exact hno2 i (by omega)
    have hcan : ProductCanReachTwo G Tstar (u_t, mStar_t) :=
      (isKTransducerLiveReach_iff_forall_canReachTwo G hB g.k).mp hlive Tstar (u_t, mStar_t)
        hunseen
    have hcanB : prodCanReachTwo g tw ((st t).u * g.k + mStar_t.val) = true := by
      have hidx : (st t).u * g.k + mStar_t.val = prodIdx g (u_t, mStar_t) := by
        rw [prodIdx_eq, hinv.u_eq]
      rw [hidx, prodCanReachTwo_eq_true_iff g hwf tw htw (u_t, mStar_t)]
      change ProductCanReachTwo G T (u_t, mStar_t)
      rw [hT_eq]
      exact hcan
    have hlab : tw.labels.getD mStar_t.val 0 = (w t).1.val := by
      rw [← TransducerCode.toKTransducer_label_val tw htw mStar_t]
      change (T.label mStar_t).val = (w t).1.val
      rw [hT_eq, hwt_agree]
    dsimp only [cand₁]
    rw [filterCandMask_getD true g tw (st t).u (st t).candMask (w t).1.val mStar_t.val
      mStar_t.isLt]
    have hm_in' : (st t).candMask.getD mStar_t.val false = true := hm_in
    simp only [hm_in', hlab, hcanB, decide_true, ↓reduceIte, Bool.and_self]
  have hmStar_succ : Tstar.mtr Tstar.start ((w.take (t + 1)).map Prod.snd) =
      Tstar.tr mStar_t (w t).2 := by
    rw [ωSequence.take_succ', List.map_append, List.map_singleton, Cslib.FLTS.mtr_concat_eq]
  by_cases hfol : follow = true
  · -- Subcase A: follow reachability path; cannot be at end since round `t` did not hit color `2`
    have hhp : (st t).hasPlan = true := (Bool.and_eq_true _ _).mp hfol |>.1
    have hcm : cand₁.getD (st t).mCur false = true := (Bool.and_eq_true _ _).mp hfol |>.2
    obtain ⟨hmCur, stem, u₀, m₀, _, hstem_map, hstem_le, hpos_le, hcol2, hpos_run⟩ :=
      hinv.plan_ok hhp htw
    have hlab_cur : (w t).1 = T.label ⟨(st t).mCur, hmCur⟩ := by
      dsimp only [cand₁] at hcm
      rw [filterCandMask_getD true g tw (st t).u (st t).candMask (w t).1.val (st t).mCur
        hmCur] at hcm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
      exact Fin.ext (by rw [TransducerCode.toKTransducer_label_val]; exact hcm.1.2.symm)
    have hpos_lt : (st t).pos < stem.length := by
      rcases lt_or_eq_of_le hpos_le with hlt | heq
      · exact hlt
      · exfalso
        rw [heq, List.take_length] at hpos_run
        have hstep2 : G.stepColorSeq G.init w t = 2 := by
          rw [ParityGame.stepColorSeq_apply, hlab_cur]
          change productStepColor G T (u_t, ⟨(st t).mCur, hmCur⟩) = 2
          rw [hpos_run]
          exact hcol2
        exact hno2 t le_rfl hstep2
    have hslen : (st t).stem.length = stem.length := by rw [← hstem_map]; simp
    have hstep_st : st (t + 1) =
        let out := stepPlanReach g (st t).stem (st t).pos
        let b := out.1.1
        let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
        let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
        let m' := clampUnary g.k ((tw.trans.getD (st t).mCur []).getD b 0)
        let cand' := advanceCandMask g tw cand₁ b
        { u := u', digits := (st t).digits, candMask := cand', mCur := m',
          stem := out.1.2.1, cycle := out.1.2.2,
          inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 } := by
      rw [hst_eq, stepController_reach_follow g (st t) (w t).1.val hfol]
    have hb_plan : (w t).2.val = (stepPlanReach g (st t).stem (st t).pos).1.1 := by
      rw [hb_eq, stepController_reach_follow g (st t) (w t).1.val hfol]
    have hstep_reach : stepPlanReach g (st t).stem (st t).pos =
        ((clampUnary g.numGamma ((st t).stem.getD (st t).pos 0), ((st t).stem, [])),
          (false, ((st t).pos + 1, true))) :=
      stepPlanReach_lt g (st t).stem (st t).pos (hslen.symm ▸ hpos_lt)
    have hb_elem : (w t).2 = stem[(st t).pos]'hpos_lt := by
      apply Fin.ext
      rw [hb_plan, hstep_reach]
      dsimp only
      rw [← hstem_map, List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos_lt),
        List.getElem_map]
      exact clampUnary_eq (stem[(st t).pos]'hpos_lt).isLt
    have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
      rw [hstep_st]; dsimp only; rw [← hb_plan]; exact hu_next (w t).2 rfl
    have hnext_m : (st (t + 1)).mCur = (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).val := by
      rw [hstep_st]; dsimp only; rw [← hb_plan]
      rw [← TransducerCode.toKTransducer_tr_val tw htw ⟨(st t).mCur, hmCur⟩ (w t).2]
      exact clampUnary_eq (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt
    have hnext_cand_m : (st (t + 1)).candMask.getD (st (t + 1)).mCur false = true := by
      rw [hnext_m, hstep_st]; dsimp only; rw [← hb_plan]
      exact advanceCandMask_getD_true g tw htw cand₁ ⟨(st t).mCur, hmCur⟩ (w t).2 hcm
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
      rw [show Tstar.tr mStar_t (w t).2 = T.tr mStar_t (w t).2 by rw [hT_eq]]
      exact advanceCandMask_getD_true g tw htw cand₁ mStar_t (w t).2 (hstar_cand1 hreq)
    have hpos_next : (st (t + 1)).pos = (st t).pos + 1 := by
      rw [hstep_st]; dsimp only; rw [hstep_reach]
    have hstem_next : (st (t + 1)).stem = (st t).stem := by
      rw [hstep_st]; dsimp only; rw [hstep_reach]
    have hhp_next : (st (t + 1)).hasPlan = true := by
      rw [hstep_st]; dsimp only; rw [hstep_reach]
    refine ⟨⟨hnext_u, ?_, ?_, ?_, hnext_true, ?_⟩, ?_⟩
    · rw [hstep_st]; exact hinv.digits_valid
    · rw [hstep_st]; exact advanceCandMask_length _ _ _ _
    · rw [hstep_st]; exact hinv.rank_le
    · intro _ htw'
      have hT' : (codeOfDigits g (st (t + 1)).digits).toKTransducer htw' = T :=
        toKTransducer_codeOfDigits_eq htw' htw (by rw [hstep_st])
      refine ⟨hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt, stem, u₀, m₀,
        hnext_cand_m, by rw [hstem_next]; exact hstem_map, hstem_le, by omega,
        by rw [hT']; exact hcol2, ?_⟩
      rw [hT']
      have hpair : (G.runFrom₁ G.init (w.take (t + 1)),
          (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨(st t).mCur, hmCur⟩ (w t).2).isLt⟩ :
            Fin g.k)) =
          productStep G T (u_t, ⟨(st t).mCur, hmCur⟩) (w t).2 := by
        apply Prod.ext
        · rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
            ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hlab_cur]; rfl
        · exact Fin.ext hnext_m
      rw [hpos_next, hpair, hpos_run, hb_elem, List.take_succ_eq_append_getElem hpos_lt,
        productRun_append, productRun_cons, productRun_nil]
    · have hmc_le : maskCount g.k (st (t + 1)).candMask ≤ maskCount g.k (st t).candMask := by
        rw [hstep_st]; dsimp only; rw [← hb_plan]
        exact (maskCount_advance_le g tw htw cand₁ (w t).2).trans
          (maskCount_filter_le true g tw (st t).u (st t).candMask (w t).1.val)
      have hcp_le : ctrlPot g (st (t + 1)) ≤ ctrlPot g (st t) := by
        rw [ctrlPot_eq, ctrlPot_eq]
        rw [show (st (t + 1)).digits = (st t).digits by rw [hstep_st], hhp_next, hhp]
        simp only [↓reduceIte]
        omega
      dsimp only [reachPot]
      rw [hhp_next, hhp, hstem_next, hpos_next, hslen]
      simp only [↓reduceIte]
      have hmul := Nat.mul_le_mul_right (g.numV₁ * g.k + 1) hcp_le
      omega
  · -- Subcase B or C (`follow = false`)
    have hfolF : follow = false := Bool.eq_false_iff.mpr hfol
    by_cases hopt : mOpt.isSome = true
    · -- Subcase B: pick `mNew` from `cand₁`, extract fresh reachability path
      cases hmOpt_eq : mOpt with
      | none => simp [hmOpt_eq] at hopt
      | some mNew =>
        have hmNew_lt : mNew < g.k := List.mem_range.mp (List.mem_of_find?_eq_some hmOpt_eq)
        have hmNew_cand : cand₁.getD mNew false = true :=
          List.find?_some (p := fun m => cand₁.getD m false) hmOpt_eq
        have hmNew_ok :
            tw.labels.getD mNew 0 = (w t).1.val ∧
            prodCanReachTwo g tw ((st t).u * g.k + mNew) = true := by
          dsimp only [cand₁] at hmNew_cand
          rw [filterCandMask_getD true g tw (st t).u (st t).candMask (w t).1.val mNew
            hmNew_lt] at hmNew_cand
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmNew_cand
          exact ⟨hmNew_cand.1.2, hmNew_cand.2⟩
        have hidx_new : (st t).u * g.k + mNew = prodIdx g (u_t, ⟨mNew, hmNew_lt⟩) := by
          rw [prodIdx_eq, hinv.u_eq]
        obtain ⟨stem, hstem_map, hstem_le, hcol2⟩ :=
          findReachPath_spec g hwf tw htw (u_t, ⟨mNew, hmNew_lt⟩) (hidx_new ▸ hmNew_ok.2)
        set rpath := findReachPath g tw ((st t).u * g.k + mNew)
        have hstem_map' : stem.map Fin.val = rpath := by simpa [rpath, hidx_new] using hstem_map
        have hlab_new : (w t).1 = T.label ⟨mNew, hmNew_lt⟩ := Fin.ext (by
          rw [TransducerCode.toKTransducer_label_val]; exact hmNew_ok.1.symm)
        have hpos0 : 0 < stem.length := by
          by_contra h0
          have hnil : stem = [] := List.length_eq_zero_iff.mp (by omega)
          rw [hnil, productRun_nil] at hcol2
          have hstep2 : G.stepColorSeq G.init w t = 2 := by
            rw [ParityGame.stepColorSeq_apply, hlab_new]
            exact hcol2
          exact hno2 t le_rfl hstep2
        have hrlen : rpath.length = stem.length := by rw [← hstem_map']; simp
        have hstep_st : st (t + 1) =
            let out := stepPlanReach g rpath 0
            let b := out.1.1
            let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
            let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD b 0)
            let m' := clampUnary g.k ((tw.trans.getD mNew []).getD b 0)
            let cand' := advanceCandMask g tw cand₁ b
            { u := u', digits := (st t).digits, candMask := cand', mCur := m',
              stem := out.1.2.1, cycle := out.1.2.2,
              inCycle := out.2.1, pos := out.2.2.1, hasPlan := out.2.2.2 } := by
          rw [hst_eq, stepController_reach_replan g (st t) (w t).1.val mNew hfolF hmOpt_eq]
        have hb_plan : (w t).2.val = (stepPlanReach g rpath 0).1.1 := by
          rw [hb_eq, stepController_reach_replan g (st t) (w t).1.val mNew hfolF hmOpt_eq]
        have hstep_reach : stepPlanReach g rpath 0 =
            ((clampUnary g.numGamma (rpath.getD 0 0), (rpath, [])), (false, (1, true))) :=
          stepPlanReach_lt g rpath 0 (hrlen.symm ▸ hpos0)
        have hb0 : (w t).2 = stem[0]'hpos0 := by
          apply Fin.ext
          rw [hb_plan, hstep_reach]
          dsimp only
          rw [← hstem_map', List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hpos0),
            List.getElem_map]
          exact clampUnary_eq (stem[0]'hpos0).isLt
        have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
          rw [hstep_st]; dsimp only; rw [← hb_plan]; exact hu_next (w t).2 rfl
        have hnext_m : (st (t + 1)).mCur = (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).val := by
          rw [hstep_st]; dsimp only; rw [← hb_plan]
          rw [← TransducerCode.toKTransducer_tr_val tw htw ⟨mNew, hmNew_lt⟩ (w t).2]
          exact clampUnary_eq (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt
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
          rw [show Tstar.tr mStar_t (w t).2 = T.tr mStar_t (w t).2 by rw [hT_eq]]
          exact advanceCandMask_getD_true g tw htw cand₁ mStar_t (w t).2 (hstar_cand1 hreq)
        have hpos_next : (st (t + 1)).pos = 1 := by
          rw [hstep_st]; dsimp only; rw [hstep_reach]
        have hstem_next : (st (t + 1)).stem = rpath := by
          rw [hstep_st]; dsimp only; rw [hstep_reach]
        have hhp_next : (st (t + 1)).hasPlan = true := by
          rw [hstep_st]; dsimp only; rw [hstep_reach]
        refine ⟨⟨hnext_u, ?_, ?_, ?_, hnext_true, ?_⟩, ?_⟩
        · rw [hstep_st]; exact hinv.digits_valid
        · rw [hstep_st]; exact advanceCandMask_length _ _ _ _
        · rw [hstep_st]; exact hinv.rank_le
        · intro _ htw'
          have hT' : (codeOfDigits g (st (t + 1)).digits).toKTransducer htw' = T :=
            toKTransducer_codeOfDigits_eq htw' htw (by rw [hstep_st])
          refine ⟨hnext_m.symm ▸ (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt, stem, u_t,
            ⟨mNew, hmNew_lt⟩, hnext_cand_m, by rw [hstem_next]; exact hstem_map',
            hstem_le, by omega, by rw [hT']; exact hcol2, ?_⟩
          rw [hT']
          have hpair : (G.runFrom₁ G.init (w.take (t + 1)),
              (⟨(st (t + 1)).mCur, hnext_m.symm ▸ (T.tr ⟨mNew, hmNew_lt⟩ (w t).2).isLt⟩ :
                Fin g.k)) =
              productStep G T (u_t, ⟨mNew, hmNew_lt⟩) (w t).2 := by
            apply Prod.ext
            · rw [ωSequence.take_succ', ParityGame.runFrom₁_append, ParityGame.runFrom₁_cons,
                ParityGame.runFrom₁_nil, ParityGame.step₁_eq_e₂, hlab_new]; rfl
            · exact Fin.ext hnext_m
          rw [hpos_next, hpair, hb0, List.take_one,
            List.head?_eq_some_head (List.ne_nil_of_length_pos hpos0)]
          simp [List.head_eq_getElem_zero]; rfl
        · have hcp_lt : ctrlPot g (st (t + 1)) < ctrlPot g (st t) := by
            rw [ctrlPot_eq, ctrlPot_eq]
            have hdig' : (st (t + 1)).digits = (st t).digits := by rw [hstep_st]
            have hc' : (st (t + 1)).candMask = advanceCandMask g tw cand₁ (w t).2.val := by
              rw [hstep_st]; dsimp only; rw [← hb_plan]
            rw [hdig', hhp_next, hc']
            simp only [↓reduceIte]
            have hadv := maskCount_advance_le g tw htw cand₁ (w t).2
            cases hhpPrev : (st t).hasPlan
            · have hflt : maskCount g.k cand₁ ≤ maskCount g.k (st t).candMask :=
                maskCount_filter_le true g tw (st t).u (st t).candMask (w t).1.val
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
            · have hnotC : cand₁.getD (st t).mCur false = false := by
                simp only [follow, hhpPrev, Bool.true_and] at hfolF; exact hfolF
              obtain ⟨hmCur, _, _, _, hwas, _⟩ := hinv.plan_ok hhpPrev htw
              have hflt : maskCount g.k cand₁ < maskCount g.k (st t).candMask :=
                maskCount_filter_lt true g tw (st t).u (st t).candMask (w t).1.val
                  (m₀ := ⟨(st t).mCur, hmCur⟩) hwas hnotC
              simp only [↓reduceIte]
              omega
          dsimp only [reachPot]
          rw [hhp_next, hstem_next, hpos_next, hrlen]
          simp only [↓reduceIte]
          have hmul : (ctrlPot g (st (t + 1)) + 1) * (g.numV₁ * g.k + 1) ≤
              ctrlPot g (st t) * (g.numV₁ * g.k + 1) :=
            Nat.mul_le_mul_right _ hcp_lt
          have hadd : (ctrlPot g (st (t + 1)) + 1) * (g.numV₁ * g.k + 1) =
              ctrlPot g (st (t + 1)) * (g.numV₁ * g.k + 1) + (g.numV₁ * g.k + 1) := by ring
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
      have hstar_lt_prod := mixedRadixRank_lt_prod
        (digitsOfCode_valid g (TransducerCode.validFor_ofKTransducer Tstar))
      obtain ⟨hinc_valid, hinc_rank⟩ := incMixedRadix_spec hinv.digits_valid (by omega)
      have hstep_st : st (t + 1) =
          let v := (g.e₁.getD (st t).u []).getD (w t).1.val 0
          let u' := clampUnary g.numV₁ ((g.e₂.getD v []).getD 0 0)
          { u := u', digits := incMixedRadix (st t).digits (radicesOf g),
            candMask := List.replicate g.k true, mCur := 0,
            stem := [], cycle := [], inCycle := false, pos := 0, hasPlan := false } := by
        rw [hst_eq, stepController_reach_advance g (st t) (w t).1.val hfolF hoptNone]
      have hb0 : (w t).2.val = 0 := by
        rw [hb_eq, stepController_reach_advance g (st t) (w t).1.val hfolF hoptNone]
      have hnext_u : (st (t + 1)).u = (G.runFrom₁ G.init (w.take (t + 1))).val := by
        rw [hstep_st]; dsimp only
        have hu' := hu_next (w t).2 rfl
        rw [hb0] at hu'
        exact hu'
      refine ⟨⟨hnext_u, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hstep_st]; exact hinc_valid
      · rw [hstep_st]; simp
      · rw [hstep_st]; dsimp only; rw [hinc_rank]; omega
      · intro _
        rw [hstep_st]; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
      · intro hhp' _; rw [hstep_st] at hhp'; simp at hhp'
      · have hcp_lt : ctrlPot g (st (t + 1)) < ctrlPot g (st t) := by
          rw [ctrlPot_eq, ctrlPot_eq]
          rw [hstep_st]; dsimp only; rw [hinc_rank]
          have htc_eq : (radicesOf g).prod = transducerCount g := radicesOf_prod g
          have hm' := maskCount_le g.k (List.replicate g.k true)
          have hsub :
              transducerCount g - 1 - mixedRadixRank (st t).digits (radicesOf g) =
                (transducerCount g - 1 - (mixedRadixRank (st t).digits (radicesOf g) + 1)) + 1 := by
            omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        dsimp only [reachPot]
        rw [show (st (t + 1)).hasPlan = false by rw [hstep_st]]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hmul : (ctrlPot g (st (t + 1)) + 1) * (g.numV₁ * g.k + 1) ≤
            ctrlPot g (st t) * (g.numV₁ * g.k + 1) :=
          Nat.mul_le_mul_right _ hcp_lt
        have hadd : (ctrlPot g (st (t + 1)) + 1) * (g.numV₁ * g.k + 1) =
            ctrlPot g (st (t + 1)) * (g.numV₁ * g.k + 1) + (g.numV₁ * g.k + 1) := by ring
        omega

/-- **Theorem 3 (`thm:rep_pspace`, `main.tex:619-641`) for reachability games**: on any
well-formed Büchi-colored `k`-transducer live reachability game `g`, `adaptiveReachStrategy g hwf`
reaches a color-`2` target vertex against every `k`-transducer `T` in at most
`2 * (transducerCount g * (2 * g.k + 2) * (g.numV₁ * g.k + 1)) + 1` play positions
(`Poly(n) · EXP(k)` steps). -/
theorem theorem3_liveReach_winning_expSteps (g : FinGameInstance) (hwf : g.WellFormed)
    (hB : (g.toParityGame hwf).IsBuchiGame)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveReach g.k)
    (T : KTransducer (Fin g.numSigma) (Fin g.numGamma) g.k) :
    ∃ n ≤ 2 * (transducerCount g * (2 * g.k + 2) * (g.numV₁ * g.k + 1)) + 1,
      (g.toParityGame hwf).color
        ((g.toParityGame hwf).play (outcome T.toStrategy (adaptiveReachStrategy g hwf)) n) = 2 := by
  have hk : 0 < g.k := Fin.pos T.start
  set G := g.toParityGame hwf
  set w := outcome T.toStrategy (adaptiveReachStrategy g hwf)
  let st : ℕ → ControllerState :=
    fun n => runController true g ((w.take n).map fun p => (p.1.val, p.2.val))
  set Tbound := transducerCount g * (2 * g.k + 2) * (g.numV₁ * g.k + 1)
  have hhit : ∃ t ≤ Tbound, G.stepColorSeq G.init w t = 2 := by
    by_contra hno
    push Not at hno
    have hdesc : ∀ m ≤ Tbound + 1,
        ReachCtrlInv g hwf T w m (st m) ∧ reachPot g (st m) + m ≤ reachPot g (st 0) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨⟨?_, zeroDigits_valid g hwf hk,
          by
            change (runController true g []).candMask.length = g.k
            rw [runController_nil, initController_candMask_length],
          by rw [show (st 0).digits = zeroDigits g from rfl, mixedRadixRank_zeroDigits]
             exact Nat.zero_le _,
          fun _ => by
            change (List.replicate g.k true).getD _ false = true
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate],
          fun h _ => by
            have hf : (st 0).hasPlan = false := initController_hasPlan g
            rw [hf] at h
            exact Bool.noConfusion h⟩, le_rfl⟩
        change clampUnary g.numV₁ g.init = G.init.val
        rw [FinGameInstance.toParityGame_init_val]
        exact clampUnary_eq hwf.init_lt
      | succ m ih =>
        obtain ⟨hinv_m, hpot_m⟩ := ih (by omega)
        obtain ⟨hinv_s, hlt⟩ := reachCtrlInv_step g hwf hB hlive T m (fun i hi => hno i (by omega))
          hinv_m
        change reachPot g (st (m + 1)) < reachPot g (st m) at hlt
        exact ⟨hinv_s, by omega⟩
    have hbig := (hdesc (Tbound + 1) le_rfl).2
    have hinit_pot : reachPot g (st 0) ≤ Tbound := by
      change ctrlPot g (initController g) * (g.numV₁ * g.k + 1) + 0 ≤ Tbound
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right (g.numV₁ * g.k + 1) (ctrlPot_init_le g hwf hk)
    omega
  obtain ⟨t, ht_le, hstep2⟩ := hhit
  rw [ParityGame.stepColorSeq_apply, ParityGame.stepColor_eq_max] at hstep2
  have hmax : max (G.color (G.play w (2 * t))) (G.color (G.play w (2 * t + 1))) = 2 := by
    simpa [ParityGame.play_eq_playFrom, ParityGame.playFrom_even, ParityGame.playFrom_odd] using
      hstep2
  rcases max_choice (G.color (G.play w (2 * t))) (G.color (G.play w (2 * t + 1))) with h | h
  · exact ⟨2 * t, by omega, h.symm.trans hmax⟩
  · exact ⟨2 * t + 1, by omega, h.symm.trans hmax⟩

/-- **Theorem 3 (`thm:rep_pspace`) for reachability games**: every `k`-transducer live reachability
game is winning for `P₂`. -/
theorem theorem3_liveReach_p2Wins (g : FinGameInstance) (hwf : g.WellFormed)
    (hB : (g.toParityGame hwf).IsBuchiGame)
    (hlive : (g.toParityGame hwf).IsKTransducerLiveReach g.k) :
    (g.toParityGame hwf).P2WinsAgainstKReach g.k := by
  rw [ParityGame.p2WinsAgainstKReach_iff]
  refine ⟨adaptiveReachStrategy g hwf, fun T => ?_⟩
  obtain ⟨n, _, hn⟩ := theorem3_liveReach_winning_expSteps g hwf hB hlive T
  exact (ParityGame.reachWins_iff _ _).mpr ⟨n, hn⟩

/-! ### Non-Degenerate Intended-Domain Witness for Theorem 3 -/

/-- A concrete non-degenerate `2`-vertex, `2`-action, `k = 2` Büchi/reachability/parity game where
`P₁` picks `a ∈ {0, 1}` moving to `v = a`, and `P₂` reaches the color-`2` vertex `u = 1` iff it
adapts its move `b` to match `a`. -/
@[expose]
def matchAdaptGame : FinGameInstance where
  numV₁ := 2
  numV₂ := 2
  numSigma := 2
  numGamma := 2
  init := 0
  e₁ := [[0, 1], [0, 1]]
  e₂ := [[1, 0], [0, 1]]
  color₁ := [1, 2]
  color₂ := [1, 1]
  k := 2

theorem matchAdaptGame_wellFormed : matchAdaptGame.WellFormed :=
  { numV₁_pos := by decide
    numV₂_pos := by decide
    numSigma_pos := by decide
    numGamma_pos := by decide
    init_lt := by decide
    e₁_length := rfl
    e₁_rows := by decide
    e₂_length := rfl
    e₂_rows := by decide
    color₁_length := rfl
    color₂_length := rfl }

theorem matchAdaptGame_isBuchi :
    (matchAdaptGame.toParityGame matchAdaptGame_wellFormed).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [FinGameInstance.toParityGame_color₁]
    fin_cases u <;> decide
  · rw [FinGameInstance.toParityGame_color₂]
    fin_cases v <;> decide

/-- Non-degenerate intended-domain witness inhabiting all hypotheses of Theorem 3 (`WellFormed`,
`IsBuchiGame`, `IsKTransducerLiveParity`, `IsKTransducerLiveBuchi`, `IsKTransducerLiveReach`) on a
game with `|V₁| = 2`, `|Σ| = 2`, `|Γ| = 2`, `k = 2`. -/
theorem witness_theorem3_live_game :
    let G := matchAdaptGame.toParityGame matchAdaptGame_wellFormed
    G.IsBuchiGame ∧ G.IsKTransducerLiveParity 2 ∧ G.IsKTransducerLiveBuchi 2 ∧
      G.IsKTransducerLiveReach 2 ∧ G.P2WinsAgainstKParity 2 ∧ G.P2WinsAgainstKReach 2 := by
  set G := matchAdaptGame.toParityGame matchAdaptGame_wellFormed
  have hB : G.IsBuchiGame := matchAdaptGame_isBuchi
  let toGam : Fin matchAdaptGame.numSigma → Fin matchAdaptGame.numGamma := fun a => ⟨a.val, a.isLt⟩
  have hstep_match : ∀ (u : Fin matchAdaptGame.numV₁) (a : Fin matchAdaptGame.numSigma)
      (b : Fin matchAdaptGame.numGamma), a.val = b.val → (G.e₂ (G.e₁ u a) b).val = 1 := by
    intro u a b hab
    rw [FinGameInstance.toParityGame_e₂_val, FinGameInstance.toParityGame_e₁_val]
    fin_cases u <;> fin_cases a <;> fin_cases b <;> simp_all [matchAdaptGame]
  have hc2_val : ∀ v : Fin matchAdaptGame.numV₂, matchAdaptGame.color₂.getD v.val 0 = 1 := by
    intro v; fin_cases v <;> decide
  have : Nonempty (Fin matchAdaptGame.numGamma) := ⟨⟨0, by decide⟩⟩
  have hliveP : G.IsKTransducerLiveParity 2 := by
    rw [isKTransducerLiveParity_iff_forall_productWinning]
    intro T um _
    rw [productWinning_iff]
    -- Play `b_n = T.label (m_n)` inductively via a concrete matching sequence.
    let mSeq : ℕ → Fin 2 := fun n => Nat.rec um.2 (fun _ m => T.tr m (toGam (T.label m))) n
    let bs : ωSequence (Fin matchAdaptGame.numGamma) := ⟨fun n => toGam (T.label (mSeq n))⟩
    have hmtr : ∀ n, T.mtr um.2 (bs.take n) = mSeq n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [ωSequence.take_succ', Cslib.FLTS.mtr_concat_eq, ih]
        rfl
    have hu1 : ∀ n, (G.runFrom₁ um.1 (productWordFin T um.2 (bs.take (n + 1)))).val = 1 := by
      intro n
      have hpair := congrArg Prod.fst (productRun_eq_pair G T um.1 um.2 (bs.take (n + 1)))
      dsimp only at hpair
      rw [← hpair, ωSequence.take_succ', productRun_append, productRun_cons, productRun_nil,
        productStep_eq]
      have hm_eq : (productRun G T (um.1, um.2) (bs.take n)).2 = mSeq n := by
        rw [productRun_eq_pair, hmtr]
      rw [hm_eq]
      exact hstep_match _ _ _ rfl
    refine ⟨bs, ?_⟩
    rw [ParityGame.parityWins_playFrom_iff_stepColor]
    refine ⟨2, by decide, ?_, ?_⟩
    · rw [mem_infOcc_iff, Filter.frequently_atTop]
      intro N
      refine ⟨N + 1, by omega, ?_⟩
      rw [ParityGame.stepColorSeq_apply, take_productWord, ParityGame.stepColor_eq_max,
        FinGameInstance.toParityGame_color₁, FinGameInstance.toParityGame_color₂, hu1 N, hc2_val]
      decide
    · intro c' hc'
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hc' 0
      change G.stepColorSeq um.1 (productWord T um.2 bs) n = c' at hn
      rw [ParityGame.stepColorSeq_apply, ParityGame.stepColor_eq_max] at hn
      obtain ⟨hB1, hB2⟩ := (ParityGame.isBuchiGame_iff G).mp hB
      have h1 := hB1 (G.runFrom₁ um.1 ((productWord T um.2 bs).take n))
      have h2 := hB2 (G.e₁ (G.runFrom₁ um.1 ((productWord T um.2 bs).take n))
        (productWord T um.2 bs n).1)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hliveB : G.IsKTransducerLiveBuchi 2 :=
    (G.isKTransducerLiveParity_iff_buchi hB 2).mp hliveP
  have hliveR : G.IsKTransducerLiveReach 2 := by
    rw [isKTransducerLiveReach_iff_forall_canReachTwo G hB 2]
    intro T um _
    rw [productCanReachTwo_iff]
    refine ⟨[toGam (T.label um.2)], ?_⟩
    rw [productRun_cons, productRun_nil, productStep_eq, productStepColor_eq,
      ParityGame.stepColor_eq_max,
      FinGameInstance.toParityGame_color₁, FinGameInstance.toParityGame_color₂,
      hstep_match um.1 (T.label um.2) (toGam (T.label um.2)) rfl, hc2_val]
    decide
  exact ⟨hB, hliveP, hliveB, hliveR,
    theorem3_liveParity_p2Wins matchAdaptGame matchAdaptGame_wellFormed hliveP,
    theorem3_liveReach_p2Wins matchAdaptGame matchAdaptGame_wellFormed hB hliveR⟩

end Papers.arxiv_2109_08316
