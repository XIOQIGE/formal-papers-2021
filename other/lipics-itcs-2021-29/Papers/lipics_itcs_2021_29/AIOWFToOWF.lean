module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.Defs
public import Papers.lipics_itcs_2021_29.AuxInputPRG
public import Papers.lipics_itcs_2021_29.MajorityAmp
public import Papers.lipics_itcs_2021_29.StretchHSG

import Papers.lipics_itcs_2021_29.AIOWFToOWFDef
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Concentration
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map

/-!
# Theorem 8: From Nonadaptive Black-Box AIOWF Reductions to i.o.-OWFs or NP ⊆ BPP

Stage 2 of Theorem 8: given an NP-hard language `L`, an auxiliary-input function `f`, a positive
polynomial `p`, and a nonadaptive black-box reduction `R` from `L` to `(1 - 1/p)`-inverting `f`,
assuming that no infinitely-often one-way function exists, we construct a uniform PPT avoider for
the stretched hitting set generator `hsgEval (aiPRG f p)` and deduce `NP ⊆ BPP`.

## Main results

* `Papers.lipics_itcs_2021_29.theorem_8`: Nanashima's Theorem 8 (ITCS 2021).
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped ENNReal

/-! ### Query-failure probability bound from inverting `candOWF` -/

/-- Probability of hitting a non-super-good query is at most `1 / 64` when `A_g` inverts `candOWF`
with failure probability `< 1 / (256 * Q(k) * pMax(k))`. -/
private theorem Stage2Data.bad_query_prob_le {f p R} (D : Stage2Data f p R)
    (hp : ∀ n, 0 < p.eval n) (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ)
    (hfail : 1 - invertSuccessProb (D.candOWF k) (D.s.eval k) (fun out => ProbComp.eval (A_g k out))
      < 1 / (((256 * D.Q.eval k * D.pMax.eval k : ℕ) : ℝ))) :
    (((uniformList (hsgOutputLen (aiPRG f p) k)).bind fun y =>
      (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
        decide (∃ q ∈ D.R_amp.queryGen (D.K y, r),
          ¬ D.failRate A_g k q.1 <
            1 / (2 * ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ)))) true).toReal ≤ 1 / 64 := by
  classical
  set L := hsgOutputLen (aiPRG f p) k
  set sY := D.sY.eval k
  set sR := D.sR.eval k
  set sJ := D.sJ.eval k
  set sX := D.sXPoly.eval k
  set Qk := D.Q.eval k
  set pMk := D.pMax.eval k
  set dQ := dyadicSize Qk
  have hs_eq : D.s.eval k = sY + sR + sJ + sX := by
    rw [Stage2Data.s_eq]
    simp only [Polynomial.eval_add]
    rfl
  have hfail_pmf :
      1 - invertSuccessProb (D.candOWF k) (D.s.eval k) (fun out => ProbComp.eval (A_g k out)) =
      (((uniformList (D.s.eval k)).bind fun w =>
        (ProbComp.eval (A_g k (D.candOWF k w))).map
          fun w' => decide (w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w))
        false).toReal := by
    have hsum := s2_bool_pmf_toReal_add ((uniformList (D.s.eval k)).bind fun w =>
      (ProbComp.eval (A_g k (D.candOWF k w))).map
        fun w' => decide (w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w))
    simp only [invertSuccessProb_eq]
    linarith
  have hsplit : uniformList (D.s.eval k) =
      (uniformList sY).bind fun wy =>
      (uniformList sR).bind fun wr =>
      (uniformList sJ).bind fun wj =>
      (uniformList sX).map fun wx => wy ++ wr ++ wj ++ wx := by
    rw [hs_eq, uniformList_add, uniformList_add, uniformList_add]
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
  let badPred (y r : List Bool) : Prop :=
    ∃ q ∈ D.R_amp.queryGen (D.K y, r),
      ¬ D.failRate A_g k q.1 < 1 / (2 * ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ))
  have hinner_ge : ∀ wy ∈ (uniformList sY).support, ∀ wr ∈ (uniformList sR).support,
      let y := wy.take L
      let r := wr.take (D.R_amp.coinPoly.eval (D.K y).length)
      (if badPred y r then (1 : ℝ) / ((dQ : ℝ) * (2 * (pMk : ℝ))) else 0) ≤
        (((uniformList sJ).bind fun wj =>
          (uniformList sX).bind fun wx =>
            (ProbComp.eval (A_g k (D.candOWF k (wy ++ wr ++ wj ++ wx)))).map fun w' =>
              decide (w'.length = D.s.eval k ∧
                D.candOWF k w' = D.candOWF k (wy ++ wr ++ wj ++ wx))) false).toReal := by
    intro wy hwy wr hwr
    dsimp only
    by_cases hbad : badPred (wy.take L) (wr.take (D.R_amp.coinPoly.eval (D.K (wy.take L)).length))
    · rw [ite_eq_left hbad]
      set y := wy.take L
      set r := wr.take (D.R_amp.coinPoly.eval (D.K y).length)
      set qs := D.R_amp.queryGen (D.K y, r)
      have hwyLen : wy.length = sY := length_of_mem_support_uniformList hwy
      have hwrLen : wr.length = sR := length_of_mem_support_uniformList hwr
      have hyLen : y.length = L := by rw [List.length_take, hwyLen]; have := D.hsY k; omega
      have hrLen : r.length = D.R_amp.coinPoly.eval (D.K y).length := by
        rw [List.length_take, hwrLen]; have := D.sR_ge hyLen; omega
      rcases hbad with ⟨q₀, hq₀_mem, hq₀_fail⟩
      rcases List.getElem_of_mem hq₀_mem with ⟨j₀, hj₀_lt, hj₀_eq⟩
      have hj₀_dQ : j₀ < dQ := lt_of_lt_of_le (lt_of_lt_of_le hj₀_lt (D.queryLen_le_Q hyLen hrLen))
        (lt_dyadicSize Qk).le
      have hq₀_fst : q₀.1.length ≤ Qk := D.query_fst_le_Q hyLen hrLen hq₀_mem
      have hp_le : p.eval (f.inputLen q₀.1.length) ≤ pMk := D.p_le_pMax hq₀_fst
      have hfail_q₀ : 1 / (2 * (pMk : ℝ)) ≤ D.failRate A_g k q₀.1 := by
        have hnot : 1 / (2 * ((p.eval (f.inputLen q₀.1.length) : ℕ) : ℝ)) ≤
            D.failRate A_g k q₀.1 := le_of_not_gt hq₀_fail
        have hpos1 : (0 : ℝ) < 2 * ((p.eval (f.inputLen q₀.1.length) : ℕ) : ℝ) := by
          have h1 : 0 < p.eval (f.inputLen q₀.1.length) := hp _
          positivity
        have hle : 2 * ((p.eval (f.inputLen q₀.1.length) : ℕ) : ℝ) ≤ 2 * (pMk : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 2 hp_le
        exact (one_div_le_one_div_of_le hpos1 hle).trans hnot
      have hlogLe : Nat.log 2 Qk + 1 ≤ sJ := D.log_Q_succ_le_sJ k
      have hmapJ : (uniformList sJ).map (fun wj =>
          boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1))) =
          (PMF.uniformOfFintype (Fin dQ)).map Fin.val := by
        have h1 : ((uniformList sJ).map (List.take (Nat.log 2 Qk + 1))).map
            (boundedBinaryValue dQ) = (uniformList sJ).map (fun wj =>
              boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1))) := by
          rw [PMF.map_comp]; rfl
        rw [← h1, s2_uniformList_take_eq hlogLe]
        simpa [ProbComp.sampleDyadicIndex, ProbComp.eval_map, BitString.eval_sampleList] using
          ProbComp.eval_sampleDyadicIndex Qk
      have hwj_step : ∀ wj ∈ (uniformList sJ).support,
          boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀ →
          D.failRate A_g k q₀.1 ≤
            (((uniformList sX).bind fun wx =>
              (ProbComp.eval (A_g k (D.candOWF k (wy ++ wr ++ wj ++ wx)))).map fun w' =>
                decide (w'.length = D.s.eval k ∧
                  D.candOWF k w' = D.candOWF k (wy ++ wr ++ wj ++ wx))) false).toReal := by
        intro wj hwj hj_eq
        have hwjLen : wj.length = sJ := length_of_mem_support_uniformList hwj
        have hfin : f.inputLen q₀.1.length ≤ sX := D.inputLen_le_sXPoly hq₀_fst
        rw [← D.failTrial_true_eq_failRate]
        have htr : ProbComp.eval (D.failTrial A_g k q₀.1) true ≤
            ((uniformList sX).bind fun wx =>
              (ProbComp.eval (A_g k (D.candOWF k (wy ++ wr ++ wj ++ wx)))).map fun w' =>
                decide (w'.length = D.s.eval k ∧
                  D.candOWF k w' = D.candOWF k (wy ++ wr ++ wj ++ wx))) false := by
          have htakeX : (uniformList sX).map (List.take (f.inputLen q₀.1.length)) =
              uniformList (f.inputLen q₀.1.length) := s2_uniformList_take_eq hfin
          simp only [Stage2Data.failTrial_eq, ProbComp.eval_bind, ProbComp.eval_pure,
            BitString.eval_sampleList, ← htakeX, PMF.bind_map, PMF.bind_apply]
          refine tsum_le_tsum (f := fun wx => (uniformList sX) wx * _)
            (g := fun wx => (uniformList sX) wx * _) fun wx => ?_
          by_cases hwx0 : uniformList sX wx = 0
          · simp [hwx0]
          · have hwx : wx ∈ (uniformList sX).support := (PMF.mem_support_iff _ _).mpr hwx0
            have hwxLen : wx.length = sX := length_of_mem_support_uniformList hwx
            set w := wy ++ wr ++ wj ++ wx
            have hwLen : w.length = D.s.eval k := by
              simp only [w, List.length_append, hwyLen, hwrLen, hwjLen, hwxLen, hs_eq]
            have hwy_take : w.take L = y := by
              have hLle : L ≤ wy.length := by rw [hwyLen]; exact D.hsY k
              simp only [w, List.append_assoc, List.take_append_of_le_length hLle, y]
            have hwr_take : (w.drop sY).take (D.R_amp.coinPoly.eval (D.K y).length) = r := by
              have hdrop : w.drop sY = wr ++ (wj ++ wx) := by
                simp only [w, List.append_assoc, ← hwyLen, List.drop_left]
              have hRle : D.R_amp.coinPoly.eval (D.K y).length ≤ wr.length := by
                rw [hwrLen]; exact D.sR_ge hyLen
              rw [hdrop, List.take_append_of_le_length hRle]
            have hwj_take : (w.drop (sY + sR)).take (Nat.log 2 Qk + 1) =
                wj.take (Nat.log 2 Qk + 1) := by
              have hdrop : w.drop (sY + sR) = wj ++ wx := by
                have hlen : (wy ++ wr).length = sY + sR := by simp [hwyLen, hwrLen]
                have hw_eq : w = (wy ++ wr) ++ (wj ++ wx) := by simp [w, List.append_assoc]
                rw [hw_eq, ← hlen, List.drop_left]
              have hJle : Nat.log 2 Qk + 1 ≤ wj.length := by rw [hwjLen]; exact hlogLe
              rw [hdrop, List.take_append_of_le_length hJle]
            have hwx_take : (w.drop (sY + sR + sJ)).take (f.inputLen q₀.1.length) =
                wx.take (f.inputLen q₀.1.length) := by
              have hdrop : w.drop (sY + sR + sJ) = wx := by
                have hlen : (wy ++ wr ++ wj).length = sY + sR + sJ := by
                  simp only [List.length_append, hwyLen, hwrLen, hwjLen]
                simp only [w, ← hlen, List.drop_left]
              rw [hdrop]
            have hgetD : qs.getD j₀ ([], []) = q₀ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀_lt]
              simpa using hj₀_eq
            have hgw : D.candOWF k w =
                s2_padFramedPair (D.l.eval k) q₀.1
                  (f.eval q₀.1 (wx.take (f.inputLen q₀.1.length))) := by
              rw [Stage2Data.candOWF_eq]; dsimp only
              rw [hwy_take, hwr_take, hwj_take, hj_eq, ite_eq_left hj₀_lt, hgetD, hwx_take]
            dsimp only
            gcongr
            simp only [Function.comp_apply, Stage2Data.invFromAg_eq, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ← hgw]
            change ((ProbComp.eval (A_g k (D.candOWF k w))).bind fun w' =>
                PMF.pure !(decide (((w'.drop (sY + sR + sJ)).take (f.inputLen q₀.1.length)).length =
                  f.inputLen q₀.1.length ∧
                  f.eval q₀.1 ((w'.drop (sY + sR + sJ)).take (f.inputLen q₀.1.length)) =
                  f.eval q₀.1 (wx.take (f.inputLen q₀.1.length))))) true ≤
              ((ProbComp.eval (A_g k (D.candOWF k w))).map fun w' =>
                decide (w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w)) false
            rw [PMF.bind_apply, PMF.map_apply]
            refine tsum_le_tsum (f := fun w' => _) (g := fun w' => _) fun w' => ?_
            have hcond_imp :
                (w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w) →
                ((w'.drop (sY + sR + sJ)).take (f.inputLen q₀.1.length)).length =
                    f.inputLen q₀.1.length ∧
                  f.eval q₀.1 ((w'.drop (sY + sR + sJ)).take (f.inputLen q₀.1.length)) =
                    f.eval q₀.1 (wx.take (f.inputLen q₀.1.length)) := by
              rintro ⟨hw'Len, heq'⟩
              have hlt_w : boundedBinaryValue (dyadicSize (D.Q.eval k))
                  ((w.drop (D.sY.eval k + D.sR.eval k)).take (Nat.log 2 (D.Q.eval k) + 1)) <
                  (D.R_amp.queryGen (D.K (w.take (hsgOutputLen (aiPRG f p) k)),
                    (w.drop (D.sY.eval k)).take
                      (D.R_amp.coinPoly.eval
                        (D.K (w.take (hsgOutputLen (aiPRG f p) k))).length))).length := by
                change boundedBinaryValue dQ ((w.drop (sY + sR)).take (Nat.log 2 Qk + 1)) <
                  (D.R_amp.queryGen (D.K (w.take L),
                    (w.drop sY).take (D.R_amp.coinPoly.eval (D.K (w.take L)).length))).length
                rw [hwy_take, hwr_take, hwj_take, hj_eq]
                exact hj₀_lt
              have hpt := D.preimage_transfer hwLen hw'Len heq' hlt_w
              dsimp only at hpt
              change ((w'.drop (sY + sR + sJ)).take
                  (f.inputLen ((D.R_amp.queryGen (D.K (w.take L),
                    (w.drop sY).take (D.R_amp.coinPoly.eval (D.K (w.take L)).length))).getD
                      (boundedBinaryValue dQ ((w.drop (sY + sR)).take (Nat.log 2 Qk + 1)))
                      ([], [])).1.length)).length = _ ∧ _ at hpt
              rw [hwy_take, hwr_take, hwj_take, hj_eq] at hpt
              change ((w'.drop (sY + sR + sJ)).take
                  (f.inputLen (qs.getD j₀ ([], [])).1.length)).length = _ ∧ _ at hpt
              rw [hgetD, hwx_take] at hpt
              exact hpt
            by_cases hgood : w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w
            · have hinv := hcond_imp hgood
              simp [hgood, hinv, PMF.pure_apply]
            · simp only [hgood, decide_false, ↓reduceIte, PMF.pure_apply]
              split_ifs <;> simp
        exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) htr
      have hprob_j₀ :
          (((uniformList sJ).map fun wj =>
            decide (boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀)) true) =
          (dQ : ℝ≥0∞)⁻¹ := by
        have hcomp : ((uniformList sJ).map fun wj =>
            decide (boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀)) =
            ((uniformList sJ).map fun wj =>
              boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1))).map fun j => decide (j = j₀) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hmapJ, PMF.map_comp, PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single ⟨j₀, hj₀_dQ⟩]
        · simp [PMF.uniformOfFintype_apply]
        · intro i _ hne
          have hne' : i.val ≠ j₀ := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmain_enn :
          (dQ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (D.failRate A_g k q₀.1) ≤
          ((uniformList sJ).bind fun wj =>
            (uniformList sX).bind fun wx =>
              (ProbComp.eval (A_g k (D.candOWF k (wy ++ wr ++ wj ++ wx)))).map fun w' =>
                decide (w'.length = D.s.eval k ∧
                  D.candOWF k w' = D.candOWF k (wy ++ wr ++ wj ++ wx))) false := by
        have h1 : (dQ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (D.failRate A_g k q₀.1) =
            ∑' wj : List Bool,
              (if boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀ then
                uniformList sJ wj else 0) * ENNReal.ofReal (D.failRate A_g k q₀.1) := by
          rw [ENNReal.tsum_mul_right, ← hprob_j₀, PMF.map_apply]
          congr 1; refine tsum_congr fun wj => ?_
          by_cases h : boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀ <;> simp [h]
        rw [h1, PMF.bind_apply]
        refine tsum_le_tsum (f := fun wj => _) (g := fun wj => _) fun wj => ?_
        by_cases hwj0 : uniformList sJ wj = 0
        · simp [hwj0]
        · by_cases hj : boundedBinaryValue dQ (wj.take (Nat.log 2 Qk + 1)) = j₀
          · simp only [hj, ↓reduceIte]
            gcongr
            have hleR := hwj_step wj ((PMF.mem_support_iff _ _).mpr hwj0) hj
            exact (ENNReal.ofReal_le_ofReal hleR).trans (ENNReal.ofReal_toReal_le)
          · simp [hj]
      have hmain_R := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hmain_enn
      have hfr_nn : 0 ≤ D.failRate A_g k q₀.1 := by
        rw [← D.failTrial_true_eq_failRate]; exact ENNReal.toReal_nonneg
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hfr_nn] at hmain_R
      have hdQ_pos : (0 : ℝ) < (dQ : ℝ) := Nat.cast_pos.mpr (dyadicSize_pos Qk)
      calc (1 : ℝ) / ((dQ : ℝ) * (2 * (pMk : ℝ)))
          = (dQ : ℝ)⁻¹ * (1 / (2 * (pMk : ℝ))) := by field_simp [hdQ_pos.ne']
        _ ≤ (dQ : ℝ)⁻¹ * D.failRate A_g k q₀.1 :=
            mul_le_mul_of_nonneg_left hfail_q₀ (inv_nonneg.mpr hdQ_pos.le)
        _ ≤ _ := hmain_R
    · rw [ite_eq_right hbad]
      exact ENNReal.toReal_nonneg
  have hbad_eq :
      ((uniformList L).bind fun y =>
        (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
          decide (badPred y r)) true =
      ((uniformList sY).bind fun wy =>
        (uniformList sR).map fun wr =>
          decide (badPred (wy.take L) (wr.take (D.R_amp.coinPoly.eval (D.K (wy.take L)).length))))
        true := by
    have htakeY : (uniformList sY).map (List.take L) = uniformList L :=
      s2_uniformList_take_eq (D.hsY k)
    rw [← htakeY, PMF.bind_map]
    refine congrArg (fun p => p true) (s2_bind_congr_support _ _ _ fun wy hwy => ?_)
    have hwyLen : wy.length = sY := length_of_mem_support_uniformList hwy
    have hyLen : (wy.take L).length = L := by rw [List.length_take, hwyLen]; have := D.hsY k; omega
    have htakeR := s2_uniformList_take_eq (D.sR_ge hyLen)
    dsimp only [Function.comp_apply]
    rw [← htakeR, PMF.map_comp]
    rfl
  have havg_enn :
      ENNReal.ofReal ((1 : ℝ) / ((dQ : ℝ) * (2 * (pMk : ℝ)))) *
        (((uniformList sY).bind fun wy =>
          (uniformList sR).map fun wr =>
            decide (badPred (wy.take L)
              (wr.take (D.R_amp.coinPoly.eval (D.K (wy.take L)).length)))) true) ≤
      ((uniformList (D.s.eval k)).bind fun w =>
        (ProbComp.eval (A_g k (D.candOWF k w))).map fun w' =>
          decide (w'.length = D.s.eval k ∧ D.candOWF k w' = D.candOWF k w)) false := by
    rw [hsplit]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.bind_apply, PMF.map_apply, Function.comp_def]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum (f := fun wy => _) (g := fun wy => _) fun wy => ?_
    dsimp only
    by_cases hwy0 : uniformList sY wy = 0
    · simp [hwy0]
    · rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
      gcongr
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum (f := fun wr => _) (g := fun wr => _) fun wr => ?_
      dsimp only
      by_cases hwr0 : uniformList sR wr = 0
      · simp [hwr0]
      · have hleR := hinner_ge wy ((PMF.mem_support_iff _ _).mpr hwy0) wr
          ((PMF.mem_support_iff _ _).mpr hwr0)
        dsimp only at hleR
        by_cases hbad : badPred (wy.take L)
            (wr.take (D.R_amp.coinPoly.eval (D.K (wy.take L)).length))
        · simp only [hbad, decide_true, ↓reduceIte, mul_comm (ENNReal.ofReal _)]
          gcongr
          rw [ite_eq_left hbad] at hleR
          have h2 : ENNReal.ofReal (1 / ((dQ : ℝ) * (2 * (pMk : ℝ)))) ≤
              ((uniformList sJ).bind fun wj =>
                (uniformList sX).bind fun wx =>
                  (ProbComp.eval (A_g k (D.candOWF k (wy ++ wr ++ wj ++ wx)))).map fun w' =>
                    decide (w'.length = D.s.eval k ∧
                      D.candOWF k w' = D.candOWF k (wy ++ wr ++ wj ++ wx))) false :=
            (ENNReal.ofReal_le_ofReal hleR).trans ENNReal.ofReal_toReal_le
          simpa only [PMF.bind_apply, PMF.map_apply] using h2
        · simp [hbad]
  have havg_R := ENNReal.toReal_mono (PMF.apply_ne_top _ _) havg_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hbad_eq, ← hfail_pmf] at havg_R
  have hdQ_le : (dQ : ℝ) ≤ 2 * (Qk : ℝ) := by
    have h1 : dQ ≤ 2 * Qk := by
      unfold dQ dyadicSize
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (D.Q_pos k).ne')
    exact_mod_cast h1
  have hQ_pos : (0 : ℝ) < (Qk : ℝ) := Nat.cast_pos.mpr (D.Q_pos k)
  have hpM_pos : (0 : ℝ) < (pMk : ℝ) := Nat.cast_pos.mpr (D.pMax_pos k)
  have hdQ_pos : (0 : ℝ) < (dQ : ℝ) := Nat.cast_pos.mpr (dyadicSize_pos Qk)
  have hprod_pos : (0 : ℝ) < (dQ : ℝ) * (2 * (pMk : ℝ)) := by positivity
  have hstep1 :
      (((uniformList L).bind fun y =>
        (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
          decide (badPred y r)) true).toReal ≤
      ((dQ : ℝ) * (2 * (pMk : ℝ))) *
        (1 - invertSuccessProb (D.candOWF k) (D.s.eval k)
          (fun out => ProbComp.eval (A_g k out))) := by
    have hmul := mul_le_mul_of_nonneg_left havg_R hprod_pos.le
    have hcancel : ((dQ : ℝ) * (2 * (pMk : ℝ))) * (1 / ((dQ : ℝ) * (2 * (pMk : ℝ)))) = 1 := by
      field_simp [hprod_pos.ne']
    linarith [show ((dQ : ℝ) * (2 * (pMk : ℝ))) * (1 / ((dQ : ℝ) * (2 * (pMk : ℝ))) *
        (((uniformList L).bind fun y =>
          (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true).toReal) =
        (((uniformList L).bind fun y =>
          (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true).toReal by rw [← mul_assoc, hcancel, one_mul]]
  have hstep2 :
      ((dQ : ℝ) * (2 * (pMk : ℝ))) *
        (1 - invertSuccessProb (D.candOWF k) (D.s.eval k) (fun out => ProbComp.eval (A_g k out))) ≤
      ((dQ : ℝ) * (2 * (pMk : ℝ))) * (1 / (((256 * Qk * pMk : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hfail.le hprod_pos.le
  have hstep3 :
      ((dQ : ℝ) * (2 * (pMk : ℝ))) * (1 / (((256 * Qk * pMk : ℕ) : ℝ))) ≤ 1 / 64 := by
    have hcast : ((256 * Qk * pMk : ℕ) : ℝ) = 256 * (Qk : ℝ) * (pMk : ℝ) := by push_cast; ring
    rw [hcast, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

/-! ### Uniform PPT avoider for the stretched HSG of `aiPRG f p` -/

/-- Empirical threshold test checking whether `failRate k z` is below `3 / (4 p(n(|z|)))`. -/
private noncomputable def Stage2Data.testGood {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) (z : List Bool) : ProbComp Bool :=
  let conf := Nat.log 2 (D.Q.eval k) + 7
  let invTol := 4 * p.eval (f.inputLen z.length)
  OracleComp.testProbabilityLT ((conf + 1) * invTol ^ 2) 3 invTol (D.failTrial A_g k z)

private theorem Stage2Data.testGood_isPPTOn {f p R} (D : Stage2Data f p R)
    {A_g : ℕ → List Bool → ProbComp (List Bool)} (hAg : IsPPT encBits A_g) :
    IsPPTOn (encPair encUnary encBits) encBool (fun q => D.testGood A_g q.1 q.2) := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hz := ComputableInPolyTime.snd encUnary encBits
  have hQ := (ComputableInPolyTime.unary_eval D.Q).comp hk
  have hconf := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp hQ) (ComputableInPolyTime.const 7)
  have hfin := f.inputLen_poly.comp ((ComputableInPolyTime.length encBool).comp hz)
  have hp := (ComputableInPolyTime.unary_eval p).comp hfin
  have hinvTol := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hp
  have hcnt := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_succ.comp hconf)
    (ComputableInPolyTime.unary_mul' hinvTol hinvTol)
  have hcnt' : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        (Nat.log 2 (D.Q.eval q.1) + 7 + 1) * (4 * p.eval (f.inputLen q.2.length)) ^ 2)
      (encPair encUnary encBits) encUnary :=
    hcnt.of_enc_eq fun q => congrArg encUnary (by simp [sq])
  exact (D.failTrial_isPPTOn hAg).testProbabilityLT hcnt' (ComputableInPolyTime.const 3) hinvTol

private theorem Stage2Data.testGood_bounds {f p R} (D : Stage2Data f p R)
    (hp : ∀ n, 0 < p.eval n) (A_g : ℕ → List Bool → ProbComp (List Bool))
    (k : ℕ) (z : List Bool) :
    (1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ) < D.failRate A_g k z →
      (ProbComp.eval (D.testGood A_g k z) true).toReal ≤ 1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) ∧
    (D.failRate A_g k z < 1 / (2 * ((p.eval (f.inputLen z.length) : ℕ) : ℝ)) →
      (ProbComp.eval (D.testGood A_g k z) false).toReal ≤ 1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) := by
  set pv : ℕ := p.eval (f.inputLen z.length)
  have hpv_pos : 0 < pv := hp _
  have hpvR : (0 : ℝ) < (pv : ℝ) := Nat.cast_pos.mpr hpv_pos
  have htol_pos : 0 < 4 * pv := by omega
  have hlow : 1 / (2 * (pv : ℝ)) ≤ (3 : ℝ) / ((4 * pv : ℕ) : ℝ) - 1 / ((4 * pv : ℕ) : ℝ) := by
    push_cast; field_simp [hpvR.ne']; linarith
  have hup : (3 : ℝ) / ((4 * pv : ℕ) : ℝ) + 1 / ((4 * pv : ℕ) : ℝ) ≤ 1 / (pv : ℝ) := by
    push_cast; field_simp [hpvR.ne']; linarith
  have herr := ProbComp.testProbabilityLT_error_pow_of_bounds
    (Nat.log 2 (D.Q.eval k) + 7) (4 * pv) 3 (4 * pv) htol_pos htol_pos
    (D.failTrial A_g k z) hlow hup
  have hpow : (1 / 2 : ℝ) ^ (Nat.log 2 (D.Q.eval k) + 7) ≤ 1 / (64 * ((D.Q.eval k : ℕ) : ℝ)) := by
    rw [one_div_pow]
    have hQkPos : (0 : ℝ) < ((D.Q.eval k : ℕ) : ℝ) := Nat.cast_pos.mpr (D.Q_pos k)
    apply one_div_le_one_div_of_le (by positivity)
    have hlog : D.Q.eval k < 2 ^ (Nat.log 2 (D.Q.eval k) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (D.Q.eval k)
    have hlogR : ((D.Q.eval k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (D.Q.eval k) + 1) := by
      exact_mod_cast hlog.le
    calc 64 * ((D.Q.eval k : ℕ) : ℝ)
        ≤ 64 * (2 : ℝ) ^ (Nat.log 2 (D.Q.eval k) + 1) := by nlinarith
      _ = (2 : ℝ) ^ (Nat.log 2 (D.Q.eval k) + 7) := by rw [pow_add]; ring
  constructor
  · intro hbad
    have hsub : ({true} : Set Bool) ⊆ {below | ¬ if below then
        (ProbComp.eval (D.failTrial A_g k z) true).toReal ≤ 1 / (pv : ℝ)
        else 1 / (2 * (pv : ℝ)) ≤ (ProbComp.eval (D.failTrial A_g k z) true).toReal} := by
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      simp only [Set.mem_ofPred_eq, ite_true, D.failTrial_true_eq_failRate]
      linarith
    have hle : (ProbComp.eval (D.testGood A_g k z) true).toReal ≤
        ((ProbComp.eval (D.testGood A_g k z)).toOuterMeasure
          {below | ¬ if below then
            (ProbComp.eval (D.failTrial A_g k z) true).toReal ≤ 1 / (pv : ℝ)
            else 1 / (2 * (pv : ℝ)) ≤
              (ProbComp.eval (D.failTrial A_g k z) true).toReal}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact PMF.toOuterMeasure_toReal_mono _ hsub
    exact hle.trans (herr.trans hpow)
  · intro hsg
    have hsub : ({false} : Set Bool) ⊆ {below | ¬ if below then
        (ProbComp.eval (D.failTrial A_g k z) true).toReal ≤ 1 / (pv : ℝ)
        else 1 / (2 * (pv : ℝ)) ≤ (ProbComp.eval (D.failTrial A_g k z) true).toReal} := by
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, D.failTrial_true_eq_failRate]
      linarith
    have hle : (ProbComp.eval (D.testGood A_g k z) false).toReal ≤
        ((ProbComp.eval (D.testGood A_g k z)).toOuterMeasure
          {below | ¬ if below then
            (ProbComp.eval (D.failTrial A_g k z) true).toReal ≤ 1 / (pv : ℝ)
            else 1 / (2 * (pv : ℝ)) ≤
              (ProbComp.eval (D.failTrial A_g k z) true).toReal}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact PMF.toOuterMeasure_toReal_mono _ hsub
    exact hle.trans (herr.trans hpow)

/-- Uniform PPT avoider `B` for `hsgEval (aiPRG f p)` built from `A_g`. -/
private noncomputable def Stage2Data.avoider {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (y : List Bool) : ProbComp Bool := do
  let k := s2_findHSGK (aiPRG f p) y
  let r ← BitString.sampleList (D.R_amp.coinPoly.eval (D.K y).length)
  let qs := D.R_amp.queryGen (D.K y, r)
  let checks ← qs.mapM (fun q => D.testGood A_g k q.1)
  let ans ← qs.mapM (fun q => D.invFromAg A_g k q.1 q.2)
  pure (checks.all id && !(D.R_amp.combine ((D.K y, r), ans)))

private theorem Stage2Data.avoider_isPPTOn {f p R} (D : Stage2Data f p R)
    {A_g : ℕ → List Bool → ProbComp (List Bool)} (hAg : IsPPT encBits A_g) :
    IsPPTOn encBits encBool (D.avoider A_g) := by
  have hrLen : ComputableInPolyTime (fun y : List Bool => D.R_amp.coinPoly.eval (D.K y).length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_eval D.R_amp.coinPoly).comp
      ((ComputableInPolyTime.length encBool).comp D.hK_poly)
  have hstep1 : IsPPTOn encBits (encPair encBits encBits)
      (fun y => (fun r => (y, r)) <$>
        BitString.sampleList (D.R_amp.coinPoly.eval (D.K y).length)) :=
    hrLen.sampleList.keep_input
  let eYR := encPair encBits encBits
  let eQ := encPair encBits encBits
  have hy1 := ComputableInPolyTime.fst encBits encBits
  have hr1 := ComputableInPolyTime.snd encBits encBits
  have hqs1 : ComputableInPolyTime
      (fun yr : List Bool × List Bool => D.R_amp.queryGen (D.K yr.1, yr.2))
      eYR (encList eQ) :=
    D.R_amp.queryGen_polyTime.comp ((D.hK_poly.comp hy1).prod hr1)
  have htest_step : IsPPTOn (encPair eYR eQ) encBool
      (fun pair => D.testGood A_g (s2_findHSGK (aiPRG f p) pair.1.1) pair.2.1) := by
    have hp1 := ComputableInPolyTime.fst eYR eQ
    have hq := ComputableInPolyTime.snd eYR eQ
    have hk := (s2_findHSGK_polyTime (aiPRG f p)).comp (hy1.comp hp1)
    exact ((D.testGood_isPPTOn hAg).preprocess (hk.prod hq.fst')).congr fun _ => rfl
  have hchecks : IsPPTOn eYR (encList encBool)
      (fun yr => (D.R_amp.queryGen (D.K yr.1, yr.2)).mapM
        (fun q => D.testGood A_g (s2_findHSGK (aiPRG f p) yr.1) q.1)) :=
    IsPPTOn.mapMWith htest_step hqs1
  have hstep2 : IsPPTOn encBits (encPair eYR (encList encBool))
      (fun y => do
        let yr ← (fun r => (y, r)) <$>
          BitString.sampleList (D.R_amp.coinPoly.eval (D.K y).length)
        (fun checks => (yr, checks)) <$> (D.R_amp.queryGen (D.K yr.1, yr.2)).mapM
          (fun q => D.testGood A_g (s2_findHSGK (aiPRG f p) yr.1) q.1)) :=
    hstep1.bind hchecks.keep_input
  let eYRC := encPair eYR (encList encBool)
  have hqs2 : ComputableInPolyTime
      (fun yrc : (List Bool × List Bool) × List Bool => D.R_amp.queryGen (D.K yrc.1.1, yrc.1.2))
      eYRC (encList eQ) :=
    hqs1.comp (ComputableInPolyTime.fst eYR (encList encBool))
  have hinv_step : IsPPTOn (encPair eYRC eQ) encBits
      (fun pair => D.invFromAg A_g (s2_findHSGK (aiPRG f p) pair.1.1.1) pair.2.1 pair.2.2) := by
    have hp1 := ComputableInPolyTime.fst eYRC eQ
    have hq := ComputableInPolyTime.snd eYRC eQ
    have hk := (s2_findHSGK_polyTime (aiPRG f p)).comp
      (hy1.comp ((ComputableInPolyTime.fst eYR (encList encBool)).comp hp1))
    exact ((D.invFromAg_isPPTOn hAg).preprocess (hk.prod hq)).congr fun _ => rfl
  have hans : IsPPTOn eYRC (encList encBits)
      (fun yrc => (D.R_amp.queryGen (D.K yrc.1.1, yrc.1.2)).mapM
        (fun q => D.invFromAg A_g (s2_findHSGK (aiPRG f p) yrc.1.1) q.1 q.2)) :=
    IsPPTOn.mapMWith hinv_step hqs2
  have hstep3 := hstep2.bind hans.keep_input
  have hpost : ComputableInPolyTime
      (fun state : ((List Bool × List Bool) × List Bool) × List (List Bool) =>
        state.1.2.all id && !(D.R_amp.combine ((D.K state.1.1.1, state.1.1.2), state.2)))
      (encPair eYRC (encList encBits)) encBool := by
    have hs1 := ComputableInPolyTime.fst eYRC (encList encBits)
    have hans' := ComputableInPolyTime.snd eYRC (encList encBits)
    have hyr' := (ComputableInPolyTime.fst eYR (encList encBool)).comp hs1
    have hchk' := (ComputableInPolyTime.snd eYR (encList encBool)).comp hs1
    have hall : ComputableInPolyTime
        (fun state : ((List Bool × List Bool) × List Bool) × List (List Bool) =>
          state.1.2.all id)
        (encPair eYRC (encList encBits)) encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.snd (encPair eYRC (encList encBits)) encBool)
        ComputableInPolyTime.id' hchk'
    have hcomb := D.R_amp.combine_polyTime.comp
      (((D.hK_poly.comp (hy1.comp hyr')).prod (hr1.comp hyr')).prod hans')
    exact ComputableInPolyTime.bool_and' hall (ComputableInPolyTime.bool_not.comp hcomb)
  exact (hstep3.map hpost).congr fun y => by
    simp [Stage2Data.avoider, ProbComp.eval_bind, ProbComp.eval_map]

/-- Hybrid oracle agreeing with `D.invFromAg A_g k` on good auxiliary inputs `z` and using an
exact preimage on bad `z`. -/
private noncomputable def Stage2Data.hybridInvOracle {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ)
    (q : List Bool × List Bool) : PMF (List Bool) := by
  classical
  exact if D.failRate A_g k q.1 ≤ 1 / ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ) then
    ProbComp.eval (D.invFromAg A_g k q.1 q.2)
  else
    if h : ∃ x : List Bool, x.length = f.inputLen q.1.length ∧ f.eval q.1 x = q.2 then
      PMF.pure (Classical.choose h)
    else
      PMF.pure (List.replicate (f.inputLen q.1.length) false)

private theorem Stage2Data.hybridInvOracle_inverts {f p R} (D : Stage2Data f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k : ℕ) :
    InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) (D.hybridInvOracle A_g k) := by
  classical
  intro z
  rw [invertSuccessProb_eq]
  by_cases hgood : D.failRate A_g k z ≤ 1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ)
  · have heq : ∀ y, D.hybridInvOracle A_g k (z, y) = ProbComp.eval (D.invFromAg A_g k z y) := by
      intro y; simp only [Stage2Data.hybridInvOracle, hgood, ↓reduceIte]
    simp_rw [heq]
    simp only [Stage2Data.failRate_eq, invertSuccessProb_eq] at hgood
    linarith
  · have h1 : (((uniformList (f.inputLen z.length)).bind fun x =>
        (D.hybridInvOracle A_g k (z, f.eval z x)).map fun x' =>
          decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x))
        true).toReal = 1 := by
      have hpure : ((uniformList (f.inputLen z.length)).bind fun x =>
          (D.hybridInvOracle A_g k (z, f.eval z x)).map fun x' =>
            decide (x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x)) =
          PMF.pure true := by
        trans (uniformList (f.inputLen z.length)).bind fun _ => PMF.pure true
        · refine s2_bind_congr_support _ _ _ fun x hx => ?_
          have hxLen : x.length = f.inputLen z.length := length_of_mem_support_uniformList hx
          have hex : ∃ u : List Bool, u.length = f.inputLen z.length ∧ f.eval z u = f.eval z x :=
            ⟨x, hxLen, rfl⟩
          simp only [Stage2Data.hybridInvOracle, hgood, ↓reduceIte, hex]
          have hch := Classical.choose_spec hex
          simp [hch]
        · exact PMF.bind_const _ _
      rw [hpure, PMF.pure_apply]; simp
    rw [h1]
    have hnn : (0 : ℝ) ≤ 1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ) := by positivity
    linarith

private theorem Stage2Data.avoider_avoids {f p R} (D : Stage2Data f p R)
    (hp : ∀ n, 0 < p.eval n) {L : Set (List Bool)}
    (hK_iff : ∀ y, y ∈ ImageLang (aiPRG f p) ↔ D.K y ∈ L)
    (hR : IsNonadaptiveBBReductionToInvert L f p R)
    (A_g : ℕ → List Bool → ProbComp (List Bool)) (k₀ : ℕ)
    (hA_inv : ∀ k ≥ k₀,
      1 - invertSuccessProb (D.candOWF k) (D.s.eval k) (fun out => ProbComp.eval (A_g k out)) <
        1 / (((256 * D.Q.eval k * D.pMax.eval k : ℕ) : ℝ))) :
    AvoidsStretchedHSGFrom (aiPRG f p) k₀ (3 / 4) (fun y => ProbComp.eval (D.avoider A_g y)) := by
  classical
  have hstretch := aiPRG_strict_stretch f p
  intro k hk
  let Ostar := D.hybridInvOracle A_g k
  have hdecO : R.DecidesWithOracle Ostar L := hR Ostar (D.hybridInvOracle_inverts A_g k)
  have hamp_err : ∀ x,
      (x ∈ L → (D.R_amp.eval Ostar x false).toReal ≤ 1 / 64) ∧
      (x ∉ L → (D.R_amp.eval Ostar x true).toReal ≤ 1 / 64) :=
    fun x => R.majorityAmp_error_le ([], []) D.qB (fun u r hr => (D.hqB u r hr).1) hdecO x
  have hQ_pos : (0 : ℝ) < ((D.Q.eval k : ℕ) : ℝ) := Nat.cast_pos.mpr (D.Q_pos k)
  have hQ_ge1 : (1 : ℝ) ≤ ((D.Q.eval k : ℕ) : ℝ) := Nat.one_le_cast.mpr (D.Q_pos k)
  have havoider_eval : ∀ y : List Bool, y.length = hsgOutputLen (aiPRG f p) k →
      ProbComp.eval (D.avoider A_g y) =
        (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).bind fun r =>
          let qs := D.R_amp.queryGen (D.K y, r)
          ((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map fun bs => bs.all id).bind
            fun ok =>
              ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
                fun ans => D.R_amp.combine ((D.K y, r), ans)).map fun dec => ok && !dec := by
    intro y hy
    simp only [Stage2Data.avoider, s2_findHSGK_eq (aiPRG f p) hy, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, s2_eval_mapM_eq_sampleAnswers]
    refine s2_bind_congr_support _ _ _ fun r _ => ?_
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  constructor
  · intro seed hseed
    set y := hsgEval (aiPRG f p) k seed
    have hyLen : y.length = hsgOutputLen (aiPRG f p) k :=
      hsgEval_length (aiPRG f p) hstretch k seed hseed
    have hyImg : y ∈ ImageLang (aiPRG f p) := ⟨k, hyLen, seed, hseed, rfl⟩
    have hKyL : D.K y ∈ L := (hK_iff y).mp hyImg
    have htrue_le : (ProbComp.eval (D.avoider A_g y) true).toReal ≤ 1 / 3 := by
      have hpoint : ∀ r ∈ (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).support,
          let qs := D.R_amp.queryGen (D.K y, r)
          ((((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map fun bs =>
              bs.all id).bind fun ok =>
            ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
              fun ans => D.R_amp.combine ((D.K y, r), ans)).map
              fun dec => ok && !dec) true).toReal ≤
          1 / 64 +
            ((sampleAnswers Ostar qs).map (fun ans => D.R_amp.combine ((D.K y, r), ans))
              false).toReal := by
        intro r _
        dsimp only
        set qs := D.R_amp.queryGen (D.K y, r)
        rw [s2_bind_and_not_true_eq]
        by_cases hall : ∀ q ∈ qs,
            D.failRate A_g k q.1 ≤ 1 / ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ)
        · have hsam : sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs =
              sampleAnswers Ostar qs :=
            sampleAnswers_congr fun q hq => by
              simp only [Ostar, Stage2Data.hybridInvOracle, hall q hq, ↓reduceIte]
          rw [hsam]
          have hle1 : (((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map
              fun bs => bs.all id) true).toReal ≤ 1 :=
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
          have hnn : 0 ≤ ((sampleAnswers Ostar qs).map
              (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal := ENNReal.toReal_nonneg
          nlinarith
        · push Not at hall
          rcases hall with ⟨q₀, hq₀_mem, hq₀_bad⟩
          have htest := (D.testGood_bounds hp A_g k q₀.1).1 hq₀_bad
          have hmem_le := s2_mapM_all_true_le_mem
            (fun q : List Bool × List Bool => D.testGood A_g k q.1) qs hq₀_mem
          have hle164 : (((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map
              fun bs => bs.all id) true).toReal ≤ 1 / 64 := by
            refine hmem_le.trans (htest.trans ?_)
            exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          have hle1 : ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
              (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal ≤ 1 :=
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
          have hnn1 : 0 ≤ (((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map
              fun bs => bs.all id) true).toReal := ENNReal.toReal_nonneg
          have hnn2 : 0 ≤ ((sampleAnswers Ostar qs).map
              (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal := ENNReal.toReal_nonneg
          nlinarith
      set cR := D.R_amp.coinPoly.eval (D.K y).length
      have havg_enn : ProbComp.eval (D.avoider A_g y) true ≤
          ENNReal.ofReal (1 / 64) + D.R_amp.eval Ostar (D.K y) false := by
        rw [havoider_eval y hyLen, NonadaptiveOraclePPT.eval_eq, PMF.bind_apply, PMF.bind_apply]
        have h164 : ENNReal.ofReal (1 / 64) =
            ∑' r : List Bool, uniformList cR r * ENNReal.ofReal (1 / 64) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [h164, ← tsum_add]
        refine tsum_le_tsum (f := fun r => _) (g := fun r => _) fun r => ?_
        dsimp only
        change uniformList cR r * _ ≤ uniformList cR r * _ + uniformList cR r * _
        by_cases hr0 : uniformList cR r = 0
        · simp [hr0]
        · rw [← mul_add]
          gcongr
          have hpt := hpoint r ((PMF.mem_support_iff _ _).mpr hr0)
          have hnn : 0 ≤ ((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
              (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal := ENNReal.toReal_nonneg
          calc _ = ENNReal.ofReal ((((ProbComp.eval ((D.R_amp.queryGen (D.K y, r)).mapM
                    fun q => D.testGood A_g k q.1)).map fun bs => bs.all id).bind fun ok =>
                  ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2))
                    (D.R_amp.queryGen (D.K y, r))).map
                    fun ans => D.R_amp.combine ((D.K y, r), ans)).map fun dec => ok && !dec)
                  true).toReal := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
            _ ≤ ENNReal.ofReal (1 / 64 + ((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                  (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal) :=
                ENNReal.ofReal_le_ofReal hpt
            _ = ENNReal.ofReal (1 / 64) +
                ENNReal.ofReal (((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                  (fun ans => D.R_amp.combine ((D.K y, r), ans)) false).toReal) :=
                ENNReal.ofReal_add (by norm_num) hnn
            _ = ENNReal.ofReal (1 / 64) +
                ((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                  (fun ans => D.R_amp.combine ((D.K y, r), ans)) false) := by
                rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      have havg_R := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, PMF.apply_ne_top _ _⟩) havg_enn
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _),
        ENNReal.toReal_ofReal (by norm_num)] at havg_R
      have hRerr := (hamp_err (D.K y)).1 hKyL
      linarith
    have hsum := s2_bool_pmf_toReal_add (ProbComp.eval (D.avoider A_g y))
    linarith
  · apply s2_markov_avoider_from_avg_false
    set Llen := hsgOutputLen (aiPRG f p) k
    let badPred (y r : List Bool) : Prop :=
      ∃ q ∈ D.R_amp.queryGen (D.K y, r),
        ¬ D.failRate A_g k q.1 < 1 / (2 * ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ))
    have hpt_y : ∀ y ∈ (uniformList Llen).support,
        (ProbComp.eval (D.avoider A_g y) false).toReal ≤
          (if y ∈ ImageLang (aiPRG f p) then (1 : ℝ) else 0) +
          (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true).toReal +
          1 / 64 + 1 / 64 := by
      intro y hy
      have hyLen : y.length = Llen := length_of_mem_support_uniformList hy
      by_cases hyImg : y ∈ ImageLang (aiPRG f p)
      · rw [ite_eq_left hyImg]
        have hle1 : (ProbComp.eval (D.avoider A_g y) false).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
        have hnn : 0 ≤ (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true).toReal := ENNReal.toReal_nonneg
        linarith
      · rw [ite_eq_right hyImg, zero_add]
        have hKyNotL : D.K y ∉ L := fun h => hyImg ((hK_iff y).mpr h)
        set cR := D.R_amp.coinPoly.eval (D.K y).length
        have hpt_r : ∀ r ∈ (uniformList cR).support,
            let qs := D.R_amp.queryGen (D.K y, r)
            ((((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map fun bs =>
                bs.all id).bind fun ok =>
              ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
                fun ans => D.R_amp.combine ((D.K y, r), ans)).map fun dec => ok && !dec)
              false).toReal ≤
            (if badPred y r then (1 : ℝ) else 0) + 1 / 64 +
              ((sampleAnswers Ostar qs).map (fun ans => D.R_amp.combine ((D.K y, r), ans))
                true).toReal := by
          intro r hr
          have hrLen : r.length = cR := length_of_mem_support_uniformList hr
          dsimp only
          set qs := D.R_amp.queryGen (D.K y, r)
          by_cases hbad : badPred y r
          · rw [ite_eq_left hbad]
            have hle1 : ((((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map
                fun bs => bs.all id).bind fun ok =>
              ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
                fun ans => D.R_amp.combine ((D.K y, r), ans)).map fun dec => ok && !dec)
                false).toReal ≤ 1 :=
              (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans (by simp)
            have hnn : 0 ≤ ((sampleAnswers Ostar qs).map
                (fun ans => D.R_amp.combine ((D.K y, r), ans)) true).toReal := ENNReal.toReal_nonneg
            linarith
          · rw [ite_eq_right hbad, zero_add]
            have hsg : ∀ q ∈ qs,
                D.failRate A_g k q.1 < 1 / (2 * ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ)) := by
              intro q hq; by_contra h; exact hbad ⟨q, hq, h⟩
            have hgood : ∀ q ∈ qs,
                D.failRate A_g k q.1 ≤ 1 / ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ) := by
              intro q hq
              have h1 := hsg q hq
              have hpv : (0 : ℝ) < ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (hp _)
              have h2 : 1 / (2 * ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ)) ≤
                  1 / ((p.eval (f.inputLen q.1.length) : ℕ) : ℝ) :=
                one_div_le_one_div_of_le hpv (by linarith)
              linarith
            have hsam : sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs =
                sampleAnswers Ostar qs :=
              sampleAnswers_congr fun q hq => by
                simp only [Ostar, Stage2Data.hybridInvOracle, hgood q hq, ↓reduceIte]
            have hchecks_le : (((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map
                fun bs => bs.all id) false).toReal ≤ 1 / 64 := by
              have hsum := s2_mapM_all_false_le_sum (fun q : List Bool × List Bool =>
                D.testGood A_g k q.1) qs
              have hbound_each :
                  (qs.map fun q => (ProbComp.eval (D.testGood A_g k q.1) false).toReal).sum ≤
                  (qs.length : ℝ) * (1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) := by
                have hconst : (qs.length : ℝ) * (1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) =
                    (qs.map fun _ => (1 : ℝ) / (64 * ((D.Q.eval k : ℕ) : ℝ))).sum := by
                  simp [List.sum_replicate]
                rw [hconst]
                have hle : ∀ l : List (List Bool × List Bool),
                    (∀ q ∈ l, (ProbComp.eval (D.testGood A_g k q.1) false).toReal ≤
                      1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) →
                    (l.map fun q => (ProbComp.eval (D.testGood A_g k q.1) false).toReal).sum ≤
                    (l.map fun _ => (1 : ℝ) / (64 * ((D.Q.eval k : ℕ) : ℝ))).sum := by
                  intro l hl
                  induction l with
                  | nil => simp
                  | cons q l ih =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_le_add (hl q (List.mem_cons_self ..))
                      (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
                exact hle qs fun q hq => (D.testGood_bounds hp A_g k q.1).2 (hsg q hq)
              have hqlenR : (qs.length : ℝ) ≤ ((D.Q.eval k : ℕ) : ℝ) := by
                exact_mod_cast D.queryLen_le_Q hyLen hrLen
              have hprod_le : (qs.length : ℝ) * (1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) ≤ 1 / 64 := by
                calc (qs.length : ℝ) * (1 / (64 * ((D.Q.eval k : ℕ) : ℝ)))
                    ≤ ((D.Q.eval k : ℕ) : ℝ) * (1 / (64 * ((D.Q.eval k : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_right hqlenR (by positivity)
                  _ = 1 / 64 := by field_simp [hQ_pos.ne']
              exact hsum.trans (hbound_each.trans hprod_le)
            have hba := s2_bind_and_not_false_le
              ((ProbComp.eval (qs.mapM fun q => D.testGood A_g k q.1)).map fun bs => bs.all id)
              ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2)) qs).map
                fun ans => D.R_amp.combine ((D.K y, r), ans))
            rw [hsam] at hba ⊢
            linarith
        have havg_r : ProbComp.eval (D.avoider A_g y) false ≤
            ((uniformList cR).map fun r => decide (badPred y r)) true +
              ENNReal.ofReal (1 / 64) + D.R_amp.eval Ostar (D.K y) true := by
          rw [havoider_eval y hyLen, NonadaptiveOraclePPT.eval_eq, PMF.bind_apply, PMF.bind_apply,
            PMF.map_apply]
          have h164 : ENNReal.ofReal (1 / 64) =
              ∑' r : List Bool, uniformList cR r * ENNReal.ofReal (1 / 64) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [h164, ← tsum_add, ← tsum_add]
          refine tsum_le_tsum (f := fun r => _) (g := fun r => _) fun r => ?_
          dsimp only
          change uniformList cR r * _ ≤ _ + uniformList cR r * _ + uniformList cR r * _
          by_cases hr0 : uniformList cR r = 0
          · simp [hr0]
          · have hpt := hpt_r r ((PMF.mem_support_iff _ _).mpr hr0)
            have hind_eq :
                @ite ℝ≥0∞ (true = decide (badPred y r)) (Classical.propDecidable _)
                  (uniformList cR r) 0 =
                uniformList cR r * ENNReal.ofReal (if badPred y r then 1 else 0) := by
              by_cases h : badPred y r <;> simp [h]
            rw [hind_eq, ← mul_add, ← mul_add]
            gcongr
            have hnn1 : 0 ≤ (if badPred y r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            have hnn2 : 0 ≤ ((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                (fun ans => D.R_amp.combine ((D.K y, r), ans)) true).toReal := ENNReal.toReal_nonneg
            calc _ = ENNReal.ofReal ((((ProbComp.eval ((D.R_amp.queryGen (D.K y, r)).mapM
                      fun q => D.testGood A_g k q.1)).map fun bs => bs.all id).bind fun ok =>
                    ((sampleAnswers (fun q => ProbComp.eval (D.invFromAg A_g k q.1 q.2))
                      (D.R_amp.queryGen (D.K y, r))).map
                      fun ans => D.R_amp.combine ((D.K y, r), ans)).map fun dec => ok && !dec)
                    false).toReal := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
              _ ≤ ENNReal.ofReal ((if badPred y r then (1 : ℝ) else 0) + 1 / 64 +
                    ((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                      (fun ans => D.R_amp.combine ((D.K y, r), ans)) true).toReal) :=
                  ENNReal.ofReal_le_ofReal hpt
              _ = ENNReal.ofReal (if badPred y r then (1 : ℝ) else 0) + ENNReal.ofReal (1 / 64) +
                  ENNReal.ofReal (((sampleAnswers Ostar (D.R_amp.queryGen (D.K y, r))).map
                    (fun ans => D.R_amp.combine ((D.K y, r), ans)) true).toReal) := by
                  rw [ENNReal.ofReal_add (by linarith) hnn2, ENNReal.ofReal_add hnn1 (by norm_num)]
              _ = _ := by rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        have hne1 : ((uniformList cR).map fun r => decide (badPred y r)) true +
            ENNReal.ofReal (1 / 64) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩
        have havg_R := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hne1, PMF.apply_ne_top _ _⟩) havg_r
        rw [ENNReal.toReal_add hne1 (PMF.apply_ne_top _ _),
          ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by norm_num)] at havg_R
        have hRerr := (hamp_err (D.K y)).2 hKyNotL
        linarith
    have havg_y : ((uniformList Llen).bind fun y => ProbComp.eval (D.avoider A_g y)) false ≤
        ((uniformList Llen).map fun y => decide (y ∈ ImageLang (aiPRG f p))) true +
        ((uniformList Llen).bind fun y =>
          (uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true +
        ENNReal.ofReal (1 / 32) := by
      rw [PMF.bind_apply, PMF.map_apply, PMF.bind_apply]
      have h132 : ENNReal.ofReal (1 / 32) =
          ∑' y : List Bool, uniformList Llen y * ENNReal.ofReal (1 / 32) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [h132, ← tsum_add, ← tsum_add]
      refine tsum_le_tsum (f := fun y => _) (g := fun y => _) fun y => ?_
      dsimp only
      by_cases hy0 : uniformList Llen y = 0
      · simp [hy0]
      · have hpt := hpt_y y ((PMF.mem_support_iff _ _).mpr hy0)
        have hind :
            @ite ℝ≥0∞ (true = decide (y ∈ ImageLang (aiPRG f p))) (Classical.propDecidable _)
              (uniformList Llen y) 0 =
            uniformList Llen y * ENNReal.ofReal (if y ∈ ImageLang (aiPRG f p) then 1 else 0) := by
          by_cases h : y ∈ ImageLang (aiPRG f p) <;> simp [h]
        rw [hind, ← mul_add, ← mul_add]
        gcongr
        have hnn1 : 0 ≤ (if y ∈ ImageLang (aiPRG f p) then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hnn2 : 0 ≤ (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
            decide (badPred y r)) true).toReal := ENNReal.toReal_nonneg
        have hpt' : (ProbComp.eval (D.avoider A_g y) false).toReal ≤
            (if y ∈ ImageLang (aiPRG f p) then (1 : ℝ) else 0) +
            (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
              decide (badPred y r)) true).toReal + 1 / 32 := by linarith
        calc _ = ENNReal.ofReal (ProbComp.eval (D.avoider A_g y) false).toReal :=
              (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal ((if y ∈ ImageLang (aiPRG f p) then (1 : ℝ) else 0) +
                (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
                  decide (badPred y r)) true).toReal + 1 / 32) :=
              ENNReal.ofReal_le_ofReal hpt'
          _ = ENNReal.ofReal (if y ∈ ImageLang (aiPRG f p) then (1 : ℝ) else 0) +
              ENNReal.ofReal (((uniformList (D.R_amp.coinPoly.eval (D.K y).length)).map fun r =>
                decide (badPred y r)) true).toReal +
              ENNReal.ofReal (1 / 32) := by
              rw [ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_add hnn1 hnn2]
          _ = _ := by rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    have havg_R := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩,
        ENNReal.ofReal_ne_top⟩) havg_y
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at havg_R
    have hImg := s2_imageLang_prob_le (aiPRG f p) k
    have hBad := D.bad_query_prob_le hp A_g k (hA_inv k hk)
    linarith

/-! ### Theorem 8 -/

/-- **Theorem 8** (Nanashima, ITCS 2021): If there is a nonadaptive black-box reduction from an
NP-hard language `L` to `(1 - 1/p)`-inverting an auxiliary-input function `f`, then either
`NP ⊆ BPP` or infinitely-often one-way functions exist. -/
theorem theorem_8 (f : AuxInputFunction) (p : Polynomial ℕ) (hp : ∀ n, 0 < p.eval n)
    (L : Set (List Bool)) (hL : NPHard encBits L)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits)
    (hR : IsNonadaptiveBBReductionToInvert L f p R) :
    ¬ (NP encBits ⊆ BPP encBits) → ∃ s l fn, IsIOOneWayFunction s l fn := by
  contrapose!
  intro hnoOWF
  -- Step 1: Assemble Stage 2 data from `ImageLang (aiPRG f p) ≤_p L`.
  have hstretch := aiPRG_strict_stretch f p
  obtain ⟨K, hK_poly, hK_iff⟩ := hL encBits (ImageLang (aiPRG f p))
    (ImageLang_mem_NP (aiPRG f p) hstretch)
  obtain ⟨qB, hqB⟩ := R.query_bounds
  obtain ⟨sY, hsY⟩ := s2_exists_poly_bound_unary (hsgOutputLen_polyTime (aiPRG f p))
  obtain ⟨pK, hpK⟩ := s2_exists_poly_bound_bits hK_poly
  obtain ⟨sX, hsX⟩ := s2_exists_poly_bound_unary f.inputLen_poly
  obtain ⟨outF, houtF⟩ := s2_exists_poly_bound_unary f.outputLen_poly
  let D : Stage2Data f p R :=
    { K := K
      hK_poly := hK_poly
      qB := qB
      hqB := hqB
      sY := sY
      hsY := hsY
      kMax := pK.comp sY
      hkMax := fun k y hy => by
        simp only [Polynomial.eval_comp]
        exact (hpK y).trans (s2_poly_eval_mono (by rw [hy]; exact hsY k))
      sX := sX
      hsX := hsX
      outF := outF
      houtF := houtF }
  -- Step 2: Since no i.o.-OWF exists, `D.candOWF` has a uniform PPT inverter `A_g`
  -- for all sufficiently large `k ≥ k₀`.
  have hnotOWF : ¬ IsIOOneWayFunction D.s D.l D.candOWF := hnoOWF D.s D.l D.candOWF
  have hnotHard : ¬ (∃ q : Polynomial ℕ, (∀ n, 0 < q.eval n) ∧
      ∀ A : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits A →
        ∀ N : ℕ, ∃ n ≥ N,
          (1 : ℝ) / ((q.eval n : ℕ) : ℝ) ≤
            1 - invertSuccessProb (D.candOWF n) (D.s.eval n) (fun y => ProbComp.eval (A n y))) :=
    fun h => hnotOWF ⟨D.candOWF_polyTime, D.candOWF_length, h⟩
  push Not at hnotHard
  let q_inv : Polynomial ℕ := Polynomial.C 256 * D.Q * D.pMax
  have hq_inv_pos : ∀ k, 0 < q_inv.eval k := by
    intro k
    simp only [q_inv, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (D.Q_pos k)) (D.pMax_pos k)
  obtain ⟨A_g, hAg_ppt, k₀, hAg_inv⟩ := hnotHard q_inv hq_inv_pos
  have hAg_inv' : ∀ k ≥ k₀,
      1 - invertSuccessProb (D.candOWF k) (D.s.eval k) (fun out => ProbComp.eval (A_g k out)) <
        1 / (((256 * D.Q.eval k * D.pMax.eval k : ℕ) : ℝ)) := by
    intro k hk
    simpa only [q_inv, Polynomial.eval_mul, Polynomial.eval_C] using hAg_inv k hk
  -- Step 3: Build the uniform PPT avoider `B`, lift to a distinguisher for `aiPRG f p`.
  have hB_avoids := D.avoider_avoids hp hK_iff hR A_g k₀ hAg_inv'
  have hB_ppt := D.avoider_isPPTOn hAg_ppt
  let Dist : List Bool → List Bool → ProbComp Bool :=
    fun z y => hybridDistinguisherPPT (aiPRG f p) (D.avoider A_g) (z, y)
  have hDist_ppt : IsPPTOn (encPair encBits encBits) encBool (fun q => Dist q.1 q.2) :=
    isPPTOn_hybridDistinguisherPPT (aiPRG f p) hB_ppt
  obtain ⟨pIn, hpIn⟩ := s2_exists_poly_bound_unary (aiPRG f p).inputLen_poly
  let qD : Polynomial ℕ := (stretchDistPoly (aiPRG f p)).comp pIn + 1
  have hqD_pos : ∀ k, 0 < qD.eval k := fun k => by simp [qD]
  have hDist_adv : ∀ z : List Bool, k₀ ≤ z.length →
      (1 : ℝ) / ((qD.eval z.length : ℕ) : ℝ) ≤
        |(ProbComp.eval (do
            let s ← BitString.sampleList ((aiPRG f p).inputLen z.length)
            Dist z ((aiPRG f p).eval z s)) true).toReal -
         (ProbComp.eval (do
            let y ← BitString.sampleList ((aiPRG f p).outputLen z.length)
            Dist z y) true).toReal| := by
    intro z hz
    have h1 := hybridDistinguisherPPT_distinguishes_ge (aiPRG f p) hstretch hB_avoids z hz
    have hle : (stretchDistPoly (aiPRG f p)).eval ((aiPRG f p).inputLen z.length) ≤
        qD.eval z.length := by
      have hm := s2_poly_eval_mono (q := stretchDistPoly (aiPRG f p)) (hpIn z.length)
      simp only [qD, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
      omega
    have hpos : (0 : ℝ) < (((stretchDistPoly (aiPRG f p)).eval
        ((aiPRG f p).inputLen z.length) : ℕ) : ℝ) := by
      exact_mod_cast stretchDistPoly_pos (aiPRG f p) ((aiPRG f p).inputLen z.length)
    have hdiv : (1 : ℝ) / ((qD.eval z.length : ℕ) : ℝ) ≤
        1 / (((stretchDistPoly (aiPRG f p)).eval ((aiPRG f p).inputLen z.length) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
    refine hdiv.trans ?_
    simpa only [Dist, ProbComp.eval_bind, BitString.eval_sampleList] using h1
  -- Step 4: Apply Stage 1 (`aiPRG_distinguisher_to_inverter`), `R`, and BPP closure.
  obtain ⟨Inv, hInv_ppt, hInv_inverts⟩ :=
    aiPRG_distinguisher_to_inverter f p hp Dist hDist_ppt qD hqD_pos k₀ hDist_adv
  have hLBPP : L ∈ BPP encBits :=
    R.mem_BPP_of_isPPTOn hInv_ppt (hR (fun q => ProbComp.eval (Inv q.1 q.2)) hInv_inverts)
  exact fun A hA => (hL encBits A hA).mem_BPP hLBPP

end Papers.lipics_itcs_2021_29
