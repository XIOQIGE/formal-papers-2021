module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2102_02777.RationalInflation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# Inflationary Degree Formula, Quasiminimal Language, and Orthogonal Binary Attributes

Formalization of the recursive tree formula for standard inflationary degree, the quasiminimal
RPF language `𝒟_{r_qmin}` (Section 3.3), `prp:AltStandardQuasiminimalRationalLanguage`, and
impossibility of orthogonal binary attributes in `R_2` (Section 3.4) from Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), under standard
Lean axioms.

## Main declarations

* `stdInfDegree_eq`, `stdInfDegree_le_iff`, `stdInfDegree_contiguousEmptyPairs`,
  `stdInfDegree_example_three`, `stdInfDegree_eq_zero_iff`: exact recursive tree formula for
  `dinf_r(w)` and characterization of `0`-degree inflations.
* `stdInflationLang`, `stdQuasiMinRPFLang`, `dyckSuperrationals`, `stdQuasiMinNatInterp`,
  `stdQuasiMinNatInterp_not_isMinimal`, `trailingEmptyCount_le_one_iff`,
  `mem_stdQuasiMinRPFLang_iff_avoids`: standard inflation hierarchy `R_m`, quasiminimal language
  `𝒟_{r_qmin}`, and forbidden substring/suffix characterization.
* `stdInfDegree_add_contiguousEmptyPairs_of_mem_min`, `encodeSingleBinaryAttr`,
  `isEmpty_twoAttr_suffix_emb`, `not_exists_injective_twoAttr_suffix`, `naiveTwoAttrEncode`,
  `not_surjective_twoAttr_disambiguate`, `rpfNatEval_eq_one_iff`,
  `stdInflationLang_two_eval_one_eq`, `not_exists_surjective_r2_twoAttr`: single binary attribute
  encoding in `R_1` and impossibility of orthogonal binary attribute encoding in `R_2`.

## Source correspondence

* `RPFs.tex` Section 3.3 (`def:InflationaryDegree`, `def:StandardQuasiminimalRationalLanguage`,
  `prp:AltStandardQuasiminimalRationalLanguage`) and Section 3.4
  (`thm:QuasiQuasiMinimalNotUseful`).

## Source notes

None for the items formalized in this module.
-/

public section

namespace Papers.arxiv_2102_02777

private lemma canDeleteEmptyPairs_trailingEmptyCount (w : DyckWord) :
    CanDeleteEmptyPairs w (trailingEmptyCount w) := by
  rcases trailingEmptyCount_split w with ⟨k, rfl, htec⟩ | ⟨u, hu, _, hw⟩
  · rcases k with _ | k
    · simp
    · rw [htec, Nat.add_sub_cancel, canDeleteEmptyPairs_def]
      refine ⟨emptyPair.toList, [], emptyPair, ?_, by simp, ?_⟩
      · rw [contiguousEmptyPairs_succ_left, List.append_nil]; rfl
      · simp
  · rw [canDeleteEmptyPairs_def]
    refine ⟨u.toList, [], u, ?_, by simp, ?_⟩
    · conv_lhs => rw [hw]
      rw [List.append_nil]; rfl
    · conv_rhs => rw [hw]
      exact (rpfNatEval_add_contiguousEmptyPairs hu _).symm

private lemma canDeleteEmptyPairs_of_mem_dyckChunks {w c : DyckWord} (hc : c ∈ dyckChunks w)
    {n : ℕ} (hn : CanDeleteEmptyPairs c.insidePart n) : CanDeleteEmptyPairs w n := by
  obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.append_of_mem hc
  rw [canDeleteEmptyPairs_def] at hn ⊢
  rcases hn with ⟨x, y, u', hu_list, hu'_list, heval_u⟩
  set w₁ := cs₁.sum
  set w₂ := cs₂.sum
  have hw_eq : w = w₁ + c.insidePart.nest + w₂ := by
    rw [← dyckChunks_sum w, hcs_eq, List.sum_append, List.sum_cons, ← chunk_eq_insidePart_nest hc,
      add_assoc]
  set w' := w₁ + u'.nest + w₂
  refine ⟨w₁.toList ++ [DyckStep.U] ++ x, y ++ [DyckStep.D] ++ w₂.toList, w', ?_, ?_, ?_⟩
  · have hnest_c : c.insidePart.nest.toList = [DyckStep.U] ++ c.insidePart.toList ++ [DyckStep.D] :=
      rfl
    have hsum_l : w.toList = w₁.toList ++ c.insidePart.nest.toList ++ w₂.toList := by
      rw [hw_eq]; rfl
    rw [hsum_l, hnest_c, hu_list]; simp [List.append_assoc]
  · have hnest_u' : u'.nest.toList = [DyckStep.U] ++ u'.toList ++ [DyckStep.D] := rfl
    have hsum_l' : w'.toList = w₁.toList ++ u'.nest.toList ++ w₂.toList := rfl
    rw [hsum_l', hnest_u', hu'_list]; simp [List.append_assoc]
  · refine rpfNatEval_eq_of_chunkExps_eq (by simp [w', DyckWord.nest_ne_zero])
      (by rw [hw_eq]; simp [DyckWord.nest_ne_zero]) ?_
    simp [w', hw_eq, chunkExps_add, chunkExps_nest, heval_u]

private lemma dyckWord_of_delete_balanced {u m : DyckWord} {x₁ y₁ : List DyckStep}
    (hu : u.toList = x₁ ++ m.toList ++ y₁) : ∃ u' : DyckWord, u'.toList = x₁ ++ y₁ := by
  have htot_u := u.count_U_eq_count_D
  have htot_m := m.count_U_eq_count_D
  rw [hu] at htot_u
  have htot : (x₁ ++ y₁).count DyckStep.U = (x₁ ++ y₁).count DyckStep.D := by
    simp only [List.count_append] at htot_u ⊢; omega
  refine ⟨⟨x₁ ++ y₁, htot, fun i ↦ ?_⟩, rfl⟩
  by_cases hi : i ≤ x₁.length
  · have hpref := u.count_D_le_count_U i
    rw [hu, List.append_assoc, List.take_append_of_le_length hi] at hpref
    rwa [List.take_append_of_le_length hi]
  · have hpref := u.count_D_le_count_U (x₁.length + m.toList.length + (i - x₁.length))
    have ht1 : (x₁ ++ m.toList ++ y₁).take (x₁.length + m.toList.length + (i - x₁.length)) =
        (x₁ ++ m.toList) ++ y₁.take (i - x₁.length) := by
      have hl : x₁.length + m.toList.length = (x₁ ++ m.toList).length := by simp
      rw [hl, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rw [hu, ht1] at hpref
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp only [List.count_append] at hpref ⊢
    omega

private lemma balance_zero_delete_le_trailing (dx dy : DyckWord) {n : ℕ} (hn : 1 ≤ n)
    (heval : rpfNatEval (dx + dy) = rpfNatEval (dx + contiguousEmptyPairs n + dy)) :
    n ≤ trailingEmptyCount (dx + contiguousEmptyPairs n + dy) := by
  have hne_mid : dx + contiguousEmptyPairs n + dy ≠ 0 := by
    intro h0; have hs := congrArg DyckWord.semilength h0
    simp [DyckWord.semilength_add] at hs; omega
  have hne_xy : dx + dy ≠ 0 := fun h0 ↦ by
    rw [h0, rpfNatEval_zero] at heval
    exact (rpfNatEval_pos hne_mid).ne' heval.symm
  rcases trailingEmptyCount_split dy with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hdy⟩
  · rw [add_assoc, ← contiguousEmptyPairs_add]
    rcases trailingEmptyCount_split dx with ⟨l, rfl, _⟩ | ⟨u, hu, hlast, hdx_eq⟩
    · rw [← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs]
      have hlm : 1 ≤ l + m := by
        by_contra h0
        have hl0 : l = 0 := by omega
        have hm0 : m = 0 := by omega
        subst hl0 hm0; simp at hne_xy
      omega
    · conv_rhs => rw [hdx_eq]
      rw [add_assoc, ← contiguousEmptyPairs_add,
        trailingEmptyCount_add_contiguousEmptyPairs hu hlast]; omega
  · exfalso
    rw [hdy, ← add_assoc, ← add_assoc,
      rpfNatEval_add_contiguousEmptyPairs (by simp [hu]),
      rpfNatEval_add_contiguousEmptyPairs (by simp [hu])] at heval
    set A := dx + u
    set B := dx + contiguousEmptyPairs n + u
    have hA_ne : A ≠ 0 := by simp [A, hu]
    have hB_ne : B ≠ 0 := by simp [B, hu]
    have hlen_u : 0 < (dyckChunks u).length :=
      List.length_pos_iff.mpr (by simpa using hu)
    set idx := (chunkExps B).length - 1
    have hlen_A : (chunkExps A).length = (dyckChunks dx).length + (dyckChunks u).length := by
      simp [A, chunkExps_def]
    have hlen_B : (chunkExps B).length =
        (dyckChunks dx).length + n + (dyckChunks u).length := by
      simp only [B, chunkExps_def, List.length_map, dyckChunks_add, List.length_append,
        dyckChunks_contiguousEmptyPairs, List.length_replicate]
    have hlen_ce : (chunkExps (dx + contiguousEmptyPairs n)).length =
        (dyckChunks dx).length + n := by
      simp [chunkExps_def]
    have hfA : (rpfNatEval A).factorization (Nat.nth Nat.Prime idx) = 0 := by
      rw [rpfNatEval_factorization_nthPrime hA_ne idx,
        List.getElem?_eq_none (by omega : (chunkExps A).length ≤ idx), Option.getD_none]
    have hfB : (rpfNatEval B).factorization (Nat.nth Nat.Prime idx) ≠ 0 := by
      rw [rpfNatEval_factorization_nthPrime hB_ne idx,
        List.getElem?_eq_getElem (by omega : idx < (chunkExps B).length), Option.getD_some]
      have hget : (chunkExps B)[idx]'(by omega) =
          rpfNatEval ((dyckChunks u).getLast (by simpa using hu)).insidePart := by
        have hsp : chunkExps B = chunkExps (dx + contiguousEmptyPairs n) ++ chunkExps u :=
          chunkExps_add _ _
        have hm1 : (chunkExps (dx + contiguousEmptyPairs n)).length ≤ idx := by omega
        have hm2 : idx - (chunkExps (dx + contiguousEmptyPairs n)).length =
            (dyckChunks u).length - 1 := by omega
        have hg1 : (chunkExps B)[idx]'(by omega) =
            (chunkExps u)[(dyckChunks u).length - 1]'(by simp [chunkExps_def]; omega) := by
          simp only [hsp, List.getElem_append_right hm1, hm2]
        rw [hg1]
        simp only [chunkExps_def, List.getElem_map, List.getLast_eq_getElem]
      rw [hget]
      refine (rpfNatEval_pos fun h0 ↦ hlast ?_).ne'
      have hm_last := List.getLast_mem (by simpa using hu : dyckChunks u ≠ [])
      conv_lhs => rw [chunk_eq_insidePart_nest hm_last, h0, ← emptyPair_def]
    exact hfB (heval ▸ hfA)

private lemma canDeleteEmptyPairs_le_formula :
    ∀ k : ℕ, ∀ w : DyckWord, w.semilength = k → ∀ n : ℕ, CanDeleteEmptyPairs w n →
      n ≤ max (trailingEmptyCount w)
        (((dyckChunks w).map fun c ↦ stdInfDegree c.insidePart).foldr max 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen n hn_del
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Nat.zero_le _
    · rw [canDeleteEmptyPairs_def] at hn_del
      rcases hn_del with ⟨x, y, w', hw_list, hw'_list, heval⟩
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        rw [h0] at hw_list
        have hl : 0 = (x ++ (contiguousEmptyPairs n).toList ++ y).length :=
          congrArg List.length hw_list
        simp only [List.length_append, length_toList_contiguousEmptyPairs] at hl
        omega
      have hx_pref_eq : w.toList.take x.length = x := by
        rw [hw_list, List.append_assoc, List.take_append_of_le_length le_rfl,
          List.take_of_length_le le_rfl]
      have hx_bal : x.count DyckStep.D ≤ x.count DyckStep.U := by
        simpa [hx_pref_eq] using w.count_D_le_count_U x.length
      rcases eq_or_lt_of_le hx_bal with hbal_eq | hbal_lt
      · have htake_w' : (w'.toList.take x.length).count DyckStep.U =
            (w'.toList.take x.length).count DyckStep.D := by
          rw [hw'_list, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
          exact hbal_eq.symm
        set dx := w'.take x.length htake_w'
        set dy := w'.drop x.length htake_w'
        have hdx_l : dx.toList = x := by
          change w'.toList.take x.length = x
          rw [hw'_list, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        have hdy_l : dy.toList = y := by
          change w'.toList.drop x.length = y
          rw [hw'_list, List.drop_left]
        have hw'_eq : w' = dx + dy := DyckWord.ext (by
          change w'.toList = dx.toList ++ dy.toList; rw [hdx_l, hdy_l, hw'_list])
        have hw_eq : w = dx + contiguousEmptyPairs n + dy := DyckWord.ext (by
          change w.toList = dx.toList ++ (contiguousEmptyPairs n).toList ++ dy.toList
          rw [hdx_l, hdy_l, hw_list])
        rw [hw'_eq, hw_eq] at heval
        exact le_trans (hw_eq ▸ balance_zero_delete_le_trailing dx dy hn_pos heval)
          (le_max_left _ _)
      · set u := w.insidePart
        set rest := w.outsidePart
        have hw_decomp : u.nest + rest = w := DyckWord.nest_insidePart_add_outsidePart hw_ne
        have hw_ul : w.toList = u.nest.toList ++ rest.toList := by rw [← hw_decomp]; rfl
        set L := u.nest.toList.length
        have htake_L : w.toList.take L = u.nest.toList := by
          rw [hw_ul, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        have hne_L : x.length ≠ L := fun heq_L ↦ by
          have hc_eq := u.nest.count_U_eq_count_D
          rw [← htake_L, ← heq_L, hx_pref_eq] at hc_eq
          omega
        rcases lt_or_gt_of_ne hne_L with hlt_L | hgt_L
        · have hspan : x.length + (contiguousEmptyPairs n).toList.length < L := by
            by_contra hge_L
            have hle_L : L ≤ x.length + (contiguousEmptyPairs n).toList.length := by omega
            have htL : w.toList.take L =
                x ++ (contiguousEmptyPairs n).toList.take (L - x.length) := by
              rw [hw_list, List.take_append_of_le_length (by simp at hle_L ⊢; omega),
                List.take_append, List.take_of_length_le (le_of_lt hlt_L)]
            have hc_eq := u.nest.count_U_eq_count_D
            rw [← htake_L, htL, List.count_append, List.count_append] at hc_eq
            have hc_mid := (contiguousEmptyPairs n).count_D_le_count_U (L - x.length)
            omega
          have hx_pos : 1 ≤ x.length := by
            by_contra hx0
            have hnil : x = [] := List.length_eq_zero_iff.mp (by omega)
            subst hnil; simp at hbal_lt
          have hx_head : x = DyckStep.U :: x.tail := by
            rcases x with _ | ⟨s, x₁⟩
            · simp at hx_pos
            · have hs : (s :: x₁).head (List.cons_ne_nil s x₁) = DyckStep.U := by
                have hh := congrArg (·[0]?) hw_list
                rw [hw_ul] at hh
                change some _ = some s at hh
                exact (Option.some.inj hh).symm
              simpa using congrArg (· :: x₁) hs
          set x₁ := x.tail
          have hx₁_len : x.length = x₁.length + 1 := by
            conv_lhs => rw [hx_head]; simp
          have hu_len_bound : x₁.length + (contiguousEmptyPairs n).toList.length ≤
              u.toList.length := by
            have hL_eq : L = u.toList.length + 2 := by simp [L, DyckWord.nest]
            omega
          set y₁ := u.toList.drop (x₁.length + (contiguousEmptyPairs n).toList.length)
          have hu_split : u.toList = x₁ ++ (contiguousEmptyPairs n).toList ++ y₁ := by
            have ht_eq : u.toList.take (x₁.length + (contiguousEmptyPairs n).toList.length) =
                x₁ ++ (contiguousEmptyPairs n).toList := by
              have h1 := congrArg (fun l ↦ (l.drop 1).take
                (x₁.length + (contiguousEmptyPairs n).toList.length)) hw_list
              rw [hw_ul] at h1
              have hlhs : ((u.nest.toList ++ rest.toList).drop 1).take
                  (x₁.length + (contiguousEmptyPairs n).toList.length) =
                  u.toList.take (x₁.length + (contiguousEmptyPairs n).toList.length) := by
                change ((u.toList ++ [DyckStep.D]) ++ rest.toList).take _ = _
                rw [List.append_assoc, List.take_append_of_le_length hu_len_bound]
              have hrhs : ((x ++ (contiguousEmptyPairs n).toList ++ y).drop 1).take
                  (x₁.length + (contiguousEmptyPairs n).toList.length) =
                  x₁ ++ (contiguousEmptyPairs n).toList := by
                conv_lhs => rw [hx_head]
                change ((x₁ ++ (contiguousEmptyPairs n).toList) ++ y).take _ = _
                rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              rwa [hlhs, hrhs] at h1
            conv_lhs => rw [← List.take_append_drop
              (x₁.length + (contiguousEmptyPairs n).toList.length) u.toList, ht_eq]
          have hy_eq : y = y₁ ++ [DyckStep.D] ++ rest.toList := by
            have h1 : [DyckStep.U] ++ (x₁ ++ (contiguousEmptyPairs n).toList) ++
                (y₁ ++ [DyckStep.D] ++ rest.toList) =
                [DyckStep.U] ++ (x₁ ++ (contiguousEmptyPairs n).toList) ++ y := by
              have hl1 : w.toList = ([DyckStep.U] ++ u.toList ++ [DyckStep.D]) ++ rest.toList := by
                rw [hw_ul]; simp [DyckWord.nest]
              rw [hu_split] at hl1
              have hr1 : w.toList = ([DyckStep.U] ++ x₁) ++ (contiguousEmptyPairs n).toList ++ y :=
                by rw [hw_list, hx_head]; simp [List.cons_append, List.append_assoc]
              simpa [List.append_assoc] using hl1.symm.trans hr1
            exact List.append_cancel_left h1.symm
          obtain ⟨u', hu'_l⟩ := dyckWord_of_delete_balanced hu_split
          have hw'_eq : w' = u'.nest + rest := DyckWord.ext (by
            have hl : (u'.nest + rest).toList =
                ([DyckStep.U] ++ u'.toList ++ [DyckStep.D]) ++ rest.toList := by
              change u'.nest.toList ++ rest.toList = _; simp [DyckWord.nest]
            rw [hw'_list, hx_head, hy_eq, hl, hu'_l]
            simp [List.append_assoc])
          have heval_u : rpfNatEval u' = rpfNatEval u := by
            have hf1 := rpfNatEval_factorization_nthPrime (w := w')
              (by rw [hw'_eq]; simp [DyckWord.nest_ne_zero]) 0
            have hf2 := rpfNatEval_factorization_nthPrime hw_ne 0
            rw [heval, hf2] at hf1
            have hf1' : rpfNatEval u = rpfNatEval u' := by
              simpa [hw'_eq, ← hw_decomp, chunkExps_add, chunkExps_nest] using hf1
            exact hf1'.symm
          have hdel_u : CanDeleteEmptyPairs u n :=
            (canDeleteEmptyPairs_def u n).mpr ⟨x₁, y₁, u', hu_split, hu'_l, heval_u⟩
          have hle_u : n ≤ stdInfDegree u := le_stdInfDegree_of_canDeleteEmptyPairs hdel_u
          have hchunks_w : dyckChunks w = u.nest :: dyckChunks rest := dyckChunks_of_ne_zero hw_ne
          refine le_trans hle_u (le_trans ?_ (le_max_right _ _))
          rw [hchunks_w]
          simp [u]
        · have hx_split : x = u.nest.toList ++ x.drop L := by
            conv_lhs => rw [← List.take_append_drop L x]
            have ht : x.take L = u.nest.toList := by
              rw [← hx_pref_eq, List.take_take, Nat.min_eq_left (le_of_lt hgt_L), htake_L]
            rw [ht]
          set x₁ := x.drop L
          have hrest_l : rest.toList = x₁ ++ (contiguousEmptyPairs n).toList ++ y := by
            have h1 : u.nest.toList ++ rest.toList =
                u.nest.toList ++ (x₁ ++ (contiguousEmptyPairs n).toList ++ y) := by
              simpa [hx_split, List.append_assoc] using hw_ul.symm.trans hw_list
            exact List.append_cancel_left h1
          have htake_w'L : (w'.toList.take L).count DyckStep.U =
              (w'.toList.take L).count DyckStep.D := by
            have ht : w'.toList.take L = u.nest.toList := by
              rw [hw'_list, hx_split, List.append_assoc, List.take_append_of_le_length le_rfl,
                List.take_of_length_le le_rfl]
            rw [ht]; exact u.nest.count_U_eq_count_D
          set rest' := w'.drop L htake_w'L
          have hrest'_l : rest'.toList = x₁ ++ y := by
            change w'.toList.drop L = x₁ ++ y
            rw [hw'_list, hx_split, List.append_assoc, List.drop_left]
          have hw'_eq : w' = u.nest + rest' := DyckWord.ext (by
            change w'.toList = u.nest.toList ++ rest'.toList
            rw [hrest'_l, hw'_list, hx_split, List.append_assoc])
          have hx₁_ne : x₁ ≠ [] := by
            intro hnil
            have hl : x₁.length = x.length - L := List.length_drop
            rw [hnil, List.length_nil] at hl; omega
          have hrest'_ne : rest' ≠ 0 :=
            DyckWord.toList_ne_nil.mp (by rw [hrest'_l]; simp [hx₁_ne])
          have hrest_ne : rest ≠ 0 :=
            DyckWord.toList_ne_nil.mp (by rw [hrest_l]; simp [hx₁_ne])
          have heval_rest : rpfNatEval rest' = rpfNatEval rest := by
            refine Nat.factorization_inj (rpfNatEval_pos hrest'_ne).ne'
              (rpfNatEval_pos hrest_ne).ne' (Finsupp.ext fun p ↦ ?_)
            by_cases hp : p.Prime
            · rw [← Nat.nth_count hp, rpfNatEval_factorization_nthPrime hrest'_ne,
                rpfNatEval_factorization_nthPrime hrest_ne]
              have hf1 := rpfNatEval_factorization_nthPrime (w := w')
                (by rw [hw'_eq]; simp [DyckWord.nest_ne_zero]) (Nat.count Nat.Prime p + 1)
              have hf2 := rpfNatEval_factorization_nthPrime hw_ne (Nat.count Nat.Prime p + 1)
              rw [heval, hf2] at hf1
              have hf1' : (chunkExps rest)[Nat.count Nat.Prime p]?.getD 0 =
                  (chunkExps rest')[Nat.count Nat.Prime p]?.getD 0 := by
                simpa [hw'_eq, ← hw_decomp, chunkExps_add, chunkExps_nest] using hf1
              exact hf1'.symm
            · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
          have hdel_rest : CanDeleteEmptyPairs rest n :=
            (canDeleteEmptyPairs_def rest n).mpr ⟨x₁, y, rest', hrest_l, hrest'_l, heval_rest⟩
          have hlt_rest : rest.semilength < k := by
            rw [← hlen]; exact DyckWord.semilength_outsidePart_lt hw_ne
          have hih := ih rest.semilength hlt_rest rest rfl n hdel_rest
          refine le_trans hih (max_le_max ?_ ?_)
          · rw [← hw_decomp]; exact trailingEmptyCount_le_add_left u.nest rest
          · rw [dyckChunks_of_ne_zero hw_ne]; exact le_max_right _ _

/-- Exact recursive tree formula for the standard inflationary degree `stdInfDegree w`. -/
theorem stdInfDegree_eq (w : DyckWord) :
    stdInfDegree w = max (trailingEmptyCount w)
      (((dyckChunks w).map fun c ↦ stdInfDegree c.insidePart).foldr max 0) := by
  refine le_antisymm
    (canDeleteEmptyPairs_le_formula w.semilength w rfl _ (canDeleteEmptyPairs_stdInfDegree w))
    (max_le (le_stdInfDegree_of_canDeleteEmptyPairs (canDeleteEmptyPairs_trailingEmptyCount w)) ?_)
  have hmem_le : ∀ c ∈ dyckChunks w, stdInfDegree c.insidePart ≤ stdInfDegree w := fun c hc ↦
    le_stdInfDegree_of_canDeleteEmptyPairs
      (canDeleteEmptyPairs_of_mem_dyckChunks hc (canDeleteEmptyPairs_stdInfDegree c.insidePart))
  suffices ∀ l : List DyckWord, (∀ c ∈ l, stdInfDegree c.insidePart ≤ stdInfDegree w) →
      ((l.map fun c ↦ stdInfDegree c.insidePart).foldr max 0) ≤ stdInfDegree w from
    this (dyckChunks w) hmem_le
  intro l hl
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (hl c List.mem_cons_self)
      (ih fun d hd ↦ hl d (List.mem_cons_of_mem c hd))

private lemma foldr_max_le_iff {α : Type*} (l : List α) (f : α → ℕ) (m : ℕ) :
    (l.map f).foldr max 0 ≤ m ↔ ∀ a ∈ l, f a ≤ m := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Recursive upper-bound characterization of `stdInfDegree w ≤ m`. -/
theorem stdInfDegree_le_iff (w : DyckWord) (m : ℕ) :
    stdInfDegree w ≤ m ↔
      trailingEmptyCount w ≤ m ∧ ∀ c ∈ dyckChunks w, stdInfDegree c.insidePart ≤ m := by
  rw [stdInfDegree_eq, max_le_iff, foldr_max_le_iff]

@[simp] theorem stdInfDegree_contiguousEmptyPairs (k : ℕ) :
    stdInfDegree (contiguousEmptyPairs k) = k - 1 := by
  rw [stdInfDegree_eq, trailingEmptyCount_contiguousEmptyPairs, dyckChunks_contiguousEmptyPairs]
  have h0 : ((List.replicate k emptyPair).map fun c ↦ stdInfDegree c.insidePart).foldr max 0 =
      0 := by
    rw [← Nat.le_zero, foldr_max_le_iff]
    intro c hc; rw [List.mem_replicate.mp hc |>.2]; simp
  rw [h0, Nat.max_zero]

/-- `stdInfDegree` of `(()()()())()` equals `3`. -/
theorem stdInfDegree_example_three :
    stdInfDegree ((contiguousEmptyPairs 4).nest + emptyPair) = 3 := by
  have hne : (contiguousEmptyPairs 4).nest ≠ emptyPair := fun h ↦ by
    have hs := congrArg DyckWord.semilength h; simp at hs
  have htec : trailingEmptyCount ((contiguousEmptyPairs 4).nest + emptyPair) = 1 := by
    simpa using trailingEmptyCount_add_contiguousEmptyPairs DyckWord.nest_ne_zero
      (by simpa using hne) 1
  rw [stdInfDegree_eq, htec, dyckChunks_add, dyckChunks_nest, dyckChunks_emptyPair]
  simp [stdInfDegree_contiguousEmptyPairs]

/-- `stdInfDegree w = 0` holds iff `w.toList ∈ stdMinNatRPFLang`. -/
theorem stdInfDegree_eq_zero_iff (w : DyckWord) :
    stdInfDegree w = 0 ↔ w.toList ∈ stdMinNatRPFLang := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · have aux : ∀ k : ℕ, ∀ d : DyckWord, d.semilength = k → stdInfDegree d = 0 →
        d.toList ∈ stdMinNatRPFLang := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro d hlen hd0
        obtain ⟨htec, hch⟩ := (stdInfDegree_le_iff d 0).mp (le_of_eq hd0)
        rcases trailingEmptyCount_split d with ⟨m, rfl, hm⟩ | ⟨u, hu, hlast, hd_eq⟩
        · rcases m with _ | _ | m
          · rw [contiguousEmptyPairs_zero, ← rpfNatSpellWord_zero]
            exact rpfNatSpellWord_mem_stdMinNatRPFLang 0
          · rw [contiguousEmptyPairs_one, emptyPair_def, ← rpfNatSpellWord_one]
            exact rpfNatSpellWord_mem_stdMinNatRPFLang 1
          · omega
        · have htec0 : trailingEmptyCount d = 0 := Nat.eq_zero_of_le_zero htec
          rw [htec0, contiguousEmptyPairs_zero, add_zero] at hd_eq
          set cs := dyckChunks u
          set exps := chunkExps u
          have hne_cs : cs ≠ [] := by simpa [cs] using hu
          have hne_e : exps ≠ [] := by simpa [exps, chunkExps_def] using hu
          have hlast_e : exps.getLast hne_e ≠ 0 := by
            have hgl : exps.getLast hne_e = rpfNatEval (cs.getLast hne_cs).insidePart := by
              simp [exps, cs, chunkExps_def, List.getLast_eq_getElem]
            rw [hgl]
            refine (rpfNatEval_pos fun h0 ↦ hlast ?_).ne'
            conv_lhs => rw [chunk_eq_insidePart_nest (List.getLast_mem hne_cs), h0, ← emptyPair_def]
          have hspell := rpfNatSpellWord_prod_nthPrime hne_e hlast_e
          rw [← rpfNatEval_eq_prod_chunkExps hu] at hspell
          have hsum_eq : (exps.map fun e ↦ (rpfNatSpellWord e).nest).sum = u := by
            conv_rhs => rw [← dyckChunks_sum u]
            simp only [exps, chunkExps_def, List.map_map]
            congr 1
            refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
            rw [List.getElem_map, Function.comp_apply]
            have hmem : (dyckChunks u)[i] ∈ dyckChunks u := List.getElem_mem hi2
            have hmem_d : (dyckChunks u)[i] ∈ dyckChunks d := hd_eq ▸ hmem
            have hc0 : stdInfDegree (dyckChunks u)[i].insidePart = 0 :=
              Nat.eq_zero_of_le_zero (hch _ hmem_d)
            have hlt_k : (dyckChunks u)[i].insidePart.semilength < k := by
              calc (dyckChunks u)[i].insidePart.semilength
                  < (dyckChunks u)[i].semilength :=
                    DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem)
                _ ≤ (dyckChunks u).sum.semilength := semilength_mem_sum_le_of_mem hmem
                _ = u.semilength := by rw [dyckChunks_sum]
                _ = k := by rw [← hd_eq, hlen]
            have hc_mem := ih (dyckChunks u)[i].insidePart.semilength hlt_k
              (dyckChunks u)[i].insidePart rfl hc0
            rw [rpfNatSpellWord_rpfNatEval hc_mem]
            exact (chunk_eq_insidePart_nest hmem).symm
          rw [hsum_eq] at hspell
          rw [hd_eq, ← hspell]
          exact rpfNatSpellWord_mem_stdMinNatRPFLang _
    exact aux w.semilength w rfl
  · rcases (canDeleteEmptyPairs_def w (stdInfDegree w)).mp (canDeleteEmptyPairs_stdInfDegree w)
      with ⟨x, y, w', hw_l, hw'_l, heval⟩
    have hl1 := congrArg List.length hw_l
    have hl2 := congrArg List.length hw'_l
    rw [← DyckWord.two_mul_semilength_eq_length, List.length_append, List.length_append,
      length_toList_contiguousEmptyPairs] at hl1
    rw [← DyckWord.two_mul_semilength_eq_length, List.length_append] at hl2
    have hspell := rpfNatSpellWord_rpfNatEval hmem
    have hle := heval ▸ semilength_rpfNatSpellWord_rpfNatEval_le w'
    rw [hspell] at hle
    omega

/-- The standard RPF language `R_m` of Dyck words of standard inflationary degree at most `m`. -/
def stdInflationLang (m : ℕ) : Language DyckStep :=
  { w : List DyckStep | ∃ d : DyckWord, d.toList = w ∧ stdInfDegree d ≤ m }

theorem stdInflationLang_def (m : ℕ) :
    stdInflationLang m =
      { w : List DyckStep | ∃ d : DyckWord, d.toList = w ∧ stdInfDegree d ≤ m } := by rfl

theorem mem_stdInflationLang_iff (w : List DyckStep) (m : ℕ) :
    w ∈ stdInflationLang m ↔ ∃ d : DyckWord, d.toList = w ∧ stdInfDegree d ≤ m := by rfl

@[simp] theorem toList_mem_stdInflationLang_iff (d : DyckWord) (m : ℕ) :
    d.toList ∈ stdInflationLang m ↔ stdInfDegree d ≤ m :=
  ⟨fun ⟨_d', hd', hm⟩ ↦ DyckWord.ext hd' ▸ hm, fun hm ↦ ⟨d, rfl, hm⟩⟩

theorem stdInflationLang_mono {m n : ℕ} (h : m ≤ n) :
    stdInflationLang m ≤ stdInflationLang n := fun _ ⟨d, hdw, hd⟩ ↦ ⟨d, hdw, le_trans hd h⟩

theorem stdInflationLang_le_dyckLanguage (m : ℕ) : stdInflationLang m ≤ dyckLanguage :=
  fun _ ⟨d, hdw, _⟩ ↦ hdw ▸ toList_mem_dyckLanguage d

/-- The `0`-degree inflation language `stdInflationLang 0` equals `stdMinNatRPFLang`. -/
theorem stdInflationLang_zero : stdInflationLang 0 = stdMinNatRPFLang := by
  ext w
  refine ⟨fun ⟨d, hdw, hd⟩ ↦ hdw ▸ (stdInfDegree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd),
    fun hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff w).mp hw
  exact ⟨rpfNatSpellWord n, hn,
    le_of_eq ((stdInfDegree_eq_zero_iff _).mpr (rpfNatSpellWord_mem_stdMinNatRPFLang n))⟩

/-- The standard quasiminimal RPF language `𝒟_{r_qmin}` of Dyck words with `dinf_r(d) ≤ 1`. -/
def stdQuasiMinRPFLang : Language DyckStep := stdInflationLang 1

theorem stdQuasiMinRPFLang_def : stdQuasiMinRPFLang = stdInflationLang 1 := by rfl

@[simp] theorem mem_stdQuasiMinRPFLang_iff (w : List DyckStep) :
    w ∈ stdQuasiMinRPFLang ↔ w ∈ stdInflationLang 1 := by rfl

theorem toList_mem_stdQuasiMinRPFLang_iff (d : DyckWord) :
    d.toList ∈ stdQuasiMinRPFLang ↔ stdInfDegree d ≤ 1 :=
  toList_mem_stdInflationLang_iff d 1

/-- The set of Dyck superrational numbers (`RPFs.tex:1650–1652`,
`def:StandardQuasiminimalRationalLanguage`), equal to `stdQuasiMinRPFLang`. -/
def dyckSuperrationals : Language DyckStep := stdQuasiMinRPFLang

theorem dyckSuperrationals_def : dyckSuperrationals = stdQuasiMinRPFLang := by rfl
@[simp] theorem mem_dyckSuperrationals_iff (w : List DyckStep) :
    w ∈ dyckSuperrationals ↔ w ∈ stdQuasiMinRPFLang := by rfl

/-- The standard nonminimal RPF natural interpretation `(𝒟_{r_qmin}, ℕ, α_{ℕ_r})`. -/
noncomputable def stdQuasiMinNatInterp : Interpretation DyckStep ℕ where
  lang := stdQuasiMinRPFLang
  eval w := rpfNatEval ⟨w.1,
    ((mem_dyckLanguage_iff w.1).mp (stdInflationLang_le_dyckLanguage 1 w.2)).2,
    ((mem_dyckLanguage_iff w.1).mp (stdInflationLang_le_dyckLanguage 1 w.2)).1⟩
  surjective n := ⟨⟨(rpfNatSpellWord n).toList, stdInflationLang_mono (Nat.zero_le 1)
      (stdInflationLang_zero.symm ▸ rpfNatSpellWord_mem_stdMinNatRPFLang n)⟩,
    rpfNatEval_rpfNatSpellWord n⟩

@[simp] theorem stdQuasiMinNatInterp_lang : stdQuasiMinNatInterp.lang = stdQuasiMinRPFLang := by rfl

@[simp] theorem stdQuasiMinNatInterp_eval_toList (d : DyckWord)
    (hd : d.toList ∈ stdQuasiMinNatInterp.lang) :
    stdQuasiMinNatInterp.eval ⟨d.toList, hd⟩ = rpfNatEval d := by rfl

/-- `stdQuasiMinNatInterp` is not a minimal interpretation (`()` and `()()` both evaluate to `1`).
-/
theorem stdQuasiMinNatInterp_not_isMinimal : ¬ stdQuasiMinNatInterp.IsMinimal := by
  rw [Interpretation.isMinimal_iff_injective]
  intro hinj
  have h1 : emptyPair.toList ∈ stdQuasiMinNatInterp.lang := by
    rw [stdQuasiMinNatInterp_lang, toList_mem_stdQuasiMinRPFLang_iff, ← contiguousEmptyPairs_one,
      stdInfDegree_contiguousEmptyPairs]; omega
  have h2 : (contiguousEmptyPairs 2).toList ∈ stdQuasiMinNatInterp.lang := by
    rw [stdQuasiMinNatInterp_lang, toList_mem_stdQuasiMinRPFLang_iff,
      stdInfDegree_contiguousEmptyPairs]
  have heq : stdQuasiMinNatInterp.eval ⟨emptyPair.toList, h1⟩ =
      stdQuasiMinNatInterp.eval ⟨(contiguousEmptyPairs 2).toList, h2⟩ := by
    rw [stdQuasiMinNatInterp_eval_toList, stdQuasiMinNatInterp_eval_toList]
    simp
  have hinj_eq := congrArg (fun x ↦ x.1.length) (hinj heq)
  simp at hinj_eq

/-- Recursive chunk characterization of membership in `stdQuasiMinRPFLang`. -/
theorem toList_mem_stdQuasiMinRPFLang_iff_chunks (d : DyckWord) :
    d.toList ∈ stdQuasiMinRPFLang ↔
      trailingEmptyCount d ≤ 1 ∧ ∀ c ∈ dyckChunks d, c.insidePart.toList ∈ stdQuasiMinRPFLang := by
  rw [toList_mem_stdQuasiMinRPFLang_iff, stdInfDegree_le_iff]
  simp only [toList_mem_stdQuasiMinRPFLang_iff]

private lemma contiguousEmptyPairs_two_toList :
    (contiguousEmptyPairs 2).toList = [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D] := by
  rw [contiguousEmptyPairs_succ, contiguousEmptyPairs_one]
  change emptyPair.toList ++ emptyPair.toList = _
  simp

private lemma contiguousEmptyPairs_three_toList :
    (contiguousEmptyPairs 3).toList =
      [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D] := by
  rw [contiguousEmptyPairs_succ, contiguousEmptyPairs_succ, contiguousEmptyPairs_one]
  change (emptyPair.toList ++ emptyPair.toList) ++ emptyPair.toList = _
  simp

/-- `trailingEmptyCount d ≤ 1` holds iff `d.toList` does not end with suffix `)()()`. -/
theorem trailingEmptyCount_le_one_iff (d : DyckWord) :
    trailingEmptyCount d ≤ 1 ↔
      ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D] <:+ d.toList) := by
  refine ⟨fun hle ⟨p, hp⟩ ↦ ?_, fun hnsuf ↦ ?_⟩
  · have hsplit1 : d.toList =
        (p ++ [DyckStep.D, DyckStep.U, DyckStep.D]) ++ emptyPair.toList ++ [] := by
      rw [← hp]; simp [List.append_assoc]
    obtain ⟨d₁, hd₁⟩ := dyckWord_of_delete_balanced hsplit1
    have hsplit2 : d₁.toList = (p ++ [DyckStep.D]) ++ emptyPair.toList ++ [] := by
      rw [hd₁]; simp [List.append_assoc]
    obtain ⟨d₂, hd₂⟩ := dyckWord_of_delete_balanced hsplit2
    have hd₂_ne : d₂ ≠ 0 := DyckWord.toList_ne_nil.mp (by simp [hd₂])
    have hd_eq : d = d₂ + contiguousEmptyPairs 2 := DyckWord.ext (by
      change d.toList = d₂.toList ++ (contiguousEmptyPairs 2).toList
      rw [← hp, hd₂, contiguousEmptyPairs_two_toList]
      simp [List.append_assoc])
    have hge2 : 2 ≤ trailingEmptyCount (d₂ + contiguousEmptyPairs 2) := by
      rcases trailingEmptyCount_split d₂ with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hd₂_eq⟩
      · have hm1 : 1 ≤ m := by
          by_contra hm0
          have hm_z : m = 0 := by omega
          exact hd₂_ne (hm_z ▸ contiguousEmptyPairs_zero)
        rw [← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs]; omega
      · conv_rhs => rw [hd₂_eq]
        rw [add_assoc, ← contiguousEmptyPairs_add,
          trailingEmptyCount_add_contiguousEmptyPairs hu hlast]; omega
    rw [← hd_eq] at hge2; omega
  · by_contra hgt
    have hge2 : 2 ≤ trailingEmptyCount d := by omega
    refine hnsuf ?_
    rcases trailingEmptyCount_split d with ⟨k, rfl, htec⟩ | ⟨u, hu, _, hd_eq⟩
    · have hk3 : 3 ≤ k := by omega
      have hsplit : k = (k - 3) + 3 := by omega
      refine ⟨(contiguousEmptyPairs (k - 3)).toList ++ [DyckStep.U], ?_⟩
      conv_rhs => rw [hsplit, contiguousEmptyPairs_add]
      change _ = (contiguousEmptyPairs (k - 3)).toList ++ (contiguousEmptyPairs 3).toList
      rw [contiguousEmptyPairs_three_toList]; simp [List.append_assoc]
    · set m := trailingEmptyCount d
      have hm2 : m = (m - 2) + 2 := by omega
      set v := u + contiguousEmptyPairs (m - 2)
      have hv_ne : v.toList ≠ [] := DyckWord.toList_ne_nil.mpr (by simp [v, hu])
      have hv_last : v.toList = v.toList.dropLast ++ [DyckStep.D] := by
        conv_lhs => rw [← List.dropLast_append_getLast hv_ne, DyckWord.getLast_eq_D v hv_ne]
      refine ⟨v.toList.dropLast, ?_⟩
      have hd_l : d.toList = v.toList ++ (contiguousEmptyPairs 2).toList := by
        conv_lhs => rw [hd_eq, hm2, contiguousEmptyPairs_add, ← add_assoc]
        rfl
      rw [hd_l, hv_last, contiguousEmptyPairs_two_toList]; simp [List.append_assoc]

private lemma infix_pat_iff_exists_chunk_gt_one :
    ∀ k : ℕ, ∀ d : DyckWord, d.semilength = k →
      ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: d.toList ↔
        ∃ c ∈ dyckChunks d, ¬ stdInfDegree c.insidePart ≤ 1) := by
  set patI := [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D]
  set patS := [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro d hlen
    refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun ⟨c, hc, hdeg⟩ ↦ ?_⟩
    · have hd_ne : d ≠ 0 :=
        DyckWord.toList_ne_nil.mp (by intro h0; rw [h0] at hab; simp [patI] at hab)
      set u := d.insidePart
      set rest := d.outsidePart
      have hd_d : u.nest + rest = d := DyckWord.nest_insidePart_add_outsidePart hd_ne
      have hd_l : d.toList = u.nest.toList ++ rest.toList := by rw [← hd_d]; rfl
      set L := u.nest.toList.length
      have htake_L : d.toList.take L = u.nest.toList := by
        rw [hd_l, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
      have ha_ne : a ≠ [] := by
        intro ha0; subst ha0
        have hh := DyckWord.head_eq_U d (DyckWord.toList_ne_nil.mpr hd_ne)
        simp [← hab, patI] at hh
      by_cases hge_L : L ≤ a.length
      · have ha_sp : a = u.nest.toList ++ a.drop L := by
          conv_lhs => rw [← List.take_append_drop L a]
          have ht : a.take L = u.nest.toList := by
            have h1 := congrArg (List.take L) hab
            rw [List.append_assoc, List.take_append_of_le_length hge_L, htake_L] at h1
            exact h1
          rw [ht]
        have hrest_in : patI <:+: rest.toList := ⟨a.drop L, b, List.append_cancel_left (by
          have h1 := hab.trans hd_l
          conv_lhs at h1 => rw [ha_sp]
          simpa only [List.append_assoc] using h1)⟩
        have hlt_rest : rest.semilength < k := by
          rw [← hlen]; exact DyckWord.semilength_outsidePart_lt hd_ne
        obtain ⟨c, hc_r, hc_deg⟩ := (ih rest.semilength hlt_rest rest rfl).mp hrest_in
        exact ⟨c, by rw [dyckChunks_of_ne_zero hd_ne]; exact List.mem_cons_of_mem _ hc_r, hc_deg⟩
      · have hlt_L : a.length < L := Nat.lt_of_not_ge hge_L
        have ha_ge : a.length + 6 ≤ L := by
          by_contra hlt6
          have hr_b : 1 ≤ L - a.length ∧ L - a.length ≤ 5 := by omega
          have htL : u.nest.toList = a ++ patI.take (L - a.length) := by
            rw [← htake_L, ← hab, List.take_append_of_le_length (by simp [patI]; omega),
              List.take_append, List.take_of_length_le (le_of_lt hlt_L)]
          have hc_eq := u.nest.count_U_eq_count_D
          have hlast_D := DyckWord.getLast_eq_D u.nest
            (DyckWord.toList_ne_nil.mpr DyckWord.nest_ne_zero)
          have hpref6 := d.count_D_le_count_U (a.length + 6)
          have ht6 : d.toList.take (a.length + 6) = a ++ patI := by
            rw [← hab, List.take_append_of_le_length (by simp [patI]),
              List.take_of_length_le (by simp [patI])]
          rw [ht6] at hpref6
          rcases (by omega : L - a.length = 1 ∨ L - a.length = 2 ∨ L - a.length = 3 ∨
              L - a.length = 4 ∨ L - a.length = 5) with hr | hr | hr | hr | hr
          · rw [hr] at htL; rw [htL] at hc_eq
            simp only [patI, List.take, List.count_append, List.count_cons, List.count_nil,
              beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq] at hc_eq hpref6; omega
          · rw [hr] at htL; simp [htL, patI] at hlast_D
          · rw [hr] at htL; rw [htL] at hc_eq
            simp only [patI, List.take, List.count_append, List.count_cons, List.count_nil,
              beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq] at hc_eq hpref6; omega
          · rw [hr] at htL; simp [htL, patI] at hlast_D
          · rw [hr] at htL; rw [htL] at hc_eq
            simp only [patI, List.take, List.count_append, List.count_cons, List.count_nil,
              beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq] at hc_eq hpref6; omega
        refine ⟨u.nest, by rw [dyckChunks_of_ne_zero hd_ne]; exact List.mem_cons_self, ?_⟩
        rw [DyckWord.insidePart_nest, stdInfDegree_le_iff]
        intro ⟨htec_u, hch_u⟩
        have ha_head : a = DyckStep.U :: a.tail := by
          rcases a with _ | ⟨s, a₁⟩
          · exact absurd rfl ha_ne
          · have hh := congrArg (·[0]?) hab
            rw [hd_l] at hh
            change some s = some DyckStep.U at hh
            simpa using congrArg (· :: a₁) (Option.some.inj hh)
        have hL_len : L = u.toList.length + 2 := by simp [L, DyckWord.nest]
        rcases eq_or_lt_of_le ha_ge with heq6 | hlt6
        · have hsuf_u : patS <:+ u.toList := ⟨a.tail, by
            have ht := htake_L
            rw [← hab, ← heq6, List.take_append_of_le_length (by simp [patI]),
              List.take_of_length_le (by simp [patI]), ha_head] at ht
            have ht' : ([DyckStep.U] ++ (a.tail ++ patS)) ++ [DyckStep.D] =
                ([DyckStep.U] ++ u.toList) ++ [DyckStep.D] := by
              simpa [patI, patS, DyckWord.nest, List.append_assoc] using ht
            exact List.append_cancel_left (List.append_cancel_right ht')⟩
          exact (trailingEmptyCount_le_one_iff u).mp htec_u hsuf_u
        · have hin_u : patI <:+: u.toList := by
            set b₁ := u.toList.drop (a.tail.length + 6)
            refine ⟨a.tail, b₁, ?_⟩
            have ha_tl : a.length = a.tail.length + 1 := by
              simpa using congrArg List.length ha_head
            have hbound : a.tail.length + 6 ≤ u.toList.length := by omega
            have ht_eq : u.toList.take (a.tail.length + 6) = a.tail ++ patI := by
              have h1 := congrArg (fun l ↦ (l.drop 1).take (a.tail.length + 6)) hab
              rw [hd_l] at h1
              have hr1 : ((u.nest.toList ++ rest.toList).drop 1).take (a.tail.length + 6) =
                  u.toList.take (a.tail.length + 6) := by
                change ((u.toList ++ [DyckStep.D]) ++ rest.toList).take _ = _
                rw [List.append_assoc, List.take_append_of_le_length hbound]
              have hl1 : ((a ++ patI ++ b).drop 1).take (a.tail.length + 6) = a.tail ++ patI := by
                conv_lhs => rw [ha_head]
                change ((a.tail ++ patI) ++ b).take _ = _
                rw [List.take_append_of_le_length (by simp [patI]),
                  List.take_of_length_le (by simp [patI])]
              rw [hl1, hr1] at h1
              exact h1.symm
            conv_rhs => rw [← List.take_append_drop (a.tail.length + 6) u.toList, ht_eq]
          have hlt_u : u.semilength < k := by
            rw [← hlen]; exact DyckWord.semilength_insidePart_lt hd_ne
          obtain ⟨c', hc'_m, hc'_d⟩ := (ih u.semilength hlt_u u rfl).mp hin_u
          exact hc'_d (hch_u c' hc'_m)
    · obtain ⟨cs₁, cs₂, hcs_eq⟩ := List.append_of_mem hc
      have hc_in_d : c.toList <:+: d.toList := ⟨cs₁.sum.toList, cs₂.sum.toList, by
        conv_rhs => rw [← dyckChunks_sum d, hcs_eq, List.sum_append, List.sum_cons]
        change cs₁.sum.toList ++ c.toList ++ cs₂.sum.toList =
          cs₁.sum.toList ++ (c.toList ++ cs₂.sum.toList)
        simp⟩
      have hc_l : c.toList = [DyckStep.U] ++ c.insidePart.toList ++ [DyckStep.D] := by
        conv_lhs => rw [chunk_eq_insidePart_nest hc]
        rfl
      rw [stdInfDegree_le_iff, not_and_or] at hdeg
      rcases hdeg with htec | hch
      · rw [trailingEmptyCount_le_one_iff, Classical.not_not] at htec
        obtain ⟨p, hp⟩ := htec
        have hin_c : patI <:+: c.toList := ⟨[DyckStep.U] ++ p, [], by
          rw [hc_l, ← hp]; simp [patI, List.append_assoc]⟩
        exact hin_c.trans hc_in_d
      · push Not at hch
        obtain ⟨c', hc'_m, hc'_gt⟩ := hch
        have hlt_ci : c.insidePart.semilength < k := by
          rw [← hlen, ← dyckChunks_sum d]
          exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hc))
            (semilength_mem_sum_le_of_mem hc)
        have hin_u : patI <:+: c.insidePart.toList :=
          (ih c.insidePart.semilength hlt_ci c.insidePart rfl).mpr
            ⟨c', hc'_m, Nat.not_le_of_lt hc'_gt⟩
        have hu_in_c : c.insidePart.toList <:+: c.toList := ⟨[DyckStep.U], [DyckStep.D], hc_l.symm⟩
        exact (hin_u.trans hu_in_c).trans hc_in_d

/-- Forbidden-pattern characterization of `stdQuasiMinRPFLang`: a word `w` belongs to `𝒟_{r_qmin}`
iff `w ∈ dyckLanguage`, `w` avoids substring `)()())`, and `w` avoids suffix `)()()`. -/
theorem mem_stdQuasiMinRPFLang_iff_avoids (w : List DyckStep) :
    w ∈ stdQuasiMinRPFLang ↔
      w ∈ dyckLanguage ∧
        ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w) ∧
        ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D] <:+ w) := by
  refine ⟨fun hw ↦ ?_, fun ⟨hdw, hn_in, hn_suf⟩ ↦ ?_⟩
  · obtain ⟨d, hdw, hd⟩ := (mem_stdInflationLang_iff w 1).mp hw
    subst hdw
    rw [stdInfDegree_le_iff] at hd
    refine ⟨toList_mem_dyckLanguage d, ?_, (trailingEmptyCount_le_one_iff d).mp hd.1⟩
    rw [infix_pat_iff_exists_chunk_gt_one d.semilength d rfl]
    rintro ⟨c, hc, hnot⟩
    exact hnot (hd.2 c hc)
  · rw [dyckLanguage_def] at hdw
    obtain ⟨d, rfl⟩ := hdw
    rw [toList_mem_stdQuasiMinRPFLang_iff, stdInfDegree_le_iff]
    refine ⟨(trailingEmptyCount_le_one_iff d).mpr hn_suf, fun c hc ↦ ?_⟩
    by_contra hnot
    exact hn_in ((infix_pat_iff_exists_chunk_gt_one d.semilength d rfl).mpr ⟨c, hc, hnot⟩)

/-! ### Why a second incremental inflation set is not useful for orthogonal binary attributes -/

/-- `stdInflationLang 1` equals `stdQuasiMinRPFLang`. -/
theorem stdInflationLang_one : stdInflationLang 1 = stdQuasiMinRPFLang := by rfl

/-- Appending `k` contiguous empty pairs to a nonzero minimal RPF word `w` produces a word of
exact standard inflationary degree `k`. -/
theorem stdInfDegree_add_contiguousEmptyPairs_of_mem_min {w : DyckWord}
    (hw_min : w.toList ∈ stdMinNatRPFLang) (hw_ne : w ≠ 0) (k : ℕ) :
    stdInfDegree (w + contiguousEmptyPairs k) = k := by
  have hw0 : stdInfDegree w = 0 := (stdInfDegree_eq_zero_iff w).mpr hw_min
  obtain ⟨htec_w, hch_w⟩ := (stdInfDegree_le_iff w 0).mp (le_of_eq hw0)
  have hch_all :
      (((dyckChunks (w + contiguousEmptyPairs k)).map fun c ↦ stdInfDegree c.insidePart).foldr
        max 0) = 0 := by
    rw [← Nat.le_zero, foldr_max_le_iff]
    intro c hc
    rw [dyckChunks_add, dyckChunks_contiguousEmptyPairs, List.mem_append] at hc
    rcases hc with hcw | hck
    · exact hch_w c hcw
    · rw [(List.mem_replicate.mp hck).2]; simp
  have htec_wk : trailingEmptyCount (w + contiguousEmptyPairs k) = k := by
    rcases trailingEmptyCount_split w with ⟨m, rfl, hm⟩ | ⟨u, hu, hlast, hw_eq⟩
    · have hm1 : m = 1 := by
        rcases m with _ | _ | m
        · simp at hw_ne
        · rfl
        · omega
      subst hm1
      rw [← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs]; omega
    · have h0 : trailingEmptyCount w = 0 := Nat.eq_zero_of_le_zero htec_w
      rw [h0, contiguousEmptyPairs_zero, add_zero] at hw_eq
      rw [hw_eq]
      exact trailingEmptyCount_add_contiguousEmptyPairs hu hlast k
  rw [stdInfDegree_eq, htec_wk, hch_all, Nat.max_zero]

/-- Encoding of a positive natural number and a single binary attribute in `stdInflationLang 1` via
an optional single trailing `emptyPair`. -/
noncomputable def encodeSingleBinaryAttr (n : { n : ℕ // 0 < n }) (b : Bool) : DyckWord :=
  rpfNatSpellWord n.1 + if b then emptyPair else 0

theorem encodeSingleBinaryAttr_def (n : { n : ℕ // 0 < n }) (b : Bool) :
    encodeSingleBinaryAttr n b = rpfNatSpellWord n.1 + if b then emptyPair else 0 := by rfl

@[simp] theorem encodeSingleBinaryAttr_false (n : { n : ℕ // 0 < n }) :
    encodeSingleBinaryAttr n false = rpfNatSpellWord n.1 := by simp [encodeSingleBinaryAttr_def]

@[simp] theorem encodeSingleBinaryAttr_true (n : { n : ℕ // 0 < n }) :
    encodeSingleBinaryAttr n true = rpfNatSpellWord n.1 + emptyPair := by
  simp [encodeSingleBinaryAttr_def]

/-- `encodeSingleBinaryAttr n b` always lands in `stdInflationLang 1`. -/
theorem encodeSingleBinaryAttr_mem_stdInflationLang_one (n : { n : ℕ // 0 < n }) (b : Bool) :
    (encodeSingleBinaryAttr n b).toList ∈ stdInflationLang 1 := by
  rw [toList_mem_stdInflationLang_iff, encodeSingleBinaryAttr_def]
  have hw_ne : rpfNatSpellWord n.1 ≠ 0 := (rpfNatSpellWord_eq_zero_iff n.1).not.mpr n.2.ne'
  cases b
  · have h0 := stdInfDegree_add_contiguousEmptyPairs_of_mem_min
      (rpfNatSpellWord_mem_stdMinNatRPFLang n.1) hw_ne 0
    simp at h0 ⊢; omega
  · have h1 := stdInfDegree_add_contiguousEmptyPairs_of_mem_min
      (rpfNatSpellWord_mem_stdMinNatRPFLang n.1) hw_ne 1
    simp at h1 ⊢; omega

/-- `encodeSingleBinaryAttr n b` preserves natural evaluation `n.1`. -/
@[simp] theorem rpfNatEval_encodeSingleBinaryAttr (n : { n : ℕ // 0 < n }) (b : Bool) :
    rpfNatEval (encodeSingleBinaryAttr n b) = n.1 := by
  have hw_ne : rpfNatSpellWord n.1 ≠ 0 := (rpfNatSpellWord_eq_zero_iff n.1).not.mpr n.2.ne'
  cases b
  · simp [rpfNatEval_rpfNatSpellWord]
  · simp [emptyPair_def, rpfNatEval_append_emptyPair hw_ne, rpfNatEval_rpfNatSpellWord]

/-- `encodeSingleBinaryAttr n b` belongs to `stdMinNatRPFLang` iff `b = false`. -/
theorem encodeSingleBinaryAttr_mem_stdMinNatRPFLang_iff (n : { n : ℕ // 0 < n })
    (b : Bool) : (encodeSingleBinaryAttr n b).toList ∈ stdMinNatRPFLang ↔ b = false := by
  rw [← stdInfDegree_eq_zero_iff]
  have hw_ne : rpfNatSpellWord n.1 ≠ 0 := (rpfNatSpellWord_eq_zero_iff n.1).not.mpr n.2.ne'
  cases b
  · simpa using stdInfDegree_add_contiguousEmptyPairs_of_mem_min
      (rpfNatSpellWord_mem_stdMinNatRPFLang n.1) hw_ne 0
  · simp [← contiguousEmptyPairs_one, stdInfDegree_add_contiguousEmptyPairs_of_mem_min
      (rpfNatSpellWord_mem_stdMinNatRPFLang n.1) hw_ne 1]

/-- `Function.uncurry encodeSingleBinaryAttr` is injective on `{ n : ℕ // 0 < n } × Bool`. -/
theorem encodeSingleBinaryAttr_injective :
    Function.Injective (Function.uncurry encodeSingleBinaryAttr) := by
  rintro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ h
  dsimp only [Function.uncurry] at h
  have hn : n₁ = n₂ := Subtype.ext (by
    have he := congrArg rpfNatEval h; simpa using he)
  subst hn
  have hb := congrArg stdInfDegree h
  have hw_ne : rpfNatSpellWord n₁.1 ≠ 0 := (rpfNatSpellWord_eq_zero_iff n₁.1).not.mpr n₁.2.ne'
  have hw0 : stdInfDegree (rpfNatSpellWord n₁.1) = 0 :=
    (stdInfDegree_eq_zero_iff _).mpr (rpfNatSpellWord_mem_stdMinNatRPFLang n₁.1)
  cases b₁ <;> cases b₂ <;>
    simp [hw0, ← contiguousEmptyPairs_one, stdInfDegree_add_contiguousEmptyPairs_of_mem_min
      (rpfNatSpellWord_mem_stdMinNatRPFLang n₁.1) hw_ne] at hb ⊢

/-- For any nonzero minimal RPF word `w`, `w + contiguousEmptyPairs k` lies in `stdInflationLang 2`
iff `k ≤ 2`. -/
theorem add_contiguousEmptyPairs_mem_stdInflationLang_two_iff {w : DyckWord}
    (hw_min : w.toList ∈ stdMinNatRPFLang) (hw_ne : w ≠ 0) (k : ℕ) :
    (w + contiguousEmptyPairs k).toList ∈ stdInflationLang 2 ↔ k ≤ 2 := by
  rw [toList_mem_stdInflationLang_iff,
    stdInfDegree_add_contiguousEmptyPairs_of_mem_min hw_min hw_ne k]

private def terminalR2EquivFin3 {w : DyckWord} (hw_min : w.toList ∈ stdMinNatRPFLang)
    (hw_ne : w ≠ 0) :
    { d : DyckWord // d.toList ∈ stdInflationLang 2 ∧ ∃ k : ℕ, d = w + contiguousEmptyPairs k } ≃
      Fin 3 where
  toFun d := ⟨d.1.semilength - w.semilength, by
    rcases d with ⟨d_val, hd2, k, rfl⟩
    have hk : k ≤ 2 :=
      (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne k).mp hd2
    simp [DyckWord.semilength_add]; omega⟩
  invFun i := ⟨w + contiguousEmptyPairs i.1,
    (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne i.1).mpr (by omega),
    i.1, rfl⟩
  left_inv d := by
    rcases d with ⟨d, hd2, k, rfl⟩
    ext1; simp [DyckWord.semilength_add]
  right_inv i := by ext1; simp [DyckWord.semilength_add]

/-- No embedding exists from `Bool × Bool` into the `stdInflationLang 2` terminal-empty-pair
inflations of a nonzero minimal RPF word `w`. -/
theorem isEmpty_twoAttr_suffix_emb {w : DyckWord} (hw_min : w.toList ∈ stdMinNatRPFLang)
    (hw_ne : w ≠ 0) :
    IsEmpty ((Bool × Bool) ↪
      { d : DyckWord //
        d.toList ∈ stdInflationLang 2 ∧ ∃ k : ℕ, d = w + contiguousEmptyPairs k }) := by
  refine ⟨fun emb ↦ ?_⟩
  have hcard := Fintype.card_le_of_injective (terminalR2EquivFin3 hw_min hw_ne ∘ emb)
    ((terminalR2EquivFin3 hw_min hw_ne).injective.comp emb.injective)
  simp at hcard

/-- There is no injective encoding of two binary attributes `Bool × Bool` into the `R_2` terminal
suffixes `w + contiguousEmptyPairs k` of a nonzero minimal word `w`. -/
theorem not_exists_injective_twoAttr_suffix {w : DyckWord} (hw_min : w.toList ∈ stdMinNatRPFLang)
    (hw_ne : w ≠ 0) :
    ¬ ∃ enc : Bool × Bool →
        { d : DyckWord //
          d.toList ∈ stdInflationLang 2 ∧ ∃ k : ℕ, d = w + contiguousEmptyPairs k },
      Function.Injective enc := by
  rintro ⟨enc, henc⟩
  exact (isEmpty_twoAttr_suffix_emb hw_min hw_ne).false ⟨enc, henc⟩

/-- Naive concatenation of two optional single-empty-pair attribute suffixes onto `w`. -/
def naiveTwoAttrEncode (w : DyckWord) (b₁ b₂ : Bool) : DyckWord :=
  w + (if b₁ then emptyPair else 0) + (if b₂ then emptyPair else 0)

theorem naiveTwoAttrEncode_def (w : DyckWord) (b₁ b₂ : Bool) :
    naiveTwoAttrEncode w b₁ b₂ =
      w + (if b₁ then emptyPair else 0) + (if b₂ then emptyPair else 0) := by rfl

/-- `naiveTwoAttrEncode w b₁ b₂` lands in `stdInflationLang 2` for every nonzero minimal `w`, with
`(false, false)` giving `w` and `(true, true)` giving `w + ()()`, but collides at `(true, false)`
and `(false, true)`. -/
theorem naiveTwoAttrEncode_mem_and_collision {w : DyckWord} (hw_min : w.toList ∈ stdMinNatRPFLang)
    (hw_ne : w ≠ 0) :
    (∀ b₁ b₂, (naiveTwoAttrEncode w b₁ b₂).toList ∈ stdInflationLang 2) ∧
      naiveTwoAttrEncode w false false = w ∧
      naiveTwoAttrEncode w true true = w + contiguousEmptyPairs 2 ∧
      naiveTwoAttrEncode w true false = naiveTwoAttrEncode w false true := by
  refine ⟨fun b₁ b₂ ↦ ?_, by simp [naiveTwoAttrEncode_def], ?_,
    by simp [naiveTwoAttrEncode_def]⟩
  · cases b₁ <;> cases b₂
    · simpa [naiveTwoAttrEncode_def] using
        (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne 0).mpr (by omega)
    · simpa [naiveTwoAttrEncode_def] using
        (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne 1).mpr (by omega)
    · simpa [naiveTwoAttrEncode_def] using
        (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne 1).mpr (by omega)
    · have h2 : w + emptyPair + emptyPair = w + contiguousEmptyPairs 2 := by
        rw [contiguousEmptyPairs_succ, contiguousEmptyPairs_one, add_assoc]
      simpa [naiveTwoAttrEncode_def, h2] using
        (add_contiguousEmptyPairs_mem_stdInflationLang_two_iff hw_min hw_ne 2).mpr le_rfl
  · simp [naiveTwoAttrEncode_def, contiguousEmptyPairs_succ, add_assoc]

/-- Ambiguity of `(())()` for `w = rpfNatSpellWord 2`: `(true, false)` and `(false, true)` both
produce `(())()`. -/
theorem naiveTwoAttrEncode_rpfNatSpellWord_two_collision :
    naiveTwoAttrEncode (rpfNatSpellWord 2) true false = rpfNatSpellWord 2 + emptyPair ∧
      naiveTwoAttrEncode (rpfNatSpellWord 2) false true = rpfNatSpellWord 2 + emptyPair := by
  simp [naiveTwoAttrEncode_def]

/-- Any disambiguation rule `dec` from the `R_2` terminal suffixes of `w` to `Bool × Bool` fails
surjectivity (hence destroys orthogonality of the two binary attributes). -/
theorem not_surjective_twoAttr_disambiguate {w : DyckWord} (hw_min : w.toList ∈ stdMinNatRPFLang)
    (hw_ne : w ≠ 0)
    (dec : { d : DyckWord //
      d.toList ∈ stdInflationLang 2 ∧ ∃ k : ℕ, d = w + contiguousEmptyPairs k } → Bool × Bool) :
    ¬ Function.Surjective dec := by
  intro hsurj
  have hcard := Fintype.card_le_of_surjective (dec ∘ (terminalR2EquivFin3 hw_min hw_ne).symm)
    (hsurj.comp (terminalR2EquivFin3 hw_min hw_ne).symm.surjective)
  simp at hcard

/-- A `DyckWord` evaluates to `1` under `rpfNatEval` iff it equals `contiguousEmptyPairs k` for
some `k ≥ 1`. -/
theorem rpfNatEval_eq_one_iff (d : DyckWord) :
    rpfNatEval d = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ d = contiguousEmptyPairs k := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · rcases trailingEmptyCount_split d with ⟨k, rfl, _⟩ | ⟨u, hu, hlast, hd_eq⟩
    · rcases k with _ | k
      · simp at h1
      · exact ⟨k + 1, by omega, rfl⟩
    · exfalso
      rw [hd_eq, rpfNatEval_add_contiguousEmptyPairs hu] at h1
      have hgt1 : 1 < rpfNatEval u := rpfNatEval_one_lt_of_last_ne hu (emptyPair_def ▸ hlast)
      omega
  · rintro ⟨k, hk, rfl⟩
    simp [Nat.ne_of_gt hk]

/-- The fiber of words in `stdInflationLang 2` evaluating to `1` consists of `{(), ()(), ()()()}`.
-/
theorem stdInflationLang_two_eval_one_eq :
    { d : DyckWord | d.toList ∈ stdInflationLang 2 ∧ rpfNatEval d = 1 } =
      ({emptyPair, contiguousEmptyPairs 2, contiguousEmptyPairs 3} : Set DyckWord) := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    toList_mem_stdInflationLang_iff, rpfNatEval_eq_one_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hd2, k, hk1, rfl⟩
    rw [stdInfDegree_contiguousEmptyPairs] at hd2
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> simp
  · rcases h with rfl | rfl | rfl
    · exact ⟨by rw [← contiguousEmptyPairs_one, stdInfDegree_contiguousEmptyPairs]; omega,
        1, le_rfl, by simp⟩
    · exact ⟨by rw [stdInfDegree_contiguousEmptyPairs]; omega, 2, by omega, rfl⟩
    · exact ⟨by rw [stdInfDegree_contiguousEmptyPairs], 3, by omega, rfl⟩

/-- Unrestricted `R_2` fiber impossibility: no surjective evaluation-preserving decoding exists from
nonzero words of `stdInflationLang 2` onto `{ n : ℕ // 0 < n } × Bool × Bool`. -/
theorem not_exists_surjective_r2_twoAttr :
    ¬ ∃ f : { d : DyckWord // d.toList ∈ stdInflationLang 2 ∧ d ≠ 0 } →
        { n : ℕ // 0 < n } × Bool × Bool,
      (∀ d, (f d).1.1 = rpfNatEval d.1) ∧ Function.Surjective f := by
  rintro ⟨f, heval, hsurj⟩
  let onePos : { n : ℕ // 0 < n } := ⟨1, Nat.one_pos⟩
  have hex : ∀ b : Bool × Bool, ∃ k : Fin 3,
      ∃ hd : (contiguousEmptyPairs (k.1 + 1)).toList ∈ stdInflationLang 2 ∧
          contiguousEmptyPairs (k.1 + 1) ≠ 0,
        f ⟨contiguousEmptyPairs (k.1 + 1), hd⟩ = (onePos, b) := fun b ↦ by
    obtain ⟨⟨d, hd2, hd_ne⟩, hfb⟩ := hsurj (onePos, b)
    have hd_ev : rpfNatEval d = 1 := by
      have h1 := heval ⟨d, hd2, hd_ne⟩; rw [hfb] at h1; exact h1.symm
    have hmem : d ∈ ({emptyPair, contiguousEmptyPairs 2, contiguousEmptyPairs 3} : Set DyckWord) :=
      stdInflationLang_two_eval_one_eq ▸ ⟨hd2, hd_ev⟩
    rcases hmem with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, ⟨by simpa using hd2, by simp⟩, by simpa using hfb⟩
    · exact ⟨⟨1, by omega⟩, ⟨hd2, hd_ne⟩, hfb⟩
    · exact ⟨⟨2, by omega⟩, ⟨hd2, hd_ne⟩, hfb⟩
  choose g hg_mem hg_eq using hex
  have hcard := Fintype.card_le_of_injective g fun b₁ b₂ hb ↦ by
    have h1 := hg_eq b₁
    have h2 := hg_eq b₂
    have hsub : (⟨contiguousEmptyPairs ((g b₁).1 + 1), hg_mem b₁⟩ :
        { d : DyckWord // d.toList ∈ stdInflationLang 2 ∧ d ≠ 0 }) =
        ⟨contiguousEmptyPairs ((g b₂).1 + 1), hg_mem b₂⟩ :=
      Subtype.ext (congrArg (fun x : Fin 3 ↦ contiguousEmptyPairs (x.1 + 1)) hb)
    rw [hsub, h2] at h1
    exact (Prod.mk.inj h1).2.symm
  simp at hcard

end Papers.arxiv_2102_02777
