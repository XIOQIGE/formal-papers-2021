module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.ConstantBlocks

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Data.List.Sublists

/-!
# Section 3 (Part III): `XP` Algorithm for `StringEquationsWithDeletions` in `r + c`

Formalization of **Proposition 4 (`prop:del-rc-XP`)** of *Parameterized String Equations*
(`arXiv:2104.14171`): `StringEquationsWithDeletions` belongs to `XP` when parameterized by `r + c`
(`prop_4_StringEquationsWithDeletions_mem_XP_numEquations_add_maxEqSize`), proved by enumerating
block starting points and computing a longest common subsequence per block variable via
`PaperLib.Complexity.longestCommonSubseqFuel`.
-/

public section

namespace Papers.arxiv_2104_14171

open PaperLib PaperLib.Complexity
open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Proposition 4 (`prop:del-rc-XP`): `StringEquationsWithDeletions ∈ XP` for `r + c` -/

private def eqOccOffset (sys : StringEquationsSystem) (i : ℕ) : ℕ :=
  ((sys.equations.take i).map fun eq ↦ eq.blocks.length).sum

private def totalOccurrences (sys : StringEquationsSystem) : ℕ :=
  (sys.equations.map fun eq ↦ eq.blocks.length).sum

private def sliceEndIdx (sys : StringEquationsSystem) (starts : List ℕ) (i q : ℕ) : ℕ :=
  let eq := sys.equations.getD i default
  if q + 1 < eq.blocks.length then starts.getD (eqOccOffset sys i + (q + 1)) 0 else eq.target.length

private def sliceAt (sys : StringEquationsSystem) (starts : List ℕ) (i q : ℕ) : List ℕ :=
  let eq := sys.equations.getD i default
  let j := starts.getD (eqOccOffset sys i + q) 0
  let j' := sliceEndIdx sys starts i q
  (eq.target.drop j).take (j' - j)

private def startsMonotoneBool (sys : StringEquationsSystem) (starts : List ℕ) : Bool :=
  (List.range sys.numEquations).all fun i ↦
    let eq := sys.equations.getD i default
    (List.range eq.blocks.length).all fun q ↦
      let j := starts.getD (eqOccOffset sys i + q) 0
      let j' := sliceEndIdx sys starts i q
      decide (j ≤ j') && decide (j' ≤ eq.target.length)

private def slicesForBlock (sys : StringEquationsSystem) (starts : List ℕ) (b : ℕ) :
    List (List ℕ) :=
  (List.range sys.numEquations).flatMap fun i ↦
    let eq := sys.equations.getD i default
    ((List.range eq.blocks.length).filter fun q ↦ eq.blocks.getD q 0 == b).map fun q ↦
      sliceAt sys starts i q

private def rcCert (sys : StringEquationsSystem) (starts : List ℕ) (fuel : ℕ) :
    List (ℕ × List ℕ) :=
  sys.blockVars.map fun b ↦ (b, longestCommonSubseqFuel (slicesForBlock sys starts b) fuel)

private def checkRCBranch (inst : StringEquationsWithDeletionsInstance) (fuel code : ℕ) : Bool :=
  let sys := inst.system
  let starts := radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) code
  let cert := rcCert sys starts fuel
  wellFormedBool sys &&
    startsMonotoneBool sys starts &&
    (sys.blockVars.all fun b ↦ decide (1 ≤ (lookupCert cert b).length)) &&
    (sys.equations.all fun eq ↦ isSubseqBool (evalBlocks (lookupCert cert) eq.blocks) eq.target) &&
    decide ((sys.equations.map fun eq ↦
      eq.target.length - (evalBlocks (lookupCert cert) eq.blocks).length).sum ≤ inst.maxDeletions)

private def searchRCPadded (inst : StringEquationsWithDeletionsInstance) (pad : ℕ) : Bool :=
  (List.range pad).any fun code ↦ checkRCBranch inst pad code

private def rcBits (inst : StringEquationsWithDeletionsInstance) : ℕ :=
  totalOccurrences inst.system * (inst.system.maxTargetLen + 1).size

private theorem exists_split_of_append_sublist :
    ∀ {u v T : List ℕ}, u ++ v <+ T → ∃ k ≤ T.length, u <+ T.take k ∧ v <+ T.drop k
  | [], _, T, h => ⟨0, Nat.zero_le _, List.nil_sublist _, by simpa using h⟩
  | _ :: _, _, [], h => by cases h
  | a :: u', v, b :: T', h => by
    cases h with
    | cons _ h' =>
      obtain ⟨k, hk, hu, hv⟩ := exists_split_of_append_sublist (u := a :: u') (v := v) (T := T') h'
      exact ⟨k + 1, Nat.succ_le_succ hk, List.Sublist.cons b hu, by simpa using hv⟩
    | cons_cons _ h' =>
      obtain ⟨k, hk, hu, hv⟩ := exists_split_of_append_sublist (u := u') (v := v) (T := T') h'
      exact ⟨k + 1, Nat.succ_le_succ hk, List.Sublist.cons_cons a hu, by simpa using hv⟩

private theorem exists_monotone_slices_of_flatMap_sublist {σ : ℕ → List ℕ} :
    ∀ (bs T : List ℕ), evalBlocks σ bs <+ T →
      ∃ js : List ℕ, js.length = bs.length ∧
        (∀ q < bs.length,
          let j := js.getD q 0
          let j' := if q + 1 < bs.length then js.getD (q + 1) 0 else T.length
          j ≤ j' ∧ j' ≤ T.length ∧ σ (bs.getD q 0) <+ (T.drop j).take (j' - j))
  | [], T, _ => ⟨[], rfl, fun q hq ↦ by simp at hq⟩
  | [b], T, h => by
    refine ⟨[0], rfl, fun q hq ↦ ?_⟩
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0
    simp only [List.length_singleton, Nat.zero_add, lt_self_iff_false, ↓reduceIte,
      List.getD_cons_zero, Nat.zero_le, le_rfl, List.drop_zero, Nat.sub_zero, List.take_length,
      true_and]
    simpa [evalBlocks_eq_flatMap] using h
  | b₁ :: b₂ :: rest, T, h => by
    rw [evalBlocks_cons] at h
    obtain ⟨k, hk_le, hb₁, hrest⟩ := exists_split_of_append_sublist h
    obtain ⟨js', hjs'_len, hjs'_prop⟩ :=
      exists_monotone_slices_of_flatMap_sublist (b₂ :: rest) (T.drop k) hrest
    let js := 0 :: js'.map (· + k)
    refine ⟨js, by simp [js, hjs'_len], fun q hq ↦ ?_⟩
    cases q with
    | zero =>
      have h0_lt : 0 < js'.length := by rw [hjs'_len]; simp
      have h0_prop := hjs'_prop 0 (by simp)
      have hjs'0_le : js'.getD 0 0 ≤ (T.drop k).length := h0_prop.1.trans h0_prop.2.1
      have hjs1 : js.getD 1 0 = js'.getD 0 0 + k := by
        simp [js, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
      have hlt1 : 0 + 1 < (b₁ :: b₂ :: rest).length := by simp
      have hjs0 : js.getD 0 0 = 0 := rfl
      simp only [hlt1, ↓reduceIte, hjs0, hjs1, List.getD_cons_zero, Nat.zero_le, List.drop_zero,
        Nat.sub_zero, true_and]
      have hbound : js'.getD 0 0 + k ≤ T.length := by
        simp only [List.length_drop] at hjs'0_le; omega
      refine ⟨hbound, hb₁.trans ?_⟩
      have htake_pre : T.take k = (T.take (js'.getD 0 0 + k)).take k := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_pre]
      exact List.take_sublist k _
    | succ q' =>
      have hq'_lt : q' < (b₂ :: rest).length := by simp only [List.length_cons] at hq ⊢; omega
      have hq'_js : q' < js'.length := hjs'_len ▸ hq'_lt
      have hprop := hjs'_prop q' hq'_lt
      have hj_eq : js.getD (q' + 1) 0 = js'.getD q' 0 + k := by
        simp [js, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq'_js]
      have hcond_iff : (q' + 1 + 1 < (b₁ :: b₂ :: rest).length) ↔
        (q' + 1 < (b₂ :: rest).length) := by
        simp only [List.length_cons]; omega
      by_cases hnext : q' + 1 < (b₂ :: rest).length
      · have hnext_js : q' + 1 < js'.length := hjs'_len ▸ hnext
        have hj'_eq : js.getD (q' + 1 + 1) 0 = js'.getD (q' + 1) 0 + k := by
          simp [js, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext_js]
        have hcond1 : q' + 1 + 1 < (b₁ :: b₂ :: rest).length := hcond_iff.2 hnext
        simp only [hnext, ↓reduceIte] at hprop
        simp only [hcond1, ↓reduceIte, hj_eq, hj'_eq, List.getD_cons_succ]
        have hdrop_len : (T.drop k).length = T.length - k := List.length_drop
        refine ⟨by omega, by omega, ?_⟩
        rw [show js'.getD (q' + 1) 0 + k - (js'.getD q' 0 + k) =
            js'.getD (q' + 1) 0 - js'.getD q' 0 by omega,
          Nat.add_comm (js'.getD q' 0) k, ← List.drop_drop]
        exact hprop.2.2
      · have hcond1 : ¬(q' + 1 + 1 < (b₁ :: b₂ :: rest).length) := fun h ↦ hnext (hcond_iff.1 h)
        simp only [hnext, ↓reduceIte] at hprop
        simp only [hcond1, ↓reduceIte, hj_eq, List.getD_cons_succ]
        have hdrop_len : (T.drop k).length = T.length - k := List.length_drop
        refine ⟨by omega, le_rfl, ?_⟩
        rw [show T.length - (js'.getD q' 0 + k) = (T.drop k).length - js'.getD q' 0 by omega,
          Nat.add_comm (js'.getD q' 0) k, ← List.drop_drop]
        exact hprop.2.2

private theorem flatMap_sublist_of_monotone_slices {σ : ℕ → List ℕ} {T : List ℕ} :
    ∀ (bs js : List ℕ),
      (∀ q < bs.length,
        let j := js.getD q 0
        let j' := if q + 1 < bs.length then js.getD (q + 1) 0 else T.length
        j ≤ j' ∧ j' ≤ T.length ∧ σ (bs.getD q 0) <+ (T.drop j).take (j' - j)) →
      evalBlocks σ bs <+ T := by
  intro bs js h
  suffices ∀ (k : ℕ), k ≤ bs.length →
      let endK := if k < bs.length then js.getD k 0 else T.length
      evalBlocks σ (bs.take k) <+ T.take endK by
    have hfull := this bs.length le_rfl
    simp only [lt_self_iff_false, ↓reduceIte, List.take_length] at hfull
    exact hfull
  intro k hk
  induction k with
  | zero => simp [evalBlocks_eq_flatMap]
  | succ k ih =>
    have hk_lt : k < bs.length := hk
    have hprev := ih (Nat.le_of_lt hk_lt)
    simp only [hk_lt, ↓reduceIte] at hprev
    have hstep := h k hk_lt
    dsimp only at hstep
    rw [List.take_succ_eq_append_getElem hk_lt, evalBlocks_append]
    set endNext := if k + 1 < bs.length then js.getD (k + 1) 0 else T.length
    have hsplit : T.take endNext = T.take (js.getD k 0) ++
        (T.drop (js.getD k 0)).take (endNext - js.getD k 0) := by
      have h1 : T.take (js.getD k 0) = (T.take endNext).take (js.getD k 0) := by
        rw [List.take_take, Nat.min_eq_left hstep.1]
      have h2 : (T.drop (js.getD k 0)).take (endNext - js.getD k 0) =
          (T.take endNext).drop (js.getD k 0) := by
        rw [List.drop_take]
      rw [h1, h2, List.take_append_drop]
    dsimp only
    rw [hsplit]
    refine hprev.append ?_
    have hget : bs.getD k 0 = bs[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    simp only [evalBlocks_eq_flatMap, List.flatMap_singleton, ← hget]
    exact hstep.2.2

private theorem eqOccOffset_bounds (sys : StringEquationsSystem) :
    (∀ i < sys.numEquations,
      eqOccOffset sys i + (sys.equations.getD i default).blocks.length ≤
        totalOccurrences sys) ∧
    (∀ i j, i < j → j < sys.numEquations →
      eqOccOffset sys i + (sys.equations.getD i default).blocks.length ≤
        eqOccOffset sys j) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have hi_len : i < sys.equations.length := hi
    have hsplit := (List.take_append_drop (i + 1) sys.equations).symm
    have hsum_eq : totalOccurrences sys =
        ((sys.equations.take (i + 1)).map (·.blocks.length)).sum +
          ((sys.equations.drop (i + 1)).map (·.blocks.length)).sum := by
      unfold totalOccurrences
      conv_lhs => rw [hsplit, List.map_append, List.sum_append]
    rw [List.take_succ_eq_append_getElem hi_len, List.map_append, List.sum_append] at hsum_eq
    simp only [eqOccOffset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len,
      Option.getD_some, List.map_singleton, List.sum_singleton] at hsum_eq ⊢
    omega
  · have hj_len : j < sys.equations.length := hj
    have hi_len : i < sys.equations.length := hij.trans hj_len
    have htake : sys.equations.take j =
        sys.equations.take (i + 1) ++ (sys.equations.drop (i + 1)).take (j - (i + 1)) := by
      rw [← List.take_add, show i + 1 + (j - (i + 1)) = j by omega]
    have hsum_j : eqOccOffset sys j =
        ((sys.equations.take (i + 1)).map (·.blocks.length)).sum +
          (((sys.equations.drop (i + 1)).take (j - (i + 1))).map (·.blocks.length)).sum := by
      unfold eqOccOffset
      rw [htake, List.map_append, List.sum_append]
    rw [List.take_succ_eq_append_getElem hi_len, List.map_append, List.sum_append] at hsum_j
    simp only [eqOccOffset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len,
      Option.getD_some, List.map_singleton, List.sum_singleton] at hsum_j ⊢
    omega

private theorem slicesForBlock_props (sys : StringEquationsSystem) (starts : List ℕ) (b : ℕ) :
    (slicesForBlock sys starts b).length ≤ totalOccurrences sys ∧
      (∀ seg ∈ slicesForBlock sys starts b, seg.length ≤ sys.maxTargetLen) ∧
      (b ∈ sys.blockVars → slicesForBlock sys starts b ≠ []) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold slicesForBlock totalOccurrences
    have hle : ((List.range sys.numEquations).flatMap fun i ↦
        let eq := sys.equations.getD i default
        ((List.range eq.blocks.length).filter fun q ↦ eq.blocks.getD q 0 == b).map fun q ↦
          sliceAt sys starts i q).length ≤
        ((List.range sys.numEquations).map fun i ↦
          (sys.equations.getD i default).blocks.length).sum := by
      rw [List.length_flatMap]
      have hgen : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
          (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg x List.mem_cons_self
          have := ih fun y hy ↦ hfg y (List.mem_cons_of_mem x hy)
          omega
      refine hgen _ _ _ fun i _ ↦ ?_
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hmap : ((List.range sys.numEquations).map fun i ↦
        (sys.equations.getD i default).blocks.length) =
        sys.equations.map fun eq ↦ eq.blocks.length :=
      List.ext_getElem (by simp [StringEquationsSystem.numEquations_eq]) fun i h1 _ ↦ by
        simp only [List.length_map, List.length_range, StringEquationsSystem.numEquations_eq] at h1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rwa [hmap] at hle
  · intro seg hseg
    simp only [slicesForBlock, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at hseg
    obtain ⟨i, hi, q, _, rfl⟩ := hseg
    have hi_len : i < sys.equations.length := hi
    have hget : sys.equations.getD i default = sys.equations[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
    have hlen_le : (sliceAt sys starts i q).length ≤
      (sys.equations.getD i default).target.length := by
      unfold sliceAt
      simp only [List.length_take, List.length_drop]
      omega
    exact hlen_le.trans (hget ▸ sys.target_length_le_maxTargetLen (List.getElem_mem hi_len))
  · intro hb
    obtain ⟨eq, heq, hb_eq⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
    obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hb_eq
    intro hnil
    have hmem : sliceAt sys starts i q ∈ slicesForBlock sys starts b := by
      simp only [slicesForBlock, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        beq_iff_eq]
      have hget_eq : sys.equations.getD i default = sys.equations[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hget_b : sys.equations[i].blocks.getD q 0 = b := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, hbq]
      exact ⟨i, hi, q, ⟨by rw [hget_eq]; exact hq, by rw [hget_eq]; exact hget_b⟩, rfl⟩
    rw [hnil] at hmem; simp at hmem

private theorem searchRCPadded_eq_true_iff (inst : StringEquationsWithDeletionsInstance) :
    searchRCPadded inst (2 ^ rcBits inst) = true ↔ inst ∈ StringEquationsWithDeletions := by
  unfold searchRCPadded
  rw [List.any_eq_true]
  set sys := inst.system
  set pad := 2 ^ rcBits inst
  constructor
  · rintro ⟨code, _, hchk⟩
    simp only [checkRCBranch, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, isSubseqBool_eq_true_iff] at hchk
    obtain ⟨⟨⟨⟨hwf, _⟩, hne⟩, hsub⟩, hdel⟩ := hchk
    let starts := radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) code
    let σ := lookupCert (rcCert sys starts pad)
    exact ⟨hwf, σ, fun b hb ↦ List.ne_nil_of_length_pos (of_decide_eq_true (hne b hb)),
      hsub, of_decide_eq_true hdel⟩
  · rintro ⟨hwf, σ, hne, hsub, hdel⟩
    have hwf_b : wellFormedBool sys = true := wellFormedBool_eq_true_iff.2 hwf
    have hex_js : ∀ i < sys.numEquations, ∃ js : List ℕ,
        js.length = (sys.equations.getD i default).blocks.length ∧
          ∀ q < (sys.equations.getD i default).blocks.length,
            let eq := sys.equations.getD i default
            let j := js.getD q 0
            let j' := if q + 1 < eq.blocks.length then js.getD (q + 1) 0 else eq.target.length
            j ≤ j' ∧ j' ≤ eq.target.length ∧
              σ (eq.blocks.getD q 0) <+ (eq.target.drop j).take (j' - j) := by
      intro i hi
      have hi_len : i < sys.equations.length := hi
      have hget : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
      rw [hget]
      exact exists_monotone_slices_of_flatMap_sublist _ _ (hsub _ (List.getElem_mem hi_len))
    classical
    choose! jsFn hjsLen hjsProp using hex_js
    let starts : List ℕ := (List.range sys.numEquations).flatMap jsFn
    have hstarts_len : starts.length = totalOccurrences sys := by
      unfold starts totalOccurrences
      rw [List.length_flatMap]
      have hmap : ((List.range sys.numEquations).map fun i ↦ (jsFn i).length) =
          sys.equations.map fun eq ↦ eq.blocks.length :=
        List.ext_getElem (by simp [StringEquationsSystem.numEquations_eq]) fun i h1 _ ↦ by
          simp only [List.length_map, List.length_range,
            StringEquationsSystem.numEquations_eq] at h1
          simp [hjsLen i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rw [hmap]
    have hstarts_getD : ∀ i < sys.numEquations, ∀ q < (sys.equations.getD i default).blocks.length,
        starts.getD (eqOccOffset sys i + q) 0 = (jsFn i).getD q 0 := by
      intro i hi q hq
      have hsplit : List.range sys.numEquations =
          List.range i ++ [i] ++ (List.range (sys.numEquations - (i + 1))).map (· + (i + 1)) := by
        have h1 := List.range_add (m := sys.numEquations - i) (n := i)
        rw [show i + (sys.numEquations - i) = sys.numEquations by omega] at h1
        have h2 : sys.numEquations - i = 1 + (sys.numEquations - (i + 1)) := by omega
        rw [h2, List.range_add, List.map_append] at h1
        simp only [List.range_one, List.map_singleton, Nat.add_zero, List.map_map] at h1
        rw [h1, ← List.append_assoc]
        congr 1; congr 1
        funext x
        simp only [Function.comp_apply]; omega
      have hpre_len : ((List.range i).flatMap jsFn).length = eqOccOffset sys i := by
        rw [List.length_flatMap]
        unfold eqOccOffset
        have hmap : ((List.range i).map fun m ↦ (jsFn m).length) =
            (sys.equations.take i).map fun eq ↦ eq.blocks.length := by
          have hi_le : i ≤ sys.equations.length := Nat.le_of_lt hi
          refine List.ext_getElem (by simp [hi_le]) fun m h1 _ ↦ ?_
          simp only [List.length_map, List.length_range] at h1
          have hm_ne : m < sys.numEquations := h1.trans hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, hjsLen m hm_ne,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_ne, Option.getD_some]
          rfl
        rw [hmap]
      have hq_js : q < (jsFn i).length := (hjsLen i hi).symm ▸ hq
      have hst_eq : starts = (List.range i).flatMap jsFn ++ (jsFn i ++
          ((List.range (sys.numEquations - (i + 1))).map (· + (i + 1))).flatMap jsFn) := by
        unfold starts
        rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
      rw [hst_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega :
          ((List.range i).flatMap jsFn).length ≤ eqOccOffset sys i + q),
        hpre_len, Nat.add_sub_cancel_left, List.getElem?_append_left hq_js]
    have hstarts_lt : ∀ x ∈ starts, x < sys.maxTargetLen + 1 := by
      intro x hx
      simp only [starts, List.mem_flatMap, List.mem_range] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hxi
      have hq_blk : q < (sys.equations.getD i default).blocks.length := hjsLen i hi ▸ hq
      have hprop := hjsProp i hi q hq_blk
      have hget_q : (jsFn i).getD q 0 = (jsFn i)[q] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      have hx_le : (jsFn i)[q] ≤ (sys.equations.getD i default).target.length :=
        hget_q ▸ hprop.1.trans hprop.2.1
      have hi_len : i < sys.equations.length := hi
      have hget_eq : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
      have ht_le := hget_eq ▸ sys.target_length_le_maxTargetLen (List.getElem_mem hi_len)
      omega
    obtain ⟨code, hcode_lt, hdec⟩ :=
      exists_code_radixDecode (Nat.succ_pos sys.maxTargetLen) hstarts_lt
    rw [hstarts_len] at hcode_lt hdec
    have hpad_ge : (sys.maxTargetLen + 1) ^ totalOccurrences sys ≤ pad := by
      calc (sys.maxTargetLen + 1) ^ totalOccurrences sys
          ≤ (2 ^ (sys.maxTargetLen + 1).size) ^ totalOccurrences sys :=
            Nat.pow_le_pow_left (lt_two_pow_size _).le _
        _ = pad := by rw [← pow_mul, mul_comm]; rfl
    refine ⟨code, List.mem_range.2 (hcode_lt.trans_le hpad_ge), ?_⟩
    have hmono : startsMonotoneBool sys starts = true := by
      simp only [startsMonotoneBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      intro i hi q hq
      have hprop := hjsProp i hi q hq
      have hj := hstarts_getD i hi q hq
      have hj' : sliceEndIdx sys starts i q =
          if q + 1 < (sys.equations.getD i default).blocks.length then (jsFn i).getD (q + 1) 0
          else (sys.equations.getD i default).target.length := by
        unfold sliceEndIdx; dsimp only
        split_ifs with hnext
        · exact hstarts_getD i hi (q + 1) hnext
        · rfl
      rw [hj, hj']
      exact ⟨hprop.1, hprop.2.1⟩
    let σ' := lookupCert (rcCert sys starts pad)
    have hσ'_eq : ∀ b ∈ sys.blockVars,
        σ' b = longestCommonSubseqFuel (slicesForBlock sys starts b) pad :=
      fun b hb ↦ lookupCert_map_of_mem sys.nodup_blockVars _ hb
    have hfuel_ok : ∀ b ∈ sys.blockVars,
        lcsRadixBase (slicesForBlock sys starts b) ^ (slicesForBlock sys starts b).length ≤
          pad := by
      intro b _
      obtain ⟨hlen_le, hseg_le, _⟩ := slicesForBlock_props sys starts b
      have hbase_le : lcsRadixBase (slicesForBlock sys starts b) ≤ sys.maxTargetLen + 1 :=
        lcsRadixBase_le hseg_le
      calc lcsRadixBase (slicesForBlock sys starts b) ^ (slicesForBlock sys starts b).length
          ≤ (sys.maxTargetLen + 1) ^ (slicesForBlock sys starts b).length :=
            Nat.pow_le_pow_left hbase_le _
        _ ≤ (sys.maxTargetLen + 1) ^ totalOccurrences sys :=
            Nat.pow_le_pow_right (Nat.succ_pos _) hlen_le
        _ ≤ pad := hpad_ge
    have hσ_sub_slices : ∀ b ∈ sys.blockVars, ∀ seg ∈ slicesForBlock sys starts b, σ b <+ seg := by
      intro b _ seg hseg
      simp only [slicesForBlock, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        beq_iff_eq] at hseg
      obtain ⟨i, hi, q, ⟨hq, hbq⟩, rfl⟩ := hseg
      have hprop := hjsProp i hi q hq
      have hj := hstarts_getD i hi q hq
      have hj' : sliceEndIdx sys starts i q =
          if q + 1 < (sys.equations.getD i default).blocks.length then (jsFn i).getD (q + 1) 0
          else (sys.equations.getD i default).target.length := by
        unfold sliceEndIdx; dsimp only
        split_ifs with hnext
        · exact hstarts_getD i hi (q + 1) hnext
        · rfl
      unfold sliceAt
      rw [hj, hj', ← hbq]
      exact hprop.2.2
    have hlen_ge : ∀ b ∈ sys.blockVars, (σ b).length ≤ (σ' b).length := by
      intro b hb
      rw [hσ'_eq b hb]
      exact length_le_longestCommonSubseqFuel
        ((slicesForBlock_props sys starts b).2.2 hb) (hfuel_ok b hb) (hσ_sub_slices b hb)
    have hsub' : ∀ eq ∈ sys.equations, evalBlocks σ' eq.blocks <+ eq.target := by
      intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
      have hi_ne : i < sys.numEquations := hi
      have hget_eq : sys.equations.getD i default = sys.equations[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rfl
      refine flatMap_sublist_of_monotone_slices sys.equations[i].blocks (jsFn i) fun q hq ↦ ?_
      have hq' : q < (sys.equations.getD i default).blocks.length := hget_eq.symm ▸ hq
      have hprop := hjsProp i hi_ne q hq'
      rw [hget_eq] at hprop
      refine ⟨hprop.1, hprop.2.1, ?_⟩
      set b := sys.equations[i].blocks.getD q 0
      have hb_mem : b ∈ sys.blockVars := by
        have hget_b : b = sys.equations[i].blocks[q] := by
          simp [b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
        rw [hget_b]
        exact StringEquationsSystem.mem_blockVars_iff.2
          ⟨sys.equations[i], List.getElem_mem hi, List.getElem_mem hq⟩
      rw [hσ'_eq b hb_mem]
      have hseg_mem : sliceAt sys starts i q ∈ slicesForBlock sys starts b := by
        simp only [slicesForBlock, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          beq_iff_eq]
        exact ⟨i, hi_ne, q, ⟨hq', by rw [hget_eq]⟩, rfl⟩
      have hsub_seg := longestCommonSubseqFuel_sublist
        ((slicesForBlock_props sys starts b).2.2 hb_mem) (hfuel_ok b hb_mem) hseg_mem
      have hj := hstarts_getD i hi_ne q hq'
      have hj' : sliceEndIdx sys starts i q =
          if q + 1 < sys.equations[i].blocks.length then (jsFn i).getD (q + 1) 0
          else sys.equations[i].target.length := by
        unfold sliceEndIdx; dsimp only
        rw [hget_eq]
        split_ifs with hnext
        · exact hstarts_getD i hi_ne (q + 1) (hget_eq.symm ▸ hnext)
        · rfl
      unfold sliceAt at hsub_seg
      rwa [hj, hj', hget_eq] at hsub_seg
    have hdel' : (sys.equations.map fun eq ↦
        eq.target.length - (evalBlocks σ' eq.blocks).length).sum ≤ inst.maxDeletions := by
      have hterm : ∀ eq ∈ sys.equations,
          eq.target.length - (evalBlocks σ' eq.blocks).length ≤
            eq.target.length - (evalBlocks σ eq.blocks).length := by
        intro eq heq
        refine Nat.sub_le_sub_left ?_ _
        simp only [evalBlocks_eq_flatMap]
        rw [List.length_flatMap, List.length_flatMap]
        have hgen : ∀ (bs : List ℕ), (∀ b ∈ bs, (σ b).length ≤ (σ' b).length) →
            (bs.map fun b ↦ (σ b).length).sum ≤ (bs.map fun b ↦ (σ' b).length).sum := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b bs' ihb =>
            simp only [List.map_cons, List.sum_cons]
            have := hbs b List.mem_cons_self
            have := ihb fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
            omega
        exact hgen eq.blocks fun b hb ↦
          hlen_ge b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, hb⟩)
      have hsum_le : ∀ (eqs : List StringEquation) (f g : StringEquation → ℕ),
          (∀ eq ∈ eqs, f eq ≤ g eq) → (eqs.map f).sum ≤ (eqs.map g).sum := by
        intro eqs f g hfg
        induction eqs with
        | nil => simp
        | cons eq rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg eq List.mem_cons_self
          have := ih fun e he ↦ hfg e (List.mem_cons_of_mem eq he)
          omega
      exact (hsum_le sys.equations _ _ hterm).trans hdel
    simp only [checkRCBranch, sys, pad, hdec, Bool.and_eq_true, hwf_b, hmono, true_and,
      List.all_eq_true, isSubseqBool_eq_true_iff, decide_eq_true_eq]
    refine ⟨⟨fun b hb ↦ ?_, hsub'⟩, hdel'⟩
    have := List.length_pos_iff_ne_nil.2 (hne b hb)
    have := hlen_ge b hb
    change 1 ≤ (σ' b).length
    omega

private theorem computableInPolyTime_checkRCBranch :
    ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        checkRCBranch p.1.1 p.1.2 p.2)
      (encPair (encPair encStringEquationsDel encUnary) encNat) encBool := by
  let encU := encPair encStringEquationsDel encUnary
  let encP := encPair encU encNat
  have hinst : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ p.1.1)
      encP encStringEquationsDel :=
    (ComputableInPolyTime.fst encStringEquationsDel encUnary).comp (.fst encU encNat)
  have hfuel : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ p.1.2)
      encP encUnary :=
    (ComputableInPolyTime.snd encStringEquationsDel encUnary).comp (.fst encU encNat)
  have hcode : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ p.2)
      encP encNat := .snd encU encNat
  have hsys := computableInPolyTime_del_system hinst
  have hd_bin := computableInPolyTime_del_maxDeletions hinst
  have htot : ComputableInPolyTime
      (fun sys : StringEquationsSystem ↦ totalOccurrences sys)
      encStringEquations encUnary := by
    unfold totalOccurrences
    refine computableInPolyTime_listSumUnary ?_
    exact ComputableInPolyTime.mapWithInput
      (computableInPolyTime_sys_equations ComputableInPolyTime.id')
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_blocks (.snd encStringEquations encStringEquation)))
  have hoff : ComputableInPolyTime
      (fun z : StringEquationsSystem × ℕ ↦ eqOccOffset z.1 z.2)
      (encPair encStringEquations encUnary) encUnary := by
    unfold eqOccOffset
    refine computableInPolyTime_listSumUnary ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.listTakeWithInput
        (computableInPolyTime_sys_equations (.fst encStringEquations encUnary))
        (.snd encStringEquations encUnary)) ?_
    exact (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_eq_blocks
        (.snd (encPair encStringEquations encUnary) encStringEquation))
  have hstarts : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        radixDecode (p.1.1.system.maxTargetLen + 1) (totalOccurrences p.1.1.system) p.2)
      encP (encList encUnary) :=
    computableInPolyTime_radixDecode_bin
      (ComputableInPolyTime.unary_add' (computableInPolyTime_maxTargetLen hsys)
        (ComputableInPolyTime.const 1))
      (htot.comp hsys) hcode
  let encSS := encPair encStringEquations (encList encUnary)
  let encSSI := encPair encSS encUnary
  let encSSIQ := encPair encSSI encUnary
  have hsliceEnd : ComputableInPolyTime
      (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦
        sliceEndIdx z.1.1.1 z.1.1.2 z.1.2 z.2)
      encSSIQ encUnary := by
    unfold sliceEndIdx
    have hsysZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.1.1)
        encSSIQ encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations (encList encUnary)).comp
        ((ComputableInPolyTime.fst encSS encUnary).comp (.fst encSSI encUnary))
    have hstZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.1.2)
        encSSIQ (encList encUnary) :=
      (ComputableInPolyTime.snd encStringEquations (encList encUnary)).comp
        ((ComputableInPolyTime.fst encSS encUnary).comp (.fst encSSI encUnary))
    have hiZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.2)
        encSSIQ encUnary :=
      (ComputableInPolyTime.snd encSS encUnary).comp (.fst encSSI encUnary)
    have hqZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.2)
        encSSIQ encUnary := .snd encSSI encUnary
    have heqZ := ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      (computableInPolyTime_sys_equations hsysZ) hiZ default
    have hq1 := ComputableInPolyTime.unary_add' hqZ (ComputableInPolyTime.const 1)
    have hcond := ComputableInPolyTime.unary_lt' hq1
      ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_eq_blocks heqZ))
    have hidx := ComputableInPolyTime.unary_add' (hoff.comp (hsysZ.prod hiZ)) hq1
    exact (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.listGetDWithInput (encA := encUnary) hstZ hidx 0)
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_target heqZ))).of_enc_eq fun z ↦ by
      dsimp only
      split_ifs <;> simp_all; omega
  have hsliceAt : ComputableInPolyTime
      (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦
        sliceAt z.1.1.1 z.1.1.2 z.1.2 z.2)
      encSSIQ (encList encNat) := by
    unfold sliceAt
    have hsysZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.1.1)
        encSSIQ encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations (encList encUnary)).comp
        ((ComputableInPolyTime.fst encSS encUnary).comp (.fst encSSI encUnary))
    have hstZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.1.2)
        encSSIQ (encList encUnary) :=
      (ComputableInPolyTime.snd encStringEquations (encList encUnary)).comp
        ((ComputableInPolyTime.fst encSS encUnary).comp (.fst encSSI encUnary))
    have hiZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.2)
        encSSIQ encUnary :=
      (ComputableInPolyTime.snd encSS encUnary).comp (.fst encSSI encUnary)
    have hqZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.2)
        encSSIQ encUnary := .snd encSSI encUnary
    have heqZ := ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      (computableInPolyTime_sys_equations hsysZ) hiZ default
    have hj := ComputableInPolyTime.listGetDWithInput (encA := encUnary) hstZ
      (ComputableInPolyTime.unary_add' (hoff.comp (hsysZ.prod hiZ)) hqZ) 0
    exact computableInPolyTime_listSlice (computableInPolyTime_eq_target heqZ) hj
      (ComputableInPolyTime.unary_sub' hsliceEnd hj)
  have hmono : ComputableInPolyTime
      (fun z : StringEquationsSystem × List ℕ ↦ startsMonotoneBool z.1 z.2)
      encSS encBool := by
    unfold startsMonotoneBool
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_numEquations (.fst encStringEquations (encList encUnary)))) ?_
    have hsysI : ComputableInPolyTime (fun z : (StringEquationsSystem × List ℕ) × ℕ ↦ z.1.1)
        encSSI encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations (encList encUnary)).comp (.fst encSS encUnary)
    have heqI := ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      (computableInPolyTime_sys_equations hsysI) (.snd encSS encUnary) default
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_eq_blocks heqI))) ?_
    have hsysZ := hsysI.comp (.fst encSSI encUnary)
    have hstZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.1.2)
        encSSIQ (encList encUnary) :=
      (ComputableInPolyTime.snd encStringEquations (encList encUnary)).comp
        ((ComputableInPolyTime.fst encSS encUnary).comp (.fst encSSI encUnary))
    have hiZ : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.1.2)
        encSSIQ encUnary :=
      (ComputableInPolyTime.snd encSS encUnary).comp (.fst encSSI encUnary)
    have heqZ := ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      (computableInPolyTime_sys_equations hsysZ) hiZ default
    have hj := ComputableInPolyTime.listGetDWithInput (encA := encUnary) hstZ
      (ComputableInPolyTime.unary_add' (hoff.comp (hsysZ.prod hiZ)) (.snd encSSI encUnary)) 0
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' hj hsliceEnd)
      (ComputableInPolyTime.unary_le' hsliceEnd
        ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_eq_target heqZ)))
  let encSSB := encPair encSS encNat
  have hslicesB : ComputableInPolyTime
      (fun z : (StringEquationsSystem × List ℕ) × ℕ ↦ slicesForBlock z.1.1 z.1.2 z.2)
      encSSB encStringList := by
    unfold slicesForBlock
    have hsysB : ComputableInPolyTime (fun z : (StringEquationsSystem × List ℕ) × ℕ ↦ z.1.1)
        encSSB encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations (encList encUnary)).comp (.fst encSS encNat)
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_numEquations hsysB)) ?_
    let encSSBI := encPair encSSB encUnary
    have hsysBI := hsysB.comp (.fst encSSB encUnary)
    have hiBI : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦ z.2)
        encSSBI encUnary := .snd encSSB encUnary
    have heqBI := ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      (computableInPolyTime_sys_equations hsysBI) hiBI default
    have hfilt : ComputableInPolyTime
        (fun z : ((StringEquationsSystem × List ℕ) × ℕ) × ℕ ↦
          let eq := z.1.1.1.equations.getD z.2 default
          (List.range eq.blocks.length).filter fun q ↦ eq.blocks.getD q 0 == z.1.2)
        encSSBI (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_eq_blocks heqBI)))
        ?_
      let encSSBIQ := encPair encSSBI encUnary
      have hbq := ComputableInPolyTime.listGetDWithInput (encA := encNat)
        (computableInPolyTime_eq_blocks (heqBI.comp (.fst encSSBI encUnary)))
        (.snd encSSBI encUnary) 0
      have hb := (ComputableInPolyTime.snd encSS encNat).comp
        ((ComputableInPolyTime.fst encSSB encUnary).comp (.fst encSSBI encUnary))
      exact (ComputableInPolyTime.decide_eq' hbq hb).of_enc_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encSSBIQ := encPair encSSBI encUnary
    have hss := (ComputableInPolyTime.fst encSS encNat).comp
      ((ComputableInPolyTime.fst encSSB encUnary).comp (.fst encSSBI encUnary))
    have hiQ := hiBI.comp (.fst encSSBI encUnary)
    have hqQ : ComputableInPolyTime
        (fun z : (((StringEquationsSystem × List ℕ) × ℕ) × ℕ) × ℕ ↦ z.2)
        encSSBIQ encUnary := .snd encSSBI encUnary
    exact hsliceAt.comp ((hss.prod hiQ).prod hqQ)
  have hcert : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        rcCert p.1.1.system
          (radixDecode (p.1.1.system.maxTargetLen + 1) (totalOccurrences p.1.1.system) p.2)
          p.1.2)
      encP (encList (encPair encNat (encList encNat))) := by
    unfold rcCert
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_blockVars hsys) ?_
    let encPB := encPair encP encNat
    have hb : ComputableInPolyTime
        (fun z : ((StringEquationsWithDeletionsInstance × ℕ) × ℕ) × ℕ ↦ z.2)
        encPB encNat := .snd encP encNat
    have hssPB := (hsys.prod hstarts).comp (.fst encP encNat)
    have hfuelPB := hfuel.comp (.fst encP encNat)
    have hlcs := computableInPolyTime_longestCommonSubseqFuel.comp
      ((hslicesB.comp (hssPB.prod hb)).prod hfuelPB)
    exact hb.prod hlcs
  have hwf := computableInPolyTime_wellFormedBool hsys
  have hmonoP := hmono.comp (hsys.prod hstarts)
  have hne : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        let sys := p.1.1.system
        let cert := rcCert sys
          (radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) p.2) p.1.2
        sys.blockVars.all fun b ↦ decide (1 ≤ (lookupCert cert b).length))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_blockVars hsys) ?_
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_lookupCert_pair (hcert.comp (.fst encP encNat)) (.snd encP encNat)))
  have hsubP : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        let sys := p.1.1.system
        let cert := rcCert sys
          (radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) p.2) p.1.2
        sys.equations.all fun eq ↦ isSubseqBool (evalBlocks (lookupCert cert) eq.blocks) eq.target)
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hsys) ?_
    have hev := computableInPolyTime_evalBlocks_cert
      (hcert.comp (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    exact computableInPolyTime_isSubseqBool hev
      (computableInPolyTime_eq_target (.snd encP encStringEquation))
  have htotDel : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        let sys := p.1.1.system
        let cert := rcCert sys
          (radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) p.2) p.1.2
        (sys.equations.map fun eq ↦
          eq.target.length - (evalBlocks (lookupCert cert) eq.blocks).length).sum)
      encP encUnary := by
    refine computableInPolyTime_listSumUnary ?_
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_sys_equations hsys) ?_
    have hev := computableInPolyTime_evalBlocks_cert
      (hcert.comp (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    exact ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_target (.snd encP encStringEquation)))
      ((ComputableInPolyTime.length_list encNat).comp hev)
  have hdelP : ComputableInPolyTime
      (fun p : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
        let sys := p.1.1.system
        let cert := rcCert sys
          (radixDecode (sys.maxTargetLen + 1) (totalOccurrences sys) p.2) p.1.2
        decide ((sys.equations.map fun eq ↦
          eq.target.length - (evalBlocks (lookupCert cert) eq.blocks).length).sum ≤
            p.1.1.maxDeletions))
      encP encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' hd_bin
        (ComputableInPolyTime.unary_to_binary.comp htotDel))).of_enc_eq fun p ↦ by
      set lhs := (p.1.1.system.equations.map fun eq ↦
        eq.target.length - (evalBlocks (lookupCert (rcCert p.1.1.system
          (radixDecode (p.1.1.system.maxTargetLen + 1) (totalOccurrences p.1.1.system) p.2)
          p.1.2)) eq.blocks).length).sum
      congr 1
      change decide (lhs ≤ p.1.1.maxDeletions) = !decide (p.1.1.maxDeletions < lhs)
      by_cases h : p.1.1.maxDeletions < lhs
      · have hle : ¬lhs ≤ p.1.1.maxDeletions := by omega
        simp [h, hle]
      · have hle : lhs ≤ p.1.1.maxDeletions := by omega
        simp [h, hle]
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hwf hmonoP) hne) hsubP) hdelP

/-- **Proposition 4 (`prop:del-rc-XP`, `arXiv:2104.14171`, §3)**:
`StringEquationsWithDeletions` belongs to `XP` when parameterized by `r + c`
(`numEquations + maxEqSize`). -/
theorem prop_4_StringEquationsWithDeletions_mem_XP_numEquations_add_maxEqSize :
    StringEquationsWithDeletions ∈ XP encStringEquationsDel
      (fun inst ↦ inst.system.numEquations + inst.system.maxEqSize) := by
  have hf : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦ searchRCPadded p.1 p.2)
      (encPair encStringEquationsDel encUnary) encBool := by
    unfold searchRCPadded
    let encU := encPair encStringEquationsDel encUnary
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp (.snd encStringEquationsDel encUnary)) ?_
    exact (computableInPolyTime_checkRCBranch.comp
      ((ComputableInPolyTime.fst encU encUnary).prod
        (ComputableInPolyTime.unary_to_binary.comp (.snd encU encUnary)))).of_enc_eq fun _ ↦ rfl
  have hν : ComputableInPolyTime rcBits encStringEquationsDel encUnary := by
    unfold rcBits totalOccurrences
    have hsys := computableInPolyTime_del_system ComputableInPolyTime.id'
    have htot : ComputableInPolyTime
        (fun inst : StringEquationsWithDeletionsInstance ↦
          (inst.system.equations.map fun eq ↦ eq.blocks.length).sum)
        encStringEquationsDel encUnary :=
      computableInPolyTime_listSumUnary
        (ComputableInPolyTime.mapWithInput (computableInPolyTime_sys_equations hsys)
          ((ComputableInPolyTime.length_list encNat).comp
            (computableInPolyTime_eq_blocks (.snd encStringEquationsDel encStringEquation))))
    have ht1_sz := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_maxTargetLen hsys)
          (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_mul.comp (htot.prod ht1_sz)
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have hbound (inst : StringEquationsWithDeletionsInstance) :
      C * 2 ^ (D * rcBits inst) * ((encStringEquationsDel inst).length + 1) ^ D ≤
        (C * 3 ^ (D * (inst.system.numEquations + inst.system.maxEqSize) ^ 2)) *
          ((encStringEquationsDel inst).length + 1) ^
            (D * (inst.system.numEquations + inst.system.maxEqSize) ^ 2 + D) := by
    set L := (encStringEquationsDel inst).length
    set t := inst.system.maxTargetLen
    set κ := inst.system.numEquations + inst.system.maxEqSize
    have ht_le_sys : t ≤ (encStringEquations inst.system).length := by
      dsimp only [t]
      simp only [StringEquationsSystem.maxTargetLen_eq]
      have hfold_le : ∀ (l : List ℕ)
        (init B : ℕ), init ≤ B → (∀ x ∈ l, x ≤ B) →
          l.foldl max init ≤ B := by
        intro l init B hi hl
        induction l generalizing init with
        | nil => exact hi
        | cons a ls ihl =>
          exact ihl (max init a) (max_le hi (hl a List.mem_cons_self)) fun y hy ↦
            hl y (List.mem_cons_of_mem a hy)
      refine hfold_le _ 0 _ (Nat.zero_le _) fun x hx ↦ ?_
      obtain ⟨eq, heq, rfl⟩ := List.mem_map.1 hx
      have hsum_le : (inst.system.equations.map fun e ↦ e.target.length).sum ≤
          (encStringEquations inst.system).length := by
        rw [encStringEquations_apply]
        clear heq
        induction inst.system.equations with
        | nil => simp
        | cons e rest ih =>
          have htl : ∀ ts : List ℕ, ts.length ≤ (encList encNat ts).length := by
            intro ts
            induction ts with
            | nil => simp
            | cons _ _ iht =>
              simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
          have := htl e.target
          simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame,
            encStringEquation_apply, length_encPair]
          omega
      exact (List.le_sum_of_mem (List.mem_map.2 ⟨eq, heq, rfl⟩)).trans hsum_le
    have hsys_le_L : (encStringEquations inst.system).length ≤ L := by
      simp only [L, encStringEquationsDel_apply, length_encPair]; omega
    have ht_le_L : t ≤ L := ht_le_sys.trans hsys_le_L
    have h2s : 2 ^ (t + 1).size ≤ 3 * (L + 1) :=
      (Nat.two_pow_size_le (t + 1)).trans (by omega)
    have htot_le : totalOccurrences inst.system ≤ κ ^ 2 := by
      have hrc : totalOccurrences inst.system ≤
          inst.system.numEquations * inst.system.maxEqSize := by
        simp only [totalOccurrences, StringEquationsSystem.numEquations_eq]
        have hlen :=
          List.sum_le_length_nsmul
          (inst.system.equations.map fun eq ↦ eq.blocks.length) inst.system.maxEqSize fun x hx ↦ by
            obtain ⟨eq, heq, rfl⟩ := List.mem_map.1 hx
            exact inst.system.blocks_length_le_maxEqSize heq
        simpa [List.length_map, smul_eq_mul] using hlen
      have hsq : inst.system.numEquations * inst.system.maxEqSize ≤ κ ^ 2 := by
        dsimp only [κ]; nlinarith
      exact hrc.trans hsq
    have hexp : 2 ^ (D * rcBits inst) ≤ (3 * (L + 1)) ^ (D * κ ^ 2) := by
      calc 2 ^ (D * (totalOccurrences inst.system * (t + 1).size))
          = (2 ^ (t + 1).size) ^ (D * totalOccurrences inst.system) := by
            rw [← pow_mul]; congr 1; ring
        _ ≤ (3 * (L + 1)) ^ (D * totalOccurrences inst.system) := Nat.pow_le_pow_left h2s _
        _ ≤ (3 * (L + 1)) ^ (D * κ ^ 2) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D htot_le)
    calc C * 2 ^ (D * rcBits inst) * (L + 1) ^ D
        ≤ C * (3 * (L + 1)) ^ (D * κ ^ 2) * (L + 1) ^ D := by gcongr
      _ = (C * 3 ^ (D * κ ^ 2)) * (L + 1) ^ (D * κ ^ 2 + D) := by rw [mul_pow, pow_add]; ring
  exact mem_XP_iff_exists_computableInO.2
    ⟨_, fun κ ↦ C * 3 ^ (D * κ ^ 2), fun κ ↦ D * κ ^ 2 + D,
      hO.mono_le hbound hbound, fun inst ↦ (searchRCPadded_eq_true_iff inst).symm⟩


/-- Non-vacuity witness for Proposition 4: a non-degenerate multi-equation, multi-block deletion
instance (`r = 2`, `c = 2`, `k = 2`, `d = 2`) belongs to `StringEquationsWithDeletions` with
non-trivial starting points and deletions. -/
theorem prop_4_nonvacuous :
    ∃ inst : StringEquationsWithDeletionsInstance,
      inst.system.numEquations = 2 ∧
      inst.system.maxEqSize = 2 ∧
      inst.system.numBlocks = 2 ∧
      inst.maxDeletions = 2 ∧
      inst ∈ StringEquationsWithDeletions := by
  let inst : StringEquationsWithDeletionsInstance :=
    ⟨⟨[⟨[0, 5, 1, 2], [0, 1]⟩, ⟨[0, 1, 6, 2], [0, 1]⟩]⟩, 2⟩
  refine ⟨inst, by decide, by decide, by decide, rfl, ?_⟩
  refine ⟨by simp [inst, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
    fun b ↦ if b = 0 then [0, 1] else [2], ?_, ?_, ?_⟩
  · intro b hb
    have hbv : inst.system.blockVars = [0, 1] := by decide
    rw [hbv] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · simp at hb
  · intro eq heq
    simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl
    · change [0, 1, 2] <+ [0, 5, 1, 2]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons 5 (List.Sublist.refl [1, 2]))
    · change [0, 1, 2] <+ [0, 1, 6, 2]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1
        (List.Sublist.cons 6 (List.Sublist.refl [2])))
  · decide

end Papers.arxiv_2104_14171
