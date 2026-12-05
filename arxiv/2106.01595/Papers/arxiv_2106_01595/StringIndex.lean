module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.StringConstruction
public import Papers.arxiv_2106_01595.CountingSortEuler

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Edge-Sorted String CPH Index with Maximal Reach Pointers (Theorem 2)

Formalizes Theorem 2 (`main.tex:818-836`) of Nishimoto–Fujisato–Nakashima–Inenaga
(`arXiv:2106.01595`): given any string `S` over a linearly ordered alphabet (strictly generalizing
an integer alphabet `[1..σ]`), the edge-sorted `CPH(S)` together with maximal reach pointers
(`mrp`), `O(1)` Euler-tour ancestor queries, and `O(1)` random access to `PD(S[i..])[k]` via
`PD(S)` is constructed in `O(n log σ_S)` time and `O(n)` space.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.DataStructure

section StringCPHIndex

variable {α : Type*} [LinearOrder α]

/-! ### Helper Lemmas for `cphMrp` -/

/-- Helper: `pd [c] = [0]` for any single character `c`. -/
private theorem pd_singleton_zero (c : α) : pd [c] = [0] := by
  apply List.ext_getElem
  · simp
  · intro k hk _
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    rw [getElem_pd]
    exact Nat.le_zero.mp (pdAt_le [c] 0)

/-- Specification of `cphMrp S i`: lies in `cph S`, is a non-empty prefix of `pd (S.drop i)`,
and is the longest such node in `cph S`. -/
theorem cphMrp_spec (S : List α) {i : ℕ} (hi : i < S.length) :
    cphMrp S i ∈ cph S ∧
    cphMrp S i ≠ [] ∧
    cphMrp S i <+: pd (S.drop i) ∧
    ∀ v ∈ cph S, v <+: pd (S.drop i) → v <+: cphMrp S i := by
  rw [cphMrp_eq_longestPrefixIn S hi]
  obtain ⟨hmem, hpref, hmax⟩ := longestPrefixIn_spec (nil_mem_cph S) (pd (S.drop i))
  have hneS : S ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0_mem : [0] ∈ cph S := zero_mem_cph_of_ne_nil hneS
  have h0_pref : [0] <+: pd (S.drop i) := by
    have hdrop_len : 1 ≤ (S.drop i).length := by rw [List.length_drop]; omega
    have htake1 : (pd (S.drop i)).take 1 = [0] := by
      apply List.ext_getElem
      · rw [List.length_take, length_pd]; simp; omega
      · intro k hk _
        have hk0 : k = 0 := by rw [List.length_take, length_pd] at hk; omega
        subst hk0
        rw [List.getElem_take, getElem_pd]
        exact Nat.le_zero.mp (pdAt_le (S.drop i) 0)
    rw [← htake1]
    exact List.take_prefix 1 _
  have hne : longestPrefixIn (cph S) (pd (S.drop i)) ≠ [] := by
    have hle := (hmax [0] h0_mem h0_pref).length_le
    intro h; rw [h] at hle; simp at hle
  exact ⟨hmem, hne, hpref, hmax⟩

/-- For `i + 1 < S.length`, `slink (cphMrp S i) <+: cphMrp S (i + 1)`. -/
theorem slink_cphMrp_prefix (S : List α) {i : ℕ} (hi : i + 1 < S.length) :
    slink (cphMrp S i) <+: cphMrp S (i + 1) := by
  obtain ⟨hmem, hne, hpref, _⟩ := cphMrp_spec S (by omega : i < S.length)
  obtain ⟨_, _, _, hmax1⟩ := cphMrp_spec S hi
  have hsl_mem : slink (cphMrp S i) ∈ cph S := slink_mem_cph S _ hmem
  have hdrop : S.drop i = S[i]'(by omega) :: S.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have hsl_pref : slink (cphMrp S i) <+: pd (S.drop (i + 1)) := by
    have hlen_pos : 1 ≤ (cphMrp S i).length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
    have htake : cphMrp S i = (pd (S.drop i)).take (cphMrp S i).length := by
      obtain ⟨r, hr⟩ := hpref
      rw [← hr, List.take_left]
    rw [htake, show (cphMrp S i).length = ((cphMrp S i).length - 1) + 1 by omega,
      slink_take, hdrop, slink_pd_cons]
    exact List.take_prefix _ _
  exact hmax1 _ hsl_mem hsl_pref

/-- General uniqueness of `IsRslink` between any node `u ∈ cph S` and any prefix of a PD encoding
of a string `T`. -/
theorem eq_of_isRslink_mem_cph_and_pd_take (S : List α) {v u : List ℕ} {a : ℕ}
    (hu : u ∈ cph S) (hrs_u : IsRslink v a u)
    (T : List α) {L : ℕ} (hL1 : 1 ≤ L) (hLT : L ≤ T.length)
    (hrs_w : IsRslink v a ((pd T).take L)) :
    u = (pd T).take L := by
  obtain ⟨i₁, _, hpd₁⟩ := mem_cph_exists_substring S hu
  have hne₁ : (S.drop i₁).take u.length ≠ [] := by
    intro h; rw [h, pd_nil] at hpd₁; exact hrs_u.1 hpd₁
  have hne₂ : T.take L ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
  have hpd₂ : pd (T.take L) = (pd T).take L := pd_take T L
  have heq₁ := pd_eq_prependPD_slink _ hne₁
  have heq₂ := pd_eq_prependPD_slink _ hne₂
  rw [← hpd₁, hrs_u.2.1, hrs_u.2.2] at heq₁
  rw [hpd₂, hrs_w.2.1, hrs_w.2.2] at heq₂
  exact heq₁.trans heq₂.symm

/-! ### Computing Maximal Reach Pointers (`computeStringMrp`) in `O(n log σ_S)` Time -/

/-- State of the right-to-left maximal reach pointer sweep over `st : StringCPHState` (`pos = 0`).
`mrpNode` has length `S.length - pos + 1`, with `mrpNode[0] = 0` and
`mrpNode[S.length - i] = id of cphMrp S i` for `pos ≤ i < S.length`. -/
structure StringMrpState where
  /-- Current suffix position (`0 ≤ pos ≤ S.length`). -/
  pos : ℕ
  /-- Maximal reach pointer node IDs indexed by node ID `0..(S.length - pos)`. -/
  mrpNode : List ℕ
  /-- Node ID of `cphMrp S pos` (`0` when `pos = S.length`). -/
  lastMrp : ℕ
  /-- Online PD state for `S[pos..]` providing `zeros` for `trimPopRev`. -/
  pdState : OnlinePDState
  /-- Total elementary steps charged during the MRP sweep (excluding `pdState.steps`). -/
  steps : ℕ
  /-- Cumulative climb distance across all iterations. -/
  totalClimb : ℕ

/-- Climbing loop for `computeStringMrp`: starting from `cur` (an ancestor of `cphMrp S (i + 1)`),
climbs `parent` while trimming `popRev` until `avlMapLookup rsl[cur] a = some mId`.
Returns `(mId, climbDist, workSteps)`. -/
def climbMrp (parent depth : List ℕ) (rsl : List AVLNatMap) (i : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _, _ => (0, 0, 1)
  | fuel + 1, cur, popRev, cnt =>
    let dCur := depth.getD cur 0
    let (popRev', a, trimSt) := trimPopRev (i + dCur) popRev cnt
    let tCur := rsl.getD cur .nil
    let lookSt := avlMapLookupSteps tCur a
    match avlMapLookup tCur a with
    | some mId => (mId, 0, trimSt + lookSt)
    | none =>
      if cur = 0 then (0, 0, trimSt + lookSt)
      else
        let (mId, cDist, wSt) :=
          climbMrp parent depth rsl i fuel (parent.getD cur 0) popRev' a
        (mId, cDist + 1, trimSt + lookSt + wSt)

/-- Exact specification of `climbMrp` against a completed `StringCPHState` (`st.pos = 0`). -/
private theorem climbMrp_spec {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0)
    {i : ℕ} (hi : i + 1 < S.length)
    (pdZeros : List ℕ)
    (hzeros : pdZeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1))) :
    ∀ (fuel cur : ℕ) (popRev : List ℕ) (cnt : ℕ),
      cur ≤ S.length →
      st.depth.getD cur 0 < fuel →
      slink (cphMrp S i) <+: nodePath st.parent st.depth st.edgeLabel cur →
      nodePath st.parent st.depth st.edgeLabel cur <+: pd (S.drop (i + 1)) →
      (∃ bound, st.depth.getD cur 0 ≤ bound ∧
        popRev = ((popZerosLE S (S[i]'(by omega)) pdZeros).1).reverse.filter
          (fun z => decide (z ≤ i + bound))) →
      cnt = popRev.length →
      let res := climbMrp st.parent st.depth st.rsl i fuel cur popRev cnt
      res.1 ≤ S.length ∧
      nodePath st.parent st.depth st.edgeLabel res.1 = cphMrp S i ∧
      st.depth.getD res.1 0 + res.2.1 = st.depth.getD cur 0 + 1 ∧
      res.2.2 ≤ (res.2.1 + 1) * (rslLogBound S + 1) + popRev.length := by
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, _, hrlen, _, hp0, hd0, hpar_b, hdep_succ, hpath, hdep_len, hvalid_rsl,
    hlookup, _, _, _, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hplen hdlen hrlen hpar_b hdep_succ hpath hdep_len hvalid_rsl hlookup
  have hdrop_i : S.drop i = S[i]'(by omega) :: S.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  obtain ⟨hm_mem, hm_ne, hm_pref, hm_max⟩ := cphMrp_spec S (by omega : i < S.length)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ fuel ih =>
    intro cur popRev cnt hcur_le hfuel hsl_cur hcur_pd ⟨bound, hbound_ge, hpopRev_eq⟩ hcnt
    set dCur := st.depth.getD cur 0
    set tCur := st.rsl.getD cur .nil
    have hdCur_len : (nodePath st.parent st.depth st.edgeLabel cur).length = dCur :=
      (hdep_len cur hcur_le).symm
    have hcur_eq_take : nodePath st.parent st.depth st.edgeLabel cur =
        (pd (S.drop (i + 1))).take dCur := by
      obtain ⟨r, hr⟩ := hcur_pd
      rw [← hr, List.take_left' hdCur_len]
    have hdCur_lt_drop : dCur < (S.drop i).length := by
      have hl := hcur_pd.length_le
      rw [hdCur_len, length_pd, List.length_drop] at hl
      rw [List.length_drop]; omega
    have hpop_pw : popRev.Pairwise (· > ·) := by
      obtain ⟨hpw_lt, _, _⟩ := popZerosLE_of_zeroPositions S (by omega : i < S.length)
        pdZeros hzeros
      rw [hpopRev_eq]
      exact (List.pairwise_reverse.mpr hpw_lt).filter _
    have htrim := trimPopRev_spec (i + dCur) popRev cnt hpop_pw hcnt
    rcases htr : trimPopRev (i + dCur) popRev cnt with ⟨popRev', a, trimSt⟩
    rw [htr] at htrim
    dsimp only at htrim
    obtain ⟨hpr'_eq, ha_len, htrim_st⟩ := htrim
    have hpr'_filt : popRev' = ((popZerosLE S (S[i]'(by omega)) pdZeros).1).reverse.filter
        (fun z => decide (z ≤ i + dCur)) := by
      rw [hpr'_eq, hpopRev_eq, List.filter_filter]
      have hdCur_le_b : dCur ≤ bound := hbound_ge
      apply List.filter_congr
      intro z _
      by_cases h1 : z ≤ i + bound <;> by_cases h2 : z ≤ i + dCur <;> simp [h1, h2]; omega
    have ha_eq : a = (frontPointers ((pd (S.drop i)).take (dCur + 1))).length := by
      rw [ha_len, hpr'_filt]
      have hfp := frontPointers_take_eq_popped_filter S (i := i) (by omega : i < S.length)
        pdZeros hzeros dCur (by rw [List.length_drop] at hdCur_lt_drop; omega)
      have hrev_filt : (((popZerosLE S (S[i]'(by omega)) pdZeros).1).reverse.filter
          (fun z => decide (z ≤ i + dCur))).length =
          (((popZerosLE S (S[i]'(by omega)) pdZeros).1).filter
            (fun z => decide (z ≤ i + dCur))).length := by
        rw [List.filter_reverse, List.length_reverse]
      rw [hrev_filt, ← hfp]
    have hlook_le : avlMapLookupSteps (st.rsl.getD cur .nil) a ≤ rslLogBound S := by
      have hcard : tCur.elements.card ≤ alphabetSize S + 1 :=
        rsl_card_le_alphabetSize_add_one hinv_copy (by omega : cur ≤ S.length - st.pos)
      have hlog : avlMapLookupSteps (st.rsl.getD cur .nil) a ≤
          2 * Nat.log 2 (tCur.elements.card + 1) + 1 :=
        avlMapLookupSteps_le (hvalid_rsl cur hcur_le).1 a
      have hmono : Nat.log 2 (tCur.elements.card + 1) ≤ Nat.log 2 (alphabetSize S + 2) :=
        Nat.log_mono_right (by omega)
      rw [rslLogBound_eq]; omega
    set w := (pd (S.drop i)).take (dCur + 1)
    have hw_ne : w ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, length_pd, List.length_nil] at this; omega
    have hw_slink : slink w = nodePath st.parent st.depth st.edgeLabel cur := by
      rw [show w = (pd (S.drop i)).take (dCur + 1) from rfl, slink_take, hdrop_i, slink_pd_cons,
        hcur_eq_take]
    have hrs_w : IsRslink (nodePath st.parent st.depth st.edgeLabel cur) a w :=
      ⟨hw_ne, hw_slink, ha_eq.symm⟩
    dsimp only [climbMrp]
    rw [show trimPopRev (i + st.depth.getD cur 0) popRev cnt = (popRev', a, trimSt) from htr]
    dsimp only
    cases hlk : avlMapLookup tCur a with
    | some mId =>
      dsimp only
      have hlk_c : avlMapLookup (st.rsl.getD cur .nil) a = some mId := hlk
      obtain ⟨hm1, hm_le, hrs_m⟩ := (hlookup cur hcur_le a mId).mp hlk_c
      have hm_in_cph : nodePath st.parent st.depth st.edgeLabel mId ∈ cph S := by
        rw [hpath mId hm_le, hpos0, List.drop_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some]
        exact List.getElem_mem _
      have hm_eq_w : nodePath st.parent st.depth st.edgeLabel mId = w :=
        eq_of_isRslink_mem_cph_and_pd_take S hm_in_cph hrs_m (S.drop i) (by omega) (by omega) hrs_w
      have hw_pref_mrp : w <+: cphMrp S i :=
        hm_max w (hm_eq_w ▸ hm_in_cph) (List.take_prefix _ _)
      have hlen_mrp : (cphMrp S i).length ≤ dCur + 1 := by
        have h1 := hsl_cur.length_le
        rw [length_slink, hdCur_len] at h1
        omega
      have hlen_w : w.length = dCur + 1 := by
        rw [List.length_take, length_pd]; omega
      have hw_eq_mrp : w = cphMrp S i := by
        obtain ⟨r, hr⟩ := hw_pref_mrp
        have hrl : r.length = 0 := by
          have := congrArg List.length hr; rw [List.length_append] at this; omega
        rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
        exact hr
      have hm_dep : st.depth.getD mId 0 = dCur + 1 := by
        rw [hdep_len mId hm_le, hm_eq_w, hlen_w]
      exact ⟨hm_le, hm_eq_w.trans hw_eq_mrp, by omega, by omega⟩
    | none =>
      have hw_notin : w ∉ cph S := by
        intro hw_mem
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw_mem
        have hk_le : k ≤ S.length := by rw [length_cph] at hk; omega
        have hk_path : nodePath st.parent st.depth st.edgeLabel k = w := by
          rw [hpath k hk_le, hpos0, List.drop_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk, Option.getD_some, hget]
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          have h0p : nodePath st.parent st.depth st.edgeLabel 0 = [] := by
            rw [hpath 0 (Nat.zero_le _), hpos0, List.drop_zero, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some]
            exact cph_zero S
          rw [h0p] at hk_path
          exact hw_ne hk_path.symm
        have hlk_some := (hlookup cur hcur_le a k).mpr ⟨hk1, hk_le, hk_path.symm ▸ hrs_w⟩
        rw [show st.rsl.getD cur .nil = tCur from rfl, hlk] at hlk_some
        exact absurd hlk_some (by simp)
      have hsl_lt : (slink (cphMrp S i)).length < dCur := by
        by_contra hge
        have hle := hsl_cur.length_le
        rw [hdCur_len] at hle
        have heq_len : (slink (cphMrp S i)).length = dCur := by omega
        have hsl_eq : slink (cphMrp S i) = nodePath st.parent st.depth st.edgeLabel cur := by
          obtain ⟨r, hr⟩ := hsl_cur
          have hrl : r.length = 0 := by
            have := congrArg List.length hr; rw [List.length_append, hdCur_len] at this; omega
          rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
          exact hr
        have hmrp_len : (cphMrp S i).length = dCur + 1 := by
          have h1 : 1 ≤ (cphMrp S i).length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hm_ne)
          rw [length_slink] at heq_len; omega
        have hmrp_eq_w : cphMrp S i = w := by
          obtain ⟨r, hr⟩ := hm_pref
          rw [show w = (pd (S.drop i)).take (dCur + 1) from rfl, ← hr,
            List.take_left' hmrp_len]
        exact hw_notin (hmrp_eq_w ▸ hm_mem)
      have hcur_ne : cur ≠ 0 := by
        intro h0; subst h0; rw [show dCur = st.depth.getD 0 0 from rfl, hd0] at hsl_lt; omega
      simp only [hcur_ne, ↓reduceIte]
      set pCur := st.parent.getD cur 0
      have hpCur_le : pCur ≤ S.length := (hpar_b cur hcur_le).1
      have hdCur_succ : dCur = st.depth.getD pCur 0 + 1 := hdep_succ cur hcur_le hcur_ne
      have hpar_path : nodePath st.parent st.depth st.edgeLabel cur =
          nodePath st.parent st.depth st.edgeLabel pCur ++ [st.edgeLabel.getD cur 0] :=
        nodePath_eq_parent_append hcur_ne hdCur_succ
      have hsl_pCur : slink (cphMrp S i) <+: nodePath st.parent st.depth st.edgeLabel pCur := by
        obtain ⟨r, hr⟩ := hsl_cur
        have hr_ne : r ≠ [] := by
          intro h; rw [h, List.append_nil] at hr
          have := congrArg List.length hr; rw [hdCur_len] at this; omega
        have hdrop_eq := congrArg List.dropLast hr
        rw [List.dropLast_append_of_ne_nil hr_ne, hpar_path, List.dropLast_concat] at hdrop_eq
        exact ⟨r.dropLast, hdrop_eq⟩
      have hpCur_pd : nodePath st.parent st.depth st.edgeLabel pCur <+: pd (S.drop (i + 1)) :=
        (hpar_path ▸ List.prefix_append _ _).trans hcur_pd
      have hih := ih pCur popRev' a hpCur_le (by omega) hsl_pCur hpCur_pd
        ⟨dCur, by omega, hpr'_filt⟩ ha_len
      rcases hrec : climbMrp st.parent st.depth st.rsl i fuel pCur popRev' a with ⟨mId, cDist, wSt⟩
      rw [hrec] at hih
      dsimp only at hih ⊢
      obtain ⟨hm_le, hm_eq, hm_dep, hw_le⟩ := hih
      have hmul : (cDist + 1 + 1) * (rslLogBound S + 1) =
          (cDist + 1) * (rslLogBound S + 1) + (rslLogBound S + 1) := Nat.succ_mul _ _
      exact ⟨hm_le, hm_eq, by omega, by omega⟩

/-- Initial state for `computeStringMrp`. -/
def stringMrpInit (S : List α) : StringMrpState :=
  { pos := S.length
    mrpNode := [0]
    lastMrp := 0
    pdState := onlinePDInit S
    steps := 1
    totalClimb := 0 }

/-- Single right-to-left step of `computeStringMrp` processing suffix `S[i..]`. -/
def stringMrpStep (S : List α) (st : StringCPHState) (ms : StringMrpState) (i : ℕ) :
    StringMrpState :=
  if hi : i < S.length then
    let pdSt' := onlinePDStep S ms.pdState i
    if ms.lastMrp = 0 then
      { pos := i
        mrpNode := ms.mrpNode ++ [1]
        lastMrp := 1
        pdState := pdSt'
        steps := ms.steps + 2
        totalClimb := ms.totalClimb }
    else
      let popped := (popZerosLE S S[i] ms.pdState.zeros).1
      let popRev := popped.reverse
      let revSt := popped.length + 1
      let fuel := st.depth.getD ms.lastMrp 0 + 1
      let (mId, climbDist, climbWork) :=
        climbMrp st.parent st.depth st.rsl i fuel ms.lastMrp popRev popped.length
      { pos := i
        mrpNode := ms.mrpNode ++ [mId]
        lastMrp := mId
        pdState := pdSt'
        steps := ms.steps + revSt + climbWork + 1
        totalClimb := ms.totalClimb + climbDist }
  else ms

/-- Run `stringMrpStep` for `k` iterations down from `pos = k` to `0`. -/
def stringMrpRunFrom (S : List α) (st : StringCPHState) : ℕ → StringMrpState → StringMrpState
  | 0, ms => ms
  | k + 1, ms => stringMrpRunFrom S st k (stringMrpStep S st ms k)

/-- Top-level maximal reach pointer sweep over a completed `StringCPHState`. -/
def computeStringMrp (S : List α) (st : StringCPHState) : StringMrpState :=
  stringMrpRunFrom S st S.length (stringMrpInit S)

/-- Invariant maintained by `stringMrpStep` at position `ms.pos` (`0 ≤ ms.pos ≤ S.length`). -/
@[expose] def StringMrpInv (S : List α) (st : StringCPHState) (ms : StringMrpState) : Prop :=
  ms.pos ≤ S.length ∧
  ms.mrpNode.length = S.length - ms.pos + 1 ∧
  ms.mrpNode.getD 0 0 = 0 ∧
  (∀ i, ms.pos ≤ i → i < S.length →
    ms.mrpNode.getD (S.length - i) 0 ≤ S.length ∧
    nodePath st.parent st.depth st.edgeLabel (ms.mrpNode.getD (S.length - i) 0) = cphMrp S i) ∧
  (ms.pos = S.length → ms.lastMrp = 0) ∧
  (ms.pos < S.length → ms.lastMrp = ms.mrpNode.getD (S.length - ms.pos) 0 ∧ ms.lastMrp ≠ 0) ∧
  OnlinePDInv S ms.pdState ∧
  ms.pdState.pos = ms.pos ∧
  ms.totalClimb + st.depth.getD ms.lastMrp 0 = S.length - ms.pos ∧
  ms.steps + 2 * ms.pdState.zeros.length ≤
    ms.totalClimb * (rslLogBound S + 1) + (S.length - ms.pos) * (rslLogBound S + 5) + 1

private theorem stringMrpInv_init (S : List α) {st : StringCPHState} (hinv : StringCPHInv S st) :
    StringMrpInv S st (stringMrpInit S) := by
  have hd0 : st.depth.getD 0 0 = 0 := hinv.2.2.2.2.2.2.2.1
  unfold StringMrpInv stringMrpInit
  dsimp only
  refine ⟨le_refl _, by simp, rfl, fun i h1 h2 => by omega, fun _ => rfl, fun h => by omega,
    onlinePDInv_init S, onlinePDInit_pos S, by rw [hd0, Nat.add_zero, Nat.sub_self], ?_⟩
  simp [onlinePDInit_zeros]

private theorem stringMrpInv_step (S : List α) {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0)
    (ms : StringMrpState) (i : ℕ) (hpos : ms.pos = i + 1) (hi : i < S.length)
    (hminv : StringMrpInv S st ms) :
    StringMrpInv S st (stringMrpStep S st ms i) := by
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, _, _, _, hp0, hd0, _, _, hpath, hdep_len, _, _, _, _, _, _, _⟩ := hinv
  have hm_st : S.length - st.pos = S.length := by omega
  rw [hm_st] at hplen hdlen hpath hdep_len
  obtain ⟨_, hmlen, hm0, hmrp_all, hlast_eq, hlast_lt, hpdInv, hpdPos, hclimb, hsteps⟩ := hminv
  set m := S.length - ms.pos
  have hm' : S.length - i = m + 1 := by omega
  have hpdInv' : OnlinePDInv S (onlinePDStep S ms.pdState i) :=
    onlinePDInv_step S ms.pdState i (by omega) hi hpdInv
  have hpdPos' : (onlinePDStep S ms.pdState i).pos = i := onlinePDStep_pos S ms.pdState hi
  unfold stringMrpStep
  simp only [hi, ↓reduceDIte]
  by_cases hlast0 : ms.lastMrp = 0
  · simp only [hlast0, ↓reduceIte]
    have hm_zero : m = 0 := by
      by_contra hne
      have := (hlast_lt (by omega)).2
      exact this hlast0
    have hi_last : i = S.length - 1 := by omega
    have hmrp_last : cphMrp S i = [0] := by
      obtain ⟨hmem, hne, hpref, hmax⟩ := cphMrp_spec S hi
      have hdrop1 : S.drop i = [S[i]] := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
      have hpd1 : pd (S.drop i) = [0] := by rw [hdrop1]; exact pd_singleton_zero _
      rw [hpd1] at hpref
      rcases hpref with ⟨r, hr⟩
      have hl : (cphMrp S i).length = 1 := by
        have h1 : 1 ≤ (cphMrp S i).length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
        have h2 := congrArg List.length hr; rw [List.length_append] at h2; simp at h2; omega
      have hrl : r.length = 0 := by
        have h2 := congrArg List.length hr; rw [List.length_append] at h2; simp at h2; omega
      rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
      exact hr
    have hpath_1 : nodePath st.parent st.depth st.edgeLabel 1 = [0] := by
      rw [hpath 1 (by omega), hpos0, List.drop_zero,
        show (1 : ℕ) = S.length - (S.length - 1) by omega,
        cph_getD_sub_eq_cphNode S (by omega)]
      have hsp := cphNode_spec S (i := S.length - 1) (by omega)
      have hdrop1 : S.drop (S.length - 1) = [S[S.length - 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      have hpd1 : pd (S.drop (S.length - 1)) = [0] := by rw [hdrop1]; exact pd_singleton_zero _
      obtain ⟨r, hr⟩ := hsp.2.2
      rw [hpd1] at hr
      have h1 : 1 ≤ (cphNode S (S.length - 1)).length :=
        Nat.succ_le_of_lt (List.length_pos_iff.mpr hsp.2.1)
      have hrl : r.length = 0 := by
        have h2 := congrArg List.length hr; rw [List.length_append] at h2; simp at h2; omega
      rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
      exact hr
    have hd1 : st.depth.getD 1 0 = 1 := by
      rw [hdep_len 1 (by omega), hpath_1]; rfl
    have hz0 : ms.pdState.zeros = [] := by
      have hzp := hpdInv.2.1
      rw [hpdPos, hpos, List.drop_eq_nil_of_le (by omega), pd_nil] at hzp
      have hzn : zeroPositions ([] : List ℕ) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro k hk; exact absurd ((mem_zeroPositions_iff [] k).mp hk).1 (by simp)
      rw [hzn] at hzp; exact hzp
    have hzeros' : (onlinePDStep S ms.pdState i).zeros.length = 1 := by
      rw [onlinePDStep_zeros S ms.pdState hi, hz0]
      have hsp := popZerosLE_spec S S[i] [] (fun z hz => by simp at hz) List.Pairwise.nil
      have hkept : (popZerosLE S S[i] []).2.1 = [] := by
        have := congrArg List.length hsp.1
        rw [List.length_append, List.length_nil] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hkept]; rfl
    unfold StringMrpInv
    simp only [hm']
    refine ⟨by omega, by simp [hmlen], ?_, ?_, fun h => by omega, ?_, hpdInv', hpdPos', ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hm0
    · intro j hj1 hj2
      have hjeq : j = i := by omega
      subst hjeq
      have hget : (ms.mrpNode ++ [1]).getD (S.length - j) 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmlen,
          show S.length - j - (m + 1) = 0 by omega]; rfl
      rw [hget]
      exact ⟨by omega, hpath_1.trans hmrp_last.symm⟩
    · intro _
      have hget : (ms.mrpNode ++ [1]).getD (m + 1) 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmlen, Nat.sub_self]
        rfl
      rw [hget]; exact ⟨rfl, by omega⟩
    · rw [hd1]; rw [hlast0, hd0] at hclimb; omega
    · rw [hzeros', hm_zero]
      rw [hz0, hm_zero] at hsteps
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hsteps
      omega
  · simp only [hlast0, ↓reduceIte]
    have hi1 : i + 1 < S.length := by
      by_contra hge
      exact hlast0 (hlast_eq (by omega))
    have hlast_eq_mrp := (hlast_lt (by omega)).1
    have hlast_spec := hmrp_all (i + 1) (by omega) hi1
    have hm_i1 : m = S.length - (i + 1) := by omega
    have hlast_le : ms.lastMrp ≤ S.length := by
      rw [hlast_eq_mrp, hm_i1]; exact hlast_spec.1
    have hlast_path : nodePath st.parent st.depth st.edgeLabel ms.lastMrp = cphMrp S (i + 1) := by
      rw [hlast_eq_mrp, hm_i1]; exact hlast_spec.2
    have hzeros_i1 :
        ms.pdState.zeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) := by
      have := hpdInv.2.1; rwa [hpdPos, hpos] at this
    obtain ⟨_, hpop_valid, hlen_app⟩ :=
      popZerosLE_of_zeroPositions S hi ms.pdState.zeros hzeros_i1
    set popped := (popZerosLE S S[i] ms.pdState.zeros).1
    set popRev := popped.reverse
    have hpopRev_filt : popRev = popped.reverse.filter (fun z => decide (z ≤ i + S.length)) := by
      symm; apply List.filter_eq_self.mpr
      intro z hz
      rw [List.mem_reverse] at hz
      have := hpop_valid z hz
      exact decide_eq_true (by omega)
    have hlast_pd : nodePath st.parent st.depth st.edgeLabel ms.lastMrp <+: pd (S.drop (i + 1)) :=
      hlast_path ▸ (cphMrp_spec S hi1).2.2.1
    have hlast_dep_le : st.depth.getD ms.lastMrp 0 ≤ S.length := by
      have hl := hlast_pd.length_le
      rw [← hdep_len ms.lastMrp hlast_le, length_pd, List.length_drop] at hl; omega
    have hclimb_all := climbMrp_spec hinv_copy hpos0 hi1 ms.pdState.zeros hzeros_i1
      (st.depth.getD ms.lastMrp 0 + 1) ms.lastMrp popRev popped.length hlast_le (by omega)
      (hlast_path ▸ slink_cphMrp_prefix S hi1) hlast_pd ⟨S.length, hlast_dep_le, hpopRev_filt⟩
      (by simp [popRev])
    rcases hres : climbMrp st.parent st.depth st.rsl i (st.depth.getD ms.lastMrp 0 + 1)
        ms.lastMrp popRev popped.length with ⟨mId, climbDist, climbWork⟩
    rw [hres] at hclimb_all
    dsimp only at hclimb_all
    obtain ⟨hmId_le, hmId_path, hmId_dep, hwork_le⟩ := hclimb_all
    have hmId_ne : mId ≠ 0 := by
      intro h0; subst h0
      have h0p : nodePath st.parent st.depth st.edgeLabel 0 = [] := by
        rw [hpath 0 (Nat.zero_le _), hpos0, List.drop_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_cph]; omega), Option.getD_some]
        exact cph_zero S
      rw [h0p] at hmId_path
      exact (cphMrp_spec S hi).2.1 hmId_path.symm
    have hzeros_step :
        (onlinePDStep S ms.pdState i).zeros.length + popped.length =
          ms.pdState.zeros.length + 1 := by
      rw [onlinePDStep_zeros S ms.pdState hi, List.length_cons]
      have hlen_app' : popped.length + (popZerosLE S S[i] ms.pdState.zeros).2.1.length =
          ms.pdState.zeros.length := hlen_app
      omega
    unfold StringMrpInv
    simp only [hm']
    refine ⟨by omega, by simp [hmlen], ?_, ?_, fun h => by omega, ?_, hpdInv', hpdPos', ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hm0
    · intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · have hget : (ms.mrpNode ++ [mId]).getD (S.length - i) 0 = mId := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmlen,
            show S.length - i - (m + 1) = 0 by omega]; rfl
        rw [hget]; exact ⟨hmId_le, hmId_path⟩
      · have hget : (ms.mrpNode ++ [mId]).getD (S.length - j) 0 =
            ms.mrpNode.getD (S.length - j) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        rw [hget]; exact hmrp_all j (by omega) hj2
    · intro _
      have hget : (ms.mrpNode ++ [mId]).getD (m + 1) 0 = mId := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmlen, Nat.sub_self]
        rfl
      rw [hget]; exact ⟨rfl, hmId_ne⟩
    · omega
    · have hmul1 : (ms.totalClimb + climbDist) * (rslLogBound S + 1) =
          ms.totalClimb * (rslLogBound S + 1) + climbDist * (rslLogBound S + 1) := Nat.add_mul _ _ _
      have hmul2 : (m + 1) * (rslLogBound S + 5) =
          m * (rslLogBound S + 5) + (rslLogBound S + 5) := Nat.succ_mul m (rslLogBound S + 5)
      have hpop_len : popRev.length = popped.length := List.length_reverse
      have hmul3 : (climbDist + 1) * (rslLogBound S + 1) =
          climbDist * (rslLogBound S + 1) + (rslLogBound S + 1) := Nat.succ_mul _ _
      omega

private theorem stringMrpRunFrom_spec (S : List α) {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0) :
    ∀ (k : ℕ) (ms : StringMrpState),
      ms.pos = k → k ≤ S.length → StringMrpInv S st ms →
      (stringMrpRunFrom S st k ms).pos = 0 ∧ StringMrpInv S st (stringMrpRunFrom S st k ms)
  | 0, ms, hpos, _, hminv => ⟨hpos, hminv⟩
  | k + 1, ms, hpos, hk, hminv => by
    simp only [stringMrpRunFrom]
    have hstep := stringMrpInv_step S hinv hpos0 ms k hpos (by omega) hminv
    have hpos' : (stringMrpStep S st ms k).pos = k := by
      unfold stringMrpStep
      simp only [show k < S.length by omega, ↓reduceDIte]
      split_ifs <;> rfl
    exact stringMrpRunFrom_spec S hinv hpos0 k (stringMrpStep S st ms k) hpos' (by omega) hstep

/-- Complete specification of `computeStringMrp`: exact `cphMrp S i` for all `i < S.length`,
cumulative climb `≤ S.length`, and total steps `O(n log σ_S)`. -/
theorem computeStringMrp_spec (S : List α) {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0) :
    let ms := computeStringMrp S st
    ms.pos = 0 ∧
    ms.mrpNode.length = S.length + 1 ∧
    ms.mrpNode.getD 0 0 = 0 ∧
    (∀ i < S.length,
      ms.mrpNode.getD (S.length - i) 0 ≤ S.length ∧
      nodePath st.parent st.depth st.edgeLabel (ms.mrpNode.getD (S.length - i) 0) = cphMrp S i) ∧
    ms.totalClimb ≤ S.length ∧
    ms.steps + ms.pdState.steps ≤ S.length * (2 * rslLogBound S + 10) + 1 ∧
    ms.pdState.pdArr.length = S.length ∧
    ms.pdState.maxWorkSpace ≤ alphabetSize S := by
  unfold computeStringMrp
  obtain ⟨hmp0, hminv⟩ := stringMrpRunFrom_spec S hinv hpos0 S.length (stringMrpInit S) rfl
    (le_refl _) (stringMrpInv_init S hinv)
  set ms := stringMrpRunFrom S st S.length (stringMrpInit S)
  obtain ⟨_, hmlen, hm0, hmrp_all, _, _, hpdInv, _, hclimb, hsteps⟩ := hminv
  rw [hmp0, Nat.sub_zero] at hmlen hclimb hsteps
  have hcl : ms.totalClimb ≤ S.length := by omega
  have hpd_st : ms.pdState.steps ≤ 4 * S.length := by
    have := hpdInv.2.2.2.2.2.1; omega
  have hmul : ms.totalClimb * (rslLogBound S + 1) ≤ S.length * (rslLogBound S + 1) :=
    Nat.mul_le_mul_right _ hcl
  have hexp : S.length * (rslLogBound S + 1) + S.length * (rslLogBound S + 5) + 4 * S.length =
      S.length * (2 * rslLogBound S + 10) := by
    calc S.length * (rslLogBound S + 1) + S.length * (rslLogBound S + 5) + 4 * S.length
        = S.length * ((rslLogBound S + 1) + (rslLogBound S + 5)) + S.length * 4 := by
          rw [← Nat.mul_add, Nat.mul_comm 4 S.length]
      _ = S.length * ((rslLogBound S + 1) + (rslLogBound S + 5) + 4) := (Nat.mul_add _ _ _).symm
      _ = S.length * (2 * rslLogBound S + 10) := by congr 1; omega
  exact ⟨hmp0, hmlen, hm0, fun i hi => hmrp_all i (by omega) hi, hcl, by omega,
    hpdInv.2.2.1, hpdInv.2.2.2.2.2.2⟩

/-! ### Complete Edge-Sorted String CPH Index (Theorem 2) -/

/-- Complete edge-sorted string CPH index with binary-search child traversal, `O(1)` MRP lookup,
`O(1)` ancestor/descendant checks, and `O(1)` random access to `PD(S[i..])`. -/
structure StringCPHIndex where
  /-- Length `n = S.length` of the indexed string (`N = n + 1` CPH nodes). -/
  strLen : ℕ
  /-- Parent node ID array of length `n + 1`. -/
  parent : List ℕ
  /-- Node depth array of length `n + 1`. -/
  depth : List ℕ
  /-- Incoming edge label array of length `n + 1`. -/
  edgeLabel : List ℕ
  /-- All `n` tree edges `(parentId, edgeLabel, childId)` sorted by `(parentId, edgeLabel)`. -/
  edges : List TreeEdge
  /-- Per-parent edge slice starts of length `n + 2`. -/
  edgeStart : List ℕ
  /-- Maximal reach pointer node IDs of length `n + 1` (`mrp[n - i] = id of cphMrp S i`). -/
  mrp : List ℕ
  /-- DFS Euler tour preorder of all `n + 1` nodes. -/
  eulerOrder : List ℕ
  /-- Euler discovery times of length `n + 1`. -/
  tin : List ℕ
  /-- Euler finish times of length `n + 1`. -/
  tout : List ℕ
  /-- Full parent-distance array `PD(S)` of length `n` for `O(1)` `PD(S[i..])[k]` queries. -/
  pdS : List ℕ
  /-- Total elementary construction steps. -/
  steps : ℕ
  /-- Peak auxiliary + index space used during construction. -/
  peakSpace : ℕ

/-- Stored index space (sum of all persisted array lengths). -/
def StringCPHIndex.indexSpace (idx : StringCPHIndex) : ℕ :=
  idx.parent.length + idx.depth.length + idx.edgeLabel.length + idx.edges.length +
    idx.edgeStart.length + idx.mrp.length + idx.eulerOrder.length + idx.tin.length +
    idx.tout.length + idx.pdS.length

/-- Assemble a `StringCPHIndex` from its four precomputed components. -/
def mkStringIndex (n : ℕ) (st : StringCPHState) (se : SortedTreeEdges)
    (ms : StringMrpState) (et : EulerTourResult) : StringCPHIndex :=
  let N := n + 1
  let idxSpace := 10 * n + 9
  let mrpWorkSpace := ms.mrpNode.length + ms.pdState.pdArr.length + ms.pdState.maxWorkSpace
  let sortWorkSpace := 4 * N + 2
  { strLen := n
    parent := st.parent
    depth := st.depth
    edgeLabel := st.edgeLabel
    edges := se.edges
    edgeStart := se.edgeStart
    mrp := ms.mrpNode
    eulerOrder := et.order
    tin := et.tin
    tout := et.tout
    pdS := st.pdState.pdArr
    steps := st.steps + st.pdState.steps + se.steps + ms.steps + ms.pdState.steps + et.steps
    peakSpace := max (max st.space mrpWorkSpace) (max sortWorkSpace idxSpace) }

/-- Build the complete edge-sorted string CPH index (`main.tex:818-836`). -/
def buildStringIndex (S : List α) : StringCPHIndex :=
  let n := S.length
  let N := n + 1
  let st := buildStringCPH S
  let se := sortTreeEdges st.parent st.edgeLabel N N
  let ms := computeStringMrp S st
  let et := computeEulerTour se.edges se.edgeStart N
  mkStringIndex n st se ms et

/-- Bridge lemma: in a completed `StringCPHState`, `IsTreeAnc st.parent u v` holds if and only if
`nodePath u <+: nodePath v`. -/
theorem isTreeAnc_iff_nodePath_prefix {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0) :
    ∀ u ≤ S.length, ∀ v ≤ S.length,
      IsTreeAnc st.parent u v ↔
        nodePath st.parent st.depth st.edgeLabel u <+:
          nodePath st.parent st.depth st.edgeLabel v := by
  obtain ⟨_, _, _, _, _, _, _, hd0, hpar_b, hdep_succ, hpath, hdep_len, _, _, _, _, _, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hpar_b hdep_succ hpath hdep_len
  intro u hu v hv
  constructor
  · intro hanc
    induction hanc with
    | refl => exact List.prefix_refl _
    | @step w hw hpar ih =>
      have hp_le : st.parent.getD w 0 ≤ S.length := (hpar_b w hv).1
      have hrec := ih hp_le
      have hweq :=
        @nodePath_eq_parent_append st.parent st.depth st.edgeLabel w hw (hdep_succ w hv hw)
      exact hrec.trans (hweq ▸ List.prefix_append _ _)
  · intro hpref
    have haux : ∀ d w, w ≤ S.length →
        st.depth.getD w 0 - st.depth.getD u 0 ≤ d →
        nodePath st.parent st.depth st.edgeLabel u <+:
          nodePath st.parent st.depth st.edgeLabel w →
        IsTreeAnc st.parent u w := by
      intro d
      induction d with
      | zero =>
        intro w hw hd hpr
        have hlen_le := hpr.length_le
        rw [← hdep_len u hu, ← hdep_len w hw] at hlen_le
        have hlen_eq : (nodePath st.parent st.depth st.edgeLabel u).length =
            (nodePath st.parent st.depth st.edgeLabel w).length := by
          rw [← hdep_len u hu, ← hdep_len w hw]; omega
        obtain ⟨r, hr⟩ := hpr
        have hrl : r.length = 0 := by
          have := congrArg List.length hr; rw [List.length_append] at this; omega
        rw [List.eq_nil_of_length_eq_zero hrl, List.append_nil] at hr
        rw [hpath u hu, hpath w hw, hpos0, List.drop_zero,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_cph]; omega),
          List.getElem?_eq_getElem (by rw [length_cph]; omega),
          Option.getD_some, Option.getD_some] at hr
        have hfin : (⟨u, by rw [length_cph]; omega⟩ : Fin (cph S).length) =
            ⟨w, by rw [length_cph]; omega⟩ :=
          (List.nodup_iff_injective_getElem.mp (nodup_cph S)) hr
        simp only [Fin.mk.injEq] at hfin
        subst hfin
        exact IsTreeAnc.refl _
      | succ d ih =>
        intro w hw hd hpr
        by_cases hle0 : st.depth.getD w 0 ≤ st.depth.getD u 0
        · exact ih w hw (by omega) hpr
        · have hw0 : w ≠ 0 := by intro h0; subst h0; rw [hd0] at hle0; omega
          have hp_le : st.parent.getD w 0 ≤ S.length := (hpar_b w hw).1
          have hds := hdep_succ w hw hw0
          have hweq := @nodePath_eq_parent_append st.parent st.depth st.edgeLabel w hw0 hds
          have hpr_p : nodePath st.parent st.depth st.edgeLabel u <+:
              nodePath st.parent st.depth st.edgeLabel (st.parent.getD w 0) := by
            obtain ⟨r, hr⟩ := hpr
            have hr_ne : r ≠ [] := by
              intro h; rw [h, List.append_nil] at hr
              have := congrArg List.length hr
              rw [← hdep_len u hu, ← hdep_len w hw] at this; omega
            have hdl := congrArg List.dropLast hr
            rw [List.dropLast_append_of_ne_nil hr_ne, hweq, List.dropLast_concat] at hdl
            exact ⟨r.dropLast, hdl⟩
          exact IsTreeAnc.step hw0 (ih _ hp_le (by omega) hpr_p)
    exact haux (st.depth.getD v 0) v hv (Nat.sub_le _ _) hpref

/-- Helper: edge labels in a completed `StringCPHState` are strictly bounded by `S.length + 1`. -/
private theorem stringCPH_edgeLabel_lt {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0) :
    ∀ u, 1 ≤ u → u < S.length + 1 → st.edgeLabel.getD u 0 < S.length + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hdep_succ, hpath, _, _, _, _, _, _, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hdep_succ hpath
  intro u hu1 huN
  have hu_le : u ≤ S.length := by omega
  have hu0 : u ≠ 0 := by omega
  have hweq := @nodePath_eq_parent_append st.parent st.depth st.edgeLabel u hu0
    (hdep_succ u hu_le hu0)
  have hcu : nodePath st.parent st.depth st.edgeLabel u = cphNode S (S.length - u) := by
    rw [hpath u hu_le, hpos0, List.drop_zero]
    simpa [show S.length - (S.length - u) = u by omega] using
      cph_getD_sub_eq_cphNode S (i := S.length - u) (by omega)
  have hpref := (cphNode_spec S (i := S.length - u) (by omega)).2.2
  rw [← hcu, hweq] at hpref
  obtain ⟨r, hr⟩ := hpref
  set k := (nodePath st.parent st.depth st.edgeLabel (st.parent.getD u 0)).length
  have hk_lt : k < (pd (S.drop (S.length - u))).length := by
    have := congrArg List.length hr; rw [List.length_append, List.length_append] at this
    simp only [List.length_singleton] at this; omega
  have hget : (pd (S.drop (S.length - u)))[k]'hk_lt = st.edgeLabel.getD u 0 := by
    have hr' : pd (S.drop (S.length - u)) =
        nodePath st.parent st.depth st.edgeLabel (st.parent.getD u 0) ++
          (st.edgeLabel.getD u 0 :: r) := by
      rw [← hr, List.append_assoc, List.singleton_append]
    have hg := congrArg (fun l : List ℕ => l.getD k 0) hr'
    have h1 : (pd (S.drop (S.length - u))).getD k 0 = (pd (S.drop (S.length - u)))[k]'hk_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    have h2 : (nodePath st.parent st.depth st.edgeLabel (st.parent.getD u 0) ++
        (st.edgeLabel.getD u 0 :: r)).getD k 0 = st.edgeLabel.getD u 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl k), Nat.sub_self]
      rfl
    rw [h1, h2] at hg
    exact hg
  rw [getElem_pd] at hget
  have hle := pdAt_le (S.drop (S.length - u)) k
  rw [hget] at hle
  rw [length_pd, List.length_drop] at hk_lt
  omega

/-- Helper: sorted tree edges of a completed `StringCPHState` satisfy `ValidRootedTreeSlices`. -/
private theorem stringCPH_validRootedTreeSlices {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0)
    {se : SortedTreeEdges}
    (hse_el : se.edges.length = S.length)
    (hse_rng : ∀ u < S.length + 1, se.edgeStart.getD u 0 ≤ se.edgeStart.getD (u + 1) 0 ∧
      se.edgeStart.getD (u + 1) 0 ≤ S.length)
    (hse_mem : ∀ e, e ∈ se.edges ↔
      1 ≤ e.2.2 ∧ e.2.2 < S.length + 1 ∧ e.1 = st.parent.getD e.2.2 0 ∧
      e.2.1 = st.edgeLabel.getD e.2.2 0)
    (hse_nd : se.edges.Nodup)
    (hse_in : ∀ u < S.length + 1, ∀ k, se.edgeStart.getD u 0 ≤ k → k < se.edgeStart.getD (u + 1) 0 →
      (se.edges.getD k (0, 0, 0)).1 = u)
    (hse_out : ∀ u < S.length + 1, ∀ k < S.length, (se.edges.getD k (0, 0, 0)).1 = u →
      se.edgeStart.getD u 0 ≤ k ∧ k < se.edgeStart.getD (u + 1) 0) :
    ValidRootedTreeSlices st.parent st.depth se.edges se.edgeStart (S.length + 1) := by
  obtain ⟨_, _, _, _, _, _, _, hd0, hpar_b, hdep_succ, hpath, hdep_len, _, _, _, _, _, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hpar_b hdep_succ hpath hdep_len
  have hp_lt : ∀ u, 1 ≤ u → u < S.length + 1 → st.parent.getD u 0 < S.length + 1 := fun u _ hu => by
    have := (hpar_b u (by omega)).1; omega
  refine ⟨by omega, hd0, fun u hu hu0 => ⟨hp_lt u (by omega) hu, hdep_succ u (by omega) hu0⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hu_le : u ≤ S.length := by omega
    by_cases hu0 : u = 0
    · subst hu0; rw [hd0]; omega
    · have hcu : nodePath st.parent st.depth st.edgeLabel u = cphNode S (S.length - u) := by
        rw [hpath u hu_le, hpos0, List.drop_zero]
        simpa [show S.length - (S.length - u) = u by omega] using
          cph_getD_sub_eq_cphNode S (i := S.length - u) (by omega)
      have hpref := (cphNode_spec S (i := S.length - u) (by omega)).2.2.length_le
      rw [← hcu, ← hdep_len u hu_le, length_pd, List.length_drop] at hpref
      omega
  · intro u hu; obtain ⟨h1, h2⟩ := hse_rng u hu; exact ⟨h1, by omega⟩
  · intro u hu e he_m
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he_m
    rw [List.length_take, List.length_drop] at hj
    have hj_lo : se.edgeStart.getD u 0 + j < se.edgeStart.getD (u + 1) 0 := by omega
    have hj_lt : se.edgeStart.getD u 0 + j < se.edges.length := by
      have := (hse_rng u hu).2; omega
    have he_eq : e = se.edges.getD (se.edgeStart.getD u 0 + j) (0, 0, 0) := by
      symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      rw [← hget, List.getElem_take, List.getElem_drop]
    have hmem_all : e ∈ se.edges := by
      rw [he_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      exact List.getElem_mem hj_lt
    obtain ⟨h1, h2, h3, _⟩ := (hse_mem e).mp hmem_all
    have hp_eq : e.1 = u := by
      rw [he_eq]; exact hse_in u hu (se.edgeStart.getD u 0 + j) (by omega) hj_lo
    exact ⟨h1, h2, h3.symm.trans hp_eq⟩
  · intro v hv hv0
    set p := st.parent.getD v 0
    have hpN : p < S.length + 1 := hp_lt v (by omega) hv
    have he_m : (p, st.edgeLabel.getD v 0, v) ∈ se.edges :=
      (hse_mem _).mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hv0), hv, rfl, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he_m
    have hk_getD : se.edges.getD k (0, 0, 0) = (p, st.edgeLabel.getD v 0, v) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
    obtain ⟨hlo, hhi⟩ := hse_out p hpN k (hse_el ▸ hk) (by rw [hk_getD])
    refine ⟨(p, st.edgeLabel.getD v 0, v), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨k - se.edgeStart.getD p 0, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; have := (hse_rng p hpN).2; omega
    · rw [List.getElem_take, List.getElem_drop]
      convert hget using 2; omega
  · intro u _
    have hsub_nd : ((se.edges.drop (se.edgeStart.getD u 0)).take
        (se.edgeStart.getD (u + 1) 0 - se.edgeStart.getD u 0)).Nodup :=
      hse_nd.drop.take
    rw [List.nodup_map_iff_inj_on hsub_nd]
    intro e₁ he₁ e₂ he₂ heq
    have hm1 : e₁ ∈ se.edges := List.mem_of_mem_drop (List.mem_of_mem_take he₁)
    have hm2 : e₂ ∈ se.edges := List.mem_of_mem_drop (List.mem_of_mem_take he₂)
    obtain ⟨_, _, hp1, hel1⟩ := (hse_mem e₁).mp hm1
    obtain ⟨_, _, hp2, hel2⟩ := (hse_mem e₂).mp hm2
    rcases e₁ with ⟨a₁, b₁, c₁⟩; rcases e₂ with ⟨a₂, b₂, c₂⟩
    dsimp only at hp1 hel1 hp2 hel2 heq
    subst heq; rw [hp1, hp2, hel1, hel2]

/-- Helper: per-parent edge slices of `CPH(S)` have strictly increasing edge labels. -/
private theorem stringCPH_edges_strictMono {S : List α} {st : StringCPHState}
    (hinv : StringCPHInv S st) (hpos0 : st.pos = 0)
    {se : SortedTreeEdges}
    (hse_el : se.edges.length = S.length)
    (hse_rng : ∀ u < S.length + 1, se.edgeStart.getD u 0 ≤ se.edgeStart.getD (u + 1) 0 ∧
      se.edgeStart.getD (u + 1) 0 ≤ S.length)
    (hse_mem : ∀ e, e ∈ se.edges ↔
      1 ≤ e.2.2 ∧ e.2.2 < S.length + 1 ∧ e.1 = st.parent.getD e.2.2 0 ∧
      e.2.1 = st.edgeLabel.getD e.2.2 0)
    (hse_nd : se.edges.Nodup)
    (hse_in : ∀ u < S.length + 1, ∀ k, se.edgeStart.getD u 0 ≤ k → k < se.edgeStart.getD (u + 1) 0 →
      (se.edges.getD k (0, 0, 0)).1 = u)
    (hse_mono : ∀ u < S.length + 1, ∀ p q,
      se.edgeStart.getD u 0 ≤ p → p < q → q < se.edgeStart.getD (u + 1) 0 →
      (se.edges.getD p (0, 0, 0)).2.1 ≤ (se.edges.getD q (0, 0, 0)).2.1) :
    ∀ u < S.length + 1, ∀ p q,
      se.edgeStart.getD u 0 ≤ p → p < q → q < se.edgeStart.getD (u + 1) 0 →
      (se.edges.getD p (0, 0, 0)).2.1 < (se.edges.getD q (0, 0, 0)).2.1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hdep_succ, hpath, _, _, _, _, _, _, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hdep_succ hpath
  intro u hu p q hlo hpq hhi
  have hle := hse_mono u hu p q hlo hpq hhi
  refine lt_of_le_of_ne hle fun heq_lab => ?_
  have hp_lt' : p < se.edges.length := by have := (hse_rng u hu).2; omega
  have hq_lt' : q < se.edges.length := by have := (hse_rng u hu).2; omega
  have hmp : se.edges.getD p (0, 0, 0) ∈ se.edges := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt', Option.getD_some]
    exact List.getElem_mem hp_lt'
  have hmq : se.edges.getD q (0, 0, 0) ∈ se.edges := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt', Option.getD_some]
    exact List.getElem_mem hq_lt'
  obtain ⟨hp1, hp2, hp3, hp4⟩ := (hse_mem _).mp hmp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := (hse_mem _).mp hmq
  have hpu : st.parent.getD (se.edges.getD p (0, 0, 0)).2.2 0 = u :=
    hp3.symm.trans (hse_in u hu p hlo (by omega))
  have hqu : st.parent.getD (se.edges.getD q (0, 0, 0)).2.2 0 = u :=
    hq3.symm.trans (hse_in u hu q (by omega) hhi)
  set vp := (se.edges.getD p (0, 0, 0)).2.2
  set vq := (se.edges.getD q (0, 0, 0)).2.2
  have hvp_ne : vp ≠ 0 := Nat.ne_of_gt hp1
  have hvp_le : vp ≤ S.length := Nat.le_of_lt_succ hp2
  have hvq_ne : vq ≠ 0 := Nat.ne_of_gt hq1
  have hvq_le : vq ≤ S.length := Nat.le_of_lt_succ hq2
  have hnp_p := @nodePath_eq_parent_append st.parent st.depth st.edgeLabel vp hvp_ne
    (hdep_succ vp hvp_le hvp_ne)
  have hnp_q := @nodePath_eq_parent_append st.parent st.depth st.edgeLabel vq hvq_ne
    (hdep_succ vq hvq_le hvq_ne)
  rw [hpu, ← hp4] at hnp_p
  rw [hqu, ← hq4] at hnp_q
  have hnp_eq : nodePath st.parent st.depth st.edgeLabel vp =
      nodePath st.parent st.depth st.edgeLabel vq := by rw [hnp_p, hnp_q, heq_lab]
  have hvp_cph : vp < (cph S).length := by rw [length_cph]; exact hp2
  have hvq_cph : vq < (cph S).length := by rw [length_cph]; exact hq2
  rw [hpath vp hvp_le, hpath vq hvq_le, hpos0, List.drop_zero,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hvp_cph, List.getElem?_eq_getElem hvq_cph,
    Option.getD_some, Option.getD_some] at hnp_eq
  have hfin : (⟨vp, hvp_cph⟩ : Fin (cph S).length) = ⟨vq, hvq_cph⟩ :=
    (List.nodup_iff_injective_getElem.mp (nodup_cph S)) hnp_eq
  simp only [Fin.mk.injEq] at hfin
  have hedge_eq : se.edges[p]'hp_lt' = se.edges[q]'hq_lt' := by
    have hp_g : se.edges.getD p (0, 0, 0) = se.edges[p]'hp_lt' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt', Option.getD_some]
    have hq_g : se.edges.getD q (0, 0, 0) = se.edges[q]'hq_lt' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt', Option.getD_some]
    rw [← hp_g, ← hq_g]
    exact Prod.ext ((hse_in u hu p hlo (by omega)).trans (hse_in u hu q (by omega) hhi).symm)
      (Prod.ext heq_lab hfin)
  have hidx_eq : (⟨p, hp_lt'⟩ : Fin se.edges.length) = ⟨q, hq_lt'⟩ :=
    (List.nodup_iff_injective_getElem.mp hse_nd) hedge_eq
  simp only [Fin.mk.injEq] at hidx_eq
  omega

/-- Complete specification predicate for a `StringCPHIndex` of `S`. -/
@[expose] def StringCPHIndexSpec (S : List α) (idx : StringCPHIndex) : Prop :=
  let n := S.length
  let N := n + 1
  idx.strLen = n ∧
  idx.parent.length = N ∧ idx.depth.length = N ∧ idx.edgeLabel.length = N ∧
  idx.edges.length = n ∧ idx.edgeStart.length = N + 1 ∧
  idx.mrp.length = N ∧ idx.eulerOrder.length = N ∧
  idx.tin.length = N ∧ idx.tout.length = N ∧
  idx.pdS = pd S ∧
  -- Exact CPH nodes and parent/depth invariants
  (∀ u < N, nodePath idx.parent idx.depth idx.edgeLabel u = (cph S).getD u []) ∧
  (∀ u < N, idx.depth.getD u 0 = (nodePath idx.parent idx.depth idx.edgeLabel u).length) ∧
  (∀ u < N, u ≠ 0 → idx.parent.getD u 0 < N ∧
    idx.depth.getD u 0 = idx.depth.getD (idx.parent.getD u 0) 0 + 1) ∧
  -- Sorted per-parent edge slices with strictly increasing labels
  (∀ u < N, idx.edgeStart.getD u 0 ≤ idx.edgeStart.getD (u + 1) 0 ∧
    idx.edgeStart.getD (u + 1) 0 ≤ n) ∧
  (∀ u < N, ∀ k, idx.edgeStart.getD u 0 ≤ k → k < idx.edgeStart.getD (u + 1) 0 →
    let e := idx.edges.getD k (0, 0, 0)
    e.1 = u ∧ 1 ≤ e.2.2 ∧ e.2.2 < N ∧
    idx.parent.getD e.2.2 0 = u ∧ idx.edgeLabel.getD e.2.2 0 = e.2.1 ∧
    nodePath idx.parent idx.depth idx.edgeLabel e.2.2 =
      nodePath idx.parent idx.depth idx.edgeLabel u ++ [e.2.1]) ∧
  (∀ u < N, ∀ v < N, v ≠ 0 → idx.parent.getD v 0 = u →
    ∃ k, idx.edgeStart.getD u 0 ≤ k ∧ k < idx.edgeStart.getD (u + 1) 0 ∧
      idx.edges.getD k (0, 0, 0) = (u, idx.edgeLabel.getD v 0, v)) ∧
  (∀ u < N, ∀ p q, idx.edgeStart.getD u 0 ≤ p → p < q → q < idx.edgeStart.getD (u + 1) 0 →
    (idx.edges.getD p (0, 0, 0)).2.1 < (idx.edges.getD q (0, 0, 0)).2.1) ∧
  -- Exact maximal reach pointers
  (∀ i < n, idx.mrp.getD (n - i) 0 < N ∧
    nodePath idx.parent idx.depth idx.edgeLabel (idx.mrp.getD (n - i) 0) = cphMrp S i) ∧
  -- Exact Euler tour (`O(1)` ancestor/descendant test and preorder enumeration)
  idx.eulerOrder.Nodup ∧
  (∀ v, v ∈ idx.eulerOrder ↔ v < N) ∧
  (∀ u < N, idx.tin.getD u 0 < idx.tout.getD u 0 ∧ idx.tout.getD u 0 ≤ N) ∧
  (∀ t < N, idx.tin.getD (idx.eulerOrder.getD t 0) 0 = t) ∧
  (∀ u < N, ∀ v < N,
    nodePath idx.parent idx.depth idx.edgeLabel u <+:
      nodePath idx.parent idx.depth idx.edgeLabel v ↔
      idx.tin.getD u 0 ≤ idx.tin.getD v 0 ∧ idx.tin.getD v 0 < idx.tout.getD u 0) ∧
  -- Time `O(n log σ_S)` and space `O(n)`
  idx.steps ≤ n * (5 * rslLogBound S + 33) + 15 ∧
  idx.indexSpace = 10 * n + 9 ∧
  idx.peakSpace ≤ 10 * n + 9

private theorem mkStringIndex_spec (S : List α)
    (st : StringCPHState) (se : SortedTreeEdges) (ms : StringMrpState) (et : EulerTourResult)
    (hpos0 : st.pos = 0) (hinv : StringCPHInv S st)
    (hst_steps : st.steps + st.pdState.steps ≤ S.length * (3 * rslLogBound S + 12) + 1)
    (hst_space : st.space ≤ 7 * S.length + 4)
    (hse_el : se.edges.length = S.length)
    (hse_esl : se.edgeStart.length = S.length + 2)
    (hse_rng : ∀ u < S.length + 1, se.edgeStart.getD u 0 ≤ se.edgeStart.getD (u + 1) 0 ∧
      se.edgeStart.getD (u + 1) 0 ≤ S.length)
    (hse_mem : ∀ e, e ∈ se.edges ↔
      1 ≤ e.2.2 ∧ e.2.2 < S.length + 1 ∧ e.1 = st.parent.getD e.2.2 0 ∧
      e.2.1 = st.edgeLabel.getD e.2.2 0)
    (hse_nd : se.edges.Nodup)
    (hse_in : ∀ u < S.length + 1, ∀ k, se.edgeStart.getD u 0 ≤ k →
      k < se.edgeStart.getD (u + 1) 0 → (se.edges.getD k (0, 0, 0)).1 = u)
    (hse_out : ∀ u < S.length + 1, ∀ k < S.length, (se.edges.getD k (0, 0, 0)).1 = u →
      se.edgeStart.getD u 0 ≤ k ∧ k < se.edgeStart.getD (u + 1) 0)
    (hse_mono : ∀ u < S.length + 1, ∀ p q,
      se.edgeStart.getD u 0 ≤ p → p < q → q < se.edgeStart.getD (u + 1) 0 →
      (se.edges.getD p (0, 0, 0)).2.1 ≤ (se.edges.getD q (0, 0, 0)).2.1)
    (hse_st : se.steps ≤ 7 * (S.length + 1) + 2 * (S.length + 1) + 2)
    (hms_len : ms.mrpNode.length = S.length + 1)
    (hms_all : ∀ i < S.length, ms.mrpNode.getD (S.length - i) 0 ≤ S.length ∧
      nodePath st.parent st.depth st.edgeLabel (ms.mrpNode.getD (S.length - i) 0) = cphMrp S i)
    (hms_steps : ms.steps + ms.pdState.steps ≤ S.length * (2 * rslLogBound S + 10) + 1)
    (hmrp_pd_len : ms.pdState.pdArr.length = S.length)
    (hmrp_ws_a : ms.pdState.maxWorkSpace ≤ alphabetSize S)
    (het_ol : et.order.length = S.length + 1) (het_nd : et.order.Nodup)
    (het_mem : ∀ v, v ∈ et.order ↔ v < S.length + 1)
    (het_tl : et.tin.length = S.length + 1) (het_tol : et.tout.length = S.length + 1)
    (het_rng : ∀ u < S.length + 1, et.tin.getD u 0 < et.tout.getD u 0 ∧
      et.tout.getD u 0 ≤ S.length + 1)
    (het_idx : ∀ t < S.length + 1, et.tin.getD (et.order.getD t 0) 0 = t)
    (het_anc : ∀ u < S.length + 1, ∀ v < S.length + 1,
      IsTreeAnc st.parent u v ↔
        et.tin.getD u 0 ≤ et.tin.getD v 0 ∧ et.tin.getD v 0 < et.tout.getD u 0)
    (het_st : et.steps = 2 * (S.length + 1)) :
    StringCPHIndexSpec S (mkStringIndex S.length st se ms et) := by
  have hinv_copy := hinv
  obtain ⟨_, hplen, hdlen, helen, _, _, _, _, hpar_b, hdep_succ, hpath, hdep_len, _, _, _,
    hpdInv, hpdPos, _, _⟩ := hinv
  have hm : S.length - st.pos = S.length := by omega
  rw [hm] at hplen hdlen helen hpar_b hdep_succ hpath hdep_len
  have hpd_eq : st.pdState.pdArr = pd S := by
    apply List.ext_getElem
    · rw [hpdInv.2.2.1, length_pd]
    · intro k hk1 _
      rw [hpdInv.2.2.2.2.1 k hk1 (by omega), hpdPos, hpos0, List.drop_zero, Nat.sub_zero,
        getElem_pd]
  have hp_lt : ∀ u, 1 ≤ u → u < S.length + 1 → st.parent.getD u 0 < S.length + 1 := fun u _ hu => by
    have := (hpar_b u (by omega)).1; omega
  have hstrict := stringCPH_edges_strictMono hinv_copy hpos0 hse_el hse_rng hse_mem
    hse_nd hse_in hse_mono
  unfold StringCPHIndexSpec mkStringIndex
  dsimp only
  refine ⟨rfl, hplen, hdlen, helen, hse_el, hse_esl, hms_len, het_ol, het_tl, het_tol, hpd_eq,
    ?_, ?_, ?_, hse_rng, ?_, ?_, hstrict, ?_, het_nd, het_mem, het_rng, het_idx, ?_, ?_, ?_, ?_⟩
  · intro u hu; have hp := hpath u (Nat.le_of_lt_succ hu); rwa [hpos0, List.drop_zero] at hp
  · intro u hu; exact hdep_len u (Nat.le_of_lt_succ hu)
  · intro u hu hu0
    exact ⟨hp_lt u (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hu0)) hu,
      hdep_succ u (Nat.le_of_lt_succ hu) hu0⟩
  · intro u hu k hlo hhi
    have hk_lt : k < se.edges.length := lt_of_lt_of_le hhi (hse_el.symm ▸ (hse_rng u hu).2)
    have hmem_k : se.edges.getD k (0, 0, 0) ∈ se.edges := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      exact List.getElem_mem hk_lt
    obtain ⟨h1, h2, h3, h4⟩ := (hse_mem _).mp hmem_k
    have hp_eq : (se.edges.getD k (0, 0, 0)).1 = u := hse_in u hu k hlo hhi
    have hpar_eq : st.parent.getD (se.edges.getD k (0, 0, 0)).2.2 0 = u := h3.symm.trans hp_eq
    have hchild_ne : (se.edges.getD k (0, 0, 0)).2.2 ≠ 0 := Nat.ne_of_gt h1
    have hchild_le : (se.edges.getD k (0, 0, 0)).2.2 ≤ S.length := Nat.le_of_lt_succ h2
    have hnp := @nodePath_eq_parent_append st.parent st.depth st.edgeLabel
      (se.edges.getD k (0, 0, 0)).2.2 hchild_ne (hdep_succ _ hchild_le hchild_ne)
    rw [hpar_eq, ← h4] at hnp
    exact ⟨hp_eq, h1, h2, hpar_eq, h4.symm, hnp⟩
  · intro u hu v hv hv0 hpar_v
    have hm_e : (u, st.edgeLabel.getD v 0, v) ∈ se.edges :=
      (hse_mem _).mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hv0), hv, hpar_v.symm, rfl⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm_e
    have hk_getD : se.edges.getD k (0, 0, 0) = (u, st.edgeLabel.getD v 0, v) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
    obtain ⟨hlo, hhi⟩ := hse_out u hu k (hse_el ▸ hk) (by rw [hk_getD])
    exact ⟨k, hlo, hhi, hk_getD⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := hms_all i hi
    exact ⟨Nat.lt_succ_of_le h1, h2⟩
  · intro u hu v hv
    rw [← isTreeAnc_iff_nodePath_prefix hinv_copy hpos0 u (Nat.le_of_lt_succ hu) v
      (Nat.le_of_lt_succ hv)]
    exact het_anc u hu v hv
  · have hmul : S.length * (3 * rslLogBound S + 12) + S.length * (2 * rslLogBound S + 10) +
        11 * S.length = S.length * (5 * rslLogBound S + 33) := by
      calc S.length * (3 * rslLogBound S + 12) + S.length * (2 * rslLogBound S + 10) +
            11 * S.length
          = S.length * ((3 * rslLogBound S + 12) + (2 * rslLogBound S + 10)) + S.length * 11 := by
            rw [← Nat.mul_add, Nat.mul_comm 11 S.length]
        _ = S.length * ((3 * rslLogBound S + 12) + (2 * rslLogBound S + 10) + 11) :=
            (Nat.mul_add _ _ _).symm
        _ = S.length * (5 * rslLogBound S + 33) := by congr 1; omega
    omega
  · unfold StringCPHIndex.indexSpace
    dsimp only
    rw [hpd_eq, length_pd]
    omega
  · have hmrp_ws : ms.pdState.maxWorkSpace ≤ S.length := hmrp_ws_a.trans (alphabetSize_le_length S)
    exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (le_refl _))

/-- **Theorem 2 (`main.tex:818-836`)**:
`buildStringIndex S` constructs the complete edge-sorted `CPH(S)` together with maximal reach
pointers (`mrp`), `O(1)` Euler-tour ancestor queries, and `PD(S)` in `O(n log σ_S)` steps and
`O(n)` space. Every field matches the mathematical definitions (`cph`, `cphNode`, `cphMrp`, `pd`)
with strict per-parent edge-label monotonicity. -/
theorem buildStringIndex_spec (S : List α) :
    StringCPHIndexSpec S (buildStringIndex S) := by
  have hst := buildStringCPH_spec S
  obtain ⟨hpos0, hinv, _, _, hst_steps, hst_space⟩ := hst
  have hpar_b := hinv.2.2.2.2.2.2.2.2.1
  have hm : S.length - (buildStringCPH S).pos = S.length := by omega
  rw [hm] at hpar_b
  have hp_lt : ∀ u, 1 ≤ u → u < S.length + 1 → (buildStringCPH S).parent.getD u 0 < S.length + 1 :=
    fun u _ hu => by have := (hpar_b u (by omega)).1; omega
  have he_lt := stringCPH_edgeLabel_lt hinv hpos0
  have hse := sortTreeEdges_spec (buildStringCPH S).parent (buildStringCPH S).edgeLabel
    (S.length + 1) (S.length + 1) hp_lt he_lt
  obtain ⟨hse_el, hse_esl, _, _, hse_rng, hse_mem, hse_nd, hse_in, hse_out, hse_mono, hse_st⟩ :=
    hse
  have hse_el' : (sortTreeEdges (buildStringCPH S).parent (buildStringCPH S).edgeLabel
      (S.length + 1) (S.length + 1)).edges.length = S.length := by omega
  have hse_rng' : ∀ u < S.length + 1,
      (sortTreeEdges (buildStringCPH S).parent (buildStringCPH S).edgeLabel
        (S.length + 1) (S.length + 1)).edgeStart.getD u 0 ≤
      (sortTreeEdges (buildStringCPH S).parent (buildStringCPH S).edgeLabel
        (S.length + 1) (S.length + 1)).edgeStart.getD (u + 1) 0 ∧
      (sortTreeEdges (buildStringCPH S).parent (buildStringCPH S).edgeLabel
        (S.length + 1) (S.length + 1)).edgeStart.getD (u + 1) 0 ≤ S.length := fun u hu => by
    obtain ⟨h1, h2⟩ := hse_rng u hu; exact ⟨h1, by omega⟩
  have hvalid := stringCPH_validRootedTreeSlices hinv hpos0 hse_el' hse_rng' hse_mem hse_nd
    hse_in hse_out
  have hms := computeStringMrp_spec S hinv hpos0
  obtain ⟨_, hms_len, _, hms_all, _, hms_steps, hmrp_pd_len, hmrp_ws_a⟩ := hms
  have het := computeEulerTour_spec hvalid
  obtain ⟨het_ol, het_nd, het_mem, het_tl, het_tol, het_rng, het_idx, het_anc, het_st⟩ := het
  exact mkStringIndex_spec S _ _ _ _ hpos0 hinv hst_steps hst_space hse_el' hse_esl hse_rng'
    hse_mem hse_nd hse_in hse_out hse_mono hse_st hms_len hms_all hms_steps hmrp_pd_len
    hmrp_ws_a het_ol het_nd het_mem het_tl het_tol het_rng het_idx het_anc het_st

end StringCPHIndex

end

end Papers.arxiv_2106_01595
