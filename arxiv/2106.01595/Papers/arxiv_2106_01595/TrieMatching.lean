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

public import Papers.arxiv_2106_01595.TrieMatchingCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Pattern Matching on Reversed Tries with `CPH(T)` (Theorem 5)

Formalizes Theorem 5 (`main.tex:1204-1212`) of Nishimoto–Fujisato–Nakashima–Inenaga
(`arXiv:2106.01595`): using the `O(N(σ_T + 1))`-space index `TrieCPHIndex` (`TrieConstruction.lean`)
and the bottom-up suffix DP core (`TrieMatchingCore.lean`), `matchTrie T idx P` finds all `occ`
Cartesian-tree occurrences of a pattern `P` of length `m` in `T` in
`O(m(σ_P σ_T + log(min{m, h})) + occ)` elementary steps under standard Lean axioms.
-/

namespace Papers.arxiv_2106_01595

public section

section TriePatternMatching

variable {α : Type*} [LinearOrder α]

/-- **Trie Cartesian-tree Pattern Matcher (Theorem 5, `main.tex:1204-1212`)**:
finds all `0`-based trie node IDs `u < T.numNodes` whose path string `T[u..]` has a prefix of
length `m = |P|` Cartesian-tree matching `P`, in `O(m(σ_P σ_T + log(min{m, h})) + occ)` steps. -/
def matchTrie (T : RevTrie α) (idx : TrieCPHIndex α) (P : List α) : TrieMatchResult :=
  let m := P.length
  let N := T.numNodes
  if m = 0 then
    { occurrences := List.range N, steps := N + 1 }
  else if N ≤ 1 then
    { occurrences := [], steps := 1 }
  else
    let fr := factorizePattern P idx.cphEdges idx.cphEdgeStart
    match fr.blocks with
    | [] => { occurrences := [], steps := fr.steps + 1 }
    | [b] =>
      let u := b.nodeId
      let s := idx.tin.getD u 0
      let e := idx.tout.getD u 0
      let condA := (idx.order.drop s).take (e - s)
      let propAncs := collectNonRootAncs idx.cphParent m (idx.cphParent.getD u 0)
      let condB := propAncs.filter fun v =>
        let mv := idx.mrpNode.getD v 0
        decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)
      let (occs, expSt) := expandEqClasses idx.fpTrie (condA ++ condB)
      { occurrences := occs
        steps := fr.steps + (e - s) + m + expSt + 2 }
    | b0 :: b1 :: rest =>
      let blocks := b0 :: b1 :: rest
      let bLast := blocks.getLast (List.cons_ne_nil _ _)
      let sLast := idx.tin.getD bLast.nodeId 0
      let eLast := idx.tout.getD bLast.nodeId 0
      let stInit := advanceOnlinePD P bLast.len (onlinePDInit P)
      let (revChecks, stFinal, prepSt) := precomputeChecksRev P stInit blocks.dropLast.reverse
      let (match1List, dpSt) := runTrieDP T idx sLast eLast none revChecks
      let (occs, expSt) := expandEqClasses idx.fpTrie match1List
      { occurrences := occs
        steps := fr.steps + stFinal.steps + prepSt + dpSt + expSt + 2 }

/-- Helper proving the `k = 1` branch of `matchTrie`. -/
private theorem matchTrie_case_one {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {P : List α} {b0 : FactorBlock}
    (hpart : BlocksPartition [b0] 0 P.length)
    (hb_node : b0.nodeId < (cphTrie T).length)
    (hb_path : (cphTrie T).getD b0.nodeId [] = pd ((P.drop b0.offset).take b0.len)) :
    let u := b0.nodeId
    let s := idx.tin.getD u 0
    let e := idx.tout.getD u 0
    let condA := (idx.order.drop s).take (e - s)
    let propAncs := collectNonRootAncs idx.cphParent P.length (idx.cphParent.getD u 0)
    let condB := propAncs.filter fun v =>
      let mv := idx.mrpNode.getD v 0
      decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)
    let res := expandEqClasses idx.fpTrie (condA ++ condB)
    res.1.Nodup ∧
    (∀ x, x ∈ res.1 ↔ x ∈ trieOccurrences T P) ∧
    (e - s) ≤ (trieOccurrences T P).length ∧
    res.2 ≤ 2 * (trieOccurrences T P).length + 1 := by
  obtain ⟨hb_off, hb_len1, hb_end⟩ := (blocksPartition_singleton_iff _ _ _).mp hpart
  have hb_len : b0.len = P.length := by omega
  have hb_pd : (cphTrie T).getD b0.nodeId [] = pd P := by
    rw [hb_path, hb_off, List.drop_zero, hb_len, List.take_length]
  have hN'_eq : idx.numFPNodes = (buildFpTrie T).numFPNodes := hspec.1
  have hfp := hspec.2.2.1
  have hvt := hspec.2.2.2.2.2.1
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, length_trieSHTSeq, hN'_eq]
    have h1 := hfp.1; rw [hspec.2.1] at h1; omega
  have huN' : b0.nodeId < idx.numFPNodes := by omega
  have hord_l := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hord_nd := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hord_mem := hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrng := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hidx := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heuler := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set u := b0.nodeId
  set s := idx.tin.getD u 0
  set e := idx.tout.getD u 0
  set condA := (idx.order.drop s).take (e - s)
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : (cphTrie T).getD 0 [] = [] := cphTrie_getD_zero T
    rw [h0, h1] at hb_pd
    have := congrArg List.length hb_pd; rw [length_pd, List.length_nil] at this; omega
  have hcondA_nd : condA.Nodup := hord_nd.drop.take
  have hcondA_len : condA.length = e - s := by
    have := hrng u huN'
    simp only [condA, List.length_take, List.length_drop, hord_l]; omega
  have hcondA_mem : ∀ v, v ∈ condA ↔
      v < idx.numFPNodes ∧ s ≤ idx.tin.getD v 0 ∧ idx.tin.getD v 0 < e := by
    intro v
    have hu_rng := hrng u huN'
    constructor
    · intro hv
      obtain ⟨j, hj, hgj⟩ := List.mem_take_iff_getElem.mp hv
      rw [List.getElem_drop] at hgj
      have hj_lt : s + j < idx.numFPNodes := by omega
      have hvN' : v < idx.numFPNodes :=
        (hord_mem v).mp (hgj ▸ List.getElem_mem (by omega))
      have htv : idx.tin.getD v 0 = s + j := by
        have h1 := hidx (s + j) hj_lt
        have hget : idx.order.getD (s + j) 0 = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some, hgj]
        rwa [hget] at h1
      exact ⟨hvN', by omega, by omega⟩
    · rintro ⟨hvN', hlo, hhi⟩
      have htv_lt : idx.tin.getD v 0 < idx.numFPNodes := by omega
      have hord_tv : idx.order.getD (idx.tin.getD v 0) 0 = v := by
        set w := idx.order.getD (idx.tin.getD v 0) 0
        have hwN' : w < idx.numFPNodes := (hord_mem w).mp (by
          rw [show w = idx.order[idx.tin.getD v 0]'(by omega) by
            rw [show w = idx.order.getD (idx.tin.getD v 0) 0 from rfl,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]]
          exact List.getElem_mem _)
        have htw : idx.tin.getD w 0 = idx.tin.getD v 0 := hidx _ htv_lt
        have h1 : (cphTrie T).getD w [] <+: (cphTrie T).getD v [] :=
          (heuler w hwN' v hvN').mpr ⟨by omega, by have := (hrng w hwN').1; omega⟩
        have h2 : (cphTrie T).getD v [] <+: (cphTrie T).getD w [] :=
          (heuler v hvN' w hwN').mpr ⟨by omega, by have := (hrng v hvN').1; omega⟩
        have heq := h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
        have ha' : (cphTrie T).getD w [] = (cphTrie T)[w]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hb' : (cphTrie T).getD v [] = (cphTrie T)[v]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [ha', hb'] at heq
        have hfin : (⟨w, by omega⟩ : Fin (cphTrie T).length) = ⟨v, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp (nodup_cphTrie T)) heq
        exact congrArg Fin.val hfin
      refine List.mem_take_iff_getElem.mpr ⟨idx.tin.getD v 0 - s,
        by rw [List.length_drop, hord_l]; omega, ?_⟩
      rw [List.getElem_drop]
      have hidx_eq : s + (idx.tin.getD v 0 - s) = idx.tin.getD v 0 := by omega
      have hget : idx.order[idx.tin.getD v 0]'(by omega) = v := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at hord_tv
        exact hord_tv
      convert hget using 2
  have hcondA_pos : ∀ v ∈ condA, 1 ≤ v := by
    intro v hv
    obtain ⟨hvN', hlo, hhi⟩ := (hcondA_mem v).mp hv
    by_contra h0; have hv0 : v = 0 := by omega
    subst hv0
    have hpr := (heuler u huN' 0 (by omega)).mpr ⟨hlo, hhi⟩
    rw [hb_pd, cphTrie_getD_zero] at hpr
    have := hpr.length_le; rw [length_pd, List.length_nil] at this; omega
  have hd0 : idx.cphDepth.getD 0 0 = 0 := by
    rw [hvt.2.2.2.2.2.2.1 0 hvt.1, hvt.2.2.1]; rfl
  have hpar_cph : ∀ x < idx.numFPNodes, x ≠ 0 →
      idx.cphParent.getD x 0 < idx.numFPNodes ∧
      idx.cphDepth.getD x 0 = idx.cphDepth.getD (idx.cphParent.getD x 0) 0 + 1 :=
    fun x hx hx0 => by
      obtain ⟨h1, h2⟩ := hvt.2.2.2.2.2.2.2.1 x (by omega) hx0
      exact ⟨by omega, h2⟩
  obtain ⟨hpu_lt, hpu_dep⟩ := hpar_cph u huN' hu0
  have hu_dep : idx.cphDepth.getD u 0 = P.length := by
    rw [hvt.2.2.2.2.2.2.1 u (by omega), hb_pd, length_pd]
  have hanc_sp := collectNonRootAncs_spec hd0 hpar_cph P.length (idx.cphParent.getD u 0)
    hpu_lt (by omega)
  dsimp only at hanc_sp
  set propAncs := collectNonRootAncs idx.cphParent P.length (idx.cphParent.getD u 0)
  obtain ⟨_, hpa_nd, hpa_mem, hpa_comp⟩ := hanc_sp
  set condB := propAncs.filter fun v =>
    let mv := idx.mrpNode.getD v 0
    decide (s ≤ idx.tin.getD mv 0 ∧ idx.tin.getD mv 0 < e)
  have hdisj_AB : ∀ v ∈ condA, v ∉ condB := by
    intro v hvA hvB
    obtain ⟨hvB_anc, _⟩ := List.mem_filter.mp hvB
    obtain ⟨_, hvN', hdep_le, _⟩ := hpa_mem v hvB_anc
    obtain ⟨_, hlo, hhi⟩ := (hcondA_mem v).mp hvA
    have hpr := (heuler u huN' v hvN').mpr ⟨hlo, hhi⟩
    have hlen := hpr.length_le
    rw [← hvt.2.2.2.2.2.2.1 u (by omega), ← hvt.2.2.2.2.2.2.1 v (by omega)] at hlen
    omega
  have hAB_nd : (condA ++ condB).Nodup :=
    List.nodup_append.mpr ⟨hcondA_nd, hpa_nd.filter _, fun a ha b hb heq => by
      subst heq; exact hdisj_AB a ha hb⟩
  have hAB_lt : ∀ v ∈ condA ++ condB, v < idx.fpTrie.numFPNodes := by
    intro v hv
    rw [show idx.fpTrie.numFPNodes = idx.numFPNodes by rw [hspec.1, hspec.2.1]]
    rw [List.mem_append] at hv
    rcases hv with hA | hB
    · exact ((hcondA_mem v).mp hA).1
    · exact (hpa_mem v (List.mem_filter.mp hB).1).2.1
  have hAB_iff : ∀ v, v ∈ condA ++ condB ↔
      1 ≤ v ∧ v < idx.numFPNodes ∧
      P.length ≤ idx.fpTrie.fpDepth.getD v 0 ∧
      pd ((triePathStr T (idx.fpTrie.repNode.getD v 0)).take P.length) = pd P := by
    intro v
    have hN'_fp : idx.fpTrie.numFPNodes = idx.numFPNodes := by rw [hspec.1, hspec.2.1]
    constructor
    · intro hv
      rw [List.mem_append] at hv
      rcases hv with hA | hB
      · have hv1 := hcondA_pos v hA
        obtain ⟨hvN', hlo, hhi⟩ := (hcondA_mem v).mp hA
        have hpr_uv : (cphTrie T).getD u [] <+: (cphTrie T).getD v [] :=
          (heuler u huN' v hvN').mpr ⟨hlo, hhi⟩
        have hW_len : (trieSHTSeq T).length = idx.numFPNodes - 1 := by
          rw [length_trieSHTSeq, hN'_eq]
        have hv_W : v - 1 < (trieSHTSeq T).length := by omega
        have hv_sht : (cphTrie T).getD v [] = shtNodeOf (trieSHTSeq T) (v - 1) := by
          rw [cphTrie_eq_shtBuild, shtNodeOf_eq_getElem (trieSHTSeq T) hv_W,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [length_shtBuild]; omega), Option.getD_some]
          congr 1; omega
        have hv_pref_W : shtNodeOf (trieSHTSeq T) (v - 1) <+: (trieSHTSeq T)[v - 1]'hv_W :=
          ((shtMrp_spec (trieSHTSeq T) hv_W).2.2.1).trans (shtMrp_spec (trieSHTSeq T) hv_W).2.1
        have hpr_w : pd P <+: pd (triePathStr T (idx.fpTrie.repNode.getD v 0)) := by
          rw [← hb_pd]
          have h1 := hpr_uv.trans (hv_sht.symm ▸ hv_pref_W)
          rwa [getElem_trieSHTSeq T hv_W, ← hspec.2.1, Nat.sub_add_cancel hv1] at h1
        rw [prefix_pd_iff_take_eq, length_triePathStr,
          (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega)).2.2.symm] at hpr_w
        exact ⟨hv1, hvN', hpr_w.1, hpr_w.2⟩
      · obtain ⟨hvB_anc, hvB_f⟩ := List.mem_filter.mp hB
        obtain ⟨hv1, hvN', _, _⟩ := hpa_mem v hvB_anc
        rw [decide_eq_true_eq] at hvB_f
        have hpr := (prefix_pd_repNode_iff_mrp_euler hspec huN' hv1 hvN').mpr hvB_f
        rw [hb_pd, prefix_pd_iff_take_eq, length_triePathStr,
          (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega)).2.2.symm] at hpr
        exact ⟨hv1, hvN', hpr.1, hpr.2⟩
    · rintro ⟨hv1, hvN', hdep, htake⟩
      have hpr_w : (cphTrie T).getD u [] <+: pd (triePathStr T (idx.fpTrie.repNode.getD v 0)) := by
        rw [hb_pd, prefix_pd_iff_take_eq, length_triePathStr,
          (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega)).2.2.symm]
        exact ⟨hdep, htake⟩
      have hmrp_ok := (prefix_pd_repNode_iff_mrp_euler hspec huN' hv1 hvN').mp hpr_w
      by_cases hA : s ≤ idx.tin.getD v 0 ∧ idx.tin.getD v 0 < e
      · exact List.mem_append_left _ ((hcondA_mem v).mpr ⟨hvN', hA.1, hA.2⟩)
      · have hnot_uv : ¬ ((cphTrie T).getD u [] <+: (cphTrie T).getD v []) :=
          fun h => hA ((heuler u huN' v hvN').mp h)
        have hW_len : (trieSHTSeq T).length = idx.numFPNodes - 1 := by
          rw [length_trieSHTSeq, hN'_eq]
        have hv_W : v - 1 < (trieSHTSeq T).length := by omega
        have hv_pref_w : (cphTrie T).getD v [] <+:
            pd (triePathStr T (idx.fpTrie.repNode.getD v 0)) := by
          have h1 : (cphTrie T).getD v [] = shtNodeOf (trieSHTSeq T) (v - 1) := by
            rw [cphTrie_eq_shtBuild, shtNodeOf_eq_getElem (trieSHTSeq T) hv_W,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [length_shtBuild]; omega), Option.getD_some]
            congr 1; omega
          have h2 : (cphTrie T).getD v [] <+: (trieSHTSeq T)[v - 1]'hv_W := by
            rw [h1]
            exact ((shtMrp_spec (trieSHTSeq T) hv_W).2.2.1).trans
              (shtMrp_spec (trieSHTSeq T) hv_W).2.1
          rwa [getElem_trieSHTSeq T hv_W, ← hspec.2.1, Nat.sub_add_cancel hv1] at h2
        have hlen_lt : ((cphTrie T).getD v []).length < ((cphTrie T).getD u []).length := by
          by_contra hge
          have h1 : (cphTrie T).getD u [] =
              (pd (triePathStr T (idx.fpTrie.repNode.getD v 0))).take
                ((cphTrie T).getD u []).length := by
            obtain ⟨r, hr⟩ := hpr_w; rw [← hr, List.take_left]
          have h2 : (cphTrie T).getD v [] =
              (pd (triePathStr T (idx.fpTrie.repNode.getD v 0))).take
                ((cphTrie T).getD v []).length := by
            obtain ⟨r, hr⟩ := hv_pref_w; rw [← hr, List.take_left]
          have hpr_uv : (cphTrie T).getD u [] <+: (cphTrie T).getD v [] := by
            rw [h1, h2, ← Nat.min_eq_left (show ((cphTrie T).getD u []).length ≤
                ((cphTrie T).getD v []).length by omega), ← List.take_take]
            exact List.take_prefix _ _
          exact hnot_uv hpr_uv
        have hv_pref_u : (cphTrie T).getD v [] <+: (cphTrie T).getD u [] := by
          have h1 : (cphTrie T).getD u [] =
              (pd (triePathStr T (idx.fpTrie.repNode.getD v 0))).take
                ((cphTrie T).getD u []).length := by
            obtain ⟨r, hr⟩ := hpr_w; rw [← hr, List.take_left]
          have h2 : (cphTrie T).getD v [] =
              (pd (triePathStr T (idx.fpTrie.repNode.getD v 0))).take
                ((cphTrie T).getD v []).length := by
            obtain ⟨r, hr⟩ := hv_pref_w; rw [← hr, List.take_left]
          rw [h1, h2, ← Nat.min_eq_left (le_of_lt hlen_lt), ← List.take_take]
          exact List.take_prefix _ _
        have hanc_vu : IsTreeAnc idx.cphParent v u :=
          isTreeAnc_of_prefix_validCPHTree hvt (by omega) (by omega) hv_pref_u
        have hanc_vpu : IsTreeAnc idx.cphParent v (idx.cphParent.getD u 0) := by
          cases hanc_vu with
          | refl => omega
          | step _ hpa => exact hpa
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨hpa_comp v hv1 hvN' hanc_vpu, ?_⟩)
        exact decide_eq_true hmrp_ok
  have hexp := expandEqClasses_spec hfp (condA ++ condB) hAB_nd hAB_lt
  rcases hexp_eq : expandEqClasses idx.fpTrie (condA ++ condB) with ⟨occs, expSt⟩
  rw [hexp_eq] at hexp; dsimp only at hexp
  obtain ⟨hoccs_nd, hoccs_mem, hexp_st⟩ := hexp
  have hoccs_iff : ∀ x, x ∈ occs ↔ x ∈ trieOccurrences T P := by
    intro x
    rw [hoccs_mem x]
    constructor
    · rintro ⟨hxN, hfp_in⟩
      rw [mem_trieOccurrences_iff_fpNode hfp P hxN]
      have h1 := (hAB_iff _).mp hfp_in
      exact ⟨h1.2.2.1, h1.2.2.2⟩
    · intro hx
      have hxN : x < T.numNodes := ((mem_trieOccurrences_iff T P x).mp hx).1
      obtain ⟨hdep, htake⟩ := (mem_trieOccurrences_iff_fpNode hfp P hxN).mp hx
      have hfp_lt := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxN).1
      have hfp_pos : 1 ≤ idx.fpTrie.fpNodeOf.getD x 0 := by
        by_contra h0; have hz : idx.fpTrie.fpNodeOf.getD x 0 = 0 := by omega
        rw [hz, hfp.2.2.1.2.1] at hdep; omega
      exact ⟨hxN, (hAB_iff _).mpr ⟨hfp_pos, by rw [hspec.1, hspec.2.1] at *; omega, hdep, htake⟩⟩
  have hoccs_len : occs.length = (trieOccurrences T P).length := by
    have hset : occs.toFinset = (trieOccurrences T P).toFinset := by
      ext x; simp [hoccs_iff]
    have hc := congrArg Finset.card hset
    rwa [List.toFinset_card_of_nodup hoccs_nd,
      List.toFinset_card_of_nodup (nodup_trieOccurrences T P)] at hc
  have hcondA_le : e - s ≤ occs.length := by
    rw [← hcondA_len]
    have hcard : condA.toFinset.card ≤ occs.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun v => idx.fpTrie.repNode.getD v 0) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe, List.mem_toFinset] at hv ⊢
        have hv_in : v ∈ condA ++ condB := List.mem_append_left _ hv
        have hvN' := hAB_lt v hv_in
        obtain ⟨hr_lt, hr_fp, _⟩ := hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v hvN'
        exact (hoccs_mem _).mpr ⟨hr_lt, by rwa [hr_fp]⟩
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_coe, List.mem_toFinset] at hv1 hv2
        dsimp only at heq
        have h1 := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v1 (hAB_lt v1 (List.mem_append_left _ hv1))).2.1
        have h2 := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 (hAB_lt v2 (List.mem_append_left _ hv2))).2.1
        rw [← h1, ← h2, heq]
    rwa [List.toFinset_card_of_nodup hcondA_nd, List.toFinset_card_of_nodup hoccs_nd] at hcard
  dsimp only
  rw [hexp_eq]; dsimp only
  exact ⟨hoccs_nd, hoccs_iff, by omega, by omega⟩

/-- Helper proving `1 ≤ alphabetSize P` for non-empty `P` via Lemma 2 (`zeroPositions`). -/
private theorem one_le_alphabetSize_of_ne_zero {P : List α} (hm0 : P.length ≠ 0) :
    1 ≤ alphabetSize P := by
  have h0_mem : 0 ∈ zeroPositions (pd P) := by
    rw [mem_zeroPositions_iff]
    exact ⟨by rw [length_pd]; omega, by rw [getElem_pd, pdAt_zero]⟩
  have hpos : 0 < (zeroPositions (pd P)).length := List.length_pos_of_mem h0_mem
  have hle := length_zeroPositions_pd_le P
  omega

/-- Helper proving `1 ≤ trieAlphabetSize T` when `1 < T.numNodes`. -/
private theorem one_le_trieAlphabetSize_of_one_lt {T : RevTrie α} (hN : 1 < T.numNodes) :
    1 ≤ trieAlphabetSize T := by
  have hlen1 : (triePathStr T 1).length ≠ 0 := by
    rw [length_triePathStr]
    have := (T.validTree.2.2.1 1 hN (by omega)).2
    omega
  exact (one_le_alphabetSize_of_ne_zero hlen1).trans (alphabetSize_triePathStr_le T hN)

/-- Helper proving the `k ≥ 2` branch of `matchTrie`. -/
private theorem matchTrie_case_multi {T : RevTrie α} {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) {P : List α} (hm0 : P.length ≠ 0) (hN : 1 < T.numNodes)
    {b0 b1 : FactorBlock} {rest : List FactorBlock}
    (hpart : BlocksPartition (b0 :: b1 :: rest) 0 P.length)
    (hblocks : ∀ b ∈ b0 :: b1 :: rest, b.nodeId < (cphTrie T).length ∧
      (cphTrie T).getD b.nodeId [] = pd ((P.drop b.offset).take b.len) ∧
      (b.offset + b.len < P.length → pd ((P.drop b.offset).take (b.len + 1)) ∉ cphTrie T)) :
    let blocks := b0 :: b1 :: rest
    let bLast := blocks.getLast (List.cons_ne_nil _ _)
    let sLast := idx.tin.getD bLast.nodeId 0
    let eLast := idx.tout.getD bLast.nodeId 0
    let stInit := advanceOnlinePD P bLast.len (onlinePDInit P)
    let pRes := precomputeChecksRev P stInit blocks.dropLast.reverse
    let dRes := runTrieDP T idx sLast eLast none pRes.1
    let eRes := expandEqClasses idx.fpTrie dRes.1
    eRes.1.Nodup ∧
    (∀ x, x ∈ eRes.1 ↔ x ∈ trieOccurrences T P) ∧
    pRes.2.1.steps + pRes.2.2 + dRes.2 + eRes.2 ≤
      P.length * (32 * alphabetSize P * trieAlphabetSize T +
        4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 29) +
        2 * (trieOccurrences T P).length + 4 := by
  have hfp := hspec.2.2.1
  have hN'_eq : idx.numFPNodes = (buildFpTrie T).numFPNodes := hspec.1
  have hV_len : (cphTrie T).length = idx.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, length_trieSHTSeq, hN'_eq]
    have h1 := hfp.1; rw [hspec.2.1] at h1; omega
  set blocks := b0 :: b1 :: rest
  set bLast := blocks.getLast (List.cons_ne_nil _ _)
  have hsplit_bs : blocks = blocks.dropLast ++ [bLast] :=
    (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
  have hpart_app : BlocksPartition (blocks.dropLast ++ [bLast]) 0 P.length := by
    rwa [← hsplit_bs]
  obtain ⟨hpart_init, hbL_len1, hbL_end⟩ :=
    blocksPartition_append_singleton blocks.dropLast bLast 0 P.length hpart_app
  have hrev_part := revBlocksPartition_reverse blocks.dropLast 0 bLast.offset hpart_init
  have hdl_ne : blocks.dropLast ≠ [] := by simp [blocks]
  have hrev_ne : blocks.dropLast.reverse ≠ [] := by simp [hdl_ne]
  obtain ⟨hstI_pos, hstI_inv⟩ := advanceOnlinePD_spec P bLast.len (onlinePDInit P)
    (onlinePDInv_init P) (by simp; omega)
  set stInit := advanceOnlinePD P bLast.len (onlinePDInit P)
  have hstI_pos_eq : stInit.pos = bLast.offset := by simp only [onlinePDInit_pos] at hstI_pos; omega
  have hrev_part' : RevBlocksPartition blocks.dropLast.reverse 0 stInit.pos := by
    rwa [hstI_pos_eq]
  have hpc := precomputeChecksRev_spec P blocks.dropLast.reverse stInit 0 hstI_inv hrev_part'
  rcases hpc_eq : precomputeChecksRev P stInit blocks.dropLast.reverse with
    ⟨revChecks, stFinal, prepSt⟩
  rw [hpc_eq] at hpc; dsimp only at hpc
  obtain ⟨hrc_fst, hfin_inv, hfin_pos, hrc_all, hprep_st⟩ := hpc
  have hbLast_mem : bLast ∈ blocks := List.getLast_mem (List.cons_ne_nil _ _)
  obtain ⟨hbL_node, hbL_path, _⟩ := hblocks bLast hbLast_mem
  have hbL_N' : bLast.nodeId < idx.numFPNodes := by omega
  have hrc_ne : revChecks ≠ [] := by
    intro hnil; rw [hnil] at hrc_fst; exact hrev_ne hrc_fst.symm
  have hrc_part : RevBlocksPartition (revChecks.map Prod.fst) 0 bLast.offset := by
    rw [hrc_fst]; exact hrev_part
  have hrc_blocks : ∀ p ∈ revChecks,
      p.1.nodeId < (cphTrie T).length ∧
      (cphTrie T).getD p.1.nodeId [] = pd ((P.drop p.1.offset).take p.1.len) ∧
      (p.1.offset + p.1.len < P.length →
        pd ((P.drop p.1.offset).take (p.1.len + 1)) ∉ cphTrie T) ∧
      p.2.length ≤ alphabetSize P ∧
      (∀ q ∈ p.2, p.1.len ≤ q.1 ∧ p.1.offset + q.1 < P.length ∧
        q.2 = pdAt (P.drop p.1.offset) q.1) ∧
      (∀ z ∈ zeroPositions (pd (P.drop (p.1.offset + p.1.len))),
        (p.1.len + z, pdAt (P.drop p.1.offset) (p.1.len + z)) ∈ p.2) := by
    intro p hp
    have hp1 : p.1 ∈ blocks := by
      have hm : p.1 ∈ blocks.dropLast.reverse := hrc_fst ▸ List.mem_map_of_mem hp
      rw [List.mem_reverse] at hm
      exact hsplit_bs.symm ▸ List.mem_append_left _ hm
    obtain ⟨h1, h2, h3⟩ := hblocks p.1 hp1
    obtain ⟨h4, h5, h6⟩ := hrc_all p hp
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  set sLast := idx.tin.getD bLast.nodeId 0
  set eLast := idx.tout.getD bLast.nodeId 0
  have hnext0 : ∀ w, 1 ≤ w → w < idx.numFPNodes →
      let (okN, stN) := checkNextMatch idx sLast eLast none w
      (okN = true ↔ FPMatchSuffix T idx.fpTrie P bLast.offset w) ∧
      stN ≤ 2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 1 := by
    intro w hw1 hwN'
    rw [checkNextMatch_none]; dsimp only
    refine ⟨?_, by omega⟩
    rw [decide_eq_true_eq, ← prefix_pd_repNode_iff_mrp_euler hspec hbL_N' hw1 hwN', hbL_path]
    have htake_eq : (P.drop bLast.offset).take bLast.len = P.drop bLast.offset :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake_eq, prefix_pd_iff_take_eq, List.length_drop, length_triePathStr,
      (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 w (by rw [hspec.1, hspec.2.1] at *; omega)).2.2.symm,
      fpMatchSuffix_iff]
    exact ⟨fun h => ⟨hw1, by rw [hspec.1, hspec.2.1] at *; omega, h.1, h.2⟩,
      fun h => ⟨h.2.2.1, h.2.2.2⟩⟩
  have hdp := runTrieDP_spec hspec revChecks none 0 bLast.offset hrc_ne (by omega)
    hrc_part hrc_blocks hnext0
  rcases hdp_eq : runTrieDP T idx sLast eLast none revChecks with ⟨match1List, dpSt⟩
  rw [hdp_eq] at hdp; dsimp only at hdp
  obtain ⟨hm1_nd, hm1_iff, hdp_st⟩ := hdp
  have hm1_lt : ∀ v ∈ match1List, v < idx.fpTrie.numFPNodes :=
    fun v hv => ((hm1_iff v).mp hv).2.1
  have hexp := expandEqClasses_spec hfp match1List hm1_nd hm1_lt
  rcases hexp_eq : expandEqClasses idx.fpTrie match1List with ⟨occs, expSt⟩
  rw [hexp_eq] at hexp; dsimp only at hexp
  obtain ⟨hoccs_nd, hoccs_mem, hexp_st⟩ := hexp
  have hoccs_iff : ∀ x, x ∈ occs ↔ x ∈ trieOccurrences T P := by
    intro x
    rw [hoccs_mem x]
    constructor
    · rintro ⟨hxN, hfp_in⟩
      rw [mem_trieOccurrences_iff_fpNode hfp P hxN]
      have h1 := (fpMatchSuffix_iff _ _ _ _ _).mp ((hm1_iff _).mp hfp_in)
      simpa using ⟨h1.2.2.1, h1.2.2.2⟩
    · intro hx
      have hxN : x < T.numNodes := ((mem_trieOccurrences_iff T P x).mp hx).1
      obtain ⟨hdep, htake⟩ := (mem_trieOccurrences_iff_fpNode hfp P hxN).mp hx
      have hfp_lt := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxN).1
      have hfp_pos : 1 ≤ idx.fpTrie.fpNodeOf.getD x 0 := by
        by_contra h0; have hz : idx.fpTrie.fpNodeOf.getD x 0 = 0 := by omega
        rw [hz, hfp.2.2.1.2.1] at hdep; omega
      refine ⟨hxN, (hm1_iff _).mpr ⟨hfp_pos, hfp_lt, by simpa using hdep, by simpa using htake⟩⟩
  have hoccs_len : occs.length = (trieOccurrences T P).length := by
    have hset : occs.toFinset = (trieOccurrences T P).toFinset := by
      ext x; simp [hoccs_iff]
    have hc := congrArg Finset.card hset
    rwa [List.toFinset_card_of_nodup hoccs_nd,
      List.toFinset_card_of_nodup (nodup_trieOccurrences T P)] at hc
  have hsigP1 : 1 ≤ alphabetSize P := one_le_alphabetSize_of_ne_zero hm0
  have hsigT1 : 1 ≤ trieAlphabetSize T := one_le_trieAlphabetSize_of_one_lt hN
  have hdl_len_le : blocks.dropLast.length ≤ P.length := by
    have h1 := mul_length_le_sum_len 1 blocks.dropLast (fun b hb =>
      (blocksPartition_mem_bounds hpart_init b hb).2.1)
    have h2 := (blocksPartition_sum_len hpart_init).2
    omega
  have hfin_st : stFinal.steps ≤ 4 * P.length := by
    have := hfin_inv.2.2.2.2.2.1; rw [hfin_pos, Nat.sub_zero] at this; omega
  have hprep_le : prepSt ≤ P.length * (alphabetSize P + 1) + 1 := by
    rw [List.length_reverse] at hprep_st
    have := Nat.mul_le_mul_right (alphabetSize P + 1) hdl_len_le
    omega
  have hdp_le : dpSt ≤ P.length *
      (alphabetSize P * (15 * trieAlphabetSize T + 15) +
        4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) + 1 := by
    rw [Nat.sub_zero] at hdp_st
    have := Nat.mul_le_mul_right
      (alphabetSize P * (15 * trieAlphabetSize T + 15) +
        4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22)
      (show bLast.offset ≤ P.length by omega)
    omega
  have htot_mul :
      4 * P.length + P.length * (alphabetSize P + 1) +
        P.length * (alphabetSize P * (15 * trieAlphabetSize T + 15) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) ≤
      P.length * (32 * alphabetSize P * trieAlphabetSize T +
        4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 29) := by
    have hcomb :
        4 * P.length + P.length * (alphabetSize P + 1) +
          P.length * (alphabetSize P * (15 * trieAlphabetSize T + 15) +
            4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) =
        P.length * (alphabetSize P * (15 * trieAlphabetSize T + 16) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 27) := by
      rw [Nat.mul_comm 4 P.length, ← Nat.mul_add, ← Nat.mul_add]
      congr 1
      have : alphabetSize P + 1 + (alphabetSize P * (15 * trieAlphabetSize T + 15) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 22) + 4 =
          alphabetSize P * (15 * trieAlphabetSize T + 16) +
          4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 27 := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      omega
    rw [hcomb]
    refine Nat.mul_le_mul_left P.length ?_
    have h16 : alphabetSize P * 16 ≤ 16 * (alphabetSize P * trieAlphabetSize T) := by
      have hle : alphabetSize P ≤ alphabetSize P * trieAlphabetSize T :=
        Nat.le_mul_of_pos_right _ hsigT1
      rw [Nat.mul_comm (alphabetSize P) 16]
      exact Nat.mul_le_mul_left 16 hle
    have h15 : alphabetSize P * (15 * trieAlphabetSize T) =
        15 * (alphabetSize P * trieAlphabetSize T) := by
      rw [Nat.mul_left_comm]
    have h32 : 32 * alphabetSize P * trieAlphabetSize T =
        32 * (alphabetSize P * trieAlphabetSize T) := Nat.mul_assoc _ _ _
    rw [Nat.mul_add, h15, h32]; omega
  dsimp only
  rw [hpc_eq]; dsimp only
  rw [hdp_eq]; dsimp only
  rw [hexp_eq]; dsimp only
  exact ⟨hoccs_nd, hoccs_iff, by omega⟩

/-- **Main Theorem of `TrieMatching.lean` (Theorem 5, `main.tex:1204-1212`)**:
Using the `O(N(σ_T + 1))`-space Cartesian-tree position heap index `idx` for a reversed trie `T`
(`idx := buildTrieIndex T`), `matchTrie T idx P` finds all `occ` Cartesian-tree occurrences of
any pattern `P` of length `m` in `T` (exact and duplicate-free) in
`O(m(σ_P σ_T + log(min{m, h})) + occ)` elementary steps under standard Lean axioms, where
`h = shtHeight (cphTrie T)`. -/
theorem matchTrie_spec (T : RevTrie α) (P : List α) {idx : TrieCPHIndex α}
    (hspec : TrieCPHIndexSpec T idx) :
    let res := matchTrie T idx P
    res.occurrences.Nodup ∧
    (∀ u, u ∈ res.occurrences ↔ u ∈ trieOccurrences T P) ∧
    idx.space ≤ 190 * T.numNodes * (trieAlphabetSize T + 1) + 10 ∧
    res.steps ≤
      P.length * (32 * alphabetSize P * trieAlphabetSize T +
        6 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 40) +
        3 * (trieOccurrences T P).length + 7 := by
  have hspace : idx.space ≤ 190 * T.numNodes * (trieAlphabetSize T + 1) + 10 :=
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold matchTrie
  dsimp only
  by_cases hm0 : P.length = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P = [] := List.eq_nil_of_length_eq_zero hm0
    subst hPnil
    have hmem_all : ∀ u, u ∈ List.range T.numNodes ↔ u ∈ trieOccurrences T [] := by
      intro u
      rw [List.mem_range, mem_trieOccurrences_iff, ctMatch_iff_pd_eq]
      simp only [List.length_nil, Nat.zero_le, List.take_zero, pd_nil, and_self, and_true]
    have hlen_occ : T.numNodes = (trieOccurrences T []).length := by
      have hset : (List.range T.numNodes).toFinset = (trieOccurrences T []).toFinset := by
        ext u; simp [hmem_all]
      have hc := congrArg Finset.card hset
      rwa [List.toFinset_card_of_nodup List.nodup_range,
        List.toFinset_card_of_nodup (nodup_trieOccurrences T []), List.length_range] at hc
    refine ⟨List.nodup_range, hmem_all, hspace, ?_⟩
    rw [hlen_occ]; simp; omega
  · simp only [hm0, ↓reduceIte]
    by_cases hN1 : T.numNodes ≤ 1
    · simp only [hN1, ↓reduceIte]
      refine ⟨List.nodup_nil, fun u => ?_, hspace, by omega⟩
      rw [mem_trieOccurrences_iff]
      simp only [List.not_mem_nil, false_iff, not_and]
      intro huN hdep _
      have hu0 : u = 0 := by omega
      subst hu0; rw [T.validTree.2.1] at hdep; omega
    · simp only [hN1, ↓reduceIte]
      have hN : 1 < T.numNodes := by omega
      have hvt := hspec.2.2.2.2.2.1
      have h0mem : [0] ∈ cphTrie T := zero_mem_cphTrie_of_one_lt hN
      have hfr := factorizePattern_spec P hvt h0mem
      rcases hfr_eq : factorizePattern P idx.cphEdges idx.cphEdgeStart with ⟨blocks, pdP, fSt, ok⟩
      rw [hfr_eq] at hfr; dsimp only at hfr ⊢
      obtain ⟨_, _, hpart, hblocks, hfSt⟩ := hfr
      cases blocks with
      | nil =>
        exfalso; rw [blocksPartition_nil_iff] at hpart; omega
      | cons b0 rest =>
        cases rest with
        | nil =>
          dsimp only
          obtain ⟨hb_node, hb_path, _⟩ := hblocks b0 List.mem_cons_self
          have hmc := matchTrie_case_one hspec hpart hb_node hb_path
          dsimp only at hmc
          obtain ⟨hnd, hmem, hsub_le, hexp_le⟩ := hmc
          refine ⟨hnd, hmem, hspace, ?_⟩
          have hmul : P.length * (2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 11) +
              P.length ≤
              P.length * (32 * alphabetSize P * trieAlphabetSize T +
                6 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 40) := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        | cons b1 rest' =>
          dsimp only
          have hmc := matchTrie_case_multi hspec hm0 hN hpart hblocks
          dsimp only at hmc
          rcases hpc_eq : precomputeChecksRev P
              (advanceOnlinePD P ((b0 :: b1 :: rest').getLast (List.cons_ne_nil _ _)).len
                (onlinePDInit P))
              (b0 :: b1 :: rest').dropLast.reverse with ⟨revChecks, stFinal, prepSt⟩
          rw [hpc_eq] at hmc; dsimp only at hmc ⊢
          obtain ⟨hnd, hmem, htot_le⟩ := hmc
          refine ⟨hnd, hmem, hspace, ?_⟩
          have hcomb :
              P.length * (2 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 11) +
                P.length * (32 * alphabetSize P * trieAlphabetSize T +
                  4 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 29) =
              P.length * (32 * alphabetSize P * trieAlphabetSize T +
                6 * Nat.log 2 (min P.length (shtHeight (cphTrie T)) + 1) + 40) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega

end TriePatternMatching

end

end Papers.arxiv_2106_01595
