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

public import Papers.arxiv_2106_01595.TrieDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# FP-Trie Construction and Trie Cartesian-Tree Position Heaps

Executable `O(N(σ_T + 1))`-time and working-space construction of the FP-trie `T_FP`
(`main.tex:868-898`) and canonical definition `cphTrie T := shtBuild (trieSHTSeq T)`.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.Algorithms

/-! ### Executable FP-Trie Construction (`buildFpTrie`, `main.tex:868-898`) -/

section FPTrie

variable {α : Type*} [LinearOrder α]

/-- Pop the prefix of `(z, nodeId)` entries with `c ≤ T.labelD nodeId`, returning
`(poppedCount, remaining, steps)`. -/
def popTrieZerosLE (T : RevTrie α) (c : α) : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ) × ℕ
  | [] => (0, [], 1)
  | (z, w) :: rest =>
    if c ≤ T.labelD w then
      let (cnt, rem, st) := popTrieZerosLE T c rest
      (cnt + 1, rem, st + 1)
    else
      (0, (z, w) :: rest, 1)

private theorem popTrieZerosLE_spec (T : RevTrie α) (c : α) (S : List α) :
    ∀ (l : List (ℕ × ℕ)),
      l.map Prod.fst = zeroPositions (pd S) →
      (∀ p ∈ l, p.1 < S.length ∧ T.labelD p.2 = S.getD p.1 (T.labelD 0)) →
      let (cnt, rem, st) := popTrieZerosLE T c l
      cnt = (frontPointers (pd (c :: S))).length ∧
      ((0, 0) :: rem.map fun p => (p.1 + 1, p.2)).map Prod.fst = zeroPositions (pd (c :: S)) ∧
      (∀ p ∈ rem, p ∈ l) ∧
      st ≤ l.length + 1 := by
  intro l hfst hval
  have haux : ∀ (xs : List (ℕ × ℕ)),
      (∀ p ∈ xs, p.1 < S.length ∧ T.labelD p.2 = S.getD p.1 c) →
      xs.Pairwise (fun p q => S.getD q.1 c < S.getD p.1 c) →
      let (cnt, rem, st) := popTrieZerosLE T c xs
      cnt = (xs.filter fun p => decide (c ≤ S.getD p.1 c)).length ∧
      rem = xs.filter (fun p => decide (S.getD p.1 c < c)) ∧
      (∀ p ∈ rem, p ∈ xs) ∧
      st ≤ xs.length + 1 := by
    intro xs
    induction xs with
    | nil => intros; simp [popTrieZerosLE]
    | cons p rest ih =>
      rcases p with ⟨z, w⟩
      intro hv hpw
      rw [List.pairwise_cons] at hpw
      have hpv := hv (z, w) List.mem_cons_self
      dsimp only [popTrieZerosLE]
      rw [hpv.2]
      by_cases hle : c ≤ S.getD z c
      · simp only [hle, ↓reduceIte]
        have hrec := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) hpw.2
        rcases hr : popTrieZerosLE T c rest with ⟨cnt, rem, st⟩
        rw [hr] at hrec; dsimp only at hrec ⊢
        have hnlt : ¬ (S.getD z c < c) := not_lt_of_ge hle
        refine ⟨?_, ?_, fun q hq => List.mem_cons_of_mem _ (hrec.2.2.1 q hq),
          by rw [List.length_cons]; omega⟩
        · rw [List.filter_cons, decide_eq_true hle]; simp [hrec.1]
        · rw [List.filter_cons, decide_eq_false hnlt]; exact hrec.2.1
      · simp only [hle, ↓reduceIte]
        have hlt : S.getD z c < c := lt_of_not_ge hle
        have hall_lt : ∀ q ∈ rest, S.getD q.1 c < c := fun q hq =>
          lt_trans (hpw.1 q hq) hlt
        have hf1 : rest.filter (fun q => decide (c ≤ S.getD q.1 c)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq => by
            rw [decide_eq_true_eq]; exact not_le_of_gt (hall_lt q hq)
        have hf2 : rest.filter (fun q => decide (S.getD q.1 c < c)) = rest :=
          List.filter_eq_self.mpr fun q hq => decide_eq_true (hall_lt q hq)
        refine ⟨?_, ?_, fun _ hq => hq, by simp⟩
        · rw [List.filter_cons, decide_eq_false hle]
          exact (congrArg List.length hf1).symm
        · rw [List.filter_cons, decide_eq_true hlt]
          exact (congrArg (List.cons (z, w)) hf2).symm
  have hv' : ∀ p ∈ l, p.1 < S.length ∧ T.labelD p.2 = S.getD p.1 c := by
    intro p hp
    obtain ⟨hlt, heq⟩ := hval p hp
    refine ⟨hlt, ?_⟩
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hpw_fst : (l.map Prod.fst).Pairwise (· < ·) := by
    rw [hfst]; exact pairwise_lt_zeroPositions (pd S)
  have hpw : l.Pairwise (fun p q => S.getD q.1 c < S.getD p.1 c) := by
    rw [List.pairwise_map] at hpw_fst
    refine List.Pairwise.imp_of_mem ?_ hpw_fst
    intro p q hp hq hlt
    have hp_z : p.1 ∈ zeroPositions (pd S) := hfst ▸ List.mem_map_of_mem hp
    have hq_z : q.1 ∈ zeroPositions (pd S) := hfst ▸ List.mem_map_of_mem hq
    have h1 := (hv' p hp).1
    have h2 := (hv' q hq).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    exact getElem_strictAnti_on_zeroPositions S hp_z hq_z hlt
  have hres := haux l hv' hpw
  rcases hr : popTrieZerosLE T c l with ⟨cnt, rem, st⟩
  rw [hr] at hres; dsimp only at hres ⊢
  obtain ⟨hcnt_f, hrem_f, hrem_sub, hst_le⟩ := hres
  -- Relate filtered `l` to `frontPointers (pd (c :: S))` and `zeroPositions (pd (c :: S))`.
  have hcnt_eq : cnt = (frontPointers (pd (c :: S))).length := by
    have hmap_f : (l.filter fun p => decide (c ≤ S.getD p.1 c)).map Prod.fst =
        (zeroPositions (pd S)).filter fun z => decide (c ≤ S.getD z c) := by
      rw [← hfst, List.filter_map]; rfl
    rw [hcnt_f, ← List.length_map (f := Prod.fst), hmap_f]
    rw [← List.toFinset_card_of_nodup ((nodup_zeroPositions (pd S)).filter _),
      ← List.toFinset_card_of_nodup (nodup_frontPointers (pd (c :: S)))]
    refine Finset.card_bij (fun z _ => z + 1) ?_ ?_ ?_
    · intro z hz
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
      obtain ⟨hz_m, hle⟩ := hz
      obtain ⟨hz_lt, hz_v⟩ := (mem_zeroPositions_iff (pd S) z).mp hz_m
      rw [length_pd] at hz_lt; rw [getElem_pd] at hz_v
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz_lt, Option.getD_some] at hle
      rw [List.mem_toFinset, mem_frontPointers_iff]
      refine ⟨by simp; omega, by omega, ?_⟩
      rw [getElem_pd, pdAt_cons_succ c S hz_lt]
      simp [hz_v, hle]
    · intro z₁ _ z₂ _ heq; omega
    · intro k hk
      rw [List.mem_toFinset, mem_frontPointers_iff] at hk
      obtain ⟨hk_lt, hk1, hk_v⟩ := hk
      have hk' : k - 1 < S.length := by rw [length_pd, List.length_cons] at hk_lt; omega
      have hsub : k - 1 + 1 = k := by omega
      rw [getElem_pd, ← hsub, pdAt_cons_succ c S hk'] at hk_v
      by_cases hz : pdAt S (k - 1) = 0
      · simp only [hz, ↓reduceIte] at hk_v
        by_cases hle : c ≤ S[k - 1]
        · refine ⟨k - 1, ?_, by omega⟩
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          refine ⟨(mem_zeroPositions_iff (pd S) (k - 1)).mpr
            ⟨by rw [length_pd]; exact hk', by rw [getElem_pd]; exact hz⟩, ?_⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using hle
        · simp only [hle, ↓reduceIte] at hk_v; omega
      · simp only [hz, ↓reduceIte] at hk_v
        have := pdAt_le S (k - 1); omega
  have hrem_eq : ((0, 0) :: rem.map fun p => (p.1 + 1, p.2)).map Prod.fst =
      zeroPositions (pd (c :: S)) := by
    have hmap_r : ((0, 0) :: rem.map fun p => (p.1 + 1, p.2)).map Prod.fst =
        0 :: ((zeroPositions (pd S)).filter fun z => decide (S.getD z c < c)).map (· + 1) := by
      simp only [List.map_cons, List.map_map, hrem_f, ← hfst, List.filter_map]
      rfl
    rw [hmap_r]
    -- Both lists are strictly increasing with the exact same elements.
    have hp1 : (0 :: ((zeroPositions (pd S)).filter fun z =>
        decide (S.getD z c < c)).map (· + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨z, _, rfl⟩ := hx; omega, ?_⟩
      rw [List.pairwise_map]
      exact ((pairwise_lt_zeroPositions (pd S)).filter _).imp fun h => by omega
    have hp2 := pairwise_lt_zeroPositions (pd (c :: S))
    have heq_pw : ∀ (a b : List ℕ), a.Pairwise (· < ·) → b.Pairwise (· < ·) →
        (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
      intro a
      induction a with
      | nil =>
        intro b _ _ hm; cases b with
        | nil => rfl
        | cons y ys => exact absurd ((hm y).mpr List.mem_cons_self) (by simp)
      | cons x xs ih =>
        intro b ha hb hm; cases b with
        | nil => exact absurd ((hm x).mp List.mem_cons_self) (by simp)
        | cons y ys =>
          rw [List.pairwise_cons] at ha hb
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with rfl | hx'
            · rfl
            · rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with rfl | hy'
              · rfl
              · have := hb.1 x hx'; have := ha.1 y hy'; omega
          subst hxy; congr 1
          refine ih ys ha.2 hb.2 fun z => ?_
          constructor
          · intro hz
            have hne : z ≠ x := ne_of_gt (ha.1 z hz)
            exact (List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
          · intro hz
            have hne : z ≠ x := ne_of_gt (hb.1 z hz)
            exact (List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne
    refine heq_pw _ _ hp1 hp2 fun k => ?_
    rw [mem_zeroPositions_iff]
    cases k with
    | zero =>
      simp [getElem_pd, pdAt_zero]
    | succ j =>
      simp only [List.mem_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
        List.mem_map, List.mem_filter, decide_eq_true_eq, mem_zeroPositions_iff, length_pd,
        List.length_cons, getElem_pd, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
        exists_eq_right]
      constructor
      · rintro ⟨⟨hj, hzj⟩, hlt⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hlt
        refine ⟨hj, ?_⟩
        rw [pdAt_cons_succ c S hj]
        simp [hzj, not_le_of_gt hlt]
      · rintro ⟨hj, hpd0⟩
        rw [pdAt_cons_succ c S hj] at hpd0
        by_cases hzj : pdAt S j = 0
        · simp only [hzj, ↓reduceIte] at hpd0
          by_cases hle : c ≤ S[j]
          · simp only [hle, ↓reduceIte] at hpd0; omega
          · refine ⟨⟨hj, hzj⟩, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact lt_of_not_ge hle
        · simp only [hzj, ↓reduceIte] at hpd0
  exact ⟨hcnt_eq, hrem_eq, hrem_sub, hst_le⟩

/-- Linear search in a node's `(fpLabel, childFPId)` adjacency list (length `≤ σ_T + 1`). -/
def lookupFPChild (a : ℕ) : List (ℕ × ℕ) → Option ℕ × ℕ
  | [] => (none, 1)
  | (lbl, ch) :: rest =>
    if lbl = a then (some ch, 1)
    else
      let (res, st) := lookupFPChild a rest
      (res, st + 1)

private theorem lookupFPChild_spec (a : ℕ) :
    ∀ l : List (ℕ × ℕ),
      let (res, st) := lookupFPChild a l
      (∀ ch, res = some ch → (a, ch) ∈ l) ∧
      (res = none → ∀ ch, (a, ch) ∉ l) ∧
      st ≤ l.length + 1
  | [] => by simp [lookupFPChild]
  | (lbl, ch) :: rest => by
    dsimp only [lookupFPChild]
    by_cases heq : lbl = a
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have ih := lookupFPChild_spec a rest
      rcases hr : lookupFPChild a rest with ⟨res, st⟩
      rw [hr] at ih; dsimp only at ih ⊢
      refine ⟨fun c hc => List.mem_cons_of_mem _ (ih.1 c hc), fun hn c hm => ?_,
        by rw [List.length_cons]; omega⟩
      rcases List.mem_cons.mp hm with h1 | h2
      · exact heq (Prod.mk.inj h1).1.symm
      · exact ih.2.1 hn c h2

/-- Raw BFS state while constructing the FP-trie before re-indexing by representative. -/
structure RawFPState where
  /-- Number of allocated FP-nodes so far (`≥ 1`, root is `0`). -/
  numNodes : ℕ
  /-- Parent array in raw FP-IDs (`length = numNodes`). -/
  parent : List ℕ
  /-- Depth array in raw FP-IDs (`length = numNodes`). -/
  depth : List ℕ
  /-- Incoming `fp`-label array (`length = numNodes`). -/
  edgeLabel : List ℕ
  /-- Latest (maximum) `T`-node representative per raw FP-node (`length = numNodes`). -/
  repNode : List ℕ
  /-- Outgoing `(fpLabel, childRawFPId)` lists per raw FP-node (`length = numNodes`). -/
  children : List (List (ℕ × ℕ))
  /-- Map from `T`-node `u < N` to its raw FP-node ID (`length = N`). -/
  fpNodeOf : List ℕ
  /-- Maintained `(localZeroIdx, origNodeId)` lists for `u < N` (`length = N`). -/
  zNodes : List (List (ℕ × ℕ))
  /-- Cumulative elementary steps. -/
  steps : ℕ

/-- Process `T`-nodes `1 .. k` in BFS order into `RawFPState`. -/
def buildRawFPAux (T : RevTrie α) : ℕ → RawFPState
  | 0 =>
    { numNodes := 1
      parent := [0]
      depth := [0]
      edgeLabel := [0]
      repNode := [0]
      children := [[]]
      fpNodeOf := List.replicate T.numNodes 0
      zNodes := List.replicate T.numNodes []
      steps := 1 }
  | k + 1 =>
    let st := buildRawFPAux T k
    let u := k + 1
    if u < T.numNodes then
      let p := T.parent.getD u 0
      let c := T.labelD u
      let (a, rem, stPop) := popTrieZerosLE T c (st.zNodes.getD p [])
      let zU := (0, u) :: rem.map fun q => (q.1 + 1, q.2)
      let fpP := st.fpNodeOf.getD p 0
      let (found, stLk) := lookupFPChild a (st.children.getD fpP [])
      match found with
      | some v =>
        { st with
          repNode := st.repNode.set v u
          fpNodeOf := st.fpNodeOf.set u v
          zNodes := st.zNodes.set u zU
          steps := st.steps + stPop + rem.length + stLk + 2 }
      | none =>
        let v := st.numNodes
        { numNodes := v + 1
          parent := st.parent ++ [fpP]
          depth := st.depth ++ [T.depth.getD u 0]
          edgeLabel := st.edgeLabel ++ [a]
          repNode := st.repNode ++ [u]
          children := (st.children.set fpP ((a, v) :: st.children.getD fpP [])) ++ [[]]
          fpNodeOf := st.fpNodeOf.set u v
          zNodes := st.zNodes.set u zU
          steps := st.steps + stPop + rem.length + stLk + 2 }
    else st

/-- Invariant of `buildRawFPAux T k` for `k ≤ N - 1`. -/
private def RawFPInv (T : RevTrie α) (k : ℕ) (st : RawFPState) : Prop :=
  1 ≤ st.numNodes ∧ st.numNodes ≤ k + 1 ∧
  st.parent.length = st.numNodes ∧
  st.depth.length = st.numNodes ∧
  st.edgeLabel.length = st.numNodes ∧
  st.repNode.length = st.numNodes ∧
  st.children.length = st.numNodes ∧
  st.fpNodeOf.length = T.numNodes ∧
  st.zNodes.length = T.numNodes ∧
  st.depth.getD 0 0 = 0 ∧
  st.repNode.getD 0 0 = 0 ∧
  st.fpNodeOf.getD 0 0 = 0 ∧
  (∀ v, 1 ≤ v → v < st.numNodes →
    st.parent.getD v 0 < v ∧
    st.depth.getD v 0 = st.depth.getD (st.parent.getD v 0) 0 + 1 ∧
    st.edgeLabel.getD v 0 ≤ trieAlphabetSize T) ∧
  (∀ v < st.numNodes,
    st.repNode.getD v 0 ≤ k ∧
    st.fpNodeOf.getD (st.repNode.getD v 0) 0 = v ∧
    st.depth.getD v 0 = T.depth.getD (st.repNode.getD v 0) 0) ∧
  (∀ v < st.numNodes, ∀ a c, (a, c) ∈ st.children.getD v [] ↔
    1 ≤ c ∧ c < st.numNodes ∧ st.parent.getD c 0 = v ∧ st.edgeLabel.getD c 0 = a) ∧
  (∀ v < st.numNodes, ((st.children.getD v []).map Prod.fst).Nodup) ∧
  (∀ u ≤ k,
    st.fpNodeOf.getD u 0 < st.numNodes ∧
    fp (triePathStr T u) = fp (triePathStr T (st.repNode.getD (st.fpNodeOf.getD u 0) 0)) ∧
    u ≤ st.repNode.getD (st.fpNodeOf.getD u 0) 0 ∧
    (st.zNodes.getD u []).map Prod.fst = zeroPositions (pd (triePathStr T u)) ∧
    (∀ q ∈ st.zNodes.getD u [], q.1 < (triePathStr T u).length ∧
      T.labelD q.2 = (triePathStr T u).getD q.1 (T.labelD 0))) ∧
  (∀ u₁ ≤ k, ∀ u₂ ≤ k,
    st.fpNodeOf.getD u₁ 0 = st.fpNodeOf.getD u₂ 0 ↔
      fp (triePathStr T u₁) = fp (triePathStr T u₂)) ∧
  (∀ v, 1 ≤ v → v < st.numNodes →
    fp (triePathStr T (st.repNode.getD v 0)) =
      st.edgeLabel.getD v 0 :: fp (triePathStr T (st.repNode.getD (st.parent.getD v 0) 0))) ∧
  st.steps ≤ k * (3 * trieAlphabetSize T + 5) + 1

private theorem buildRawFPAux_inv (T : RevTrie α) :
    ∀ k, k ≤ T.numNodes - 1 → RawFPInv T k (buildRawFPAux T k)
  | 0, _ => by
    have hN := T.validTree.1
    dsimp only [RawFPInv, buildRawFPAux]
    have hfp0_eq : (List.replicate T.numNodes 0).getD 0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
        Option.getD_some, List.getElem_replicate]
    have hzn0_eq : (List.replicate T.numNodes ([] : List (ℕ × ℕ))).getD 0 [] = [] := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
        Option.getD_some, List.getElem_replicate]
    refine ⟨le_refl 1, le_refl 1, rfl, rfl, rfl, rfl, rfl, List.length_replicate,
      List.length_replicate, rfl, rfl, hfp0_eq,
      fun _ h1 h2 => by omega, fun v hv => ?_, fun v hv a c => ?_, fun v hv => ?_,
      fun u hu => ?_, fun u₁ h1 u₂ h2 => ?_, fun _ h1 h2 => by omega, by simp⟩
    · have hv0 : v = 0 := by omega
      subst hv0
      have h00 : ([0] : List ℕ).getD 0 0 = 0 := rfl
      exact ⟨le_refl 0, hfp0_eq, by rw [h00, T.validTree.2.1]⟩
    · have hv0 : v = 0 := by omega
      subst hv0; simp; omega
    · have hv0 : v = 0 := by omega
      subst hv0; simp
    · have hu0 : u = 0 := by omega
      subst hu0
      have hz_nil : zeroPositions ([] : List ℕ) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun j hj => by
          have := ((mem_zeroPositions_iff [] j).mp hj).1; simp at this
      refine ⟨by rw [hfp0_eq]; omega, by rw [hfp0_eq]; rfl, Nat.zero_le _,
        by rw [hzn0_eq, triePathStr_zero, pd_nil, hz_nil]; rfl,
        fun q hq => by rw [hzn0_eq] at hq; simp at hq⟩
    · have h10 : u₁ = 0 := by omega
      have h20 : u₂ = 0 := by omega
      subst h10; subst h20; simp
  | k + 1, hk => by
    have ih := buildRawFPAux_inv T k (by omega)
    set st := buildRawFPAux T k
    obtain ⟨hN1, hNk, hpar_l, hdep_l, hel_l, hrep_l, hch_l, hfp_l, hzn_l, hdep0, hrep0, hfp0,
      hpar_v, hrep_v, hch_v, hch_len, hu_inv, hfp_iff, hfp_cons, hst_le⟩ := ih
    have huN : k + 1 < T.numNodes := by have := T.validTree.1; omega
    set u := k + 1
    set p := T.parent.getD u 0
    have hp_lt : p < u := T.parent_lt (by omega) huN
    have hp_le_k : p ≤ k := by omega
    have hpN : p < T.numNodes := by omega
    have hpd_u := (T.validTree.2.2.1 u huN (by omega)).2
    have hstr_u : triePathStr T u = T.labelD u :: triePathStr T p :=
      triePathStr_ne_zero T (by omega) huN
    obtain ⟨hfpP_lt, hfpP_eq, hp_le_rep, hzp_fst, hzp_val⟩ := hu_inv p hp_le_k
    have hpop := popTrieZerosLE_spec T (T.labelD u) (triePathStr T p) (st.zNodes.getD p [])
      hzp_fst hzp_val
    rcases hp_res : popTrieZerosLE T (T.labelD u) (st.zNodes.getD p []) with ⟨a, rem, stPop⟩
    rw [hp_res] at hpop; dsimp only at hpop
    obtain ⟨ha_eq, hrem_fst, hrem_sub, hstPop_le⟩ := hpop
    have hzp_len : (st.zNodes.getD p []).length ≤ trieAlphabetSize T := by
      have h1 : (st.zNodes.getD p []).length = (zeroPositions (pd (triePathStr T p))).length := by
        rw [← hzp_fst, List.length_map]
      rw [h1]
      exact (length_zeroPositions_pd_le (triePathStr T p)).trans (alphabetSize_triePathStr_le T hpN)
    have hrem_len : rem.length ≤ trieAlphabetSize T := by
      have h1 : rem.length + 1 = (zeroPositions (pd (triePathStr T u))).length := by
        rw [← hstr_u] at hrem_fst
        have := congrArg List.length hrem_fst
        simp only [List.length_map, List.length_cons] at this
        omega
      have h2 := (length_zeroPositions_pd_le (triePathStr T u)).trans
        (alphabetSize_triePathStr_le T huN)
      omega
    have ha_le : a ≤ trieAlphabetSize T := by
      rw [ha_eq]
      have h1 := length_frontPointers_le_zeroPositions_slink (pd (T.labelD u :: triePathStr T p))
      rw [slink_pd_cons] at h1
      exact h1.trans ((length_zeroPositions_pd_le _).trans (alphabetSize_triePathStr_le T hpN))
    have hfp_u_eq : fp (triePathStr T u) = a :: fp (triePathStr T p) := by
      rw [hstr_u, fp_cons, ha_eq]
    set zU := (0, u) :: rem.map fun q => (q.1 + 1, q.2)
    have hzU_fst : zU.map Prod.fst = zeroPositions (pd (triePathStr T u)) := by
      rw [hstr_u]; exact hrem_fst
    have hzU_val : ∀ q ∈ zU, q.1 < (triePathStr T u).length ∧
        T.labelD q.2 = (triePathStr T u).getD q.1 (T.labelD 0) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqm
      · refine ⟨by rw [hstr_u]; simp, ?_⟩
        rw [hstr_u, List.getD_cons_zero]
      · rw [List.mem_map] at hqm
        obtain ⟨q', hq'r, rfl⟩ := hqm
        obtain ⟨hq'lt, hq'v⟩ := hzp_val q' (hrem_sub q' hq'r)
        refine ⟨by rw [hstr_u]; simp; omega, ?_⟩
        rw [hstr_u, List.getD_cons_succ]; exact hq'v
    set fpP := st.fpNodeOf.getD p 0
    have hlk := lookupFPChild_spec a (st.children.getD fpP [])
    rcases hlk_res : lookupFPChild a (st.children.getD fpP []) with ⟨found, stLk⟩
    rw [hlk_res] at hlk; dsimp only at hlk
    obtain ⟨hlk_some, hlk_none, hstLk_le⟩ := hlk
    have hchP_le : (st.children.getD fpP []).length ≤ trieAlphabetSize T + 1 := by
      have hnd := hch_len fpP hfpP_lt
      rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
      have hsub : ((st.children.getD fpP []).map Prod.fst).toFinset ⊆
          Finset.range (trieAlphabetSize T + 1) := by
        intro lbl hlbl
        rw [List.mem_toFinset, List.mem_map] at hlbl
        obtain ⟨⟨a', c'⟩, hm, rfl⟩ := hlbl
        obtain ⟨hc1, hcN, _, hc_el⟩ := (hch_v fpP hfpP_lt a' c').mp hm
        have := (hpar_v c' hc1 hcN).2.2
        rw [Finset.mem_range]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    -- `fp` of any `v < st.numNodes` equals `a :: fp (repNode[fpP])` iff `(a, v) ∈ children[fpP]`
    have hmatch_iff : ∀ v < st.numNodes,
        fp (triePathStr T (st.repNode.getD v 0)) = fp (triePathStr T u) ↔
          (a, v) ∈ st.children.getD fpP [] := by
      intro v hv
      rw [hch_v fpP hfpP_lt a v]
      constructor
      · intro heq
        have hv1 : 1 ≤ v := by
          by_contra h0; have hv0 : v = 0 := by omega
          subst hv0; rw [hrep0, triePathStr_zero, fp_nil, hfp_u_eq] at heq
          cases heq
        have hv_cons := hfp_cons v hv1 hv
        rw [heq, hfp_u_eq] at hv_cons
        have ha_v : a = st.edgeLabel.getD v 0 := (List.cons.inj hv_cons).1
        have hfp_par : fp (triePathStr T p) =
            fp (triePathStr T (st.repNode.getD (st.parent.getD v 0) 0)) := (List.cons.inj hv_cons).2
        have hpar_lt_v := (hpar_v v hv1 hv).1
        have hrep_par := hrep_v (st.parent.getD v 0) (by omega)
        have hpar_eq : st.parent.getD v 0 = fpP := by
          have h :=
            (hfp_iff p hp_le_k (st.repNode.getD (st.parent.getD v 0) 0) hrep_par.1).mpr hfp_par
          rw [hrep_par.2.1] at h; exact h.symm
        exact ⟨hv1, hv, hpar_eq, ha_v.symm⟩
      · rintro ⟨hv1, hvlt, hpar_eq, ha_eq'⟩
        rw [hfp_cons v hv1 hvlt, ha_eq', hpar_eq, ← hfpP_eq, hfp_u_eq]
    -- Unfold one step of `buildRawFPAux` before splitting on `found`
    have hstep_match : buildRawFPAux T (k + 1) =
        match found with
        | some v =>
          { st with
            repNode := st.repNode.set v u
            fpNodeOf := st.fpNodeOf.set u v
            zNodes := st.zNodes.set u zU
            steps := st.steps + stPop + rem.length + stLk + 2 }
        | none =>
          let v := st.numNodes
          { numNodes := v + 1
            parent := st.parent ++ [fpP]
            depth := st.depth ++ [T.depth.getD u 0]
            edgeLabel := st.edgeLabel ++ [a]
            repNode := st.repNode ++ [u]
            children := (st.children.set fpP ((a, v) :: st.children.getD fpP [])) ++ [[]]
            fpNodeOf := st.fpNodeOf.set u v
            zNodes := st.zNodes.set u zU
            steps := st.steps + stPop + rem.length + stLk + 2 } := by
      have hp_res' : popTrieZerosLE T (T.labelD (k + 1))
          ((buildRawFPAux T k).zNodes.getD (T.parent.getD (k + 1) 0) []) = (a, rem, stPop) := hp_res
      have hlk_res' : lookupFPChild a ((buildRawFPAux T k).children.getD
          ((buildRawFPAux T k).fpNodeOf.getD (T.parent.getD (k + 1) 0) 0) []) = (found, stLk) :=
        hlk_res
      unfold buildRawFPAux
      dsimp only
      simp only [show k + 1 < T.numNodes from huN, ↓reduceIte, hp_res', hlk_res']
      cases found <;> rfl
    -- Split on `found`
    cases found with
    | some v =>
      have hv_ch : (a, v) ∈ st.children.getD fpP [] := hlk_some v rfl
      obtain ⟨hv1, hv_lt, hv_par, hv_el⟩ := (hch_v fpP hfpP_lt a v).mp hv_ch
      have hfp_v_u : fp (triePathStr T (st.repNode.getD v 0)) = fp (triePathStr T u) :=
        (hmatch_iff v hv_lt).mpr hv_ch
      have hv_dep : st.depth.getD v 0 = T.depth.getD u 0 := by
        have h1 := (hpar_v v hv1 hv_lt).2.1
        rw [hv_par, (hrep_v fpP hfpP_lt).2.2] at h1
        have h2 : T.depth.getD (st.repNode.getD fpP 0) 0 = T.depth.getD p 0 := by
          have := congrArg List.length hfpP_eq
          simp only [length_fp, length_triePathStr] at this; exact this.symm
        change T.depth.getD u 0 = T.depth.getD p 0 + 1 at hpd_u
        omega
      have hv_ne0 : v ≠ 0 := by omega
      have hu_ne0 : u ≠ 0 := by omega
      rw [hstep_match]; dsimp only [RawFPInv]
      have hrep_get : ∀ w, (st.repNode.set v u).getD w 0 =
          if w = v then u else st.repNode.getD w 0 := fun w => by
        by_cases hw : w = v
        · rw [hw]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : v < st.repNode.length), Option.getD_some]
        · simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hw)]
      have hfp_get : ∀ x, (st.fpNodeOf.set u v).getD x 0 =
          if x = u then v else st.fpNodeOf.getD x 0 := fun x => by
        by_cases hx : x = u
        · rw [hx]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : u < st.fpNodeOf.length), Option.getD_some]
        · simp only [hx, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hx)]
      have hzn_get : ∀ x, (st.zNodes.set u zU).getD x [] =
          if x = u then zU else st.zNodes.getD x [] := fun x => by
        by_cases hx : x = u
        · rw [hx]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : u < st.zNodes.length), Option.getD_some]
        · simp only [hx, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hx)]
      refine ⟨hN1, by omega, hpar_l, hdep_l, hel_l, by simp [hrep_l], hch_l,
        by simp [hfp_l], by simp [hzn_l], hdep0,
        by rw [hrep_get 0]; simp only [Ne.symm hv_ne0, ↓reduceIte]; exact hrep0,
        by rw [hfp_get 0]; simp only [Ne.symm hu_ne0, ↓reduceIte]; exact hfp0, hpar_v,
        fun w hw => ?_, hch_v, hch_len, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ => ?_,
        fun w hw1 hw => ?_, ?_⟩
      · rw [hrep_get w]
        by_cases hwv : w = v
        · rw [hwv]; simp only [↓reduceIte, hfp_get u]; exact ⟨le_refl u, trivial, hv_dep⟩
        · simp only [hwv, ↓reduceIte]
          obtain ⟨hr1, hr2, hr3⟩ := hrep_v w hw
          have hne_u : st.repNode.getD w 0 ≠ u := by omega
          rw [hfp_get _]; simp only [hne_u, ↓reduceIte]
          exact ⟨by omega, hr2, hr3⟩
      · rw [hfp_get x, hzn_get x]
        rcases Nat.lt_or_eq_of_le hx with hlt | rfl
        · have hne : x ≠ u := by omega
          simp only [hne, ↓reduceIte]
          obtain ⟨hf1, hf2, hf3, hz1, hz2⟩ := hu_inv x (by omega)
          rw [hrep_get _]
          by_cases hxv : st.fpNodeOf.getD x 0 = v
          · simp only [hxv, ↓reduceIte]
            exact ⟨hv_lt, hf2.trans (by rw [hxv, hfp_v_u]), by omega, hz1, hz2⟩
          · simp only [hxv, ↓reduceIte]; exact ⟨hf1, hf2, hf3, hz1, hz2⟩
        · simp only [↓reduceIte, hrep_get v]
          exact ⟨hv_lt, trivial, le_refl u, hzU_fst, hzU_val⟩
      · rw [hfp_get x₁, hfp_get x₂]
        have hv_fp : st.fpNodeOf.getD (st.repNode.getD v 0) 0 = v := (hrep_v v hv_lt).2.1
        rcases Nat.lt_or_eq_of_le hx₁ with h1 | rfl <;>
          rcases Nat.lt_or_eq_of_le hx₂ with h2 | rfl
        · have hne1 : x₁ ≠ u := by omega
          have hne2 : x₂ ≠ u := by omega
          simp only [hne1, hne2, ↓reduceIte]
          exact hfp_iff x₁ (by omega) x₂ (by omega)
        · have hne1 : x₁ ≠ u := by omega
          simp only [hne1, ↓reduceIte]
          rw [← hfp_v_u]
          simpa only [hv_fp] using hfp_iff x₁ (by omega) (st.repNode.getD v 0) (hrep_v v hv_lt).1
        · have hne2 : x₂ ≠ u := by omega
          simp only [hne2, ↓reduceIte]
          rw [← hfp_v_u]
          simpa only [hv_fp, eq_comm] using
            hfp_iff (st.repNode.getD v 0) (hrep_v v hv_lt).1 x₂ (by omega)
        · simp
      · rw [hrep_get w, hrep_get (st.parent.getD w 0)]
        have hpar_w_lt := (hpar_v w hw1 hw).1
        by_cases hwv : w = v
        · rw [hwv] at hpar_w_lt ⊢
          have hpne : fpP ≠ v := by omega
          simp only [↓reduceIte, hv_el, hv_par, hpne, ← hfpP_eq, hfp_u_eq]
        · simp only [hwv, ↓reduceIte]
          by_cases hpwv : st.parent.getD w 0 = v
          · simp only [hpwv, ↓reduceIte]
            rw [← hfp_v_u, ← hpwv]; exact hfp_cons w hw1 hw
          · simp only [hpwv, ↓reduceIte]; exact hfp_cons w hw1 hw
      · rw [Nat.succ_mul]; omega
    | none =>
      set v := st.numNodes
      have hv_ne0 : v ≠ 0 := by omega
      have hu_ne0 : u ≠ 0 := by omega
      have hnone_fp : ∀ w < st.numNodes,
          fp (triePathStr T (st.repNode.getD w 0)) ≠ fp (triePathStr T u) := fun w hw heq =>
        hlk_none rfl w ((hmatch_iff w hw).mp heq)
      rw [hstep_match]; dsimp only [RawFPInv]
      have hget_app : ∀ (l : List ℕ) (val w : ℕ), l.length = v →
          (l ++ [val]).getD w 0 = if w = v then val else l.getD w 0 := fun l val w hl => by
        by_cases hw : w = v
        · rw [hw, ← hl]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        · simp only [hw, ↓reduceIte]
          by_cases hlt : w < v
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have hfp_get : ∀ x, (st.fpNodeOf.set u v).getD x 0 =
          if x = u then v else st.fpNodeOf.getD x 0 := fun x => by
        by_cases hx : x = u
        · rw [hx]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : u < st.fpNodeOf.length), Option.getD_some]
        · simp only [hx, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hx)]
      have hzn_get : ∀ x, (st.zNodes.set u zU).getD x [] =
          if x = u then zU else st.zNodes.getD x [] := fun x => by
        by_cases hx : x = u
        · rw [hx]; simp only [↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : u < st.zNodes.length), Option.getD_some]
        · simp only [hx, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hx)]
      have hch_get : ∀ w < v + 1,
          ((st.children.set fpP ((a, v) :: st.children.getD fpP [])) ++ [[]]).getD w [] =
            if w = v then []
            else if w = fpP then (a, v) :: st.children.getD fpP []
            else st.children.getD w [] := fun w hw => by
        by_cases hwv : w = v
        · have hset_l : (st.children.set fpP ((a, v) :: st.children.getD fpP [])).length = v := by
            rw [List.length_set, hch_l]
          rw [hwv]; simp only [↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hset_l,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        · simp only [hwv, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hch_l]; omega)]
          by_cases hwp : w = fpP
          · rw [hwp]; simp only [↓reduceIte,
              List.getElem?_set_self (by omega : fpP < st.children.length), Option.getD_some]
          · simp only [hwp, ↓reduceIte, List.getElem?_set_ne (Ne.symm hwp),
              ← List.getD_eq_getElem?_getD]
      have hchP_nd : (((a, v) :: st.children.getD fpP []).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hch_len fpP hfpP_lt⟩
        rw [List.mem_map] at hm; obtain ⟨⟨a', c'⟩, hm', heq⟩ := hm
        dsimp only at heq; subst heq; exact hlk_none rfl c' hm'
      have hdep_u_eq : T.depth.getD u 0 = st.depth.getD fpP 0 + 1 := by
        rw [(hrep_v fpP hfpP_lt).2.2]
        have hlen_fp : T.depth.getD (st.repNode.getD fpP 0) 0 = T.depth.getD p 0 := by
          have := congrArg List.length hfpP_eq
          simp only [length_fp, length_triePathStr] at this; exact this.symm
        change T.depth.getD u 0 = T.depth.getD p 0 + 1 at hpd_u
        omega
      refine ⟨by omega, by omega, by simp [hpar_l], by simp [hdep_l], by simp [hel_l],
        by simp [hrep_l], by simp [hch_l], by simp [hfp_l], by simp [hzn_l],
        by rw [hget_app st.depth _ 0 hdep_l]; simp only [Ne.symm hv_ne0, ↓reduceIte]; exact hdep0,
        by rw [hget_app st.repNode _ 0 hrep_l]; simp only [Ne.symm hv_ne0, ↓reduceIte]; exact hrep0,
        by rw [hfp_get 0]; simp only [Ne.symm hu_ne0, ↓reduceIte]; exact hfp0,
        fun w hw1 hw => ?_, fun w hw => ?_, fun w hw lbl c => ?_, fun w hw => ?_,
        fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ => ?_, fun w hw1 hw => ?_, ?_⟩
      · rw [hget_app st.parent _ w hpar_l, hget_app st.depth _ w hdep_l,
          hget_app st.edgeLabel _ w hel_l]
        by_cases hwv : w = v
        · rw [hwv]
          simp only [↓reduceIte, hget_app st.depth _ fpP hdep_l, show fpP ≠ v by omega]
          exact ⟨hfpP_lt, hdep_u_eq, ha_le⟩
        · simp only [hwv, ↓reduceIte]
          obtain ⟨hp1, hp2, hp3⟩ := hpar_v w hw1 (by omega)
          rw [hget_app st.depth _ (st.parent.getD w 0) hdep_l]
          simp only [show st.parent.getD w 0 ≠ v by omega, ↓reduceIte]
          exact ⟨hp1, hp2, hp3⟩
      · rw [hget_app st.repNode _ w hrep_l, hget_app st.depth _ w hdep_l]
        by_cases hwv : w = v
        · rw [hwv]; simp only [↓reduceIte, hfp_get u]; exact ⟨le_refl u, trivial, trivial⟩
        · simp only [hwv, ↓reduceIte]
          obtain ⟨hr1, hr2, hr3⟩ := hrep_v w (by omega)
          rw [hfp_get _]; simp only [show st.repNode.getD w 0 ≠ u by omega, ↓reduceIte]
          exact ⟨by omega, hr2, hr3⟩
      · rw [hch_get w hw]
        by_cases hwv : w = v
        · rw [hwv]; simp only [↓reduceIte, List.not_mem_nil, false_iff, not_and]
          intro hc1 hcN hpar_c
          rw [hget_app st.parent _ c hpar_l] at hpar_c
          by_cases hcv : c = v
          · simp only [hcv, ↓reduceIte] at hpar_c; omega
          · simp only [hcv, ↓reduceIte] at hpar_c
            have := (hpar_v c hc1 (by omega)).1; omega
        · simp only [hwv, ↓reduceIte]
          by_cases hwp : w = fpP
          · rw [hwp]
            simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, hch_v fpP hfpP_lt lbl c]
            constructor
            · rintro (⟨rfl, rfl⟩ | ⟨hc1, hcN, hpc, helc⟩)
              · rw [hget_app st.parent _ v hpar_l, hget_app st.edgeLabel _ v hel_l]
                simp only [↓reduceIte]
                exact ⟨by omega, by omega, trivial, trivial⟩
              · rw [hget_app st.parent _ c hpar_l, hget_app st.edgeLabel _ c hel_l]
                simp only [show c ≠ v by omega, ↓reduceIte]
                exact ⟨hc1, by omega, hpc, helc⟩
            · rintro ⟨hc1, hcN, hpc, helc⟩
              rw [hget_app st.parent _ c hpar_l] at hpc
              rw [hget_app st.edgeLabel _ c hel_l] at helc
              by_cases hcv : c = v
              · simp only [hcv, ↓reduceIte] at helc; exact Or.inl ⟨helc.symm, hcv⟩
              · simp only [hcv, ↓reduceIte] at hpc helc
                exact Or.inr ⟨hc1, by omega, hpc, helc⟩
          · simp only [hwp, ↓reduceIte, hch_v w (by omega) lbl c]
            constructor
            · rintro ⟨hc1, hcN, hpc, helc⟩
              rw [hget_app st.parent _ c hpar_l, hget_app st.edgeLabel _ c hel_l]
              simp only [show c ≠ v by omega, ↓reduceIte]
              exact ⟨hc1, by omega, hpc, helc⟩
            · rintro ⟨hc1, hcN, hpc, helc⟩
              rw [hget_app st.parent _ c hpar_l] at hpc
              rw [hget_app st.edgeLabel _ c hel_l] at helc
              by_cases hcv : c = v
              · simp only [hcv, ↓reduceIte] at hpc; exact absurd hpc.symm hwp
              · simp only [hcv, ↓reduceIte] at hpc helc
                exact ⟨hc1, by omega, hpc, helc⟩
      · rw [hch_get w hw]
        by_cases hwv : w = v
        · simp [hwv]
        · simp only [hwv, ↓reduceIte]
          by_cases hwp : w = fpP
          · simp only [hwp, ↓reduceIte]; exact hchP_nd
          · simp only [hwp, ↓reduceIte]; exact hch_len w (by omega)
      · rw [hfp_get x, hzn_get x]
        rcases Nat.lt_or_eq_of_le hx with hlt | rfl
        · have hne : x ≠ u := by omega
          simp only [hne, ↓reduceIte]
          obtain ⟨hf1, hf2, hf3, hz1, hz2⟩ := hu_inv x (by omega)
          rw [hget_app st.repNode _ _ hrep_l]
          simp only [show st.fpNodeOf.getD x 0 ≠ v by omega, ↓reduceIte]
          exact ⟨by omega, hf2, hf3, hz1, hz2⟩
        · simp only [↓reduceIte, hget_app st.repNode _ v hrep_l]
          exact ⟨by omega, trivial, le_refl u, hzU_fst, hzU_val⟩
      · rw [hfp_get x₁, hfp_get x₂]
        rcases Nat.lt_or_eq_of_le hx₁ with h1 | rfl <;>
          rcases Nat.lt_or_eq_of_le hx₂ with h2 | rfl
        · have hne1 : x₁ ≠ u := by omega
          have hne2 : x₂ ≠ u := by omega
          simp only [hne1, hne2, ↓reduceIte]
          exact hfp_iff x₁ (by omega) x₂ (by omega)
        · have hne1 : x₁ ≠ u := by omega
          simp only [hne1, ↓reduceIte]
          obtain ⟨hf1, hf2, _, _, _⟩ := hu_inv x₁ (by omega)
          exact ⟨fun h => absurd h (by omega), fun h => absurd (hf2.symm.trans h) (hnone_fp _ hf1)⟩
        · have hne2 : x₂ ≠ u := by omega
          simp only [hne2, ↓reduceIte]
          obtain ⟨hf1, hf2, _, _, _⟩ := hu_inv x₂ (by omega)
          exact ⟨fun h => absurd h (by omega),
            fun h => absurd (hf2.symm.trans h.symm) (hnone_fp _ hf1)⟩
        · simp
      · rw [hget_app st.repNode _ w hrep_l, hget_app st.edgeLabel _ w hel_l,
          hget_app st.parent _ w hpar_l]
        by_cases hwv : w = v
        · rw [hwv]
          simp only [↓reduceIte, hget_app st.repNode _ fpP hrep_l, show fpP ≠ v by omega,
            ← hfpP_eq, hfp_u_eq]
        · simp only [hwv, ↓reduceIte]
          have hpar_lt := (hpar_v w hw1 (by omega)).1
          rw [hget_app st.repNode _ (st.parent.getD w 0) hrep_l]
          simp only [show st.parent.getD w 0 ≠ v by omega, ↓reduceIte]
          exact hfp_cons w hw1 (by omega)
      · rw [Nat.succ_mul]; omega

/-- Build inverse permutation `newOfOld` of length `N'` from bijection `oldOfNew` (`0 .. N'-1`). -/
def invertPermAux (oldOfNew : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := invertPermAux oldOfNew k acc
    acc'.set (oldOfNew.getD k 0) k

private theorem invertPermAux_spec (oldOfNew : List ℕ) (N' : ℕ)
    (hlen : oldOfNew.length = N') (hnd : oldOfNew.Nodup)
    (hlt : ∀ j < N', oldOfNew.getD j 0 < N') :
    ∀ k ≤ N',
      (invertPermAux oldOfNew k (List.replicate N' 0)).length = N' ∧
      ∀ j < k, (invertPermAux oldOfNew k (List.replicate N' 0)).getD (oldOfNew.getD j 0) 0 = j
  | 0, _ => ⟨List.length_replicate, fun _ hj => by omega⟩
  | k + 1, hk => by
    obtain ⟨hl, hg⟩ := invertPermAux_spec oldOfNew N' hlen hnd hlt k (by omega)
    set acc' := invertPermAux oldOfNew k (List.replicate N' 0)
    refine ⟨by simp [invertPermAux, acc', hl], fun j hj => ?_⟩
    simp only [invertPermAux]
    change (acc'.set (oldOfNew.getD k 0) k).getD (oldOfNew.getD j 0) 0 = j
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
    · have hne : oldOfNew.getD k 0 ≠ oldOfNew.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        intro heq
        have hfin : (⟨k, by omega⟩ : Fin oldOfNew.length) = ⟨j, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) heq
        have hval := congrArg Fin.val hfin; dsimp only at hval; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
      exact hg j hjk
    · rw [hjeq, List.getD_eq_getElem?_getD,
        List.getElem?_set_self (by have := hlt k (by omega); omega), Option.getD_some]

/-- Result of constructing the FP-trie `T_FP` (`main.tex:868-898`). -/
structure FPTrieData where
  /-- Number of FP-nodes `N'` (`1 ≤ N' ≤ N`, root is `0`). -/
  numFPNodes : ℕ
  /-- Parent array of `T_FP` (length `N'`, ordered by increasing `repNode`). -/
  fpParent : List ℕ
  /-- Depth array of `T_FP` (length `N'`). -/
  fpDepth : List ℕ
  /-- Incoming `fp`-label array of `T_FP` (length `N'`, entries `≤ σ_T`). -/
  fpEdgeLabel : List ℕ
  /-- Sorted outgoing edges of `T_FP` (`sortTreeEdges`). -/
  fpEdges : List TreeEdge
  /-- Slice start array of `T_FP` (length `N' + 1`). -/
  fpEdgeStart : List ℕ
  /-- Map from original `T`-node `u < N` to its FP-node ID `v < N'` (length `N`). -/
  fpNodeOf : List ℕ
  /-- Representative `T`-node `repNode[v] = max C_v` (= min paper ID, strictly increasing in `v`).
  -/
  repNode : List ℕ
  /-- All `N` nodes of `T` grouped by `fpNodeOf` (length `N`). -/
  eqClassNodes : List ℕ
  /-- Slice start array for equivalence classes `C_v` (length `N' + 1`). -/
  eqClassStart : List ℕ
  /-- Total elementary build steps (`O(N(σ_T + 1))`). -/
  buildSteps : ℕ
  /-- Working space used during construction (`O(N(σ_T + 1))`). -/
  workSpace : ℕ
  /-- Final stored index space of `FPTrieData` (`O(N)`). -/
  space : ℕ

/-- Build the canonical FP-trie `T_FP` of `T` in `O(N(σ_T + 1))` time and working space,
with final stored size `O(N)`. -/
def buildFpTrie (T : RevTrie α) : FPTrieData :=
  let N := T.numNodes
  let sig := trieAlphabetSize T
  let raw := buildRawFPAux T (N - 1)
  let N' := raw.numNodes
  let (oldOfNew, _, stSort) :=
    countingSortPass (fun v => raw.repNode.getD v 0) (List.range N') 0 N
  let newOfOld := invertPermAux oldOfNew N' (List.replicate N' 0)
  let fpParent := (List.range N').map fun v =>
    if v = 0 then 0 else newOfOld.getD (raw.parent.getD (oldOfNew.getD v 0) 0) 0
  let fpDepth := (List.range N').map fun v => raw.depth.getD (oldOfNew.getD v 0) 0
  let fpEdgeLabel := (List.range N').map fun v => raw.edgeLabel.getD (oldOfNew.getD v 0) 0
  let repNode := (List.range N').map fun v => raw.repNode.getD (oldOfNew.getD v 0) 0
  let fpNodeOf := (List.range N).map fun u => newOfOld.getD (raw.fpNodeOf.getD u 0) 0
  let sortedE := sortTreeEdges fpParent fpEdgeLabel N' (sig + 1)
  let (eqNodes, eqStart, stEq) :=
    countingSortPass (fun u => fpNodeOf.getD u 0) (List.range N) 0 N'
  let sp := fpParent.length + fpDepth.length + fpEdgeLabel.length + sortedE.edges.length +
    sortedE.edgeStart.length + fpNodeOf.length + repNode.length +
    eqNodes.length + eqStart.length
  { numFPNodes := N'
    fpParent := fpParent
    fpDepth := fpDepth
    fpEdgeLabel := fpEdgeLabel
    fpEdges := sortedE.edges
    fpEdgeStart := sortedE.edgeStart
    fpNodeOf := fpNodeOf
    repNode := repNode
    eqClassNodes := eqNodes
    eqClassStart := eqStart
    buildSteps := raw.steps + stSort + 6 * N' + N + sortedE.steps + stEq
    workSpace := sp + N * (sig + 1)
    space := sp }

/-- Complete specification of `FPTrieData` for a reversed trie `T`. -/
@[expose] def FPTrieSpec (T : RevTrie α) (fpT : FPTrieData) : Prop :=
  1 ≤ fpT.numFPNodes ∧ fpT.numFPNodes ≤ T.numNodes ∧
  ValidRootedTreeSlices fpT.fpParent fpT.fpDepth fpT.fpEdges fpT.fpEdgeStart fpT.numFPNodes ∧
  fpT.fpParent.length = fpT.numFPNodes ∧
  fpT.fpDepth.length = fpT.numFPNodes ∧
  fpT.fpEdgeLabel.length = fpT.numFPNodes ∧
  fpT.fpNodeOf.length = T.numNodes ∧
  fpT.repNode.length = fpT.numFPNodes ∧
  fpT.eqClassNodes.length = T.numNodes ∧
  fpT.eqClassStart.length = fpT.numFPNodes + 1 ∧
  fpT.repNode.getD 0 0 = 0 ∧
  fpT.fpNodeOf.getD 0 0 = 0 ∧
  (∀ v < fpT.numFPNodes, fpT.repNode.getD v 0 < T.numNodes ∧
    fpT.fpNodeOf.getD (fpT.repNode.getD v 0) 0 = v ∧
    fpT.fpDepth.getD v 0 = T.depth.getD (fpT.repNode.getD v 0) 0) ∧
  (∀ v₁ v₂, v₁ < v₂ → v₂ < fpT.numFPNodes → fpT.repNode.getD v₁ 0 < fpT.repNode.getD v₂ 0) ∧
  (∀ v, 1 ≤ v → v < fpT.numFPNodes →
    fpT.fpParent.getD v 0 < v ∧
    fpT.fpEdgeLabel.getD v 0 ≤ trieAlphabetSize T ∧
    fp (triePathStr T (fpT.repNode.getD v 0)) =
      fpT.fpEdgeLabel.getD v 0 ::
        fp (triePathStr T (fpT.repNode.getD (fpT.fpParent.getD v 0) 0))) ∧
  (∀ u < T.numNodes, fpT.fpNodeOf.getD u 0 < fpT.numFPNodes ∧
    fp (triePathStr T u) = fp (triePathStr T (fpT.repNode.getD (fpT.fpNodeOf.getD u 0) 0)) ∧
    u ≤ fpT.repNode.getD (fpT.fpNodeOf.getD u 0) 0) ∧
  (∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
    fpT.fpNodeOf.getD u₁ 0 = fpT.fpNodeOf.getD u₂ 0 ↔
      fp (triePathStr T u₁) = fp (triePathStr T u₂)) ∧
  fpT.eqClassNodes.Nodup ∧
  (∀ v < fpT.numFPNodes,
    fpT.eqClassStart.getD v 0 < fpT.eqClassStart.getD (v + 1) 0 ∧
    fpT.eqClassStart.getD (v + 1) 0 ≤ T.numNodes ∧
    ∀ u, u ∈ (fpT.eqClassNodes.drop (fpT.eqClassStart.getD v 0)).take
        (fpT.eqClassStart.getD (v + 1) 0 - fpT.eqClassStart.getD v 0) ↔
      u < T.numNodes ∧ fpT.fpNodeOf.getD u 0 = v) ∧
  fpT.space ≤ 9 * T.numNodes + 2 ∧
  fpT.workSpace ≤ T.numNodes * (trieAlphabetSize T + 10) + 2 ∧
  fpT.buildSteps ≤ T.numNodes * (3 * trieAlphabetSize T + 29) + 8

/-- Helper for `buildFpTrie_spec`: extract the equivalence-class slice characterization from
`countingSortPass` on `List.range N` keyed by `fpNodeOf`. -/
private theorem eqClass_slice_of_countingSort (fpNodeOf repNode eqNodes eqStart : List ℕ)
    (N N' : ℕ)
    (heq_l : eqNodes.length = N)
    (hes_val : ∀ b ≤ N', eqStart.getD b 0 =
      Nat.count (fun j => fpNodeOf.getD ((List.range N).getD j 0) 0 < b) (List.range N).length)
    (heq_scat : ∀ j < (List.range N).length,
      eqNodes.getD (CountingSort.position
        (fun k => fpNodeOf.getD ((List.range N).getD k 0) 0) (List.range N).length j) 0 =
        (List.range N).getD j 0)
    (heq_perm : eqNodes.Perm (List.range N))
    (hrep : ∀ v < N', repNode.getD v 0 < N ∧ fpNodeOf.getD (repNode.getD v 0) 0 = v) :
    eqNodes.Nodup ∧
    ∀ v < N',
      eqStart.getD v 0 < eqStart.getD (v + 1) 0 ∧
      eqStart.getD (v + 1) 0 ≤ N ∧
      ∀ u, u ∈ (eqNodes.drop (eqStart.getD v 0)).take
          (eqStart.getD (v + 1) 0 - eqStart.getD v 0) ↔
        u < N ∧ fpNodeOf.getD u 0 = v := by
  have heq_nd : eqNodes.Nodup := heq_perm.nodup_iff.mpr List.nodup_range
  set fkey : ℕ → ℕ := fun k => fpNodeOf.getD ((List.range N).getD k 0) 0
  have hfkey_eq : ∀ u < N, fkey u = fpNodeOf.getD u 0 := fun u hu => by
    have hru : (List.range N).getD u 0 = u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hu]), Option.getD_some,
        List.getElem_range]
    simp only [fkey, hru]
  refine ⟨heq_nd, fun v hv => ?_⟩
  have hs_v : eqStart.getD v 0 = Nat.count (fun j => fkey j < v) N := by
    simpa [fkey, List.length_range] using hes_val v (by omega)
  have hs_v1 : eqStart.getD (v + 1) 0 = Nat.count (fun j => fkey j < v + 1) N := by
    simpa [fkey, List.length_range] using hes_val (v + 1) (by omega)
  have hle_N : eqStart.getD (v + 1) 0 ≤ N := by rw [hs_v1]; exact Nat.count_le _
  obtain ⟨hrep_lt, hrep_fp⟩ := hrep v hv
  have hlt_start : eqStart.getD v 0 < eqStart.getD (v + 1) 0 := by
    have hsucc := CountingSort.count_lt_succ fkey N v
    have hpos : 0 < Nat.count (fun j => fkey j = v) N := by
      rw [Nat.count_eq_card_filter_range]
      refine Finset.card_pos.mpr ⟨repNode.getD v 0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr hrep_lt
      · rw [hfkey_eq _ hrep_lt]; exact hrep_fp
    omega
  refine ⟨hlt_start, hle_N, fun u => ?_⟩
  constructor
  · intro hm
    obtain ⟨j, hj, hgj⟩ := List.mem_take_iff_getElem.mp hm
    rw [List.getElem_drop] at hgj
    have hpos_lt : eqStart.getD v 0 + j < N := by omega
    have huN : u < N := List.mem_range.mp (heq_perm.mem_iff.mp (hgj ▸ List.getElem_mem (by omega)))
    have hsc := heq_scat u (by simp [huN])
    have hposU_lt : CountingSort.position fkey N u < N := CountingSort.position_lt fkey huN
    have hget_posU : eqNodes[CountingSort.position fkey N u]'(by omega) = u := by
      have h1 : eqNodes.getD (CountingSort.position fkey N u) 0 = u := by
        simpa [fkey, List.length_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [huN] : u < (List.range N).length)] using hsc
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    have hfin : (⟨CountingSort.position fkey N u, by omega⟩ : Fin eqNodes.length) =
        ⟨eqStart.getD v 0 + j, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp heq_nd) (hget_posU.trans hgj.symm)
    have hpos_eq : CountingSort.position fkey N u = eqStart.getD v 0 + j := congrArg Fin.val hfin
    refine ⟨huN, ?_⟩
    rw [← hfkey_eq u huN]
    exact (CountingSort.position_mem_iff fkey huN v).mp
      ⟨by rw [← hs_v]; omega, by rw [← hs_v1]; omega⟩
  · rintro ⟨huN, hfp_u⟩
    have hsc := heq_scat u (by simp [huN])
    set posU := CountingSort.position fkey N u
    have hbounds := (CountingSort.position_mem_iff fkey huN v).mpr
      (by rw [hfkey_eq u huN]; exact hfp_u)
    have hge_s : eqStart.getD v 0 ≤ posU := by rw [hs_v]; exact hbounds.1
    have hlt_e : posU < eqStart.getD (v + 1) 0 := by rw [hs_v1]; exact hbounds.2
    refine List.mem_take_iff_getElem.mpr ⟨posU - eqStart.getD v 0,
      by rw [List.length_drop, heq_l]; omega, ?_⟩
    have hidx : eqStart.getD v 0 + (posU - eqStart.getD v 0) = posU := by omega
    rw [List.getElem_drop]
    have h1 : eqNodes.getD posU 0 = u := by
      simpa [posU, fkey, List.length_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [huN] : u < (List.range N).length)] using hsc
    have h2 : eqNodes[posU]'(by omega) = u := by
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    convert h2 using 2

private theorem fpTrie_bounds (N N' sig rawSt stSort seSt stEq l1 l2 l3 edLen esLen l6 l7 l8 l9 : ℕ)
    (hN1 : 1 ≤ N) (hN'N : N' ≤ N) (hsig : sig ≤ N - 1)
    (h1 : l1 = N') (h2 : l2 = N') (h3 : l3 = N') (hed : edLen = N' - 1) (hes : esLen = N' + 1)
    (h6 : l6 = N) (h7 : l7 = N') (h8 : l8 = N) (h9 : l9 = N' + 1)
    (hraw : rawSt ≤ (N - 1) * (3 * sig + 5) + 1)
    (hsort : stSort = 2 * N' + 2 * N + 1)
    (hse : seSt ≤ 7 * N' + 2 * (sig + 1) + 2)
    (heq : stEq = 2 * N + 2 * N' + 1) :
    let sp := l1 + l2 + l3 + edLen + esLen + l6 + l7 + l8 + l9
    sp ≤ 9 * N + 2 ∧
    sp + N * (sig + 1) ≤ N * (sig + 10) + 2 ∧
    rawSt + stSort + 6 * N' + N + seSt + stEq ≤ N * (3 * sig + 29) + 8 := by
  have hmul : N * (sig + 10) = N * (sig + 1) + 9 * N := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have hmul1 : (N - 1) * (3 * sig + 5) ≤ N * (3 * sig + 5) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hmul2 : N * (3 * sig + 29) = N * (3 * sig + 5) + 24 * N := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  exact ⟨by omega, by omega, by omega⟩

/-- Helper specification for `buildFpTrie` parameterized by a free `raw : RawFPState` so `whnf`
never unfolds `buildRawFPAux`. -/
private theorem buildFpTrie_of_raw_spec (T : RevTrie α) (raw : RawFPState)
    (hraw : RawFPInv T (T.numNodes - 1) raw) :
    let N := T.numNodes
    let sig := trieAlphabetSize T
    let N' := raw.numNodes
    let (oldOfNew, _, stSort) :=
      countingSortPass (fun v => raw.repNode.getD v 0) (List.range N') 0 N
    let newOfOld := invertPermAux oldOfNew N' (List.replicate N' 0)
    let fpParent := (List.range N').map fun v =>
      if v = 0 then 0 else newOfOld.getD (raw.parent.getD (oldOfNew.getD v 0) 0) 0
    let fpDepth := (List.range N').map fun v => raw.depth.getD (oldOfNew.getD v 0) 0
    let fpEdgeLabel := (List.range N').map fun v => raw.edgeLabel.getD (oldOfNew.getD v 0) 0
    let repNode := (List.range N').map fun v => raw.repNode.getD (oldOfNew.getD v 0) 0
    let fpNodeOf := (List.range N).map fun u => newOfOld.getD (raw.fpNodeOf.getD u 0) 0
    let sortedE := sortTreeEdges fpParent fpEdgeLabel N' (sig + 1)
    let (eqNodes, eqStart, stEq) :=
      countingSortPass (fun u => fpNodeOf.getD u 0) (List.range N) 0 N'
    let sp := fpParent.length + fpDepth.length + fpEdgeLabel.length +
      sortedE.edges.length + sortedE.edgeStart.length + fpNodeOf.length +
      repNode.length + eqNodes.length + eqStart.length
    FPTrieSpec T
      { numFPNodes := N'
        fpParent := fpParent
        fpDepth := fpDepth
        fpEdgeLabel := fpEdgeLabel
        fpEdges := sortedE.edges
        fpEdgeStart := sortedE.edgeStart
        fpNodeOf := fpNodeOf
        repNode := repNode
        eqClassNodes := eqNodes
        eqClassStart := eqStart
        buildSteps := raw.steps + stSort + 6 * N' + N + sortedE.steps + stEq
        workSpace := sp + N * (sig + 1)
        space := sp } := by
  have hN1 : 1 ≤ T.numNodes := T.validTree.1
  have hsig_le : trieAlphabetSize T ≤ T.numNodes - 1 := trieAlphabetSize_le T
  obtain ⟨hN'1, hN'N, hpar_l, hdep_l, hel_l, hrep_l, hch_l, hfp_l, hzn_l, hdep0, hrep0, hfp0,
    hpar_v, hrep_v, _, _, hu_inv, hfp_iff, hfp_cons, hraw_st⟩ := hraw
  have hN'_le_N : raw.numNodes ≤ T.numNodes := by omega
  have hkey_lt : ∀ j < (List.range raw.numNodes).length,
      raw.repNode.getD ((List.range raw.numNodes).getD j 0) 0 < T.numNodes := by
    intro j hj
    rw [List.length_range] at hj
    have hg : (List.range raw.numNodes).getD j 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_range]
    rw [hg]; have := (hrep_v j hj).1; omega
  have hcs1 := countingSortPass_spec (fun v => raw.repNode.getD v 0)
    (List.range raw.numNodes) 0 T.numNodes hkey_lt
  dsimp only
  rcases hcs1_eq : countingSortPass (fun v => raw.repNode.getD v 0)
    (List.range raw.numNodes) 0 T.numNodes with ⟨oldOfNew, _, stSort⟩
  rw [hcs1_eq] at hcs1; dsimp only at hcs1 ⊢
  obtain ⟨hoon_l, _, _, _, hoon_perm, hoon_mono, hstSort_le⟩ := hcs1
  rw [List.length_range] at hoon_l hstSort_le
  have hoon_nd : oldOfNew.Nodup := hoon_perm.nodup_iff.mpr List.nodup_range
  have hoon_lt : ∀ j < raw.numNodes, oldOfNew.getD j 0 < raw.numNodes := fun j hj => by
    have hm : oldOfNew.getD j 0 ∈ List.range raw.numNodes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hoon_perm.mem_iff.mp (List.getElem_mem (by omega))
    exact List.mem_range.mp hm
  have hrep_inj : ∀ v₁ < raw.numNodes, ∀ v₂ < raw.numNodes,
      raw.repNode.getD v₁ 0 = raw.repNode.getD v₂ 0 → v₁ = v₂ := fun v₁ h1 v₂ h2 heq => by
    have h := congrArg (fun u => raw.fpNodeOf.getD u 0) heq
    rw [(hrep_v v₁ h1).2.1, (hrep_v v₂ h2).2.1] at h; exact h
  have hoon_strict : ∀ i j, i < j → j < raw.numNodes →
      raw.repNode.getD (oldOfNew.getD i 0) 0 < raw.repNode.getD (oldOfNew.getD j 0) 0 := by
    intro i j hij hj
    have hle := hoon_mono i j hij (by rw [List.length_range]; exact hj)
    have hne : oldOfNew.getD i 0 ≠ oldOfNew.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      intro heq
      have hfin : (⟨i, by omega⟩ : Fin oldOfNew.length) = ⟨j, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hoon_nd) heq
      have hval := congrArg Fin.val hfin; dsimp only at hval; omega
    have hrne : raw.repNode.getD (oldOfNew.getD i 0) 0 ≠ raw.repNode.getD (oldOfNew.getD j 0) 0 :=
      fun heq => hne (hrep_inj _ (hoon_lt i (by omega)) _ (hoon_lt j hj) heq)
    omega
  have hoon_0 : oldOfNew.getD 0 0 = 0 := by
    by_contra hne
    have h0_mem : 0 ∈ oldOfNew := hoon_perm.mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h0_mem
    have hj_pos : 0 < j := by
      by_contra h0; have : j = 0 := by omega
      subst this
      have : oldOfNew.getD 0 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hgj]
      exact hne this
    have hlt := hoon_strict 0 j hj_pos (by omega)
    have hgd : oldOfNew.getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hgj]
    rw [hgd, hrep0] at hlt; omega
  set newOfOld := invertPermAux oldOfNew raw.numNodes (List.replicate raw.numNodes 0)
  obtain ⟨hnoo_l, hnoo_inv⟩ :=
    invertPermAux_spec oldOfNew raw.numNodes hoon_l hoon_nd hoon_lt raw.numNodes (le_refl _)
  have hnoo_lt : ∀ w < raw.numNodes,
      newOfOld.getD w 0 < raw.numNodes ∧ oldOfNew.getD (newOfOld.getD w 0) 0 = w := by
    intro w hw
    have hm : w ∈ oldOfNew := hoon_perm.mem_iff.mpr (List.mem_range.mpr hw)
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hm
    have hgd : oldOfNew.getD j 0 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hgj]
    have hinv := hnoo_inv j (by omega)
    rw [hgd] at hinv
    rw [hinv]
    exact ⟨by omega, hgd⟩
  have hnoo_0 : newOfOld.getD 0 0 = 0 := by
    have := hnoo_inv 0 (by omega); rwa [hoon_0] at this
  set fpParent := (List.range raw.numNodes).map fun v =>
    if v = 0 then 0 else newOfOld.getD (raw.parent.getD (oldOfNew.getD v 0) 0) 0
  set fpDepth := (List.range raw.numNodes).map fun v => raw.depth.getD (oldOfNew.getD v 0) 0
  set fpEdgeLabel := (List.range raw.numNodes).map fun v => raw.edgeLabel.getD (oldOfNew.getD v 0) 0
  set repNode := (List.range raw.numNodes).map fun v => raw.repNode.getD (oldOfNew.getD v 0) 0
  set fpNodeOf := (List.range T.numNodes).map fun u => newOfOld.getD (raw.fpNodeOf.getD u 0) 0
  have hlen_fpPar : fpParent.length = raw.numNodes := by simp [fpParent]
  have hlen_fpDep : fpDepth.length = raw.numNodes := by simp [fpDepth]
  have hlen_fpEl : fpEdgeLabel.length = raw.numNodes := by simp [fpEdgeLabel]
  have hlen_rep : repNode.length = raw.numNodes := by simp [repNode]
  have hlen_fpNo : fpNodeOf.length = T.numNodes := by simp [fpNodeOf]
  have hget_par : ∀ v < raw.numNodes, fpParent.getD v 0 =
      if v = 0 then 0 else newOfOld.getD (raw.parent.getD (oldOfNew.getD v 0) 0) 0 := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fpParent, hv]),
      Option.getD_some]; simp [fpParent]
  have hget_dep : ∀ v < raw.numNodes,
      fpDepth.getD v 0 = raw.depth.getD (oldOfNew.getD v 0) 0 := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fpDepth, hv]),
      Option.getD_some]; simp [fpDepth]
  have hget_el : ∀ v < raw.numNodes,
      fpEdgeLabel.getD v 0 = raw.edgeLabel.getD (oldOfNew.getD v 0) 0 := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fpEdgeLabel, hv]),
      Option.getD_some]; simp [fpEdgeLabel]
  have hget_rep : ∀ v < raw.numNodes,
      repNode.getD v 0 = raw.repNode.getD (oldOfNew.getD v 0) 0 := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [repNode, hv]),
      Option.getD_some]; simp [repNode]
  have hget_fp : ∀ u < T.numNodes,
      fpNodeOf.getD u 0 = newOfOld.getD (raw.fpNodeOf.getD u 0) 0 := fun u hu => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fpNodeOf, hu]),
      Option.getD_some]; simp [fpNodeOf]
  have hpar_prop : ∀ v, 1 ≤ v → v < raw.numNodes →
      fpParent.getD v 0 < v ∧
      fpDepth.getD v 0 = fpDepth.getD (fpParent.getD v 0) 0 + 1 ∧
      fpEdgeLabel.getD v 0 < trieAlphabetSize T + 1 := by
    intro v hv1 hv
    set ov := oldOfNew.getD v 0
    have hov_lt : ov < raw.numNodes := hoon_lt v hv
    have hov1 : 1 ≤ ov := by
      by_contra h0; have hov0 : ov = 0 := by omega
      have hlt := hoon_strict 0 v (by omega) hv
      change raw.repNode.getD (oldOfNew.getD 0 0) 0 < raw.repNode.getD ov 0 at hlt
      rw [hov0, hrep0] at hlt; omega
    obtain ⟨hpo_lt, hpo_dep, hpo_el⟩ := hpar_v ov hov1 hov_lt
    set np := newOfOld.getD (raw.parent.getD ov 0) 0
    obtain ⟨hnp_lt, hnp_old⟩ := hnoo_lt (raw.parent.getD ov 0) (Nat.lt_trans hpo_lt hov_lt)
    have hfpP_eq : fpParent.getD v 0 = np := by
      rw [hget_par v hv]; simp only [show v ≠ 0 by omega, ↓reduceIte]; rfl
    have hdep_eq : fpDepth.getD v 0 = fpDepth.getD np 0 + 1 := by
      rw [hget_dep v hv, hget_dep np hnp_lt, hnp_old]; exact hpo_dep
    have hnp_lt_v : np < v := by
      rcases Nat.lt_or_ge np v with hlt | hge
      · exact hlt
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · rw [heq] at hdep_eq; omega
        · have hr_lt := hoon_strict v np hlt hnp_lt
          have hr1 : raw.repNode.getD ov 0 < T.numNodes := by have := (hrep_v ov hov_lt).1; omega
          have hr2 : raw.repNode.getD (oldOfNew.getD np 0) 0 < T.numNodes := by
            have := (hrep_v _ (hoon_lt np hnp_lt)).1; omega
          have hdm := T.bfs_depth_mono _ _ hr_lt hr2
          have hd1 := (hrep_v ov hov_lt).2.2
          have hd2 := (hrep_v (oldOfNew.getD np 0) (hoon_lt np hnp_lt)).2.2
          rw [hnp_old] at hd2 hdm
          rw [← hd1, ← hd2] at hdm
          omega
    refine ⟨by rw [hfpP_eq]; exact hnp_lt_v, by rw [hfpP_eq]; exact hdep_eq, ?_⟩
    rw [hget_el v hv]; change raw.edgeLabel.getD ov 0 < _; omega
  have hfp_cons_v : ∀ v, 1 ≤ v → v < raw.numNodes →
      fp (triePathStr T (repNode.getD v 0)) =
        fpEdgeLabel.getD v 0 :: fp (triePathStr T (repNode.getD (fpParent.getD v 0) 0)) := by
    intro v hv1 hv
    set ov := oldOfNew.getD v 0
    have hov_lt := hoon_lt v hv
    have hov1 : 1 ≤ ov := by
      by_contra h0; have hov0 : ov = 0 := by omega
      have hlt := hoon_strict 0 v (by omega) hv
      change raw.repNode.getD (oldOfNew.getD 0 0) 0 < raw.repNode.getD ov 0 at hlt
      rw [hov0, hrep0] at hlt; omega
    have hpo_lt := (hpar_v ov hov1 hov_lt).1
    obtain ⟨hnp_lt, hnp_old⟩ := hnoo_lt (raw.parent.getD ov 0) (Nat.lt_trans hpo_lt hov_lt)
    rw [hget_rep v hv, hget_el v hv, hget_par v hv]
    simp only [show v ≠ 0 by omega, ↓reduceIte]
    rw [hget_rep _ hnp_lt, hnp_old]
    exact hfp_cons ov hov1 hov_lt
  have hrep_map : ∀ v < raw.numNodes,
      repNode.getD v 0 < T.numNodes ∧ fpNodeOf.getD (repNode.getD v 0) 0 = v := by
    intro v hv
    have hr1 : repNode.getD v 0 < T.numNodes := by
      rw [hget_rep v hv]; have := (hrep_v (oldOfNew.getD v 0) (hoon_lt v hv)).1; omega
    refine ⟨hr1, ?_⟩
    rw [hget_fp _ hr1, hget_rep v hv, (hrep_v _ (hoon_lt v hv)).2.1]
    exact hnoo_inv v hv
  have hrep_full : ∀ v < raw.numNodes,
      repNode.getD v 0 < T.numNodes ∧ fpNodeOf.getD (repNode.getD v 0) 0 = v ∧
      fpDepth.getD v 0 = T.depth.getD (repNode.getD v 0) 0 := fun v hv => by
    obtain ⟨hr1, hr2⟩ := hrep_map v hv
    refine ⟨hr1, hr2, ?_⟩
    rw [hget_dep v hv, hget_rep v hv]
    exact (hrep_v (oldOfNew.getD v 0) (hoon_lt v hv)).2.2
  have hfp_u_full : ∀ u < T.numNodes,
      fpNodeOf.getD u 0 < raw.numNodes ∧
      fp (triePathStr T u) = fp (triePathStr T (repNode.getD (fpNodeOf.getD u 0) 0)) ∧
      u ≤ repNode.getD (fpNodeOf.getD u 0) 0 := fun u hu => by
    rw [hget_fp u hu]
    obtain ⟨hf1, hf2, hf3, _, _⟩ := hu_inv u (by omega)
    obtain ⟨hn_lt, hn_old⟩ := hnoo_lt (raw.fpNodeOf.getD u 0) hf1
    refine ⟨hn_lt, ?_, ?_⟩
    · rw [hget_rep _ hn_lt, hn_old]; exact hf2
    · rw [hget_rep _ hn_lt, hn_old]; exact hf3
  have hfp_u_iff : ∀ u₁ < T.numNodes, ∀ u₂ < T.numNodes,
      fpNodeOf.getD u₁ 0 = fpNodeOf.getD u₂ 0 ↔
        fp (triePathStr T u₁) = fp (triePathStr T u₂) := fun u₁ hu₁ u₂ hu₂ => by
    rw [hget_fp u₁ hu₁, hget_fp u₂ hu₂, ← hfp_iff u₁ (by omega) u₂ (by omega)]
    have h1 := (hu_inv u₁ (by omega)).1
    have h2 := (hu_inv u₂ (by omega)).1
    constructor
    · intro heq
      have := congrArg (fun j => oldOfNew.getD j 0) heq
      rwa [(hnoo_lt _ h1).2, (hnoo_lt _ h2).2] at this
    · intro heq; rw [heq]
  have hrep0_eq : repNode.getD 0 0 = 0 := by rw [hget_rep 0 hN'1, hoon_0, hrep0]
  have hfp0_eq : fpNodeOf.getD 0 0 = 0 := by rw [hget_fp 0 hN1, hfp0, hnoo_0]
  have hkey2_lt : ∀ j < (List.range T.numNodes).length,
      fpNodeOf.getD ((List.range T.numNodes).getD j 0) 0 < raw.numNodes := by
    intro j hj
    rw [List.length_range] at hj
    have hg : (List.range T.numNodes).getD j 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_range]
    rw [hg]; exact (hfp_u_full j hj).1
  have hvalid : ValidRootedTreeSlices fpParent fpDepth
      (sortTreeEdges fpParent fpEdgeLabel raw.numNodes (trieAlphabetSize T + 1)).edges
      (sortTreeEdges fpParent fpEdgeLabel raw.numNodes (trieAlphabetSize T + 1)).edgeStart
      raw.numNodes :=
    validRootedTreeSlices_of_sortTreeEdges fpParent fpDepth fpEdgeLabel raw.numNodes
      (trieAlphabetSize T + 1) hN'1 (by rw [hget_dep 0 hN'1, hoon_0]; exact hdep0) hpar_prop
  have hse := sortTreeEdges_spec fpParent fpEdgeLabel raw.numNodes (trieAlphabetSize T + 1)
    (fun u hu1 huN => Nat.lt_trans (hpar_prop u hu1 huN).1 huN)
    (fun u hu1 huN => (hpar_prop u hu1 huN).2.2)
  have hcs2 := countingSortPass_spec (fun u => fpNodeOf.getD u 0)
    (List.range T.numNodes) 0 raw.numNodes hkey2_lt
  rcases hcs2_eq : countingSortPass (fun u => fpNodeOf.getD u 0)
    (List.range T.numNodes) 0 raw.numNodes with ⟨eqNodes, eqStart, stEq⟩
  rw [hcs2_eq] at hcs2; dsimp only at hcs2 ⊢
  obtain ⟨heq_l, hes2_l, hes2_val, heq_scat, heq_perm, _, hstEq_le⟩ := hcs2
  rw [List.length_range] at heq_l hstEq_le
  obtain ⟨heq_nd, heq_slice⟩ := eqClass_slice_of_countingSort fpNodeOf repNode eqNodes eqStart
    T.numNodes raw.numNodes heq_l hes2_val heq_scat heq_perm hrep_map
  obtain ⟨hb_sp, hb_wsp, hb_st⟩ := fpTrie_bounds T.numNodes raw.numNodes (trieAlphabetSize T)
    raw.steps stSort _ stEq fpParent.length fpDepth.length fpEdgeLabel.length _ _
    fpNodeOf.length repNode.length eqNodes.length eqStart.length
    hN1 hN'_le_N hsig_le hlen_fpPar hlen_fpDep hlen_fpEl hse.1 hse.2.1
    hlen_fpNo hlen_rep heq_l hes2_l hraw_st hstSort_le hse.2.2.2.2.2.2.2.2.2.2 hstEq_le
  exact ⟨hN'1, hN'_le_N, hvalid, hlen_fpPar, hlen_fpDep, hlen_fpEl,
    hlen_fpNo, hlen_rep, heq_l, hes2_l, hrep0_eq, hfp0_eq, hrep_full,
    fun v₁ v₂ h12 h2 => by
      rw [hget_rep v₁ (Nat.lt_trans h12 h2), hget_rep v₂ h2]; exact hoon_strict v₁ v₂ h12 h2,
    fun v hv1 hv =>
      ⟨(hpar_prop v hv1 hv).1, Nat.lt_succ_iff.mp (hpar_prop v hv1 hv).2.2, hfp_cons_v v hv1 hv⟩,
    hfp_u_full, hfp_u_iff, heq_nd, heq_slice, hb_sp, hb_wsp, hb_st⟩

/-- Main theorem for FP-trie construction (`main.tex:868-892`): `buildFpTrie T` builds `T_FP`
in `O(N(σ_T + 1))` time and working space with `O(N)` final space. -/
theorem buildFpTrie_spec (T : RevTrie α) : FPTrieSpec T (buildFpTrie T) :=
  buildFpTrie_of_raw_spec T (buildRawFPAux T (T.numNodes - 1))
    (buildRawFPAux_inv T (T.numNodes - 1) (le_refl _))

/-- Path-string `fp` compatibility along `parentAnc` in `T_FP`:
taking `d` steps up in `T_FP` drops `d` elements from `fp (triePathStr T (repNode[v]))`,
hence gives a representative with the exact same `pd` as `(triePathStr T u).drop d`. -/
theorem fp_parentAnc_fpTrie {T : RevTrie α} {fpT : FPTrieData} (hfp : FPTrieSpec T fpT) :
    ∀ d v, v < fpT.numFPNodes → d ≤ fpT.fpDepth.getD v 0 →
      fp (triePathStr T (fpT.repNode.getD (parentAnc fpT.fpParent d v) 0)) =
        (fp (triePathStr T (fpT.repNode.getD v 0))).drop d
  | 0, v, _, _ => by simp [parentAnc_zero]
  | d + 1, v, hv, hd => by
    have hv1 : 1 ≤ v := by
      by_contra h0; have : v = 0 := by omega
      subst this; have := hfp.2.2.1.2.1; omega
    obtain ⟨hpar_lt, _, hcons⟩ := hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv1 hv
    have hp_dep := (hfp.2.2.1.2.2.1 v hv (by omega)).2
    rw [parentAnc_succ, hcons, List.drop_succ_cons]
    exact fp_parentAnc_fpTrie hfp d (fpT.fpParent.getD v 0) (by omega) (by omega)

/-- Consequently, for any `u ∈ C_v` and `d ≤ depth[u]`, the `pd` of `T[repNode[anc_{T_FP}(v, d)]..]`
equals `pd ((triePathStr T u).drop d)`. -/
theorem pd_repNode_parentAnc_eq {T : RevTrie α} {fpT : FPTrieData} (hfp : FPTrieSpec T fpT)
    {u v d : ℕ} (hu : u < T.numNodes) (hv : fpT.fpNodeOf.getD u 0 = v)
    (hd : d ≤ T.depth.getD u 0) :
    pd (triePathStr T (fpT.repNode.getD (parentAnc fpT.fpParent d v) 0)) =
      pd ((triePathStr T u).drop d) := by
  have hv_lt : v < fpT.numFPNodes := hv ▸ (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).1
  have hfp_u : fp (triePathStr T u) = fp (triePathStr T (fpT.repNode.getD v 0)) := by
    rw [← hv]; exact (hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu).2.1
  have hd_v : d ≤ fpT.fpDepth.getD v 0 := by
    have hlen := congrArg List.length hfp_u
    simp only [length_fp, length_triePathStr] at hlen
    have hdv := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_lt).2.2
    omega
  rw [← ctMatch_iff_pd_eq, ctMatch_iff_fp_eq]
  rw [fp_parentAnc_fpTrie hfp d v hv_lt hd_v, ← hfp_u, fp_drop]

/-! ### Canonical Trie SHT Sequence and `CPH(T)` (`main.tex:894-898`) -/

/-- Canonical input sequence `W_T = ⟨PD(T[i_{N'}..]), ..., PD(T[i_1..])⟩` for `CPH(T)`
(`main.tex:894-898`). -/
def trieSHTSeq (T : RevTrie α) : List (List ℕ) :=
  let fpT := buildFpTrie T
  (List.range (fpT.numFPNodes - 1)).map fun j =>
    pd (triePathStr T (fpT.repNode.getD (j + 1) 0))

/-- The Cartesian-tree position heap `CPH(T) = SHT(W_T)` for a reversed trie `T`
(`main.tex:897-898`). -/
def cphTrie (T : RevTrie α) : List (List ℕ) :=
  shtBuild (trieSHTSeq T)

/-- Equation lemma for `trieSHTSeq`. -/
theorem trieSHTSeq_eq (T : RevTrie α) :
    trieSHTSeq T =
      (List.range ((buildFpTrie T).numFPNodes - 1)).map fun j =>
        pd (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0)) := by rfl

/-- Length of `trieSHTSeq T`. -/
theorem length_trieSHTSeq (T : RevTrie α) :
    (trieSHTSeq T).length = (buildFpTrie T).numFPNodes - 1 := by
  simp [trieSHTSeq]

/-- Element formula for `trieSHTSeq T`. -/
theorem getElem_trieSHTSeq (T : RevTrie α) {k : ℕ} (hk : k < (trieSHTSeq T).length) :
    (trieSHTSeq T)[k] = pd (triePathStr T ((buildFpTrie T).repNode.getD (k + 1) 0)) := by
  simp [trieSHTSeq]

/-- Equation lemma for `cphTrie`. -/
theorem cphTrie_eq_shtBuild (T : RevTrie α) :
    cphTrie T = shtBuild (trieSHTSeq T) := by rfl

/-- Root node of `cphTrie T` is `[]`. -/
theorem cphTrie_getD_zero (T : RevTrie α) :
    (cphTrie T).getD 0 [] = [] := by
  simp [cphTrie]

/-- `trieSHTSeq T` is always a valid sequence hash tree input (`ValidSHTSeq`). -/
theorem validSHTSeq_trieSHTSeq (T : RevTrie α) : ValidSHTSeq (trieSHTSeq T) := by
  rw [validSHTSeq_iff]
  have hfp := buildFpTrie_spec T
  obtain ⟨hN'1, hN'N, hvt, _, _, _, _, _, _, _, hrep0, _, hrep_v, hrep_mono, _, _, hfp_iff,
    _, _, _, _, _⟩ := hfp
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [trieSHTSeq, List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj1 : j + 1 < (buildFpTrie T).numFPNodes := by omega
    have hr_pos : 0 < (buildFpTrie T).repNode.getD (j + 1) 0 := by
      have := hrep_mono 0 (j + 1) (by omega) hj1; omega
    have hr_lt := (hrep_v (j + 1) hj1).1
    have hdep_pos : 0 < T.depth.getD ((buildFpTrie T).repNode.getD (j + 1) 0) 0 := by
      have := (T.validTree.2.2.1 _ hr_lt (by omega)).2; omega
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_pd, length_triePathStr, List.length_nil] at hlen; omega
  · intro i hi j hji hpref
    simp only [trieSHTSeq, List.length_map, List.length_range] at hi
    simp only [trieSHTSeq, List.getElem_map, List.getElem_range] at hpref
    have hi1 : i + 1 < (buildFpTrie T).numFPNodes := by omega
    have hj1 : j + 1 < (buildFpTrie T).numFPNodes := by omega
    have hri_lt := (hrep_v (i + 1) hi1).1
    have hrj_lt := (hrep_v (j + 1) hj1).1
    have hrm := hrep_mono (j + 1) (i + 1) (by omega) hi1
    have hdm := T.bfs_depth_mono _ _ hrm hri_lt
    have hlen_le := hpref.length_le
    simp only [length_pd, length_triePathStr] at hlen_le
    have hlen_eq : (pd (triePathStr T ((buildFpTrie T).repNode.getD (i + 1) 0))).length =
        (pd (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0))).length := by
      simp only [length_pd, length_triePathStr]; omega
    have hpd_eq : pd (triePathStr T ((buildFpTrie T).repNode.getD (i + 1) 0)) =
        pd (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0)) :=
      hpref.eq_of_length hlen_eq
    have hfp_eq : fp (triePathStr T ((buildFpTrie T).repNode.getD (i + 1) 0)) =
        fp (triePathStr T ((buildFpTrie T).repNode.getD (j + 1) 0)) :=
      (ctMatch_iff_fp_eq _ _).mp ((ctMatch_iff_pd_eq _ _).mpr hpd_eq)
    have hfn_eq := (hfp_iff _ hri_lt _ hrj_lt).mpr hfp_eq
    rw [(hrep_v (i + 1) hi1).2.1, (hrep_v (j + 1) hj1).2.1] at hfn_eq
    omega

/-- `cphTrie T` is duplicate-free. -/
theorem nodup_cphTrie (T : RevTrie α) : (cphTrie T).Nodup :=
  shtBuild_nodup (validSHTSeq_trieSHTSeq T)

/-- `cphTrie T` is prefix-closed. -/
theorem cphTrie_prefix_closed (T : RevTrie α) :
    ∀ u ∈ cphTrie T, ∀ p, p <+: u → p ∈ cphTrie T :=
  shtBuild_prefix_closed (validSHTSeq_trieSHTSeq T)

/-- **Lemma 9 for Tries (`lem:number_of_branches`)**: every node `v ∈ cphTrie T` has at most
`|v| + 1` outgoing edges. -/
theorem outEdges_cphTrie_le_length_add_one (T : RevTrie α) (v : List ℕ) :
    (outEdges (cphTrie T) v).length ≤ v.length + 1 := by
  refine outEdges_sht_le_length_add_one (W := trieSHTSeq T) ?_ v
  intro w hw k hk
  simp only [trieSHTSeq, List.mem_map, List.mem_range] at hw
  obtain ⟨j, _, rfl⟩ := hw
  rw [getElem_pd]
  exact pdAt_le _ k

/-- **Lemma 10 for Tries (`lemma:decendant_condition`)**: for any node `u ∈ cphTrie T` and
non-root `FP`-node index `k` (`0 ≤ k < N' - 1`), `u <+: W_T[k]` iff either `shtNodeOf W_T k`
or `shtMrp W_T k` is a descendant of `u` in `cphTrie T`. -/
theorem cphTrie_descendant_condition (T : RevTrie α) {u : List ℕ} (hu : u ∈ cphTrie T)
    {k : ℕ} (hk : k < (trieSHTSeq T).length) :
    u <+: (trieSHTSeq T)[k] ↔
      u <+: shtNodeOf (trieSHTSeq T) k ∨ u <+: shtMrp (trieSHTSeq T) k :=
  sht_descendant_condition (trieSHTSeq T) hu hk

end FPTrie

end

end Papers.arxiv_2106_01595
