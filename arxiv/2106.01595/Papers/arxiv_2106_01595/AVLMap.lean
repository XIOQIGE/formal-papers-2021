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

public import Papers.arxiv_2106_01595.OnlinePD
public import CslibFrontier.DataStructure.AVLTree.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# AVL-Backed `ℕ → Option ℕ` Maps and Sliding-Window Front-Pointer Counter

Shared data-structure utilities for string CPH construction (`StringConstruction.lean`) and
reversed-suffix-link maximal reach pointer computation (`StringIndex.lean`):

* `AVLNatMap`: finite `ℕ → Option ℕ` dictionary backed by upstream
  `Cslib.DataStructure.AVLTree (Lex (ℕ × ℕ))` with `O(log |t|)` lookup (`AVLTree.successor`) and
  insertion (`AVLTree.insert`).
* `trimPopRev` and `frontPointers_take_eq_popped_filter`: `O(1)`-amortized sliding-window
  computation of `|F_{PD(S[i..i+d])}|` directly from `popZerosLE` (`OnlinePD.lean`).
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.DataStructure

/-! ### AVL-Backed Dictionary `ℕ → Option ℕ` via `Cslib.DataStructure.AVLTree` -/

section AVLNatMap

/-- Finite `ℕ → Option ℕ` map backed by an AVL tree over lexicographically ordered pairs
`Lex (ℕ × ℕ)`, encoding key-value pair `(k, v)` as `toLex (k, v + 1)`. -/
abbrev AVLNatMap := AVLTree (Lex (ℕ × ℕ))

/-- Executable lookup of key `k` via `AVLTree.successor (toLex (k, 0))`. -/
def avlMapLookup (t : AVLNatMap) (k : ℕ) : Option ℕ :=
  match t.successor (toLex (k, 0)) with
  | some p => if (ofLex p).1 = k then some ((ofLex p).2 - 1) else none
  | none => none

/-- Step count of `avlMapLookup t k`: downward successor visits plus `1`. -/
def avlMapLookupSteps (t : AVLNatMap) (k : ℕ) : ℕ :=
  t.successorVisits (toLex (k, 0)) + 1

/-- Executable insertion of `(k, v)` into `t`. -/
def avlMapInsert (t : AVLNatMap) (k v : ℕ) : AVLNatMap :=
  t.insert (toLex (k, v + 1))

/-- Step count of `avlMapInsert t k v`: downward insertion visits plus `1`. -/
def avlMapInsertSteps (t : AVLNatMap) (k v : ℕ) : ℕ :=
  t.searchVisits (toLex (k, v + 1)) + 1

/-- Functional invariant on `AVLNatMap`: every stored entry has positive second coordinate and
each key `k` appears at most once. -/
@[expose] def AVLNatMap.Functional (t : AVLNatMap) : Prop :=
  (∀ p ∈ t.elements, 1 ≤ (ofLex p).2) ∧
  (∀ p ∈ t.elements, ∀ q ∈ t.elements, (ofLex p).1 = (ofLex q).1 → p = q)

/-- Empty map is valid. -/
theorem avlMap_valid_nil : (AVLTree.nil : AVLNatMap).Valid :=
  AVLTree.valid_nil

/-- Empty map is functional. -/
theorem avlMap_functional_nil : AVLNatMap.Functional .nil :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Lookup correctness under `t.Valid` and `AVLNatMap.Functional t`. -/
theorem avlMapLookup_eq_some_iff {t : AVLNatMap} (hv : t.Valid) (hf : AVLNatMap.Functional t)
    (k v : ℕ) :
    avlMapLookup t k = some v ↔ toLex (k, v + 1) ∈ t.elements := by
  have hspec := AVLTree.successor_spec hv.ordered (toLex (k, 0))
  unfold avlMapLookup
  cases hsucc : t.successor (toLex (k, 0)) with
  | none =>
    rw [hsucc] at hspec
    simp only [OrderedSet.LeastResult, Finset.filter_eq_empty_iff] at hspec
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have hlt : toLex (k, 0) < toLex (k, v + 1) := by
      rw [Prod.Lex.toLex_lt_toLex]; right; exact ⟨rfl, Nat.zero_lt_succ v⟩
    exact hspec hmem hlt
  | some p =>
    rw [hsucc] at hspec
    obtain ⟨hp_filt, hp_min⟩ := hspec
    rw [Finset.mem_filter] at hp_filt
    obtain ⟨hp_mem, hp_gt⟩ := hp_filt
    constructor
    · intro heq
      dsimp only at heq
      split_ifs at heq with hk
      · injection heq with hv_eq
        have hpos : 1 ≤ (ofLex p).2 := hf.1 p hp_mem
        have hp_eq : p = toLex (k, v + 1) := by
          apply Equiv.injective ofLex
          apply Prod.ext
          · simpa using hk
          · simp only [ofLex_toLex]; omega
        rwa [← hp_eq]
    · intro hmem
      have hlt : toLex (k, 0) < toLex (k, v + 1) := by
        rw [Prod.Lex.toLex_lt_toLex]; right; exact ⟨rfl, Nat.zero_lt_succ v⟩
      have hle : p ≤ toLex (k, v + 1) := hp_min _ (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
      rw [Prod.Lex.lt_iff] at hp_gt
      rw [Prod.Lex.le_iff] at hle
      have hk1 : (ofLex p).1 = k := by
        simp only [ofLex_toLex] at hp_gt hle
        omega
      have hp_eq : p = toLex (k, v + 1) := hf.2 p hp_mem _ hmem (by simpa using hk1)
      subst hp_eq
      simp

/-- Lookup returns `none` iff no value is bound to `k`. -/
theorem avlMapLookup_eq_none_iff {t : AVLNatMap} (hv : t.Valid) (hf : AVLNatMap.Functional t)
    (k : ℕ) :
    avlMapLookup t k = none ↔ ∀ v, toLex (k, v + 1) ∉ t.elements := by
  constructor
  · intro hnone v hmem
    have hsome := (avlMapLookup_eq_some_iff hv hf k v).mpr hmem
    rw [hnone] at hsome
    simp at hsome
  · intro hall
    cases h : avlMapLookup t k with
    | none => rfl
    | some v => exact absurd ((avlMapLookup_eq_some_iff hv hf k v).mp h) (hall v)

/-- Insertion of a fresh key preserves `Valid`, `Functional`, and increases `numNodes` by `1`. -/
theorem avlMapInsert_spec {t : AVLNatMap} (hv : t.Valid) (hf : AVLNatMap.Functional t)
    {k v : ℕ} (hfresh : ∀ v', toLex (k, v' + 1) ∉ t.elements) :
    let t' := avlMapInsert t k v
    t'.Valid ∧
    AVLNatMap.Functional t' ∧
    t'.elements = Insert.insert (toLex (k, v + 1)) t.elements ∧
    t'.numNodes = t.numNodes + 1 := by
  have hv' : (avlMapInsert t k v).Valid := AVLTree.valid_insert hv _
  have hel : (avlMapInsert t k v).elements = Insert.insert (toLex (k, v + 1)) t.elements :=
    AVLTree.elements_insert _ t
  have hf' : AVLNatMap.Functional (avlMapInsert t k v) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [hel, Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · simp
      · exact hf.1 p hp
    · intro p hp q hq hfst
      rw [hel, Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exfalso
        have hpos := hf.1 q hq
        have hq_eq : q = toLex (k, (ofLex q).2 - 1 + 1) := by
          apply Equiv.injective ofLex
          apply Prod.ext
          · simpa using hfst.symm
          · simp only [ofLex_toLex]; omega
        exact hfresh ((ofLex q).2 - 1) (hq_eq ▸ hq)
      · exfalso
        have hpos := hf.1 p hp
        have hp_eq : p = toLex (k, (ofLex p).2 - 1 + 1) := by
          apply Equiv.injective ofLex
          apply Prod.ext
          · simpa using hfst
          · simp only [ofLex_toLex]; omega
        exact hfresh ((ofLex p).2 - 1) (hp_eq ▸ hp)
      · exact hf.2 p hp q hq hfst
  have hnn : (avlMapInsert t k v).numNodes = t.numNodes + 1 := by
    rw [← AVLTree.card_elements hv'.ordered, ← AVLTree.card_elements hv.ordered, hel,
      Finset.card_insert_of_notMem (hfresh v)]
  exact ⟨hv', hf', hel, hnn⟩

/-- Lookup step bound in terms of `Nat.log 2 (t.elements.card + 1)`. -/
theorem avlMapLookupSteps_le {t : AVLNatMap} (hv : t.Valid) (k : ℕ) :
    avlMapLookupSteps t k ≤ 2 * Nat.log 2 (t.elements.card + 1) + 1 := by
  unfold avlMapLookupSteps
  have h1 := AVLTree.successorVisits_le_cachedHeight hv.heightConsistent (toLex (k, 0))
  have h2 := hv.cachedHeight_le_two_mul_log
  omega

/-- Insertion step bound in terms of `Nat.log 2 (t.elements.card + 1)`. -/
theorem avlMapInsertSteps_le {t : AVLNatMap} (hv : t.Valid) (k v : ℕ) :
    avlMapInsertSteps t k v ≤ 2 * Nat.log 2 (t.elements.card + 1) + 1 := by
  unfold avlMapInsertSteps
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent (toLex (k, v + 1))
  have h2 := hv.cachedHeight_le_two_mul_log
  omega

/-- If every key stored in `t` satisfies `k ≤ M`, then `t.elements.card ≤ M + 1`. -/
theorem card_elements_le_of_key_le {t : AVLNatMap} (hf : AVLNatMap.Functional t) {M : ℕ}
    (hbound : ∀ p ∈ t.elements, (ofLex p).1 ≤ M) : t.elements.card ≤ M + 1 := by
  have hmaps : Set.MapsTo (fun p : Lex (ℕ × ℕ) => (ofLex p).1) (t.elements : Set _)
      (Finset.range (M + 1) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_range] at hp ⊢
    have := hbound p hp; omega
  have hinj : Set.InjOn (fun p : Lex (ℕ × ℕ) => (ofLex p).1) (t.elements : Set _) :=
    fun p hp q hq heq => hf.2 p hp q hq heq
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by rw [Finset.card_range])

end AVLNatMap

/-! ### Helper: Sliding-Window Front-Pointer Counter -/

section FrontPointerCounter

/-- Trim elements strictly greater than `bound` from a strictly decreasing list `popRev`,
decrementing `cnt` for each dropped element. Returns `(remaining, newCnt, steps)`. -/
def trimPopRev (bound : ℕ) : List ℕ → ℕ → List ℕ × ℕ × ℕ
  | [], cnt => ([], cnt, 1)
  | z :: zs, cnt =>
    if bound < z then
      let (rem, cnt', st) := trimPopRev bound zs (cnt - 1)
      (rem, cnt', st + 1)
    else
      (z :: zs, cnt, 1)

/-- Specification of `trimPopRev`: drops all elements `> bound` from a strictly decreasing list
`popRev` of length `cnt`, returning the filtered list, its length, and exact step count
`(dropped) + 1`. -/
theorem trimPopRev_spec (bound : ℕ) :
    ∀ (popRev : List ℕ) (cnt : ℕ),
      popRev.Pairwise (· > ·) →
      cnt = popRev.length →
      let res := trimPopRev bound popRev cnt
      res.1 = popRev.filter (fun z => decide (z ≤ bound)) ∧
      res.2.1 = res.1.length ∧
      res.2.2 + res.1.length = popRev.length + 1
  | [], cnt, _, hcnt => by
    simp [trimPopRev, hcnt]
  | z :: zs, cnt, hpw, hcnt => by
    rw [List.pairwise_cons] at hpw
    simp only [trimPopRev]
    split_ifs with hgt
    · have hcnt' : cnt - 1 = zs.length := by simp at hcnt; omega
      obtain ⟨hfilt, hlen, hst⟩ := trimPopRev_spec bound zs (cnt - 1) hpw.2 hcnt'
      have hfalse : decide (z ≤ bound) = false := decide_eq_false (by omega)
      refine ⟨?_, hlen, ?_⟩
      · simp only [List.filter_cons, hfalse, Bool.false_eq_true, ↓reduceIte]
        exact hfilt
      · change (trimPopRev bound zs (cnt - 1)).2.2 + 1 +
          (trimPopRev bound zs (cnt - 1)).1.length = (z :: zs).length + 1
        simp only [List.length_cons]
        omega
    · have hall : ∀ w ∈ z :: zs, decide (w ≤ bound) = true := by
        intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact decide_eq_true (by omega)
        · have := hpw.1 w hmem; exact decide_eq_true (by omega)
      have hfilt : (z :: zs).filter (fun w => decide (w ≤ bound)) = z :: zs :=
        List.filter_eq_self.mpr hall
      refine ⟨hfilt.symm, hcnt, by simp; omega⟩

/-- Link between `popZerosLE` and `frontPointers`: for `i < S.length`, a position `1 ≤ k`
with `k ≤ d` (`i + d < S.length`) is a front pointer of `(pd (S.drop i)).take (d + 1)` iff
`i + k` belongs to the popped list `popped = (popZerosLE S S[i] zeros).1`. -/
theorem frontPointers_take_eq_popped_filter {α : Type*} [LinearOrder α]
    (S : List α) {i : ℕ} (hi : i < S.length) (zeros : List ℕ)
    (hzeros : zeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)))
    (d : ℕ) (hd : i + d < S.length) :
    let popped := (popZerosLE S S[i] zeros).1
    (frontPointers ((pd (S.drop i)).take (d + 1))).length =
      (popped.filter fun z => decide (z ≤ i + d)).length := by
  have hvalid : ∀ z ∈ zeros, z < S.length := by
    intro z hz
    rw [hzeros, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have := ((mem_zeroPositions_iff _ _).mp hw).1
    rw [length_pd, List.length_drop] at this; omega
  have hstrictInc : zeros.Pairwise (· < ·) := by
    rw [hzeros]
    exact (pairwise_lt_zeroPositions _).map (· + (i + 1)) fun _ _ h => by omega
  have hanti : zeros.Pairwise
      fun z₁ z₂ => ∀ (h₁ : z₁ < S.length) (h₂ : z₂ < S.length), S[z₂] < S[z₁] := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab h1 h2
    have hlt := List.pairwise_iff_getElem.mp hstrictInc a b ha hb hab
    have hma : zeros[a] ∈ (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) :=
      hzeros ▸ List.getElem_mem ha
    have hmb : zeros[b] ∈ (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) :=
      hzeros ▸ List.getElem_mem hb
    rw [List.mem_map] at hma hmb
    obtain ⟨wa, hwa, hwa_eq⟩ := hma
    obtain ⟨wb, hwb, hwb_eq⟩ := hmb
    have hdrop_lt := getElem_strictAnti_on_zeroPositions (S.drop (i + 1)) hwa hwb (by omega)
    simpa [List.getElem_drop, Nat.add_comm (i + 1), hwa_eq, hwb_eq] using hdrop_lt
  obtain ⟨happ, hpop, hrem, _⟩ := popZerosLE_spec S S[i] zeros hvalid hanti
  dsimp only
  set popped := (popZerosLE S S[i] zeros).1
  have hnodup_pop : popped.Nodup :=
    (List.nodup_append.mp (happ.symm ▸ (hstrictInc.imp ne_of_lt))).1
  have hdrop_eq : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [← List.toFinset_card_of_nodup (nodup_frontPointers _),
    ← List.toFinset_card_of_nodup (hnodup_pop.filter _)]
  refine Finset.card_bij (fun k _ => i + k) ?_ ?_ ?_
  · intro k hk
    rw [List.mem_toFinset, mem_frontPointers_iff] at hk
    obtain ⟨hk_lt, hk1, hval⟩ := hk
    rw [List.length_take, length_pd, List.length_drop] at hk_lt
    have hkd : k ≤ d := by omega
    rw [List.getElem_take, getElem_pd, hdrop_eq] at hval
    have hk' : k - 1 < (S.drop (i + 1)).length := by rw [List.length_drop]; omega
    have hsub : k = (k - 1) + 1 := by omega
    rw [hsub, pdAt_cons_succ S[i] (S.drop (i + 1)) hk'] at hval
    have hwz : pdAt (S.drop (i + 1)) (k - 1) = 0 := by
      by_contra hnz
      simp only [hnz, ↓reduceIte] at hval
      have := pdAt_le (S.drop (i + 1)) (k - 1); omega
    have hle : S[i] ≤ (S.drop (i + 1))[k - 1]'hk' := by
      by_contra hnot
      simp only [hwz, hnot, ↓reduceIte] at hval; omega
    have hmem_z : i + k ∈ zeros := by
      rw [hzeros, List.mem_map]
      refine ⟨k - 1, ?_, by omega⟩
      rw [mem_zeroPositions_iff]
      exact ⟨by rw [length_pd]; exact hk', by rw [getElem_pd]; exact hwz⟩
    rw [← happ, List.mem_append] at hmem_z
    have hmem_pop : i + k ∈ popped := by
      rcases hmem_z with hp | hr
      · exact hp
      · exfalso
        obtain ⟨_, hlt⟩ := hrem (i + k) hr
        rw [List.getElem_drop] at hle
        exact not_le_of_gt (by simpa [show i + 1 + (k - 1) = i + k by omega] using hlt) hle
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hmem_pop, by omega⟩
  · intro k₁ _ k₂ _ heq; omega
  · intro z hz
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
    obtain ⟨hz_pop, hz_le⟩ := hz
    have hz_old : z ∈ zeros := happ ▸ List.mem_append_left _ hz_pop
    rw [hzeros, List.mem_map] at hz_old
    obtain ⟨w, hw, rfl⟩ := hz_old
    obtain ⟨hw_lt, hw_z⟩ := (mem_zeroPositions_iff _ _).mp hw
    rw [length_pd] at hw_lt
    rw [getElem_pd] at hw_z
    obtain ⟨_, hle⟩ := hpop (w + (i + 1)) hz_pop
    refine ⟨w + 1, ?_, by omega⟩
    rw [List.mem_toFinset, mem_frontPointers_iff]
    refine ⟨by rw [List.length_take, length_pd, List.length_drop]; omega, by omega, ?_⟩
    rw [List.getElem_take, getElem_pd, hdrop_eq, pdAt_cons_succ S[i] (S.drop (i + 1)) hw_lt]
    have hle' : S[i] ≤ (S.drop (i + 1))[w]'hw_lt := by
      rw [List.getElem_drop]; simpa [show i + 1 + w = w + (i + 1) by omega] using hle
    simp only [hw_z, hle', ↓reduceIte]

/-- Helper: `popZerosLE` on a suffix zero-list produces a strictly increasing list of valid indices
whose length satisfies `rem.length + popped.length = zeros.length`. -/
theorem popZerosLE_of_zeroPositions {α : Type*} [LinearOrder α]
    (S : List α) {i : ℕ} (hi : i < S.length) (zeros : List ℕ)
    (hzeros : zeros = (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1))) :
    let res := popZerosLE S S[i] zeros
    res.1.Pairwise (· < ·) ∧
    (∀ z ∈ res.1, z < S.length) ∧
    res.1.length + res.2.1.length = zeros.length := by
  have hvalid : ∀ z ∈ zeros, z < S.length := by
    intro z hz; rw [hzeros, List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
    have := ((mem_zeroPositions_iff _ _).mp hw).1; rw [length_pd, List.length_drop] at this; omega
  have hsi : zeros.Pairwise (· < ·) := by
    rw [hzeros]; exact (pairwise_lt_zeroPositions _).map (· + (i + 1)) fun _ _ h => by omega
  have hanti : zeros.Pairwise
      fun z₁ z₂ => ∀ (h₁ : z₁ < S.length) (h₂ : z₂ < S.length), S[z₂] < S[z₁] := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab h1 h2
    have hlt := List.pairwise_iff_getElem.mp hsi a b ha hb hab
    have hma : zeros[a] ∈ (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) :=
      hzeros ▸ List.getElem_mem ha
    have hmb : zeros[b] ∈ (zeroPositions (pd (S.drop (i + 1)))).map (· + (i + 1)) :=
      hzeros ▸ List.getElem_mem hb
    rw [List.mem_map] at hma hmb
    obtain ⟨wa, hwa, hwa_eq⟩ := hma; obtain ⟨wb, hwb, hwb_eq⟩ := hmb
    have hdl := getElem_strictAnti_on_zeroPositions (S.drop (i + 1)) hwa hwb (by omega)
    simpa [List.getElem_drop, Nat.add_comm (i + 1), hwa_eq, hwb_eq] using hdl
  have happ := (popZerosLE_spec S S[i] zeros hvalid hanti).1
  refine ⟨(List.pairwise_append.mp (happ.symm ▸ hsi)).1,
    fun z hz => hvalid z (happ ▸ List.mem_append_left _ hz), ?_⟩
  rw [← List.length_append, happ]

end FrontPointerCounter

end

end Papers.arxiv_2106_01595
