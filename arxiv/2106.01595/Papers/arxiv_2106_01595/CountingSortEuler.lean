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

public import CslibFrontier.Algorithms.Sorting.Counting

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Stable Counting Sort, Radix Edge Sorting, and Euler Tour

Reusable linear-time tree indexing primitives shared by string CPH indexing (Theorem 2,
`StringIndex.lean`) and trie CPH indexing (Theorems 3 & 5, `TrieConstruction.lean`):

* `countingSortPass`: executable 4-phase stable counting sort of `items : List β` with keys in
  `[0, B)` in `2 * items.length + 2 * B + 1` steps, verified directly against upstream
  `Cslib.Algorithms.CountingSort.position`, `position_bijective`, `position_lt_key`,
  `position_lt_same`, and `scatter_span_image`.
* `sortTreeEdges`: 2-pass radix sort of the `N - 1` directed edges `(parent, label, child)` of
  any rooted tree on `0..N-1` in `O(N + B)` steps and `O(N + B)` space, producing contiguous
  per-parent sorted edge slices `[edgeStart[u], edgeStart[u + 1])`.
* `computeEulerTour`: linear-time DFS Euler tour producing `eulerOrder`, `tin`, and `tout` with
  `O(1)` ancestor/descendant test `IsTreeAnc parent u v ↔ tin[u] ≤ tin[v] ∧ tin[v] < tout[u]`.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.Algorithms

/-! ### Executable Stable Counting Sort via `Cslib.Algorithms.CountingSort` -/

section CountingSort

variable {β : Type*}

/-- Phase 1: tally bucket frequencies for `items.take k` into `counts` of length `B`. -/
def tallyCountsAux (key : β → ℕ) (items : List β) (default : β) :
    ℕ → List ℕ → List ℕ
  | 0, counts => counts
  | k + 1, counts =>
    let counts' := tallyCountsAux key items default k counts
    let b := key (items.getD k default)
    counts'.set b (counts'.getD b 0 + 1)

/-- Phase 1 wrapper: bucket counts array of length `B`. -/
def tallyCounts (key : β → ℕ) (items : List β) (default : β) (B : ℕ) : List ℕ :=
  tallyCountsAux key items default items.length (List.replicate B 0)

/-- Exact specification of `tallyCountsAux`: entry `b < B` equals
`Nat.count (fun j => key (items.getD j default) = b) k`. -/
theorem tallyCountsAux_spec (key : β → ℕ) (items : List β) (default : β) (B : ℕ) :
    ∀ k,
      (tallyCountsAux key items default k (List.replicate B 0)).length = B ∧
      ∀ b < B, (tallyCountsAux key items default k (List.replicate B 0)).getD b 0 =
        Nat.count (fun j => key (items.getD j default) = b) k
  | 0 => ⟨List.length_replicate, fun b hb => by
      simp [tallyCountsAux, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hb] : b < (List.replicate B 0).length)]⟩
  | k + 1 => by
    obtain ⟨hlen, hget⟩ := tallyCountsAux_spec key items default B k
    set prev := tallyCountsAux key items default k (List.replicate B 0)
    set kb := key (items.getD k default)
    refine ⟨by simp [tallyCountsAux, prev, hlen], fun b hb => ?_⟩
    simp only [tallyCountsAux, Nat.count_succ]
    change (prev.set kb (prev.getD kb 0 + 1)).getD b 0 =
      Nat.count (fun j => key (items.getD j default) = b) k + if kb = b then 1 else 0
    by_cases heq : kb = b
    · subst heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        hget kb hb]
      simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD,
        hget b hb]
      simp [heq]

/-- Phase 2: build prefix sums `offsets` of length `B + 1` from `counts` of length `B`. -/
def prefixSumsAux (counts : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | b + 1 =>
    let prev := prefixSumsAux counts b
    prev ++ [prev.getD b 0 + counts.getD b 0]

/-- Exact specification of `prefixSumsAux`: entry `b ≤ B` equals
`Nat.count (fun j => key (items.getD j default) < b) items.length`. -/
theorem prefixSumsAux_spec (key : β → ℕ) (items : List β) (default : β) (B : ℕ)
    (counts : List ℕ)
    (hcnt : ∀ b < B, counts.getD b 0 =
      Nat.count (fun j => key (items.getD j default) = b) items.length) :
    ∀ k ≤ B,
      (prefixSumsAux counts k).length = k + 1 ∧
      ∀ b ≤ k, (prefixSumsAux counts k).getD b 0 =
        Nat.count (fun j => key (items.getD j default) < b) items.length
  | 0, _ => ⟨rfl, fun b hb => by
      have hb0 : b = 0 := Nat.le_zero.mp hb; subst hb0; simp [prefixSumsAux]⟩
  | k + 1, hk => by
    obtain ⟨hlen, hget⟩ := prefixSumsAux_spec key items default B counts hcnt k (by omega)
    set prev := prefixSumsAux counts k
    refine ⟨by simp [prefixSumsAux, prev, hlen], fun b hb => ?_⟩
    change (prev ++ [prev.getD k 0 + counts.getD k 0]).getD b 0 = _
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, hget k (le_refl k), hcnt k (by omega)]
      exact (CountingSort.count_lt_succ (fun j => key (items.getD j default)) items.length k).symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hget b (by omega)

/-- Phase 3: stable scatter of `items.take k` using mutable cursor `offsets` into `out`. -/
def scatterAux (key : β → ℕ) (items : List β) (default : β) :
    ℕ → List ℕ → List β → List ℕ × List β
  | 0, offsets, out => (offsets, out)
  | k + 1, offsets, out =>
    let (off', out') := scatterAux key items default k offsets out
    let x := items.getD k default
    let b := key x
    let pos := off'.getD b 0
    (off'.set b (pos + 1), out'.set pos x)

/-- Exact specification of `scatterAux`: for every `j < k`, item `j` lands at
`CountingSort.position keyFn items.length j`. -/
theorem scatterAux_spec (key : β → ℕ) (items : List β) (default : β) (B : ℕ)
    (offsets : List ℕ) (hbound : ∀ j < items.length, key (items.getD j default) < B)
    (hoff_len : offsets.length = B + 1)
    (hoff_val : ∀ b ≤ B, offsets.getD b 0 =
      Nat.count (fun j => key (items.getD j default) < b) items.length) :
    ∀ k ≤ items.length,
      let res := scatterAux key items default k offsets (List.replicate items.length default)
      res.1.length = B + 1 ∧
      res.2.length = items.length ∧
      (∀ b < B, res.1.getD b 0 =
        Nat.count (fun j => key (items.getD j default) < b) items.length +
        Nat.count (fun j => key (items.getD j default) = b) k) ∧
      (∀ j < k, res.2.getD
        (CountingSort.position (fun t => key (items.getD t default)) items.length j) default =
        items.getD j default)
  | 0, _ => by
    dsimp only [scatterAux]
    refine ⟨hoff_len, List.length_replicate, fun b hb => ?_, fun j hj => by omega⟩
    rw [hoff_val b (by omega), Nat.count_zero, Nat.add_zero]
  | k + 1, hk => by
    have ih := scatterAux_spec key items default B offsets hbound hoff_len hoff_val k (by omega)
    rcases hrec : scatterAux key items default k offsets (List.replicate items.length default) with
      ⟨off', out'⟩
    rw [hrec] at ih
    dsimp only at ih
    obtain ⟨hoff_l, hout_l, hoff_v, hout_v⟩ := ih
    dsimp only
    rw [scatterAux, hrec]
    dsimp only
    set keyFn := fun t => key (items.getD t default)
    have hkb : keyFn k < B := hbound k (by omega)
    have hpos_eq : off'.getD (keyFn k) 0 = CountingSort.position keyFn items.length k := by
      rw [hoff_v (keyFn k) hkb]
      rfl
    have hpos_lt : CountingSort.position keyFn items.length k < items.length :=
      CountingSort.position_lt keyFn (by omega)
    refine ⟨by simp [hoff_l], by simp [hout_l], fun b hb => ?_, fun j hj => ?_⟩
    · rw [Nat.count_succ]
      by_cases heq : keyFn k = b
      · have heq' : key (items.getD k default) = b := heq
        subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
          hoff_v (keyFn k) hb]
        simp only [heq', ↓reduceIte]; omega
      · have heq' : key (items.getD k default) ≠ b := heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq, ← List.getD_eq_getElem?_getD,
          hoff_v b hb]
        simp only [heq', ↓reduceIte, Nat.add_zero]
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · have hne : CountingSort.position keyFn items.length k ≠
            CountingSort.position keyFn items.length j := by
          intro heq
          have hfin : (⟨k, by omega⟩ : Fin items.length) = ⟨j, by omega⟩ :=
            CountingSort.position_injective keyFn items.length heq
          simp only [Fin.mk.injEq] at hfin; omega
        rw [hpos_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
          ← List.getD_eq_getElem?_getD]
        exact hout_v j hlt
      · rw [hpos_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
          Option.getD_some]

/-- Full executable stable counting sort pass returning `(sortedItems, bucketOffsets, steps)`.
Runs in `2 * items.length + 2 * B + 1` steps and `items.length + 2 * B + 1` space. -/
def countingSortPass (key : β → ℕ) (items : List β) (default : β) (B : ℕ) :
    List β × List ℕ × ℕ :=
  let counts := tallyCounts key items default B
  let offsets := prefixSumsAux counts B
  let (_, out) := scatterAux key items default items.length offsets
    (List.replicate items.length default)
  (out, offsets, 2 * items.length + 2 * B + 1)

/-- Complete specification of `countingSortPass` connecting it directly to
`Cslib.Algorithms.CountingSort`: length, exact scatter position, permutation, bucket offsets,
stability, sortedness, and step count. -/
theorem countingSortPass_spec (key : β → ℕ) (items : List β) (default : β) (B : ℕ)
    (hbound : ∀ j < items.length, key (items.getD j default) < B) :
    let res := countingSortPass key items default B
    let keyFn := fun t => key (items.getD t default)
    res.1.length = items.length ∧
    res.2.1.length = B + 1 ∧
    (∀ b ≤ B, res.2.1.getD b 0 = Nat.count (fun j => keyFn j < b) items.length) ∧
    (∀ j < items.length,
      res.1.getD (CountingSort.position keyFn items.length j) default = items.getD j default) ∧
    res.1.Perm items ∧
    (∀ p q, p < q → q < items.length →
      key (res.1.getD p default) ≤ key (res.1.getD q default)) ∧
    res.2.2 = 2 * items.length + 2 * B + 1 := by
  set keyFn := fun t => key (items.getD t default)
  obtain ⟨_, hcnt⟩ := tallyCountsAux_spec key items default B items.length
  obtain ⟨hoff_l, hoff_v⟩ :=
    prefixSumsAux_spec key items default B (tallyCounts key items default B) hcnt B (le_refl B)
  have hscat := scatterAux_spec key items default B
    (prefixSumsAux (tallyCounts key items default B) B) hbound hoff_l hoff_v items.length
    (le_refl _)
  rcases hsr : scatterAux key items default items.length
      (prefixSumsAux (tallyCounts key items default B) B) (List.replicate items.length default) with
    ⟨offFinal, out⟩
  rw [hsr] at hscat
  dsimp only at hscat
  obtain ⟨_, hout_l, _, hout_v⟩ := hscat
  have hres_eq : countingSortPass key items default B =
      (out, prefixSumsAux (tallyCounts key items default B) B, 2 * items.length + 2 * B + 1) := by
    unfold countingSortPass
    dsimp only
    rw [hsr]
  rw [hres_eq]
  dsimp only
  -- Permutation via `CountingSort.position_bijective`
  have hbij := CountingSort.position_bijective keyFn items.length
  let e : Fin items.length ≃ Fin items.length := Equiv.ofBijective _ hbij
  have hperm : out.Perm items := by
    have h1 : out = (List.finRange items.length).map fun p => out.getD p.val default := by
      apply List.ext_getElem
      · simp [hout_l]
      · intro j hj₁ _
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]
    have h2 : items = (List.finRange items.length).map fun j => items.getD j.val default := by
      apply List.ext_getElem
      · simp
      · intro j _ _
        simp [List.getD_eq_getElem?_getD]
    have hperm_fin : (List.finRange items.length).Perm ((List.finRange items.length).map e) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
        ((List.nodup_finRange _).map e.injective)).mpr fun x => ?_
      simp only [List.mem_finRange, List.mem_map, true_iff, true_and]
      exact ⟨e.symm x, e.apply_symm_apply x⟩
    have hstep :
        ((List.finRange items.length).map fun p : Fin items.length => out.getD p.val default).Perm
          ((List.finRange items.length).map fun j : Fin items.length =>
            items.getD j.val default) := by
      refine (hperm_fin.map (fun p : Fin items.length => out.getD p.val default)).trans ?_
      refine List.Perm.of_eq ?_
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      exact hout_v j.val j.isLt
    exact (List.Perm.of_eq h1).trans (hstep.trans (List.Perm.of_eq h2.symm))
  -- Weakly increasing keys
  have hmono : ∀ p q, p < q → q < items.length →
      key (out.getD p default) ≤ key (out.getD q default) := by
    intro p q hpq hq
    obtain ⟨ip, hip⟩ := hbij.surjective ⟨p, by omega⟩
    obtain ⟨iq, hiq⟩ := hbij.surjective ⟨q, hq⟩
    have hp_eq : CountingSort.position keyFn items.length ip.val = p := congrArg Fin.val hip
    have hq_eq : CountingSort.position keyFn items.length iq.val = q := congrArg Fin.val hiq
    rw [← hp_eq, ← hq_eq, hout_v ip.val ip.isLt, hout_v iq.val iq.isLt]
    by_contra hgt
    push Not at hgt
    have hlt := CountingSort.position_lt_key keyFn iq.isLt hgt
    omega
  exact ⟨hout_l, hoff_l, hoff_v, hout_v, hperm, hmono, rfl⟩

/-- Stability of `countingSortPass`: if `items` is already weakly increasing under `key₂`, then
after sorting by `key₁`, items with equal `key₁` remain weakly increasing under `key₂`. -/
theorem countingSortPass_stable (key₁ key₂ : β → ℕ) (items : List β) (default : β) (B : ℕ)
    (hbound : ∀ j < items.length, key₁ (items.getD j default) < B)
    (hpre : ∀ i j, i < j → j < items.length →
      key₂ (items.getD i default) ≤ key₂ (items.getD j default)) :
    let out := (countingSortPass key₁ items default B).1
    ∀ p q, p < q → q < items.length →
      key₁ (out.getD p default) = key₁ (out.getD q default) →
      key₂ (out.getD p default) ≤ key₂ (out.getD q default) := by
  set keyFn := fun t => key₁ (items.getD t default)
  have hspec := countingSortPass_spec key₁ items default B hbound
  obtain ⟨_, _, _, hout_v, _, _, _⟩ := hspec
  have hbij := CountingSort.position_bijective keyFn items.length
  dsimp only
  intro p q hpq hq hkeq
  obtain ⟨ip, hip⟩ := hbij.surjective ⟨p, by omega⟩
  obtain ⟨iq, hiq⟩ := hbij.surjective ⟨q, hq⟩
  have hp_eq : CountingSort.position keyFn items.length ip.val = p := congrArg Fin.val hip
  have hq_eq : CountingSort.position keyFn items.length iq.val = q := congrArg Fin.val hiq
  rw [← hp_eq, ← hq_eq, hout_v ip.val ip.isLt, hout_v iq.val iq.isLt] at hkeq ⊢
  rcases lt_trichotomy ip.val iq.val with hlt | heq | hgt
  · exact hpre ip.val iq.val hlt iq.isLt
  · rw [heq]
  · exfalso
    have := CountingSort.position_lt_same keyFn items.length hgt hkeq.symm
    omega

end CountingSort

/-! ### 2-Pass Radix Sort for Tree Edges (`sortTreeEdges`) -/

section RadixEdgeSort

/-- Directed tree edge `(parentId, edgeLabel, childId)`. -/
abbrev TreeEdge := ℕ × ℕ × ℕ

/-- Result of sorting the `N - 1` directed edges of a rooted tree on `0..N-1`. -/
structure SortedTreeEdges where
  /-- All `N - 1` edges `(parentId, edgeLabel, childId)` sorted by `(parentId, edgeLabel)`. -/
  edges : List TreeEdge
  /-- Bucket start array (`N + 1` entries); `u`'s edges are `[edgeStart[u], edgeStart[u+1])`. -/
  edgeStart : List ℕ
  /-- Total elementary steps of the 2-pass radix sort. -/
  steps : ℕ

/-- Build and 2-pass radix sort all `N - 1` edges `(parent[u], edgeLabel[u], u)` (`1 ≤ u < N`),
assuming `parent[u] < N` and `edgeLabel[u] < B`. -/
def sortTreeEdges (parent edgeLabel : List ℕ) (N B : ℕ) : SortedTreeEdges :=
  let raw : List TreeEdge :=
    (List.range (N - 1)).map fun j => (parent.getD (j + 1) 0, edgeLabel.getD (j + 1) 0, j + 1)
  let (pass1, _, st1) := countingSortPass (fun e => e.2.1) raw (0, 0, 0) B
  let (pass2, edgeStart, st2) := countingSortPass (fun e => e.1) pass1 (0, 0, 0) N
  { edges := pass2
    edgeStart := edgeStart
    steps := N + st1 + st2 }

/-- Complete specification of `sortTreeEdges`: exact permutation of all `N - 1` edges,
contiguous per-parent slices `[edgeStart[u], edgeStart[u+1])`, weakly increasing edge labels
within each parent's slice, and `O(N + B)` step bound. -/
theorem sortTreeEdges_spec (parent edgeLabel : List ℕ) (N B : ℕ)
    (hp : ∀ u, 1 ≤ u → u < N → parent.getD u 0 < N)
    (he : ∀ u, 1 ≤ u → u < N → edgeLabel.getD u 0 < B) :
    let res := sortTreeEdges parent edgeLabel N B
    res.edges.length = N - 1 ∧
    res.edgeStart.length = N + 1 ∧
    res.edgeStart.getD 0 0 = 0 ∧
    res.edgeStart.getD N 0 = N - 1 ∧
    (∀ u < N, res.edgeStart.getD u 0 ≤ res.edgeStart.getD (u + 1) 0 ∧
      res.edgeStart.getD (u + 1) 0 ≤ N - 1) ∧
    (∀ e, e ∈ res.edges ↔
      1 ≤ e.2.2 ∧ e.2.2 < N ∧ e.1 = parent.getD e.2.2 0 ∧ e.2.1 = edgeLabel.getD e.2.2 0) ∧
    res.edges.Nodup ∧
    (∀ u < N, ∀ k, res.edgeStart.getD u 0 ≤ k → k < res.edgeStart.getD (u + 1) 0 →
      (res.edges.getD k (0, 0, 0)).1 = u) ∧
    (∀ u < N, ∀ k < N - 1, (res.edges.getD k (0, 0, 0)).1 = u →
      res.edgeStart.getD u 0 ≤ k ∧ k < res.edgeStart.getD (u + 1) 0) ∧
    (∀ u < N, ∀ p q, res.edgeStart.getD u 0 ≤ p → p < q → q < res.edgeStart.getD (u + 1) 0 →
      (res.edges.getD p (0, 0, 0)).2.1 ≤ (res.edges.getD q (0, 0, 0)).2.1) ∧
    res.steps ≤ 7 * N + 2 * B + 2 := by
  set raw : List TreeEdge :=
    (List.range (N - 1)).map fun j => (parent.getD (j + 1) 0, edgeLabel.getD (j + 1) 0, j + 1)
  have hraw_len : raw.length = N - 1 := by simp [raw]
  have hraw_b1 : ∀ j < raw.length, (raw.getD j (0, 0, 0)).2.1 < B := by
    intro j hj
    rw [hraw_len] at hj
    have hget : raw.getD j (0, 0, 0) =
        (parent.getD (j + 1) 0, edgeLabel.getD (j + 1) 0, j + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hraw_len]; exact hj),
        Option.getD_some]
      simp [raw]
    rw [hget]; exact he (j + 1) (by omega) (by omega)
  have hspec1 := countingSortPass_spec (fun e : TreeEdge => e.2.1) raw (0, 0, 0) B hraw_b1
  rcases hp1 : countingSortPass (fun e : TreeEdge => e.2.1) raw (0, 0, 0) B with ⟨pass1, _, st1⟩
  rw [hp1] at hspec1
  dsimp only at hspec1
  obtain ⟨hp1_len, _, _, _, hp1_perm, hp1_mono, hst1⟩ := hspec1
  have hp1_b2 : ∀ j < pass1.length, (pass1.getD j (0, 0, 0)).1 < N := by
    intro j hj
    have hmem : pass1.getD j (0, 0, 0) ∈ raw := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact hp1_perm.mem_iff.mp (List.getElem_mem hj)
    simp only [raw, List.mem_map, List.mem_range] at hmem
    obtain ⟨t, ht, heq⟩ := hmem
    rw [← heq]; exact hp (t + 1) (by omega) (by omega)
  have hspec2 := countingSortPass_spec (fun e : TreeEdge => e.1) pass1 (0, 0, 0) N hp1_b2
  have hstab := countingSortPass_stable (fun e : TreeEdge => e.1) (fun e : TreeEdge => e.2.1)
    pass1 (0, 0, 0) N hp1_b2 (fun i j hij hj => hp1_mono i j hij (hp1_len ▸ hj))
  rcases hp2 : countingSortPass (fun e : TreeEdge => e.1) pass1 (0, 0, 0) N with
    ⟨pass2, edgeStart, st2⟩
  rw [hp2] at hspec2 hstab
  dsimp only at hspec2 hstab
  obtain ⟨hp2_len, hes_len, hes_val, hp2_scat, hp2_perm, _, hst2⟩ := hspec2
  have hres_eq : sortTreeEdges parent edgeLabel N B =
      { edges := pass2, edgeStart := edgeStart, steps := N + st1 + st2 } := by
    unfold sortTreeEdges
    dsimp only
    rw [hp1]; dsimp only; rw [hp2]
  rw [hres_eq]
  dsimp only
  have hperm_all : pass2.Perm raw := hp2_perm.trans hp1_perm
  have hraw_nodup : raw.Nodup := by
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    have := congrArg (fun e : TreeEdge => e.2.2) h
    dsimp only at this; omega
  have hkeyFn_lt : ∀ j < pass1.length, (pass1.getD j (0, 0, 0)).1 < N := hp1_b2
  have hbij := CountingSort.position_bijective (fun t => (pass1.getD t (0, 0, 0)).1) pass1.length
  refine ⟨by omega, hes_len, ?_, ?_, ?_, ?_, hperm_all.nodup_iff.mpr hraw_nodup, ?_, ?_, ?_, ?_⟩
  · rw [hes_val 0 (Nat.zero_le _)]; simp
  · rw [hes_val N (le_refl N), hp1_len, hraw_len]
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (N - 1)).filter (fun j => (pass1.getD j (0, 0, 0)).1 < N) =
        Finset.range (N - 1) := by
      rw [Finset.filter_eq_self]
      intro j hj; exact hp1_b2 j (by rw [hp1_len, hraw_len]; exact Finset.mem_range.mp hj)
    rw [hfilt, Finset.card_range]
  · intro u hu
    rw [hes_val u (by omega), hes_val (u + 1) (by omega), hp1_len, hraw_len]
    refine ⟨Nat.count_mono_left fun _ _ h => Nat.lt_succ_of_lt h, Nat.count_le _⟩
  · intro e
    rw [hperm_all.mem_iff]
    simp only [raw, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      dsimp only
      exact ⟨by omega, by omega, rfl, rfl⟩
    · rintro ⟨h1, h2, hp_e, he_e⟩
      refine ⟨e.2.2 - 1, by omega, ?_⟩
      rcases e with ⟨p, c, child⟩
      dsimp only at h1 h2 hp_e he_e ⊢
      have hsub : child - 1 + 1 = child := by omega
      rw [hsub, hp_e, he_e]
  · intro u hu k hlo hhi
    rw [hes_val u (by omega)] at hlo
    rw [hes_val (u + 1) (by omega)] at hhi
    have hk_lt : k < pass1.length := lt_of_lt_of_le hhi (Nat.count_le _)
    obtain ⟨j, hj⟩ := hbij.surjective ⟨k, hk_lt⟩
    have hj_pos : CountingSort.position (fun t => (pass1.getD t (0, 0, 0)).1) pass1.length j.val =
        k := congrArg Fin.val hj
    rw [← hj_pos, hp2_scat j.val j.isLt]
    exact (CountingSort.position_mem_iff (fun t => (pass1.getD t (0, 0, 0)).1) j.isLt u).mp
      ⟨hj_pos.symm ▸ hlo, hj_pos.symm ▸ hhi⟩
  · intro u hu k hk hpar
    have hk_lt : k < pass1.length := by omega
    obtain ⟨j, hj⟩ := hbij.surjective ⟨k, hk_lt⟩
    have hj_pos : CountingSort.position (fun t => (pass1.getD t (0, 0, 0)).1) pass1.length j.val =
        k := congrArg Fin.val hj
    rw [← hj_pos, hp2_scat j.val j.isLt] at hpar
    have hmem := (CountingSort.position_mem_iff (fun t => (pass1.getD t (0, 0, 0)).1) j.isLt u).mpr
      hpar
    rw [hes_val u (by omega), hes_val (u + 1) (by omega), ← hj_pos]
    exact hmem
  · intro u hu p q hlo hpq hhi
    have hhi_le : edgeStart.getD (u + 1) 0 ≤ pass1.length := by
      rw [hes_val (u + 1) (by omega)]; exact Nat.count_le _
    have hp_u : (pass2.getD p (0, 0, 0)).1 = u := by
      have hp_lt : p < pass1.length := by omega
      obtain ⟨j, hj⟩ := hbij.surjective ⟨p, hp_lt⟩
      have hj_pos : CountingSort.position (fun t => (pass1.getD t (0, 0, 0)).1) pass1.length j.val =
          p := congrArg Fin.val hj
      rw [← hj_pos, hp2_scat j.val j.isLt]
      rw [hes_val u (by omega)] at hlo; rw [hes_val (u + 1) (by omega)] at hhi
      exact (CountingSort.position_mem_iff (fun t => (pass1.getD t (0, 0, 0)).1) j.isLt u).mp
        ⟨by omega, by omega⟩
    have hq_u : (pass2.getD q (0, 0, 0)).1 = u := by
      have hq_lt : q < pass1.length := by omega
      obtain ⟨j, hj⟩ := hbij.surjective ⟨q, hq_lt⟩
      have hj_pos : CountingSort.position (fun t => (pass1.getD t (0, 0, 0)).1) pass1.length j.val =
          q := congrArg Fin.val hj
      rw [← hj_pos, hp2_scat j.val j.isLt]
      rw [hes_val u (by omega)] at hlo; rw [hes_val (u + 1) (by omega)] at hhi
      exact (CountingSort.position_mem_iff (fun t => (pass1.getD t (0, 0, 0)).1) j.isLt u).mp
        ⟨by omega, by omega⟩
    exact hstab p q hpq (by omega) (hp_u.trans hq_u.symm)
  · omega

end RadixEdgeSort

/-! ### Linear-Time Euler Tour for `O(1)` Descendant Checks (`computeEulerTour`) -/

section EulerTour

/-- Ancestor relation in a rooted tree on `0..N-1` (`u` is an ancestor of `v` in `steps` parent
hops, where `0` is the root). -/
inductive IsTreeAnc (parent : List ℕ) : ℕ → ℕ → Prop where
  | refl (u : ℕ) : IsTreeAnc parent u u
  | step {u v : ℕ} (hv : v ≠ 0) (h : IsTreeAnc parent u (parent.getD v 0)) :
      IsTreeAnc parent u v

/-- Transitivity of `IsTreeAnc`. -/
theorem IsTreeAnc.trans {parent : List ℕ} {u v w : ℕ}
    (h1 : IsTreeAnc parent u v) (h2 : IsTreeAnc parent v w) : IsTreeAnc parent u w := by
  induction h2 with
  | refl => exact h1
  | step hv _ ih => exact IsTreeAnc.step hv ih

/-- Euler tour result on a rooted tree of `N` nodes. -/
structure EulerTourResult where
  /-- DFS preorder traversal of all `N` nodes. -/
  order : List ℕ
  /-- Discovery time `tin[u]` (`order[tin[u]] = u`). -/
  tin : List ℕ
  /-- Finish time `tout[u]` (subtree of `u` occupies `order[tin[u]..tout[u])`). -/
  tout : List ℕ
  /-- Total DFS steps. -/
  steps : ℕ

/-- Recursive DFS subtree traversal collecting `(order, tin, tout, nextTime, steps)` in linear time.
Given `fuel` sufficient for the remaining subtree height (`fuel ≥ N - depth[u]`). -/
def eulerDFSAux (edges : List TreeEdge) (edgeStart : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → List ℕ × List ℕ × List ℕ × ℕ × ℕ
  | 0, u, tin, tout, timer, steps =>
    ([u], tin.set u timer, tout.set u (timer + 1), timer + 1, steps + 2)
  | fuel + 1, u, tin, tout, timer, steps =>
    let tin1 := tin.set u timer
    let s := edgeStart.getD u 0
    let e := edgeStart.getD (u + 1) 0
    let childEdges := (edges.drop s).take (e - s)
    let (childOrd, tin2, tout2, timer2, steps2) :=
      childEdges.foldl
        (fun acc edge =>
          let (ordAcc, tIn, tOut, tm, st) := acc
          let (cOrd, tIn', tOut', tm', st') :=
            eulerDFSAux edges edgeStart fuel edge.2.2 tIn tOut tm st
          (ordAcc ++ cOrd, tIn', tOut', tm', st'))
        ([], tin1, tout, timer + 1, steps + 1)
    (u :: childOrd, tin2, tout2.set u timer2, timer2, steps2 + 1)

/-- Top-level Euler tour computation for a rooted tree on `N` nodes (`N ≥ 1`). -/
def computeEulerTour (edges : List TreeEdge) (edgeStart : List ℕ) (N : ℕ) : EulerTourResult :=
  if N = 0 then
    { order := [], tin := [], tout := [], steps := 1 }
  else
    let (ord, tin, tout, _, st) :=
      eulerDFSAux edges edgeStart N 0 (List.replicate N 0) (List.replicate N 0) 0 0
    { order := ord, tin := tin, tout := tout, steps := st }

/-- Valid rooted-tree edge-slice predicate on `N` nodes (`0` is root, every non-root node `v` has
`depth[v] = depth[parent[v]] + 1` and appears in `parent[v]`'s edge slice). -/
@[expose] def ValidRootedTreeSlices (parent depth : List ℕ) (edges : List TreeEdge)
    (edgeStart : List ℕ) (N : ℕ) : Prop :=
  1 ≤ N ∧
  depth.getD 0 0 = 0 ∧
  (∀ u < N, u ≠ 0 → parent.getD u 0 < N ∧ depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1) ∧
  (∀ u < N, depth.getD u 0 < N) ∧
  (∀ u < N, edgeStart.getD u 0 ≤ edgeStart.getD (u + 1) 0 ∧
    edgeStart.getD (u + 1) 0 ≤ edges.length) ∧
  (∀ u < N, ∀ e ∈ (edges.drop (edgeStart.getD u 0)).take
      (edgeStart.getD (u + 1) 0 - edgeStart.getD u 0),
    1 ≤ e.2.2 ∧ e.2.2 < N ∧ parent.getD e.2.2 0 = u) ∧
  (∀ v < N, v ≠ 0 → ∃ e ∈ (edges.drop (edgeStart.getD (parent.getD v 0) 0)).take
      (edgeStart.getD (parent.getD v 0 + 1) 0 - edgeStart.getD (parent.getD v 0) 0),
    e.2.2 = v) ∧
  (∀ u < N, ((edges.drop (edgeStart.getD u 0)).take
      (edgeStart.getD (u + 1) 0 - edgeStart.getD u 0)).map (fun e => e.2.2) |>.Nodup)

/-- Helper: every ancestor of `v` has `depth ≤ depth[v]`, and strict ancestor has `<`. -/
theorem depth_le_of_isTreeAnc {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    ∀ {u v}, v < N → IsTreeAnc parent u v →
      depth.getD u 0 ≤ depth.getD v 0 ∧ (u ≠ v → depth.getD u 0 < depth.getD v 0) := by
  intro u v hv hanc
  induction hanc with
  | refl => exact ⟨le_refl _, fun h => absurd rfl h⟩
  | @step w hw h ih =>
    have hp := ht.2.2.1 w hv hw
    obtain ⟨hle, _⟩ := ih hp.1
    exact ⟨by omega, fun _ => by omega⟩

/-- Helper: `IsTreeAnc parent 0 v` holds for every `v < N`. -/
theorem root_isTreeAnc {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    ∀ d v, v < N → depth.getD v 0 ≤ d → IsTreeAnc parent 0 v
  | 0, v, hv, hd => by
    by_cases hv0 : v = 0
    · subst hv0; exact IsTreeAnc.refl 0
    · have := (ht.2.2.1 v hv hv0).2; omega
  | d + 1, v, hv, hd => by
    by_cases hv0 : v = 0
    · subst hv0; exact IsTreeAnc.refl 0
    · have hp := ht.2.2.1 v hv hv0
      exact IsTreeAnc.step hv0 (root_isTreeAnc ht d _ hp.1 (by omega))

/-- Core DFS invariant for `eulerDFSAux` proved by induction on `fuel`. -/
private theorem eulerDFSAux_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    ∀ fuel u tin tout timer steps,
      u < N →
      N - depth.getD u 0 ≤ fuel + 1 →
      tin.length = N → tout.length = N →
      let res := eulerDFSAux edges edgeStart fuel u tin tout timer steps
      let ord := res.1; let tin' := res.2.1; let tout' := res.2.2.1
      let tm' := res.2.2.2.1; let st' := res.2.2.2.2
      ord.Nodup ∧
      (∀ v, v ∈ ord ↔ v < N ∧ IsTreeAnc parent u v) ∧
      tin'.length = N ∧ tout'.length = N ∧
      tm' = timer + ord.length ∧
      st' = steps + 2 * ord.length ∧
      (∀ v, v ∉ ord → tin'.getD v 0 = tin.getD v 0 ∧ tout'.getD v 0 = tout.getD v 0) ∧
      (∀ idx (hidx : idx < ord.length), tin'.getD ord[idx] 0 = timer + idx) ∧
      (∀ v ∈ ord, timer ≤ tin'.getD v 0 ∧ tin'.getD v 0 < tout'.getD v 0 ∧
        tout'.getD v 0 ≤ tm') ∧
      (∀ v ∈ ord, ∀ w ∈ ord,
        IsTreeAnc parent v w ↔ tin'.getD v 0 ≤ tin'.getD w 0 ∧ tin'.getD w 0 < tout'.getD v 0)
  | 0, u, tin, tout, timer, steps, hu, hfuel, htin, htout => by
    have hmaxd : depth.getD u 0 = N - 1 := by have := ht.2.2.2.1 u hu; omega
    have hnochild : ∀ w < N, IsTreeAnc parent u w → w = u := by
      intro w hw hanc
      by_contra hne
      have hlt := (depth_le_of_isTreeAnc ht hw hanc).2 (Ne.symm hne)
      have hdw := ht.2.2.2.1 w hw
      omega
    dsimp only [eulerDFSAux]
    refine ⟨List.nodup_singleton u, ?_, by simp [htin], by simp [htout], by simp, by simp, ?_, ?_,
      ?_, ?_⟩
    · intro v
      simp only [List.mem_singleton]
      exact ⟨fun h => h.symm ▸ ⟨hu, IsTreeAnc.refl u⟩, fun ⟨hv, ha⟩ => hnochild v hv ha⟩
    · intro v hne
      simp only [List.mem_singleton] at hne
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), and_self]
    · intro idx hidx
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      simp only [List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      omega
    · intro v hv
      simp only [List.mem_singleton] at hv; subst hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      simp
    · intro v hv w hw
      simp only [List.mem_singleton] at hv hw; subst hv hw
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      exact ⟨fun _ => by omega, fun _ => IsTreeAnc.refl _⟩
  | fuel + 1, u, tin, tout, timer, steps, hu, hfuel, htin, htout => by
    set s := edgeStart.getD u 0
    set e := edgeStart.getD (u + 1) 0
    set childEdges := (edges.drop s).take (e - s)
    have hce_valid : ∀ ce ∈ childEdges, 1 ≤ ce.2.2 ∧ ce.2.2 < N ∧ parent.getD ce.2.2 0 = u :=
      ht.2.2.2.2.2.1 u hu
    have hce_nodup : (childEdges.map fun ce => ce.2.2).Nodup := ht.2.2.2.2.2.2.2 u hu
    -- Prove the foldl invariant over any prefix of `childEdges`
    have hfold : ∀ (ces : List TreeEdge),
        (∀ ce ∈ ces, 1 ≤ ce.2.2 ∧ ce.2.2 < N ∧ parent.getD ce.2.2 0 = u) →
        (ces.map fun ce => ce.2.2).Nodup →
        ∀ (accOrd : List ℕ) (tIn tOut : List ℕ) (tm st : ℕ),
          accOrd.Nodup →
          (∀ v ∈ accOrd, v < N ∧ v ≠ u ∧ IsTreeAnc parent u v) →
          (∀ v ∈ accOrd, ∀ ce ∈ ces, ¬ IsTreeAnc parent ce.2.2 v) →
          tIn.length = N → tOut.length = N →
          tm = timer + 1 + accOrd.length →
          tIn.getD u 0 = timer →
          (∀ v, v ≠ u → v ∉ accOrd → tIn.getD v 0 = tin.getD v 0 ∧ tOut.getD v 0 = tout.getD v 0) →
          (∀ idx (hidx : idx < accOrd.length), tIn.getD accOrd[idx] 0 = timer + 1 + idx) →
          (∀ v ∈ accOrd, timer + 1 ≤ tIn.getD v 0 ∧ tIn.getD v 0 < tOut.getD v 0 ∧
            tOut.getD v 0 ≤ tm) →
          (∀ v ∈ accOrd, ∀ w ∈ accOrd,
            IsTreeAnc parent v w ↔ tIn.getD v 0 ≤ tIn.getD w 0 ∧ tIn.getD w 0 < tOut.getD v 0) →
          let res := ces.foldl
            (fun acc edge =>
              let (ordAcc, tI, tO, tM, sT) := acc
              let (cOrd, tI', tO', tM', sT') :=
                eulerDFSAux edges edgeStart fuel edge.2.2 tI tO tM sT
              (ordAcc ++ cOrd, tI', tO', tM', sT'))
            (accOrd, tIn, tOut, tm, st)
          let fOrd := res.1; let fIn := res.2.1; let fOut := res.2.2.1
          let fTm := res.2.2.2.1; let fSt := res.2.2.2.2
          fOrd.Nodup ∧
          (∀ v, v ∈ fOrd ↔ v ∈ accOrd ∨ ∃ ce ∈ ces, v < N ∧ IsTreeAnc parent ce.2.2 v) ∧
          fIn.length = N ∧ fOut.length = N ∧
          fTm = timer + 1 + fOrd.length ∧
          fSt + 2 * accOrd.length = st + 2 * fOrd.length ∧
          fIn.getD u 0 = timer ∧
          (∀ v, v ≠ u → v ∉ fOrd → fIn.getD v 0 = tin.getD v 0 ∧ fOut.getD v 0 = tout.getD v 0) ∧
          (∀ idx (hidx : idx < fOrd.length), fIn.getD fOrd[idx] 0 = timer + 1 + idx) ∧
          (∀ v ∈ fOrd, timer + 1 ≤ fIn.getD v 0 ∧ fIn.getD v 0 < fOut.getD v 0 ∧
            fOut.getD v 0 ≤ fTm) ∧
          (∀ v ∈ fOrd, ∀ w ∈ fOrd,
            IsTreeAnc parent v w ↔ fIn.getD v 0 ≤ fIn.getD w 0 ∧ fIn.getD w 0 < fOut.getD v 0) := by
      intro ces
      induction ces with
      | nil =>
        intro _ _ accOrd tIn tOut tm st hnd _ _ hl1 hl2 htm hu_t hpres hidx hrange hanc
        dsimp only [List.foldl_nil]
        refine ⟨hnd, fun v => by simp, hl1, hl2, htm, by omega, hu_t, hpres, hidx, hrange, hanc⟩
      | cons ce rest ih_c =>
        intro hcv hcn accOrd tIn tOut tm st hnd hacc_u hdisj hl1 hl2 htm hu_t hpres hidx hrange hanc
        obtain ⟨hce1, hceN, hcep⟩ := hcv ce List.mem_cons_self
        have hce_d : depth.getD ce.2.2 0 = depth.getD u 0 + 1 := by
          have := (ht.2.2.1 ce.2.2 hceN (by omega)).2; rwa [hcep] at this
        have hsub := eulerDFSAux_spec ht fuel ce.2.2 tIn tOut tm st hceN (by omega) hl1 hl2
        rcases hcall : eulerDFSAux edges edgeStart fuel ce.2.2 tIn tOut tm st with
          ⟨cOrd, tIn', tOut', tm', st'⟩
        rw [hcall] at hsub
        dsimp only at hsub
        obtain ⟨hc_nd, hc_mem, htI_l, htO_l, htm'_eq, hst'_eq, hc_pres, hc_idx, hc_rng, hc_anc⟩ :=
          hsub
        have hu_notin_c : u ∉ cOrd := by
          intro hmu
          have ha := ((hc_mem u).mp hmu).2
          have := (depth_le_of_isTreeAnc ht hu ha).1
          omega
        have hdisj_c : ∀ v ∈ accOrd, v ∉ cOrd := by
          intro v hv hmc
          exact hdisj v hv ce List.mem_cons_self ((hc_mem v).mp hmc).2
        have hdisj_rest_c : ∀ v ∈ cOrd, ∀ ce' ∈ rest, ¬ IsTreeAnc parent ce'.2.2 v := by
          intro v hmv ce' hce' ha'
          have ha1 := ((hc_mem v).mp hmv).2
          have hvN := ((hc_mem v).mp hmv).1
          have hce'_v := hcv ce' (List.mem_cons_of_mem ce hce')
          have hne_ce : ce.2.2 ≠ ce'.2.2 := by
            rw [List.map_cons, List.nodup_cons] at hcn
            intro heq; exact hcn.1 (List.mem_map.mpr ⟨ce', hce', heq.symm⟩)
          -- Two distinct children of `u` have disjoint subtrees!
          have hstep_disj : ∀ w, w < N → IsTreeAnc parent ce.2.2 w → IsTreeAnc parent ce'.2.2 w →
              False := by
            intro w hw ha_a ha_b
            induction ha_a with
            | refl =>
              have hd_a := (depth_le_of_isTreeAnc ht hceN ha_b).2 (Ne.symm hne_ce)
              have hce'_d : depth.getD ce'.2.2 0 = depth.getD u 0 + 1 := by
                have := (ht.2.2.1 ce'.2.2 hce'_v.2.1 (by omega)).2; rwa [hce'_v.2.2] at this
              omega
            | @step w' hw' hpar ih_w =>
              cases ha_b with
              | refl =>
                have hd_b :=
                  (depth_le_of_isTreeAnc ht hce'_v.2.1 (IsTreeAnc.step hw' hpar)).2 hne_ce
                have hce'_d : depth.getD ce'.2.2 0 = depth.getD u 0 + 1 := by
                  have := (ht.2.2.1 ce'.2.2 hce'_v.2.1 (by omega)).2; rwa [hce'_v.2.2] at this
                omega
              | step _ hpar' =>
                exact ih_w (ht.2.2.1 w' hw hw').1 hpar'
          exact hstep_disj v hvN ha1 ha'
        have hnd_app : (accOrd ++ cOrd).Nodup :=
          List.nodup_append.mpr ⟨hnd, hc_nd, fun a ha b hb heq => hdisj_c a ha (heq ▸ hb)⟩
        have hacc_u' : ∀ v ∈ accOrd ++ cOrd, v < N ∧ v ≠ u ∧ IsTreeAnc parent u v := by
          intro v hv
          rw [List.mem_append] at hv
          rcases hv with hva | hvc
          · exact hacc_u v hva
          · obtain ⟨hvN, hva⟩ := (hc_mem v).mp hvc
            refine ⟨hvN, fun heq => hu_notin_c (heq ▸ hvc), ?_⟩
            have hce_u : IsTreeAnc parent u ce.2.2 :=
              IsTreeAnc.step (by omega) (hcep.symm ▸ IsTreeAnc.refl u)
            exact hce_u.trans hva
        have hdisj' : ∀ v ∈ accOrd ++ cOrd, ∀ ce' ∈ rest, ¬ IsTreeAnc parent ce'.2.2 v := by
          intro v hv ce' hce'
          rw [List.mem_append] at hv
          rcases hv with hva | hvc
          · exact hdisj v hva ce' (List.mem_cons_of_mem ce hce')
          · exact hdisj_rest_c v hvc ce' hce'
        have hidx' : ∀ idx (hidx' : idx < (accOrd ++ cOrd).length),
            tIn'.getD (accOrd ++ cOrd)[idx] 0 = timer + 1 + idx := by
          intro idx hidx'
          rcases Nat.lt_or_ge idx accOrd.length with hlt | hge
          · rw [List.getElem_append_left hlt]
            have hnotc : accOrd[idx] ∉ cOrd := hdisj_c _ (List.getElem_mem hlt)
            rw [(hc_pres _ hnotc).1, hidx idx hlt]
          · rw [List.getElem_append_right hge, hc_idx (idx - accOrd.length) (by
              rw [List.length_append] at hidx'; omega), htm]
            omega
        have hrange' : ∀ v ∈ accOrd ++ cOrd,
            timer + 1 ≤ tIn'.getD v 0 ∧ tIn'.getD v 0 < tOut'.getD v 0 ∧ tOut'.getD v 0 ≤ tm' := by
          intro v hv
          rw [List.mem_append] at hv
          rcases hv with hva | hvc
          · have hnotc := hdisj_c v hva
            rw [(hc_pres v hnotc).1, (hc_pres v hnotc).2]
            obtain ⟨r1, r2, r3⟩ := hrange v hva
            exact ⟨r1, r2, by omega⟩
          · obtain ⟨r1, r2, r3⟩ := hc_rng v hvc
            exact ⟨by omega, r2, r3⟩
        have hanc' : ∀ v ∈ accOrd ++ cOrd, ∀ w ∈ accOrd ++ cOrd,
            IsTreeAnc parent v w ↔
              tIn'.getD v 0 ≤ tIn'.getD w 0 ∧ tIn'.getD w 0 < tOut'.getD v 0 := by
          intro v hv w hw
          rw [List.mem_append] at hv hw
          rcases hv with hva | hvc <;> rcases hw with hwa | hwc
          · have hnv := hdisj_c v hva; have hnw := hdisj_c w hwa
            rw [(hc_pres v hnv).1, (hc_pres v hnv).2, (hc_pres w hnw).1]
            exact hanc v hva w hwa
          · have hnv := hdisj_c v hva
            rw [(hc_pres v hnv).1, (hc_pres v hnv).2]
            obtain ⟨_, _, rv3⟩ := hrange v hva
            obtain ⟨rw1, _, _⟩ := hc_rng w hwc
            constructor
            · intro hvw
              exfalso
              -- `v ∈ accOrd` and `w ∈ cOrd`, so `w` has ancestor `ce.2.2`, hence either
              -- `ce.2.2` is an ancestor of `v` (contradicting `hdisj`) or `v` is an ancestor of
              -- `ce.2.2` (contradicting `depth[v] ≥ depth[u] + 1 = depth[ce.2.2]`, `v ≠ ce.2.2`)!
              have hwa := ((hc_mem w).mp hwc).2
              have hvv := hacc_u v hva
              have hcmp : ∀ z, z < N → IsTreeAnc parent v z → IsTreeAnc parent ce.2.2 z →
                  IsTreeAnc parent ce.2.2 v ∨ IsTreeAnc parent v ce.2.2 := by
                intro z hz h1 h2
                induction h2 with
                | refl => exact Or.inr h1
                | @step z' hz' hp2 ih2 =>
                  cases h1 with
                  | refl => exact Or.inl (IsTreeAnc.step hz' hp2)
                  | step _ hp1 => exact ih2 (ht.2.2.1 z' hz hz').1 hp1
              rcases hcmp w ((hc_mem w).mp hwc).1 hvw hwa with h1 | h2
              · exact hdisj v hva ce List.mem_cons_self h1
              · have hne_vc : v ≠ ce.2.2 := fun heq => hdisj_c v hva
                  ((hc_mem ce.2.2).mpr ⟨hceN, IsTreeAnc.refl _⟩ |> fun h => heq ▸ h)
                have hd1 := (depth_le_of_isTreeAnc ht hceN h2).2 hne_vc
                have hd2 := (depth_le_of_isTreeAnc ht hvv.1 hvv.2.2).2 (Ne.symm hvv.2.1)
                omega
            · intro h; omega
          · have hnw := hdisj_c w hwa
            rw [(hc_pres w hnw).1]
            obtain ⟨rv1, _, _⟩ := hc_rng v hvc
            obtain ⟨_, rw2, rw3⟩ := hrange w hwa
            constructor
            · intro hvw
              exact absurd (((hc_mem v).mp hvc).2.trans hvw) (hdisj w hwa ce List.mem_cons_self)
            · intro h; omega
          · exact hc_anc v hvc w hwc
        have hstep_res := ih_c (fun x hx => hcv x (List.mem_cons_of_mem ce hx))
          (by rw [List.map_cons, List.nodup_cons] at hcn; exact hcn.2)
          (accOrd ++ cOrd) tIn' tOut' tm' st' hnd_app hacc_u' hdisj' htI_l htO_l
          (by rw [List.length_append]; omega)
          (by rw [(hc_pres u hu_notin_c).1, hu_t])
          (fun v hvu hvnot => by
            rw [List.mem_append, not_or] at hvnot
            rw [(hc_pres v hvnot.2).1, (hc_pres v hvnot.2).2]
            exact hpres v hvu hvnot.1)
          hidx' hrange' hanc'
        have hfold_eq :
            (ce :: rest).foldl
              (fun acc edge =>
                let (ordAcc, tI, tO, tM, sT) := acc
                let (cOrd, tI', tO', tM', sT') :=
                  eulerDFSAux edges edgeStart fuel edge.2.2 tI tO tM sT
                (ordAcc ++ cOrd, tI', tO', tM', sT'))
              (accOrd, tIn, tOut, tm, st) =
            rest.foldl
              (fun acc edge =>
                let (ordAcc, tI, tO, tM, sT) := acc
                let (cOrd, tI', tO', tM', sT') :=
                  eulerDFSAux edges edgeStart fuel edge.2.2 tI tO tM sT
                (ordAcc ++ cOrd, tI', tO', tM', sT'))
              (accOrd ++ cOrd, tIn', tOut', tm', st') := by
          simp only [List.foldl_cons]
          rw [hcall]
        dsimp only at hstep_res ⊢
        rw [hfold_eq]
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := hstep_res
        refine ⟨r1, fun v => ?_, r3, r4, r5, ?_, r7, r8, r9, r10, r11⟩
        · rw [r2, List.mem_append, hc_mem]
          constructor
          · rintro ((ha | hc) | ⟨ce', hce', h1, h2⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨ce, List.mem_cons_self, hc⟩
            · exact Or.inr ⟨ce', List.mem_cons_of_mem ce hce', h1, h2⟩
          · rintro (ha | ⟨ce', hce', h1, h2⟩)
            · exact Or.inl (Or.inl ha)
            · rw [List.mem_cons] at hce'
              rcases hce' with rfl | hrest
              · exact Or.inl (Or.inr ⟨h1, h2⟩)
              · exact Or.inr ⟨ce', hrest, h1, h2⟩
        · dsimp only at r6 ⊢; rw [List.length_append] at r6; omega
    -- Apply `hfold` to `childEdges` starting from `([], tin.set u timer, tout, timer+1, steps+1)`
    have hrun :=
      hfold childEdges hce_valid hce_nodup [] (tin.set u timer) tout (timer + 1) (steps + 1)
      List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
      (by simp [htin]) htout (by simp)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some])
      (fun v hvu _ => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hvu),
          ← List.getD_eq_getElem?_getD]
        exact ⟨rfl, rfl⟩)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    rcases hfr : childEdges.foldl
        (fun acc edge =>
          let (ordAcc, tIn, tOut, tm, st) := acc
          let (cOrd, tIn', tOut', tm', st') :=
            eulerDFSAux edges edgeStart fuel edge.2.2 tIn tOut tm st
          (ordAcc ++ cOrd, tIn', tOut', tm', st'))
        ([], tin.set u timer, tout, timer + 1, steps + 1) with
      ⟨childOrd, tin2, tout2, timer2, steps2⟩
    rw [hfr] at hrun
    dsimp only at hrun
    have heuler_eq : eulerDFSAux edges edgeStart (fuel + 1) u tin tout timer steps =
        (u :: childOrd, tin2, tout2.set u timer2, timer2, steps2 + 1) := by
      unfold eulerDFSAux
      dsimp only
      change (let (childOrd, tin2, tout2, timer2, steps2) :=
        childEdges.foldl _ ([], tin.set u timer, tout, timer + 1, steps + 1)
        (u :: childOrd, tin2, tout2.set u timer2, timer2, steps2 + 1)) = _
      rw [hfr]
    dsimp only
    rw [heuler_eq]
    dsimp only
    obtain ⟨f_nd, f_mem, f_il, f_ol, f_tm, f_st, f_u, f_pres, f_idx, f_rng, f_anc⟩ := hrun
    have hu_notin_ch : u ∉ childOrd := by
      intro hmu
      rcases (f_mem u).mp hmu with hnil | ⟨ce, hce, _, ha⟩
      · simp at hnil
      · obtain ⟨hce1, hceN, hcep⟩ := hce_valid ce hce
        have hd_ce : depth.getD ce.2.2 0 = depth.getD u 0 + 1 := by
          have := (ht.2.2.1 ce.2.2 hceN (by omega)).2; rwa [hcep] at this
        have := (depth_le_of_isTreeAnc ht hu ha).1
        omega
    have hmem_all : ∀ v, v ∈ u :: childOrd ↔ v < N ∧ IsTreeAnc parent u v := by
      intro v
      rw [List.mem_cons, f_mem]
      simp only [List.not_mem_nil, false_or]
      constructor
      · rintro (rfl | ⟨ce, hce, hvN, hva⟩)
        · exact ⟨hu, IsTreeAnc.refl _⟩
        · obtain ⟨hce1, _, hcep⟩ := hce_valid ce hce
          exact ⟨hvN, (IsTreeAnc.step (by omega) (hcep.symm ▸ IsTreeAnc.refl u)).trans hva⟩
      · rintro ⟨hvN, ha⟩
        cases ha with
        | refl => exact Or.inl rfl
        | step hw hpar =>
          right
          -- Walk up from `v` to the child of `u` on the path `u ⇝ v`
          have hex_child : ∀ z, z < N → z ≠ u → IsTreeAnc parent u z →
              ∃ c, c < N ∧ c ≠ 0 ∧ parent.getD c 0 = u ∧ IsTreeAnc parent c z := by
            intro z hz hne hz_a
            induction hz_a with
            | refl => exact absurd rfl hne
            | @step z' hz' hp ihz =>
              by_cases hpu : parent.getD z' 0 = u
              · exact ⟨z', hz, hz', hpu, IsTreeAnc.refl z'⟩
              · obtain ⟨c, hcN, hc0, hcp, hca⟩ := ihz (ht.2.2.1 z' hz hz').1 hpu
                exact ⟨c, hcN, hc0, hcp, IsTreeAnc.step hz' hca⟩
          have hvne : v ≠ u := by
            intro heq; subst heq
            have h1 := (depth_le_of_isTreeAnc ht (ht.2.2.1 v hvN hw).1 hpar).1
            have h2 := (ht.2.2.1 v hvN hw).2
            omega
          obtain ⟨c, hcN, hc0, hcp, hca⟩ := hex_child v hvN hvne (IsTreeAnc.step hw hpar)
          obtain ⟨ce, hce_m, hce_eq⟩ := ht.2.2.2.2.2.2.1 c hcN hc0
          rw [hcp] at hce_m
          exact ⟨ce, hce_m, hvN, hce_eq ▸ hca⟩
    have hset_self : (tout2.set u timer2).getD u 0 = timer2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
    have hset_ne : ∀ v, v ≠ u → (tout2.set u timer2).getD v 0 = tout2.getD v 0 := fun v hne => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne),
        ← List.getD_eq_getElem?_getD]
    refine ⟨List.nodup_cons.mpr ⟨hu_notin_ch, f_nd⟩, hmem_all, f_il, by simp [f_ol],
      by simp [f_tm]; omega, by simp at f_st ⊢; omega, ?_, ?_, ?_, ?_⟩
    · intro v hnot
      rw [List.mem_cons, not_or] at hnot
      rw [hset_ne v hnot.1]
      exact f_pres v hnot.1 hnot.2
    · intro idx hidx
      cases idx with
      | zero => simpa using f_u
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [f_idx k (by simpa using hidx)]
        omega
    · intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hvc
      · rw [f_u, hset_self]; omega
      · have hvu : v ≠ u := fun heq => hu_notin_ch (heq ▸ hvc)
        rw [hset_ne v hvu]
        obtain ⟨r1, r2, r3⟩ := f_rng v hvc
        exact ⟨by omega, r2, r3⟩
    · intro v hv w hw
      rw [List.mem_cons] at hv hw
      rcases hv with hvu | hvc <;> rcases hw with hwu | hwc
      · subst hvu hwu
        rw [f_u, hset_self]
        exact ⟨fun _ => by omega, fun _ => IsTreeAnc.refl _⟩
      · subst hvu
        rw [f_u, hset_self]
        obtain ⟨rw1, rw2, rw3⟩ := f_rng w hwc
        have hwa : IsTreeAnc parent v w := ((hmem_all w).mp (List.mem_cons_of_mem v hwc)).2
        exact ⟨fun _ => by omega, fun _ => hwa⟩
      · subst hwu
        have hvu : v ≠ w := fun heq => hu_notin_ch (heq ▸ hvc)
        rw [f_u, hset_ne v hvu]
        obtain ⟨rv1, _, _⟩ := f_rng v hvc
        constructor
        · intro hvu_anc
          exfalso
          have huv := ((hmem_all v).mp (List.mem_cons_of_mem w hvc)).2
          have hd1 := (depth_le_of_isTreeAnc ht hu hvu_anc).2 hvu
          have hd2 := (depth_le_of_isTreeAnc ht ((hmem_all v).mp (List.mem_cons_of_mem w hvc)).1
            huv).2 (Ne.symm hvu)
          omega
        · intro h; omega
      · have hvu : v ≠ u := fun heq => hu_notin_ch (heq ▸ hvc)
        rw [hset_ne v hvu]
        exact f_anc v hvc w hwc

/-- Complete specification of `computeEulerTour`:
- `order` is a permutation of `List.range N` (`Nodup`, length `N`),
- `tin` and `tout` have length `N` with `order[tin[u]] = u`,
- `O(1)` ancestor/descendant test: `IsTreeAnc parent u v ↔ tin[u] ≤ tin[v] ∧ tin[v] < tout[u]`,
- Linear time `steps = 2 * N` (`O(N)`). -/
theorem computeEulerTour_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    let et := computeEulerTour edges edgeStart N
    et.order.length = N ∧
    et.order.Nodup ∧
    (∀ v, v ∈ et.order ↔ v < N) ∧
    et.tin.length = N ∧ et.tout.length = N ∧
    (∀ u < N, et.tin.getD u 0 < et.tout.getD u 0 ∧ et.tout.getD u 0 ≤ N) ∧
    (∀ idx < N, et.tin.getD (et.order.getD idx 0) 0 = idx) ∧
    (∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔
        et.tin.getD u 0 ≤ et.tin.getD v 0 ∧ et.tin.getD v 0 < et.tout.getD u 0) ∧
    et.steps = 2 * N := by
  have hNpos : N ≠ 0 := by have := ht.1; omega
  have hspec := eulerDFSAux_spec ht N 0 (List.replicate N 0) (List.replicate N 0) 0 0
    (by omega) (by omega) List.length_replicate List.length_replicate
  rcases hcall : eulerDFSAux edges edgeStart N 0 (List.replicate N 0) (List.replicate N 0) 0 0 with
    ⟨ord, tin, tout, tm, st⟩
  rw [hcall] at hspec
  dsimp only at hspec
  obtain ⟨hnd, hmem, htl, hol, htm, hst, _, hidx, hrng, hanc⟩ := hspec
  have hmem_lt : ∀ v, v ∈ ord ↔ v < N := fun v => by
    rw [hmem]
    exact ⟨fun h => h.1, fun hv =>
      ⟨hv, root_isTreeAnc ht N v hv (by have := ht.2.2.2.1 v hv; omega)⟩⟩
  have hord_len : ord.length = N := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ord.toFinset = Finset.range N := by
      ext v; simp [hmem_lt]
    rw [hset, Finset.card_range]
  have het_eq : computeEulerTour edges edgeStart N =
      { order := ord, tin := tin, tout := tout, steps := st } := by
    unfold computeEulerTour
    simp only [hNpos, ↓reduceIte]
    rw [hcall]
  rw [het_eq]
  dsimp only
  refine ⟨hord_len, hnd, hmem_lt, htl, hol, ?_, ?_, ?_, by omega⟩
  · intro u hu
    obtain ⟨_, r2, r3⟩ := hrng u ((hmem_lt u).mpr hu)
    exact ⟨r2, by omega⟩
  · intro idx hidx'
    have hget : ord.getD idx 0 = ord[idx]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget, hidx idx (by omega), Nat.zero_add]
  · intro u hu v hv
    exact hanc u ((hmem_lt u).mpr hu) v ((hmem_lt v).mpr hv)

end EulerTour

end

end Papers.arxiv_2106_01595
