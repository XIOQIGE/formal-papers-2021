module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.MergeSort
public import Papers.arxiv_2106_14169.WordRAMGraph

/-!
# Greedy Heuristic Specification and Invariants for Reduction Rule 3.3 (Lemma 3.5)

This module defines the pure functional specification of the greedy `O(n log n + m)` algorithm
for **Reduction Rule 3.3 (`rr:d-deg`)** described in the proof of **Lemma 3.5**
(`lemma:rr-time`, `main.tex:823-851`) and proves all of its mathematical and combinatorial
invariants independently of the Word-RAM implementation (`DDegAlg.lean`):

1. **Sorting by `scd_nbr`**: vertices are ordered by `secondNeighborhoodSum G.toSimpleGraph v`
   via stable merge sort (`zOrder G`), matching `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`.
2. **Lazy bucket queue for max blue degree**: each blue vertex `v` is pushed into bucket
   `|N(v) ∩ V_b|`; whenever a vertex `w` moves from `V_b` to `V_r`, every neighbor `y ∈ N(w)`
   decrements `blueDeg[y]` and is pushed into its new bucket. Scanning buckets downward from
   `n - 1` to `0` always selects the remaining eligible vertex `x` maximizing `|N(x) ∩ V_b|`.
3. **Pruned sorted list for min `scd_nbr` image `z`**: scanning `zList` skips at most
   `|N[x]| = deg(x) + 1` live vertices and permanently unlinks dead (`availZ = false`) vertices,
   selecting the eligible non-neighbor `z ∉ N[x]` with minimum `scd_nbr(z)`.
4. **Correctness, non-triviality, and maximality**: the final output `(X, ψ, V_b', V_r')`
   satisfies `IsValidDDegWitness`, yields `reduceDDeg G.toBlueRedGraph X`, is inclusion-maximal
   on `V_b'`, and is guaranteed **nonempty** (`X ≠ ∅`) whenever `V_b` contains any non-adjacent
   pair of distinct vertices.

## Main definitions

* `Papers.arxiv_2106_14169.zOrder`: stable `scd_nbr`-sorted permutation of `Fin G.n`.
* `Papers.arxiv_2106_14169.findAndPruneZ`: pruned scan selecting minimum-`scd_nbr` valid `z`.
* `Papers.arxiv_2106_14169.DDegState`, `Papers.arxiv_2106_14169.dDegInit`,
  `Papers.arxiv_2106_14169.dDegStep`, `Papers.arxiv_2106_14169.dDegFinal`,
  `Papers.arxiv_2106_14169.dDegWords`: greedy algorithm state machine and `3n`-word output.
* `Papers.arxiv_2106_14169.DDegInv`: complete state invariant.

## Main results

* `Papers.arxiv_2106_14169.perm_eq_zOrder_map_val`: bridge from `MergeSort.mergeSortPerm`.
* `Papers.arxiv_2106_14169.dDegInv_init`, `Papers.arxiv_2106_14169.dDegStep_inv`,
  `Papers.arxiv_2106_14169.dDegFinal_inv_and_done`: invariant preservation and termination.
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.Algorithms.WordRAM.MergeSort

/-! ### Stable `scd_nbr` Ordering and Pruned `z`-Scan -/

section ZOrder

/-- `scd_nbr` key list `[scd_nbr(0), …, scd_nbr(n - 1)]` fed into `MergeSort.mergeSortPerm`. -/
@[expose] def scdKeyList (G : CSRBlueRedGraph) : List ℕ :=
  (List.finRange G.n).map fun v => secondNeighborhoodSum G.toSimpleGraph v

theorem length_scdKeyList (G : CSRBlueRedGraph) : (scdKeyList G).length = G.n := by
  simp [scdKeyList]

theorem getD_scdKeyList (G : CSRBlueRedGraph) (v : Fin G.n) :
    (scdKeyList G).getD v.val 0 = secondNeighborhoodSum G.toSimpleGraph v := by
  simp [scdKeyList, List.getD_eq_getElem?_getD, v.isLt]

theorem getElem_scdKeyList (G : CSRBlueRedGraph) (i : ℕ) (hi : i < (scdKeyList G).length) :
    (scdKeyList G)[i] =
      secondNeighborhoodSum G.toSimpleGraph ⟨i, by simpa [length_scdKeyList] using hi⟩ := by
  simp [scdKeyList]

/-- Vertices of `G` stably sorted in non-decreasing order of `secondNeighborhoodSum`. -/
@[expose] def zOrder (G : CSRBlueRedGraph) : List (Fin G.n) :=
  (List.finRange G.n).mergeSort fun a b =>
    decide (secondNeighborhoodSum G.toSimpleGraph a ≤ secondNeighborhoodSum G.toSimpleGraph b)

theorem zOrder_perm (G : CSRBlueRedGraph) : (zOrder G).Perm (List.finRange G.n) :=
  List.mergeSort_perm _ _

theorem zOrder_nodup (G : CSRBlueRedGraph) : (zOrder G).Nodup :=
  (zOrder_perm G).nodup_iff.mpr (List.nodup_finRange G.n)

theorem length_zOrder (G : CSRBlueRedGraph) : (zOrder G).length = G.n := by
  simpa using (zOrder_perm G).length_eq

theorem mem_zOrder (G : CSRBlueRedGraph) (v : Fin G.n) : v ∈ zOrder G :=
  (zOrder_perm G).mem_iff.mpr (List.mem_finRange v)

theorem zOrder_pairwise (G : CSRBlueRedGraph) :
    (zOrder G).Pairwise fun a b =>
      secondNeighborhoodSum G.toSimpleGraph a ≤ secondNeighborhoodSum G.toSimpleGraph b := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Fin G.n =>
      decide (secondNeighborhoodSum G.toSimpleGraph a ≤ secondNeighborhoodSum G.toSimpleGraph b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (List.finRange G.n)
  exact h.imp fun {a b} hab => by simpa using hab

/-- Bridge from `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm_exec`: any permutation `perm`
of `List.range G.n` ordered by `StableKeyOrder (scdKeyList G)` maps directly to `zOrder G`. -/
theorem perm_eq_zOrder_map_val (G : CSRBlueRedGraph) {perm : List ℕ}
    (hperm : perm.Perm (List.range G.n))
    (hpw : perm.Pairwise (StableKeyOrder (scdKeyList G))) :
    perm = (zOrder G).map Fin.val := by
  have hfm := filterMap_getElem?_eq_mergeSort (List.finRange G.n)
    (fun v => secondNeighborhoodSum G.toSimpleGraph v)
    (by simpa using hperm) hpw
  have hbound : ∀ i ∈ perm, i < G.n := fun i hi => List.mem_range.mp (hperm.subset hi)
  have hmap : (perm.filterMap ((List.finRange G.n)[·]?)).map Fin.val = perm := by
    clear hfm hperm hpw
    induction perm with
    | nil => rfl
    | cons a as ih =>
      have ha : a < G.n := hbound a List.mem_cons_self
      have hget : (List.finRange G.n)[a]? = some ⟨a, ha⟩ := by
        rw [List.getElem?_eq_getElem (by simpa using ha)]
        simp
      simp only [List.filterMap_cons, hget, List.map_cons]
      exact congrArg (a :: ·) (ih fun i hi => hbound i (List.mem_cons_of_mem a hi))
  rw [← hmap, hfm, zOrder]

/-- Scan `L` for the first element with `availZ z = true` and `blocked z = false`, unlinking all
dead (`availZ z = false`) elements encountered along the way while preserving skipped live
elements in order. -/
@[expose] def findAndPruneZ {n : ℕ} (availZ blocked : Fin n → Bool) :
    List (Fin n) → Option (Fin n) × List (Fin n)
  | [] => (none, [])
  | z :: rest =>
      if availZ z = false then
        findAndPruneZ availZ blocked rest
      else if blocked z = true then
        let r := findAndPruneZ availZ blocked rest
        (r.1, z :: r.2)
      else
        (some z, z :: rest)

theorem findAndPruneZ_cons {n : ℕ} (availZ blocked : Fin n → Bool) (z : Fin n)
    (rest : List (Fin n)) :
    findAndPruneZ availZ blocked (z :: rest) =
      if availZ z = false then findAndPruneZ availZ blocked rest
      else if blocked z = true then
        let r := findAndPruneZ availZ blocked rest; (r.1, z :: r.2)
      else (some z, z :: rest) := rfl

theorem findAndPruneZ_sublist {n : ℕ} (availZ blocked : Fin n → Bool) (L : List (Fin n)) :
    (findAndPruneZ availZ blocked L).2.Sublist L := by
  induction L with
  | nil => exact List.Sublist.slnil
  | cons z rest ih =>
    unfold findAndPruneZ
    split_ifs
    · exact ih.trans (List.sublist_cons_self z rest)
    · exact List.Sublist.cons_cons z ih
    · exact List.Sublist.refl _

theorem findAndPruneZ_mem_of_avail {n : ℕ} (availZ blocked : Fin n → Bool) (L : List (Fin n))
    {z : Fin n} (hz : availZ z = true) :
    z ∈ (findAndPruneZ availZ blocked L).2 ↔ z ∈ L := by
  induction L with
  | nil => simp [findAndPruneZ]
  | cons a rest ih =>
    unfold findAndPruneZ
    split_ifs with h1 h2
    · have hza : z ≠ a := fun h => by subst h; simp [h1] at hz
      simpa [hza] using ih
    · simp only [List.mem_cons, ih]
    · simp

theorem findAndPruneZ_some {n : ℕ} {availZ blocked : Fin n → Bool} {L : List (Fin n)} {z : Fin n}
    (h : (findAndPruneZ availZ blocked L).1 = some z) :
    z ∈ L ∧ availZ z = true ∧ blocked z = false := by
  induction L with
  | nil => simp [findAndPruneZ] at h
  | cons a rest ih =>
    unfold findAndPruneZ at h
    split_ifs at h with h1 h2
    · obtain ⟨hm, ha, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, ha, hb⟩
    · obtain ⟨hm, ha, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, ha, hb⟩
    · injection h with hza
      subst hza
      have ha : availZ a = true := by cases hv : availZ a <;> simp_all
      have hb : blocked a = false := by cases hv : blocked a <;> simp_all
      exact ⟨List.mem_cons_self, ha, hb⟩

/-- Optimality of `findAndPruneZ`: when `L` is sorted by `key`, any returned `z` achieves the
minimum `key z` over all elements `w ∈ L` with `availZ w = true` and `blocked w = false`. -/
theorem findAndPruneZ_some_min {n : ℕ} {availZ blocked : Fin n → Bool} {key : Fin n → ℕ}
    {L : List (Fin n)} (hsort : L.Pairwise fun a b => key a ≤ key b) {z : Fin n}
    (h : (findAndPruneZ availZ blocked L).1 = some z) :
    ∀ w ∈ L, availZ w = true → blocked w = false → key z ≤ key w := by
  induction L with
  | nil => simp [findAndPruneZ] at h
  | cons a rest ih =>
    obtain ⟨ha_rest, hrest⟩ := List.pairwise_cons.mp hsort
    unfold findAndPruneZ at h
    split_ifs at h with h1 h2
    · intro w hw haw hbw
      rcases List.mem_cons.mp hw with rfl | hwr
      · simp [h1] at haw
      · exact ih hrest h w hwr haw hbw
    · intro w hw haw hbw
      rcases List.mem_cons.mp hw with rfl | hwr
      · simp [h2] at hbw
      · exact ih hrest h w hwr haw hbw
    · injection h with hza
      subst hza
      intro w hw _ _
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact le_rfl
      · exact ha_rest w hwr

theorem findAndPruneZ_none {n : ℕ} {availZ blocked : Fin n → Bool} {L : List (Fin n)}
    (h : (findAndPruneZ availZ blocked L).1 = none) :
    ∀ z ∈ L, availZ z = true → blocked z = true := by
  induction L with
  | nil => intro z hz; simp at hz
  | cons a rest ih =>
    unfold findAndPruneZ at h
    split_ifs at h with h1 h2
    · intro z hz haz
      rcases List.mem_cons.mp hz with rfl | hzr
      · simp [h1] at haz
      · exact ih h z hzr haz
    · intro z hz haz
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact h2
      · exact ih h z hzr haz

end ZOrder

/-! ### Greedy State Machine and Invariants -/

section GreedyMachine

/-- Pure functional state of the greedy `O(n log n + m)` algorithm for Reduction Rule 3.3. -/
structure DDegState (n : ℕ) where
  /-- Current blue vertices (`V_b \ N[X]`). -/
  blue : Fin n → Bool
  /-- Selected set `X`. -/
  inX : Fin n → Bool
  /-- Assigned witness `ψ(x)` (valid when `inX x = true`, `0` otherwise). -/
  psi : Fin n → ℕ
  /-- Vertices still eligible to be picked into `X`. -/
  availX : Fin n → Bool
  /-- Vertices still eligible to be chosen as an image `z = ψ(x)`. -/
  availZ : Fin n → Bool
  /-- Vertices in `⋃_{x ∈ X} N[ψ(x)]`. -/
  inNz : Fin n → Bool
  /-- Exact current blue-neighborhood degree `|N(v) ∩ V_b|` for every vertex `v`. -/
  blueDeg : Fin n → ℕ
  /-- Lazy degree buckets (stacks of vertices pushed when their `blueDeg` reached `d`). -/
  buckets : Fin n → List (Fin n)
  /-- Active maximum bucket index `+ 1` (`0` means all buckets exhausted). -/
  curDegPlusOne : ℕ
  /-- Remaining subsequence of `zOrder G` containing every vertex with `availZ z = true`. -/
  zList : List (Fin n)

/-- Exact current count of blue neighbors `|{u ∈ adj v | blue u = true}|`. -/
@[expose] def blueDegOf (G : CSRBlueRedGraph) (blue : Fin G.n → Bool) (v : Fin G.n) : ℕ :=
  ((G.adj v).filter fun u => blue u).length

theorem blueDegOf_lt_n (G : CSRBlueRedGraph) (blue : Fin G.n → Bool) (v : Fin G.n) :
    blueDegOf G blue v < G.n := by
  have h1 : blueDegOf G blue v ≤ (G.adj v).length := List.length_filter_le _ _
  have hsub : (G.adj v).toFinset ⊆ Finset.univ.erase v := by
    intro w hw
    rw [List.mem_toFinset] at hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
    rintro rfl
    exact G.loopless w hw
  have h2 : (G.adj v).length ≤ G.n - 1 := by
    rw [← List.toFinset_card_of_nodup (G.nodup v)]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hpos : 0 < G.n := Fin.pos v
  omega

/-- Initial greedy state before running the main bucket loop: every blue vertex `v` is pushed
into bucket `blueDegOf G G.blue v` (in reverse order `0, …, n - 1` onto stack heads). -/
@[expose] def dDegInit (G : CSRBlueRedGraph) : DDegState G.n :=
  let initDeg := fun v => blueDegOf G G.blue v
  let initBuckets : Fin G.n → List (Fin G.n) :=
    (List.finRange G.n).foldl
      (fun b v =>
        if G.blue v = true then
          let d : Fin G.n := ⟨initDeg v, blueDegOf_lt_n G G.blue v⟩
          Function.update b d (v :: b d)
        else b)
      (fun _ => [])
  { blue := G.blue
    inX := fun _ => false
    psi := fun _ => 0
    availX := G.blue
    availZ := G.blue
    inNz := fun _ => false
    blueDeg := initDeg
    buckets := initBuckets
    curDegPlusOne := G.n
    zList := zOrder G }

theorem dDegInit_inNz (G : CSRBlueRedGraph) (v : Fin G.n) : (dDegInit G).inNz v = false := rfl

theorem dDegInit_buckets (G : CSRBlueRedGraph) :
    (dDegInit G).buckets = (List.finRange G.n).foldl
      (fun b v => if G.blue v = true then
        let d : Fin G.n := ⟨blueDegOf G G.blue v, blueDegOf_lt_n G G.blue v⟩
        Function.update b d (v :: b d) else b) (fun _ => []) := rfl

/-- Decrement `blueDeg y` by `1` and push `y` onto its new bucket (used when a blue neighbor
`w ∈ adj y` turns red). -/
@[expose] def decBlueDegOne (n : ℕ) (st : DDegState n) (y : Fin n) : DDegState n :=
  let dNew := st.blueDeg y - 1
  if hd : dNew < n then
    let df : Fin n := ⟨dNew, hd⟩
    { st with
      blueDeg := Function.update st.blueDeg y dNew
      buckets := Function.update st.buckets df (y :: st.buckets df) }
  else
    { st with blueDeg := Function.update st.blueDeg y dNew }

theorem decBlueDegOne_of_lt {n : ℕ} {st : DDegState n} {y : Fin n} (hd : st.blueDeg y - 1 < n) :
    decBlueDegOne n st y =
      { st with
        blueDeg := Function.update st.blueDeg y (st.blueDeg y - 1)
        buckets := Function.update st.buckets ⟨st.blueDeg y - 1, hd⟩
          (y :: st.buckets ⟨st.blueDeg y - 1, hd⟩) } := by
  dsimp only [decBlueDegOne]; rw [dite_eq_left_of_eq_true (eq_true hd)]

/-- Turn vertex `w` from blue to red (if currently blue), clearing `availX w`/`availZ w` and
updating `blueDeg` and buckets of every neighbor `y ∈ adj w`. -/
@[expose] def turnRedOne (G : CSRBlueRedGraph) (st : DDegState G.n) (w : Fin G.n) :
    DDegState G.n :=
  if st.blue w = true then
    let st1 : DDegState G.n :=
      { st with
        blue := Function.update st.blue w false
        availX := Function.update st.availX w false
        availZ := Function.update st.availZ w false }
    (G.adj w).foldl (decBlueDegOne G.n) st1
  else
    st

theorem turnRedOne_of_false {G : CSRBlueRedGraph} {st : DDegState G.n} {w : Fin G.n}
    (h : st.blue w = false) : turnRedOne G st w = st := by simp [turnRedOne, h]

theorem turnRedOne_of_true {G : CSRBlueRedGraph} {st : DDegState G.n} {w : Fin G.n}
    (h : st.blue w = true) :
    turnRedOne G st w = (G.adj w).foldl (decBlueDegOne G.n)
      { st with blue := Function.update st.blue w false
                availX := Function.update st.availX w false
                availZ := Function.update st.availZ w false } := by simp [turnRedOne, h]

/-- Commit `N[x]` (`x :: adj x`) to red when `x` is added to `X`. -/
@[expose] def commitX (G : CSRBlueRedGraph) (st : DDegState G.n) (x : Fin G.n) :
    DDegState G.n :=
  (x :: G.adj x).foldl (turnRedOne G) st

theorem commitX_eq (G : CSRBlueRedGraph) (st : DDegState G.n) (x : Fin G.n) :
    commitX G st x = (G.adj x).foldl (turnRedOne G) (turnRedOne G st x) := rfl

/-- Mark vertex `u ∈ N[z]` unavailable for `X`/`Z` and, if `u` is newly entering `inNz`, mark
every neighbor `w ∈ adj u` unavailable for `Z`. -/
@[expose] def markNzOne (G : CSRBlueRedGraph) (st : DDegState G.n) (u : Fin G.n) :
    DDegState G.n :=
  let st1 : DDegState G.n :=
    { st with
      availX := Function.update st.availX u false
      availZ := Function.update st.availZ u false }
  if st1.inNz u = false then
    let st2 := { st1 with inNz := Function.update st1.inNz u true }
    (G.adj u).foldl
      (fun s w => { s with availZ := Function.update s.availZ w false })
      st2
  else
    st1

theorem markNzOne_of_false {G : CSRBlueRedGraph} {st : DDegState G.n} {u : Fin G.n}
    (h : st.inNz u = false) :
    markNzOne G st u = (G.adj u).foldl
      (fun s w => { s with availZ := Function.update s.availZ w false })
      { st with availX := Function.update st.availX u false
                availZ := Function.update st.availZ u false
                inNz := Function.update st.inNz u true } := by simp [markNzOne, h]

/-- Commit `N[z]` (`z :: adj z`) when `z = ψ(x)` is chosen. -/
@[expose] def commitZ (G : CSRBlueRedGraph) (st : DDegState G.n) (z : Fin G.n) :
    DDegState G.n :=
  (z :: G.adj z).foldl (markNzOne G) st

theorem commitZ_eq (G : CSRBlueRedGraph) (st : DDegState G.n) (z : Fin G.n) :
    commitZ G st z = (G.adj z).foldl (markNzOne G) (markNzOne G st z) := rfl

/-- One iteration of the outer bucket-queue greedy loop. -/
@[expose] def dDegStep (G : CSRBlueRedGraph) (st : DDegState G.n) : DDegState G.n :=
  if h : 0 < st.curDegPlusOne ∧ st.curDegPlusOne ≤ G.n then
    let d : Fin G.n := ⟨st.curDegPlusOne - 1, by omega⟩
    match st.buckets d with
    | [] => { st with curDegPlusOne := st.curDegPlusOne - 1 }
    | x :: rest =>
      let st1 := { st with buckets := Function.update st.buckets d rest }
      if st1.availX x = true ∧ st1.blueDeg x = d.val then
        let st2 := { st1 with availX := Function.update st1.availX x false }
        let res := findAndPruneZ st2.availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) st2.zList
        let st3 := { st2 with zList := res.2 }
        match res.1 with
        | none => st3
        | some z =>
          let st4 :=
            { st3 with
              inX := Function.update st3.inX x true
              psi := Function.update st3.psi x z.val }
          commitZ G (commitX G st4 x) z
      else
        st1
  else
    st

theorem dDegStep_of_zero {G : CSRBlueRedGraph} {st : DDegState G.n} (h0 : st.curDegPlusOne = 0) :
    dDegStep G st = st := by unfold dDegStep; split_ifs <;> [omega; rfl]

theorem dDegStep_of_nil {G : CSRBlueRedGraph} {st : DDegState G.n}
    (h : 0 < st.curDegPlusOne ∧ st.curDegPlusOne ≤ G.n)
    (hb : st.buckets ⟨st.curDegPlusOne - 1, by omega⟩ = []) :
    dDegStep G st = { st with curDegPlusOne := st.curDegPlusOne - 1 } := by
  unfold dDegStep; rw [dite_eq_left_of_eq_true (eq_true h)]; dsimp only; rw [hb]

theorem dDegStep_of_cons {G : CSRBlueRedGraph} {st : DDegState G.n}
    (h : 0 < st.curDegPlusOne ∧ st.curDegPlusOne ≤ G.n) {x : Fin G.n} {rest : List (Fin G.n)}
    (hb : st.buckets ⟨st.curDegPlusOne - 1, by omega⟩ = x :: rest) :
    let d : Fin G.n := ⟨st.curDegPlusOne - 1, by omega⟩
    let st1 := { st with buckets := Function.update st.buckets d rest }
    dDegStep G st = if st1.availX x = true ∧ st1.blueDeg x = d.val then
      let st2 := { st1 with availX := Function.update st1.availX x false }
      let res := findAndPruneZ st2.availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) st2.zList
      let st3 := { st2 with zList := res.2 }
      match res.1 with
      | none => st3
      | some z => commitZ G (commitX G { st3 with
          inX := Function.update st3.inX x true
          psi := Function.update st3.psi x z.val } x) z
    else st1 := by
  unfold dDegStep; rw [dite_eq_left_of_eq_true (eq_true h)]; dsimp only; rw [hb]

/-- Sufficient iteration budget `2 * n + 2 * twoM` guaranteeing `curDegPlusOne = 0`. -/
@[expose] def dDegFuel (G : CSRBlueRedGraph) : ℕ := 2 * G.n + 2 * G.twoM

/-- Final state of the greedy `2`-approximate reduction algorithm. -/
@[expose] def dDegFinal (G : CSRBlueRedGraph) : DDegState G.n :=
  (dDegStep G)^[dDegFuel G] (dDegInit G)

theorem dDegFinal_eq (G : CSRBlueRedGraph) :
    dDegFinal G = (dDegStep G)^[dDegFuel G] (dDegInit G) := rfl

/-- Selected vertex set `X` produced by `dDegFinal G`. -/
@[expose] def dDegX (G : CSRBlueRedGraph) : Finset (Fin G.n) :=
  Finset.univ.filter fun v => (dDegFinal G).inX v = true

theorem mem_dDegX (G : CSRBlueRedGraph) (v : Fin G.n) :
    v ∈ dDegX G ↔ (dDegFinal G).inX v = true := by simp [dDegX]

/-- Witness function `ψ : Fin G.n → Fin G.n` produced by `dDegFinal G`. -/
@[expose] def dDegPsi (G : CSRBlueRedGraph) (v : Fin G.n) : Fin G.n :=
  if h : (dDegFinal G).psi v < G.n then ⟨(dDegFinal G).psi v, h⟩ else v

/-- Reduced blue-red graph produced by `dDegFinal G`. -/
@[expose] def dDegGraph (G : CSRBlueRedGraph) : BlueRedGraph (Fin G.n) :=
  BlueRedGraph.ofBlue G.toSimpleGraph
    (Finset.univ.filter fun v => (dDegFinal G).blue v = true)

theorem dDegGraph_graph (G : CSRBlueRedGraph) : (dDegGraph G).graph = G.toSimpleGraph := rfl

theorem dDegGraph_blue (G : CSRBlueRedGraph) :
    (dDegGraph G).blue = Finset.univ.filter fun v => (dDegFinal G).blue v = true := rfl

theorem dDegGraph_red (G : CSRBlueRedGraph) :
    (dDegGraph G).red = Finset.univ \ (Finset.univ.filter fun v => (dDegFinal G).blue v = true) :=
  rfl

/-- Output word list `[blue'[0..n-1], X[0..n-1], psi[0..n-1]]` of length `3 * G.n`. -/
@[expose] def dDegWords (G : CSRBlueRedGraph) : List ℕ :=
  (List.finRange G.n).map (fun v => ((dDegFinal G).blue v).toNat) ++
    (List.finRange G.n).map (fun v => ((dDegFinal G).inX v).toNat) ++
    (List.finRange G.n).map (fun v => (dDegFinal G).psi v)

theorem length_dDegWords (G : CSRBlueRedGraph) : (dDegWords G).length = 3 * G.n := by
  simp [dDegWords]; omega

theorem dDegWords_take (G : CSRBlueRedGraph) :
    (dDegWords G).take G.n = (List.finRange G.n).map (fun v => ((dDegFinal G).blue v).toNat) := by
  simp only [dDegWords, List.append_assoc]; rw [List.take_left' (by simp)]

theorem getElem_dDegWords_blue (G : CSRBlueRedGraph) {i : ℕ} (hi : i < G.n) :
    (dDegWords G)[i]'(by rw [length_dDegWords]; omega) = ((dDegFinal G).blue ⟨i, hi⟩).toNat := by
  simp only [dDegWords]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp

theorem getElem_dDegWords_inX (G : CSRBlueRedGraph) {i : ℕ} (hi : G.n ≤ i) (hi2 : i < 2 * G.n) :
    (dDegWords G)[i]'(by rw [length_dDegWords]; omega) =
      ((dDegFinal G).inX ⟨i - G.n, by omega⟩).toNat := by
  simp only [dDegWords]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp

theorem getElem_dDegWords_psi (G : CSRBlueRedGraph) {i : ℕ} (hi : 2 * G.n ≤ i) (hi3 : i < 3 * G.n) :
    (dDegWords G)[i]'(by rw [length_dDegWords]; omega) =
      (dDegFinal G).psi ⟨i - 2 * G.n, by omega⟩ := by
  simp only [dDegWords]; rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_finRange]
  congr 1; apply Fin.ext; simp only [Fin.val_cast]; omega

/-- Termination measure decreasing strictly on every active `dDegStep`. -/
@[expose] def dDegMeasure (G : CSRBlueRedGraph) (st : DDegState G.n) : ℕ :=
  st.curDegPlusOne + (∑ d : Fin G.n, (st.buckets d).length) +
    2 * ∑ w : Fin G.n, if st.blue w then (G.adj w).length else 0

/-- Complete state invariant preserved from `dDegInit G` through every `dDegStep G`. -/
structure DDegInv (G : CSRBlueRedGraph) (st : DDegState G.n) : Prop where
  /-- `curDegPlusOne ≤ n`. -/
  cur_le : st.curDegPlusOne ≤ G.n
  /-- `blue` equals initial `V_b \ N[X]`. -/
  blue_eq : ∀ v, st.blue v = true ↔
    G.blue v = true ∧ ∀ x, st.inX x = true → v ≠ x ∧ v ∉ G.adj x
  /-- `X ⊆ V_b`. -/
  inX_blue : ∀ x, st.inX x = true → G.blue x = true
  /-- Every `x ∈ X` has a valid vertex index `psi x < n`. -/
  psi_lt : ∀ x, st.inX x = true → st.psi x < G.n
  /-- `psi x = 0` outside `X`. -/
  psi_zero : ∀ x, st.inX x = false → st.psi x = 0
  /-- `inNz u` holds iff `u ∈ ⋃_{x ∈ X} N[ψ(x)]`. -/
  inNz_eq : ∀ u, st.inNz u = true ↔
    ∃ x, st.inX x = true ∧ (u.val = st.psi x ∨ ∃ hz : st.psi x < G.n, u ∈ G.adj ⟨st.psi x, hz⟩)
  /-- `availZ z` holds iff `z` is currently blue and `N[z]` is disjoint from `inNz`. -/
  availZ_eq : ∀ z, st.availZ z = true ↔
    st.blue z = true ∧ st.inNz z = false ∧ ∀ u ∈ G.adj z, st.inNz u = false
  /-- `availX x = true` implies `x` is currently blue and not in `inNz`. -/
  availX_imp : ∀ x, st.availX x = true → st.blue x = true ∧ st.inNz x = false
  /-- Any currently blue `x` not in `inNz` whose `availX` is already `false` has no remaining
  available `z ∉ N[x]`. -/
  rejected_x : ∀ x, st.blue x = true → st.inNz x = false → st.availX x = false →
    ∀ z, st.availZ z = true → z = x ∨ z ∈ G.adj x
  /-- `blueDeg` equals the exact current count of blue neighbors for every vertex. -/
  blueDeg_eq : ∀ v, st.blueDeg v = blueDegOf G st.blue v
  /-- Every vertex with `availX v = true` sits in its exact degree bucket `< curDegPlusOne`. -/
  availX_in_bucket : ∀ v, st.availX v = true →
    st.blueDeg v < st.curDegPlusOne ∧
      ∃ h : st.blueDeg v < G.n, v ∈ st.buckets ⟨st.blueDeg v, h⟩
  /-- `zList` is a subsequence of `zOrder G` containing every `z` with `availZ z = true`. -/
  zList_sub : st.zList.Sublist (zOrder G)
  /-- Every vertex with `availZ z = true` still belongs to `zList`. -/
  availZ_mem_zList : ∀ z, st.availZ z = true → z ∈ st.zList
  /-- Current `(X, ψ)` satisfies `IsValidDDegWitness`. -/
  valid_witness :
    IsValidDDegWitness G.toBlueRedGraph
      (Finset.univ.filter fun x => st.inX x = true)
      (fun x => if h : st.psi x < G.n then ⟨st.psi x, h⟩ else x)

private theorem foldl_initBuckets_spec (G : CSRBlueRedGraph) (L : List (Fin G.n))
    (b₀ : Fin G.n → List (Fin G.n)) :
    let initDeg := fun v => blueDegOf G G.blue v
    let b := L.foldl
      (fun b v =>
        if G.blue v = true then
          let d : Fin G.n := ⟨initDeg v, blueDegOf_lt_n G G.blue v⟩
          Function.update b d (v :: b d)
        else b) b₀
    (∀ d, ∀ w ∈ b₀ d, w ∈ b d) ∧
    (∀ v ∈ L, G.blue v = true →
      v ∈ b ⟨initDeg v, blueDegOf_lt_n G G.blue v⟩) ∧
    (∑ d : Fin G.n, (b d).length) ≤ (∑ d : Fin G.n, (b₀ d).length) + L.length := by
  induction L generalizing b₀ with
  | nil => exact ⟨fun _ _ h => h, fun _ h => by simp at h, by simp⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    by_cases ha : G.blue a = true
    · simp only [ha, ↓reduceIte]
      let da : Fin G.n := ⟨blueDegOf G G.blue a, blueDegOf_lt_n G G.blue a⟩
      let b₁ := Function.update b₀ da (a :: b₀ da)
      obtain ⟨h1, h2, h3⟩ := ih b₁
      have hlen : (∑ d : Fin G.n, (b₁ d).length) = (∑ d : Fin G.n, (b₀ d).length) + 1 := by
        have hstep : ∀ d : Fin G.n,
            (b₁ d).length = (b₀ d).length + if d = da then 1 else 0 := by
          intro d
          by_cases hda : d = da
          · subst hda; simp [b₁]
          · simp [b₁, hda]
        calc (∑ d : Fin G.n, (b₁ d).length)
            = ∑ d : Fin G.n, ((b₀ d).length + if d = da then 1 else 0) :=
              Finset.sum_congr rfl fun d _ => hstep d
          _ = (∑ d : Fin G.n, (b₀ d).length) + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ da]; simp
      refine ⟨fun d w hw => h1 d w ?_, fun v hv hbv => ?_, ?_⟩
      · by_cases hda : d = da
        · subst hda; simp [b₁, hw]
        · simp [b₁, hda, hw]
      · rcases List.mem_cons.mp hv with rfl | hvr
        · exact h1 da v (by simp [b₁])
        · exact h2 v hvr hbv
      · dsimp only [b₁, da] at h3 hlen
        simp only [List.length_cons]; omega
    · have hfalse : G.blue a = false := by cases h : G.blue a <;> simp_all
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih b₀
      refine ⟨h1, fun v hv hbv => ?_, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hvr
        · exact absurd hbv ha
        · exact h2 v hvr hbv
      · exact Nat.le_trans h3 (by simp)

theorem dDegInv_init (G : CSRBlueRedGraph) : DDegInv G (dDegInit G) := by
  have hb := foldl_initBuckets_spec G (List.finRange G.n) (fun _ => [])
  refine
    { cur_le := le_rfl
      blue_eq := fun v => by simp [dDegInit]
      inX_blue := fun x hx => by simp [dDegInit] at hx
      psi_lt := fun x hx => by simp [dDegInit] at hx
      psi_zero := fun _ _ => rfl
      inNz_eq := fun u => by simp [dDegInit]
      availZ_eq := fun z => by simp [dDegInit]
      availX_imp := fun x hx => ⟨hx, rfl⟩
      rejected_x := fun x hx _ hax => by
        dsimp only [dDegInit] at hx hax
        rw [hx] at hax
        exact Bool.noConfusion hax
      blueDeg_eq := fun _ => rfl
      availX_in_bucket := fun v hv => by
        simp only [dDegInit] at hv ⊢
        refine ⟨blueDegOf_lt_n G G.blue v, blueDegOf_lt_n G G.blue v, ?_⟩
        exact hb.2.1 v (List.mem_finRange v) hv
      zList_sub := List.Sublist.refl _
      availZ_mem_zList := fun z _ => mem_zOrder G z
      valid_witness := by
        have hemp : (Finset.univ.filter fun x : Fin G.n => (dDegInit G).inX x = true) = ∅ := by
          ext x; simp [dDegInit]
        rw [hemp]
        exact ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
          by simp, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim⟩ }

theorem dDegMeasure_init_le (G : CSRBlueRedGraph) :
    dDegMeasure G (dDegInit G) ≤ dDegFuel G := by
  have hb := (foldl_initBuckets_spec G (List.finRange G.n) (fun _ => [])).2.2
  simp only [List.length_nil, Finset.sum_const_zero, zero_add, List.length_finRange] at hb
  have hsum : (∑ w : Fin G.n, if G.blue w then (G.adj w).length else 0) ≤ G.twoM := by
    rw [G.twoM_eq_sum_lengths]
    exact Finset.sum_le_sum fun w _ => by split_ifs <;> omega
  simp only [dDegMeasure, dDegInit, dDegFuel]
  omega

/-! ### Preservation Across `decBlueDegOne`, `turnRedOne`, `commitX`, `markNzOne`, `commitZ` -/

private theorem blueDegOf_update_false (G : CSRBlueRedGraph) (blue : Fin G.n → Bool)
    {w : Fin G.n} (hw : blue w = true) (y : Fin G.n) :
    blueDegOf G (Function.update blue w false) y =
      if y ∈ G.adj w then blueDegOf G blue y - 1 else blueDegOf G blue y := by
  unfold blueDegOf
  have hnodup := G.nodup y
  have hmem_iff : y ∈ G.adj w ↔ w ∈ G.adj y := G.symm w y
  by_cases hy : y ∈ G.adj w
  · simp only [hy, ↓reduceIte]
    have hwy : w ∈ G.adj y := hmem_iff.mp hy
    have hcard1 : ((G.adj y).filter fun u => blue u).length =
        (((G.adj y).toFinset).filter fun u => blue u = true).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _), List.toFinset_filter]
    have hcard2 : ((G.adj y).filter fun u => Function.update blue w false u).length =
        (((G.adj y).toFinset).filter fun u => Function.update blue w false u = true).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _), List.toFinset_filter]
    rw [hcard1, hcard2]
    have herase : (((G.adj y).toFinset).filter fun u => Function.update blue w false u = true) =
        (((G.adj y).toFinset).filter fun u => blue u = true).erase w := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_toFinset]
      by_cases huw : u = w
      · subst huw; simp
      · simp [huw]
    rw [herase, Finset.card_erase_of_mem (by simp [hwy, hw])]
  · simp only [hy, ↓reduceIte]
    have hnot : w ∉ G.adj y := fun h => hy (hmem_iff.mpr h)
    congr 1
    refine List.filter_congr fun u hu => ?_
    have huw : u ≠ w := fun h => hnot (h ▸ hu)
    simp [huw]

private theorem foldl_decBlueDegOne_spec {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup)
    (st : DDegState n) (hlt : ∀ y ∈ L, st.blueDeg y < n) :
    let st' := L.foldl (decBlueDegOne n) st
    st'.blue = st.blue ∧ st'.inX = st.inX ∧ st'.psi = st.psi ∧
    st'.availX = st.availX ∧ st'.availZ = st.availZ ∧ st'.inNz = st.inNz ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ y, st'.blueDeg y = if y ∈ L then st.blueDeg y - 1 else st.blueDeg y) ∧
    (∀ d v, v ∈ st.buckets d → v ∈ st'.buckets d) ∧
    (∀ y ∈ L, ∃ h : st'.blueDeg y < n, y ∈ st'.buckets ⟨st'.blueDeg y, h⟩) ∧
    (∑ d : Fin n, (st'.buckets d).length) = (∑ d : Fin n, (st.buckets d).length) + L.length := by
  induction L generalizing st with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp, fun _ _ h => h,
      fun _ h => by simp at h, by simp⟩
  | cons a rest ih =>
    obtain ⟨ha_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have ha_lt : st.blueDeg a < n := hlt a List.mem_cons_self
    have hd_lt : st.blueDeg a - 1 < n := by omega
    dsimp only [List.foldl_cons]
    set st1 := decBlueDegOne n st a
    have hst1_eq : st1 =
        { st with
          blueDeg := Function.update st.blueDeg a (st.blueDeg a - 1)
          buckets := Function.update st.buckets ⟨st.blueDeg a - 1, hd_lt⟩
            (a :: st.buckets ⟨st.blueDeg a - 1, hd_lt⟩) } := by
      simp [st1, decBlueDegOne, hd_lt]
    have hlt1 : ∀ y ∈ rest, st1.blueDeg y < n := fun y hy => by
      have hya : y ≠ a := fun h => ha_not (h ▸ hy)
      rw [hst1_eq]; simp [hya, hlt y (List.mem_cons_of_mem a hy)]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdeg, hmon, hmem, hsum⟩ := ih hnd_rest st1 hlt1
    have hsum1 : (∑ d : Fin n, (st1.buckets d).length) =
        (∑ d : Fin n, (st.buckets d).length) + 1 := by
      let da : Fin n := ⟨st.blueDeg a - 1, hd_lt⟩
      have hstep : ∀ d : Fin n,
          (st1.buckets d).length = (st.buckets d).length + if d = da then 1 else 0 := fun d => by
        rw [hst1_eq]
        by_cases hda : d = da
        · subst hda; simp [da]
        · simp [da, hda]
      calc (∑ d : Fin n, (st1.buckets d).length)
          = ∑ d : Fin n, ((st.buckets d).length + if d = da then 1 else 0) :=
            Finset.sum_congr rfl fun d _ => hstep d
        _ = (∑ d : Fin n, (st.buckets d).length) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ da]; simp
    refine ⟨by rw [h1, hst1_eq], by rw [h2, hst1_eq], by rw [h3, hst1_eq],
      by rw [h4, hst1_eq], by rw [h5, hst1_eq], by rw [h6, hst1_eq],
      by rw [h7, hst1_eq], by rw [h8, hst1_eq], ?_, ?_, ?_, ?_⟩
    · intro y
      rw [hdeg y, hst1_eq]
      by_cases hya : y = a
      · subst hya; simp [ha_not]
      · simp [hya]
    · intro d v hv
      refine hmon d v ?_
      rw [hst1_eq]
      by_cases hda : d = ⟨st.blueDeg a - 1, hd_lt⟩
      · subst hda; simp [hv]
      · simp [hda, hv]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyr
      · have hdeg_a : (rest.foldl (decBlueDegOne n) st1).blueDeg y = st.blueDeg y - 1 := by
          rw [hdeg y]; simp [ha_not, hst1_eq]
        refine ⟨by omega, ?_⟩
        have hfin : (⟨(rest.foldl (decBlueDegOne n) st1).blueDeg y, by omega⟩ : Fin n) =
            ⟨st.blueDeg y - 1, hd_lt⟩ := Fin.ext hdeg_a
        rw [hfin]
        exact hmon ⟨st.blueDeg y - 1, hd_lt⟩ y (by rw [hst1_eq]; simp)
      · exact hmem y hyr
    · simp only [List.length_cons]; omega

private theorem foldl_clearAvailZ_spec {n : ℕ} (L : List (Fin n)) (st : DDegState n) :
    let st' := L.foldl (fun s w => { s with availZ := Function.update s.availZ w false }) st
    st'.blue = st.blue ∧ st'.inX = st.inX ∧ st'.psi = st.psi ∧
    st'.availX = st.availX ∧ st'.inNz = st.inNz ∧ st'.blueDeg = st.blueDeg ∧
    st'.buckets = st.buckets ∧ st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ w, st'.availZ w = if w ∈ L then false else st.availZ w) := by
  induction L generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    let st1 := { st with availZ := Function.update st.availZ a false }
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hav⟩ := ih st1
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun w => ?_⟩
    rw [hav w]
    by_cases hwr : w ∈ rest
    · simp [hwr]
    · by_cases hwa : w = a
      · subst hwa; simp [st1]
      · simp [hwr, hwa, st1]

private theorem turnRedOne_spec (G : CSRBlueRedGraph) (st : DDegState G.n) (w : Fin G.n)
    (hdeg : ∀ v, st.blueDeg v = blueDegOf G st.blue v)
    (hax_blue : ∀ v, st.availX v = true → st.blue v = true)
    (haz_blue : ∀ v, st.availZ v = true → st.blue v = true)
    (hax_b : ∀ v, st.availX v = true →
      st.blueDeg v < st.curDegPlusOne ∧
        ∃ h : st.blueDeg v < G.n, v ∈ st.buckets ⟨st.blueDeg v, h⟩) :
    let st' := turnRedOne G st w
    st'.inX = st.inX ∧ st'.psi = st.psi ∧ st'.inNz = st.inNz ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ v, st'.blue v = if v = w then false else st.blue v) ∧
    (∀ v, st'.availX v = if v = w then false else st.availX v) ∧
    (∀ v, st'.availZ v = if v = w then false else st.availZ v) ∧
    (∀ v, st'.blueDeg v = blueDegOf G st'.blue v) ∧
    (∀ v, st'.availX v = true →
      st'.blueDeg v < st'.curDegPlusOne ∧
        ∃ h : st'.blueDeg v < G.n, v ∈ st'.buckets ⟨st'.blueDeg v, h⟩) ∧
    dDegMeasure G st' ≤ dDegMeasure G st := by
  unfold turnRedOne
  by_cases hbw : st.blue w = true
  · simp only [hbw, ↓reduceIte]
    set st1 : DDegState G.n :=
      { st with
        blue := Function.update st.blue w false
        availX := Function.update st.availX w false
        availZ := Function.update st.availZ w false }
    have hlt1 : ∀ y ∈ G.adj w, st1.blueDeg y < G.n := fun y _ => by
      simpa [st1, hdeg y] using blueDegOf_lt_n G st.blue y
    obtain ⟨hb, hx, hp, hax, haz, hnz, hcur, hzl, hdeg', hmon, hmem, hsum⟩ :=
      foldl_decBlueDegOne_spec (G.adj w) (G.nodup w) st1 hlt1
    refine ⟨hx, hp, hnz, hcur, hzl,
      fun v => by rw [hb]; by_cases hvw : v = w <;> simp [st1, hvw],
      fun v => by rw [hax]; by_cases hvw : v = w <;> simp [st1, hvw],
      fun v => by rw [haz]; by_cases hvw : v = w <;> simp [st1, hvw],
      fun v => by
        rw [hdeg' v, hb]
        simpa [st1, hdeg v] using (blueDegOf_update_false G st.blue hbw v).symm,
      fun v hv => ?_, ?_⟩
    · rw [hax] at hv
      have hvw : v ≠ w := fun h => by subst h; simp [st1] at hv
      have hv_old : st.availX v = true := by simpa [st1, hvw] using hv
      obtain ⟨hlt_cur, hlt_n, hvb⟩ := hax_b v hv_old
      rw [hcur]
      by_cases hvadj : v ∈ G.adj w
      · have hdeg_v : ((G.adj w).foldl (decBlueDegOne G.n) st1).blueDeg v = st.blueDeg v - 1 := by
          rw [hdeg' v]; simp [st1, hvadj]
        refine ⟨by dsimp only [st1] at hdeg_v ⊢; omega, hmem v hvadj⟩
      · have hdeg_v : ((G.adj w).foldl (decBlueDegOne G.n) st1).blueDeg v = st.blueDeg v := by
          rw [hdeg' v]; simp [st1, hvadj]
        refine ⟨by dsimp only [st1] at hdeg_v ⊢; omega, by dsimp only [st1] at hdeg_v ⊢; omega, ?_⟩
        have hfin : (⟨((G.adj w).foldl (decBlueDegOne G.n) st1).blueDeg v, by omega⟩ : Fin G.n) =
            ⟨st.blueDeg v, hlt_n⟩ := Fin.ext hdeg_v
        rw [hfin]
        exact hmon ⟨st.blueDeg v, hlt_n⟩ v hvb
    · -- Measure drop: buckets grew by deg(w), while 2 * ∑_{blue u} deg(u) dropped by 2 * deg(w)!
      unfold dDegMeasure
      rw [hcur, hsum, hb]
      have hblue_drop :
          (∑ u : Fin G.n, if Function.update st.blue w false u then (G.adj u).length else 0) +
            (G.adj w).length =
          ∑ u : Fin G.n, if st.blue u then (G.adj u).length else 0 := by
        have hpt : ∀ u : Fin G.n,
            (if Function.update st.blue w false u then (G.adj u).length else 0) +
              (if u = w then (G.adj w).length else 0) =
            if st.blue u then (G.adj u).length else 0 := fun u => by
          by_cases huw : u = w
          · subst huw; simp [hbw]
          · simp [huw]
        calc (∑ u : Fin G.n, if Function.update st.blue w false u then (G.adj u).length else 0) +
              (G.adj w).length
            = ∑ u : Fin G.n,
                ((if Function.update st.blue w false u then (G.adj u).length else 0) +
                  if u = w then (G.adj w).length else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w]; simp
          _ = ∑ u : Fin G.n, if st.blue u then (G.adj u).length else 0 :=
              Finset.sum_congr rfl fun u _ => hpt u
      dsimp only [st1] at hblue_drop ⊢
      omega
  · simp only [hbw]
    have hbf : st.blue w = false := by cases h : st.blue w <;> simp_all
    have haxf : st.availX w = false := by
      cases h : st.availX w
      · rfl
      · exact absurd (hax_blue w h) (by simp [hbf])
    have hazf : st.availZ w = false := by
      cases h : st.availZ w
      · rfl
      · exact absurd (haz_blue w h) (by simp [hbf])
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      fun v => by by_cases hvw : v = w <;> simp [hvw, hbf],
      fun v => by by_cases hvw : v = w <;> simp [hvw, haxf],
      fun v => by by_cases hvw : v = w <;> simp [hvw, hazf],
      hdeg, hax_b, le_rfl⟩

private theorem commitX_spec (G : CSRBlueRedGraph) (st : DDegState G.n) (L : List (Fin G.n))
    (hdeg : ∀ v, st.blueDeg v = blueDegOf G st.blue v)
    (hax_blue : ∀ v, st.availX v = true → st.blue v = true)
    (haz_blue : ∀ v, st.availZ v = true → st.blue v = true)
    (hax_b : ∀ v, st.availX v = true →
      st.blueDeg v < st.curDegPlusOne ∧
        ∃ h : st.blueDeg v < G.n, v ∈ st.buckets ⟨st.blueDeg v, h⟩) :
    let st' := L.foldl (turnRedOne G) st
    st'.inX = st.inX ∧ st'.psi = st.psi ∧ st'.inNz = st.inNz ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ v, st'.blue v = if v ∈ L then false else st.blue v) ∧
    (∀ v, st'.availX v = if v ∈ L then false else st.availX v) ∧
    (∀ v, st'.availZ v = if v ∈ L then false else st.availZ v) ∧
    (∀ v, st'.blueDeg v = blueDegOf G st'.blue v) ∧
    (∀ v, st'.availX v = true →
      st'.blueDeg v < st'.curDegPlusOne ∧
        ∃ h : st'.blueDeg v < G.n, v ∈ st'.buckets ⟨st'.blueDeg v, h⟩) ∧
    dDegMeasure G st' ≤ dDegMeasure G st := by
  induction L generalizing st with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => by simp, fun _ => by simp, fun _ => by simp,
      hdeg, hax_b, le_rfl⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hx1, hp1, hnz1, hcur1, hzl1, hb1, hax1, haz1, hdeg1, haxb1, hm1⟩ :=
      turnRedOne_spec G st a hdeg hax_blue haz_blue hax_b
    have hax_blue1 : ∀ v, (turnRedOne G st a).availX v = true →
        (turnRedOne G st a).blue v = true := fun v hv => by
      rw [hax1 v] at hv; rw [hb1 v]
      by_cases hva : v = a
      · simp [hva] at hv
      · simp only [hva, ↓reduceIte] at hv ⊢; exact hax_blue v hv
    have haz_blue1 : ∀ v, (turnRedOne G st a).availZ v = true →
        (turnRedOne G st a).blue v = true := fun v hv => by
      rw [haz1 v] at hv; rw [hb1 v]
      by_cases hva : v = a
      · simp [hva] at hv
      · simp only [hva, ↓reduceIte] at hv ⊢; exact haz_blue v hv
    obtain ⟨hx2, hp2, hnz2, hcur2, hzl2, hb2, hax2, haz2, hdeg2, haxb2, hm2⟩ :=
      ih (turnRedOne G st a) hdeg1 hax_blue1 haz_blue1 haxb1
    refine ⟨hx2.trans hx1, hp2.trans hp1, hnz2.trans hnz1, hcur2.trans hcur1, hzl2.trans hzl1,
      fun v => by
        rw [hb2 v, hb1 v]
        by_cases hvr : v ∈ rest <;> by_cases hva : v = a <;> simp [hvr, hva],
      fun v => by
        rw [hax2 v, hax1 v]
        by_cases hvr : v ∈ rest <;> by_cases hva : v = a <;> simp [hvr, hva],
      fun v => by
        rw [haz2 v, haz1 v]
        by_cases hvr : v ∈ rest <;> by_cases hva : v = a <;> simp [hvr, hva],
      hdeg2, haxb2, hm2.trans hm1⟩

private theorem markNzOne_spec (G : CSRBlueRedGraph) (st : DDegState G.n) (u : Fin G.n)
    (haz_inNz : ∀ w, st.inNz u = true → w ∈ G.adj u → st.availZ w = false) :
    let st' := markNzOne G st u
    st'.blue = st.blue ∧ st'.inX = st.inX ∧ st'.psi = st.psi ∧
    st'.blueDeg = st.blueDeg ∧ st'.buckets = st.buckets ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ v, st'.availX v = if v = u then false else st.availX v) ∧
    (∀ v, st'.inNz v = if v = u then true else st.inNz v) ∧
    (∀ v, st'.availZ v = if v = u ∨ v ∈ G.adj u then false else st.availZ v) := by
  unfold markNzOne
  by_cases hnz : st.inNz u = false
  · simp only [hnz, ↓reduceIte]
    set st2 : DDegState G.n :=
      { st with
        availX := Function.update st.availX u false
        availZ := Function.update st.availZ u false
        inNz := Function.update st.inNz u true }
    obtain ⟨hb, hx, hp, hax, hnz2, hdeg, hbuk, hcur, hzl, hav⟩ :=
      foldl_clearAvailZ_spec (G.adj u) st2
    refine ⟨hb, hx, hp, hdeg, hbuk, hcur, hzl,
      fun v => by rw [hax]; by_cases hvu : v = u <;> simp [st2, hvu],
      fun v => by rw [hnz2]; by_cases hvu : v = u <;> simp [st2, hvu],
      fun v => by
        rw [hav v]
        by_cases hvadj : v ∈ G.adj u <;> by_cases hvu : v = u <;> simp [st2, hvadj, hvu]⟩
  · have hnzT : st.inNz u = true := by cases h : st.inNz u <;> simp_all
    simp only [hnz]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun v => by by_cases hvu : v = u <;> simp [hvu],
      fun v => by by_cases hvu : v = u <;> simp [hvu, hnzT],
      fun v => by
        by_cases hvu : v = u
        · subst hvu; simp
        · by_cases hvadj : v ∈ G.adj u
          · simp [hvu, hvadj, haz_inNz v hnzT hvadj]
          · simp [hvu, hvadj]⟩

private theorem commitZ_spec (G : CSRBlueRedGraph) (st : DDegState G.n) (L : List (Fin G.n))
    (haz_inNz : ∀ u w, st.inNz u = true → w ∈ G.adj u → st.availZ w = false) :
    let st' := L.foldl (markNzOne G) st
    st'.blue = st.blue ∧ st'.inX = st.inX ∧ st'.psi = st.psi ∧
    st'.blueDeg = st.blueDeg ∧ st'.buckets = st.buckets ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ v, st'.availX v = if v ∈ L then false else st.availX v) ∧
    (∀ v, st'.inNz v = if v ∈ L then true else st.inNz v) ∧
    (∀ v, st'.availZ v = if v ∈ L ∨ ∃ u ∈ L, v ∈ G.adj u then false else st.availZ v) := by
  induction L generalizing st with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp, fun _ => by simp,
      fun _ => by simp⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hb1, hx1, hp1, hdeg1, hbuk1, hcur1, hzl1, hax1, hnz1, haz1⟩ :=
      markNzOne_spec G st a (fun w => haz_inNz a w)
    have haz_inNz1 : ∀ u w, (markNzOne G st a).inNz u = true → w ∈ G.adj u →
        (markNzOne G st a).availZ w = false := fun u w hu hw => by
      rw [hnz1 u] at hu
      rw [haz1 w]
      by_cases hua : u = a
      · subst hua; simp [hw]
      · simp only [hua, ↓reduceIte] at hu
        split_ifs
        · rfl
        · exact haz_inNz u w hu hw
    obtain ⟨hb2, hx2, hp2, hdeg2, hbuk2, hcur2, hzl2, hax2, hnz2, haz2⟩ :=
      ih (markNzOne G st a) haz_inNz1
    refine ⟨hb2.trans hb1, hx2.trans hx1, hp2.trans hp1, hdeg2.trans hdeg1,
      hbuk2.trans hbuk1, hcur2.trans hcur1, hzl2.trans hzl1,
      fun v => by
        rw [hax2 v, hax1 v]
        by_cases hvr : v ∈ rest <;> by_cases hva : v = a <;> simp [hvr, hva],
      fun v => by
        rw [hnz2 v, hnz1 v]
        by_cases hvr : v ∈ rest <;> by_cases hva : v = a <;> simp [hvr, hva],
      fun v => by
        rw [haz2 v, haz1 v]
        by_cases h1 : v ∈ rest ∨ ∃ u ∈ rest, v ∈ G.adj u
        · have h1' : v ∈ a :: rest ∨ ∃ u ∈ a :: rest, v ∈ G.adj u :=
            h1.elim (fun hr => Or.inl (List.mem_cons_of_mem a hr))
              (fun ⟨u, hu, hadj⟩ => Or.inr ⟨u, List.mem_cons_of_mem a hu, hadj⟩)
          simp only [h1, h1', ↓reduceIte]
        · by_cases h2 : v = a ∨ v ∈ G.adj a
          · have h2' : v ∈ a :: rest ∨ ∃ u ∈ a :: rest, v ∈ G.adj u := by
              rcases h2 with rfl | hadj
              · exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨a, List.mem_cons_self, hadj⟩
            simp only [h1, h2, h2', ↓reduceIte]
          · have h3 : ¬ (v ∈ a :: rest ∨ ∃ u ∈ a :: rest, v ∈ G.adj u) := by
              rintro (hm | ⟨u, hu, hadj⟩)
              · rcases List.mem_cons.mp hm with rfl | hr
                · exact h2 (Or.inl rfl)
                · exact h1 (Or.inl hr)
              · rcases List.mem_cons.mp hu with rfl | hr
                · exact h2 (Or.inr hadj)
                · exact h1 (Or.inr ⟨u, hr, hadj⟩)
            simp only [h1, h2, h3, ↓reduceIte]⟩

private theorem sum_buckets_update_tail {n : ℕ} (b : Fin n → List (Fin n)) (d : Fin n)
    (x : Fin n) (rest : List (Fin n)) (hbd : b d = x :: rest) :
    (∑ i : Fin n, (Function.update b d rest i).length) + 1 = ∑ i : Fin n, (b i).length := by
  have hpt : ∀ i : Fin n,
      (Function.update b d rest i).length + (if i = d then 1 else 0) = (b i).length := fun i => by
    by_cases hid : i = d
    · subst hid; simp [hbd]
    · simp [hid]
  calc (∑ i : Fin n, (Function.update b d rest i).length) + 1
      = ∑ i : Fin n, ((Function.update b d rest i).length + if i = d then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ d]; simp
    _ = ∑ i : Fin n, (b i).length := Finset.sum_congr rfl fun i _ => hpt i

private theorem isValidDDegWitness_insert (G : CSRBlueRedGraph) {X0 : Finset (Fin G.n)}
    {ψ0 ψ1 : Fin G.n → Fin G.n} {x z : Fin G.n} (hW0 : IsValidDDegWitness G.toBlueRedGraph X0 ψ0)
    (hx_not : x ∉ X0) (hz_not : z ∉ X0) (hx_blue : x ∈ G.toBlueRedGraph.blue)
    (hz_blue : z ∈ G.toBlueRedGraph.blue) (hz_ne_x : z ≠ x ∧ z ∉ G.adj x)
    (hψ1_x : ψ1 x = z) (hψ1_ne : ∀ u, u ≠ x → ψ1 u = ψ0 u)
    (hψ0_ne_x : ∀ u ∈ X0, ψ0 u ≠ x) (hψ0_ne_z : ∀ u ∈ X0, ψ0 u ≠ z)
    (hψ0_nadj_x : ∀ u ∈ X0, ψ0 u ∉ G.adj x) (hz_nadj_X0 : ∀ u ∈ X0, z ∉ G.adj u)
    (hdisj : ∀ u ∈ X0, Disjoint (closedNeighborFinset G.toSimpleGraph z)
      (closedNeighborFinset G.toSimpleGraph (ψ0 u))) :
    IsValidDDegWitness G.toBlueRedGraph (insert x X0) ψ1 :=
  { subset_blue := Finset.insert_subset_iff.mpr ⟨hx_blue, hW0.subset_blue⟩
    mapsTo_blue_sdiff := fun u hu => by
      rw [Finset.mem_sdiff, Finset.mem_insert]
      rcases Finset.mem_insert.mp hu with rfl | hu0
      · rw [hψ1_x]; exact ⟨hz_blue, fun h => h.elim hz_ne_x.1 hz_not⟩
      · have hux : u ≠ x := fun h => hx_not (h ▸ hu0)
        rw [hψ1_ne u hux]
        have hm0 := Finset.mem_sdiff.mp (hW0.mapsTo_blue_sdiff u hu0)
        exact ⟨hm0.1, fun h => h.elim (hψ0_ne_x u hu0) hm0.2⟩
    injOn := fun u₁ hu₁ u₂ hu₂ heq => by
      rw [Finset.mem_coe, Finset.mem_insert] at hu₁ hu₂
      rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
      · rfl
      · rw [hψ1_x, hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂))] at heq
        exact (hψ0_ne_z u₂ hu₂ heq.symm).elim
      · rw [hψ1_x, hψ1_ne u₁ (fun h => hx_not (h ▸ hu₁))] at heq
        exact (hψ0_ne_z u₁ hu₁ heq).elim
      · rw [hψ1_ne u₁ (fun h => hx_not (h ▸ hu₁)),
          hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂))] at heq
        exact hW0.injOn hu₁ hu₂ heq
    outside_nbr := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu0
      · rw [hψ1_x, mem_closedNeighborFinset]
        rintro (h | h) <;> [exact hz_ne_x.1 h; exact hz_ne_x.2 h]
      · rw [hψ1_ne u (fun h => hx_not (h ▸ hu0))]; exact hW0.outside_nbr u hu0
    no_edges := fun u₁ hu₁ u₂ hu₂ => by
      rw [Finset.mem_insert] at hu₁ hu₂
      rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
      · rw [hψ1_x, SimpleGraph.mem_neighborFinset]; exact hz_ne_x.2
      · rw [hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂)), SimpleGraph.mem_neighborFinset]
        exact hψ0_nadj_x u₂ hu₂
      · rw [hψ1_x, SimpleGraph.mem_neighborFinset]; exact hz_nadj_X0 u₁ hu₁
      · rw [hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂))]; exact hW0.no_edges u₁ hu₁ u₂ hu₂
    no_intersect := fun u₁ hu₁ u₂ hu₂ hne => by
      rw [Finset.mem_insert] at hu₁ hu₂
      rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
      · exact (hne rfl).elim
      · rw [hψ1_x, hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂))]; exact hdisj u₂ hu₂
      · rw [hψ1_x, hψ1_ne u₁ (fun h => hx_not (h ▸ hu₁))]; exact (hdisj u₁ hu₁).symm
      · rw [hψ1_ne u₁ (fun h => hx_not (h ▸ hu₁)), hψ1_ne u₂ (fun h => hx_not (h ▸ hu₂))]
        exact hW0.no_intersect u₁ hu₁ u₂ hu₂ hne }

/-- Main invariant preservation and strict measure decrease of `dDegStep G`. -/
theorem dDegStep_inv (G : CSRBlueRedGraph) {st : DDegState G.n} (hI : DDegInv G st) :
    DDegInv G (dDegStep G st) ∧
      (0 < st.curDegPlusOne → dDegMeasure G (dDegStep G st) < dDegMeasure G st) := by
  unfold dDegStep
  split_ifs with hcond
  · dsimp only
    set d : Fin G.n := ⟨st.curDegPlusOne - 1, by omega⟩
    cases hbd : st.buckets d with
    | nil =>
      dsimp
      refine ⟨{ hI with
          cur_le := by dsimp only; omega
          availX_in_bucket := fun v hv => by
            dsimp only at hv ⊢
            obtain ⟨hlt_cur, hlt_n, hmem⟩ := hI.availX_in_bucket v hv
            have hne : st.blueDeg v ≠ d.val := fun heq => by
              have hfin : (⟨st.blueDeg v, hlt_n⟩ : Fin G.n) = d := Fin.ext heq
              rw [hfin, hbd] at hmem; simp at hmem
            exact ⟨by dsimp [d] at hne; omega, hlt_n, hmem⟩ },
        fun _ => by simp only [dDegMeasure]; omega⟩
    | cons x rest =>
      dsimp
      set st1 : DDegState G.n := { st with buckets := Function.update st.buckets d rest }
      have hsum_drop :
          (∑ i : Fin G.n, (st1.buckets i).length) + 1 = ∑ i : Fin G.n, (st.buckets i).length :=
        sum_buckets_update_tail st.buckets d x rest hbd
      have hm_st1 : dDegMeasure G st1 < dDegMeasure G st := by
        simp only [dDegMeasure, st1] at hsum_drop ⊢; omega
      split_ifs with hlive
      · set st2 : DDegState G.n := { st1 with availX := Function.update st1.availX x false }
        set blocked : Fin G.n → Bool := fun z => decide (z = x ∨ z ∈ G.adj x)
        set res := findAndPruneZ st2.availZ blocked st2.zList
        set st3 : DDegState G.n := { st2 with zList := res.2 }
        have hm_st3 : dDegMeasure G st3 = dDegMeasure G st1 := rfl
        have hax_b3 : ∀ v, st3.availX v = true →
            st3.blueDeg v < st3.curDegPlusOne ∧
              ∃ h : st3.blueDeg v < G.n, v ∈ st3.buckets ⟨st3.blueDeg v, h⟩ := by
          intro v hv
          have hvx : v ≠ x := fun h => by subst h; simp [st3, st2] at hv
          have hv0 : st.availX v = true := by simpa [st3, st2, st1, hvx] using hv
          obtain ⟨hlt_cur, hlt_n, hvb⟩ := hI.availX_in_bucket v hv0
          refine ⟨hlt_cur, hlt_n, ?_⟩
          simp only [st3, st2, st1]
          by_cases hdv : (⟨st.blueDeg v, hlt_n⟩ : Fin G.n) = d
          · rw [hdv, Function.update_self]
            rw [hdv, hbd] at hvb
            exact (List.mem_cons.mp hvb).resolve_left hvx
          · rw [Function.update_of_ne hdv]
            exact hvb
        cases hres : res.1 with
        | none =>
          dsimp
          have hnone := findAndPruneZ_none hres
          refine ⟨{ hI with
              availX_imp := fun v hv => by
                have hvx : v ≠ x := fun h => by subst h; simp [st3, st2] at hv
                exact hI.availX_imp v (by simpa [st3, st2, st1, hvx] using hv)
              rejected_x := fun v hbv hnzv haxv z haz => by
                by_cases hvx : v = x
                · subst hvx
                  simpa [blocked] using hnone z (hI.availZ_mem_zList z haz) haz
                · exact hI.rejected_x v hbv hnzv
                    (by simpa [st3, st2, st1, hvx] using haxv) z haz
              availX_in_bucket := hax_b3
              zList_sub := (findAndPruneZ_sublist _ _ _).trans hI.zList_sub
              availZ_mem_zList := fun z haz =>
                (findAndPruneZ_mem_of_avail _ _ _ haz).mpr (hI.availZ_mem_zList z haz) },
            fun _ => by omega⟩
        | some z =>
          dsimp
          unfold commitX commitZ
          obtain ⟨hz_mem, hz_avail, hz_nblk⟩ := findAndPruneZ_some hres
          have hz_avail0 : st.availZ z = true := hz_avail
          have hz_ne_x : z ≠ x ∧ z ∉ G.adj x := by simpa [blocked] using hz_nblk
          have hx_imp : st.blue x = true ∧ st.inNz x = false := hI.availX_imp x hlive.1
          have hz_eq : st.blue z = true ∧ st.inNz z = false ∧ ∀ u ∈ G.adj z, st.inNz u = false :=
            (hI.availZ_eq z).mp hz_avail0
          set st4 : DDegState G.n :=
            { st3 with
              inX := Function.update st3.inX x true
              psi := Function.update st3.psi x z.val }
          set st5 := (x :: G.adj x).foldl (turnRedOne G) st4
          set st6 := (z :: G.adj z).foldl (markNzOne G) st5
          have hax_blue4 : ∀ v, st4.availX v = true → st4.blue v = true := fun v hv => by
            have hvx : v ≠ x := fun h => by subst h; simp [st4, st3, st2] at hv
            exact (hI.availX_imp v (by simpa [st4, st3, st2, st1, hvx] using hv)).1
          have haz_blue4 : ∀ v, st4.availZ v = true → st4.blue v = true := fun v hv =>
            ((hI.availZ_eq v).mp hv).1
          obtain ⟨hx5, hp5, hnz5, hcur5, hzl5, hb5, hax5, haz5, hdeg5, haxb5, hm5⟩ :=
            commitX_spec G st4 (x :: G.adj x) hI.blueDeg_eq hax_blue4 haz_blue4 hax_b3
          have haz_inNz5 : ∀ u w, st5.inNz u = true → w ∈ G.adj u → st5.availZ w = false := by
            intro u w hu hw
            rw [hnz5] at hu; rw [haz5 w]
            split_ifs
            · rfl
            · cases hzw : st.availZ w
              · rfl
              · have hcontra := ((hI.availZ_eq w).mp hzw).2.2 u ((G.symm u w).mp hw)
                dsimp only [st4, st3, st2, st1] at hu
                rw [hu] at hcontra; exact Bool.noConfusion hcontra
          obtain ⟨hb6, hx6, hp6, hdeg6, hbuk6, hcur6, hzl6, hax6, hnz6, haz6⟩ :=
            commitZ_spec G st5 (z :: G.adj z) haz_inNz5
          have hm6 : dDegMeasure G st6 = dDegMeasure G st5 := by
            dsimp only [dDegMeasure, st6]
            rw [hb6, hbuk6, hcur6]
          have hm4 : dDegMeasure G st4 = dDegMeasure G st3 := rfl
          have hm5' : dDegMeasure G st5 ≤ dDegMeasure G st4 := hm5
          have hx_not_inX : st.inX x = false := by
            cases h : st.inX x
            · rfl
            · exact absurd rfl (((hI.blue_eq x).mp hx_imp.1).2 x h).1
          have hz_not_inX : st.inX z = false := by
            cases h : st.inX z
            · rfl
            · exact absurd rfl (((hI.blue_eq z).mp hz_eq.1).2 z h).1
          refine ⟨?_, fun _ => by omega⟩
          refine
            { cur_le := by rw [hcur6, hcur5]; exact hI.cur_le
              blue_eq := fun v => by
                rw [hb6, hb5 v, hx6, hx5]
                simp only [st4, st3, st2, st1, List.mem_cons]
                by_cases hvnx : v = x ∨ v ∈ G.adj x
                · simp only [hvnx, ↓reduceIte, Bool.false_eq_true, false_iff, not_and, not_forall]
                  intro _
                  exact ⟨x, by simp, fun h1 h2 => hvnx.elim h1 h2⟩
                · simp only [hvnx, ↓reduceIte]
                  rw [hI.blue_eq v]
                  constructor
                  · rintro ⟨hgv, hall⟩
                    refine ⟨hgv, fun x' hx' => ?_⟩
                    by_cases hxx : x' = x
                    · subst hxx; exact ⟨fun h => hvnx (Or.inl h), fun h => hvnx (Or.inr h)⟩
                    · exact hall x' (by simpa [hxx] using hx')
                  · rintro ⟨hgv, hall⟩
                    refine ⟨hgv, fun x' hx' => ?_⟩
                    have hxx : x' ≠ x := fun h => by subst h; simp [hx_not_inX] at hx'
                    exact hall x' (by simp [hxx, hx'])
              inX_blue := fun v hv => by
                rw [hx6, hx5] at hv
                by_cases hvx : v = x
                · subst hvx; exact ((hI.blue_eq v).mp hx_imp.1).1
                · exact hI.inX_blue v (by simpa [st4, st3, st2, st1, hvx] using hv)
              psi_lt := fun v hv => by
                rw [hx6, hx5] at hv; rw [hp6, hp5]
                by_cases hvx : v = x
                · subst hvx; simp [st4]
                · simpa [st4, st3, st2, st1, hvx] using
                    hI.psi_lt v (by simpa [st4, st3, st2, st1, hvx] using hv)
              psi_zero := fun v hv => by
                rw [hx6, hx5] at hv; rw [hp6, hp5]
                have hvx : v ≠ x := fun h => by subst h; simp [st4] at hv
                simpa [st4, st3, st2, st1, hvx] using
                  hI.psi_zero v (by simpa [st4, st3, st2, st1, hvx] using hv)
              inNz_eq := fun u => by
                rw [hnz6 u, hnz5, hx6, hx5, hp6, hp5]
                simp only [st4, st3, st2, st1, List.mem_cons]
                by_cases hunz : u = z ∨ u ∈ G.adj z
                · simp only [hunz, ↓reduceIte, true_iff]
                  refine ⟨x, by simp, ?_⟩
                  rcases hunz with rfl | huadj
                  · exact Or.inl (by simp)
                  · exact Or.inr ⟨by simp, by simpa using huadj⟩
                · simp only [hunz, ↓reduceIte]
                  rw [hI.inNz_eq u]
                  constructor
                  · rintro ⟨x', hx', hmatch⟩
                    have hxx : x' ≠ x := fun h => by subst h; simp [hx_not_inX] at hx'
                    exact ⟨x', by simp [hxx, hx'], by simpa [hxx] using hmatch⟩
                  · rintro ⟨x', hx', hmatch⟩
                    by_cases hxx : x' = x
                    · subst hxx
                      simp only [Function.update_self] at hmatch
                      rcases hmatch with heq | ⟨_, hadj⟩
                      · exact (hunz (Or.inl (Fin.ext heq))).elim
                      · exact (hunz (Or.inr hadj)).elim
                    · exact ⟨x', by simpa [hxx] using hx', by simpa [hxx] using hmatch⟩
              availZ_eq := fun w => by
                rw [haz6 w, haz5 w, hb6, hb5 w, hnz6 w, hnz5]
                simp only [st4, st3, st2, st1, List.mem_cons]
                constructor
                · intro h
                  have hnot1 : ¬ ((w = z ∨ w ∈ G.adj z) ∨
                      ∃ u, (u = z ∨ u ∈ G.adj z) ∧ w ∈ G.adj u) := fun hc => by
                    simp only [hc, ↓reduceIte] at h; exact Bool.noConfusion h
                  simp only [hnot1, ↓reduceIte] at h
                  have hnot2 : ¬ (w = x ∨ w ∈ G.adj x) := fun hc => by
                    simp only [hc, ↓reduceIte] at h; exact Bool.noConfusion h
                  simp only [hnot2, ↓reduceIte] at h
                  have h0 := (hI.availZ_eq w).mp h
                  have hnot_z : ¬ (w = z ∨ w ∈ G.adj z) := fun hc => hnot1 (Or.inl hc)
                  refine ⟨by simp [hnot2, h0.1], by simp [hnot_z, h0.2.1], fun u hu => ?_⟩
                  rw [hnz6 u, hnz5]
                  simp only [st4, st3, st2, st1, List.mem_cons]
                  have hunot : ¬ (u = z ∨ u ∈ G.adj z) := by
                    rintro (rfl | huz)
                    · exact hnot_z (Or.inr ((G.symm w u).mp hu))
                    · exact hnot1 (Or.inr ⟨u, Or.inr huz, (G.symm w u).mp hu⟩)
                  simp [hunot, h0.2.2 u hu]
                · rintro ⟨hbw, hnzw, hadjw⟩
                  have hnot2 : ¬ (w = x ∨ w ∈ G.adj x) := fun hc => by
                    simp only [hc, ↓reduceIte] at hbw; exact Bool.noConfusion hbw
                  simp only [hnot2, ↓reduceIte] at hbw
                  have hnot_z : ¬ (w = z ∨ w ∈ G.adj z) := fun hc => by
                    simp only [hc, ↓reduceIte] at hnzw; exact Bool.noConfusion hnzw
                  simp only [hnot_z, ↓reduceIte] at hnzw
                  have hnot_u : ∀ u ∈ G.adj z, w ∉ G.adj u := fun u huz hwu => by
                    have hnu := hadjw u ((G.symm u w).mp hwu)
                    rw [hnz6 u, hnz5] at hnu; simp [huz] at hnu
                  have hnot1 : ¬ ((w = z ∨ w ∈ G.adj z) ∨
                      ∃ u, (u = z ∨ u ∈ G.adj z) ∧ w ∈ G.adj u) := by
                    rintro (h | ⟨u, rfl | hu, hw⟩)
                    · exact hnot_z h
                    · exact hnot_z (Or.inr hw)
                    · exact hnot_u u hu hw
                  simp only [hnot1, hnot2, ↓reduceIte]
                  refine (hI.availZ_eq w).mpr ⟨hbw, hnzw, fun u hu => ?_⟩
                  have hnu := hadjw u hu
                  rw [hnz6 u, hnz5] at hnu
                  simp only [st4, st3, st2, st1, List.mem_cons] at hnu
                  by_cases huz : u = z ∨ u ∈ G.adj z
                  · simp [huz] at hnu
                  · simpa [huz] using hnu
              availX_imp := fun v hv => by
                rw [hax6 v, hax5 v] at hv; rw [hb6, hb5 v, hnz6 v, hnz5]
                simp only [st4, st3, st2, st1, List.mem_cons] at hv ⊢
                have hnotz : ¬ (v = z ∨ v ∈ G.adj z) := fun hc => by simp [hc] at hv
                simp only [hnotz, ↓reduceIte] at hv
                have hnotx : ¬ (v = x ∨ v ∈ G.adj x) := fun hc => by simp [hc] at hv
                simp only [hnotx, ↓reduceIte] at hv
                have hvx : v ≠ x := fun h => hnotx (Or.inl h)
                have h0 := hI.availX_imp v (by simpa [hvx] using hv)
                simp [hnotx, hnotz, h0.1, h0.2]
              rejected_x := fun v hbv hnzv haxv w haw => by
                rw [hb6, hb5 v] at hbv; rw [hnz6 v, hnz5] at hnzv
                rw [hax6 v, hax5 v] at haxv; rw [haz6 w, haz5 w] at haw
                simp only [st4, st3, st2, st1, List.mem_cons] at hbv hnzv haxv haw
                have hnotx : ¬ (v = x ∨ v ∈ G.adj x) := fun hc => by simp [hc] at hbv
                have hnotz : ¬ (v = z ∨ v ∈ G.adj z) := fun hc => by simp [hc] at hnzv
                have hvx : v ≠ x := fun h => hnotx (Or.inl h)
                simp only [hnotx, ↓reduceIte] at hbv
                simp only [hnotz, ↓reduceIte] at hnzv
                simp only [hnotz, hnotx, ↓reduceIte] at haxv
                rw [Function.update_of_ne hvx] at haxv
                have haw0 : st.availZ w = true := by split_ifs at haw; exact haw
                exact hI.rejected_x v hbv hnzv haxv w haw0
              blueDeg_eq := fun v => by rw [hdeg6, hb6]; exact hdeg5 v
              availX_in_bucket := fun v hv => by
                rw [hax6 v] at hv
                have hv5 : st5.availX v = true := by split_ifs at hv; exact hv
                rw [hdeg6, hcur6, hbuk6]; exact haxb5 v hv5
              zList_sub := by
                rw [hzl6, hzl5]
                exact (findAndPruneZ_sublist _ _ _).trans hI.zList_sub
              availZ_mem_zList := fun w haw => by
                rw [hzl6, hzl5]; rw [haz6 w, haz5 w] at haw
                have haw0 : st.availZ w = true := by split_ifs at haw; exact haw
                exact (findAndPruneZ_mem_of_avail _ _ _ haw0).mpr (hI.availZ_mem_zList w haw0)
              valid_witness := by
                let X0 := Finset.univ.filter fun u : Fin G.n => st.inX u = true
                let ψ0 : Fin G.n → Fin G.n := fun u =>
                  if h : st.psi u < G.n then ⟨st.psi u, h⟩ else u
                have hX1 : (Finset.univ.filter fun u : Fin G.n => st6.inX u = true) =
                    insert x X0 := by
                  ext u
                  simp only [X0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                  dsimp only [st6, st5]
                  rw [hx6, hx5]
                  simp only [st4, st3, st2, st1]
                  by_cases hux : u = x <;> simp [hux]
                rw [hX1]
                have hψ0_inNz : ∀ u ∈ X0, st.inNz (ψ0 u) = true := fun u hu => by
                  have hu' := (Finset.mem_filter.mp hu).2
                  have hlt := hI.psi_lt u hu'
                  exact (hI.inNz_eq (ψ0 u)).mpr ⟨u, hu', Or.inl (by simp [ψ0, hlt])⟩
                refine isValidDDegWitness_insert G hI.valid_witness
                  (by simp [X0, hx_not_inX]) (by simp [X0, hz_not_inX])
                  ((G.mem_toBlueRedGraph_blue x).mpr ((hI.blue_eq x).mp hx_imp.1).1)
                  ((G.mem_toBlueRedGraph_blue z).mpr ((hI.blue_eq z).mp hz_eq.1).1)
                  hz_ne_x
                  (by dsimp only [st6, st5]; rw [hp6, hp5]; simp [st4])
                  (fun u hux => by
                    dsimp only [ψ0, st6, st5]; rw [hp6, hp5]; simp [st4, st3, st2, st1, hux])
                  (fun u hu h => by
                    have hnz0 := hψ0_inNz u hu
                    dsimp only [ψ0] at hnz0
                    rw [h, hx_imp.2] at hnz0; exact Bool.noConfusion hnz0)
                  (fun u hu h => by
                    have hnz0 := hψ0_inNz u hu
                    dsimp only [ψ0] at hnz0
                    rw [h, hz_eq.2.1] at hnz0; exact Bool.noConfusion hnz0)
                  (fun u hu hadj => by
                    have hu' := (Finset.mem_filter.mp hu).2; have hlt := hI.psi_lt u hu'
                    have h1 : st.inNz x = true := (hI.inNz_eq x).mpr
                      ⟨u, hu', Or.inr ⟨hlt, by simpa [ψ0, hlt] using (G.symm x (ψ0 u)).mp hadj⟩⟩
                    rw [hx_imp.2] at h1; exact Bool.noConfusion h1)
                  (fun u hu => (((hI.blue_eq z).mp hz_eq.1).2 u (Finset.mem_filter.mp hu).2).2)
                  (fun u hu => by
                    have hu' := (Finset.mem_filter.mp hu).2; have hlt := hI.psi_lt u hu'
                    rw [Finset.disjoint_left]
                    intro w hw1 hw2
                    rw [mem_closedNeighborFinset] at hw1 hw2
                    have hwnz : st.inNz w = true := (hI.inNz_eq w).mpr ⟨u, hu',
                      hw2.elim (fun h => Or.inl (by rw [h]; simp [hlt]))
                        (fun h => Or.inr ⟨hlt, by
                          have h' : G.toSimpleGraph.Adj ⟨st.psi u, hlt⟩ w := by simpa [hlt] using h
                          exact h'⟩)⟩
                    rcases hw1 with rfl | hadj
                    · rw [hz_eq.2.1] at hwnz; exact Bool.noConfusion hwnz
                    · rw [hz_eq.2.2 w hadj] at hwnz; exact Bool.noConfusion hwnz) }
      · -- Stale bucket entry: discard
        refine ⟨{ hI with
            availX_in_bucket := fun v hv => by
              dsimp only at hv ⊢
              obtain ⟨hlt_cur, hlt_n, hvb⟩ := hI.availX_in_bucket v hv
              refine ⟨hlt_cur, hlt_n, ?_⟩
              by_cases hdv : (⟨st.blueDeg v, hlt_n⟩ : Fin G.n) = d
              · rw [hdv, Function.update_self]
                rw [hdv, hbd] at hvb
                have hvx : v ≠ x := fun h => by
                  subst h; exact hlive ⟨hv, congrArg Fin.val hdv⟩
                exact (List.mem_cons.mp hvb).resolve_left hvx
              · rw [Function.update_of_ne hdv]
                exact hvb },
          fun _ => hm_st1⟩
  · exact ⟨hI, fun hpos => absurd ⟨hpos, hI.cur_le⟩ hcond⟩

/-- Invariant and termination of `dDegFinal G`: `DDegInv G (dDegFinal G)` and
`(dDegFinal G).curDegPlusOne = 0`. -/
theorem dDegFinal_inv_and_done (G : CSRBlueRedGraph) :
    DDegInv G (dDegFinal G) ∧ (dDegFinal G).curDegPlusOne = 0 := by
  have hiter : ∀ k, DDegInv G ((dDegStep G)^[k] (dDegInit G)) ∧
      (((dDegStep G)^[k] (dDegInit G)).curDegPlusOne = 0 ∨
        dDegMeasure G ((dDegStep G)^[k] (dDegInit G)) + k ≤ dDegMeasure G (dDegInit G)) := by
    intro k
    induction k with
    | zero => exact ⟨dDegInv_init G, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨hIk, hmk⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hIk1, hdrop⟩ := dDegStep_inv G hIk
      refine ⟨hIk1, ?_⟩
      rcases hmk with h0 | hle
      · left
        set s := (dDegStep G)^[k] (dDegInit G)
        have hfix : dDegStep G s = s := by unfold dDegStep; split_ifs <;> [omega; rfl]
        rw [hfix, h0]
      · by_cases hpos : 0 < ((dDegStep G)^[k] (dDegInit G)).curDegPlusOne
        · right; have := hdrop hpos; omega
        · left
          set s := (dDegStep G)^[k] (dDegInit G)
          have h0 : s.curDegPlusOne = 0 := by omega
          have hfix : dDegStep G s = s := by unfold dDegStep; split_ifs <;> [omega; rfl]
          rw [hfix, h0]
  obtain ⟨hI, hdone⟩ := hiter (dDegFuel G)
  refine ⟨hI, ?_⟩
  rcases hdone with h0 | hle
  · exact h0
  · have hm0 := dDegMeasure_init_le G
    have hcur_le_m : (dDegFinal G).curDegPlusOne ≤ dDegMeasure G (dDegFinal G) := by
      simp only [dDegMeasure]; omega
    unfold dDegFinal at hcur_le_m ⊢
    omega

end GreedyMachine

end Papers.arxiv_2106_14169
