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
public import Papers.arxiv_2106_01595.LevelAncestor

import Mathlib.Data.List.Nodup

/-!
# Induced Character-Tree Machinery for Trie Random-Access PD Queries

Core preprocessing helpers for the repaired Lemma 8 (`lem:nearest_ancestor`, `main.tex:910-956`)
data structure:
* `buildNATableAux`: `O(N σ_T)` bottom-up construction of the nearest-ancestor table `na[u][c]`,
* `assignBucketIdsAux` / `buildLocalIdAux`: `O(N)` assignment of per-character local node IDs,
* `computeDepthFromParentAux`: `O(M)` tree depth computation for induced character trees `T_c`,
* `InducedCharTree` / `buildInducedCharTree` and `inducedTree_shallowest_spec`: proving that
  level-ancestor queries in `T_c` locate the unique shallowest `c`-labeled edge strictly below
  `z'` on the root-to-`x` path in `O(1)` time.
-/

namespace Papers.arxiv_2106_01595

public section

variable {α : Type*}

/-- Build the `N × σ_T` nearest-ancestor table `naTable[u][c]` in BFS order `u = 0 .. k`. -/
def buildNATableAux (T : RevTrie α) (lIdx : List ℕ) (sig : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.replicate sig 0]
  | k + 1 =>
    let prev := buildNATableAux T lIdx sig k
    let u := k + 1
    if u < T.numNodes then
      let p := T.parent.getD u 0
      let rowP := prev.getD p []
      prev ++ [rowP.set (lIdx.getD u 0) u]
    else prev

theorem buildNATableAux_spec (T : RevTrie α) (lIdx : List ℕ) (sig : ℕ)
    (hlIdx : ∀ u, 1 ≤ u → u < T.numNodes → lIdx.getD u 0 < sig) :
    ∀ k, k ≤ T.numNodes - 1 →
      let tbl := buildNATableAux T lIdx sig k
      tbl.length = k + 1 ∧
      (∀ u ≤ k, (tbl.getD u []).length = sig) ∧
      (∀ c < sig, (tbl.getD 0 []).getD c 0 = 0) ∧
      (∀ u ≤ k, ∀ c < sig,
        let y := (tbl.getD u []).getD c 0
        y ≤ u ∧ IsTreeAnc T.parent y u ∧
        (y ≠ 0 → lIdx.getD y 0 = c) ∧
        (∀ w < T.numNodes, 1 ≤ w → IsTreeAnc T.parent w u → lIdx.getD w 0 = c →
          IsTreeAnc T.parent w y))
  | 0, _ => by
    refine ⟨rfl, fun u hu => ?_, fun c hc => ?_, fun u hu c hc => ?_⟩
    · have hu0 : u = 0 := by omega
      subst hu0; simp [buildNATableAux]
    · simp only [buildNATableAux, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hc),
        Option.getD_some, List.getElem_replicate]
    · have hu0 : u = 0 := by omega
      subst hu0
      have hy0 : ((buildNATableAux T lIdx sig 0).getD 0 []).getD c 0 = 0 := by
        simp only [buildNATableAux, List.getD_cons_zero]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hc),
          Option.getD_some, List.getElem_replicate]
      refine ⟨by rw [hy0], by rw [hy0]; exact IsTreeAnc.refl 0,
        fun h => absurd hy0 h, fun w hw hw1 hanc _ => ?_⟩
      have := (depth_le_of_isTreeAnc T.validTree (by have := T.validTree.1; omega) hanc).1
      have hdw := (T.validTree.2.2.1 w hw (by omega)).2
      have hd0 := T.validTree.2.1
      omega
  | k + 1, hk => by
    have ih := buildNATableAux_spec T lIdx sig hlIdx k (by omega)
    set prev := buildNATableAux T lIdx sig k
    obtain ⟨hpl, hrow_l, hrow0, hinv⟩ := ih
    have huN : k + 1 < T.numNodes := by have := T.validTree.1; omega
    set u := k + 1
    set p := T.parent.getD u 0
    have hp_lt : p < u := T.parent_lt (by omega) huN
    have hp_le : p ≤ k := by omega
    have hcu : lIdx.getD u 0 < sig := hlIdx u (by omega) huN
    set rowU := (prev.getD p []).set (lIdx.getD u 0) u
    have htbl_eq : buildNATableAux T lIdx sig (k + 1) = prev ++ [rowU] := by
      unfold buildNATableAux; dsimp only
      simp only [show k + 1 < T.numNodes from huN, ↓reduceIte]; rfl
    have hget_tbl : ∀ x ≤ k + 1, (prev ++ [rowU]).getD x [] =
        if x = k + 1 then rowU else prev.getD x [] := fun x hx => by
      by_cases hxk : x = k + 1
      · rw [hxk]; simp only [↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hxk, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
    rw [htbl_eq]
    refine ⟨by simp [hpl], fun x hx => ?_, fun c hc => ?_, fun x hx c hc => ?_⟩
    · rw [hget_tbl x hx]
      by_cases hxk : x = k + 1
      · simp only [hxk, ↓reduceIte]; rw [List.length_set]; exact hrow_l p hp_le
      · simp only [hxk, ↓reduceIte]; exact hrow_l x (by omega)
    · rw [hget_tbl 0 (by omega)]; simp only [show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]
      exact hrow0 c hc
    · rw [hget_tbl x hx]
      by_cases hxk : x = k + 1
      · subst hxk
        simp only [↓reduceIte]
        by_cases hce : lIdx.getD (k + 1) 0 = c
        · have hy : rowU.getD c 0 = k + 1 := by
            rw [List.getD_eq_getElem?_getD, hce.symm,
              List.getElem?_set_self (by rw [hrow_l p hp_le]; exact hcu), Option.getD_some]
          rw [hy]
          exact ⟨le_refl _, IsTreeAnc.refl _, fun _ => hce, fun _ _ _ hanc _ => hanc⟩
        · have hy : rowU.getD c 0 = (prev.getD p []).getD c 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hce, ← List.getD_eq_getElem?_getD]
          rw [hy]
          obtain ⟨hy1, hy2, hy3, hy4⟩ := hinv p hp_le c hc
          refine ⟨by omega, hy2.trans (IsTreeAnc.step (by omega) (IsTreeAnc.refl p)), hy3,
            fun w hw hw1 hanc hwc => ?_⟩
          cases hanc with
          | refl => exact absurd hwc hce
          | step _ hanc' => exact hy4 w hw hw1 hanc' hwc
      · simp only [hxk, ↓reduceIte]
        exact hinv x (by omega) c hc

/-- Assign `localId[bucket[j]] := j + 1` for `j < k` in a single bucket. -/
def assignBucketIdsAux (bucket : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := assignBucketIdsAux bucket k acc
    acc'.set (bucket.getD k 0) (k + 1)

theorem assignBucketIdsAux_spec (bucket : List ℕ) (N : ℕ)
    (hnd : bucket.Nodup) (hlt : ∀ j < bucket.length, bucket.getD j 0 < N) :
    ∀ k ≤ bucket.length, ∀ acc : List ℕ, acc.length = N →
      let out := assignBucketIdsAux bucket k acc
      out.length = N ∧
      (∀ j < k, out.getD (bucket.getD j 0) 0 = j + 1) ∧
      (∀ u < N, (∀ j < k, bucket.getD j 0 ≠ u) → out.getD u 0 = acc.getD u 0)
  | 0, _, acc, hacc => ⟨hacc, fun _ hj => by omega, fun _ _ _ => rfl⟩
  | k + 1, hk, acc, hacc => by
    have ih := assignBucketIdsAux_spec bucket N hnd hlt k (by omega) acc hacc
    set acc' := assignBucketIdsAux bucket k acc
    obtain ⟨hl', hset', hpres'⟩ := ih
    refine ⟨by simp [assignBucketIdsAux, acc', hl'], fun j hj => ?_, fun u hu hne => ?_⟩
    · simp only [assignBucketIdsAux]
      change (acc'.set (bucket.getD k 0) (k + 1)).getD (bucket.getD j 0) 0 = j + 1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
      · have hne : bucket.getD k 0 ≠ bucket.getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          intro heq
          have hfin : (⟨k, by omega⟩ : Fin bucket.length) = ⟨j, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) heq
          have hval := congrArg Fin.val hfin; dsimp only at hval; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
        exact hset' j hjk
      · rw [hjeq, List.getD_eq_getElem?_getD,
          List.getElem?_set_self (by have := hlt k (by omega); omega), Option.getD_some]
    · simp only [assignBucketIdsAux]
      change (acc'.set (bucket.getD k 0) (k + 1)).getD u 0 = acc.getD u 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (hne k (by omega)),
        ← List.getD_eq_getElem?_getD]
      exact hpres' u hu (fun j hj => hne j (by omega))

/-- Assign `localId` across all buckets `0 .. k - 1` (`O(N)` total steps). -/
def buildLocalIdAux (grouped groupStart : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | c + 1, acc =>
    let acc' := buildLocalIdAux grouped groupStart c acc
    let s := groupStart.getD c 0
    let e := groupStart.getD (c + 1) 0
    let bucket := (grouped.drop s).take (e - s)
    assignBucketIdsAux bucket (e - s) acc'

theorem buildLocalIdAux_zero (grouped groupStart acc : List ℕ) :
    buildLocalIdAux grouped groupStart 0 acc = acc := by rfl

theorem buildLocalIdAux_succ (grouped groupStart acc : List ℕ) (c : ℕ) :
    buildLocalIdAux grouped groupStart (c + 1) acc =
      let s := groupStart.getD c 0
      let e := groupStart.getD (c + 1) 0
      assignBucketIdsAux ((grouped.drop s).take (e - s)) (e - s)
        (buildLocalIdAux grouped groupStart c acc) := by rfl

/-- Compute depths `dep[0] = 0`, `dep[j] = dep[par[j]] + 1` for a tree with `par[j] < j`. -/
def computeDepthFromParentAux (par : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    let prev := computeDepthFromParentAux par k
    prev ++ [prev.getD (par.getD (k + 1) 0) 0 + 1]

theorem computeDepthFromParentAux_spec (par : List ℕ) (M : ℕ)
    (hpar : ∀ j, 1 ≤ j → j < M → par.getD j 0 < j) :
    ∀ k < M,
      let dep := computeDepthFromParentAux par k
      dep.length = k + 1 ∧
      dep.getD 0 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ k → dep.getD j 0 = dep.getD (par.getD j 0) 0 + 1) ∧
      (∀ j ≤ k, dep.getD j 0 ≤ j)
  | 0, _ => ⟨rfl, rfl, fun _ h1 h2 => by omega, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simp [computeDepthFromParentAux]⟩
  | k + 1, hk => by
    have ih := computeDepthFromParentAux_spec par M hpar k (by omega)
    set prev := computeDepthFromParentAux par k
    obtain ⟨hpl, hp0, hp_rec, hp_le⟩ := ih
    have hpk_lt : par.getD (k + 1) 0 < k + 1 := hpar (k + 1) (by omega) hk
    set v := prev.getD (par.getD (k + 1) 0) 0 + 1
    have hget : ∀ j ≤ k + 1, (prev ++ [v]).getD j 0 =
        if j = k + 1 then v else prev.getD j 0 := fun j hj => by
      by_cases hjk : j = k + 1
      · rw [hjk]; simp only [↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hjk, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
    change (prev ++ [v]).length = k + 2 ∧ (prev ++ [v]).getD 0 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → (prev ++ [v]).getD j 0 = (prev ++ [v]).getD (par.getD j 0) 0 + 1) ∧
      (∀ j ≤ k + 1, (prev ++ [v]).getD j 0 ≤ j)
    refine ⟨by simp [hpl],
      (by rw [hget 0 (by omega)]; simp only [show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact hp0),
      fun j hj1 hjk => ?_, fun j hjk => ?_⟩
    · rw [hget j hjk]
      by_cases hjeq : j = k + 1
      · rw [hjeq]; simp only [↓reduceIte]
        rw [hget _ (by omega : par.getD (k + 1) 0 ≤ k + 1)]
        simp only [show par.getD (k + 1) 0 ≠ k + 1 by omega, ↓reduceIte]; rfl
      · simp only [hjeq, ↓reduceIte]
        have hpj := hpar j hj1 (by omega)
        rw [hget _ (by omega : par.getD j 0 ≤ k + 1)]
        simp only [show par.getD j 0 ≠ k + 1 by omega, ↓reduceIte]
        exact hp_rec j hj1 (by omega)
    · rw [hget j hjk]
      by_cases hjeq : j = k + 1
      · subst hjeq
        have := hp_le (par.getD (k + 1) 0) (by omega)
        simp only [↓reduceIte, v]; omega
      · simp only [hjeq, ↓reduceIte]; exact hp_le j (by omega)

/-- Induced tree `T_c` for a single alphabet character `a = sigma[c]` (`main.tex:1052-1058`),
augmented with a Bender–Farach-Colton `O(1)`-query level ancestor structure. -/
structure InducedCharTree where
  /-- Number of nodes `k_c + 1` (`0` = root, `1 .. k_c` = nodes with incoming edge label `a`). -/
  numNodes : ℕ
  /-- Original `T`-node ID for each local node `0 .. k_c` (`origNode[0] = 0`). -/
  origNode : List ℕ
  /-- Parent array in local IDs (length `k_c + 1`). -/
  parent : List ℕ
  /-- Depth array in local IDs (length `k_c + 1`). -/
  depth : List ℕ
  /-- `O(1)`-query Bender–Farach-Colton level ancestor structure on `T_c`. -/
  la : LevelAncestorDS
  /-- Stored space of `T_c` (`O(k_c + 1)`). -/
  space : ℕ
  /-- Build steps of `T_c` (`O(k_c + 1)`). -/
  buildSteps : ℕ

/-- Build the induced tree `T_c` from bucket `B_c` (`k_c` original nodes in increasing order),
`naTable`, and shared `localId`. -/
def buildInducedCharTree (T : RevTrie α) (naTable : List (List ℕ)) (localId : List ℕ)
    (c : ℕ) (bucket : List ℕ) : InducedCharTree :=
  let M := bucket.length + 1
  let origNode := 0 :: bucket
  let par := 0 :: bucket.map fun u =>
    localId.getD ((naTable.getD (T.parent.getD u 0) []).getD c 0) 0
  let dep := computeDepthFromParentAux par (M - 1)
  let sortedE := sortTreeEdges par (List.replicate M 0) M 1
  let la := buildLevelAncestor par dep sortedE.edges sortedE.edgeStart M
  { numNodes := M
    origNode := origNode
    parent := par
    depth := dep
    la := la
    space := origNode.length + par.length + dep.length + la.space
    buildSteps := 3 * M + sortedE.steps + la.buildSteps }

theorem buildInducedCharTree_fields (T : RevTrie α) (naTable : List (List ℕ)) (localId : List ℕ)
    (c : ℕ) (bucket : List ℕ) :
    let M := bucket.length + 1
    let origNode := 0 :: bucket
    let par := 0 :: bucket.map fun u =>
      localId.getD ((naTable.getD (T.parent.getD u 0) []).getD c 0) 0
    let dep := computeDepthFromParentAux par (M - 1)
    let sortedE := sortTreeEdges par (List.replicate M 0) M 1
    let la := buildLevelAncestor par dep sortedE.edges sortedE.edgeStart M
    buildInducedCharTree T naTable localId c bucket =
      { numNodes := M
        origNode := origNode
        parent := par
        depth := dep
        la := la
        space := origNode.length + par.length + dep.length + la.space
        buildSteps := 3 * M + sortedE.steps + la.buildSteps } := by rfl

/-- Key induced-tree lemma: for a valid character tree `T_c`, any `x < N`, and any `T`-ancestor
`z'` of `x`, `lza` is a `T_c`-ancestor of `lya`, and `dep_c[lza] < dep_c[lya]` iff there exists
a `c`-labeled node strictly below `z'` on `x ⇝ z'`; in that case the child `wa` of `lza` on
`lza ⇝ lya` maps to the unique shallowest such node `w`. -/
theorem inducedTree_shallowest_spec (T : RevTrie α) (lIdx : List ℕ)
    (naTable : List (List ℕ)) (localId : List ℕ) (c : ℕ)
    (M : ℕ) (origNode par dep : List ℕ)
    (hna : ∀ u < T.numNodes,
      let y := (naTable.getD u []).getD c 0
      y ≤ u ∧ IsTreeAnc T.parent y u ∧
      (y ≠ 0 → lIdx.getD y 0 = c) ∧
      (∀ w < T.numNodes, 1 ≤ w → IsTreeAnc T.parent w u → lIdx.getD w 0 = c →
        IsTreeAnc T.parent w y))
    (horig_0 : origNode.getD 0 0 = 0)
    (hloc_bij : ∀ u < T.numNodes, (u = 0 ∨ (1 ≤ u ∧ lIdx.getD u 0 = c)) →
      localId.getD u 0 < M ∧ origNode.getD (localId.getD u 0) 0 = u ∧
      (localId.getD u 0 = 0 ↔ u = 0))
    (horig_mem : ∀ j < M, origNode.getD j 0 < T.numNodes ∧
      (j = 0 → origNode.getD j 0 = 0) ∧
      (1 ≤ j → 1 ≤ origNode.getD j 0 ∧ lIdx.getD (origNode.getD j 0) 0 = c ∧
        localId.getD (origNode.getD j 0) 0 = j))
    (hpar_eq : ∀ j, 1 ≤ j → j < M →
      par.getD j 0 < j ∧
      par.getD j 0 =
        localId.getD ((naTable.getD (T.parent.getD (origNode.getD j 0) 0) []).getD c 0) 0)
    (hdep0 : dep.getD 0 0 = 0)
    (hdep_rec : ∀ j, 1 ≤ j → j < M → dep.getD j 0 = dep.getD (par.getD j 0) 0 + 1) :
    ∀ x z', x < T.numNodes → z' < T.numNodes → IsTreeAnc T.parent z' x →
      let ya := (naTable.getD x []).getD c 0
      let za := (naTable.getD z' []).getD c 0
      let lya := localId.getD ya 0
      let lza := localId.getD za 0
      lya < M ∧ lza < M ∧
      dep.getD lza 0 ≤ dep.getD lya 0 ∧
      (dep.getD lza 0 < dep.getD lya 0 →
        let wa := parentAnc par (dep.getD lya 0 - dep.getD lza 0 - 1) lya
        let w := origNode.getD wa 0
        wa < M ∧ w < T.numNodes ∧ 1 ≤ w ∧ lIdx.getD w 0 = c ∧
        IsTreeAnc T.parent w x ∧ IsTreeAnc T.parent z' w ∧ w ≠ z' ∧
        ∀ v < T.numNodes, 1 ≤ v → lIdx.getD v 0 = c →
          IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v ≠ z' →
          T.depth.getD w 0 ≤ T.depth.getD v 0) ∧
      (dep.getD lya 0 ≤ dep.getD lza 0 →
        ∀ v < T.numNodes, 1 ≤ v → lIdx.getD v 0 = c →
          IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v = z') := by
  have hanc0 : ∀ u < T.numNodes, IsTreeAnc T.parent 0 u := fun u hu => by
    obtain ⟨hpaN, hdep, hanc⟩ :=
      parentAnc_lt_and_depth T.validTree (T.depth.getD u 0) u hu (le_refl _)
    have hz : parentAnc T.parent (T.depth.getD u 0) u = 0 := by
      by_contra hne
      have := (T.validTree.2.2.1 _ hpaN hne).2; omega
    rwa [hz] at hanc
  have hstep_anc : ∀ j, 1 ≤ j → j < M →
      IsTreeAnc T.parent (origNode.getD (par.getD j 0) 0) (origNode.getD j 0) ∧
      T.depth.getD (origNode.getD (par.getD j 0) 0) 0 < T.depth.getD (origNode.getD j 0) 0 := by
    intro j hj1 hjM
    obtain ⟨hwN, _, hw_pos⟩ := horig_mem j hjM
    obtain ⟨hw1, _, _⟩ := hw_pos hj1
    obtain ⟨hpj_lt, hpj_eq⟩ := hpar_eq j hj1 hjM
    have hpuN : T.parent.getD (origNode.getD j 0) 0 < T.numNodes :=
      (T.validTree.2.2.1 _ hwN (by omega)).1
    have hpu_dep := (T.validTree.2.2.1 _ hwN (by omega)).2
    obtain ⟨hy_le, hy_anc, hy_c, _⟩ := hna (T.parent.getD (origNode.getD j 0) 0) hpuN
    set y := (naTable.getD (T.parent.getD (origNode.getD j 0) 0) []).getD c 0
    have hy_in : y = 0 ∨ (1 ≤ y ∧ lIdx.getD y 0 = c) := by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · exact Or.inr ⟨by omega, hy_c hy0⟩
    have horig_p : origNode.getD (par.getD j 0) 0 = y := by
      rw [hpj_eq]; exact (hloc_bij y (by omega) hy_in).2.1
    rw [horig_p]
    have hanc_w : IsTreeAnc T.parent y (origNode.getD j 0) :=
      hy_anc.trans (IsTreeAnc.step (by omega) (IsTreeAnc.refl _))
    have hdep_y := (depth_le_of_isTreeAnc T.validTree hpuN hy_anc).1
    exact ⟨hanc_w, by omega⟩
  have hpa_prop : ∀ d k, k < M → d ≤ dep.getD k 0 →
      parentAnc par d k < M ∧
      dep.getD (parentAnc par d k) 0 = dep.getD k 0 - d ∧
      IsTreeAnc T.parent (origNode.getD (parentAnc par d k) 0) (origNode.getD k 0) := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      rw [parentAnc_zero]; exact ⟨hk, by omega, IsTreeAnc.refl _⟩
    | succ d' ih =>
      intro k hk hd
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; omega
      obtain ⟨hpk_lt, _⟩ := hpar_eq k hk1 hk
      have hdk := hdep_rec k hk1 hk
      obtain ⟨h1, h2, h3⟩ := ih (par.getD k 0) (by omega) (by omega)
      rw [parentAnc_succ]
      exact ⟨h1, by omega, h3.trans (hstep_anc k hk1 hk).1⟩
  have hanc_lift : ∀ b < M, ∀ a < M,
      IsTreeAnc T.parent (origNode.getD a 0) (origNode.getD b 0) →
      IsTreeAnc par a b ∧ dep.getD a 0 ≤ dep.getD b 0 ∧
      (dep.getD a 0 = dep.getD b 0 → a = b) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hbM a haM hanc
      by_cases hab : a = b
      · subst hab; exact ⟨IsTreeAnc.refl _, le_refl _, fun _ => rfl⟩
      · have hb1 : 1 ≤ b := by
          by_contra h0; have hb0 : b = 0 := by omega
          subst hb0
          have ha1 : 1 ≤ a := by omega
          obtain ⟨haN, _, ha_pos'⟩ := horig_mem a haM
          obtain ⟨ha_pos, _, _⟩ := ha_pos' ha1
          rw [horig_0] at hanc
          have := (depth_le_of_isTreeAnc T.validTree (by have := T.validTree.1; omega) hanc).1
          have := (T.validTree.2.2.1 _ haN (by omega)).2
          have := T.validTree.2.1; omega
        obtain ⟨hbN, _, hb_pos'⟩ := horig_mem b hbM
        obtain ⟨hb_pos, _, _⟩ := hb_pos' hb1
        obtain ⟨haN, ha0, ha_pos⟩ := horig_mem a haM
        obtain ⟨hpb_lt, hpb_eq⟩ := hpar_eq b hb1 hbM
        have hdb := hdep_rec b hb1 hbM
        have hne_orig : origNode.getD a 0 ≠ origNode.getD b 0 := by
          intro heq
          rcases Nat.eq_zero_or_pos a with rfl | ha1
          · rw [horig_0] at heq; omega
          · have h1 := (ha_pos ha1).2.2
            have h2 := (horig_mem b hbM).2.2 hb1 |>.2.2
            rw [heq] at h1; exact hab (h1.symm.trans h2)
        have hanc_p :
            IsTreeAnc T.parent (origNode.getD a 0) (T.parent.getD (origNode.getD b 0) 0) := by
          generalize hbo : origNode.getD b 0 = ob at hanc hne_orig ⊢
          cases hanc with
          | refl => exact absurd rfl hne_orig
          | step _ h => exact h
        have hpbN : T.parent.getD (origNode.getD b 0) 0 < T.numNodes :=
          (T.validTree.2.2.1 _ hbN (by omega)).1
        obtain ⟨hy_le, hy_anc, hy_c, hy_max⟩ := hna (T.parent.getD (origNode.getD b 0) 0) hpbN
        set y := (naTable.getD (T.parent.getD (origNode.getD b 0) 0) []).getD c 0
        have hy_in : y = 0 ∨ (1 ≤ y ∧ lIdx.getD y 0 = c) := by
          by_cases hy0 : y = 0; · exact Or.inl hy0
          · exact Or.inr ⟨by omega, hy_c hy0⟩
        have horig_pb : origNode.getD (par.getD b 0) 0 = y := by
          rw [hpb_eq]; exact (hloc_bij y (by omega) hy_in).2.1
        have hanc_pb : IsTreeAnc T.parent (origNode.getD a 0) (origNode.getD (par.getD b 0) 0) := by
          rw [horig_pb]
          rcases Nat.eq_zero_or_pos a with rfl | ha1
          · rw [horig_0]; exact hanc0 _ (by omega)
          · obtain ⟨ha_p1, ha_lc, _⟩ := ha_pos ha1
            exact hy_max (origNode.getD a 0) haN ha_p1 hanc_p ha_lc
        obtain ⟨hrec_anc, hrec_dep, _⟩ := ih (par.getD b 0) hpb_lt (by omega) a haM hanc_pb
        exact ⟨IsTreeAnc.step (by omega) hrec_anc, by omega, fun h => by omega⟩
  have hpa_eq_anc : ∀ b < M, ∀ a < M, IsTreeAnc par a b →
      parentAnc par (dep.getD b 0 - dep.getD a 0) b = a := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hbM a haM hanc
      cases hanc with
      | refl => simp [parentAnc_zero]
      | step hb0 hanc' =>
        obtain ⟨hpb_lt, _⟩ := hpar_eq b (by omega) hbM
        have hdb := hdep_rec b (by omega) hbM
        have hrec_dep : dep.getD a 0 ≤ dep.getD (par.getD b 0) 0 := by
          have hdep_le_par : ∀ x y, y < M → IsTreeAnc par x y → dep.getD x 0 ≤ dep.getD y 0 := by
            intro x y hyM hxy
            induction hxy with
            | refl => exact le_refl _
            | step hne hrest ih_r =>
              rename_i z
              obtain ⟨hpz_lt, _⟩ := hpar_eq z (by omega) hyM
              have hdz := hdep_rec z (by omega) hyM
              have := ih_r (by omega); omega
          exact hdep_le_par a (par.getD b 0) (by omega) hanc'
        have hsub : dep.getD b 0 - dep.getD a 0 = (dep.getD (par.getD b 0) 0 - dep.getD a 0) + 1 :=
          by omega
        rw [hsub, parentAnc_succ]
        exact ih (par.getD b 0) hpb_lt (by omega) a haM hanc'
  intro x z' hx hz' hzx
  obtain ⟨hya_le, hya_anc, hya_c, hya_max⟩ := hna x hx
  obtain ⟨hza_le, hza_anc, hza_c, hza_max⟩ := hna z' hz'
  set ya := (naTable.getD x []).getD c 0
  set za := (naTable.getD z' []).getD c 0
  have hya_in : ya = 0 ∨ (1 ≤ ya ∧ lIdx.getD ya 0 = c) := by
    by_cases h0 : ya = 0; · exact Or.inl h0
    · exact Or.inr ⟨by omega, hya_c h0⟩
  have hza_in : za = 0 ∨ (1 ≤ za ∧ lIdx.getD za 0 = c) := by
    by_cases h0 : za = 0; · exact Or.inl h0
    · exact Or.inr ⟨by omega, hza_c h0⟩
  obtain ⟨hlya_M, hlya_orig, hlya_0⟩ := hloc_bij ya (by omega) hya_in
  obtain ⟨hlza_M, hlza_orig, hlza_0⟩ := hloc_bij za (by omega) hza_in
  set lya := localId.getD ya 0
  set lza := localId.getD za 0
  have hza_ya : IsTreeAnc T.parent za ya := by
    by_cases h0 : za = 0
    · rw [h0]; exact hanc0 ya (by omega)
    · exact hya_max za (by omega) (by omega) (hza_anc.trans hzx) (hza_c h0)
  have hlift := hanc_lift lya hlya_M lza hlza_M (by rw [hlza_orig, hlya_orig]; exact hza_ya)
  obtain ⟨hlza_anc_lya, hd_le, hd_eq_imp⟩ := hlift
  refine ⟨hlya_M, hlza_M, hd_le, fun hd_lt => ?_, fun hd_ge v hv hv1 hvc hvx hzv => ?_⟩
  · change dep.getD lza 0 < dep.getD lya 0 at hd_lt
    set d := dep.getD lya 0 - dep.getD lza 0 - 1
    set wa := parentAnc par d lya
    set w := origNode.getD wa 0
    obtain ⟨hwa_M, hwa_dep, hwa_tanc⟩ := hpa_prop d lya hlya_M (by omega)
    rw [hlya_orig] at hwa_tanc
    have hwa_ne0 : wa ≠ 0 := by
      intro h0; change dep.getD wa 0 = _ at hwa_dep; rw [h0, hdep0] at hwa_dep; omega
    obtain ⟨hwN, _, hw_pos⟩ := horig_mem wa hwa_M
    obtain ⟨hw1, hwc, hw_loc⟩ := hw_pos (by omega)
    have hpar_wa : par.getD wa 0 = lza := by
      have h1 := hpa_eq_anc lya hlya_M lza hlza_M hlza_anc_lya
      have hd_sub : dep.getD lya 0 - dep.getD lza 0 = d + 1 := by omega
      rw [hd_sub, parentAnc_succ_right] at h1
      exact h1
    have hw_anc_x : IsTreeAnc T.parent w x := hwa_tanc.trans hya_anc
    have hdep_za_lt_w : T.depth.getD za 0 < T.depth.getD w 0 := by
      have h := (hstep_anc wa (by omega) hwa_M).2
      rw [hpar_wa, hlza_orig] at h; exact h
    have hdep_z_lt_w : T.depth.getD z' 0 < T.depth.getD w 0 := by
      by_contra hle
      have hge : T.depth.getD w 0 ≤ T.depth.getD z' 0 := by omega
      have hw_anc_z' : IsTreeAnc T.parent w z' := by
        have h1 := parentAnc_eq_of_isTreeAnc T.validTree hx hw_anc_x
        have h2 := parentAnc_eq_of_isTreeAnc T.validTree hx hzx
        have hdx_w := (depth_le_of_isTreeAnc T.validTree hx hw_anc_x).1
        have hdx_z := (depth_le_of_isTreeAnc T.validTree hx hzx).1
        have hsub : T.depth.getD x 0 - T.depth.getD w 0 =
            (T.depth.getD z' 0 - T.depth.getD w 0) + (T.depth.getD x 0 - T.depth.getD z' 0) := by
          omega
        rw [hsub, parentAnc_add, h2] at h1
        rw [← h1]
        exact (parentAnc_lt_and_depth T.validTree (T.depth.getD z' 0 - T.depth.getD w 0) z' hz'
          (by omega)).2.2
      have hw_anc_za := hza_max w hwN hw1 hw_anc_z' hwc
      have := (depth_le_of_isTreeAnc T.validTree (by omega) hw_anc_za).1
      omega
    have hz_anc_w : IsTreeAnc T.parent z' w := by
      have h1 := parentAnc_eq_of_isTreeAnc T.validTree hx hw_anc_x
      have h2 := parentAnc_eq_of_isTreeAnc T.validTree hx hzx
      have hdx_w := (depth_le_of_isTreeAnc T.validTree hx hw_anc_x).1
      have hsub : T.depth.getD x 0 - T.depth.getD z' 0 =
          (T.depth.getD w 0 - T.depth.getD z' 0) + (T.depth.getD x 0 - T.depth.getD w 0) := by omega
      rw [hsub, parentAnc_add, h1] at h2
      rw [← h2]
      exact (parentAnc_lt_and_depth T.validTree (T.depth.getD w 0 - T.depth.getD z' 0) w hwN
        (by omega)).2.2
    refine ⟨hwa_M, hwN, hw1, hwc, hw_anc_x, hz_anc_w,
      fun heq => by change w = z' at heq; rw [heq] at hdep_z_lt_w; omega,
      fun v hv hv1 hvc hvx hzv hvne => ?_⟩
    obtain ⟨hlv_M, hlv_orig, _⟩ := hloc_bij v hv (Or.inr ⟨hv1, hvc⟩)
    set lv := localId.getD v 0
    have hv_anc_ya := hya_max v hv hv1 hvx hvc
    have hza_anc_v : IsTreeAnc T.parent za v := hza_anc.trans hzv
    obtain ⟨hlv_anc_lya, hdv_le, _⟩ :=
      hanc_lift lya hlya_M lv hlv_M (by rw [hlv_orig, hlya_orig]; exact hv_anc_ya)
    obtain ⟨hlza_anc_lv, hdz_le, hdz_eq⟩ :=
      hanc_lift lv hlv_M lza hlza_M (by rw [hlza_orig, hlv_orig]; exact hza_anc_v)
    have hlv_ne_lza : lv ≠ lza := by
      intro heq
      have hveq : v = za := by rw [← hlv_orig, heq, hlza_orig]
      have hdv_gt : T.depth.getD z' 0 < T.depth.getD v 0 :=
        (depth_le_of_isTreeAnc T.validTree hv hzv).2 (Ne.symm hvne)
      have hdz_le_za := (depth_le_of_isTreeAnc T.validTree hz' hza_anc).1
      rw [hveq] at hdv_gt; omega
    have hdz_lt_dv : dep.getD lza 0 < dep.getD lv 0 := by
      by_contra hge; exact hlv_ne_lza (hdz_eq (by omega)).symm
    have hsub_d : dep.getD lv 0 - dep.getD lza 0 - 1 + (dep.getD lya 0 - dep.getD lv 0) = d := by
      omega
    have hwa_eq_lv : parentAnc par (dep.getD lv 0 - dep.getD lza 0 - 1) lv = wa := by
      have h1 := hpa_eq_anc lya hlya_M lv hlv_M hlv_anc_lya
      calc parentAnc par (dep.getD lv 0 - dep.getD lza 0 - 1) lv
          = parentAnc par (dep.getD lv 0 - dep.getD lza 0 - 1)
              (parentAnc par (dep.getD lya 0 - dep.getD lv 0) lya) := by rw [h1]
        _ = parentAnc par
              (dep.getD lv 0 - dep.getD lza 0 - 1 + (dep.getD lya 0 - dep.getD lv 0)) lya := by
            rw [← parentAnc_add]
        _ = wa := by rw [hsub_d]
    have hwa_tanc_v := (hpa_prop (dep.getD lv 0 - dep.getD lza 0 - 1) lv hlv_M (by omega)).2.2
    rw [hwa_eq_lv, hlv_orig] at hwa_tanc_v
    exact (depth_le_of_isTreeAnc T.validTree hv hwa_tanc_v).1
  · change dep.getD lya 0 ≤ dep.getD lza 0 at hd_ge
    have hl_eq : lza = lya := hd_eq_imp (by omega)
    have hyz_eq : za = ya := by rw [← hlza_orig, hl_eq, hlya_orig]
    have hv_anc_ya := hya_max v hv hv1 hvx hvc
    have hv_anc_z' : IsTreeAnc T.parent v z' := (hyz_eq ▸ hv_anc_ya).trans hza_anc
    have h1 := (depth_le_of_isTreeAnc T.validTree hz' hv_anc_z').1
    have h2 := (depth_le_of_isTreeAnc T.validTree hv hzv).1
    by_contra hne
    have := (depth_le_of_isTreeAnc T.validTree hv hzv).2 (Ne.symm hne)
    omega

end

end Papers.arxiv_2106_01595
