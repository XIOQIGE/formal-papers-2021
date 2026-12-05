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

public import Papers.arxiv_2106_01595.TrieRandomAccessCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Random-Access PD Queries on Reversed Tries (Lemma 8)

Formalizes Lemma 8 (`lem:nearest_ancestor`, `main.tex:910-956`) of
Nishimoto–Fujisato–Nakashima–Inenaga (`arXiv:2106.01595`):

* **Counterexample to the literal `na(x, a)` proof (`main.tex:931-936`)**:
  `nearestAncestor_literal_counterexample` proves that querying the deepest `a`-labeled ancestor
  `na(x, a)` can miss a shallower `a`-edge strictly below `z' = anc(x, ℓ - 1)` (on the 5-node
  reversed path with `triePathStr T 4 = [1, 2, 1, 2]` and `ℓ = 4`, `literalNAQuery` returns `2`
  whereas `pdAt [1, 2, 1, 2] 3 = 1`).
* **Repaired `O(N(σ_T + 1))`-space / `O(N(σ_T + 1))`-build / `O(σ_T + 1)`-query data structure**:
  For each distinct edge label `a = sigma[c]` (`c < σ_T`), we construct the induced tree `T_c`
  consisting of the root and all nodes whose incoming edge has label `a`, equip `T` and each
  `T_c` with the `O(1)`-query Bender–Farach-Colton level ancestor structure (`LevelAncestor.lean`),
  and store the `N × σ_T` nearest-ancestor table `naTable[u][c]`. To answer `(x, ℓ)`, we find
  `z' = anc_T(x, ℓ - 1)` (`O(1)`) and for each `c < σ_T` with `sigma[c] ≤ label(z')` jump in
  `T_c` from `na[x][c]` to the child of `na[z'][c]` on that path (`O(1)`), yielding the exact
  shallowest `a`-edge strictly below `z'` and hence `pdAt ((triePathStr T x).take ℓ) (ℓ - 1)` in
  `O(σ_T + 1)` elementary steps (`buildPDRandomAccess_spec`).
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.Algorithms

/-! ### Counterexample to the Literal `na(x, a)` Proof (`main.tex:931-936`) -/

section LiteralCounterexample

variable {α : Type*} [LinearOrder α]

/-- Nearest ancestor `na(x, a)` of `x` whose incoming edge has label `a` (or root `0` if none),
matching `main.tex:921-925`. -/
def literalNAAncAux (T : RevTrie α) (a : α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, u =>
    if u = 0 then 0
    else if T.labelD u = a then u
    else literalNAAncAux T a k (T.parent.getD u 0)

/-- Nearest ancestor `na(x, a)` in `T` (`main.tex:921-925`). -/
def literalNAAnc (T : RevTrie α) (x : ℕ) (a : α) : ℕ :=
  literalNAAncAux T a (T.depth.getD x 0) x

/-- Update running minimum over positive candidate distances (`0` represents empty set `D`). -/
def minPosCand (best cand : ℕ) : ℕ :=
  if best = 0 then cand else min best cand

/-- Literal query algorithm from the proof of Lemma 8 (`main.tex:927-936`): computes
`min { depth(na(x, a)) - depth(z') | a ∈ Σ_T, depth(na(x, a)) > depth(z'), a ≤ label(z') }`
(returning `0` if `D` is empty). -/
def literalNAQuery (T : RevTrie α) (x ℓ : ℕ) : ℕ :=
  let z' := parentAnc T.parent (ℓ - 1) x
  let b := T.labelD z'
  let dz := T.depth.getD z' 0
  (trieAlphabet T).foldl
    (fun best a =>
      let ya := literalNAAnc T x a
      let dy := T.depth.getD ya 0
      if dz < dy ∧ a ≤ b then minPosCand best (dy - dz) else best)
    0

/-- Concrete 5-node reversed path with `triePathStr 4 = [1, 2, 1, 2]`. -/
private def literalNACounterexampleTrie : RevTrie ℕ where
  numNodes := 5
  parent := [0, 0, 1, 2, 3]
  edgeLabel := [0, 2, 1, 2, 1]
  depth := [0, 1, 2, 3, 4]
  edges := [(0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4)]
  edgeStart := [0, 1, 2, 3, 4, 4]
  validTree := by
    refine ⟨by decide, rfl, fun u hu hu0 => ?_, fun u hu => ?_, fun u hu => ?_,
      fun u hu e he => ?_, fun v hv hv0 => ?_, fun u hu => ?_⟩
    · rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · rw [List.mem_singleton.mp he]; decide
      · exact False.elim (List.not_mem_nil he)
    · rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl <;> decide
    · rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl <;> decide
  parent_len := rfl
  edgeLabel_len := rfl
  depth_len := rfl
  bfs_depth_mono := fun u v huv hv => by
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
        rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
  distinct_sibling_labels := fun u v hu hv hu1 hv1 hpar _ => by
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl <;> simp_all

/-- **Counterexample to the literal `na(x, a)` proof of Lemma 8 (`main.tex:931-936`)**:
on the 5-node reversed path `T` with `triePathStr T 4 = [1, 2, 1, 2]` and `ℓ = 4`,
`literalNAQuery T 4 4 = 2 ≠ 1 = pdAt ((triePathStr T 4).take 4) 3`. -/
theorem nearestAncestor_literal_counterexample :
    ∃ (T : RevTrie ℕ) (x ℓ : ℕ),
      x < T.numNodes ∧ 1 ≤ ℓ ∧ ℓ ≤ T.depth.getD x 0 ∧
      literalNAQuery T x ℓ ≠ pdAt ((triePathStr T x).take ℓ) (ℓ - 1) := by
  set T := literalNACounterexampleTrie
  refine ⟨T, 4, 4, by decide, by decide, by decide, ?_⟩
  have hl1 : T.labelD 1 = 2 := T.labelD_eq_getElem (by decide)
  have hl2 : T.labelD 2 = 1 := T.labelD_eq_getElem (by decide)
  have hl3 : T.labelD 3 = 2 := T.labelD_eq_getElem (by decide)
  have hl4 : T.labelD 4 = 1 := T.labelD_eq_getElem (by decide)
  have hd4 : T.depth.getD 4 0 = 4 := rfl
  have hN5 : T.numNodes = 5 := rfl
  have hpa0 : parentAnc T.parent 0 4 = 4 := parentAnc_zero _ _
  have hpa1 : parentAnc T.parent 1 4 = 3 := by
    rw [parentAnc_succ]; change parentAnc T.parent 0 3 = 3; exact parentAnc_zero _ _
  have hpa2 : parentAnc T.parent 2 4 = 2 := by
    rw [parentAnc_succ]; change parentAnc T.parent 1 3 = 2
    rw [parentAnc_succ]; change parentAnc T.parent 0 2 = 2; exact parentAnc_zero _ _
  have hpa3 : parentAnc T.parent 3 4 = 1 := by
    rw [parentAnc_succ]; change parentAnc T.parent 2 3 = 1
    rw [parentAnc_succ]; change parentAnc T.parent 1 2 = 1
    rw [parentAnc_succ]; change parentAnc T.parent 0 1 = 1; exact parentAnc_zero _ _
  have hstr : triePathStr T 4 = [1, 2, 1, 2] := by
    refine List.ext_getElem (by rw [length_triePathStr]; rfl) fun i hi _ => ?_
    rw [getElem_triePathStr T (by decide) hi]
    rw [length_triePathStr, hd4] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hpa0, hl4]; rfl
    · rw [hpa1, hl3]; rfl
    · rw [hpa2, hl2]; rfl
    · rw [hpa3, hl1]; rfl
  have hpd : pdAt ((triePathStr T 4).take 4) 3 = 1 := by
    rw [hstr]
    exact (pdAt_eq_pos_iff [1, 2, 1, 2] (by decide) (by decide)).mpr
      ⟨2, by decide, by decide, by decide, fun k hk1 hk2 => by omega⟩
  have hna1 : literalNAAnc T 4 1 = 4 := by
    unfold literalNAAnc
    change literalNAAncAux T 1 4 4 = 4
    unfold literalNAAncAux
    simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, hl4]
  have hna2 : literalNAAnc T 4 2 = 3 := by
    unfold literalNAAnc
    change literalNAAncAux T 2 4 4 = 3
    unfold literalNAAncAux
    simp only [show (4 : ℕ) ≠ 0 by decide, show T.labelD 4 ≠ 2 by rw [hl4]; decide, ↓reduceIte]
    change literalNAAncAux T 2 3 3 = 3
    unfold literalNAAncAux
    simp only [show (3 : ℕ) ≠ 0 by decide, hl3, ↓reduceIte]
  have hmem_iff : ∀ a, a ∈ trieAlphabet T ↔ a = 1 ∨ a = 2 := fun a => by
    rw [mem_trieAlphabet_iff]
    constructor
    · rintro ⟨u, hu1, huN, rfl⟩
      rw [hN5] at huN
      rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl
      · exact Or.inr hl1
      · exact Or.inl hl2
      · exact Or.inr hl3
      · exact Or.inl hl4
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, hl2⟩
      · exact ⟨1, by decide, by decide, hl1⟩
  have hq : literalNAQuery T 4 4 = 2 := by
    unfold literalNAQuery
    dsimp only
    rw [hpa3, hl1]
    set step : ℕ → ℕ → ℕ := fun best a =>
      let ya := literalNAAnc T 4 a
      let dy := T.depth.getD ya 0
      if T.depth.getD 1 0 < dy ∧ a ≤ 2 then minPosCand best (dy - T.depth.getD 1 0) else best
    have hstep1 : ∀ best, step best 1 = minPosCand best 3 := fun best => by
      dsimp only [step]; rw [hna1]; rfl
    have hstep2 : ∀ best, step best 2 = minPosCand best 2 := fun best => by
      dsimp only [step]; rw [hna2]; rfl
    have hfold_aux : ∀ (l : List ℕ) (init : ℕ),
        (∀ a ∈ l, a = 1 ∨ a = 2) → (init = 0 ∨ init = 2 ∨ init = 3) →
        (l.foldl step init = 0 ∨ l.foldl step init = 2 ∨ l.foldl step init = 3) ∧
        (init = 2 → l.foldl step init = 2) ∧
        (2 ∈ l → l.foldl step init = 2) := by
      intro l
      induction l with
      | nil =>
        intro init _ hinit
        exact ⟨hinit, fun h => h, fun hm => by simp at hm⟩
      | cons a rest ih =>
        intro init hall hinit
        have hrest : ∀ b ∈ rest, b = 1 ∨ b = 2 := fun b hb => hall b (List.mem_cons_of_mem a hb)
        rcases hall a (List.mem_cons_self) with rfl | rfl
        · have hnext : step init 1 = 2 ∨ step init 1 = 3 := by
            rw [hstep1]
            rcases hinit with rfl | rfl | rfl <;> decide
          have hinit2 : init = 2 → step init 1 = 2 := fun h => by rw [h, hstep1]; decide
          obtain ⟨h1, h2, h3⟩ := ih (step init 1) hrest (Or.inr hnext)
          refine ⟨h1, fun h => h2 (hinit2 h), fun hm => ?_⟩
          rcases List.mem_cons.mp hm with h21 | hm'
          · omega
          · exact h3 hm'
        · have hnext : step init 2 = 2 := by
            rw [hstep2]
            rcases hinit with rfl | rfl | rfl <;> decide
          obtain ⟨h1, h2, _⟩ := ih (step init 2) hrest (Or.inr (Or.inl hnext))
          exact ⟨h1, fun _ => h2 hnext, fun _ => h2 hnext⟩
    exact (hfold_aux (trieAlphabet T) 0 (fun a ha => (hmem_iff a).mp ha) (Or.inl rfl)).2.2
      ((hmem_iff 2).mpr (Or.inr rfl))
  rw [hq, hpd]; decide

end LiteralCounterexample

/-! ### Repaired Lemma 8: Induced Trees `T_a` + Level Ancestor (`O(N σ_T)` space, `O(σ_T)` query) -/

section PDRandomAccess

variable {α : Type*} [LinearOrder α]

/-- Repaired Lemma 8 (`lem:nearest_ancestor`, `main.tex:910-956`) random-access `PD` data
structure of size `O(N(σ_T + 1))` answering queries in `O(σ_T + 1)` time. -/
structure PDRandomAccessDS (α : Type*) where
  /-- Number of nodes `N` of `T`. -/
  numNodes : ℕ
  /-- Distinct edge labels `sigma` of `T` (length `σ_T`). -/
  sigma : List α
  /-- Index map `labelIdx[u] < σ_T` for non-root `u < N`. -/
  labelIdx : List ℕ
  /-- `O(1)`-query level ancestor structure on `T`. -/
  laT : LevelAncestorDS
  /-- `N × σ_T` table of nearest `c`-labeled ancestors `naTable[u][c]`. -/
  naTable : List (List ℕ)
  /-- Shared local-node ID `localId[u]` inside `T_{labelIdx[u]}` (`localId[0] = 0`). -/
  localId : List ℕ
  /-- Induced character trees `T_c` for `c = 0 .. σ_T - 1`. -/
  induced : List InducedCharTree
  /-- Total elementary preprocessing steps (`O(N(σ_T + 1))`). -/
  buildSteps : ℕ
  /-- Total stored space (`O(N(σ_T + 1))`). -/
  space : ℕ

/-- Build the repaired Lemma 8 random-access `PD` data structure in `O(N(σ_T + 1))` time and
space. -/
def buildPDRandomAccess (T : RevTrie α) : PDRandomAccessDS α :=
  let N := T.numNodes
  let (sigma, lIdx, stAlpha) := collectTrieAlphabet T
  let sig := sigma.length
  let laT := buildLevelAncestor T.parent T.depth T.edges T.edgeStart N
  let naTable := buildNATableAux T lIdx sig (N - 1)
  let nonRoot := (List.range (N - 1)).map (· + 1)
  let (grouped, groupStart, stGrp) :=
    countingSortPass (fun u => lIdx.getD u 0) nonRoot 0 sig
  let localId := buildLocalIdAux grouped groupStart sig (List.replicate N 0)
  let induced := (List.range sig).map fun c =>
    let s := groupStart.getD c 0
    let e := groupStart.getD (c + 1) 0
    buildInducedCharTree T naTable localId c ((grouped.drop s).take (e - s))
  let indSpace := induced.foldl (fun acc t => acc + t.space) 0
  let indSteps := induced.foldl (fun acc t => acc + t.buildSteps) 0
  let sp := sig + lIdx.length + laT.space + N * sig + localId.length + indSpace
  let st := stAlpha + laT.buildSteps + N * (sig + 1) + stGrp + N + sig + indSteps
  { numNodes := N
    sigma := sigma
    labelIdx := lIdx
    laT := laT
    naTable := naTable
    localId := localId
    induced := induced
    buildSteps := st
    space := sp }

/-- Loop over characters `c = 0 .. k - 1` finding the minimum positive distance
`T.depth[w] - T.depth[z']` among `c`-labeled edges strictly below `z'` on `x ⇝ z'` with
`sigma[c] ≤ b`. -/
def pdQueryLoopAux (T : RevTrie α) (ds : PDRandomAccessDS α) (x z' : ℕ) (b : α) :
    ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | c + 1 =>
    let (bestPrev, stPrev) := pdQueryLoopAux T ds x z' b c
    let a := ds.sigma.getD c (T.labelD 0)
    if a ≤ b then
      let ya := (ds.naTable.getD x []).getD c 0
      let za := (ds.naTable.getD z' []).getD c 0
      let lya := ds.localId.getD ya 0
      let lza := ds.localId.getD za 0
      match ds.induced[c]? with
      | none => (bestPrev, stPrev + 2)
      | some tc =>
        let dya := tc.depth.getD lya 0
        let dza := tc.depth.getD lza 0
        if dza < dya then
          let (wa, stLA) := laQuery tc.la lya (dya - dza - 1)
          let w := tc.origNode.getD wa 0
          let cand := T.depth.getD w 0 - T.depth.getD z' 0
          (minPosCand bestPrev cand, stPrev + stLA + 3)
        else
          (bestPrev, stPrev + 2)
    else
      (bestPrev, stPrev + 2)

/-- Answer the Lemma 8 random-access query `(x, ℓ)` (`1 ≤ ℓ ≤ depth[x]`), returning
`(pdAt ((triePathStr T x).take ℓ) (ℓ - 1), querySteps)`. -/
def pdRandomAccessQuery (T : RevTrie α) (ds : PDRandomAccessDS α) (x ℓ : ℕ) : ℕ × ℕ :=
  let (z', stZ) := laQuery ds.laT x (ℓ - 1)
  let b := T.labelD z'
  let (ans, stL) := pdQueryLoopAux T ds x z' b ds.sigma.length
  (ans, stZ + stL + 1)

/-- Specification of `PDRandomAccessDS` (Lemma 8, `lem:nearest_ancestor`, `main.tex:910-956`). -/
@[expose] def PDRandomAccessSpec (T : RevTrie α) (ds : PDRandomAccessDS α) : Prop :=
  ds.numNodes = T.numNodes ∧
  ds.space ≤ 150 * T.numNodes * (trieAlphabetSize T + 1) + 4 ∧
  ds.buildSteps ≤ 150 * T.numNodes * (trieAlphabetSize T + 1) + 12 ∧
  ∀ x ℓ, x < T.numNodes → 1 ≤ ℓ → ℓ ≤ T.depth.getD x 0 →
    let (ans, st) := pdRandomAccessQuery T ds x ℓ
    ans = pdAt ((triePathStr T x).take ℓ) (ℓ - 1) ∧
    st ≤ 15 * trieAlphabetSize T + 14

/-! ### Verification Helpers for `buildPDRandomAccess_spec` -/

private theorem foldl_add_eq_sum {β : Type*} (f : β → ℕ) :
    ∀ (l : List β) (init : ℕ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum f xs]
    omega

/-- **Main Theorem of `TrieRandomAccess.lean` (Lemma 8, `lem:nearest_ancestor`,
`main.tex:910-956`)**: `buildPDRandomAccess T` constructs an `O(N(σ_T + 1))`-space data structure
in `O(N(σ_T + 1))` steps that answers random-access `PD` queries `(x, ℓ)` in `O(σ_T + 1)` steps. -/
theorem buildPDRandomAccess_spec (T : RevTrie α) :
    PDRandomAccessSpec T (buildPDRandomAccess T) := by
  set N := T.numNodes
  have hN1 : 1 ≤ N := T.validTree.1
  have halpha := collectTrieAlphabet_spec T
  rcases halpha_eq : collectTrieAlphabet T with ⟨sigma, lIdx, stAlpha⟩
  rw [halpha_eq] at halpha; dsimp only at halpha
  obtain ⟨hsig_nd, hsig_len, hsig_iff, hlIdx_l, hlIdx_v, hstAlpha⟩ := halpha
  set sig := sigma.length
  have hsig_le : sig ≤ N - 1 := by rw [hsig_len]; exact trieAlphabetSize_le T
  have hlaT_spec := buildLevelAncestor_spec T.validTree
  set laT := buildLevelAncestor T.parent T.depth T.edges T.edgeStart N
  obtain ⟨_, hlaT_sp, hlaT_st, hlaT_q⟩ := hlaT_spec
  have hna_spec := buildNATableAux_spec T lIdx sig (fun u hu1 huN => (hlIdx_v u hu1 huN).1)
    (N - 1) (le_refl _)
  set naTable := buildNATableAux T lIdx sig (N - 1)
  obtain ⟨hna_l, hna_rowl, hna_0, hna_inv⟩ := hna_spec
  set nonRoot := (List.range (N - 1)).map (· + 1)
  have hnr_l : nonRoot.length = N - 1 := by simp [nonRoot]
  have hnr_get : ∀ j < N - 1, nonRoot.getD j 0 = j + 1 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [nonRoot]
  have hnr_key : ∀ j < nonRoot.length, lIdx.getD (nonRoot.getD j 0) 0 < sig := fun j hj => by
    rw [hnr_l] at hj; rw [hnr_get j hj]; exact (hlIdx_v (j + 1) (by omega) (by omega)).1
  have hcs := countingSortPass_spec (fun u => lIdx.getD u 0) nonRoot 0 sig hnr_key
  have hcs_stab := countingSortPass_stable (fun u => lIdx.getD u 0) id nonRoot 0 sig hnr_key
    (fun i j hij hj => by
      rw [hnr_l] at hj; rw [hnr_get i (by omega), hnr_get j hj]; simp only [id_eq]; omega)
  rcases hcs_eq : countingSortPass (fun u => lIdx.getD u 0) nonRoot 0 sig with
    ⟨grouped, groupStart, stGrp⟩
  rw [hcs_eq] at hcs hcs_stab; dsimp only at hcs hcs_stab
  obtain ⟨hgrp_l, hgs_l, hgs_val, hgrp_scat, hgrp_perm, _, hstGrp⟩ := hcs
  rw [hnr_l] at hgrp_l hstGrp
  have hnr_nd : nonRoot.Nodup :=
    List.nodup_map_iff_inj_on List.nodup_range |>.mpr (fun _ _ _ _ h => by omega)
  have hgrp_nd : grouped.Nodup := hgrp_perm.nodup_iff.mpr hnr_nd
  -- Helper: bucket bounds and membership for every `c < sig`.
  set fkey : ℕ → ℕ := fun k => lIdx.getD (nonRoot.getD k 0) 0
  have hgs_mono : ∀ c ≤ sig,
      groupStart.getD c 0 = Nat.count (fun j => fkey j < c) (N - 1) := fun c hc => by
    simpa [fkey, hnr_l] using hgs_val c hc
  have hgs_0 : groupStart.getD 0 0 = 0 := by rw [hgs_mono 0 (Nat.zero_le _)]; simp
  have hgs_end : groupStart.getD sig 0 = N - 1 := by
    rw [hgs_mono sig (le_refl _), Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (N - 1)).filter (fun j => fkey j < sig) = Finset.range (N - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hj; exact hnr_key j (by omega)
    rw [hfilt, Finset.card_range]
  have hgs_step : ∀ c < sig,
      groupStart.getD c 0 ≤ groupStart.getD (c + 1) 0 ∧
      groupStart.getD (c + 1) 0 ≤ N - 1 := fun c hc => by
    rw [hgs_mono c (by omega), hgs_mono (c + 1) (by omega)]
    exact ⟨by rw [CountingSort.count_lt_succ fkey (N - 1) c]; omega, Nat.count_le _⟩
  -- Every element in bucket `c` is in `1 .. N - 1` with `lIdx = c`, and buckets strictly increase.
  have hbucket_mem : ∀ c < sig, ∀ u,
      u ∈ (grouped.drop (groupStart.getD c 0)).take
        (groupStart.getD (c + 1) 0 - groupStart.getD c 0) ↔
      1 ≤ u ∧ u < N ∧ lIdx.getD u 0 = c := by
    intro c hc u
    have hs_c := hgs_mono c (by omega)
    have hs_c1 := hgs_mono (c + 1) (by omega)
    obtain ⟨hle_c, hle_N⟩ := hgs_step c hc
    constructor
    · intro hm
      obtain ⟨j, hj, hgj⟩ := List.mem_take_iff_getElem.mp hm
      rw [List.getElem_drop] at hgj
      have hu_nr : u ∈ nonRoot :=
        hgrp_perm.mem_iff.mp (hgj ▸ List.getElem_mem (by omega))
      simp only [nonRoot, List.mem_map, List.mem_range] at hu_nr
      obtain ⟨t, ht, rfl⟩ := hu_nr
      have hsc := hgrp_scat t (by omega)
      rw [hnr_get t ht] at hsc
      have hpos_lt : CountingSort.position fkey (N - 1) t < N - 1 :=
        CountingSort.position_lt fkey ht
      have hget_pos : grouped[CountingSort.position fkey (N - 1) t]'(by omega) = t + 1 := by
        have h1 : grouped.getD (CountingSort.position fkey (N - 1) t) 0 = t + 1 := by
          simpa [fkey, hnr_l] using hsc
        rwa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
      have hfin : (⟨CountingSort.position fkey (N - 1) t, by omega⟩ : Fin grouped.length) =
          ⟨groupStart.getD c 0 + j, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hgrp_nd) (hget_pos.trans hgj.symm)
      have hpos_eq : CountingSort.position fkey (N - 1) t = groupStart.getD c 0 + j :=
        congrArg Fin.val hfin
      have hfk := (CountingSort.position_mem_iff fkey ht c).mp
        ⟨by rw [← hs_c]; omega, by rw [← hs_c1]; omega⟩
      simp only [fkey, hnr_get t ht] at hfk
      exact ⟨by omega, by omega, hfk⟩
    · rintro ⟨hu1, huN, huc⟩
      have ht : u - 1 < N - 1 := by omega
      have hsc := hgrp_scat (u - 1) (by omega)
      have hnr_u : nonRoot.getD (u - 1) 0 = u := by rw [hnr_get (u - 1) ht]; omega
      rw [hnr_u] at hsc
      set posU := CountingSort.position fkey (N - 1) (u - 1)
      have hbounds := (CountingSort.position_mem_iff fkey ht c).mpr
        (by simp only [fkey, hnr_u]; exact huc)
      have hge_s : groupStart.getD c 0 ≤ posU := by rw [hs_c]; exact hbounds.1
      have hlt_e : posU < groupStart.getD (c + 1) 0 := by rw [hs_c1]; exact hbounds.2
      refine List.mem_take_iff_getElem.mpr ⟨posU - groupStart.getD c 0,
        by rw [List.length_drop, hgrp_l]; omega, ?_⟩
      rw [List.getElem_drop]
      have h1 : grouped.getD posU 0 = u := by simpa [posU, fkey, hnr_l] using hsc
      have h2 : grouped[posU]'(by omega) = u := by
        rwa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
      convert h2 using 2; omega
  have hbucket_strict : ∀ c < sig, ∀ p q,
      p < q → q < groupStart.getD (c + 1) 0 - groupStart.getD c 0 →
      ((grouped.drop (groupStart.getD c 0)).take
        (groupStart.getD (c + 1) 0 - groupStart.getD c 0)).getD p 0 <
      ((grouped.drop (groupStart.getD c 0)).take
        (groupStart.getD (c + 1) 0 - groupStart.getD c 0)).getD q 0 := by
    intro c hc p q hpq hq
    obtain ⟨hle_c, hle_N⟩ := hgs_step c hc
    set s := groupStart.getD c 0
    set e := groupStart.getD (c + 1) 0
    set b := (grouped.drop s).take (e - s)
    have hsp_lt : s + p < N - 1 := by omega
    have hsq_lt : s + q < N - 1 := by omega
    have hblen : b.length = e - s := by
      simp only [b, List.length_take, List.length_drop, hgrp_l]; omega
    have hgp : b.getD p 0 = grouped.getD (s + p) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [b, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hgq : b.getD q 0 = grouped.getD (s + q) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [b, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    change b.getD p 0 < b.getD q 0
    rw [hgp, hgq]
    have hmem_p : grouped.getD (s + p) 0 ∈ b := by
      rw [← hgp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]; exact List.getElem_mem _
    have hmem_q : grouped.getD (s + q) 0 ∈ b := by
      rw [← hgq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]; exact List.getElem_mem _
    have hkp := ((hbucket_mem c hc _).mp hmem_p).2.2
    have hkq := ((hbucket_mem c hc _).mp hmem_q).2.2
    have hle_id := hcs_stab (s + p) (s + q) (by omega) (by omega) (hkp.trans hkq.symm)
    simp only [id_eq] at hle_id
    have hne_g : grouped.getD (s + p) 0 ≠ grouped.getD (s + q) 0 := by
      have hp' : grouped.getD (s + p) 0 = grouped[s + p]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hq' : grouped.getD (s + q) 0 = grouped[s + q]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hp', hq']
      intro heq
      have hfin : (⟨s + p, by omega⟩ : Fin grouped.length) = ⟨s + q, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hgrp_nd) heq
      have hval := congrArg Fin.val hfin; dsimp only at hval; omega
    omega
  -- Specification of `localId := buildLocalIdAux grouped groupStart sig (List.replicate N 0)`:
  have hloc_spec : ∀ k ≤ sig,
      let loc := buildLocalIdAux grouped groupStart k (List.replicate N 0)
      loc.length = N ∧ loc.getD 0 0 = 0 ∧
      (∀ c < k, ∀ j < groupStart.getD (c + 1) 0 - groupStart.getD c 0,
        loc.getD (((grouped.drop (groupStart.getD c 0)).take
          (groupStart.getD (c + 1) 0 - groupStart.getD c 0)).getD j 0) 0 = j + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [buildLocalIdAux_zero]; exact List.length_replicate, ?_, fun _ hc => by omega⟩
      rw [buildLocalIdAux_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
        Option.getD_some, List.getElem_replicate]
    | succ k' ih =>
      intro hk'
      obtain ⟨hl', h0', hset'⟩ := ih (by omega)
      set acc' := buildLocalIdAux grouped groupStart k' (List.replicate N 0)
      set s := groupStart.getD k' 0
      set e := groupStart.getD (k' + 1) 0
      set bucket := (grouped.drop s).take (e - s)
      obtain ⟨hle_k, hle_N⟩ := hgs_step k' (by omega)
      have hb_len : bucket.length = e - s := by simp [bucket, hgrp_l]; omega
      have hb_nd : bucket.Nodup :=
        hgrp_nd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
      have hb_lt : ∀ j < bucket.length, bucket.getD j 0 < N := fun j hj => by
        have hm : bucket.getD j 0 ∈ bucket := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        exact ((hbucket_mem k' (by omega) _).mp hm).2.1
      have hab := assignBucketIdsAux_spec bucket N hb_nd hb_lt (e - s) (by omega) acc' hl'
      obtain ⟨hout_l, hout_set, hout_pres⟩ := hab
      refine ⟨by rw [buildLocalIdAux_succ]; exact hout_l, ?_, fun c hc j hj => ?_⟩
      · rw [buildLocalIdAux_succ]
        change (assignBucketIdsAux bucket (e - s) acc').getD 0 0 = 0
        rw [hout_pres 0 (by omega) (fun j hj heq => by
          have hm : 0 ∈ bucket := by
            rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              Option.getD_some]; exact List.getElem_mem _
          have := ((hbucket_mem k' (by omega) 0).mp hm).1; omega), h0']
      · rw [buildLocalIdAux_succ]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hck | rfl
        · set bc := (grouped.drop (groupStart.getD c 0)).take
            (groupStart.getD (c + 1) 0 - groupStart.getD c 0)
          set u := bc.getD j 0
          have hu_mem : u ∈ bc := by
            obtain ⟨_, hle_cN⟩ := hgs_step c (by omega)
            have hclen : bc.length = groupStart.getD (c + 1) 0 - groupStart.getD c 0 := by
              simp only [bc, List.length_take, List.length_drop, hgrp_l]; omega
            change bc.getD j 0 ∈ bc
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.getElem_mem _
          obtain ⟨hu1, huN, huc⟩ := (hbucket_mem c (by omega) u).mp hu_mem
          change (assignBucketIdsAux bucket (e - s) acc').getD u 0 = j + 1
          rw [hout_pres u huN (fun j' hj' heq => by
            have hm : u ∈ bucket := by
              rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some]; exact List.getElem_mem _
            have := ((hbucket_mem k' (by omega) u).mp hm).2.2; omega)]
          exact hset' c hck j hj
        · exact hout_set j hj
  set localId := buildLocalIdAux grouped groupStart sig (List.replicate N 0)
  obtain ⟨hloc_l, hloc_0, hloc_set⟩ := hloc_spec sig (le_refl sig)
  -- Per-character induced tree correctness + size bounds!
  set induced := (List.range sig).map fun c =>
    let s := groupStart.getD c 0
    let e := groupStart.getD (c + 1) 0
    buildInducedCharTree T naTable localId c ((grouped.drop s).take (e - s))
  have hind_prop : ∀ c < sig,
      let s := groupStart.getD c 0
      let e := groupStart.getD (c + 1) 0
      let M := (e - s) + 1
      let tc := buildInducedCharTree T naTable localId c ((grouped.drop s).take (e - s))
      tc.numNodes = M ∧
      tc.space ≤ 34 * M + 4 ∧
      tc.buildSteps ≤ 42 * M + 6 ∧
      LevelAncestorSpec tc.parent tc.depth M tc.la ∧
      (∀ x z', x < N → z' < N → IsTreeAnc T.parent z' x →
        let ya := (naTable.getD x []).getD c 0
        let za := (naTable.getD z' []).getD c 0
        let lya := localId.getD ya 0
        let lza := localId.getD za 0
        lya < M ∧ lza < M ∧
        tc.depth.getD lza 0 ≤ tc.depth.getD lya 0 ∧
        (tc.depth.getD lza 0 < tc.depth.getD lya 0 →
          let wa := parentAnc tc.parent (tc.depth.getD lya 0 - tc.depth.getD lza 0 - 1) lya
          let w := tc.origNode.getD wa 0
          wa < M ∧ w < N ∧ 1 ≤ w ∧ lIdx.getD w 0 = c ∧
          IsTreeAnc T.parent w x ∧ IsTreeAnc T.parent z' w ∧ w ≠ z' ∧
          ∀ v < N, 1 ≤ v → lIdx.getD v 0 = c →
            IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v ≠ z' →
            T.depth.getD w 0 ≤ T.depth.getD v 0) ∧
        (tc.depth.getD lya 0 ≤ tc.depth.getD lza 0 →
          ∀ v < N, 1 ≤ v → lIdx.getD v 0 = c →
            IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v = z')) := by
    intro c hc
    set s := groupStart.getD c 0
    set e := groupStart.getD (c + 1) 0
    set bucket := (grouped.drop s).take (e - s)
    obtain ⟨hle_c, hle_N⟩ := hgs_step c hc
    have hb_len : bucket.length = e - s := by simp [bucket, hgrp_l]; omega
    set M := e - s + 1
    set origNode := 0 :: bucket
    set par := 0 :: bucket.map fun u =>
      localId.getD ((naTable.getD (T.parent.getD u 0) []).getD c 0) 0
    have hloc_bij : ∀ u < N, (u = 0 ∨ (1 ≤ u ∧ lIdx.getD u 0 = c)) →
        localId.getD u 0 < M ∧ origNode.getD (localId.getD u 0) 0 = u ∧
        (localId.getD u 0 = 0 ↔ u = 0) := by
      intro u hu hor
      rcases hor with rfl | ⟨hu1, huc⟩
      · rw [hloc_0]; exact ⟨by omega, rfl, by simp⟩
      · have hm : u ∈ bucket := (hbucket_mem c hc u).mpr ⟨hu1, hu, huc⟩
        obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hm
        have hbg : bucket.getD j 0 = u := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hgj]
        have hl_eq : localId.getD u 0 = j + 1 := by rw [← hbg]; exact hloc_set c hc j (by omega)
        rw [hl_eq]
        refine ⟨by omega, ?_, by omega⟩
        simp only [origNode, List.getD_cons_succ, hbg]
    have horig_mem : ∀ j < M, origNode.getD j 0 < N ∧
        (j = 0 → origNode.getD j 0 = 0) ∧
        (1 ≤ j → 1 ≤ origNode.getD j 0 ∧ lIdx.getD (origNode.getD j 0) 0 = c ∧
          localId.getD (origNode.getD j 0) 0 = j) := by
      intro j hj
      cases j with
      | zero => exact ⟨by simp [origNode]; omega, fun _ => rfl, fun h => by omega⟩
      | succ j' =>
        simp only [origNode, List.getD_cons_succ]
        have hm : bucket.getD j' 0 ∈ bucket := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        obtain ⟨h1, h2, h3⟩ := (hbucket_mem c hc _).mp hm
        exact ⟨h2, fun h => by omega, fun _ => ⟨h1, h3, hloc_set c hc j' (by omega)⟩⟩
    have hpar_eq : ∀ j, 1 ≤ j → j < M →
        par.getD j 0 < j ∧
        par.getD j 0 =
          localId.getD ((naTable.getD (T.parent.getD (origNode.getD j 0) 0) []).getD c 0) 0 := by
      intro j hj1 hjM
      cases j with
      | zero => omega
      | succ j' =>
        have hpeq : par.getD (j' + 1) 0 =
            localId.getD ((naTable.getD (T.parent.getD (bucket.getD j' 0) 0) []).getD c 0) 0 := by
          simp only [par, List.getD_cons_succ]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hb_len]; omega),
            Option.getD_some, List.getElem_map]
          have hb_get : bucket[j']'(by omega) = bucket.getD j' 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hb_get]
        refine ⟨?_, hpeq⟩
        rw [hpeq]
        obtain ⟨huN, _, hu_pos⟩ := horig_mem (j' + 1) hjM
        obtain ⟨hu1, _, _⟩ := hu_pos (by omega)
        simp only [origNode, List.getD_cons_succ] at huN hu1
        have hp_lt := T.parent_lt hu1 huN
        set y := (naTable.getD (T.parent.getD (bucket.getD j' 0) 0) []).getD c 0
        obtain ⟨hy_le, _, hy_c, _⟩ := hna_inv (T.parent.getD (bucket.getD j' 0) 0) (by omega) c hc
        by_cases hy0 : y = 0
        · rw [hy0, hloc_0]; omega
        · obtain ⟨hly_M, hly_orig, hly_0⟩ := hloc_bij y (by omega) (Or.inr ⟨by omega, hy_c hy0⟩)
          have hly1 : 1 ≤ localId.getD y 0 := by
            by_contra h0; exact hy0 (hly_0.mp (by omega))
          by_contra hge
          have hle : j' + 1 ≤ localId.getD y 0 := by omega
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have : y = bucket.getD j' 0 := by rw [← hly_orig, ← heq]; rfl
            omega
          · have hst := hbucket_strict c hc j' (localId.getD y 0 - 1) (by omega) (by omega)
            have hby : bucket.getD (localId.getD y 0 - 1) 0 = y := by
              have hsub : (localId.getD y 0 - 1) + 1 = localId.getD y 0 := by omega
              rw [← hsub] at hly_orig
              exact hly_orig
            change bucket.getD j' 0 < bucket.getD (localId.getD y 0 - 1) 0 at hst
            rw [hby] at hst; omega
    have hdep_sp := computeDepthFromParentAux_spec par M (fun j hj1 hjM => (hpar_eq j hj1 hjM).1)
      (M - 1) (by omega)
    set dep := computeDepthFromParentAux par (M - 1)
    obtain ⟨hdep_l, hdep0, hdep_rec, hdep_le⟩ := hdep_sp
    have hse := sortTreeEdges_spec par (List.replicate M 0) M 1
      (fun u hu1 huM => by have := (hpar_eq u hu1 huM).1; omega)
      (fun u hu1 huM => by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_replicate]; exact huM), Option.getD_some,
          List.getElem_replicate]; omega)
    set sortedE := sortTreeEdges par (List.replicate M 0) M 1
    obtain ⟨hse_el, _, _, _, hse_mono, hse_mem, hse_nd, hse_sl, hse_in, _, hse_st⟩ := hse
    have hvalid_c : ValidRootedTreeSlices par dep sortedE.edges sortedE.edgeStart M := by
      refine ⟨by omega, hdep0,
        fun u hu hu0 => ⟨by have := (hpar_eq u (by omega) hu).1; omega,
          hdep_rec u (by omega) (by omega)⟩,
        fun u hu => by have := hdep_le u (by omega); omega,
        fun u hu => ⟨(hse_mono u hu).1, by rw [hse_el]; exact (hse_mono u hu).2⟩,
        fun u hu e he => ?_, fun v hv hv0 => ?_, fun u hu => ?_⟩
      · obtain ⟨j, hj, hgj⟩ := List.mem_take_iff_getElem.mp he
        rw [List.getElem_drop] at hgj
        have hidx_lt : sortedE.edgeStart.getD u 0 + j < M - 1 := by
          have := (hse_mono u hu).2; omega
        have he_get : sortedE.edges.getD (sortedE.edgeStart.getD u 0 + j) (0, 0, 0) = e := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some, hgj]
        have hpar_e : e.1 = u := by
          rw [← he_get]; exact hse_sl u hu _ (by omega) (by omega)
        obtain ⟨h1, h2, h3, _⟩ := (hse_mem e).mp (hgj ▸ List.getElem_mem _)
        exact ⟨h1, h2, h3.symm.trans hpar_e⟩
      · set edge : TreeEdge := (par.getD v 0, (List.replicate M 0).getD v 0, v)
        have he_in : edge ∈ sortedE.edges :=
          (hse_mem edge).mpr ⟨by dsimp [edge]; omega, hv, rfl, rfl⟩
        obtain ⟨idx, hidx_lt, hidx_get⟩ := List.mem_iff_getElem.mp he_in
        have hidx_gd : sortedE.edges.getD idx (0, 0, 0) = edge := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_get]
        have hpM : par.getD v 0 < M := by have := (hpar_eq v (by omega) hv).1; omega
        have hrange := hse_in (par.getD v 0) hpM idx (by omega) (by rw [hidx_gd])
        refine ⟨edge, ?_, rfl⟩
        refine List.mem_take_iff_getElem.mpr ⟨idx - sortedE.edgeStart.getD (par.getD v 0) 0,
          by rw [List.length_drop, hse_el]; have := (hse_mono _ hpM).2; omega, ?_⟩
        rw [List.getElem_drop]; convert hidx_get using 2; omega
      · have hsub : ((sortedE.edges.drop (sortedE.edgeStart.getD u 0)).take
            (sortedE.edgeStart.getD (u + 1) 0 - sortedE.edgeStart.getD u 0)).Sublist
            sortedE.edges :=
          (List.take_sublist _ _).trans (List.drop_sublist _ _)
        refine List.nodup_map_iff_inj_on (hse_nd.sublist hsub) |>.mpr fun e₁ h1 e₂ h2 heq => ?_
        obtain ⟨_, _, hp1, hel1⟩ := (hse_mem e₁).mp (hsub.subset h1)
        obtain ⟨_, _, hp2, hel2⟩ := (hse_mem e₂).mp (hsub.subset h2)
        rcases e₁ with ⟨a₁, b₁, c₁⟩
        rcases e₂ with ⟨a₂, b₂, c₂⟩
        dsimp only at hp1 hel1 hp2 hel2 heq
        subst heq; subst hp1; subst hp2; subst hel1; subst hel2; rfl
    have hla_c := buildLevelAncestor_spec hvalid_c
    set la_c := buildLevelAncestor par dep sortedE.edges sortedE.edgeStart M
    have hla_c_sp := hla_c.2.1
    have hla_c_st := hla_c.2.2.1
    have htc_eq : buildInducedCharTree T naTable localId c bucket =
        { numNodes := M
          origNode := origNode
          parent := par
          depth := dep
          la := la_c
          space := origNode.length + par.length + dep.length + la_c.space
          buildSteps := 3 * M + sortedE.steps + la_c.buildSteps } := by
      rw [buildInducedCharTree_fields]
      simp only [hb_len]; rfl
    dsimp only
    rw [htc_eq]
    dsimp only
    have horig_l : origNode.length = M := by simp [origNode, hb_len, M]
    have hpar_l : par.length = M := by simp [par, hb_len, M]
    have hsha := inducedTree_shallowest_spec T lIdx naTable localId c M origNode par dep
      (fun u hu => hna_inv u (by omega) c hc) rfl hloc_bij horig_mem hpar_eq hdep0
      (fun j hj1 hjM => hdep_rec j hj1 (by omega))
    exact ⟨rfl, by omega, by omega, hla_c, hsha⟩
  -- Sum of `M_c = (groupStart[c+1] - groupStart[c]) + 1` over `c < sig` is `(N - 1) + sig ≤ 2 * N`.
  have hsum_M : ∀ k ≤ sig,
      ((List.range k).map fun c =>
        groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum =
      groupStart.getD k 0 + k := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [List.range_zero, List.map_nil, List.sum_nil, hgs_0, Nat.add_zero]
    | succ k' ih =>
      intro hk'
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih (by omega)]
      have := (hgs_step k' (by omega)).1
      omega
  have hsum_M_all : ((List.range sig).map fun c =>
      groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum ≤ 2 * N := by
    rw [hsum_M sig (le_refl _), hgs_end]; omega
  -- Helper for linear upper bound on `foldl` over `induced`.
  have hfold_le : ∀ (f : InducedCharTree → ℕ) (A B : ℕ),
      (∀ c < sig, f (buildInducedCharTree T naTable localId c
        ((grouped.drop (groupStart.getD c 0)).take
          (groupStart.getD (c + 1) 0 - groupStart.getD c 0))) ≤
        A * (groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1) + B) →
      induced.foldl (fun acc t => acc + f t) 0 ≤ A * (2 * N) + B * sig := by
    intro f A B hbd
    rw [foldl_add_eq_sum f induced 0, Nat.zero_add]
    have hmap_le : ∀ k ≤ sig,
        (((List.range k).map fun c =>
          f (buildInducedCharTree T naTable localId c
            ((grouped.drop (groupStart.getD c 0)).take
              (groupStart.getD (c + 1) 0 - groupStart.getD c 0)))).sum) ≤
        A * ((List.range k).map fun c =>
          groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum + B * k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ih =>
        intro hk'
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        have h1 := ih (by omega)
        have h2 := hbd k' (by omega)
        have hm1 : A * (((List.range k').map fun c =>
            groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum +
            (groupStart.getD (k' + 1) 0 - groupStart.getD k' 0 + 1)) =
            A * ((List.range k').map fun c =>
              groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum +
            A * (groupStart.getD (k' + 1) 0 - groupStart.getD k' 0 + 1) := Nat.mul_add _ _ _
        have hm2 : B * (k' + 1) = B * k' + B := Nat.mul_succ _ _
        omega
    have h0 := hmap_le sig (le_refl sig)
    have hmul : A * ((List.range sig).map fun c =>
        groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1).sum ≤ A * (2 * N) :=
      Nat.mul_le_mul_left A hsum_M_all
    have heq_map : induced.map f = (List.range sig).map fun c =>
        f (buildInducedCharTree T naTable localId c
          ((grouped.drop (groupStart.getD c 0)).take
            (groupStart.getD (c + 1) 0 - groupStart.getD c 0))) := by
      simp [induced, List.map_map]
    rw [heq_map]; omega
  have hind_sp_le : induced.foldl (fun acc t => acc + t.space) 0 ≤ 34 * (2 * N) + 4 * sig :=
    hfold_le (fun t => t.space) 34 4 (fun c hc => (hind_prop c hc).2.1)
  have hind_st_le : induced.foldl (fun acc t => acc + t.buildSteps) 0 ≤ 42 * (2 * N) + 6 * sig :=
    hfold_le (fun t => t.buildSteps) 42 6 (fun c hc => (hind_prop c hc).2.2.1)
  have hds_eq : buildPDRandomAccess T =
      { numNodes := N
        sigma := sigma
        labelIdx := lIdx
        laT := laT
        naTable := naTable
        localId := localId
        induced := induced
        buildSteps := stAlpha + laT.buildSteps + N * (sig + 1) + stGrp + N + sig +
          induced.foldl (fun acc t => acc + t.buildSteps) 0
        space := sig + lIdx.length + laT.space + N * sig + localId.length +
          induced.foldl (fun acc t => acc + t.space) 0 } := by
    unfold buildPDRandomAccess
    dsimp only
    rw [halpha_eq]
    dsimp only
    rw [hcs_eq]
  set ds := buildPDRandomAccess T
  have hds_sp : ds.space ≤ 150 * N * (trieAlphabetSize T + 1) + 4 := by
    rw [show ds = _ from hds_eq]; dsimp only
    change lIdx.length = N at hlIdx_l
    change localId.length = N at hloc_l
    change laT.space ≤ 21 * N at hlaT_sp
    have hmul1 : N * sig ≤ N * (trieAlphabetSize T + 1) :=
      Nat.mul_le_mul_left N (by omega)
    have hmul2 : N ≤ N * (trieAlphabetSize T + 1) :=
      Nat.le_mul_of_pos_right N (Nat.succ_pos _)
    have hmul3 : 150 * N * (trieAlphabetSize T + 1) = 150 * (N * (trieAlphabetSize T + 1)) :=
      Nat.mul_assoc _ _ _
    omega
  have hds_st : ds.buildSteps ≤ 150 * N * (trieAlphabetSize T + 1) + 12 := by
    rw [show ds = _ from hds_eq]; dsimp only
    change stAlpha ≤ N * (trieAlphabetSize T + 2) + 1 at hstAlpha
    change laT.buildSteps ≤ 31 * N + 2 at hlaT_st
    have hmul1 : N * (trieAlphabetSize T + 2) ≤ 2 * (N * (trieAlphabetSize T + 1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
    have hmul2 : N * (sig + 1) = N * (trieAlphabetSize T + 1) := by rw [hsig_len]
    have hmul3 : N ≤ N * (trieAlphabetSize T + 1) :=
      Nat.le_mul_of_pos_right N (Nat.succ_pos _)
    have hmul4 : 150 * N * (trieAlphabetSize T + 1) = 150 * (N * (trieAlphabetSize T + 1)) :=
      Nat.mul_assoc _ _ _
    omega
  refine ⟨by rw [show ds = _ from hds_eq], hds_sp, hds_st, ?_⟩
  -- Query correctness and `O(σ_T + 1)` step bound!
  intro x ℓ hx hℓ1 hℓ_le
  have hds_fields : ds.sigma = sigma ∧ ds.naTable = naTable ∧ ds.localId = localId ∧
      ds.laT = laT ∧ ds.induced = induced := by
    rw [show ds = _ from hds_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold pdRandomAccessQuery
  rw [hds_fields.2.2.2.1, hds_fields.1]
  have hqz := hlaT_q x hx (ℓ - 1) (by omega)
  rcases hqz_eq : laQuery laT x (ℓ - 1) with ⟨z', stZ⟩
  rw [hqz_eq] at hqz; dsimp only at hqz ⊢
  obtain ⟨hz'_eq, hstZ_le⟩ := hqz
  obtain ⟨hz'N, hz'd, hzx_anc⟩ := parentAnc_lt_and_depth T.validTree (ℓ - 1) x hx (by omega)
  rw [← hz'_eq] at hz'N hz'd hzx_anc
  set b := T.labelD z'
  -- Loop invariant on `pdQueryLoopAux T ds x z' b k` for `k ≤ sig`:
  have hloop_inv : ∀ k ≤ sig,
      let (best, stL) := pdQueryLoopAux T ds x z' b k
      stL ≤ 15 * k + 1 ∧
      (best = 0 → ∀ c < k, sigma.getD c (T.labelD 0) ≤ b →
        ∀ v < N, 1 ≤ v → lIdx.getD v 0 = c →
          IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v = z') ∧
      (0 < best →
        (∃ c < k, sigma.getD c (T.labelD 0) ≤ b ∧
          ∃ w < N, 1 ≤ w ∧ lIdx.getD w 0 = c ∧
            IsTreeAnc T.parent w x ∧ IsTreeAnc T.parent z' w ∧ w ≠ z' ∧
            T.depth.getD w 0 - T.depth.getD z' 0 = best) ∧
        (∀ c < k, sigma.getD c (T.labelD 0) ≤ b →
          ∀ v < N, 1 ≤ v → lIdx.getD v 0 = c →
            IsTreeAnc T.parent v x → IsTreeAnc T.parent z' v → v ≠ z' →
            best ≤ T.depth.getD v 0 - T.depth.getD z' 0)) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [pdQueryLoopAux]
    | succ c ih =>
      intro hc_le
      have hc : c < sig := by omega
      have hih := ih (by omega)
      rcases hprev_eq : pdQueryLoopAux T ds x z' b c with ⟨bestPrev, stPrev⟩
      rw [hprev_eq] at hih; dsimp only at hih
      obtain ⟨hst_p, hzero_p, hpos_p⟩ := hih
      unfold pdQueryLoopAux
      rw [hprev_eq, hds_fields.1, hds_fields.2.1, hds_fields.2.2.1, hds_fields.2.2.2.2]
      dsimp only
      by_cases hab : sigma.getD c (T.labelD 0) ≤ b
      · simp only [hab, ↓reduceIte]
        set tc := buildInducedCharTree T naTable localId c
          ((grouped.drop (groupStart.getD c 0)).take
            (groupStart.getD (c + 1) 0 - groupStart.getD c 0))
        have hind_get : induced[c]? = some tc := by
          rw [List.getElem?_eq_getElem (by simp [induced, hc])]
          simp [induced, tc]
        rw [hind_get]
        dsimp only
        obtain ⟨htc_M, _, _, htc_la, htc_sha⟩ := hind_prop c hc
        have htc_la' : LevelAncestorSpec tc.parent tc.depth
            (groupStart.getD (c + 1) 0 - groupStart.getD c 0 + 1) tc.la := htc_la
        have hsha_xz := htc_sha x z' hx hz'N hzx_anc
        dsimp only at hsha_xz
        obtain ⟨hlya_M, hlza_M, hd_le, hlt_sha, hge_sha⟩ := hsha_xz
        set lya := localId.getD ((naTable.getD x []).getD c 0) 0
        set lza := localId.getD ((naTable.getD z' []).getD c 0) 0
        change tc.depth.getD lza 0 ≤ tc.depth.getD lya 0 at hd_le
        by_cases hdz : tc.depth.getD lza 0 < tc.depth.getD lya 0
        · simp only [hdz, ↓reduceIte]
          have hq_c := htc_la'.2.2.2 lya hlya_M (tc.depth.getD lya 0 - tc.depth.getD lza 0 - 1)
            (by omega)
          rcases hqc_eq : laQuery tc.la lya (tc.depth.getD lya 0 - tc.depth.getD lza 0 - 1) with
            ⟨wa, stLA⟩
          rw [hqc_eq] at hq_c; dsimp only at hq_c ⊢
          obtain ⟨hwa_eq, hstLA_le⟩ := hq_c
          obtain ⟨hwa_M, hwN, hw1, hwc, hwx, hzw, hwne, hw_min⟩ := hlt_sha hdz
          rw [← hwa_eq] at hwN hw1 hwc hwx hzw hwne hw_min
          set w := tc.origNode.getD wa 0
          set cand := T.depth.getD w 0 - T.depth.getD z' 0
          have hcand_pos : 0 < cand := by
            have := (depth_le_of_isTreeAnc T.validTree hwN hzw).2 (Ne.symm hwne); omega
          have hmp_pos : 0 < minPosCand bestPrev cand := by
            unfold minPosCand; split_ifs <;> omega
          refine ⟨by omega, fun h0 => by omega, fun _ => ⟨?_, ?_⟩⟩
          · unfold minPosCand
            by_cases hbp0 : bestPrev = 0
            · simp only [hbp0, ↓reduceIte]
              exact ⟨c, by omega, hab, w, hwN, hw1, hwc, hwx, hzw, hwne, rfl⟩
            · simp only [hbp0, ↓reduceIte]
              rcases le_or_gt bestPrev cand with hbc | hcb
              · rw [Nat.min_eq_left hbc]
                obtain ⟨c', hc', hc'le, w', hw'⟩ := (hpos_p (by omega)).1
                exact ⟨c', by omega, hc'le, w', hw'⟩
              · rw [Nat.min_eq_right (le_of_lt hcb)]
                exact ⟨c, by omega, hab, w, hwN, hw1, hwc, hwx, hzw, hwne, rfl⟩
          · intro c' hc' hc'le v hv hv1 hvc hvx hzv hvne
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hc'lt | rfl
            · have hbp_pos : 0 < bestPrev := by
                by_contra h0; exact hvne (hzero_p (by omega) c' hc'lt hc'le v hv hv1 hvc hvx hzv)
              have h1 := (hpos_p hbp_pos).2 c' hc'lt hc'le v hv hv1 hvc hvx hzv hvne
              unfold minPosCand; simp only [show bestPrev ≠ 0 by omega, ↓reduceIte]
              exact (Nat.min_le_left bestPrev cand).trans h1
            · have h1 := hw_min v hv hv1 hvc hvx hzv hvne
              unfold minPosCand
              by_cases hbp0 : bestPrev = 0
              · simp only [hbp0, ↓reduceIte]; omega
              · simp only [hbp0, ↓reduceIte]
                exact (Nat.min_le_right bestPrev cand).trans (by omega)
        · simp only [hdz, ↓reduceIte]
          have hd_ge_c : tc.depth.getD lya 0 ≤ tc.depth.getD lza 0 := by omega
          refine ⟨by omega, fun h0 c' hc' hc'le v hv hv1 hvc hvx hzv => ?_, fun hpos => ⟨?_, ?_⟩⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hc'lt | rfl
            · exact hzero_p h0 c' hc'lt hc'le v hv hv1 hvc hvx hzv
            · exact hge_sha hd_ge_c v hv hv1 hvc hvx hzv
          · obtain ⟨c', hc', hc'le, w', hw'⟩ := (hpos_p hpos).1
            exact ⟨c', by omega, hc'le, w', hw'⟩
          · intro c' hc' hc'le v hv hv1 hvc hvx hzv hvne
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hc'lt | rfl
            · exact (hpos_p hpos).2 c' hc'lt hc'le v hv hv1 hvc hvx hzv hvne
            · exact absurd (hge_sha hd_ge_c v hv hv1 hvc hvx hzv) hvne
      · simp only [hab, ↓reduceIte]
        refine ⟨by omega, fun h0 c' hc' hc'le v hv hv1 hvc hvx hzv => ?_, fun hpos => ⟨?_, ?_⟩⟩
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hc'lt | rfl
          · exact hzero_p h0 c' hc'lt hc'le v hv hv1 hvc hvx hzv
          · exact absurd hc'le hab
        · obtain ⟨c', hc', hc'le, w', hw'⟩ := (hpos_p hpos).1
          exact ⟨c', by omega, hc'le, w', hw'⟩
        · intro c' hc' hc'le v hv hv1 hvc hvx hzv hvne
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hc'lt | rfl
          · exact (hpos_p hpos).2 c' hc'lt hc'le v hv hv1 hvc hvx hzv hvne
          · exact absurd hc'le hab
  have hloop_all := hloop_inv sig (le_refl sig)
  rcases hloop_eq : pdQueryLoopAux T ds x z' b sig with ⟨ans, stL⟩
  rw [hloop_eq] at hloop_all; dsimp only at hloop_all ⊢
  obtain ⟨hstL_le, hzero_all, hpos_all⟩ := hloop_all
  refine ⟨?_, by omega⟩
  -- Connect `ans` to `pdAt ((triePathStr T x).take ℓ) (ℓ - 1)`!
  set S := (triePathStr T x).take ℓ
  have hS_len : S.length = ℓ := by
    rw [List.length_take, length_triePathStr]; exact Nat.min_eq_left hℓ_le
  have hℓ1_lt : ℓ - 1 < S.length := by omega
  have hS_get : ∀ j (hj : j < ℓ), S[j]'(by omega) = T.labelD (parentAnc T.parent j x) :=
    fun j hj => by
    simp only [S, List.getElem_take]
    exact getElem_triePathStr T hx (by rw [length_triePathStr]; omega)
  have hS_last : S[ℓ - 1]'hℓ1_lt = b := by
    rw [hS_get (ℓ - 1) (by omega), ← hz'_eq]
  rcases Nat.eq_zero_or_pos ans with hans0 | hans_pos
  · rw [hans0]
    symm
    refine (pdAt_eq_zero_iff S hℓ1_lt).mpr fun j hj => ?_
    rw [hS_last, hS_get j (by omega)]
    by_contra hnot
    have hle_b : T.labelD (parentAnc T.parent j x) ≤ b := not_lt.mp hnot
    set v := parentAnc T.parent j x
    obtain ⟨hv1, hvN⟩ := parentAnc_ne_zero_of_lt_depth T hx (j := j) (by omega)
    obtain ⟨hvc_lt, hvc_eq⟩ := hlIdx_v v hv1 hvN
    have hv_anc_x := (parentAnc_lt_and_depth T.validTree j x hx (by omega)).2.2
    have hvd : T.depth.getD v 0 = T.depth.getD x 0 - j :=
      (parentAnc_lt_and_depth T.validTree j x hx (by omega)).2.1
    have hz_anc_v : IsTreeAnc T.parent z' v := by
      have hsub : ℓ - 1 = (ℓ - 1 - j) + j := by omega
      have h1 : parentAnc T.parent (ℓ - 1 - j) v = z' := by
        rw [← parentAnc_add, ← hsub, ← hz'_eq]
      rw [← h1]
      exact (parentAnc_lt_and_depth T.validTree (ℓ - 1 - j) v hvN (by omega)).2.2
    have hveq := hzero_all hans0 (lIdx.getD v 0) hvc_lt (by rw [hvc_eq]; exact hle_b)
      v hvN hv1 rfl hv_anc_x hz_anc_v
    rw [hveq] at hvd; omega
  · obtain ⟨⟨c, hc, hcb, w, hwN, hw1, hwc, hwx, hzw, hwne, hw_ans⟩, hmin_all⟩ := hpos_all hans_pos
    clear hpos_all hzero_all hloop_inv
    symm
    refine (pdAt_eq_pos_iff S hℓ1_lt hans_pos).mpr ?_
    have hdw_le_dx := (depth_le_of_isTreeAnc T.validTree hx hwx).1
    have hdz_lt_dw := (depth_le_of_isTreeAnc T.validTree hwN hzw).2 (Ne.symm hwne)
    set j₀ := T.depth.getD x 0 - T.depth.getD w 0
    have hj₀_lt : j₀ < ℓ - 1 := by omega
    have hpa_w : parentAnc T.parent j₀ x = w := parentAnc_eq_of_isTreeAnc T.validTree hx hwx
    refine ⟨j₀, hj₀_lt, by omega, ?_, ?_⟩
    · rw [hS_get j₀ (by omega), hpa_w, hS_last]
      have hwl := (hlIdx_v w hw1 hwN).2
      rw [hwc] at hwl; rw [← hwl]; exact hcb
    · intro k hkj hkl
      rw [hS_last, hS_get k (by omega)]
      by_contra hnot
      have hle_b : T.labelD (parentAnc T.parent k x) ≤ b := not_lt.mp hnot
      set v := parentAnc T.parent k x
      obtain ⟨hv1, hvN⟩ := parentAnc_ne_zero_of_lt_depth T hx (j := k) (by omega)
      obtain ⟨hvc_lt, hvc_eq⟩ := hlIdx_v v hv1 hvN
      have hv_anc_x := (parentAnc_lt_and_depth T.validTree k x hx (by omega)).2.2
      have hvd : T.depth.getD v 0 = T.depth.getD x 0 - k :=
        (parentAnc_lt_and_depth T.validTree k x hx (by omega)).2.1
      have hz_anc_v : IsTreeAnc T.parent z' v := by
        have hsub : ℓ - 1 = (ℓ - 1 - k) + k := by omega
        have h1 : parentAnc T.parent (ℓ - 1 - k) v = z' := by
          rw [← parentAnc_add, ← hsub, ← hz'_eq]
        rw [← h1]
        exact (parentAnc_lt_and_depth T.validTree (ℓ - 1 - k) v hvN (by omega)).2.2
      have hvne : v ≠ z' := fun heq => by rw [heq] at hvd; omega
      have hle_ans := hmin_all (lIdx.getD v 0) hvc_lt (by rw [hvc_eq]; exact hle_b)
        v hvN hv1 rfl hv_anc_x hz_anc_v hvne
      omega

end PDRandomAccess

end

end Papers.arxiv_2106_01595
