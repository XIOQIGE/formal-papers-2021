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

public import Papers.arxiv_2106_01595.SequenceHashTree
public import Papers.arxiv_2106_01595.CountingSortEuler
public import Papers.arxiv_2106_01595.LevelAncestorCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Reversed Tries, FP-Tries, Problem 2, and Trie CPH Definitions

This module formalizes the trie foundations of Section 2.1 and Section 4 of
Nishimoto–Fujisato–Nakashima–Inenaga (`arXiv:2106.01595`):

* `RevTrie α`: rooted reversed trie on nodes `0..N-1` (root `0`) in top-down BFS level order
  (equivalently decreasing bottom-up level-order paper IDs `paperId T u = N - u`), with mutually
  distinct outgoing edge labels per node (`main.tex:271-325`).
* `triePathStr`, `trieAlphabet`, `trieAlphabetSize` (`σ_T`), and **Problem 2** (`prob:trie`,
  `main.tex:407-416`): `trieOccurrences`.
* `buildFpTrie`: executable `O(N(σ_T + 1))`-time and working-space construction of the FP-trie
  `T_FP` (`main.tex:868-892`), merging nodes with equal `fp (triePathStr T u)`, setting each
  node's representative to `max C_v` (= minimum paper ID), ordering `FP`-nodes in increasing
  representative order (decreasing paper IDs), sorting `T_FP` edges via `sortTreeEdges`, and
  grouping equivalence classes `C_v` into contiguous slices `[eqClassStart[v], eqClassStart[v+1])`.
* `trieSHTSeq`, `validSHTSeq_trieSHTSeq`, and `cphTrie T := shtBuild (trieSHTSeq T)`
  (`main.tex:894-898`), together with Lemma 9 (`outEdges_cphTrie_le_length_add_one`) and Lemma 10
  (`cphTrie_descendant_condition`) inherited from `SequenceHashTree.lean`.
-/

namespace Papers.arxiv_2106_01595

public section

section ReversedTrie

variable {α : Type*}

/-- A reversed trie `T` with `numNodes ≥ 1` nodes indexed `0 .. numNodes - 1` (root `0`) in
top-down BFS level order (`main.tex:271-325`), so paper IDs are `paperId T u = numNodes - u` and
path strings `T[u..]` are read leaf-to-root. -/
@[ext] structure RevTrie (α : Type*) where
  /-- Number of nodes `N ≥ 1` (`0` is the root). -/
  numNodes : ℕ
  /-- Parent array of length `N`. -/
  parent : List ℕ
  /-- Incoming edge-label array of length `N` (`edgeLabel[u]` labels `(parent[u], u)` for `u ≥ 1`).
  -/
  edgeLabel : List α
  /-- Depth array of length `N` (`depth[0] = 0`, `depth[u] = depth[parent[u]] + 1`). -/
  depth : List ℕ
  /-- Contiguous outgoing edges `(parentId, edgeOrd, childId)` sorted by `parentId`. -/
  edges : List TreeEdge
  /-- Slice start array of length `N + 1`. -/
  edgeStart : List ℕ
  /-- Valid rooted tree slice representation for Euler tour and Bender–Farach-Colton LA. -/
  validTree : ValidRootedTreeSlices parent depth edges edgeStart numNodes
  /-- Length of `parent`. -/
  parent_len : parent.length = numNodes
  /-- Length of `edgeLabel`. -/
  edgeLabel_len : edgeLabel.length = numNodes
  /-- Length of `depth`. -/
  depth_len : depth.length = numNodes
  /-- Top-down BFS level-order monotonicity (`u < v → depth[u] ≤ depth[v]`). -/
  bfs_depth_mono : ∀ u v, u < v → v < numNodes → depth.getD u 0 ≤ depth.getD v 0
  /-- Outgoing edge labels at every node are mutually distinct (`main.tex:273`). -/
  distinct_sibling_labels : ∀ (u v : ℕ) (hu : u < numNodes) (hv : v < numNodes),
    1 ≤ u → 1 ≤ v → parent.getD u 0 = parent.getD v 0 →
    edgeLabel[u]'(edgeLabel_len.symm ▸ hu) = edgeLabel[v]'(edgeLabel_len.symm ▸ hv) → u = v

/-- Bottom-up level-order node ID (`1 .. N`, root `0` has ID `N`, `main.tex:319-324`). -/
def paperId (T : RevTrie α) (u : ℕ) : ℕ :=
  T.numNodes - u

/-- Totalized incoming edge label at node `u` (defaulting to the root slot `edgeLabel[0]`). -/
def RevTrie.labelD (T : RevTrie α) (u : ℕ) : α :=
  T.edgeLabel.getD u (T.edgeLabel[0]'(by have := T.validTree.1; have := T.edgeLabel_len; omega))

theorem RevTrie.labelD_eq_getElem (T : RevTrie α) {u : ℕ} (hu : u < T.numNodes) :
    T.labelD u = T.edgeLabel[u]'(T.edgeLabel_len.symm ▸ hu) := by
  unfold RevTrie.labelD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (T.edgeLabel_len.symm ▸ hu),
    Option.getD_some]

/-- In a BFS-ordered reversed trie, every non-root node has `parent[u] < u`. -/
theorem RevTrie.parent_lt (T : RevTrie α) {u : ℕ} (hu1 : 1 ≤ u) (hu : u < T.numNodes) :
    T.parent.getD u 0 < u := by
  obtain ⟨hpN, hpd⟩ := T.validTree.2.2.1 u hu (by omega)
  rcases Nat.lt_or_ge (T.parent.getD u 0) u with hlt | hge
  · exact hlt
  · rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hpd; omega
    · have := T.bfs_depth_mono u (T.parent.getD u 0) hlt hpN; omega

/-- Helper computing `k` edge labels walking from `u` towards the root. -/
def triePathStrAux (T : RevTrie α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, u => T.labelD u :: triePathStrAux T k (T.parent.getD u 0)

/-- Leaf-to-root path string `T[u..]` of node `u` (`main.tex:311-324`). -/
def triePathStr (T : RevTrie α) (u : ℕ) : List α :=
  triePathStrAux T (T.depth.getD u 0) u

@[simp] theorem length_triePathStrAux (T : RevTrie α) :
    ∀ k u, (triePathStrAux T k u).length = k
  | 0, _ => rfl
  | k + 1, u => by simp [triePathStrAux, length_triePathStrAux T k]

theorem length_triePathStr (T : RevTrie α) (u : ℕ) :
    (triePathStr T u).length = T.depth.getD u 0 :=
  length_triePathStrAux T _ _

@[simp] theorem triePathStr_zero (T : RevTrie α) : triePathStr T 0 = [] := by
  unfold triePathStr; rw [T.validTree.2.1]; rfl

theorem triePathStr_ne_zero (T : RevTrie α) {u : ℕ} (hu1 : 1 ≤ u) (hu : u < T.numNodes) :
    triePathStr T u = T.labelD u :: triePathStr T (T.parent.getD u 0) := by
  obtain ⟨_, hpd⟩ := T.validTree.2.2.1 u hu (by omega)
  unfold triePathStr; rw [hpd]; rfl

theorem triePathStr_parentAnc (T : RevTrie α) :
    ∀ d u, u < T.numNodes → d ≤ T.depth.getD u 0 →
      triePathStr T (parentAnc T.parent d u) = (triePathStr T u).drop d
  | 0, u, _, _ => by simp [parentAnc_zero]
  | d + 1, u, hu, hd => by
    have hu1 : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; have := T.validTree.2.1; omega
    obtain ⟨hpN, hpd⟩ := T.validTree.2.2.1 u hu (by omega)
    rw [parentAnc_succ, triePathStr_ne_zero T hu1 hu, List.drop_succ_cons]
    exact triePathStr_parentAnc T d (T.parent.getD u 0) hpN (by omega)

theorem getElem_triePathStr (T : RevTrie α) {u j : ℕ} (hu : u < T.numNodes)
    (hj : j < (triePathStr T u).length) :
    (triePathStr T u)[j] = T.labelD (parentAnc T.parent j u) := by
  have hj_d : j < T.depth.getD u 0 := by rwa [length_triePathStr] at hj
  obtain ⟨haN, had, _⟩ := parentAnc_lt_and_depth T.validTree j u hu (by omega)
  have ha1 : 1 ≤ parentAnc T.parent j u := by
    by_contra h0; have heq : parentAnc T.parent j u = 0 := by omega
    rw [heq, T.validTree.2.1] at had; omega
  have hdrop := triePathStr_parentAnc T j u hu (by omega)
  rw [triePathStr_ne_zero T ha1 haN] at hdrop
  have hget : ((triePathStr T u).drop j)[0]'(by simp; omega) =
      (T.labelD (parentAnc T.parent j u) ::
        triePathStr T (T.parent.getD (parentAnc T.parent j u) 0))[0] := by
    simp [← hdrop]
  simpa [List.getElem_drop] using hget

theorem parentAnc_ne_zero_of_lt_depth (T : RevTrie α) {u j : ℕ} (hu : u < T.numNodes)
    (hj : j < T.depth.getD u 0) :
    1 ≤ parentAnc T.parent j u ∧ parentAnc T.parent j u < T.numNodes := by
  obtain ⟨haN, had, _⟩ := parentAnc_lt_and_depth T.validTree j u hu (by omega)
  refine ⟨?_, haN⟩
  by_contra h0; have heq : parentAnc T.parent j u = 0 := by omega
  rw [heq, T.validTree.2.1] at had; omega

section AlphabetAndProblem2

variable [LinearOrder α]

/-- Distinct edge labels appearing in `T` (`Σ_T`, `main.tex:883-885`). -/
def trieAlphabet (T : RevTrie α) : List α :=
  (T.edgeLabel.drop 1).dedup

/-- Trie alphabet size `σ_T = |Σ_T|` (`main.tex:885`). -/
def trieAlphabetSize (T : RevTrie α) : ℕ :=
  (trieAlphabet T).length

theorem nodup_trieAlphabet (T : RevTrie α) : (trieAlphabet T).Nodup :=
  List.nodup_dedup _

theorem mem_trieAlphabet_iff (T : RevTrie α) (a : α) :
    a ∈ trieAlphabet T ↔ ∃ u, 1 ≤ u ∧ u < T.numNodes ∧ T.labelD u = a := by
  simp only [trieAlphabet, List.mem_dedup]
  constructor
  · intro hm
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_drop, T.edgeLabel_len] at hj
    rw [List.getElem_drop] at hget
    refine ⟨1 + j, by omega, by omega, ?_⟩
    rw [T.labelD_eq_getElem (by omega)]; exact hget
  · rintro ⟨u, hu1, huN, rfl⟩
    rw [T.labelD_eq_getElem huN]
    refine List.mem_iff_getElem.mpr ⟨u - 1, by rw [List.length_drop, T.edgeLabel_len]; omega, ?_⟩
    rw [List.getElem_drop]; congr 1; omega

theorem trieAlphabetSize_le (T : RevTrie α) : trieAlphabetSize T ≤ T.numNodes - 1 := by
  unfold trieAlphabetSize trieAlphabet
  have h1 := List.Sublist.length_le (List.dedup_sublist (T.edgeLabel.drop 1))
  rw [List.length_drop, T.edgeLabel_len] at h1
  exact h1

theorem alphabetSize_triePathStr_le (T : RevTrie α) {u : ℕ} (hu : u < T.numNodes) :
    alphabetSize (triePathStr T u) ≤ trieAlphabetSize T := by
  have hsub : ∀ a ∈ triePathStr T u, a ∈ trieAlphabet T := by
    intro a ha
    rw [mem_trieAlphabet_iff]
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
    have hjd : j < T.depth.getD u 0 := by rwa [length_triePathStr] at hj
    obtain ⟨h1, hN⟩ := parentAnc_ne_zero_of_lt_depth T hu hjd
    exact ⟨parentAnc T.parent j u, h1, hN, by rw [← getElem_triePathStr T hu hj, hget]⟩
  exact (alphabetSize_le_of_subset hsub).trans (alphabetSize_le_length (trieAlphabet T))

/-- **Problem 2 (`prob:trie`, `main.tex:407-416`)**: all node indices `u ∈ [0, N)` of `T` whose
path string `T[u..]` has a prefix of length `|P|` that Cartesian-tree matches `P`. -/
def trieOccurrences (T : RevTrie α) (P : List α) : List ℕ :=
  (List.range T.numNodes).filter fun u =>
    decide (P.length ≤ T.depth.getD u 0 ∧ pd ((triePathStr T u).take P.length) = pd P)

theorem nodup_trieOccurrences (T : RevTrie α) (P : List α) :
    (trieOccurrences T P).Nodup :=
  List.nodup_range.filter _

theorem mem_trieOccurrences_iff (T : RevTrie α) (P : List α) (u : ℕ) :
    u ∈ trieOccurrences T P ↔
      u < T.numNodes ∧ P.length ≤ T.depth.getD u 0 ∧
        ctMatch ((triePathStr T u).take P.length) P := by
  simp only [trieOccurrences, List.mem_filter, List.mem_range, decide_eq_true_eq,
    ctMatch_iff_pd_eq]

/-! ### Executable Alphabet Extraction (`O(N(σ_T + 1))` for arbitrary `[LinearOrder α]`) -/

/-- Linear lookup of `a` in `sigma`, returning `(foundIdx, steps)` (`foundIdx = sigma.length` if
absent). -/
def findInAlphabet (a : α) : List α → ℕ → ℕ × ℕ
  | [], idx => (idx, 1)
  | x :: xs, idx =>
    if x = a then (idx, 1)
    else
      let (r, st) := findInAlphabet a xs (idx + 1)
      (r, st + 1)

private theorem findInAlphabet_spec (a : α) :
    ∀ (l : List α) (idx : ℕ),
      let res := findInAlphabet a l idx
      idx ≤ res.1 ∧ res.1 ≤ idx + l.length ∧
      (res.1 < idx + l.length →
        ∃ (h : res.1 - idx < l.length), l[res.1 - idx] = a) ∧
      (res.1 = idx + l.length → a ∉ l) ∧
      res.2 ≤ l.length + 1
  | [], idx => by simp [findInAlphabet]
  | x :: xs, idx => by
    dsimp only [findInAlphabet]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      refine ⟨le_refl _, by simp, fun _ => ⟨by simp, by simp⟩, fun h => by simp at h, by simp⟩
    · simp only [hxa, ↓reduceIte]
      have ih := findInAlphabet_spec a xs (idx + 1)
      rcases hr : findInAlphabet a xs (idx + 1) with ⟨r, st⟩
      rw [hr] at ih; dsimp only at ih ⊢
      refine ⟨by omega, by simp; omega, fun hlt => ?_, fun heq => ?_, by simp; omega⟩
      · obtain ⟨hh, hget⟩ := ih.2.2.1 (by simp at hlt; omega)
        refine ⟨by simp; omega, ?_⟩
        have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
        simp [hsub, hget]
      · have hna : a ∉ xs := ih.2.2.2.1 (by simp at heq; omega)
        simp [Ne.symm hxa, hna]

/-- Scan `u = 1 .. k` collecting distinct edge labels `sigma` and index map `labelIdx`
(`N` entries). -/
def collectAlphabetAux (T : RevTrie α) :
    ℕ → List α × List ℕ × ℕ
  | 0 => ([], List.replicate T.numNodes 0, 1)
  | k + 1 =>
    let (sigma, lIdx, st) := collectAlphabetAux T k
    let u := k + 1
    if u < T.numNodes then
      let a := T.labelD u
      let (pos, stF) := findInAlphabet a sigma 0
      if pos < sigma.length then
        (sigma, lIdx.set u pos, st + stF + 1)
      else
        (sigma ++ [a], lIdx.set u pos, st + stF + 1)
    else (sigma, lIdx, st + 1)

/-- Extract `sigma` (length `σ_T`, duplicate-free) and `labelIdx` (`N` entries mapping each
non-root `u` to `c < σ_T` with `sigma[c] = T.labelD u`) in `O(N(σ_T + 1))` steps. -/
def collectTrieAlphabet (T : RevTrie α) : List α × List ℕ × ℕ :=
  collectAlphabetAux T (T.numNodes - 1)

private theorem collectAlphabetAux_spec (T : RevTrie α) :
    ∀ k, k ≤ T.numNodes - 1 →
      let (sigma, lIdx, st) := collectAlphabetAux T k
      sigma.Nodup ∧
      (∀ a, a ∈ sigma ↔ ∃ u, 1 ≤ u ∧ u ≤ k ∧ T.labelD u = a) ∧
      lIdx.length = T.numNodes ∧
      (∀ u, 1 ≤ u → u ≤ k →
        lIdx.getD u 0 < sigma.length ∧
        sigma.getD (lIdx.getD u 0) (T.labelD 0) = T.labelD u) ∧
      st ≤ k * (trieAlphabetSize T + 2) + 1
  | 0, _ => by
    simp only [collectAlphabetAux, List.nodup_nil, List.not_mem_nil, List.length_replicate,
      Nat.zero_mul, Nat.zero_add, le_refl, and_true, true_and]
    exact ⟨fun _ => ⟨False.elim, fun ⟨_, h1, h2, _⟩ => by omega⟩, fun _ h1 h2 => by omega⟩
  | k + 1, hk => by
    have ih := collectAlphabetAux_spec T k (by omega)
    rcases hprev : collectAlphabetAux T k with ⟨sigma, lIdx, st⟩
    rw [hprev] at ih; dsimp only at ih
    obtain ⟨hnd, hmem, hlIdx_l, hlIdx_v, hst⟩ := ih
    have huN : k + 1 < T.numNodes := by have := T.validTree.1; omega
    have hsig_le : sigma.length ≤ trieAlphabetSize T := by
      unfold trieAlphabetSize
      rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup (nodup_trieAlphabet T)]
      refine Finset.card_le_card fun a ha => ?_
      rw [List.mem_toFinset] at ha ⊢
      obtain ⟨u, h1, h2, rfl⟩ := (hmem a).mp ha
      exact (mem_trieAlphabet_iff T _).mpr ⟨u, h1, by omega, rfl⟩
    have hf := findInAlphabet_spec (T.labelD (k + 1)) sigma 0
    rcases hfind : findInAlphabet (T.labelD (k + 1)) sigma 0 with ⟨pos, stF⟩
    rw [hfind] at hf; dsimp only at hf
    simp only [collectAlphabetAux, hprev, huN, ↓reduceIte, hfind]
    by_cases hpos : pos < sigma.length
    · simp only [hpos, ↓reduceIte]
      obtain ⟨hpos_lt, hpos_eq⟩ := hf.2.2.1 (by omega)
      simp only [Nat.sub_zero] at hpos_lt hpos_eq
      refine ⟨hnd, fun a => ?_, by simp [hlIdx_l], fun u hu1 huk => ?_, ?_⟩
      · rw [hmem a]
        constructor
        · rintro ⟨u, h1, h2, rfl⟩; exact ⟨u, h1, by omega, rfl⟩
        · rintro ⟨u, h1, h2, rfl⟩
          rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
          · exact ⟨u, h1, by omega, rfl⟩
          · exact (hmem _).mp (hpos_eq ▸ List.getElem_mem hpos_lt)
      · rcases Nat.lt_or_eq_of_le huk with hlt | rfl
        · have hne : k + 1 ≠ u := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
          exact hlIdx_v u hu1 (by omega)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          refine ⟨hpos, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_lt, Option.getD_some,
            hpos_eq]
      · rw [Nat.succ_mul]; omega
    · simp only [hpos, ↓reduceIte]
      have hpos_eq : pos = sigma.length := by omega
      have hnot_mem : T.labelD (k + 1) ∉ sigma := hf.2.2.2.1 (by omega)
      have hnd' : (sigma ++ [T.labelD (k + 1)]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro heq; subst heq; exact hnot_mem hx⟩
      refine ⟨hnd', fun a => ?_, by simp [hlIdx_l], fun u hu1 huk => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, hmem a]
        constructor
        · rintro (⟨u, h1, h2, rfl⟩ | rfl)
          · exact ⟨u, h1, by omega, rfl⟩
          · exact ⟨k + 1, by omega, le_refl _, rfl⟩
        · rintro ⟨u, h1, h2, rfl⟩
          rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
          · exact Or.inl ⟨u, h1, by omega, rfl⟩
          · exact Or.inr rfl
      · rcases Nat.lt_or_eq_of_le huk with hlt | rfl
        · have hne : k + 1 ≠ u := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
          obtain ⟨h1, h2⟩ := hlIdx_v u hu1 (by omega)
          refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
            ← List.getD_eq_getElem?_getD]
          exact h2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
            hpos_eq]
          refine ⟨by simp, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
      · rw [Nat.succ_mul]; omega

/-- Specification of `collectTrieAlphabet`: returns a duplicate-free list `sigma` of all `σ_T`
distinct edge labels of `T` and an index array `labelIdx` mapping every non-root `u < N` to its
index in `sigma`, in `≤ N * (σ_T + 2) + 1` steps. -/
theorem collectTrieAlphabet_spec (T : RevTrie α) :
    let (sigma, lIdx, st) := collectTrieAlphabet T
    sigma.Nodup ∧
    sigma.length = trieAlphabetSize T ∧
    (∀ a, a ∈ sigma ↔ a ∈ trieAlphabet T) ∧
    lIdx.length = T.numNodes ∧
    (∀ u, 1 ≤ u → u < T.numNodes →
      lIdx.getD u 0 < sigma.length ∧
      sigma.getD (lIdx.getD u 0) (T.labelD 0) = T.labelD u) ∧
    st ≤ T.numNodes * (trieAlphabetSize T + 2) + 1 := by
  have h := collectAlphabetAux_spec T (T.numNodes - 1) (le_refl _)
  rcases hr : collectAlphabetAux T (T.numNodes - 1) with ⟨sigma, lIdx, st⟩
  rw [hr] at h; dsimp only at h
  obtain ⟨hnd, hmem, hlIdx_l, hlIdx_v, hst⟩ := h
  have hiff : ∀ a, a ∈ sigma ↔ a ∈ trieAlphabet T := fun a => by
    rw [hmem a, mem_trieAlphabet_iff]
    have := T.validTree.1
    exact ⟨fun ⟨u, h1, h2, heq⟩ => ⟨u, h1, by omega, heq⟩,
      fun ⟨u, h1, h2, heq⟩ => ⟨u, h1, by omega, heq⟩⟩
  have hlen : sigma.length = trieAlphabetSize T := by
    unfold trieAlphabetSize
    rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup (nodup_trieAlphabet T)]
    congr 1; ext a; simp [hiff a]
  have hN1 := T.validTree.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [collectTrieAlphabet, hr] using hnd
  · simpa [collectTrieAlphabet, hr] using hlen
  · simpa [collectTrieAlphabet, hr] using hiff
  · simpa [collectTrieAlphabet, hr] using hlIdx_l
  · simpa [collectTrieAlphabet, hr] using fun u hu1 huN => hlIdx_v u hu1 (by omega)
  · simp only [hr]
    exact hst.trans (by
      have : T.numNodes - 1 ≤ T.numNodes := Nat.sub_le _ _
      have := Nat.mul_le_mul_right (trieAlphabetSize T + 2) this
      omega)

end AlphabetAndProblem2

end ReversedTrie

/-- Shared helper: any parent/depth/edgeLabel triple with `parent[v] < v`, `depth[0] = 0`,
`depth[v] = depth[parent[v]] + 1`, and `edgeLabel[v] < K` yields a `ValidRootedTreeSlices`
representation after `sortTreeEdges`. -/
theorem validRootedTreeSlices_of_sortTreeEdges (parent depth edgeLabel : List ℕ)
    (N' K : ℕ) (hN'1 : 1 ≤ N') (hdep0 : depth.getD 0 0 = 0)
    (hpar_prop : ∀ v, 1 ≤ v → v < N' →
      parent.getD v 0 < v ∧
      depth.getD v 0 = depth.getD (parent.getD v 0) 0 + 1 ∧
      edgeLabel.getD v 0 < K) :
    let sortedE := sortTreeEdges parent edgeLabel N' K
    ValidRootedTreeSlices parent depth sortedE.edges sortedE.edgeStart N' := by
  have hse := sortTreeEdges_spec parent edgeLabel N' K
    (fun u hu1 huN => Nat.lt_trans (hpar_prop u hu1 huN).1 huN)
    (fun u hu1 huN => (hpar_prop u hu1 huN).2.2)
  set sortedE := sortTreeEdges parent edgeLabel N' K
  obtain ⟨hse_el, _, _, _, hse_mono, hse_mem, hse_nd, hse_sl, hse_in, _, _⟩ := hse
  refine ⟨hN'1, hdep0,
    fun u hu hu0 => by
      obtain ⟨h1, h2, _⟩ := hpar_prop u (by omega) hu
      exact ⟨Nat.lt_trans h1 hu, h2⟩,
    fun u hu => by
      have hlt_N' : ∀ w < N', depth.getD w 0 ≤ w := by
        intro w
        induction w using Nat.strongRecOn with
        | ind w ih =>
          intro hw
          rcases Nat.eq_zero_or_pos w with rfl | hwpos
          · rw [hdep0]
          · obtain ⟨hp1, hp2, _⟩ := hpar_prop w hwpos hw
            have := ih (parent.getD w 0) hp1 (Nat.lt_trans hp1 hw)
            omega
      have := hlt_N' u hu; omega,
    fun u hu => ⟨(hse_mono u hu).1, by rw [hse_el]; exact (hse_mono u hu).2⟩,
    fun u hu e he => ?_, fun v hv hv0 => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, hgj⟩ := List.mem_take_iff_getElem.mp he
    rw [List.getElem_drop] at hgj
    have hidx_lt : sortedE.edgeStart.getD u 0 + j < N' - 1 := by
      have := (hse_mono u hu).2; omega
    have he_get : sortedE.edges.getD (sortedE.edgeStart.getD u 0 + j) (0, 0, 0) = e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hgj]
    have hpar_e : e.1 = u := by
      rw [← he_get]; exact hse_sl u hu _ (by omega) (by omega)
    have he_in : e ∈ sortedE.edges := by rw [← hgj]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3, _⟩ := (hse_mem e).mp he_in
    exact ⟨h1, h2, h3.symm.trans hpar_e⟩
  · set e : TreeEdge := (parent.getD v 0, edgeLabel.getD v 0, v)
    have he_in : e ∈ sortedE.edges := (hse_mem e).mpr ⟨by dsimp [e]; omega, hv, rfl, rfl⟩
    obtain ⟨idx, hidx_lt, hidx_get⟩ := List.mem_iff_getElem.mp he_in
    have hidx_gd : sortedE.edges.getD idx (0, 0, 0) = e := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_get]
    have hpN' : parent.getD v 0 < N' := Nat.lt_trans (hpar_prop v (by omega) hv).1 hv
    have hrange := hse_in (parent.getD v 0) hpN' idx (by omega) (by rw [hidx_gd])
    refine ⟨e, ?_, rfl⟩
    refine List.mem_take_iff_getElem.mpr ⟨idx - sortedE.edgeStart.getD (parent.getD v 0) 0,
      by rw [List.length_drop, hse_el]; have := (hse_mono _ hpN').2; omega, ?_⟩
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


end

end Papers.arxiv_2106_01595
