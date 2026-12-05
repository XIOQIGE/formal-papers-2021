module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Khan, "Optimal Construction of
   Hierarchical Overlap Graphs", arXiv:2102.02873, https://arxiv.org/abs/2102.02873. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02873.MarkH
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Memory Layout, Linked-List Combinators, and Tree Inversion

This module defines the alphabet-independent Word-RAM input serialization `encodeTrie`, the
contiguous linear-space workspace layout `wsEnd n m = 3 + 17 * n + 4 * m`, the output decoder
`decodeHOG`, linked-list representation predicates (`AdjListMem`, `ArenaListMem`), the
compositional loop-prefix combinator `BoundedWhilePrefix`, and Phase 1 / Phase 4a linked-list
tree inversion `buildRevAdjProg` (`\label{alg:mainHOG}`, `\label{thm:mainHOG}`,
`main.tex:162-205`).

## Main definitions

* `Papers.«arxiv-2102.02873».encodeTrie`, `hogWordBound`, `decodeHOG`: Word-RAM input
  serialization, word-width bound `O(‖P‖)`, and output decoding to `OverlapGraph α`.
* `Papers.«arxiv-2102.02873».AdjListMem`, `ArenaListMem`: linked-list memory representation
  predicates for child lists, suffix lists `ℒ_y`, and per-pattern stacks `S_x`.
* `Papers.«arxiv-2102.02873».BoundedWhilePrefix`: compositional multi-step specification for
  tree-DFS `boundedWhile` loops.
* `Papers.«arxiv-2102.02873».RevAdjArgs`, `buildRevAdjProg`, `BuildRevAdjSafe`: linked-list tree
  inversion program and safety predicate.

## Main results

* `Papers.«arxiv-2102.02873».buildRevAdjProg_realizes`, `buildRevAdjProg_spec`: Word-RAM
  realization and `4 * (n - 1)` exact specification for linked-list tree inversion.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Word-RAM input encoding, contiguous workspace addresses, and output decoder -/

/-- Base address of input array `parent[0..n)` under `Memory.State.init` (`mem 0 = len`,
`mem 1 = n`, `mem 2 = totLen`, `mem (3 + u) = parent[u]`). -/
abbrev bParent : ℕ := 3

/-- Base address of input array `fail[0..n)`. -/
abbrev bFail (n : ℕ) : ℕ := 3 + n

/-- Base address of input array `isPat[0..n)`. -/
abbrev bIsPat (n : ℕ) : ℕ := 3 + 2 * n

/-- Base address of prefix-tree child-list heads `cHead[0..n)` (starts at initial frontier). -/
abbrev bCHead (n : ℕ) : ℕ := 3 + 3 * n

/-- Base address of prefix-tree child-list next pointers `cNext[0..n)`. -/
abbrev bCNext (n : ℕ) : ℕ := 3 + 4 * n

/-- Base address of suffix-list heads `lHead[0..n)`. -/
abbrev bLHead (n : ℕ) : ℕ := 3 + 5 * n

/-- Base address of per-pattern stack heads `sHead[0..n)`. -/
abbrev bSHead (n : ℕ) : ℕ := 3 + 6 * n

/-- Base address of candidate stack list `calS[0..n)`. -/
abbrev bCalS (n : ℕ) : ℕ := 3 + 7 * n

/-- Base address of candidate membership flags `inS[0..n)`. -/
abbrev bInS (n : ℕ) : ℕ := 3 + 8 * n

/-- Base address of output HOG vertex indicator array `inH[0..n)`. -/
abbrev bInH (n : ℕ) : ℕ := 3 + 9 * n

/-- Base address of explicit DFS stack nodes `dfsNode[0..n)`. -/
abbrev bDfsNode (n : ℕ) : ℕ := 3 + 10 * n

/-- Base address of explicit DFS stack child cursors `dfsCur[0..n)`. -/
abbrev bDfsCur (n : ℕ) : ℕ := 3 + 11 * n

/-- Base address of explicit DFS stack nearest-marked ancestors `dfsMark[0..n)`. -/
abbrev bDfsMark (n : ℕ) : ℕ := 3 + 12 * n

/-- Base address of failure-tree child-list heads `fHead[0..n)`. -/
abbrev bFHead (n : ℕ) : ℕ := 3 + 13 * n

/-- Base address of failure-tree child-list next pointers `fNext[0..n)`. -/
abbrev bFNext (n : ℕ) : ℕ := 3 + 14 * n

/-- Base address of output HOG prefix-tree parent array `hogParent[0..n)` (`E₁`). -/
abbrev bHogPar (n : ℕ) : ℕ := 3 + 15 * n

/-- Base address of output HOG suffix-link array `hogFail[0..n)` (`E₂`). -/
abbrev bHogFail (n : ℕ) : ℕ := 3 + 16 * n

/-- Base address of suffix-list arena pattern values `lPat[0..m)` (`m = totLen + 1`). -/
abbrev bLPat (n : ℕ) : ℕ := 3 + 17 * n

/-- Base address of suffix-list arena next pointers `lNext[0..m)`. -/
abbrev bLNext (n m : ℕ) : ℕ := 3 + 17 * n + m

/-- Base address of stack arena trie-node values `sNode[0..m)`. -/
abbrev bSNode (n m : ℕ) : ℕ := 3 + 17 * n + 2 * m

/-- Base address of stack arena previous-node pointers `sPrev[0..m)`. -/
abbrev bSPrev (n m : ℕ) : ℕ := 3 + 17 * n + 3 * m

/-- Total size of the zero-initialized working block allocated past initial frontier `3 + 3 * n`. -/
abbrev wsAllocSize (n m : ℕ) : ℕ := 14 * n + 4 * m

/-- Exact final memory frontier (`3 + 17 * n + 4 * m`) after allocating the workspace. -/
abbrev wsEnd (n m : ℕ) : ℕ := 3 + 17 * n + 4 * m

/-- Sufficient word-width magnitude bound (`O(‖P‖)`), requiring `w = O(log ‖P‖)` bits per word. -/
abbrev hogWordBound (n totLen : ℕ) : ℕ :=
  wsEnd n (totLen + 1) + 1

/-- Exact contiguous block-base offsets for all `n`-word node-indexed arrays. -/
theorem layout_node_addrs (n : ℕ) :
    bParent = 3 ∧
    bFail n = 3 + n ∧
    bIsPat n = 3 + 2 * n ∧
    bCHead n = 3 + 3 * n ∧
    bCNext n = 3 + 4 * n ∧
    bLHead n = 3 + 5 * n ∧
    bSHead n = 3 + 6 * n ∧
    bCalS n = 3 + 7 * n ∧
    bInS n = 3 + 8 * n ∧
    bInH n = 3 + 9 * n ∧
    bDfsNode n = 3 + 10 * n ∧
    bDfsCur n = 3 + 11 * n ∧
    bDfsMark n = 3 + 12 * n ∧
    bFHead n = 3 + 13 * n ∧
    bFNext n = 3 + 14 * n ∧
    bHogPar n = 3 + 15 * n ∧
    bHogFail n = 3 + 16 * n ∧
    bLPat n = 3 + 17 * n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact arena block-base offsets and workspace frontier equations for parameters `(n, m)`. -/
theorem layout_arena_addrs (n m : ℕ) :
    bLNext n m = 3 + 17 * n + m ∧
    bSNode n m = 3 + 17 * n + 2 * m ∧
    bSPrev n m = 3 + 17 * n + 3 * m ∧
    wsAllocSize n m = 14 * n + 4 * m ∧
    wsEnd n m = 3 + 17 * n + 4 * m :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Workspace capacity and word-bound layout equations for `(n, totLen)`. -/
theorem layout_bounds (n totLen : ℕ) :
    wsAllocSize n (totLen + 1) = 14 * n + 4 * (totLen + 1) ∧
    wsEnd n (totLen + 1) = 3 + 17 * n + 4 * (totLen + 1) ∧
    hogWordBound n totLen = 3 + 17 * n + 4 * (totLen + 1) + 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Alphabet-independent Word-RAM input serialization of an `ACTrieRep α` with cumulative string
length `totLen`: `[N, totLen] ++ parent[0..N) ++ fail[0..N) ++ isPat[0..N)` (`2 + 3 * N` words). -/
def encodeTrie {α : Type*} (T : ACTrieRep α) (totLen : ℕ) : List ℕ :=
  let ns := List.finRange T.numStates
  [T.numStates, totLen] ++
    ns.map (fun u => (T.parent u).val) ++
    ns.map (fun u => (T.fail u).val) ++
    ns.map (fun u => if T.isPat u then 1 else 0)

/-- Decode the Hierarchical Overlap Graph `(V, E₁, E₂)` from final Word-RAM memory `mem` at
arrays `bInH n`, `bHogPar n`, and `bHogFail n` (`n = T.numStates`). -/
@[expose] def decodeHOG {α : Type*} (T : ACTrieRep α) (mem : ℕ → ℕ) : OverlapGraph α where
  vertices := { w | ∃ u : Fin T.numStates, mem (bInH T.numStates + u.val) = 1 ∧ T.str u = w }
  treeEdge := fun x y =>
    ∃ v : Fin T.numStates, v ≠ T.root ∧ mem (bInH T.numStates + v.val) = 1 ∧ T.str v = y ∧
      ∃ p : Fin T.numStates, p.val = mem (bHogPar T.numStates + v.val) ∧ T.str p = x
  suffixLink := fun x y =>
    ∃ u : Fin T.numStates, u ≠ T.root ∧ mem (bInH T.numStates + u.val) = 1 ∧ T.str u = x ∧
      ∃ f : Fin T.numStates, f.val = mem (bHogFail T.numStates + u.val) ∧ T.str f = y

/-- Semantic bridge from final Word-RAM memory (`bInH`, `bHogPar`, `bHogFail`) to the overlap
graph `(V, IsTreeEdge V, IsSuffixLink V)`. -/
theorem decodeHOG_eq_ofVertices {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {V : Set (List α)} (hVsub : V ⊆ acVertices P)
    (hrootV : [] ∈ V) {inH : Fin T.numStates → Bool}
    (hinH : ∀ u : Fin T.numStates, inH u = true ↔ T.str u ∈ V)
    {mem : ℕ → ℕ}
    (hmem_inH : ∀ u : Fin T.numStates, mem (bInH T.numStates + u.val) = if inH u then 1 else 0)
    (hmem_par : ∀ v : Fin T.numStates,
      mem (bHogPar T.numStates + v.val) = (contractParent T inH v).val)
    (hmem_fail : ∀ u : Fin T.numStates,
      mem (bHogFail T.numStates + u.val) = (contractFail T inH u).val) :
    decodeHOG T mem = ⟨V, IsTreeEdge V, IsSuffixLink V⟩ := by
  have hroot : inH T.root = true := (hinH T.root).mpr (hT.str_root.symm ▸ hrootV)
  have hmem_one_iff : ∀ u : Fin T.numStates, mem (bInH T.numStates + u.val) = 1 ↔ inH u = true := by
    intro u
    rw [hmem_inH u]
    cases inH u <;> simp
  unfold decodeHOG
  ext w
  · constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hinH u).mp ((hmem_one_iff u).mp hu)
    · intro hw
      obtain ⟨u, hu⟩ := hT.str_surj w (mem_acVertices_iff.mp (hVsub hw))
      exact ⟨u, (hmem_one_iff u).mpr ((hinH u).mpr (hu.symm ▸ hw)), hu⟩
  · rename_i y
    dsimp only
    rw [isTreeEdge_iff_contractParent hT hVsub hroot hinH w y]
    constructor
    · rintro ⟨v, hvne, hvin, rfl, p, hp, rfl⟩
      rw [hmem_par v] at hp
      exact ⟨v, hvne, (hmem_one_iff v).mp hvin, rfl, congrArg T.str (Fin.ext hp).symm⟩
    · rintro ⟨v, hvne, hvin, rfl, rfl⟩
      exact ⟨v, hvne, (hmem_one_iff v).mpr hvin, rfl, contractParent T inH v,
        (hmem_par v).symm, rfl⟩
  · rename_i y
    dsimp only
    rw [isSuffixLink_iff_contractFail hT hVsub hroot hinH w y]
    constructor
    · rintro ⟨u, hune, huin, rfl, f, hf, rfl⟩
      rw [hmem_fail u] at hf
      exact ⟨u, hune, (hmem_one_iff u).mp huin, rfl, congrArg T.str (Fin.ext hf).symm⟩
    · rintro ⟨u, hune, huin, rfl, rfl⟩
      exact ⟨u, hune, (hmem_one_iff u).mpr huin, rfl, contractFail T inH u,
        (hmem_fail u).symm, rfl⟩

theorem encodeTrie_length {α : Type*} (T : ACTrieRep α) (totLen : ℕ) :
    (encodeTrie T totLen).length = 2 + 3 * T.numStates := by
  simp only [encodeTrie, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]
  omega

theorem encodeTrie_getD_zero {α : Type*} (T : ACTrieRep α) (totLen : ℕ) :
    (encodeTrie T totLen).getD 0 0 = T.numStates := by
  simp [encodeTrie]

theorem encodeTrie_getD_one {α : Type*} (T : ACTrieRep α) (totLen : ℕ) :
    (encodeTrie T totLen).getD 1 0 = totLen := by
  simp [encodeTrie]

theorem init_frontier_encodeTrie {α : Type*} (T : ACTrieRep α) (totLen : ℕ) :
    (Memory.State.init (encodeTrie T totLen)).frontier = 3 + 3 * T.numStates := by
  simp only [Memory.State.init, encodeTrie_length]
  omega

theorem init_mem_parent {α : Type*} (T : ACTrieRep α) (totLen : ℕ) (u : Fin T.numStates) :
    (Memory.State.init (encodeTrie T totLen)).mem (bParent + u.val) = (T.parent u).val := by
  have haddr : bParent + u.val = (2 + u.val) + 1 := by dsimp only [bParent]; omega
  rw [haddr]
  change (Data.init (r := 0) (encodeTrie T totLen)).mem ((2 + u.val) + 1) = (T.parent u).val
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
  unfold encodeTrie
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp)]
  simp only [List.length_cons, List.length_nil]
  have hsub : 2 + u.val - 2 = u.val := by omega
  rw [hsub, List.getElem?_eq_getElem (by simp)]
  simp

theorem init_mem_fail {α : Type*} (T : ACTrieRep α) (totLen : ℕ) (u : Fin T.numStates) :
    (Memory.State.init (encodeTrie T totLen)).mem (bFail T.numStates + u.val) = (T.fail u).val := by
  have haddr : bFail T.numStates + u.val = (2 + T.numStates + u.val) + 1 := by
    dsimp only [bFail]; omega
  rw [haddr]
  change (Data.init (r := 0) (encodeTrie T totLen)).mem ((2 + T.numStates + u.val) + 1) =
    (T.fail u).val
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
  unfold encodeTrie
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  have hsub1 : 2 + T.numStates + u.val - 2 = T.numStates + u.val := by omega
  rw [hsub1, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp)]
  simp only [List.length_map, List.length_finRange]
  have hsub2 : T.numStates + u.val - T.numStates = u.val := by omega
  rw [hsub2, List.getElem?_eq_getElem (by simp)]
  simp

theorem init_mem_isPat {α : Type*} (T : ACTrieRep α) (totLen : ℕ) (u : Fin T.numStates) :
    (Memory.State.init (encodeTrie T totLen)).mem (bIsPat T.numStates + u.val) =
      if T.isPat u then 1 else 0 := by
  have haddr : bIsPat T.numStates + u.val = (2 + 2 * T.numStates + u.val) + 1 := by
    dsimp only [bIsPat]; omega
  rw [haddr]
  change (Data.init (r := 0) (encodeTrie T totLen)).mem ((2 + 2 * T.numStates + u.val) + 1) = _
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
  unfold encodeTrie
  rw [List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  have hsub1 : 2 + 2 * T.numStates + u.val - 2 = 2 * T.numStates + u.val := by omega
  rw [hsub1, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_finRange]
  have hsub2 : 2 * T.numStates + u.val - T.numStates = T.numStates + u.val := by omega
  rw [hsub2, List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_finRange]
  have hsub3 : T.numStates + u.val - T.numStates = u.val := by omega
  rw [hsub3, List.getElem?_eq_getElem (by simp)]
  simp

theorem inputFits_encodeTrie {α : Type*} {w : ℕ} (T : ACTrieRep α) (totLen : ℕ)
    (hw : Fits w (hogWordBound T.numStates totLen)) :
    InputFits w (encodeTrie T totLen) := by
  dsimp only [hogWordBound, wsEnd] at hw
  refine ⟨hw.of_le (by rw [encodeTrie_length]; omega), fun x hx => ?_⟩
  simp only [encodeTrie, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hx
  rcases hx with (((rfl | rfl) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩) | ⟨u, _, rfl⟩
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by have := (T.parent u).isLt; omega)
  · exact hw.of_le (by have := (T.fail u).isLt; omega)
  · split_ifs <;> exact hw.of_le (by omega)

/-! ## Linked-list memory representations and `BoundedWhilePrefix` combinator -/

/-- Linked-list adjacency representation at `bNext` with `0` as NIL and all nodes in `(0, n)`. -/
inductive AdjListMem {n : ℕ} (bNext : ℕ) (mem : ℕ → ℕ) : ℕ → List (Fin n) → Prop
  /-- Empty list represented by sentinel `0`. -/
  | nil : AdjListMem bNext mem 0 []
  /-- Nonempty list headed at nonzero node `u.val` with next pointer `mem (bNext + u.val)`. -/
  | cons {u : Fin n} {rest : List (Fin n)} :
      0 < u.val → AdjListMem bNext mem (mem (bNext + u.val)) rest →
      AdjListMem bNext mem u.val (u :: rest)

theorem AdjListMem.mono_of_eq {n : ℕ} {bNext : ℕ} {mem₁ mem₂ : ℕ → ℕ} {p : ℕ}
    {xs : List (Fin n)} (h : AdjListMem bNext mem₁ p xs)
    (heq : ∀ u : Fin n, 0 < u.val → mem₂ (bNext + u.val) = mem₁ (bNext + u.val)) :
    AdjListMem bNext mem₂ p xs := by
  induction h with
  | nil => exact .nil
  | cons hpos _ ih =>
    exact .cons hpos (by rw [heq _ hpos]; exact ih)

theorem AdjListMem.lt_n {n : ℕ} (hn : 0 < n) {bNext : ℕ} {mem : ℕ → ℕ} {p : ℕ}
    {xs : List (Fin n)} (h : AdjListMem bNext mem p xs) : p < n := by
  cases h with
  | nil => exact hn
  | cons _ _ => exact ‹Fin n›.isLt

/-- Arena-backed linked-list representation at `(bVal, bNext)` with `0` as NIL and all active
entry pointers strictly below `bound`. -/
inductive ArenaListMem {n : ℕ} (bVal bNext bound : ℕ) (mem : ℕ → ℕ) :
    ℕ → List (Fin n) → Prop
  /-- Empty list represented by sentinel `0`. -/
  | nil : ArenaListMem bVal bNext bound mem 0 []
  /-- Nonempty list at arena slot `0 < p < bound` storing `x.val` and next pointer
  `mem (bNext + p)`. -/
  | cons {p : ℕ} {x : Fin n} {rest : List (Fin n)} :
      0 < p → p < bound → mem (bVal + p) = x.val →
      ArenaListMem bVal bNext bound mem (mem (bNext + p)) rest →
      ArenaListMem bVal bNext bound mem p (x :: rest)

theorem ArenaListMem.mono_of_eq {n : ℕ} {bVal bNext bound₁ bound₂ : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    {p : ℕ} {xs : List (Fin n)} (h : ArenaListMem bVal bNext bound₁ mem₁ p xs)
    (hbd : bound₁ ≤ bound₂)
    (hval : ∀ q, 0 < q → q < bound₁ → mem₂ (bVal + q) = mem₁ (bVal + q))
    (hnext : ∀ q, 0 < q → q < bound₁ → mem₂ (bNext + q) = mem₁ (bNext + q)) :
    ArenaListMem bVal bNext bound₂ mem₂ p xs := by
  induction h with
  | nil => exact .nil
  | cons hp hlt hxv _ ih =>
    exact .cons hp (Nat.lt_of_lt_of_le hlt hbd) (by rw [hval _ hp hlt, hxv])
      (by rw [hnext _ hp hlt]; exact ih)

theorem ArenaListMem.lt_bound {n : ℕ} {bVal bNext bound : ℕ} {mem : ℕ → ℕ}
    {p : ℕ} {xs : List (Fin n)} (h : ArenaListMem bVal bNext bound mem p xs)
    (hpos : 0 < bound) : p < bound := by
  cases h with
  | nil => exact hpos
  | cons _ hlt _ _ => exact hlt

/-- Multi-step compositional specification of `boundedWhile`: executing `steps` guarded iterations
from `(a, s)` reaches `(a', s')` with total memory cost at most `cost`, preserving exact results,
states, `whileSafe`, and `ValidHistory` for every fuel budget `fuel ≥ steps`. -/
def BoundedWhilePrefix {δ σ : Type} (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (safe : ℕ → δ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ) (steps : ℕ) (a : σ) (s : Memory.State)
    (a' : σ) (s' : Memory.State) (cost : ℕ) : Prop :=
  ∀ fuel, steps ≤ fuel →
    let p := boundedWhile guard body d fuel a
    let p' := boundedWhile guard body d (fuel - steps) a'
    (Memory.spec 0).clientResult s p = (Memory.spec 0).clientResult s' p' ∧
    (Memory.spec 0).clientState s p = (Memory.spec 0).clientState s' p' ∧
    (whileSafe guard body safe w d (fuel - steps) a' s' →
      whileSafe guard body safe w d fuel a s) ∧
    ((Memory.spec w).ValidHistory s' ((Memory.spec w).clientHistory s' p') →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) ∧
    memoryCost p s ≤ cost + memoryCost p' s'

theorem BoundedWhilePrefix.refl {δ σ : Type} {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} (a : σ) (s : Memory.State) :
    BoundedWhilePrefix guard body safe w d 0 a s a s 0 := by
  intro fuel _
  dsimp only
  rw [Nat.sub_zero, Nat.zero_add]
  exact ⟨rfl, rfl, fun h => h, fun h => h, le_rfl⟩

theorem BoundedWhilePrefix.step {δ σ : Type} {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {a : σ} {s : Memory.State} {c : ℕ}
    (hg : guard d a) (hsafe : safe w (d, a) s)
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body (d, a))))
    (hc : memoryCost (body (d, a)) s ≤ c) :
    BoundedWhilePrefix guard body safe w d 1 a s
      ((Memory.spec 0).clientResult s (body (d, a)))
      ((Memory.spec 0).clientState s (body (d, a))) c := by
  intro fuel hfuel
  cases fuel with
  | zero => omega
  | succ k =>
    dsimp only
    simp only [Nat.add_sub_cancel, boundedWhile, hg, ↓reduceIte]
    refine ⟨?_, ?_, fun hws => ?_, fun hvk => ?_, ?_⟩
    · change (Memory.spec 0).clientResult s
        ((body (d, a)).bind (boundedWhile guard body d k)) = _
      exact clientResult_bind _ _ _
    · change (Memory.spec 0).clientState s
        ((body (d, a)).bind (boundedWhile guard body d k)) = _
      exact clientState_bind _ _ _
    · simp only [whileSafe, hg, ↓reduceIte]
      exact ⟨hsafe, hws⟩
    · rw [validHistory_bind']
      exact ⟨hv, hvk⟩
    · rw [memoryCost_bind']
      exact Nat.add_le_add_right hc _

theorem BoundedWhilePrefix.trans {δ σ : Type} {guard : δ → σ → Prop}
    [∀ d a, Decidable (guard d a)] {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {d : δ}
    {t₁ t₂ c₁ c₂ : ℕ} {a₀ a₁ a₂ : σ} {s₀ s₁ s₂ : Memory.State}
    (h₁ : BoundedWhilePrefix guard body safe w d t₁ a₀ s₀ a₁ s₁ c₁)
    (h₂ : BoundedWhilePrefix guard body safe w d t₂ a₁ s₁ a₂ s₂ c₂) :
    BoundedWhilePrefix guard body safe w d (t₁ + t₂) a₀ s₀ a₂ s₂ (c₁ + c₂) := by
  intro fuel hfuel
  obtain ⟨r1, st1, ws1, v1, mc1⟩ := h₁ fuel (by omega)
  obtain ⟨r2, st2, ws2, v2, mc2⟩ := h₂ (fuel - t₁) (by omega)
  have hsub : fuel - t₁ - t₂ = fuel - (t₁ + t₂) := by omega
  rw [hsub] at r2 st2 ws2 v2 mc2
  refine ⟨r1.trans r2, st1.trans st2, fun h => ws1 (ws2 h), fun h => v1 (v2 h), ?_⟩
  omega

theorem BoundedWhilePrefix.finish {δ σ : Type} {guard : δ → σ → Prop}
    [∀ d a, Decidable (guard d a)] {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {d : δ}
    {steps cost fuel : ℕ} {a a' : σ} {s s' : Memory.State}
    (hp : BoundedWhilePrefix guard body safe w d steps a s a' s' cost)
    (hstop : ¬guard d a') (hfuel : steps ≤ fuel) :
    let p := boundedWhile guard body d fuel a
    (Memory.spec 0).clientResult s p = a' ∧
    (Memory.spec 0).clientState s p = s' ∧
    whileSafe guard body safe w d fuel a s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ cost := by
  obtain ⟨hr, hst, hws, hv, hmc⟩ := hp fuel hfuel
  have hstop_p : boundedWhile guard body d (fuel - steps) a' = pure a' :=
    boundedWhile_of_not guard body d (fuel - steps) a' hstop
  have hstop_ws : whileSafe guard body safe w d (fuel - steps) a' s' := by
    cases (fuel - steps) with
    | zero => exact hstop
    | succ k => simp [whileSafe, hstop]
  rw [hstop_p] at hr hst hv hmc
  have hr' : (Memory.spec 0).clientResult s (boundedWhile guard body d fuel a) = a' := hr
  have hst' : (Memory.spec 0).clientState s (boundedWhile guard body d fuel a) = s' := hst
  have hmc0 : memoryCost (pure a') s' = 0 := rfl
  rw [hmc0, Nat.add_zero] at hmc
  exact ⟨hr', hst', hws hstop_ws, hv (validHistory_pure w _ _), hmc⟩

/-- Split `List.finRange n` around index `k < n`. -/
theorem finRange_split {n k : ℕ} (hk : k < n) :
    List.finRange n =
      (List.finRange n).take k ++ ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  have h1 : (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]
    simp
  rw [← h1, List.take_append_drop]

/-! ## Phase 1 & Phase 4a: Linked-list tree inversion (`buildRevAdjProg`) -/

/-- Descending list of non-root nodes `c` whose parent under `f` equals `u`. -/
def revAdjList (n : ℕ) (f : Fin n → Fin n) (u : Fin n) : List (Fin n) :=
  ((List.finRange n).filter (fun c => decide (0 < c.val) && decide (f c = u))).reverse

theorem revAdjList_nodup (n : ℕ) (f : Fin n → Fin n) (u : Fin n) :
    (revAdjList n f u).Nodup :=
  List.nodup_reverse.mpr ((List.nodup_finRange n).filter _)

theorem mem_revAdjList_iff {n : ℕ} (f : Fin n → Fin n) (u c : Fin n) :
    c ∈ revAdjList n f u ↔ 0 < c.val ∧ f c = u := by
  simp [revAdjList]

private def revAdjListUpTo (n k : ℕ) (f : Fin n → Fin n) (u : Fin n) : List (Fin n) :=
  ((List.finRange n).filter
    (fun c => decide (0 < c.val) && decide (c.val ≤ k) && decide (f c = u))).reverse

private theorem revAdjListUpTo_zero (n : ℕ) (f : Fin n → Fin n) (u : Fin n) :
    revAdjListUpTo n 0 f u = [] := by
  simp only [revAdjListUpTo, List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
  intro c _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem revAdjListUpTo_succ {n k : ℕ} (hk : k + 1 < n) (f : Fin n → Fin n)
    (u : Fin n) :
    let v : Fin n := ⟨k + 1, hk⟩
    revAdjListUpTo n (k + 1) f u =
      if f v = u then v :: revAdjListUpTo n k f u else revAdjListUpTo n k f u := by
  dsimp only [revAdjListUpTo]
  set v : Fin n := ⟨k + 1, hk⟩
  have htake : ∀ p : Fin n → Bool,
      ((List.finRange n).take (k + 1)).filter
        (fun c => decide (0 < c.val) && decide (c.val ≤ k + 1) && p c) =
      ((List.finRange n).take (k + 1)).filter
        (fun c => decide (0 < c.val) && decide (c.val ≤ k) && p c) := by
    intro p
    refine List.filter_congr fun c hc => ?_
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    have hilt : i < k + 1 := by
      rw [List.length_take, List.length_finRange] at hi
      omega
    have hlt : c.val < k + 1 := by
      rw [← hci, List.getElem_take, List.getElem_finRange]
      exact hilt
    simp [show c.val ≤ k by omega, show c.val ≤ k + 1 by omega]
  have hdrop : ∀ m, m ≤ k + 1 →
      ((List.finRange n).drop (k + 2)).filter
        (fun c => decide (0 < c.val) && decide (c.val ≤ m) && decide (f c = u)) = [] := by
    intro m hm
    rw [List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    have hge : k + 2 ≤ c.val := by
      have hcval : c.val = k + 2 + i := by
        rw [← hci, List.getElem_drop, List.getElem_finRange]
        simp
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  conv_lhs => rw [finRange_split hk]
  conv_rhs => rw [finRange_split hk]
  simp only [List.filter_append, List.filter_cons, hdrop (k + 1) le_rfl,
    hdrop k (Nat.le_succ k), htake]
  by_cases hfv : f ⟨k + 1, hk⟩ = u
  · simp [v, hfv]
  · simp [v, hfv]

private theorem revAdjListUpTo_pred (n : ℕ) (f : Fin n → Fin n) (u : Fin n) :
    revAdjListUpTo n (n - 1) f u = revAdjList n f u := by
  dsimp only [revAdjListUpTo, revAdjList]
  congr 1
  refine List.filter_congr fun c _ => ?_
  have hle : c.val ≤ n - 1 := Nat.le_sub_one_of_lt c.isLt
  simp [hle]

/-- Parameters for linked-list tree inversion (`buildRevAdjProg`). -/
structure RevAdjArgs where
  /-- Number of trie nodes `n`. -/
  n : ℕ
  /-- Base address of parent/fail source array `src[0..n)`. -/
  bSrc : ℕ
  /-- Base address of output child-list heads `head[0..n)`. -/
  bHead : ℕ
  /-- Base address of output child-list next pointers `next[0..n)`. -/
  bNext : ℕ

/-- Faithful 4-word encoding of `RevAdjArgs`. -/
word_enc_structure encRevAdjArgs : RevAdjArgs where
  n : wordWords, bSrc : wordWords, bHead : wordWords, bNext : wordWords

/-- Registered `WordEncoding` for `RevAdjArgs`. -/
instance : WordEncoding RevAdjArgs := ⟨4, encRevAdjArgs⟩

private def buildRevAdjStep (x : RevAdjArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let u := x.2
  let p ← Memory.read (a.bSrc + u)
  let h ← Memory.read (a.bHead + p)
  Memory.write (a.bNext + u) h
  Memory.write (a.bHead + p) u
  pure (u + 1)

private abbrev BuildRevAdjStepSafe (w : ℕ) (x : RevAdjArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let u := x.2
  let p := s.mem (a.bSrc + u)
  Fits w (a.bSrc + u) ∧ Fits w (a.bHead + p) ∧ Fits w (a.bNext + u) ∧ Fits w (u + 1)

private theorem buildRevAdjStep_realizes :
    Realizes .exact buildRevAdjStep (appendWords encRevAdjArgs wordWords) wordWords
      BuildRevAdjStepSafe (fun _ _ => 0) := by
  unfold buildRevAdjStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

/-- Build descending linked-list children at `(a.bHead, a.bNext)` from `a.bSrc[1..a.n)`. -/
def buildRevAdjProg (a : RevAdjArgs) : Memory.Prog ℕ :=
  iterate buildRevAdjStep a (a.n - 1) 1

/-- Safety predicate for `buildRevAdjProg`. -/
def BuildRevAdjSafe (w : ℕ) (a : RevAdjArgs) (s : Memory.State) : Prop :=
  1 ≤ a.n ∧ Fits w 1 ∧
    iterationSafe buildRevAdjStep BuildRevAdjStepSafe w a (a.n - 1) 1 s

/-- `realize` certificate for `buildRevAdjProg`. -/
theorem buildRevAdjProg_realizes :
    Realizes .exact buildRevAdjProg encRevAdjArgs wordWords BuildRevAdjSafe (fun _ _ => 0) := by
  unfold buildRevAdjProg
  realize [buildRevAdjStep_realizes]
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

/-- Exact specification of `buildRevAdjProg`: given `bSrc[0..n)` storing `f` and zero-initialized
`bHead[0..n)` disjoint from `bSrc` and `bNext`, populates `bHead`/`bNext` with `revAdjList n f`
in `4 * (n - 1)` memory operations, touching only `[bHead, bHead + n) ∪ [bNext, bNext + n)`. -/
theorem buildRevAdjProg_spec {w n bSrc bHead bNext : ℕ} (hn : 0 < n)
    (f : Fin n → Fin n) (s₀ : Memory.State)
    (hsrc : ∀ u : Fin n, s₀.mem (bSrc + u.val) = (f u).val)
    (hhead0 : ∀ u : Fin n, s₀.mem (bHead + u.val) = 0)
    (hdisj_sh : bSrc + n ≤ bHead ∨ bHead + n ≤ bSrc)
    (hdisj_sn : bSrc + n ≤ bNext ∨ bNext + n ≤ bSrc)
    (hdisj_hn : bHead + n ≤ bNext ∨ bNext + n ≤ bHead)
    (hfr_s : bSrc + n ≤ s₀.frontier)
    (hfr_h : bHead + n ≤ s₀.frontier)
    (hfr_n : bNext + n ≤ s₀.frontier)
    (hfit : Fits w s₀.frontier) :
    let a : RevAdjArgs := ⟨n, bSrc, bHead, bNext⟩
    let p := buildRevAdjProg a
    let s' := (Memory.spec 0).clientState s₀ p
    BuildRevAdjSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 4 * (n - 1) ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, ¬((bHead ≤ x ∧ x < bHead + n) ∨ (bNext ≤ x ∧ x < bNext + n)) →
        s'.mem x = s₀.mem x) ∧
      (∀ u : Fin n, AdjListMem bNext s'.mem (s'.mem (bHead + u.val)) (revAdjList n f u)) := by
  let a : RevAdjArgs := ⟨n, bSrc, bHead, bNext⟩
  let mod : ℕ → Prop := fun x => (bHead ≤ x ∧ x < bHead + n) ∨ (bNext ≤ x ∧ x < bNext + n)
  let inv : ℕ → ℕ → Memory.State → Prop := fun k u s =>
    u = k + 1 ∧ s.frontier = s₀.frontier ∧
      (∀ v : Fin n, s.mem (bSrc + v.val) = (f v).val) ∧
      (∀ v : Fin n, AdjListMem bNext s.mem (s.mem (bHead + v.val)) (revAdjListUpTo n k f v))
  have h0 : inv 0 1 s₀ := ⟨rfl, rfl, hsrc, fun v => by
    rw [hhead0 v, revAdjListUpTo_zero]
    exact .nil⟩
  have hit := iterate_spec buildRevAdjStep BuildRevAdjStepSafe w a 4 (n - 1) inv mod
    (fun k hk u s ⟨hu, hsfr, hsrc_s, hadj_s⟩ => by
      subst u
      have hk1 : k + 1 < n := by omega
      set v : Fin n := ⟨k + 1, hk1⟩
      have hread_src : s.mem (bSrc + (k + 1)) = (f v).val := hsrc_s v
      have hfv_lt : (f v).val < n := (f v).isLt
      have hsafe : BuildRevAdjStepSafe w (a, k + 1) s := by
        dsimp only [BuildRevAdjStepSafe, a]
        rw [hread_src]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      have hval_h : Fits w (s.mem (bHead + (f v).val)) :=
        hfit.of_le (by have := (hadj_s (f v)).lt_n hn; omega)
      have hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (buildRevAdjStep (a, k + 1))) := by
        unfold buildRevAdjStep
        dsimp only [a]
        refine validHistory_read_bind (by omega) ?_
        rw [hread_src]
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_write_bind (by omega) hval_h ?_
        refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
        exact validHistory_pure w _ _
      have hmc : memoryCost (buildRevAdjStep (a, k + 1)) s ≤ 4 := by
        unfold buildRevAdjStep
        exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl
      have hst_eq : (Memory.spec 0).clientState s (buildRevAdjStep (a, k + 1)) =
          ⟨Function.update (Function.update s.mem (bNext + (k + 1)) (s.mem (bHead + (f v).val)))
            (bHead + (f v).val) (k + 1), s.frontier⟩ := by
        change Memory.State.mk (Function.update (Function.update s.mem (bNext + (k + 1))
          (s.mem (bHead + s.mem (bSrc + (k + 1)))))
          (bHead + s.mem (bSrc + (k + 1))) (k + 1)) s.frontier = _
        rw [hread_src]
      have hres_eq : (Memory.spec 0).clientResult s (buildRevAdjStep (a, k + 1)) = k + 2 := rfl
      refine ⟨hsafe, hv, hmc, by rw [hst_eq], fun x hx => ?_, ?_⟩
      · rw [hst_eq]
        simp only [mod] at hx
        have hne1 : x ≠ bHead + (f v).val := by omega
        have hne2 : x ≠ bNext + (k + 1) := by omega
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      · rw [hst_eq, hres_eq]
        refine ⟨rfl, hsfr, fun x => ?_, fun x => ?_⟩
        · have hne1 : bSrc + x.val ≠ bHead + (f v).val := by have := x.isLt; omega
          have hne2 : bSrc + x.val ≠ bNext + (k + 1) := by have := x.isLt; omega
          simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact hsrc_s x
        · have hnot_in : ∀ y ∈ revAdjListUpTo n k f x, y.val ≤ k := by
            intro y hy
            simp only [revAdjListUpTo, List.mem_reverse, List.mem_filter, Bool.and_eq_true,
              decide_eq_true_eq] at hy
            exact hy.2.1.2
          have htrans : ∀ {p : ℕ} {xs : List (Fin n)},
              AdjListMem bNext s.mem p xs → (∀ y ∈ xs, y.val ≤ k) →
              AdjListMem bNext
                (Function.update (Function.update s.mem (bNext + (k + 1))
                  (s.mem (bHead + (f v).val))) (bHead + (f v).val) (k + 1)) p xs := by
            intro p xs hxs hle
            induction hxs with
            | nil => exact .nil
            | cons hpos hrest ih =>
              rename_i y _
              have hyk : y.val ≤ k := hle y List.mem_cons_self
              refine .cons hpos ?_
              have hne1 : bNext + y.val ≠ bHead + (f v).val := by have := y.isLt; omega
              have hne2 : bNext + y.val ≠ bNext + (k + 1) := by omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
              exact ih (fun z hz => hle z (List.mem_cons_of_mem y hz))
          rw [revAdjListUpTo_succ hk1 f x]
          by_cases hfx : f v = x
          · rw [ite_eq_left hfx]
            subst hfx
            simp only [Function.update_self]
            refine .cons (u := v) (by simp [v]) ?_
            have hne : bNext + v.val ≠ bHead + (f v).val := by simp [v]; omega
            rw [Function.update_of_ne hne]
            change AdjListMem bNext _ (Function.update s.mem (bNext + (k + 1))
              (s.mem (bHead + (f v).val)) (bNext + (k + 1))) _
            rw [Function.update_self]
            exact htrans (hadj_s (f v)) (fun y hy => hnot_in y hy)
          · rw [ite_eq_right hfx]
            have hne1 : bHead + x.val ≠ bHead + (f v).val := by
              intro h; exact hfx (Fin.ext (by omega))
            have hne2 : bHead + x.val ≠ bNext + (k + 1) := by have := x.isLt; omega
            simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact htrans (hadj_s x) (fun y hy => hnot_in y hy))
    1 s₀ h0
  obtain ⟨hsafe, hv, hmc, hfr, hmod, _, _, _, hadj⟩ := hit
  refine ⟨⟨hn, hfit.of_le (by omega), hsafe⟩, hv, hmc, hfr, hmod, fun u => ?_⟩
  rw [← revAdjListUpTo_pred n f u]
  exact hadj u

end Papers.arxiv_2102_02873
