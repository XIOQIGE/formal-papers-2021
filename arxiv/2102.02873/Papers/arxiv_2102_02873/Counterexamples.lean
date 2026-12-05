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

/-!
# Concrete Counterexamples and Verified Trie Instances

This module constructs explicit verified `ACTrieRep` instances for Figure 1 (`{aabaa, aadbd,
dbdaa}`, `main.tex:114-121`) and the non-prefix-free instance `{aa, aab, caa}`, and establishes
two formal counterexamples documenting subtle points in the source pseudocode (`main.tex:97, 111,
264, 324-358`):

1. **Empty stack left in `𝒮` (`main.tex:324-340, 358`):** Even on the paper's own prefix-free,
   uniform-length Figure 1 input, literal unguarded Algorithm 3 reaches leaf `"dbdaa"` while `𝒮`
   contains an empty stack `S_x = []`, refuting the prose claim (`main.tex:358`) that `𝒮` holds
   only nonempty stacks and leaving `Top of S_x` (`main.tex:334`) undefined without an empty-stack
   guard.
2. **Tacit prefix-free assumption (`main.tex:97, 111, 264, 332`):** On `{aa, aab, caa}` (all
   nonempty), `"aa"` is an internal node rather than a leaf of `𝒜(P)`, so literal leaf-only
   Algorithm 3 misses `"a" = ov("caa", "aa") ∈ V(ℋ)`, whereas our repaired `markHOpt` marks it.

## Main definitions

* `Papers.«arxiv-2102.02873».LiteralAlg3State`, `literalAlg3Step`: literal unguarded leaf-only
  Algorithm 3 model (`main.tex:316-340`).
* `Papers.«arxiv-2102.02873».fig1Trie`: explicit 14-node Aho–Corasick trie for Figure 1.
* `Papers.«arxiv-2102.02873».nonPrefixFreePatterns`, `nonPrefixFreeTrie`: `{aa, aab, caa}` and
  its explicit 7-node Aho–Corasick trie.

## Main results

* `Papers.«arxiv-2102.02873».fig1Trie_valid`: `fig1Trie.Valid fig1Patterns`.
* `Papers.«arxiv-2102.02873».nonPrefixFreeTrie_valid`:
  `nonPrefixFreeTrie.Valid nonPrefixFreePatterns`.
* `Papers.«arxiv-2102.02873».literalAlg3_empty_stack_in_calS_counterexample`: verified
  counterexample to the unguarded `𝒮` invariant on Figure 1.
* `Papers.«arxiv-2102.02873».leafOnly_misses_overlap_nonPrefixFree_counterexample`: verified
  counterexample to leaf-only marking on non-prefix-free inputs.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Finite decidable validator for concrete `ACTrieRep` instances -/

private theorem valid_of_finite_check {α : Type*} [DecidableEq α]
    (P : List (List α)) (T : ACTrieRep α)
    (hroot : T.str T.root = [])
    (hinj : ∀ u v : Fin T.numStates, T.str u = T.str v → u = v)
    (hisNode : ∀ u : Fin T.numStates, T.str u ∈ acNodeList P)
    (hsurj : ∀ w ∈ acNodeList P, ∃ u : Fin T.numStates, T.str u = w)
    (hdepth : ∀ u : Fin T.numStates, T.depth u = (T.str u).length)
    (hproot : T.parent T.root = T.root)
    (hpar : ∀ u : Fin T.numStates, u ≠ T.root → T.str (T.parent u) = (T.str u).dropLast)
    (hnd : ∀ u : Fin T.numStates, (T.children u).Nodup)
    (hch : ∀ u c : Fin T.numStates, c ∈ T.children u ↔ c ≠ T.root ∧ T.parent c = u)
    (hfroot : T.fail T.root = T.root)
    (hfail : ∀ u : Fin T.numStates, u ≠ T.root →
      T.str (T.fail u) <:+ T.str u ∧
      (T.str (T.fail u)).length < (T.str u).length ∧
      ∀ v : Fin T.numStates, T.str v <:+ T.str u →
        (T.str v).length < (T.str u).length → (T.str v).length ≤ (T.str (T.fail u)).length)
    (hpat : ∀ u : Fin T.numStates, T.isPat u = true ↔ T.str u ∈ P) :
    T.Valid P where
  str_root := hroot
  str_inj := fun _ _ h => hinj _ _ h
  str_isNode := fun u => (mem_acNodeList_iff P (T.str u)).mp (hisNode u)
  str_surj := fun w hw => hsurj w ((mem_acNodeList_iff P w).mpr hw)
  depth_eq := hdepth
  parent_root := hproot
  str_parent := hpar
  children_nodup := hnd
  mem_children_iff := hch
  str_fail := by
    intro u
    by_cases hu : u = T.root
    · subst hu
      rw [hfroot, hroot, failure_nil]
    · have hne : T.str u ≠ [] := fun h0 => hu (hinj u T.root (h0.trans hroot.symm))
      obtain ⟨hsuf, hlt, hmax⟩ := hfail u hu
      refine (eq_failure_iff hne).mpr
        ⟨hsuf, hlt, (mem_acNodeList_iff P _).mp (hisNode (T.fail u)), ?_⟩
      intro w hwu hwlt hwn
      obtain ⟨v, rfl⟩ := hsurj w ((mem_acNodeList_iff P w).mpr hwn)
      exact hmax v hwu hwlt
  isPat_iff := hpat

/-! ## Literal unguarded leaf-only Algorithm 3 model (`main.tex:316-340`) -/

/-- Literal unguarded Algorithm 3 state (`main.tex:316-340`), recording
`hadEmptyInCalSAtLeaf = true` whenever a leaf is visited while some stack `x ∈ calS` is empty
(`S_x = []`), so `Top of S_x` at `main.tex:334` is undefined. -/
structure LiteralAlg3State (N : ℕ) where
  /-- Membership flags `inℋ`. -/
  inH : Fin N → Bool
  /-- Per-pattern stacks `S_x`. -/
  sufStacks : Fin N → List (Fin N)
  /-- List `𝒮`. -/
  calS : List (Fin N)
  /-- Flags `in𝒮`. -/
  inS : Fin N → Bool
  /-- Records whether a leaf visit encountered an empty stack inside `𝒮`. -/
  hadEmptyInCalSAtLeaf : Bool

/-- Literal Algorithm 1 leaf-only suffix lists (`main.tex:174-181`): traces failure paths only
from leaves (`(T.children x).isEmpty`), matching the paper's leaf-only pseudocode. -/
@[expose] def computeSuffixListsLeaves {α : Type*} (T : ACTrieRep α) :
    Fin T.numStates → List (Fin T.numStates) :=
  let leaves := (List.finRange T.numStates).filter (fun x => (T.children x).isEmpty)
  leaves.foldl
    (fun L x => (nodeSuffixPath T x).foldl (fun L' y => Function.update L' y (x :: L' y)) L)
    (fun _ => [])

/-- Initial state of literal leaf-only Algorithm 3 (`main.tex:293-313`). -/
@[expose] def LiteralAlg3State.init {α : Type*} (T : ACTrieRep α) :
    LiteralAlg3State T.numStates where
  inH u := u == T.root || (T.children u).isEmpty
  sufStacks _ := []
  calS := []
  inS _ := false
  hadEmptyInCalSAtLeaf := false

/-- One literal Algorithm 3 event step (`main.tex:318-340`) without the empty-stack guard. -/
@[expose] def literalAlg3Step {α : Type*} (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates))
    (st : LiteralAlg3State T.numStates) : DFSEvent T.numStates → LiteralAlg3State T.numStates
  | .enter v =>
    if (T.children v).isEmpty then
      let bad := st.calS.any fun x => (st.sufStacks x).isEmpty
      let inH' := st.calS.foldl
        (fun m x => match st.sufStacks x with
          | [] => m
          | top :: _ => Function.update m top true) st.inH
      { st with
        inH := inH'
        calS := []
        inS := fun _ => false
        hadEmptyInCalSAtLeaf := st.hadEmptyInCalSAtLeaf || bad }
    else if v = T.root then st
    else
      (L v).foldl
        (fun s x =>
          let stk' := Function.update s.sufStacks x (v :: s.sufStacks x)
          if s.inS x then { s with sufStacks := stk' }
          else
            { s with
              sufStacks := stk'
              inS := Function.update s.inS x true
              calS := x :: s.calS }) st
  | .exit v =>
    if (T.children v).isEmpty || v = T.root then st
    else
      (L v).foldl
        (fun s x =>
          let tail := (s.sufStacks x).tail
          let stk' := Function.update s.sufStacks x tail
          match tail with
          | [] => { s with sufStacks := stk' }
          | top :: _ =>
            if !s.inH top && !s.inS x then
              { s with
                sufStacks := stk'
                inS := Function.update s.inS x true
                calS := x :: s.calS }
            else { s with sufStacks := stk' }) st

/-! ## Concrete Figure 1 trie and empty-stack counterexample (`main.tex:324-358`) -/

private def fig1Str : Fin 14 → List Char
  | ⟨0, _⟩ => "".toList
  | ⟨1, _⟩ => "a".toList
  | ⟨2, _⟩ => "aa".toList
  | ⟨3, _⟩ => "aab".toList
  | ⟨4, _⟩ => "aaba".toList
  | ⟨5, _⟩ => "aabaa".toList
  | ⟨6, _⟩ => "aad".toList
  | ⟨7, _⟩ => "aadb".toList
  | ⟨8, _⟩ => "aadbd".toList
  | ⟨9, _⟩ => "d".toList
  | ⟨10, _⟩ => "db".toList
  | ⟨11, _⟩ => "dbd".toList
  | ⟨12, _⟩ => "dbda".toList
  | ⟨13, _⟩ => "dbdaa".toList

private def fig1Parent : Fin 14 → Fin 14
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨2, by omega⟩
  | ⟨7, _⟩ => ⟨6, by omega⟩
  | ⟨8, _⟩ => ⟨7, by omega⟩
  | ⟨9, _⟩ => ⟨0, by omega⟩
  | ⟨10, _⟩ => ⟨9, by omega⟩
  | ⟨11, _⟩ => ⟨10, by omega⟩
  | ⟨12, _⟩ => ⟨11, by omega⟩
  | ⟨13, _⟩ => ⟨12, by omega⟩

private def fig1Children : Fin 14 → List (Fin 14)
  | ⟨0, _⟩ => [⟨1, by omega⟩, ⟨9, by omega⟩]
  | ⟨1, _⟩ => [⟨2, by omega⟩]
  | ⟨2, _⟩ => [⟨3, by omega⟩, ⟨6, by omega⟩]
  | ⟨3, _⟩ => [⟨4, by omega⟩]
  | ⟨4, _⟩ => [⟨5, by omega⟩]
  | ⟨5, _⟩ => []
  | ⟨6, _⟩ => [⟨7, by omega⟩]
  | ⟨7, _⟩ => [⟨8, by omega⟩]
  | ⟨8, _⟩ => []
  | ⟨9, _⟩ => [⟨10, by omega⟩]
  | ⟨10, _⟩ => [⟨11, by omega⟩]
  | ⟨11, _⟩ => [⟨12, by omega⟩]
  | ⟨12, _⟩ => [⟨13, by omega⟩]
  | ⟨13, _⟩ => []

private def fig1Fail : Fin 14 → Fin 14
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩
  | ⟨4, _⟩ => ⟨1, by omega⟩
  | ⟨5, _⟩ => ⟨2, by omega⟩
  | ⟨6, _⟩ => ⟨9, by omega⟩
  | ⟨7, _⟩ => ⟨10, by omega⟩
  | ⟨8, _⟩ => ⟨11, by omega⟩
  | ⟨9, _⟩ => ⟨0, by omega⟩
  | ⟨10, _⟩ => ⟨0, by omega⟩
  | ⟨11, _⟩ => ⟨9, by omega⟩
  | ⟨12, _⟩ => ⟨1, by omega⟩
  | ⟨13, _⟩ => ⟨2, by omega⟩

/-- Explicit 14-node Aho–Corasick trie for the Figure 1 instance `{aabaa, aadbd, dbdaa}`
(`main.tex:114-121`). -/
def fig1Trie : ACTrieRep Char where
  numStates := 14
  numStates_pos := by omega
  str := fig1Str
  parent := fig1Parent
  children := fig1Children
  fail := fig1Fail
  isPat u := u.val == 5 || u.val == 8 || u.val == 13
  depth u := (fig1Str u).length

/-- `fig1Trie` is a valid Aho–Corasick trie for `fig1Patterns = {aabaa, aadbd, dbdaa}`. -/
theorem fig1Trie_valid : fig1Trie.Valid fig1Patterns :=
  valid_of_finite_check fig1Patterns fig1Trie
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- **Counterexample to the unguarded `𝒮` invariant of Algorithm 3 (`main.tex:324-340, 358`):**
On the paper's own prefix-free, uniform-length Figure 1 input `fig1Patterns = {aabaa, aadbd,
dbdaa}` (satisfying all standing hypotheses of Section 2) and its verified Aho–Corasick trie
`fig1Trie`, executing literal Algorithm 3 reaches leaf `"dbdaa"` while `𝒮` contains a leaf whose
stack `S_x` is empty (`[]`), refuting the prose claim (`main.tex:358`) that `𝒮` contains only
nonempty stacks and leaving `Top of S_x` (`main.tex:334`) undefined without an empty-stack
guard. -/
theorem literalAlg3_empty_stack_in_calS_counterexample :
    fig1Trie.Valid fig1Patterns ∧
    (∀ p ∈ fig1Patterns, p ≠ []) ∧
    (∀ p₁ ∈ fig1Patterns, ∀ p₂ ∈ fig1Patterns, IsProperPrefix p₁ p₂ → False) ∧
    ((dfsTour fig1Trie).foldl
      (literalAlg3Step fig1Trie (computeSuffixLists fig1Trie))
      (LiteralAlg3State.init fig1Trie)).hadEmptyInCalSAtLeaf = true :=
  ⟨fig1Trie_valid, by decide, by decide, by decide⟩

/-! ## Concrete non-prefix-free trie and leaf-only counterexample (`main.tex:97, 111, 264, 332`) -/

/-- Non-prefix-free instance `{aa, aab, caa}` of three nonempty strings (`main.tex:97`). -/
@[expose] def nonPrefixFreePatterns : List (List Char) :=
  ["aa".toList, "aab".toList, "caa".toList]

private def npfStr : Fin 7 → List Char
  | ⟨0, _⟩ => "".toList
  | ⟨1, _⟩ => "a".toList
  | ⟨2, _⟩ => "aa".toList
  | ⟨3, _⟩ => "aab".toList
  | ⟨4, _⟩ => "c".toList
  | ⟨5, _⟩ => "ca".toList
  | ⟨6, _⟩ => "caa".toList

private def npfParent : Fin 7 → Fin 7
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨5, by omega⟩

private def npfChildren : Fin 7 → List (Fin 7)
  | ⟨0, _⟩ => [⟨1, by omega⟩, ⟨4, by omega⟩]
  | ⟨1, _⟩ => [⟨2, by omega⟩]
  | ⟨2, _⟩ => [⟨3, by omega⟩]
  | ⟨3, _⟩ => []
  | ⟨4, _⟩ => [⟨5, by omega⟩]
  | ⟨5, _⟩ => [⟨6, by omega⟩]
  | ⟨6, _⟩ => []

private def npfFail : Fin 7 → Fin 7
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩
  | ⟨5, _⟩ => ⟨1, by omega⟩
  | ⟨6, _⟩ => ⟨2, by omega⟩

/-- Explicit 7-node Aho–Corasick trie for the non-prefix-free instance `{aa, aab, caa}`. -/
def nonPrefixFreeTrie : ACTrieRep Char where
  numStates := 7
  numStates_pos := by omega
  str := npfStr
  parent := npfParent
  children := npfChildren
  fail := npfFail
  isPat u := u.val == 2 || u.val == 3 || u.val == 6
  depth u := (npfStr u).length

/-- `nonPrefixFreeTrie` is a valid Aho–Corasick trie for `nonPrefixFreePatterns`. -/
theorem nonPrefixFreeTrie_valid : nonPrefixFreeTrie.Valid nonPrefixFreePatterns :=
  valid_of_finite_check nonPrefixFreePatterns nonPrefixFreeTrie
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- **Counterexample to the tacit prefix-free assumption (`main.tex:97, 111, 174, 264, 332`):**
On `P = {aa, aab, caa}`, every string is nonempty (`main.tex:97`), `"a" = ov("caa", "aa") ∈ V(ℋ)`,
and `nonPrefixFreeTrie` is a valid Aho–Corasick trie for `P`. Because `"aa"` is an internal node
rather than a leaf of `𝒜(P)`, literal leaf-only Algorithms 1 and 3 (`computeSuffixListsLeaves` +
`literalAlg3Step`) fail to mark `"a"`, whereas the repaired `computeSuffixLists` + `markHOpt`
marks `"a"` faithfully. -/
theorem leafOnly_misses_overlap_nonPrefixFree_counterexample :
    let Llit := computeSuffixListsLeaves nonPrefixFreeTrie
    let Lrep := computeSuffixLists nonPrefixFreeTrie
    let litFinal := (dfsTour nonPrefixFreeTrie).foldl
      (literalAlg3Step nonPrefixFreeTrie Llit) (LiteralAlg3State.init nonPrefixFreeTrie)
    let repFinal := markHOpt nonPrefixFreeTrie Lrep
    nonPrefixFreeTrie.Valid nonPrefixFreePatterns ∧
    (∀ p ∈ nonPrefixFreePatterns, p ≠ []) ∧
    "a".toList ∈ hogVertices nonPrefixFreePatterns ∧
    ∃ u : Fin nonPrefixFreeTrie.numStates, nonPrefixFreeTrie.str u = "a".toList ∧
      litFinal.inH u = false ∧ repFinal.inH u = true :=
  ⟨nonPrefixFreeTrie_valid, by decide,
    mem_hogVertices_iff.mpr (Or.inr (Or.inl (mem_longestOverlaps_iff.mpr
      ⟨"caa".toList, by decide, "aa".toList, by decide, by decide⟩))),
    by decide⟩

end Papers.arxiv_2102_02873
