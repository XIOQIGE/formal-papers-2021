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

public import Papers.arxiv_2102_02873.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Aho–Corasick Trie Model, Suffix Lists, Stage 1, and Tree/Suffix Contraction

This module formalizes the finite integer-indexed Aho–Corasick trie representation, suffix-list
computation (`main.tex:170-181`), Stage 1 single-leaf marking (`main.tex:218-227`), Euler-tour
DFS representation, and prefix/failure-tree contraction (`main.tex:189-194`) from Section 4 of
Shahbaz Khan, *Optimal Construction of Hierarchical Overlap Graphs* (`arXiv:2102.02873`).

## Main definitions

* `Papers.«arxiv-2102.02873».ACTrieRep`, `ACTrieRep.Valid`, `ACTrieRep.ofPatterns`:
  finite integer-indexed Aho–Corasick trie and its universal construction over any decidable
  alphabet.
* `Papers.«arxiv-2102.02873».nodeSuffixPath`, `SuffixListValid`, `computeSuffixLists`:
  Algorithm 1 suffix-list computation `ℒ_v` (`main.tex:170-181`).
* `Papers.«arxiv-2102.02873».strictNonemptyAncestors`, `markSingleLeafTable`:
  Stage 1 single-leaf overlap marking (`main.tex:218-227`).
* `Papers.«arxiv-2102.02873».DFSEvent`, `dfsTourFrom`, `dfsTour`: Euler-tour DFS trace.
* `Papers.«arxiv-2102.02873».contractParent`, `contractFail`: contraction of unmarked nodes in
  the prefix and failure trees (`main.tex:189-194`).

## Main results

* `Papers.«arxiv-2102.02873».ACTrieRep.valid_ofPatterns`: universal inhabitation of
  `ACTrieRep.Valid`.
* `Papers.«arxiv-2102.02873».suffixListValid_computeSuffixLists`, `sum_length_suffixLists_le`:
  exactness and `∑_y |ℒ_y| ≤ ‖P‖` size bound (`main.tex:200`).
* `Papers.«arxiv-2102.02873».markSingleLeafTable_spec`: exactness of Stage 1 (`main.tex:218-227`).
* `Papers.«arxiv-2102.02873».isTreeEdge_iff_contractParent`,
  `Papers.«arxiv-2102.02873».isSuffixLink_iff_contractFail`: contraction reproduces `E₁` and `E₂`.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.Algorithms.Lean.AhoCorasick

variable {α : Type*}

/-! ## Finite integer-indexed Aho–Corasick trie representation -/

/-- A finite integer-indexed Aho–Corasick trie over alphabet `α`, with root `0`, prefix-tree
parents and child adjacency lists, failure links, pattern flags, and node depths. -/
@[ext]
structure ACTrieRep (α : Type*) where
  /-- Number of trie nodes (`≥ 1`, root is `0`). -/
  numStates : ℕ
  /-- Positivity of `numStates`, ensuring the root `0` exists. -/
  numStates_pos : 0 < numStates
  /-- String represented by each trie node. -/
  str : Fin numStates → List α
  /-- Prefix-tree parent of each node (`parent 0 = 0`). -/
  parent : Fin numStates → Fin numStates
  /-- Ordered child list of each node in the prefix tree. -/
  children : Fin numStates → List (Fin numStates)
  /-- Aho–Corasick failure link (suffix link) of each node (`fail 0 = 0`). -/
  fail : Fin numStates → Fin numStates
  /-- Whether a node belongs to the input pattern set `P`. -/
  isPat : Fin numStates → Bool
  /-- Depth `|(str u)|` of each node in the prefix tree. -/
  depth : Fin numStates → ℕ

/-- The root node `0` of an `ACTrieRep`. -/
@[expose] def ACTrieRep.root (T : ACTrieRep α) : Fin T.numStates :=
  ⟨0, T.numStates_pos⟩

/-- The underlying index of `T.root` is `0`. -/
theorem ACTrieRep.root_val (T : ACTrieRep α) : T.root.val = 0 := rfl

/-- Structural validity of `T : ACTrieRep α` with respect to a list of strings `P`. -/
structure ACTrieRep.Valid [DecidableEq α] (P : List (List α)) (T : ACTrieRep α) : Prop where
  /-- The root represents the empty string `ε`. -/
  str_root : T.str T.root = []
  /-- Distinct node indices represent distinct strings. -/
  str_inj : Function.Injective T.str
  /-- Every node string is a state of `𝒜(P)`. -/
  str_isNode : ∀ u, IsNode P (T.str u)
  /-- Every state of `𝒜(P)` appears as some node of `T`. -/
  str_surj : ∀ w, IsNode P w → ∃ u, T.str u = w
  /-- `depth u = (str u).length`. -/
  depth_eq : ∀ u, T.depth u = (T.str u).length
  /-- Root parent is root. -/
  parent_root : T.parent T.root = T.root
  /-- Every non-root node has its prefix-tree parent equal to `dropLast`. -/
  str_parent : ∀ u, u ≠ T.root → T.str (T.parent u) = (T.str u).dropLast
  /-- Child lists have no duplicates. -/
  children_nodup : ∀ u, (T.children u).Nodup
  /-- `c ∈ children u` iff `c ≠ root` and `parent c = u`. -/
  mem_children_iff : ∀ u c, c ∈ T.children u ↔ c ≠ T.root ∧ T.parent c = u
  /-- Failure links match `AhoCorasick.failure P`. -/
  str_fail : ∀ u, T.str (T.fail u) = failure P (T.str u)
  /-- Pattern indicator matches membership in `P`. -/
  isPat_iff : ∀ u, T.isPat u = true ↔ T.str u ∈ P

section ValidTrieProps

variable [DecidableEq α]

/-- A trie node represents `[]` iff it is the root. -/
theorem ACTrieRep.Valid.str_eq_nil_iff {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) {u : Fin T.numStates} :
    T.str u = [] ↔ u = T.root := by
  constructor
  · intro h
    exact hT.str_inj (h.trans hT.str_root.symm)
  · rintro rfl
    exact hT.str_root

/-- A trie node represents a nonempty string iff it is not the root. -/
theorem ACTrieRep.Valid.str_ne_nil_iff {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) {u : Fin T.numStates} :
    T.str u ≠ [] ↔ u ≠ T.root :=
  not_congr hT.str_eq_nil_iff

/-- The root has depth `0`. -/
theorem ACTrieRep.Valid.depth_root {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P) :
    T.depth T.root = 0 := by
  rw [hT.depth_eq, hT.str_root, List.length_nil]

/-- Every non-root node has positive depth. -/
theorem ACTrieRep.Valid.depth_pos {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {u : Fin T.numStates} (hu : u ≠ T.root) : 0 < T.depth u := by
  rw [hT.depth_eq]
  exact List.length_pos_iff.mpr (hT.str_ne_nil_iff.mpr hu)

/-- Prefix-tree parents have strictly smaller depth. -/
theorem ACTrieRep.Valid.depth_parent_lt {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {u : Fin T.numStates} (hu : u ≠ T.root) : T.depth (T.parent u) < T.depth u := by
  have hpos := hT.depth_pos hu
  rw [hT.depth_eq, hT.str_parent u hu, List.length_dropLast, ← hT.depth_eq]
  omega

/-- Every child of `u` has depth `depth u + 1`. -/
theorem ACTrieRep.Valid.depth_child {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {u c : Fin T.numStates} (hc : c ∈ T.children u) : T.depth c = T.depth u + 1 := by
  obtain ⟨hcne, hpar⟩ := (hT.mem_children_iff u c).mp hc
  have hpos := hT.depth_pos hcne
  have h1 : T.depth u = (T.str c).dropLast.length := by
    rw [← hpar, hT.depth_eq, hT.str_parent c hcne]
  rw [List.length_dropLast, ← hT.depth_eq] at h1
  omega

/-- Failure links strictly decrease depth on non-root nodes. -/
theorem ACTrieRep.Valid.depth_fail_lt {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {u : Fin T.numStates} (hu : u ≠ T.root) : T.depth (T.fail u) < T.depth u := by
  rw [hT.depth_eq, hT.depth_eq, hT.str_fail]
  exact length_failure_lt P (hT.str_ne_nil_iff.mpr hu)

/-- The failure link of the root is the root. -/
theorem ACTrieRep.Valid.fail_root {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P) :
    T.fail T.root = T.root := by
  apply hT.str_inj
  rw [hT.str_fail, hT.str_root, failure_nil]

/-- The number of trie states is bounded by `‖P‖ + 1`. -/
theorem ACTrieRep.Valid.numStates_le {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P) :
    T.numStates ≤ totalLen P + 1 := by
  have hinj : Function.Injective (fun u : Fin T.numStates => T.str u) := hT.str_inj
  have hcard : Fintype.card (Fin T.numStates) ≤ (acNodeFinset P).card := by
    calc Fintype.card (Fin T.numStates)
        = (Finset.univ.image T.str).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (acNodeFinset P).card := Finset.card_le_card fun w hw => by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
            exact (mem_acNodeFinset_iff P _).mpr (hT.str_isNode u)
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (card_acNodeFinset_le P)

/-- Every node depth is strictly less than `T.numStates`. -/
theorem ACTrieRep.Valid.depth_lt_numStates {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) (u : Fin T.numStates) : T.depth u < T.numStates := by
  have hmap : ∀ k ≤ T.depth u, ∃ v : Fin T.numStates, T.str v = (T.str u).take k := by
    intro k _
    exact hT.str_surj _ ((hT.str_isNode u).of_prefix (List.take_prefix k (T.str u)))
  have hcard :
      (Finset.range (T.depth u + 1)).card ≤ (Finset.univ : Finset (Fin T.numStates)).card := by
    let f : ℕ → List α := fun k => (T.str u).take k
    have hfinj : Set.InjOn f (Finset.range (T.depth u + 1)) := by
      intro a ha b hb hab
      have ha' : a ≤ (T.str u).length := by
        rw [← hT.depth_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ (T.str u).length := by
        rw [← hT.depth_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hlen := congrArg List.length hab
      simp only [f, List.length_take, Nat.min_eq_left ha', Nat.min_eq_left hb'] at hlen
      exact hlen
    calc (Finset.range (T.depth u + 1)).card
        = ((Finset.range (T.depth u + 1)).image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.univ.image T.str).card := Finset.card_le_card fun w hw => by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨v, hv⟩ := hmap k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
      _ = (Finset.univ : Finset (Fin T.numStates)).card :=
            Finset.card_image_of_injective _ hT.str_inj
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Index lookup in `acNodeList P` returning a `Fin (acNodeList P).length`. -/
@[expose] def acNodeIdx (P : List (List α)) (w : List α) : Fin (acNodeList P).length :=
  if h : (acNodeList P).idxOf w < (acNodeList P).length then ⟨(acNodeList P).idxOf w, h⟩
  else ⟨0, length_acNodeList_pos P⟩

private theorem getElem_acNodeIdx {P : List (List α)} {w : List α} (hw : IsNode P w) :
    (acNodeList P)[(acNodeIdx P w).val] = w := by
  have hmem : w ∈ acNodeList P := (mem_acNodeList_iff P w).mpr hw
  have hlt : (acNodeList P).idxOf w < (acNodeList P).length := List.idxOf_lt_length_of_mem hmem
  simp only [acNodeIdx, hlt, ↓reduceDIte, List.getElem_idxOf]

/-- Explicit construction of a valid `ACTrieRep α` for any finite list of strings `P` over any
alphabet `α` with `[DecidableEq α]`. -/
@[expose] def ACTrieRep.ofPatterns (P : List (List α)) : ACTrieRep α :=
  let nodes := acNodeList P
  have hpos : 0 < nodes.length := length_acNodeList_pos P
  let str : Fin nodes.length → List α := fun u => nodes[u.val]
  let parent : Fin nodes.length → Fin nodes.length := fun u =>
    if u.val = 0 then ⟨0, hpos⟩ else acNodeIdx P (str u).dropLast
  { numStates := nodes.length
    numStates_pos := hpos
    str := str
    parent := parent
    children := fun u =>
      (List.finRange nodes.length).filter fun c => decide (c.val ≠ 0) && (parent c == u)
    fail := fun u => acNodeIdx P (failure P (str u))
    isPat := fun u => decide (str u ∈ P)
    depth := fun u => (str u).length }

/-- `ACTrieRep.ofPatterns P` is always valid, establishing universal inhabitation of
`ACTrieRep.Valid P` for arbitrary alphabets. -/
theorem ACTrieRep.valid_ofPatterns (P : List (List α)) :
    (ACTrieRep.ofPatterns P).Valid P := by
  have hnodup := nodup_acNodeList P
  refine
    { str_root := ?_
      str_inj := ?_
      str_isNode := ?_
      str_surj := ?_
      depth_eq := fun _ => rfl
      parent_root := ?_
      str_parent := ?_
      children_nodup := ?_
      mem_children_iff := ?_
      str_fail := ?_
      isPat_iff := ?_ }
  · exact getElem_acNodeList_zero P
  · intro u v h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
  · intro u
    exact (mem_acNodeList_iff P _).mp (List.getElem_mem u.isLt)
  · intro w hw
    exact ⟨acNodeIdx P w, getElem_acNodeIdx hw⟩
  · simp [ACTrieRep.ofPatterns, ACTrieRep.root]
  · intro u hu
    have hne : u.val ≠ 0 := fun h0 => hu (Fin.ext h0)
    have hnode : IsNode P ((acNodeList P)[u.val]) :=
      (mem_acNodeList_iff P _).mp (List.getElem_mem u.isLt)
    have hdl : IsNode P ((acNodeList P)[u.val]).dropLast := hnode.of_prefix (List.dropLast_prefix _)
    simp only [ACTrieRep.ofPatterns, hne, ↓reduceIte]
    exact getElem_acNodeIdx hdl
  · intro u
    exact (List.nodup_finRange _).filter _
  · intro u c
    let u' : Fin (acNodeList P).length := u
    let c' : Fin (acNodeList P).length := c
    change c' ∈ (List.finRange (acNodeList P).length).filter
        (fun x => decide (x.val ≠ 0) &&
          ((if x.val = 0 then ⟨0, length_acNodeList_pos P⟩
            else acNodeIdx P ((acNodeList P)[x.val]).dropLast) == u')) ↔
      c' ≠ ⟨0, length_acNodeList_pos P⟩ ∧
        (if c'.val = 0 then ⟨0, length_acNodeList_pos P⟩
          else acNodeIdx P ((acNodeList P)[c'.val]).dropLast) = u'
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h0 => h1 (congrArg Fin.val h0), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h0 => h1 (Fin.ext h0), h2⟩
  · intro u
    exact getElem_acNodeIdx (isNode_failure P _)
  · intro u
    simp [ACTrieRep.ofPatterns]

/-! ## Algorithm 1 suffix-list computation `ℒ_v` (`main.tex:170-181`) -/

/-- Follow `T.fail` pointers from `u` while nonzero (fuel-bounded by `k`). -/
@[expose] def failPathIdx (T : ACTrieRep α) : ℕ → Fin T.numStates → List (Fin T.numStates)
  | 0, _ => []
  | k + 1, u =>
    if u = T.root then []
    else
      let f := T.fail u
      if f = T.root then [] else f :: failPathIdx T k f

/-- Suffix path of node `u` in `T`, following `T.fail` strictly down to `T.root`. -/
@[expose] def nodeSuffixPath (T : ACTrieRep α) (u : Fin T.numStates) : List (Fin T.numStates) :=
  failPathIdx T T.numStates u

omit [DecidableEq α] in
/-- One-step recurrence for `failPathIdx`. -/
theorem failPathIdx_succ (T : ACTrieRep α) (k : ℕ) (u : Fin T.numStates) :
    failPathIdx T (k + 1) u =
      if u = T.root then []
      else if T.fail u = T.root then [] else T.fail u :: failPathIdx T k (T.fail u) := rfl

omit [DecidableEq α] in
/-- Base case of `failPathIdx` at fuel `0`. -/
theorem failPathIdx_zero (T : ACTrieRep α) (u : Fin T.numStates) :
    failPathIdx T 0 u = [] := rfl

/-- `failPathIdx T k u` stabilizes to `nodeSuffixPath T u` for any fuel `k ≥ T.depth u`. -/
theorem failPathIdx_eq_nodeSuffixPath {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {k : ℕ} {u : Fin T.numStates} (hk : T.depth u ≤ k) :
    failPathIdx T k u = nodeSuffixPath T u := by
  have hrec : ∀ k₁ k₂ u, T.depth u ≤ k₁ → T.depth u ≤ k₂ →
      failPathIdx T k₁ u = failPathIdx T k₂ u := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ u h1 _
      have hu : u = T.root := by
        by_contra hne; have := hT.depth_pos hne; omega
      subst hu
      cases k₂ <;> simp [failPathIdx]
    | succ k₁ ih =>
      intro k₂ u h1 h2
      cases k₂ with
      | zero =>
        have hu : u = T.root := by
          by_contra hne; have := hT.depth_pos hne; omega
        subst hu; simp [failPathIdx]
      | succ k₂ =>
        by_cases hu : u = T.root
        · subst hu; simp [failPathIdx]
        · simp only [failPathIdx, hu, ↓reduceIte]
          split_ifs
          · rfl
          · have hdf := hT.depth_fail_lt hu
            rw [ih k₂ (T.fail u) (by omega) (by omega)]
  exact hrec k T.numStates u hk (hT.depth_lt_numStates u).le

private theorem map_str_failPathIdx {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k u, T.depth u ≤ k → (failPathIdx T k u).map T.str = suffixPath P (T.str u)
  | 0, u, hk => by
    have h0 : T.depth u = 0 := Nat.eq_zero_of_le_zero hk
    rw [hT.depth_eq, List.length_eq_zero_iff] at h0
    simp [failPathIdx, h0]
  | k + 1, u, hk => by
    by_cases hu : u = T.root
    · subst hu
      simp [failPathIdx, hT.str_root]
    · have hne : T.str u ≠ [] := hT.str_ne_nil_iff.mpr hu
      rw [failPathIdx, ite_eq_right hu, suffixPath_of_ne_nil P hne]
      by_cases hf : T.fail u = T.root
      · have hfs : failure P (T.str u) = [] := by rw [← hT.str_fail, hf, hT.str_root]
        simp [hf, hfs]
      · have hfs : failure P (T.str u) ≠ [] := by
          rw [← hT.str_fail]; exact hT.str_ne_nil_iff.mpr hf
        have hflt := hT.depth_fail_lt hu
        simp only [hf, ↓reduceIte, hfs, List.map_cons, hT.str_fail]
        congr 1
        rw [← hT.str_fail]
        exact map_str_failPathIdx hT k (T.fail u) (by omega)

/-- Mapping `T.str` across `nodeSuffixPath T u` recovers `suffixPath P (T.str u)`. -/
theorem map_str_nodeSuffixPath {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (u : Fin T.numStates) :
    (nodeSuffixPath T u).map T.str = suffixPath P (T.str u) :=
  map_str_failPathIdx hT T.numStates u (hT.depth_lt_numStates u).le

/-- Membership in `nodeSuffixPath T u` characterizes nonempty proper-suffix nodes of `u`. -/
theorem mem_nodeSuffixPath_iff {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (u v : Fin T.numStates) :
    v ∈ nodeSuffixPath T u ↔ v ≠ T.root ∧ IsProperSuffix (T.str v) (T.str u) := by
  have hmap := map_str_nodeSuffixPath hT u
  constructor
  · intro hv
    have hmem : T.str v ∈ suffixPath P (T.str u) := hmap ▸ List.mem_map_of_mem hv
    obtain ⟨hvne, _, hsuf⟩ := (mem_suffixPath_iff P (T.str u) (T.str v)).mp hmem
    exact ⟨hT.str_ne_nil_iff.mp hvne, hsuf⟩
  · rintro ⟨hvne, hsuf⟩
    have hmem : T.str v ∈ (nodeSuffixPath T u).map T.str := by
      rw [hmap, mem_suffixPath_iff]
      exact ⟨hT.str_ne_nil_iff.mpr hvne, hT.str_isNode v, hsuf⟩
    obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hmem
    exact hT.str_inj hEq ▸ hw

/-- Every `nodeSuffixPath T u` has no duplicate nodes. -/
theorem nodup_nodeSuffixPath {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (u : Fin T.numStates) : (nodeSuffixPath T u).Nodup :=
  List.Nodup.of_map T.str (map_str_nodeSuffixPath hT u ▸ nodup_suffixPath P (T.str u))

/-- A suffix-list table `L : Fin T.numStates → List (Fin T.numStates)` is valid for `T` iff for
every non-root node `y`, `L y` lists without duplicates all pattern nodes `x` having `y` as a
proper suffix (`main.tex:170-181`). -/
structure SuffixListValid (T : ACTrieRep α)
    (L : Fin T.numStates → List (Fin T.numStates)) : Prop where
  /-- `L root` is empty. -/
  root_empty : L T.root = []
  /-- Each list `L y` has no duplicates. -/
  nodup : ∀ y, (L y).Nodup
  /-- Exact membership characterization of `ℒ_y`. -/
  mem_iff : ∀ y x, x ∈ L y ↔
    T.isPat x = true ∧ y ≠ T.root ∧ IsProperSuffix (T.str y) (T.str x)

/-- Algorithm 1 lines 170–181 (`main.tex:170-181`): compute `ℒ_y` for every node `y` by walking
the suffix path of each pattern node `x`. -/
@[expose] def computeSuffixLists (T : ACTrieRep α) : Fin T.numStates → List (Fin T.numStates) :=
  (List.finRange T.numStates).foldl
    (fun L x =>
      if T.isPat x then
        (nodeSuffixPath T x).foldl
          (fun L' y => Function.update L' y (x :: L' y)) L
      else L)
    (fun _ => [])

private theorem foldl_prepend_apply {N : ℕ} (ys : List (Fin N)) (x : Fin N)
    (L : Fin N → List (Fin N)) (y : Fin N) (hnodup : ys.Nodup) :
    (ys.foldl (fun L' z => Function.update L' z (x :: L' z)) L) y =
      if y ∈ ys then x :: L y else L y := by
  induction ys generalizing L with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.foldl_cons, ih _ hnodup.2]
    by_cases hyz : y = z
    · subst hyz
      simp [hnodup.1, Function.update]
    · simp [hyz, Function.update]

private theorem computeSuffixLists_aux {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (xs : List (Fin T.numStates)) (hxs : xs.Nodup) (L : Fin T.numStates → List (Fin T.numStates))
    (hLdisj : ∀ y x, x ∈ L y → x ∉ xs) (hLnd : ∀ y, (L y).Nodup) :
    let L' := xs.foldl
      (fun acc x =>
        if T.isPat x then
          (nodeSuffixPath T x).foldl (fun acc' y => Function.update acc' y (x :: acc' y)) acc
        else acc) L
    (∀ y, (L' y).Nodup) ∧
    (∀ y x, x ∈ L' y ↔ x ∈ L y ∨ (x ∈ xs ∧ T.isPat x = true ∧ y ∈ nodeSuffixPath T x)) := by
  induction xs generalizing L with
  | nil =>
    exact ⟨hLnd, fun y x => by simp⟩
  | cons x₀ xs ih =>
    rw [List.nodup_cons] at hxs
    dsimp only [List.foldl_cons]
    split_ifs with hpat
    · set L₁ := (nodeSuffixPath T x₀).foldl (fun acc' y => Function.update acc' y (x₀ :: acc' y)) L
      have hL₁_eq : ∀ y, L₁ y = if y ∈ nodeSuffixPath T x₀ then x₀ :: L y else L y :=
        fun y => foldl_prepend_apply _ x₀ L y (nodup_nodeSuffixPath hT x₀)
      have hL₁_disj : ∀ y x, x ∈ L₁ y → x ∉ xs := by
        intro y x hx
        rw [hL₁_eq] at hx
        split_ifs at hx
        · rcases List.mem_cons.mp hx with rfl | hxL
          · exact hxs.1
          · exact fun hmem => hLdisj y x hxL (List.mem_cons_of_mem x₀ hmem)
        · exact fun hmem => hLdisj y x hx (List.mem_cons_of_mem x₀ hmem)
      have hL₁_nd : ∀ y, (L₁ y).Nodup := by
        intro y
        rw [hL₁_eq]
        split_ifs
        · exact List.nodup_cons.mpr ⟨fun hmem => hLdisj y x₀ hmem List.mem_cons_self, hLnd y⟩
        · exact hLnd y
      obtain ⟨hnd, hmem⟩ := ih hxs.2 L₁ hL₁_disj hL₁_nd
      refine ⟨hnd, fun y x => ?_⟩
      rw [hmem, hL₁_eq]
      by_cases hy : y ∈ nodeSuffixPath T x₀
      · simp only [hy, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hxL) | ⟨hxs', hp, hys⟩)
          · exact Or.inr ⟨Or.inl rfl, hpat, hy⟩
          · exact Or.inl hxL
          · exact Or.inr ⟨Or.inr hxs', hp, hys⟩
        · rintro (hxL | ⟨rfl | hxs', hp, hys⟩)
          · exact Or.inl (Or.inr hxL)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hxs', hp, hys⟩
      · simp only [hy, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (hxL | ⟨hxs', hp, hys⟩)
          · exact Or.inl hxL
          · exact Or.inr ⟨Or.inr hxs', hp, hys⟩
        · rintro (hxL | ⟨rfl | hxs', hp, hys⟩)
          · exact Or.inl hxL
          · exact absurd hys hy
          · exact Or.inr ⟨hxs', hp, hys⟩
    · have hLdisj' : ∀ y x, x ∈ L y → x ∉ xs :=
        fun y x hx hmem => hLdisj y x hx (List.mem_cons_of_mem x₀ hmem)
      obtain ⟨hnd, hmem⟩ := ih hxs.2 L hLdisj' hLnd
      refine ⟨hnd, fun y x => ?_⟩
      rw [hmem, List.mem_cons]
      constructor
      · rintro (hxL | ⟨hxs', hp, hys⟩)
        · exact Or.inl hxL
        · exact Or.inr ⟨Or.inr hxs', hp, hys⟩
      · rintro (hxL | ⟨rfl | hxs', hp, hys⟩)
        · exact Or.inl hxL
        · exact absurd hp hpat
        · exact Or.inr ⟨hxs', hp, hys⟩

/-- Correctness of Algorithm 1's suffix-list computation (`main.tex:170-181`). -/
theorem suffixListValid_computeSuffixLists {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) : SuffixListValid T (computeSuffixLists T) := by
  obtain ⟨hnd, hmem⟩ := computeSuffixLists_aux hT (List.finRange T.numStates)
    (List.nodup_finRange _) (fun _ => []) (fun _ _ h => nomatch h) (fun _ => List.nodup_nil)
  refine ⟨?_, hnd, fun y x => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 := (hmem T.root x).mp hx
    rcases h1 with hfalse | ⟨_, _, hroot⟩
    · cases hfalse
    · exact ((mem_nodeSuffixPath_iff hT x T.root).mp hroot).1 rfl
  · unfold computeSuffixLists
    rw [hmem, mem_nodeSuffixPath_iff hT x y]
    simp

/-- Total size bound `∑_y |ℒ_y| ≤ ‖P‖` for any valid suffix-list table (`main.tex:200`). -/
theorem sum_length_suffixLists_le {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L) :
    (∑ y : Fin T.numStates, (L y).length) ≤ totalLen P := by
  have hsum_eq : (∑ y : Fin T.numStates, (L y).length) =
      ∑ x : Fin T.numStates, if T.isPat x = true then (nodeSuffixPath T x).length else 0 := by
    have hcount (y : Fin T.numStates) :
        (L y).length = ∑ x : Fin T.numStates, if x ∈ L y then 1 else 0 := by
      rw [← List.toFinset_card_of_nodup (hL.nodup y), Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp
    have hcount' (x : Fin T.numStates) :
        (if T.isPat x = true then (nodeSuffixPath T x).length else 0) =
          ∑ y : Fin T.numStates, if x ∈ L y then 1 else 0 := by
      by_cases hpat : T.isPat x = true
      · rw [ite_eq_left hpat, ← List.toFinset_card_of_nodup (nodup_nodeSuffixPath hT x),
          Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          hL.mem_iff, mem_nodeSuffixPath_iff hT, hpat, true_and]
      · rw [ite_eq_right hpat]
        symm
        apply Finset.sum_eq_zero
        intro y _
        have hnot : x ∉ L y := fun hx => hpat ((hL.mem_iff y x).mp hx).1
        simp [hnot]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (hcount' x).symm
  rw [hsum_eq]
  have hle_len : (∑ x : Fin T.numStates,
      if T.isPat x = true then (nodeSuffixPath T x).length else 0) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin T.numStates => T.isPat x = true),
        (T.str x).length := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · have := congrArg List.length (map_str_nodeSuffixPath hT x)
      rw [List.length_map] at this
      rw [this]
      exact length_suffixPath_le P (T.str x)
    · exact Nat.le_refl 0
  have hP_dedup : (∑ x ∈ Finset.univ.filter (fun x : Fin T.numStates => T.isPat x = true),
      (T.str x).length) ≤ totalLen P := by
    have hinj : Set.InjOn T.str (Finset.univ.filter fun x => T.isPat x = true) :=
      fun _ _ _ _ h => hT.str_inj h
    have hsub : ((Finset.univ.filter fun x => T.isPat x = true).image T.str) ⊆ P.toFinset := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact List.mem_toFinset.mpr ((hT.isPat_iff x).mp (Finset.mem_filter.mp hx).2)
    calc (∑ x ∈ Finset.univ.filter (fun x : Fin T.numStates => T.isPat x = true),
            (T.str x).length)
        = ∑ w ∈ (Finset.univ.filter fun x => T.isPat x = true).image T.str, w.length :=
            (Finset.sum_image hinj).symm
      _ ≤ ∑ w ∈ P.toFinset, w.length :=
            Finset.sum_le_sum_of_subset hsub
      _ = totalLen P.dedup := by
            rw [totalLen_eq_sum_map, ← List.sum_toFinset _ (List.nodup_dedup P)]
            congr 1
            ext w
            simp
      _ ≤ totalLen P := totalLen_sublist_le (List.dedup_sublist P)
  exact hle_len.trans hP_dedup

/-! ## Strict ancestor path, subtree partition, and Stage 1 (`main.tex:218-227`) -/

/-- Strict nonempty ancestors of `v` in `T`, ordered from root's child down to `parent v`. -/
@[expose] def strictNonemptyAncestors (T : ACTrieRep α) :
    ℕ → Fin T.numStates → List (Fin T.numStates)
  | 0, _ => []
  | k + 1, v =>
    if v = T.root then []
    else
      let p := T.parent v
      if p = T.root then [] else strictNonemptyAncestors T k p ++ [p]

omit [DecidableEq α] in
/-- The root has no strict nonempty ancestors. -/
@[simp]
theorem strictNonemptyAncestors_root (T : ACTrieRep α) (k : ℕ) :
    strictNonemptyAncestors T k T.root = [] := by
  cases k <;> simp [strictNonemptyAncestors]

/-- Stage 1 (`main.tex:218-227`): walk the ancestral path of `v` from root to `v`, recording for
each pattern `x` the deepest strict nonempty ancestor `y` with `x ∈ L y`. -/
def markSingleLeafTable (T : ACTrieRep α) (L : Fin T.numStates → List (Fin T.numStates))
    (v : Fin T.numStates) : Fin T.numStates → Option (Fin T.numStates) :=
  (strictNonemptyAncestors T T.numStates v).foldl
    (fun last y => (L y).foldl (fun acc x => Function.update acc x (some y)) last)
    (fun _ => none)

/-- Characterization and depth-monotonicity of `strictNonemptyAncestors`. -/
theorem strictNonemptyAncestors_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k v, T.depth v ≤ k →
      (∀ u, u ∈ strictNonemptyAncestors T k v ↔
        u ≠ T.root ∧ IsProperPrefix (T.str u) (T.str v)) ∧
      (strictNonemptyAncestors T k v).Pairwise (fun a b => T.depth a < T.depth b)
  | 0, v, hk => by
    have h0 : v = T.root := by
      have : (T.str v).length = 0 := by rw [← hT.depth_eq]; omega
      exact hT.str_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero this)
    subst h0
    refine ⟨fun u => ?_, List.Pairwise.nil⟩
    simp only [strictNonemptyAncestors, List.not_mem_nil, false_iff, not_and]
    intro _ h
    have := h.length_lt
    rw [hT.str_root, List.length_nil] at this
    omega
  | k + 1, v, hk => by
    by_cases hv : v = T.root
    · subst hv
      refine ⟨fun u => ?_, List.Pairwise.nil⟩
      simp only [strictNonemptyAncestors, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro _ h
      have := h.length_lt
      rw [hT.str_root, List.length_nil] at this
      omega
    · rw [strictNonemptyAncestors, ite_eq_right hv]
      have hpar_str := hT.str_parent v hv
      have hpar_lt := hT.depth_parent_lt hv
      have hv_pos := hT.depth_pos hv
      have hpar_len : (T.str (T.parent v)).length = (T.str v).length - 1 := by
        rw [hpar_str, List.length_dropLast]
      by_cases hp : T.parent v = T.root
      · simp only [hp, ↓reduceIte]
        have hv1 : (T.str v).length = 1 := by
          rw [hp, hT.str_root, List.length_nil] at hpar_len
          rw [hT.depth_eq] at hv_pos
          omega
        refine ⟨fun u => ?_, List.Pairwise.nil⟩
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hune hpref
        have h1 := hpref.length_lt
        have h2 := hT.depth_pos hune
        rw [hT.depth_eq] at h2
        omega
      · simp only [hp, ↓reduceIte]
        obtain ⟨ih_mem, ih_pw⟩ := strictNonemptyAncestors_spec hT k (T.parent v) (by omega)
        have hpar_pref : IsProperPrefix (T.str (T.parent v)) (T.str v) := by
          rw [isProperPrefix_iff_length_lt, hpar_str]
          exact ⟨List.dropLast_prefix _,
            by rw [List.length_dropLast]; rw [hT.depth_eq] at hv_pos; omega⟩
        refine ⟨fun u => ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton, ih_mem]
          constructor
          · rintro (⟨hune, hup⟩ | rfl)
            · exact ⟨hune, hup.trans hpar_pref⟩
            · exact ⟨hp, hpar_pref⟩
          · rintro ⟨hune, huv⟩
            have hule : (T.str u).length ≤ (T.str (T.parent v)).length := by
              have := huv.length_lt
              omega
            by_cases heq : (T.str u).length = (T.str (T.parent v)).length
            · right
              exact hT.str_inj
                ((prefix_of_prefix_length_le huv.prefix hpar_pref.prefix hule).eq_of_length heq)
            · left
              exact ⟨hune,
                isProperPrefix_of_prefix_length_lt huv.prefix hpar_pref.prefix (by omega)⟩
        · rw [List.pairwise_append]
          refine ⟨ih_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          have ha' := (ih_mem a).mp ha
          rw [hT.depth_eq, hT.depth_eq]
          exact ha'.2.length_lt

/-- Strict ancestors of a child `c ∈ T.children u` extend those of `u` by `u` when `u ≠ root`. -/
theorem strictNonemptyAncestors_child {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) {u c : Fin T.numStates} (hc : c ∈ T.children u) :
    strictNonemptyAncestors T T.numStates c =
      if u = T.root then [] else strictNonemptyAncestors T T.numStates u ++ [u] := by
  obtain ⟨hcne, hpar⟩ := (hT.mem_children_iff u c).mp hc
  have hlt := hT.depth_lt_numStates c
  have hdc := hT.depth_child hc
  have h1 : ∀ k₁ k₂ v, T.depth v ≤ k₁ → T.depth v ≤ k₂ →
      strictNonemptyAncestors T k₁ v = strictNonemptyAncestors T k₂ v := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ v h1 _
      have hv0 : v = T.root := hT.str_eq_nil_iff.mp
        (List.eq_nil_of_length_eq_zero (by rw [← hT.depth_eq]; omega))
      subst hv0
      cases k₂ <;> simp [strictNonemptyAncestors]
    | succ k₁ ih =>
      intro k₂ v h1 h2
      cases k₂ with
      | zero =>
        have hv0 : v = T.root := hT.str_eq_nil_iff.mp
          (List.eq_nil_of_length_eq_zero (by rw [← hT.depth_eq]; omega))
        subst hv0
        simp [strictNonemptyAncestors]
      | succ k₂ =>
        by_cases hv : v = T.root
        · subst hv; simp [strictNonemptyAncestors]
        · rw [strictNonemptyAncestors, strictNonemptyAncestors, ite_eq_right hv, ite_eq_right hv]
          by_cases hp : T.parent v = T.root
          · simp [hp]
          · simp only [hp, ↓reduceIte]
            have hplt := hT.depth_parent_lt hv
            rw [ih k₂ (T.parent v) (by omega) (by omega)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt T.numStates_pos)
  conv_lhs => rw [hm, strictNonemptyAncestors, ite_eq_right hcne, hpar]
  by_cases hu : u = T.root
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    rw [h1 m T.numStates u (by omega) (by omega)]

/-- The subtree rooted at `u` decomposes disjointly into `{u}` and the subtrees of
`T.children u`. -/
theorem subtree_partition {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (u : Fin T.numStates) :
    Finset.univ.filter (fun v => T.str u <+: T.str v) =
      insert u ((T.children u).toFinset.biUnion
        (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v))) ∧
    Set.PairwiseDisjoint (T.children u).toFinset
      (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v)) ∧
    u ∉ (T.children u).toFinset.biUnion
      (fun c => Finset.univ.filter (fun v => T.str c <+: T.str v)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · intro huv
      by_cases heq : v = u
      · exact Or.inl heq
      · right
        have hlt : (T.str u).length < (T.str v).length := by
          have hle := huv.length_le
          by_contra hge
          exact heq (hT.str_inj (huv.eq_of_length (by omega)).symm)
        let w := (T.str v).take ((T.str u).length + 1)
        have hwnode : IsNode P w := (hT.str_isNode v).of_prefix (List.take_prefix _ _)
        obtain ⟨c, hcstr⟩ := hT.str_surj w hwnode
        have hcne : c ≠ T.root := by
          intro h0
          have hlen := congrArg List.length hcstr
          rw [h0, hT.str_root, List.length_nil] at hlen
          simp [w, Nat.min_eq_left (Nat.succ_le_of_lt hlt)] at hlen
        have hcpar : T.parent c = u := by
          apply hT.str_inj
          rw [hT.str_parent c hcne, hcstr]
          have hdl : w.dropLast = (T.str v).take (T.str u).length := by
            have hlen : w.length = (T.str u).length + 1 := by
              simp [w, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
            rw [List.dropLast_eq_take, hlen, Nat.add_sub_cancel, List.take_take,
              Nat.min_eq_left (Nat.le_succ _)]
          rw [hdl, ← List.prefix_iff_eq_take.mp huv]
        exact ⟨c, (hT.mem_children_iff u c).mpr ⟨hcne, hcpar⟩, hcstr ▸ List.take_prefix _ _⟩
    · rintro (rfl | ⟨c, hc, hcv⟩)
      · exact List.prefix_rfl
      · obtain ⟨hcne, hpar⟩ := (hT.mem_children_iff u c).mp hc
        have huc : T.str u <+: T.str c := by
          rw [← hpar, hT.str_parent c hcne]
          exact List.dropLast_prefix _
        exact huc.trans hcv
  · intro c₁ hc₁ c₂ hc₂ hne_c
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ : T.str c₁ <+: T.str v := (Finset.mem_filter.mp hv₁).2
    have h₂ : T.str c₂ <+: T.str v := (Finset.mem_filter.mp hv₂).2
    have hd₁ := hT.depth_child (List.mem_toFinset.mp hc₁)
    have hd₂ := hT.depth_child (List.mem_toFinset.mp hc₂)
    rw [hT.depth_eq] at hd₁ hd₂
    have hEq : T.str c₁ = T.str c₂ :=
      (prefix_of_prefix_length_le h₁ h₂ (by omega)).eq_of_length (by omega)
    exact hne_c (hT.str_inj hEq)
  · simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and]
    intro c hc hcu
    have hdc := hT.depth_child hc
    have hle := hcu.length_le
    rw [hT.depth_eq, hT.depth_eq] at hdc
    omega

private theorem foldl_update_some_apply {N : ℕ} (xs : List (Fin N)) (y : Fin N)
    (last : Fin N → Option (Fin N)) (x : Fin N) :
    (xs.foldl (fun acc z => Function.update acc z (some y)) last) x =
      if x ∈ xs then some y else last x := by
  induction xs generalizing last with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons, ih]
    by_cases hxz : x = z
    · subst hxz
      by_cases hmem : x ∈ zs <;> simp [hmem, Function.update]
    · simp [hxz, Function.update]

/-- Correctness of Stage 1 (`main.tex:218-227`): for any nonempty pattern `v` and any pattern `x`,
`markSingleLeafTable T L v x` stores `some u` iff `T.str u = ov(T.str x, T.str v) ≠ ε`, and
`none` iff `ov(T.str x, T.str v) = ε`. -/
theorem markSingleLeafTable_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {L : Fin T.numStates → List (Fin T.numStates)} (hL : SuffixListValid T L)
    {x v : Fin T.numStates} (hx : T.isPat x = true) (hv : T.isPat v = true)
    (hne : ∀ p ∈ P, p ≠ []) :
    match markSingleLeafTable T L v x with
    | none => longestOverlap (T.str x) (T.str v) = []
    | some u => u ≠ T.root ∧ T.str u = longestOverlap (T.str x) (T.str v) := by
  have hxP : T.str x ∈ P := (hT.isPat_iff x).mp hx
  have hvP : T.str v ∈ P := (hT.isPat_iff v).mp hv
  have hxne : T.str x ≠ [] := hne _ hxP
  have hvne : T.str v ≠ [] := hne _ hvP
  obtain ⟨hanc_mem, hanc_pw⟩ :=
    strictNonemptyAncestors_spec hT T.numStates v (hT.depth_lt_numStates v).le
  have hfold : ∀ (anc : List (Fin T.numStates)) (init : Fin T.numStates → Option (Fin T.numStates)),
      anc.Pairwise (fun a b => T.depth a < T.depth b) →
      (∀ u, init x = some u → ∀ a ∈ anc, T.depth u < T.depth a) →
      match (anc.foldl
        (fun last y => (L y).foldl (fun acc z => Function.update acc z (some y)) last) init) x with
      | none => init x = none ∧ ∀ y ∈ anc, x ∉ L y
      | some u =>
          (init x = some u ∧ ∀ y ∈ anc, x ∉ L y) ∨
          (u ∈ anc ∧ x ∈ L u ∧ ∀ y ∈ anc, x ∈ L y → T.depth y ≤ T.depth u) := by
    intro anc
    induction anc with
    | nil =>
      intro init _ _
      dsimp only [List.foldl_nil]
      cases init x with
      | none => exact ⟨rfl, fun _ hy => nomatch hy⟩
      | some u => exact Or.inl ⟨rfl, fun _ hy => nomatch hy⟩
    | cons a anc ih =>
      intro init hpw hlt
      rw [List.pairwise_cons] at hpw
      dsimp only [List.foldl_cons]
      set init₁ := (L a).foldl (fun acc z => Function.update acc z (some a)) init
      have hinit₁ : init₁ x = if x ∈ L a then some a else init x :=
        foldl_update_some_apply (L a) a init x
      have hlt₁ : ∀ u, init₁ x = some u → ∀ b ∈ anc, T.depth u < T.depth b := by
        intro u hu b hb
        rw [hinit₁] at hu
        split_ifs at hu with hxa
        · cases hu
          exact hpw.1 b hb
        · exact hlt u hu b (List.mem_cons_of_mem a hb)
      have hrec := ih init₁ hpw.2 hlt₁
      cases hres : (anc.foldl
          (fun last y => (L y).foldl (fun acc z => Function.update acc z (some y)) last)
          init₁) x with
      | none =>
        rw [hres] at hrec
        obtain ⟨h1, h2⟩ := hrec
        rw [hinit₁] at h1
        by_cases hxa : x ∈ L a
        · simp [hxa] at h1
        · simp only [hxa, ↓reduceIte] at h1
          exact ⟨h1, fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hxa) (h2 y)⟩
      | some u =>
        rw [hres] at hrec
        rcases hrec with ⟨h1, h2⟩ | ⟨hu_anc, hxu, hmax⟩
        · rw [hinit₁] at h1
          split_ifs at h1 with hxa
          · cases h1
            right
            refine ⟨List.mem_cons_self, hxa, fun y hy hxy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_refl _
            · exact absurd hxy (h2 y hy')
          · left
            exact ⟨h1, fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hxa) (h2 y)⟩
        · right
          refine ⟨List.mem_cons_of_mem a hu_anc, hxu, fun y hy hxy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact (hpw.1 u hu_anc).le
          · exact hmax y hy' hxy
  have hmain := hfold (strictNonemptyAncestors T T.numStates v) (fun _ => none) hanc_pw
    (fun _ h => nomatch h)
  dsimp only [markSingleLeafTable]
  cases hres : (strictNonemptyAncestors T T.numStates v).foldl
      (fun last y => (L y).foldl (fun acc z => Function.update acc z (some y)) last)
      (fun _ => none) x with
  | none =>
    rw [hres] at hmain
    have hno : ∀ y ∈ strictNonemptyAncestors T T.numStates v, x ∉ L y := hmain.2
    by_contra hne_ov
    have hov := isOverlap_longestOverlap hxne hvne
    have hnode : IsNode P (longestOverlap (T.str x) (T.str v)) :=
      Or.inr ⟨T.str v, hvP, hov.properPrefix.prefix⟩
    obtain ⟨u, hu⟩ := hT.str_surj _ hnode
    have hune : u ≠ T.root := hT.str_ne_nil_iff.mp (hu.symm ▸ hne_ov)
    have hu_anc : u ∈ strictNonemptyAncestors T T.numStates v :=
      (hanc_mem u).mpr ⟨hune, hu.symm ▸ hov.properPrefix⟩
    have hxu : x ∈ L u := (hL.mem_iff u x).mpr ⟨hx, hune, hu.symm ▸ hov.properSuffix⟩
    exact hno u hu_anc hxu
  | some u =>
    rw [hres] at hmain
    rcases hmain with ⟨hnone, _⟩ | ⟨hu_anc, hxu, hmax⟩
    · cases hnone
    · obtain ⟨hune, hupref⟩ := (hanc_mem u).mp hu_anc
      have husuf : IsProperSuffix (T.str u) (T.str x) := ((hL.mem_iff u x).mp hxu).2.2
      refine ⟨hune, (eq_longestOverlap_iff_ac hvP hxne hvne).mpr
        ⟨isOverlap_iff.mpr ⟨husuf, hupref⟩, ?_⟩⟩
      intro w hwnode huw hwov
      obtain ⟨w', hw'⟩ := hT.str_surj w hwnode
      have hw'ne : w' ≠ T.root := by
        intro h0
        have := huw.length_lt
        rw [← hw', h0, hT.str_root, List.length_nil] at this
        omega
      have hw'anc : w' ∈ strictNonemptyAncestors T T.numStates v :=
        (hanc_mem w').mpr ⟨hw'ne, hw' ▸ hwov.properPrefix⟩
      have hxw' : x ∈ L w' := (hL.mem_iff w' x).mpr ⟨hx, hw'ne, hw' ▸ hwov.properSuffix⟩
      have hle := hmax w' hw'anc hxw'
      have hlt := huw.length_lt
      rw [hT.depth_eq, hT.depth_eq, hw'] at hle
      omega

/-! ## Euler-tour DFS representation -/

/-- A single entry or exit event during a depth-first traversal of a trie. -/
inductive DFSEvent (N : ℕ) where
  /-- First visit to node `v` (preorder entry). -/
  | enter (v : Fin N)
  /-- Last visit to node `v` (postorder exit). -/
  | exit (v : Fin N)
  deriving DecidableEq

/-- Depth-first Euler tour of the subtree rooted at `u` with recursion budget `k`. -/
@[expose] def dfsTourFrom (T : ACTrieRep α) : ℕ → Fin T.numStates → List (DFSEvent T.numStates)
  | 0, _ => []
  | k + 1, u =>
    .enter u :: ((T.children u).flatMap (dfsTourFrom T k) ++ [.exit u])

omit [DecidableEq α] in
/-- Unfolding equation for `dfsTourFrom` at `k + 1`. -/
theorem dfsTourFrom_succ (T : ACTrieRep α) (k : ℕ) (u : Fin T.numStates) :
    dfsTourFrom T (k + 1) u =
      .enter u :: ((T.children u).flatMap (dfsTourFrom T k) ++ [.exit u]) := rfl

/-- Full depth-first Euler tour of `T` starting from `T.root`. -/
@[expose] def dfsTour (T : ACTrieRep α) : List (DFSEvent T.numStates) :=
  dfsTourFrom T T.numStates T.root

omit [DecidableEq α] in
/-- Unfolding equation for `dfsTour`. -/
theorem dfsTour_eq (T : ACTrieRep α) : dfsTour T = dfsTourFrom T T.numStates T.root := rfl

/-! ## Algorithm 1 contraction: computing `E₁` and `E₂` (`main.tex:189-194`) -/

/-- Follow prefix-tree parents upward until reaching the first marked ancestor (budget `k`). -/
def nearestMarkedParentAux (T : ACTrieRep α) (inH : Fin T.numStates → Bool) :
    ℕ → Fin T.numStates → Fin T.numStates
  | 0, _ => T.root
  | k + 1, u =>
    if u = T.root then T.root
    else
      let p := T.parent u
      if inH p then p else nearestMarkedParentAux T inH k p

/-- Nearest marked strict prefix-tree ancestor (`E₁` parent in the contracted graph). -/
def contractParent (T : ACTrieRep α) (inH : Fin T.numStates → Bool)
    (u : Fin T.numStates) : Fin T.numStates :=
  nearestMarkedParentAux T inH T.numStates u

/-- Follow failure links upward until reaching the first marked suffix-tree ancestor
(budget `k`). -/
def nearestMarkedFailAux (T : ACTrieRep α) (inH : Fin T.numStates → Bool) :
    ℕ → Fin T.numStates → Fin T.numStates
  | 0, _ => T.root
  | k + 1, u =>
    if u = T.root then T.root
    else
      let f := T.fail u
      if inH f then f else nearestMarkedFailAux T inH k f

/-- Nearest marked strict failure-tree ancestor (`E₂` suffix link in the contracted graph). -/
def contractFail (T : ACTrieRep α) (inH : Fin T.numStates → Bool)
    (u : Fin T.numStates) : Fin T.numStates :=
  nearestMarkedFailAux T inH T.numStates u

private theorem nearestMarkedParentAux_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {inH : Fin T.numStates → Bool} (hroot : inH T.root = true) :
    ∀ k u, T.depth u ≤ k → u ≠ T.root →
      inH (nearestMarkedParentAux T inH k u) = true ∧
      IsProperPrefix (T.str (nearestMarkedParentAux T inH k u)) (T.str u) ∧
      ∀ z, inH z = true → IsProperPrefix (T.str z) (T.str u) →
        (T.str z).length ≤ (T.str (nearestMarkedParentAux T inH k u)).length
  | 0, u, hk, hune => by
    have := hT.depth_pos hune
    omega
  | k + 1, u, hk, hune => by
    rw [nearestMarkedParentAux, ite_eq_right hune]
    dsimp only
    have hpar_str := hT.str_parent u hune
    have hpar_lt := hT.depth_parent_lt hune
    have hu_pos := hT.depth_pos hune
    have hpar_pref : IsProperPrefix (T.str (T.parent u)) (T.str u) := by
      rw [isProperPrefix_iff_length_lt, hpar_str]
      exact ⟨List.dropLast_prefix _,
        by rw [List.length_dropLast]; rw [hT.depth_eq] at hu_pos; omega⟩
    have hpar_len : (T.str (T.parent u)).length = (T.str u).length - 1 := by
      rw [hpar_str, List.length_dropLast]
    by_cases hp : inH (T.parent u) = true
    · rw [ite_eq_left hp]
      refine ⟨hp, hpar_pref, fun z _ hzu => ?_⟩
      have := hzu.length_lt
      omega
    · rw [ite_eq_right hp]
      have hpne : T.parent u ≠ T.root := fun h0 => hp (h0 ▸ hroot)
      obtain ⟨hx_inH, hx_pref, hx_max⟩ := nearestMarkedParentAux_spec hT hroot k (T.parent u)
        (by omega) hpne
      refine ⟨hx_inH, hx_pref.trans hpar_pref, fun z hz hzu => ?_⟩
      have hzle : (T.str z).length ≤ (T.str (T.parent u)).length := by
        have := hzu.length_lt; omega
      by_cases heq : (T.str z).length = (T.str (T.parent u)).length
      · have hzeq : z = T.parent u := hT.str_inj
          ((prefix_of_prefix_length_le hzu.prefix hpar_pref.prefix hzle).eq_of_length heq)
        exact absurd (hzeq ▸ hz) hp
      · exact hx_max z hz
          (isProperPrefix_of_prefix_length_lt hzu.prefix hpar_pref.prefix (by omega))

private theorem nearestMarkedFailAux_spec {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {inH : Fin T.numStates → Bool} (hroot : inH T.root = true) :
    ∀ k u, T.depth u ≤ k → u ≠ T.root →
      inH (nearestMarkedFailAux T inH k u) = true ∧
      IsProperSuffix (T.str (nearestMarkedFailAux T inH k u)) (T.str u) ∧
      ∀ z, inH z = true → IsProperSuffix (T.str z) (T.str u) →
        (T.str z).length ≤ (T.str (nearestMarkedFailAux T inH k u)).length
  | 0, u, hk, hune => by
    have := hT.depth_pos hune
    omega
  | k + 1, u, hk, hune => by
    rw [nearestMarkedFailAux, ite_eq_right hune]
    dsimp only
    have hfail_str := hT.str_fail u
    have hfail_lt := hT.depth_fail_lt hune
    have hune_str : T.str u ≠ [] := hT.str_ne_nil_iff.mpr hune
    obtain ⟨hfsuf, hflt, _, hfmax⟩ := (eq_failure_iff hune_str).mp rfl
    have hf_prop : IsProperSuffix (T.str (T.fail u)) (T.str u) :=
      isProperSuffix_iff_length_lt.mpr ⟨hfail_str ▸ hfsuf, hfail_str ▸ hflt⟩
    by_cases hf : inH (T.fail u) = true
    · rw [ite_eq_left hf]
      refine ⟨hf, hf_prop, fun z _ hzu => ?_⟩
      rw [hfail_str]
      exact hfmax (T.str z) hzu.suffix hzu.length_lt (hT.str_isNode z)
    · rw [ite_eq_right hf]
      have hfne : T.fail u ≠ T.root := fun h0 => hf (h0 ▸ hroot)
      obtain ⟨hy_inH, hy_suf, hy_max⟩ := nearestMarkedFailAux_spec hT hroot k (T.fail u)
        (by omega) hfne
      refine ⟨hy_inH, hy_suf.trans hf_prop, fun z hz hzu => ?_⟩
      have hzle : (T.str z).length ≤ (T.str (T.fail u)).length := by
        rw [hfail_str]
        exact hfmax (T.str z) hzu.suffix hzu.length_lt (hT.str_isNode z)
      by_cases heq : (T.str z).length = (T.str (T.fail u)).length
      · have hzeq : z = T.fail u := hT.str_inj
          ((List.suffix_of_suffix_length_le hzu.suffix hf_prop.suffix hzle).eq_of_length heq)
        exact absurd (hzeq ▸ hz) hf
      · exact hy_max z hz
          (isProperSuffix_of_suffix_length_lt hzu.suffix hf_prop.suffix (by omega))

/-- Tree-edge contraction correctness (`main.tex:189-194`): when `inH` marks a vertex set `V`
with `[] ∈ V ⊆ V(𝒜)`, `contractParent` produces the exact tree edges `E₁` of `V`. -/
theorem isTreeEdge_iff_contractParent {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {V : Set (List α)} {inH : Fin T.numStates → Bool}
    (hVsub : V ⊆ acVertices P) (hroot : inH T.root = true)
    (hinH : ∀ u, inH u = true ↔ T.str u ∈ V) (x y : List α) :
    IsTreeEdge V x y ↔
      ∃ v : Fin T.numStates, v ≠ T.root ∧ inH v = true ∧
        T.str v = y ∧ T.str (contractParent T inH v) = x := by
  rw [isTreeEdge_iff]
  constructor
  · rintro ⟨hxV, hyV, hxy, hmax⟩
    obtain ⟨v, hvstr⟩ := hT.str_surj y ((mem_acVertices_iff.mp) (hVsub hyV))
    have hvne : v ≠ T.root := by
      intro h0
      have := hxy.length_lt
      rw [← hvstr, h0, hT.str_root, List.length_nil] at this
      omega
    have hvinH : inH v = true := (hinH v).mpr (hvstr.symm ▸ hyV)
    obtain ⟨hpinH, hppref, hpmax⟩ :=
      nearestMarkedParentAux_spec hT hroot T.numStates v (hT.depth_lt_numStates v).le hvne
    obtain ⟨u, hustr⟩ := hT.str_surj x ((mem_acVertices_iff.mp) (hVsub hxV))
    have huinH : inH u = true := (hinH u).mpr (hustr.symm ▸ hxV)
    have h1 := hpmax u huinH (by rw [hustr, hvstr]; exact hxy)
    have h2 := hmax (T.str (contractParent T inH v)) ((hinH _).mp hpinH)
      (by rw [← hvstr]; exact hppref)
    have hEq : T.str (contractParent T inH v) = x := by
      have h2' :
          (T.str (nearestMarkedParentAux T inH T.numStates v)).length ≤ (T.str u).length := by
        rw [hustr]; exact h2
      rw [← hustr]
      exact (prefix_of_prefix_length_le hppref.prefix (by rw [hustr, hvstr]; exact hxy.prefix)
        h2').eq_of_length (by omega)
    exact ⟨v, hvne, hvinH, hvstr, hEq⟩
  · rintro ⟨v, hvne, hvinH, rfl, rfl⟩
    obtain ⟨hpinH, hppref, hpmax⟩ :=
      nearestMarkedParentAux_spec hT hroot T.numStates v (hT.depth_lt_numStates v).le hvne
    refine ⟨(hinH _).mp hpinH, (hinH v).mp hvinH, hppref, fun z hzV hzv => ?_⟩
    obtain ⟨u, hustr⟩ := hT.str_surj z ((mem_acVertices_iff.mp) (hVsub hzV))
    rw [← hustr]
    exact hpmax u ((hinH u).mpr (hustr.symm ▸ hzV)) (hustr.symm ▸ hzv)

/-- Suffix-link contraction correctness (`main.tex:107, 189-194`): when `inH` marks a vertex set
`V` with `[] ∈ V ⊆ V(𝒜)`, `contractFail` produces the exact suffix links `E₂` of `V`. -/
theorem isSuffixLink_iff_contractFail {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    {V : Set (List α)} {inH : Fin T.numStates → Bool}
    (hVsub : V ⊆ acVertices P) (hroot : inH T.root = true)
    (hinH : ∀ u, inH u = true ↔ T.str u ∈ V) (x y : List α) :
    IsSuffixLink V x y ↔
      ∃ u : Fin T.numStates, u ≠ T.root ∧ inH u = true ∧
        T.str u = x ∧ T.str (contractFail T inH u) = y := by
  rw [isSuffixLink_iff]
  constructor
  · rintro ⟨hxV, hyV, hyx, hmax⟩
    obtain ⟨u, hustr⟩ := hT.str_surj x ((mem_acVertices_iff.mp) (hVsub hxV))
    have hune : u ≠ T.root := by
      intro h0
      have := hyx.length_lt
      rw [← hustr, h0, hT.str_root, List.length_nil] at this
      omega
    have huinH : inH u = true := (hinH u).mpr (hustr.symm ▸ hxV)
    obtain ⟨hfinH, hfsuf, hfmax⟩ :=
      nearestMarkedFailAux_spec hT hroot T.numStates u (hT.depth_lt_numStates u).le hune
    obtain ⟨v, hvstr⟩ := hT.str_surj y ((mem_acVertices_iff.mp) (hVsub hyV))
    have hvinH : inH v = true := (hinH v).mpr (hvstr.symm ▸ hyV)
    have h1 := hfmax v hvinH (by rw [hvstr, hustr]; exact hyx)
    have h2 := hmax (T.str (contractFail T inH u)) ((hinH _).mp hfinH)
      (by rw [← hustr]; exact hfsuf)
    have hEq : T.str (contractFail T inH u) = y := by
      have h2' : (T.str (nearestMarkedFailAux T inH T.numStates u)).length ≤ (T.str v).length := by
        rw [hvstr]; exact h2
      rw [← hvstr]
      exact (List.suffix_of_suffix_length_le hfsuf.suffix (by rw [hvstr, hustr]; exact hyx.suffix)
        h2').eq_of_length (by omega)
    exact ⟨u, hune, huinH, hustr, hEq⟩
  · rintro ⟨u, hune, huinH, rfl, rfl⟩
    obtain ⟨hfinH, hfsuf, hfmax⟩ :=
      nearestMarkedFailAux_spec hT hroot T.numStates u (hT.depth_lt_numStates u).le hune
    refine ⟨(hinH u).mp huinH, (hinH _).mp hfinH, hfsuf, fun z hzV hzu => ?_⟩
    obtain ⟨v, hvstr⟩ := hT.str_surj z ((mem_acVertices_iff.mp) (hVsub hzV))
    rw [← hvstr]
    exact hfmax v ((hinH v).mpr (hvstr.symm ▸ hzV)) (hvstr.symm ▸ hzu)

private theorem nearestMarkedParentAux_eq_of_ge {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) (inH : Fin T.numStates → Bool) :
    ∀ k₁ k₂ u, T.depth u ≤ k₁ → T.depth u ≤ k₂ →
      nearestMarkedParentAux T inH k₁ u = nearestMarkedParentAux T inH k₂ u
  | 0, k₂, u, h₁, _ => by
    have hu : u = T.root := by
      by_contra hne
      have := hT.depth_pos hne
      omega
    subst hu
    cases k₂ with
    | zero => rfl
    | succ k₂ => simp [nearestMarkedParentAux]
  | k₁ + 1, 0, u, _, h₂ => by
    have hu : u = T.root := by
      by_contra hne
      have := hT.depth_pos hne
      omega
    subst hu
    simp [nearestMarkedParentAux]
  | k₁ + 1, k₂ + 1, u, h₁, h₂ => by
    by_cases hu : u = T.root
    · simp [nearestMarkedParentAux, hu]
    · simp only [nearestMarkedParentAux, hu, ↓reduceIte]
      split_ifs
      · rfl
      · have hdp : T.depth (T.parent u) < T.depth u := by
          rw [hT.depth_eq, hT.depth_eq, hT.str_parent u hu, List.length_dropLast]
          have := hT.depth_pos hu
          rw [hT.depth_eq] at this
          omega
        exact nearestMarkedParentAux_eq_of_ge hT inH k₁ k₂ (T.parent u) (by omega) (by omega)

private theorem nearestMarkedFailAux_eq_of_ge {P : List (List α)} {T : ACTrieRep α}
    (hT : T.Valid P) (inH : Fin T.numStates → Bool) :
    ∀ k₁ k₂ u, T.depth u ≤ k₁ → T.depth u ≤ k₂ →
      nearestMarkedFailAux T inH k₁ u = nearestMarkedFailAux T inH k₂ u
  | 0, k₂, u, h₁, _ => by
    have hu : u = T.root := by
      by_contra hne
      have := hT.depth_pos hne
      omega
    subst hu
    cases k₂ with
    | zero => rfl
    | succ k₂ => simp [nearestMarkedFailAux]
  | k₁ + 1, 0, u, _, h₂ => by
    have hu : u = T.root := by
      by_contra hne
      have := hT.depth_pos hne
      omega
    subst hu
    simp [nearestMarkedFailAux]
  | k₁ + 1, k₂ + 1, u, h₁, h₂ => by
    by_cases hu : u = T.root
    · simp [nearestMarkedFailAux, hu]
    · simp only [nearestMarkedFailAux, hu, ↓reduceIte]
      split_ifs
      · rfl
      · have hdf := hT.depth_fail_lt hu
        exact nearestMarkedFailAux_eq_of_ge hT inH k₁ k₂ (T.fail u) (by omega) (by omega)

omit [DecidableEq α] in
/-- `contractParent` fixes the root. -/
theorem contractParent_root (T : ACTrieRep α) (inH : Fin T.numStates → Bool) :
    contractParent T inH T.root = T.root := by
  have h : ∀ k, nearestMarkedParentAux T inH k T.root = T.root := fun k => by
    cases k <;> simp [nearestMarkedParentAux]
  exact h T.numStates

/-- Recurrence equation for `contractParent` at any non-root node. -/
theorem contractParent_of_ne_root {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (inH : Fin T.numStates → Bool) {u : Fin T.numStates} (hu : u ≠ T.root) :
    contractParent T inH u =
      if inH (T.parent u) then T.parent u else contractParent T inH (T.parent u) := by
  unfold contractParent
  have hpos := T.numStates_pos
  have hd := hT.depth_lt_numStates u
  have hdp : T.depth (T.parent u) < T.depth u := by
    rw [hT.depth_eq, hT.depth_eq, hT.str_parent u hu, List.length_dropLast]
    have := hT.depth_pos hu
    rw [hT.depth_eq] at this
    omega
  have hbudg : nearestMarkedParentAux T inH T.numStates u =
      nearestMarkedParentAux T inH (T.numStates - 1 + 1) u := by
    congr 1; omega
  rw [hbudg]
  simp only [nearestMarkedParentAux, hu, ↓reduceIte]
  split_ifs
  · rfl
  · exact nearestMarkedParentAux_eq_of_ge hT inH (T.numStates - 1) T.numStates
      (T.parent u) (by omega) (by omega)

omit [DecidableEq α] in
/-- `contractFail` fixes the root. -/
theorem contractFail_root (T : ACTrieRep α) (inH : Fin T.numStates → Bool) :
    contractFail T inH T.root = T.root := by
  have h : ∀ k, nearestMarkedFailAux T inH k T.root = T.root := fun k => by
    cases k <;> simp [nearestMarkedFailAux]
  exact h T.numStates

/-- Recurrence equation for `contractFail` at any non-root node. -/
theorem contractFail_of_ne_root {P : List (List α)} {T : ACTrieRep α} (hT : T.Valid P)
    (inH : Fin T.numStates → Bool) {u : Fin T.numStates} (hu : u ≠ T.root) :
    contractFail T inH u =
      if inH (T.fail u) then T.fail u else contractFail T inH (T.fail u) := by
  unfold contractFail
  have hpos := T.numStates_pos
  have hd := hT.depth_lt_numStates u
  have hdf := hT.depth_fail_lt hu
  have hbudg : nearestMarkedFailAux T inH T.numStates u =
      nearestMarkedFailAux T inH (T.numStates - 1 + 1) u := by
    congr 1; omega
  rw [hbudg]
  simp only [nearestMarkedFailAux, hu, ↓reduceIte]
  split_ifs
  · rfl
  · exact nearestMarkedFailAux_eq_of_ge hT inH (T.numStates - 1) T.numStates
      (T.fail u) (by omega) (by omega)

end ValidTrieProps

end Papers.arxiv_2102_02873
