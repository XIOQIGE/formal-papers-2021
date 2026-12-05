module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangsoo Park, Sung Gwan Park, Bastien
   Cazaux, Kunsoo Park, Eric Rivals, "A Linear Time Algorithm for Constructing Hierarchical
   Overlap Graphs", arXiv:2102.12824v1, https://arxiv.org/abs/2102.12824v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop

/-!
# Hierarchical Overlap Graphs: Core Definitions

Core stringology definitions and graph constructions for `arXiv:2102.12824`, Section 2
("Preliminaries"):

* Proper prefixes, proper suffixes, overlaps, and longest overlaps between strings over an
  arbitrary alphabet `α` with decidable equality.
* The sets `Ov(P)` (`ovSet`) of longest pairwise overlaps and `Ov⁺(P)` (`ovPlusSet`) of all
  pairwise overlaps, together with the total length `‖P‖` (`totalLen`).
* **Definition 1** (`main.tex:127-130`): the *Hierarchical Overlap Graph* `HOG(P)` (`hog`), with
  vertex set `V = P ∪ Ov(P) ∪ {ε}`, tree edges `E₁` (longest proper prefix in `V`), and failure
  links `E₂` (longest proper suffix in `V`), realized via Mathlib's `Digraph`.
* **Definition 2** (`main.tex:132-135`): the *Extended Hierarchical Overlap Graph* `EHOG(P)`
  (`ehog`), with vertex set `V⁺ = P ∪ Ov⁺(P) ∪ {ε}` and edges `E₁⁺ ∪ E₂⁺`.
* Section 3 standing assumptions `IsPrefixFree` and `IsSubstringFree` (`main.tex:148`).

## Main definitions

* `Papers.«arxiv-2102.12824».IsProperPrefix`, `IsProperSuffix`, `IsOverlap`, `IsLongestOverlap`
* `Papers.«arxiv-2102.12824».totalLen`, `IsPrefixFree`, `IsSubstringFree`
* `Papers.«arxiv-2102.12824».ovSet`, `ovPlusSet`, `hogVertices`, `ehogVertices`
* `Papers.«arxiv-2102.12824».HierarchicalOverlapGraph`, `hog`, `ehog`

## Main results

* `Papers.«arxiv-2102.12824».mem_ovSet_iff`, `mem_ovPlusSet_iff`, `mem_hogVertices_iff`,
  `mem_ehogVertices_iff`
* `Papers.«arxiv-2102.12824».hogVertices_subset_ehogVertices`,
  `Papers.«arxiv-2102.12824».isNode_of_mem_ehogVertices`,
  `Papers.«arxiv-2102.12824».isNode_of_mem_hogVertices`
* `Papers.«arxiv-2102.12824».existsUnique_longestProperPrefixIn`,
  `Papers.«arxiv-2102.12824».existsUnique_longestProperSuffixIn`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.Algorithms.Lean.AhoCorasick

variable {α : Type*}

/-! ## Section 2.1: Basic notation -/

/-- `u` is a proper prefix of `v`: `u` is a prefix of `v` and `u ≠ v`. -/
@[expose] def IsProperPrefix (u v : List α) : Prop :=
  u <+: v ∧ u ≠ v

/-- `u` is a proper suffix of `v`: `u` is a suffix of `v` and `u ≠ v`. -/
@[expose] def IsProperSuffix (u v : List α) : Prop :=
  u <:+ v ∧ u ≠ v

/-- An overlap from `s` to `t` is a string that is both a proper suffix of `s` and a proper
prefix of `t` (`main.tex:121`). -/
@[expose] def IsOverlap (s t w : List α) : Prop :=
  IsProperSuffix w s ∧ IsProperPrefix w t

/-- `w` is the longest overlap from `s` to `t` if `w` is an overlap from `s` to `t` and every
overlap `w'` from `s` to `t` satisfies `w'.length ≤ w.length`. -/
@[expose] def IsLongestOverlap (s t w : List α) : Prop :=
  IsOverlap s t w ∧ ∀ w', IsOverlap s t w' → w'.length ≤ w.length

/-- Total length `‖P‖ = ∑_{s ∈ P} |s|` of a list of strings `P` (`main.tex:121`). -/
@[expose] def totalLen (P : List (List α)) : ℕ :=
  (P.map List.length).sum

/-- `P` is prefix-free if no string in `P` is a proper prefix of another string in `P`. -/
@[expose] def IsPrefixFree (P : List (List α)) : Prop :=
  ∀ s ∈ P, ∀ t ∈ P, ¬ IsProperPrefix s t

/-- Section 3 standing assumption (`main.tex:148`): there are no two different strings
`s_i, s_j ∈ P` such that `s_i` is a substring (`<:+:`) of `s_j`. -/
@[expose] def IsSubstringFree (P : List (List α)) : Prop :=
  ∀ s ∈ P, ∀ t ∈ P, s ≠ t → ¬ (s <:+: t)

instance [DecidableEq α] (u v : List α) : Decidable (IsProperPrefix u v) :=
  inferInstanceAs (Decidable (u <+: v ∧ u ≠ v))

instance [DecidableEq α] (u v : List α) : Decidable (IsProperSuffix u v) :=
  inferInstanceAs (Decidable (u <:+ v ∧ u ≠ v))

instance [DecidableEq α] (s t w : List α) : Decidable (IsOverlap s t w) :=
  inferInstanceAs (Decidable (IsProperSuffix w s ∧ IsProperPrefix w t))

/-- Every substring-free collection of strings is prefix-free. -/
theorem IsSubstringFree.isPrefixFree {P : List (List α)} (h : IsSubstringFree P) :
    IsPrefixFree P := by
  intro s hs t ht ⟨hpref, hne⟩
  exact h s hs t ht hne hpref.isInfix

/-- Proper prefix implies strict length inequality. -/
theorem IsProperPrefix.length_lt {u v : List α} (h : IsProperPrefix u v) :
    u.length < v.length := by
  have hle := h.1.length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact absurd (h.1.eq_of_length heq) h.2

/-- Proper suffix implies strict length inequality. -/
theorem IsProperSuffix.length_lt {u v : List α} (h : IsProperSuffix u v) :
    u.length < v.length := by
  have hle := h.1.length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact absurd (h.1.eq_of_length heq) h.2

/-- Proper prefix characterization via prefix and strict length inequality. -/
theorem isProperPrefix_iff_length_lt {u v : List α} :
    IsProperPrefix u v ↔ u <+: v ∧ u.length < v.length :=
  ⟨fun h => ⟨h.1, h.length_lt⟩, fun ⟨hp, hlt⟩ => ⟨hp, fun h => by subst h; omega⟩⟩

/-- Proper suffix characterization via suffix and strict length inequality. -/
theorem isProperSuffix_iff_length_lt {u v : List α} :
    IsProperSuffix u v ↔ u <:+ v ∧ u.length < v.length :=
  ⟨fun h => ⟨h.1, h.length_lt⟩, fun ⟨hs, hlt⟩ => ⟨hs, fun h => by subst h; omega⟩⟩

/-- Transitivity: a prefix of a proper prefix is a proper prefix. -/
theorem IsProperPrefix.of_prefix {u v w : List α} (huv : u <+: v) (hvw : IsProperPrefix v w) :
    IsProperPrefix u w :=
  isProperPrefix_iff_length_lt.mpr
    ⟨huv.trans hvw.1, Nat.lt_of_le_of_lt huv.length_le hvw.length_lt⟩

/-- Transitivity: a proper prefix of a prefix is a proper prefix. -/
theorem IsProperPrefix.trans_prefix {u v w : List α} (huv : IsProperPrefix u v) (hvw : v <+: w) :
    IsProperPrefix u w :=
  isProperPrefix_iff_length_lt.mpr
    ⟨huv.1.trans hvw, Nat.lt_of_lt_of_le huv.length_lt hvw.length_le⟩

/-- Transitivity: a proper suffix of a suffix is a proper suffix. -/
theorem IsProperSuffix.trans_suffix {u v w : List α} (huv : IsProperSuffix u v) (hvw : v <:+ w) :
    IsProperSuffix u w :=
  isProperSuffix_iff_length_lt.mpr
    ⟨huv.1.trans hvw, Nat.lt_of_lt_of_le huv.length_lt hvw.length_le⟩

/-- Two prefixes of the same string with `u.length ≤ v.length` satisfy `u <+: v`. -/
theorem prefix_of_prefix_length_le {u v w : List α} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length ≤ v.length) : u <+: v := by
  have hu' : u = w.take u.length := List.prefix_iff_eq_take.mp hu
  have hv' : v = w.take v.length := List.prefix_iff_eq_take.mp hv
  rw [hu', hv']
  have hmin : min u.length v.length = u.length := Nat.min_eq_left hlen
  rw [← hmin, ← List.take_take]
  exact List.take_prefix u.length (w.take v.length)

/-- No string is a proper prefix of `[]`. -/
@[simp]
theorem not_isProperPrefix_nil (u : List α) : ¬ IsProperPrefix u [] := by
  intro h
  have := h.length_lt
  simp at this

/-- No string is a proper suffix of `[]`. -/
@[simp]
theorem not_isProperSuffix_nil (u : List α) : ¬ IsProperSuffix u [] := by
  intro h
  have := h.length_lt
  simp at this

/-- `[]` is a proper prefix of every nonempty string. -/
theorem nil_isProperPrefix {v : List α} (hv : v ≠ []) : IsProperPrefix [] v :=
  ⟨List.nil_prefix, hv.symm⟩

/-- `[]` is a proper suffix of every nonempty string. -/
theorem nil_isProperSuffix {v : List α} (hv : v ≠ []) : IsProperSuffix [] v :=
  ⟨List.nil_suffix, hv.symm⟩

/-- Two longest overlaps between the same pair of strings are equal. -/
theorem IsLongestOverlap.unique {s t w₁ w₂ : List α}
    (h₁ : IsLongestOverlap s t w₁) (h₂ : IsLongestOverlap s t w₂) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length :=
    Nat.le_antisymm (h₂.2 w₁ h₁.1) (h₁.2 w₂ h₂.1)
  exact (prefix_of_prefix_length_le h₁.1.2.1 h₂.1.2.1 hlen.le).eq_of_length hlen

/-- If `w` is an overlap from `s` to `t`, then `w = t.take w.length` with `w.length < t.length`. -/
theorem IsOverlap.eq_take {s t w : List α} (h : IsOverlap s t w) :
    w = t.take w.length ∧ w.length < t.length :=
  ⟨List.prefix_iff_eq_take.mp h.2.1, h.2.length_lt⟩

/-- `totalLen` on empty list is `0`. -/
@[simp]
theorem totalLen_nil : totalLen ([] : List (List α)) = 0 := rfl

/-- `totalLen` on `s :: P`. -/
@[simp]
theorem totalLen_cons (s : List α) (P : List (List α)) :
    totalLen (s :: P) = s.length + totalLen P := rfl

/-! ## Section 2.2: Overlap sets, HOG, and EHOG -/

section OverlapSets

variable [DecidableEq α]

/-- All proper prefixes of a string `t`, as a `Finset`. -/
def properPrefixes (t : List α) : Finset (List α) :=
  (Finset.range t.length).image t.take

/-- Membership in `properPrefixes t` characterizes proper prefixes of `t`. -/
theorem mem_properPrefixes_iff {t w : List α} :
    w ∈ properPrefixes t ↔ IsProperPrefix w t := by
  simp only [properPrefixes, Finset.mem_image, Finset.mem_range, isProperPrefix_iff_length_lt]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨List.take_prefix k t, by rw [List.length_take_of_le hk.le]; exact hk⟩
  · rintro ⟨hpref, hlt⟩
    exact ⟨w.length, hlt, (List.prefix_iff_eq_take.mp hpref).symm⟩

/-- Decidable `IsLongestOverlap` via checking all proper prefixes of `t`. -/
instance decidableIsLongestOverlap (s t w : List α) : Decidable (IsLongestOverlap s t w) :=
  decidable_of_iff
    (IsOverlap s t w ∧ ∀ w' ∈ properPrefixes t, IsProperSuffix w' s → w'.length ≤ w.length)
    (by
      refine and_congr_right fun _ =>
        ⟨fun h w' hw' => h w' (mem_properPrefixes_iff.mpr hw'.2) hw'.1,
         fun h w' hw' hsuf => h w' ⟨hsuf, mem_properPrefixes_iff.mp hw'⟩⟩)

/-- All overlaps from `s` to `t`, as a `Finset`. -/
def overlapsBetween (s t : List α) : Finset (List α) :=
  (properPrefixes t).filter (fun w => IsProperSuffix w s)

/-- Membership in `overlapsBetween s t` characterizes `IsOverlap s t w`. -/
theorem mem_overlapsBetween_iff {s t w : List α} :
    w ∈ overlapsBetween s t ↔ IsOverlap s t w := by
  simp only [overlapsBetween, Finset.mem_filter, mem_properPrefixes_iff, IsOverlap, and_comm]

omit [DecidableEq α] in
/-- For nonempty `s` and `t`, a longest overlap from `s` to `t` always exists and is unique. -/
theorem existsUnique_isLongestOverlap {s t : List α} (hs : s ≠ []) (ht : t ≠ []) :
    ∃! w, IsLongestOverlap s t w := by
  classical
  have hne : (overlapsBetween s t).Nonempty :=
    ⟨[], mem_overlapsBetween_iff.mpr ⟨nil_isProperSuffix hs, nil_isProperPrefix ht⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (overlapsBetween s t) List.length hne
  refine ⟨w, ⟨mem_overlapsBetween_iff.mp hw, fun w' hw' =>
    hmax w' (mem_overlapsBetween_iff.mpr hw')⟩, fun w' hw' => hw'.unique
      ⟨mem_overlapsBetween_iff.mp hw, fun x hx => hmax x (mem_overlapsBetween_iff.mpr hx)⟩⟩

/-- All trie nodes (all prefixes of strings in `P`, plus `[]`), as a `Finset`. -/
def trieNodes (P : List (List α)) : Finset (List α) :=
  insert [] (P.toFinset.biUnion fun s => (Finset.range (s.length + 1)).image s.take)

/-- Membership in `trieNodes P` characterizes `Cslib.Algorithms.Lean.AhoCorasick.IsNode P`. -/
theorem mem_trieNodes_iff {P : List (List α)} {u : List α} :
    u ∈ trieNodes P ↔ IsNode P u := by
  simp only [trieNodes, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    Finset.mem_image, Finset.mem_range, IsNode]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨s, hs, k, _, rfl⟩
    exact ⟨s, hs, List.take_prefix k s⟩
  · rintro ⟨s, hs, hpref⟩
    exact ⟨s, hs, u.length, Nat.lt_succ_of_le hpref.length_le,
      (List.prefix_iff_eq_take.mp hpref).symm⟩

/-- `Ov(P)`: the set of longest overlaps from `s_i` to `s_j` for `s_i, s_j ∈ P`
(`main.tex:129`, Definition 1). -/
def ovSet (P : List (List α)) : Finset (List α) :=
  (trieNodes P).filter fun w => ∃ s ∈ P, ∃ t ∈ P, IsLongestOverlap s t w

/-- `Ov⁺(P)`: the set of all overlaps from `s_i` to `s_j` for `s_i, s_j ∈ P`
(`main.tex:134`, Definition 2). -/
def ovPlusSet (P : List (List α)) : Finset (List α) :=
  (trieNodes P).filter fun w => ∃ s ∈ P, ∃ t ∈ P, IsOverlap s t w

/-- Membership in `ovSet P` characterizes longest overlaps between pairs of strings in `P`. -/
theorem mem_ovSet_iff {P : List (List α)} {w : List α} :
    w ∈ ovSet P ↔ ∃ s ∈ P, ∃ t ∈ P, IsLongestOverlap s t w := by
  simp only [ovSet, Finset.mem_filter, mem_trieNodes_iff, and_iff_right_iff_imp]
  rintro ⟨s, _, t, ht, hlo⟩
  exact Or.inr ⟨t, ht, hlo.1.2.1⟩

/-- Membership in `ovPlusSet P` characterizes overlaps between pairs of strings in `P`. -/
theorem mem_ovPlusSet_iff {P : List (List α)} {w : List α} :
    w ∈ ovPlusSet P ↔ ∃ s ∈ P, ∃ t ∈ P, IsOverlap s t w := by
  simp only [ovPlusSet, Finset.mem_filter, mem_trieNodes_iff, and_iff_right_iff_imp]
  rintro ⟨s, _, t, ht, ho⟩
  exact Or.inr ⟨t, ht, ho.2.1⟩

/-- Every longest overlap is an overlap: `Ov(P) ⊆ Ov⁺(P)`. -/
theorem ovSet_subset_ovPlusSet (P : List (List α)) : ovSet P ⊆ ovPlusSet P := by
  intro w hw
  obtain ⟨s, hs, t, ht, hlo⟩ := mem_ovSet_iff.mp hw
  exact mem_ovPlusSet_iff.mpr ⟨s, hs, t, ht, hlo.1⟩

/-- Vertex set `V = P ∪ Ov(P) ∪ {ε}` of `HOG(P)` (`main.tex:129`, Definition 1). -/
def hogVertices (P : List (List α)) : Finset (List α) :=
  insert [] (P.toFinset ∪ ovSet P)

/-- Vertex set `V⁺ = P ∪ Ov⁺(P) ∪ {ε}` of `EHOG(P)` (`main.tex:134`, Definition 2). -/
def ehogVertices (P : List (List α)) : Finset (List α) :=
  insert [] (P.toFinset ∪ ovPlusSet P)

/-- Membership in `hogVertices P`. -/
theorem mem_hogVertices_iff {P : List (List α)} {u : List α} :
    u ∈ hogVertices P ↔ u = [] ∨ u ∈ P ∨ u ∈ ovSet P := by
  simp only [hogVertices, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]

/-- Membership in `ehogVertices P`. -/
theorem mem_ehogVertices_iff {P : List (List α)} {u : List α} :
    u ∈ ehogVertices P ↔ u = [] ∨ u ∈ P ∨ u ∈ ovPlusSet P := by
  simp only [ehogVertices, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]

/-- `[] ∈ hogVertices P`. -/
@[simp]
theorem nil_mem_hogVertices (P : List (List α)) : [] ∈ hogVertices P :=
  mem_hogVertices_iff.mpr (Or.inl rfl)

/-- Every input string belongs to `hogVertices P`. -/
theorem mem_hogVertices_of_mem {P : List (List α)} {s : List α} (hs : s ∈ P) :
    s ∈ hogVertices P :=
  mem_hogVertices_iff.mpr (Or.inr (Or.inl hs))

/-- `[] ∈ ehogVertices P`. -/
@[simp]
theorem nil_mem_ehogVertices (P : List (List α)) : [] ∈ ehogVertices P :=
  mem_ehogVertices_iff.mpr (Or.inl rfl)

/-- `HOG(P)` vertices are a subset of `EHOG(P)` vertices (`main.tex:137`). -/
theorem hogVertices_subset_ehogVertices (P : List (List α)) :
    hogVertices P ⊆ ehogVertices P := by
  intro u hu
  rcases mem_hogVertices_iff.mp hu with rfl | hP | hov
  · exact nil_mem_ehogVertices P
  · exact mem_ehogVertices_iff.mpr (Or.inr (Or.inl hP))
  · exact mem_ehogVertices_iff.mpr (Or.inr (Or.inr (ovSet_subset_ovPlusSet P hov)))

/-- Every vertex of `EHOG(P)` is an Aho–Corasick trie node (`main.tex:137`). -/
theorem isNode_of_mem_ehogVertices {P : List (List α)} {u : List α} (hu : u ∈ ehogVertices P) :
    IsNode P u := by
  rcases mem_ehogVertices_iff.mp hu with rfl | hP | hov
  · exact isNode_nil P
  · exact isNode_of_mem hP
  · obtain ⟨_, _, t, ht, ho⟩ := mem_ovPlusSet_iff.mp hov
    exact Or.inr ⟨t, ht, ho.2.1⟩

/-- Every vertex of `HOG(P)` is an Aho–Corasick trie node. -/
theorem isNode_of_mem_hogVertices {P : List (List α)} {u : List α} (hu : u ∈ hogVertices P) :
    IsNode P u :=
  isNode_of_mem_ehogVertices (hogVertices_subset_ehogVertices P hu)

/-- `x` is the longest proper prefix of `y` in vertex set `V` (`main.tex:129, 134, 141`). -/
@[expose] def IsLongestProperPrefixIn (V : Finset (List α)) (x y : List α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ IsProperPrefix x y ∧
    ∀ z ∈ V, IsProperPrefix z y → z.length ≤ x.length

/-- `y` is the longest proper suffix of `x` in vertex set `V` (`main.tex:129, 134, 141`). -/
@[expose] def IsLongestProperSuffixIn (V : Finset (List α)) (x y : List α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ IsProperSuffix y x ∧
    ∀ z ∈ V, IsProperSuffix z x → z.length ≤ y.length

instance (V : Finset (List α)) (x y : List α) : Decidable (IsLongestProperPrefixIn V x y) :=
  inferInstanceAs (Decidable (x ∈ V ∧ y ∈ V ∧ IsProperPrefix x y ∧
    ∀ z ∈ V, IsProperPrefix z y → z.length ≤ x.length))

instance (V : Finset (List α)) (x y : List α) : Decidable (IsLongestProperSuffixIn V x y) :=
  inferInstanceAs (Decidable (x ∈ V ∧ y ∈ V ∧ IsProperSuffix y x ∧
    ∀ z ∈ V, IsProperSuffix z x → z.length ≤ y.length))

omit [DecidableEq α] in
/-- If `[] ∈ V`, every nonempty vertex `y ∈ V` has a unique longest proper prefix in `V`. -/
theorem existsUnique_longestProperPrefixIn {V : Finset (List α)} (h0 : [] ∈ V)
    {y : List α} (hy : y ∈ V) (hne : y ≠ []) :
    ∃! x, IsLongestProperPrefixIn V x y := by
  classical
  let S := V.filter (fun z => IsProperPrefix z y)
  have hSne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨h0, nil_isProperPrefix hne⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S List.length hSne
  obtain ⟨hxV, hxpref⟩ := Finset.mem_filter.mp hx
  refine ⟨x, ⟨hxV, hy, hxpref, fun z hzV hzpref =>
    hmax z (Finset.mem_filter.mpr ⟨hzV, hzpref⟩)⟩, ?_⟩
  intro x' ⟨hx'V, _, hx'pref, hx'max⟩
  have hlen : x'.length = x.length :=
    Nat.le_antisymm (hmax x' (Finset.mem_filter.mpr ⟨hx'V, hx'pref⟩)) (hx'max x hxV hxpref)
  exact (prefix_of_prefix_length_le hx'pref.1 hxpref.1 hlen.le).eq_of_length hlen

omit [DecidableEq α] in
/-- If `[] ∈ V`, every nonempty vertex `x ∈ V` has a unique longest proper suffix in `V`. -/
theorem existsUnique_longestProperSuffixIn {V : Finset (List α)} (h0 : [] ∈ V)
    {x : List α} (hx : x ∈ V) (hne : x ≠ []) :
    ∃! y, IsLongestProperSuffixIn V x y := by
  classical
  let S := V.filter (fun z => IsProperSuffix z x)
  have hSne : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨h0, nil_isProperSuffix hne⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image S List.length hSne
  obtain ⟨hyV, hysuf⟩ := Finset.mem_filter.mp hy
  refine ⟨y, ⟨hx, hyV, hysuf, fun z hzV hzsuf =>
    hmax z (Finset.mem_filter.mpr ⟨hzV, hzsuf⟩)⟩, ?_⟩
  intro y' ⟨_, hy'V, hy'suf, hy'max⟩
  have hlen : y'.length = y.length :=
    Nat.le_antisymm (hmax y' (Finset.mem_filter.mpr ⟨hy'V, hy'suf⟩)) (hy'max y hyV hysuf)
  exact (List.suffix_of_suffix_length_le hy'suf.1 hysuf.1 hlen.le).eq_of_length hlen

/-- A hierarchical overlap graph (or extended hierarchical overlap graph) over alphabet `α`,
carrying its finite vertex set `vertices` (strings), its tree-edge digraph `E₁` (`treeGraph`),
and its failure-link digraph `E₂` (`failGraph`). Its combined directed graph is
`treeGraph ⊔ failGraph` (`main.tex:129, 134, 141`). -/
@[ext]
structure HierarchicalOverlapGraph (α : Type*) where
  /-- Finite set of string vertices `V`. -/
  vertices : Finset (List α)
  /-- Tree edges `E₁`: `(x, y)` where `x` is the longest proper prefix of `y` in `V`. -/
  treeGraph : Digraph (List α)
  /-- Failure links `E₂`: `(x, y)` where `y` is the longest proper suffix of `x` in `V`. -/
  failGraph : Digraph (List α)

/-- Combined directed graph `(V, E₁ ∪ E₂)` of a `HierarchicalOverlapGraph`. -/
@[expose] def HierarchicalOverlapGraph.digraph (G : HierarchicalOverlapGraph α) :
    Digraph (List α) :=
  G.treeGraph ⊔ G.failGraph

/-- Build the contracted hierarchical overlap graph on any vertex set `V` (`E₁` = longest proper
prefix in `V`, `E₂` = longest proper suffix in `V`). -/
def mkHierarchicalOverlapGraph (V : Finset (List α)) : HierarchicalOverlapGraph α where
  vertices := V
  treeGraph := ⟨IsLongestProperPrefixIn V⟩
  failGraph := ⟨IsLongestProperSuffixIn V⟩

omit [DecidableEq α] in
/-- Vertices of `mkHierarchicalOverlapGraph V` are `V`. -/
@[simp]
theorem mkHierarchicalOverlapGraph_vertices (V : Finset (List α)) :
    (mkHierarchicalOverlapGraph V).vertices = V := by rfl

omit [DecidableEq α] in
/-- Tree edges of `mkHierarchicalOverlapGraph V` are `IsLongestProperPrefixIn V`. -/
@[simp]
theorem mkHierarchicalOverlapGraph_treeGraph_adj (V : Finset (List α)) (x y : List α) :
    (mkHierarchicalOverlapGraph V).treeGraph.Adj x y ↔ IsLongestProperPrefixIn V x y := by rfl

omit [DecidableEq α] in
/-- Failure links of `mkHierarchicalOverlapGraph V` are `IsLongestProperSuffixIn V`. -/
@[simp]
theorem mkHierarchicalOverlapGraph_failGraph_adj (V : Finset (List α)) (x y : List α) :
    (mkHierarchicalOverlapGraph V).failGraph.Adj x y ↔ IsLongestProperSuffixIn V x y := by rfl

/-- **Definition 1** (`main.tex:127-130`): the Hierarchical Overlap Graph `HOG(P)` of a string
collection `P`. -/
def hog (P : List (List α)) : HierarchicalOverlapGraph α :=
  mkHierarchicalOverlapGraph (hogVertices P)

/-- `hog P` is `mkHierarchicalOverlapGraph (hogVertices P)`. -/
theorem hog_eq_mkHierarchicalOverlapGraph (P : List (List α)) :
    hog P = mkHierarchicalOverlapGraph (hogVertices P) := by rfl

/-- **Definition 2** (`main.tex:132-135`): the Extended Hierarchical Overlap Graph `EHOG(P)` of a
string collection `P`. -/
def ehog (P : List (List α)) : HierarchicalOverlapGraph α :=
  mkHierarchicalOverlapGraph (ehogVertices P)

/-- Vertices of `hog P` are `hogVertices P`. -/
@[simp]
theorem hog_vertices (P : List (List α)) : (hog P).vertices = hogVertices P := by rfl

/-- Tree edges of `hog P` are `IsLongestProperPrefixIn (hogVertices P)`. -/
@[simp]
theorem hog_treeGraph_adj (P : List (List α)) (x y : List α) :
    (hog P).treeGraph.Adj x y ↔ IsLongestProperPrefixIn (hogVertices P) x y := by rfl

/-- Failure links of `hog P` are `IsLongestProperSuffixIn (hogVertices P)`. -/
@[simp]
theorem hog_failGraph_adj (P : List (List α)) (x y : List α) :
    (hog P).failGraph.Adj x y ↔ IsLongestProperSuffixIn (hogVertices P) x y := by rfl

/-- Combined edge relation `E₁ ∪ E₂` of `hog P`. -/
theorem hog_digraph_adj (P : List (List α)) (x y : List α) :
    (hog P).digraph.Adj x y ↔
      IsLongestProperPrefixIn (hogVertices P) x y ∨
        IsLongestProperSuffixIn (hogVertices P) x y := by rfl

/-- Vertices of `ehog P` are `ehogVertices P`. -/
@[simp]
theorem ehog_vertices (P : List (List α)) : (ehog P).vertices = ehogVertices P := by rfl

/-- Tree edges of `ehog P` are `IsLongestProperPrefixIn (ehogVertices P)`. -/
@[simp]
theorem ehog_treeGraph_adj (P : List (List α)) (x y : List α) :
    (ehog P).treeGraph.Adj x y ↔ IsLongestProperPrefixIn (ehogVertices P) x y := by rfl

/-- Failure links of `ehog P` are `IsLongestProperSuffixIn (ehogVertices P)`. -/
@[simp]
theorem ehog_failGraph_adj (P : List (List α)) (x y : List α) :
    (ehog P).failGraph.Adj x y ↔ IsLongestProperSuffixIn (ehogVertices P) x y := by rfl

/-- Combined edge relation `E₁⁺ ∪ E₂⁺` of `ehog P`. -/
theorem ehog_digraph_adj (P : List (List α)) (x y : List α) :
    (ehog P).digraph.Adj x y ↔
      IsLongestProperPrefixIn (ehogVertices P) x y ∨
        IsLongestProperSuffixIn (ehogVertices P) x y := by rfl

end OverlapSets

end Papers.arxiv_2102_12824
