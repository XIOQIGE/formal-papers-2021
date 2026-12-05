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

public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop

/-!
# Hierarchical Overlap Graphs: Definitions, Aho–Corasick Bridge, and Lemma 1

This module formalizes Section 2 (Preliminaries) of Shahbaz Khan, *Optimal Construction of
Hierarchical Overlap Graphs* (`arXiv:2102.02873`, `main.tex:95-135`), building directly on the
upstream Aho–Corasick definitions `Cslib.Algorithms.Lean.AhoCorasick.IsNode` and
`Cslib.Algorithms.Lean.AhoCorasick.failure`.

## Main definitions

* `Papers.«arxiv-2102.02873».totalLen`: cumulative string length `‖P‖ = ∑_{p ∈ P} |p|`.
* `Papers.«arxiv-2102.02873».IsProperPrefix`, `IsProperSuffix`, `IsOverlap`: proper prefix,
  proper suffix, and overlap relations on `List α`.
* `Papers.«arxiv-2102.02873».longestOverlap`: the longest overlap `ov(p₁, p₂)` of two strings.
* `Papers.«arxiv-2102.02873».longestOverlaps`, `allOverlaps`: the sets `Ov(P)` and all overlaps.
* `Papers.«arxiv-2102.02873».IsTreeEdge`, `edgeLabel`, `IsSuffixLink`, `OverlapGraph`:
  directed overlap graphs `(V, E₁, E₂)` with tree edges, labels, and suffix links.
* `Papers.«arxiv-2102.02873».hogVertices`, `ehogVertices`, `acVertices`, `HOG`, `EHOG`, `ACTrie`:
  the Hierarchical Overlap Graph `ℋ(P)`, Extended HOG `ℰ(P)`, and Aho–Corasick trie `𝒜(P)`
  (`main.tex:102-112`).
* `Papers.«arxiv-2102.02873».suffixPath`: the nonempty suffix path along iterated failure links.
* `Papers.«arxiv-2102.02873».fig1Patterns`: the worked example `{aabaa, aadbd, dbdaa}`
  (`main.tex:114-121`).

## Main results

* `Papers.«arxiv-2102.02873».eq_longestOverlap_iff`: characterization of `ov(p₁, p₂)`.
* `Papers.«arxiv-2102.02873».isSuffixLink_acVertices_iff`, `isTreeEdge_acVertices_iff`:
  exact bridge between `ACTrie P` and `Cslib.Algorithms.Lean.AhoCorasick`.
* `Papers.«arxiv-2102.02873».mem_suffixPath_iff`, `sum_length_suffixPath_le`:
  every nonempty proper suffix in `𝒜` lies on the failure path, of total length `≤ ‖P‖`.
* `Papers.«arxiv-2102.02873».mem_allOverlaps_iff_exists_mem_suffixPath`: characterization of
  internal nodes of `ℰ(P)` (`main.tex:123-124`).
* `Papers.«arxiv-2102.02873».eq_longestOverlap_iff_ac`,
  `Papers.«arxiv-2102.02873».eq_longestOverlap_iff_ehog`: Lemma 1 (`\label{lem:condition}`,
  `main.tex:126-132`) for both `𝒜` and `ℰ`.
* `Papers.«arxiv-2102.02873».existsUnique_treeEdge_parent`,
  `Papers.«arxiv-2102.02873».existsUnique_suffixLink`: well-definedness of `E₁` and `E₂` on any
  finite vertex set containing `[]`.
* `Papers.«arxiv-2102.02873».fig1_hog_internal_iff`, `fig1_ehog_internal_iff`: verification of
  Figure 1 (`main.tex:114-121`).
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.Algorithms.Lean.AhoCorasick

variable {α : Type*}

/-! ## Cumulative size and proper prefix/suffix/overlap relations -/

/-- Cumulative length `‖P‖ = ∑_{p ∈ P} |p|` of a collection of strings (`main.tex:97`). -/
def totalLen (P : List (List α)) : ℕ :=
  (P.map List.length).sum

@[simp]
theorem totalLen_nil : totalLen ([] : List (List α)) = 0 := by
  simp [totalLen]

@[simp]
theorem totalLen_cons (p : List α) (P : List (List α)) :
    totalLen (p :: P) = p.length + totalLen P := by
  simp [totalLen]

/-- Formula expressing `totalLen P` as the sum of list lengths. -/
theorem totalLen_eq_sum_map (P : List (List α)) :
    totalLen P = (P.map List.length).sum := by
  simp [totalLen]

/-- `totalLen` is monotone under sublists. -/
theorem totalLen_sublist_le {P Q : List (List α)} (h : P.Sublist Q) :
    totalLen P ≤ totalLen Q := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih => simp only [totalLen_cons]; omega
  | cons_cons _ _ ih => simp only [totalLen_cons]; omega

/-- When every string in `P` is nonempty, `|P| ≤ ‖P‖` (`main.tex:97`). -/
theorem length_le_totalLen {P : List (List α)} (hne : ∀ p ∈ P, p ≠ []) :
    P.length ≤ totalLen P := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p P ih =>
    have hp : 1 ≤ p.length := List.length_pos_iff.mpr (hne p List.mem_cons_self)
    have hP : P.length ≤ totalLen P := ih fun q hq => hne q (List.mem_cons_of_mem p hq)
    simp only [List.length_cons, totalLen_cons]
    omega

/-- `u` is a proper prefix of `v`: `u` is a prefix of `v` and `u ≠ v` (`main.tex:98`). -/
@[expose] def IsProperPrefix (u v : List α) : Prop :=
  u <+: v ∧ u ≠ v

/-- `u` is a proper suffix of `v`: `u` is a suffix of `v` and `u ≠ v` (`main.tex:98`). -/
@[expose] def IsProperSuffix (u v : List α) : Prop :=
  u <:+ v ∧ u ≠ v

instance [DecidableEq α] : DecidableRel (IsProperPrefix (α := α)) :=
  fun u v => inferInstanceAs (Decidable (u <+: v ∧ u ≠ v))

instance [DecidableEq α] : DecidableRel (IsProperSuffix (α := α)) :=
  fun u v => inferInstanceAs (Decidable (u <:+ v ∧ u ≠ v))

theorem IsProperPrefix.prefix {u v : List α} (h : IsProperPrefix u v) : u <+: v := h.1

theorem IsProperPrefix.ne {u v : List α} (h : IsProperPrefix u v) : u ≠ v := h.2

theorem IsProperPrefix.length_lt {u v : List α} (h : IsProperPrefix u v) :
    u.length < v.length := by
  have hle := h.1.length_le
  by_contra hge
  exact h.2 (h.1.eq_of_length (by omega))

theorem isProperPrefix_iff_length_lt {u v : List α} :
    IsProperPrefix u v ↔ u <+: v ∧ u.length < v.length :=
  ⟨fun h => ⟨h.1, h.length_lt⟩, fun ⟨hp, hlt⟩ => ⟨hp, fun h => by rw [h] at hlt; omega⟩⟩

theorem IsProperPrefix.trans {u v w : List α} (h₁ : IsProperPrefix u v)
    (h₂ : IsProperPrefix v w) : IsProperPrefix u w :=
  isProperPrefix_iff_length_lt.mpr ⟨h₁.1.trans h₂.1, h₁.length_lt.trans h₂.length_lt⟩

theorem isProperPrefix_nil_of_ne_nil {v : List α} (hv : v ≠ []) : IsProperPrefix [] v :=
  ⟨List.nil_prefix, hv.symm⟩

theorem IsProperSuffix.suffix {u v : List α} (h : IsProperSuffix u v) : u <:+ v := h.1

theorem IsProperSuffix.ne {u v : List α} (h : IsProperSuffix u v) : u ≠ v := h.2

theorem IsProperSuffix.length_lt {u v : List α} (h : IsProperSuffix u v) :
    u.length < v.length := by
  have hle := h.1.length_le
  by_contra hge
  exact h.2 (h.1.eq_of_length (by omega))

theorem isProperSuffix_iff_length_lt {u v : List α} :
    IsProperSuffix u v ↔ u <:+ v ∧ u.length < v.length :=
  ⟨fun h => ⟨h.1, h.length_lt⟩, fun ⟨hs, hlt⟩ => ⟨hs, fun h => by rw [h] at hlt; omega⟩⟩

theorem IsProperSuffix.trans {u v w : List α} (h₁ : IsProperSuffix u v)
    (h₂ : IsProperSuffix v w) : IsProperSuffix u w :=
  isProperSuffix_iff_length_lt.mpr ⟨h₁.1.trans h₂.1, h₁.length_lt.trans h₂.length_lt⟩

theorem isProperSuffix_nil_of_ne_nil {v : List α} (hv : v ≠ []) : IsProperSuffix [] v :=
  ⟨List.nil_suffix, hv.symm⟩

/-- Two prefixes of the same string are comparable by length. -/
theorem prefix_of_prefix_length_le {u v w : List α} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take.mp hu, List.prefix_iff_eq_take.mp hv]
  have hmin : min u.length v.length = u.length := Nat.min_eq_left hlen
  simpa only [List.take_take, hmin] using List.take_prefix u.length (w.take v.length)

/-- Two prefixes of the same string with strictly smaller length form a proper prefix. -/
theorem isProperPrefix_of_prefix_length_lt {u v w : List α} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length < v.length) : IsProperPrefix u v :=
  isProperPrefix_iff_length_lt.mpr ⟨prefix_of_prefix_length_le hu hv hlen.le, hlen⟩

/-- Two suffixes of the same string with strictly smaller length form a proper suffix. -/
theorem isProperSuffix_of_suffix_length_lt {u v w : List α} (hu : u <:+ w) (hv : v <:+ w)
    (hlen : u.length < v.length) : IsProperSuffix u v :=
  isProperSuffix_iff_length_lt.mpr ⟨List.suffix_of_suffix_length_le hu hv hlen.le, hlen⟩

/-- `u` is an overlap of the ordered pair `(p₁, p₂)`: `u` is both a proper suffix of `p₁` and a
proper prefix of `p₂` (`main.tex:98`). -/
def IsOverlap (u p₁ p₂ : List α) : Prop :=
  IsProperSuffix u p₁ ∧ IsProperPrefix u p₂

/-- Characterization of `IsOverlap`. -/
theorem isOverlap_iff {u p₁ p₂ : List α} :
    IsOverlap u p₁ p₂ ↔ IsProperSuffix u p₁ ∧ IsProperPrefix u p₂ := by
  unfold IsOverlap; rfl

/-- An overlap of `(p₁, p₂)` is a proper suffix of `p₁`. -/
theorem IsOverlap.properSuffix {u p₁ p₂ : List α} (h : IsOverlap u p₁ p₂) :
    IsProperSuffix u p₁ := (isOverlap_iff.mp h).1

/-- An overlap of `(p₁, p₂)` is a proper prefix of `p₂`. -/
theorem IsOverlap.properPrefix {u p₁ p₂ : List α} (h : IsOverlap u p₁ p₂) :
    IsProperPrefix u p₂ := (isOverlap_iff.mp h).2

instance [DecidableEq α] (u p₁ p₂ : List α) : Decidable (IsOverlap u p₁ p₂) :=
  inferInstanceAs (Decidable (IsProperSuffix u p₁ ∧ IsProperPrefix u p₂))

theorem isOverlap_nil {p₁ p₂ : List α} (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    IsOverlap [] p₁ p₂ :=
  ⟨isProperSuffix_nil_of_ne_nil h₁, isProperPrefix_nil_of_ne_nil h₂⟩

/-- The set of all overlaps (not necessarily longest) between pairs of strings in `P`. -/
def allOverlaps (P : List (List α)) : Set (List α) :=
  { u | ∃ p₁ ∈ P, ∃ p₂ ∈ P, IsOverlap u p₁ p₂ }

/-! ## Overlap graphs `(V, E₁, E₂)`, `ℰ(P)`, and `𝒜(P)` -/

/-- Tree edge relation `E₁` on vertex set `V`: `x` is the longest proper prefix of `y` in `V`
(`main.tex:106`). -/
def IsTreeEdge (V : Set (List α)) (x y : List α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ IsProperPrefix x y ∧ ∀ z ∈ V, IsProperPrefix z y → z.length ≤ x.length

/-- Characterization of `IsTreeEdge`. -/
theorem isTreeEdge_iff {V : Set (List α)} {x y : List α} :
    IsTreeEdge V x y ↔
      x ∈ V ∧ y ∈ V ∧ IsProperPrefix x y ∧ ∀ z ∈ V, IsProperPrefix z y → z.length ≤ x.length := by
  unfold IsTreeEdge; rfl

/-- Tree edge label for `(x, y)`: the substring of `y` not present in `x` (`main.tex:111`). -/
def edgeLabel (x y : List α) : List α :=
  y.drop x.length

theorem append_edgeLabel {x y : List α} (h : x <+: y) : x ++ edgeLabel x y = y := by
  rw [edgeLabel]
  conv_lhs => arg 1; rw [List.prefix_iff_eq_take.mp h]
  exact List.take_append_drop x.length y

/-- Suffix link relation `E₂` on vertex set `V`: `y` is the longest proper suffix of `x` in `V`
(`main.tex:107`). -/
def IsSuffixLink (V : Set (List α)) (x y : List α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ IsProperSuffix y x ∧ ∀ z ∈ V, IsProperSuffix z x → z.length ≤ y.length

/-- Characterization of `IsSuffixLink`. -/
theorem isSuffixLink_iff {V : Set (List α)} {x y : List α} :
    IsSuffixLink V x y ↔
      x ∈ V ∧ y ∈ V ∧ IsProperSuffix y x ∧ ∀ z ∈ V, IsProperSuffix z x → z.length ≤ y.length := by
  unfold IsSuffixLink; rfl

/-- A directed overlap graph `(V, E₁, E₂)` with tree edges `E₁`, suffix links `E₂`, and edge
labels, unifying `ℋ(P)`, `ℰ(P)`, and `𝒜(P)` (`main.tex:102-112`). -/
@[ext]
structure OverlapGraph (α : Type*) where
  /-- Vertex set (each node identified with its string). -/
  vertices : Set (List α)
  /-- Tree edges `E₁`. -/
  treeEdge : List α → List α → Prop
  /-- Suffix links `E₂`. -/
  suffixLink : List α → List α → Prop

/-- Canonical overlap graph induced by a vertex set `V` (`main.tex:102-112`). -/
def OverlapGraph.ofVertices (V : Set (List α)) : OverlapGraph α where
  vertices := V
  treeEdge := IsTreeEdge V
  suffixLink := IsSuffixLink V

/-- Vertex set `V(ℰ) = P ∪ AllOv(P) ∪ {ε}` of the Extended HOG (`main.tex:111`). -/
def ehogVertices (P : List (List α)) : Set (List α) :=
  { u | u ∈ P ∨ u ∈ allOverlaps P ∨ u = [] }

/-- Vertex set `V(𝒜)` of the Aho–Corasick trie: all prefixes of strings in `P` and `ε`
(`main.tex:111`), directly coinciding with `Cslib.Algorithms.Lean.AhoCorasick.IsNode P`. -/
def acVertices (P : List (List α)) : Set (List α) :=
  { u | IsNode P u }

/-- Membership characterization of `acVertices P`. -/
theorem mem_acVertices_iff {P : List (List α)} {u : List α} :
    u ∈ acVertices P ↔ IsNode P u := by
  unfold acVertices; rfl

/-- Extended Hierarchical Overlap Graph `ℰ(P)` (`main.tex:111`). -/
def EHOG (P : List (List α)) : OverlapGraph α :=
  OverlapGraph.ofVertices (ehogVertices P)

/-- Aho–Corasick Trie `𝒜(P)` (`main.tex:111`). -/
def ACTrie (P : List (List α)) : OverlapGraph α :=
  OverlapGraph.ofVertices (acVertices P)

theorem nil_mem_ehogVertices (P : List (List α)) : [] ∈ ehogVertices P :=
  Or.inr (Or.inr rfl)

theorem nil_mem_acVertices (P : List (List α)) : [] ∈ acVertices P :=
  isNode_nil P

theorem ehogVertices_subset_acVertices (P : List (List α)) :
    ehogVertices P ⊆ acVertices P := by
  rintro u (hu | ⟨_, _, p₂, hp₂, _, hpref⟩ | rfl)
  · exact isNode_of_mem hu
  · exact Or.inr ⟨p₂, hp₂, hpref.1⟩
  · exact isNode_nil P

/-- The tree edges `E₁` of `ACTrie P` connect `y.dropLast` to each nonempty node `y`. -/
theorem isTreeEdge_acVertices_iff {P : List (List α)} {x y : List α} :
    IsTreeEdge (acVertices P) x y ↔ IsNode P y ∧ y ≠ [] ∧ x = y.dropLast := by
  constructor
  · rintro ⟨_, hy, hxy, hmax⟩
    have hyne : y ≠ [] := by
      intro h0
      have := hxy.length_lt
      simp [h0] at this
    have hdl_pref : y.dropLast <+: y := List.dropLast_prefix y
    have hdl_len : y.dropLast.length = y.length - 1 := List.length_dropLast
    have hy_pos : 0 < y.length := List.length_pos_iff.mpr hyne
    have hdl_prop : IsProperPrefix y.dropLast y :=
      isProperPrefix_iff_length_lt.mpr ⟨hdl_pref, by omega⟩
    have hdl_node : IsNode P y.dropLast := hy.of_prefix hdl_pref
    have hle1 : y.dropLast.length ≤ x.length := hmax y.dropLast hdl_node hdl_prop
    have hle2 : x.length ≤ y.length - 1 := Nat.le_sub_one_of_lt hxy.length_lt
    have hpref := prefix_of_prefix_length_le hxy.1 hdl_pref (by omega)
    exact ⟨hy, hyne, hpref.eq_of_length (by omega)⟩
  · rintro ⟨hy, hyne, rfl⟩
    have hdl_pref : y.dropLast <+: y := List.dropLast_prefix y
    have hdl_len : y.dropLast.length = y.length - 1 := List.length_dropLast
    have hy_pos : 0 < y.length := List.length_pos_iff.mpr hyne
    refine ⟨hy.of_prefix hdl_pref, hy, isProperPrefix_iff_length_lt.mpr ⟨hdl_pref, by omega⟩,
      fun z _ hzy => ?_⟩
    have := hzy.length_lt
    omega

/-- Every nonempty vertex in a finite vertex set `V` containing `[]` has a unique incoming tree
edge in `E₁`. -/
theorem existsUnique_treeEdge_parent {V : Finset (List α)} (h0 : [] ∈ V)
    {y : List α} (hy : y ∈ V) (hyne : y ≠ []) :
    ∃! x, IsTreeEdge (V : Set (List α)) x y := by
  classical
  let S := V.filter (fun z => IsProperPrefix z y)
  have hS : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨h0, isProperPrefix_nil_of_ne_nil hyne⟩⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S List.length hS
  obtain ⟨hxV, hxpref⟩ := Finset.mem_filter.mp hxS
  refine ⟨x, ⟨hxV, hy, hxpref, fun z hzV hzpref =>
    hxmax z (Finset.mem_filter.mpr ⟨hzV, hzpref⟩)⟩, ?_⟩
  rintro x' ⟨hx'V, _, hx'pref, hx'max⟩
  have h1 := hx'max x hxV hxpref
  have h2 := hxmax x' (Finset.mem_filter.mpr ⟨hx'V, hx'pref⟩)
  exact (prefix_of_prefix_length_le hx'pref.1 hxpref.1 h2).eq_of_length (by omega)

/-- Every nonempty vertex in a finite vertex set `V` containing `[]` has a unique outgoing suffix
link in `E₂`. -/
theorem existsUnique_suffixLink {V : Finset (List α)} (h0 : [] ∈ V)
    {x : List α} (hx : x ∈ V) (hxne : x ≠ []) :
    ∃! y, IsSuffixLink (V : Set (List α)) x y := by
  classical
  let S := V.filter (fun z => IsProperSuffix z x)
  have hS : S.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨h0, isProperSuffix_nil_of_ne_nil hxne⟩⟩
  obtain ⟨y, hyS, hymax⟩ := Finset.exists_max_image S List.length hS
  obtain ⟨hyV, hysuf⟩ := Finset.mem_filter.mp hyS
  refine ⟨y, ⟨hx, hyV, hysuf, fun z hzV hzsuf =>
    hymax z (Finset.mem_filter.mpr ⟨hzV, hzsuf⟩)⟩, ?_⟩
  rintro y' ⟨_, hy'V, hy'suf, hy'max⟩
  have h1 := hy'max y hyV hysuf
  have h2 := hymax y' (Finset.mem_filter.mpr ⟨hy'V, hy'suf⟩)
  exact (List.suffix_of_suffix_length_le hy'suf.1 hysuf.1 h2).eq_of_length (by omega)

/-- An internal node of `𝒜(P)`: a node of `𝒜(P)` that is a proper prefix of some `p ∈ P`
(i.e. has at least one descendant in `P`, `main.tex:124`). -/
def IsInternalNode (P : List (List α)) (v : List α) : Prop :=
  IsNode P v ∧ ∃ p ∈ P, IsProperPrefix v p

/-! ## Computable longest overlap, `HOG(P)`, suffix paths, and Lemma 1 -/

section DecidableAlphabet

variable [DecidableEq α]

/-- Auxiliary search: longest suffix of `w` that is a proper prefix of `p₂`. -/
@[expose] def longestSuffixProperPrefix (p₂ : List α) : List α → List α
  | [] => []
  | a :: w => if IsProperPrefix (a :: w) p₂ then a :: w else longestSuffixProperPrefix p₂ w

private theorem longestSuffixProperPrefix_suffix (p₂ w : List α) :
    longestSuffixProperPrefix p₂ w <:+ w := by
  induction w with
  | nil => exact List.suffix_rfl
  | cons a w ih =>
    unfold longestSuffixProperPrefix
    split_ifs
    · exact List.suffix_rfl
    · exact ih.trans (List.suffix_cons a w)

private theorem longestSuffixProperPrefix_isProperPrefix {p₂ : List α} (hp₂ : p₂ ≠ [])
    (w : List α) : IsProperPrefix (longestSuffixProperPrefix p₂ w) p₂ := by
  induction w with
  | nil => exact isProperPrefix_nil_of_ne_nil hp₂
  | cons a w ih =>
    unfold longestSuffixProperPrefix
    split_ifs with h
    · exact h
    · exact ih

private theorem length_le_longestSuffixProperPrefix {p₂ u w : List α}
    (hu : IsProperPrefix u p₂) (huw : u <:+ w) :
    u.length ≤ (longestSuffixProperPrefix p₂ w).length := by
  induction w with
  | nil =>
    have := List.suffix_nil.mp huw
    simp [this]
  | cons a w ih =>
    unfold longestSuffixProperPrefix
    split_ifs with h
    · exact huw.length_le
    · rcases List.suffix_cons_iff.mp huw with rfl | huw'
      · exact absurd hu h
      · exact ih huw'

/-- The longest overlap `ov(p₁, p₂)` of two strings: the longest proper suffix of `p₁` that is
also a proper prefix of `p₂` (`main.tex:98`). -/
@[expose] def longestOverlap (p₁ p₂ : List α) : List α :=
  longestSuffixProperPrefix p₂ p₁.tail

/-- For nonempty `p₁` and `p₂`, `longestOverlap p₁ p₂` is an overlap of `(p₁, p₂)`. -/
theorem isOverlap_longestOverlap {p₁ p₂ : List α} (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    IsOverlap (longestOverlap p₁ p₂) p₁ p₂ := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h₁
  refine ⟨isProperSuffix_iff_length_lt.mpr ?_,
    longestSuffixProperPrefix_isProperPrefix h₂ t⟩
  have hs := longestSuffixProperPrefix_suffix p₂ t
  exact ⟨hs.trans (List.suffix_cons a t), Nat.lt_succ_of_le hs.length_le⟩

/-- Every overlap of `(p₁, p₂)` has length at most `(longestOverlap p₁ p₂).length`. -/
theorem length_le_longestOverlap {u p₁ p₂ : List α} (hu : IsOverlap u p₁ p₂) :
    u.length ≤ (longestOverlap p₁ p₂).length := by
  have hp₁ : p₁ ≠ [] := by
    intro h
    have := hu.1.length_lt
    simp [h] at this
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hp₁
  have hut : u <:+ t :=
    (List.suffix_cons_iff.mp hu.1.1).resolve_left hu.1.2
  exact length_le_longestSuffixProperPrefix hu.2 hut

/-- Characterization of `longestOverlap p₁ p₂` as the unique longest overlap (`main.tex:98`). -/
theorem eq_longestOverlap_iff {u p₁ p₂ : List α} (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    u = longestOverlap p₁ p₂ ↔
      IsOverlap u p₁ p₂ ∧ ∀ w, IsOverlap w p₁ p₂ → w.length ≤ u.length := by
  constructor
  · rintro rfl
    exact ⟨isOverlap_longestOverlap h₁ h₂, fun _ hw => length_le_longestOverlap hw⟩
  · rintro ⟨hu, hmax⟩
    have h1 := length_le_longestOverlap hu
    have h2 := hmax _ (isOverlap_longestOverlap h₁ h₂)
    have hpref := prefix_of_prefix_length_le hu.2.1 (isOverlap_longestOverlap h₁ h₂).2.1 h1
    exact hpref.eq_of_length (by omega)

/-- The set `Ov(P)` of all longest overlaps `ov(pᵢ, pⱼ)` for `pᵢ, pⱼ ∈ P` (`main.tex:98`). -/
def longestOverlaps (P : List (List α)) : Set (List α) :=
  { u | ∃ p₁ ∈ P, ∃ p₂ ∈ P, u = longestOverlap p₁ p₂ }

/-- Membership characterization of `longestOverlaps P`. -/
theorem mem_longestOverlaps_iff {P : List (List α)} {u : List α} :
    u ∈ longestOverlaps P ↔ ∃ p₁ ∈ P, ∃ p₂ ∈ P, u = longestOverlap p₁ p₂ := by
  unfold longestOverlaps; rfl

theorem longestOverlaps_subset_allOverlaps {P : List (List α)} (hne : ∀ p ∈ P, p ≠ []) :
    longestOverlaps P ⊆ allOverlaps P := by
  rintro u ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  exact ⟨p₁, hp₁, p₂, hp₂, isOverlap_longestOverlap (hne p₁ hp₁) (hne p₂ hp₂)⟩

/-- Vertex set `V(ℋ) = P ∪ Ov(P) ∪ {ε}` of the Hierarchical Overlap Graph (`main.tex:105`). -/
def hogVertices (P : List (List α)) : Set (List α) :=
  { u | u ∈ P ∨ u ∈ longestOverlaps P ∨ u = [] }

/-- Membership characterization of `hogVertices P`. -/
theorem mem_hogVertices_iff {P : List (List α)} {u : List α} :
    u ∈ hogVertices P ↔ u ∈ P ∨ u ∈ longestOverlaps P ∨ u = [] := by
  unfold hogVertices; rfl

/-- Hierarchical Overlap Graph `ℋ(P)` (`main.tex:102-109`). -/
def HOG (P : List (List α)) : OverlapGraph α :=
  OverlapGraph.ofVertices (hogVertices P)

/-- Fields of `HOG P` (`V = hogVertices P`, `E₁ = IsTreeEdge`, `E₂ = IsSuffixLink`). -/
theorem hog_eq_ofVertices (P : List (List α)) :
    HOG P = ⟨hogVertices P, IsTreeEdge (hogVertices P), IsSuffixLink (hogVertices P)⟩ := by
  unfold HOG OverlapGraph.ofVertices; rfl

theorem nil_mem_hogVertices (P : List (List α)) : [] ∈ hogVertices P :=
  Or.inr (Or.inr rfl)

theorem mem_hogVertices_of_mem {P : List (List α)} {p : List α} (hp : p ∈ P) :
    p ∈ hogVertices P :=
  Or.inl hp

theorem hogVertices_subset_ehogVertices {P : List (List α)} (hne : ∀ p ∈ P, p ≠ []) :
    hogVertices P ⊆ ehogVertices P := by
  rintro u (hu | hu | rfl)
  · exact Or.inl hu
  · exact Or.inr (Or.inl (longestOverlaps_subset_allOverlaps hne hu))
  · exact Or.inr (Or.inr rfl)

theorem hogVertices_subset_acVertices {P : List (List α)} (hne : ∀ p ∈ P, p ≠ []) :
    hogVertices P ⊆ acVertices P :=
  (hogVertices_subset_ehogVertices hne).trans (ehogVertices_subset_acVertices P)

/-- The suffix links `E₂` of `ACTrie P` coincide exactly with `AhoCorasick.failure P`. -/
theorem isSuffixLink_acVertices_iff {P : List (List α)} {x y : List α} :
    IsSuffixLink (acVertices P) x y ↔ IsNode P x ∧ x ≠ [] ∧ y = failure P x := by
  constructor
  · rintro ⟨hx, hy, hsy, hmax⟩
    have hxne : x ≠ [] := by
      intro h0
      have := hsy.length_lt
      simp [h0] at this
    refine ⟨hx, hxne, (eq_failure_iff hxne).mpr ⟨hsy.1, hsy.length_lt, hy, ?_⟩⟩
    intro z hzx hlt hzn
    exact hmax z hzn (isProperSuffix_iff_length_lt.mpr ⟨hzx, hlt⟩)
  · rintro ⟨hx, hxne, rfl⟩
    obtain ⟨hsuf, hlt, hn, hmax⟩ := (eq_failure_iff hxne).mp rfl
    exact ⟨hx, hn, isProperSuffix_iff_length_lt.mpr ⟨hsuf, hlt⟩,
      fun z hz hsz => hmax z hsz.1 hsz.length_lt hz⟩

/-! ## Suffix paths along Aho–Corasick failure links -/

/-- The nonempty suffix path from `u` in `𝒜(P)`: `failure P u`, `failure P (failure P u)`, …,
stopping before `[]` (`main.tex:123, 176-181`). -/
def suffixPath (P : List (List α)) (u : List α) : List (List α) :=
  if _hu : u = [] then []
  else
    let f := failure P u
    if f = [] then [] else f :: suffixPath P f
termination_by u.length
decreasing_by exact length_failure_lt P _hu

@[simp]
theorem suffixPath_nil (P : List (List α)) : suffixPath P [] = [] := by
  rw [suffixPath]; simp

theorem suffixPath_of_ne_nil (P : List (List α)) {u : List α} (hu : u ≠ []) :
    suffixPath P u =
      if failure P u = [] then [] else failure P u :: suffixPath P (failure P u) := by
  rw [suffixPath]; simp [hu]

/-- A string `v` lies on `suffixPath P u` iff `v` is a nonempty proper suffix of `u` that is a
node of `𝒜(P)` (`main.tex:123`). -/
theorem mem_suffixPath_iff (P : List (List α)) (u v : List α) :
    v ∈ suffixPath P u ↔ v ≠ [] ∧ IsNode P v ∧ IsProperSuffix v u := by
  fun_induction suffixPath P u with
  | case1 =>
    simp only [List.not_mem_nil, false_iff, not_and]
    intro _ _ h
    have := h.length_lt
    simp at this
  | case2 u hu f hf =>
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hvne hvn hvu
    have hle : v.length ≤ f.length :=
      ((eq_failure_iff hu).mp rfl).2.2.2 v hvu.1 hvu.length_lt hvn
    rw [hf, List.length_nil] at hle
    exact hvne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))
  | case3 u hu f hf ih =>
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hvne, hvn, hvf⟩)
      · exact ⟨hf, isNode_failure P u,
          isProperSuffix_iff_length_lt.mpr ⟨failure_suffix P u, length_failure_lt P hu⟩⟩
      · exact ⟨hvne, hvn,
          hvf.trans (isProperSuffix_iff_length_lt.mpr ⟨failure_suffix P u, length_failure_lt P hu⟩)⟩
    · rintro ⟨hvne, hvn, hvu⟩
      have hle : v.length ≤ f.length :=
        ((eq_failure_iff hu).mp rfl).2.2.2 v hvu.1 hvu.length_lt hvn
      by_cases heq : v.length = f.length
      · left
        exact (List.suffix_of_suffix_length_le hvu.1 (failure_suffix P u) hle).eq_of_length heq
      · right
        exact ⟨hvne, hvn,
          isProperSuffix_of_suffix_length_lt hvu.1 (failure_suffix P u) (by omega)⟩

/-- Strict length decrease along `suffixPath P u`, bounding its length by `u.length - 1`. -/
theorem length_suffixPath_lt (P : List (List α)) {u : List α} (hu : u ≠ []) :
    (suffixPath P u).length < u.length := by
  fun_induction suffixPath P u with
  | case1 => contradiction
  | case2 u hu _ _ => exact List.length_pos_iff.mpr hu
  | case3 u hu f hf ih =>
    have hlt := length_failure_lt P hu
    have ih' : (suffixPath P (failure P u)).length < (failure P u).length := ih hf
    simp only [List.length_cons]
    change (suffixPath P (failure P u)).length + 1 < u.length
    omega

theorem length_suffixPath_le (P : List (List α)) (u : List α) :
    (suffixPath P u).length ≤ u.length := by
  by_cases hu : u = []
  · simp [hu]
  · exact (length_suffixPath_lt P hu).le

/-- The nodes along `suffixPath P u` are strictly decreasing in length, hence pairwise distinct. -/
theorem nodup_suffixPath (P : List (List α)) (u : List α) : (suffixPath P u).Nodup := by
  fun_induction suffixPath P u with
  | case1 | case2 => exact List.nodup_nil
  | case3 u hu f hf ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih⟩
    have hlt := ((mem_suffixPath_iff P f f).mp hmem).2.2.length_lt
    omega

private theorem sum_length_suffixPath_le_aux (P Q : List (List α)) :
    (Q.map fun p => (suffixPath P p).length).sum ≤ totalLen Q := by
  induction Q with
  | nil => exact Nat.le_refl 0
  | cons p Q ih =>
    simp only [List.map_cons, List.sum_cons, totalLen_cons]
    exact Nat.add_le_add (length_suffixPath_le P p) ih

/-- The sum of suffix-path lengths over all strings in `P` is at most `‖P‖` (`main.tex:200`). -/
theorem sum_length_suffixPath_le (P : List (List α)) :
    (P.map fun p => (suffixPath P p).length).sum ≤ totalLen P :=
  sum_length_suffixPath_le_aux P P

/-! ## Characterization of `ℰ(P)` and Lemma 1 (`\label{lem:condition}`) -/

/-- Characterization of nonempty overlaps / internal nodes of `ℰ(P)` (`main.tex:123-124`):
a nonempty internal node `v` of `𝒜(P)` is an overlap in `AllOv(P)` iff it lies on the suffix
path of some string `p₁ ∈ P`. -/
theorem mem_allOverlaps_iff_exists_mem_suffixPath {P : List (List α)} {v : List α}
    (hvne : v ≠ []) (hvint : IsInternalNode P v) :
    v ∈ allOverlaps P ↔ ∃ p₁ ∈ P, v ∈ suffixPath P p₁ := by
  constructor
  · rintro ⟨p₁, hp₁, _, _, hsuf, _⟩
    exact ⟨p₁, hp₁, (mem_suffixPath_iff P p₁ v).mpr ⟨hvne, hvint.1, hsuf⟩⟩
  · rintro ⟨p₁, hp₁, hmem⟩
    obtain ⟨_, _, hsuf⟩ := (mem_suffixPath_iff P p₁ v).mp hmem
    obtain ⟨p₂, hp₂, hpref⟩ := hvint.2
    exact ⟨p₁, hp₁, p₂, hp₂, hsuf, hpref⟩

/-- **Lemma 1 (`\label{lem:condition}`, `main.tex:126-132`) for `𝒜(P)`:**
A string `v` equals `ov(p₁, p₂)` for two strings `p₁, p₂ ∈ P` iff `v` is an overlap of `(p₁, p₂)`
and no proper descendant of `v` in `𝒜(P)` is an overlap of `(p₁, p₂)`. -/
theorem eq_longestOverlap_iff_ac {P : List (List α)} {p₁ p₂ v : List α}
    (hp₂ : p₂ ∈ P) (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    v = longestOverlap p₁ p₂ ↔
      IsOverlap v p₁ p₂ ∧ ∀ w, IsNode P w → IsProperPrefix v w → ¬ IsOverlap w p₁ p₂ := by
  rw [eq_longestOverlap_iff h₁ h₂]
  constructor
  · rintro ⟨hov, hmax⟩
    refine ⟨hov, fun w _ hvw hw => ?_⟩
    have hlt := hvw.length_lt
    have hle := hmax w hw
    omega
  · rintro ⟨hov, hno⟩
    refine ⟨hov, fun w hw => ?_⟩
    by_contra hgt
    have hlt : v.length < w.length := Nat.lt_of_not_ge hgt
    have hwnode : IsNode P w := Or.inr ⟨p₂, hp₂, hw.2.1⟩
    have hvw : IsProperPrefix v w := isProperPrefix_of_prefix_length_lt hov.2.1 hw.2.1 hlt
    exact hno w hwnode hvw hw

/-- **Lemma 1 (`\label{lem:condition}`, `main.tex:126-132`) for `ℰ(P)`:**
A string `v` equals `ov(p₁, p₂)` for two strings `p₁, p₂ ∈ P` iff `v` is an overlap of `(p₁, p₂)`
and no proper descendant of `v` in `ℰ(P)` is an overlap of `(p₁, p₂)`. -/
theorem eq_longestOverlap_iff_ehog {P : List (List α)} {p₁ p₂ v : List α}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    v = longestOverlap p₁ p₂ ↔
      IsOverlap v p₁ p₂ ∧ ∀ w ∈ ehogVertices P, IsProperPrefix v w → ¬ IsOverlap w p₁ p₂ := by
  rw [eq_longestOverlap_iff h₁ h₂]
  constructor
  · rintro ⟨hov, hmax⟩
    refine ⟨hov, fun w _ hvw hw => ?_⟩
    have hlt := hvw.length_lt
    have hle := hmax w hw
    omega
  · rintro ⟨hov, hno⟩
    refine ⟨hov, fun w hw => ?_⟩
    by_contra hgt
    have hlt : v.length < w.length := Nat.lt_of_not_ge hgt
    have hwe : w ∈ ehogVertices P := Or.inr (Or.inl ⟨p₁, hp₁, p₂, hp₂, hw⟩)
    have hvw : IsProperPrefix v w := isProperPrefix_of_prefix_length_lt hov.2.1 hw.2.1 hlt
    exact hno w hwe hvw hw

/-! ## Finite node-count upper bound `|V(𝒜)| ≤ ‖P‖ + 1` -/

/-- Explicit finite list of all prefixes of strings in `P`, with root `[]` at the head. -/
@[expose] def acNodeList (P : List (List α)) : List (List α) :=
  ([] :: P.flatMap fun p => (List.range' 1 p.length).map fun k => p.take k).dedup

theorem mem_acNodeList_iff (P : List (List α)) (u : List α) :
    u ∈ acNodeList P ↔ IsNode P u := by
  simp only [acNodeList, List.mem_dedup, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range', IsNode]
  constructor
  · rintro (rfl | ⟨p, hp, k, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, List.take_prefix k p⟩
  · rintro (rfl | ⟨p, hp, hup⟩)
    · exact Or.inl rfl
    · by_cases hu : u = []
      · exact Or.inl hu
      · right
        refine ⟨p, hp, u.length, ⟨u.length - 1, ?_, ?_⟩, (List.prefix_iff_eq_take.mp hup).symm⟩
        · have hpos := List.length_pos_iff.mpr hu
          have hle := hup.length_le
          omega
        · have hpos := List.length_pos_iff.mpr hu
          omega

theorem nodup_acNodeList (P : List (List α)) : (acNodeList P).Nodup :=
  List.nodup_dedup _

/-- The node list `acNodeList P` is always nonempty because it contains the root `[]`. -/
theorem length_acNodeList_pos (P : List (List α)) : 0 < (acNodeList P).length :=
  List.length_pos_of_mem ((mem_acNodeList_iff P []).mpr (isNode_nil P))

/-- The root `[]` sits at index `0` of `acNodeList P`. -/
theorem getElem_acNodeList_zero (P : List (List α)) :
    (acNodeList P)[0]'(length_acNodeList_pos P) = [] := by
  have hnot : ([] : List α) ∉
      P.flatMap (fun p => (List.range' 1 p.length).map fun k => p.take k) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range', not_exists, not_and]
    intro p _ k hk heq
    have hlen := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at hlen
    omega
  simp [acNodeList, List.dedup_cons_of_notMem hnot]

/-- The number of nodes in the Aho–Corasick trie `𝒜(P)` is at most `‖P‖ + 1` (`main.tex:200`). -/
theorem length_acNodeList_le (P : List (List α)) :
    (acNodeList P).length ≤ totalLen P + 1 := by
  unfold acNodeList
  have hsub := (List.dedup_sublist
    ([] :: P.flatMap fun p => (List.range' 1 p.length).map fun k => p.take k)).length_le
  have hraw : ([] :: P.flatMap fun p => (List.range' 1 p.length).map fun k => p.take k).length =
      totalLen P + 1 := by
    simp only [List.length_cons, List.length_flatMap, List.length_map, List.length_range',
      totalLen]
  omega

/-- Finite set of all nodes of `𝒜(P)`. -/
def acNodeFinset (P : List (List α)) : Finset (List α) :=
  (acNodeList P).toFinset

theorem mem_acNodeFinset_iff (P : List (List α)) (u : List α) :
    u ∈ acNodeFinset P ↔ IsNode P u := by
  simp only [acNodeFinset, List.mem_toFinset, mem_acNodeList_iff]

theorem card_acNodeFinset_le (P : List (List α)) :
    (acNodeFinset P).card ≤ totalLen P + 1 := by
  calc (acNodeFinset P).card
      ≤ (acNodeList P).length := List.toFinset_card_le _
    _ ≤ totalLen P + 1 := length_acNodeList_le P

/-! ## Worked example from Figure 1 (`main.tex:114-121`) -/

/-- The three strings `P = {aabaa, aadbd, dbdaa}` from Figure 1 (`main.tex:114-121`). -/
@[expose] def fig1Patterns : List (List Char) :=
  ["aabaa".toList, "aadbd".toList, "dbdaa".toList]

/-- Cumulative string length `‖P‖ = 15` for the Figure 1 instance (`main.tex:114-121`). -/
theorem totalLen_fig1Patterns : totalLen fig1Patterns = 15 := by
  simp [fig1Patterns]

/-- In Figure 1 (`main.tex:114`), the nonempty internal nodes of `ℋ(P)` are `{aa, dbd}`. -/
theorem fig1_hog_internal_iff (u : List Char) :
    (u ∈ hogVertices fig1Patterns ∧ u ≠ [] ∧ u ∉ fig1Patterns) ↔
      u = "aa".toList ∨ u = "dbd".toList := by
  constructor
  · rintro ⟨hu | ⟨p₁, hp₁, p₂, hp₂, rfl⟩ | rfl, hne, hnotP⟩
    · exact absurd hu hnotP
    · simp only [fig1Patterns, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
        (revert hne; decide)
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl ⟨"aabaa".toList, by decide, "aabaa".toList, by decide, by decide⟩),
        by decide, by decide⟩
    · refine ⟨Or.inr (Or.inl ⟨"aadbd".toList, by decide, "dbdaa".toList, by decide, by decide⟩),
        by decide, by decide⟩

private theorem fig1_ehog_check :
    ∀ u ∈ acNodeList fig1Patterns, ∀ p₁ ∈ fig1Patterns, ∀ p₂ ∈ fig1Patterns,
      IsOverlap u p₁ p₂ → u ≠ [] → u ∉ fig1Patterns →
        u = "a".toList ∨ u = "aa".toList ∨ u = "d".toList ∨ u = "dbd".toList := by
  decide

/-- In Figure 1 (`main.tex:114`), the nonempty internal nodes of `ℰ(P)` are `{a, aa, d, dbd}`.
Note that `"db"` (written in the parenthetical prose at `main.tex:114`) is not a suffix of any
string in `{aabaa, aadbd, dbdaa}` and hence is not an overlap. -/
theorem fig1_ehog_internal_iff (u : List Char) :
    (u ∈ ehogVertices fig1Patterns ∧ u ≠ [] ∧ u ∉ fig1Patterns) ↔
      u = "a".toList ∨ u = "aa".toList ∨ u = "d".toList ∨ u = "dbd".toList := by
  constructor
  · rintro ⟨hu | ⟨p₁, hp₁, p₂, hp₂, hov⟩ | rfl, hne, hnotP⟩
    · exact absurd hu hnotP
    · have hu_node : u ∈ acNodeList fig1Patterns :=
        (mem_acNodeList_iff _ _).mpr (Or.inr ⟨p₂, hp₂, hov.2.1⟩)
      exact fig1_ehog_check u hu_node p₁ hp₁ p₂ hp₂ hov hne hnotP
    · exact absurd rfl hne
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl ⟨"aabaa".toList, by decide, "aabaa".toList, by decide, by decide⟩),
        by decide, by decide⟩
    · exact ⟨Or.inr (Or.inl ⟨"aabaa".toList, by decide, "aabaa".toList, by decide, by decide⟩),
        by decide, by decide⟩
    · exact ⟨Or.inr (Or.inl ⟨"aadbd".toList, by decide, "dbdaa".toList, by decide, by decide⟩),
        by decide, by decide⟩
    · exact ⟨Or.inr (Or.inl ⟨"aadbd".toList, by decide, "dbdaa".toList, by decide, by decide⟩),
        by decide, by decide⟩

/-- `"db"` is not a vertex of `ℰ({aabaa, aadbd, dbdaa})`. -/
theorem fig1_db_not_mem_ehog : "db".toList ∉ ehogVertices fig1Patterns := by
  intro h
  have h1 : "db".toList ∈ ehogVertices fig1Patterns ∧
      "db".toList ≠ [] ∧ "db".toList ∉ fig1Patterns :=
    ⟨h, by decide, by decide⟩
  have h2 := (fig1_ehog_internal_iff "db".toList).mp h1
  revert h2
  decide

end DecidableAlphabet

end Papers.arxiv_2102_02873
