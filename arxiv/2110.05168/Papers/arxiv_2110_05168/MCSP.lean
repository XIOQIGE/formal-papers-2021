module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Chromý, Markus Sinnl, "On Solving the
   Minimum Common String Partition Problem by Decision Diagrams", arXiv:2110.05168,
   https://arxiv.org/abs/2110.05168. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic

import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Scheduler.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# Minimum Common String Partition (MCSP), Blocks, and Overlap

This module formalizes the Minimum Common String Partition Problem (§2.4, `main.tex:151-157`)
and the block representation and overlap relations used in the dynamic programming model
(§3.1, `main.tex:163-177`) of Chromý and Sinnl (`arXiv:2110.05168`):

- Substrings `s[i:j]`, string relatedness (`StringsRelated`), partitions of a string into
  nonempty substrings (`StringPartition`), valid MCSP solutions (`CommonStringPartition`),
  the trivial length-1 solution, and the optimal MCSP objective value (`mcspOptVal`).
- Blocks `b = (k₁, k₂, len)` (`BlockSpec`), validity (`IsValidBlock`), the exact overlap
  condition (`BlocksOverlap`) and its equivalence with sharing a position in `s₁` or `s₂`.
- Computable enumeration `allBlocksGeTwo` of all valid blocks of length at least `2` with the
  exact `O(n^3)` cardinality bound (`6 * |B| ≤ (n - 1) * n * (2 * n - 1)` and `|B| ≤ n^3`).
- The exact soundness and completeness bridge between pairwise non-overlapping sets of blocks
  of length at least `2` and valid MCSP common string partitions.
-/

public section

namespace Papers.arxiv_2110_05168

/-! ## §2.4 Substrings, Related Strings, and Common String Partitions -/

section MCSPDefs

variable {α : Type*}

/-- Substring `s[i:j]` consisting of the symbols of `s` from index `i` (inclusive) to `j`
(exclusive) (`main.tex:153`). -/
@[expose]
def substring (s : List α) (i j : ℕ) : List α :=
  (s.drop i).take (j - i)

lemma substring_length {s : List α} {i j : ℕ} (hj : j ≤ s.length) :
    (substring s i j).length = j - i := by
  unfold substring
  rw [List.length_take, List.length_drop]
  omega

lemma substring_append_drop {s : List α} {i j : ℕ} (hij : i ≤ j) :
    substring s i j ++ s.drop j = s.drop i := by
  unfold substring
  have h1 : (s.drop i).take (j - i) ++ (s.drop i).drop (j - i) = s.drop i :=
    List.take_append_drop (j - i) (s.drop i)
  rw [List.drop_drop, Nat.add_sub_of_le hij] at h1
  exact h1

lemma substring_getElem {s : List α} {i j r : ℕ} (hj : j ≤ s.length) (hr : r < j - i) :
    (substring s i j)[r]'(by rw [substring_length hj]; exact hr) =
      s[i + r]'(by omega) := by
  simp [substring]

/-- Two strings `s₁, s₂` are related iff every symbol appears the same number of times in both
(`main.tex:155`), represented canonically as `List.Perm s₁ s₂`. -/
def StringsRelated (s₁ s₂ : List α) : Prop :=
  s₁.Perm s₂

lemma stringsRelated_iff_count [DecidableEq α] {s₁ s₂ : List α} :
    StringsRelated s₁ s₂ ↔ ∀ a : α, s₁.count a = s₂.count a :=
  List.perm_iff_count

lemma StringsRelated.length_eq {s₁ s₂ : List α} (h : StringsRelated s₁ s₂) :
    s₁.length = s₂.length :=
  List.Perm.length_eq h

lemma StringsRelated.refl (s : List α) : StringsRelated s s :=
  List.Perm.refl s

lemma StringsRelated.symm {s₁ s₂ : List α} (h : StringsRelated s₁ s₂) :
    StringsRelated s₂ s₁ :=
  List.Perm.symm h

/-- A partition of a string `s` into a sequence of non-overlapping nonempty substrings
(`main.tex:156`). -/
@[ext]
structure StringPartition (s : List α) where
  /-- Ordered list of contiguous substrings forming `s`. -/
  parts : List (List α)
  /-- Every substring in the partition is nonempty. -/
  nonempty_parts : ∀ p ∈ parts, p ≠ []
  /-- Concatenating the substrings recovers `s`. -/
  flatten_eq : parts.flatten = s

/-- A valid solution to the MCSP for `(s₁, s₂)` (`main.tex:156`): partitions of `s₁` and `s₂`
into non-overlapping nonempty substrings with identical multisets `P₁ = P₂`. -/
@[ext]
structure CommonStringPartition (s₁ s₂ : List α) where
  /-- Partition of the first input string `s₁`. -/
  p₁ : StringPartition s₁
  /-- Partition of the second input string `s₂`. -/
  p₂ : StringPartition s₂
  /-- The two partitions induce the same multiset of substrings (`P₁ = P₂`). -/
  multiset_eq : (p₁.parts : Multiset (List α)) = (p₂.parts : Multiset (List α))

namespace CommonStringPartition

/-- Objective value `|P₁| = |P₂|` of a valid MCSP solution (`main.tex:156`). -/
@[expose]
def size {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) : ℕ :=
  P.p₁.parts.length

lemma size_eq {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) :
    P.size = P.p₁.parts.length := by
  rfl

lemma size_eq_p₂ {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) :
    P.p₂.parts.length = P.size := by
  have h := congrArg Multiset.card P.multiset_eq
  simpa [size] using h.symm

private lemma flatten_map_singleton (s : List α) : (s.map (fun c ↦ [c])).flatten = s := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Every valid MCSP solution implies that `s₁` and `s₂` are related. -/
theorem stringsRelated {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) :
    StringsRelated s₁ s₂ := by
  have hperm : P.p₁.parts.Perm P.p₂.parts := Multiset.coe_eq_coe.mp P.multiset_eq
  have hflat : P.p₁.parts.flatten.Perm P.p₂.parts.flatten := hperm.flatten
  rwa [P.p₁.flatten_eq, P.p₂.flatten_eq] at hflat

/-- The trivial valid MCSP solution partitioning two related strings into length-1 substrings
(`main.tex:82`), of size `s₁.length`. -/
def trivial {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂) :
    CommonStringPartition s₁ s₂ where
  p₁ :=
    { parts := s₁.map (fun c ↦ [c])
      nonempty_parts := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
        exact List.cons_ne_nil c []
      flatten_eq := flatten_map_singleton s₁ }
  p₂ :=
    { parts := s₂.map (fun c ↦ [c])
      nonempty_parts := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
        exact List.cons_ne_nil c []
      flatten_eq := flatten_map_singleton s₂ }
  multiset_eq := Multiset.coe_eq_coe.mpr (hrel.map (fun c ↦ [c]))

@[simp]
lemma trivial_size {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂) :
    (trivial hrel).size = s₁.length := by
  simp [trivial, size]

lemma size_le_length {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) :
    P.size ≤ s₁.length := by
  have hlen : s₁.length = (P.p₁.parts.map List.length).sum := by
    calc s₁.length = P.p₁.parts.flatten.length := congrArg List.length P.p₁.flatten_eq.symm
      _ = (P.p₁.parts.map List.length).sum := List.length_flatten
  rw [hlen, size]
  have h1 : ∀ l ∈ P.p₁.parts, 1 ≤ l.length := fun l hl ↦
    List.length_pos_of_ne_nil (P.p₁.nonempty_parts l hl)
  generalize P.p₁.parts = ps at h1 ⊢
  induction ps with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := h1 a (List.mem_cons_self ..)
    have ht := ih (fun l hl ↦ h1 l (List.mem_cons_of_mem a hl))
    omega

end CommonStringPartition

/-- The minimum objective value of MCSP on two related strings `s₁, s₂` (`main.tex:156`). -/
noncomputable def mcspOptVal (s₁ s₂ : List α) (hrel : StringsRelated s₁ s₂) : ℕ := by
  classical
  exact Nat.find (⟨s₁.length, ⟨CommonStringPartition.trivial hrel, by simp⟩⟩ :
    ∃ k, ∃ P : CommonStringPartition s₁ s₂, P.size = k)

/-- There exists a valid MCSP solution achieving `mcspOptVal s₁ s₂ hrel`. -/
theorem exists_commonStringPartition_optVal {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂) :
    ∃ P : CommonStringPartition s₁ s₂, P.size = mcspOptVal s₁ s₂ hrel := by
  classical
  exact Nat.find_spec (⟨s₁.length, ⟨CommonStringPartition.trivial hrel, by simp⟩⟩ :
    ∃ k, ∃ P : CommonStringPartition s₁ s₂, P.size = k)

/-- Every valid MCSP solution has size at least `mcspOptVal s₁ s₂ hrel`. -/
theorem mcspOptVal_le {s₁ s₂ : List α} (hrel : StringsRelated s₁ s₂)
    (P : CommonStringPartition s₁ s₂) :
    mcspOptVal s₁ s₂ hrel ≤ P.size := by
  classical
  exact Nat.find_min' _ ⟨P, rfl⟩

/-- Optimality predicate for a `CommonStringPartition` (`main.tex:156`). -/
def CommonStringPartition.IsOptimal {s₁ s₂ : List α} (P : CommonStringPartition s₁ s₂) : Prop :=
  ∀ Q : CommonStringPartition s₁ s₂, P.size ≤ Q.size

theorem CommonStringPartition.isOptimal_iff_size_eq {s₁ s₂ : List α}
    (hrel : StringsRelated s₁ s₂) (P : CommonStringPartition s₁ s₂) :
    P.IsOptimal ↔ P.size = mcspOptVal s₁ s₂ hrel := by
  constructor
  · intro hopt
    obtain ⟨Q, hQ⟩ := exists_commonStringPartition_optVal hrel
    exact le_antisymm (hQ ▸ hopt Q) (mcspOptVal_le hrel P)
  · intro heq Q
    rw [heq]
    exact mcspOptVal_le hrel Q

end MCSPDefs

/-! ## §3.1 Blocks, Overlap Relation, and Block Enumeration -/

/-- A candidate block tuple `(k₁, k₂, len)` specifying a substring of length `len` starting at
index `k₁` in `s₁` and index `k₂` in `s₂` (`main.tex:165`). -/
@[ext]
structure BlockSpec where
  /-- Starting index `k^1` in `s₁`. -/
  k₁ : ℕ
  /-- Starting index `k^2` in `s₂`. -/
  k₂ : ℕ
  /-- Block length `t`. -/
  len : ℕ
  deriving DecidableEq, Repr

/-- Validity of a block `(k₁, k₂, len)` for `(s₁, s₂)` (`main.tex:165`):
`1 ≤ len`, `k₁ + len ≤ |s₁|`, `k₂ + len ≤ |s₂|`, and `s₁[k₁ : k₁+len] = s₂[k₂ : k₂+len]`. -/
@[expose]
def IsValidBlock {α : Type*} (s₁ s₂ : List α) (b : BlockSpec) : Prop :=
  1 ≤ b.len ∧ b.k₁ + b.len ≤ s₁.length ∧ b.k₂ + b.len ≤ s₂.length ∧
    substring s₁ b.k₁ (b.k₁ + b.len) = substring s₂ b.k₂ (b.k₂ + b.len)

instance instDecidableIsValidBlock {α : Type*} [DecidableEq α]
    (s₁ s₂ : List α) (b : BlockSpec) : Decidable (IsValidBlock s₁ s₂ b) :=
  show Decidable (1 ≤ b.len ∧ b.k₁ + b.len ≤ s₁.length ∧ b.k₂ + b.len ≤ s₂.length ∧
    substring s₁ b.k₁ (b.k₁ + b.len) = substring s₂ b.k₂ (b.k₂ + b.len)) from inferInstance

/-- Two blocks `b₁, b₂` overlap (`main.tex:166-169`) iff
`k₁¹ - t₂ < k₂¹ < k₁¹ + t₁` or `k₁² - t₂ < k₂² < k₁² + t₁` (in `ℤ`). -/
@[expose]
def BlocksOverlap (b₁ b₂ : BlockSpec) : Prop :=
  ((b₁.k₁ : ℤ) - b₂.len < b₂.k₁ ∧ (b₂.k₁ : ℤ) < b₁.k₁ + b₁.len) ∨
  ((b₁.k₂ : ℤ) - b₂.len < b₂.k₂ ∧ (b₂.k₂ : ℤ) < b₁.k₂ + b₁.len)

instance instDecidableBlocksOverlap (b₁ b₂ : BlockSpec) : Decidable (BlocksOverlap b₁ b₂) :=
  show Decidable
    (((b₁.k₁ : ℤ) - b₂.len < b₂.k₁ ∧ (b₂.k₁ : ℤ) < b₁.k₁ + b₁.len) ∨
     ((b₁.k₂ : ℤ) - b₂.len < b₂.k₂ ∧ (b₂.k₂ : ℤ) < b₁.k₂ + b₁.len)) from inferInstance

lemma BlocksOverlap.symm {b₁ b₂ : BlockSpec} (h : BlocksOverlap b₁ b₂) :
    BlocksOverlap b₂ b₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; omega

lemma blocksOverlap_self {b : BlockSpec} (hlen : 1 ≤ b.len) : BlocksOverlap b b := by
  left; omega

/-- Equivalence between the algebraic overlap condition (`main.tex:166-169`) and sharing at least
one index position in `s₁` or `s₂` (`main.tex:170`). -/
theorem blocksOverlap_iff_exists_pos {b₁ b₂ : BlockSpec}
    (h₁ : 1 ≤ b₁.len) (h₂ : 1 ≤ b₂.len) :
    BlocksOverlap b₁ b₂ ↔
      (∃ p : ℕ, (b₁.k₁ ≤ p ∧ p < b₁.k₁ + b₁.len) ∧ (b₂.k₁ ≤ p ∧ p < b₂.k₁ + b₂.len)) ∨
      (∃ p : ℕ, (b₁.k₂ ≤ p ∧ p < b₁.k₂ + b₁.len) ∧ (b₂.k₂ ≤ p ∧ p < b₂.k₂ + b₂.len)) := by
  unfold BlocksOverlap
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · left; refine ⟨max b₁.k₁ b₂.k₁, ?_, ?_⟩ <;> omega
    · right; refine ⟨max b₁.k₂ b₂.k₂, ?_, ?_⟩ <;> omega
  · rintro (⟨p, ⟨_, _⟩, ⟨_, _⟩⟩ | ⟨p, ⟨_, _⟩, ⟨_, _⟩⟩)
    · left; omega
    · right; omega

/-- Exact non-overlap characterization as disjointness of intervals in both strings. -/
lemma not_blocksOverlap_iff {b₁ b₂ : BlockSpec} :
    ¬ BlocksOverlap b₁ b₂ ↔
      (b₁.k₁ + b₁.len ≤ b₂.k₁ ∨ b₂.k₁ + b₂.len ≤ b₁.k₁) ∧
      (b₁.k₂ + b₁.len ≤ b₂.k₂ ∨ b₂.k₂ + b₂.len ≤ b₁.k₂) := by
  unfold BlocksOverlap
  omega

/-- All candidate block tuples of length at least `2` for strings of length `n`. -/
@[expose]
def allCandidateBlocksGeTwo (n : ℕ) : List BlockSpec :=
  (List.range (n - 1)).flatMap fun d ↦
    let len := d + 2
    let cnt := n + 1 - len
    (List.range cnt).flatMap fun k₁ ↦
      (List.range cnt).map fun k₂ ↦ ⟨k₁, k₂, len⟩

/-- Computable enumeration of the set `B` of all valid blocks of length at least `2` for
`(s₁, s₂)` (`main.tex:176, 269`). -/
@[expose]
def allBlocksGeTwo {α : Type*} [DecidableEq α] (s₁ s₂ : List α) : List BlockSpec :=
  (allCandidateBlocksGeTwo s₁.length).filter (fun b ↦ decide (IsValidBlock s₁ s₂ b))

lemma mem_allCandidateBlocksGeTwo_iff {n : ℕ} {b : BlockSpec} :
    b ∈ allCandidateBlocksGeTwo n ↔
      2 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n := by
  simp only [allCandidateBlocksGeTwo, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨d, hd, k₁, hk₁, k₂, hk₂, rfl⟩
    dsimp only at *
    omega
  · rintro ⟨hlen, hk₁, hk₂⟩
    refine ⟨b.len - 2, by omega, b.k₁, by omega, b.k₂, by omega, ?_⟩
    cases b
    dsimp only at *
    congr 1
    omega

lemma allCandidateBlocksGeTwo_nodup (n : ℕ) : (allCandidateBlocksGeTwo n).Nodup := by
  unfold allCandidateBlocksGeTwo
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro d _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro k₁ _
      exact List.Nodup.map (fun _ _ h ↦ by cases h; rfl) List.nodup_range
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b _ _ hab x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hab (congrArg BlockSpec.k₁ h).symm
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro d₁ d₂ _ _ hd x hx1 hx2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, h⟩
    have hlen := congrArg BlockSpec.len h
    dsimp only at hlen
    exact hd (by omega)

lemma allBlocksGeTwo_nodup {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    (allBlocksGeTwo s₁ s₂).Nodup :=
  (allCandidateBlocksGeTwo_nodup s₁.length).filter _

lemma mem_allBlocksGeTwo_iff {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hlen : s₁.length = s₂.length) {b : BlockSpec} :
    b ∈ allBlocksGeTwo s₁ s₂ ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len := by
  simp only [allBlocksGeTwo, List.mem_filter, mem_allCandidateBlocksGeTwo_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h2, _, _⟩, hval⟩
    exact ⟨hval, h2⟩
  · rintro ⟨hval, h2⟩
    refine ⟨⟨h2, hval.2.1, ?_⟩, hval⟩
    rw [hlen]
    exact hval.2.2.1

lemma allCandidateBlocksGeTwo_length (n : ℕ) :
    (allCandidateBlocksGeTwo n).length = ∑ m ∈ Finset.range n, m ^ 2 := by
  unfold allCandidateBlocksGeTwo
  rw [List.length_flatMap]
  have hstep : ((List.range (n - 1)).map fun d ↦
      ((List.range (n + 1 - (d + 2))).flatMap fun k₁ ↦
        (List.range (n + 1 - (d + 2))).map fun k₂ ↦ BlockSpec.mk k₁ k₂ (d + 2)).length).sum =
      ((List.range (n - 1)).map fun d ↦ (n - 1 - d) ^ 2).sum := by
    congr 1
    apply List.map_congr_left
    intro d _
    rw [List.length_flatMap]
    have hinner : ((List.range (n + 1 - (d + 2))).map fun k₁ ↦
        ((List.range (n + 1 - (d + 2))).map fun k₂ ↦ BlockSpec.mk k₁ k₂ (d + 2)).length).sum =
        ((List.range (n + 1 - (d + 2))).map fun _ ↦ n + 1 - (d + 2)).sum := by
      congr 1
      apply List.map_congr_left
      intro _ _
      simp
    rw [hinner, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, ← sq]
    congr 1
    omega
  rw [hstep]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : ∀ k, ((List.range k).map fun d ↦ (k - d) ^ 2).sum =
        ∑ j ∈ Finset.range (k + 1), j ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hmap : ((List.range k).map ((fun d ↦ (k + 1 - d) ^ 2) ∘ Nat.succ)) =
            (List.range k).map (fun d ↦ (k - d) ^ 2) := by
          apply List.map_congr_left
          intro d _
          simp only [Function.comp_apply, Nat.succ_sub_succ_eq_sub]
        rw [hmap, ih, Nat.sub_zero, Finset.sum_range_succ (n := k + 1), add_comm]
    exact h1 m

/-- Exact `O(n^3)` upper bound on the number of valid blocks of length at least `2`
(`main.tex:269`): `|B| ≤ ∑_{m < n} m^2 ≤ n^3`. -/
theorem allBlocksGeTwo_length_le_cube {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    (allBlocksGeTwo s₁ s₂).length ≤ s₁.length ^ 3 := by
  have hfilt : (allBlocksGeTwo s₁ s₂).length ≤ (allCandidateBlocksGeTwo s₁.length).length :=
    List.length_filter_le _ _
  rw [allCandidateBlocksGeTwo_length] at hfilt
  refine hfilt.trans ?_
  calc ∑ m ∈ Finset.range s₁.length, m ^ 2
      ≤ ∑ _m ∈ Finset.range s₁.length, s₁.length ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        have hlt : m < s₁.length := Finset.mem_range.mp hm
        exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) 2
    _ = s₁.length ^ 3 := by
        simp [pow_succ']

/-- Exact pyramidal bound `6 * |B| ≤ (n - 1) * n * (2 * n - 1)` for `n = |s₁|`. -/
theorem six_mul_allBlocksGeTwo_length_le {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    6 * (allBlocksGeTwo s₁ s₂).length ≤
      (s₁.length - 1) * s₁.length * (2 * s₁.length - 1) := by
  have hfilt : (allBlocksGeTwo s₁ s₂).length ≤ (allCandidateBlocksGeTwo s₁.length).length :=
    List.length_filter_le _ _
  rw [allCandidateBlocksGeTwo_length] at hfilt
  have hsum : ∀ n : ℕ, 6 * (∑ m ∈ Finset.range n, m ^ 2) = (n - 1) * n * (2 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ j =>
        have h1 : j + 1 - 1 = j := by omega
        have h2 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        have h3 : j + 1 + 1 - 1 = j + 1 := by omega
        have h4 : 2 * (j + 1 + 1) - 1 = 2 * j + 3 := by omega
        rw [h1, h2, h3, h4]
        ring
  calc 6 * (allBlocksGeTwo s₁ s₂).length
      ≤ 6 * ∑ m ∈ Finset.range s₁.length, m ^ 2 := Nat.mul_le_mul_left 6 hfilt
    _ = (s₁.length - 1) * s₁.length * (2 * s₁.length - 1) := hsum s₁.length

/-! ## Soundness and Completeness Bridge: Non-Overlapping Block Sets ↔ MCSP Partitions -/

section PartitionBridge

variable {α : Type*}

/-- Predicate that a list of `(start, len)` intervals is sorted in non-overlapping order inside
`[pos, n)`. -/
private def IntervalsDisjointSorted (pos n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => pos ≤ n
  | (k, t) :: rest => pos ≤ k ∧ 1 ≤ t ∧ k + t ≤ n ∧ IntervalsDisjointSorted (k + t) n rest

/-- Partition `s.drop pos` into the specified sorted disjoint intervals plus length-1 substrings on
all uncovered positions. -/
private def partitionFromIntervals (s : List α) (pos : ℕ) : List (ℕ × ℕ) → List (List α)
  | [] => (s.drop pos).map (fun c ↦ [c])
  | (k, t) :: rest =>
    (substring s pos k).map (fun c ↦ [c]) ++
    [substring s k (k + t)] ++
    partitionFromIntervals s (k + t) rest

/-- The list of single symbols in `s.drop pos` not covered by the sorted disjoint intervals. -/
private def uncoveredChars (s : List α) (pos : ℕ) : List (ℕ × ℕ) → List α
  | [] => s.drop pos
  | (k, t) :: rest => substring s pos k ++ uncoveredChars s (k + t) rest

private lemma partitionFromIntervals_flatten {s : List α} {pos : ℕ} {ivs : List (ℕ × ℕ)}
    (h : IntervalsDisjointSorted pos s.length ivs) :
    (partitionFromIntervals s pos ivs).flatten = s.drop pos := by
  induction ivs generalizing pos with
  | nil => exact CommonStringPartition.flatten_map_singleton (s.drop pos)
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    rcases h with ⟨hpk, ht, hkt, hrest⟩
    simp only [partitionFromIntervals, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, CommonStringPartition.flatten_map_singleton]
    rw [ih hrest, List.append_assoc, substring_append_drop (Nat.le_add_right k t),
      substring_append_drop hpk]

private lemma partitionFromIntervals_nonempty {s : List α} {pos : ℕ} {ivs : List (ℕ × ℕ)}
    (h : IntervalsDisjointSorted pos s.length ivs) :
    ∀ p ∈ partitionFromIntervals s pos ivs, p ≠ [] := by
  induction ivs generalizing pos with
  | nil =>
    intro p hp
    simp only [partitionFromIntervals, List.mem_map] at hp
    rcases hp with ⟨c, _, rfl⟩
    exact List.cons_ne_nil c []
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    rcases h with ⟨hpk, ht, hkt, hrest⟩
    intro p hp
    simp only [partitionFromIntervals, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨c, _, rfl⟩ | rfl) | hmem
    · exact List.cons_ne_nil c []
    · intro hempty
      have hlen := congrArg List.length hempty
      rw [substring_length hkt] at hlen
      simp only [List.length_nil] at hlen
      omega
    · exact ih hrest p hmem

private lemma partitionFromIntervals_length {s : List α} {pos : ℕ} {ivs : List (ℕ × ℕ)}
    (h : IntervalsDisjointSorted pos s.length ivs) :
    (partitionFromIntervals s pos ivs).length + (ivs.map Prod.snd).sum =
      (s.length - pos) + ivs.length := by
  induction ivs generalizing pos with
  | nil =>
    simp [partitionFromIntervals]
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    rcases h with ⟨hpk, ht, hkt, hrest⟩
    have hsub1 : (substring s pos k).length = k - pos := substring_length (by omega)
    have hih := ih hrest
    simp only [partitionFromIntervals, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons, hsub1]
    omega

private lemma partitionFromIntervals_multiset {s : List α} {pos : ℕ} {ivs : List (ℕ × ℕ)} :
    ((partitionFromIntervals s pos ivs) : Multiset (List α)) =
      ((ivs.map (fun iv ↦ substring s iv.1 (iv.1 + iv.2))) : Multiset (List α)) +
        (((uncoveredChars s pos ivs).map (fun c ↦ [c])) : Multiset (List α)) := by
  induction ivs generalizing pos with
  | nil => simp [partitionFromIntervals, uncoveredChars]
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    simp only [partitionFromIntervals, uncoveredChars, List.map_append, List.map_cons,
      ← Multiset.coe_add, ih]
    have hcons : ((substring s k (k + t) ::
        rest.map (fun iv ↦ substring s iv.1 (iv.1 + iv.2))) : Multiset (List α)) =
      (([substring s k (k + t)]) : Multiset (List α)) +
        ((rest.map (fun iv ↦ substring s iv.1 (iv.1 + iv.2))) : Multiset (List α)) := rfl
    rw [hcons]
    abel

private lemma drop_multiset_eq_covered_add_uncovered {s : List α} {pos : ℕ} {ivs : List (ℕ × ℕ)}
    (h : IntervalsDisjointSorted pos s.length ivs) :
    ((s.drop pos) : Multiset α) =
      (((ivs.map (fun iv ↦ substring s iv.1 (iv.1 + iv.2))).flatten) : Multiset α) +
        ((uncoveredChars s pos ivs) : Multiset α) := by
  induction ivs generalizing pos with
  | nil => simp [uncoveredChars]
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    rcases h with ⟨hpk, ht, hkt, hrest⟩
    have hsplit : s.drop pos = substring s pos k ++ substring s k (k + t) ++ s.drop (k + t) := by
      rw [List.append_assoc, substring_append_drop (Nat.le_add_right k t),
        substring_append_drop hpk]
    conv_lhs => rw [hsplit]
    simp only [uncoveredChars, List.map_cons, List.flatten_cons, ← Multiset.coe_add, ih hrest]
    abel

private lemma intervalsDisjointSorted_of_sorted {n : ℕ} {pos : ℕ} {ivs : List (ℕ × ℕ)}
    (hpos : pos ≤ n)
    (hge : ∀ iv ∈ ivs, pos ≤ iv.1 ∧ 1 ≤ iv.2 ∧ iv.1 + iv.2 ≤ n)
    (hsorted : ivs.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hdisj : ivs.Pairwise (fun a b ↦ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1)) :
    IntervalsDisjointSorted pos n ivs := by
  induction ivs generalizing pos with
  | nil => exact hpos
  | cons iv rest ih =>
    rcases iv with ⟨k, t⟩
    have hiv := hge (k, t) (List.mem_cons_self ..)
    refine ⟨hiv.1, hiv.2.1, hiv.2.2, ?_⟩
    rw [List.pairwise_cons] at hsorted hdisj
    refine ih hiv.2.2 ?_ hsorted.2 hdisj.2
    intro iv' hiv'
    have hiv'_ge := hge iv' (List.mem_cons_of_mem _ hiv')
    have hle := hsorted.1 iv' hiv'
    have hdj := hdisj.1 iv' hiv'
    refine ⟨?_, hiv'_ge.2.1, hiv'_ge.2.2⟩
    rcases hdj with h1 | h2
    · exact h1
    · omega

private lemma pairwise_symm_of_perm {β : Type*} {R : β → β → Prop}
    (hR : ∀ a b, R a b → R b a)
    {l₁ l₂ : List β} (hperm : l₁.Perm l₂) (h : l₁.Pairwise R) : l₂.Pairwise R :=
  (List.Perm.pairwise_iff (fun {_ _} hxy ↦ hR _ _ hxy) hperm).mp h

/-- Soundness of the block representation (`main.tex:214-222`): any pairwise non-overlapping list
of valid blocks of length at least `2` for related strings `(s₁, s₂)` extends to a valid
`CommonStringPartition s₁ s₂` of size `|s₁| + |L| - ∑_{b ∈ L} b.len`. -/
theorem commonStringPartitionOfBlocks_exists {s₁ s₂ : List α}
    (hrel : StringsRelated s₁ s₂) (L : List BlockSpec)
    (hvalid : ∀ b ∈ L, IsValidBlock s₁ s₂ b)
    (hdisj : L.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂)) :
    ∃ P : CommonStringPartition s₁ s₂,
      P.size + (L.map BlockSpec.len).sum = s₁.length + L.length ∧
      (∀ b ∈ L, substring s₁ b.k₁ (b.k₁ + b.len) ∈ P.p₁.parts) := by
  let L₁ := L.mergeSort (fun a b ↦ decide (a.k₁ ≤ b.k₁))
  let L₂ := L.mergeSort (fun a b ↦ decide (a.k₂ ≤ b.k₂))
  have hperm₁ : L₁.Perm L := List.mergeSort_perm L _
  have hperm₂ : L₂.Perm L := List.mergeSort_perm L _
  have hsymm : ∀ b₁ b₂ : BlockSpec, ¬ BlocksOverlap b₁ b₂ → ¬ BlocksOverlap b₂ b₁ :=
    fun _ _ h h' ↦ h h'.symm
  have hdisj₁ : L₁.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂) :=
    pairwise_symm_of_perm hsymm hperm₁.symm hdisj
  have hdisj₂ : L₂.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂) :=
    pairwise_symm_of_perm hsymm hperm₂.symm hdisj
  have hval₁ : ∀ b ∈ L₁, IsValidBlock s₁ s₂ b := fun b hb ↦ hvalid b (hperm₁.subset hb)
  have hval₂ : ∀ b ∈ L₂, IsValidBlock s₁ s₂ b := fun b hb ↦ hvalid b (hperm₂.subset hb)
  have hsort₁ : L₁.Pairwise (fun a b ↦ a.k₁ ≤ b.k₁) := by
    have hs := List.pairwise_mergeSort (le := fun a b : BlockSpec ↦ decide (a.k₁ ≤ b.k₁))
      (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total a.k₁ b.k₁ with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h)
      L
    exact hs.imp (fun h ↦ of_decide_eq_true h)
  have hsort₂ : L₂.Pairwise (fun a b ↦ a.k₂ ≤ b.k₂) := by
    have hs := List.pairwise_mergeSort (le := fun a b : BlockSpec ↦ decide (a.k₂ ≤ b.k₂))
      (fun a b c hab hbc ↦ decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total a.k₂ b.k₂ with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h)
      L
    exact hs.imp (fun h ↦ of_decide_eq_true h)
  let ivs₁ : List (ℕ × ℕ) := L₁.map (fun b ↦ (b.k₁, b.len))
  let ivs₂ : List (ℕ × ℕ) := L₂.map (fun b ↦ (b.k₂, b.len))
  have hivs₁ : IntervalsDisjointSorted 0 s₁.length ivs₁ := by
    refine intervalsDisjointSorted_of_sorted (Nat.zero_le _) ?_ ?_ ?_
    · intro iv hiv
      rcases List.mem_map.mp hiv with ⟨b, hb, rfl⟩
      have hv := hval₁ b hb
      exact ⟨Nat.zero_le _, hv.1, hv.2.1⟩
    · exact List.pairwise_map.mpr hsort₁
    · refine List.pairwise_map.mpr ?_
      refine List.Pairwise.imp ?_ hdisj₁
      intro a b hno
      exact (not_blocksOverlap_iff.mp hno).1
  have hivs₂ : IntervalsDisjointSorted 0 s₂.length ivs₂ := by
    refine intervalsDisjointSorted_of_sorted (Nat.zero_le _) ?_ ?_ ?_
    · intro iv hiv
      rcases List.mem_map.mp hiv with ⟨b, hb, rfl⟩
      have hv := hval₂ b hb
      exact ⟨Nat.zero_le _, hv.1, hv.2.2.1⟩
    · exact List.pairwise_map.mpr hsort₂
    · refine List.pairwise_map.mpr ?_
      refine List.Pairwise.imp ?_ hdisj₂
      intro a b hno
      exact (not_blocksOverlap_iff.mp hno).2
  have hblocks_ms :
      ((ivs₁.map (fun iv ↦ substring s₁ iv.1 (iv.1 + iv.2))) : Multiset (List α)) =
      ((ivs₂.map (fun iv ↦ substring s₂ iv.1 (iv.1 + iv.2))) : Multiset (List α)) := by
    have h1 : ivs₁.map (fun iv ↦ substring s₁ iv.1 (iv.1 + iv.2)) =
        L₁.map (fun b ↦ substring s₁ b.k₁ (b.k₁ + b.len)) := by
      simp [ivs₁, List.map_map]
    have h2 : ivs₂.map (fun iv ↦ substring s₂ iv.1 (iv.1 + iv.2)) =
        L₂.map (fun b ↦ substring s₂ b.k₂ (b.k₂ + b.len)) := by
      simp [ivs₂, List.map_map]
    have h3 : L₂.map (fun b ↦ substring s₂ b.k₂ (b.k₂ + b.len)) =
        L₂.map (fun b ↦ substring s₁ b.k₁ (b.k₁ + b.len)) := by
      apply List.map_congr_left
      intro b hb
      exact (hval₂ b hb).2.2.2.symm
    rw [h1, h2, h3]
    exact Multiset.coe_eq_coe.mpr ((hperm₁.trans hperm₂.symm).map _)
  have hflat_ms :
      (((ivs₁.map (fun iv ↦ substring s₁ iv.1 (iv.1 + iv.2))).flatten) : Multiset α) =
      (((ivs₂.map (fun iv ↦ substring s₂ iv.1 (iv.1 + iv.2))).flatten) : Multiset α) := by
    exact Multiset.coe_eq_coe.mpr (Multiset.coe_eq_coe.mp hblocks_ms).flatten
  have huncov_ms :
      ((uncoveredChars s₁ 0 ivs₁) : Multiset α) = ((uncoveredChars s₂ 0 ivs₂) : Multiset α) := by
    have hs1 := drop_multiset_eq_covered_add_uncovered hivs₁
    have hs2 := drop_multiset_eq_covered_add_uncovered hivs₂
    simp only [List.drop_zero] at hs1 hs2
    have hrel_ms : (s₁ : Multiset α) = (s₂ : Multiset α) := Multiset.coe_eq_coe.mpr hrel
    rw [hs1, hs2, hflat_ms] at hrel_ms
    exact add_left_cancel hrel_ms
  let P : CommonStringPartition s₁ s₂ :=
    { p₁ :=
        { parts := partitionFromIntervals s₁ 0 ivs₁
          nonempty_parts := partitionFromIntervals_nonempty hivs₁
          flatten_eq := by simpa using partitionFromIntervals_flatten hivs₁ }
      p₂ :=
        { parts := partitionFromIntervals s₂ 0 ivs₂
          nonempty_parts := partitionFromIntervals_nonempty hivs₂
          flatten_eq := by simpa using partitionFromIntervals_flatten hivs₂ }
      multiset_eq := by
        rw [partitionFromIntervals_multiset, partitionFromIntervals_multiset, hblocks_ms]
        congr 1
        exact Multiset.coe_eq_coe.mpr ((Multiset.coe_eq_coe.mp huncov_ms).map (fun c ↦ [c])) }
  refine ⟨P, ?_, ?_⟩
  · have hlen := partitionFromIntervals_length hivs₁
    simp only [Nat.sub_zero] at hlen
    have hmap_len : ivs₁.map Prod.snd = L₁.map BlockSpec.len := by
      simp [ivs₁, List.map_map]
    have hsum_eq : (L₁.map BlockSpec.len).sum = (L.map BlockSpec.len).sum :=
      (hperm₁.map BlockSpec.len).sum_eq
    have hlen_eq : ivs₁.length = L.length := by
      simp [ivs₁, hperm₁.length_eq]
    rw [hmap_len, hsum_eq, hlen_eq] at hlen
    exact hlen
  · intro b hb
    have hb₁ : b ∈ L₁ := hperm₁.symm.subset hb
    have hmem_ms : substring s₁ b.k₁ (b.k₁ + b.len) ∈
        ((partitionFromIntervals s₁ 0 ivs₁) : Multiset (List α)) := by
      rw [partitionFromIntervals_multiset]
      apply Multiset.mem_add.mpr
      left
      rw [Multiset.mem_coe, List.mem_map]
      exact ⟨(b.k₁, b.len), List.mem_map.mpr ⟨b, hb₁, rfl⟩, rfl⟩
    exact Multiset.mem_coe.mp hmem_ms

/-- Starting offset of part `r` in a list of substrings `parts`. -/
private def partStart (parts : List (List α)) (r : ℕ) : ℕ :=
  (parts.take r).flatten.length

private lemma substring_flatten_partStart (parts : List (List α)) (r : ℕ) (hr : r < parts.length) :
    substring parts.flatten (partStart parts r) (partStart parts r + parts[r].length) =
      parts[r] := by
  have hsplit : parts = parts.take r ++ parts[r] :: parts.drop (r + 1) := by
    have h1 := List.take_append_drop r parts
    have h2 : parts.drop r = parts[r] :: parts.drop (r + 1) := List.drop_eq_getElem_cons hr
    rw [h2] at h1
    exact h1.symm
  have hflat : parts.flatten =
      (parts.take r).flatten ++ parts[r] ++ (parts.drop (r + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  unfold substring partStart
  rw [hflat, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

private lemma partStart_add_le {parts : List (List α)} {r₁ r₂ : ℕ}
    (hlt : r₁ < r₂) (hr₂ : r₂ < parts.length) :
    partStart parts r₁ + parts[r₁].length ≤ partStart parts r₂ := by
  unfold partStart
  have htake : parts.take r₂ = parts.take r₁ ++ parts[r₁] :: (parts.take r₂).drop (r₁ + 1) := by
    have h1 : r₁ < (parts.take r₂).length := by
      rw [List.length_take]; omega
    have h2 := List.take_append_drop r₁ (parts.take r₂)
    have h3 : (parts.take r₂).drop r₁ =
        (parts.take r₂)[r₁] :: (parts.take r₂).drop (r₁ + 1) := List.drop_eq_getElem_cons h1
    rw [h3, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.getElem_take] at h2
    exact h2.symm
  rw [htake, List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
  omega

private lemma partStart_add_le_flatten {parts : List (List α)} {r : ℕ} (hr : r < parts.length) :
    partStart parts r + parts[r].length ≤ parts.flatten.length := by
  unfold partStart
  have hsplit : parts = parts.take r ++ parts[r] :: parts.drop (r + 1) := by
    have h1 := List.take_append_drop r parts
    rw [List.drop_eq_getElem_cons hr] at h1
    exact h1.symm
  conv_rhs => rw [hsplit]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

/-- Completeness of the block representation (`main.tex:224`): every valid MCSP partition
`P : CommonStringPartition s₁ s₂` corresponds to a pairwise non-overlapping list `L` of valid
blocks of length at least `2` with `P.size + ∑_{b ∈ L} b.len = |s₁| + |L|`. -/
theorem exists_blocks_of_commonStringPartition {s₁ s₂ : List α}
    (P : CommonStringPartition s₁ s₂) :
    ∃ L : List BlockSpec,
      (∀ b ∈ L, IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len) ∧
      L.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂) ∧
      P.size + (L.map BlockSpec.len).sum = s₁.length + L.length := by
  have hperm : P.p₁.parts.Perm P.p₂.parts := Multiset.coe_eq_coe.mp P.multiset_eq
  let m := P.p₁.parts.length
  have hm2 : P.p₂.parts.length = m := hperm.length_eq.symm
  let f₁ : Fin m → List α := fun r ↦ P.p₁.parts[r.1]
  let f₂ : Fin m → List α := fun r ↦ P.p₂.parts[r.1]'(by omega)
  have hofFn : (List.ofFn f₁).Perm (List.ofFn f₂) := by
    have h1 : List.ofFn f₁ = P.p₁.parts := List.ofFn_getElem (xs := P.p₁.parts)
    have h2 : List.ofFn f₂ = P.p₂.parts := by
      refine List.ext_getElem (by simp [hm2]) ?_
      intro i h1i h2i
      simp [f₂]
    rw [h1, h2]
    exact hperm
  obtain ⟨e, he⟩ := List.Perm.exists_equiv_ofFn hofFn
  let mkBlock (r : Fin m) : BlockSpec :=
    ⟨partStart P.p₁.parts r.1, partStart P.p₂.parts (e r).1, P.p₁.parts[r.1].length⟩
  let bigIdx : List (Fin m) :=
    (List.finRange m).filter (fun r ↦ decide (2 ≤ P.p₁.parts[r.1].length))
  let L : List BlockSpec := bigIdx.map mkBlock
  have hmkValid : ∀ r : Fin m, IsValidBlock s₁ s₂ (mkBlock r) := by
    intro r
    have hne : P.p₁.parts[r.1] ≠ [] := P.p₁.nonempty_parts _ (List.getElem_mem r.2)
    have hpos : 1 ≤ P.p₁.parts[r.1].length := List.length_pos_of_ne_nil hne
    have her2 : (e r).1 < P.p₂.parts.length := by omega
    have hget : P.p₁.parts[r.1] = P.p₂.parts[(e r).1]'her2 := he r
    have hlen1 : partStart P.p₁.parts r.1 + P.p₁.parts[r.1].length ≤ s₁.length := by
      have h := partStart_add_le_flatten r.2
      rwa [P.p₁.flatten_eq] at h
    have hlen2 : partStart P.p₂.parts (e r).1 + P.p₁.parts[r.1].length ≤ s₂.length := by
      have h := partStart_add_le_flatten her2
      rw [P.p₂.flatten_eq, ← hget] at h
      exact h
    have hsub1 : substring s₁ (partStart P.p₁.parts r.1)
        (partStart P.p₁.parts r.1 + P.p₁.parts[r.1].length) = P.p₁.parts[r.1] := by
      have h := substring_flatten_partStart P.p₁.parts r.1 r.2
      rwa [P.p₁.flatten_eq] at h
    have hsub2 : substring s₂ (partStart P.p₂.parts (e r).1)
        (partStart P.p₂.parts (e r).1 + P.p₁.parts[r.1].length) = P.p₁.parts[r.1] := by
      have h := substring_flatten_partStart P.p₂.parts (e r).1 her2
      rw [P.p₂.flatten_eq, ← hget] at h
      exact h
    refine ⟨hpos, hlen1, hlen2, ?_⟩
    dsimp [mkBlock]
    rw [hsub1, hsub2]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩
    have h2 : 2 ≤ P.p₁.parts[r.1].length := of_decide_eq_true (List.mem_filter.mp hr).2
    exact ⟨hmkValid r, h2⟩
  · refine List.pairwise_map.mpr ?_
    have hnd : bigIdx.Pairwise (· ≠ ·) := (List.nodup_finRange m).filter _
    refine List.Pairwise.imp ?_ hnd
    intro r₁ r₂ hne
    rw [not_blocksOverlap_iff]
    constructor
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · left; exact partStart_add_le hlt r₂.2
      · right; exact partStart_add_le hgt r₁.2
    · have hne' : e r₁ ≠ e r₂ := fun h ↦ hne (e.injective h)
      have her1 : (e r₁).1 < P.p₂.parts.length := by omega
      have her2 : (e r₂).1 < P.p₂.parts.length := by omega
      have hget₁ : P.p₁.parts[r₁.1].length = (P.p₂.parts[(e r₁).1]'her1).length :=
        congrArg List.length (he r₁)
      have hget₂ : P.p₁.parts[r₂.1].length = (P.p₂.parts[(e r₂).1]'her2).length :=
        congrArg List.length (he r₂)
      dsimp [mkBlock]
      rw [hget₁, hget₂]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
      · left; exact partStart_add_le hlt her2
      · right; exact partStart_add_le hgt her1
  · have hsum_all : (∑ r : Fin m, P.p₁.parts[r.1].length) = s₁.length := by
      have h1 : s₁.length = (P.p₁.parts.map List.length).sum := by
        calc s₁.length = P.p₁.parts.flatten.length := congrArg List.length P.p₁.flatten_eq.symm
          _ = (P.p₁.parts.map List.length).sum := List.length_flatten
      rw [h1, ← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [m]) ?_
      intro i hi1 hi2
      simp
    have hbig_sum : (L.map BlockSpec.len).sum =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length),
          P.p₁.parts[r.1].length := by
      simp only [L, bigIdx, List.map_map]
      have hcomp : BlockSpec.len ∘ mkBlock = fun r : Fin m ↦ P.p₁.parts[r.1].length := rfl
      rw [hcomp]
      have hperm_fin : (Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)).toList.Perm
          ((List.finRange m).filter (fun r ↦ decide (2 ≤ P.p₁.parts[r.1].length))) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          ((List.nodup_finRange m).filter _)]
        intro r
        simp
      have hsum_toList :
          (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length),
            P.p₁.parts[r.1].length) =
          (((Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)).toList).map
            (fun r : Fin m ↦ P.p₁.parts[r.1].length)).sum := by
        exact (Finset.sum_map_toList _ _).symm
      rw [hsum_toList]
      exact (hperm_fin.symm.map (fun r : Fin m ↦ P.p₁.parts[r.1].length)).sum_eq
    have hbig_len : L.length =
        (Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)).card := by
      simp only [L, bigIdx, List.length_map]
      have hperm_fin : (Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)).toList.Perm
          ((List.finRange m).filter (fun r ↦ decide (2 ≤ P.p₁.parts[r.1].length))) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          ((List.nodup_finRange m).filter _)]
        intro r
        simp
      rw [← hperm_fin.length_eq, Finset.length_toList]
    let Sbig := Finset.univ.filter (fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)
    let Sone := Finset.univ.filter (fun r : Fin m ↦ ¬ 2 ≤ P.p₁.parts[r.1].length)
    have hpart_sum : s₁.length = (∑ r ∈ Sbig, P.p₁.parts[r.1].length) +
        (∑ r ∈ Sone, P.p₁.parts[r.1].length) := by
      rw [← hsum_all, Finset.sum_filter_add_sum_filter_not]
    have hpart_card : P.size = Sbig.card + Sone.card := by
      change m = Sbig.card + Sone.card
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun r : Fin m ↦ 2 ≤ P.p₁.parts[r.1].length)
      simpa [Sbig, Sone] using hc.symm
    have hsone_eq : ∑ r ∈ Sone, P.p₁.parts[r.1].length = Sone.card := by
      have heq : ∀ r ∈ Sone, P.p₁.parts[r.1].length = 1 := by
        intro r hr
        have hlt2 : ¬ 2 ≤ P.p₁.parts[r.1].length := (Finset.mem_filter.mp hr).2
        have hpos : 1 ≤ P.p₁.parts[r.1].length :=
          List.length_pos_of_ne_nil (P.p₁.nonempty_parts _ (List.getElem_mem r.2))
        omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hbig_sum, hbig_len, hpart_sum, hpart_card, hsone_eq]
    dsimp only [Sbig]
    omega

end PartitionBridge

end Papers.arxiv_2110_05168
