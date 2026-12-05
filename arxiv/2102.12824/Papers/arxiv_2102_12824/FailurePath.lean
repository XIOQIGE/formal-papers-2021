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
public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2102_12824.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Interval.Finset.Nat

/-!
# Failure Paths, Auxiliary Sets `I_k(m)`, and `up(u)`

Core combinatorial machinery of `arXiv:2102.12824`, Section 3 ("Computing HOG in linear time"):

* Equation (1) (`main.tex:153`): `properPrefixSet P u` (`R(u)`), the finset of pattern indices
  `i : Fin P.length` for which `u` is a proper prefix of `P[i]`.
* The Aho–Corasick failure path `(v₀, v₁, …, v_l)` (`failurePath P u`) built directly on
  `Cslib.Algorithms.Lean.AhoCorasick.failure`, proved to enumerate all proper suffixes of `u` that
  are Aho–Corasick trie nodes in strictly decreasing length order.
* Recursive auxiliary sets `I_k(m)` (`auxSet P u k m`, `main.tex:170-173`).
* **Lemma 1** (`lem:overlapcondition`, `main.tex:161-164`): under the standing prefix-free /
  substring-free hypothesis (`main.tex:148`), `v_k` (`0 < k ≤ l`) is the longest overlap from
  `s_i` to `s_j` iff `j ∈ I_k(0) = R(v_k) \ R(v_{k-1}) \ … \ R(v₀)`. Moreover, unconditionally for
  any `P`, `I_k(0)` is nonempty iff `v_k` is the longest overlap from `s_i` to some `s_j`.
* Equation (2) (`eq:Ik`, `main.tex:178`):
  `|I_k(0)| = |R(v_k)| - ∑_{m=0}^{k-1} |I_k(m+1) ∩ R(v_m)|`.
* **Definition 3** (`main.tex:184-186`): `up P u` (`up(u)`), the first trie ancestor of `u`
  (other than `u`) on the failure path from `u` to the root (`none` at `[]`).
* **Lemma 2** (`lem:caseanalysis`, `main.tex:198-201`): for `0 ≤ m < k ≤ l`,
  `|I_k(m+1) ∩ R(v_m)| = |R(v_m)|` if `up(v_m) = v_k`, and `0` otherwise.
* **Theorem 1** (`thm:Ik`, `main.tex:234-237`): for `0 < k ≤ l`,
  `|I_k(0)| = |R(v_k)| - ∑_{0 ≤ m < k, up(v_m) = v_k} |R(v_m)|`.
* Equation (3) (`eq:upborder`, `main.tex:245`): for every `s ∈ P` and `1 ≤ ℓ ≤ |s|`,
  `up P (s.take ℓ) = some (s.take (KMP.borderLen s ℓ))`.

## Main definitions

* `Papers.«arxiv-2102.12824».properPrefixSet`
* `Papers.«arxiv-2102.12824».failurePath`
* `Papers.«arxiv-2102.12824».auxSet`
* `Papers.«arxiv-2102.12824».up`

## Main results

* `Papers.«arxiv-2102.12824».lemma_overlapCondition` (**Lemma 1**)
* `Papers.«arxiv-2102.12824».auxSet_zero_nonempty_iff_exists_longestOverlap`
* `Papers.«arxiv-2102.12824».card_auxSet_zero_eq` (Equation (2))
* `Papers.«arxiv-2102.12824».lemma_caseAnalysis` (**Lemma 2**)
* `Papers.«arxiv-2102.12824».theorem_Ik` (**Theorem 1**)
* `Papers.«arxiv-2102.12824».up_take_eq_borderLen` (Equation (3))
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.Lean.KMP

variable {α : Type*} [DecidableEq α]

/-! ## Equation (1): `R(u)` -/

/-- Equation (1) (`main.tex:153`): `R(u) = {i ∈ Fin |P| | u is a proper prefix of s_i}`. -/
def properPrefixSet (P : List (List α)) (u : List α) : Finset (Fin P.length) :=
  Finset.univ.filter fun i => IsProperPrefix u P[i]

/-- Membership characterization of `properPrefixSet`. -/
theorem mem_properPrefixSet_iff {P : List (List α)} {u : List α} {i : Fin P.length} :
    i ∈ properPrefixSet P u ↔ IsProperPrefix u P[i] := by
  simp only [properPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Antitonicity: if `u` is a prefix of `v`, then `R(v) ⊆ R(u)`. -/
theorem properPrefixSet_subset_of_prefix {P : List (List α)} {u v : List α} (huv : u <+: v) :
    properPrefixSet P v ⊆ properPrefixSet P u := by
  intro i hi
  exact mem_properPrefixSet_iff.mpr ((mem_properPrefixSet_iff.mp hi).of_prefix huv)

/-- Under `IsPrefixFree P` (in particular `IsSubstringFree P`, `main.tex:148, 155`),
`R(s_i) = ∅` for every `s_i ∈ P`. -/
theorem properPrefixSet_eq_empty_of_isPrefixFree {P : List (List α)} (hpf : IsPrefixFree P)
    (i : Fin P.length) : properPrefixSet P P[i] = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  exact hpf P[i] (List.getElem_mem _) P[j] (List.getElem_mem _) (mem_properPrefixSet_iff.mp hj)

/-- Corollary under the Section 3 standing assumption `IsSubstringFree P` (`main.tex:148`). -/
theorem properPrefixSet_eq_empty_of_isSubstringFree {P : List (List α)}
    (hsf : IsSubstringFree P) (i : Fin P.length) : properPrefixSet P P[i] = ∅ :=
  properPrefixSet_eq_empty_of_isPrefixFree hsf.isPrefixFree i

/-! ## Aho–Corasick failure path `(v₀, v₁, …, v_l)` -/

/-- The Aho–Corasick failure path `(v₀, v₁, …, v_l)` starting at `u` and following `failure P`
repeatedly until reaching the root `[]` (`main.tex:157`). -/
def failurePath (P : List (List α)) (u : List α) : List (List α) :=
  match u with
  | [] => [[]]
  | a :: as => (a :: as) :: failurePath P (failure P (a :: as))
termination_by u.length
decreasing_by exact length_failure_lt P (List.cons_ne_nil a as)

/-- `failurePath P [] = [[]]`. -/
@[simp]
theorem failurePath_nil (P : List (List α)) : failurePath P [] = [[]] := by
  rw [failurePath]

/-- Unfolding equation for nonempty `u`. -/
theorem failurePath_of_ne_nil (P : List (List α)) {u : List α} (hu : u ≠ []) :
    failurePath P u = u :: failurePath P (failure P u) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a as => rw [failurePath]

/-- `failurePath P u` is always nonempty. -/
theorem failurePath_ne_nil (P : List (List α)) (u : List α) : failurePath P u ≠ [] := by
  by_cases hu : u = []
  · simp [hu]
  · rw [failurePath_of_ne_nil P hu]; exact List.cons_ne_nil _ _

/-- Positive length of `failurePath P u`. -/
theorem failurePath_length_pos (P : List (List α)) (u : List α) :
    0 < (failurePath P u).length :=
  List.length_pos_iff.mpr (failurePath_ne_nil P u)

/-- The starting node `v₀` of `failurePath P u` is `u`. -/
theorem failurePath_getElem_zero (P : List (List α)) (u : List α) :
    (failurePath P u)[0]'(failurePath_length_pos P u) = u := by
  by_cases hu : u = []
  · subst hu; simp
  · simp [failurePath_of_ne_nil P hu]

/-- Step relation along `failurePath`: `v_{k+1} = failure P v_k`. -/
theorem failurePath_getElem_succ (P : List (List α)) (u : List α) {k : ℕ}
    (hk : k + 1 < (failurePath P u).length) :
    (failurePath P u)[k + 1]'hk =
      failure P ((failurePath P u)[k]'(Nat.lt_of_succ_lt hk)) := by
  induction hn : u.length using Nat.strongRecOn generalizing u k with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu; simp at hk
    · have hk' : k + 1 < (u :: failurePath P (failure P u)).length := by
        simpa [failurePath_of_ne_nil P hu] using hk
      have h1 : (failurePath P u)[k + 1]'hk =
          (u :: failurePath P (failure P u))[k + 1]'hk' := by
        simp [failurePath_of_ne_nil P hu]
      have h2 : (failurePath P u)[k]'(Nat.lt_of_succ_lt hk) =
          (u :: failurePath P (failure P u))[k]'(Nat.lt_of_succ_lt hk') := by
        simp [failurePath_of_ne_nil P hu]
      rw [h1, h2]
      cases k with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact failurePath_getElem_zero P (failure P u)
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
        exact ih (failure P u).length hlt (failure P u) (by simpa using hk') rfl

/-- Dropping `m` nodes from `failurePath P u` yields `failurePath P v_m`. -/
theorem failurePath_drop (P : List (List α)) (u : List α) {m : ℕ}
    (hm : m < (failurePath P u).length) :
    (failurePath P u).drop m = failurePath P ((failurePath P u)[m]'hm) := by
  induction hn : u.length using Nat.strongRecOn generalizing u m with
  | ind n ih =>
    cases m with
    | zero =>
      simp only [List.drop_zero, failurePath_getElem_zero]
    | succ m' =>
      by_cases hu : u = []
      · subst hu; simp at hm
      · have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
        have hm' : m' < (failurePath P (failure P u)).length := by
          simpa [failurePath_of_ne_nil P hu] using hm
        have hstep := ih (failure P u).length hlt (failure P u) hm' rfl
        simpa [failurePath_of_ne_nil P hu] using hstep

/-- Every node on `failurePath P u` at a strictly positive index is an Aho–Corasick trie node. -/
theorem isNode_of_mem_failurePath_tail (P : List (List α)) (u : List α) {w : List α}
    (hw : w ∈ (failurePath P u).tail) : IsNode P w := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu; simp at hw
    · rw [failurePath_of_ne_nil P hu, List.tail_cons] at hw
      by_cases hf : failure P u = []
      · rw [hf, failurePath_nil, List.mem_singleton] at hw
        exact hw ▸ isNode_nil P
      · rw [failurePath_of_ne_nil P hf, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact isNode_failure P u
        · have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
          exact ih (failure P u).length hlt (failure P u)
            (by rw [failurePath_of_ne_nil P hf, List.tail_cons]; exact hw') rfl

/-- The last node `v_l` of `failurePath P u` is the root `[]`. -/
theorem failurePath_getLast (P : List (List α)) (u : List α) :
    (failurePath P u).getLast (failurePath_ne_nil P u) = [] := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu; simp
    · have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
      have hne := failurePath_ne_nil P (failure P u)
      have hlast := ih (failure P u).length hlt (failure P u) rfl
      simpa [failurePath_of_ne_nil P hu, List.getLast_cons hne] using hlast

/-- Non-final nodes on `failurePath P u` are nonempty. -/
theorem failurePath_getElem_ne_nil (P : List (List α)) (u : List α) {k : ℕ}
    (hk : k + 1 < (failurePath P u).length) :
    (failurePath P u)[k]'(Nat.lt_of_succ_lt hk) ≠ [] := by
  induction hn : u.length using Nat.strongRecOn generalizing u k with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu; simp at hk
    · cases k with
      | zero =>
        rw [failurePath_getElem_zero]; exact hu
      | succ k' =>
        have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
        have hk' : k' + 1 < (failurePath P (failure P u)).length := by
          simpa [failurePath_of_ne_nil P hu] using hk
        have h := ih (failure P u).length hlt (failure P u) hk' rfl
        simpa [failurePath_of_ne_nil P hu] using h

/-- Strict length decrease along `failurePath`: `m < k → |v_k| < |v_m|`. -/
theorem failurePath_length_strictAnti (P : List (List α)) (u : List α) {m k : ℕ}
    (hmk : m < k) (hk : k < (failurePath P u).length) :
    ((failurePath P u)[k]'hk).length < ((failurePath P u)[m]'(lt_trans hmk hk)).length := by
  induction k with
  | zero => omega
  | succ k' ih =>
    have hstep : ((failurePath P u)[k' + 1]'hk).length <
        ((failurePath P u)[k']'(Nat.lt_of_succ_lt hk)).length := by
      rw [failurePath_getElem_succ P u hk]
      exact length_failure_lt P (failurePath_getElem_ne_nil P u hk)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmk) with hlt | rfl
    · exact lt_trans hstep (ih hlt (Nat.lt_of_succ_lt hk))
    · exact hstep

/-- Every later node on `failurePath` is a suffix of every earlier node. -/
theorem failurePath_suffix_of_le (P : List (List α)) (u : List α) {m k : ℕ}
    (hmk : m ≤ k) (hk : k < (failurePath P u).length) :
    (failurePath P u)[k]'hk <:+ (failurePath P u)[m]'(Nat.lt_of_le_of_lt hmk hk) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact List.suffix_rfl
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
    · exact List.suffix_rfl
    · have h1 : (failurePath P u)[k' + 1]'hk <:+
          (failurePath P u)[k']'(Nat.lt_of_succ_lt hk) := by
        rw [failurePath_getElem_succ P u hk]
        exact failure_suffix P _
      exact h1.trans (ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hk))

/-- Every strictly later node on `failurePath` is a proper suffix of every earlier node. -/
theorem failurePath_properSuffix_of_lt (P : List (List α)) (u : List α) {m k : ℕ}
    (hmk : m < k) (hk : k < (failurePath P u).length) :
    IsProperSuffix ((failurePath P u)[k]'hk)
      ((failurePath P u)[m]'(lt_trans hmk hk)) :=
  isProperSuffix_iff_length_lt.mpr
    ⟨failurePath_suffix_of_le P u hmk.le hk, failurePath_length_strictAnti P u hmk hk⟩

/-- Every node `v_k` with `0 < k` on `failurePath P u` is an Aho–Corasick trie node. -/
theorem isNode_failurePath_getElem_pos (P : List (List α)) (u : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k < (failurePath P u).length) :
    IsNode P ((failurePath P u)[k]'hk) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [failurePath_getElem_succ P u hk]
    exact isNode_failure P _

/-- Length upper bound: `(failurePath P u).length ≤ u.length + 1`. -/
theorem failurePath_length_le (P : List (List α)) (u : List α) :
    (failurePath P u).length ≤ u.length + 1 := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu; simp
    · have hlt : (failure P u).length < n := hn ▸ length_failure_lt P hu
      have hrec := ih (failure P u).length hlt (failure P u) rfl
      rw [failurePath_of_ne_nil P hu, List.length_cons]
      omega

/-- Exact characterization of `(failurePath P u).tail`: it contains precisely all proper suffixes
of `u` that are Aho–Corasick trie nodes (`IsNode P`). -/
theorem mem_failurePath_tail_iff (P : List (List α)) (u w : List α) :
    w ∈ (failurePath P u).tail ↔ IsProperSuffix w u ∧ IsNode P w := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hu : u = []
    · subst hu
      simp [not_isProperSuffix_nil]
    · rw [failurePath_of_ne_nil P hu, List.tail_cons]
      constructor
      · intro hw
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hk' : k + 1 < (failurePath P u).length := by
          simpa [failurePath_of_ne_nil P hu] using Nat.succ_lt_succ hk
        have heq : (failurePath P (failure P u))[k]'hk = (failurePath P u)[k + 1]'hk' := by
          simp [failurePath_of_ne_nil P hu]
        rw [heq]
        refine ⟨?_, isNode_failurePath_getElem_pos P u (Nat.succ_pos k) hk'⟩
        simpa [failurePath_getElem_zero] using
          failurePath_properSuffix_of_lt P u (Nat.succ_pos k) hk'
      · rintro ⟨hwu, hwn⟩
        have hfeq := (eq_failure_iff (P := P) hu).mp rfl
        have hwle : w.length ≤ (failure P u).length :=
          hfeq.2.2.2 w hwu.1 hwu.length_lt hwn
        have hwsuf : w <:+ failure P u :=
          List.suffix_of_suffix_length_le hwu.1 hfeq.1 hwle
        rcases Nat.eq_or_lt_of_le hwle with hlen | hlt
        · have heq : w = failure P u := hwsuf.eq_of_length hlen
          rw [heq]
          have hmem0 := List.getElem_mem (failurePath_length_pos P (failure P u))
          rwa [failurePath_getElem_zero P (failure P u)] at hmem0
        · have hf_lt : (failure P u).length < n := hn ▸ length_failure_lt P hu
          have hmem_tail : w ∈ (failurePath P (failure P u)).tail :=
            (ih (failure P u).length hf_lt (failure P u) rfl).mpr
              ⟨isProperSuffix_iff_length_lt.mpr ⟨hwsuf, hlt⟩, hwn⟩
          exact List.mem_of_mem_tail hmem_tail

/-- Indexed form of `mem_failurePath_tail_iff`: a proper suffix of `u` in `IsNode P` appears at
some positive index `0 < k < (failurePath P u).length`. -/
theorem exists_index_failurePath_of_properSuffix_isNode (P : List (List α)) {u w : List α}
    (hsuf : IsProperSuffix w u) (hnode : IsNode P w) :
    ∃ (k : ℕ) (hk : k < (failurePath P u).length), 0 < k ∧ (failurePath P u)[k]'hk = w := by
  have hmem := (mem_failurePath_tail_iff P u w).mpr ⟨hsuf, hnode⟩
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen_tail : (failurePath P u).tail.length = (failurePath P u).length - 1 :=
    List.length_tail
  have hk : j + 1 < (failurePath P u).length := by omega
  refine ⟨j + 1, hk, Nat.succ_pos j, ?_⟩
  simpa [List.getElem_tail] using hget

/-- The nodes on `failurePath P u` are pairwise distinct. -/
theorem nodup_failurePath (P : List (List α)) (u : List α) : (failurePath P u).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨m, hm⟩ ⟨k, hk⟩ hmk
  dsimp only at hmk
  ext
  dsimp only
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := failurePath_length_strictAnti P u hlt hk
    rw [hmk] at this; omega
  · have := failurePath_length_strictAnti P u hgt hm
    rw [hmk] at this; omega

/-! ## Auxiliary sets `I_k(m)`, Lemma 1, and Equation (2) -/

/-- Recursive auxiliary sets `I_k(m)` for `m ≤ k` along `failurePath P u`
(`main.tex:170-173`):
* `I_k(k) = R(v_k)`,
* `I_k(m) = I_k(m + 1) \ R(v_m)` for `0 ≤ m < k`. -/
def auxSet (P : List (List α)) (u : List α) (k m : ℕ) : Finset (Fin P.length) :=
  if h : m < k then
    auxSet P u k (m + 1) \ properPrefixSet P ((failurePath P u).getD m [])
  else
    properPrefixSet P ((failurePath P u).getD k [])
termination_by k - m

/-- Base case `I_k(k) = R(v_k)` (`main.tex:171`). -/
theorem auxSet_self (P : List (List α)) (u : List α) (k : ℕ) :
    auxSet P u k k = properPrefixSet P ((failurePath P u).getD k []) := by
  rw [auxSet]
  simp

/-- Recursive step `I_k(m) = I_k(m + 1) \ R(v_m)` for `m < k` (`main.tex:172`). -/
theorem auxSet_of_lt (P : List (List α)) (u : List α) {k m : ℕ} (hmk : m < k) :
    auxSet P u k m =
      auxSet P u k (m + 1) \ properPrefixSet P ((failurePath P u).getD m []) := by
  rw [auxSet]
  simp only [hmk, ↓reduceDIte]

/-- Closed-form membership characterization of `I_k(m)` for `m ≤ k`:
`j ∈ I_k(m) ↔ j ∈ R(v_k) ∧ ∀ q, m ≤ q → q < k → j ∉ R(v_q)`. -/
theorem mem_auxSet_iff (P : List (List α)) (u : List α) {k m : ℕ} (hmk : m ≤ k)
    {j : Fin P.length} :
    j ∈ auxSet P u k m ↔
      j ∈ properPrefixSet P ((failurePath P u).getD k []) ∧
        ∀ q, m ≤ q → q < k → j ∉ properPrefixSet P ((failurePath P u).getD q []) := by
  induction d : k - m generalizing m with
  | zero =>
    obtain rfl : m = k := by omega
    rw [auxSet_self]
    exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩
  | succ d' ih =>
    have hlt : m < k := by omega
    rw [auxSet_of_lt P u hlt, Finset.mem_sdiff, ih (by omega) (by omega)]
    constructor
    · rintro ⟨⟨hk, hq⟩, hm⟩
      refine ⟨hk, fun q hmq hqk => ?_⟩
      rcases Nat.eq_or_lt_of_le hmq with rfl | hmq'
      · exact hm
      · exact hq q hmq' hqk
    · rintro ⟨hk, hq⟩
      exact ⟨⟨hk, fun q hmq hqk => hq q (by omega) hqk⟩, hq m le_rfl hlt⟩

/-- Monotonicity: `I_k(m) ⊆ R(v_k)` for all `m ≤ k`. -/
theorem auxSet_subset_properPrefixSet (P : List (List α)) (u : List α) {k m : ℕ} (hmk : m ≤ k) :
    auxSet P u k m ⊆ properPrefixSet P ((failurePath P u).getD k []) := fun _ hj =>
  ((mem_auxSet_iff P u hmk).mp hj).1

/-- Monotonicity: `I_k(m) ⊆ I_k(m + 1)` for `m < k`. -/
theorem auxSet_subset_succ (P : List (List α)) (u : List α) {k m : ℕ} (hmk : m < k) :
    auxSet P u k m ⊆ auxSet P u k (m + 1) := by
  rw [auxSet_of_lt P u hmk]
  exact Finset.sdiff_subset

private theorem getD_eq_getElem {β : Type*} (l : List β) (i : ℕ) (d : β) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **Lemma 1** (`lem:overlapcondition`, `main.tex:161-164`): under the standing prefix-free
assumption (implied by Section 3's substring-free assumption `IsSubstringFree P`, `main.tex:148`),
for `0 < k < (failurePath P s_i).length`, `S(v_k)` is the longest overlap from `s_i` to `s_j` if
and only if `j ∈ I_k(0) = R(v_k) \ R(v_{k-1}) \ … \ R(v₀)`. -/
theorem lemma_overlapCondition {P : List (List α)} (hpf : IsPrefixFree P)
    (i j : Fin P.length) {k : ℕ} (hk0 : 0 < k) (hk : k < (failurePath P P[i]).length) :
    IsLongestOverlap P[i] P[j] ((failurePath P P[i])[k]'hk) ↔
      j ∈ auxSet P P[i] k 0 := by
  rw [mem_auxSet_iff P P[i] (Nat.zero_le k)]
  have hgetK : (failurePath P P[i]).getD k [] = (failurePath P P[i])[k]'hk :=
    getD_eq_getElem _ _ _ hk
  rw [hgetK, mem_properPrefixSet_iff]
  have hsufK : IsProperSuffix ((failurePath P P[i])[k]'hk) P[i] := by
    simpa [failurePath_getElem_zero] using failurePath_properSuffix_of_lt P P[i] hk0 hk
  constructor
  · rintro ⟨⟨_, hprefK⟩, hmax⟩
    refine ⟨hprefK, fun q _ hqk hjq => ?_⟩
    have hq_lt : q < (failurePath P P[i]).length := lt_trans hqk hk
    rw [getD_eq_getElem _ _ _ hq_lt, mem_properPrefixSet_iff] at hjq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [failurePath_getElem_zero] at hjq
      exact hpf P[i] (List.getElem_mem _) P[j] (List.getElem_mem _) hjq
    · have hsufQ : IsProperSuffix ((failurePath P P[i])[q]'hq_lt) P[i] := by
        simpa [failurePath_getElem_zero] using failurePath_properSuffix_of_lt P P[i] hq0 hq_lt
      have hle := hmax _ ⟨hsufQ, hjq⟩
      have hgt := failurePath_length_strictAnti P P[i] hqk hk
      omega
  · rintro ⟨hprefK, hnoEarlier⟩
    refine ⟨⟨hsufK, hprefK⟩, fun w ⟨hwsuf, hwpref⟩ => ?_⟩
    have hwnode : IsNode P w := Or.inr ⟨P[j], List.getElem_mem _, hwpref.1⟩
    obtain ⟨q, hq_lt, hq0, hq_eq⟩ :=
      exists_index_failurePath_of_properSuffix_isNode P hwsuf hwnode
    by_contra hnotle
    have hlen_lt :
        ((failurePath P P[i])[k]'hk).length < ((failurePath P P[i])[q]'hq_lt).length := by
      rw [hq_eq]; omega
    have hqk : q < k := by
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hkq
      · omega
      · have := failurePath_length_strictAnti P P[i] hkq hq_lt
        omega
    have hjq : j ∈ properPrefixSet P ((failurePath P P[i]).getD q []) := by
      rw [getD_eq_getElem _ _ _ hq_lt, hq_eq, mem_properPrefixSet_iff]
      exact hwpref
    exact hnoEarlier q (Nat.zero_le q) hqk hjq

/-- **Lemma 1** stated directly under Section 3's standing assumption `IsSubstringFree P`
(`main.tex:148, 161-164`). -/
theorem lemma_overlapCondition_of_isSubstringFree {P : List (List α)}
    (hsf : IsSubstringFree P) (i j : Fin P.length) {k : ℕ}
    (hk0 : 0 < k) (hk : k < (failurePath P P[i]).length) :
    IsLongestOverlap P[i] P[j] ((failurePath P P[i])[k]'hk) ↔
      j ∈ auxSet P P[i] k 0 :=
  lemma_overlapCondition hsf.isPrefixFree i j hk0 hk

/-- Unconditional existential form of Lemma 1 (requiring no substring-free or prefix-free
assumption on `P`): for `0 < k < (failurePath P s_i).length`, `I_k(0)` is nonempty iff `v_k` is the
longest overlap from `s_i` to some `s_j ∈ P`. -/
theorem auxSet_zero_nonempty_iff_exists_longestOverlap (P : List (List α)) (i : Fin P.length)
    {k : ℕ} (hk0 : 0 < k) (hk : k < (failurePath P P[i]).length) :
    (auxSet P P[i] k 0).Nonempty ↔
      ∃ j : Fin P.length, IsLongestOverlap P[i] P[j] ((failurePath P P[i])[k]'hk) := by
  have hgetK : (failurePath P P[i]).getD k [] = (failurePath P P[i])[k]'hk :=
    getD_eq_getElem _ _ _ hk
  have hsufK : IsProperSuffix ((failurePath P P[i])[k]'hk) P[i] := by
    simpa [failurePath_getElem_zero] using failurePath_properSuffix_of_lt P P[i] hk0 hk
  constructor
  · rintro ⟨j, hj⟩
    rw [mem_auxSet_iff P P[i] (Nat.zero_le k), hgetK, mem_properPrefixSet_iff] at hj
    refine ⟨j, ⟨hsufK, hj.1⟩, fun w ⟨hwsuf, hwpref⟩ => ?_⟩
    have hwnode : IsNode P w := Or.inr ⟨P[j], List.getElem_mem _, hwpref.1⟩
    obtain ⟨q, hq_lt, hq0, hq_eq⟩ :=
      exists_index_failurePath_of_properSuffix_isNode P hwsuf hwnode
    by_contra hnotle
    have hqk : q < k := by
      by_contra hge
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hkq
      · rw [hq_eq] at hnotle; omega
      · have := failurePath_length_strictAnti P P[i] hkq hq_lt
        rw [hq_eq] at this; omega
    have hjq : j ∈ properPrefixSet P ((failurePath P P[i]).getD q []) := by
      rw [getD_eq_getElem _ _ _ hq_lt, hq_eq, mem_properPrefixSet_iff]
      exact hwpref
    exact hj.2 q (Nat.zero_le q) hqk hjq
  · rintro ⟨j, ⟨_, hprefK⟩, hmax⟩
    -- Either `j ∉ R(v₀)` (so `j ∈ I_k(0)` directly) or `s_i` is a proper prefix of `s_j`,
    -- in which case `i ∈ I_k(0)` because `v_k` is also a proper prefix of `s_i`.
    by_cases hj0 : IsProperPrefix P[i] P[j]
    · refine ⟨i, (mem_auxSet_iff P P[i] (Nat.zero_le k)).mpr ⟨?_, ?_⟩⟩
      · rw [hgetK, mem_properPrefixSet_iff]
        have hlt_len : ((failurePath P P[i])[k]'hk).length < P[i].length := hsufK.length_lt
        exact isProperPrefix_iff_length_lt.mpr
          ⟨prefix_of_prefix_length_le hprefK.1 hj0.1 hlt_len.le, hlt_len⟩
      · intro q _ hqk hiq
        have hq_lt : q < (failurePath P P[i]).length := lt_trans hqk hk
        rw [getD_eq_getElem _ _ _ hq_lt, mem_properPrefixSet_iff] at hiq
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · rw [failurePath_getElem_zero] at hiq
          exact hiq.2 rfl
        · have hsufQ : IsProperSuffix ((failurePath P P[i])[q]'hq_lt) P[i] := by
            simpa [failurePath_getElem_zero] using failurePath_properSuffix_of_lt P P[i] hq0 hq_lt
          have hprefQj : IsProperPrefix ((failurePath P P[i])[q]'hq_lt) P[j] :=
            hiq.trans_prefix hj0.1
          have hle := hmax _ ⟨hsufQ, hprefQj⟩
          have hgt := failurePath_length_strictAnti P P[i] hqk hk
          omega
    · refine ⟨j, (mem_auxSet_iff P P[i] (Nat.zero_le k)).mpr ⟨?_, ?_⟩⟩
      · rw [hgetK, mem_properPrefixSet_iff]; exact hprefK
      · intro q _ hqk hjq
        have hq_lt : q < (failurePath P P[i]).length := lt_trans hqk hk
        rw [getD_eq_getElem _ _ _ hq_lt, mem_properPrefixSet_iff] at hjq
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · rw [failurePath_getElem_zero] at hjq; exact hj0 hjq
        · have hsufQ : IsProperSuffix ((failurePath P P[i])[q]'hq_lt) P[i] := by
            simpa [failurePath_getElem_zero] using failurePath_properSuffix_of_lt P P[i] hq0 hq_lt
          have hle := hmax _ ⟨hsufQ, hjq⟩
          have hgt := failurePath_length_strictAnti P P[i] hqk hk
          omega

/-- Telescoping additive identity underlying Equation (2) (`main.tex:175-180`):
`|I_k(m)| + ∑_{r=m}^{k-1} |I_k(r+1) ∩ R(v_r)| = |R(v_k)|`. -/
theorem card_auxSet_add_sum_inter (P : List (List α)) (u : List α) (k : ℕ) :
    (auxSet P u k 0).card +
      ∑ m ∈ Finset.range k,
        (auxSet P u k (m + 1) ∩ properPrefixSet P ((failurePath P u).getD m [])).card =
      (properPrefixSet P ((failurePath P u).getD k [])).card := by
  suffices h : ∀ m ≤ k,
      (auxSet P u k m).card +
        ∑ r ∈ Finset.Ico m k,
          (auxSet P u k (r + 1) ∩ properPrefixSet P ((failurePath P u).getD r [])).card =
        (properPrefixSet P ((failurePath P u).getD k [])).card by
    simpa [Nat.Ico_zero_eq_range] using h 0 (Nat.zero_le k)
  intro m hmk
  induction d : k - m generalizing m with
  | zero =>
    obtain rfl : m = k := by omega
    simp [auxSet_self]
  | succ d' ih =>
    have hlt : m < k := by omega
    have hstep : (auxSet P u k m).card +
        (auxSet P u k (m + 1) ∩ properPrefixSet P ((failurePath P u).getD m [])).card =
        (auxSet P u k (m + 1)).card := by
      rw [auxSet_of_lt P u hlt]
      exact Finset.card_sdiff_add_card_inter _ _
    have hico : Finset.Ico m k = insert m (Finset.Ico (m + 1) k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), ← Nat.add_assoc, hstep]
    exact ih (m + 1) (by omega) (by omega)

/-- Equation (2) (`eq:Ik`, `main.tex:178`):
`|I_k(0)| = |R(v_k)| - ∑_{m=0}^{k-1} |I_k(m+1) ∩ R(v_m)|`. -/
theorem card_auxSet_zero_eq (P : List (List α)) (u : List α) (k : ℕ) :
    (auxSet P u k 0).card =
      (properPrefixSet P ((failurePath P u).getD k [])).card -
        ∑ m ∈ Finset.range k,
          (auxSet P u k (m + 1) ∩ properPrefixSet P ((failurePath P u).getD m [])).card := by
  have h := card_auxSet_add_sum_inter P u k
  omega

/-! ## Definition 3 (`up`), Lemma 2 (`lem:caseanalysis`), and Theorem 1 (`thm:Ik`) -/

/-- **Definition 3** (`main.tex:184-186`): given a node `u` in the Aho–Corasick trie, `up(u)` is
the first ancestor of `u` (except `u` itself) on the path starting at `u` and following failure
links to the root (`none` when `u = []`). -/
def up (P : List (List α)) (u : List α) : Option (List α) :=
  (failurePath P u).tail.find? fun w => decide (w <+: u)

/-- At the root `[]`, `up P [] = none` (`main.tex:187`). -/
@[simp]
theorem up_nil (P : List (List α)) : up P [] = none := by
  simp [up]

/-- For every nonempty `u`, `up P u` is well-defined (`isSome`), since `[]` is always a trie
ancestor of `u` appearing at the end of `failurePath P u` (`main.tex:187`). -/
theorem up_isSome_of_ne_nil (P : List (List α)) {u : List α} (hu : u ≠ []) :
    (up P u).isSome := by
  rw [up, List.find?_isSome]
  refine ⟨[], ?_, by simp⟩
  exact (mem_failurePath_tail_iff P u []).mpr ⟨nil_isProperSuffix hu, isNode_nil P⟩

/-- Exact index characterization of `up(v_m) = some v_k` along a failure path `failurePath P u`:
for `0 ≤ m < k < (failurePath P u).length`, `up P v_m = some v_k` iff `v_k` is an ancestor
(prefix) of `v_m` and no intermediate node `v_q` (`m < q < k`) is an ancestor of `v_m`. -/
theorem up_failurePath_eq_some_iff (P : List (List α)) (u : List α) {m k : ℕ}
    (hmk : m < k) (hk : k < (failurePath P u).length) :
    up P ((failurePath P u)[m]'(lt_trans hmk hk)) = some ((failurePath P u)[k]'hk) ↔
      ((failurePath P u)[k]'hk <+: (failurePath P u)[m]'(lt_trans hmk hk)) ∧
        ∀ q, m < q → (hqk : q < k) →
          ¬ ((failurePath P u)[q]'(lt_trans hqk hk) <+:
              (failurePath P u)[m]'(lt_trans hmk hk)) := by
  set vm := (failurePath P u)[m]'(lt_trans hmk hk)
  set vk := (failurePath P u)[k]'hk
  have htail : (failurePath P vm).tail = (failurePath P u).drop (m + 1) := by
    rw [← failurePath_drop P u (lt_trans hmk hk), List.tail_drop]
  rw [up, htail, List.find?_eq_some_iff_getElem]
  have hlen_drop : ((failurePath P u).drop (m + 1)).length = (failurePath P u).length - (m + 1) :=
    List.length_drop
  have hidx_lt : k - (m + 1) < ((failurePath P u).drop (m + 1)).length := by omega
  have hget_drop : ∀ j (hj : j < ((failurePath P u).drop (m + 1)).length),
      ((failurePath P u).drop (m + 1))[j]'hj =
        (failurePath P u)[m + 1 + j]'(by omega) := fun j hj => List.getElem_drop
  constructor
  · rintro ⟨hpref, i, hi, heq, hprev⟩
    have hi_eq : m + 1 + i = k := by
      have hnd := nodup_failurePath P u
      rw [List.nodup_iff_injective_getElem] at hnd
      have h1 := hget_drop i hi
      rw [heq] at h1
      have := hnd (a₁ := ⟨m + 1 + i, by omega⟩) (a₂ := ⟨k, hk⟩) h1.symm
      exact congrArg Fin.val this
    refine ⟨of_decide_eq_true hpref, fun q hmq hqk hqpref => ?_⟩
    have hqi : q - (m + 1) < i := by omega
    have hfalse := hprev (q - (m + 1)) hqi
    rw [hget_drop (q - (m + 1)) (by omega)] at hfalse
    have hq_idx : m + 1 + (q - (m + 1)) = q := by omega
    simp only [hq_idx, hqpref, decide_true, Bool.not_true, Bool.false_eq_true] at hfalse
  · rintro ⟨hpref, hno⟩
    refine ⟨decide_eq_true hpref, k - (m + 1), hidx_lt, ?_, ?_⟩
    · rw [hget_drop (k - (m + 1)) hidx_lt]
      congr 1; omega
    · intro j hj
      rw [hget_drop j (lt_trans hj hidx_lt)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hno (m + 1 + j) (by omega) (by omega)

/-- **Lemma 2** (`lem:caseanalysis`, `main.tex:198-201`): for `m < k < (failurePath P u).length`,
`|I_k(m + 1) ∩ R(v_m)|` equals `|R(v_m)|` if `up(v_m) = v_k`, and `0` otherwise. -/
theorem lemma_caseAnalysis (P : List (List α)) (u : List α) {m k : ℕ}
    (hmk : m < k) (hk : k < (failurePath P u).length) :
    (auxSet P u k (m + 1) ∩ properPrefixSet P ((failurePath P u)[m]'(lt_trans hmk hk))).card =
      if up P ((failurePath P u)[m]'(lt_trans hmk hk)) = some ((failurePath P u)[k]'hk) then
        (properPrefixSet P ((failurePath P u)[m]'(lt_trans hmk hk))).card
      else 0 := by
  set vm := (failurePath P u)[m]'(lt_trans hmk hk)
  set vk := (failurePath P u)[k]'hk
  have hgetK : (failurePath P u).getD k [] = vk := getD_eq_getElem _ _ _ hk
  have hlen_lt : vk.length < vm.length := failurePath_length_strictAnti P u hmk hk
  by_cases hanc : vk <+: vm
  · -- Case 2: `v_m` is inside the subtree rooted at `v_k` (`v_k` is an ancestor of `v_m`).
    by_cases hex : ∃ (q : ℕ) (_ : m < q) (hqk : q < k),
        ((failurePath P u)[q]'(lt_trans hqk hk) <+: vm)
    · -- Case 2(a): some intermediate `v_q` (`m < q < k`) is an ancestor of `v_m`.
      obtain ⟨q, hmq, hqk, hqanc⟩ := hex
      have hnot_up : up P vm ≠ some vk := by
        intro hup
        exact ((up_failurePath_eq_some_iff P u hmk hk).mp hup).2 q hmq hqk hqanc
      simp only [hnot_up, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [Finset.mem_inter, mem_auxSet_iff P u (Nat.succ_le_of_lt hmk)] at hj
      have hjq : j ∈ properPrefixSet P ((failurePath P u).getD q []) := by
        rw [getD_eq_getElem _ _ _ (lt_trans hqk hk)]
        exact properPrefixSet_subset_of_prefix hqanc hj.2
      exact hj.1.2 q hmq hqk hjq
    · -- Case 2(b): no intermediate `v_q` (`m < q < k`) is an ancestor of `v_m`, so `up(v_m) = v_k`.
      push Not at hex
      have hup : up P vm = some vk :=
        (up_failurePath_eq_some_iff P u hmk hk).mpr ⟨hanc, hex⟩
      simp only [hup, ↓reduceIte]
      have hsub : properPrefixSet P vm ⊆ auxSet P u k (m + 1) := by
        intro x hx
        rw [mem_auxSet_iff P u (Nat.succ_le_of_lt hmk), hgetK]
        refine ⟨properPrefixSet_subset_of_prefix hanc hx, fun q hmq hqk hxq => ?_⟩
        have hq_lt : q < (failurePath P u).length := lt_trans hqk hk
        rw [getD_eq_getElem _ _ _ hq_lt, mem_properPrefixSet_iff] at hxq
        have hxvm : IsProperPrefix vm P[x] := mem_properPrefixSet_iff.mp hx
        have hqlen : ((failurePath P u)[q]'hq_lt).length < vm.length :=
          failurePath_length_strictAnti P u (by omega) hq_lt
        exact hex q (by omega) hqk (prefix_of_prefix_length_le hxq.1 hxvm.1 hqlen.le)
      rw [Finset.inter_eq_right.mpr hsub]
  · -- Case 1: `v_m` is outside the subtree rooted at `v_k`.
    have hnot_up : up P vm ≠ some vk := fun hup =>
      hanc ((up_failurePath_eq_some_iff P u hmk hk).mp hup).1
    simp only [hnot_up, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_inter] at hj
    have hjk : IsProperPrefix vk P[j] := by
      have := auxSet_subset_properPrefixSet P u (Nat.succ_le_of_lt hmk) hj.1
      rw [hgetK, mem_properPrefixSet_iff] at this
      exact this
    have hjm : IsProperPrefix vm P[j] := mem_properPrefixSet_iff.mp hj.2
    exact hanc (prefix_of_prefix_length_le hjk.1 hjm.1 hlen_lt.le)

/-- Additive form of **Theorem 1** (`thm:Ik`, `main.tex:234-237`), establishing simultaneously
that the subtracted sum is at most `|R(v_k)|` (no natural-number truncation). -/
theorem card_auxSet_zero_add_sum_up (P : List (List α)) (u : List α) {k : ℕ}
    (hk : k < (failurePath P u).length) :
    (auxSet P u k 0).card +
      ∑ m ∈ (Finset.range k).filter
          (fun m => up P ((failurePath P u).getD m []) = some ((failurePath P u)[k]'hk)),
        (properPrefixSet P ((failurePath P u).getD m [])).card =
      (properPrefixSet P ((failurePath P u)[k]'hk)).card := by
  have heq := card_auxSet_add_sum_inter P u k
  rw [getD_eq_getElem _ _ _ hk] at heq
  rw [← heq]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m < k := Finset.mem_range.mp hm
  have hm_lt : m < (failurePath P u).length := lt_trans hmk hk
  rw [getD_eq_getElem _ _ _ hm_lt]
  exact (lemma_caseAnalysis P u hmk hk).symm

/-- **Theorem 1** (`thm:Ik`, `main.tex:234-237`): for every `0 < k ≤ l` along `failurePath P u`,
`|I_k(0)| = |R(v_k)| - ∑_{0 ≤ m < k, up(v_m) = v_k} |R(v_m)|`. -/
theorem theorem_Ik (P : List (List α)) (u : List α) {k : ℕ}
    (_hk0 : 0 < k) (hk : k < (failurePath P u).length) :
    (auxSet P u k 0).card =
      (properPrefixSet P ((failurePath P u)[k]'hk)).card -
        ∑ m ∈ (Finset.range k).filter
            (fun m => up P ((failurePath P u).getD m []) = some ((failurePath P u)[k]'hk)),
          (properPrefixSet P ((failurePath P u).getD m [])).card := by
  have h := card_auxSet_zero_add_sum_up P u hk
  omega

/-- Every `up(v_m)` for `m < l` appears at a strictly later index on `failurePath P u`. -/
theorem exists_index_of_up_failurePath (P : List (List α)) (u : List α) {m : ℕ}
    (hm : m + 1 < (failurePath P u).length) :
    ∃ (k : ℕ) (hk : k < (failurePath P u).length),
      m < k ∧ up P ((failurePath P u)[m]'(Nat.lt_of_succ_lt hm)) =
        some ((failurePath P u)[k]'hk) := by
  set vm := (failurePath P u)[m]'(Nat.lt_of_succ_lt hm)
  have hvm_ne : vm ≠ [] := failurePath_getElem_ne_nil P u hm
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (up_isSome_of_ne_nil P hvm_ne)
  have htail : (failurePath P vm).tail = (failurePath P u).drop (m + 1) := by
    rw [← failurePath_drop P u (Nat.lt_of_succ_lt hm), List.tail_drop]
  rw [up, htail] at hw
  obtain ⟨_, j, hj, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hw
  have hlen : ((failurePath P u).drop (m + 1)).length = (failurePath P u).length - (m + 1) :=
    List.length_drop
  refine ⟨m + 1 + j, by omega, by omega, ?_⟩
  rw [up, htail, hw]
  congr 1
  simpa [List.getElem_drop] using hget.symm

/-! ## Equation (3): `up(u)` is the longest proper border of `u` (`KMP.borderLen`) -/

/-- `up(u)` is the longest proper border of any nonempty trie node `u`. -/
theorem up_eq_take_maxBorderLen {P : List (List α)} {u : List α}
    (hnode : IsNode P u) (hu : u ≠ []) :
    up P u = some (u.take (maxBorderLen u)) := by
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  have hb : IsProperBorderLen u (maxBorderLen u) := isProperBorderLen_maxBorderLen hpos
  have hblt : maxBorderLen u < u.length := hb.1
  set b := u.take (maxBorderLen u)
  have hb_pref : b <+: u := List.take_prefix _ _
  have hb_suf : IsProperSuffix b u :=
    isProperSuffix_iff_length_lt.mpr ⟨hb.2, by rw [List.length_take_of_le hblt.le]; exact hblt⟩
  have hb_node : IsNode P b := hnode.of_prefix hb_pref
  obtain ⟨k, hk, hk0, hgetK⟩ :=
    exists_index_failurePath_of_properSuffix_isNode P hb_suf hb_node
  have h0 : (failurePath P u)[0]'(failurePath_length_pos P u) = u :=
    failurePath_getElem_zero P u
  rw [← h0, ← hgetK, up_failurePath_eq_some_iff P u hk0 hk]
  refine ⟨by rw [h0, hgetK]; exact hb_pref, fun q hq0 hqk hqpref => ?_⟩
  rw [h0] at hqpref
  have hq_lt : q < (failurePath P u).length := lt_trans hqk hk
  set vq := (failurePath P u)[q]'hq_lt
  have hq_suf : IsProperSuffix vq u := by
    simpa [h0] using failurePath_properSuffix_of_lt P u hq0 hq_lt
  have hq_take : u.take vq.length = vq := (List.prefix_iff_eq_take.mp hqpref).symm
  have hq_border : IsProperBorderLen u vq.length :=
    ⟨hq_suf.length_lt, hq_take.symm ▸ hq_suf.1⟩
  have hle : vq.length ≤ maxBorderLen u := le_maxBorderLen_of_isProperBorderLen hq_border
  have hgt : b.length < vq.length := by
    rw [← hgetK]; exact failurePath_length_strictAnti P u hqk hk
  have hblen : b.length = maxBorderLen u := List.length_take_of_le hblt.le
  omega

/-- Equation (3) (`eq:upborder`, `main.tex:245`): for every string `s ∈ P` and prefix length
`1 ≤ ℓ ≤ |s|`, `up(pnode_i(ℓ)) = pnode_i(border_i(ℓ))`, via `KMP.borderLen`. -/
theorem up_take_eq_borderLen {P : List (List α)} {s : List α} (hs : s ∈ P)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ s.length) :
    up P (s.take ℓ) = some (s.take (borderLen s ℓ)) := by
  have hne : s.take ℓ ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take_of_le hℓs, List.length_nil] at this
    omega
  rw [up_eq_take_maxBorderLen (isNode_take hs ℓ) hne]
  have hblt : borderLen s ℓ < ℓ :=
    borderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))
  change some ((s.take ℓ).take (borderLen s ℓ)) = some (s.take (borderLen s ℓ))
  rw [List.take_take, Nat.min_eq_left hblt.le]

end Papers.arxiv_2102_12824
