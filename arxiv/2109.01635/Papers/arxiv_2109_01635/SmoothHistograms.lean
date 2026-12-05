module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Prelims
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Fintype.Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Histograms and Sliding-Window Counters (`lem:counter`, `arXiv:2109.01635`)

Formalizes the generic Braverman–Ostrovsky rightmost-pruning smooth histogram engine (`listSeg`,
`rightmostMatch`, `pruneRightmost`, `boundedLists`) and **Lemma `lem:counter`** (`main.tex:380-385`)
of Braverman–Wei–Zhou (`arXiv:2109.01635`): a deterministic `(1 + η / 4)`-approximate
sliding-window item counter using `O((1 / η) log² m)` bits.

## Main definitions

- `Papers.arxiv_2109_01635.listSeg`: contiguous stream segment `[a, b)`.
- `Papers.arxiv_2109_01635.rightmostMatch`, `pruneRightmost`: generic smooth-histogram pruning.
- `Papers.arxiv_2109_01635.boundedLists`: finite set of lists of bounded length.
- `Papers.arxiv_2109_01635.slidingWindowCounterAlg`: deterministic sliding-window item counter.

## Main results

- `Papers.arxiv_2109_01635.pruneRightmost_chain`, `pruneRightmost_skip_not_keep`,
  `geom_growth_of_skip`: smooth-histogram invariants.
- `Papers.arxiv_2109_01635.slidingWindowCounter_correct`, `slidingWindowCounter_spaceLE`:
  accuracy and `O((1 / η) log² m)`-bit space bound for Lemma `lem:counter`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Cslib.Probability Finset
open scoped BigOperators

/-! ### Contiguous stream segments -/

/-- The contiguous sub-stream of `s` on half-open index interval `[a, b)`. -/
def listSeg {α : Type*} (s : List α) (a b : ℕ) : List α :=
  (s.take b).drop a

theorem listSeg_eq_drop_take {α : Type*} (s : List α) (a b : ℕ) :
    listSeg s a b = (s.take b).drop a := by
  rfl

theorem listSeg_self_length {α : Type*} (s : List α) (a : ℕ) :
    listSeg s a s.length = s.drop a := by
  simp [listSeg]

theorem listSeg_take_of_le {α : Type*} (s : List α) {a b u : ℕ} (hb : b ≤ u) :
    listSeg (s.take u) a b = listSeg s a b := by
  simp only [listSeg, List.take_take, Nat.min_eq_left hb]

theorem listSeg_append_singleton_of_le {α : Type*} (s : List α) (x : α) {a b : ℕ}
    (hb : b ≤ s.length) :
    listSeg (s ++ [x]) a b = listSeg s a b := by
  simp [listSeg, List.take_append_of_le_length hb]

theorem listSeg_append_listSeg {α : Type*} (s : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    listSeg s a b ++ listSeg s b c = listSeg s a c := by
  have htake : s.take b = (s.take c).take b := by
    rw [List.take_take, Nat.min_eq_left hbc]
  have h1 : ((s.take c).take b).drop a = ((s.take c).drop a).take (b - a) := by
    rw [List.drop_take]
  have h2 : (s.take c).drop b = ((s.take c).drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  simp only [listSeg, htake, h1, h2, List.take_append_drop]

theorem listSeg_ne_nil {α : Type*} {s : List α} {a b : ℕ} (hab : a < b) (hb : b ≤ s.length) :
    listSeg s a b ≠ [] := by
  intro h
  have hlen : (listSeg s a b).length = 0 := by simp [h]
  simp only [listSeg, List.length_drop, List.length_take, Nat.min_eq_left hb] at hlen
  omega

theorem listSeg_length_le {α : Type*} (s : List α) (a b : ℕ) :
    (listSeg s a b).length ≤ s.length := by
  simp only [listSeg, List.length_drop, List.length_take]
  omega

/-! ### Generic rightmost-pruning smooth histogram engine -/

/-- Find the suffix of `l` starting at the rightmost element `y` satisfying `keep x y`. -/
def rightmostMatch {α : Type*} (keep : α → α → Prop) [DecidableRel keep] (x : α) :
    List α → Option (List α)
  | [] => none
  | y :: rest =>
    match rightmostMatch keep x rest with
    | some suf => some suf
    | none => if keep x y then some (y :: rest) else none

theorem rightmostMatch_none_iff {α : Type*} (keep : α → α → Prop) [DecidableRel keep]
    (x : α) (l : List α) :
    rightmostMatch keep x l = none ↔ ∀ y ∈ l, ¬keep x y := by
  induction l with
  | nil => simp [rightmostMatch]
  | cons y rest ih =>
    simp only [rightmostMatch]
    cases h : rightmostMatch keep x rest with
    | some suf =>
      have hex : ¬∀ z ∈ rest, ¬keep x z := by
        intro hall
        have hnone := ih.mpr hall
        rw [hnone] at h
        cases h
      constructor
      · intro h0; cases h0
      · intro hall; exact absurd (fun z hz ↦ hall z (List.mem_cons_of_mem y hz)) hex
    | none =>
      have hrest := ih.mp h
      by_cases hxy : keep x y
      · simp only [hxy, ↓reduceIte]
        constructor
        · intro h0; cases h0
        · intro hall; exact absurd hxy (hall y List.mem_cons_self)
      · simp only [hxy, ↓reduceIte, true_iff]
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hrest z hz

theorem rightmostMatch_some_spec {α : Type*} {keep : α → α → Prop} [DecidableRel keep]
    {x : α} {l suf : List α} (h : rightmostMatch keep x l = some suf) :
    ∃ (pref : List α) (z : α) (tail : List α),
      suf = z :: tail ∧ l = pref ++ z :: tail ∧ keep x z ∧ ∀ w ∈ tail, ¬keep x w := by
  induction l generalizing suf with
  | nil => simp [rightmostMatch] at h
  | cons y rest ih =>
    simp only [rightmostMatch] at h
    cases hr : rightmostMatch keep x rest with
    | some suf' =>
      rw [hr] at h
      injection h with hsuf
      subst hsuf
      obtain ⟨pref, z, tail, rfl, hrest, hxz, htail⟩ := ih hr
      exact ⟨y :: pref, z, tail, rfl, by simp [hrest], hxz, htail⟩
    | none =>
      rw [hr] at h
      split_ifs at h with hxy
      injection h with hsuf
      subst hsuf
      exact ⟨[], y, rest, rfl, rfl, hxy, (rightmostMatch_none_iff keep x rest).mp hr⟩

/-- Rightmost-pruning step of a smooth histogram: keeping the head `x`, jump to the rightmost
element `z` in `rest` with `keep x z` (deleting strictly intermediate elements) and recurse. -/
def pruneRightmost {α : Type*} (keep : α → α → Prop) [DecidableRel keep] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    match h : rightmostMatch keep x rest with
    | some (z :: tail) =>
      have _hlt : tail.length ≤ rest.length := by
        obtain ⟨pref, _, _, heq, hrest, _, _⟩ := rightmostMatch_some_spec h
        injection heq with hz htail
        subst hz; subst htail
        have hlen : (z :: tail).length ≤ rest.length := by
          rw [hrest, List.length_append]
          omega
        simp only [List.length_cons] at hlen
        omega
      x :: pruneRightmost keep (z :: tail)
    | _ =>
      x :: pruneRightmost keep (y :: rest)
termination_by l => l.length

theorem pruneRightmost_cons_cons_none {α : Type*} (keep : α → α → Prop) [DecidableRel keep]
    (x y : α) (rest : List α) (h : rightmostMatch keep x rest = none) :
    pruneRightmost keep (x :: y :: rest) = x :: pruneRightmost keep (y :: rest) := by
  rw [pruneRightmost]; simp [h]

theorem pruneRightmost_cons_cons_some {α : Type*} (keep : α → α → Prop) [DecidableRel keep]
    (x y z : α) (rest tail : List α) (h : rightmostMatch keep x rest = some (z :: tail)) :
    pruneRightmost keep (x :: y :: rest) = x :: pruneRightmost keep (z :: tail) := by
  rw [pruneRightmost]
  split <;> simp_all

private theorem rightmostMatch_cons_spec {α : Type*} {keep : α → α → Prop} [DecidableRel keep]
    {x z : α} {rest tail : List α} (h : rightmostMatch keep x rest = some (z :: tail)) :
    ∃ pref : List α, rest = pref ++ z :: tail ∧ keep x z ∧ tail.length ≤ rest.length := by
  obtain ⟨pref, _, _, heq, hrest, hxz, _⟩ := rightmostMatch_some_spec h
  injection heq with hz htail
  subst hz; subst htail
  have hlt : tail.length ≤ rest.length := by
    have hlen : (z :: tail).length ≤ rest.length := by rw [hrest, List.length_append]; omega
    simp only [List.length_cons] at hlen; omega
  exact ⟨pref, hrest, hxz, hlt⟩

theorem pruneRightmost_sublist {α : Type*} (keep : α → α → Prop) [DecidableRel keep] :
    ∀ l : List α, (pruneRightmost keep l).Sublist l
  | [] => by simp [pruneRightmost]
  | [x] => by simp [pruneRightmost]
  | x :: y :: rest => by
    cases h : rightmostMatch keep x rest with
    | none =>
      rw [pruneRightmost_cons_cons_none keep x y rest h]
      exact List.Sublist.cons_cons x (pruneRightmost_sublist keep (y :: rest))
    | some suf =>
      cases suf with
      | nil =>
        obtain ⟨_, _, _, heq, _, _, _⟩ := rightmostMatch_some_spec h
        cases heq
      | cons z tail =>
        obtain ⟨pref, hrest, _, _hlt⟩ := rightmostMatch_cons_spec h
        rw [pruneRightmost_cons_cons_some keep x y z rest tail h]
        have hsub1 : (pruneRightmost keep (z :: tail)).Sublist (z :: tail) :=
          pruneRightmost_sublist keep (z :: tail)
        have hsub2 : (z :: tail).Sublist rest := by
          rw [hrest]
          exact List.sublist_append_right pref (z :: tail)
        exact List.Sublist.cons_cons x (hsub1.trans (hsub2.trans (List.sublist_cons_self y rest)))
termination_by l => l.length

theorem pruneRightmost_head? {α : Type*} (keep : α → α → Prop) [DecidableRel keep] :
    ∀ l : List α, (pruneRightmost keep l).head? = l.head?
  | [] => by simp [pruneRightmost]
  | [x] => by simp [pruneRightmost]
  | x :: y :: rest => by
    cases h : rightmostMatch keep x rest with
    | none => rw [pruneRightmost_cons_cons_none keep x y rest h]; rfl
    | some suf =>
      cases suf with
      | nil =>
        obtain ⟨_, _, _, heq, _, _, _⟩ := rightmostMatch_some_spec h
        cases heq
      | cons z tail =>
        rw [pruneRightmost_cons_cons_some keep x y z rest tail h]; rfl

theorem pruneRightmost_getLast? {α : Type*} (keep : α → α → Prop) [DecidableRel keep] :
    ∀ l : List α, (pruneRightmost keep l).getLast? = l.getLast?
  | [] => by simp [pruneRightmost]
  | [x] => by simp [pruneRightmost]
  | x :: y :: rest => by
    cases h : rightmostMatch keep x rest with
    | none =>
      rw [pruneRightmost_cons_cons_none keep x y rest h]
      have ih := pruneRightmost_getLast? keep (y :: rest)
      have hne : pruneRightmost keep (y :: rest) ≠ [] := by
        intro h0
        have hh := pruneRightmost_head? keep (y :: rest)
        rw [h0] at hh
        simp at hh
      rw [List.getLast?_cons_of_ne_nil hne, ih]
      simp
    | some suf =>
      cases suf with
      | nil =>
        obtain ⟨_, _, _, heq, _, _, _⟩ := rightmostMatch_some_spec h
        cases heq
      | cons z tail =>
        obtain ⟨pref, hrest, _, _hlt⟩ := rightmostMatch_cons_spec h
        rw [pruneRightmost_cons_cons_some keep x y z rest tail h]
        have ih := pruneRightmost_getLast? keep (z :: tail)
        have hne : pruneRightmost keep (z :: tail) ≠ [] := by
          intro h0
          have hh := pruneRightmost_head? keep (z :: tail)
          rw [h0] at hh
          simp at hh
        rw [List.getLast?_cons_of_ne_nil hne, ih]
        have hlast : (x :: y :: rest).getLast? = rest.getLast? := by
          have hrne : rest ≠ [] := by rw [hrest]; simp
          simp [List.getLast?_cons_of_ne_nil hrne]
        rw [hlast, hrest, List.getLast?_append_of_ne_nil pref (List.cons_ne_nil z tail)]
termination_by l => l.length

/-- Adjacent-pair invariant: if every adjacent pair of `l` satisfies `Adj`, then every adjacent
pair of `pruneRightmost keep l` satisfies `fun a b ↦ Adj a b ∨ keep a b`. -/
theorem pruneRightmost_chain {α : Type*} {keep Adj : α → α → Prop} [DecidableRel keep] :
    ∀ {l : List α}, l.IsChain Adj →
      (pruneRightmost keep l).IsChain (fun a b ↦ Adj a b ∨ keep a b)
  | [], _ => by simp [pruneRightmost]
  | [x], _ => by simp [pruneRightmost]
  | x :: y :: rest, hch => by
    have hxy : Adj x y := (List.isChain_cons_cons.mp hch).1
    have hyr : (y :: rest).IsChain Adj := (List.isChain_cons_cons.mp hch).2
    cases h : rightmostMatch keep x rest with
    | none =>
      rw [pruneRightmost_cons_cons_none keep x y rest h]
      have ih := pruneRightmost_chain (keep := keep) hyr
      cases hp : pruneRightmost keep (y :: rest) with
      | nil => simp
      | cons hd tl =>
        have hhd : hd = y := by
          have hh := pruneRightmost_head? keep (y :: rest)
          rw [hp] at hh
          simpa using hh
        subst hhd
        rw [hp] at ih
        exact List.isChain_cons_cons.mpr ⟨Or.inl hxy, ih⟩
    | some suf =>
      cases suf with
      | nil =>
        obtain ⟨_, _, _, heq, _, _, _⟩ := rightmostMatch_some_spec h
        cases heq
      | cons z tail =>
        obtain ⟨pref, hrest, hxz, _hlt⟩ := rightmostMatch_cons_spec h
        rw [pruneRightmost_cons_cons_some keep x y z rest tail h]
        have hch_rest : rest.IsChain Adj := hyr.tail
        rw [hrest] at hch_rest
        have hch_zt : (z :: tail).IsChain Adj := (List.isChain_append.mp hch_rest).2.1
        have ih := pruneRightmost_chain (keep := keep) hch_zt
        cases hp : pruneRightmost keep (z :: tail) with
        | nil => simp
        | cons hd tl =>
          have hhd : hd = z := by
            have hh := pruneRightmost_head? keep (z :: tail)
            rw [hp] at hh
            simpa using hh
          subst hhd
          rw [hp] at ih
          exact List.isChain_cons_cons.mpr ⟨Or.inr hxz, ih⟩
termination_by l => l.length

private theorem getElem_one_mem_tail {α : Type*} {l : List α} (h : 1 < l.length) :
    l[1]'h ∈ l.tail := by
  cases l with
  | nil => simp at h
  | cons a tl =>
    simp only [List.tail_cons, List.getElem_cons_succ]
    exact List.getElem_mem (by simp at h; omega)

/-- Every-two-steps separation invariant: for any index `i` with
`i + 2 < (pruneRightmost keep l).length`, the elements at positions `i` and `i + 2` do NOT satisfy
`keep`. -/
theorem pruneRightmost_skip_not_keep {α : Type*} (keep : α → α → Prop) [DecidableRel keep] :
    ∀ (l : List α) (i : ℕ) (hi : i + 2 < (pruneRightmost keep l).length),
      ¬keep ((pruneRightmost keep l)[i]) ((pruneRightmost keep l)[i + 2])
  | [], _, hi => by simp [pruneRightmost] at hi
  | [x], _, hi => by simp [pruneRightmost] at hi
  | x :: y :: rest, i, hi => by
    cases h : rightmostMatch keep x rest with
    | none =>
      have hpr := pruneRightmost_cons_cons_none keep x y rest h
      simp only [hpr] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have h1lt : 1 < (pruneRightmost keep (y :: rest)).length := by
          simp only [List.length_cons] at hi; omega
        have hmem_pr := getElem_one_mem_tail h1lt
        have hsub : (pruneRightmost keep (y :: rest)).tail.Sublist rest := by
          have hs := pruneRightmost_sublist keep (y :: rest)
          cases hp : pruneRightmost keep (y :: rest) with
          | nil => simp
          | cons hd tl =>
            have hhd : hd = y := by
              have hh := pruneRightmost_head? keep (y :: rest)
              rw [hp] at hh
              simpa using hh
            subst hhd
            rw [hp] at hs
            cases hs with
            | cons _ hsub' => exact (List.sublist_cons_self _ tl).trans hsub'
            | cons_cons _ hsub' => exact hsub'
        exact (rightmostMatch_none_iff keep x rest).mp h _ (hsub.subset hmem_pr)
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j + 2 < (pruneRightmost keep (y :: rest)).length := by
          simp only [List.length_cons] at hi; omega
        exact pruneRightmost_skip_not_keep keep (y :: rest) j hj
    | some suf =>
      cases suf with
      | nil =>
        obtain ⟨_, _, _, heq, _, _, _⟩ := rightmostMatch_some_spec h
        cases heq
      | cons z tail =>
        obtain ⟨pref, _, _, heq, hrest, _, htail⟩ := rightmostMatch_some_spec h
        injection heq with hz htail_eq
        subst hz; subst htail_eq
        have _hlt : tail.length ≤ rest.length := by
          have hlen : (z :: tail).length ≤ rest.length := by rw [hrest, List.length_append]; omega
          simp only [List.length_cons] at hlen; omega
        have hpr := pruneRightmost_cons_cons_some keep x y z rest tail h
        simp only [hpr] at hi ⊢
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have h1lt : 1 < (pruneRightmost keep (z :: tail)).length := by
            simp only [List.length_cons] at hi; omega
          have hmem_pr := getElem_one_mem_tail h1lt
          have hsub : (pruneRightmost keep (z :: tail)).tail.Sublist tail := by
            have hs := pruneRightmost_sublist keep (z :: tail)
            cases hp : pruneRightmost keep (z :: tail) with
            | nil => simp
            | cons hd tl =>
              have hhd : hd = z := by
                have hh := pruneRightmost_head? keep (z :: tail)
                rw [hp] at hh
                simpa using hh
              subst hhd
              rw [hp] at hs
              cases hs with
              | cons _ hsub' => exact (List.sublist_cons_self _ tl).trans hsub'
              | cons_cons _ hsub' => exact hsub'
          exact htail _ (hsub.subset hmem_pr)
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j + 2 < (pruneRightmost keep (z :: tail)).length := by
            simp only [List.length_cons] at hi; omega
          exact pruneRightmost_skip_not_keep keep (z :: tail) j hj
termination_by l => l.length

/-- Geometric growth bound from the every-two-steps separation invariant. -/
theorem geom_growth_of_skip {α : Type*} (l : List α) (f : α → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hskip : ∀ (i : ℕ) (hi : i + 2 < l.length), γ * f (l[i + 2]) ≤ f (l[i])) :
    ∀ (k : ℕ) (hk : 2 * k < l.length), γ ^ k * f (l[2 * k]) ≤ f (l[0]) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hskip (2 * k) (by omega)
    have hpow : γ ^ (k + 1) * f (l[2 * (k + 1)]) = γ ^ k * (γ * f (l[2 * k + 2])) := by
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega
      simp only [heq, pow_succ, mul_assoc]
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hγ k)).trans h1

/-- Find-first bracket lemma on a strictly sorted list: if `l` has strictly increasing `key` values,
`start` is at least the first key, and `l.find? (fun b ↦ decide (start ≤ key b)) = some b`, then
either `b` is the head of `l`, or `b` has an immediate predecessor `b_prev` in `l` with
`key b_prev < start ≤ key b`. -/
theorem find?_bracket_of_sorted {α : Type*} (key : α → ℕ) {l : List α}
    (hsorted : (l.map key).Pairwise (· < ·)) {start : ℕ} {b : α}
    (hfind : l.find? (fun x ↦ decide (start ≤ key x)) = some b) :
    (l.head? = some b ∧ start ≤ key b) ∨
      ∃ (i : ℕ) (hi : i + 1 < l.length),
        l[i + 1] = b ∧ key (l[i]) < start ∧ start ≤ key b := by
  induction l with
  | nil => simp at hfind
  | cons a rest ih =>
    simp only [List.find?_cons] at hfind
    by_cases ha : start ≤ key a
    · simp only [ha, decide_true] at hfind
      injection hfind with hab
      subst hab
      exact Or.inl ⟨rfl, ha⟩
    · simp only [ha, decide_false] at hfind
      have hlt_a : key a < start := Nat.lt_of_not_ge ha
      have hsorted_rest : (rest.map key).Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
      rcases ih hsorted_rest hfind with ⟨hhead, hle⟩ | ⟨j, hj, hget, hlt, hle⟩
      · cases rest with
        | nil => simp at hhead
        | cons c tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact Or.inr ⟨0, by simp, rfl, hlt_a, hle⟩
      · exact Or.inr ⟨j + 1, by simp; omega, by simpa using hget, hlt, hle⟩

/-! ### Cardinality helper for bounded-length lists over a finite set -/

/-- The finite set of all lists of length at most `L` with elements in `S`. -/
noncomputable def boundedLists {α : Type*} [DecidableEq α] (S : Finset α) (L : ℕ) :
    Finset (List α) :=
  (Finset.range (L + 1)).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ S).image List.ofFn

theorem mem_boundedLists {α : Type*} [DecidableEq α] {S : Finset α} {L : ℕ} {l : List α}
    (hlen : l.length ≤ L) (hmem : ∀ x ∈ l, x ∈ S) :
    l ∈ boundedLists S L := by
  rw [boundedLists, Finset.mem_biUnion]
  refine ⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), Finset.mem_image.mpr ?_⟩
  refine ⟨fun i : Fin l.length ↦ l[i], Fintype.mem_piFinset.mpr fun i ↦ hmem _ (List.getElem_mem _),
    ?_⟩
  exact List.ofFn_getElem

theorem card_boundedLists_le {α : Type*} [DecidableEq α] (S : Finset α) (L : ℕ) :
    (boundedLists S L).card ≤ (L + 1) * max S.card 1 ^ L := by
  calc (boundedLists S L).card
      ≤ ∑ k ∈ Finset.range (L + 1),
          ((Fintype.piFinset fun _ : Fin k ↦ S).image List.ofFn).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (L + 1), (Fintype.piFinset fun _ : Fin k ↦ S).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ k ∈ Finset.range (L + 1), S.card ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Fintype.card_piFinset]
    _ ≤ ∑ _k ∈ Finset.range (L + 1), max S.card 1 ^ L := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkl : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc S.card ^ k ≤ max S.card 1 ^ k := Nat.pow_le_pow_left (le_max_left _ _) k
          _ ≤ max S.card 1 ^ L :=
              Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) hkl
    _ = (L + 1) * max S.card 1 ^ L := by
        simp [Finset.sum_const, Finset.card_range]

/-! ### Lemma `lem:counter`: deterministic sliding-window item counter (`main.tex:380-385`) -/

/-- Pruning predicate for the deterministic `(1 + η / 4)`-approximate item counter. -/
def keepCounter (η : ℝ) (b₁ b₂ : ℕ × ℕ) : Prop :=
  (b₁.2 : ℝ) ≤ (1 + η / 4) * (b₂.2 : ℝ)

/-- State of the deterministic sliding-window item counter: `(currentTime, buckets)` where each
bucket `(t, c)` records an arrival timestamp `t` of `item` and the exact count of `item` in
`[t, currentTime)`. -/
abbrev CounterState : Type :=
  ℕ × List (ℕ × ℕ)

/-- Deterministic `(1 + η / 4)`-approximate sliding-window counter for a single item `item`
(`lem:counter`, `main.tex:380-385`). On query `start : ℕ`, it outputs an underestimate `est` to
`(s.drop start).count item` satisfying `est ≤ count ≤ (1 + η / 4) * est`. -/
noncomputable def slidingWindowCounterAlg (n : ℕ) (item : Fin n) (η : ℝ) :
    Algorithm CounterState (Fin n) (ℕ → ℕ) where
  init := (0, [])
  update q a := by
    classical
    if a = item then
      let bs' := q.2.map (fun b ↦ (b.1, b.2 + 1)) ++ [(q.1, 1)]
      exact (q.1 + 1, pruneRightmost (keepCounter η) bs')
    else
      exact (q.1 + 1, q.2)
  output q start :=
    match q.2.find? (fun b ↦ decide (start ≤ b.1)) with
    | some b => b.2
    | none => 0

private structure CounterInv {n : ℕ} (item : Fin n) (η : ℝ) (s : List (Fin n))
    (q : CounterState) : Prop where
  time_eq : q.1 = s.length
  entries : ∀ b ∈ q.2, b.1 < s.length ∧ b.2 = (s.drop b.1).count item ∧ 1 ≤ b.2
  sorted : (q.2.map Prod.fst).Pairwise (· < ·)
  first_eq : match q.2.head? with
    | none => s.count item = 0
    | some b => ∀ start ≤ b.1, (s.drop start).count item = b.2
  last_eq : match q.2.getLast? with
    | none => True
    | some b => ∀ start, b.1 < start → (s.drop start).count item = 0
  chain : q.2.IsChain fun b₁ b₂ ↦
    (b₂.1 < s.length ∧
      ∀ start, b₁.1 < start → start ≤ b₂.1 → (s.drop start).count item = b₂.2) ∨
      (b₁.2 : ℝ) ≤ (1 + η / 4) * (b₂.2 : ℝ)
  skip : ∀ (i : ℕ) (hi : i + 2 < q.2.length), ¬keepCounter η (q.2[i]) (q.2[i + 2])

private theorem count_drop_append_single {n : ℕ} (s : List (Fin n)) (a item : Fin n) (start : ℕ) :
    ((s ++ [a]).drop start).count item =
      (s.drop start).count item + if start ≤ s.length ∧ a = item then 1 else 0 := by
  by_cases hst : start ≤ s.length
  · rw [List.drop_append_of_le_length hst, List.count_append]
    by_cases ha : a = item
    · subst ha; simp [hst]
    · simp [hst, ha]
  · have hge : (s ++ [a]).length ≤ start := by simp; omega
    have hge_s : s.length ≤ start := by omega
    rw [List.drop_of_length_le hge, List.drop_of_length_le hge_s]
    simp [hst]

private theorem count_drop_antitone {α : Type*} [DecidableEq α] (s : List α) (x : α)
    {a b : ℕ} (hab : a ≤ b) :
    (s.drop b).count x ≤ (s.drop a).count x := by
  have heq : s.drop a = (s.drop a).take (b - a) ++ (s.drop a).drop (b - a) :=
    (List.take_append_drop _ _).symm
  rw [List.drop_drop, Nat.add_sub_of_le hab] at heq
  rw [heq, List.count_append]
  omega

private theorem counterInv_state {n : ℕ} (item : Fin n) {η : ℝ} (hη : 0 < η) (s : List (Fin n)) :
    CounterInv item η s ((slidingWindowCounterAlg n item η).state s) := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [Algorithm.state, slidingWindowCounterAlg],
      by simp [Algorithm.state, slidingWindowCounterAlg],
      by simp [Algorithm.state, slidingWindowCounterAlg],
      by simp [Algorithm.state, slidingWindowCounterAlg],
      by simp [Algorithm.state, slidingWindowCounterAlg],
      by simp [Algorithm.state, slidingWindowCounterAlg]⟩
  | append_singleton s a ih =>
    have hst : (slidingWindowCounterAlg n item η).state (s ++ [a]) =
        (slidingWindowCounterAlg n item η).update
          ((slidingWindowCounterAlg n item η).state s) a := by
      rw [Algorithm.state_append]; rfl
    rw [hst]
    set q := (slidingWindowCounterAlg n item η).state s
    have htime := ih.time_eq
    by_cases ha : a = item
    · subst ha
      let bs' : List (ℕ × ℕ) := q.2.map (fun b ↦ (b.1, b.2 + 1)) ++ [(q.1, 1)]
      have hupd : (slidingWindowCounterAlg n a η).update q a =
          (q.1 + 1, pruneRightmost (keepCounter η) bs') := by
        simp [slidingWindowCounterAlg, bs']
      rw [hupd]
      have hent_bs' : ∀ b ∈ bs', b.1 < (s ++ [a]).length ∧
          b.2 = ((s ++ [a]).drop b.1).count a ∧ 1 ≤ b.2 := by
        intro b hb
        simp only [bs', List.mem_append, List.mem_map, List.mem_singleton] at hb
        rcases hb with ⟨b₀, hb₀, rfl⟩ | rfl
        · obtain ⟨hlt, hcnt, h1⟩ := ih.entries b₀ hb₀
          refine ⟨by simp; omega, ?_, by omega⟩
          rw [count_drop_append_single, hcnt]
          simp [hlt.le]
        · refine ⟨by simp [htime], ?_, le_rfl⟩
          rw [htime, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
          simp
      have hsorted_bs' : (bs'.map Prod.fst).Pairwise (· < ·) := by
        have hmap : bs'.map Prod.fst = q.2.map Prod.fst ++ [q.1] := by
          simp [bs', List.map_map, Function.comp_def]
        rw [hmap, List.pairwise_append]
        refine ⟨ih.sorted, List.pairwise_singleton _ _, ?_⟩
        intro t ht t' ht'
        simp only [List.mem_singleton] at ht'
        subst ht'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        rw [htime]
        exact (ih.entries b hb).1
      have hch_bs' : bs'.IsChain fun b₁ b₂ ↦
          (b₂.1 < (s ++ [a]).length ∧
            ∀ start, b₁.1 < start → start ≤ b₂.1 → ((s ++ [a]).drop start).count a = b₂.2) ∨
            (b₁.2 : ℝ) ≤ (1 + η / 4) * (b₂.2 : ℝ) := by
        let f : ℕ × ℕ → ℕ × ℕ := fun b ↦ (b.1, b.2 + 1)
        have hch_map : (q.2.map f).IsChain fun b₁ b₂ ↦
            (b₂.1 < (s ++ [a]).length ∧
              ∀ start, b₁.1 < start → start ≤ b₂.1 → ((s ++ [a]).drop start).count a = b₂.2) ∨
              (b₁.2 : ℝ) ≤ (1 + η / 4) * (b₂.2 : ℝ) := by
          rw [List.isChain_map]
          refine ih.chain.imp fun b₁ b₂ h ↦ ?_
          rcases h with ⟨hlt2, h1⟩ | h2
          · left
            refine ⟨by simp [f]; omega, fun start hs1 hs2 ↦ ?_⟩
            have hle_s : start ≤ s.length := hs2.trans hlt2.le
            rw [count_drop_append_single, h1 start hs1 hs2]
            simp [f, hle_s]
          · right
            simp only [f, Nat.cast_add, Nat.cast_one]
            nlinarith
        rw [List.isChain_append]
        refine ⟨hch_map, List.isChain_singleton _, ?_⟩
        intro b₁ hb₁ b₂ hb₂
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb₂
        subst hb₂
        rw [List.getLast?_map] at hb₁
        cases hlast : q.2.getLast? with
        | none => rw [hlast] at hb₁; simp at hb₁
        | some bl =>
          rw [hlast] at hb₁
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hb₁
          subst hb₁
          left
          refine ⟨by simp [htime], fun start hs1 hs2 ↦ ?_⟩
          have hlast_eq := ih.last_eq
          rw [hlast] at hlast_eq
          rw [count_drop_append_single, hlast_eq start hs1]
          simp [htime] at hs2 ⊢
          omega
      refine ⟨by simp [htime], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        exact hent_bs' b ((pruneRightmost_sublist (keepCounter η) bs').subset hb)
      · exact hsorted_bs'.sublist ((pruneRightmost_sublist (keepCounter η) bs').map Prod.fst)
      · rw [pruneRightmost_head?]
        cases hq : q.2 with
        | nil =>
          have h0 : s.count a = 0 := by simpa [hq] using ih.first_eq
          simp only [bs', hq, List.map_nil, List.nil_append, List.head?_cons]
          intro start hle
          have hdrop0 : (s.drop start).count a = 0 := by
            have := count_drop_antitone s a (Nat.zero_le start)
            simp only [List.drop_zero, h0, Nat.le_zero] at this
            exact this
          rw [count_drop_append_single, hdrop0]
          simp [htime] at hle ⊢
          omega
        | cons hd tl =>
          have hfirst : ∀ start ≤ hd.1, (s.drop start).count a = hd.2 := by
            simpa [hq] using ih.first_eq
          have hlt_hd : hd.1 < s.length := (ih.entries hd (by simp [hq])).1
          simp only [bs', hq, List.map_cons, List.cons_append, List.head?_cons]
          intro start hle
          rw [count_drop_append_single, hfirst start hle]
          have hle_s : start ≤ s.length := hle.trans hlt_hd.le
          simp [hle_s]
      · rw [pruneRightmost_getLast?]
        have hgl : bs'.getLast? = some (q.1, 1) := by
          simp [bs']
        rw [hgl]
        intro start hgt
        have hge : (s ++ [a]).length ≤ start := by simp [htime] at hgt ⊢; omega
        rw [List.drop_of_length_le hge]
        simp
      · refine (pruneRightmost_chain hch_bs').imp fun b₁ b₂ h ↦ ?_
        rcases h with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inr h3
      · exact pruneRightmost_skip_not_keep (keepCounter η) bs'
    · have hupd : (slidingWindowCounterAlg n item η).update q a = (q.1 + 1, q.2) := by
        simp [slidingWindowCounterAlg, ha]
      rw [hupd]
      refine ⟨by simp [htime], ?_, ih.sorted, ?_, ?_, ?_, ih.skip⟩
      · intro b hb
        obtain ⟨hlt, hcnt, h1⟩ := ih.entries b hb
        refine ⟨by simp; omega, ?_, h1⟩
        rw [count_drop_append_single, hcnt]
        simp [ha]
      · have hfirst := ih.first_eq
        cases hq : q.2.head? with
        | none =>
          rw [hq] at hfirst
          simp [List.count_append, hfirst, ha]
        | some b =>
          rw [hq] at hfirst
          intro start hle
          rw [count_drop_append_single, hfirst start hle]
          simp [ha]
      · have hlast := ih.last_eq
        cases hq : q.2.getLast? with
        | none => trivial
        | some b =>
          rw [hq] at hlast
          intro start hgt
          rw [count_drop_append_single, hlast start hgt]
          simp [ha]
      · refine ih.chain.imp fun b₁ b₂ h ↦ ?_
        rcases h with ⟨hlt2, h1⟩ | h2
        · left
          refine ⟨by simp; omega, fun start hs1 hs2 ↦ ?_⟩
          rw [count_drop_append_single, h1 start hs1 hs2]
          simp [ha]
        · exact Or.inr h2

/-- **Lemma `lem:counter` (Accuracy, `main.tex:380-385`)**:
For every stream `s`, item `item`, accuracy `η > 0`, and every suffix start time `start : ℕ`
(simultaneously for every window `W = s.length - start` and every prefix `s.take u`),
`slidingWindowCounterAlg n item η` deterministically outputs an underestimate `est` satisfying
`est ≤ (s.drop start).count item ≤ (1 + η / 4) * est`. -/
theorem slidingWindowCounter_correct {n : ℕ} (item : Fin n) {η : ℝ} (hη : 0 < η)
    (s : List (Fin n)) (start : ℕ) :
    (slidingWindowCounterAlg n item η).run s start ≤ (s.drop start).count item ∧
      ((s.drop start).count item : ℝ) ≤
        (1 + η / 4) * ((slidingWindowCounterAlg n item η).run s start : ℝ) := by
  have hinv := counterInv_state item hη s
  set q := (slidingWindowCounterAlg n item η).state s
  have hrun : (slidingWindowCounterAlg n item η).run s start =
      match q.2.find? (fun b ↦ decide (start ≤ b.1)) with
      | some b => b.2
      | none => 0 := rfl
  rw [hrun]
  cases hfind : q.2.find? (fun b ↦ decide (start ≤ b.1)) with
  | none =>
    simp only
    have hnone : ∀ b ∈ q.2, b.1 < start := by
      intro b hb
      have hff := List.find?_eq_none.mp hfind b hb
      simp only [decide_eq_true_eq, not_le] at hff
      exact hff
    have hcnt0 : (s.drop start).count item = 0 := by
      cases hgl : q.2.getLast? with
      | none =>
        have hnil : q.2 = [] := List.getLast?_eq_none_iff.mp hgl
        have h0 : s.count item = 0 := by simpa [hnil] using hinv.first_eq
        have hle := count_drop_antitone s item (Nat.zero_le start)
        simp only [List.drop_zero, h0, Nat.le_zero] at hle
        exact hle
      | some bl =>
        have hmem : bl ∈ q.2 := List.mem_of_getLast? hgl
        have hlast := hinv.last_eq
        rw [hgl] at hlast
        exact hlast start (hnone bl hmem)
    simp [hcnt0]
  | some b =>
    simp only
    rcases find?_bracket_of_sorted Prod.fst hinv.sorted hfind with
      ⟨hhead, hle⟩ | ⟨i, hi, hget, hlt, hle⟩
    · have hfirst := hinv.first_eq
      rw [hhead] at hfirst
      rw [hfirst start hle]
      refine ⟨le_rfl, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) b.2]
    · have hb_mem : b ∈ q.2 := by rw [← hget]; exact List.getElem_mem _
      have hb_ent := hinv.entries b hb_mem
      have hlo : b.2 ≤ (s.drop start).count item := by
        rw [hb_ent.2.1]
        exact count_drop_antitone s item hle
      refine ⟨hlo, ?_⟩
      have hch := (List.isChain_iff_getElem.mp hinv.chain) i hi
      rw [hget] at hch
      rcases hch with ⟨_, heq⟩ | hrat
      · rw [heq start hlt hle]
        nlinarith [Nat.cast_nonneg (α := ℝ) b.2]
      · have hb1_mem : q.2[i] ∈ q.2 := List.getElem_mem _
        have hb1_ent := hinv.entries (q.2[i]) hb1_mem
        have hhi : (s.drop start).count item ≤ (q.2[i]).2 := by
          rw [hb1_ent.2.1]
          exact count_drop_antitone s item hlt.le
        exact (Nat.cast_le.mpr hhi).trans hrat

/-- Bucket-count upper bound for `slidingWindowCounterAlg`: if `(m : ℝ) < (1 + η / 4) ^ K`, then
the counter maintains at most `2 * K` buckets on any stream of length `≤ m`. -/
theorem slidingWindowCounter_buckets_le {n : ℕ} (item : Fin n) {η : ℝ} (hη : 0 < η)
    {m K : ℕ} (hK : (m : ℝ) < (1 + η / 4) ^ K) {s : List (Fin n)} (hs : s.length ≤ m) :
    ((slidingWindowCounterAlg n item η).state s).2.length ≤ 2 * K := by
  have hinv := counterInv_state item hη s
  set bs := ((slidingWindowCounterAlg n item η).state s).2
  by_contra hgt
  push Not at hgt
  have hskip : ∀ (i : ℕ) (hi : i + 2 < bs.length),
      (1 + η / 4) * (bs[i + 2].2 : ℝ) ≤ (bs[i].2 : ℝ) := fun i hi ↦
    le_of_lt (not_le.mp (hinv.skip i hi))
  have hgeom := geom_growth_of_skip bs (fun b ↦ (b.2 : ℝ)) (by positivity) hskip K (by omega)
  have hpos_last : (1 : ℝ) ≤ (bs[2 * K].2 : ℝ) := by
    exact_mod_cast (hinv.entries (bs[2 * K]) (List.getElem_mem (l := bs) (n := 2 * K) hgt)).2.2
  have hhead_le : (bs[0].2 : ℝ) ≤ (m : ℝ) := by
    have h0lt : 0 < bs.length := by omega
    have h1 := (hinv.entries (bs[0]) (List.getElem_mem (l := bs) (n := 0) h0lt)).2.1
    have h2 : (s.drop (bs[0]).1).count item ≤ s.length :=
      (List.count_le_length).trans (List.length_drop ▸ Nat.sub_le _ _)
    exact_mod_cast (h1 ▸ h2).trans hs
  have hpow_le : (1 + η / 4 : ℝ) ^ K ≤ (bs[0].2 : ℝ) := by
    calc (1 + η / 4 : ℝ) ^ K = (1 + η / 4 : ℝ) ^ K * 1 := (mul_one _).symm
      _ ≤ (1 + η / 4 : ℝ) ^ K * (bs[2 * K].2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpos_last (pow_nonneg (by positivity) K)
      _ ≤ (bs[0].2 : ℝ) := hgeom
  linarith

/-- State-entry bounds for `slidingWindowCounterAlg`: timestamp equals `s.length`, and every stored
bucket `(t, c)` satisfies `t < s.length` and `c ≤ s.length`. -/
theorem slidingWindowCounterAlg_state_bounds {n : ℕ} (item : Fin n) {η : ℝ} (hη : 0 < η)
    (s : List (Fin n)) :
    let q := (slidingWindowCounterAlg n item η).state s
    q.1 = s.length ∧ ∀ c ∈ q.2, c.1 < s.length ∧ c.2 ≤ s.length := by
  have hinv := counterInv_state item hη s
  refine ⟨hinv.time_eq, fun c hc ↦ ?_⟩
  obtain ⟨hlt, hcnt, _⟩ := hinv.entries c hc
  refine ⟨hlt, ?_⟩
  rw [hcnt]
  exact List.count_le_length.trans (List.length_drop ▸ Nat.sub_le _ _)

/-- **Lemma `lem:counter` (Space bound, `main.tex:384`)**:
On streams of length at most `m`, `slidingWindowCounterAlg n item η` uses at most `b` bits of
memory whenever `(m : ℝ) < (1 + η / 4) ^ K` and
`(m + 1) * (2 * K + 1) * ((m + 1) ^ 2) ^ (2 * K) ≤ 2 ^ b`, i.e., `O((1 / η) log² m)` bits. -/
theorem slidingWindowCounter_spaceLE {n : ℕ} (item : Fin n) {η : ℝ} (hη : 0 < η)
    {m K b : ℕ} (hK : (m : ℝ) < (1 + η / 4) ^ K)
    (hb : (m + 1) * (2 * K + 1) * ((m + 1) ^ 2) ^ (2 * K) ≤ 2 ^ b) :
    (slidingWindowCounterAlg n item η).SpaceLE m b := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  let T : Finset CounterState := Finset.range (m + 1) ×ˢ boundedLists S (2 * K)
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hinv := counterInv_state item hη s
    have htime := hinv.time_eq
    have hlen := slidingWindowCounter_buckets_le item hη hK hs
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range]
    refine ⟨by omega, mem_boundedLists hlen fun c hc ↦ ?_⟩
    obtain ⟨hlt, hcnt, _⟩ := hinv.entries c hc
    have hc_le : c.2 ≤ m := by
      have h2 : (s.drop c.1).count item ≤ s.length :=
        (List.count_le_length).trans (List.length_drop ▸ Nat.sub_le _ _)
      omega
    simp only [S, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · have hS : S.card = (m + 1) ^ 2 := by
      simp [S, Finset.card_product, Finset.card_range, sq]
    have hmax : max S.card 1 = (m + 1) ^ 2 := by
      rw [hS]
      exact max_eq_left (by nlinarith)
    have hbl := card_boundedLists_le S (2 * K)
    rw [hmax] at hbl
    calc T.card = (m + 1) * (boundedLists S (2 * K)).card := by
          simp [T, Finset.card_product, Finset.card_range]
      _ ≤ (m + 1) * ((2 * K + 1) * ((m + 1) ^ 2) ^ (2 * K)) :=
          Nat.mul_le_mul_left (m + 1) hbl
      _ = (m + 1) * (2 * K + 1) * ((m + 1) ^ 2) ^ (2 * K) := by ring
      _ ≤ 2 ^ b := hb

/-! ### Checkpoint expiration helper -/

/-- Drop all prefix checkpoints strictly older than the rightmost checkpoint `≤ wStart`. -/
def dropExpired {α : Type*} (wStart : ℕ) : List (ℕ × α) → List (ℕ × α)
  | [] => []
  | [b] => [b]
  | b₁ :: b₂ :: rest =>
    if b₂.1 ≤ wStart then dropExpired wStart (b₂ :: rest)
    else b₁ :: b₂ :: rest

theorem dropExpired_singleton {α : Type*} (wStart : ℕ) (b : ℕ × α) :
    dropExpired wStart [b] = [b] := by
  simp [dropExpired]

theorem dropExpired_sublist {α : Type*} (wStart : ℕ) :
    ∀ l : List (ℕ × α), (dropExpired wStart l).Sublist l
  | [] => by simp [dropExpired]
  | [b] => by simp [dropExpired]
  | b₁ :: b₂ :: rest => by
    rw [dropExpired]
    split_ifs
    · exact (dropExpired_sublist wStart (b₂ :: rest)).trans (List.sublist_cons_self b₁ _)
    · exact List.Sublist.refl _

theorem dropExpired_getLast? {α : Type*} (wStart : ℕ) :
    ∀ l : List (ℕ × α), (dropExpired wStart l).getLast? = l.getLast?
  | [] => by simp [dropExpired]
  | [b] => by simp [dropExpired]
  | b₁ :: b₂ :: rest => by
    rw [dropExpired]
    split_ifs
    · rw [dropExpired_getLast? wStart (b₂ :: rest)]
      simp
    · rfl

theorem dropExpired_head_le {α : Type*} (wStart : ℕ) :
    ∀ {l : List (ℕ × α)} {b₀ : ℕ × α}, l.head? = some b₀ → b₀.1 ≤ wStart →
      ∃ b', (dropExpired wStart l).head? = some b' ∧ b'.1 ≤ wStart
  | [], _, h, _ => by simp at h
  | [b], b₀, h, hle => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨b, by simp [dropExpired], hle⟩
  | b₁ :: b₂ :: rest, b₀, h, hle => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [dropExpired]
    split_ifs with h2
    · exact dropExpired_head_le wStart rfl h2
    · exact ⟨b₁, rfl, hle⟩

theorem dropExpired_of_head_gt {α : Type*} (wStart : ℕ) {l : List (ℕ × α)} {b₀ : ℕ × α}
    (hsort : (l.map Prod.fst).Pairwise (· < ·)) (hhead : l.head? = some b₀) (hgt : wStart < b₀.1) :
    dropExpired wStart l = l := by
  cases l with
  | nil => simp at hhead
  | cons b₁ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil => rfl
    | cons b₂ rest =>
      simp only [List.map_cons, List.pairwise_cons] at hsort
      have hlt : b₁.1 < b₂.1 := hsort.1 b₂.1 List.mem_cons_self
      have hnot : ¬(b₂.1 ≤ wStart) := by omega
      simp [dropExpired, hnot]

theorem dropExpired_isChain {α : Type*} (wStart : ℕ) {R : (ℕ × α) → (ℕ × α) → Prop} :
    ∀ {l : List (ℕ × α)}, l.IsChain R → (dropExpired wStart l).IsChain R
  | [], h => h
  | [b], h => h
  | b₁ :: b₂ :: rest, h => by
    rw [dropExpired]
    split_ifs
    · exact dropExpired_isChain wStart (List.isChain_cons_cons.mp h).2
    · exact h

end Papers.arxiv_2109_01635
