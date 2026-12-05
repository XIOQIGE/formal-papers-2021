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
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2102_12824.Defs
public import Papers.arxiv_2102_12824.FailurePath

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.IntervalCases

/-!
# Algorithm 1 (`Build-HOG`), Trie Contraction, and Paper Examples

Pure functional formalization and correctness proof of **Algorithm 1** (`alg:computehog`,
`main.tex:251-280`) together with the linear-pass Aho–Corasick trie contraction to `HOG(P)`
(`main.tex:277, 282`) and concrete machine-checked witnesses reproducing Figures 1 and 2 of
`arXiv:2102.12824` (`main.tex:99, 192, 211, 225, 249, 284-292`).

## Main definitions

* `Papers.«arxiv-2102.12824».Alg1State`, `alg1WhileStep`, `alg1WhileLoop`, `alg1ForStep`,
  `alg1Run`, `buildHOGVertices`: literal line-by-line state machine of Algorithm 1
  (`main.tex:259-276`), tracking `marked` vertices and `Child(u)` sets.
* `Papers.«arxiv-2102.12824».nearestMarkedPrefix`, `nearestMarkedSuffix`,
  `contractedHOG`: single-pass contraction of unmarked Aho–Corasick trie nodes into tree edges
  `E₁` and failure links `E₂` (`main.tex:277, 282`).
* `Papers.«arxiv-2102.12824».buildHOG`: complete pure functional Algorithm 1 returning a
  `HierarchicalOverlapGraph α`.

## Main results

* `Papers.«arxiv-2102.12824».buildHOGVertices_eq_hogVertices`: Algorithm 1 marks precisely
  `V = P ∪ Ov(P) ∪ {ε}` (`hogVertices P`).
* `Papers.«arxiv-2102.12824».contractedHOG_eq`: trie contraction on any `V ⊆ trieNodes P`
  containing `[]` yields `mkHierarchicalOverlapGraph V`.
* `Papers.«arxiv-2102.12824».buildHOG_eq_hog`: `buildHOG P = hog P`.
* Concrete joint non-vacuity and benchmark witnesses reproducing Figure 1 (`fig1Patterns`) and
  Figure 2 (`fig2Patterns`) of `arXiv:2102.12824`.
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.Lean.KMP

variable {α : Type*} [DecidableEq α]

/-! ## Algorithm 1 (`alg:computehog`, `main.tex:251-280`) -/

/-- Mutable state of Algorithm 1 (`main.tex:259-276`): the set `marked` of trie nodes included in
`HOG(P)` so far and the map `child u` representing `Child(u)`. -/
@[ext]
structure Alg1State (α : Type*) where
  /-- Trie nodes currently marked for inclusion in `HOG(P)`. -/
  marked : Finset (List α)
  /-- `Child(u)`: previously visited failure-path nodes `u'` with `up(u') = u`. -/
  child : List α → Finset (List α)

/-- Initial state after lines 6–7 of Algorithm 1 (`main.tex:259-260`): `root` (`[]`) is marked
and `Child(u) = ∅` for every node `u`. -/
def Alg1State.init : Alg1State α where
  marked := {[]}
  child _ := ∅

/-- One iteration of the `while u ≠ root` loop (lines 11–19 of Algorithm 1, `main.tex:264-275`):
computes `I(u) = |R(u)| - ∑_{u' ∈ Child(u)} |R(u')|`, marks `u` if `I(u) > 0`, clears `Child(u)`,
and inserts `u` into `Child(up(u))`. -/
def alg1WhileStep (P : List (List α)) (st : Alg1State α) (u : List α) : Alg1State α :=
  let val := (properPrefixSet P u).card - ∑ u' ∈ st.child u, (properPrefixSet P u').card
  let marked' := if 0 < val then insert u st.marked else st.marked
  let childCleared := Function.update st.child u ∅
  let child' :=
    match up P u with
    | none => childCleared
    | some w => Function.update childCleared w (insert u (childCleared w))
  ⟨marked', child'⟩

/-- The `while u ≠ root` loop of Algorithm 1 (`main.tex:264-275`), following failure links from
`u` until reaching `[]`. -/
def alg1WhileLoop (P : List (List α)) (st : Alg1State α) (u : List α) : Alg1State α :=
  match u with
  | [] => st
  | a :: as => alg1WhileLoop P (alg1WhileStep P st (a :: as)) (failure P (a :: as))
termination_by u.length
decreasing_by exact length_failure_lt P (List.cons_ne_nil a as)

/-- One iteration of the `for i ← 1 to n` loop of Algorithm 1 (`main.tex:261-276`): marks `s` and
runs `alg1WhileLoop` starting from `s`. -/
def alg1ForStep (P : List (List α)) (st : Alg1State α) (s : List α) : Alg1State α :=
  alg1WhileLoop P ⟨insert s st.marked, st.child⟩ s

/-- Execute lines 6–19 of Algorithm 1 over all strings `s ∈ P`. -/
def alg1Run (P : List (List α)) : Alg1State α :=
  P.foldl (alg1ForStep P) Alg1State.init

/-- Vertex set marked by Algorithm 1 (`main.tex:259-276`). -/
def buildHOGVertices (P : List (List α)) : Finset (List α) :=
  (alg1Run P).marked

/-- Loop invariant for `alg1WhileLoop P` at step `k` along `failurePath P s`:
* every non-root node outside `{v_k, …, v_{l-1}}` has `Child(v) = ∅`, and
* for each `k ≤ j < l`, `Child(v_j)` holds precisely `{v_m | 0 ≤ m < k ∧ up(v_m) = v_j}`. -/
private def ChildInv (P : List (List α)) (s : List α) (k : ℕ)
    (child : List α → Finset (List α)) : Prop :=
  (∀ v, v ≠ [] → (∀ j, k ≤ j → (hj : j < (failurePath P s).length) →
      (failurePath P s)[j]'hj ≠ v) → child v = ∅) ∧
  (∀ j, k ≤ j → (hj : j + 1 < (failurePath P s).length) →
    child ((failurePath P s)[j]'(Nat.lt_of_succ_lt hj)) =
      ((Finset.range k).filter
        (fun m => up P ((failurePath P s).getD m []) =
          some ((failurePath P s)[j]'(Nat.lt_of_succ_lt hj)))).image
        (fun m => (failurePath P s).getD m []))

private theorem childInv_zero {P : List (List α)} {s : List α} {child : List α → Finset (List α)}
    (hempty : ∀ v, v ≠ [] → child v = ∅) : ChildInv P s 0 child :=
  ⟨fun v hv _ => hempty v hv, fun j _ hj => by
    simp only [Finset.range_zero, Finset.filter_empty, Finset.image_empty]
    exact hempty _ (failurePath_getElem_ne_nil P s hj)⟩

private theorem getD_eq_getElem {β : Type*} (l : List β) (i : ℕ) (d : β) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem childInv_step {P : List (List α)} {s : List α} {k : ℕ}
    (hk : k + 1 < (failurePath P s).length) {st : Alg1State α}
    (hinv : ChildInv P s k st.child) :
    let u := (failurePath P s)[k]'(Nat.lt_of_succ_lt hk)
    let st' := alg1WhileStep P st u
    ChildInv P s (k + 1) st'.child ∧
      st'.marked = if 0 < (auxSet P s k 0).card then insert u st.marked else st.marked := by
  set v := failurePath P s with hv_def
  set u := v[k]'(Nat.lt_of_succ_lt hk)
  have hu_ne : u ≠ [] := failurePath_getElem_ne_nil P s hk
  have hnd : v.Nodup := nodup_failurePath P s
  -- Evaluate `∑ u' ∈ st.child u, |R(u')|` using `hinv.2 k le_rfl hk`.
  have hchild_u : st.child u =
      ((Finset.range k).filter (fun m => up P (v.getD m []) = some u)).image
        (fun m => v.getD m []) := hinv.2 k le_rfl hk
  have hinj_on : Set.InjOn (fun m => v.getD m [])
      ↑((Finset.range k).filter (fun m => up P (v.getD m []) = some u)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
    have h2 : m₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
    have hlt1 : m₁ < v.length := lt_trans h1 (Nat.lt_of_succ_lt hk)
    have hlt2 : m₂ < v.length := lt_trans h2 (Nat.lt_of_succ_lt hk)
    dsimp only at heq
    rw [getD_eq_getElem _ _ _ hlt1, getD_eq_getElem _ _ _ hlt2] at heq
    rw [List.nodup_iff_injective_getElem] at hnd
    exact congrArg Fin.val (hnd (a₁ := ⟨m₁, hlt1⟩) (a₂ := ⟨m₂, hlt2⟩) heq)
  have hsum_eq : ∑ u' ∈ st.child u, (properPrefixSet P u').card =
      ∑ m ∈ (Finset.range k).filter (fun m => up P (v.getD m []) = some u),
        (properPrefixSet P (v.getD m [])).card := by
    rw [hchild_u, Finset.sum_image hinj_on]
  have hval_eq :
      (properPrefixSet P u).card - ∑ u' ∈ st.child u, (properPrefixSet P u').card =
        (auxSet P s k 0).card := by
    rw [hsum_eq]
    have hadd := card_auxSet_zero_add_sum_up P s (Nat.lt_of_succ_lt hk)
    dsimp only [u, v]
    omega
  -- Locate `up P u = some v[p]` at a unique strictly later index `k < p < v.length`.
  obtain ⟨p, hp_lt, hkp, hup_eq⟩ := exists_index_of_up_failurePath P s hk
  set w := v[p]'hp_lt
  have hwu : w ≠ u := by
    intro heq
    have := failurePath_length_strictAnti P s hkp hp_lt
    dsimp only [w, u, v] at heq
    rw [heq] at this; omega
  have hgetK : v.getD k [] = u := getD_eq_getElem _ _ _ (Nat.lt_of_succ_lt hk)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Non-root nodes outside `{v_{k+1}, …, v_{l-1}}` have empty `Child`.
    intro x hx_ne hx_out
    dsimp only [alg1WhileStep]
    rw [hup_eq]
    dsimp only
    have hxw : x ≠ w := by
      intro rfl
      exact hx_out p hkp hp_lt rfl
    rw [Function.update_of_ne hxw]
    by_cases hxu : x = u
    · subst hxu; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hxu]
      refine hinv.1 x hx_ne fun j hkj hj => ?_
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact Ne.symm hxu
      · exact hx_out j hlt hj
  · -- For `k + 1 ≤ j < l`, `Child(v_j)` matches the filtered image over `range (k + 1)`.
    intro j hkj hj
    dsimp only [alg1WhileStep]
    rw [hup_eq]
    dsimp only
    have hj_lt : j < v.length := Nat.lt_of_succ_lt hj
    have hju : v[j]'hj_lt ≠ u := by
      intro heq
      have := failurePath_length_strictAnti P s hkj hj_lt
      dsimp only [u, v] at heq
      rw [heq] at this; omega
    have hprev := hinv.2 j (Nat.le_of_succ_le hkj) hj
    by_cases hjw : v[j]'hj_lt = w
    · rw [hjw, Function.update_self, Function.update_of_ne hwu, ← hjw, hprev]
      have hcond : up P (v.getD k []) = some (v[j]'hj_lt) := by
        rw [hgetK, hjw]; exact hup_eq
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.image_insert, hgetK]
      · exact absurd hcond ‹_›
    · rw [Function.update_of_ne hjw, Function.update_of_ne hju, hprev]
      have hcond : ¬ (up P (v.getD k []) = some (v[j]'hj_lt)) := by
        rw [hgetK, hup_eq]
        intro heq
        exact hjw (Option.some.inj heq).symm
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · exact absurd ‹_› hcond
      · rfl
  · -- Marked update matches `0 < |I_k(0)|`.
    dsimp only [alg1WhileStep]
    rw [hval_eq]

private theorem alg1WhileLoop_nil (P : List (List α)) (st : Alg1State α) :
    alg1WhileLoop P st [] = st := by
  rw [alg1WhileLoop]

private theorem alg1WhileLoop_of_ne_nil (P : List (List α)) (st : Alg1State α) {u : List α}
    (hu : u ≠ []) :
    alg1WhileLoop P st u = alg1WhileLoop P (alg1WhileStep P st u) (failure P u) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a as => rw [alg1WhileLoop]

private theorem alg1WhileLoop_spec {P : List (List α)} {s : List α} :
    ∀ (rem k : ℕ) (hk : k < (failurePath P s).length)
      (_hrem : k + rem = (failurePath P s).length - 1) (st : Alg1State α),
      ChildInv P s k st.child →
      let st' := alg1WhileLoop P st ((failurePath P s)[k]'hk)
      (∀ v, v ≠ [] → st'.child v = ∅) ∧
      ∀ x, x ∈ st'.marked ↔
        x ∈ st.marked ∨
          ∃ (j : ℕ) (hj : j + 1 < (failurePath P s).length),
            k ≤ j ∧ (auxSet P s j 0).Nonempty ∧
              (failurePath P s)[j]'(Nat.lt_of_succ_lt hj) = x
  | 0, k, hk, hrem, st, hinv => by
    have hk_last : k = (failurePath P s).length - 1 := by omega
    have hu_nil : (failurePath P s)[k]'hk = [] := by
      have hlast := failurePath_getLast P s
      rw [List.getLast_eq_getElem] at hlast
      simpa [hk_last] using hlast
    rw [hu_nil, alg1WhileLoop_nil]
    refine ⟨fun v hv => hinv.1 v hv fun j hkj hj => ?_, fun x => ?_⟩
    · have hj_eq : j = k := by omega
      subst hj_eq; rw [hu_nil]; exact hv.symm
    · simp only [iff_self_or]
      rintro ⟨j, hj, hkj, -, -⟩
      omega
  | rem + 1, k, hk, hrem, st, hinv => by
    have hk1 : k + 1 < (failurePath P s).length := by omega
    have hu_ne : (failurePath P s)[k]'hk ≠ [] := failurePath_getElem_ne_nil P s hk1
    rw [alg1WhileLoop_of_ne_nil P st hu_ne]
    obtain ⟨hinv', hmarked'⟩ := childInv_step hk1 hinv
    have hstep_eq : failure P ((failurePath P s)[k]'hk) = (failurePath P s)[k + 1]'hk1 :=
      (failurePath_getElem_succ P s hk1).symm
    rw [hstep_eq]
    obtain ⟨hempty, hmem⟩ := alg1WhileLoop_spec rem (k + 1) hk1 (by omega)
      (alg1WhileStep P st ((failurePath P s)[k]'hk)) hinv'
    refine ⟨hempty, fun x => ?_⟩
    rw [hmem, hmarked']
    constructor
    · rintro (hx | ⟨j, hj, hkj, hne, rfl⟩)
      · split_ifs at hx with hpos
        · rcases Finset.mem_insert.mp hx with rfl | hx_old
          · exact Or.inr ⟨k, hk1, le_rfl, Finset.card_pos.mp hpos, rfl⟩
          · exact Or.inl hx_old
        · exact Or.inl hx
      · exact Or.inr ⟨j, hj, Nat.le_of_succ_le hkj, hne, rfl⟩
    · rintro (hx | ⟨j, hj, hkj, hne, rfl⟩)
      · left
        split_ifs
        · exact Finset.mem_insert_of_mem hx
        · exact hx
      · rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
        · left
          have hpos : 0 < (auxSet P s k 0).card := Finset.card_pos.mpr hne
          split_ifs
          exact Finset.mem_insert_self _ _
        · exact Or.inr ⟨j, hj, hlt, hne, rfl⟩

/-- Specification of one outer-loop step `alg1ForStep P st s` for `s ∈ P`. -/
theorem alg1ForStep_spec {P : List (List α)} {s : List α} (hs : s ∈ P) {st : Alg1State α}
    (h0 : [] ∈ st.marked) (hempty : ∀ v, v ≠ [] → st.child v = ∅) :
    let st' := alg1ForStep P st s
    [] ∈ st'.marked ∧
    (∀ v, v ≠ [] → st'.child v = ∅) ∧
    ∀ x, x ∈ st'.marked ↔
      x ∈ st.marked ∨ x = s ∨ ∃ t ∈ P, IsLongestOverlap s t x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  let idx : Fin P.length := ⟨i, hi⟩
  have hlen_pos := failurePath_length_pos P P[idx]
  have h0_eq : (failurePath P P[idx])[0]'hlen_pos = P[idx] := failurePath_getElem_zero P P[idx]
  dsimp only [alg1ForStep]
  change let st' := alg1WhileLoop P ⟨insert P[idx] st.marked, st.child⟩ P[idx]; _
  have hspec := alg1WhileLoop_spec ((failurePath P P[idx]).length - 1) 0 hlen_pos (by omega)
    ⟨insert P[idx] st.marked, st.child⟩ (childInv_zero hempty)
  rw [h0_eq] at hspec
  obtain ⟨hempty', hmem'⟩ := hspec
  refine ⟨(hmem' []).mpr (Or.inl (Finset.mem_insert_of_mem h0)), hempty', fun x => ?_⟩
  change x ∈ (alg1WhileLoop P ⟨insert P[idx] st.marked, st.child⟩ P[idx]).marked ↔
    x ∈ st.marked ∨ x = P[idx] ∨ ∃ t ∈ P, IsLongestOverlap P[idx] t x
  rw [hmem', Finset.mem_insert]
  constructor
  · rintro ((rfl | hx) | ⟨j, hj, _, hne, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [failurePath_getElem_zero]; exact Or.inr (Or.inl rfl)
      · obtain ⟨k, hlo⟩ :=
          (auxSet_zero_nonempty_iff_exists_longestOverlap P idx hj0 (Nat.lt_of_succ_lt hj)).mp hne
        exact Or.inr (Or.inr ⟨P[k], List.getElem_mem _, hlo⟩)
  · rintro (hx | rfl | ⟨t, ht, hlo⟩)
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl rfl)
    · by_cases hx0 : x = []
      · subst hx0; exact Or.inl (Or.inr h0)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
        have hnode : IsNode P x := Or.inr ⟨P[k], List.getElem_mem _, hlo.1.2.1⟩
        obtain ⟨j, hj, hj0, hj_eq⟩ :=
          exists_index_failurePath_of_properSuffix_isNode P hlo.1.1 hnode
        have hj1 : j + 1 < (failurePath P P[idx]).length := by
          by_contra hge
          have hlast_idx : j = (failurePath P P[idx]).length - 1 := by omega
          have hlast := failurePath_getLast P P[idx]
          rw [List.getLast_eq_getElem] at hlast
          have : (failurePath P P[idx])[j]'hj = [] := by simpa [hlast_idx] using hlast
          exact hx0 (hj_eq.symm.trans this)
        have hne : (auxSet P P[idx] j 0).Nonempty :=
          (auxSet_zero_nonempty_iff_exists_longestOverlap P idx hj0 hj).mpr
            ⟨⟨k, hk⟩, hj_eq.symm ▸ hlo⟩
        exact Or.inr ⟨j, hj1, Nat.zero_le j, hne, hj_eq⟩

/-- **Correctness of Algorithm 1 (`alg:computehog`, `main.tex:251-276`)**: `buildHOGVertices P`
computes `hogVertices P = P ∪ Ov(P) ∪ {ε}` exactly. -/
theorem buildHOGVertices_eq_hogVertices (P : List (List α)) :
    buildHOGVertices P = hogVertices P := by
  have hfold : ∀ (Q : List (List α)), (∀ s ∈ Q, s ∈ P) →
      let st := Q.foldl (alg1ForStep P) Alg1State.init
      [] ∈ st.marked ∧
      (∀ v, v ≠ [] → st.child v = ∅) ∧
      ∀ x, x ∈ st.marked ↔
        x = [] ∨ x ∈ Q ∨ ∃ s ∈ Q, ∃ t ∈ P, IsLongestOverlap s t x := by
    intro Q hQ
    induction Q using List.reverseRecOn with
    | nil =>
      refine ⟨Finset.mem_singleton_self [], fun _ _ => rfl, fun x => ?_⟩
      simp [Alg1State.init]
    | append_singleton Q s ih =>
      have hsub : ∀ q ∈ Q, q ∈ P := fun q hq => hQ q (List.mem_append_left [s] hq)
      have hsP : s ∈ P := hQ s (List.mem_append_right Q List.mem_cons_self)
      obtain ⟨h0, hempty, hmem⟩ := ih hsub
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h0', hempty', hmem'⟩ := alg1ForStep_spec hsP h0 hempty
      refine ⟨h0', hempty', fun x => ?_⟩
      rw [hmem', hmem]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((rfl | hxQ | ⟨q, hqQ, hlo⟩) | rfl | hlo)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl hxQ))
        · exact Or.inr (Or.inr ⟨q, Or.inl hqQ, hlo⟩)
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr ⟨s, Or.inr rfl, hlo⟩)
      · rintro (rfl | (hxQ | rfl) | ⟨q, hqQ | rfl, hlo⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl hxQ))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr ⟨q, hqQ, hlo⟩))
        · exact Or.inr (Or.inr hlo)
  obtain ⟨_, _, hmem⟩ := hfold P (fun _ h => h)
  ext x
  rw [buildHOGVertices, alg1Run, hmem, mem_hogVertices_iff, mem_ovSet_iff]

/-! ## Single-pass Aho–Corasick trie contraction (Line 20, `main.tex:277, 282`) -/

/-- Deepest ancestor (prefix) of `u` belonging to `V`, computed top-down along the trie. -/
def nearestMarkedPrefix (V : Finset (List α)) : List α → List α
  | [] => []
  | a :: t => if a :: t ∈ V then a :: t else nearestMarkedPrefix V (a :: t).dropLast
termination_by u => u.length
decreasing_by simp

/-- `nearestMarkedPrefix V u` is a prefix of `u`, belongs to `V` (when `[] ∈ V`), and is the
longest prefix of `u` in `V`. -/
theorem nearestMarkedPrefix_spec {V : Finset (List α)} (h0 : [] ∈ V) (u : List α) :
    nearestMarkedPrefix V u ∈ V ∧ nearestMarkedPrefix V u <+: u ∧
      ∀ z ∈ V, z <+: u → z.length ≤ (nearestMarkedPrefix V u).length := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    cases u with
    | nil =>
      rw [nearestMarkedPrefix]
      refine ⟨h0, List.prefix_rfl, fun z _ hz => ?_⟩
      rw [List.prefix_nil.mp hz]
    | cons a t =>
      rw [nearestMarkedPrefix]
      split_ifs with hmem
      · exact ⟨hmem, List.prefix_rfl, fun _ _ hz => hz.length_le⟩
      · have hlen : (a :: t).dropLast.length < n := by
          rw [List.length_dropLast, ← hn]; simp
        obtain ⟨hV, hpref, hmax⟩ := ih (a :: t).dropLast.length hlen (a :: t).dropLast rfl
        refine ⟨hV, hpref.trans (List.dropLast_prefix _), fun z hzV hzpref => ?_⟩
        have hzne : z ≠ a :: t := fun h => hmem (h ▸ hzV)
        have hzlt : z.length ≤ (a :: t).dropLast.length := by
          have := (isProperPrefix_iff_length_lt.mp ⟨hzpref, hzne⟩).2
          rw [List.length_dropLast]; omega
        exact hmax z hzV (prefix_of_prefix_length_le hzpref (List.dropLast_prefix _) hzlt)

/-- Step recurrence for `nearestMarkedPrefix` on a trie edge `p ↦ p ++ [a]`. -/
theorem nearestMarkedPrefix_append_singleton (V : Finset (List α)) (p : List α) (a : α) :
    nearestMarkedPrefix V (p ++ [a]) =
      if p ++ [a] ∈ V then p ++ [a] else nearestMarkedPrefix V p := by
  cases h : p ++ [a] with
  | nil => exact absurd h (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil a []))
  | cons b t =>
    rw [nearestMarkedPrefix, ← h, List.dropLast_concat]

/-- Deepest suffix of `u` belonging to `V`, computed along Aho–Corasick failure links. -/
def nearestMarkedSuffix (P : List (List α)) (V : Finset (List α)) (u : List α) : List α :=
  match u with
  | [] => []
  | a :: t => if a :: t ∈ V then a :: t else nearestMarkedSuffix P V (failure P (a :: t))
termination_by u.length
decreasing_by exact length_failure_lt P (List.cons_ne_nil a t)

/-- `nearestMarkedSuffix P V u` belongs to `V`, is a suffix of `u`, and is the longest suffix of
`u` in `V` (provided `V ⊆ trieNodes P` and `[] ∈ V`). -/
theorem nearestMarkedSuffix_spec {P : List (List α)} {V : Finset (List α)}
    (h0 : [] ∈ V) (hsub : ∀ z ∈ V, IsNode P z) (u : List α) :
    nearestMarkedSuffix P V u ∈ V ∧ nearestMarkedSuffix P V u <:+ u ∧
      ∀ z ∈ V, z <:+ u → z.length ≤ (nearestMarkedSuffix P V u).length := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind n ih =>
    cases u with
    | nil =>
      rw [nearestMarkedSuffix]
      exact ⟨h0, List.suffix_rfl, fun z _ hz => by rw [List.suffix_nil.mp hz]⟩
    | cons a t =>
      have hu : a :: t ≠ [] := List.cons_ne_nil a t
      rw [nearestMarkedSuffix]
      split_ifs with hmem
      · exact ⟨hmem, List.suffix_rfl, fun _ _ hz => hz.length_le⟩
      · have hlen : (failure P (a :: t)).length < n := hn ▸ length_failure_lt P hu
        obtain ⟨hV, hsuf, hmax⟩ := ih (failure P (a :: t)).length hlen (failure P (a :: t)) rfl
        refine ⟨hV, hsuf.trans (failure_suffix P (a :: t)), fun z hzV hzsuf => ?_⟩
        have hzne : z ≠ a :: t := fun h => hmem (h ▸ hzV)
        have hzlt : z.length < (a :: t).length := (isProperSuffix_iff_length_lt.mp ⟨hzsuf, hzne⟩).2
        have hfeq := (eq_failure_iff (P := P) hu).mp rfl
        have hzle : z.length ≤ (failure P (a :: t)).length := hfeq.2.2.2 z hzsuf hzlt (hsub z hzV)
        exact hmax z hzV (List.suffix_of_suffix_length_le hzsuf hfeq.1 hzle)

/-- Step recurrence for `nearestMarkedSuffix` on a nonempty trie node `u`. -/
theorem nearestMarkedSuffix_of_ne_nil (P : List (List α)) (V : Finset (List α))
    {u : List α} (hu : u ≠ []) :
    nearestMarkedSuffix P V u = if u ∈ V then u else nearestMarkedSuffix P V (failure P u) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a t => rw [nearestMarkedSuffix]

/-- Contracted tree-edge characterization: for `u ∈ V` nonempty, `x` is the longest proper prefix
of `u` in `V` iff `x = nearestMarkedPrefix V u.dropLast`. -/
theorem isLongestProperPrefixIn_iff_nearestMarkedPrefix {V : Finset (List α)} (h0 : [] ∈ V)
    {x u : List α} (hu : u ∈ V) (hne : u ≠ []) :
    IsLongestProperPrefixIn V x u ↔ x = nearestMarkedPrefix V u.dropLast := by
  obtain ⟨hV, hpref, hmax⟩ := nearestMarkedPrefix_spec h0 u.dropLast
  have hdl_proper : IsProperPrefix u.dropLast u := by
    refine isProperPrefix_iff_length_lt.mpr ⟨List.dropLast_prefix u, ?_⟩
    rw [List.length_dropLast]
    have := List.length_pos_iff.mpr hne; omega
  have hcand : IsLongestProperPrefixIn V (nearestMarkedPrefix V u.dropLast) u := by
    refine ⟨hV, hu, hdl_proper.of_prefix hpref, fun z hzV hzprop => ?_⟩
    have hzle : z.length ≤ u.dropLast.length := by
      have := hzprop.length_lt; rw [List.length_dropLast]; omega
    exact hmax z hzV (prefix_of_prefix_length_le hzprop.1 (List.dropLast_prefix u) hzle)
  constructor
  · intro hx
    obtain ⟨y, _, hyu⟩ := existsUnique_longestProperPrefixIn h0 hu hne
    exact (hyu x hx).trans (hyu _ hcand).symm
  · rintro rfl; exact hcand

/-- Contracted failure-link characterization: for `u ∈ V` nonempty and `V ⊆ trieNodes P`, `y` is
the longest proper suffix of `u` in `V` iff `y = nearestMarkedSuffix P V (failure P u)`. -/
theorem isLongestProperSuffixIn_iff_nearestMarkedSuffix {P : List (List α)} {V : Finset (List α)}
    (h0 : [] ∈ V) (hsub : ∀ z ∈ V, IsNode P z) {u y : List α} (hu : u ∈ V) (hne : u ≠ []) :
    IsLongestProperSuffixIn V u y ↔ y = nearestMarkedSuffix P V (failure P u) := by
  obtain ⟨hV, hsuf, hmax⟩ := nearestMarkedSuffix_spec h0 hsub (failure P u)
  have hf_proper : IsProperSuffix (failure P u) u :=
    isProperSuffix_iff_length_lt.mpr ⟨failure_suffix P u, length_failure_lt P hne⟩
  have hcand : IsLongestProperSuffixIn V u (nearestMarkedSuffix P V (failure P u)) := by
    refine ⟨hu, hV, isProperSuffix_iff_length_lt.mpr
      ⟨hsuf.trans hf_proper.1, Nat.lt_of_le_of_lt hsuf.length_le hf_proper.length_lt⟩,
      fun z hzV hzprop => ?_⟩
    have hfeq := (eq_failure_iff (P := P) hne).mp rfl
    have hzle : z.length ≤ (failure P u).length :=
      hfeq.2.2.2 z hzprop.1 hzprop.length_lt (hsub z hzV)
    exact hmax z hzV (List.suffix_of_suffix_length_le hzprop.1 hfeq.1 hzle)
  constructor
  · intro hy
    obtain ⟨w, _, hwu⟩ := existsUnique_longestProperSuffixIn h0 hu hne
    exact (hwu y hy).trans (hwu _ hcand).symm
  · rintro rfl; exact hcand

/-- Construct the contracted `HierarchicalOverlapGraph` on a marked subset `V` of the
Aho–Corasick trie using `nearestMarkedPrefix` (`E₁`) and `nearestMarkedSuffix` (`E₂`)
(`main.tex:277, 282`). -/
def contractedHOG (P : List (List α)) (V : Finset (List α)) : HierarchicalOverlapGraph α where
  vertices := V
  treeGraph := ⟨fun x y => y ∈ V ∧ y ≠ [] ∧ x = nearestMarkedPrefix V y.dropLast⟩
  failGraph := ⟨fun x y => x ∈ V ∧ x ≠ [] ∧ y = nearestMarkedSuffix P V (failure P x)⟩

/-- Vertices of `contractedHOG P V` are `V`. -/
@[simp]
theorem contractedHOG_vertices (P : List (List α)) (V : Finset (List α)) :
    (contractedHOG P V).vertices = V := by rfl

/-- Tree edges of `contractedHOG P V`. -/
@[simp]
theorem contractedHOG_treeGraph_adj (P : List (List α)) (V : Finset (List α)) (x y : List α) :
    (contractedHOG P V).treeGraph.Adj x y ↔
      y ∈ V ∧ y ≠ [] ∧ x = nearestMarkedPrefix V y.dropLast := by rfl

/-- Failure links of `contractedHOG P V`. -/
@[simp]
theorem contractedHOG_failGraph_adj (P : List (List α)) (V : Finset (List α)) (x y : List α) :
    (contractedHOG P V).failGraph.Adj x y ↔
      x ∈ V ∧ x ≠ [] ∧ y = nearestMarkedSuffix P V (failure P x) := by rfl

/-- Contraction soundness: for any `V ⊆ trieNodes P` containing `[]`, `contractedHOG P V` equals
`mkHierarchicalOverlapGraph V`. -/
theorem contractedHOG_eq {P : List (List α)} {V : Finset (List α)}
    (h0 : [] ∈ V) (hsub : ∀ z ∈ V, IsNode P z) :
    contractedHOG P V = mkHierarchicalOverlapGraph V := by
  ext x y
  · simp [contractedHOG]
  · simp only [contractedHOG, mkHierarchicalOverlapGraph_treeGraph_adj]
    constructor
    · rintro ⟨hyV, hyne, rfl⟩
      exact (isLongestProperPrefixIn_iff_nearestMarkedPrefix h0 hyV hyne).mpr rfl
    · intro h
      have hyne : y ≠ [] := fun hy0 => not_isProperPrefix_nil x (hy0 ▸ h.2.2.1)
      exact ⟨h.2.1, hyne, (isLongestProperPrefixIn_iff_nearestMarkedPrefix h0 h.2.1 hyne).mp h⟩
  · simp only [contractedHOG, mkHierarchicalOverlapGraph_failGraph_adj]
    constructor
    · rintro ⟨hxV, hxne, rfl⟩
      exact (isLongestProperSuffixIn_iff_nearestMarkedSuffix h0 hsub hxV hxne).mpr rfl
    · intro h
      have hxne : x ≠ [] := fun hx0 => not_isProperSuffix_nil y (hx0 ▸ h.2.2.1)
      exact ⟨h.1, hxne, (isLongestProperSuffixIn_iff_nearestMarkedSuffix h0 hsub h.1 hxne).mp h⟩

/-- Pure functional **Algorithm 1** (`Build-HOG`, `main.tex:251-280`): computes marked vertices
via `buildHOGVertices` and contracts the Aho–Corasick trie via `contractedHOG`. -/
def buildHOG (P : List (List α)) : HierarchicalOverlapGraph α :=
  contractedHOG P (buildHOGVertices P)

/-- End-to-end correctness of pure functional **Algorithm 1**: `buildHOG P = hog P`. -/
theorem buildHOG_eq_hog (P : List (List α)) : buildHOG P = hog P := by
  rw [buildHOG, buildHOGVertices_eq_hogVertices, hog_eq_mkHierarchicalOverlapGraph]
  exact contractedHOG_eq (nil_mem_hogVertices P) (fun _ hz => isNode_of_mem_hogVertices hz)

/-! ## Concrete Joint Non-Vacuity Witnesses (Figures 1 & 2 of `arXiv:2102.12824`) -/

/-- Figure 1 running example (`main.tex:99`): `P = {aacaa, aagt, gtc}` over `{a, c, g, t}`
(`0=a, 1=c, 2=g, 3=t`). -/
@[expose] def fig1Patterns : List (List ℕ) :=
  [[0, 0, 1, 0, 0], [0, 0, 2, 3], [2, 3, 1]]

/-- Figure 2 running example (`main.tex:192, 249, 284-292`):
`P = {caccgc, ccgcg, ccgca, cgct, gcc}` over `{a, c, g, t}` (`0=a, 1=c, 2=g, 3=t`). -/
@[expose] def fig2Patterns : List (List ℕ) :=
  [[1, 0, 1, 1, 2, 1], [1, 1, 2, 1, 2], [1, 1, 2, 1, 0], [1, 2, 1, 3], [2, 1, 1]]

private theorem isLongestOverlap_of_concrete {s t w : List ℕ}
    (hov : IsOverlap s t w)
    (hmax : ∀ k < t.length, w.length < k → ¬ (t.take k <:+ s)) :
    IsLongestOverlap s t w := by
  refine ⟨hov, fun w' hw' => ?_⟩
  by_contra hgt
  obtain ⟨hw_eq, hlt⟩ := hw'.eq_take
  exact hmax w'.length hlt (Nat.lt_of_not_ge hgt) (hw_eq ▸ hw'.1.1)

/-- Figure 1 is substring-free, satisfies `HOG(P)` strictly smaller than `EHOG(P)`
(`"a" = [0] ∈ EHOG(P) \ HOG(P)`), and agrees with `buildHOGVertices`. -/
theorem fig1_witness :
    IsSubstringFree fig1Patterns ∧
    [0] ∈ ehogVertices fig1Patterns ∧
    [0] ∉ hogVertices fig1Patterns ∧
    [0, 0] ∈ hogVertices fig1Patterns ∧
    [2, 3] ∈ hogVertices fig1Patterns ∧
    buildHOGVertices fig1Patterns = hogVertices fig1Patterns := by
  refine ⟨?_, ?_, ?_, ?_, ?_, buildHOGVertices_eq_hogVertices fig1Patterns⟩
  · intro s hs t ht hne
    simp only [fig1Patterns, List.mem_cons, List.not_mem_nil, or_false] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · refine mem_ehogVertices_iff.mpr (Or.inr (Or.inr (mem_ovPlusSet_iff.mpr
      ⟨[0, 0, 1, 0, 0], by decide, [0, 0, 2, 3], by decide, by decide⟩)))
  · intro hmem
    rcases mem_hogVertices_iff.mp hmem with h1 | h2 | h3
    · cases h1
    · revert h2; decide
    · obtain ⟨s, hs, t, ht, hlo⟩ := mem_ovSet_iff.mp h3
      simp only [fig1Patterns, List.mem_cons, List.not_mem_nil, or_false] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
      · have := hlo.2 [0, 0] (by decide); simp at this
      · have := hlo.2 [0, 0] (by decide); simp at this
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
      · exact absurd hlo.1 (by decide)
  · refine mem_hogVertices_iff.mpr (Or.inr (Or.inr (mem_ovSet_iff.mpr
      ⟨[0, 0, 1, 0, 0], by decide, [0, 0, 2, 3], by decide,
        isLongestOverlap_of_concrete (by decide) fun k hk hlt => by
          simp only [List.length_cons, List.length_nil] at hk hlt
          interval_cases k; decide⟩)))
  · refine mem_hogVertices_iff.mpr (Or.inr (Or.inr (mem_ovSet_iff.mpr
      ⟨[0, 0, 2, 3], by decide, [2, 3, 1], by decide,
        isLongestOverlap_of_concrete (by decide) fun k hk hlt => by
          simp only [List.length_cons, List.length_nil] at hk hlt
          omega⟩)))

private theorem failure_eq_of_concrete {P : List (List ℕ)} {u v : List ℕ} (hu : u ≠ [])
    (hsuf : v <:+ u) (hlt : v.length < u.length) (hnode : IsNode P v)
    (hnone : ∀ k < u.length, v.length < k → ¬ IsNode P (u.drop (u.length - k))) :
    failure P u = v := by
  refine ((eq_failure_iff (P := P) hu).mpr ⟨hsuf, hlt, hnode, fun x hx hxlt hxnode => ?_⟩).symm
  by_contra hgt
  have hxeq : x = u.drop (u.length - x.length) := by
    obtain ⟨p, hp⟩ := hx
    rw [← hp, List.length_append, Nat.add_sub_cancel, List.drop_left]
  exact hnone x.length hxlt (Nat.lt_of_not_ge hgt) (hxeq ▸ hxnode)

private theorem isNode_fig2_iff (w : List ℕ) :
    IsNode fig2Patterns w ↔ w = [] ∨ w <+: [1, 0, 1, 1, 2, 1] ∨ w <+: [1, 1, 2, 1, 2] ∨
      w <+: [1, 1, 2, 1, 0] ∨ w <+: [1, 2, 1, 3] ∨ w <+: [2, 1, 1] := by
  simp [IsNode, fig2Patterns]

private theorem card_properPrefixSet_fig2 (u : List ℕ) :
    (properPrefixSet fig2Patterns u).card =
      (if IsProperPrefix u [1, 0, 1, 1, 2, 1] then 1 else 0) +
      (if IsProperPrefix u [1, 1, 2, 1, 2] then 1 else 0) +
      (if IsProperPrefix u [1, 1, 2, 1, 0] then 1 else 0) +
      (if IsProperPrefix u [1, 2, 1, 3] then 1 else 0) +
      (if IsProperPrefix u [2, 1, 1] then 1 else 0) := by
  have hfilt : properPrefixSet fig2Patterns u =
      Finset.univ.filter fun i : Fin fig2Patterns.length =>
        IsProperPrefix u fig2Patterns[i] := by
    ext i
    simp only [mem_properPrefixSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt, Finset.card_filter]
  change ∑ i : Fin 5, (if IsProperPrefix u fig2Patterns[i] then 1 else 0) = _
  rw [Fin.sum_univ_five]
  rfl

/-- Figure 2 is substring-free, with exact total length `‖P‖ = 23` and exact failure path,
border arrays, `up(v_m)` values, `|R(v_k)|`, and `|I_k(0)|` matching `main.tex:249, 284-292`. -/
theorem fig2_witness :
    IsSubstringFree fig2Patterns ∧
    totalLen fig2Patterns = 23 ∧
    failurePath fig2Patterns [1, 0, 1, 1, 2, 1] =
      [[1, 0, 1, 1, 2, 1], [1, 1, 2, 1], [1, 2, 1], [2, 1], [1], []] ∧
    up fig2Patterns [1, 0, 1, 1, 2, 1] = some [1] ∧
    up fig2Patterns [1, 1, 2, 1] = some [1] ∧
    up fig2Patterns [1, 2, 1] = some [1] ∧
    up fig2Patterns [2, 1] = some [] ∧
    up fig2Patterns [1] = some [] ∧
    (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 0 0).card = 0 ∧
    (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 1 0).card = 2 ∧
    (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 2 0).card = 1 ∧
    (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 3 0).card = 1 ∧
    (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 4 0).card = 1 := by
  have hf0 : failure fig2Patterns [1, 0, 1, 1, 2, 1] = [1, 1, 2, 1] :=
    failure_eq_of_concrete (by decide) (by decide) (by decide)
      ((isNode_fig2_iff _).mpr (by decide)) fun k hk hlt => by
        rw [isNode_fig2_iff]; simp only [List.length_cons, List.length_nil] at hk hlt
        interval_cases k; decide
  have hf1 : failure fig2Patterns [1, 1, 2, 1] = [1, 2, 1] :=
    failure_eq_of_concrete (by decide) (by decide) (by decide)
      ((isNode_fig2_iff _).mpr (by decide)) fun k hk hlt => by
        rw [isNode_fig2_iff]; simp only [List.length_cons, List.length_nil] at hk hlt
        omega
  have hf2 : failure fig2Patterns [1, 2, 1] = [2, 1] :=
    failure_eq_of_concrete (by decide) (by decide) (by decide)
      ((isNode_fig2_iff _).mpr (by decide)) fun k hk hlt => by
        rw [isNode_fig2_iff]; simp only [List.length_cons, List.length_nil] at hk hlt
        omega
  have hf3 : failure fig2Patterns [2, 1] = [1] :=
    failure_eq_of_concrete (by decide) (by decide) (by decide)
      ((isNode_fig2_iff _).mpr (by decide)) fun k hk hlt => by
        rw [isNode_fig2_iff]; simp only [List.length_cons, List.length_nil] at hk hlt
        omega
  have hf4 : failure fig2Patterns [1] = [] :=
    failure_eq_of_concrete (by decide) (by decide) (by decide)
      ((isNode_fig2_iff _).mpr (by decide)) fun k hk hlt => by
        rw [isNode_fig2_iff]; simp only [List.length_cons, List.length_nil] at hk hlt
        omega
  have hfp : failurePath fig2Patterns [1, 0, 1, 1, 2, 1] =
      [[1, 0, 1, 1, 2, 1], [1, 1, 2, 1], [1, 2, 1], [2, 1], [1], []] := by
    rw [failurePath_of_ne_nil _ (by decide), hf0,
      failurePath_of_ne_nil _ (by decide), hf1,
      failurePath_of_ne_nil _ (by decide), hf2,
      failurePath_of_ne_nil _ (by decide), hf3,
      failurePath_of_ne_nil _ (by decide), hf4,
      failurePath_nil]
  have hup0 : up fig2Patterns [1, 0, 1, 1, 2, 1] = some [1] := by
    have h := (up_failurePath_eq_some_iff fig2Patterns [1, 0, 1, 1, 2, 1] (m := 0) (k := 4)
      (by omega) (by rw [hfp]; decide)).mpr
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h ⟨by decide, fun q hq0 hq4 => by
      interval_cases q <;> (simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide)⟩
  have hup1 : up fig2Patterns [1, 1, 2, 1] = some [1] := by
    have h := (up_failurePath_eq_some_iff fig2Patterns [1, 0, 1, 1, 2, 1] (m := 1) (k := 4)
      (by omega) (by rw [hfp]; decide)).mpr
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h ⟨by decide, fun q hq1 hq4 => by
      interval_cases q <;> (simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide)⟩
  have hup2 : up fig2Patterns [1, 2, 1] = some [1] := by
    have h := (up_failurePath_eq_some_iff fig2Patterns [1, 0, 1, 1, 2, 1] (m := 2) (k := 4)
      (by omega) (by rw [hfp]; decide)).mpr
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h ⟨by decide, fun q hq2 hq4 => by
      interval_cases q; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
  have hup3 : up fig2Patterns [2, 1] = some [] := by
    have h := (up_failurePath_eq_some_iff fig2Patterns [1, 0, 1, 1, 2, 1] (m := 3) (k := 5)
      (by omega) (by rw [hfp]; decide)).mpr
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h ⟨by decide, fun q hq3 hq5 => by
      interval_cases q; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide⟩
  have hup4 : up fig2Patterns [1] = some [] := by
    have h := (up_failurePath_eq_some_iff fig2Patterns [1, 0, 1, 1, 2, 1] (m := 4) (k := 5)
      (by omega) (by rw [hfp]; decide)).mpr
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h ⟨by decide, fun q hq4 hq5 => by omega⟩
  have hR0 : (properPrefixSet fig2Patterns [1, 0, 1, 1, 2, 1]).card = 0 := by
    rw [card_properPrefixSet_fig2]; decide
  have hR1 : (properPrefixSet fig2Patterns [1, 1, 2, 1]).card = 2 := by
    rw [card_properPrefixSet_fig2]; decide
  have hR2 : (properPrefixSet fig2Patterns [1, 2, 1]).card = 1 := by
    rw [card_properPrefixSet_fig2]; decide
  have hR3 : (properPrefixSet fig2Patterns [2, 1]).card = 1 := by
    rw [card_properPrefixSet_fig2]; decide
  have hR4 : (properPrefixSet fig2Patterns [1]).card = 4 := by
    rw [card_properPrefixSet_fig2]; decide
  have hI0 : (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 0 0).card = 0 := by
    rw [auxSet_self, hfp]; simpa using hR0
  have hI1 : (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 1 0).card = 2 := by
    have h := theorem_Ik fig2Patterns [1, 0, 1, 1, 2, 1] (k := 1) (by omega) (by rw [hfp]; decide)
    simp only [hfp, List.getElem_cons_succ, List.getElem_cons_zero, Finset.range_one,
      Finset.filter_singleton, List.getD_cons_zero, hup0, hR1] at h
    simpa using h
  have hI2 : (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 2 0).card = 1 := by
    have h := theorem_Ik fig2Patterns [1, 0, 1, 1, 2, 1] (k := 2) (by omega) (by rw [hfp]; decide)
    have hsum : ∑ m ∈ (Finset.range 2).filter
        (fun m => up fig2Patterns ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m []) =
          some [1, 2, 1]),
        (properPrefixSet fig2Patterns
          ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m [])).card = 0 := by
      rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hfp, hup0, hup1]
    have he2 : (failurePath fig2Patterns [1, 0, 1, 1, 2, 1])[2]'(by rw [hfp]; decide) =
        [1, 2, 1] := by simp [hfp]
    rw [he2] at h
    rw [h, hsum, hR2]
  have hI3 : (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 3 0).card = 1 := by
    have h := theorem_Ik fig2Patterns [1, 0, 1, 1, 2, 1] (k := 3) (by omega) (by rw [hfp]; decide)
    have hsum : ∑ m ∈ (Finset.range 3).filter
        (fun m => up fig2Patterns ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m []) =
          some [2, 1]),
        (properPrefixSet fig2Patterns
          ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m [])).card = 0 := by
      rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hfp, hup0, hup1, hup2]
    have he3 : (failurePath fig2Patterns [1, 0, 1, 1, 2, 1])[3]'(by rw [hfp]; decide) =
        [2, 1] := by simp [hfp]
    rw [he3] at h
    rw [h, hsum, hR3]
  have hI4 : (auxSet fig2Patterns [1, 0, 1, 1, 2, 1] 4 0).card = 1 := by
    have h := theorem_Ik fig2Patterns [1, 0, 1, 1, 2, 1] (k := 4) (by omega) (by rw [hfp]; decide)
    have hsum : ∑ m ∈ (Finset.range 4).filter
        (fun m => up fig2Patterns ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m []) =
          some [1]),
        (properPrefixSet fig2Patterns
          ((failurePath fig2Patterns [1, 0, 1, 1, 2, 1]).getD m [])).card = 3 := by
      rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [hfp, hup0, hup1, hup2, hup3, hR0, hR1, hR2]
    have he4 : (failurePath fig2Patterns [1, 0, 1, 1, 2, 1])[4]'(by rw [hfp]; decide) =
        [1] := by simp [hfp]
    rw [he4] at h
    rw [h, hsum, hR4]
  refine ⟨?_, rfl, hfp, hup0, hup1, hup2, hup3, hup4, hI0, hI1, hI2, hI3, hI4⟩
  intro s hs t ht hne
  simp only [fig2Patterns, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

end Papers.arxiv_2102_12824
