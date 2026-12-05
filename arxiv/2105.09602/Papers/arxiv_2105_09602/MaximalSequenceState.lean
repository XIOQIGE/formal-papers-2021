module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.IncrementalSCC
public import Papers.arxiv_2105_09602.Irreducible

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Maximal Sequence Algorithm: State, Invariants, and Core Lemmas (Section 4.1)

This module defines the state, invariants, amortization potential, and structural correctness
lemmas for Algorithm 2 of Hu and Garg (`arXiv:2105.09602`, Section 4.1, `main.tex:199-281`),
which computes a maximal sequence `M₀ ≻ M₁ ≻ ⋯ ≻ M_z` of super-stable matchings in $O(mn)$ time.

## Main definitions

* `IncSCCState.addEdgeList`, `IncSCCState.addEdgeFinset`: batched edge insertion into an
  incremental SCC state with amortized work bounds.
* `SMTIInstance.ActiveEdge`: candidate-search edges `(m, w)` with `M(m) ≻_m w ⪰_m M_z(m)` and
  `m ⪰_w M(w)`.
* `SeqState`, `SeqInv`: state and full invariant of Algorithm 2, tracking `M`, output sequence
  `seq`, dynamic directed graph `scc : IncSCCState (A ⊕ B)`, unexamined edges `rem`, candidate
  edges `cand`, per-woman strict-upper-bound threshold `banRank`, and non-SCC work `extraWork`.
* `seqMeasure`, `seqCredit`: termination measure and amortized credit function yielding the
  $O(mn)$ bound.
* `IsPerfectOnSCC`, `rotateMatching`: perfect-matching test on a sink SCC `S` and rotation update
  `M_new = (E_c ∩ S) ∪ (M \ S)`.

## Main results

* `SMTIInstance.not_superBlocking_of_dominates_update` (**Lemma 11**, `lem:update`): edges removed
  on update lines never super-block any super-stable successor `N`.
* `SeqInv.not_mem_stable_of_removeEdge1` (**Lemma 12**, `lem:delete_dominate`): no edge deleted by
  strict domination in `line:remove-edge-1` belongs to any super-stable matching dominated by `M`.
* `SeqInv.not_mem_stable_of_removeEdge2` (**Lemma 13**, `lem:delete_equal`): no edge deleted by
  multiple engagement in `line:remove-edge-2` belongs to any super-stable matching dominated by `M`.
* `SeqInv.rotateMatching_isSuperStable`, `SeqInv.rotateMatching_isStrictSuccessor`
  (**Lemma 14**, `lem:strict`): rotating a perfect-matching sink SCC produces a super-stable
  strict successor of `M`.
* `SeqInv.exists_active_sink_scc_of_ne_womanOpt` (**Lemma 15**, `lem:necc`): whenever `M ≠ M_z`,
  there exists an active sink SCC in `G_d`, and if no expansion or pruning applies, `E_c` is a
  perfect matching on it.
-/

public section

namespace Papers.arxiv_2105_09602

section AddEdgeBatch

variable {V : Type*} [Fintype V]

namespace IncSCCState

/-- Insert a list of directed edges sequentially into `s`. -/
noncomputable def addEdgeList (s : IncSCCState V) : List (V × V) → IncSCCState V
  | [] => s
  | e :: es => (s.addEdge e.1 e.2).addEdgeList es

/-- `addEdgeList` preserves `Inv`. -/
theorem inv_addEdgeList {s : IncSCCState V} (hinv : s.Inv) (l : List (V × V)) :
    (s.addEdgeList l).Inv := by
  induction l generalizing s with
  | nil => exact hinv
  | cons e es ih => exact ih (s.inv_addEdge hinv e.1 e.2)

/-- Edges after `addEdgeList`. -/
theorem mem_edges_addEdgeList {s : IncSCCState V} (l : List (V × V)) (x : V × V) :
    x ∈ (s.addEdgeList l).edges ↔ x ∈ s.edges ∨ x ∈ l := by
  classical
  induction l generalizing s with
  | nil => simp [addEdgeList]
  | cons e es ih =>
    rw [addEdgeList, ih, edges_addEdge]
    simp only [Finset.mem_insert, List.mem_cons]
    tauto

/-- `addEdgeList` monotonically enlarges `edges`. -/
theorem subset_edges_addEdgeList (s : IncSCCState V) (l : List (V × V)) :
    s.edges ⊆ (s.addEdgeList l).edges := fun x hx =>
  (mem_edges_addEdgeList l x).2 (Or.inl hx)

/-- Amortized potential bound when all edges of a duplicate-free list `l` are disjoint from
`s.edges`. -/
theorem addEdgeList_potential_bound_disjoint {s : IncSCCState V} (hinv : s.Inv)
    {l : List (V × V)} (hnodup : l.Nodup) (hdisj : ∀ e ∈ l, e ∉ s.edges) :
    (s.addEdgeList l).work + 2 * potential (s.addEdgeList l).edges ≤
      s.work + 2 * potential s.edges + (4 * Fintype.card V + 1) * l.length ∧
    (s.addEdgeList l).edges.card = s.edges.card + l.length := by
  classical
  induction l generalizing s with
  | nil => simp [addEdgeList]
  | cons e es ih =>
    obtain ⟨he_not_es, hes_nodup⟩ := List.nodup_cons.1 hnodup
    have he_not : e ∉ s.edges := hdisj e (List.mem_cons_self ..)
    have hstep := s.addEdge_potential_bound hinv e.1 e.2
    have hcard1 : (s.addEdge e.1 e.2).edges.card = s.edges.card + 1 := by
      rw [edges_addEdge, Finset.card_insert_of_notMem he_not]
    have hdisj' : ∀ x ∈ es, x ∉ (s.addEdge e.1 e.2).edges := by
      intro x hx hmem
      rw [edges_addEdge, Finset.mem_insert] at hmem
      rcases hmem with rfl | hx_old
      · exact he_not_es hx
      · exact hdisj x (List.mem_cons_of_mem e hx) hx_old
    obtain ⟨hpot2, hcard2⟩ := ih (s.inv_addEdge hinv e.1 e.2) hes_nodup hdisj'
    simp only [addEdgeList, List.length_cons]
    constructor
    · have : (4 * Fintype.card V + 1) * (es.length + 1) =
          (4 * Fintype.card V + 1) * es.length + (4 * Fintype.card V + 1) := by ring
      omega
    · omega

/-- Exact work and edge preservation when all edges in `l` already belong to `s.edges`. -/
theorem addEdgeList_potential_bound_sub {s : IncSCCState V}
    {l : List (V × V)} (hsub : ∀ e ∈ l, e ∈ s.edges) :
    (s.addEdgeList l).work = s.work + l.length ∧ (s.addEdgeList l).edges = s.edges := by
  induction l generalizing s with
  | nil => simp [addEdgeList]
  | cons e es ih =>
    have he : e ∈ s.edges := hsub e (List.mem_cons_self ..)
    obtain ⟨hw1, he1⟩ := addEdge_potential_bound_mem he
    have hsub' : ∀ x ∈ es, x ∈ (s.addEdge e.1 e.2).edges := fun x hx =>
      he1.symm ▸ hsub x (List.mem_cons_of_mem e hx)
    obtain ⟨hw2, he2⟩ := ih hsub'
    simp only [addEdgeList, List.length_cons]
    exact ⟨by omega, he2.trans he1⟩

/-- Batched insertion of a finset `E` of directed edges into `s`. -/
noncomputable def addEdgeFinset (s : IncSCCState V) (E : Finset (V × V)) : IncSCCState V :=
  s.addEdgeList E.toList

/-- `addEdgeFinset` preserves `Inv`. -/
theorem inv_addEdgeFinset {s : IncSCCState V} (hinv : s.Inv) (E : Finset (V × V)) :
    (s.addEdgeFinset E).Inv :=
  s.inv_addEdgeList hinv E.toList

/-- Edge set after `addEdgeFinset`. -/
theorem edges_addEdgeFinset (s : IncSCCState V) (E : Finset (V × V)) :
    (s.addEdgeFinset E).edges = (by
      classical
      exact s.edges ∪ E) := by
  classical
  ext x
  rw [addEdgeFinset, mem_edges_addEdgeList, Finset.mem_union, Finset.mem_toList]

/-- Membership in `(s.addEdgeFinset E).edges`. -/
theorem mem_edges_addEdgeFinset {s : IncSCCState V} {E : Finset (V × V)} {x : V × V} :
    x ∈ (s.addEdgeFinset E).edges ↔ x ∈ s.edges ∨ x ∈ E := by
  rw [addEdgeFinset, mem_edges_addEdgeList, Finset.mem_toList]

/-- Amortized potential bound for `addEdgeFinset` when `E` is disjoint from `s.edges`. -/
theorem addEdgeFinset_potential_bound_disjoint {s : IncSCCState V} (hinv : s.Inv)
    {E : Finset (V × V)} (hdisj : ∀ e ∈ E, e ∉ s.edges) :
    (s.addEdgeFinset E).work + 2 * potential (s.addEdgeFinset E).edges ≤
      s.work + 2 * potential s.edges + (4 * Fintype.card V + 1) * E.card ∧
    (s.addEdgeFinset E).edges.card = s.edges.card + E.card := by
  have h := s.addEdgeList_potential_bound_disjoint hinv (Finset.nodup_toList E)
    (fun e he => hdisj e (Finset.mem_toList.1 he))
  rwa [Finset.length_toList] at h

/-- Exact work and edge preservation for `addEdgeFinset` when `E ⊆ s.edges`. -/
theorem addEdgeFinset_potential_bound_sub {s : IncSCCState V}
    {E : Finset (V × V)} (hsub : E ⊆ s.edges) :
    (s.addEdgeFinset E).work = s.work + E.card ∧ (s.addEdgeFinset E).edges = s.edges := by
  have h := s.addEdgeList_potential_bound_sub (l := E.toList)
    (fun e he => hsub (Finset.mem_toList.1 he))
  rwa [Finset.length_toList] at h

end IncSCCState

end AddEdgeBatch

section Lemma11

namespace SMTIInstance

variable {A B : Type*}

/-- **Lemma 11 (general form, `lem:update`, `main.tex:241-246`)**: if `M` is super-stable and `N`
satisfies `∀ w, WomanOptWeakPref w (N.symm w) (M.symm w)` (in particular, any super-stable matching
dominated by `M`), then for every matched pair `(m, w) ∈ M`:
1. no edge `(m, w')` with `w' ⪰_m w` (`w' ≠ w`) can super-block `N`;
2. no edge `(m', w)` with `m ≻_w m'` can super-block `N`. -/
theorem not_superBlocking_of_womanOptWeakPref {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M)
    (hw_imp : ∀ w : B, I.WomanOptWeakPref w (N.symm w) (M.symm w))
    {m : A} {w : B} (hMw : M m = some w) :
    (∀ w' : B, I.ManWeakPref m w' w → w' ≠ w → ¬ I.IsSuperBlocking N m w') ∧
    (∀ m' : A, I.WomanPref w m m' → ¬ I.IsSuperBlocking N m' w) := by
  constructor
  · rintro w' hw'_pref hw'_ne ⟨hadj, -, -, hw'_N⟩
    have hnotM : ¬ I.WomanWeakPrefOpt w' m (M.symm w') := by
      intro hw'_M
      exact hM.2 m w' ⟨hadj, fun heq => hw'_ne (Option.some.inj (heq.symm.trans hMw)),
        by rw [hMw]; exact hw'_pref, hw'_M⟩
    have hle := hw_imp w'
    cases hMw' : M.symm w' with
    | none => exact hnotM (by rw [hMw']; trivial)
    | some m₀ =>
      rw [hMw'] at hnotM hle
      cases hNw' : N.symm w' with
      | none => rw [hNw'] at hle; exact hle
      | some m₁ =>
        rw [hNw'] at hle hw'_N
        exact hnotM (le_trans hw'_N hle)
  · rintro m' hm'_lt ⟨-, -, -, hw_N⟩
    have hle := hw_imp w
    have hMw_sym : M.symm w = some m := M.eq_some_iff.2 hMw
    rw [hMw_sym] at hle
    cases hNw : N.symm w with
    | none => rw [hNw] at hle; exact hle
    | some m₁ =>
      rw [hNw] at hle hw_N
      have : I.womanRank w m < I.womanRank w m' := hm'_lt
      have : I.womanRank w m₁ ≤ I.womanRank w m := hle
      have : I.womanRank w m' ≤ I.womanRank w m₁ := hw_N
      omega

/-- **Lemma 11 (`lem:update`, `main.tex:241-246`)**: for any super-stable matching `M` and any
super-stable successor `N` dominated by `M`, and any `(m, w) ∈ M`, no edge `(m, w')` with
`w' ⪰_m w` and no edge `(m', w)` with `m ≻_w m'` can super-block `N`. -/
theorem not_superBlocking_of_dominates_update [Finite A] [Finite B]
    {I : SMTIInstance A B} {M N : A ≃. B}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N) (hdom : I.Dominates M N)
    {m : A} {w : B} (hMw : M m = some w) :
    (∀ w' : B, I.ManWeakPref m w' w → ¬ I.IsSuperBlocking N m w') ∧
    (∀ m' : A, I.WomanPref w m m' → ¬ I.IsSuperBlocking N m' w) := by
  have hw_imp := womanOptWeakPref_of_dominates hM hN hdom
  obtain ⟨h1, h2⟩ := not_superBlocking_of_womanOptWeakPref hM hw_imp hMw
  refine ⟨fun w' hw'_pref hblk => ?_, h2⟩
  by_cases heq : w' = w
  · rcases heq with rfl
    have hle := hw_imp w'
    have hMw_sym : M.symm w' = some m := M.eq_some_iff.2 hMw
    rw [hMw_sym] at hle
    cases hNw : N.symm w' with
    | none => rw [hNw] at hle; exact hle
    | some m₁ =>
      rw [hNw] at hle
      have hw_N := hblk.2.2.2
      rw [hNw] at hw_N
      have hne_m : m₁ ≠ m := fun h => hblk.2.1 (N.eq_some_iff.1 (hNw.trans (congrArg some h)))
      have hind : I.WomanIndiff w' m₁ m := le_antisymm hle hw_N
      exact hne_m (eq_of_womanIndiff_isSuperStable hN hM hNw hMw_sym hind)
  · exact h1 w' hw'_pref heq hblk

end SMTIInstance

end Lemma11

section StateAndInvariants

variable {A B : Type*}

namespace SMTIInstance

/-- Helper: every super-stable matching dominates the woman-optimal matching `M_z`. -/
theorem dominates_womanOptimal [Finite A] [Finite B] {I : SMTIInstance A B} {M M_z : A ≃. B}
    (hM : I.IsSuperStable M) (hM_z : I.IsWomanOptimal M_z) : I.Dominates M M_z := by
  intro m
  have h := womanOptWeakPref_of_dominates ((I.isSuperStable_swap_iff M_z).2 hM_z.1)
    ((I.isSuperStable_swap_iff M).2 hM) (fun w => hM_z.2 M hM w) m
  simpa only [PEquiv.symm_symm, womanOptWeakPref_swap_iff] using h

/-- Helper: a man `m` has `M m ≠ M_z m` iff he is matched in both `M` and `M_z` and strictly
prefers `M m` to `M_z m`. -/
theorem active_man_iff [Finite A] [Finite B] {I : SMTIInstance A B} {M M_z : A ≃. B}
    (hM : I.IsSuperStable M) (hM_z : I.IsWomanOptimal M_z) (m : A) :
    M m ≠ M_z m ↔ ∃ wm wz, M m = some wm ∧ M_z m = some wz ∧ I.ManPref m wm wz := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hsame := same_matchedMen_of_isSuperStable hM hM_z.1
  have hdom := dominates_womanOptimal hM hM_z
  constructor
  · intro hne
    cases hMm : M m with
    | none =>
      have hnot : m ∉ matchedMen M := by simp [hMm]
      rw [hsame] at hnot
      have hMz : M_z m = none := Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
      exact False.elim (hne (hMm.trans hMz.symm))
    | some wm =>
      cases hMz : M_z m with
      | none =>
        have hmem : m ∈ matchedMen M := by simp [hMm]
        rw [hsame] at hmem
        simp [hMz] at hmem
      | some wz =>
        have hle : I.manRank m wm ≤ I.manRank m wz := by
          have := hdom m; rwa [hMm, hMz] at this
        have hne_w : wm ≠ wz := fun h => hne (by rw [hMm, hMz, h])
        have hne_r : I.manRank m wm ≠ I.manRank m wz := fun h =>
          hne_w (eq_of_manIndiff_isSuperStable hM hM_z.1 hMm hMz h)
        exact ⟨wm, wz, rfl, rfl, Nat.lt_of_le_of_ne hle hne_r⟩
  · rintro ⟨wm, wz, hMm, hMz, hlt⟩ heq
    rw [hMm, hMz] at heq
    have : wm = wz := Option.some.inj heq
    subst this
    exact Nat.lt_irrefl _ hlt

/-- Candidate-search edges `(m, w)` that remain relevant at super-stable matching `M` before
reaching `M_z`: `(m, w) ∈ E`, `M m ≠ M_z m`, `M(m) ≻_m w ⪰_m M_z(m)`, and `m ⪰_w M(w)`. -/
@[expose] def ActiveEdge (I : SMTIInstance A B) (M M_z : A ≃. B) (m : A) (w : B) : Prop :=
  I.adj m w ∧ M m ≠ M_z m ∧
    (∃ wm, M m = some wm ∧ I.ManPref m wm w) ∧
    (∃ wz, M_z m = some wz ∧ I.ManWeakPref m w wz) ∧
    I.WomanWeakPrefOpt w m (M.symm w)

/-- Every woman `w` appearing in an `ActiveEdge I M M_z m w` is matched in `M` to an active man
`mw` (`M mw ≠ M_z mw`), and `m ⪰_w mw`. -/
theorem active_woman_of_activeEdge [Finite A] [Finite B] {I : SMTIInstance A B} {M M_z : A ≃. B}
    (hM : I.IsSuperStable M) (hM_z : I.IsWomanOptimal M_z) {m : A} {w : B}
    (he : I.ActiveEdge M M_z m w) :
    ∃ mw, M.symm w = some mw ∧ M mw ≠ M_z mw ∧ I.WomanWeakPref w m mw := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨hadj, -, ⟨wm, hMm, hwm_lt⟩, ⟨wz, hMz, hw_le⟩, hwM⟩ := he
  have hsameB := same_matchedWomen_of_isSuperStable hM hM_z.1
  cases hMw : M.symm w with
  | none =>
    have hnot : w ∉ matchedWomen M := by simp [hMw]
    rw [hsameB] at hnot
    have hMzw : M_z.symm w = none := Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
    have hne : M_z m ≠ some w := fun h => by
      have := M_z.eq_some_iff.2 h; rw [hMzw] at this; cases this
    exact False.elim (hM_z.1.2 m w ⟨hadj, hne, by rw [hMz]; exact hw_le, by rw [hMzw]; trivial⟩)
  | some mw =>
    rw [hMw] at hwM
    refine ⟨mw, rfl, ?_, hwM⟩
    intro heq
    have hM_mw : M mw = some w := M.eq_some_iff.1 hMw
    have hMz_mw : M_z mw = some w := heq.symm.trans hM_mw
    have hMzw : M_z.symm w = some mw := M_z.eq_some_iff.2 hMz_mw
    have hne_m : m ≠ mw := fun h => by
      subst h; rw [hM_mw] at hMm
      have := Option.some.inj hMm; subst this; exact Nat.lt_irrefl _ hwm_lt
    have hne : M_z m ≠ some w := fun h =>
      hne_m (Option.some.inj ((M_z.eq_some_iff.2 h).symm.trans hMzw))
    exact hM_z.1.2 m w ⟨hadj, hne, by rw [hMz]; exact hw_le, by rw [hMzw]; exact hwM⟩

variable [Fintype A] [Fintype B]

/-- State of Algorithm 2 (`alg:seq-super-stable`, `main.tex:199-237`). -/
structure SeqState (A B : Type*) where
  /-- Current super-stable matching `M`. -/
  M : A ≃. B
  /-- Super-stable matchings emitted so far, starting with `M₀` and ending with `M`. -/
  seq : List (A ≃. B)
  /-- Dynamic directed graph `G_d` with incremental SCC and topological ordering. -/
  scc : IncSCCState (A ⊕ B)
  /-- Remaining unexamined edges `E'`. -/
  rem : Finset (A × B)
  /-- Current candidate edges `E_c`. -/
  cand : Finset (A × B)
  /-- Per-woman strict upper bound on eligible `womanRank` for `E_c`. -/
  banRank : B → ℕ
  /-- Cumulative non-SCC work (list scans, candidate updates, edge deletions). -/
  extraWork : ℕ

/-- Termination measure for Algorithm 2: strictly decreases on every transition. -/
@[expose] noncomputable def seqMeasure (I : SMTIInstance A B) (M_z : A ≃. B) (s : SeqState A B) :
    ℕ := by
  classical
  exact 2 * s.rem.card +
    (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card +
    s.cand.card +
    2 * (I.pSet M_z \ I.pSet s.M).card

/-- Explicit formula for `seqMeasure` under any decidable equality on `A` and `B`. -/
theorem seqMeasure_eq [DecidableEq A] [DecidableEq B]
    (I : SMTIInstance A B) (M_z : A ≃. B) (s : SeqState A B) :
    I.seqMeasure M_z s =
      2 * s.rem.card +
      (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card +
      s.cand.card +
      2 * (I.pSet M_z \ I.pSet s.M).card := by
  classical unfold seqMeasure; convert rfl

/-- Amortized credit function for the $O(mn)$ bound of Theorem 17. -/
@[expose] noncomputable def seqCredit (I : SMTIInstance A B) (M_z : A ≃. B) (s : SeqState A B) :
    ℕ := by
  classical
  let n := Fintype.card (A ⊕ B)
  exact (4 * n + 8) * s.rem.card +
    (4 * n + 4) * (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card +
    2 * s.cand.card +
    (5 * n + 6) * (I.pSet M_z \ I.pSet s.M).card +
    2 * IncSCCState.potential s.scc.edges +
    2 * s.scc.edges.card

/-- Explicit formula for `seqCredit` under any decidable equality on `A` and `B`. -/
theorem seqCredit_eq [DecidableEq A] [DecidableEq B]
    (I : SMTIInstance A B) (M_z : A ≃. B) (s : SeqState A B) :
    I.seqCredit M_z s =
      let n := Fintype.card (A ⊕ B)
      (4 * n + 8) * s.rem.card +
      (4 * n + 4) * (s.rem.filter fun e => (Sum.inl e.1, Sum.inr e.2) ∉ s.scc.edges).card +
      2 * s.cand.card +
      (5 * n + 6) * (I.pSet M_z \ I.pSet s.M).card +
      2 * IncSCCState.potential s.scc.edges +
      2 * s.scc.edges.card := by
  classical unfold seqCredit; dsimp only; convert rfl

/-- Full loop invariant for Algorithm 2 (`SeqState A B`). -/
structure SeqInv (I : SMTIInstance A B) (M₀ M_z : A ≃. B) (s : SeqState A B) : Prop where
  /-- Current matching is super-stable. -/
  hM_st : I.IsSuperStable s.M
  /-- Output sequence is non-empty. -/
  hseq_ne : s.seq ≠ []
  /-- Output sequence starts at `M₀`. -/
  hseq_head : s.seq.head? = some M₀
  /-- Output sequence ends at `s.M`. -/
  hseq_last : s.seq.getLast? = some s.M
  /-- Consecutive matchings in `s.seq` are strict successors. -/
  hseq_step : ∀ i (hi : i + 1 < s.seq.length), I.IsStrictSuccessor s.seq[i] s.seq[i + 1]
  /-- `s.scc` maintains the exact SCC + topological-order invariant. -/
  hscc_inv : s.scc.Inv
  /-- Backward edges in `G_d` are exactly the active matching edges of `s.M`. -/
  hscc_back : ∀ w m, (Sum.inr w, Sum.inl m) ∈ s.scc.edges ↔ s.M m = some w ∧ s.M m ≠ M_z m
  /-- `G_d` is bipartite between men (`inl`) and women (`inr`). -/
  hscc_no_mm : ∀ m₁ m₂, (Sum.inl m₁, Sum.inl m₂) ∉ s.scc.edges
  /-- `G_d` has no woman-to-woman edges. -/
  hscc_no_ww : ∀ w₁ w₂, (Sum.inr w₁, Sum.inr w₂) ∉ s.scc.edges
  /-- Every forward edge `(inl m, inr w)` in `G_d` is an active edge. -/
  hscc_fwd_valid : ∀ m w, (Sum.inl m, Sum.inr w) ∈ s.scc.edges → I.ActiveEdge s.M M_z m w
  /-- Every remaining edge `(m, w) ∈ rem` is an active edge. -/
  hrem_valid : ∀ m w, (m, w) ∈ s.rem → I.ActiveEdge s.M M_z m w
  /-- Every active edge is either still in `rem` or already inserted into `G_d`. -/
  hrem_or_gd : ∀ m w, I.ActiveEdge s.M M_z m w →
    (m, w) ∈ s.rem ∨ (Sum.inl m, Sum.inr w) ∈ s.scc.edges
  /-- Tie-tier consistency: if an edge of `rem` is already in `G_d`, all tied `rem` edges of `m`
  are already in `G_d`. -/
  hgd_rem_tier : ∀ m w₁ w₂, (m, w₁) ∈ s.rem → (m, w₂) ∈ s.rem →
    I.manRank m w₁ = I.manRank m w₂ →
    (Sum.inl m, Sum.inr w₁) ∈ s.scc.edges → (Sum.inl m, Sum.inr w₂) ∈ s.scc.edges
  /-- All forward edges of `m` in `G_d` are ranked at least as high as every `rem` edge of `m`. -/
  hgd_le_rem : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ s.scc.edges → (m, w₂) ∈ s.rem →
    I.manRank m w₁ ≤ I.manRank m w₂
  /-- Every candidate edge in `cand` lies in `G_d` and has been removed from `rem`. -/
  hcand_sub_gd : ∀ m w, (m, w) ∈ s.cand →
    (Sum.inl m, Sum.inr w) ∈ s.scc.edges ∧ (m, w) ∉ s.rem
  /-- Every candidate edge connects vertices in the same SCC of `G_d`. -/
  hcand_same_scc : ∀ m w, (m, w) ∈ s.cand → s.scc.ord (Sum.inl m) = s.scc.ord (Sum.inr w)
  /-- Every candidate edge of `m` is strictly better for `m` than every `rem` edge of `m`. -/
  hcand_lt_rem : ∀ m w₁ w₂, (m, w₁) ∈ s.cand → (m, w₂) ∈ s.rem →
    I.manRank m w₁ < I.manRank m w₂
  /-- All candidate edges incident to a man `m` are tied in `m`'s list. -/
  hcand_tied_man : ∀ m w₁ w₂, (m, w₁) ∈ s.cand → (m, w₂) ∈ s.cand →
    I.manRank m w₁ = I.manRank m w₂
  /-- Every forward edge of `m` in `G_d` is ranked at least as high as any `cand` edge of `m`. -/
  hgd_le_cand : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ s.scc.edges → (m, w₂) ∈ s.cand →
    I.manRank m w₁ ≤ I.manRank m w₂
  /-- `banRank w` is at most the rank of `w`'s current partner `M.symm w`. -/
  hban_le_M : ∀ w m, s.M.symm w = some m → s.banRank w ≤ I.womanRank w m
  /-- `banRank w` is at most `womanRank w m + 1` for every `(m, w) ∈ cand`. -/
  hban_le_cand : ∀ m w, (m, w) ∈ s.cand → s.banRank w ≤ I.womanRank w m + 1
  /-- Every `(m, w) ∈ cand` strictly beats `banRank w`. -/
  hcand_lt_ban : ∀ m w, (m, w) ∈ s.cand → I.womanRank w m < s.banRank w
  /-- Every traversed non-`rem`, non-`cand` forward edge `(m, w)` satisfies
  `banRank w ≤ womanRank w m`. -/
  hgd_not_cand_ge_ban : ∀ m w, (Sum.inl m, Sum.inr w) ∈ s.scc.edges →
    (m, w) ∉ s.rem → (m, w) ∉ s.cand → s.banRank w ≤ I.womanRank w m
  /-- Soundness of `banRank`: any new pair `(m, w)` in a super-stable matching `N` dominated by
  `s.M` has `womanRank w m < banRank w`. -/
  hban_sound : ∀ N, I.IsSuperStable N → I.Dominates s.M N →
    ∀ m w, N m = some w → s.M m ≠ some w → I.womanRank w m < s.banRank w
  /-- Soundness of deletions: any new pair `(m, w)` in a super-stable matching `N` dominated by
  `s.M` remains in `rem ∪ cand`. -/
  hno_del_stable : ∀ N, I.IsSuperStable N → I.Dominates s.M N →
    ∀ m w, N m = some w → s.M m ≠ some w → (m, w) ∈ s.rem ∨ (m, w) ∈ s.cand

/-- Initial state of Algorithm 2 (`main.tex:202-210`). -/
noncomputable def seqInit (I : SMTIInstance A B) (M₀ M_z : A ≃. B) : SeqState A B := by
  classical
  let initBack : Finset ((A ⊕ B) × (A ⊕ B)) :=
    (I.edgeFinset.filter fun e => M₀ e.1 = some e.2 ∧ M₀ e.1 ≠ M_z e.1).image
      fun e => (Sum.inr e.2, Sum.inl e.1)
  let initRem : Finset (A × B) :=
    I.edgeFinset.filter fun e => I.ActiveEdge M₀ M_z e.1 e.2
  exact { M := M₀
          seq := [M₀]
          scc := (IncSCCState.empty (V := A ⊕ B)).addEdgeFinset initBack
          rem := initRem
          cand := ∅
          banRank := fun w => match M₀.symm w with | some m => I.womanRank w m | none => 0
          extraWork := I.numEdges }

/-- `seqInit` satisfies the full loop invariant `SeqInv`. -/
theorem seqInit_inv {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    (hM₀ : I.IsManOptimal M₀) (hM_z : I.IsWomanOptimal M_z) :
    SeqInv I M₀ M_z (I.seqInit M₀ M_z) := by
  classical
  set initBack : Finset ((A ⊕ B) × (A ⊕ B)) :=
    (I.edgeFinset.filter fun e => M₀ e.1 = some e.2 ∧ M₀ e.1 ≠ M_z e.1).image
      fun e => (Sum.inr e.2, Sum.inl e.1)
  have hedges : (I.seqInit M₀ M_z).scc.edges = initBack := by
    simp [seqInit, IncSCCState.edges_addEdgeFinset, initBack, Finset.empty_union]
  have hno_fwd : ∀ m w, (Sum.inl m, Sum.inr w) ∉ (I.seqInit M₀ M_z).scc.edges := by
    intro m w hmem
    rw [hedges] at hmem
    obtain ⟨e, -, heq⟩ := Finset.mem_image.1 hmem
    exact Sum.inl_ne_inr (Prod.mk.inj heq).1.symm
  refine
    { hM_st := hM₀.1
      hseq_ne := by simp [seqInit]
      hseq_head := rfl
      hseq_last := rfl
      hseq_step := fun i hi => by simp [seqInit] at hi
      hscc_inv := IncSCCState.inv_addEdgeFinset IncSCCState.inv_empty initBack
      hscc_back := fun w m => by
        rw [hedges]
        constructor
        · intro hmem
          obtain ⟨⟨m', w'⟩, hfilt, heq⟩ := Finset.mem_image.1 hmem
          obtain ⟨hw_eq, hm_eq⟩ := Prod.mk.inj heq
          have hm' : m' = m := Sum.inl.inj hm_eq
          have hw' : w' = w := Sum.inr.inj hw_eq
          subst hm'; subst hw'
          exact (Finset.mem_filter.1 hfilt).2
        · rintro ⟨hMm, hne⟩
          exact Finset.mem_image.2 ⟨(m, w), Finset.mem_filter.2
            ⟨I.mem_edgeFinset.2 (hM₀.1.1 m w hMm), hMm, hne⟩, rfl⟩
      hscc_no_mm := fun m₁ m₂ hmem => by
        rw [hedges] at hmem
        obtain ⟨e, -, heq⟩ := Finset.mem_image.1 hmem
        exact Sum.inl_ne_inr (Prod.mk.inj heq).1.symm
      hscc_no_ww := fun w₁ w₂ hmem => by
        rw [hedges] at hmem
        obtain ⟨e, -, heq⟩ := Finset.mem_image.1 hmem
        exact Sum.inl_ne_inr (Prod.mk.inj heq).2
      hscc_fwd_valid := fun m w hmem => False.elim (hno_fwd m w hmem)
      hrem_valid := fun m w hmem => (Finset.mem_filter.1 hmem).2
      hrem_or_gd := fun m w ha => Or.inl (Finset.mem_filter.2 ⟨I.mem_edgeFinset.2 ha.1, ha⟩)
      hgd_rem_tier := fun m w₁ _ _ _ _ hmem => False.elim (hno_fwd m w₁ hmem)
      hgd_le_rem := fun m w₁ _ hmem _ => False.elim (hno_fwd m w₁ hmem)
      hcand_sub_gd := fun _ _ h => by simp [seqInit] at h
      hcand_same_scc := fun _ _ h => by simp [seqInit] at h
      hcand_lt_rem := fun _ _ _ h _ => by simp [seqInit] at h
      hcand_tied_man := fun _ _ _ h _ => by simp [seqInit] at h
      hgd_le_cand := fun _ _ _ _ h => by simp [seqInit] at h
      hban_le_M := fun w m hMw => by
        change M₀.symm w = some m at hMw
        simp [seqInit, hMw]
      hban_le_cand := fun _ _ h => by simp [seqInit] at h
      hcand_lt_ban := fun _ _ h => by simp [seqInit] at h
      hgd_not_cand_ge_ban := fun m w hmem _ _ => False.elim (hno_fwd m w hmem)
      hban_sound := fun N hN hdom m w hNm hMne => by
        change I.Dominates M₀ N at hdom
        change M₀ m ≠ some w at hMne
        have hw_imp := womanOptWeakPref_of_dominates hM₀.1 hN hdom w
        have hNw : N.symm w = some m := N.eq_some_iff.2 hNm
        have hsameB := same_matchedWomen_of_isSuperStable hM₀.1 hN
        cases hMw : M₀.symm w with
        | none =>
          have hmem : w ∈ matchedWomen N := by simp [hNw]
          rw [← hsameB] at hmem; simp [hMw] at hmem
        | some m₀ =>
          have hle : I.womanRank w m ≤ I.womanRank w m₀ := by
            rwa [hNw, hMw] at hw_imp
          have hne_m : m ≠ m₀ := fun h => hMne (M₀.eq_some_iff.1 (hMw.trans (congrArg some h.symm)))
          have hne_r : I.womanRank w m ≠ I.womanRank w m₀ := fun h =>
            hne_m (eq_of_womanIndiff_isSuperStable hN hM₀.1 hNw hMw h)
          have hlt : I.womanRank w m < I.womanRank w m₀ := Nat.lt_of_le_of_ne hle hne_r
          simpa [seqInit, hMw] using hlt
      hno_del_stable := fun N hN hdom m w hNm hMne => by
        change I.Dominates M₀ N at hdom
        change M₀ m ≠ some w at hMne
        left
        have hsameA := same_matchedMen_of_isSuperStable hM₀.1 hN
        have hsameAz := same_matchedMen_of_isSuperStable hN hM_z.1
        have hdom_z := dominates_womanOptimal hN hM_z
        cases hMm : M₀ m with
        | none =>
          have hmem : m ∈ matchedMen N := by simp [hNm]
          rw [← hsameA] at hmem; simp [hMm] at hmem
        | some wm =>
          cases hMz : M_z m with
          | none =>
            have hmem : m ∈ matchedMen N := by simp [hNm]
            rw [hsameAz] at hmem; simp [hMz] at hmem
          | some wz =>
            have hle1 : I.manRank m wm ≤ I.manRank m w := by
              have := hdom m; rwa [hMm, hNm] at this
            have hne_w : wm ≠ w := fun h => hMne (hMm.trans (congrArg some h))
            have hlt1 : I.ManPref m wm w := Nat.lt_of_le_of_ne hle1 fun h =>
              hne_w (eq_of_manIndiff_isSuperStable hM₀.1 hN hMm hNm h)
            have hle2 : I.ManWeakPref m w wz := by
              have := hdom_z m; rwa [hNm, hMz] at this
            have hne_z : M₀ m ≠ M_z m := (active_man_iff hM₀.1 hM_z m).2
              ⟨wm, wz, hMm, hMz, lt_of_lt_of_le hlt1 hle2⟩
            have hw_imp := womanOptWeakPref_of_dominates hM₀.1 hN hdom w
            have hNw : N.symm w = some m := N.eq_some_iff.2 hNm
            have hw_pref : I.WomanWeakPrefOpt w m (M₀.symm w) := by
              rw [hNw] at hw_imp
              cases hMw : M₀.symm w with
              | none => trivial
              | some m₀ => rwa [hMw] at hw_imp
            exact Finset.mem_filter.2 ⟨I.mem_edgeFinset.2 (hN.1 m w hNm),
              ⟨hN.1 m w hNm, hne_z, ⟨wm, hMm, hlt1⟩, ⟨wz, hMz, hle2⟩, hw_pref⟩⟩ }

/-- Initial work + amortized credit bound for `seqInit`: bounded by `(17 * n + 22) * m`. -/
theorem seqInit_work_credit_le (I : SMTIInstance A B) (M₀ M_z : A ≃. B) :
    (I.seqInit M₀ M_z).scc.work + (I.seqInit M₀ M_z).extraWork +
      I.seqCredit M_z (I.seqInit M₀ M_z) ≤
      (17 * Fintype.card (A ⊕ B) + 22) * I.numEdges := by
  classical
  set initBack : Finset ((A ⊕ B) × (A ⊕ B)) :=
    (I.edgeFinset.filter fun e => M₀ e.1 = some e.2 ∧ M₀ e.1 ≠ M_z e.1).image
      fun e => (Sum.inr e.2, Sum.inl e.1)
  have hback_le : initBack.card ≤ I.numEdges :=
    le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
  have hrem_le : (I.seqInit M₀ M_z).rem.card ≤ I.numEdges :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hunadd_le : ((I.seqInit M₀ M_z).rem.filter fun e =>
      (Sum.inl e.1, Sum.inr e.2) ∉ (I.seqInit M₀ M_z).scc.edges).card ≤ I.numEdges :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hrem_le
  have hpSet_le : (I.pSet M_z \ I.pSet M₀).card ≤ I.numEdges :=
    le_trans (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_le_card fun e he => I.mem_edgeFinset.2 (mem_pSet.1 he).1)
  obtain ⟨hpot, hcard⟩ := (IncSCCState.empty (V := A ⊕ B)).addEdgeFinset_potential_bound_disjoint
    IncSCCState.inv_empty (E := initBack) (fun e _ h => by simp at h)
  have hwork_pot : (I.seqInit M₀ M_z).scc.work +
      2 * IncSCCState.potential (I.seqInit M₀ M_z).scc.edges ≤
      (4 * Fintype.card (A ⊕ B) + 1) * I.numEdges := by
    have h0 : (IncSCCState.empty (V := A ⊕ B)).work = 0 := IncSCCState.work_empty
    have hp0 : IncSCCState.potential (IncSCCState.empty (V := A ⊕ B)).edges = 0 := by
      rw [IncSCCState.edges_empty]; exact IncSCCState.potential_empty
    have hmul : (4 * Fintype.card (A ⊕ B) + 1) * initBack.card ≤
        (4 * Fintype.card (A ⊕ B) + 1) * I.numEdges := Nat.mul_le_mul_left _ hback_le
    change (IncSCCState.empty.addEdgeFinset initBack).work +
      2 * IncSCCState.potential (IncSCCState.empty.addEdgeFinset initBack).edges ≤ _
    omega
  have hedges_le : (I.seqInit M₀ M_z).scc.edges.card ≤ I.numEdges := by
    have h0 : (IncSCCState.empty (V := A ⊕ B)).edges.card = 0 := by
      rw [IncSCCState.edges_empty]; rfl
    change (IncSCCState.empty.addEdgeFinset initBack).edges.card ≤ I.numEdges
    omega
  have hcand0 : (I.seqInit M₀ M_z).cand.card = 0 := rfl
  have hextra : (I.seqInit M₀ M_z).extraWork = I.numEdges := rfl
  unfold seqCredit
  dsimp only
  have h1 : (4 * Fintype.card (A ⊕ B) + 8) * (I.seqInit M₀ M_z).rem.card ≤
      (4 * Fintype.card (A ⊕ B) + 8) * I.numEdges := Nat.mul_le_mul_left _ hrem_le
  have h2 : (4 * Fintype.card (A ⊕ B) + 4) * ((I.seqInit M₀ M_z).rem.filter fun e =>
      (Sum.inl e.1, Sum.inr e.2) ∉ (I.seqInit M₀ M_z).scc.edges).card ≤
      (4 * Fintype.card (A ⊕ B) + 4) * I.numEdges := Nat.mul_le_mul_left _ hunadd_le
  have h3 : (5 * Fintype.card (A ⊕ B) + 6) * (I.pSet M_z \ I.pSet (I.seqInit M₀ M_z).M).card ≤
      (5 * Fintype.card (A ⊕ B) + 6) * I.numEdges := Nat.mul_le_mul_left _ hpSet_le
  have hsum : (17 * Fintype.card (A ⊕ B) + 22) * I.numEdges =
      (4 * Fintype.card (A ⊕ B) + 1) * I.numEdges + I.numEdges +
      (4 * Fintype.card (A ⊕ B) + 8) * I.numEdges +
      (4 * Fintype.card (A ⊕ B) + 4) * I.numEdges +
      (5 * Fintype.card (A ⊕ B) + 6) * I.numEdges + 2 * I.numEdges := by ring
  omega

end SMTIInstance

end StateAndInvariants

section CoreLemmas

variable {A B : Type*}

namespace SMTIInstance

/-- Vertex-level agreement between two matchings `M` and `N` on `A ⊕ B`. -/
@[expose] def SamePartner (M N : A ≃. B) : A ⊕ B → Prop
  | Sum.inl m => N m = M m
  | Sum.inr w => N.symm w = M.symm w

/-- **Fixed-Vertex Claim** (core propagation step of Lemmas 12, 13, and 14, `main.tex:254-255`):
if `N` is super-stable and dominated by `M`, then agreement `SamePartner M N` propagates backward
along every directed edge and directed path of `G_d`. -/
theorem samePartner_of_diReach_G_d [Fintype A] {I : SMTIInstance A B} {M M_z N : A ≃. B}
    {scc : IncSCCState (A ⊕ B)} {rem cand : Finset (A × B)}
    (hN : I.IsSuperStable N)
    (hback : ∀ w m, (Sum.inr w, Sum.inl m) ∈ scc.edges → M m = some w)
    (hno_mm : ∀ m₁ m₂, (Sum.inl m₁, Sum.inl m₂) ∉ scc.edges)
    (hno_ww : ∀ w₁ w₂, (Sum.inr w₁, Sum.inr w₂) ∉ scc.edges)
    (hfwd : ∀ m w, (Sum.inl m, Sum.inr w) ∈ scc.edges → I.ActiveEdge M M_z m w)
    (hgd_le_rem : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ scc.edges → (m, w₂) ∈ rem →
      I.manRank m w₁ ≤ I.manRank m w₂)
    (hgd_le_cand : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ scc.edges → (m, w₂) ∈ cand →
      I.manRank m w₁ ≤ I.manRank m w₂)
    (hno_del : ∀ m w, N m = some w → M m ≠ some w → (m, w) ∈ rem ∨ (m, w) ∈ cand)
    (hsameA : matchedMen M = matchedMen N)
    {x y : A ⊕ B} (hreach : DiReach scc.edges x y) (hy : SamePartner M N y) :
    SamePartner M N x := by
  induction hreach with
  | refl => exact hy
  | @tail u v _ huv ih =>
    apply ih
    cases u with
    | inr w =>
      cases v with
      | inr w' => exact False.elim (hno_ww w w' huv)
      | inl m =>
        have hMm : M m = some w := hback w m huv
        have hNm : N m = some w := hy.trans hMm
        change N.symm w = M.symm w
        rw [N.eq_some_iff.2 hNm, M.eq_some_iff.2 hMm]
    | inl m =>
      cases v with
      | inl m' => exact False.elim (hno_mm m m' huv)
      | inr w =>
        change N m = M m
        by_contra hne
        obtain ⟨hadj, -, ⟨wm, hMm, hwm_lt⟩, -, hwM⟩ := hfwd m w huv
        have hNw_eq : N.symm w = M.symm w := hy
        cases hNm : N m with
        | none =>
          have hmem : m ∈ matchedMen M := by simp [hMm]
          rw [hsameA] at hmem; simp [hNm] at hmem
        | some wN =>
          have hMne : M m ≠ some wN := fun h => hne (hNm.trans h.symm)
          have hm_pref : I.ManWeakPrefOpt m w (N m) := by
            rw [hNm]
            rcases hno_del m wN hNm hMne with hr | hc
            · exact hgd_le_rem m w wN huv hr
            · exact hgd_le_cand m w wN huv hc
          have hNm_ne_w : N m ≠ some w := fun h => by
            have hMw_m : M.symm w = some m := hNw_eq.symm.trans (N.eq_some_iff.2 h)
            have hMm_w : M m = some w := M.eq_some_iff.1 hMw_m
            have : wm = w := Option.some.inj (hMm.symm.trans hMm_w)
            subst this; exact Nat.lt_irrefl _ hwm_lt
          exact hN.2 m w ⟨hadj, hNm_ne_w, hm_pref, hNw_eq.symm ▸ hwM⟩

/-- **Unified Deletion Lemma** (simultaneously proves Lemmas 12 and 13, `main.tex:248-263`):
if `(m', w) ∈ E` satisfies `scc.ord (inl m') = scc.ord (inr w)` and `m'` has no strictly higher-
ranked edge in `rem ∪ cand`, then no super-stable matching `N` satisfying `hno_del` can contain
any new pair `(m, w)` (`M m ≠ some w`) with `m' ≠ m` and `m' ⪰_w m`. -/
theorem not_mem_stable_of_scc_dominates [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M M_z N : A ≃. B}
    {scc : IncSCCState (A ⊕ B)} {rem cand : Finset (A × B)}
    (hM : I.IsSuperStable M) (hN : I.IsSuperStable N)
    (hscc_inv : scc.Inv)
    (hback : ∀ w m, (Sum.inr w, Sum.inl m) ∈ scc.edges → M m = some w)
    (hno_mm : ∀ m₁ m₂, (Sum.inl m₁, Sum.inl m₂) ∉ scc.edges)
    (hno_ww : ∀ w₁ w₂, (Sum.inr w₁, Sum.inr w₂) ∉ scc.edges)
    (hfwd : ∀ m w, (Sum.inl m, Sum.inr w) ∈ scc.edges → I.ActiveEdge M M_z m w)
    (hgd_le_rem : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ scc.edges → (m, w₂) ∈ rem →
      I.manRank m w₁ ≤ I.manRank m w₂)
    (hgd_le_cand : ∀ m w₁ w₂, (Sum.inl m, Sum.inr w₁) ∈ scc.edges → (m, w₂) ∈ cand →
      I.manRank m w₁ ≤ I.manRank m w₂)
    (hno_del : ∀ m w, N m = some w → M m ≠ some w → (m, w) ∈ rem ∨ (m, w) ∈ cand)
    {m' m : A} {w : B} (hadj' : I.adj m' w)
    (hscc_eq : scc.ord (Sum.inl m') = scc.ord (Sum.inr w))
    (hm'_rem : ∀ w₂, (m', w₂) ∈ rem → I.manRank m' w ≤ I.manRank m' w₂)
    (hm'_cand : ∀ w₂, (m', w₂) ∈ cand → I.manRank m' w ≤ I.manRank m' w₂)
    (hne_mm' : m' ≠ m) (hw_le : I.womanRank w m' ≤ I.womanRank w m)
    (hMne : M m ≠ some w) : N m ≠ some w := by
  intro hNm
  have hNm'_ne_w : N m' ≠ some w := fun h =>
    hne_mm' (Option.some.inj ((N.eq_some_iff.2 h).symm.trans (N.eq_some_iff.2 hNm)))
  have hw_pref : I.WomanWeakPrefOpt w m' (N.symm w) := by
    rw [N.eq_some_iff.2 hNm]; exact hw_le
  have hnot_m' : ¬ I.ManWeakPrefOpt m' w (N m') := fun hm' =>
    hN.2 m' w ⟨hadj', hNm'_ne_w, hm', hw_pref⟩
  cases hNm' : N m' with
  | none => exact hnot_m' (by rw [hNm']; trivial)
  | some w' =>
    rw [hNm'] at hnot_m'
    have hw'_lt : I.manRank m' w' < I.manRank m' w := Nat.lt_of_not_ge hnot_m'
    have hMm'_eq : M m' = some w' := by
      by_contra hMne'
      rcases hno_del m' w' hNm' hMne' with hr | hc
      · exact Nat.not_le_of_gt hw'_lt (hm'_rem w' hr)
      · exact Nat.not_le_of_gt hw'_lt (hm'_cand w' hc)
    have hreach : DiReach scc.edges (Sum.inr w) (Sum.inl m') :=
      ((IncSCCState.ord_eq_iff_diSCC hscc_inv _ _).1 hscc_eq).2
    have hsame_w : SamePartner M N (Sum.inr w) :=
      samePartner_of_diReach_G_d hN hback hno_mm hno_ww hfwd hgd_le_rem hgd_le_cand hno_del
        (same_matchedMen_of_isSuperStable hM hN) hreach (hNm'.trans hMm'_eq.symm)
    have hMw : M.symm w = some m := hsame_w.symm.trans (N.eq_some_iff.2 hNm)
    exact hMne (M.eq_some_iff.1 hMw)

/-- **Lemma 12 (`lem:delete_dominate`, `main.tex:248-256`)**:
if `(m', w)` is a newly added candidate edge in the same SCC of `G_d` as `w` (or already in
`s.cand`) that strictly dominates `(m, w)` for `w` (`m' ≻_w m`), then `(m, w)` cannot belong to
any super-stable matching `N` dominated by `s.M`. -/
theorem SeqInv.not_mem_stable_of_removeEdge1 [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s)
    {m' m : A} {w : B} (hcand' : (m', w) ∈ s.cand)
    (hdom_w : I.WomanPref w m' m) (hMne : s.M m ≠ some w)
    {N : A ≃. B} (hN : I.IsSuperStable N) (hMN : I.Dominates s.M N) :
    N m ≠ some w := by
  have hne : m' ≠ m := fun h => by subst h; exact Nat.lt_irrefl _ hdom_w
  exact not_mem_stable_of_scc_dominates hinv.hM_st hN hinv.hscc_inv
    (fun w a h => (hinv.hscc_back w a).1 h |>.1) hinv.hscc_no_mm hinv.hscc_no_ww
    hinv.hscc_fwd_valid hinv.hgd_le_rem hinv.hgd_le_cand
    (hinv.hno_del_stable N hN hMN)
    (hinv.hscc_fwd_valid m' w (hinv.hcand_sub_gd m' w hcand').1).1
    (hinv.hcand_same_scc m' w hcand')
    (fun w₂ hr => le_of_lt (hinv.hcand_lt_rem m' w w₂ hcand' hr))
    (fun w₂ hc => le_of_eq (hinv.hcand_tied_man m' w w₂ hcand' hc))
    hne (le_of_lt hdom_w) hMne

/-- **Lemma 13 (`lem:delete_equal`, `main.tex:258-263`)**:
if woman `w` is multiply engaged in `s.cand` (`(m₁, w), (m₂, w) ∈ s.cand` with `m₁ ≠ m₂`), then
no edge `(m, w)` with `m₁ ⪰_w m` (in particular, none of the tied edges incident to `w` deleted
in `line:remove-edge-2`) can belong to any super-stable matching `N` dominated by `s.M`. -/
theorem SeqInv.not_mem_stable_of_removeEdge2 [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s)
    {m₁ m₂ m : A} {w : B} (hc1 : (m₁, w) ∈ s.cand) (hc2 : (m₂, w) ∈ s.cand)
    (hne12 : m₁ ≠ m₂) (hw_le : I.womanRank w m₁ ≤ I.womanRank w m) (hMne : s.M m ≠ some w)
    {N : A ≃. B} (hN : I.IsSuperStable N) (hMN : I.Dominates s.M N) :
    N m ≠ some w := by
  have heq12 : I.womanRank w m₁ = I.womanRank w m₂ := by
    have h1 := hinv.hcand_lt_ban m₁ w hc1
    have h2 := hinv.hban_le_cand m₂ w hc2
    have h3 := hinv.hcand_lt_ban m₂ w hc2
    have h4 := hinv.hban_le_cand m₁ w hc1
    omega
  by_cases h1 : m₁ ≠ m
  · exact not_mem_stable_of_scc_dominates hinv.hM_st hN hinv.hscc_inv
      (fun w a h => (hinv.hscc_back w a).1 h |>.1) hinv.hscc_no_mm hinv.hscc_no_ww
      hinv.hscc_fwd_valid hinv.hgd_le_rem hinv.hgd_le_cand
      (hinv.hno_del_stable N hN hMN)
      (hinv.hscc_fwd_valid m₁ w (hinv.hcand_sub_gd m₁ w hc1).1).1
      (hinv.hcand_same_scc m₁ w hc1)
      (fun w₂ hr => le_of_lt (hinv.hcand_lt_rem m₁ w w₂ hc1 hr))
      (fun w₂ hc => le_of_eq (hinv.hcand_tied_man m₁ w w₂ hc1 hc))
      h1 hw_le hMne
  · push Not at h1
    have h2 : m₂ ≠ m := fun h => hne12 (h1.trans h.symm)
    exact not_mem_stable_of_scc_dominates hinv.hM_st hN hinv.hscc_inv
      (fun w a h => (hinv.hscc_back w a).1 h |>.1) hinv.hscc_no_mm hinv.hscc_no_ww
      hinv.hscc_fwd_valid hinv.hgd_le_rem hinv.hgd_le_cand
      (hinv.hno_del_stable N hN hMN)
      (hinv.hscc_fwd_valid m₂ w (hinv.hcand_sub_gd m₂ w hc2).1).1
      (hinv.hcand_same_scc m₂ w hc2)
      (fun w₂ hr => le_of_lt (hinv.hcand_lt_rem m₂ w w₂ hc2 hr))
      (fun w₂ hc => le_of_eq (hinv.hcand_tied_man m₂ w w₂ hc2 hc))
      h2 (heq12 ▸ hw_le) hMne

/-- Predicate asserting that `cand` forms a perfect matching on a non-empty sink SCC `S`
(every man in `S` has a unique partner in `cand`, every woman in `S` has a unique partner in
`cand`, and every `cand` edge on `S` stays inside `S`). -/
@[expose] def IsPerfectOnSCC (cand : Finset (A × B)) (S : Finset (A ⊕ B)) : Prop :=
  (∃ m : A, Sum.inl m ∈ S) ∧
  (∀ m : A, Sum.inl m ∈ S → ∃! w : B, (m, w) ∈ cand) ∧
  (∀ w : B, Sum.inr w ∈ S → ∃! m : A, (m, w) ∈ cand) ∧
  (∀ m w, (m, w) ∈ cand → (Sum.inl m ∈ S ↔ Sum.inr w ∈ S))

/-- The men inside a vertex subset `S ⊆ A ⊕ B`. -/
@[expose] noncomputable def sccMen [Fintype A] (S : Finset (A ⊕ B)) : Finset A := by
  classical
  exact Finset.univ.filter fun m => Sum.inl m ∈ S

/-- Membership in `sccMen`. -/
theorem mem_sccMen [Fintype A] {S : Finset (A ⊕ B)} {m : A} :
    m ∈ sccMen S ↔ Sum.inl m ∈ S := by
  classical simp [sccMen]

/-- The women inside a vertex subset `S ⊆ A ⊕ B`. -/
@[expose] noncomputable def sccWomen [Fintype B] (S : Finset (A ⊕ B)) : Finset B := by
  classical
  exact Finset.univ.filter fun w => Sum.inr w ∈ S

/-- Rotating `M` along a perfect-matching sink SCC `S` (`M_new = (E_c ∩ S) ∪ (M \ S)`,
`main.tex:228`). -/
noncomputable def rotateMatching (M : A ≃. B) (cand : Finset (A × B))
    (S : Finset (A ⊕ B)) (hperf : IsPerfectOnSCC cand S)
    (_hM_bi : ∀ m, Sum.inl m ∈ S → ∀ w, M m = some w → Sum.inr w ∈ S)
    (hM_bi' : ∀ w, Sum.inr w ∈ S → ∀ m, M.symm w = some m → Sum.inl m ∈ S) : A ≃. B := by
  classical
  let f : A → Option B := fun m =>
    if hm : Sum.inl m ∈ S then some (hperf.2.1 m hm).choose else M m
  have hinj : ∀ m₁ m₂ w, f m₁ = some w → f m₂ = some w → m₁ = m₂ := by
    intro m₁ m₂ w h₁ h₂
    dsimp only [f] at h₁ h₂
    by_cases hm₁ : Sum.inl m₁ ∈ S <;> by_cases hm₂ : Sum.inl m₂ ∈ S
    · rw [dite_eq_left hm₁] at h₁; rw [dite_eq_left hm₂] at h₂
      have hc₁ : (m₁, w) ∈ cand := Option.some.inj h₁ ▸ (hperf.2.1 m₁ hm₁).choose_spec.1
      have hc₂ : (m₂, w) ∈ cand := Option.some.inj h₂ ▸ (hperf.2.1 m₂ hm₂).choose_spec.1
      have hwS : Sum.inr w ∈ S := (hperf.2.2.2 m₁ w hc₁).1 hm₁
      exact ((hperf.2.2.1 w hwS).unique hc₁ hc₂)
    · rw [dite_eq_left hm₁] at h₁; rw [dite_eq_right hm₂] at h₂
      have hc₁ : (m₁, w) ∈ cand := Option.some.inj h₁ ▸ (hperf.2.1 m₁ hm₁).choose_spec.1
      have hwS : Sum.inr w ∈ S := (hperf.2.2.2 m₁ w hc₁).1 hm₁
      exact False.elim (hm₂ (hM_bi' w hwS m₂ (M.eq_some_iff.2 h₂)))
    · rw [dite_eq_right hm₁] at h₁; rw [dite_eq_left hm₂] at h₂
      have hc₂ : (m₂, w) ∈ cand := Option.some.inj h₂ ▸ (hperf.2.1 m₂ hm₂).choose_spec.1
      have hwS : Sum.inr w ∈ S := (hperf.2.2.2 m₂ w hc₂).1 hm₂
      exact False.elim (hm₁ (hM_bi' w hwS m₁ (M.eq_some_iff.2 h₁)))
    · rw [dite_eq_right hm₁] at h₁; rw [dite_eq_right hm₂] at h₂
      exact Option.some.inj ((M.eq_some_iff.2 h₁).symm.trans (M.eq_some_iff.2 h₂))
  exact pequivOfInjOn f hinj

/-- Helper: under `SeqInv`, if `S` is a sink SCC of `s.scc` on which `IsPerfectOnSCC s.cand S`
holds, then `s.M` restricts to a bijection between `sccMen S` and `sccWomen S`. -/
theorem SeqInv.matching_bijects_sinkSCC [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    {v : A ⊕ B} (hsink : IsSinkSet s.scc.edges (s.scc.sccOf v))
    (hperf : IsPerfectOnSCC s.cand (s.scc.sccOf v)) :
    (∀ m, Sum.inl m ∈ s.scc.sccOf v → ∀ w, s.M m = some w → Sum.inr w ∈ s.scc.sccOf v) ∧
    (∀ w, Sum.inr w ∈ s.scc.sccOf v → ∀ m, s.M.symm w = some m → Sum.inl m ∈ s.scc.sccOf v) := by
  classical
  set S := s.scc.sccOf v
  have hw_to_m : ∀ w ∈ sccWomen S, ∃ m ∈ sccMen S, s.M.symm w = some m := by
    intro w hw
    have hwS : Sum.inr w ∈ S := (Finset.mem_filter.1 hw).2
    obtain ⟨m_c, hm_c, -⟩ := hperf.2.2.1 w hwS
    have hact := hinv.hscc_fwd_valid m_c w (hinv.hcand_sub_gd m_c w hm_c).1
    obtain ⟨mw, hMw, hmw_act, -⟩ := active_woman_of_activeEdge hinv.hM_st hM_z hact
    have hback_e : (Sum.inr w, Sum.inl mw) ∈ s.scc.edges :=
      (hinv.hscc_back w mw).2 ⟨s.M.eq_some_iff.1 hMw, hmw_act⟩
    exact ⟨mw, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsink _ hwS _ hback_e⟩, hMw⟩
  have hB_le_A : (sccWomen S).card ≤ (sccMen S).card := by
    refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ sccWomen S then
        (hw_to_m w hw).choose else (hperf.1.choose)) ?_ ?_
    · intro w hw
      have hw' : w ∈ sccWomen S := Finset.mem_coe.1 hw
      dsimp only; rw [dite_eq_left hw']; exact Finset.mem_coe.2 (hw_to_m w hw').choose_spec.1
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁ ∈ sccWomen S := Finset.mem_coe.1 hw₁
      have hw₂' : w₂ ∈ sccWomen S := Finset.mem_coe.1 hw₂
      dsimp only at heq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at heq
      have h1 := (hw_to_m w₁ hw₁').choose_spec.2
      have h2 := (hw_to_m w₂ hw₂').choose_spec.2
      rw [heq] at h1
      exact Option.some.inj ((s.M.eq_some_iff.1 h1).symm.trans (s.M.eq_some_iff.1 h2))
  have hA_le_B : (sccMen S).card ≤ (sccWomen S).card := by
    refine Finset.card_le_card_of_injOn (fun m => if hm : Sum.inl m ∈ S then
        (hperf.2.1 m hm).choose else
        (hperf.2.1 hperf.1.choose hperf.1.choose_spec).choose) ?_ ?_
    · intro m hm
      have hmS : Sum.inl m ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).2
      dsimp only; rw [dite_eq_left hmS]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hperf.2.2.2 m _ (hperf.2.1 m hmS).choose_spec.1).1 hmS⟩)
    · intro m₁ hm₁ m₂ hm₂ heq
      have hm₁S : Sum.inl m₁ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₁)).2
      have hm₂S : Sum.inl m₂ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hm₂)).2
      dsimp only at heq; rw [dite_eq_left hm₁S, dite_eq_left hm₂S] at heq
      have hc₁ := (hperf.2.1 m₁ hm₁S).choose_spec.1
      have hc₂ := (hperf.2.1 m₂ hm₂S).choose_spec.1
      rw [heq] at hc₁
      have hwS : Sum.inr (hperf.2.1 m₂ hm₂S).choose ∈ S := (hperf.2.2.2 m₂ _ hc₂).1 hm₂S
      exact (hperf.2.2.1 _ hwS).unique hc₁ hc₂
  have hcard_eq : (sccWomen S).card = (sccMen S).card := le_antisymm hB_le_A hA_le_B
  have hright : ∀ w, Sum.inr w ∈ S → ∀ m, s.M.symm w = some m → Sum.inl m ∈ S := by
    intro w hwS m hMw
    obtain ⟨m', hm'S, hMw'⟩ := hw_to_m w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwS⟩)
    have : m' = m := Option.some.inj (hMw'.symm.trans hMw)
    subst this; exact (Finset.mem_filter.1 hm'S).2
  refine ⟨fun m hmS w hMm => ?_, hright⟩
  let g : B → A := fun w => if hw : w ∈ sccWomen S then (hw_to_m w hw).choose else m
  have hg_maps : Set.MapsTo g (sccWomen S) (sccMen S) := fun w hw => by
    have hw' : w ∈ sccWomen S := Finset.mem_coe.1 hw
    dsimp only [g]; rw [dite_eq_left hw']; exact Finset.mem_coe.2 (hw_to_m w hw').choose_spec.1
  have hg_inj : Set.InjOn g (sccWomen S) := fun w₁ hw₁ w₂ hw₂ heq => by
    have hw₁' : w₁ ∈ sccWomen S := Finset.mem_coe.1 hw₁
    have hw₂' : w₂ ∈ sccWomen S := Finset.mem_coe.1 hw₂
    dsimp only [g] at heq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at heq
    have h1 := (hw_to_m w₁ hw₁').choose_spec.2
    have h2 := (hw_to_m w₂ hw₂').choose_spec.2
    rw [heq] at h1
    exact Option.some.inj ((s.M.eq_some_iff.1 h1).symm.trans (s.M.eq_some_iff.1 h2))
  have hg_img : (sccWomen S).image g = sccMen S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun w hw => hg_maps hw)
      (by rw [Finset.card_image_of_injOn hg_inj, hcard_eq])
  have hm_img : m ∈ (sccWomen S).image g :=
    hg_img ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hmS⟩
  obtain ⟨w', hw'B, hgw'⟩ := Finset.mem_image.1 hm_img
  dsimp only [g] at hgw'; rw [dite_eq_left hw'B] at hgw'
  have hMw' : s.M.symm w' = some m := hgw' ▸ (hw_to_m w' hw'B).choose_spec.2
  have hw'_eq : w' = w := Option.some.inj ((s.M.eq_some_iff.1 hMw').symm.trans hMm)
  exact hw'_eq ▸ (Finset.mem_filter.1 hw'B).2

/-- Evaluation of `rotateMatching` on a man `m`: if `inl m ∈ S`, returns his unique partner in
`cand`; otherwise returns `M m`. -/
theorem rotateMatching_apply_mem {M : A ≃. B} {cand : Finset (A × B)} {S : Finset (A ⊕ B)}
    {hperf : IsPerfectOnSCC cand S} {h1 h2} {m : A} {w : B}
    (hm : Sum.inl m ∈ S) (hc : (m, w) ∈ cand) :
    rotateMatching M cand S hperf h1 h2 m = some w := by
  classical
  unfold rotateMatching
  rw [pequivOfInjOn_apply]
  rw [dite_eq_left hm]
  exact congrArg some ((hperf.2.1 m hm).unique (hperf.2.1 m hm).choose_spec.1 hc)

/-- Evaluation of `rotateMatching` on a man `m` outside `S`. -/
theorem rotateMatching_apply_notMem {M : A ≃. B} {cand : Finset (A × B)} {S : Finset (A ⊕ B)}
    {hperf : IsPerfectOnSCC cand S} {h1 h2} {m : A} (hm : Sum.inl m ∉ S) :
    rotateMatching M cand S hperf h1 h2 m = M m := by
  classical
  unfold rotateMatching
  rw [pequivOfInjOn_apply]
  rw [dite_eq_right hm]

/-- Evaluation of `(rotateMatching ...).symm` on a woman `w ∈ S`. -/
theorem rotateMatching_symm_apply_mem {M : A ≃. B} {cand : Finset (A × B)} {S : Finset (A ⊕ B)}
    {hperf : IsPerfectOnSCC cand S} {h1 h2} {m : A} {w : B}
    (hw : Sum.inr w ∈ S) (hc : (m, w) ∈ cand) :
    (rotateMatching M cand S hperf h1 h2).symm w = some m :=
  (rotateMatching M cand S hperf h1 h2).eq_some_iff.2
    (rotateMatching_apply_mem ((hperf.2.2.2 m w hc).2 hw) hc)

/-- Evaluation of `(rotateMatching ...).symm` on a woman `w ∉ S`. -/
theorem rotateMatching_symm_apply_notMem {M : A ≃. B} {cand : Finset (A × B)} {S : Finset (A ⊕ B)}
    {hperf : IsPerfectOnSCC cand S} {h1 h2} {w : B} (hw : Sum.inr w ∉ S) :
    (rotateMatching M cand S hperf h1 h2).symm w = M.symm w := by
  cases hMw : M.symm w with
  | some m =>
    have hm : Sum.inl m ∉ S := fun hmS => hw (h1 m hmS w (M.eq_some_iff.1 hMw))
    exact (rotateMatching M cand S hperf h1 h2).eq_some_iff.2
      ((rotateMatching_apply_notMem hm).trans (M.eq_some_iff.1 hMw))
  | none =>
    cases hRw : (rotateMatching M cand S hperf h1 h2).symm w with
    | none => rfl
    | some m =>
      have hRm := (rotateMatching M cand S hperf h1 h2).eq_some_iff.1 hRw
      by_cases hm : Sum.inl m ∈ S
      · obtain ⟨w', hw', -⟩ := hperf.2.1 m hm
        have heq : w' = w := Option.some.inj ((rotateMatching_apply_mem hm hw').symm.trans hRm)
        exact False.elim (hw (heq ▸ (hperf.2.2.2 m w' hw').1 hm))
      · rw [rotateMatching_apply_notMem hm] at hRm
        have := M.eq_some_iff.2 hRm
        rw [hMw] at this; cases this

/-- **Lemma 14 (`lem:strict`, `main.tex:265-272`)**:
rotating a sink SCC `S` on which `s.cand` is a perfect matching produces a super-stable matching
`M_new` that is a strict successor of `s.M` (`I.IsStrictSuccessor s.M M_new`). -/
theorem SeqInv.rotateMatching_isStrictSuccessor [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    {v : A ⊕ B} (hsink : IsSinkSet s.scc.edges (s.scc.sccOf v))
    (hperf : IsPerfectOnSCC s.cand (s.scc.sccOf v)) :
    let hbi := hinv.matching_bijects_sinkSCC hM_z hsink hperf
    I.IsStrictSuccessor s.M (rotateMatching s.M s.cand (s.scc.sccOf v) hperf hbi.1 hbi.2) := by
  classical
  intro hbi
  set S := s.scc.sccOf v
  set M' := rotateMatching s.M s.cand S hperf hbi.1 hbi.2
  have hM'_valid : I.IsValidMatching M' := by
    intro m w hmw
    by_cases hm : Sum.inl m ∈ S
    · obtain ⟨w', hw', -⟩ := hperf.2.1 m hm
      have heq : w' = w := Option.some.inj ((rotateMatching_apply_mem hm hw').symm.trans hmw)
      subst heq
      exact (hinv.hscc_fwd_valid m w' (hinv.hcand_sub_gd m w' hw').1).1
    · rw [rotateMatching_apply_notMem hm] at hmw
      exact hinv.hM_st.1 m w hmw
  have hM'_dom : I.Dominates s.M M' := by
    intro m
    by_cases hm : Sum.inl m ∈ S
    · obtain ⟨w', hw', -⟩ := hperf.2.1 m hm
      rw [rotateMatching_apply_mem hm hw']
      obtain ⟨-, -, ⟨wm, hMm, hlt⟩, -, -⟩ :=
        hinv.hscc_fwd_valid m w' (hinv.hcand_sub_gd m w' hw').1
      rw [hMm]
      exact le_of_lt hlt
    · rw [rotateMatching_apply_notMem hm]
      exact I.dominates_refl s.M m
  have hw_imp : ∀ w : B, I.WomanOptWeakPref w (M'.symm w) (s.M.symm w) := by
    intro w
    by_cases hw : Sum.inr w ∈ S
    · obtain ⟨m', hm', -⟩ := hperf.2.2.1 w hw
      rw [rotateMatching_symm_apply_mem hw hm']
      have hlt_ban := hinv.hcand_lt_ban m' w hm'
      cases hMw : s.M.symm w with
      | none => trivial
      | some m₀ =>
        have hle := hinv.hban_le_M w m₀ hMw
        exact le_of_lt (lt_of_lt_of_le hlt_ban hle)
    · rw [rotateMatching_symm_apply_notMem hw]
      cases s.M.symm w <;>
        simp only [womanOptWeakPref_none_right, womanOptWeakPref_some_some, le_rfl]
  have hM'_st : I.IsSuperStable M' := by
    refine ⟨hM'_valid, fun m w hblk => ?_⟩
    obtain ⟨hadj, hne, hm_pref, hw_pref⟩ := hblk
    by_cases hm : Sum.inl m ∈ S
    · obtain ⟨w_new, hw_new, -⟩ := hperf.2.1 m hm
      have hM'm : M' m = some w_new := rotateMatching_apply_mem hm hw_new
      obtain ⟨-, hm_act, ⟨w_old, hMm, hw_old_lt⟩, ⟨wz, hMz, hw_new_le⟩, -⟩ :=
        hinv.hscc_fwd_valid m w_new (hinv.hcand_sub_gd m w_new hw_new).1
      rw [hM'm] at hm_pref
      have hw_ne_new : w ≠ w_new := fun h => hne (hM'm.trans (congrArg some h.symm))
      by_cases hw_ge_old : I.ManWeakPref m w w_old
      · by_cases hw_eq_old : w = w_old
        · subst hw_eq_old
          have hwS : Sum.inr w ∈ S := hbi.1 m hm w hMm
          obtain ⟨m_w, hm_w, -⟩ := hperf.2.2.1 w hwS
          have hM'w : M'.symm w = some m_w := rotateMatching_symm_apply_mem hwS hm_w
          rw [hM'w] at hw_pref
          have hlt := hinv.hcand_lt_ban m_w w hm_w
          have hle := hinv.hban_le_M w m (s.M.eq_some_iff.2 hMm)
          have : I.womanRank w m ≤ I.womanRank w m_w := hw_pref
          omega
        · exact (not_superBlocking_of_womanOptWeakPref hinv.hM_st hw_imp hMm).1
            w hw_ge_old hw_eq_old ⟨hadj, hne, by rw [hM'm]; exact hm_pref, hw_pref⟩
      · have hw_lt_old : I.ManPref m w_old w := Nat.lt_of_not_ge hw_ge_old
        have hw_le_z : I.ManWeakPref m w wz := le_trans hm_pref hw_new_le
        have hw_ge_M : I.WomanWeakPrefOpt w m (s.M.symm w) := by
          have hi := hw_imp w
          cases hMw : s.M.symm w with
          | none => trivial
          | some m₀ =>
            rw [hMw] at hi
            cases hM'w : M'.symm w with
            | none => rw [hM'w] at hi; exact False.elim hi
            | some m₁ =>
              rw [hM'w] at hi hw_pref
              exact le_trans hw_pref hi
        have hact : I.ActiveEdge s.M M_z m w :=
          ⟨hadj, hm_act, ⟨w_old, hMm, hw_lt_old⟩, ⟨wz, hMz, hw_le_z⟩, hw_ge_M⟩
        have hnot_rem : (m, w) ∉ s.rem := fun hr =>
          Nat.not_lt_of_ge hm_pref (hinv.hcand_lt_rem m w_new w hw_new hr)
        have hgd : (Sum.inl m, Sum.inr w) ∈ s.scc.edges :=
          (hinv.hrem_or_gd m w hact).resolve_left hnot_rem
        have hwS : Sum.inr w ∈ S := hsink (Sum.inl m) hm (Sum.inr w) hgd
        have hnot_cand : (m, w) ∉ s.cand := fun hc =>
          hw_ne_new ((hperf.2.1 m hm).unique hc hw_new)
        have hge_ban : s.banRank w ≤ I.womanRank w m :=
          hinv.hgd_not_cand_ge_ban m w hgd hnot_rem hnot_cand
        obtain ⟨m_w, hm_w, -⟩ := hperf.2.2.1 w hwS
        have hM'w : M'.symm w = some m_w := rotateMatching_symm_apply_mem hwS hm_w
        rw [hM'w] at hw_pref
        have hlt_ban := hinv.hcand_lt_ban m_w w hm_w
        have : I.womanRank w m ≤ I.womanRank w m_w := hw_pref
        omega
    · have hM'm : M' m = s.M m := rotateMatching_apply_notMem hm
      rw [hM'm] at hne hm_pref
      have hnotM : ¬ I.WomanWeakPrefOpt w m (s.M.symm w) := fun hwM =>
        hinv.hM_st.2 m w ⟨hadj, hne, hm_pref, hwM⟩
      have hi := hw_imp w
      cases hMw : s.M.symm w with
      | none => exact hnotM (by rw [hMw]; trivial)
      | some m₀ =>
        rw [hMw] at hnotM hi
        cases hM'w : M'.symm w with
        | none => rw [hM'w] at hi; exact hi
        | some m₁ =>
          rw [hM'w] at hi hw_pref
          exact hnotM (le_trans hw_pref hi)
  have hstrict_dom : I.StrictDominates s.M M' := by
    refine ⟨hM'_dom, ?_⟩
    obtain ⟨m₀, hm₀⟩ := hperf.1
    obtain ⟨w₀, hw₀, -⟩ := hperf.2.1 m₀ hm₀
    obtain ⟨-, -, ⟨wm₀, hMm₀, hlt₀⟩, -, -⟩ :=
      hinv.hscc_fwd_valid m₀ w₀ (hinv.hcand_sub_gd m₀ w₀ hw₀).1
    refine ⟨m₀, ?_⟩
    rw [hMm₀, rotateMatching_apply_mem hm₀ hw₀]
    exact hlt₀
  refine ⟨hinv.hM_st, hM'_st, hstrict_dom, fun N hN ⟨hMN, m₁, hm₁_lt⟩ ⟨hNM', m₂, hm₂_lt⟩ => ?_⟩
  have hN_out : ∀ m, Sum.inl m ∉ S → N m = s.M m := by
    intro m hm
    have hM'm : M' m = s.M m := rotateMatching_apply_notMem hm
    have h1 := hMN m
    have h2 := hNM' m
    rw [hM'm] at h2
    cases hMm : s.M m with
    | none =>
      have hsame := same_matchedMen_of_isSuperStable hinv.hM_st hN
      have hnot : m ∉ matchedMen s.M := by simp [hMm]
      rw [hsame] at hnot
      exact Option.not_isSome_iff_eq_none.1 (by simpa using hnot)
    | some wm =>
      cases hNm : N m with
      | none => rw [hMm, hNm] at h2; exact False.elim h2
      | some wn =>
        rw [hMm, hNm] at h1 h2
        exact congrArg some
          (eq_of_manIndiff_isSuperStable hN hinv.hM_st hNm hMm (le_antisymm h2 h1))
  have hN_in_or : ∀ m, Sum.inl m ∈ S → N m = s.M m ∨ N m = M' m := by
    intro m hm
    by_cases heq : N m = s.M m
    · exact Or.inl heq
    · right
      obtain ⟨w_new, hw_new, -⟩ := hperf.2.1 m hm
      have hM'm : M' m = some w_new := rotateMatching_apply_mem hm hw_new
      cases hNm : N m with
      | none =>
        have h2 := hNM' m; rw [hNm, hM'm] at h2; exact False.elim h2
      | some wN =>
        have hMne : s.M m ≠ some wN := fun h => heq (hNm.trans h.symm)
        have hle : I.manRank m wN ≤ I.manRank m w_new := by
          have h2 := hNM' m; rwa [hNm, hM'm] at h2
        rcases hinv.hno_del_stable N hN hMN m wN hNm hMne with hr | hc
        · exact False.elim (Nat.not_lt_of_ge hle (hinv.hcand_lt_rem m w_new wN hw_new hr))
        · have heq_w : wN = w_new := (hperf.2.1 m hm).unique hc hw_new
          rw [hM'm, heq_w]
  by_cases hex_eq : ∃ m₀, Sum.inl m₀ ∈ S ∧ N m₀ = s.M m₀
  · obtain ⟨m₀, hm₀, hNm₀⟩ := hex_eq
    have hN_eq_M : N = s.M := by
      refine PEquiv.ext fun m => ?_
      by_cases hm : Sum.inl m ∈ S
      · have hreach : DiReach s.scc.edges (Sum.inl m) (Sum.inl m₀) :=
          ((IncSCCState.ord_eq_iff_diSCC hinv.hscc_inv _ _).1
            ((IncSCCState.mem_sccOf.1 hm).trans (IncSCCState.mem_sccOf.1 hm₀).symm)).1
        exact samePartner_of_diReach_G_d hN
          (fun w a h => (hinv.hscc_back w a).1 h |>.1) hinv.hscc_no_mm hinv.hscc_no_ww
          hinv.hscc_fwd_valid hinv.hgd_le_rem hinv.hgd_le_cand
          (hinv.hno_del_stable N hN hMN)
          (same_matchedMen_of_isSuperStable hinv.hM_st hN) hreach hNm₀
      · exact hN_out m hm
    rw [hN_eq_M] at hm₁_lt
    cases h : s.M m₁ with
    | none => rw [h] at hm₁_lt; exact hm₁_lt
    | some w => rw [h] at hm₁_lt; exact Nat.lt_irrefl _ hm₁_lt
  · push Not at hex_eq
    have hN_eq_M' : N = M' := by
      refine PEquiv.ext fun m => ?_
      by_cases hm : Sum.inl m ∈ S
      · exact (hN_in_or m hm).resolve_left (hex_eq m hm)
      · exact (hN_out m hm).trans (rotateMatching_apply_notMem hm).symm
    rw [hN_eq_M'] at hm₂_lt
    cases h : M' m₂ with
    | none => rw [h] at hm₂_lt; exact hm₂_lt
    | some w => rw [h] at hm₂_lt; exact Nat.lt_irrefl _ hm₂_lt

/-- **Lemma 15 (`lem:necc`, part 1, `main.tex:274-281`)**:
whenever `s.M ≠ M_z`, there exists an active man `m₀` (`s.M m₀ ≠ M_z m₀`) and a sink SCC
`S = s.scc.sccOf v` of `G_d` reachable from `inl m₀` whose every vertex is active (and containing
at least one active man). -/
theorem SeqInv.exists_active_sink_scc_of_ne_womanOpt [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s) (hM_z : I.IsWomanOptimal M_z)
    (hne : s.M ≠ M_z) :
    ∃ v : A ⊕ B, IsSinkSet s.scc.edges (s.scc.sccOf v) ∧
      (∃ m : A, Sum.inl m ∈ s.scc.sccOf v ∧ s.M m ≠ M_z m) ∧
      (∀ m : A, Sum.inl m ∈ s.scc.sccOf v → s.M m ≠ M_z m) ∧
      (∀ w : B, Sum.inr w ∈ s.scc.sccOf v → ∃ mw, s.M.symm w = some mw ∧ s.M mw ≠ M_z mw) := by
  have hex_m : ∃ m₀ : A, s.M m₀ ≠ M_z m₀ := by
    by_contra hall
    push Not at hall
    exact hne (PEquiv.ext hall)
  obtain ⟨m₀, hm₀⟩ := hex_m
  have hact_prop : ∀ x y : A ⊕ B, DiReach s.scc.edges x y →
      (match x with
       | Sum.inl m => s.M m ≠ M_z m
       | Sum.inr w => ∃ mw, s.M.symm w = some mw ∧ s.M mw ≠ M_z mw) →
      (match y with
       | Sum.inl m => s.M m ≠ M_z m
       | Sum.inr w => ∃ mw, s.M.symm w = some mw ∧ s.M mw ≠ M_z mw) := by
    intro x y hreach hx
    induction hreach with
    | refl => exact hx
    | @tail u z _ huz _ =>
      cases u with
      | inl m =>
        cases z with
        | inl m' => exact False.elim (hinv.hscc_no_mm m m' huz)
        | inr w =>
          obtain ⟨mw, hMw, hmw_act, -⟩ :=
            active_woman_of_activeEdge hinv.hM_st hM_z (hinv.hscc_fwd_valid m w huz)
          exact ⟨mw, hMw, hmw_act⟩
      | inr w =>
        cases z with
        | inr w' => exact False.elim (hinv.hscc_no_ww w w' huz)
        | inl m => exact ((hinv.hscc_back w m).1 huz).2
  obtain ⟨v, hreach, hsink⟩ := IncSCCState.exists_reachable_sink_scc hinv.hscc_inv (Sum.inl m₀)
  have hv_act := hact_prop _ _ hreach hm₀
  have hall_m : ∀ m, Sum.inl m ∈ s.scc.sccOf v → s.M m ≠ M_z m := fun m hm =>
    hact_prop _ _ (hreach.trans ((IncSCCState.mem_sccOf_iff_diSCC hinv.hscc_inv _ _).1 hm).2) hm₀
  have hall_w : ∀ w, Sum.inr w ∈ s.scc.sccOf v → ∃ mw, s.M.symm w = some mw ∧ s.M mw ≠ M_z mw :=
    fun w hw =>
      hact_prop _ _ (hreach.trans ((IncSCCState.mem_sccOf_iff_diSCC hinv.hscc_inv _ _).1 hw).2) hm₀
  have hex_in_S : ∃ m : A, Sum.inl m ∈ s.scc.sccOf v ∧ s.M m ≠ M_z m := by
    cases hv : v with
    | inl m =>
      subst hv
      exact ⟨m, IncSCCState.mem_sccOf.2 rfl, hall_m m (IncSCCState.mem_sccOf.2 rfl)⟩
    | inr w =>
      subst hv
      obtain ⟨mw, hMw, hmw_act⟩ := hv_act
      have hback : (Sum.inr w, Sum.inl mw) ∈ s.scc.edges :=
        (hinv.hscc_back w mw).2 ⟨s.M.eq_some_iff.1 hMw, hmw_act⟩
      have hmwS : Sum.inl mw ∈ s.scc.sccOf (Sum.inr w) :=
        hsink (Sum.inr w) (IncSCCState.mem_sccOf.2 rfl) (Sum.inl mw) hback
      exact ⟨mw, hmwS, hmw_act⟩
  exact ⟨v, hsink, hex_in_S, hall_m, hall_w⟩

/-- **Lemma 15 (`lem:necc`, part 2, `main.tex:274-281`)**:
on any active sink SCC `S`, if every man `m ∈ S` has `deg_{cand}(m) ≥ 1` and every woman `w ∈ S`
has `deg_{cand}(w) ≤ 1`, then `s.cand` is a perfect matching on `S` (`IsPerfectOnSCC s.cand S`). -/
theorem SeqInv.isPerfectOnSCC_of_sink_ready [Fintype A] [Fintype B]
    {I : SMTIInstance A B} {M₀ M_z : A ≃. B}
    {s : SeqState A B} (hinv : SeqInv I M₀ M_z s)
    {v : A ⊕ B} (hsink : IsSinkSet s.scc.edges (s.scc.sccOf v))
    (hex_m : ∃ m : A, Sum.inl m ∈ s.scc.sccOf v)
    (hall_w : ∀ w : B, Sum.inr w ∈ s.scc.sccOf v → ∃ mw, s.M.symm w = some mw ∧ s.M mw ≠ M_z mw)
    (hdeg_m : ∀ m : A, Sum.inl m ∈ s.scc.sccOf v → ∃ w : B, (m, w) ∈ s.cand)
    (hdeg_w : ∀ w : B, Sum.inr w ∈ s.scc.sccOf v →
      ∀ m₁ m₂ : A, (m₁, w) ∈ s.cand → (m₂, w) ∈ s.cand → m₁ = m₂) :
    IsPerfectOnSCC s.cand (s.scc.sccOf v) := by
  classical
  set S := s.scc.sccOf v
  have hcand_iff : ∀ m w, (m, w) ∈ s.cand → (Sum.inl m ∈ S ↔ Sum.inr w ∈ S) := by
    intro m w hc
    simp only [S, IncSCCState.mem_sccOf, hinv.hcand_same_scc m w hc]
  have hB_le_A : (sccWomen S).card ≤ (sccMen S).card := by
    refine Finset.card_le_card_of_injOn (fun w => if hw : Sum.inr w ∈ S then
        (hall_w w hw).choose else hex_m.choose) ?_ ?_
    · intro w hw
      have hwS : Sum.inr w ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      dsimp only; rw [dite_eq_left hwS]
      obtain ⟨hMw, hact⟩ := (hall_w w hwS).choose_spec
      have hback := (hinv.hscc_back w _).2 ⟨s.M.eq_some_iff.1 hMw, hact⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsink _ hwS _ hback⟩)
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁S : Sum.inr w₁ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hw₁)).2
      have hw₂S : Sum.inr w₂ ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hw₂)).2
      dsimp only at heq; rw [dite_eq_left hw₁S, dite_eq_left hw₂S] at heq
      have h1 := (hall_w w₁ hw₁S).choose_spec.1
      have h2 := (hall_w w₂ hw₂S).choose_spec.1
      rw [heq] at h1
      exact Option.some.inj ((s.M.eq_some_iff.1 h1).symm.trans (s.M.eq_some_iff.1 h2))
  let E_S := s.cand.filter fun e => Sum.inl e.1 ∈ S
  have hcard_E_ge : (sccMen S).card ≤ E_S.card := by
    have hsum : ∑ m ∈ sccMen S, (s.cand.filter fun e => e.1 = m).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨m, w⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, sccMen, E_S, Finset.mem_univ, true_and]
        exact ⟨fun ⟨m', hm'S, hc, hm'⟩ => ⟨hc, hm' ▸ hm'S⟩, fun ⟨hc, hmS⟩ => ⟨m, hmS, hc, rfl⟩⟩
      · intro m₁ _ m₂ _ hne
        exact Finset.disjoint_left.2 fun e h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← hsum]
    calc (sccMen S).card = ∑ _m ∈ sccMen S, 1 := by simp
      _ ≤ ∑ m ∈ sccMen S, (s.cand.filter fun e => e.1 = m).card :=
        Finset.sum_le_sum fun m hm => by
          obtain ⟨w, hw⟩ := hdeg_m m (Finset.mem_filter.1 hm).2
          exact Finset.card_pos.2 ⟨(m, w), Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  have hcard_E_le : E_S.card ≤ (sccWomen S).card := by
    have hsum : ∑ w ∈ sccWomen S, (s.cand.filter fun e => e.2 = w).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨m, w⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, sccWomen, E_S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w', hw'S, hc, hw'⟩; exact ⟨hc, (hcand_iff m w hc).2 (hw' ▸ hw'S)⟩
        · rintro ⟨hc, hmS⟩; exact ⟨w, (hcand_iff m w hc).1 hmS, hc, rfl⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.2 fun e h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← hsum]
    calc ∑ w ∈ sccWomen S, (s.cand.filter fun e => e.2 = w).card
        ≤ ∑ _w ∈ sccWomen S, 1 := Finset.sum_le_sum fun w hw => by
          refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
          obtain ⟨hc1, h21⟩ := Finset.mem_filter.1 he₁
          obtain ⟨hc2, h22⟩ := Finset.mem_filter.1 he₂
          have hm_eq := hdeg_w w (Finset.mem_filter.1 hw).2 e₁.1 e₂.1 (h21 ▸ hc1) (h22 ▸ hc2)
          exact Prod.ext hm_eq (h21.trans h22.symm)
      _ = (sccWomen S).card := by simp
  have hsum_m_eq : ∑ m ∈ sccMen S, (s.cand.filter fun e => e.1 = m).card = (sccMen S).card := by
    have hsum : ∑ m ∈ sccMen S, (s.cand.filter fun e => e.1 = m).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨m, w⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, sccMen, E_S, Finset.mem_univ, true_and]
        exact ⟨fun ⟨m', hm'S, hc, hm'⟩ => ⟨hc, hm' ▸ hm'S⟩, fun ⟨hc, hmS⟩ => ⟨m, hmS, hc, rfl⟩⟩
      · intro m₁ _ m₂ _ hne
        exact Finset.disjoint_left.2 fun e h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    omega
  have hsum_w_eq : ∑ w ∈ sccWomen S, (s.cand.filter fun e => e.2 = w).card = (sccWomen S).card := by
    have hsum : ∑ w ∈ sccWomen S, (s.cand.filter fun e => e.2 = w).card = E_S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨m, w⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, sccWomen, E_S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w', hw'S, hc, hw'⟩; exact ⟨hc, (hcand_iff m w hc).2 (hw' ▸ hw'S)⟩
        · rintro ⟨hc, hmS⟩; exact ⟨w, (hcand_iff m w hc).1 hmS, hc, rfl⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.2 fun e h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    omega
  refine ⟨hex_m, fun m hm => ?_, fun w hw => ?_, hcand_iff⟩
  · have hdeg1 : (s.cand.filter fun e => e.1 = m).card = 1 := by
      by_contra hne1
      obtain ⟨w, hw⟩ := hdeg_m m hm
      have hge1 : 1 ≤ (s.cand.filter fun e => e.1 = m).card :=
        Finset.card_pos.2 ⟨(m, w), Finset.mem_filter.2 ⟨hw, rfl⟩⟩
      have hge2 : 2 ≤ (s.cand.filter fun e => e.1 = m).card := by omega
      have hlt : ∑ _x ∈ sccMen S, 1 < ∑ x ∈ sccMen S, (s.cand.filter fun e => e.1 = x).card := by
        refine Finset.sum_lt_sum (fun x hx => ?_)
          ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, by omega⟩
        obtain ⟨wx, hwx⟩ := hdeg_m x (Finset.mem_filter.1 hx).2
        exact Finset.card_pos.2 ⟨(x, wx), Finset.mem_filter.2 ⟨hwx, rfl⟩⟩
      simp at hlt; omega
    obtain ⟨⟨m', w⟩, hmw_eq⟩ := Finset.card_eq_one.1 hdeg1
    have hmem : (m', w) ∈ s.cand.filter fun e => e.1 = m := hmw_eq ▸ Finset.mem_singleton_self _
    obtain ⟨hc, hm'⟩ := Finset.mem_filter.1 hmem
    subst hm'
    exact ⟨w, hc, fun w' hw' => by
      have : (m', w') ∈ ({(m', w)} : Finset (A × B)) :=
        hmw_eq ▸ Finset.mem_filter.2 ⟨hw', rfl⟩
      exact (Prod.mk.inj (Finset.mem_singleton.1 this)).2⟩
  · have hdeg1 : (s.cand.filter fun e => e.2 = w).card = 1 := by
      by_contra hne1
      have hle1 : (s.cand.filter fun e => e.2 = w).card ≤ 1 := by
        refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
        obtain ⟨hc1, h21⟩ := Finset.mem_filter.1 he₁
        obtain ⟨hc2, h22⟩ := Finset.mem_filter.1 he₂
        exact Prod.ext (hdeg_w w hw e₁.1 e₂.1 (h21 ▸ hc1) (h22 ▸ hc2)) (h21.trans h22.symm)
      have hlt : ∑ x ∈ sccWomen S, (s.cand.filter fun e => e.2 = x).card <
          ∑ _x ∈ sccWomen S, 1 := by
        refine Finset.sum_lt_sum (fun x hx => ?_)
          ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, by omega⟩
        refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
        obtain ⟨hc1, h21⟩ := Finset.mem_filter.1 he₁
        obtain ⟨hc2, h22⟩ := Finset.mem_filter.1 he₂
        exact Prod.ext (hdeg_w x (Finset.mem_filter.1 hx).2 e₁.1 e₂.1 (h21 ▸ hc1) (h22 ▸ hc2))
          (h21.trans h22.symm)
      simp at hlt; omega
    obtain ⟨⟨m, w'⟩, hmw_eq⟩ := Finset.card_eq_one.1 hdeg1
    have hmem : (m, w') ∈ s.cand.filter fun e => e.2 = w := hmw_eq ▸ Finset.mem_singleton_self _
    obtain ⟨hc, hw'⟩ := Finset.mem_filter.1 hmem
    subst hw'
    exact ⟨m, hc, fun m' hm' => by
      have : (m', w') ∈ ({(m, w')} : Finset (A × B)) :=
        hmw_eq ▸ Finset.mem_filter.2 ⟨hm', rfl⟩
      exact (Prod.mk.inj (Finset.mem_singleton.1 this)).1⟩

end SMTIInstance

end CoreLemmas

end Papers.arxiv_2105_09602
