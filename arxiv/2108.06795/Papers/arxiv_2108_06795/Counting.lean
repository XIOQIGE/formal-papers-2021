module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Fragments

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Levi Six-Cycles and Fragment Counting Formulae in Symmetric Configurations $v_3$

Formalization in Lean with standard axioms of the Levi graph six-cycle correspondence, edge-cycle
double counting, the five three-block fragment counting formulae, the upper bound $T(v) \leq 4v$
with attainment for $v \geq 7$, and exact counts for the Fano plane $7_3$ from Section 1 of Erskine,
Griggs, and Širáň, *"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.IsLeviSixCycleEdges`, `Papers.arxiv_2108_06795.LeviSixCycle`,
  `Papers.arxiv_2108_06795.leviSixCycleSet`,
  `Papers.arxiv_2108_06795.triangleEquivLeviSixCycle`,
  `Papers.arxiv_2108_06795.leviSixCycleFinset`,
  `Papers.arxiv_2108_06795.mem_leviSixCycleFinset`,
  `Papers.arxiv_2108_06795.edgeSixCycleCount`,
  `Papers.arxiv_2108_06795.edgeSixCycleCount_def`,
  `Papers.arxiv_2108_06795.edgeSixCycleCount_eq_card_filter`,
  `Papers.arxiv_2108_06795.edgeSixCycleCount_eq_zero_of_not_adj`,
  `Papers.arxiv_2108_06795.sum_edgeSixCycleCount_eq`,
  `Papers.arxiv_2108_06795.card_edgeFinset_leviGraph`:
  bijection between configuration triangles (`IsFragB5 P L`) and unordered `6`-cycles in
  `Configuration.leviGraph P L`, together with edge-cycle double counting.
- `Papers.arxiv_2108_06795.fragCountB3_eq`,
  `Papers.arxiv_2108_06795.fragCountB4_add_three_mul_triangleCount`,
  `Papers.arxiv_2108_06795.fragCountB4_eq`,
  `Papers.arxiv_2108_06795.fragCountB2_add`,
  `Papers.arxiv_2108_06795.fragCountB2_eq_int`,
  `Papers.arxiv_2108_06795.fragCountB1_add`,
  `Papers.arxiv_2108_06795.fragCountB1_eq_int`:
  all five three-block fragment counting formulae `b₁, b₂, b₃, b₄, b₅` in terms of `v` and `t`.
- `Papers.arxiv_2108_06795.triangleCount_le_four_mul`,
  `Papers.arxiv_2108_06795.maxTriangleCount`,
  `Papers.arxiv_2108_06795.triangleCount_le_maxTriangleCount`,
  `Papers.arxiv_2108_06795.maxTriangleCount_le_four_mul`,
  `Papers.arxiv_2108_06795.maxTriangleCount_attained`,
  `Papers.arxiv_2108_06795.fanoCyclic_counts`:
  upper bound `T(v) ≤ 4v`, attainment of `T(v)` for all `v ≥ 7` via cyclic configurations, and
  exact fragment and triangle counts for the Fano plane `(ZMod 7, FanoCyclicLine)`.

## Source correspondence

- `Fragments.tex`:
  - Section ``: equality of triangles and `6`-cycles in the Levi graph, the
    table of formulae for $b_1, b_2, b_3, b_4, b_5$, the bound $0 \leq t \leq 4v$, and the unique
    $7_3$ Fano plane attaining $t = 28$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section LeviSixCycles

/-- A finset `E` of edges in `Configuration.leviGraph P L` is the edge set of a `6`-cycle if
there exists a closed cycle walk `w` of length `6` whose edge set is `E`. -/
@[expose] def IsLeviSixCycleEdges (P L : Type*) [Membership P L]
    (E : Finset (Sym2 (P ⊕ L))) : Prop :=
  ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
    w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges

/-- Definitional unfolding of `IsLeviSixCycleEdges`. -/
lemma isLeviSixCycleEdges_def (P L : Type*) [Membership P L]
    (E : Finset (Sym2 (P ⊕ L))) :
    IsLeviSixCycleEdges P L E =
      ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
        w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges := rfl

/-- Explicit characterization of `IsLeviSixCycleEdges`. -/
@[simp, grind =] lemma isLeviSixCycleEdges_iff (P L : Type*) [Membership P L]
    {E : Finset (Sym2 (P ⊕ L))} :
    IsLeviSixCycleEdges P L E ↔
      ∃ (u : P ⊕ L) (w : (Configuration.leviGraph P L).Walk u u),
        w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 (P ⊕ L), e ∈ E ↔ e ∈ w.edges := Iff.rfl

/-- Unordered `6`-cycles in `Configuration.leviGraph P L`, represented by their `6`-element edge
finsets. -/
abbrev LeviSixCycle (P L : Type*) [Membership P L] : Type _ :=
  {E : Finset (Sym2 (P ⊕ L)) // IsLeviSixCycleEdges P L E}

@[ext] lemma LeviSixCycle.ext {P L : Type*} [Membership P L]
    {C₁ C₂ : LeviSixCycle P L} (h : C₁.1 = C₂.1) : C₁ = C₂ :=
  Subtype.ext h

/-- Set of edge finsets of `6`-cycles in `Configuration.leviGraph P L`. -/
@[expose] def leviSixCycleSet (P L : Type*) [Membership P L] : Set (Finset (Sym2 (P ⊕ L))) :=
  {E | IsLeviSixCycleEdges P L E}

private def sixCycleEdges {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L) : Finset (Sym2 (P ⊕ L)) :=
  {s(Sum.inl p₁, Sum.inr l₁), s(Sum.inr l₁, Sum.inl p₂), s(Sum.inl p₂, Sum.inr l₂),
   s(Sum.inr l₂, Sum.inl p₃), s(Sum.inl p₃, Sum.inr l₃), s(Sum.inr l₃, Sum.inl p₁)}

private lemma sym2_inl_inr_ne {P L : Type*} {p₁ p₂ : P} {l₁ l₂ : L}
    (h : p₁ ≠ p₂ ∨ l₁ ≠ l₂) : s(Sum.inl p₁, Sum.inr l₁) ≠ s(Sum.inl p₂, Sum.inr l₂) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rcases h with hp | hl
    · exact hp (Sum.inl.inj h1)
    · exact hl (Sum.inr.inj h2)
  · exact Sum.inl_ne_inr h1

private lemma sixCycleEdges_isLeviSixCycleEdges {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] {p₁ p₂ p₃ : P} {l₁ l₂ l₃ : L}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂)
    (h₃₂ : p₃ ∈ l₂) (h₃₃ : p₃ ∈ l₃) (h₁₃ : p₁ ∈ l₃) :
    IsLeviSixCycleEdges P L (sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃) := by
  let G := Configuration.leviGraph P L
  let w : G.Walk (Sum.inl p₁) (Sum.inl p₁) :=
    .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
      (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₁)
        (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₂₂)
          (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₃₂)
            (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₃₃)
              (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₁₃) .nil)))))
  have hsup : w.support.tail.Nodup := by
    change ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁] :
      List (P ⊕ L)).Nodup
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, or_false, false_or, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hl₁₂, hl₁₃⟩, ⟨hp₂₃, hp₁₂.symm⟩, hl₂₃, hp₁₃.symm⟩
  have htrail : w.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    have hed : w.edges = [s(Sum.inl p₁, Sum.inr l₁), s(Sum.inl p₂, Sum.inr l₁),
        s(Sum.inl p₂, Sum.inr l₂), s(Sum.inl p₃, Sum.inr l₂),
        s(Sum.inl p₃, Sum.inr l₃), s(Sum.inl p₁, Sum.inr l₃)] := by
      simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      rw [Sym2.eq_swap (a := Sum.inr l₁) (b := Sum.inl p₂),
        Sym2.eq_swap (a := Sum.inr l₂) (b := Sum.inl p₃),
        Sym2.eq_swap (a := Sum.inr l₃) (b := Sum.inl p₁)]
    rw [hed]
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨sym2_inl_inr_ne (Or.inl hp₁₂), sym2_inl_inr_ne (Or.inl hp₁₂),
        sym2_inl_inr_ne (Or.inl hp₁₃), sym2_inl_inr_ne (Or.inl hp₁₃),
        sym2_inl_inr_ne (Or.inr hl₁₃)⟩,
      ⟨sym2_inl_inr_ne (Or.inr hl₁₂), sym2_inl_inr_ne (Or.inl hp₂₃),
        sym2_inl_inr_ne (Or.inl hp₂₃), sym2_inl_inr_ne (Or.inl hp₁₂.symm)⟩,
      ⟨sym2_inl_inr_ne (Or.inl hp₂₃), sym2_inl_inr_ne (Or.inl hp₂₃),
        sym2_inl_inr_ne (Or.inr hl₂₃)⟩,
      ⟨sym2_inl_inr_ne (Or.inr hl₂₃), sym2_inl_inr_ne (Or.inl hp₁₃.symm)⟩,
      sym2_inl_inr_ne (Or.inl hp₁₃.symm)⟩
  refine ⟨Sum.inl p₁, w, ⟨⟨htrail, by simp [w]⟩, hsup⟩, rfl, fun e ↦ ?_⟩
  simp only [w, sixCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma levi_adj_inl_eq {P L : Type*} [Membership P L] {p : P} {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (Sum.inl p) v) : ∃ l : L, v = Sum.inr l := by
  rcases v with _ | l
  · exact False.elim h
  · exact ⟨l, rfl⟩

private lemma levi_adj_inr_eq {P L : Type*} [Membership P L] {l : L} {v : P ⊕ L}
    (h : (Configuration.leviGraph P L).Adj (Sum.inr l) v) : ∃ p : P, v = Sum.inl p := by
  rcases v with p | _
  · exact ⟨p, rfl⟩
  · exact False.elim h

private lemma exists_triangle_of_leviSixCycleWalk {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L]
    {u : P ⊕ L} {w : (Configuration.leviGraph P L).Walk u u}
    (hw : w.IsCycle) (hlen : w.length = 6) :
    ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₁ ∈ l₃ ∧
      ∀ e : Sym2 (P ⊕ L), e ∈ w.edges ↔ e ∈ sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ := by
  have hsup := hw.support_nodup
  rcases u with p₁ | l₁
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    obtain ⟨l₁, rfl⟩ := levi_adj_inl_eq h₁
    obtain ⟨p₂, rfl⟩ := levi_adj_inr_eq h₂
    obtain ⟨l₂, rfl⟩ := levi_adj_inl_eq h₃
    obtain ⟨p₃, rfl⟩ := levi_adj_inr_eq h₄
    obtain ⟨l₃, rfl⟩ := levi_adj_inl_eq h₅
    have hnd : ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁] :
        List (P ⊕ L)).Nodup := hsup
    rw [List.nodup_cons] at hnd; obtain ⟨hl1, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp3, _⟩ := hnd
    refine ⟨p₁, p₂, p₃, l₁, l₂, l₃,
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]), fun h ↦ hp2 (by simp [h]),
      fun h ↦ hl1 (by simp [h]), fun h ↦ hl1 (by simp [h]), fun h ↦ hl2 (by simp [h]),
      h₁, h₂, h₃, h₄, h₅, h₆, fun e ↦ ?_⟩
    simp only [sixCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    obtain ⟨p₂, rfl⟩ := levi_adj_inr_eq h₁
    obtain ⟨l₂, rfl⟩ := levi_adj_inl_eq h₂
    obtain ⟨p₃, rfl⟩ := levi_adj_inr_eq h₃
    obtain ⟨l₃, rfl⟩ := levi_adj_inl_eq h₄
    obtain ⟨p₁, rfl⟩ := levi_adj_inr_eq h₅
    have hnd : ([Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁, Sum.inr l₁] :
        List (P ⊕ L)).Nodup := hsup
    rw [List.nodup_cons] at hnd; obtain ⟨hp2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl2, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hp3, hnd⟩ := hnd
    rw [List.nodup_cons] at hnd; obtain ⟨hl3, _⟩ := hnd
    refine ⟨p₁, p₂, p₃, l₁, l₂, l₃,
      fun h ↦ hp2 (by simp [h]), fun h ↦ hp3 (by simp [h]), fun h ↦ hp2 (by simp [h]),
      fun h ↦ hl2 (by simp [h]), fun h ↦ hl3 (by simp [h]), fun h ↦ hl2 (by simp [h]),
      h₆, h₁, h₂, h₃, h₄, h₅, fun e ↦ ?_⟩
    simp only [sixCycleEdges, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
    tauto

private lemma mem_sixCycleEdges_of_triangle {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {q₁ q₂ q₃ : P} {m₁ m₂ m₃ : L}
    (hm₁₂ : m₁ ≠ m₂) (hm₁₃ : m₁ ≠ m₃) (hm₂₃ : m₂ ≠ m₃)
    (k₁₁ : q₁ ∈ m₁) (k₂₁ : q₂ ∈ m₁) (k₂₂ : q₂ ∈ m₂)
    (k₃₂ : q₃ ∈ m₂) (k₃₃ : q₃ ∈ m₃) (k₁₃ : q₁ ∈ m₃)
    {p : P} {l l' : L}
    (hl : l ∈ ({m₁, m₂, m₃} : Finset L)) (hl' : l' ∈ ({m₁, m₂, m₃} : Finset L))
    (hne : l ≠ l') (hpl : p ∈ l) (hpl' : p ∈ l') :
    s(Sum.inl p, Sum.inr l) ∈ sixCycleEdges q₁ q₂ q₃ m₁ m₂ m₃ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hl'
  rcases hl with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl
  · exact absurd rfl hne
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₂ hpl k₂₁ hpl' k₂₂
    simp [sixCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₃ hpl k₁₁ hpl' k₁₃
    simp [sixCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₂ hpl' k₂₁ hpl k₂₂
    simp [sixCycleEdges]
  · exact absurd rfl hne
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₂₃ hpl k₃₂ hpl' k₃₃
    simp [sixCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₁₃ hpl' k₁₁ hpl k₁₃
    simp [sixCycleEdges]
  · obtain rfl := Configuration.PartialLinear.eq_of_ne_line hm₂₃ hpl' k₃₂ hpl k₃₃
    simp [sixCycleEdges]
  · exact absurd rfl hne

private lemma sixCycleEdges_sub_of_eq {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {p₁ p₂ p₃ q₁ q₂ q₃ : P} {l₁ l₂ l₃ m₁ m₂ m₃ : L}
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂)
    (h₃₂ : p₃ ∈ l₂) (h₃₃ : p₃ ∈ l₃) (h₁₃ : p₁ ∈ l₃)
    (hm₁₂ : m₁ ≠ m₂) (hm₁₃ : m₁ ≠ m₃) (hm₂₃ : m₂ ≠ m₃)
    (k₁₁ : q₁ ∈ m₁) (k₂₁ : q₂ ∈ m₁) (k₂₂ : q₂ ∈ m₂)
    (k₃₂ : q₃ ∈ m₂) (k₃₃ : q₃ ∈ m₃) (k₁₃ : q₁ ∈ m₃)
    (hset : ({l₁, l₂, l₃} : Finset L) = {m₁, m₂, m₃}) :
    sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ ⊆ sixCycleEdges q₁ q₂ q₃ m₁ m₂ m₃ := by
  have hl1 : l₁ ∈ ({m₁, m₂, m₃} : Finset L) := hset ▸ Finset.mem_insert_self _ _
  have hl2 : l₂ ∈ ({m₁, m₂, m₃} : Finset L) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hl3 : l₃ ∈ ({m₁, m₂, m₃} : Finset L) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [sixCycleEdges, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl1 hl3 hl₁₃ h₁₁ h₁₃, ?_,
    mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl2 hl1 hl₁₂.symm h₂₂ h₂₁, ?_,
    mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl3 hl2 hl₂₃.symm h₃₃ h₃₂, ?_⟩
  · rw [Sym2.eq_swap (a := Sum.inr l₁) (b := Sum.inl p₂)]
    exact mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl1 hl2 hl₁₂ h₂₁ h₂₂
  · rw [Sym2.eq_swap (a := Sum.inr l₂) (b := Sum.inl p₃)]
    exact mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl2 hl3 hl₂₃ h₃₂ h₃₃
  · rw [Sym2.eq_swap (a := Sum.inr l₃) (b := Sum.inl p₁)]
    exact mem_sixCycleEdges_of_triangle hm₁₂ hm₁₃ hm₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃
      hl3 hl1 hl₁₃.symm h₁₃ h₁₁

private def leviEdgeLines {P L : Type*} (e : Sym2 (P ⊕ L)) : Finset L :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl _, Sum.inr l => {l}
    | Sum.inr l, Sum.inl _ => {l}
    | _, _ => ∅,
    fun x y ↦ by cases x <;> cases y <;> rfl⟩ e

private lemma biUnion_leviEdgeLines_sixCycleEdges {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L) :
    (sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃).biUnion leviEdgeLines = {l₁, l₂, l₃} := by
  ext l
  simp only [sixCycleEdges, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, hl⟩
    rcases he with h | h | h | h | h | h <;> rw [h] at hl <;>
      simp [leviEdgeLines] at hl <;> simp [hl]
  · rintro (hl | hl | hl) <;> subst hl
    · exact ⟨s(Sum.inl p₁, Sum.inr l), Or.inl rfl, by simp [leviEdgeLines]⟩
    · exact ⟨s(Sum.inl p₂, Sum.inr l), Or.inr (Or.inr (Or.inl rfl)), by simp [leviEdgeLines]⟩
    · exact ⟨s(Sum.inl p₃, Sum.inr l), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        by simp [leviEdgeLines]⟩

private noncomputable def triangleSixCycleEdges {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    (S : Finset L) (hS : IsFragB5 P L S) : Finset (Sym2 (P ⊕ L)) :=
  let htri := isFragB5_iff_exists_triangle.mp hS
  let p₁ := htri.choose
  let p₂ := htri.choose_spec.choose
  let p₃ := htri.choose_spec.choose_spec.choose
  let l₁ := htri.choose_spec.choose_spec.choose_spec.choose
  let l₂ := htri.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let l₃ := htri.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃

private lemma triangleSixCycleEdges_isCycle {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    (S : Finset L) (hS : IsFragB5 P L S) :
    IsLeviSixCycleEdges P L (triangleSixCycleEdges S hS) := by
  dsimp only [triangleSixCycleEdges]
  have hs := (isFragB5_iff_exists_triangle.mp
    hS).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact sixCycleEdges_isLeviSixCycleEdges hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1

private lemma triangleSixCycleEdges_biUnion {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    (S : Finset L) (hS : IsFragB5 P L S) :
    (triangleSixCycleEdges S hS).biUnion leviEdgeLines = S := by
  have hs := (isFragB5_iff_exists_triangle.mp
    hS).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  dsimp only [triangleSixCycleEdges]
  rw [biUnion_leviEdgeLines_sixCycleEdges, ← hs.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma triangleSixCycleEdges_eq_of_witness {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] [Configuration.PartialLinear P L]
    {S : Finset L} (hS : IsFragB5 P L S)
    {p₁ p₂ p₃ : P} {l₁ l₂ l₃ : L}
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₂₂ : p₂ ∈ l₂)
    (h₃₂ : p₃ ∈ l₂) (h₃₃ : p₃ ∈ l₃) (h₁₃ : p₁ ∈ l₃)
    (hSeq : S = {l₁, l₂, l₃}) :
    triangleSixCycleEdges S hS = sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ := by
  dsimp only [triangleSixCycleEdges]
  have hs := (isFragB5_iff_exists_triangle.mp
    hS).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hset : S = {_, _, _} := hs.2.2.2.2.2.2.2.2.2.2.2.2
  have hml : ({_, _, _} : Finset L) = {l₁, l₂, l₃} := hset.symm.trans hSeq
  exact Finset.Subset.antisymm
    (sixCycleEdges_sub_of_eq hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
      hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
      hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃ hml)
    (sixCycleEdges_sub_of_eq hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
      hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
      hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
      hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1 hml.symm)

/-- Bijection between `3`-element triangle line sets (`IsFragB5 P L`) and unordered `6`-cycles in
`Configuration.leviGraph P L`. -/
noncomputable def triangleEquivLeviSixCycle (P L : Type*) [Membership P L]
    [Configuration.PartialLinear P L] :
    {S : Finset L // IsFragB5 P L S} ≃ LeviSixCycle P L where
  toFun S := by
    classical
    exact ⟨triangleSixCycleEdges S.1 S.2, triangleSixCycleEdges_isCycle S.1 S.2⟩
  invFun C := by
    classical
    refine ⟨C.1.biUnion leviEdgeLines, ?_⟩
    obtain ⟨u, w, hw, hlen, hE⟩ := C.2
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hwE⟩ := exists_triangle_of_leviSixCycleWalk hw hlen
    have hCeq : C.1 = sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ := by
      ext e; rw [hE, hwE]
    rw [hCeq, biUnion_leviEdgeLines_sixCycleEdges]
    exact isFragB5_iff_exists_triangle.mpr
      ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
        h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, rfl⟩
  left_inv S := by
    classical
    exact Subtype.ext (triangleSixCycleEdges_biUnion S.1 S.2)
  right_inv C := by
    classical
    apply LeviSixCycle.ext
    obtain ⟨u, w, hw, hlen, hE⟩ := C.2
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hwE⟩ := exists_triangle_of_leviSixCycleWalk hw hlen
    have hCeq : C.1 = sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ := by
      ext e; rw [hE, hwE]
    have hSeq : C.1.biUnion leviEdgeLines = {l₁, l₂, l₃} := by
      rw [hCeq, biUnion_leviEdgeLines_sixCycleEdges]
    have hS5 : IsFragB5 P L (C.1.biUnion leviEdgeLines) := by
      rw [hSeq]
      exact isFragB5_iff_exists_triangle.mpr
        ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
          h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, rfl⟩
    exact (triangleSixCycleEdges_eq_of_witness hS5 hl₁₂ hl₁₃ hl₂₃
      h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃ hSeq).trans hCeq.symm

noncomputable instance instFintypeLeviSixCycle (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] : Fintype (LeviSixCycle P L) := by
  classical
  refine Fintype.ofInjective (fun C : LeviSixCycle P L ↦
    (⟨C.1, Finset.mem_powerset.mpr fun e he ↦ ?_⟩ :
      (Configuration.leviGraph P L).edgeFinset.powerset)) ?_
  · obtain ⟨u, w, _, _, hE⟩ := C.2
    rw [SimpleGraph.mem_edgeFinset]
    exact w.edges_subset_edgeSet ((hE e).mp he)
  · intro C₁ C₂ h
    exact LeviSixCycle.ext (Subtype.mk.inj h)

/-- Finset of all unordered `6`-cycles in `Configuration.leviGraph P L`. -/
@[expose] noncomputable def leviSixCycleFinset (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] : Finset (LeviSixCycle P L) :=
  Finset.univ

/-- Every unordered `6`-cycle belongs to `leviSixCycleFinset P L`. -/
@[simp] lemma mem_leviSixCycleFinset (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] (C : LeviSixCycle P L) : C ∈ leviSixCycleFinset P L :=
  Finset.mem_univ C

/-- Number of `6`-cycles in `Configuration.leviGraph P L` equals `triangleCount P L`. -/
theorem card_leviSixCycleFinset (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L] :
    (leviSixCycleFinset P L).card = triangleCount P L := by
  classical
  rw [leviSixCycleFinset, Finset.card_univ,
    ← Fintype.card_congr (triangleEquivLeviSixCycle P L), triangleCount_def, fragCountB5_def]
  convert Fintype.card_subtype (IsFragB5 P L) using 1
  congr 1
  ext S
  simp

/-- Number of `6`-cycles in `Configuration.leviGraph P L` containing a given edge `e`. -/
@[expose] noncomputable def edgeSixCycleCount (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] (e : Sym2 (P ⊕ L)) : ℕ :=
  @Finset.card (LeviSixCycle P L)
    (@Finset.filter (LeviSixCycle P L) (fun C ↦ e ∈ C.1)
      (Classical.decPred _) (leviSixCycleFinset P L))

/-- Definitional unfolding of `edgeSixCycleCount`. -/
lemma edgeSixCycleCount_def (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    (e : Sym2 (P ⊕ L)) :
    edgeSixCycleCount P L e =
      @Finset.card (LeviSixCycle P L)
        (@Finset.filter (LeviSixCycle P L) (fun C ↦ e ∈ C.1)
          (Classical.decPred _) (leviSixCycleFinset P L)) := rfl

/-- Filter-cardinality characterization of `edgeSixCycleCount` for decidable equality. -/
lemma edgeSixCycleCount_eq_card_filter (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] (e : Sym2 (P ⊕ L)) :
    edgeSixCycleCount P L e = ((leviSixCycleFinset P L).filter fun C ↦ e ∈ C.1).card := by
  rw [edgeSixCycleCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Non-adjacent vertex pairs lie in zero `6`-cycles of `Configuration.leviGraph P L`. -/
lemma edgeSixCycleCount_eq_zero_of_not_adj {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {u v : P ⊕ L}
    (h : ¬ (Configuration.leviGraph P L).Adj u v) :
    edgeSixCycleCount P L s(u, v) = 0 := by
  classical
  rw [edgeSixCycleCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C _ hmem
  obtain ⟨_, w, _, _, hE⟩ := C.2
  have hadj := w.edges_subset_edgeSet ((hE s(u, v)).mp hmem)
  rw [SimpleGraph.mem_edgeSet] at hadj
  exact h hadj

private lemma sixCycleEdges_card {P L : Type*} [DecidableEq P] [DecidableEq L]
    {p₁ p₂ p₃ : P} {l₁ l₂ l₃ : L}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃) :
    (sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃).card = 6 := by
  rw [sixCycleEdges, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
    simp [hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃, hp₁₂.symm, hp₁₃.symm]

/-- Double counting edges against `6`-cycles in `Configuration.leviGraph P L`:
`∑ e ∈ edgeFinset, edgeSixCycleCount P L e = 6 * triangleCount P L`. -/
theorem sum_edgeSixCycleCount_eq (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L] :
    ∑ e ∈ (Configuration.leviGraph P L).edgeFinset, edgeSixCycleCount P L e =
      6 * triangleCount P L := by
  classical
  have hterm : ∀ e : Sym2 (P ⊕ L), edgeSixCycleCount P L e =
      ∑ C ∈ leviSixCycleFinset P L, if e ∈ C.1 then 1 else 0 := by
    intro e
    rw [edgeSixCycleCount_eq_card_filter, Finset.card_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ C ∈ leviSixCycleFinset P L,
      (∑ e ∈ (Configuration.leviGraph P L).edgeFinset, if e ∈ C.1 then 1 else 0) = 6 := by
    intro C _
    rw [← Finset.sum_filter]
    obtain ⟨u, w, hw, hlen, hE⟩ := C.2
    have hsub : C.1 ⊆ (Configuration.leviGraph P L).edgeFinset := fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset]
      exact w.edges_subset_edgeSet ((hE e).mp he)
    have hfilt : (Configuration.leviGraph P L).edgeFinset.filter (fun e ↦ e ∈ C.1) = C.1 := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      _, _, _, _, _, _, hwE⟩ := exists_triangle_of_leviSixCycleWalk hw hlen
    have hCeq : C.1 = sixCycleEdges p₁ p₂ p₃ l₁ l₂ l₃ := by
      ext e; rw [hE, hwE]
    rw [hCeq]
    exact sixCycleEdges_card hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm,
    card_leviSixCycleFinset]

/-- Number of edges in `Configuration.leviGraph P L` equals `3 * Fintype.card P`. -/
theorem card_edgeFinset_leviGraph (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsSymmetricConfig P L 3] :
    (Configuration.leviGraph P L).edgeFinset.card = 3 * Fintype.card P := by
  have hdeg := (Configuration.leviGraph P L).sum_degrees_eq_twice_card_edges
  have hreg : (Configuration.leviGraph P L).IsRegularOfDegree 3 :=
    Configuration.isRegularOfDegree_leviGraph_iff.mpr inferInstance
  have hsum : (∑ u : P ⊕ L, (Configuration.leviGraph P L).degree u) =
      2 * (3 * Fintype.card P) := by
    rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_sum,
      (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
        (P := P) (L := L) (k := 3) (by decide)).symm]
    ring
  omega

end LeviSixCycles

section FragmentCountingFormulae

private lemma card_linesThrough {P L : Type*} [Membership P L] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsPointRegular P L 3] (p : P) :
    (Finset.univ.filter fun l : L ↦ p ∈ l).card = 3 := by
  simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsPointRegular.lineCount_eq (L := L) (r := 3) p

private lemma card_pointsOn {P L : Type*} [Membership P L] [Fintype P]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.IsLineRegular P L 3] (l : L) :
    (Finset.univ.filter fun p : P ↦ p ∈ l).card = 3 := by
  simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Configuration.IsLineRegular.pointCount_eq (P := P) (k := 3) l

variable (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
  [∀ p : P, ∀ l : L, Decidable (p ∈ l)]

/-- Formula for `b₃`: the number of `3`-stars equals `v` (`fragCountB3 P L = Fintype.card P`). -/
theorem fragCountB3_eq [Configuration.PartialLinear P L] [Configuration.IsPointRegular P L 3] :
    fragCountB3 P L = Fintype.card P := by
  classical
  rw [fragCountB3_def]
  refine (Finset.card_bij (fun p _ ↦ Finset.univ.filter fun l : L ↦ p ∈ l) ?_ ?_ ?_).symm
  · intro p _
    rw [Finset.mem_filter, Finset.mem_powersetCard, isFragB3_iff]
    exact ⟨⟨Finset.subset_univ _, card_linesThrough p⟩, card_linesThrough p,
      p, fun l hl ↦ (Finset.mem_filter.mp hl).2⟩
  · intro p₁ _ p₂ _ h
    have hlt : 1 < (Finset.univ.filter fun l : L ↦ p₁ ∈ l).card := by
      rw [card_linesThrough p₁]; decide
    obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp hlt
    have hl₁' : l₁ ∈ Finset.univ.filter fun l : L ↦ p₂ ∈ l := h ▸ hl₁
    have hl₂' : l₂ ∈ Finset.univ.filter fun l : L ↦ p₂ ∈ l := h ▸ hl₂
    exact Configuration.PartialLinear.eq_of_ne_line hne
      (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₁').2
      (Finset.mem_filter.mp hl₂).2 (Finset.mem_filter.mp hl₂').2
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard, isFragB3_iff] at hS
    obtain ⟨p, hp⟩ := hS.2.2
    refine ⟨p, Finset.mem_univ _, (Finset.eq_of_subset_of_card_le
      (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp l hl⟩) ?_).symm⟩
    rw [card_linesThrough p, hS.1.2]

/-- Additive relation for `b₄`: `fragCountB4 P L + 3 * triangleCount P L = 12 * Fintype.card P`. -/
theorem fragCountB4_add_three_mul_triangleCount [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    fragCountB4 P L + 3 * triangleCount P L = 12 * Fintype.card P := by
  classical
  let adjLines : L → Finset L := fun l₂ ↦
    Finset.univ.filter fun l : L ↦ l ≠ l₂ ∧ ∃ p : P, p ∈ l ∧ p ∈ l₂
  have hadj_card : ∀ l₂ : L, (adjLines l₂).card = 6 := by
    intro l₂
    let pts := Finset.univ.filter fun p : P ↦ p ∈ l₂
    have heq : adjLines l₂ =
        pts.biUnion fun p ↦ (Finset.univ.filter fun l : L ↦ p ∈ l).erase l₂ := by
      ext l
      simp only [adjLines, pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase]
      tauto
    have hdisj : (pts : Set P).PairwiseDisjoint fun p ↦
        (Finset.univ.filter fun l : L ↦ p ∈ l).erase l₂ := by
      intro p₁ hp₁ p₂ hp₂ hpne s hs₁ hs₂ l hl
      have h1 := hs₁ hl
      have h2 := hs₂ hl
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp only [pts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact absurd (Configuration.PartialLinear.eq_of_ne_point hpne h1.2 h2.2 hp₁ hp₂) h1.1
    rw [heq, Finset.card_biUnion hdisj]
    have hfib : ∀ p ∈ pts, ((Finset.univ.filter fun l : L ↦ p ∈ l).erase l₂).card = 2 := by
      intro p hp
      simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hmem : l₂ ∈ Finset.univ.filter fun l : L ↦ p ∈ l :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      rw [Finset.card_erase_of_mem hmem, card_linesThrough p]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, card_pointsOn l₂]
  have hrow : ∀ l₂ : L,
      (∑ S ∈ Finset.univ.powersetCard 3,
        if l₂ ∈ S ∧ ∀ l ∈ S.erase l₂, ∃ p : P, p ∈ l ∧ p ∈ l₂ then 1 else 0) = 15 := by
    intro l₂
    rw [← Finset.card_filter]
    have hbij : ((adjLines l₂).powersetCard 2).card =
        ((Finset.univ.powersetCard 3).filter
          fun S ↦ l₂ ∈ S ∧ ∀ l ∈ S.erase l₂, ∃ p : P, p ∈ l ∧ p ∈ l₂).card := by
      refine Finset.card_bij (fun T _ ↦ insert l₂ T) ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hl₂T : l₂ ∉ T := fun hmem ↦ (Finset.mem_filter.mp (hT.1 hmem)).2.1 rfl
        rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.erase_insert hl₂T]
        exact ⟨⟨Finset.subset_univ _, Finset.card_insert_of_notMem hl₂T |>.trans (by rw [hT.2])⟩,
          Finset.mem_insert_self _ _, fun l hl ↦ (Finset.mem_filter.mp (hT.1 hl)).2.2⟩
      · intro T₁ hT₁ T₂ hT₂ h
        have hl₂₁ : l₂ ∉ T₁ := fun hm ↦
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT₁).1 hm)).2.1 rfl
        have hl₂₂ : l₂ ∉ T₂ := fun hm ↦
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT₂).1 hm)).2.1 rfl
        simpa [Finset.erase_insert hl₂₁, Finset.erase_insert hl₂₂] using
          congrArg (fun S ↦ S.erase l₂) h
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        refine ⟨S.erase l₂, Finset.mem_powersetCard.mpr ⟨fun l hl ↦ ?_, ?_⟩,
          Finset.insert_erase hS.2.1⟩
        · rw [Finset.mem_erase] at hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1, hS.2.2 l (Finset.mem_erase.mpr hl)⟩
        · rw [Finset.card_erase_of_mem hS.2.1, hS.1.2]
    rw [← hbij, Finset.card_powersetCard, hadj_card l₂]
    decide
  have hsum_lhs : (∑ S ∈ Finset.univ.powersetCard 3, ∑ l₂ : L,
      if l₂ ∈ S ∧ ∀ l ∈ S.erase l₂, ∃ p : P, p ∈ l ∧ p ∈ l₂ then 1 else 0) =
      15 * Fintype.card P := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l₂ _ ↦ hrow l₂, Finset.sum_const,
      Finset.card_univ, smul_eq_mul,
      Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
        (P := P) (L := L) (k := 3) (by decide)]
    ring
  have hinner : ∀ S ∈ Finset.univ.powersetCard 3,
      (∑ l₂ : L, if l₂ ∈ S ∧ ∀ l ∈ S.erase l₂, ∃ p : P, p ∈ l ∧ p ∈ l₂ then 1 else 0) =
        (if IsFragB4 P L S then 1 else 0) + 3 * (if IsFragB3 P L S then 1 else 0) +
          3 * (if IsFragB5 P L S then 1 else 0) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hS.2
    have hsplit : ∀ l : L,
        (if l ∈ ({l₁, l₂, l₃} : Finset L) ∧
            ∀ m ∈ ({l₁, l₂, l₃} : Finset L).erase l, ∃ p : P, p ∈ m ∧ p ∈ l then 1 else 0) =
        if l ∈ ({l₁, l₂, l₃} : Finset L) then
          (if ∀ m ∈ ({l₁, l₂, l₃} : Finset L).erase l, ∃ p : P, p ∈ m ∧ p ∈ l then 1 else 0)
        else 0 := fun l ↦ by split_ifs <;> tauto
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.filter_univ_mem,
      Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]),
      Finset.sum_singleton]
    have he1 : ({l₁, l₂, l₃} : Finset L).erase l₁ = {l₂, l₃} := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne l l₁ with rfl | hne
      · simp [h₁₂, h₁₃]
      · simp [hne]
    have he2 : ({l₁, l₂, l₃} : Finset L).erase l₂ = {l₁, l₃} := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne l l₂ with rfl | hne
      · simp [h₁₂.symm, h₂₃]
      · simp [hne]
    have he3 : ({l₁, l₂, l₃} : Finset L).erase l₃ = {l₁, l₂} := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne l l₃ with rfl | hne
      · simp [h₁₃.symm, h₂₃.symm]
      · simp [hne]
    rw [he1, he2, he3]
    have hpair : intersectingLinePairCount P L {l₁, l₂, l₃} =
        (if ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ then 1 else 0) +
        (if ∃ p : P, p ∈ l₁ ∧ p ∈ l₃ then 1 else 0) +
        (if ∃ p : P, p ∈ l₂ ∧ p ∈ l₃ then 1 else 0) := by
      rw [intersectingLinePairCount_eq_card_filter]
      have hp : ({l₁, l₂, l₃} : Finset L).powersetCard 2 = {{l₁, l₂}, {l₁, l₃}, {l₂, l₃}} := by
        ext T
        rw [Finset.mem_powersetCard, Finset.card_eq_two]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.subset_iff]
        constructor
        · rintro ⟨hsub, x, y, hxy, rfl⟩
          have hx := hsub (Finset.mem_insert_self x {y})
          have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Finset.pair_comm x y)
          · exact absurd rfl hxy
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (Finset.pair_comm x y))
          · exact Or.inr (Or.inr (Finset.pair_comm x y))
          · exact absurd rfl hxy
        · rintro (rfl | rfl | rfl)
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, l₁, l₂, h₁₂, rfl⟩
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, l₁, l₃, h₁₃, rfl⟩
          · exact ⟨fun x hx ↦ by simp at hx ⊢; tauto, l₂, l₃, h₂₃, rfl⟩
      rw [hp]
      have hp12 : ({l₁, l₂} : Finset L) ≠ {l₁, l₃} := fun h ↦ by
        rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₂).mp
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with h' | h'
        · exact h₁₂ h'.symm
        · exact h₂₃ (Finset.mem_singleton.mp h')
      have hp13 : ({l₁, l₂} : Finset L) ≠ {l₂, l₃} := fun h ↦ by
        rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₁).mp
          (Finset.mem_insert_self _ _)) with h' | h'
        · exact h₁₂ h'
        · exact h₁₃ (Finset.mem_singleton.mp h')
      have hp23 : ({l₁, l₃} : Finset L) ≠ {l₂, l₃} := fun h ↦ by
        rcases Finset.mem_insert.mp ((Finset.ext_iff.mp h l₁).mp
          (Finset.mem_insert_self _ _)) with h' | h'
        · exact h₁₂ h'
        · exact h₁₃ (Finset.mem_singleton.mp h')
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      have hpt : ∀ x y : L, (∃ p : P, ∀ l ∈ ({x, y} : Finset L), p ∈ l) ↔
          ∃ p : P, p ∈ x ∧ p ∈ y := fun x y ↦
        ⟨fun ⟨p, hp'⟩ ↦ ⟨p, hp' x (Finset.mem_insert_self _ _),
          hp' y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
         fun ⟨p, hx, hy⟩ ↦ ⟨p, fun l hl ↦ by
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact hx
          · rw [Finset.mem_singleton.mp hl]; exact hy⟩⟩
      simp only [hpt]
      split_ifs <;> simp_all [Finset.card_insert_of_notMem]
    simp only [isFragB4_iff, isFragB3_iff, isFragB5_iff, hS.2, true_and, hpair,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    by_cases hconc : ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃
    · obtain ⟨p, hp1, hp2, hp3⟩ := hconc
      have h12 : ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := ⟨p, hp1, hp2⟩
      have h21 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := ⟨p, hp2, hp1⟩
      have h13 : ∃ p : P, p ∈ l₁ ∧ p ∈ l₃ := ⟨p, hp1, hp3⟩
      have h31 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := ⟨p, hp3, hp1⟩
      have h23 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₃ := ⟨p, hp2, hp3⟩
      have h32 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := ⟨p, hp3, hp2⟩
      have hconc' : ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := ⟨p, hp1, hp2, hp3⟩
      simp [hconc', h12, h21, h13, h31, h23, h32]
    · by_cases h12 : ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ <;>
        by_cases h13 : ∃ p : P, p ∈ l₁ ∧ p ∈ l₃ <;>
        by_cases h23 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₃
      · have h21 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := ⟨h12.choose, h12.choose_spec.2, h12.choose_spec.1⟩
        have h31 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := ⟨h13.choose, h13.choose_spec.2, h13.choose_spec.1⟩
        have h32 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := ⟨h23.choose, h23.choose_spec.2, h23.choose_spec.1⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := ⟨h12.choose, h12.choose_spec.2, h12.choose_spec.1⟩
        have h31 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := ⟨h13.choose, h13.choose_spec.2, h13.choose_spec.1⟩
        have h32 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := fun ⟨p, a, b⟩ ↦ h23 ⟨p, b, a⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := ⟨h12.choose, h12.choose_spec.2, h12.choose_spec.1⟩
        have h31 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h13 ⟨p, b, a⟩
        have h32 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := ⟨h23.choose, h23.choose_spec.2, h23.choose_spec.1⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := ⟨h12.choose, h12.choose_spec.2, h12.choose_spec.1⟩
        have h31 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h13 ⟨p, b, a⟩
        have h32 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := fun ⟨p, a, b⟩ ↦ h23 ⟨p, b, a⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h12 ⟨p, b, a⟩
        have h31 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := ⟨h13.choose, h13.choose_spec.2, h13.choose_spec.1⟩
        have h32 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := ⟨h23.choose, h23.choose_spec.2, h23.choose_spec.1⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h12 ⟨p, b, a⟩
        have h31 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := ⟨h13.choose, h13.choose_spec.2, h13.choose_spec.1⟩
        have h32 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := fun ⟨p, a, b⟩ ↦ h23 ⟨p, b, a⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h12 ⟨p, b, a⟩
        have h31 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h13 ⟨p, b, a⟩
        have h32 : ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := ⟨h23.choose, h23.choose_spec.2, h23.choose_spec.1⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
      · have h21 : ¬ ∃ p : P, p ∈ l₂ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h12 ⟨p, b, a⟩
        have h31 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₁ := fun ⟨p, a, b⟩ ↦ h13 ⟨p, b, a⟩
        have h32 : ¬ ∃ p : P, p ∈ l₃ ∧ p ∈ l₂ := fun ⟨p, a, b⟩ ↦ h23 ⟨p, b, a⟩
        simp [hconc, h12, h21, h13, h31, h23, h32]
  rw [Finset.sum_congr rfl hinner] at hsum_lhs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at hsum_lhs
  rw [← fragCountB4_def, ← fragCountB3_def, ← fragCountB5_def, ← triangleCount_def,
    fragCountB3_eq P L] at hsum_lhs
  omega

/-- Formula for `b₄`: `fragCountB4 P L = 3 * (4 * Fintype.card P - triangleCount P L)`. -/
theorem fragCountB4_eq [Configuration.PartialLinear P L] [Configuration.IsSymmetricConfig P L 3] :
    fragCountB4 P L = 3 * (4 * Fintype.card P - triangleCount P L) := by
  have h := fragCountB4_add_three_mul_triangleCount P L
  omega

/-- Upper bound `t ≤ 4v` on the number of triangles in a symmetric configuration `v_3`. -/
theorem triangleCount_le_four_mul [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    triangleCount P L ≤ 4 * Fintype.card P := by
  have h := fragCountB4_add_three_mul_triangleCount P L
  omega

/-- Additive relation for `b₂`:
`fragCountB2 P L + 33 * Fintype.card P =
  3 * Fintype.card P * Fintype.card P + 3 * triangleCount P L`. -/
theorem fragCountB2_add [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    fragCountB2 P L + 33 * Fintype.card P =
      3 * Fintype.card P * Fintype.card P + 3 * triangleCount P L := by
  classical
  have hrow : ∀ E ∈ intersectingPairFinset P L,
      (∑ l : L, if l ∉ E then 1 else 0) = Fintype.card P - 2 := by
    intro E hE
    rw [← Finset.card_filter, Finset.filter_not, Finset.filter_univ_mem,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      (mem_intersectingPairFinset.mp hE).1,
      Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
        (P := P) (L := L) (k := 3) (by decide)]
  have hsum_lhs : (∑ E ∈ intersectingPairFinset P L, ∑ l : L, if l ∉ E then 1 else 0) =
      3 * Fintype.card P * (Fintype.card P - 2) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, card_intersectingPairFinset,
      mul_comm]
  have hsplit : ∀ S ∈ Finset.univ.powersetCard 3,
      ((S.powersetCard 2).filter fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l).card =
      ∑ E ∈ intersectingPairFinset P L, ∑ l : L,
        if l ∉ E ∧ insert l E = S then 1 else 0 := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hsub_eq : (S.powersetCard 2).filter (fun T ↦ ∃ p : P, ∀ l ∈ T, p ∈ l) =
        (intersectingPairFinset P L).filter fun E ↦ ∃ l : L, l ∉ E ∧ insert l E = S := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_intersectingPairFinset]
      constructor
      · rintro ⟨⟨hES, hE2⟩, hp⟩
        have hlt : E.card < S.card := by omega
        obtain ⟨l, hlS, hlE⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨⟨hE2, hp⟩, l, hlE, Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hlS, hES⟩) ?_⟩
        rw [Finset.card_insert_of_notMem hlE, hE2, hS.2]
      · rintro ⟨⟨hE2, hp⟩, l, _, rfl⟩
        exact ⟨⟨Finset.subset_insert l E, hE2⟩, hp⟩
    rw [hsub_eq, Finset.card_filter]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    by_cases hex : ∃ l : L, l ∉ E ∧ insert l E = S
    · obtain ⟨l₀, hl₀E, rfl⟩ := hex
      have huniq : ∀ l : L, (l ∉ E ∧ insert l E = insert l₀ E) ↔ l = l₀ := fun l ↦
        ⟨fun ⟨hlE, heq⟩ ↦ by
          have hmem : l ∈ insert l₀ E := heq ▸ Finset.mem_insert_self l E
          exact (Finset.mem_insert.mp hmem).resolve_right hlE,
         by rintro rfl; exact ⟨hl₀E, rfl⟩⟩
      simp_rw [huniq]
      simp
    · have hzero : ∀ l : L, ¬ (l ∉ E ∧ insert l E = S) := fun l h ↦ hex ⟨l, h⟩
      simp [hzero]
  have hsum_eq : (∑ S ∈ Finset.univ.powersetCard 3, intersectingLinePairCount P L S) =
      ∑ S ∈ Finset.univ.powersetCard 3, ∑ E ∈ intersectingPairFinset P L, ∑ l : L,
        if l ∉ E ∧ insert l E = S then 1 else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [intersectingLinePairCount_eq_card_filter]
    convert hsplit S hS
  have hswap : (∑ E ∈ intersectingPairFinset P L, ∑ l : L, if l ∉ E then 1 else 0) =
      ∑ S ∈ Finset.univ.powersetCard 3, intersectingLinePairCount P L S := by
    rw [hsum_eq]
    have hcomm1 : (∑ S ∈ Finset.univ.powersetCard 3, ∑ E ∈ intersectingPairFinset P L,
        ∑ l : L, if l ∉ E ∧ insert l E = S then 1 else 0) =
        ∑ E ∈ intersectingPairFinset P L, ∑ S ∈ Finset.univ.powersetCard 3,
        ∑ l : L, if l ∉ E ∧ insert l E = S then 1 else 0 := Finset.sum_comm
    rw [hcomm1]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hcomm2 : (∑ S ∈ Finset.univ.powersetCard 3, ∑ l : L,
        if l ∉ E ∧ insert l E = S then 1 else 0) =
        ∑ l : L, ∑ S ∈ Finset.univ.powersetCard 3,
        if l ∉ E ∧ insert l E = S then 1 else 0 := Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlE : l ∉ E
    · have hmem : insert l E ∈ Finset.univ.powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_insert_of_notMem hlE).trans
            (by rw [(mem_intersectingPairFinset.mp hE).1])⟩
      simp [hlE, hmem]
    · simp [hlE]
  have hinner : ∀ S ∈ Finset.univ.powersetCard 3,
      intersectingLinePairCount P L S =
        (if IsFragB2 P L S then 1 else 0) + 2 * (if IsFragB4 P L S then 1 else 0) +
          3 * (if IsFragB3 P L S then 1 else 0) + 3 * (if IsFragB5 P L S then 1 else 0) := by
    intro S hS
    have hS3 := (Finset.mem_powersetCard.mp hS).2
    rcases threeBlockFragment_partition (P := P) hS3 with h1 | h2 | h3 | h4 | h5
    · rw [(isFragB1_iff.mp h1).2,
        ite_eq_right fun h ↦ h1.not_isFragB2 h,
        ite_eq_right fun h ↦ h1.not_isFragB4 h,
        ite_eq_right fun h ↦ h1.not_isFragB3 h,
        ite_eq_right fun h ↦ h1.not_isFragB5 h]
    · rw [(isFragB2_iff.mp h2).2,
        ite_eq_left h2,
        ite_eq_right fun h ↦ h2.not_isFragB4 h,
        ite_eq_right fun h ↦ h2.not_isFragB3 h,
        ite_eq_right fun h ↦ h2.not_isFragB5 h]
    · rw [intersectingLinePairCount_eq_three_of_concurrent hS3 (isFragB3_iff.mp h3).2,
        ite_eq_right fun h ↦ h.not_isFragB3 h3,
        ite_eq_right fun h ↦ h3.not_isFragB4 h,
        ite_eq_left h3,
        ite_eq_right fun h ↦ h3.not_isFragB5 h]
    · rw [(isFragB4_iff.mp h4).2.2,
        ite_eq_right fun h ↦ h.not_isFragB4 h4,
        ite_eq_left h4,
        ite_eq_right fun h ↦ h.not_isFragB4 h4,
        ite_eq_right fun h ↦ h4.not_isFragB5 h]
    · rw [(isFragB5_iff.mp h5).2.2,
        ite_eq_right fun h ↦ h.not_isFragB5 h5,
        ite_eq_right fun h ↦ h.not_isFragB5 h5,
        ite_eq_right fun h ↦ h.not_isFragB5 h5,
        ite_eq_left h5]
  rw [hswap, Finset.sum_congr rfl hinner] at hsum_lhs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at hsum_lhs
  rw [← fragCountB2_def, ← fragCountB4_def, ← fragCountB3_def, ← fragCountB5_def,
    ← triangleCount_def, fragCountB3_eq P L] at hsum_lhs
  have hb4 := fragCountB4_add_three_mul_triangleCount P L
  by_cases hv : Fintype.card P = 0
  · rw [hv] at hsum_lhs hb4 ⊢; omega
  · have hcard_L : Fintype.card L = Fintype.card P :=
      (Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
        (P := P) (L := L) (k := 3) (by decide)).symm
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp (by rw [hcard_L]; exact Nat.pos_of_ne_zero hv)
    have hle : (Finset.univ.filter fun q : P ↦ q ∈ l).card ≤ Fintype.card P := Finset.card_le_univ _
    rw [card_pointsOn l] at hle
    have hv2 : 2 ≤ Fintype.card P := by omega
    have h1 : ((Fintype.card P - 2 : ℕ) : ℤ) = (Fintype.card P : ℤ) - 2 := Nat.cast_sub hv2
    have hmul : 3 * Fintype.card P * (Fintype.card P - 2) + 6 * Fintype.card P =
        3 * Fintype.card P * Fintype.card P := by
      zify
      rw [h1]
      ring
    omega

/-- Integer-cast formula for `b₂`: `(fragCountB2 P L : ℤ) = 3 * (v * (v - 11) + t)`. -/
theorem fragCountB2_eq_int [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    (fragCountB2 P L : ℤ) =
      3 * ((Fintype.card P : ℤ) * ((Fintype.card P : ℤ) - 11) + (triangleCount P L : ℤ)) := by
  have h := fragCountB2_add P L
  zify at h
  linear_combination h

/-- Partition sum of all five three-block fragment counts equals `Nat.choose (Fintype.card P) 3`. -/
theorem sum_fragCounts_eq_choose [Configuration.IsSymmetricConfig P L 3] :
    fragCountB1 P L + fragCountB2 P L + fragCountB3 P L + fragCountB4 P L + fragCountB5 P L =
      Nat.choose (Fintype.card P) 3 := by
  classical
  have hinner : ∀ S ∈ Finset.univ.powersetCard 3,
      1 = (if IsFragB1 P L S then 1 else 0) + (if IsFragB2 P L S then 1 else 0) +
        (if IsFragB3 P L S then 1 else 0) + (if IsFragB4 P L S then 1 else 0) +
        (if IsFragB5 P L S then 1 else 0) := by
    intro S hS
    rcases threeBlockFragment_partition (P := P) (Finset.mem_powersetCard.mp hS).2 with
      h1 | h2 | h3 | h4 | h5
    · rw [ite_eq_left h1, ite_eq_right fun h ↦ h1.not_isFragB2 h,
        ite_eq_right fun h ↦ h1.not_isFragB3 h, ite_eq_right fun h ↦ h1.not_isFragB4 h,
        ite_eq_right fun h ↦ h1.not_isFragB5 h]
    · rw [ite_eq_right fun h ↦ h.not_isFragB2 h2, ite_eq_left h2,
        ite_eq_right fun h ↦ h2.not_isFragB3 h, ite_eq_right fun h ↦ h2.not_isFragB4 h,
        ite_eq_right fun h ↦ h2.not_isFragB5 h]
    · rw [ite_eq_right fun h ↦ h.not_isFragB3 h3, ite_eq_right fun h ↦ h.not_isFragB3 h3,
        ite_eq_left h3, ite_eq_right fun h ↦ h3.not_isFragB4 h,
        ite_eq_right fun h ↦ h3.not_isFragB5 h]
    · rw [ite_eq_right fun h ↦ h.not_isFragB4 h4, ite_eq_right fun h ↦ h.not_isFragB4 h4,
        ite_eq_right fun h ↦ h.not_isFragB4 h4, ite_eq_left h4,
        ite_eq_right fun h ↦ h4.not_isFragB5 h]
    · rw [ite_eq_right fun h ↦ h.not_isFragB5 h5, ite_eq_right fun h ↦ h.not_isFragB5 h5,
        ite_eq_right fun h ↦ h.not_isFragB5 h5, ite_eq_right fun h ↦ h.not_isFragB5 h5,
        ite_eq_left h5]
  have hsum := Finset.sum_congr rfl hinner
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    ← Configuration.IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines
      (P := P) (L := L) (k := 3) (by decide)] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  rw [← fragCountB1_def, ← fragCountB2_def, ← fragCountB3_def, ← fragCountB4_def,
    ← fragCountB5_def] at hsum
  exact hsum.symm

/-- Additive relation for `b₁`:
`6 * fragCountB1 P L + 21 * (Fintype.card P) ^ 2 + 6 * triangleCount P L =
  (Fintype.card P) ^ 3 + 122 * Fintype.card P`. -/
theorem fragCountB1_add [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    6 * fragCountB1 P L + 21 * Fintype.card P ^ 2 + 6 * triangleCount P L =
      Fintype.card P ^ 3 + 122 * Fintype.card P := by
  have hsum := sum_fragCounts_eq_choose P L
  have hb2 := fragCountB2_add P L
  have hb3 := fragCountB3_eq P L
  have hb4 := fragCountB4_add_three_mul_triangleCount P L
  have hb5 : fragCountB5 P L = triangleCount P L := rfl
  set v := Fintype.card P
  have hchoose : 6 * Nat.choose v 3 = v * (v - 1) * (v - 2) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose v 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, mul_one, Nat.sub_zero] at hd
    rw [← hd]
    ring
  have hch_int : (6 * Nat.choose v 3 : ℤ) = (v : ℤ) * ((v : ℤ) - 1) * ((v : ℤ) - 2) := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · by_cases hv1 : v = 1
      · have hch1 : Nat.choose 1 3 = 0 := by decide
        rw [hv1, hch1]
        norm_num
      · have hv2 : 2 ≤ v := by omega
        have h6 : (6 * Nat.choose v 3 : ℤ) = ((v * (v - 1) * (v - 2) : ℕ) : ℤ) := by
          exact_mod_cast hchoose
        have hs1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Nat.cast_sub (by omega)
        have hs2 : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := Nat.cast_sub hv2
        rw [h6, Nat.cast_mul, Nat.cast_mul, hs1, hs2]
  zify at hsum hb2 hb3 hb4 hb5
  have hgoal_int : (6 * fragCountB1 P L + 21 * v ^ 2 + 6 * triangleCount P L : ℤ) =
      (v ^ 3 + 122 * v : ℤ) := by
    linear_combination 6 * hsum - 6 * hb2 - 6 * hb3 - 6 * hb4 - 6 * hb5 + hch_int
  exact_mod_cast hgoal_int

/-- Integer-cast formula for `b₁`:
`6 * (fragCountB1 P L : ℤ) = v ^ 3 - 21 * v ^ 2 + 122 * v - 6 * t`. -/
theorem fragCountB1_eq_int [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] :
    6 * (fragCountB1 P L : ℤ) =
      (Fintype.card P : ℤ) ^ 3 - 21 * (Fintype.card P : ℤ) ^ 2 +
        122 * (Fintype.card P : ℤ) - 6 * (triangleCount P L : ℤ) := by
  have h := fragCountB1_add P L
  zify at h
  linear_combination h

end FragmentCountingFormulae

section MaxTrianglesAndFano

/-- Set of achievable triangle counts `t(C)` over all connected symmetric configurations `v_3`
on `v` points. -/
@[expose] def achievableTriangleCounts (v : ℕ) : Set ℕ :=
  {t : ℕ | ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
    (_ : ∀ p : P, ∀ l : L, Decidable (p ∈ l)),
    Fintype.card P = v ∧ Configuration.PartialLinear P L ∧
    Configuration.IsSymmetricConfig P L 3 ∧ (Configuration.leviGraph P L).Connected ∧
    triangleCount P L = t}

/-- Maximum number of triangles `T(v)` achievable by a connected symmetric configuration `v_3` on
`v` points. -/
@[expose] noncomputable def maxTriangleCount (v : ℕ) : ℕ :=
  sSup (achievableTriangleCounts v)

lemma maxTriangleCount_def (v : ℕ) :
    maxTriangleCount v = sSup (achievableTriangleCounts v) := rfl

lemma bddAbove_achievableTriangleCounts (v : ℕ) : BddAbove (achievableTriangleCounts v) := by
  refine ⟨4 * v, ?_⟩
  rintro t ⟨P, L, _, _, _, _, hv, _, _, _, rfl⟩
  exact hv ▸ triangleCount_le_four_mul P L

/-- Every connected symmetric configuration `v_3` satisfies
`triangleCount P L ≤ maxTriangleCount v`. -/
theorem triangleCount_le_maxTriangleCount (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] [Configuration.PartialLinear P L]
    [Configuration.IsSymmetricConfig P L 3] (hConn : (Configuration.leviGraph P L).Connected) :
    triangleCount P L ≤ maxTriangleCount (Fintype.card P) := by
  let v := Fintype.card P
  let w := Fintype.card L
  let eP : P ≃ Fin v := Fintype.equivFin P
  let eL : L ≃ Fin w := Fintype.equivFin L
  let instMem : Membership (Fin v) (Fin w) := ⟨fun (l : Fin w) (p : Fin v) ↦ eP.symm p ∈ eL.symm l⟩
  let _ := instMem
  let instDec : ∀ p : Fin v, ∀ l : Fin w, Decidable (p ∈ l) :=
    fun p l ↦ inferInstanceAs (Decidable (eP.symm p ∈ eL.symm l))
  let iso : Configuration.Iso P L (Fin v) (Fin w) :=
    { pointEquiv := eP
      lineEquiv := eL
      mem_iff' := fun {p l} ↦
        Iff.of_eq (congrArg₂ (· ∈ ·) (eP.symm_apply_apply p) (eL.symm_apply_apply l)) }
  obtain ⟨hPL, hSym, hConn'⟩ := (Iso.isConnectedSymmetricConfig_iff iso).mp
    ⟨inferInstance, inferInstance, hConn⟩
  have hmem : triangleCount P L ∈ achievableTriangleCounts v :=
    ⟨Fin v, Fin w, instMem, inferInstance, inferInstance, instDec,
      Fintype.card_fin v, hPL, hSym, hConn', (Iso.triangleCount_eq iso).symm⟩
  exact le_csSup (bddAbove_achievableTriangleCounts v) hmem

/-- Upper bound `T(v) ≤ 4v` for all `v : ℕ`. -/
theorem maxTriangleCount_le_four_mul (v : ℕ) : maxTriangleCount v ≤ 4 * v := by
  by_cases hne : (achievableTriangleCounts v).Nonempty
  · refine csSup_le hne ?_
    rintro t ⟨P, L, _, _, _, _, hv, _, _, _, rfl⟩
    exact hv ▸ triangleCount_le_four_mul P L
  · rw [maxTriangleCount_def, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma zmod_coe_inj_of_lt {v : ℕ} (hv : 7 ≤ v) {a b : ℕ} (ha : a < 7) (hb : b < 7)
    (h : (a : ZMod v) = (b : ZMod v)) : a = b := by
  wlog hab : b ≤ a
  · exact (this hv hb ha h.symm (Nat.le_of_not_ge hab)).symm
  have hdvd : v ∣ a - b := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab, h, sub_self]
  rcases Nat.eq_zero_or_pos (a - b) with hz | hpos
  · omega
  · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

private lemma cyclic013_card {v : ℕ} (hv : 7 ≤ v) :
    ({0, 1, 3} : Finset (ZMod v)).card = 3 := by
  have h01 : (0 : ZMod v) ≠ 1 := fun h ↦ by
    have := zmod_coe_inj_of_lt hv (a := 0) (b := 1) (by decide) (by decide) (by simpa using h)
    omega
  have h03 : (0 : ZMod v) ≠ 3 := fun h ↦ by
    have := zmod_coe_inj_of_lt hv (a := 0) (b := 3) (by decide) (by decide) (by simpa using h)
    omega
  have h13 : (1 : ZMod v) ≠ 3 := fun h ↦ by
    have := zmod_coe_inj_of_lt hv (a := 1) (b := 3) (by decide) (by decide) (by simpa using h)
    omega
  rw [Finset.card_insert_of_notMem, Finset.card_pair h13]
  simp [h01, h03]

private lemma cyclic013_partialLinear {v : ℕ} (hv : 7 ≤ v) :
    Configuration.PartialLinear (ZMod v)
      (Configuration.CyclicLine v ({0, 1, 3} : Finset (ZMod v))) := by
  refine ⟨fun {p₁ p₂ l₁ l₂} h11 h21 h12 h22 ↦ ?_⟩
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [Configuration.CyclicLine.mem_iff] at h11 h21 h12 h22
    simp only [Finset.mem_insert, Finset.mem_singleton] at h11 h21 h12 h22
    have hdiff : ∀ d : ZMod v, d ∈ ({0, 1, 3} : Finset (ZMod v)) →
        ∃ u : ℕ, u < 4 ∧ (u = 0 ∨ u = 1 ∨ u = 3) ∧ d = (u : ZMod v) := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨0, by decide, Or.inl rfl, by simp⟩
      · exact ⟨1, by decide, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨3, by decide, Or.inr (Or.inr rfl), by simp⟩
    obtain ⟨u₁, hu₁_lt, hu₁, hu₁_eq⟩ := hdiff _ (by simpa using h11)
    obtain ⟨u₂, hu₂_lt, hu₂, hu₂_eq⟩ := hdiff _ (by simpa using h21)
    obtain ⟨w₁, hw₁_lt, hw₁, hw₁_eq⟩ := hdiff _ (by simpa using h12)
    obtain ⟨w₂, hw₂_lt, hw₂, hw₂_eq⟩ := hdiff _ (by simpa using h22)
    have hzmod : ((u₁ + w₂ : ℕ) : ZMod v) = ((u₂ + w₁ : ℕ) : ZMod v) := by
      push_cast
      rw [← hu₁_eq, ← hu₂_eq, ← hw₁_eq, ← hw₂_eq]
      ring
    have hnat : u₁ + w₂ = u₂ + w₁ :=
      zmod_coe_inj_of_lt hv (by omega) (by omega) hzmod
    rcases (by omega : u₁ = u₂ ∨ u₁ = w₁) with rfl | rfl
    · have hp_eq : p₁ = p₂ := by linear_combination hu₁_eq - hu₂_eq
      exact absurd hp_eq hp
    · have hs_eq : l₁.shift = l₂.shift := by linear_combination hw₁_eq - hu₁_eq
      ext
      exact hs_eq

private lemma cyclic013_connected {v : ℕ} (hv : 7 ≤ v) :
    (Configuration.leviGraph (ZMod v)
      (Configuration.CyclicLine v ({0, 1, 3} : Finset (ZMod v)))).Connected := by
  have : NeZero v := ⟨by omega⟩
  let D : Finset (ZMod v) := {0, 1, 3}
  let G := Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v D)
  have hreach_nat : ∀ n : ℕ, G.Reachable (Sum.inl (0 : ZMod v)) (Sum.inl (n : ZMod v)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let l : Configuration.CyclicLine v D := ⟨(n : ZMod v)⟩
      have h0 : (n : ZMod v) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff, sub_self]
        exact Finset.mem_insert_self 0 {1, 3}
      have h1 : ((n + 1 : ℕ) : ZMod v) ∈ l := by
        rw [Configuration.CyclicLine.mem_iff]
        have hsub : ((n + 1 : ℕ) : ZMod v) - (n : ZMod v) = 1 := by push_cast; ring
        rw [hsub]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {3})
      exact ih.trans ((Configuration.leviGraph_adj_inl_inr.mpr h0).reachable.trans
        (Configuration.leviGraph_adj_inr_inl.mpr h1).reachable)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun u ↦ ?_⟩
  rcases u with p | l
  · simpa using hreach_nat (ZMod.val p)
  · have hl : l.shift ∈ l := by
      rw [Configuration.CyclicLine.mem_iff, sub_self]
      exact Finset.mem_insert_self 0 {1, 3}
    have hrl : G.Reachable (Sum.inl (0 : ZMod v)) (Sum.inl l.shift) := by
      simpa using hreach_nat (ZMod.val l.shift)
    exact hrl.trans (Configuration.leviGraph_adj_inl_inr.mpr hl).reachable

/-- Attainment of `T(v) = maxTriangleCount v`: for every `v ≥ 7`, there exists a connected
symmetric configuration `v_3` on `v` points with `triangleCount P L = maxTriangleCount v`. -/
theorem maxTriangleCount_attained {v : ℕ} (hv : 7 ≤ v) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ∀ p : P, ∀ l : L, Decidable (p ∈ l)),
      Fintype.card P = v ∧ Configuration.PartialLinear P L ∧
      Configuration.IsSymmetricConfig P L 3 ∧ (Configuration.leviGraph P L).Connected ∧
      triangleCount P L = maxTriangleCount v := by
  have : NeZero v := ⟨by omega⟩
  let D : Finset (ZMod v) := {0, 1, 3}
  have hcard : D.card = 3 := cyclic013_card hv
  have hSym : Configuration.IsSymmetricConfig (ZMod v) (Configuration.CyclicLine v D) 3 :=
    { pointCount_eq := fun l ↦ (Configuration.CyclicLine.pointCount_eq D l).trans hcard
      lineCount_eq := fun p ↦ (Configuration.CyclicLine.lineCount_eq D p).trans hcard }
  have hne : (achievableTriangleCounts v).Nonempty :=
    ⟨triangleCount (ZMod v) (Configuration.CyclicLine v D),
      ZMod v, Configuration.CyclicLine v D, inferInstance, inferInstance, inferInstance,
      inferInstance, ZMod.card v, cyclic013_partialLinear hv, hSym, cyclic013_connected hv, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_achievableTriangleCounts v)

/-- Exact fragment and triangle counts for the Fano plane `7_3` (`(ZMod 7, FanoCyclicLine)`):
`v = 7`, `t = 28 = maxTriangleCount 7 = 4 * 7`, `b₁ = b₂ = b₄ = 0`, `b₃ = 7`, `b₅ = 28`. -/
theorem fanoCyclic_counts :
    IsConnectedSymmetricConfig (ZMod 7) Configuration.FanoCyclicLine ∧
    Fintype.card (ZMod 7) = 7 ∧
    triangleCount (ZMod 7) Configuration.FanoCyclicLine = 28 ∧
    maxTriangleCount 7 = 28 ∧
    fragCountB1 (ZMod 7) Configuration.FanoCyclicLine = 0 ∧
    fragCountB2 (ZMod 7) Configuration.FanoCyclicLine = 0 ∧
    fragCountB3 (ZMod 7) Configuration.FanoCyclicLine = 7 ∧
    fragCountB4 (ZMod 7) Configuration.FanoCyclicLine = 0 ∧
    fragCountB5 (ZMod 7) Configuration.FanoCyclicLine = 28 := by
  let instPP := Configuration.instProjectivePlaneFanoCyclic
  have hPL : Configuration.PartialLinear (ZMod 7) Configuration.FanoCyclicLine :=
    ⟨instPP.eq_or_eq⟩
  have hSym : Configuration.IsSymmetricConfig (ZMod 7) Configuration.FanoCyclicLine 3 :=
    { pointCount_eq := fun l ↦
        (@Configuration.ProjectivePlane.pointCount_eq _ _ _ instPP _ _ l).trans
          (by rw [Configuration.order_fanoCyclic])
      lineCount_eq := fun p ↦
        (@Configuration.ProjectivePlane.lineCount_eq _ _ _ instPP _ _ p).trans
          (by rw [Configuration.order_fanoCyclic]) }
  have hConn : (Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine).Connected :=
    @Configuration.ProjectivePlane.connected_leviGraph _ _ _ instPP
  have hconn : IsConnectedSymmetricConfig (ZMod 7) Configuration.FanoCyclicLine :=
    ⟨hPL, hSym, hConn⟩
  let tFano := triangleCount (ZMod 7) Configuration.FanoCyclicLine
  let vFano := Fintype.card (ZMod 7)
  have hv7 : vFano = 7 := ZMod.card 7
  have hb3 : fragCountB3 (ZMod 7) Configuration.FanoCyclicLine = vFano :=
    @fragCountB3_eq (ZMod 7) Configuration.FanoCyclicLine
      inferInstance inferInstance inferInstance inferInstance hPL hSym.toIsPointRegular
  have hb4 : fragCountB4 (ZMod 7) Configuration.FanoCyclicLine + 3 * tFano = 12 * vFano :=
    @fragCountB4_add_three_mul_triangleCount
      (ZMod 7) Configuration.FanoCyclicLine
      inferInstance inferInstance inferInstance inferInstance hPL hSym
  have hb2 : fragCountB2 (ZMod 7) Configuration.FanoCyclicLine + 33 * vFano =
      3 * vFano * vFano + 3 * tFano :=
    @fragCountB2_add (ZMod 7) Configuration.FanoCyclicLine
      inferInstance inferInstance inferInstance inferInstance hPL hSym
  rw [hv7] at hb3 hb4 hb2
  have ht : tFano = 28 := by omega
  have hb4_zero : fragCountB4 (ZMod 7) Configuration.FanoCyclicLine = 0 := by omega
  have hb2_zero : fragCountB2 (ZMod 7) Configuration.FanoCyclicLine = 0 := by omega
  have hb5 : fragCountB5 (ZMod 7) Configuration.FanoCyclicLine = 28 := ht
  have hb1 : fragCountB1 (ZMod 7) Configuration.FanoCyclicLine = 0 := by
    have h : 6 * fragCountB1 (ZMod 7) Configuration.FanoCyclicLine + 21 * vFano ^ 2 + 6 * tFano =
        vFano ^ 3 + 122 * vFano :=
      @fragCountB1_add (ZMod 7) Configuration.FanoCyclicLine
        inferInstance inferInstance inferInstance inferInstance hPL hSym
    rw [hv7] at h
    omega
  have hmax : maxTriangleCount 7 = 28 := by
    refine le_antisymm (by simpa using maxTriangleCount_le_four_mul 7) ?_
    have hle : tFano ≤ maxTriangleCount vFano :=
      @triangleCount_le_maxTriangleCount
        (ZMod 7) Configuration.FanoCyclicLine
        inferInstance inferInstance inferInstance inferInstance hPL hSym hConn
    simpa only [ht, hv7] using hle
  exact ⟨hconn, hv7, ht, hmax, hb1, hb2_zero, hb3, hb4_zero, hb5⟩

end MaxTrianglesAndFano

end Papers.arxiv_2108_06795

end
