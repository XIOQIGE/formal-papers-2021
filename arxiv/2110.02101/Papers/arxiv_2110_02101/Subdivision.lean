module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2110_02101.Examples
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Edge-Regularity and Pseudo Strong Regularity of the Subdivision Graph

Formalization of Section 10 ("Subdivision graph") of Jeepamol J. Palathingal, Aparna Lakshmanan S.,
and Greg Markowsky, *The transformation of edge-regular and pseudo strongly regular graphs under
graph operations* (`arXiv:2110.02101`), under standard Lean axioms.

## Main declarations

- **Basic invariants of `G.oneSubdivision`**: `card_oneSubdivVertex`,
  `two_mul_card_edgeSet_of_isRegularOfDegree`, `card_edgeSet_of_isRegularOfDegree_two`,
  `card_oneSubdivVertex_of_isRegularOfDegree_two`, `oneSubdivision_degree_inl`,
  `oneSubdivision_degree_inr`, `cliqueFree_three_oneSubdivision`,
  `card_commonNeighbors_oneSubdivision_of_adj`, `isRegularOfDegree_two_oneSubdivision_iff`,
  `isRegularOfDegree_oneSubdivision_iff_of_ne_bot`, `botOneSubdivisionIso`.
- **2-regular graphs as disjoint unions of cycles**:
  `degree_toSimpleGraph`, `isRegularOfDegree_two_connected_iff_iso_cycleGraph`,
  `isRegularOfDegree_two_iff_forall_connectedComponent_iso_cycleGraph`.
- **Edge-regularity of the subdivision graph**:
  `isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two`,
  `isEdgeRegularWith_oneSubdivision_of_isEdgeRegularWith`,
  `isEdgeRegular_oneSubdivision_iff_of_ne_bot`,
  `isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot`,
  `isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos`,
  `isEdgeRegular_oneSubdivision_iff_cycles_of_isEdgeRegularWith_pos`,
  `isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith`,
  `isEdgeRegularWith_oneSubdivision_bot_fin`, `isEdgeRegularWith_oneSubdivision_bot_fin_two`.
- **Non-pseudo-strong-regularity and errata**:
  `not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot`,
  `not_isPseudoStronglyRegular_oneSubdivision_of_isEdgeRegularWith_pos`,
  `not_isPseudoStronglyRegular_oneSubdivision_of_isPseudoSRGWith_pos`,
  `isPseudoSRGWith_oneSubdivision_bot_fin`, `isPseudoStronglyRegular_oneSubdivision_bot_fin_two`,
  `isPseudoSRGWith_cycleGraph_three`, `isPseudoSRGWith_cycleGraph_four`,
  `isPseudoSRGWith_two_cycleGraph_three`.
- **Positive subdivision witnesses**: `oneSubdivisionCycleGraphIso`,
  `oneSubdivision_cycleGraph_five_iso`, `isEdgeRegularWith_oneSubdivision_cycleGraph_five`,
  `isEdgeRegularWith_oneSubdivision_cycleGraph_three_sum_four`,
  `not_isEdgeRegular_cycleGraph_three_sum_four`.

## Source correspondence

From `main.tex`, Section 10 (lines 286–298):
- Subdivision graph definition (line 288): reused from `SimpleGraph.oneSubdivision` in
  `PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph`.
- First theorem of Section 10 (lines 290–292):
  `isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos`,
  `isEdgeRegular_oneSubdivision_iff_cycles_of_isEdgeRegularWith_pos`,
  `isEdgeRegularWith_oneSubdivision_of_isEdgeRegularWith`, and sharp parameter-free forms
  `isEdgeRegular_oneSubdivision_iff_of_ne_bot` and
  `isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot`.
- Non-pseudo-strong-regularity claim (line 297):
  `not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot` and positive-degree corollaries.

## Formalization Notes

See `README.md#formalization-notes` for source documentation:
- For `G = ⊥` on `Fin n` (`0 < n`), `G` is `(n, 0, 0)`-edge-regular and `G.oneSubdivision` is
  isomorphic to `⊥ : SimpleGraph (Fin n)` (`botOneSubdivisionIso`), hence `(n, 0, 0)`-edge-regular
  and `(n, 0, 0)`-pseudo strongly regular (`isEdgeRegularWith_oneSubdivision_bot_fin`,
  `isPseudoSRGWith_oneSubdivision_bot_fin`). Requiring `0 < k` (equivalently `G ≠ ⊥`) makes both
  Section 10 statements exact.
- The proof prose on line 297 states that among disjoint unions of cycles, only `C₅` is pseudo
  strongly regular. In fact `C₃` (`(3, 2, 0)`-PSRG), `C₄` (`(4, 2, 2)`-PSRG), and `C₃ ⊕g C₃`
  (`(6, 2, 0)`-PSRG) are also `2`-regular pseudo strongly regular graphs
  (`isPseudoSRGWith_cycleGraph_three`, `isPseudoSRGWith_cycleGraph_four`,
  `isPseudoSRGWith_two_cycleGraph_three`).
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Basic Invariants of the 1-Subdivision -/

section SubdivisionBasics

/-- Every `1`-subdivision `G.oneSubdivision` is triangle-free. -/
theorem cliqueFree_three_oneSubdivision {V : Type*} (G : SimpleGraph V) :
    G.oneSubdivision.CliqueFree 3 :=
  (isBipartite_oneSubdivision G).cliqueFree (by decide : 2 < 3)

/-- Any pair of adjacent vertices in `G.oneSubdivision` has `0` common neighbors. -/
theorem card_commonNeighbors_oneSubdivision_of_adj {V : Type*} {G : SimpleGraph V}
    {x y : G.OneSubdivVertex} [Fintype (G.oneSubdivision.commonNeighbors x y)]
    (hxy : G.oneSubdivision.Adj x y) :
    Fintype.card (G.oneSubdivision.commonNeighbors x y) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨z, hzx, hzy⟩ ↦ ?_⟩
  rw [mem_neighborSet] at hzx hzy
  rcases x with u | e <;> rcases y with v | e' <;> rcases z with w | e'' <;>
    first
      | exact oneSubdivision_adj_inl_inl hxy
      | exact oneSubdivision_adj_inr_inr hxy
      | exact oneSubdivision_adj_inl_inl hzx
      | exact oneSubdivision_adj_inr_inr hzx
      | exact oneSubdivision_adj_inl_inl hzy
      | exact oneSubdivision_adj_inr_inr hzy

variable {V : Type*} [Fintype V]

/-- The vertex count of `G.oneSubdivision` equals `Fintype.card V + Fintype.card G.edgeSet`. -/
theorem card_oneSubdivVertex (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card G.OneSubdivVertex = Fintype.card V + Fintype.card G.edgeSet := by
  have eqv : G.OneSubdivVertex ≃ V ⊕ G.edgeSet := Equiv.refl _
  rw [Fintype.card_congr eqv]
  convert Fintype.card_sum

/-- In a finite `k`-regular graph, `2 * Fintype.card G.edgeSet = k * Fintype.card V`. -/
theorem two_mul_card_edgeSet_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * Fintype.card G.edgeSet = k * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ _v : V, k = k * Fintype.card V := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun v _ ↦ hreg v, hconst, G.edgeFinset_card] at hsum
  exact hsum.symm

/-- In a finite `2`-regular graph, the number of edges equals the number of vertices. -/
theorem card_edgeSet_of_isRegularOfDegree_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) : Fintype.card G.edgeSet = Fintype.card V := by
  have h := two_mul_card_edgeSet_of_isRegularOfDegree hreg
  omega

/-- For any finite `2`-regular graph `G`, `G.oneSubdivision` has `2 * Fintype.card V` vertices. -/
theorem card_oneSubdivVertex_of_isRegularOfDegree_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) :
    Fintype.card G.OneSubdivVertex = 2 * Fintype.card V := by
  rw [card_oneSubdivVertex, card_edgeSet_of_isRegularOfDegree_two hreg, two_mul]

/-- In a finite `k`-regular graph `G`, `2 * Fintype.card G.OneSubdivVertex = (2 + k) * |V|`. -/
theorem two_mul_card_oneSubdivVertex_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * Fintype.card G.OneSubdivVertex = (2 + k) * Fintype.card V := by
  rw [card_oneSubdivVertex, mul_add, two_mul_card_edgeSet_of_isRegularOfDegree hreg, add_mul]

variable [DecidableEq V]

/-- Every original vertex `.inl v` in `G.oneSubdivision` has the same degree as in `G`. -/
theorem oneSubdivision_degree_inl {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    G.oneSubdivision.degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_incidenceSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl _, h => False.elim h
        | .inr e, he => ⟨e.1, e.2, he⟩
      invFun := fun ⟨s, hs, hvs⟩ ↦ ⟨.inr ⟨s, hs⟩, hvs⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | e
        · exact False.elim hx
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Every edge-subdivision vertex `.inr e` in `G.oneSubdivision` has degree `2`. -/
theorem oneSubdivision_degree_inr (G : SimpleGraph V) (e : G.edgeSet) :
    G.oneSubdivision.degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree]
  have eqv : G.oneSubdivision.neighborSet (.inr e) ≃ (e : Sym2 V).toFinset :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl v, hv => ⟨v, Sym2.mem_toFinset.mpr hv⟩
        | .inr _, h => False.elim h
      invFun := fun ⟨v, hv⟩ ↦ ⟨.inl v, Sym2.mem_toFinset.mp hv⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with v | e'
        · rfl
        · exact False.elim hx
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe]
  exact Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)

/-- `G.oneSubdivision` is `2`-regular if and only if `G` is `2`-regular. -/
theorem isRegularOfDegree_two_oneSubdivision_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.oneSubdivision.IsRegularOfDegree 2 ↔ G.IsRegularOfDegree 2 := by
  refine ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · rw [← oneSubdivision_degree_inl v]
    exact h (.inl v)
  · rcases x with v | e
    · rw [oneSubdivision_degree_inl, h v]
    · exact oneSubdivision_degree_inr G e

/-- If `G ≠ ⊥`, then `G.oneSubdivision` is `k'`-regular if and only if `k' = 2` and `G` is
`2`-regular. -/
theorem isRegularOfDegree_oneSubdivision_iff_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G ≠ ⊥) (k' : ℕ) :
    G.oneSubdivision.IsRegularOfDegree k' ↔ k' = 2 ∧ G.IsRegularOfDegree 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hk', h⟩ ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne
    have hk' : k' = 2 := by
      have hdeg := h (.inr ⟨s(u, v), huv⟩)
      rw [oneSubdivision_degree_inr] at hdeg
      exact hdeg.symm
    subst hk'
    exact ⟨rfl, isRegularOfDegree_two_oneSubdivision_iff.mp h⟩
  · subst hk'
    exact isRegularOfDegree_two_oneSubdivision_iff.mpr h

/-- If `G ≠ ⊥`, then `G.oneSubdivision` is regular (of some degree) if and only if `G` is
`2`-regular. -/
theorem exists_isRegularOfDegree_oneSubdivision_iff_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G ≠ ⊥) :
    (∃ k', G.oneSubdivision.IsRegularOfDegree k') ↔ G.IsRegularOfDegree 2 := by
  refine ⟨fun ⟨k', hk'⟩ ↦ ?_, fun h ↦ ⟨2, isRegularOfDegree_two_oneSubdivision_iff.mpr h⟩⟩
  exact ((isRegularOfDegree_oneSubdivision_iff_of_ne_bot hne k').mp hk').2

/-- For a nonempty `k`-regular graph `G`, `G.oneSubdivision` is `k'`-regular if and only if
`k = 0 ∧ k' = 0` or `k = 2 ∧ k' = 2`. -/
theorem isRegularOfDegree_oneSubdivision_iff_of_isRegularOfDegree [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (k' : ℕ) :
    G.oneSubdivision.IsRegularOfDegree k' ↔ (k = 0 ∧ k' = 0) ∨ (k = 2 ∧ k' = 2) := by
  by_cases hk : k = 0
  · subst hk
    have hbot : G = ⊥ := by
      ext u v
      refine ⟨fun huv ↦ ?_, False.elim⟩
      have hpos : 0 < G.degree u := huv.degree_pos_left
      rw [hreg u] at hpos
      omega
    have hemp : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      rw [hbot, edgeSet_bot] at he
      exact he⟩
    refine ⟨fun h ↦ Or.inl ⟨rfl, ?_⟩, ?_⟩
    · obtain ⟨v⟩ := ‹Nonempty V›
      have hv := h (.inl v)
      rw [oneSubdivision_degree_inl, hreg v] at hv
      exact hv.symm
    · rintro (⟨_, rfl⟩ | ⟨h02, _⟩)
      · rintro (v | e)
        · rw [oneSubdivision_degree_inl, hreg v]
        · exact hemp.elim e
      · omega
  · have hne : G ≠ ⊥ := by
      obtain ⟨v⟩ := ‹Nonempty V›
      have hpos : 0 < G.degree v := by rw [hreg v]; omega
      obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
      exact ne_bot_iff_exists_adj.mpr ⟨v, w, hvw⟩
    rw [isRegularOfDegree_oneSubdivision_iff_of_ne_bot hne k']
    obtain ⟨v⟩ := ‹Nonempty V›
    constructor
    · rintro ⟨rfl, h2⟩
      exact Or.inr ⟨(hreg v).symm.trans (h2 v), rfl⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩)
      · contradiction
      · exact ⟨rfl, hreg⟩

end SubdivisionBasics

/-- The `1`-subdivision of an edgeless graph `⊥ : SimpleGraph V` is isomorphic to `⊥`. -/
def botOneSubdivisionIso (V : Type*) :
    (⊥ : SimpleGraph V).oneSubdivision ≃g (⊥ : SimpleGraph V) where
  toFun
    | .inl v => v
    | .inr ⟨e, he⟩ => False.elim (by
        rw [edgeSet_bot] at he
        exact he)
  invFun v := .inl v
  left_inv x := by
    rcases x with v | ⟨e, he⟩
    · rfl
    · exfalso
      rw [edgeSet_bot] at he
      exact he
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e, he⟩
    · rcases y with v | ⟨e', he'⟩
      · exact Iff.rfl
      · exfalso
        rw [edgeSet_bot] at he'
        exact he'
    · exfalso
      rw [edgeSet_bot] at he
      exact he

/-! ### 2. Disjoint Union of Cycles Characterization of Finite 2-Regular Graphs -/

section TwoRegularCycles

/-- The degree of a vertex `v` in its connected component graph `c.toSimpleGraph` equals its
degree in `G`. -/
theorem degree_toSimpleGraph {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (v : c)
    [Fintype (c.toSimpleGraph.neighborSet v)] [Fintype (G.neighborSet v.1)] :
    c.toSimpleGraph.degree v = G.degree v.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, c.mem_supp_of_adj_mem_supp v.2 hw⟩, hw⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma cycleGraph_degree_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact connected_cycleGraph_add_one (n := m + 2)

private lemma cycleGraph_adj_iff_pathGraph_adj_or {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔
      (pathGraph n).Adj a b ∨ (a.1 = 0 ∧ b.1 = n - 1) ∨ (a.1 = n - 1 ∧ b.1 = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cycleGraph_adj, pathGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  have h1 : (1 : Fin (m + 3)).1 = 1 := Fin.val_one (m + 1)
  have hsucc : ∀ x y : Fin (m + 3),
      x = y + 1 ↔ (y.1 + 1 = x.1 ∨ (y.1 = m + 2 ∧ x.1 = 0)) := fun x y ↦ by
    rw [Fin.ext_iff, Fin.val_add, h1]
    have hx := x.isLt
    have hy := y.isLt
    by_cases hyl : y.1 + 1 < m + 3
    · rw [Nat.mod_eq_of_lt hyl]
      omega
    · have hym : y.1 = m + 2 := by omega
      rw [hym, Nat.mod_self]
      omega
  rw [hsucc a b, hsucc b a]
  change (b.1 + 1 = a.1 ∨ (b.1 = m + 2 ∧ a.1 = 0)) ∨
      (a.1 + 1 = b.1 ∨ (a.1 = m + 2 ∧ b.1 = 0)) ↔
    (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∨
      (a.1 = 0 ∧ b.1 = m + 2) ∨ (a.1 = m + 2 ∧ b.1 = 0)
  constructor
  · rintro ((h | ⟨hb, ha⟩) | (h | ⟨ha, hb⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
  · rintro ((h | h) | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inr ⟨ha, hb⟩)

private lemma eq_zero_or_eq_sub_one_of_pathGraph_degree_eq_one {n : ℕ} (hn : 2 ≤ n)
    {i : Fin n} (hdeg : (pathGraph n).degree i = 1) : i.1 = 0 ∨ i.1 = n - 1 := by
  by_contra hnot
  push Not at hnot
  have hi : i.1 < n := i.isLt
  have hi1 : 0 < i.1 := Nat.pos_of_ne_zero hnot.1
  have hi2 : i.1 + 1 < n := by omega
  let a : Fin n := ⟨i.1 - 1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, hi2⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change i.1 - 1 = i.1 + 1 at hv
    omega
  have ha : a ∈ (pathGraph n).neighborFinset i := by
    rw [mem_neighborFinset, pathGraph_adj]
    right
    change (i.1 - 1) + 1 = i.1
    omega
  have hb : b ∈ (pathGraph n).neighborFinset i := by
    rw [mem_neighborFinset, pathGraph_adj]
    left
    change i.1 + 1 = i.1 + 1
    rfl
  have hsub : ({a, b} : Finset (Fin n)) ⊆ (pathGraph n).neighborFinset i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hdeg] at hle
  omega

private lemma neighborFinset_deleteEdges_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨huy, hne⟩
    refine ⟨?_, huy⟩
    rintro rfl
    exact hne rfl
  · rintro ⟨hyv, huy⟩
    refine ⟨huy, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨huv', _⟩
    · exact hyv rfl
    · exact huv.ne huv'

private lemma neighborFinset_deleteEdges_endpoint_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hvy, hne⟩
    refine ⟨?_, hvy⟩
    rintro rfl
    exact hne Sym2.eq_swap
  · rintro ⟨hyu, hvy⟩
    refine ⟨hvy, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvu, _⟩ | ⟨_, rfl⟩
    · exact huv.ne hvu.symm
    · exact hyu rfl

private lemma neighborFinset_deleteEdges_other {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (G.deleteEdges {s(u, v)}).neighborFinset x = G.neighborFinset x := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hxy ↦ ⟨hxy, fun heq ↦ ?_⟩⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hxu rfl
  · exact hxv rfl

/-- A finite simple graph `G` is connected and `2`-regular if and only if `3 ≤ Fintype.card V`
and `G` is isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem isRegularOfDegree_two_connected_iff_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.Connected ∧ G.IsRegularOfDegree 2 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V)) ∧ 3 ≤ Fintype.card V := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hconn, hreg⟩
    classical
    obtain ⟨v₀⟩ := hconn.nonempty
    have hcard3 : 3 ≤ Fintype.card V := by
      have hlt := G.degree_lt_card_verts v₀
      rw [hreg v₀] at hlt
      omega
    have hpos : 0 < G.degree v₀ := by rw [hreg v₀]; omega
    obtain ⟨v₁, hv₀₁⟩ := (G.degree_pos_iff_exists_adj v₀).mp hpos
    have hne01 : v₀ ≠ v₁ := hv₀₁.ne
    let T : SimpleGraph V := G.deleteEdges {s(v₀, v₁)}
    have hT_v0 : T.degree v₀ = 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_endpoint hv₀₁,
        Finset.card_erase_of_mem ((mem_neighborFinset G v₀ v₁).mpr hv₀₁),
        card_neighborFinset_eq_degree, hreg v₀]
    have hT_v1 : T.degree v₁ = 1 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_endpoint_right hv₀₁,
        Finset.card_erase_of_mem ((mem_neighborFinset G v₁ v₀).mpr hv₀₁.symm),
        card_neighborFinset_eq_degree, hreg v₁]
    have hT_other : ∀ x : V, x ≠ v₀ → x ≠ v₁ → T.degree x = 2 := fun x hx0 hx1 ↦ by
      rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_other hx0 hx1,
        card_neighborFinset_eq_degree, hreg x]
    have hT_deg_le : ∀ x : V, T.degree x ≤ 2 := fun x ↦ by
      by_cases hx0 : x = v₀
      · subst hx0; rw [hT_v0]; decide
      · by_cases hx1 : x = v₁
        · subst hx1; rw [hT_v1]; decide
        · rw [hT_other x hx0 hx1]
    have hnotbr : ¬ G.IsBridge s(v₀, v₁) := by
      intro hbr
      rw [isBridge_iff] at hbr
      let C₀ : T.ConnectedComponent := T.connectedComponentMk v₀
      have hv₀_mem : v₀ ∈ C₀.supp := rfl
      have hv₁_notMem : v₁ ∉ C₀.supp := fun hmem ↦ hbr (ConnectedComponent.exact hmem).symm
      have _ : Fintype C₀ := Fintype.ofFinite C₀
      let K := C₀.toSimpleGraph
      have heven := K.even_card_odd_degree_vertices
      have hfilt : (Finset.univ.filter fun u : C₀ ↦ Odd (K.degree u)) =
          {⟨v₀, hv₀_mem⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
        rw [degree_toSimpleGraph C₀ u]
        by_cases hu0 : u.1 = v₀
        · rw [hu0, hT_v0]
          exact iff_of_true (by decide) rfl
        · have hu1 : u.1 ≠ v₁ := fun heq ↦ hv₁_notMem (heq ▸ u.2)
          rw [hT_other u.1 hu0 hu1]
          exact iff_of_false (by decide) hu0
      rw [hfilt, Finset.card_singleton] at heven
      exact absurd heven (by decide)
    have hTconn : T.Connected :=
      hconn.preconnected.connected_deleteEdges_of_not_isBridge hnotbr
    have hTcard_edge : Nat.card T.edgeSet + 1 = Nat.card V := by
      have hsum := T.sum_degrees_eq_twice_card_edges
      have hpt : ∀ x : V,
          T.degree x + (if x = v₀ then 1 else 0) + (if x = v₁ then 1 else 0) = 2 := fun x ↦ by
        by_cases hx0 : x = v₀
        · subst hx0; simp [hT_v0, hne01]
        · by_cases hx1 : x = v₁
          · subst hx1; simp [hT_v1, hne01.symm]
          · simp [hT_other x hx0 hx1, hx0, hx1]
      have hsum2 : (∑ x : V, (T.degree x + (if x = v₀ then 1 else 0) +
          (if x = v₁ then 1 else 0))) = 2 * Fintype.card V := by
        rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', hsum] at hsum2
      simp only [Finset.mem_univ, ite_true] at hsum2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, T.card_edgeSet]
      omega
    have hTtree : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hTconn, hTcard_edge⟩
    obtain ⟨φ⟩ := hTtree.nonempty_iso_pathGraph_of_degree_le_two hT_deg_le
    have hdeg0 : (pathGraph (Fintype.card V)).degree (φ v₀) = 1 := by
      rw [φ.degree_eq v₀, hT_v0]
    have hdeg1 : (pathGraph (Fintype.card V)).degree (φ v₁) = 1 := by
      rw [φ.degree_eq v₁, hT_v1]
    have hend0 := eq_zero_or_eq_sub_one_of_pathGraph_degree_eq_one (by omega) hdeg0
    have hend1 := eq_zero_or_eq_sub_one_of_pathGraph_degree_eq_one (by omega) hdeg1
    have hphi_ne : (φ v₀).1 ≠ (φ v₁).1 := fun heq ↦ hne01 (φ.injective (Fin.ext heq))
    have hend_iff : ∀ x y : V,
        (((φ x).1 = 0 ∧ (φ y).1 = Fintype.card V - 1) ∨
          ((φ x).1 = Fintype.card V - 1 ∧ (φ y).1 = 0)) ↔ s(x, y) = s(v₀, v₁) := by
      intro x y
      rw [Sym2.eq_iff]
      rcases hend0 with h00 | h0n <;> rcases hend1 with h10 | h1n
      · exact False.elim (hphi_ne (h00.trans h10.symm))
      · constructor
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · exact Or.inl ⟨φ.injective (Fin.ext (hx.trans h00.symm)),
              φ.injective (Fin.ext (hy.trans h1n.symm))⟩
          · exact Or.inr ⟨φ.injective (Fin.ext (hx.trans h1n.symm)),
              φ.injective (Fin.ext (hy.trans h00.symm))⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨h00, h1n⟩
          · exact Or.inr ⟨h1n, h00⟩
      · constructor
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · exact Or.inr ⟨φ.injective (Fin.ext (hx.trans h10.symm)),
              φ.injective (Fin.ext (hy.trans h0n.symm))⟩
          · exact Or.inl ⟨φ.injective (Fin.ext (hx.trans h0n.symm)),
              φ.injective (Fin.ext (hy.trans h10.symm))⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr ⟨h0n, h10⟩
          · exact Or.inl ⟨h10, h0n⟩
      · exact False.elim (hphi_ne (h0n.trans h1n.symm))
    refine ⟨⟨{ toEquiv := φ.toEquiv, map_rel_iff' := ?_ }⟩, hcard3⟩
    intro x y
    change (cycleGraph (Fintype.card V)).Adj (φ x) (φ y) ↔ G.Adj x y
    rw [cycleGraph_adj_iff_pathGraph_adj_or hcard3, φ.map_adj_iff, hend_iff x y]
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hadj, _⟩ | heq)
      · exact hadj
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv₀₁
        · exact hv₀₁.symm
    · intro hadj
      by_cases heq : s(x, y) = s(v₀, v₁)
      · exact Or.inr heq
      · exact Or.inl ⟨hadj, heq⟩
  · rintro ⟨⟨φ⟩, hcard3⟩
    refine ⟨φ.connected_iff.mpr (connected_cycleGraph_of_three_le hcard3), fun v ↦ ?_⟩
    rw [← φ.degree_eq v, cycleGraph_degree_of_three_le hcard3]

/-- Disjoint-union-of-cycles characterization of finite `2`-regular graphs: a finite simple graph
`G` is `2`-regular if and only if every connected component of `G` is isomorphic to a cycle graph
on at least `3` vertices. -/
theorem isRegularOfDegree_two_iff_forall_connectedComponent_iso_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsRegularOfDegree 2 ↔
      ∀ c : G.ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g cycleGraph c.supp.ncard) ∧ 3 ≤ c.supp.ncard := by
  classical
  constructor
  · intro hreg c
    have _ : Fintype c := Fintype.ofFinite c
    have hnc : c.supp.ncard = Fintype.card c := by
      rw [c.ncard_supp, Nat.card_eq_fintype_card]
    rw [hnc]
    have hcreg : c.toSimpleGraph.IsRegularOfDegree 2 := fun v ↦ by
      rw [degree_toSimpleGraph c v]
      exact hreg v.1
    exact isRegularOfDegree_two_connected_iff_iso_cycleGraph.mp
      ⟨c.connected_toSimpleGraph, hcreg⟩
  · intro hc v
    let c := G.connectedComponentMk v
    have _ : Fintype c := Fintype.ofFinite c
    have hnc : c.supp.ncard = Fintype.card c := by
      rw [c.ncard_supp, Nat.card_eq_fintype_card]
    obtain ⟨hiso, hcard3⟩ := hc c
    rw [hnc] at hiso hcard3
    have hcreg := (isRegularOfDegree_two_connected_iff_iso_cycleGraph.mpr ⟨hiso, hcard3⟩).2
    rw [← degree_toSimpleGraph c ⟨v, rfl⟩]
    exact hcreg ⟨v, rfl⟩

/-- Every vertex in a disjoint sum `G₁ ⊕g G₂` coming from `G₁` has the same degree as in `G₁`. -/
theorem degree_sum_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (v : V₁) [Fintype ((G₁ ⊕g G₂).neighborSet (.inl v))] [Fintype (G₁.neighborSet v)] :
    (G₁ ⊕g G₂).degree (.inl v) = G₁.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl u, hu => ⟨u, hu⟩
        | .inr w, h => False.elim (not_adj_sum_inl_inr v w ((mem_neighborSet _ _ _).mp h))
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | w
        · rfl
        · exact False.elim (not_adj_sum_inl_inr v w ((mem_neighborSet _ _ _).mp hx))
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Every vertex in a disjoint sum `G₁ ⊕g G₂` coming from `G₂` has the same degree as in `G₂`. -/
theorem degree_sum_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (w : V₂) [Fintype ((G₁ ⊕g G₂).neighborSet (.inr w))] [Fintype (G₂.neighborSet w)] :
    (G₁ ⊕g G₂).degree (.inr w) = G₂.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl v, h =>
            False.elim (not_adj_sum_inl_inr v w (((mem_neighborSet _ _ _).mp h).symm))
        | .inr u, hu => ⟨u, hu⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inr u, hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with v | w'
        · exact False.elim (not_adj_sum_inl_inr v w (((mem_neighborSet _ _ _).mp hx).symm))
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The disjoint union of two `k`-regular graphs is `k`-regular. -/
theorem isRegularOfDegree_sum {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] [(G₁ ⊕g G₂).LocallyFinite]
    {k : ℕ} (h₁ : G₁.IsRegularOfDegree k) (h₂ : G₂.IsRegularOfDegree k) :
    (G₁ ⊕g G₂).IsRegularOfDegree k := by
  rintro (v | w)
  · rw [degree_sum_inl, h₁ v]
  · rw [degree_sum_inr, h₂ w]

/-- Common neighbors of `.inl u` and `.inl v` in `G₁ ⊕g G₂` are in bijection with common
neighbors of `u` and `v` in `G₁`. -/
theorem card_commonNeighbors_sum_inl_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u v : V₁)
    [Fintype ((G₁ ⊕g G₂).commonNeighbors (.inl u) (.inl v))]
    [Fintype (G₁.commonNeighbors u v)] :
    Fintype.card ((G₁ ⊕g G₂).commonNeighbors (.inl u) (.inl v)) =
      Fintype.card (G₁.commonNeighbors u v) := by
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hxu, hxv⟩ ↦ match x, hxu, hxv with
        | .inl w, hwu, hwv => ⟨w, hwu, hwv⟩
        | .inr z, hzu, _ =>
            False.elim (not_adj_sum_inl_inr u z ((mem_neighborSet _ _ _).mp hzu))
      invFun := fun ⟨w, hwu, hwv⟩ ↦ ⟨.inl w, hwu, hwv⟩
      left_inv := fun ⟨x, hxu, _⟩ ↦ by
        rcases x with w | z
        · rfl
        · exact False.elim (not_adj_sum_inl_inr u z ((mem_neighborSet _ _ _).mp hxu))
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Common neighbors of `.inr u` and `.inr v` in `G₁ ⊕g G₂` are in bijection with common
neighbors of `u` and `v` in `G₂`. -/
theorem card_commonNeighbors_sum_inr_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u v : V₂)
    [Fintype ((G₁ ⊕g G₂).commonNeighbors (.inr u) (.inr v))]
    [Fintype (G₂.commonNeighbors u v)] :
    Fintype.card ((G₁ ⊕g G₂).commonNeighbors (.inr u) (.inr v)) =
      Fintype.card (G₂.commonNeighbors u v) := by
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨x, hxu, hxv⟩ ↦ match x, hxu, hxv with
        | .inl z, hzu, _ =>
            False.elim (not_adj_sum_inl_inr z u (((mem_neighborSet _ _ _).mp hzu).symm))
        | .inr w, hwu, hwv => ⟨w, hwu, hwv⟩
      invFun := fun ⟨w, hwu, hwv⟩ ↦ ⟨.inr w, hwu, hwv⟩
      left_inv := fun ⟨x, hxu, _⟩ ↦ by
        rcases x with z | w
        · exact False.elim (not_adj_sum_inl_inr z u (((mem_neighborSet _ _ _).mp hxu).symm))
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- A vertex `.inl u` and a vertex `.inr w` in `G₁ ⊕g G₂` have `0` common neighbors. -/
theorem card_commonNeighbors_sum_inl_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u : V₁) (w : V₂)
    [Fintype ((G₁ ⊕g G₂).commonNeighbors (.inl u) (.inr w))] :
    Fintype.card ((G₁ ⊕g G₂).commonNeighbors (.inl u) (.inr w)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, hxu, hxw⟩ ↦ ?_⟩
  rcases x with v | z
  · exact not_adj_sum_inl_inr v w (((mem_neighborSet _ _ _).mp hxw).symm)
  · exact not_adj_sum_inl_inr u z ((mem_neighborSet _ _ _).mp hxu)

/-- A vertex `.inr w` and a vertex `.inl u` in `G₁ ⊕g G₂` have `0` common neighbors. -/
theorem card_commonNeighbors_sum_inr_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (w : V₂) (u : V₁)
    [Fintype ((G₁ ⊕g G₂).commonNeighbors (.inr w) (.inl u))] :
    Fintype.card ((G₁ ⊕g G₂).commonNeighbors (.inr w) (.inl u)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, hxw, hxu⟩ ↦ ?_⟩
  rcases x with v | z
  · exact not_adj_sum_inl_inr v w (((mem_neighborSet _ _ _).mp hxw).symm)
  · exact not_adj_sum_inl_inr u z ((mem_neighborSet _ _ _).mp hxu)

end TwoRegularCycles

/-! ### 3. Edge-Regularity of the Subdivision Graph (Section 10, First Theorem) -/

section SubdivisionEdgeRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isEdgeRegularWith_oneSubdivision_of_eq_bot [Nonempty V] {G : SimpleGraph V}
    (hbot : G = ⊥) :
    G.oneSubdivision.IsEdgeRegularWith (Fintype.card V) 0 0 := by
  classical
  have hemp : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    rw [hbot, edgeSet_bot] at he
    exact he⟩
  have hzero : Fintype.card G.edgeSet = 0 := Fintype.card_eq_zero
  have hcard : Fintype.card G.OneSubdivVertex = Fintype.card V := by
    rw [card_oneSubdivVertex, hzero, add_zero]
  have hreg : G.oneSubdivision.IsRegularOfDegree 0 := by
    rintro (v | e)
    · rw [oneSubdivision_degree_inl, ← card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
      rw [mem_neighborSet, hbot] at hw
      exact hw
    · exact hemp.elim e
  exact isEdgeRegularWith_iff.mpr
    ⟨hcard, Fintype.card_pos, hreg, fun _ _ hxy ↦ card_commonNeighbors_oneSubdivision_of_adj hxy⟩

/-- The `1`-subdivision of any nonempty finite `2`-regular graph `G` is edge-regular with
parameters `(2 * Fintype.card V, 2, 0)`. -/
theorem isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    G.oneSubdivision.IsEdgeRegularWith (2 * Fintype.card V) 2 0 := by
  refine isEdgeRegularWith_iff.mpr
    ⟨card_oneSubdivVertex_of_isRegularOfDegree_two hreg,
      Nat.mul_pos (by decide) Fintype.card_pos,
      isRegularOfDegree_two_oneSubdivision_iff.mpr hreg,
      fun _ _ hxy ↦ card_commonNeighbors_oneSubdivision_of_adj hxy⟩

/-- If `G` is `(n, 2, l)`-edge-regular, then `G.oneSubdivision` is `(2 * n, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_oneSubdivision_of_isEdgeRegularWith {G : SimpleGraph V}
    [DecidableRel G.Adj] {n l : ℕ} (h : G.IsEdgeRegularWith n 2 l) :
    G.oneSubdivision.IsEdgeRegularWith (2 * n) 2 0 := by
  have _ : Nonempty V := h.nonempty
  simpa [h.card_eq] using isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two h.regular

/-- For any finite graph `G ≠ ⊥`, `G.oneSubdivision` is edge-regular if and only if `G` is
`2`-regular. -/
theorem isEdgeRegular_oneSubdivision_iff_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G ≠ ⊥) : G.oneSubdivision.IsEdgeRegular ↔ G.IsRegularOfDegree 2 := by
  refine ⟨fun h ↦ ?_, fun hreg ↦ ?_⟩
  · obtain ⟨_, k', _, he⟩ := h
    exact ((isRegularOfDegree_oneSubdivision_iff_of_ne_bot hne k').mp he.regular).2
  · obtain ⟨u, _, _⟩ := ne_bot_iff_exists_adj.mp hne
    have _ : Nonempty V := ⟨u⟩
    exact (isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two hreg).isEdgeRegular

/-- For any finite graph `G ≠ ⊥`, `G.oneSubdivision` is edge-regular if and only if `G` is a
disjoint union of cycles. -/
theorem isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot {G : SimpleGraph V} (hne : G ≠ ⊥) :
    G.oneSubdivision.IsEdgeRegular ↔
      ∀ c : G.ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g cycleGraph c.supp.ncard) ∧ 3 ≤ c.supp.ncard := by
  classical
  exact (isEdgeRegular_oneSubdivision_iff_of_ne_bot hne).trans
    isRegularOfDegree_two_iff_forall_connectedComponent_iso_cycleGraph

/-- If `G` is `(n, k, l)`-edge-regular with `0 < k`, then `G.oneSubdivision` is edge-regular if
and only if `k = 2` (equivalently, `G` is `2`-regular). -/
theorem isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) (hk : 0 < k) :
    G.oneSubdivision.IsEdgeRegular ↔ G.IsRegularOfDegree 2 := by
  obtain ⟨v⟩ := h.nonempty
  have hpos : 0 < G.degree v := by rw [h.degree_eq v]; exact hk
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  exact isEdgeRegular_oneSubdivision_iff_of_ne_bot (ne_bot_iff_exists_adj.mpr ⟨v, w, hvw⟩)

/-- If `G` is `(n, k, l)`-edge-regular with `0 < k`, then `G.oneSubdivision` is edge-regular if
and only if `G` is a disjoint union of cycles. -/
theorem isEdgeRegular_oneSubdivision_iff_cycles_of_isEdgeRegularWith_pos {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) (hk : 0 < k) :
    G.oneSubdivision.IsEdgeRegular ↔
      ∀ c : G.ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g cycleGraph c.supp.ncard) ∧ 3 ≤ c.supp.ncard :=
  (isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos h hk).trans
    isRegularOfDegree_two_iff_forall_connectedComponent_iso_cycleGraph

/-- Exact parameter equivalence for an `(n, k, l)`-edge-regular graph with `0 < k`:
`G.oneSubdivision` is `(N, K, L)`-edge-regular if and only if `k = 2`, `N = 2 * n`, `K = 2`,
and `L = 0`. -/
theorem isEdgeRegularWith_oneSubdivision_iff_of_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l N K L : ℕ} (h : G.IsEdgeRegularWith n k l) (hk : 0 < k) :
    G.oneSubdivision.IsEdgeRegularWith N K L ↔ k = 2 ∧ N = 2 * n ∧ K = 2 ∧ L = 0 := by
  have _ : Nonempty V := h.nonempty
  obtain ⟨v₀⟩ := h.nonempty
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · have h2 := (isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos h hk).mp
      hsub.isEdgeRegular
    have hk2 : k = 2 := by rw [← h.degree_eq v₀, h2 v₀]
    have hpos : 0 < G.degree v₀ := by rw [h.degree_eq v₀]; exact hk
    obtain ⟨w₀, hw₀⟩ := (G.degree_pos_iff_exists_adj v₀).mp hpos
    have hK2 : K = 2 := by
      rw [← hsub.degree_eq (.inr ⟨s(v₀, w₀), hw₀⟩), oneSubdivision_degree_inr]
    have hN : N = 2 * n := by
      rw [← hsub.card_eq, card_oneSubdivVertex_of_isRegularOfDegree_two h2, h.card_eq]
    have hL0 : L = 0 := by
      have hadj : G.oneSubdivision.Adj (.inl v₀) (.inr ⟨s(v₀, w₀), hw₀⟩) :=
        Sym2.mem_mk_left v₀ w₀
      rw [← hsub.card_commonNeighbors_eq hadj,
        card_commonNeighbors_oneSubdivision_of_adj hadj]
    exact ⟨hk2, hN, hK2, hL0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact isEdgeRegularWith_oneSubdivision_of_isEdgeRegularWith h

/-- Sharp characterization without `0 < k`: if `G` is `(n, k, l)`-edge-regular, then
`G.oneSubdivision` is edge-regular if and only if `k = 0` or `k = 2`. -/
theorem isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) :
    G.oneSubdivision.IsEdgeRegular ↔ k = 0 ∨ k = 2 := by
  have _ : Nonempty V := h.nonempty
  by_cases hk : k = 0
  · subst hk
    refine iff_of_true ?_ (Or.inl rfl)
    have hbot : G = ⊥ := by
      ext u v
      refine ⟨fun huv ↦ ?_, False.elim⟩
      have hpos : 0 < G.degree u := huv.degree_pos_left
      rw [h.degree_eq u] at hpos
      omega
    exact (isEdgeRegularWith_oneSubdivision_of_eq_bot hbot).isEdgeRegular
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rw [isEdgeRegular_oneSubdivision_iff_of_isEdgeRegularWith_pos h hkpos]
    obtain ⟨v₀⟩ := h.nonempty
    constructor
    · intro h2
      right
      rw [← h.degree_eq v₀, h2 v₀]
    · rintro (rfl | rfl)
      · contradiction
      · exact h.regular

/-- Sharp characterization without `0 < k`: if `G` is `(n, k, l)`-edge-regular, then
`G.oneSubdivision` is edge-regular if and only if `G = ⊥` or `G` is a disjoint union of
cycles. -/
theorem isEdgeRegular_oneSubdivision_iff_bot_or_cycles {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) :
    G.oneSubdivision.IsEdgeRegular ↔
      G = ⊥ ∨ ∀ c : G.ConnectedComponent,
        Nonempty (c.toSimpleGraph ≃g cycleGraph c.supp.ncard) ∧ 3 ≤ c.supp.ncard := by
  have _ : Nonempty V := h.nonempty
  by_cases hbot : G = ⊥
  · refine iff_of_true ?_ (Or.inl hbot)
    exact (isEdgeRegularWith_oneSubdivision_of_eq_bot hbot).isEdgeRegular
  · rw [isEdgeRegular_oneSubdivision_iff_cycles_of_ne_bot hbot]
    exact ⟨Or.inr, fun hc ↦ hc.elim (fun heq ↦ absurd heq hbot) id⟩

/-- For any `0 < n`, `⊥ : SimpleGraph (Fin n)` is `(n, 0, 0)`-edge-regular. -/
theorem isEdgeRegularWith_bot_fin (n : ℕ) (hn : 0 < n) :
    (⊥ : SimpleGraph (Fin n)).IsEdgeRegularWith n 0 0 :=
  isEdgeRegularWith_iff.mpr
    ⟨Fintype.card_fin n, hn, IsRegularOfDegree.bot, fun _ _ h ↦ False.elim h⟩

/-- Erratum counterexample (`k = 0`): for any `0 < n`, `(⊥ : SimpleGraph (Fin n)).oneSubdivision`
is `(n, 0, 0)`-edge-regular even though `⊥` is not `2`-regular. -/
theorem isEdgeRegularWith_oneSubdivision_bot_fin (n : ℕ) (hn : 0 < n) :
    (⊥ : SimpleGraph (Fin n)).oneSubdivision.IsEdgeRegularWith n 0 0 :=
  (botOneSubdivisionIso (Fin n)).isEdgeRegularWith_iff.mpr (isEdgeRegularWith_bot_fin n hn)

/-- For `0 < n`, `⊥ : SimpleGraph (Fin n)` is not `2`-regular. -/
theorem not_isRegularOfDegree_two_bot_fin (n : ℕ) (hn : 0 < n) :
    ¬ (⊥ : SimpleGraph (Fin n)).IsRegularOfDegree 2 := fun h ↦ by
  have h0 := h ⟨0, hn⟩
  rw [bot_degree] at h0
  omega

/-- Concrete `[Nontrivial]` `k = 0` counterexample to the unqualified first theorem: `⊥` on
`Fin 2` is `(2, 0, 0)`-edge-regular and its `1`-subdivision is `(2, 0, 0)`-edge-regular, yet `⊥`
is not `2`-regular and has components of cardinality `1 < 3`. -/
theorem isEdgeRegularWith_oneSubdivision_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 0 ∧
      (⊥ : SimpleGraph (Fin 2)).oneSubdivision.IsEdgeRegularWith 2 0 0 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 2 :=
  ⟨isEdgeRegularWith_bot_fin 2 (by decide),
    isEdgeRegularWith_oneSubdivision_bot_fin 2 (by decide),
    not_isRegularOfDegree_two_bot_fin 2 (by decide)⟩

end SubdivisionEdgeRegular

/-! ### 4. Non-Pseudo-Strong-Regularity of `S(G)` and Errata Counterexamples -/

section NonPseudoStronglyRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any finite graph `G ≠ ⊥`, its `1`-subdivision `G.oneSubdivision` is never pseudo strongly
regular. -/
theorem not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ¬ G.oneSubdivision.IsPseudoStronglyRegular := by
  classical
  rintro ⟨N, K, μ, hp⟩
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hK : K = 2 := by
    have hdeg := hp.degree_eq (.inr e)
    rw [oneSubdivision_degree_inr] at hdeg
    exact hdeg.symm
  subst hK
  have hreg : G.IsRegularOfDegree 2 :=
    isRegularOfDegree_two_oneSubdivision_iff.mp hp.regular
  have hne_inl : (.inl u : G.OneSubdivVertex) ≠ .inl v :=
    Sum.inl_injective.ne huv.ne
  have hna_inl : ¬ G.oneSubdivision.Adj (.inl u) (.inl v) :=
    oneSubdivision_adj_inl_inl
  have hμ_ge : 1 ≤ μ := by
    rw [← hp.card_commonNeighbors_eq_of_not_adj hne_inl hna_inl]
    exact Fintype.card_pos_iff.mpr
      ⟨⟨.inr e, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩⟩
  have hv_card : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hreg v]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hv_card ▸ zero_lt_one)
  rw [Finset.mem_erase, mem_neighborFinset] at hw
  obtain ⟨hwu, hvw⟩ := hw
  let e' : G.edgeSet := ⟨s(v, w), hvw⟩
  have hu_notMem : u ∉ (e' : Sym2 V) := by
    change u ∉ s(v, w)
    rw [Sym2.mem_iff]
    rintro (rfl | rfl)
    · exact huv.ne rfl
    · exact hwu rfl
  have hne_mix : (.inl u : G.OneSubdivVertex) ≠ .inr e' := Sum.inl_ne_inr
  have hna_mix : ¬ G.oneSubdivision.Adj (.inl u) (.inr e') := by
    rw [oneSubdivision_adj_inl_inr]
    exact hu_notMem
  have hμ_zero : μ = 0 := by
    rw [← hp.card_commonNeighbors_eq_of_not_adj hne_mix hna_mix, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨z, hzu, hze⟩ ↦ ?_⟩
    rw [mem_neighborSet] at hzu hze
    rcases z with x | e''
    · exact oneSubdivision_adj_inl_inl hzu
    · exact oneSubdivision_adj_inr_inr hze
  omega

/-- For any nonempty finite `k`-regular graph with `0 < k`, `G.oneSubdivision` is not pseudo
strongly regular. -/
theorem not_isPseudoStronglyRegular_oneSubdivision_of_isRegularOfDegree_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 0 < k) : ¬ G.oneSubdivision.IsPseudoStronglyRegular := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < G.degree v := by rw [hreg v]; exact hk
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  exact not_isPseudoStronglyRegular_oneSubdivision_of_ne_bot
    (ne_bot_iff_exists_adj.mpr ⟨v, w, hvw⟩)

/-- For any `(n, k, l)`-edge-regular graph with `0 < k`, `G.oneSubdivision` is not pseudo
strongly regular. -/
theorem not_isPseudoStronglyRegular_oneSubdivision_of_isEdgeRegularWith_pos
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ} (h : G.IsEdgeRegularWith n k l)
    (hk : 0 < k) : ¬ G.oneSubdivision.IsPseudoStronglyRegular := by
  have _ : Nonempty V := h.nonempty
  exact not_isPseudoStronglyRegular_oneSubdivision_of_isRegularOfDegree_pos h.regular hk

/-- For any `(n, k, μ)`-pseudo strongly regular graph with `0 < k`, `G.oneSubdivision` is not
pseudo strongly regular. -/
theorem not_isPseudoStronglyRegular_oneSubdivision_of_isPseudoSRGWith_pos
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k μ : ℕ} (h : G.IsPseudoSRGWith n k μ)
    (hk : 0 < k) : ¬ G.oneSubdivision.IsPseudoStronglyRegular := by
  have _ : Nonempty V := h.nonempty
  exact not_isPseudoStronglyRegular_oneSubdivision_of_isRegularOfDegree_pos h.regular hk

/-- Erratum counterexample (`k = 0`): for every `0 < n`, `(⊥ : SimpleGraph (Fin n)).oneSubdivision`
is `(n, 0, 0)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_oneSubdivision_bot_fin (n : ℕ) (hn : 0 < n) :
    (⊥ : SimpleGraph (Fin n)).oneSubdivision.IsPseudoSRGWith n 0 0 :=
  (botOneSubdivisionIso (Fin n)).isPseudoSRGWith_iff.mpr (isPseudoSRGWith_bot_fin n hn)

/-- Concrete `[Nontrivial]` counterexample to the unqualified claim that no graph has a pseudo
strongly regular `1`-subdivision: `(⊥ : SimpleGraph (Fin 2)).oneSubdivision` is pseudo strongly
regular. -/
theorem isPseudoStronglyRegular_oneSubdivision_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).oneSubdivision.IsPseudoStronglyRegular :=
  (isPseudoSRGWith_oneSubdivision_bot_fin 2 (by decide)).isPseudoStronglyRegular

/-- Erratum witness: `cycleGraph 3` is `2`-regular and `(3, 2, 0)`-pseudo strongly regular,
refuting the claim that `C₅` is the only pseudo strongly regular disjoint union of cycles. -/
theorem isPseudoSRGWith_cycleGraph_three : (cycleGraph 3).IsPseudoSRGWith 3 2 0 := by
  refine isPseudoSRGWith_iff.mpr
    ⟨by decide, by decide, isRegularOfDegree_two_cycleGraph le_rfl, fun x y hne hna ↦ ?_⟩
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
  revert x y hne hna
  decide

/-- Erratum witness: `cycleGraph 4` is `2`-regular and `(4, 2, 2)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_cycleGraph_four : (cycleGraph 4).IsPseudoSRGWith 4 2 2 :=
  isSRGWith_cycleGraph_four.isPseudoSRGWith_of_nonempty

/-- The disjoint union `C₃ ⊕g C₃` is `2`-regular. -/
theorem isRegularOfDegree_two_two_cycleGraph_three :
    (cycleGraph 3 ⊕g cycleGraph 3).IsRegularOfDegree 2 :=
  isRegularOfDegree_sum (isRegularOfDegree_two_cycleGraph le_rfl)
    (isRegularOfDegree_two_cycleGraph le_rfl)

/-- Erratum witness: `C₃ ⊕g C₃` is a disconnected `2`-regular graph that is `(6, 2, 0)`-pseudo
strongly regular. -/
theorem isPseudoSRGWith_two_cycleGraph_three :
    (cycleGraph 3 ⊕g cycleGraph 3).IsPseudoSRGWith 6 2 0 := by
  refine isPseudoSRGWith_iff.mpr
    ⟨by decide, by decide, ?_, fun x y hne hna ↦ ?_⟩
  · convert isRegularOfDegree_two_two_cycleGraph_three
  · rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · exfalso
      have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg Sum.inl h)
      have hna' : ¬ (cycleGraph 3).Adj u₁ u₂ := fun h ↦ hna h
      revert u₁ u₂ hne' hna'
      decide
    · exact card_commonNeighbors_sum_inl_inr u₁ w₂
    · exact card_commonNeighbors_sum_inr_inl w₁ u₂
    · exfalso
      have hne' : w₁ ≠ w₂ := fun h ↦ hne (congrArg Sum.inr h)
      have hna' : ¬ (cycleGraph 3).Adj w₁ w₂ := fun h ↦ hna h
      revert w₁ w₂ hne' hna'
      decide

/-- None of `cycleGraph 3`, `cycleGraph 4`, or `cycleGraph 3 ⊕g cycleGraph 3` is isomorphic to
`cycleGraph 5`. -/
theorem not_iso_cycleGraph_five_witnesses :
    IsEmpty (cycleGraph 3 ≃g cycleGraph 5) ∧
      IsEmpty (cycleGraph 4 ≃g cycleGraph 5) ∧
      IsEmpty ((cycleGraph 3 ⊕g cycleGraph 3) ≃g cycleGraph 5) :=
  ⟨⟨fun φ ↦ by have h := φ.card_eq; simp at h⟩,
   ⟨fun φ ↦ by have h := φ.card_eq; simp at h⟩,
   ⟨fun φ ↦ by have h := φ.card_eq; simp at h⟩⟩

/-- For every `3 ≤ n`, `(cycleGraph n).oneSubdivision` is not pseudo strongly regular. -/
theorem not_isPseudoStronglyRegular_oneSubdivision_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cycleGraph n).oneSubdivision.IsPseudoStronglyRegular := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact not_isPseudoStronglyRegular_oneSubdivision_of_isRegularOfDegree_pos
    (isRegularOfDegree_two_cycleGraph hn) (by decide)

end NonPseudoStronglyRegular

/-! ### 5. Positive Witnesses for Section 10 -/

section PositiveWitnesses

private lemma cycleGraph_two_mul_adj_even_even {n : ℕ} {k₁ k₂ : Fin (2 * n)}
    (h1 : k₁.1 % 2 = 0) (h2 : k₂.1 % 2 = 0) : ¬ (cycleGraph (2 * n)).Adj k₁ k₂ := by
  intro hadj
  rcases Nat.lt_or_ge (2 * n) 2 with hlt | _
  · have hn0 : n = 0 := by omega
    subst hn0
    exact k₁.elim0
  have hadj' := cycleGraph_adj'.mp hadj
  rcases hadj' with hsub | hsub
  · by_cases hle : k₂ ≤ k₁
    · rw [Fin.sub_val_of_le hle] at hsub
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
      omega
  · by_cases hle : k₁ ≤ k₂
    · rw [Fin.sub_val_of_le hle] at hsub
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
      omega

private lemma cycleGraph_two_mul_adj_odd_odd {n : ℕ} {k₁ k₂ : Fin (2 * n)}
    (h1 : k₁.1 % 2 = 1) (h2 : k₂.1 % 2 = 1) : ¬ (cycleGraph (2 * n)).Adj k₁ k₂ := by
  intro hadj
  have hadj' := cycleGraph_adj'.mp hadj
  rcases hadj' with hsub | hsub
  · by_cases hle : k₂ ≤ k₁
    · rw [Fin.sub_val_of_le hle] at hsub
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
      omega
  · by_cases hle : k₁ ≤ k₂
    · rw [Fin.sub_val_of_le hle] at hsub
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
      omega

private lemma cycleGraph_two_mul_adj_even_odd {n : ℕ} (hn : 3 ≤ n) {k₁ k₂ : Fin (2 * n)}
    (h1 : k₁.1 % 2 = 0) (h2 : k₂.1 % 2 = 1) :
    (cycleGraph (2 * n)).Adj k₁ k₂ ↔
      k₁.1 / 2 = k₂.1 / 2 ∨ k₁.1 / 2 = (k₂.1 / 2 + 1) % n := by
  have hadj_iff : (cycleGraph (2 * n)).Adj k₁ k₂ ↔
      (k₁ - k₂).1 = 1 ∨ (k₂ - k₁).1 = 1 := cycleGraph_adj'
  rw [hadj_iff]
  have hk1 : k₁.1 < 2 * n := k₁.isLt
  have hk2 : k₂.1 < 2 * n := k₂.isLt
  constructor
  · rintro (hsub | hsub)
    · by_cases hle : k₂ ≤ k₁
      · rw [Fin.sub_val_of_le hle] at hsub
        right
        have hlt_n : k₂.1 / 2 + 1 < n := by
          have hk2' : k₂.1 + 1 ≤ k₁.1 := by omega
          omega
        rw [Nat.mod_eq_of_lt hlt_n]
        omega
      · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
        right
        have hk10 : k₁.1 = 0 := by omega
        have hk2last : k₂.1 = 2 * n - 1 := by omega
        have hdiv1 : k₁.1 / 2 = 0 := by omega
        have hdiv2 : k₂.1 / 2 + 1 = n := by omega
        rw [hdiv1, hdiv2, Nat.mod_self]
    · by_cases hle : k₁ ≤ k₂
      · rw [Fin.sub_val_of_le hle] at hsub
        left
        omega
      · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)] at hsub
        omega
  · rintro (heq | heq)
    · right
      have hle : k₁ ≤ k₂ := by change k₁.1 ≤ k₂.1; omega
      rw [Fin.sub_val_of_le hle]
      omega
    · left
      by_cases hlt_n : k₂.1 / 2 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt_n] at heq
        have hle : k₂ ≤ k₁ := by change k₂.1 ≤ k₁.1; omega
        rw [Fin.sub_val_of_le hle]
        omega
      · have hdiv2 : k₂.1 / 2 + 1 = n := by omega
        rw [hdiv2, Nat.mod_self] at heq
        have hk10 : k₁.1 = 0 := by omega
        have hk2last : k₂.1 = 2 * n - 1 := by omega
        have hlt' : k₁ < k₂ := by change k₁.1 < k₂.1; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt']
        omega

/-- For every `3 ≤ n`, the `1`-subdivision `(cycleGraph n).oneSubdivision` is isomorphic to the
even cycle `cycleGraph (2 * n)`. -/
noncomputable def oneSubdivisionCycleGraphIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).oneSubdivision ≃g cycleGraph (2 * n) := by
  have _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).1 = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ i : Fin n, (cycleGraph n).Adj i (i + 1) := fun i ↦ by
    rw [cycleGraph_adj', add_sub_cancel_left]
    exact Or.inr h1val
  let f : Fin (2 * n) → (cycleGraph n).OneSubdivVertex := fun k ↦
    if hk : k.1 % 2 = 0 then
      .inl ⟨k.1 / 2, by omega⟩
    else
      .inr ⟨s(⟨k.1 / 2, by omega⟩, ⟨k.1 / 2, by omega⟩ + 1),
        hadj_succ ⟨k.1 / 2, by omega⟩⟩
  have hf_even : ∀ k : Fin (2 * n), k.1 % 2 = 0 →
      f k = .inl ⟨k.1 / 2, by omega⟩ := fun k hk ↦ by
    dsimp only [f]
    split_ifs
    rfl
  have hf_odd : ∀ k : Fin (2 * n), k.1 % 2 ≠ 0 →
      f k = .inr ⟨s(⟨k.1 / 2, by omega⟩, ⟨k.1 / 2, by omega⟩ + 1),
        hadj_succ ⟨k.1 / 2, by omega⟩⟩ := fun k hk ↦ by
    dsimp only [f]
    split_ifs with h
    · exact False.elim (hk h)
    · rfl
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    by_cases h1 : k₁.1 % 2 = 0 <;> by_cases h2 : k₂.1 % 2 = 0
    · rw [hf_even k₁ h1, hf_even k₂ h2] at heq
      simp only [Sum.inl.injEq, Fin.ext_iff] at heq
      exact Fin.ext (by omega)
    · rw [hf_even k₁ h1, hf_odd k₂ h2] at heq
      cases heq
    · rw [hf_odd k₁ h1, hf_even k₂ h2] at heq
      cases heq
    · rw [hf_odd k₁ h1, hf_odd k₂ h2] at heq
      simp only [Sum.inr.injEq] at heq
      have heq' := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨hfst, _⟩ | ⟨h12, h21⟩
      · have hv := congrArg Fin.val hfst
        change k₁.1 / 2 = k₂.1 / 2 at hv
        exact Fin.ext (by omega)
      · have hadd : (⟨k₂.1 / 2, by omega⟩ : Fin n) + 1 + 1 = ⟨k₂.1 / 2, by omega⟩ := by
          rw [← h12, h21]
        have hv := congrArg Fin.val hadd
        rw [Fin.val_add, Fin.val_add, h1val, Nat.mod_add_mod] at hv
        change (k₂.1 / 2 + 1 + 1) % n = k₂.1 / 2 at hv
        by_cases hlt : k₂.1 / 2 + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv
          omega
        · have hlt2 : k₂.1 / 2 + 2 - n < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv
          omega
  have hcard : Fintype.card (Fin (2 * n)) = Fintype.card (cycleGraph n).OneSubdivVertex := by
    rw [Fintype.card_fin,
      card_oneSubdivVertex_of_isRegularOfDegree_two (isRegularOfDegree_two_cycleGraph hn),
      Fintype.card_fin]
  let eqv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  have hsnd : ∀ k : Fin (2 * n),
      ((⟨k.1 / 2, by omega⟩ : Fin n) + 1).1 = (k.1 / 2 + 1) % n := fun k ↦ by
    rw [Fin.val_add, h1val]
  have hiso : cycleGraph (2 * n) ≃g (cycleGraph n).oneSubdivision :=
    { toEquiv := eqv
      map_rel_iff' := fun {k₁ k₂} ↦ by
        change (cycleGraph n).oneSubdivision.Adj (f k₁) (f k₂) ↔ (cycleGraph (2 * n)).Adj k₁ k₂
        by_cases h1 : k₁.1 % 2 = 0 <;> by_cases h2 : k₂.1 % 2 = 0
        · rw [hf_even k₁ h1, hf_even k₂ h2]
          exact iff_of_false oneSubdivision_adj_inl_inl
            (cycleGraph_two_mul_adj_even_even h1 h2)
        · rw [hf_even k₁ h1, hf_odd k₂ h2, oneSubdivision_adj_inl_inr]
          have hmod : k₂.1 % 2 = 1 := by omega
          rw [cycleGraph_two_mul_adj_even_odd hn h1 hmod]
          change (⟨k₁.1 / 2, by omega⟩ : Fin n) ∈
              s((⟨k₂.1 / 2, by omega⟩ : Fin n), ⟨k₂.1 / 2, by omega⟩ + 1) ↔ _
          rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff, hsnd k₂]
        · rw [hf_odd k₁ h1, hf_even k₂ h2, oneSubdivision_adj_inr_inl, adj_comm]
          have hmod : k₁.1 % 2 = 1 := by omega
          rw [cycleGraph_two_mul_adj_even_odd hn h2 hmod]
          change (⟨k₂.1 / 2, by omega⟩ : Fin n) ∈
              s((⟨k₁.1 / 2, by omega⟩ : Fin n), ⟨k₁.1 / 2, by omega⟩ + 1) ↔ _
          rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff, hsnd k₁]
        · rw [hf_odd k₁ h1, hf_odd k₂ h2]
          exact iff_of_false oneSubdivision_adj_inr_inr
            (cycleGraph_two_mul_adj_odd_odd (by omega) (by omega)) }
  exact hiso.symm

/-- `S(C₅)` is isomorphic to `C₁₀`. -/
noncomputable def oneSubdivision_cycleGraph_five_iso :
    (cycleGraph 5).oneSubdivision ≃g cycleGraph 10 :=
  oneSubdivisionCycleGraphIso (by decide)

/-- Positive witness for the subdivision edge-regularity characterization: `S(C₅)` is
`(10, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_oneSubdivision_cycleGraph_five :
    (cycleGraph 5).oneSubdivision.IsEdgeRegularWith 10 2 0 := by
  have hres := isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two
    (isRegularOfDegree_two_cycleGraph (n := 5) (by decide))
  have hcard : 2 * Fintype.card (Fin 5) = 10 := by decide
  rwa [hcard] at hres

/-- Positive witness on a disconnected `2`-regular graph: `S(C₃ ⊕g C₄)` is
`(14, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_oneSubdivision_cycleGraph_three_sum_four :
    (cycleGraph 3 ⊕g cycleGraph 4).oneSubdivision.IsEdgeRegularWith 14 2 0 := by
  have hreg : (cycleGraph 3 ⊕g cycleGraph 4).IsRegularOfDegree 2 :=
    isRegularOfDegree_sum (isRegularOfDegree_two_cycleGraph (n := 3) (by decide))
      (isRegularOfDegree_two_cycleGraph (n := 4) (by decide))
  have hres := isEdgeRegularWith_oneSubdivision_of_isRegularOfDegree_two (by convert hreg)
  have hcard : 2 * Fintype.card (Fin 3 ⊕ Fin 4) = 14 := by decide
  rwa [hcard] at hres

/-- Although `S(C₃ ⊕g C₄)` is edge-regular, `C₃ ⊕g C₄` itself is not edge-regular (adjacent
vertices in `C₃` have `1` common neighbor while adjacent vertices in `C₄` have `0`). -/
theorem not_isEdgeRegular_cycleGraph_three_sum_four :
    ¬ (cycleGraph 3 ⊕g cycleGraph 4).IsEdgeRegular := by
  rintro ⟨_, _, l, h⟩
  have hadjL : (cycleGraph 3 ⊕g cycleGraph 4).Adj (.inl 0) (.inl 1) := by decide
  have hadjR : (cycleGraph 3 ⊕g cycleGraph 4).Adj (.inr 0) (.inr 1) := by decide
  have h1 := h.card_commonNeighbors_eq hadjL
  have h2 := h.card_commonNeighbors_eq hadjR
  rw [card_commonNeighbors_sum_inl_inl, ← card_neighborFinset_inter_eq_card_commonNeighbors] at h1
  rw [card_commonNeighbors_sum_inr_inr, ← card_neighborFinset_inter_eq_card_commonNeighbors] at h2
  have hc1 : ((cycleGraph 3).neighborFinset 0 ∩ (cycleGraph 3).neighborFinset 1).card = 1 := by
    decide
  have hc2 : ((cycleGraph 4).neighborFinset 0 ∩ (cycleGraph 4).neighborFinset 1).card = 0 := by
    decide
  omega

end PositiveWitnesses

end Papers.arxiv_2110_02101

end
