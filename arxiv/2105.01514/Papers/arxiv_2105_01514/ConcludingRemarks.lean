module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Dagal, Kristoffer Karan Hugo,
   "Propagating Graceful Graphs and Trees", arXiv:2105.01514 (v1),
   https://arxiv.org/abs/2105.01514. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01514.GracefulGraph
public import Papers.arxiv_2105_01514.VertexPropagation
public import Papers.arxiv_2105_01514.TreePropagation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concluding Remarks: Counterexamples Separating Algorithms 2.1 and 3.1

This module formalizes the three concrete counterexample claims from Section 4 (Concluding Remarks,
`main.tex:233–237`) of *Propagating Graceful Graphs and Trees* (`arXiv:2105.01514v1`):

1. **Algorithm 2.1 does not preserve trees** (`singleVertexPropGraph_not_always_isTree`,
   `main.tex:235`): starting from the gracefully labeled `3`-vertex star tree `T` with edges
   `{0, 1}` and `{0, 2}`, single-vertex propagation at index `i = 2` yields a `4`-vertex graceful
   graph in which vertex `1` is isolated, so the propagated graph is disconnected and hence not a
   tree.
2. **Algorithm 3.1 does not preserve canonical graceful labelings**
   (`treePropGraph_not_always_isGracefullyLabeled`, `main.tex:235`): starting from the same
   gracefully labeled `3`-vertex tree `T`, tree propagation at index `i = 1` produces a `4`-vertex
   tree containing both edges `{0, 1}` and `{1, 2}`, each of weight `1` under the canonical
   `1`-based vertex labeling `k ↦ k.val + 1`, so the output is not gracefully labeled.
3. **Absence of isolated vertices does not force a graceful graph to be a tree**
   (`exists_gracefullyLabeled_no_isolated_not_isTree`, `main.tex:235–237`): on `7` vertices, the
   gracefully labeled graph with edge set `{{3, 4}, {1, 3}, {1, 4}, {2, 6}, {0, 5}, {0, 6}}` has
   `6` edges and no isolated vertices, yet splits into two disconnected components `{0, 2, 5, 6}`
   and `{1, 3, 4}`, so it is neither connected nor a tree.

## Main declarations

- `Papers.arxiv_2105_01514.singleVertexPropGraph_not_always_isTree`: Algorithm 2.1 applied to a
  gracefully labeled tree need not produce a tree.
- `Papers.arxiv_2105_01514.treePropGraph_not_always_isGracefullyLabeled`: Algorithm 3.1 applied
  to a gracefully labeled tree produces a tree that need not be gracefully labeled.
- `Papers.arxiv_2105_01514.exists_gracefullyLabeled_no_isolated_not_isTree`: existence of a
  gracefully labeled graph on `n` vertices with `n - 1` edges and no isolated vertices that is
  disconnected and therefore not a tree.

## Source correspondence

- Section 4 (`main.tex:233–237`): `singleVertexPropGraph_not_always_isTree`,
  `treePropGraph_not_always_isGracefullyLabeled`, `exists_gracefullyLabeled_no_isolated_not_isTree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_01514

open SimpleGraph

section Section4Counterexamples

private def starThreeChoice : ∀ c : Fin (3 - 1), Fin (3 - 1 - c.val) :=
  fun _ ↦ ⟨0, by omega⟩

private def starThreeGraph : SimpleGraph (Fin 3) :=
  graphOfDiagonalChoice starThreeChoice

private lemma starThreeGraph_valid :
    IsGracefullyLabeled starThreeGraph ∧ starThreeGraph.edgeSet.ncard = 2 :=
  graphOfDiagonalChoice_valid starThreeChoice

private lemma starThreeGraph_adj_01 : starThreeGraph.Adj 0 1 :=
  ⟨0, Or.inl ⟨rfl, rfl⟩⟩

private lemma starThreeGraph_adj_02 : starThreeGraph.Adj 0 2 :=
  ⟨1, Or.inl ⟨rfl, rfl⟩⟩

private lemma starThreeGraph_isTree : starThreeGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have h0 : ∀ z : Fin 3, starThreeGraph.Reachable z 0 := by
      intro z
      fin_cases z
      · exact SimpleGraph.Reachable.refl 0
      · exact starThreeGraph_adj_01.symm.reachable
      · exact starThreeGraph_adj_02.symm.reachable
    exact (h0 x).trans (h0 y).symm
  · change starThreeGraph.edgeSet.ncard + 1 = Nat.card (Fin 3)
    rw [starThreeGraph_valid.2, Nat.card_fin]

private lemma singleVertexPropGraph_starThree_two_no_adj_one (w : Fin 4) :
    ¬ (singleVertexPropGraph starThreeGraph 2).Adj 1 w := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hr, hadj⟩ | ⟨hs, _⟩)
  · simp at h2
  · fin_cases w <;> simp at h1 h2
  · fin_cases w <;> simp at hr
    rcases hadj with ⟨c, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ <;>
      fin_cases c <;> simp [starThreeChoice] at ha hb
  · fin_cases w <;> simp at hs

/-- **Section 4 (`main.tex:235`)**: Algorithm 2.1 generates all gracefully labeled graphs, but
applying it to a gracefully labeled tree does not necessarily produce a tree. Witness: the
`3`-vertex star tree `T` with edges `{0, 1}` and `{0, 2}` propagated at `i = 2`, which leaves
vertex `1` isolated in `Fin 4`. -/
theorem singleVertexPropGraph_not_always_isTree :
    ∃ (T : SimpleGraph (Fin 3)) (i : Fin 3),
      T.IsTree ∧ IsGracefullyLabeled T ∧ T.edgeSet.ncard = 2 ∧
      ¬ (singleVertexPropGraph T i).IsTree := by
  refine ⟨starThreeGraph, 2, starThreeGraph_isTree,
    starThreeGraph_valid.1, starThreeGraph_valid.2, ?_⟩
  intro htree
  rcases htree.connected 1 0 with ⟨p⟩
  cases p with
  | @cons _ w _ hadj _ =>
    exact singleVertexPropGraph_starThree_two_no_adj_one w hadj

private lemma treePropGraph_starThree_one_adj_01 :
    (treePropGraph starThreeGraph 1).Adj 0 1 := by
  have hraw : (treePropRawGraph starThreeGraph 1).Adj (0 : Fin 3).castSucc (1 : Fin 3).castSucc :=
    Or.inr (Or.inr ⟨0, 1, rfl, rfl, starThreeGraph_adj_01⟩)
  have hmap := (treePropRawIsoTreePropGraph starThreeGraph 1).map_rel_iff.mpr hraw
  have ht : treeRelabelTarget (1 : Fin 3) = 2 := Fin.ext (by simp)
  have hs0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have hs1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  rw [treePropRawIsoTreePropGraph_apply, treePropRawIsoTreePropGraph_apply,
    treeRelabelPerm_castSucc, treeRelabelPerm_castSucc, ht, hs0, hs1] at hmap
  exact hmap

private lemma treePropGraph_starThree_one_adj_12 :
    (treePropGraph starThreeGraph 1).Adj 1 2 := by
  have hraw : (treePropRawGraph starThreeGraph 1).Adj (Fin.last 3) (1 : Fin 3).castSucc :=
    Or.inl ⟨rfl, rfl⟩
  have hmap := (treePropRawIsoTreePropGraph starThreeGraph 1).map_rel_iff.mpr hraw
  have ht : treeRelabelTarget (1 : Fin 3) = 2 := Fin.ext (by simp)
  have hs1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  rw [treePropRawIsoTreePropGraph_apply, treePropRawIsoTreePropGraph_apply,
    treeRelabelPerm_last, treeRelabelPerm_castSucc, ht, hs1] at hmap
  exact hmap.symm

/-- **Section 4 (`main.tex:235`)**: Algorithm 3.1 generates all trees, but applying it to a
gracefully labeled tree does not necessarily preserve canonical graceful labeling. Witness: the
`3`-vertex star tree `T` with edges `{0, 1}` and `{0, 2}` propagated at `i = 1`, which contains
both edges `{0, 1}` and `{1, 2}` of equal weight `1`. -/
theorem treePropGraph_not_always_isGracefullyLabeled :
    ∃ (T : SimpleGraph (Fin 3)) (i : Fin 3),
      T.IsTree ∧ IsGracefullyLabeled T ∧ T.edgeSet.ncard = 2 ∧
      (treePropGraph T i).IsTree ∧ ¬ IsGracefullyLabeled (treePropGraph T i) := by
  refine ⟨starThreeGraph, 1, starThreeGraph_isTree,
    starThreeGraph_valid.1, starThreeGraph_valid.2,
    treePropGraph_isTree starThreeGraph_isTree 1, ?_⟩
  intro hgr
  have h01 : s(0, 1) ∈ (treePropGraph starThreeGraph 1).edgeSet :=
    treePropGraph_starThree_one_adj_01
  have h12 : s(1, 2) ∈ (treePropGraph starThreeGraph 1).edgeSet :=
    treePropGraph_starThree_one_adj_12
  have hwt :
      edgeWeight (fun k : Fin 4 ↦ k.val + 1) s(0, 1) =
        edgeWeight (fun k : Fin 4 ↦ k.val + 1) s(1, 2) := by
    decide
  have heq : (s(0, 1) : Sym2 (Fin 4)) = s(1, 2) := hgr.2.2.injOn h01 h12 hwt
  exact absurd heq (by decide)

private def disconnectedSevenChoice (c : Fin (7 - 1)) : Fin (7 - 1 - c.val) :=
  ⟨if c.val = 0 then 3
   else if c.val = 1 then 1
   else if c.val = 2 then 1
   else if c.val = 3 then 2
   else 0, by have := c.isLt; split_ifs <;> omega⟩

private def disconnectedSevenGraph : SimpleGraph (Fin 7) :=
  graphOfDiagonalChoice disconnectedSevenChoice

private def inEvenComp (v : Fin 7) : Prop :=
  v = 0 ∨ v = 2 ∨ v = 5 ∨ v = 6

private lemma disconnectedSevenGraph_no_isolated (v : Fin 7) :
    ∃ w : Fin 7, disconnectedSevenGraph.Adj v w := by
  fin_cases v
  · exact ⟨5, ⟨4, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨3, ⟨1, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨6, ⟨3, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨4, ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨3, ⟨0, Or.inr ⟨rfl, rfl⟩⟩⟩
  · exact ⟨0, ⟨4, Or.inr ⟨rfl, rfl⟩⟩⟩
  · exact ⟨0, ⟨5, Or.inr ⟨rfl, rfl⟩⟩⟩

private lemma inEvenComp_of_adj {u v : Fin 7} (hadj : disconnectedSevenGraph.Adj u v)
    (hu : inEvenComp u) : inEvenComp v := by
  rcases hadj with ⟨c, ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩ <;>
    fin_cases c <;> fin_cases u <;> fin_cases v <;>
    simp_all [disconnectedSevenChoice, inEvenComp]

private lemma inEvenComp_of_walk {u v : Fin 7} (p : disconnectedSevenGraph.Walk u v)
    (hu : inEvenComp u) : inEvenComp v := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (inEvenComp_of_adj hadj hu)

/-- **Section 4 (`main.tex:235–237`)**: Having `n - 1` edges and no isolated vertices is not
sufficient to deduce that a gracefully labeled graph on `n` vertices is a tree, because a
disconnected graceful graph can occur. Witness: the gracefully labeled graph on `Fin 7` with
edges `{3, 4}`, `{1, 3}`, `{1, 4}`, `{2, 6}`, `{0, 5}`, and `{0, 6}`, consisting of a `4`-vertex
tree on `{0, 2, 5, 6}` disjoint from a triangle on `{1, 3, 4}`. -/
theorem exists_gracefullyLabeled_no_isolated_not_isTree :
    ∃ G : SimpleGraph (Fin 7),
      IsGracefullyLabeled G ∧ G.edgeSet.ncard = 6 ∧
      (∀ v : Fin 7, ∃ w : Fin 7, G.Adj v w) ∧
      ¬ G.Connected ∧ ¬ G.IsTree := by
  have hvalid := graphOfDiagonalChoice_valid disconnectedSevenChoice
  have hnot_conn : ¬ disconnectedSevenGraph.Connected := by
    intro hconn
    rcases hconn 0 1 with ⟨p⟩
    have h1 : inEvenComp 1 := inEvenComp_of_walk p (Or.inl rfl)
    simp [inEvenComp] at h1
  exact ⟨disconnectedSevenGraph, hvalid.1, hvalid.2,
    disconnectedSevenGraph_no_isolated, hnot_conn, fun htree ↦ hnot_conn htree.connected⟩

end Section4Counterexamples

end Papers.arxiv_2105_01514
