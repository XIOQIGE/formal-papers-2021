module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.Rotation
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TriviallyPerfect
public import Papers.arxiv_2105_12093.NPHardness
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeEdgeSides
public import Papers.arxiv_2105_12093.BalancedCut
public import Papers.arxiv_2105_12093.Broomstick
public import Papers.arxiv_2105_12093.BoundedSpineTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Non-Vacuity Witnesses on Concrete Non-Degenerate Graphs

This module provides unconditional, non-degenerate finite-graph witnesses demonstrating joint
satisfiability of all central predicates and theorem hypotheses in `Papers.arxiv_2105_12093`
under standard Lean axioms:

* `witness_star4`: the 4-vertex star `starGraph (0 : Fin 4)` satisfies `IsStar`, `IsTree`,
  `IsTriviallyPerfect`, `dcValue = eptSum = 9`, and `vptSum = 7`.
* `witness_path4`: the 4-vertex path `pathGraph 4` is a connected tree admitting an explicit
  clustering tree of cost `8`, a viable optimal clustering tree, a balanced clustering tree
  satisfying the 2-approximation bound, and a non-trivial 1-edge trivially perfect completion.
* `witness_broomstick3`: the 14-vertex broomstick caterpillar `B_3 = broomstick 3` satisfies
  `IsCaterpillar`, `20 ≤ dcValue B_3 ≤ 58`, admits a balanced clustering tree, has strict
  suboptimality `dcCost B_3 T = 61 > dcValue B_3` for every balanced clustering tree `T`, and
  has a concrete `GraphEncoding` witnessing the bounded-spine algorithm domain.
* `witness_decision_languages`: a concrete 4-vertex connected star encoded as
  `Cslib.Complexity.Graph` simultaneously inhabits `TriviallyPerfectCompletionSet`,
  `VPTsumDecision`, and `VPTsumConnectedDecision`.
-/

namespace Papers.arxiv_2105_12093

public section

open SimpleGraph

/-- Concrete 4-vertex star graph `S_4` encoded as `Cslib.Complexity.Graph`. -/
def star4ComplexGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

/-- Concrete clustering tree `((0, 1), (2, 3))` on `Fin 4`. -/
def path4BalancedBinTree : BinTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

/-- Witness on the 4-vertex star `starGraph (0 : Fin 4)`: connected star with exact `DC-value = 9`,
`EPT-sum = 9`, `VPT-sum = 7`, and zero-edge trivially perfect completion (`IsTriviallyPerfect`). -/
theorem witness_star4 :
    IsStar (SimpleGraph.starGraph (0 : Fin 4)) ∧
      (SimpleGraph.starGraph (0 : Fin 4)).Connected ∧
      dcValue (SimpleGraph.starGraph (0 : Fin 4)) = 9 ∧
      eptSum (SimpleGraph.starGraph (0 : Fin 4)) = 9 ∧
      vptSum (SimpleGraph.starGraph (0 : Fin 4)) = 7 ∧
      IsTriviallyPerfect (SimpleGraph.starGraph (0 : Fin 4)) := by
  classical
  set G := SimpleGraph.starGraph (0 : Fin 4)
  have hstar : IsStar G := isStar_iff.mpr ⟨0, rfl⟩
  have hconn : G.Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨0⟩ }
    have hu : G.Reachable u 0 := by
      by_cases h : u = 0
      · rw [h]
      · exact SimpleGraph.Adj.reachable (by simp [G, SimpleGraph.starGraph_adj, h])
    have hv : G.Reachable 0 v := by
      by_cases h : v = 0
      · rw [h]
      · exact SimpleGraph.Adj.reachable (by simp [G, SimpleGraph.starGraph_adj, Ne.symm h])
    exact hu.trans hv
  have hdc : dcValue G = 9 := by
    rw [dcValue_of_isStar hstar, Fintype.card_fin]
  have hept : eptSum G = 9 := by
    rw [eptSum_eq_dcValue hconn, hdc]
  have hvpt : vptSum G = 7 := by
    rw [vptSum_of_isStar hstar, Fintype.card_fin]
  have hedges : G.edgeFinset.card = 3 := by
    have hset : G.edgeFinset = {s(0, 1), s(0, 2), s(0, 3)} := by
      ext e
      cases e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> decide
    rw [hset]
    decide
  have htp : IsTriviallyPerfect G := by
    have hle : vptSumForest G ≤ 0 + Fintype.card (Fin 4) + G.edgeFinset.card := by
      rw [vptSumForest_eq_vptSum hconn, hvpt, Fintype.card_fin, hedges]
    obtain ⟨G', hcomp⟩ := (exists_triviallyPerfectCompletion_iff_vptSumForest_le G 0).mpr hle
    obtain ⟨hGG', hTP', hcard'⟩ := isTriviallyPerfectCompletion_iff.mp hcomp
    have heq_edges : G.edgeFinset = G'.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hGG' he
      · omega
    have heq : G = G' := by
      ext a b
      have := Finset.ext_iff.mp heq_edges s(a, b)
      simpa [SimpleGraph.mem_edgeFinset] using this
    rwa [heq]
  exact ⟨hstar, hconn, hdc, hept, hvpt, htp⟩

/-- Witness on the 4-vertex path `pathGraph 4`: connected non-star tree with an explicit
clustering tree of cost `8`, a viable optimal clustering tree, a balanced clustering tree
satisfying `DC-cost ≤ 2 * DC-value`, and a 1-edge trivially perfect completion. -/
theorem witness_path4 :
    (SimpleGraph.pathGraph 4).IsTree ∧
      path4BalancedBinTree.IsClusteringTree ∧
      dcCost (SimpleGraph.pathGraph 4) path4BalancedBinTree = 8 ∧
      (∃ T : BinTree (Fin 4),
        IsOptimalClusteringTree (SimpleGraph.pathGraph 4) T ∧
          IsViableClusteringTree (SimpleGraph.pathGraph 4) T) ∧
      (∃ T : BinTree (Fin 4),
        IsBalancedClusteringTree (SimpleGraph.pathGraph 4) T ∧
          dcCost (SimpleGraph.pathGraph 4) T ≤ 2 * dcValue (SimpleGraph.pathGraph 4)) := by
  classical
  have hTree := pathGraph_isTree (m := 4) (by omega)
  have hct : path4BalancedBinTree.IsClusteringTree := by
    rw [BinTree.isClusteringTree_iff]
    constructor
    · decide
    · intro v; fin_cases v <;> decide
  have hcost : dcCost (SimpleGraph.pathGraph 4) path4BalancedBinTree = 8 := by
    unfold path4BalancedBinTree
    rw [dcCost_node, dcCost_node, dcCost_node]
    simp only [dcCost_leaf, cutEdgeCount_eq_card, BinTree.leafSet_node, BinTree.leafSet_leaf]
    decide
  obtain ⟨Topt, hopt⟩ := exists_isOptimalClusteringTree (SimpleGraph.pathGraph 4)
  have hviab := optimal_isViable hopt
  obtain ⟨Tbal, hbal⟩ := exists_isBalancedClusteringTree_of_isTree hTree
  have h2x := dcCost_balanced_le_two_mul_dcValue hTree hbal
  exact ⟨hTree, hct, hcost, ⟨Topt, hopt, hviab⟩, ⟨Tbal, hbal, h2x⟩⟩

/-- Witness on the 14-vertex broomstick caterpillar `broomstick 3`: caterpillar with
`20 ≤ DC-value(B_3) ≤ 58`, admitting a balanced clustering tree, strict suboptimality
`DC-cost(B_3, T) = 61 > DC-value(B_3)` for every balanced clustering tree `T`, and a concrete
`Cslib.Complexity.Graph` encoding witnessing the bounded-spine algorithm domain. -/
theorem witness_broomstick3 :
    IsCaterpillar (broomstick 3) ∧
      20 ≤ dcValue (broomstick 3) ∧
      dcValue (broomstick 3) ≤ 58 ∧
      (∃ T : BinTree (Fin (2 ^ 3 + 3 * 2 ^ (3 - 2))),
        IsBalancedClusteringTree (broomstick 3) T) ∧
      (∀ T : BinTree (Fin (2 ^ 3 + 3 * 2 ^ (3 - 2))),
        IsBalancedClusteringTree (broomstick 3) T →
          dcCost (broomstick 3) T = 61 ∧
            dcValue (broomstick 3) < dcCost (broomstick 3) T) ∧
      (∃ enc : Cslib.Complexity.Graph, Nonempty (enc.induced ≃g broomstick 3)) := by
  have hcat := broomstick_isCaterpillar (k := 3) (by omega)
  have hge := dcValue_broomstick_ge (k := 3) (by omega)
  have hle := dcValue_broomstick_le (k := 3) (by omega)
  have hex := exists_isBalancedClusteringTree_of_isTree (broomstick_isTree 3)
  obtain ⟨enc, henc, _⟩ := exists_graphEncoding_of_simpleGraph (broomstick 3)
  refine ⟨hcat, by norm_num at hge; omega, by norm_num at hle; omega, hex, fun T hbal => ?_,
    ⟨enc, henc⟩⟩
  have hcost := dcCost_balanced_broomstick (k := 3) (by omega) hbal
  norm_num at hcost hle
  omega

/-- Witness for the three NP-hard decision languages in `NPHardness.lean`: the 4-vertex connected
star `star4ComplexGraph` inhabits `TriviallyPerfectCompletionSet`, `VPTsumDecision`, and
`VPTsumConnectedDecision`. -/
theorem witness_decision_languages :
    (star4ComplexGraph, 0) ∈ TriviallyPerfectCompletionSet ∧
      (star4ComplexGraph, 7) ∈ VPTsumDecision ∧
      (star4ComplexGraph, 7) ∈ VPTsumConnectedDecision := by
  classical
  have hmem : ∀ n : ℕ, n ∈ star4ComplexGraph.vertices ↔ n < 4 := by
    intro n
    simp only [star4ComplexGraph, List.mem_cons, List.not_mem_nil, or_false]
    omega
  let φ : star4ComplexGraph.induced ≃g SimpleGraph.starGraph (0 : Fin 4) :=
    { toFun := fun v => ⟨v.1, (hmem v.1).mp v.2⟩
      invFun := fun i => ⟨i.1, (hmem i.1).mpr i.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by
        intro a b
        have ha := (hmem a.1).mp a.2
        have hb := (hmem b.1).mp b.2
        change (SimpleGraph.starGraph (0 : Fin 4)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ↔
          star4ComplexGraph.induced.Adj a b
        have ha' : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
        have hb' : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by omega
        rw [SimpleGraph.starGraph_adj, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.toSimpleGraph_adj]
        simp only [Fin.ext_iff, star4ComplexGraph]
        rcases ha' with h1 | h1 | h1 | h1 <;> rcases hb' with h2 | h2 | h2 | h2 <;>
          simp [h1, h2] }
  obtain ⟨_, hconnS, _, _, hvptS, htpS⟩ := witness_star4
  have hconn : star4ComplexGraph.induced.Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨φ.symm 0⟩ }
    obtain ⟨p⟩ := hconnS.preconnected (φ u) (φ v)
    have hmap : star4ComplexGraph.induced.Walk (φ.symm (φ u)) (φ.symm (φ v)) :=
      p.map φ.symm.toHom
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at hmap
    exact ⟨hmap⟩
  have hvpt : vptSum star4ComplexGraph.induced = 7 := by
    rw [vptSum_iso φ, hvptS]
  have hvptF : vptSumForest star4ComplexGraph.induced = 7 := by
    rw [vptSumForest_eq_vptSum hconn, hvpt]
  have htp : IsTriviallyPerfect star4ComplexGraph.induced := by
    rw [isTriviallyPerfect_iff_of_connected hconn]
    obtain ⟨T, hT⟩ := (isTriviallyPerfect_iff_of_connected hconnS).mp htpS
    refine ⟨T.mapIso φ.symm, ?_⟩
    ext a b
    rw [VertexPartitionTree.closureGraph_adj]
    have h1 : (SimpleGraph.starGraph (0 : Fin 4)).Adj (φ a) (φ b) ↔
        T.closureGraph.Adj (φ a) (φ b) :=
      iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT) (φ a)) (φ b))
    have h2 : (SimpleGraph.starGraph (0 : Fin 4)).Adj (φ a) (φ b) ↔
        star4ComplexGraph.induced.Adj a b := φ.map_rel_iff
    rw [← h2, h1, VertexPartitionTree.closureGraph_adj]
    simp only [ne_eq, φ.injective.eq_iff]
    have hanc : ∀ x y : {v // v ∈ star4ComplexGraph.vertices},
        (T.mapIso φ.symm).IsAncestor x y ↔ T.IsAncestor (φ x) (φ y) := by
      intro x y
      have h := VertexPartitionTree.isAncestor_mapIso (T := T) (φ := φ.symm) (x := φ x) (y := φ y)
      simpa only [RelIso.symm_apply_apply] using h
    rw [hanc a b, hanc b a]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_triviallyPerfectCompletionSet_iff]
    dsimp only
    refine ⟨star4ComplexGraph.induced, isTriviallyPerfectCompletion_iff.mpr ⟨le_rfl, htp, by omega⟩⟩
  · rw [mem_vptSumDecision_iff]
    dsimp only
    rw [hvptF]
  · rw [mem_vptSumConnectedDecision_iff]
    dsimp only
    exact ⟨hconn, by omega⟩

end

end Papers.arxiv_2105_12093
