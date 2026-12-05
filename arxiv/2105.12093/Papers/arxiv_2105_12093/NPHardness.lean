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

public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.TriviallyPerfect
public import Papers.arxiv_2105_12093.CobipartiteTPC
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Trivially Perfect Completion and `VPT-sum`

This module formalizes Corollary `cor:nphard` (`main.tex:506-508`) of `arXiv:2105.12093`
unconditionally under standard Lean axioms (with zero `megatheorem`s):

## Main definitions

* `TriviallyPerfectCompletionSet`: decision problem for `k`-edge trivially perfect completion
  on `Cslib.Complexity.Graph × ℕ`.
* `VPTsumDecision`: decision problem `VPT-sum(G) ≤ k` on `Cslib.Complexity.Graph × ℕ`.
* `VPTsumConnectedDecision`: decision problem `G.Connected ∧ VPT-sum(G) ≤ k` on
  `Cslib.Complexity.Graph × ℕ`.

## Main results

* `triviallyPerfectCompletion_npHard`: `TriviallyPerfectCompletionSet` is NP-hard via a direct
  polynomial-time reduction from `Cslib.Complexity.Clique`.
* `polyTimeReducible_tpc_vptSum`: `TriviallyPerfectCompletionSet` reduces in polynomial time to
  `VPTsumDecision` via Theorem `thm:VPTeqTPC`.
* `vptSumDecision_npHard`, `vptSumConnectedDecision_npHard`: Corollary (`cor:nphard`,
  `main.tex:506-508`), computing `VPT-sum` is NP-hard (both on general finite graphs and on
  connected finite graphs).
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Decision Problems -/

/-- The decision problem **Trivially Perfect Completion** (`main.tex:486-490`):
given `(G, k)`, does `G.induced` admit a trivially perfect supergraph with at most `k` added
edges? -/
def TriviallyPerfectCompletionSet : Set (Cslib.Complexity.Graph × ℕ) :=
  { p | ∃ G' : SimpleGraph {v // v ∈ p.1.vertices},
      IsTriviallyPerfectCompletion p.1.induced G' p.2 }

/-- Membership characterization for `TriviallyPerfectCompletionSet`. -/
theorem mem_triviallyPerfectCompletionSet_iff {p : Cslib.Complexity.Graph × ℕ} :
    p ∈ TriviallyPerfectCompletionSet ↔
      ∃ G' : SimpleGraph {v // v ∈ p.1.vertices},
        IsTriviallyPerfectCompletion p.1.induced G' p.2 := by
  exact Iff.rfl

/-- The decision problem for `VPT-sum` on general finite graphs: given `(G, k)`, is
`vptSumForest G.induced ≤ k`? -/
def VPTsumDecision : Set (Cslib.Complexity.Graph × ℕ) :=
  { p | vptSumForest p.1.induced ≤ p.2 }

/-- Membership characterization for `VPTsumDecision`. -/
theorem mem_vptSumDecision_iff {p : Cslib.Complexity.Graph × ℕ} :
    p ∈ VPTsumDecision ↔ vptSumForest p.1.induced ≤ p.2 := by
  exact Iff.rfl

/-- The decision problem for `VPT-sum` restricted to connected finite graphs: given `(G, k)`, is
`G.induced` connected with `vptSum G.induced ≤ k`? -/
def VPTsumConnectedDecision : Set (Cslib.Complexity.Graph × ℕ) :=
  { p | p.1.induced.Connected ∧ vptSum p.1.induced ≤ p.2 }

/-- Membership characterization for `VPTsumConnectedDecision`. -/
theorem mem_vptSumConnectedDecision_iff {p : Cslib.Complexity.Graph × ℕ} :
    p ∈ VPTsumConnectedDecision ↔ p.1.induced.Connected ∧ vptSum p.1.induced ≤ p.2 := by
  exact Iff.rfl

/-! ### Reduction from Trivially Perfect Completion to `VPT-sum` -/

/-- Polynomial-time edge counter for `Cslib.Complexity.Graph`. -/
private def graphEdgeCount (G : Cslib.Complexity.Graph) : ℕ :=
  (G.distinctVertices.flatMap fun u =>
    G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).length

private lemma graphEdgeCount_eq_card (G : Cslib.Complexity.Graph) :
    graphEdgeCount G = G.induced.edgeFinset.card := by
  classical
  let L := G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)
  have hlen : graphEdgeCount G = L.length := by
    simp only [graphEdgeCount, L, List.length_flatMap, List.length_map]
  have hnodup : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · exact ((G.nodup_distinctVertices.filter _).map fun _ _ h => (Prod.mk.inj h).2)
    · refine G.nodup_distinctVertices.imp_of_mem ?_
      intro u _ v _ huv p hp₁ hp₂
      simp only [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h2⟩
      exact huv (Prod.mk.inj h2).1.symm
  rw [hlen, ← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun p hp => by
      have hmem := List.mem_toFinset.mp hp
      simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hmem
      have hu : p.1 ∈ G.vertices := by
        rcases hmem with ⟨a, ha, b, _, h⟩
        rw [← (Prod.mk.inj h).1]
        exact G.mem_distinctVertices.mp ha
      have hv : p.2 ∈ G.vertices := by
        rcases hmem with ⟨_, _, b, hb, h⟩
        rw [← (Prod.mk.inj h).2]
        exact G.mem_distinctVertices.mp hb.1
      exact s((⟨p.1, hu⟩ : {w // w ∈ G.vertices}), (⟨p.2, hv⟩ : {w // w ∈ G.vertices}))) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    have hmem := List.mem_toFinset.mp hp
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq] at hmem
    rcases hmem with ⟨a, _, b, ⟨_, _, hadj⟩, rfl, rfl⟩
    exact G.induced.mem_edgeFinset.mpr ((G.adjBool_eq_true_iff a b).mp hadj)
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    have h1 := List.mem_toFinset.mp hp₁
    have h2 := List.mem_toFinset.mp hp₂
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, ⟨_, hlt₁, _⟩, rfl, rfl⟩
    rcases h2 with ⟨_, _, _, ⟨_, hlt₂, _⟩, rfl, rfl⟩
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · have ha' := congrArg Subtype.val ha
      have hb' := congrArg Subtype.val hb
      dsimp only at ha' hb'
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.toSimpleGraph.Adj a.1 b.1 := G.induced.mem_edgeFinset.mp he
      have hne : a.1 ≠ b.1 := hadj.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(a.1, b.1), List.mem_toFinset.mpr ?_, rfl⟩
        simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨a.1, G.mem_distinctVertices.mpr a.2, b.1,
          ⟨G.mem_distinctVertices.mpr b.2, hlt, (G.adjBool_eq_true_iff a.1 b.1).mpr hadj⟩,
          rfl, rfl⟩
      · refine ⟨(b.1, a.1), List.mem_toFinset.mpr ?_, Sym2.eq_swap⟩
        simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨b.1, G.mem_distinctVertices.mpr b.2, a.1,
          ⟨G.mem_distinctVertices.mpr a.2, hgt, (G.adjBool_eq_true_iff b.1 a.1).mpr hadj.symm⟩,
          rfl, rfl⟩

private theorem computableInPolyTime_graphEdgeCount :
    ComputableInPolyTime graphEdgeCount encGraph encUnary := by
  unfold graphEdgeCount
  have hflat : ComputableInPolyTime (fun G : Cslib.Complexity.Graph =>
      G.distinctVertices.flatMap fun u =>
        G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput Graph.computableInPolyTime_distinctVertices ?_
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst encGraph encNat))
      ?_
    have hlt : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        decide (p.1.2 < p.2)) (encPair (encPair encGraph encNat) encNat) encBool :=
      ComputableInPolyTime.binary_lt.comp
        (((ComputableInPolyTime.snd encGraph encNat).comp
          (ComputableInPolyTime.fst (encPair encGraph encNat) encNat)).prod
          (ComputableInPolyTime.snd (encPair encGraph encNat) encNat))
    exact ComputableInPolyTime.bool_and.comp (hlt.prod Graph.computableInPolyTime_adjBool)
  exact (ComputableInPolyTime.length_list encNat).comp hflat

/-- Reduction `(G, k) ↦ (G, k + n(G) + m(G))` from `TriviallyPerfectCompletionSet` to
`VPTsumDecision`. -/
private def tpcToVptSum (p : Cslib.Complexity.Graph × ℕ) : Cslib.Complexity.Graph × ℕ :=
  (p.1, p.2 + p.1.distinctVertices.length + graphEdgeCount p.1)

private theorem computableInPolyTime_tpcToVptSum :
    ComputableInPolyTime tpcToVptSum (encPair encGraph encNat) (encPair encGraph encNat) := by
  unfold tpcToVptSum
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      (encPair encGraph encNat) encGraph := ComputableInPolyTime.fst encGraph encNat
  have hk : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      (encPair encGraph encNat) encNat := ComputableInPolyTime.snd encGraph encNat
  have hn : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG))
  have hm : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => graphEdgeCount p.1)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_graphEdgeCount.comp hG)
  have h1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.2 + p.1.distinctVertices.length)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.binary_add.comp (hk.prod hn)
  have h2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.2 + p.1.distinctVertices.length + graphEdgeCount p.1)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.binary_add.comp (h1.prod hm)
  exact hG.prod h2

/-- **Polynomial-time reduction from Trivially Perfect Completion to `VPT-sum`**
(via Theorem `thm:VPTeqTPC`, `main.tex:491-508`). -/
theorem polyTimeReducible_tpc_vptSum :
    PolyTimeReducible (encPair encGraph encNat) (encPair encGraph encNat)
      TriviallyPerfectCompletionSet VPTsumDecision := by
  refine ⟨tpcToVptSum, computableInPolyTime_tpcToVptSum, fun p => ?_⟩
  rw [mem_triviallyPerfectCompletionSet_iff, mem_vptSumDecision_iff]
  have h := exists_triviallyPerfectCompletion_iff_vptSumForest_le p.1.induced p.2
  rw [p.1.card_vertexSubtype, ← p.1.length_distinctVertices, ← graphEdgeCount_eq_card] at h
  exact h

/-! ### Correctness of `cliqueToTpc` -/

private lemma p4Graph_connected : p4Graph.induced.Connected := by
  have hp4v : ∀ n : ℕ, n ∈ p4Graph.vertices ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
    intro n; rw [p4Graph_vertices]; simp
  refine
    { preconnected := fun a b => ?_
      nonempty := ⟨⟨0, (hp4v 0).mpr (by omega)⟩⟩ }
  have h01 : p4Graph.induced.Adj ⟨0, (hp4v 0).mpr (by omega)⟩
      ⟨1, (hp4v 1).mpr (by omega)⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges]
    simp
  have h12 : p4Graph.induced.Adj ⟨1, (hp4v 1).mpr (by omega)⟩
      ⟨2, (hp4v 2).mpr (by omega)⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges]
    simp
  have h23 : p4Graph.induced.Adj ⟨2, (hp4v 2).mpr (by omega)⟩
      ⟨3, (hp4v 3).mpr (by omega)⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges]
    simp
  have hreach0 : ∀ x : {v // v ∈ p4Graph.vertices},
      p4Graph.induced.Reachable ⟨0, (hp4v 0).mpr (by omega)⟩ x := by
    rintro ⟨v, hv⟩
    rcases (hp4v v).mp hv with rfl | rfl | rfl | rfl
    · exact Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  exact (hreach0 a).symm.trans (hreach0 b)

private lemma p4Graph_not_tpc0 : (p4Graph, 0) ∉ TriviallyPerfectCompletionSet := by
  classical
  have hp4v : ∀ n : ℕ, n ∈ p4Graph.vertices ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
    intro n; rw [p4Graph_vertices]; simp
  rintro ⟨G', hcomp⟩
  obtain ⟨hle, hTP, hcard⟩ := isTriviallyPerfectCompletion_iff.mp hcomp
  have heq : G' = p4Graph.induced := by
    have hsub : p4Graph.induced.edgeFinset ⊆ G'.edgeFinset := fun e he => by
      induction e using Sym2.ind with
      | _ a b => exact G'.mem_edgeFinset.mpr (hle (p4Graph.induced.mem_edgeFinset.mp he))
    have hfin : G'.edgeFinset = p4Graph.induced.edgeFinset :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    ext a b
    rw [← SimpleGraph.mem_edgeSet, ← G'.mem_edgeFinset, hfin,
      p4Graph.induced.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  subst heq
  set C := p4Graph.induced.connectedComponentMk ⟨0, (hp4v 0).mpr (by omega)⟩
  obtain ⟨T, hT⟩ := (isTriviallyPerfect_iff.mp hTP) C
  cases T with
  | node r _ _ =>
    have hall : ∀ v (hv : v ∈ p4Graph.vertices),
        (⟨v, hv⟩ : {w // w ∈ p4Graph.vertices}) ∈ C.supp := fun v hv =>
      ConnectedComponent.sound
        (p4Graph_connected.preconnected ⟨v, hv⟩ ⟨0, (hp4v 0).mpr (by omega)⟩)
    have hruniv : ∀ v : ℕ, (hv : v ∈ p4Graph.vertices) → v ≠ r.1.1 →
        p4Graph.toSimpleGraph.Adj r.1.1 v := by
      intro v hv hne
      have hne' : r ≠ ⟨⟨v, hv⟩, hall v hv⟩ := fun h => hne (congrArg (fun z => z.1.1) h).symm
      have hadj : C.toSimpleGraph.Adj r ⟨⟨v, hv⟩, hall v hv⟩ := by
        rw [hT, VertexPartitionTree.closureGraph_adj]
        exact ⟨hne', Or.inl (Or.inl rfl)⟩
      exact hadj
    have hr := (hp4v r.1.1).mp r.1.2
    rcases hr with h | h | h | h
    · have h02 := hruniv 2 ((hp4v 2).mpr (by omega)) (by omega)
      rw [h, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges] at h02
      simp at h02
    · have h13 := hruniv 3 ((hp4v 3).mpr (by omega)) (by omega)
      rw [h, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges] at h13
      simp at h13
    · have h20 := hruniv 0 ((hp4v 0).mpr (by omega)) (by omega)
      rw [h, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges] at h20
      simp at h20
    · have h31 := hruniv 1 ((hp4v 1).mpr (by omega)) (by omega)
      rw [h, Cslib.Complexity.Graph.toSimpleGraph_adj, p4Graph_edges] at h31
      simp at h31

private lemma k1Graph_connected : k1Graph.induced.Connected := by
  have hk1v : ∀ n : ℕ, n ∈ k1Graph.vertices ↔ n = 0 := by
    intro n; rw [k1Graph_vertices]; simp
  exact
    { preconnected := fun a b => by
        have ha : a.1 = 0 := (hk1v a.1).mp a.2
        have hb : b.1 = 0 := (hk1v b.1).mp b.2
        have : a = b := Subtype.ext (ha.trans hb.symm)
        subst this; exact Reachable.refl _
      nonempty := ⟨⟨0, (hk1v 0).mpr rfl⟩⟩ }

private lemma k1Graph_mem_tpc0 : (k1Graph, 0) ∈ TriviallyPerfectCompletionSet := by
  classical
  have hk1v : ∀ n : ℕ, n ∈ k1Graph.vertices ↔ n = 0 := by
    intro n; rw [k1Graph_vertices]; simp
  refine ⟨k1Graph.induced, ?_⟩
  rw [isTriviallyPerfectCompletion_iff]
  refine ⟨le_rfl, ?_, by simp⟩
  rw [isTriviallyPerfect_iff]
  intro C
  refine ⟨.node ⟨C.out, C.out_eq⟩ C.connected_toSimpleGraph (fun D => by
    have ha : D.out.1.1.1 = 0 := (hk1v D.out.1.1.1).mp D.out.1.1.2
    have hb : C.out.1 = 0 := (hk1v C.out.1).mp C.out.2
    exact absurd (Subtype.ext (Subtype.ext (ha.trans hb.symm))) D.out.2), ?_⟩
  ext a b
  have ha : a.1.1 = 0 := (hk1v a.1.1).mp a.1.2
  have hb : b.1.1 = 0 := (hk1v b.1.1).mp b.1.2
  have hab : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
  subst hab
  simp

private lemma paddedAdj_symm (x : CliqueInstance) (i j : ℕ) :
    paddedAdj x i j = paddedAdj x j i := by
  rw [paddedAdj_eq, paddedAdj_eq]
  have hne : decide (i ≠ j) = decide (j ≠ i) := by simp [ne_comm]
  have hadj : x.graph.adjBool (x.graph.distinctVertices.getD i 0)
      (x.graph.distinctVertices.getD j 0) =
      x.graph.adjBool (x.graph.distinctVertices.getD j 0)
      (x.graph.distinctVertices.getD i 0) := by
    by_cases h : x.graph.toSimpleGraph.Adj (x.graph.distinctVertices.getD i 0)
        (x.graph.distinctVertices.getD j 0)
    · rw [(x.graph.adjBool_eq_true_iff _ _).mpr h,
        (x.graph.adjBool_eq_true_iff _ _).mpr h.symm]
    · have h' : ¬ x.graph.toSimpleGraph.Adj (x.graph.distinctVertices.getD j 0)
          (x.graph.distinctVertices.getD i 0) := fun hs => h hs.symm
      rw [(x.graph.adjBool_eq_false_iff _ _).mpr h,
        (x.graph.adjBool_eq_false_iff _ _).mpr h']
  simp only [hne, hadj]
  cases decide (j ≠ i) <;> cases decide (i < x.graph.distinctVertices.length) <;>
    cases decide (j < x.graph.distinctVertices.length) <;>
    cases decide (x.graph.distinctVertices.length ≤ i) <;>
    cases decide (x.graph.distinctVertices.length ≤ j) <;>
    cases decide (i < x.graph.distinctVertices.length +
      (2 * (x.graph.distinctVertices.length + 2) - cliqueKUnary x)) <;>
    cases decide (j < x.graph.distinctVertices.length +
      (2 * (x.graph.distinctVertices.length + 2) - cliqueKUnary x)) <;>
    cases x.graph.adjBool (x.graph.distinctVertices.getD j 0)
      (x.graph.distinctVertices.getD i 0) <;> rfl

private lemma mem_paddedEdgePairs_iff {x : CliqueInstance} {p : ℕ × ℕ} :
    p ∈ paddedEdgePairs x ↔
      p.1 < 3 * (x.graph.distinctVertices.length + 2) ∧
      p.2 < 3 * (x.graph.distinctVertices.length + 2) ∧
      p.1 < p.2 ∧ paddedAdj x p.1 p.2 = true := by
  rcases p with ⟨a, b⟩
  rw [paddedEdgePairs_eq]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hi, hj, hlt, hadj⟩
  · rintro ⟨hi, hj, hlt, hadj⟩
    exact ⟨a, hi, b, ⟨hj, hlt, hadj⟩, rfl, rfl⟩

private lemma nodup_paddedEdgePairs (x : CliqueInstance) : (paddedEdgePairs x).Nodup := by
  rw [paddedEdgePairs_eq, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2)
  · refine List.nodup_range.imp_of_mem ?_
    intro i _ j _ hij p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hij (Prod.mk.inj h2).1.symm

private lemma edgeVertexId_ge {N : ℕ} (p : ℕ × ℕ) : N ≤ edgeVertexId N p := by
  rw [edgeVertexId_eq]; omega

private lemma edgeVertexId_inj {N : ℕ} {p q : ℕ × ℕ} (hp2 : p.2 < N) (hq2 : q.2 < N)
    (heq : edgeVertexId N p = edgeVertexId N q) : p = q := by
  rw [edgeVertexId_eq, edgeVertexId_eq] at heq
  have h1 : p.1 * N + p.2 = q.1 * N + q.2 := by omega
  have hp_div : (p.1 * N + p.2) / N = p.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp2, add_zero]
  have hq_div : (q.1 * N + q.2) / N = q.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq2, add_zero]
  have hfst : p.1 = q.1 := by rw [← hp_div, ← hq_div, h1]
  have hsnd : p.2 = q.2 := by rw [hfst] at h1; omega
  exact Prod.ext hfst hsnd

private lemma cobipGraph_vertices_nodup (x : CliqueInstance) :
    (cobipGraph x).vertices.Nodup := by
  set N := 3 * (x.graph.distinctVertices.length + 2)
  change (List.range N ++ (paddedEdgePairs x).map (edgeVertexId N)).Nodup
  rw [List.nodup_append]
  refine ⟨List.nodup_range, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on (nodup_paddedEdgePairs x)]
    intro p hp q hq heq
    exact edgeVertexId_inj (mem_paddedEdgePairs_iff.mp hp).2.1
      (mem_paddedEdgePairs_iff.mp hq).2.1 heq
  · intro u hu v hv
    rw [List.mem_range] at hu
    rcases List.mem_map.mp hv with ⟨p, _, rfl⟩
    have := edgeVertexId_ge (N := N) p
    omega

private lemma cobipGraph_adj_iff (x : CliqueInstance) {u v : ℕ}
    (hu : u ∈ (cobipGraph x).vertices) (hv : v ∈ (cobipGraph x).vertices) :
    let N := 3 * (x.graph.distinctVertices.length + 2)
    (cobipGraph x).toSimpleGraph.Adj u v ↔
      u ≠ v ∧
        ((u < N ∧ v < N) ∨
         (N ≤ u ∧ N ≤ v) ∨
         (∃ p ∈ paddedEdgePairs x,
           ((u = p.1 ∨ u = p.2) ∧ v = edgeVertexId N p) ∨
           ((v = p.1 ∨ v = p.2) ∧ u = edgeVertexId N p))) := by
  set N := 3 * (x.graph.distinctVertices.length + 2)
  have hu' : u < N ∨ ∃ p ∈ paddedEdgePairs x, u = edgeVertexId N p := by
    change u ∈ List.range N ++ (paddedEdgePairs x).map (edgeVertexId N) at hu
    rcases List.mem_append.mp hu with h | h
    · exact Or.inl (List.mem_range.mp h)
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, hp, rfl⟩
  have hv' : v < N ∨ ∃ p ∈ paddedEdgePairs x, v = edgeVertexId N p := by
    change v ∈ List.range N ++ (paddedEdgePairs x).map (edgeVertexId N) at hv
    rcases List.mem_append.mp hv with h | h
    · exact Or.inl (List.mem_range.mp h)
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, hp, rfl⟩
  have hmem_edge : ∀ a b : ℕ, (a, b) ∈ (cobipGraph x).edges ↔
      (a < N ∧ b < N ∧ a < b) ∨
      ((∃ p ∈ paddedEdgePairs x, a = edgeVertexId N p) ∧
        (∃ q ∈ paddedEdgePairs x, b = edgeVertexId N q) ∧ a < b) ∨
      (∃ p ∈ paddedEdgePairs x, (a = p.1 ∨ a = p.2) ∧ b = edgeVertexId N p) := by
    intro a b
    change (a, b) ∈ _ ++ _ ++ _ ↔ _
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((⟨i, hi, j, ⟨hj, hlt⟩, rfl, rfl⟩ |
        ⟨i, ⟨p, hp, rfl⟩, j, ⟨⟨q, hq, rfl⟩, hlt⟩, rfl, rfl⟩) | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl ⟨hi, hj, hlt⟩
      · exact Or.inr (Or.inl ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hlt⟩)
      · exact Or.inr (Or.inr ⟨p, hp, Or.inl rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, hp, Or.inr rfl, rfl⟩)
    · rintro (⟨ha, hb, hlt⟩ | ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hlt⟩ | ⟨p, hp, ha, rfl⟩)
      · exact Or.inl (Or.inl ⟨a, ha, b, ⟨hb, hlt⟩, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨edgeVertexId N p, ⟨p, hp, rfl⟩, edgeVertexId N q,
          ⟨⟨q, hq, rfl⟩, hlt⟩, rfl, rfl⟩)
      · rcases ha with rfl | rfl
        · exact Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, hmem_edge u v, hmem_edge v u]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩
      rcases h with ⟨h1, h2, _⟩ | ⟨⟨p, _, rfl⟩, ⟨q, _, rfl⟩, _⟩ | ⟨p, hp, h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨edgeVertexId_ge p, edgeVertexId_ge q⟩)
      · exact Or.inr (Or.inr ⟨p, hp, Or.inl ⟨h1, h2⟩⟩)
    · refine ⟨hne, ?_⟩
      rcases h with ⟨h1, h2, _⟩ | ⟨⟨p, _, rfl⟩, ⟨q, _, rfl⟩, _⟩ | ⟨p, hp, h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨edgeVertexId_ge q, edgeVertexId_ge p⟩)
      · exact Or.inr (Or.inr ⟨p, hp, Or.inr ⟨h1, h2⟩⟩)
  · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inl ⟨h1, h2, hlt⟩)
      · exact Or.inr (Or.inl ⟨h2, h1, hgt⟩)
    · refine ⟨hne, ?_⟩
      have huE : ∃ p ∈ paddedEdgePairs x, u = edgeVertexId N p := by
        rcases hu' with h | h
        · omega
        · exact h
      have hvE : ∃ q ∈ paddedEdgePairs x, v = edgeVertexId N q := by
        rcases hv' with h | h
        · omega
        · exact h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Or.inr (Or.inl ⟨huE, hvE, hlt⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hvE, huE, hgt⟩))
    · exact ⟨hne, Or.inl (Or.inr (Or.inr ⟨p, hp, h1, h2⟩))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr ⟨p, hp, h1, h2⟩))⟩

private lemma paddedAdj_eq_true_iff (x : CliqueInstance) (i j : ℕ)
    (hku : cliqueKUnary x = x.m) :
    paddedAdj x i j = true ↔
      i ≠ j ∧
        ((i < x.graph.distinctVertices.length ∧ j < x.graph.distinctVertices.length ∧
          x.graph.adjBool (x.graph.distinctVertices.getD i 0)
            (x.graph.distinctVertices.getD j 0) = true) ∨
         (i < x.graph.distinctVertices.length ∧ x.graph.distinctVertices.length ≤ j ∧
          j < x.graph.distinctVertices.length +
            (2 * (x.graph.distinctVertices.length + 2) - x.m)) ∨
         (j < x.graph.distinctVertices.length ∧ x.graph.distinctVertices.length ≤ i ∧
          i < x.graph.distinctVertices.length +
            (2 * (x.graph.distinctVertices.length + 2) - x.m)) ∨
         (x.graph.distinctVertices.length ≤ i ∧
          i < x.graph.distinctVertices.length +
            (2 * (x.graph.distinctVertices.length + 2) - x.m) ∧
          x.graph.distinctVertices.length ≤ j ∧
          j < x.graph.distinctVertices.length +
            (2 * (x.graph.distinctVertices.length + 2) - x.m))) := by
  rw [paddedAdj_eq]
  dsimp only
  rw [hku]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  tauto

private lemma cobipGraph_connected {x : CliqueInstance}
    (hk1 : 1 ≤ x.m) (hkn : x.m ≤ x.graph.distinctVertices.length) :
    (cobipGraph x).induced.Connected := by
  set n := x.graph.distinctVertices.length
  set r := n + 2
  set N := 3 * r
  have hku : cliqueKUnary x = x.m := cliqueKUnary_eq hkn
  have hp0 : (n, n + 1) ∈ paddedEdgePairs x := by
    rw [mem_paddedEdgePairs_iff]
    refine ⟨by omega, by omega, by omega, (paddedAdj_eq_true_iff x n (n + 1) hku).mpr ?_⟩
    exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨le_rfl, by omega, by omega, by omega⟩))⟩
  have hn_mem : n ∈ (cobipGraph x).vertices := by
    change n ∈ List.range N ++ _
    exact List.mem_append_left _ (List.mem_range.mpr (by omega))
  have he0_mem : edgeVertexId N (n, n + 1) ∈ (cobipGraph x).vertices := by
    change edgeVertexId N (n, n + 1) ∈ List.range N ++ (paddedEdgePairs x).map (edgeVertexId N)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(n, n + 1), hp0, rfl⟩)
  have hne_val : n ≠ edgeVertexId N (n, n + 1) := by
    have := edgeVertexId_ge (N := N) (n, n + 1); omega
  have hbridge : (cobipGraph x).induced.Adj ⟨n, hn_mem⟩
      ⟨edgeVertexId N (n, n + 1), he0_mem⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj]
    exact (cobipGraph_adj_iff x hn_mem he0_mem).mpr
      ⟨hne_val, Or.inr (Or.inr ⟨(n, n + 1), hp0, Or.inl ⟨Or.inl rfl, rfl⟩⟩)⟩
  have hreach_n : ∀ u : {v // v ∈ (cobipGraph x).vertices},
      (cobipGraph x).induced.Reachable ⟨n, hn_mem⟩ u := by
    intro u
    by_cases hun : u.1 < N
    · by_cases heq : n = u.1
      · have : (⟨n, hn_mem⟩ : {v // v ∈ (cobipGraph x).vertices}) = u := Subtype.ext heq
        rw [this]
      · have hadj : (cobipGraph x).induced.Adj ⟨n, hn_mem⟩ u := by
          rw [Cslib.Complexity.Graph.induced_adj]
          exact (cobipGraph_adj_iff x hn_mem u.2).mpr ⟨heq, Or.inl ⟨by omega, hun⟩⟩
        exact hadj.reachable
    · have hu_ge : N ≤ u.1 := by omega
      by_cases heq : edgeVertexId N (n, n + 1) = u.1
      · have : (⟨edgeVertexId N (n, n + 1), he0_mem⟩ :
            {v // v ∈ (cobipGraph x).vertices}) = u := Subtype.ext heq
        rw [← this]
        exact hbridge.reachable
      · have hadj : (cobipGraph x).induced.Adj ⟨edgeVertexId N (n, n + 1), he0_mem⟩ u := by
          rw [Cslib.Complexity.Graph.induced_adj]
          exact (cobipGraph_adj_iff x he0_mem u.2).mpr
            ⟨heq, Or.inr (Or.inl ⟨edgeVertexId_ge _, hu_ge⟩)⟩
        exact hbridge.reachable.trans hadj.reachable
  exact
    { preconnected := fun a b => (hreach_n a).symm.trans (hreach_n b)
      nonempty := ⟨⟨n, hn_mem⟩⟩ }

private lemma cobipGraph_edgeCount (x : CliqueInstance) :
    let N := 3 * (x.graph.distinctVertices.length + 2)
    let M := (paddedEdgePairs x).length
    (cobipGraph x).induced.edgeFinset.card =
      N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M := by
  classical
  set N := 3 * (x.graph.distinctVertices.length + 2)
  set E := paddedEdgePairs x
  set M := E.length
  let V₁ : Finset ℕ := Finset.range N
  let V₂ : Finset ℕ := (E.map (edgeVertexId N)).toFinset
  have hV1_card : V₁.card = N := Finset.card_range N
  have hV2_card : V₂.card = M := by
    have hnodup : (E.map (edgeVertexId N)).Nodup := by
      rw [List.nodup_map_iff_inj_on (nodup_paddedEdgePairs x)]
      intro p hp q hq heq
      exact edgeVertexId_inj (mem_paddedEdgePairs_iff.mp hp).2.1
        (mem_paddedEdgePairs_iff.mp hq).2.1 heq
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  let E_VV := (cobipGraph x).induced.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun a b => a.1 < N ∧ b.1 < N, fun _ _ => propext and_comm⟩ e
  let E_EE := (cobipGraph x).induced.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun a b => N ≤ a.1 ∧ N ≤ b.1, fun _ _ => propext and_comm⟩ e
  let E_VE := (cobipGraph x).induced.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun a b => (a.1 < N ∧ N ≤ b.1) ∨ (b.1 < N ∧ N ≤ a.1),
      fun _ _ => propext or_comm⟩ e
  have hpart : (cobipGraph x).induced.edgeFinset = E_VV ∪ E_EE ∪ E_VE := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E_VV, E_EE, E_VE, Finset.mem_union, Finset.mem_filter, Sym2.lift_mk]
      constructor
      · intro h
        rcases lt_or_ge a.1 N with ha | ha <;> rcases lt_or_ge b.1 N with hb | hb
        · exact Or.inl (Or.inl ⟨h, ha, hb⟩)
        · exact Or.inr ⟨h, Or.inl ⟨ha, hb⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨hb, ha⟩⟩
        · exact Or.inl (Or.inr ⟨h, ha, hb⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint E_VV E_EE := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      simp only [Sym2.lift_mk] at ha hb; omega
  have hd2 : Disjoint (E_VV ∪ E_EE) E_VE := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have h1' := Finset.mem_union.mp h1
      have h2' := (Finset.mem_filter.mp h2).2
      simp only [Sym2.lift_mk] at h2'
      rcases h1' with h1' | h1'
      · have ha := (Finset.mem_filter.mp h1').2
        simp only [Sym2.lift_mk] at ha; omega
      · have ha := (Finset.mem_filter.mp h1').2
        simp only [Sym2.lift_mk] at ha; omega
  have hEVV : E_VV.card = N * (N - 1) / 2 := by
    rw [← hV1_card, ← card_lt_pairs_eq_choose2 V₁]
    symm
    refine Finset.card_bij (fun p hp => by
        have h1 : p.1 < N :=
          Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have h2 : p.2 < N :=
          Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hm1 : p.1 ∈ (cobipGraph x).vertices := by
          change p.1 ∈ List.range N ++ _; exact List.mem_append_left _ (List.mem_range.mpr h1)
        have hm2 : p.2 ∈ (cobipGraph x).vertices := by
          change p.2 ∈ List.range N ++ _; exact List.mem_append_left _ (List.mem_range.mpr h2)
        exact s((⟨p.1, hm1⟩ : {w // w ∈ (cobipGraph x).vertices}),
          (⟨p.2, hm2⟩ : {w // w ∈ (cobipGraph x).vertices}))) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      dsimp only
      refine Finset.mem_filter.mpr ⟨(cobipGraph x).induced.mem_edgeFinset.mpr ?_, ⟨ha', hb'⟩⟩
      rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj]
      have hm1 : a ∈ (cobipGraph x).vertices := by
        change a ∈ List.range N ++ _; exact List.mem_append_left _ (List.mem_range.mpr ha')
      have hm2 : b ∈ (cobipGraph x).vertices := by
        change b ∈ List.range N ++ _; exact List.mem_append_left _ (List.mem_range.mpr hb')
      exact (cobipGraph_adj_iff x hm1 hm2).mpr ⟨Nat.ne_of_lt hlt, Or.inl ⟨ha', hb'⟩⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have hlt₁ : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have h1' : a₁ = b₂ := congrArg Subtype.val h1
        have h2' : b₁ = a₂ := congrArg Subtype.val h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Finset.mem_filter.mp he with ⟨heH, hab⟩
        have hab' : a.1 < N ∧ b.1 < N := hab
        have hadj : (cobipGraph x).induced.Adj a b := (cobipGraph x).induced.mem_edgeFinset.mp heH
        have hne : a.1 ≠ b.1 := fun h => hadj.ne (Subtype.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(a.1, b.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hab'.1, Finset.mem_range.mpr hab'.2⟩, hlt⟩, rfl⟩
        · exact ⟨(b.1, a.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hab'.2, Finset.mem_range.mpr hab'.1⟩, hgt⟩, Sym2.eq_swap⟩
  have hEEE : E_EE.card = M * (M - 1) / 2 := by
    rw [← hV2_card, ← card_lt_pairs_eq_choose2 V₂]
    symm
    refine Finset.card_bij (fun p hp => by
        have h1 := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have h2 := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hm1 : p.1 ∈ (cobipGraph x).vertices := by
          change p.1 ∈ List.range N ++ E.map (edgeVertexId N); exact List.mem_append_right _ h1
        have hm2 : p.2 ∈ (cobipGraph x).vertices := by
          change p.2 ∈ List.range N ++ E.map (edgeVertexId N); exact List.mem_append_right _ h2
        exact s((⟨p.1, hm1⟩ : {w // w ∈ (cobipGraph x).vertices}),
          (⟨p.2, hm2⟩ : {w // w ∈ (cobipGraph x).vertices}))) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp ha) with ⟨pa, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hb) with ⟨pb, _, rfl⟩
      have ha' := edgeVertexId_ge (N := N) pa
      have hb' := edgeVertexId_ge (N := N) pb
      dsimp only
      refine Finset.mem_filter.mpr ⟨(cobipGraph x).induced.mem_edgeFinset.mpr ?_, ⟨ha', hb'⟩⟩
      rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj]
      have hm1 : edgeVertexId N pa ∈ (cobipGraph x).vertices := by
        change edgeVertexId N pa ∈ List.range N ++ E.map (edgeVertexId N)
        exact List.mem_append_right _ (List.mem_toFinset.mp ha)
      have hm2 : edgeVertexId N pb ∈ (cobipGraph x).vertices := by
        change edgeVertexId N pb ∈ List.range N ++ E.map (edgeVertexId N)
        exact List.mem_append_right _ (List.mem_toFinset.mp hb)
      exact (cobipGraph_adj_iff x hm1 hm2).mpr ⟨Nat.ne_of_lt hlt, Or.inr (Or.inl ⟨ha', hb'⟩)⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have hlt₁ : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have h1' : a₁ = b₂ := congrArg Subtype.val h1
        have h2' : b₁ = a₂ := congrArg Subtype.val h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Finset.mem_filter.mp he with ⟨heH, hab⟩
        have hab' : N ≤ a.1 ∧ N ≤ b.1 := hab
        have hadj : (cobipGraph x).induced.Adj a b := (cobipGraph x).induced.mem_edgeFinset.mp heH
        have hne : a.1 ≠ b.1 := fun h => hadj.ne (Subtype.ext h)
        have ha2 : a.1 ∈ V₂ := by
          have hmem : a.1 ∈ List.range N ++ E.map (edgeVertexId N) := a.2
          rcases List.mem_append.mp hmem with h | h
          · have := List.mem_range.mp h; omega
          · exact List.mem_toFinset.mpr h
        have hb2 : b.1 ∈ V₂ := by
          have hmem : b.1 ∈ List.range N ++ E.map (edgeVertexId N) := b.2
          rcases List.mem_append.mp hmem with h | h
          · have := List.mem_range.mp h; omega
          · exact List.mem_toFinset.mpr h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(a.1, b.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, hlt⟩, rfl⟩
        · exact ⟨(b.1, a.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb2, ha2⟩, hgt⟩,
            Sym2.eq_swap⟩
  have hEVE : E_VE.card = 2 * M := by
    have hcard_prod : (E.toFinset ×ˢ (Finset.univ : Finset Bool)).card = 2 * M := by
      rw [Finset.card_product, List.toFinset_card_of_nodup (nodup_paddedEdgePairs x),
        Finset.card_univ, Fintype.card_bool, Nat.mul_comm]
    rw [← hcard_prod]
    symm
    refine Finset.card_bij (fun (q : (ℕ × ℕ) × Bool) hq => by
        have hp := List.mem_toFinset.mp (Finset.mem_product.mp hq).1
        have hp' := mem_paddedEdgePairs_iff.mp hp
        let u : ℕ := if q.2 then q.1.1 else q.1.2
        have hu : u ∈ (cobipGraph x).vertices := by
          change u ∈ List.range N ++ _
          apply List.mem_append_left
          rw [List.mem_range]
          cases hq2 : q.2
          · simpa [u, hq2] using hp'.2.1
          · simpa [u, hq2] using hp'.1
        have hv : edgeVertexId N q.1 ∈ (cobipGraph x).vertices := by
          change edgeVertexId N q.1 ∈ List.range N ++ E.map (edgeVertexId N)
          exact List.mem_append_right _ (List.mem_map.mpr ⟨q.1, hp, rfl⟩)
        exact s((⟨u, hu⟩ : {w // w ∈ (cobipGraph x).vertices}),
          (⟨edgeVertexId N q.1, hv⟩ : {w // w ∈ (cobipGraph x).vertices}))) ?_ ?_ ?_
    · intro ⟨p, b⟩ hq
      have hp := List.mem_toFinset.mp (Finset.mem_product.mp hq).1
      have hp' := mem_paddedEdgePairs_iff.mp hp
      have hu_lt : (if b then p.1 else p.2) < N := by
        cases b
        · simpa using hp'.2.1
        · simpa using hp'.1
      have hv_ge : N ≤ edgeVertexId N p := edgeVertexId_ge p
      dsimp only
      refine Finset.mem_filter.mpr ⟨(cobipGraph x).induced.mem_edgeFinset.mpr ?_,
        Or.inl ⟨hu_lt, hv_ge⟩⟩
      rw [SimpleGraph.mem_edgeSet, Cslib.Complexity.Graph.induced_adj]
      have hm1 : (if b then p.1 else p.2) ∈ (cobipGraph x).vertices := by
        change (if b then p.1 else p.2) ∈ List.range N ++ _
        exact List.mem_append_left _ (List.mem_range.mpr hu_lt)
      have hm2 : edgeVertexId N p ∈ (cobipGraph x).vertices := by
        change edgeVertexId N p ∈ List.range N ++ E.map (edgeVertexId N)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      refine (cobipGraph_adj_iff x hm1 hm2).mpr
        ⟨Nat.ne_of_lt (lt_of_lt_of_le hu_lt hv_ge), Or.inr (Or.inr ⟨p, hp, Or.inl ⟨?_, rfl⟩⟩)⟩
      cases b <;> simp
    · intro ⟨p₁, b₁⟩ hq₁ ⟨p₂, b₂⟩ hq₂ heq
      have hp₁ := mem_paddedEdgePairs_iff.mp (List.mem_toFinset.mp (Finset.mem_product.mp hq₁).1)
      have hp₂ := mem_paddedEdgePairs_iff.mp (List.mem_toFinset.mp (Finset.mem_product.mp hq₂).1)
      have hu1_lt : (if b₁ then p₁.1 else p₁.2) < N := by
        cases b₁
        · simpa using hp₁.2.1
        · simpa using hp₁.1
      have hu2_lt : (if b₂ then p₂.1 else p₂.2) < N := by
        cases b₂
        · simpa using hp₂.2.1
        · simpa using hp₂.1
      have hv1_ge : N ≤ edgeVertexId N p₁ := edgeVertexId_ge p₁
      have hv2_ge : N ≤ edgeVertexId N p₂ := edgeVertexId_ge p₂
      rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨h1, _⟩
      · have hu' := congrArg Subtype.val hu
        have hv' := congrArg Subtype.val hv
        have hp_eq : p₁ = p₂ := edgeVertexId_inj hp₁.2.1 hp₂.2.1 hv'
        subst hp_eq
        cases b₁ <;> cases b₂
        · rfl
        · change p₁.2 = p₁.1 at hu'
          exact absurd hu' (Nat.ne_of_gt hp₁.2.2.1)
        · change p₁.1 = p₁.2 at hu'
          exact absurd hu' (Nat.ne_of_lt hp₁.2.2.1)
        · rfl
      · have : (if b₁ then p₁.1 else p₁.2) = edgeVertexId N p₂ := congrArg Subtype.val h1
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Finset.mem_filter.mp he with ⟨heH, hcross⟩
        have hcross' : (a.1 < N ∧ N ≤ b.1) ∨ (b.1 < N ∧ N ≤ a.1) := hcross
        have hadj :=
          (cobipGraph_adj_iff x a.2 b.2).mp ((cobipGraph x).induced.mem_edgeFinset.mp heH)
        have hN_eq : N = 3 * (x.graph.distinctVertices.length + 2) := rfl
        rcases hadj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨p, hp, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · rcases hcross' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rcases hcross' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · rcases ha with ha | ha
          · refine ⟨(p, true), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, Finset.mem_univ _⟩,
              ?_⟩
            simp [Subtype.ext_iff, ha, hb, N]
          · refine ⟨(p, false),
              Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, Finset.mem_univ _⟩, ?_⟩
            simp [Subtype.ext_iff, ha, hb, N]
        · rcases hb with hb | hb
          · refine ⟨(p, true), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, Finset.mem_univ _⟩,
              ?_⟩
            simp [Subtype.ext_iff, ha, hb, N]
          · refine ⟨(p, false),
              Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp, Finset.mem_univ _⟩, ?_⟩
            simp [Subtype.ext_iff, ha, hb, N]
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hEVV, hEEE, hEVE]

private lemma cobipGraph_slack_nonneg {x : CliqueInstance}
    (hk1 : 1 ≤ x.m) (hkn : x.m ≤ x.graph.distinctVertices.length) :
    let r := x.graph.distinctVertices.length + 2
    let N := 3 * r
    let M := (paddedEdgePairs x).length
    let W := N + M
    N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M + r * r * (2 * r - 1) ≤ W * (W - 1) / 2 := by
  set n := x.graph.distinctVertices.length
  set r := n + 2
  set N := 3 * r
  set M := (paddedEdgePairs x).length
  set W := N + M
  have hku : cliqueKUnary x = x.m := cliqueKUnary_eq hkn
  have hW_id : W * (W - 1) / 2 = N * (N - 1) / 2 + M * (M - 1) / 2 + N * M := by
    have h1 : 2 ∣ N * (N - 1) := by
      have : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rcases this with ⟨k, hk⟩
      rw [hk, Nat.add_sub_cancel]
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
    have h2 : 2 ∣ M * (M - 1) := by
      by_cases hM0 : M = 0
      · simp [hM0]
      · have : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
        rcases this with ⟨k, hk⟩
        rw [hk, Nat.add_sub_cancel]
        simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
    have h3 : 2 ∣ W * (W - 1) := by
      have : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
      rcases this with ⟨k, hk⟩
      rw [hk, Nat.add_sub_cancel]
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
    have hN1 : 1 ≤ N := by omega
    have hW1 : 1 ≤ W := by omega
    have halg : W * (W - 1) = N * (N - 1) + M * (M - 1) + 2 * (N * M) := by
      by_cases hM0 : M = 0
      · simp [W, hM0]
      · have hM1 : 1 ≤ M := by omega
        zify [hN1, hM1, hW1]
        have hW_eq : (W : ℤ) = (N : ℤ) + (M : ℤ) := by exact_mod_cast (rfl : W = N + M)
        rw [hW_eq]; ring
    have hd1 := Nat.mul_div_cancel' h1
    have hd2 := Nat.mul_div_cancel' h2
    have hd3 := Nat.mul_div_cancel' h3
    omega
  change N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M + r * r * (2 * r - 1) ≤ W * (W - 1) / 2
  rw [hW_id]
  let uA := n + (2 * r - x.m)
  let A_pairs : Finset (ℕ × ℕ) :=
    (Finset.range uA ×ˢ Finset.range uA).filter fun p => p.1 < p.2 ∧ n ≤ p.2
  have hsub : A_pairs ⊆ (paddedEdgePairs x).toFinset := by
    intro ⟨i, j⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hnj⟩
    rcases Finset.mem_product.mp hprod with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    rw [List.mem_toFinset, mem_paddedEdgePairs_iff]
    refine ⟨by omega, by omega, hlt, (paddedAdj_eq_true_iff x i j hku).mpr ⟨by omega, ?_⟩⟩
    by_cases hin : i < n
    · exact Or.inr (Or.inl ⟨hin, hnj, hj⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hi, hnj, hj⟩))
  have hA_card : A_pairs.card ≥ (n + 4) * (n + 3) / 2 + n * (n + 4) := by
    let B1 := (Finset.Ico n (n + (n + 4)) ×ˢ Finset.Ico n (n + (n + 4))).filter fun p => p.1 < p.2
    let B2 := Finset.range n ×ˢ Finset.Ico n (n + (n + 4))
    have hB1_sub : B1 ⊆ A_pairs := by
      intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hi, hj⟩
      rw [Finset.mem_Ico] at hi hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hlt, by omega⟩
    have hB2_sub : B2 ⊆ A_pairs := by
      intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega, hj.1⟩
    have hdisjB : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      have hi1 := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1
      have hi2 := Finset.mem_range.mp (Finset.mem_product.mp h2).1
      omega
    have hB2_card : B2.card = n * (n + 4) := by simp [B2, Finset.card_product]
    have hB1_card : B1.card = (n + 4) * (n + 3) / 2 := by
      have hcard := card_lt_pairs_eq_choose2 (Finset.Ico n (n + (n + 4)))
      simp only [Nat.card_Ico, show n + (n + 4) - n = n + 4 by omega,
        show n + 4 - 1 = n + 3 by omega] at hcard
      exact hcard
    have hunion := Finset.card_le_card (Finset.union_subset hB1_sub hB2_sub)
    rw [Finset.card_union_of_disjoint hdisjB, hB1_card, hB2_card] at hunion
    exact hunion
  have hM_ge : (n + 4) * (n + 3) / 2 + n * (n + 4) ≤ M := by
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (nodup_paddedEdgePairs x)] at hcard
    exact hA_card.trans hcard
  have h2M : (n + 4) * (3 * n + 3) ≤ 2 * M := by
    have heven : 2 ∣ (n + 4) * (n + 3) := by
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self (n + 3) |>.two_dvd
    have h1 := Nat.mul_div_cancel' heven
    have h2 : (n + 4) * (n + 3) + 2 * (n * (n + 4)) = (n + 4) * (3 * n + 3) := by ring
    omega
  have hineq : 2 * (r * r * (2 * r - 1)) ≤ (N - 2) * (2 * M) := by
    have h1 : (3 * n + 4) * ((n + 4) * (3 * n + 3)) ≤ (3 * n + 4) * (2 * M) :=
      Nat.mul_le_mul_left _ h2M
    have h2 : 2 * ((n + 2) * (n + 2) * (2 * (n + 2) - 1)) ≤
        (3 * n + 4) * ((n + 4) * (3 * n + 3)) := by
      have hsub2 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
      rw [hsub2]
      nlinarith
    have hN2 : N - 2 = 3 * n + 4 := by omega
    rw [hN2]
    exact h2.trans h1
  have hNM : 2 * M + r * r * (2 * r - 1) ≤ N * M := by
    have hNge : 2 ≤ N := by omega
    have h2 : 2 * M ≤ N * M := Nat.mul_le_mul_right M hNge
    have h1 : 2 * (N * M - 2 * M) = (N - 2) * (2 * M) := by
      zify [hNge, h2]
      ring
    omega
  omega

private theorem cliqueToTpc_mem_iff (x : CliqueInstance) :
    cliqueToTpc x ∈ TriviallyPerfectCompletionSet ↔ x ∈ Clique := by
  classical
  rw [cliqueToTpc_eq]
  by_cases hm0 : x.m = 0
  · simp only [hm0, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => k1Graph_mem_tpc0⟩
    rw [mem_Clique_iff, hm0]
    exact ⟨∅, by simp, by simp [SimpleGraph.isNClique_iff]⟩
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : x.graph.distinctVertices.length < x.m
    · simp only [hgt, decide_true, ↓reduceIte]
      refine ⟨fun h => absurd h p4Graph_not_tpc0, fun h => ?_⟩
      have hle := Graph.le_card_of_mem_Clique h
      rw [← x.graph.length_distinctVertices] at hle
      omega
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk1 : 1 ≤ x.m := by omega
      have hkn : x.m ≤ x.graph.distinctVertices.length := by omega
      have hku : cliqueKUnary x = x.m := cliqueKUnary_eq hkn
      set vs := x.graph.distinctVertices
      set n := vs.length
      set r := n + 2
      set N := 3 * r
      set E := paddedEdgePairs x
      set M := E.length
      set W := N + M
      set H := cobipGraph x
      have hcard_H : Fintype.card {v // v ∈ H.vertices} = W := by
        rw [H.card_vertexSubtype, List.toFinset_card_of_nodup (cobipGraph_vertices_nodup x)]
        change (List.range N ++ E.map (edgeVertexId N)).length = N + M
        simp [M]
      have htarget_eq : H.induced.edgeFinset.card + cobipTarget x =
          W * (W - 1) / 2 - r * r * (2 * r - 1) := by
        have hmH : H.induced.edgeFinset.card = N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M :=
          cobipGraph_edgeCount x
        have hslack : N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M + r * r * (2 * r - 1) ≤
            W * (W - 1) / 2 := cobipGraph_slack_nonneg hk1 hkn
        have hct : cobipTarget x = (W * (W - 1) / 2 - r * r * (2 * r - 1)) -
            (N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M) := by
          rw [cobipTarget_eq]
          dsimp only
          rw [choose2Unary_eq, choose2Unary_eq, choose2Unary_eq]
        omega
      let V₁ : Finset {v // v ∈ H.vertices} := Finset.univ.filter fun u => u.1 < N
      let V₂ : Finset {v // v ∈ H.vertices} := Finset.univ.filter fun u => N ≤ u.1
      have hV_disj : Disjoint V₁ V₂ := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      have hV_cov : V₁ ∪ V₂ = Finset.univ := by
        ext u
        simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have hV1_cl : H.induced.IsClique (V₁ : Set {v // v ∈ H.vertices}) := fun a ha b hb hab => by
        rw [Cslib.Complexity.Graph.induced_adj]
        exact (cobipGraph_adj_iff x a.2 b.2).mpr ⟨fun h => hab (Subtype.ext h),
          Or.inl ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩
      have hV2_cl : H.induced.IsClique (V₂ : Set {v // v ∈ H.vertices}) := fun a ha b hb hab => by
        rw [Cslib.Complexity.Graph.induced_adj]
        exact (cobipGraph_adj_iff x a.2 b.2).mpr ⟨fun h => hab (Subtype.ext h),
          Or.inr (Or.inl ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩)⟩
      have hV1_card : V₁.card = N := by
        have hbij : V₁.card = (Finset.range N).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
          · intro a _ b _ h; exact Subtype.ext h
          · intro i hi
            have hmem : i ∈ H.vertices := by
              change i ∈ List.range N ++ _
              exact List.mem_append_left _ (List.mem_range.mpr (Finset.mem_range.mp hi))
            exact ⟨⟨i, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩,
              rfl⟩
        rw [hbij, Finset.card_range]
      constructor
      · rintro ⟨H', hcomp⟩
        obtain ⟨hle, hTP, hcard'⟩ := isTriviallyPerfectCompletion_iff.mp hcomp
        have hH'_conn : H'.Connected :=
          { preconnected := fun a b =>
              ((cobipGraph_connected hk1 hkn).preconnected a b).map
                { toFun := id, map_rel' := fun hab => hle hab }
            nonempty := (cobipGraph_connected hk1 hkn).nonempty }
        obtain ⟨v₀⟩ := hH'_conn.nonempty
        set C₀ := H'.connectedComponentMk v₀
        obtain ⟨T₀, hT₀⟩ := (isTriviallyPerfect_iff.mp hTP) C₀
        let φ₀ : C₀.toSimpleGraph ≃g H' :=
          { toFun := Subtype.val
            invFun := fun w => ⟨w, ConnectedComponent.sound (hH'_conn.preconnected w v₀)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have hH'_cl : H' = (T₀.mapIso φ₀).closureGraph := by
          ext a b
          have h1 : H'.Adj a b ↔ C₀.toSimpleGraph.Adj (φ₀.symm a) (φ₀.symm b) :=
            φ₀.symm.map_rel_iff.symm
          have h2 : C₀.toSimpleGraph.Adj (φ₀.symm a) (φ₀.symm b) ↔
              T₀.closureGraph.Adj (φ₀.symm a) (φ₀.symm b) :=
            iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT₀) _) _)
          rw [h1, h2, VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
          have hne : φ₀.symm a ≠ φ₀.symm b ↔ a ≠ b := not_congr φ₀.symm.injective.eq_iff
          have ha1 := VertexPartitionTree.isAncestor_mapIso φ₀ T₀ (φ₀.symm a) (φ₀.symm b)
          have ha2 := VertexPartitionTree.isAncestor_mapIso φ₀ T₀ (φ₀.symm b) (φ₀.symm a)
          simp only [RelIso.apply_symm_apply] at ha1 ha2
          rw [hne, ha1, ha2]
        have hV1_cl' : H'.IsClique (V₁ : Set {v // v ∈ H.vertices}) := fun a ha b hb hab =>
          hle (hV1_cl ha hb hab)
        have hV2_cl' : H'.IsClique (V₂ : Set {v // v ∈ H.vertices}) := fun a ha b hb hab =>
          hle (hV2_cl ha hb hab)
        obtain ⟨S, F₀, hSsub, hFsub, hH'_adj⟩ := cobipartite_triviallyPerfect_structure
          (T₀.mapIso φ₀) hH'_cl V₁ V₂ hV_disj hV_cov hV1_cl' hV2_cl'
        have hSF_disj : Disjoint S F₀ := hV_disj.mono hSsub hFsub
        have hcard_SF := card_edgeFinset_complete_delete_biclique H' S F₀ hSF_disj hH'_adj
        rw [hcard_H] at hcard_SF
        have hprod_ge : r * r * (2 * r - 1) ≤ S.card * F₀.card := by
          dsimp only at hcard'
          have hslack : N * (N - 1) / 2 + M * (M - 1) / 2 + 2 * M + r * r * (2 * r - 1) ≤
              W * (W - 1) / 2 := cobipGraph_slack_nonneg hk1 hkn
          omega
        let T_set : Finset {v // v ∈ H.vertices} := V₁ \ S
        let T_nat : Finset ℕ := T_set.image Subtype.val
        have hT_card : T_nat.card = N - S.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_sdiff_of_subset hSsub, hV1_card]
        have hS_card : S.card = 3 * r - T_nat.card := by
          have hSle : S.card ≤ N := (Finset.card_le_card hSsub).trans hV1_card.le
          omega
        have hT_le : T_nat.card ≤ 3 * r := by omega
        let E_T : Finset (ℕ × ℕ) :=
          E.toFinset.filter fun p => p.1 ∈ T_nat ∧ p.2 ∈ T_nat
        have hF_le_ET : F₀.card ≤ E_T.card := by
          refine Finset.card_le_card_of_injOn (fun y =>
              if hy : ∃ p ∈ E, y.1 = edgeVertexId N p then hy.choose else (0, 0)) ?_ ?_
          · intro y hy
            have hyV2 := hFsub hy
            have hy_ge : N ≤ y.1 := (Finset.mem_filter.mp hyV2).2
            have hyE : ∃ p ∈ E, y.1 = edgeVertexId N p := by
              have hmem : y.1 ∈ List.range N ++ E.map (edgeVertexId N) := y.2
              rcases List.mem_append.mp hmem with h | h
              · have := List.mem_range.mp h; omega
              · rcases List.mem_map.mp h with ⟨p, hp, hp_eq⟩
                exact ⟨p, hp, hp_eq.symm⟩
            simp only [hyE, ↓reduceDIte]
            set p := hyE.choose
            have hp : p ∈ E := hyE.choose_spec.1
            have hy_eq : y.1 = edgeVertexId N p := hyE.choose_spec.2
            have hp' := mem_paddedEdgePairs_iff.mp hp
            have hmem1 : p.1 ∈ H.vertices := by
              change p.1 ∈ List.range N ++ _
              exact List.mem_append_left _ (List.mem_range.mpr hp'.1)
            have hmem2 : p.2 ∈ H.vertices := by
              change p.2 ∈ List.range N ++ _
              exact List.mem_append_left _ (List.mem_range.mpr hp'.2.1)
            have hN_eq : N = 3 * (x.graph.distinctVertices.length + 2) := rfl
            have hnotS1 : (⟨p.1, hmem1⟩ : {v // v ∈ H.vertices}) ∉ S := fun h1S => by
              have hadj : H.induced.Adj ⟨p.1, hmem1⟩ y := by
                rw [Cslib.Complexity.Graph.induced_adj]
                exact (cobipGraph_adj_iff x hmem1 y.2).mpr
                  ⟨by omega, Or.inr (Or.inr ⟨p, hp, Or.inl ⟨Or.inl rfl, hy_eq⟩⟩)⟩
              exact ((hH'_adj _ _).mp (hle hadj)).2 (Or.inl ⟨h1S, hy⟩)
            have hnotS2 : (⟨p.2, hmem2⟩ : {v // v ∈ H.vertices}) ∉ S := fun h2S => by
              have hadj : H.induced.Adj ⟨p.2, hmem2⟩ y := by
                rw [Cslib.Complexity.Graph.induced_adj]
                exact (cobipGraph_adj_iff x hmem2 y.2).mpr
                  ⟨by omega, Or.inr (Or.inr ⟨p, hp, Or.inl ⟨Or.inr rfl, hy_eq⟩⟩)⟩
              exact ((hH'_adj _ _).mp (hle hadj)).2 (Or.inl ⟨h2S, hy⟩)
            refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, ?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨⟨p.1, hmem1⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩, hnotS1⟩,
                rfl⟩
            · exact Finset.mem_image.mpr ⟨⟨p.2, hmem2⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1⟩, hnotS2⟩,
                rfl⟩
          · intro y₁ hy₁ y₂ hy₂ heq
            have hy1E : ∃ p ∈ E, y₁.1 = edgeVertexId N p := by
              have hy_ge : N ≤ y₁.1 := (Finset.mem_filter.mp (hFsub hy₁)).2
              have hmem : y₁.1 ∈ List.range N ++ E.map (edgeVertexId N) := y₁.2
              rcases List.mem_append.mp hmem with h | h
              · have := List.mem_range.mp h; omega
              · rcases List.mem_map.mp h with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, hp_eq.symm⟩
            have hy2E : ∃ p ∈ E, y₂.1 = edgeVertexId N p := by
              have hy_ge : N ≤ y₂.1 := (Finset.mem_filter.mp (hFsub hy₂)).2
              have hmem : y₂.1 ∈ List.range N ++ E.map (edgeVertexId N) := y₂.2
              rcases List.mem_append.mp hmem with h | h
              · have := List.mem_range.mp h; omega
              · rcases List.mem_map.mp h with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, hp_eq.symm⟩
            simp only [hy1E, hy2E, ↓reduceDIte] at heq
            exact Subtype.ext (hy1E.choose_spec.2.trans ((congrArg (edgeVertexId N) heq).trans
              hy2E.choose_spec.2.symm))
        let pairs_T : Finset (ℕ × ℕ) := (T_nat ×ˢ T_nat).filter fun p => p.1 < p.2
        have hET_sub : E_T ⊆ pairs_T := fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpE, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩,
            (mem_paddedEdgePairs_iff.mp (List.mem_toFinset.mp hpE)).2.2.1⟩
        have hpairs_card : pairs_T.card = T_nat.card * (T_nat.card - 1) / 2 :=
          card_lt_pairs_eq_choose2 T_nat
        have hET_le : E_T.card ≤ T_nat.card * (T_nat.card - 1) / 2 :=
          (Finset.card_le_card hET_sub).trans hpairs_card.le
        have hcub := cubic_max_le (r := r) (t := T_nat.card) (by omega) hT_le
        have hchain1 : S.card * F₀.card ≤ (3 * r - T_nat.card) * E_T.card := by
          rw [hS_card]; exact Nat.mul_le_mul_left _ hF_le_ET
        have hchain2 : (3 * r - T_nat.card) * E_T.card ≤
            (3 * r - T_nat.card) * (T_nat.card * (T_nat.card - 1) / 2) :=
          Nat.mul_le_mul_left _ hET_le
        have hcub_eq : (3 * r - T_nat.card) * (T_nat.card * (T_nat.card - 1) / 2) =
            r * r * (2 * r - 1) := by omega
        have hT_eq : T_nat.card = 2 * r := eq_two_mul_of_cubic_max_eq (by omega) hT_le hcub_eq
        have hS_pos : 0 < 3 * r - T_nat.card := by omega
        have hET_eq : E_T.card = pairs_T.card := by
          rw [hpairs_card]
          have h1 : (3 * r - T_nat.card) * E_T.card =
              (3 * r - T_nat.card) * (T_nat.card * (T_nat.card - 1) / 2) := by omega
          exact Nat.eq_of_mul_eq_mul_left hS_pos h1
        have hET_full : E_T = pairs_T := Finset.eq_of_subset_of_card_le hET_sub hET_eq.ge
        have hT_clique : ∀ i ∈ T_nat, ∀ j ∈ T_nat, i ≠ j → paddedAdj x i j = true := by
          intro i hi j hj hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : (i, j) ∈ E_T := hET_full ▸
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩
            exact (mem_paddedEdgePairs_iff.mp (List.mem_toFinset.mp
              (Finset.mem_filter.mp hmem).1)).2.2.2
          · have hmem : (j, i) ∈ E_T := hET_full ▸
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩
            rw [paddedAdj_symm]
            exact (mem_paddedEdgePairs_iff.mp (List.mem_toFinset.mp
              (Finset.mem_filter.mp hmem).1)).2.2.2
        let uA := n + (2 * r - x.m)
        have hT_lt_uA : ∀ i ∈ T_nat, i < uA := by
          intro i hi
          have hother : ∃ j ∈ T_nat, j ≠ i := by
            have hcard_er : 0 < (T_nat.erase i).card := by
              rw [Finset.card_erase_of_mem hi, hT_eq]; omega
            obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_er
            exact ⟨j, (Finset.mem_erase.mp hj).2, (Finset.mem_erase.mp hj).1⟩
          obtain ⟨j, hj, hji⟩ := hother
          have hadj := (paddedAdj_eq_true_iff x i j hku).mp (hT_clique i hi j hj hji.symm)
          change i < n + (2 * r - x.m)
          rcases hadj.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩
          · exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
          · exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
          · exact h1
          · exact h1
        let T_orig := T_nat.filter (fun i => i < n)
        have hT_orig_ge : x.m ≤ T_orig.card := by
          have hrest_sub : T_nat.filter (fun i => ¬ (i < n)) ⊆ Finset.Ico n uA := fun i hi => by
            rcases Finset.mem_filter.mp hi with ⟨hiT, hge⟩
            exact Finset.mem_Ico.mpr ⟨by omega, hT_lt_uA i hiT⟩
          have hrest_le : (T_nat.filter (fun i => ¬ (i < n))).card ≤ 2 * r - x.m := by
            have h1 := Finset.card_le_card hrest_sub
            rw [Nat.card_Ico] at h1
            omega
          have hsum := Finset.card_filter_add_card_filter_not (s := T_nat) (p := fun i => i < n)
          change T_orig.card + (T_nat.filter (fun i => ¬ i < n)).card = T_nat.card at hsum
          omega
        obtain ⟨K₀, hK₀_sub, hK₀_card⟩ := Finset.exists_subset_card_eq hT_orig_ge
        rw [mem_Clique_iff]
        refine ⟨K₀.image (fun i => vs.getD i 0), ?_, ?_⟩
        · intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          have hi_lt : i < vs.length := (Finset.mem_filter.mp (hK₀_sub hi)).2
          rw [List.getD_eq_getElem _ _ hi_lt]
          exact x.graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
        · rw [SimpleGraph.isNClique_iff]
          have hinj : Set.InjOn (fun i => vs.getD i 0) (K₀ : Set ℕ) := by
            intro i hi j hj heq
            dsimp only at heq
            have hi' : i < vs.length := (Finset.mem_filter.mp (hK₀_sub hi)).2
            have hj' : j < vs.length := (Finset.mem_filter.mp (hK₀_sub hj)).2
            rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
            exact (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp heq
          refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, hK₀_card]⟩
          intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hij : i ≠ j := fun h => huv (congrArg (fun k => vs.getD k 0) h)
          have hiT := Finset.mem_filter.mp (hK₀_sub hi)
          have hjT := Finset.mem_filter.mp (hK₀_sub hj)
          have hadj := (paddedAdj_eq_true_iff x i j hku).mp (hT_clique i hiT.1 j hjT.1 hij)
          have hadjG : x.graph.adjBool (vs.getD i 0) (vs.getD j 0) = true := by
            rcases hadj.2 with ⟨_, _, hG⟩ | ⟨_, hge, _⟩ | ⟨_, hge, _⟩ | ⟨hge, _⟩
            · exact hG
            · exact absurd hjT.2 (not_lt_of_ge hge)
            · exact absurd hiT.2 (not_lt_of_ge hge)
            · exact absurd hiT.2 (not_lt_of_ge hge)
          exact (x.graph.adjBool_eq_true_iff _ _).mp hadjG
      · intro hcl
        rw [mem_Clique_iff] at hcl
        rcases hcl with ⟨K, hKsub, hKcl⟩
        rw [SimpleGraph.isNClique_iff] at hKcl
        let uA := n + (2 * r - x.m)
        let K_idx : Finset ℕ := (Finset.range n).filter fun i => vs.getD i 0 ∈ K
        have hK_idx_card : K_idx.card = x.m := by
          rw [← hKcl.2]
          refine Finset.card_bij (fun i _ => vs.getD i 0) ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i hi j hj heq
            have hi' : i < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hj' : j < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
            exact (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp heq
          · intro v hv
            have hv_vs : v ∈ vs := x.graph.mem_distinctVertices.mpr (hKsub v hv)
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_vs
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
              by rw [List.getD_eq_getElem _ _ hi]; exact hv⟩, List.getD_eq_getElem _ _ hi⟩
        let T_nat : Finset ℕ := K_idx ∪ Finset.Ico n uA
        have hdisj_KA : Disjoint K_idx (Finset.Ico n uA) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
          have h2 := (Finset.mem_Ico.mp hi2).1
          omega
        have hT_card : T_nat.card = 2 * r := by
          rw [Finset.card_union_of_disjoint hdisj_KA, hK_idx_card, Nat.card_Ico]
          omega
        have hT_lt_N : ∀ i ∈ T_nat, i < N := fun i hi => by
          rcases Finset.mem_union.mp hi with h | h
          · have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
          · have := (Finset.mem_Ico.mp h).2; omega
        have hT_adj : ∀ i ∈ T_nat, ∀ j ∈ T_nat, i < j → (i, j) ∈ E := by
          intro i hi j hj hlt
          rw [mem_paddedEdgePairs_iff]
          refine ⟨hT_lt_N i hi, hT_lt_N j hj, hlt,
            (paddedAdj_eq_true_iff x i j hku).mpr ⟨by omega, ?_⟩⟩
          rcases Finset.mem_union.mp hi with hiK | hiA <;>
            rcases Finset.mem_union.mp hj with hjK | hjA
          · have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hiK).1
            have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hjK).1
            have hi2 := (Finset.mem_filter.mp hiK).2
            have hj2 := (Finset.mem_filter.mp hjK).2
            have hne_v : vs.getD i 0 ≠ vs.getD j 0 := by
              rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hj1]
              intro heq
              have := (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp heq
              omega
            exact Or.inl ⟨hi1, hj1, (x.graph.adjBool_eq_true_iff _ _).mpr (hKcl.1 hi2 hj2 hne_v)⟩
          · have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hiK).1
            have hj1 := Finset.mem_Ico.mp hjA
            exact Or.inr (Or.inl ⟨hi1, hj1.1, hj1.2⟩)
          · have hi1 := (Finset.mem_Ico.mp hiA).1
            have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hjK).1
            omega
          · have hi1 := Finset.mem_Ico.mp hiA
            have hj1 := Finset.mem_Ico.mp hjA
            exact Or.inr (Or.inr (Or.inr ⟨hi1.1, hi1.2, hj1.1, hj1.2⟩))
        let S : Finset {v // v ∈ H.vertices} := V₁.filter fun u => u.1 ∉ T_nat
        let F₀ : Finset {v // v ∈ H.vertices} :=
          V₂.filter fun u => ∃ p ∈ E, p.1 ∈ T_nat ∧ p.2 ∈ T_nat ∧ u.1 = edgeVertexId N p
        have hSsub : S ⊆ V₁ := Finset.filter_subset _ _
        have hFsub : F₀ ⊆ V₂ := Finset.filter_subset _ _
        have hSF_disj : Disjoint S F₀ := hV_disj.mono hSsub hFsub
        have hS_card : S.card = r := by
          have hT_sub : (V₁.filter fun u => u.1 ∈ T_nat).card = 2 * r := by
            rw [← hT_card]
            refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
            · intro u hu; exact (Finset.mem_filter.mp hu).2
            · intro a _ b _ h; exact Subtype.ext h
            · intro i hi
              have hiN := hT_lt_N i hi
              have hmem : i ∈ H.vertices := by
                change i ∈ List.range N ++ _
                exact List.mem_append_left _ (List.mem_range.mpr hiN)
              exact ⟨⟨i, hmem⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩, hi⟩, rfl⟩
          have hsum := Finset.card_filter_add_card_filter_not
            (s := V₁) (p := fun u : {v // v ∈ H.vertices} => u.1 ∈ T_nat)
          rw [hV1_card, hT_sub] at hsum
          change (V₁.filter fun u => u.1 ∉ T_nat).card = r
          omega
        have hF_card : F₀.card = r * (2 * r - 1) := by
          let pairs_T := (T_nat ×ˢ T_nat).filter fun p => p.1 < p.2
          have hpairs_card : pairs_T.card = r * (2 * r - 1) := by
            rw [card_lt_pairs_eq_choose2, hT_card]
            have h1 : 2 * r * (2 * r - 1) = 2 * (r * (2 * r - 1)) := by ring
            rw [h1, Nat.mul_div_right _ (by omega)]
          rw [← hpairs_card]
          symm
          refine Finset.card_bij (fun p hp => by
              rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
              rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
              have hpE : p ∈ E := hT_adj p.1 h1 p.2 h2 hlt
              exact (⟨edgeVertexId N p, by
                change edgeVertexId N p ∈ List.range N ++ E.map (edgeVertexId N)
                exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hpE, rfl⟩)⟩ :
                {v // v ∈ H.vertices})) ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
            rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, edgeVertexId_ge p⟩,
              ⟨p, hT_adj p.1 h1 p.2 h2 hlt, h1, h2, rfl⟩⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Finset.mem_filter.mp hp₁ with ⟨hprod₁, _⟩
            rcases Finset.mem_filter.mp hp₂ with ⟨hprod₂, _⟩
            exact edgeVertexId_inj (hT_lt_N p₁.2 (Finset.mem_product.mp hprod₁).2)
              (hT_lt_N p₂.2 (Finset.mem_product.mp hprod₂).2) (congrArg Subtype.val heq)
          · intro u hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨p, hpE, h1, h2, hu_eq⟩
            have hlt := (mem_paddedEdgePairs_iff.mp hpE).2.2.1
            exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hlt⟩,
              Subtype.ext hu_eq.symm⟩
        let H' : SimpleGraph {v // v ∈ H.vertices} :=
          { Adj := fun a b => a ≠ b ∧ ¬((a ∈ S ∧ b ∈ F₀) ∨ (b ∈ S ∧ a ∈ F₀))
            symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h h'.symm⟩⟩
            loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
        have hH_le : H.induced ≤ H' := by
          intro a b hadj
          refine ⟨hadj.ne, fun h => ?_⟩
          have hadj' := (cobipGraph_adj_iff x a.2 b.2).mp hadj
          have hN_eq : N = 3 * (x.graph.distinctVertices.length + 2) := rfl
          rcases h with ⟨haS, hbF⟩ | ⟨hbS, haF⟩
          · have ha_lt : a.1 < N := (Finset.mem_filter.mp (hSsub haS)).2
            have ha_notT : a.1 ∉ T_nat := (Finset.mem_filter.mp haS).2
            rcases (Finset.mem_filter.mp hbF).2 with ⟨p, hpE, hp1, hp2, hb_eq⟩
            rcases hadj'.2 with ⟨_, hb_lt⟩ | ⟨ha_ge, _⟩ | ⟨q, hqE, ⟨haq, hbq⟩ | ⟨_, haq⟩⟩
            · have := edgeVertexId_ge (N := N) p; omega
            · omega
            · have hpq : p = q := edgeVertexId_inj (mem_paddedEdgePairs_iff.mp hpE).2.1
                (mem_paddedEdgePairs_iff.mp hqE).2.1 (hb_eq.symm.trans hbq)
              subst hpq
              rcases haq with haq | haq
              · exact ha_notT (haq ▸ hp1)
              · exact ha_notT (haq ▸ hp2)
            · have := edgeVertexId_ge (N := 3 * (x.graph.distinctVertices.length + 2)) q; omega
          · have hb_lt : b.1 < N := (Finset.mem_filter.mp (hSsub hbS)).2
            have hb_notT : b.1 ∉ T_nat := (Finset.mem_filter.mp hbS).2
            rcases (Finset.mem_filter.mp haF).2 with ⟨p, hpE, hp1, hp2, ha_eq⟩
            rcases hadj'.2 with ⟨ha_lt, _⟩ | ⟨_, hb_ge⟩ | ⟨q, hqE, ⟨_, hbq⟩ | ⟨hbq, haq⟩⟩
            · have := edgeVertexId_ge (N := N) p; omega
            · omega
            · have := edgeVertexId_ge (N := 3 * (x.graph.distinctVertices.length + 2)) q; omega
            · have hpq : p = q := edgeVertexId_inj (mem_paddedEdgePairs_iff.mp hpE).2.1
                (mem_paddedEdgePairs_iff.mp hqE).2.1 (ha_eq.symm.trans haq)
              subst hpq
              rcases hbq with hbq | hbq
              · exact hb_notT (hbq ▸ hp1)
              · exact hb_notT (hbq ▸ hp2)
        have hTP' : IsTriviallyPerfect H' :=
          complete_delete_biclique_isTriviallyPerfect S F₀ hSF_disj
        have hcard_H' :=
          card_edgeFinset_complete_delete_biclique H' S F₀ hSF_disj (fun _ _ => Iff.rfl)
        rw [hcard_H, hS_card, hF_card] at hcard_H'
        have hmul_eq : r * (r * (2 * r - 1)) = r * r * (2 * r - 1) := by ring
        rw [hmul_eq] at hcard_H'
        refine ⟨H', ?_⟩
        rw [isTriviallyPerfectCompletion_iff]
        dsimp only
        exact ⟨hH_le, hTP', by omega⟩

private lemma cliqueToTpc_connected (x : CliqueInstance) :
    (cliqueToTpc x).1.induced.Connected := by
  by_cases hm0 : x.m = 0
  · have h : (cliqueToTpc x).1 = k1Graph := by rw [cliqueToTpc_eq]; simp [hm0]
    rw [h]; exact k1Graph_connected
  · by_cases hgt : x.graph.distinctVertices.length < x.m
    · have h : (cliqueToTpc x).1 = p4Graph := by rw [cliqueToTpc_eq]; simp [hm0, hgt]
      rw [h]; exact p4Graph_connected
    · have h : (cliqueToTpc x).1 = cobipGraph x := by rw [cliqueToTpc_eq]; simp [hm0, hgt]
      rw [h]; exact cobipGraph_connected (by omega) (by omega)

/-! ### Main NP-Hardness Theorems (Corollary `cor:nphard`) -/

/-- **Trivially Perfect Completion is NP-hard** (Yannakakis 1981 / Natanzon–Shamir–Sharan 2001),
proved unconditionally from `Cslib.Complexity.Clique_npHard` under standard Lean axioms. -/
theorem triviallyPerfectCompletion_npHard :
    NPHard (encPair encGraph encNat) TriviallyPerfectCompletionSet :=
  Clique_npHard.trans ⟨cliqueToTpc, computableInPolyTime_cliqueToTpc,
    fun x => (cliqueToTpc_mem_iff x).symm⟩

/-- **Corollary** (`cor:nphard`, `main.tex:506-508`):
computing `VPT-sum` (deciding `vptSumForest G ≤ k` on finite graphs) is NP-hard. -/
theorem vptSumDecision_npHard :
    NPHard (encPair encGraph encNat) VPTsumDecision :=
  triviallyPerfectCompletion_npHard.trans polyTimeReducible_tpc_vptSum

/-- **Corollary** (`cor:nphard`, connected graphs, `main.tex:506-508`):
deciding `VPT-sum(G) ≤ k` remains NP-hard even when restricted to connected finite graphs. -/
theorem vptSumConnectedDecision_npHard :
    NPHard (encPair encGraph encNat) VPTsumConnectedDecision := by
  refine Clique_npHard.trans ⟨fun x => tpcToVptSum (cliqueToTpc x),
    computableInPolyTime_tpcToVptSum.comp computableInPolyTime_cliqueToTpc, fun x => ?_⟩
  rw [mem_vptSumConnectedDecision_iff]
  have hconn : (cliqueToTpc x).1.induced.Connected := cliqueToTpc_connected x
  have h1 : x ∈ Clique ↔ cliqueToTpc x ∈ TriviallyPerfectCompletionSet :=
    (cliqueToTpc_mem_iff x).symm
  have h2 : cliqueToTpc x ∈ TriviallyPerfectCompletionSet ↔
      vptSumForest (cliqueToTpc x).1.induced ≤ (tpcToVptSum (cliqueToTpc x)).2 := by
    rw [mem_triviallyPerfectCompletionSet_iff]
    have h := exists_triviallyPerfectCompletion_iff_vptSumForest_le
      (cliqueToTpc x).1.induced (cliqueToTpc x).2
    rw [(cliqueToTpc x).1.card_vertexSubtype, ← (cliqueToTpc x).1.length_distinctVertices,
      ← graphEdgeCount_eq_card] at h
    exact h
  rw [h1, h2, vptSumForest_eq_vptSum_of_connected hconn]
  exact ⟨fun h => ⟨hconn, h⟩, And.right⟩

end Papers.arxiv_2105_12093
