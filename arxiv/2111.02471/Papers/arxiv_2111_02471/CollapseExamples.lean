module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.CollapseReduction

/-!
# Worked Collapsing Examples

Formalizes the concrete worked collapsing examples from Section 2 of Lauren L. Rose and Jeff
Suzuki, *Generalized Integer Splines on Arbitrary Graphs* (`arXiv:2111.02471`,
`journal.tex`): leaf deletion, path contraction, the `Y`-`Δ`
transform, and parallel-edge collapse on a `2`-vertex banana graph.

## Main declarations

* `Papers.arxiv_2111_02471.leafDeletion_example`: leaf deletion on `K_2`.
* `Papers.arxiv_2111_02471.pathThree`, `Papers.arxiv_2111_02471.pathThreeWeight`,
  `Papers.arxiv_2111_02471.pathContraction_example`: path graph `P_3` and contraction at its
  degree-`2` vertex.
* `Papers.arxiv_2111_02471.yGraph`, `Papers.arxiv_2111_02471.yGraph_simple`,
  `Papers.arxiv_2111_02471.yGraph_connected`, `Papers.arxiv_2111_02471.yGraphWeight`,
  `Papers.arxiv_2111_02471.yDelta_example`: `Y`-graph and its `Y`-`Δ` star-clique reduction.
* `Papers.arxiv_2111_02471.bananaCollapse_example`: parallel-edge collapse on a `2`-vertex
  multigraph.

## Source correspondence

Anchored strictly to `journal.tex` (Section 2, lines 230–316):

* Example 2.3 and Figure `\label{fig:leafdelete}` (`leafDeletion_example`).
* Example 2.4 and Figure `\label{fig:pathcontract}` (`pathThree`, `pathThreeWeight`,
  `pathContraction_example`).
* Example 2.5 and Figure `\label{fig:starclique}` (`yGraph`, `yGraphWeight`, `yDelta_example`).
* Example 2.7 and Figure `\label{fig:edgecollapse}` (`bananaCollapse_example`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section Examples

private lemma collapseMultiEdgesWeight_singleton {α β : Type*} {G : Graph α β} {A : β → ℕ}
    {x y : α} {e : β} (hlink : ∀ f, G.IsLink f x y ↔ f = e) :
    collapseMultiEdgesWeight G A s(x, y) = A e := by
  have hset : linkEdgeSet G x y = {e} := Set.ext hlink
  have hfin : (linkEdgeSet G x y).Finite := by rw [hset]; exact Set.finite_singleton e
  have hto : hfin.toFinset = {e} := by ext f; simp [hset]
  rw [collapseMultiEdgesWeight_mk G A hfin, hto, Finset.lcm_singleton, normalize_eq]

/-- Leaf deletion on `K_2`: collapsing vertex `1` of the single-edge graph on `Fin 2` yields the
edgeless `1`-clique on `{0}`. -/
theorem leafDeletion_example (a : ℕ) :
    let G : Graph (Fin 2) Unit := Graph.banana 0 1 Set.univ
    let A : Unit → ℕ := fun _ ↦ a
    G.Simple ∧ starSubgraph G 1 = G ∧ V(starClique G 1) = {0} ∧ E(starClique G 1) = ∅ ∧
      starClique G 1 = Graph.noEdge {0} (Unit ⊕ Sym2 (Fin 2)) ∧
      IsDClique (starClique G 1) (starClique G 1) 1 ∧
      collapseVertex G 1 = Graph.noEdge {0} (Sym2 (Fin 2)) ∧ (0 < a → IsPosWeight G A) := by
  intro G A
  have hSimple : G.Simple := {
    not_isLoopAt := fun e x hx ↦ by simp [G] at hx
    eq_of_isLink := fun e f _ _ _ _ ↦ Subsingleton.elim e f }
  have hstar : starSubgraph G 1 = G := by
    refine Graph.ext (by ext x; fin_cases x <;> simp [G]) fun e x y ↦ ?_
    simp only [starSubgraph_isLink_iff, and_iff_left_iff_imp, G, banana_isLink, Set.mem_univ,
      true_and]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨0, by simp⟩
  have hVsc : V(starClique G 1) = {0} := by ext x; fin_cases x <;> simp [G]
  have hEsc : E(starClique G 1) = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    obtain ⟨x, y, hxy⟩ := (starClique G 1).exists_isLink_of_mem_edgeSet he
    have hx : x = 0 := by rw [← Set.mem_singleton_iff, ← hVsc]; exact hxy.left_mem
    have hy : y = 0 := by rw [← Set.mem_singleton_iff, ← hVsc]; exact hxy.right_mem
    subst x y; exact (starClique_loopless G 1).not_isLoopAt e 0 hxy
  have hsc_noEdge : starClique G 1 = Graph.noEdge {0} (Unit ⊕ Sym2 (Fin 2)) :=
    Graph.ext hVsc fun e _ _ ↦ by
      simp only [noEdge_isLink, iff_false]
      exact fun h ↦ by simpa [hEsc] using h.edge_mem
  have hclique : IsDClique (starClique G 1) (starClique G 1) 1 := by
    refine ⟨le_rfl, by rw [hVsc]; exact Set.finite_singleton 0,
      by rw [hVsc, Set.ncard_singleton], Set.Subset.rfl, fun x hx y hy hxy ↦ ?_⟩
    rw [hVsc, Set.mem_singleton_iff] at hx hy; exact absurd (hx.trans hy.symm) hxy
  have hcv : collapseVertex G 1 = Graph.noEdge {0} (Sym2 (Fin 2)) := by
    refine Graph.ext hVsc fun e x y ↦ ?_
    simp only [noEdge_isLink, iff_false]
    intro h
    have hx : x = 0 := by rw [← Set.mem_singleton_iff, ← hVsc]; exact h.left_mem
    have hy : y = 0 := by rw [← Set.mem_singleton_iff, ← hVsc]; exact h.right_mem
    exact h.1 (hx.trans hy.symm)
  exact ⟨hSimple, hstar, hVsc, hEsc, hsc_noEdge, hclique, hcv, fun ha _ _ ↦ ha⟩

/-- The `3`-vertex path `P_3` on `Fin 3` with edges `0 ↔ {0, 1}` and `1 ↔ {1, 2}`. -/
@[expose]
def pathThree : Graph (Fin 3) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))
  isLink_symm e _ := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h' with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := by
    fin_cases e <;> simp only [Set.mem_univ, true_iff]
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 2, by simp⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_pathThree : V(pathThree) = Set.univ := rfl
@[simp] theorem edgeSet_pathThree : E(pathThree) = Set.univ := rfl

/-- Incidence characterization for `pathThree`. -/
theorem pathThree_isLink_iff (e : Fin 2) (u v : Fin 3) :
    pathThree.IsLink e u v ↔
      (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) := Iff.rfl

/-- `pathThree` is simple. -/
theorem pathThree_simple : pathThree.Simple where
  not_isLoopAt e x h := by
    rw [← isLink_self_iff, pathThree_isLink_iff] at h
    fin_cases x <;> simp_all
  eq_of_isLink e f x y he hf := by
    rw [pathThree_isLink_iff] at he hf
    rcases he with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hf with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp_all

/-- `pathThree` is connected. -/
theorem pathThree_connected : pathThree.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have hto1 : ∀ z : Fin 3, pathThree.Reachable z 1 := fun z ↦ by
    fin_cases z
    · exact (by simp [pathThree_isLink_iff] : pathThree.IsLink 0 0 1).reachable
    · exact Reachable.refl (Set.mem_univ 1)
    · exact (by simp [pathThree_isLink_iff] : pathThree.IsLink 1 1 2).symm.reachable
  exact (hto1 x).trans (hto1 y).symm

/-- Edge weight assignment `(a, b)` on `pathThree`. -/
@[expose] def pathThreeWeight (a b : ℕ) : Fin 2 → ℕ := ![a, b]

@[simp] theorem pathThreeWeight_zero (a b : ℕ) : pathThreeWeight a b 0 = a := rfl
@[simp] theorem pathThreeWeight_one (a b : ℕ) : pathThreeWeight a b 1 = b := rfl

/-- Path contraction: collapsing the middle vertex `1` of `pathThree` with edge weights
`(a, b)` produces the single edge `{0, 2}` with weight `Nat.gcd a b`. -/
theorem pathContraction_example (a b : ℕ) :
    let G' := starClique pathThree 1
    let A' := starCliqueWeight pathThree (pathThreeWeight a b) 1
    let G'' := collapseVertex pathThree 1
    let A'' := collapseVertexWeight pathThree (pathThreeWeight a b) 1
    V(G') = {0, 2} ∧ E(G') = {Sum.inr s(0, 2)} ∧
      (∀ e x y, G'.IsLink e x y ↔ e = Sum.inr s(0, 2) ∧ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) ∧
      A' (Sum.inr s(0, 2)) = Nat.gcd a b ∧
      V(G'') = {0, 2} ∧ E(G'') = {s(0, 2)} ∧ A'' s(0, 2) = Nat.gcd a b := by
  intro G' A' G'' A''
  have hs := pathThree_simple
  have h10 : pathThree.IsLink 0 1 0 := by simp [pathThree_isLink_iff]
  have h12 : pathThree.IsLink 1 1 2 := by simp [pathThree_isLink_iff]
  have hV' : V(G') = {0, 2} := by ext x; fin_cases x <;> simp [G']
  have hlink : ∀ e x y, G'.IsLink e x y ↔
      e = Sum.inr s(0, 2) ∧ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) := by
    intro e x y
    cases e with
    | inl e₀ =>
      simp only [G', starClique_isLink_inl, pathThree_isLink_iff, reduceCtorEq, false_and,
        iff_false]
      fin_cases e₀ <;> fin_cases x <;> fin_cases y <;> decide
    | inr p =>
      rw [starClique_isLink_inr]
      refine ⟨fun ⟨hxy, hp, _, _, hxv, hyv⟩ ↦ ?_, fun ⟨he, hxy⟩ ↦ ?_⟩
      · subst p; fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by decide, Sum.inr.inj he, h10.adj, h12.adj, by decide, by decide⟩
        · exact ⟨by decide, (Sum.inr.inj he).trans Sym2.eq_swap, h12.adj, h10.adj,
            by decide, by decide⟩
  have hE' : E(G') = {Sum.inr s(0, 2)} := by
    ext e
    simp only [edgeSet_eq_setOfPred_exists_isLink, Set.mem_ofPred_eq, hlink, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun h ↦ ⟨0, 2, h, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hA' : A' (Sum.inr s(0, 2)) = Nat.gcd a b := by
    simp [A', starCliqueWeight_inr_of_isLink (pathThreeWeight a b) h10 h12]
  have hE'' : E(G'') = {s(0, 2)} := by
    ext e
    simp only [G'', collapseVertex_def, edgeSet_eq_setOfPred_exists_isLink,
      collapseMultiEdges_isLink, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, y, _, he, e', he'⟩ ↦ ?_, fun h ↦
      h ▸ ⟨0, 2, by decide, rfl, Sum.inr s(0, 2), (hlink _ 0 2).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    subst he
    obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hlink e' x y).mp he'
    · rfl
    · exact Sym2.eq_swap
  have hA'' : A'' s(0, 2) = Nat.gcd a b := by
    dsimp only [A'']
    rw [collapseVertexWeight_def,
      collapseMultiEdgesWeight_singleton (e := Sum.inr s(0, 2)) fun e ↦ by
        rw [hlink]
        simp [show (0 : Fin 3) ≠ 2 by decide]]
    exact hA'
  exact ⟨hV', hE', hlink, hA', hV', hE'', hA''⟩

/-- The `Y`-graph on `Fin 4` with center `3` and three leaves `0`, `1`, `2`, joined by edges
`0 ↔ {3, 0}`, `1 ↔ {3, 1}`, and `2 ↔ {3, 2}`. -/
@[expose]
def yGraph : Graph (Fin 4) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3))) ∨
    (e = 1 ∧ ((u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3))) ∨
    (e = 2 ∧ ((u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))
  isLink_symm e _ := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h' with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := by
    fin_cases e <;> simp only [Set.mem_univ, true_iff]
    · exact ⟨3, 0, by simp⟩
    · exact ⟨3, 1, by simp⟩
    · exact ⟨3, 2, by simp⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_yGraph : V(yGraph) = Set.univ := rfl
@[simp] theorem edgeSet_yGraph : E(yGraph) = Set.univ := rfl

/-- Incidence characterization for `yGraph`. -/
theorem yGraph_isLink_iff (e : Fin 3) (u v : Fin 4) :
    yGraph.IsLink e u v ↔
      (e = 0 ∧ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3))) ∨
      (e = 1 ∧ ((u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3))) ∨
      (e = 2 ∧ ((u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3))) := Iff.rfl

/-- `yGraph` is simple. -/
theorem yGraph_simple : yGraph.Simple where
  not_isLoopAt e x h := by rw [← isLink_self_iff, yGraph_isLink_iff] at h; fin_cases x <;> simp_all
  eq_of_isLink e f x y he hf := by
    rw [yGraph_isLink_iff] at he hf
    rcases he with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hf with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp_all

/-- `yGraph` is connected. -/
theorem yGraph_connected : yGraph.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨3, Set.mem_univ 3⟩, fun x y _ _ ↦ ?_⟩
  have hto3 : ∀ z : Fin 4, yGraph.Reachable z 3 := fun z ↦ by
    fin_cases z
    · exact (by simp [yGraph_isLink_iff] : yGraph.IsLink 0 3 0).symm.reachable
    · exact (by simp [yGraph_isLink_iff] : yGraph.IsLink 1 3 1).symm.reachable
    · exact (by simp [yGraph_isLink_iff] : yGraph.IsLink 2 3 2).symm.reachable
    · exact Reachable.refl (Set.mem_univ 3)
  exact (hto3 x).trans (hto3 y).symm

/-- Edge weight assignment `(c, a, b)` on `yGraph`: edge `0` (`{3, 0}`) gets `c`, edge `1`
(`{3, 1}`) gets `a`, and edge `2` (`{3, 2}`) gets `b`. -/
@[expose] def yGraphWeight (a b c : ℕ) : Fin 3 → ℕ := ![c, a, b]

@[simp] theorem yGraphWeight_zero (a b c : ℕ) : yGraphWeight a b c 0 = c := rfl
@[simp] theorem yGraphWeight_one (a b c : ℕ) : yGraphWeight a b c 1 = a := rfl
@[simp] theorem yGraphWeight_two (a b c : ℕ) : yGraphWeight a b c 2 = b := rfl

/-- `Y`-`Δ` transform: collapsing the center `3` of `yGraph` produces the `3`-cycle on
`{0, 1, 2}` with edge weights `Nat.gcd a c`, `Nat.gcd a b`, and `Nat.gcd b c`. -/
theorem yDelta_example (a b c : ℕ) :
    let G' := starClique yGraph 3
    let A' := starCliqueWeight yGraph (yGraphWeight a b c) 3
    let G'' := collapseVertex yGraph 3
    let A'' := collapseVertexWeight yGraph (yGraphWeight a b c) 3
    V(G') = {0, 1, 2} ∧ E(G') = {Sum.inr s(0, 1), Sum.inr s(1, 2), Sum.inr s(2, 0)} ∧
      IsDClique G' G' 3 ∧
      A' (Sum.inr s(0, 1)) = Nat.gcd a c ∧ A' (Sum.inr s(1, 2)) = Nat.gcd a b ∧
      A' (Sum.inr s(2, 0)) = Nat.gcd b c ∧
      V(G'') = {0, 1, 2} ∧ E(G'') = {s(0, 1), s(1, 2), s(2, 0)} ∧
      A'' s(0, 1) = Nat.gcd a c ∧ A'' s(1, 2) = Nat.gcd a b ∧ A'' s(2, 0) = Nat.gcd b c := by
  intro G' A' G'' A''
  have hs := yGraph_simple
  have h30 : yGraph.IsLink 0 3 0 := by simp [yGraph_isLink_iff]
  have h31 : yGraph.IsLink 1 3 1 := by simp [yGraph_isLink_iff]
  have h32 : yGraph.IsLink 2 3 2 := by simp [yGraph_isLink_iff]
  have hV' : V(G') = {0, 1, 2} := by ext x; fin_cases x <;> simp [G']
  have hlink : ∀ e x y, G'.IsLink e x y ↔
      ∃ p, e = Sum.inr p ∧ x ≠ y ∧ p = s(x, y) ∧ x ≠ 3 ∧ y ≠ 3 := by
    intro e x y
    cases e with
    | inl e₀ =>
      simp only [G', starClique_isLink_inl, yGraph_isLink_iff, reduceCtorEq, false_and,
        exists_false, iff_false]
      fin_cases e₀ <;> fin_cases x <;> fin_cases y <;> decide
    | inr p =>
      simp only [G', starClique_isLink_inr, Sum.inr.injEq, exists_eq_left']
      have h_adj : ∀ z : Fin 4, z ≠ 3 → yGraph.Adj 3 z := fun z hz ↦ by
        fin_cases z <;> simp_all [h30.adj, h31.adj, h32.adj]
      exact ⟨fun ⟨hxy, hp, _, _, hx3, hy3⟩ ↦ ⟨hxy, hp, hx3, hy3⟩,
        fun ⟨hxy, hp, hx3, hy3⟩ ↦ ⟨hxy, hp, h_adj x hx3, h_adj y hy3, hx3, hy3⟩⟩
  have hE' : E(G') = {Sum.inr s(0, 1), Sum.inr s(1, 2), Sum.inr s(2, 0)} := by
    ext e
    simp only [edgeSet_eq_setOfPred_exists_isLink, Set.mem_ofPred_eq, hlink,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, y, p, he, hxy, hp, hx3, hy3⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst he hp; fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, 1, s(0, 1), rfl, by decide, rfl, by decide, by decide⟩
      · exact ⟨1, 2, s(1, 2), rfl, by decide, rfl, by decide, by decide⟩
      · exact ⟨2, 0, s(2, 0), rfl, by decide, rfl, by decide, by decide⟩
  have hclique : IsDClique G' G' 3 := by
    refine ⟨le_rfl, by rw [hV']; exact Set.toFinite _, ?_, Set.Subset.rfl, fun x hx y hy hxy ↦ ?_⟩
    · rw [hV', Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton]
    · rw [hV'] at hx hy
      have hx3 : x ≠ 3 := by rcases hx with rfl | rfl | rfl <;> decide
      have hy3 : y ≠ 3 := by rcases hy with rfl | rfl | rfl <;> decide
      exact ⟨Sum.inr s(x, y), (hlink _ x y).mpr ⟨s(x, y), rfl, hxy, rfl, hx3, hy3⟩⟩
  have hA01 : A' (Sum.inr s(0, 1)) = Nat.gcd a c := by
    simpa [A', Nat.gcd_comm] using starCliqueWeight_inr_of_isLink (yGraphWeight a b c) h30 h31
  have hA12 : A' (Sum.inr s(1, 2)) = Nat.gcd a b := by
    simpa [A'] using starCliqueWeight_inr_of_isLink (yGraphWeight a b c) h31 h32
  have hA20 : A' (Sum.inr s(2, 0)) = Nat.gcd b c := by
    simpa [A'] using starCliqueWeight_inr_of_isLink (yGraphWeight a b c) h32 h30
  have hE'' : E(G'') = {s(0, 1), s(1, 2), s(2, 0)} := by
    ext e
    simp only [G'', collapseVertex_def, edgeSet_eq_setOfPred_exists_isLink,
      collapseMultiEdges_isLink, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, y, _, he, e', he'⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, rfl, _, _, hx3, hy3⟩ := (hlink e' x y).mp he'
      subst he; fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
    · rcases h with rfl | rfl | rfl
      · exact ⟨0, 1, by decide, rfl, Sum.inr s(0, 1),
          (hlink _ 0 1).mpr ⟨s(0, 1), rfl, by decide, rfl, by decide, by decide⟩⟩
      · exact ⟨1, 2, by decide, rfl, Sum.inr s(1, 2),
          (hlink _ 1 2).mpr ⟨s(1, 2), rfl, by decide, rfl, by decide, by decide⟩⟩
      · exact ⟨2, 0, by decide, rfl, Sum.inr s(2, 0),
          (hlink _ 2 0).mpr ⟨s(2, 0), rfl, by decide, rfl, by decide, by decide⟩⟩
  have h_lcm_pair : ∀ {x y : Fin 4}, x ≠ y → x ≠ 3 → y ≠ 3 →
      A'' s(x, y) = A' (Sum.inr s(x, y)) := by
    intro x y hxy hx3 hy3
    dsimp only [A'']
    rw [collapseVertexWeight_def]
    refine collapseMultiEdgesWeight_singleton fun e ↦ ?_
    rw [hlink]
    exact ⟨fun ⟨_, h, _, hp, _, _⟩ ↦ h.trans (congrArg Sum.inr hp),
      fun h ↦ ⟨s(x, y), h, hxy, rfl, hx3, hy3⟩⟩
  exact ⟨hV', hE', hclique, hA01, hA12, hA20, hV', hE'',
    (h_lcm_pair (by decide) (by decide) (by decide)).trans hA01,
    (h_lcm_pair (by decide) (by decide) (by decide)).trans hA12,
    (h_lcm_pair (by decide) (by decide) (by decide)).trans hA20⟩

/-- Edge collapse on a `2`-vertex banana multigraph: collapsing parallel edges `0, 1` with weights
`a, b` yields a simple single-edge graph with weight `Nat.lcm a b`. -/
theorem bananaCollapse_example (a b : ℕ) :
    let G : Graph (Fin 2) (Fin 2) := Graph.banana 0 1 ({0, 1} : Set (Fin 2))
    let A : Fin 2 → ℕ := ![a, b]
    let F : Finset (Fin 2) := {0, 1}
    have hF : F.Nonempty := ⟨0, by simp [F]⟩
    have hlink : ∀ e ∈ F, G.IsLink e 0 1 := fun e he ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [G]
    let G' := edgeCollapseAt G 0 1 F hF hlink
    let A' := edgeCollapseWeight A F
    V(G') = {0, 1} ∧ E(G') = {none} ∧ G'.Simple ∧ A' none = Nat.lcm a b ∧
      V(collapseMultiEdges G) = {0, 1} ∧ E(collapseMultiEdges G) = {s(0, 1)} ∧
      (collapseMultiEdges G).Simple ∧ collapseMultiEdgesWeight G A s(0, 1) = Nat.lcm a b := by
  intro G A F hF hlink G' A'
  have hG_loopless : G.Loopless := ⟨fun e x hx ↦ by
    simp only [G, ← isLink_self_iff, banana_isLink] at hx
    fin_cases x <;> simp at hx⟩
  have hV' : V(G') = {0, 1} := by simp [G', G]
  have hE' : E(G') = {none} := by
    ext e
    simp only [edgeSet_eq_setOfPred_exists_isLink, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases e with
    | some e₀ =>
      simp only [G', edgeCollapseAt_isLink_some, reduceCtorEq, iff_false, not_exists, not_and]
      intro _ _ _; fin_cases e₀ <;> simp [F]
    | none =>
      simp only [G', edgeCollapseAt_isLink_none, iff_true]; exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  have hSimple' : G'.Simple := {
    not_isLoopAt := (edgeCollapseAt_loopless G 0 1 F hF hlink).not_isLoopAt
    eq_of_isLink := fun e f _ _ he hf ↦ by
      have he_mem : e ∈ E(G') := he.edge_mem
      have hf_mem : f ∈ E(G') := hf.edge_mem
      rw [hE', Set.mem_singleton_iff] at he_mem hf_mem
      exact he_mem.trans hf_mem.symm }
  have hA' : A' none = Nat.lcm a b := by simp [A', F, A, Finset.lcm_insert, lcm_eq_nat_lcm]
  have hV'' : V(collapseMultiEdges G) = {0, 1} := by simp [G]
  have hE'' : E(collapseMultiEdges G) = {s(0, 1)} := by
    ext e
    simp only [edgeSet_eq_setOfPred_exists_isLink, collapseMultiEdges_isLink, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨x, y, hxy, he, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨0, 1, by decide, rfl, ⟨0, by simp [G]⟩⟩⟩
    subst he; fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy
  have hA'' : collapseMultiEdgesWeight G A s(0, 1) = Nat.lcm a b := by
    have hset : linkEdgeSet G 0 1 = {0, 1} := by ext e; simp [G]
    have hfin : (linkEdgeSet G 0 1).Finite := Set.toFinite _
    have hto : hfin.toFinset = {0, 1} := by ext e; simp [hset]
    rw [collapseMultiEdgesWeight_mk G A hfin, hto]
    simp [A, Finset.lcm_insert, lcm_eq_nat_lcm]
  exact ⟨hV', hE', hSimple', hA', hV'', hE'', collapseMultiEdges_simple G, hA''⟩

end Examples

end Papers.arxiv_2111_02471

end
