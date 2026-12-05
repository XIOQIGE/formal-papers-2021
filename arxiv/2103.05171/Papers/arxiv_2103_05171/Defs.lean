module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.EdgeColoring.Multifan

import PaperLib.Combinatorics.EdgeColoring.Factorization

/-!
# Definitions, Preliminary Lemmas, Full-Deficiency Pairs, and Short-Kites

Foundational definitions, preliminary edge-coloring lemmas, full-deficiency endpoint-pair APIs,
short-kite subgraphs, and non-degenerate regular Class 1 benchmark graphs for Yan Cao, Guantao
Chen, and Songling Shan, *An improvement to the vertex-splitting conjecture* (`arXiv:2103.05171v1`).

## Main declarations

- **$k$-vertices and $k$-neighbors**:
  `Papers.arxiv_2103_05171.IsKVertex`, `Papers.arxiv_2103_05171.isKVertex_def`,
  `Papers.arxiv_2103_05171.isKVertex_iff`, `Papers.arxiv_2103_05171.instDecidableIsKVertex`,
  `Papers.arxiv_2103_05171.IsKNeighbor`, `Papers.arxiv_2103_05171.isKNeighbor_def`,
  `Papers.arxiv_2103_05171.isKNeighbor_iff`,
  `Papers.arxiv_2103_05171.isKNeighbor_iff_adj_and_isKVertex`,
  `Papers.arxiv_2103_05171.instDecidableIsKNeighbor` (paired with canonical vertex-to-set
  distance `SimpleGraph.edistToSet` from `PaperLib.Combinatorics.SimpleGraph.MetricBall` and
  pair distance lemmas in `PaperLib.Combinatorics.EdgeColoring.Criticality`).
- **Preliminary edge-coloring lemmas**:
  `Papers.arxiv_2103_05171.vizing_adjacency_lemma`,
  `Papers.arxiv_2103_05171.vizing_adjacency_lemma_isKNeighbor`,
  `Papers.arxiv_2103_05171.vizing_adjacency_lemma_card`,
  `Papers.arxiv_2103_05171.multifan_isElementary`,
  `Papers.arxiv_2103_05171.multifan_areKempeLinked`,
  `Papers.arxiv_2103_05171.parity_lemma`.
- **Full-deficiency pairs**:
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair`,
  `Papers.arxiv_2103_05171.isFullDeficiencyPair_def`,
  `Papers.arxiv_2103_05171.isFullDeficiencyPair_iff`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.symm`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.ne`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.isElementary_pair`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.areKempeLinked`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.ncard_missingColorUnion_pair`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.missingColorSet_union_eq_univ`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.incidentColorSet_left_eq`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.incidentColorSet_right_eq`.
- **Short-kites**:
  `Papers.arxiv_2103_05171.IsShortKiteIn`, `Papers.arxiv_2103_05171.isShortKiteIn_def`,
  `Papers.arxiv_2103_05171.isShortKiteIn_iff`, `Papers.arxiv_2103_05171.IsShortKiteIn.swap_bc`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.swap_xy`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.toSubgraph`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.toSubgraph_verts`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.toSubgraph_adj`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.edgeSet_toSubgraph`,
  `Papers.arxiv_2103_05171.IsShortKiteIn.ncard_toSubgraph_verts`.
- **Non-degenerate regular Class 1 witnesses**:
  `Papers.arxiv_2103_05171.isClassOne_top_fin_six`,
  `Papers.arxiv_2103_05171.isVertexSplitAt_top_fin_six`,
  `Papers.arxiv_2103_05171.cocktailPartyFour`,
  `Papers.arxiv_2103_05171.isRegularOfDegree_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.maxDegree_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.connected_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.cocktailPartyFour_ne_top`,
  `Papers.arxiv_2103_05171.isClassOne_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.isVertexSplitAt_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.exists_isVertexSplitAt_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.isShortKiteIn_cocktailPartyFour`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 2 (``): $k$-vertices, $k$-neighbors, and vertex-to-set shortest-path
  distance (`IsKVertex`, `IsKNeighbor`, `SimpleGraph.edistToSet`); Vizing's Adjacency Lemma
  (``, `vizing_adjacency_lemma`, `vizing_adjacency_lemma_isKNeighbor`,
  `vizing_adjacency_lemma_card`); multifan elementarity and Kempe linkage
  (``, ``, ``,
  `multifan_isElementary`, `multifan_areKempeLinked`).
- Section 3: short-kites (`IsShortKiteIn`); Parity Lemma (`parity_lemma`); full-deficiency pairs
  and missing-color equations (``, `IsFullDeficiencyPair`,
  `IsFullDeficiencyPair.ncard_missingColorUnion_pair`,
  `IsFullDeficiencyPair.incidentColorSet_left_eq`,
  `IsFullDeficiencyPair.incidentColorSet_right_eq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_05171

/-! ### $k$-vertices and $k$-neighbors -/

section KVertexAndNeighbor

variable {V : Type*}

/-- A vertex `v` of a finite simple graph `G` is a *$k$-vertex* if `G.degree v = k`. -/
def IsKVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) (v : V) : Prop :=
  G.degree v = k
lemma isKVertex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) (v : V) :
    IsKVertex G k v = (G.degree v = k) := rfl
@[simp, grind =]
theorem isKVertex_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} {v : V} :
    IsKVertex G k v ↔ G.degree v = k := Iff.rfl

/-- Decidability of `IsKVertex` on finite decidable simple graphs. -/
instance instDecidableIsKVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (v : V) : Decidable (IsKVertex G k v) :=
  inferInstanceAs (Decidable (G.degree v = k))

/-- A vertex `w` is a *$k$-neighbor* of `v` in a finite simple graph `G` if `G.Adj v w` and
`G.degree w = k`. -/
def IsKNeighbor (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) (v w : V) : Prop :=
  G.Adj v w ∧ G.degree w = k
lemma isKNeighbor_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) (v w : V) :
    IsKNeighbor G k v w = (G.Adj v w ∧ G.degree w = k) := rfl
@[simp, grind =]
theorem isKNeighbor_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ} {v w : V} :
    IsKNeighbor G k v w ↔ G.Adj v w ∧ G.degree w = k := Iff.rfl

/-- Characterization of `IsKNeighbor` via adjacency and `IsKVertex`. -/
theorem isKNeighbor_iff_adj_and_isKVertex {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {v w : V} : IsKNeighbor G k v w ↔ G.Adj v w ∧ IsKVertex G k w := Iff.rfl

/-- Decidability of `IsKNeighbor` on finite decidable simple graphs. -/
instance instDecidableIsKNeighbor (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) (v w : V) : Decidable (IsKNeighbor G k v w) :=
  inferInstanceAs (Decidable (G.Adj v w ∧ G.degree w = k))

end KVertexAndNeighbor

/-! ### Preliminary edge-coloring lemmas -/

section PreliminaryLemmas

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Vizing's Adjacency Lemma (`Set.ncard` form).** In a finite Class 2 simple graph `G`, if
`s(x, y)` is an index-critical edge, then `x` has at least `G.maxDegree - G.degree y + 1`
`G.maxDegree`-vertices in `G.neighborSet x \ {y}`. -/
theorem vizing_adjacency_lemma (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree - G.degree y + 1 ≤
      {z ∈ G.neighborSet x \ {y} | IsKVertex G G.maxDegree z}.ncard := by
  simpa only [isKVertex_iff] using hc2.vizing_adjacency_ncard hcrit

/-- **Vizing's Adjacency Lemma (`IsKNeighbor` form).** In a finite Class 2 simple graph `G`, if
`s(x, y)` is an index-critical edge, then `x` has at least `G.maxDegree - G.degree y + 1`
`G.maxDegree`-neighbors in `Set.univ \ {y}`. -/
theorem vizing_adjacency_lemma_isKNeighbor (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree - G.degree y + 1 ≤
      {z ∈ (Set.univ \ {y} : Set V) | IsKNeighbor G G.maxDegree x z}.ncard := by
  have hset : {z ∈ (Set.univ \ {y} : Set V) | IsKNeighbor G G.maxDegree x z} =
      {z ∈ G.neighborSet x \ {y} | IsKVertex G G.maxDegree z} := by
    ext z; simp [and_left_comm, and_assoc]
  rw [hset]
  exact vizing_adjacency_lemma hc2 hcrit

/-- **Vizing's Adjacency Lemma (`Finset.card` form).** In a finite Class 2 simple graph `G`, if
`s(x, y)` is an index-critical edge, then `x` has at least `G.maxDegree - G.degree y + 1`
`G.maxDegree`-vertices in `G.neighborFinset x \ {y}`. -/
theorem vizing_adjacency_lemma_card [DecidableEq V] (hc2 : G.IsClassTwo) {x y : V}
    (hcrit : G.IsIndexCriticalEdge s(x, y)) :
    G.maxDegree - G.degree y + 1 ≤
      ((G.neighborFinset x \ {y}).filter (IsKVertex G G.maxDegree)).card := by
  simpa only [isKVertex_iff] using hc2.vizing_adjacency_card hcrit

/-- **Multifan elementarity.** In a finite Class 2 simple graph `G`, for every proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {e}` and every multifan `s` centered at `r` with
respect to `e` and `φ`, the vertex set `insert r {w | w ∈ s}` is `φ`-elementary. -/
theorem multifan_isElementary (hc2 : G.IsClassTwo) {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) :
    φ.IsElementary (insert r {w | w ∈ s}) :=
  hF.isElementary hc2 hφ

/-- **Multifan Kempe linkage.** In a finite Class 2 simple graph `G`, for every proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {e}` and every multifan `s` centered at `r` with
respect to `e` and `φ`, if `α ∈ φ.missingColorSet r`, `w ∈ s`, and `β ∈ φ.missingColorSet w`, then
`r` and `w` are `(α, β)`-Kempe linked under `φ`. -/
theorem multifan_areKempeLinked (hc2 : G.IsClassTwo) {e : Sym2 V}
    {φ : (G.deleteEdges {e}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {e}).IsProperEdgeColoring φ) {r : V} {s : List V}
    (hF : φ.IsMultifan G e r s) {α : Fin G.maxDegree} (hα : α ∈ φ.missingColorSet r)
    {w : V} (hw : w ∈ s) {β : Fin G.maxDegree} (hβ : β ∈ φ.missingColorSet w) :
    φ.AreKempeLinked α β r w :=
  (hF.areKempeLinked hc2 hφ α hα w hw β hβ).2

end PreliminaryLemmas

section ParityLemma

variable {V K : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Parity Lemma.** Under any proper edge coloring `φ : G.EdgeLabeling K` of a finite simple
graph `G`, for every color `α : K`, the number of vertices missing `α` has the same parity as
`Fintype.card V`. -/
theorem parity_lemma {φ : G.EdgeLabeling K} (hφ : G.IsProperEdgeColoring φ) (α : K) :
    {v : V | α ∈ φ.missingColorSet v}.ncard ≡ Fintype.card V [MOD 2] :=
  hφ.ncard_missingColorSet_modeq_card α

end ParityLemma

/-! ### Full-deficiency pairs -/

section FullDeficiencyPairDef

variable {V : Type*}

/-- Two vertices `(u, v)` form a *full-deficiency pair* of a finite simple graph `G` if `G.Adj u v`
and `G.degree u + G.degree v = G.maxDegree + 2`. -/
def IsFullDeficiencyPair (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) : Prop :=
  G.Adj u v ∧ G.degree u + G.degree v = G.maxDegree + 2
lemma isFullDeficiencyPair_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    IsFullDeficiencyPair G u v = (G.Adj u v ∧ G.degree u + G.degree v = G.maxDegree + 2) := rfl

end FullDeficiencyPairDef

section FullDeficiencyPair

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
theorem isFullDeficiencyPair_iff {u v : V} :
    IsFullDeficiencyPair G u v ↔ G.Adj u v ∧ G.degree u + G.degree v = G.maxDegree + 2 := Iff.rfl

/-- The two vertices of a full-deficiency pair are adjacent in `G`. -/
theorem IsFullDeficiencyPair.adj {u v : V} (hfull : IsFullDeficiencyPair G u v) : G.Adj u v :=
  hfull.1

/-- The degrees of a full-deficiency pair sum to `G.maxDegree + 2`. -/
theorem IsFullDeficiencyPair.degree_add_degree {u v : V} (hfull : IsFullDeficiencyPair G u v) :
    G.degree u + G.degree v = G.maxDegree + 2 := hfull.2

/-- Symmetry of `IsFullDeficiencyPair`. -/
@[symm]
theorem IsFullDeficiencyPair.symm {u v : V} (hfull : IsFullDeficiencyPair G u v) :
    IsFullDeficiencyPair G v u :=
  ⟨hfull.1.symm, by have hdeg := hfull.2; omega⟩

/-- The two vertices of a full-deficiency pair are distinct. -/
theorem IsFullDeficiencyPair.ne {u v : V} (hfull : IsFullDeficiencyPair G u v) : u ≠ v :=
  G.ne_of_adj hfull.1

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, the pair `{a, b}` is
`φ`-elementary. -/
theorem IsFullDeficiencyPair.isElementary_pair {a b : V} (hfull : IsFullDeficiencyPair G a b)
    (hc2 : G.IsClassTwo) {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    φ.IsElementary ({a, b} : Set V) := by
  have hF : φ.IsMultifan G s(a, b) a [b] :=
    SimpleGraph.EdgeLabeling.isMultifan_singleton_iff.mpr ⟨rfl, hfull.adj⟩
  simpa using multifan_isElementary hc2 hφ hF

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, `a` and `b` are `(α, β)`-Kempe linked
for every `α ∈ φ.missingColorSet a` and `β ∈ φ.missingColorSet b`. -/
theorem IsFullDeficiencyPair.areKempeLinked {a b : V} (hfull : IsFullDeficiencyPair G a b)
    (hc2 : G.IsClassTwo) {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    {α β : Fin G.maxDegree} (hα : α ∈ φ.missingColorSet a) (hβ : β ∈ φ.missingColorSet b) :
    φ.AreKempeLinked α β a b := by
  have hF : φ.IsMultifan G s(a, b) a [b] :=
    SimpleGraph.EdgeLabeling.isMultifan_singleton_iff.mpr ⟨rfl, hfull.adj⟩
  exact multifan_areKempeLinked hc2 hφ hF hα (List.mem_singleton_self b) hβ

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, the union of missing-color sets across
`{a, b}` has cardinality `G.maxDegree`. -/
theorem IsFullDeficiencyPair.ncard_missingColorUnion_pair {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    (φ.missingColorUnion ({a, b} : Set V)).ncard = G.maxDegree := by
  classical
  have hcoe : (({a, b} : Finset V) : Set V) = ({a, b} : Set V) := by simp
  have helem : φ.IsElementary (({a, b} : Finset V) : Set V) :=
    hcoe ▸ hfull.isElementary_pair hc2 hφ
  have hsum := SimpleGraph.EdgeLabeling.ncard_missingColorUnion_eq_sum helem
  rw [hcoe, Finset.sum_pair hfull.ne, hφ.ncard_missingColorSet_deleteEdges_left hfull.adj,
    hφ.ncard_missingColorSet_deleteEdges_right hfull.adj] at hsum
  have hda := G.degree_le_maxDegree a
  have hdb := G.degree_le_maxDegree b
  have hdeg := hfull.degree_add_degree
  omega

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, the missing-color sets at `a` and `b`
cover the entire palette `Fin G.maxDegree`. -/
theorem IsFullDeficiencyPair.missingColorSet_union_eq_univ {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    φ.missingColorSet a ∪ φ.missingColorSet b = Set.univ := by
  have hunion_eq : φ.missingColorUnion ({a, b} : Set V) =
      φ.missingColorSet a ∪ φ.missingColorSet b := by ext c; simp
  have hncard : (φ.missingColorSet a ∪ φ.missingColorSet b).ncard =
      (Set.univ : Set (Fin G.maxDegree)).ncard := by
    rw [← hunion_eq, hfull.ncard_missingColorUnion_pair hc2 hφ, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (le_of_eq hncard.symm) Set.finite_univ

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, the colors present at `a` coincide
with the colors missing at `b`. -/
theorem IsFullDeficiencyPair.incidentColorSet_left_eq {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    φ.incidentColorSet a = φ.missingColorSet b := by
  have hdisj := hc2.disjoint_missingColorSet_of_deleteEdges hφ
  have huniv := hfull.missingColorSet_union_eq_univ hc2 hφ
  ext c
  refine ⟨fun hinc ↦ ?_, fun hmb ↦ ?_⟩
  · have hnot_a : c ∉ φ.missingColorSet a :=
      fun ha ↦ SimpleGraph.EdgeLabeling.mem_missingColorSet_iff.mp ha hinc
    exact (huniv ▸ Set.mem_univ c).resolve_left hnot_a
  · by_contra hnot_inc
    exact Set.disjoint_right.mp hdisj hmb
      (SimpleGraph.EdgeLabeling.mem_missingColorSet_iff.mpr hnot_inc)

/-- For a full-deficiency pair `(a, b)` in a Class 2 graph `G` and any proper
`G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}`, the colors present at `b` coincide
with the colors missing at `a`. -/
theorem IsFullDeficiencyPair.incidentColorSet_right_eq {a b : V}
    (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ) :
    φ.incidentColorSet b = φ.missingColorSet a := by
  have hdisj := hc2.disjoint_missingColorSet_of_deleteEdges hφ
  have huniv := hfull.missingColorSet_union_eq_univ hc2 hφ
  ext c
  refine ⟨fun hinc ↦ ?_, fun hma ↦ ?_⟩
  · have hnot_b : c ∉ φ.missingColorSet b :=
      fun hb ↦ SimpleGraph.EdgeLabeling.mem_missingColorSet_iff.mp hb hinc
    exact (huniv ▸ Set.mem_univ c).resolve_right hnot_b
  · by_contra hnot_inc
    exact Set.disjoint_left.mp hdisj hma
      (SimpleGraph.EdgeLabeling.mem_missingColorSet_iff.mpr hnot_inc)

end FullDeficiencyPair

/-! ### Short-kites -/

section ShortKite

variable {V : Type*}

/-- Six vertices `(a, b, c, u, x, y)` form a *short-kite* in `G` if they are pairwise distinct and
`G` contains the `4`-cycle `a - b - u - c - a` together with the two pendant edges `u - x` and
`u - y`. -/
def IsShortKiteIn (G : SimpleGraph V) (a b c u x y : V) : Prop :=
  [a, b, c, u, x, y].Nodup ∧
    G.Adj a b ∧ G.Adj b u ∧ G.Adj u c ∧ G.Adj c a ∧ G.Adj u x ∧ G.Adj u y
lemma isShortKiteIn_def (G : SimpleGraph V) (a b c u x y : V) :
    IsShortKiteIn G a b c u x y =
      ([a, b, c, u, x, y].Nodup ∧
        G.Adj a b ∧ G.Adj b u ∧ G.Adj u c ∧ G.Adj c a ∧ G.Adj u x ∧ G.Adj u y) := rfl
@[simp, grind =]
theorem isShortKiteIn_iff {G : SimpleGraph V} {a b c u x y : V} :
    IsShortKiteIn G a b c u x y ↔
      [a, b, c, u, x, y].Nodup ∧
        G.Adj a b ∧ G.Adj b u ∧ G.Adj u c ∧ G.Adj c a ∧ G.Adj u x ∧ G.Adj u y := Iff.rfl

/-- The six vertices `[a, b, c, u, x, y]` of a short-kite are duplicate-free. -/
theorem IsShortKiteIn.nodup {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : [a, b, c, u, x, y].Nodup := h.1

/-- Exchanging `b` and `c` along the `4`-cycle `a - b - u - c - a` preserves `IsShortKiteIn`. -/
theorem IsShortKiteIn.swap_bc {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : IsShortKiteIn G a c b u x y := by
  obtain ⟨hnodup, hab, hbu, huc, hca, hux, huy⟩ := h
  have hperm : [a, b, c, u, x, y].Perm [a, c, b, u, x, y] :=
    List.Perm.cons a (List.Perm.swap c b [u, x, y])
  exact ⟨hperm.nodup_iff.mp hnodup, hca.symm, huc.symm, hbu.symm, hab.symm, hux, huy⟩

/-- Exchanging the two pendant vertices `x` and `y` preserves `IsShortKiteIn`. -/
theorem IsShortKiteIn.swap_xy {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : IsShortKiteIn G a b c u y x := by
  obtain ⟨hnodup, hab, hbu, huc, hca, hux, huy⟩ := h
  have hperm : [a, b, c, u, x, y].Perm [a, b, c, u, y, x] :=
    List.Perm.cons a
      (List.Perm.cons b (List.Perm.cons c (List.Perm.cons u (List.Perm.swap y x []))))
  exact ⟨hperm.nodup_iff.mp hnodup, hab, hbu, huc, hca, huy, hux⟩

private lemma adj_of_sym2_eq {G : SimpleGraph V} {v w p q : V} (hpq : G.Adj p q)
    (heq : s(v, w) = s(p, q)) : G.Adj v w :=
  G.mem_edgeSet.mp (heq ▸ G.mem_edgeSet.mpr hpq)

private lemma mem_verts_of_sym2_eq {v w p q : V} {S : Set V} (hp : p ∈ S) (hq : q ∈ S)
    (heq : s(v, w) = s(p, q)) : v ∈ S := by
  rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left v w) with rfl | rfl
  exacts [hp, hq]

/-- The `6`-vertex subgraph `H : G.Subgraph` determined by a short-kite `(a, b, c, u, x, y)` in `G`,
with vertex set `{a, b, c, u, x, y}` and edge set `{s(a, b), s(b, u), s(u, c), s(c, a), s(u, x),
s(u, y)}`. -/
def IsShortKiteIn.toSubgraph {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : G.Subgraph where
  verts := {a, b, c, u, x, y}
  Adj v w :=
    s(v, w) = s(a, b) ∨ s(v, w) = s(b, u) ∨ s(v, w) = s(u, c) ∨
      s(v, w) = s(c, a) ∨ s(v, w) = s(u, x) ∨ s(v, w) = s(u, y)
  adj_sub ha := by
    obtain ⟨_, hab, hbu, huc, hca, hux, huy⟩ := h
    rcases ha with heq | heq | heq | heq | heq | heq
    exacts [adj_of_sym2_eq hab heq, adj_of_sym2_eq hbu heq, adj_of_sym2_eq huc heq,
      adj_of_sym2_eq hca heq, adj_of_sym2_eq hux heq, adj_of_sym2_eq huy heq]
  edge_vert ha := by
    rcases ha with heq | heq | heq | heq | heq | heq <;>
      exact mem_verts_of_sym2_eq (by simp) (by simp) heq
  symm := ⟨fun {v w} ha ↦ by rwa [Sym2.eq_swap]⟩

@[simp] theorem IsShortKiteIn.toSubgraph_verts {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : h.toSubgraph.verts = {a, b, c, u, x, y} := rfl
@[simp, grind =] theorem IsShortKiteIn.toSubgraph_adj {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) (v w : V) :
    h.toSubgraph.Adj v w ↔
      s(v, w) = s(a, b) ∨ s(v, w) = s(b, u) ∨ s(v, w) = s(u, c) ∨
        s(v, w) = s(c, a) ∨ s(v, w) = s(u, x) ∨ s(v, w) = s(u, y) := Iff.rfl
@[simp] theorem IsShortKiteIn.edgeSet_toSubgraph {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) :
    h.toSubgraph.edgeSet = {s(a, b), s(b, u), s(u, c), s(c, a), s(u, x), s(u, y)} := by
  ext e; induction e using Sym2.ind with | _ v w => simp

/-- The subgraph underlying a short-kite has exactly `6` vertices. -/
theorem IsShortKiteIn.ncard_toSubgraph_verts {G : SimpleGraph V} {a b c u x y : V}
    (h : IsShortKiteIn G a b c u x y) : h.toSubgraph.verts.ncard = 6 := by
  classical
  have hcoe : (([a, b, c, u, x, y] : List V).toFinset : Set V) = h.toSubgraph.verts := by
    ext z; simp
  rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup]
  rfl

end ShortKite

/-! ### Non-degenerate regular Class 1 benchmark graphs -/

section Witnesses

/-- The complete graph `K_6` on `Fin 6` is of Class 1 (`χ'(K_6) = 5 = Δ(K_6)`). -/
theorem isClassOne_top_fin_six : (⊤ : SimpleGraph (Fin 6)).IsClassOne := by
  obtain ⟨H, hH⟩ :=
    SimpleGraph.exists_isKFactorization_top_of_even_card (V := Fin 6) ⟨3, by decide⟩
  have hfac : (⊤ : SimpleGraph (Fin 6)).IsKFactorable 1 5 := ⟨H, hH⟩
  have hmax : (⊤ : SimpleGraph (Fin 6)).maxDegree = 5 := by simp
  rw [SimpleGraph.isClassOne_iff_colorable_lineGraph, hmax]
  exact hfac.colorable_lineGraph

/-- Splitting vertex `0` of `K_6` along `{1}` and `{2, 3, 4, 5}` is a valid vertex-splitting
partition. -/
theorem isVertexSplitAt_top_fin_six :
    (⊤ : SimpleGraph (Fin 6)).IsVertexSplitAt 0 {1} {2, 3, 4, 5} := by
  rw [SimpleGraph.isVertexSplitAt_iff]
  refine ⟨⟨1, rfl⟩, ⟨2, Or.inl rfl⟩, Set.disjoint_singleton_left.mpr (by decide), ?_⟩
  ext x; fin_cases x <;> simp

/-- The `8`-vertex `6`-regular cocktail party graph `K_8 - M` on `Fin 8`, obtained by deleting the
antipodal perfect matching `{{i, 7 - i} | 0 ≤ i < 4}` from the complete graph on `Fin 8`. -/
def cocktailPartyFour : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ u.val + v.val ≠ 7
  symm := ⟨fun {u v} ⟨hne, hsum⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩
lemma cocktailPartyFour_def (u v : Fin 8) :
    cocktailPartyFour.Adj u v = (u ≠ v ∧ u.val + v.val ≠ 7) := rfl
@[simp, grind =]
theorem cocktailPartyFour_adj (u v : Fin 8) :
    cocktailPartyFour.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 7 := Iff.rfl

/-- Decidability of adjacency in `cocktailPartyFour`. -/
instance instDecidableRelCocktailPartyFourAdj : DecidableRel cocktailPartyFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val + v.val ≠ 7))

private def optionZModSevenEquivFinEight : Option (ZMod 7) ≃ Fin 8 where
  toFun
    | none => 7
    | some x => ⟨x.val, Nat.lt_succ_of_lt (ZMod.val_lt x)⟩
  invFun u := if u.val < 7 then some (u.val : ZMod 7) else none
  left_inv x := by
    cases x with
    | none => simp
    | some a => simp [ZMod.val_lt a]
  right_inv u := by
    by_cases h : u.val < 7
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      change ((u.val : ZMod 7)).val = u.val
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
    · simp only [h, ↓reduceIte]
      exact Fin.ext (by omega)

@[simp] private lemma val_optionZModSevenEquivFinEight_none :
    (optionZModSevenEquivFinEight none).val = 7 := rfl
@[simp] private lemma val_optionZModSevenEquivFinEight_some (x : ZMod 7) :
    (optionZModSevenEquivFinEight (some x)).val = x.val := rfl

private lemma roundRobinFactor_three_zero_iff_sum_eq_seven {x y : Option (ZMod 7)} (hxy : x ≠ y) :
    (SimpleGraph.roundRobinFactor 3 0).Adj x y ↔
      (optionZModSevenEquivFinEight x).val + (optionZModSevenEquivFinEight y).val = 7 := by
  rw [SimpleGraph.roundRobinFactor_adj]
  rcases x with _ | a <;> rcases y with _ | b
  · exact absurd rfl hxy
  · simp only [SimpleGraph.roundRobinPartner_none, Option.some.injEq,
      val_optionZModSevenEquivFinEight_none, val_optionZModSevenEquivFinEight_some]
    exact ⟨fun h ↦ by subst h; simp [ZMod.val_zero],
      fun h ↦ ZMod.val_injective 7 (ZMod.val_zero.trans (by omega : b.val = 0).symm)⟩
  · by_cases ha : a = 0
    · subst ha; simp [ZMod.val_zero]
    · rw [SimpleGraph.roundRobinPartner_some_of_ne 3 ha]
      simp only [reduceCtorEq, val_optionZModSevenEquivFinEight_some,
        val_optionZModSevenEquivFinEight_none, false_iff]
      have ha0 : a.val ≠ 0 := fun h ↦ ha (ZMod.val_injective 7 (h.trans ZMod.val_zero.symm))
      omega
  · by_cases ha : a = 0
    · subst ha
      simp only [SimpleGraph.roundRobinPartner_some_self, reduceCtorEq,
        val_optionZModSevenEquivFinEight_some, ZMod.val_zero, zero_add, false_iff]
      exact (ZMod.val_lt b).ne
    · rw [SimpleGraph.roundRobinPartner_some_of_ne 3 ha, Option.some.injEq]
      simp only [val_optionZModSevenEquivFinEight_some]
      have ha_pos : 0 < a.val :=
        Nat.pos_of_ne_zero fun h ↦ ha (ZMod.val_injective 7 (h.trans ZMod.val_zero.symm))
      have ha_lt : a.val < 7 := ZMod.val_lt a
      have hb_lt : b.val < 7 := ZMod.val_lt b
      constructor
      · rintro rfl
        have hzero : a + (2 * (0 : ZMod 7) - a) = 0 := by ring
        have hmod : (a.val + (2 * (0 : ZMod 7) - a).val) % 7 = 0 := by
          rw [← ZMod.val_add, hzero, ZMod.val_zero]
        have hlt2 : (2 * (0 : ZMod 7) - a).val < 7 := ZMod.val_lt _
        omega
      · intro hsum
        have hab0 : a + b = 0 := by
          rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add, hsum]
          exact ZMod.natCast_self 7
        calc 2 * (0 : ZMod 7) - a = (a + b) - a := by rw [hab0]; ring
          _ = b := by ring

private lemma isKFactorable_cocktailPartyFour : cocktailPartyFour.IsKFactorable 1 6 := by
  let F : Fin 6 → SimpleGraph (Option (ZMod 7)) :=
    fun j ↦ SimpleGraph.roundRobinFactor 3 ((j.val + 1 : ℕ) : ZMod 7)
  let G₀ : SimpleGraph (Option (ZMod 7)) := ⨆ j : Fin 6, F j
  have hRR := SimpleGraph.isKFactorization_top_option_zmod 3
  have hj_val : ∀ j : Fin 6, (((j.val + 1 : ℕ) : ZMod 7)).val = j.val + 1 := fun j ↦ by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hF_fact : G₀.IsKFactorization 1 F := by
    rw [SimpleGraph.isKFactorization_iff]
    refine ⟨fun j ↦ SimpleGraph.isKFactor_iff.mpr
      ⟨le_iSup F j, (SimpleGraph.isKFactor_top_roundRobinFactor 3 _).encard_neighborSet⟩,
      fun j₁ j₂ hne ↦ hRR.pairwise_disjoint fun heq ↦ hne ?_, rfl⟩
    have hv := congrArg ZMod.val heq
    rw [hj_val j₁, hj_val j₂] at hv
    exact Fin.ext (by omega)
  let iso : G₀ ≃g cocktailPartyFour :=
    { toEquiv := optionZModSevenEquivFinEight
      map_rel_iff' := fun {x y} ↦ by
        rw [cocktailPartyFour_adj, optionZModSevenEquivFinEight.injective.ne_iff]
        constructor
        · rintro ⟨hxy, hsum⟩
          have hnot0 : ¬ (SimpleGraph.roundRobinFactor 3 0).Adj x y :=
            (roundRobinFactor_three_zero_iff_sum_eq_seven hxy).not.mpr hsum
          have htop : (⨆ i : ZMod 7, SimpleGraph.roundRobinFactor 3 i).Adj x y :=
            hRR.iSup_eq.symm ▸ hxy
          obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp htop
          have hi0 : i ≠ 0 := fun h ↦ hnot0 (h ▸ hi)
          have hi_pos : 0 < i.val :=
            Nat.pos_of_ne_zero fun h ↦ hi0 (ZMod.val_injective 7 (h.trans ZMod.val_zero.symm))
          have hi_lt : i.val < 7 := ZMod.val_lt i
          let j : Fin 6 := ⟨i.val - 1, by omega⟩
          have hji : ((j.val + 1 : ℕ) : ZMod 7) = i := by
            have hsub : j.val + 1 = i.val := by dsimp [j]; omega
            rw [hsub, ZMod.natCast_zmod_val]
          have hFj : F j = SimpleGraph.roundRobinFactor 3 i :=
            congrArg (SimpleGraph.roundRobinFactor 3) hji
          exact SimpleGraph.iSup_adj.mpr ⟨j, hFj ▸ hi⟩
        · intro hadj
          have hxy : x ≠ y := G₀.ne_of_adj hadj
          refine ⟨hxy, (roundRobinFactor_three_zero_iff_sum_eq_seven hxy).not.mp ?_⟩
          obtain ⟨j, hj⟩ := SimpleGraph.iSup_adj.mp hadj
          have hne0 : ((j.val + 1 : ℕ) : ZMod 7) ≠ 0 := fun h ↦ by
            have hv := congrArg ZMod.val h
            rw [hj_val j, ZMod.val_zero] at hv; omega
          exact SimpleGraph.disjoint_left.mp (hRR.pairwise_disjoint hne0) x y hj }
  exact (SimpleGraph.isKFactorable_iff.mpr ⟨F, hF_fact⟩).congr iso

/-- `cocktailPartyFour` is `6`-regular. -/
theorem isRegularOfDegree_cocktailPartyFour : cocktailPartyFour.IsRegularOfDegree 6 := by
  simpa using isKFactorable_cocktailPartyFour.isRegularOfDegree

@[simp]
theorem maxDegree_cocktailPartyFour : cocktailPartyFour.maxDegree = 6 :=
  isRegularOfDegree_cocktailPartyFour.maxDegree_eq

/-- `cocktailPartyFour` is connected. -/
theorem connected_cocktailPartyFour : cocktailPartyFour.Connected :=
  SimpleGraph.connected_of_isRegularOfDegree_of_two_mul_ge
    isRegularOfDegree_cocktailPartyFour (by decide)

/-- `cocktailPartyFour` is strictly non-complete (`cocktailPartyFour ≠ ⊤`). -/
theorem cocktailPartyFour_ne_top : cocktailPartyFour ≠ ⊤ := by
  intro htop
  have hadj : cocktailPartyFour.Adj 0 7 := by rw [htop]; decide
  simp at hadj

/-- `cocktailPartyFour` is of Class 1 (`χ'(cocktailPartyFour) = 6 = Δ(cocktailPartyFour)`). -/
theorem isClassOne_cocktailPartyFour : cocktailPartyFour.IsClassOne := by
  rw [SimpleGraph.isClassOne_iff_colorable_lineGraph, maxDegree_cocktailPartyFour]
  exact isKFactorable_cocktailPartyFour.colorable_lineGraph

/-- Splitting vertex `0` of `cocktailPartyFour` along `{1}` and `{2, 3, 4, 5, 6}` is a valid
vertex-splitting partition. -/
theorem isVertexSplitAt_cocktailPartyFour :
    cocktailPartyFour.IsVertexSplitAt 0 {1} {2, 3, 4, 5, 6} := by
  rw [SimpleGraph.isVertexSplitAt_iff]
  refine ⟨⟨1, rfl⟩, ⟨2, Or.inl rfl⟩, Set.disjoint_singleton_left.mpr (by decide), ?_⟩
  ext x; fin_cases x <;> simp

/-- `cocktailPartyFour` admits a valid vertex-splitting partition at vertex `0`. -/
theorem exists_isVertexSplitAt_cocktailPartyFour :
    ∃ N₁ N₂, cocktailPartyFour.IsVertexSplitAt 0 N₁ N₂ :=
  ⟨{1}, {2, 3, 4, 5, 6}, isVertexSplitAt_cocktailPartyFour⟩

/-- Concrete non-complete short-kite witness `(0, 1, 2, 3, 5, 6)` inside `cocktailPartyFour`. -/
theorem isShortKiteIn_cocktailPartyFour :
    IsShortKiteIn cocktailPartyFour 0 1 2 3 5 6 := by
  rw [isShortKiteIn_iff]; decide

end Witnesses

end Papers.arxiv_2103_05171
