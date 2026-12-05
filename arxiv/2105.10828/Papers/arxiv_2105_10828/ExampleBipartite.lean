module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.BipartiteDecomp

/-!
# Bipartite Idempotence Remarks and Figure 1 Decomposition Example

This module formalizes the bipartite idempotence remarks and the first bipartite matrix-graph
example from Section 5 of `arXiv:2105.10828`:
- `bipartite_idemp_witness`: trivial `B(1 × 1)` idempotence under both `vrspIn` and `vrsp`
  (lines 1490, 1705);
- `bipartite_non_idemp_witness`: `B(2 × 4)` non-idempotence with `|V(B \boxbackslash B)| = 2^2 +
  4^2 = 20` vertices (lines 1703–1705);
- `fig1Graph` and `fig1_decomp`: Figure 1 (lines 1491–1700, 9 vertices and 16 arcs).

## Main declarations

- `trivialBipG`, `bipartite_idemp_witness`
- `bip24V1`, `bip24V2`, `bip24G`, `bipartite_non_idemp_witness`
- `fig1Graph`, `fig1_decomp`

## Source correspondence

- `threenewgraphdecomposition.tex` (Section 5, Figure 1, lines
  1490–1705).
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section BipartiteRemarks

/-- Trivial `B(1 × 1)` complete bipartite graph on `Fin 2`. -/
@[expose] def trivialBipG : LabelledDigraph (Fin 2) Unit where
  Adj u v _ := u = 0 ∧ v = 1

/-- Witness that a trivial `B(1 × 1)` bipartite graph is idempotent under both `vrspIn` and
`vrsp`. -/
noncomputable def bipartite_idemp_witness :
    Iso (vrspIn trivialBipG trivialBipG) trivialBipG ×
    Iso (vrsp trivialBipG trivialBipG) trivialBipG := by
  have htriv : trivialBipG.IsTrivialBipartiteOn {0} {1} := by
    refine ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_, ?_⟩, Set.ncard_singleton 0, Set.ncard_singleton 1⟩
    · rw [Set.disjoint_left]; intro x hx hy
      simp only [Set.mem_singleton_iff] at hx hy
      rw [hx] at hy; cases hy
    · ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases x <;> simp
    · rintro u v _ ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
  have harcs : ∀ u v (l : Unit), trivialBipG.Adj u v l ↔ u = 0 ∧ v = 1 ∧ l = () := by
    intro u v ⟨⟩; simp [trivialBipG]
  exact ⟨trivialBipartite_vrspIn_idemp trivialBipG htriv rfl rfl harcs,
    trivialBipartite_vrsp_idemp trivialBipG htriv rfl rfl harcs⟩

/-- First partite set `{0, 1}` of `B(2 × 4)`. -/
@[expose] def bip24V1 : Set (Fin 6) := {v | v.1 < 2}

/-- Second partite set `{2, 3, 4, 5}` of `B(2 × 4)`. -/
@[expose] def bip24V2 : Set (Fin 6) := {v | 2 ≤ v.1}

/-- Complete bipartite graph `B(2 × 4)` on `Fin 6` with a single arc label. -/
@[expose] def bip24G : LabelledDigraph (Fin 6) Unit where
  Adj u v _ := u ∈ bip24V1 ∧ v ∈ bip24V2

/-- Witness that `B(2 × 4)` is not idempotent under `vrsp`, having `|V(B \boxbackslash B)| = 2^2 +
4^2 = 20` vertices instead of `6`. -/
lemma bipartite_non_idemp_witness :
    (vrspSet bip24G bip24G).ncard = 20 ∧ IsEmpty (Iso (vrsp bip24G bip24G) bip24G) := by
  have hcomp : bip24G.IsCompleteBipartiteOn bip24V1 bip24V2 := by
    refine ⟨⟨⟨0, by simp [bip24V1]⟩, ⟨2, by simp [bip24V2]⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [bip24V1, bip24V2, Set.mem_ofPred_eq] at hx1 hx2
      omega
    · ext x; simp only [Set.mem_union, bip24V1, bip24V2, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    · rintro u v _ ⟨hu, hv⟩; exact Or.inl ⟨hu, hv⟩
    · intro x hx y hy; exact ⟨(), Or.inl ⟨hx, hy⟩⟩
  have harcs : ∀ u v (l : Unit), bip24G.Adj u v l ↔ u ∈ bip24V1 ∧ v ∈ bip24V2 ∧ l = () := by
    intro u v ⟨⟩; simp [bip24G]
  have hc1 : bip24V1.ncard = 2 := by
    have hset : bip24V1 = {0, 1} := by
      ext x; simp only [bip24V1, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases x <;> simp
    rw [hset, Set.ncard_pair (by omega)]
  have hc2 : bip24V2.ncard = 4 := by
    have hset : bip24V2 = {2, 3, 4, 5} := by
      ext x; simp only [bip24V2, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases x <;> simp
    rw [hset]
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by omega)]
  have hcard := completeBipartite_singleLabel_vrsp_ncard bip24G hcomp () harcs
  rw [hc1, hc2] at hcard
  exact ⟨hcard, completeBipartite_singleLabel_not_iso_vrsp bip24G hcomp () harcs
    (Or.inl (by omega))⟩

end BipartiteRemarks

section Figure1Example

/-- Explicit arc list for the 9-vertex, 16-arc bipartite matrix graph in Figure 1. -/
@[expose] def fig1Arcs : List (Fin 9 × Fin 9 × Fin 9) :=
  [ (0, 3, 0), (0, 8, 8), (0, 1, 1), (0, 2, 2),
    (1, 3, 3), (1, 4, 3), (1, 5, 3), (1, 6, 3),
    (2, 3, 3), (2, 4, 3), (2, 5, 3), (2, 6, 3),
    (3, 7, 4), (4, 7, 5), (5, 8, 6), (6, 8, 7) ]

/-- The 9-vertex, 16-arc bipartite matrix graph from the first bipartite decomposition
example. -/
@[expose] def fig1Graph : LabelledDigraph (Fin 9) (Fin 9) where
  Adj u v l := (u, v, l) ∈ fig1Arcs

private def fig1Row : Fin 9 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5

private def fig1Col : Fin 9 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 4 | 7 => 5 | 8 => 6

private def fig1Tail : Fin 9 → Set (Fin 9)
  | 0 => {0} | 1 => {0} | 2 => {0} | 3 => {1, 2} | 4 => {3}
  | 5 => {4} | 6 => {5} | 7 => {6} | 8 => {0}

private def fig1Head : Fin 9 → Set (Fin 9)
  | 0 => {3} | 1 => {1} | 2 => {2} | 3 => {3, 4, 5, 6} | 4 => {7}
  | 5 => {7} | 6 => {8} | 7 => {8} | 8 => {8}

private lemma fig1Row_col_inj : Injective (fun v : Fin 9 ↦ (fig1Row v, fig1Col v)) := by
  intro u v h
  have h1 : fig1Row u = fig1Row v := congrArg Prod.fst h
  have h2 : fig1Col u = fig1Col v := congrArg Prod.snd h
  fin_cases u <;> fin_cases v <;> simp_all [fig1Row, fig1Col]

private lemma fig1_singleton_isGrid (v : Fin 9) {S : Set (Fin 9)} (hS : S = {v}) :
    IsGrid fig1Row fig1Col S := by
  subst hS
  refine ⟨{fig1Row v}, {fig1Col v}, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rintro i hi j hj
    exact ⟨v, hi.symm, hj.symm⟩
  · ext w
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hr, hc⟩; exact fig1Row_col_inj (Prod.ext hr hc)

private def fig1Parts (s : Fin 9) : BipartiteGridSubgraph fig1Graph fig1Row fig1Col where
  label := s
  tailSet := fig1Tail s
  headSet := fig1Head s
  tail_isGrid := by
    fin_cases s
    · exact fig1_singleton_isGrid 0 rfl
    · exact fig1_singleton_isGrid 0 rfl
    · exact fig1_singleton_isGrid 0 rfl
    · refine ⟨{1}, {1, 2}, ⟨1, rfl⟩, ⟨1, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i rfl j (rfl | rfl)
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [fig1Tail, fig1Row, fig1Col]
    · exact fig1_singleton_isGrid 3 rfl
    · exact fig1_singleton_isGrid 4 rfl
    · exact fig1_singleton_isGrid 5 rfl
    · exact fig1_singleton_isGrid 6 rfl
    · exact fig1_singleton_isGrid 0 rfl
  head_isGrid := by
    fin_cases s
    · exact fig1_singleton_isGrid 3 rfl
    · exact fig1_singleton_isGrid 1 rfl
    · exact fig1_singleton_isGrid 2 rfl
    · refine ⟨{2, 3}, {3, 4}, ⟨2, Or.inl rfl⟩, ⟨3, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
        · exact ⟨6, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [fig1Head, fig1Row, fig1Col]
    · exact fig1_singleton_isGrid 7 rfl
    · exact fig1_singleton_isGrid 7 rfl
    · exact fig1_singleton_isGrid 8 rfl
    · exact fig1_singleton_isGrid 8 rfl
    · exact fig1_singleton_isGrid 8 rfl
  disjoint := by
    rw [Set.disjoint_left]
    fin_cases s <;> intro x hx hy <;>
      simp only [fig1Tail, fig1Head, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy <;>
      rcases hx with rfl | rfl <;> rcases hy with hy | hy | hy | hy <;>
      simp_all
  adj_mem u v huv := by
    simp only [fig1Graph, fig1Arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at huv
    rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [fig1Tail, fig1Head]
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;>
      simp only [fig1Tail, fig1Head, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [fig1Graph, fig1Arcs]

private def fig1RowSlices : List (Set (Fin 9)) := [{1, 2}, {3, 5}, {4, 6}]
private def fig1ColSlices : List (Set (Fin 9)) := [{3, 4}, {5, 6}]

private def fig1Matrix : BipartiteMatrixGraph (I := Fin 6) (J := Fin 7) (ι := Fin 9) fig1Graph where
  row := fig1Row
  col := fig1Col
  coord_inj := fig1Row_col_inj
  parts := fig1Parts
  parts_cover_arcs _ _ l _ := ⟨l, rfl⟩
  no_same_row_col u v l h := by
    simp only [fig1Graph, fig1Arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  rowSlices := fig1RowSlices
  colSlices := fig1ColSlices
  rowSlices_const s hs := by
    simp only [fig1RowSlices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨1, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
    · exact ⟨2, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
    · exact ⟨3, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  colSlices_const s hs := by
    simp only [fig1ColSlices, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨3, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
    · exact ⟨4, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  rowSlices_overlap u v heq := by
    fin_cases u <;> fin_cases v
    all_goals first
      | exact EqvGen.refl _
      | exact EqvGen.rel _ _ ⟨{1, 2}, by simp [fig1RowSlices], Or.inl rfl, Or.inr rfl⟩
      | exact EqvGen.rel _ _ ⟨{1, 2}, by simp [fig1RowSlices], Or.inr rfl, Or.inl rfl⟩
      | exact EqvGen.rel _ _ ⟨{3, 5}, by simp [fig1RowSlices], Or.inl rfl, Or.inr rfl⟩
      | exact EqvGen.rel _ _ ⟨{3, 5}, by simp [fig1RowSlices], Or.inr rfl, Or.inl rfl⟩
      | exact EqvGen.rel _ _ ⟨{4, 6}, by simp [fig1RowSlices], Or.inl rfl, Or.inr rfl⟩
      | exact EqvGen.rel _ _ ⟨{4, 6}, by simp [fig1RowSlices], Or.inr rfl, Or.inl rfl⟩
      | exact absurd heq (by decide)
  colSlices_overlap u v heq := by
    fin_cases u <;> fin_cases v
    all_goals first
      | exact EqvGen.refl _
      | exact EqvGen.rel _ _ ⟨{3, 4}, by simp [fig1ColSlices], Or.inl rfl, Or.inr rfl⟩
      | exact EqvGen.rel _ _ ⟨{3, 4}, by simp [fig1ColSlices], Or.inr rfl, Or.inl rfl⟩
      | exact EqvGen.rel _ _ ⟨{5, 6}, by simp [fig1ColSlices], Or.inl rfl, Or.inr rfl⟩
      | exact EqvGen.rel _ _ ⟨{5, 6}, by simp [fig1ColSlices], Or.inr rfl, Or.inl rfl⟩
      | exact absurd heq (by decide)

/-- Decomposition of the 9-vertex bipartite matrix graph `fig1Graph` under both `vrsp` and `vrspIn`
along `[X'_1, Y'_1, Y'_2]` and `[Y''_1, Y''_2]`. -/
noncomputable def fig1_decomp :
    Iso fig1Graph (vrsp (fig1Graph.contractSeq [{1, 2}, {3, 5}, {4, 6}])
        (fig1Graph.contractSeq [{3, 4}, {5, 6}])) ×
    Iso fig1Graph (vrspIn (fig1Graph.contractSeq [{1, 2}, {3, 5}, {4, 6}])
        (fig1Graph.contractSeq [{3, 4}, {5, 6}])) := by
  have hno_iso : ∀ v : Fin 9, ¬ (v ∈ fig1Graph.sources ∧ v ∈ fig1Graph.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (fig1Graph.mem_sinks_iff 0).mp hsn 3 0 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 1).mp hs 0 1 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 2).mp hs 0 2 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 3).mp hs 0 0 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 4).mp hs 1 3 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 5).mp hs 1 3 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 6).mp hs 1 3 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 7).mp hs 3 4 (by simp [fig1Graph, fig1Arcs])
    · exact (fig1Graph.mem_sources_iff 8).mp hs 0 8 (by simp [fig1Graph, fig1Arcs])
  have hsrc_uniq : ∀ v ∈ fig1Graph.sources, v = 0 := by
    intro v hv; fin_cases v
    · rfl
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 1).mp hv 0 1)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 2).mp hv 0 2)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 3).mp hv 0 0)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 4).mp hv 1 3)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 5).mp hv 1 3)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 6).mp hv 1 3)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 7).mp hv 3 4)
    · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sources_iff 8).mp hv 0 8)
  have hsrc_unif : ∀ v ∈ fig1Graph.sources,
      (∀ u, fig1Matrix.row u = fig1Matrix.row v → u ∈ fig1Graph.sources) ∧
      (∀ u, fig1Matrix.col u = fig1Matrix.col v → u ∈ fig1Graph.sources) := by
    intro v hv
    have hv0 := hsrc_uniq v hv
    subst hv0
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · change fig1Row u = fig1Row 0 at hu
      have hu0 : u = 0 := by fin_cases u <;> simp [fig1Row] at hu; rfl
      subst hu0; exact hv
    · change fig1Col u = fig1Col 0 at hu
      have hu0 : u = 0 := by fin_cases u <;> simp [fig1Col] at hu; rfl
      subst hu0; exact hv
  have hsnk_unif : ∀ v ∈ fig1Graph.sinks,
      (∀ u, fig1Matrix.row u = fig1Matrix.row v → u ∈ fig1Graph.sinks) ∧
      (∀ u, fig1Matrix.col u = fig1Matrix.col v → u ∈ fig1Graph.sinks) := by
    intro v hv
    have hv78 : v = 7 ∨ v = 8 := by
      fin_cases v
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 0).mp hv 3 0)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 1).mp hv 3 3)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 2).mp hv 3 3)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 3).mp hv 7 4)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 4).mp hv 7 5)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 5).mp hv 8 6)
      · exact absurd (by simp [fig1Graph, fig1Arcs]) ((fig1Graph.mem_sinks_iff 6).mp hv 8 7)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hv78 with rfl | rfl <;> refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · change fig1Row u = fig1Row 7 at hu
      have hu7 : u = 7 := by fin_cases u <;> simp [fig1Row] at hu; rfl
      subst hu7; exact hv
    · change fig1Col u = fig1Col 7 at hu
      have hu7 : u = 7 := by fin_cases u <;> simp [fig1Col] at hu; rfl
      subst hu7; exact hv
    · change fig1Row u = fig1Row 8 at hu
      have hu8 : u = 8 := by fin_cases u <;> simp [fig1Row] at hu; rfl
      subst hu8; exact hv
    · change fig1Col u = fig1Col 8 at hu
      have hu8 : u = 8 := by fin_cases u <;> simp [fig1Col] at hu; rfl
      subst hu8; exact hv
  have hphant_in : ∀ p ∉ Set.range fig1Matrix.coordPair,
      ∃ q, (cartesianProd (coordQuotient fig1Graph fig1Matrix.row)
        (coordQuotient fig1Graph fig1Matrix.col)).HasEdge q p := by
    rintro ⟨⟨i, u, rfl⟩, ⟨j, w, rfl⟩⟩ hpZ
    by_cases hu : u = 0
    · subst hu
      have hw0 : w ≠ 0 := fun hw ↦ hpZ ⟨0, by subst hw; rfl⟩
      have hw_ns : w ∉ fig1Graph.sources := fun hs ↦ hw0 (hsrc_uniq w hs)
      obtain ⟨x, l, hxw⟩ := (fig1Graph.notMem_sources_iff w).mp hw_ns
      have hc := (fig1Matrix.no_same_row_col x w l hxw).2
      exact ⟨(⟨fig1Matrix.row 0, 0, rfl⟩, ⟨fig1Matrix.col x, x, rfl⟩), l,
        Or.inr ⟨rfl, fun h ↦ hc (congrArg Subtype.val h), x, w, rfl, rfl, hxw⟩⟩
    · have hu_ns : u ∉ fig1Graph.sources := fun hs ↦ hu (hsrc_uniq u hs)
      obtain ⟨x, l, hxu⟩ := (fig1Graph.notMem_sources_iff u).mp hu_ns
      have hr := (fig1Matrix.no_same_row_col x u l hxu).1
      exact ⟨(⟨fig1Matrix.row x, x, rfl⟩, ⟨fig1Matrix.col w, w, rfl⟩), l,
        Or.inl ⟨⟨fun h ↦ hr (congrArg Subtype.val h), x, u, rfl, rfl, hxu⟩, rfl⟩⟩
  exact ⟨theorem_5_vrsp_of_no_isolated fig1Matrix hno_iso hsrc_unif hsnk_unif,
    theorem_5_vrspIn fig1Matrix hsrc_unif hphant_in⟩

end Figure1Example

end Papers.arxiv_2105_10828
