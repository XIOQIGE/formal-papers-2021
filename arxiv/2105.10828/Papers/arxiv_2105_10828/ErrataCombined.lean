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

public import Papers.arxiv_2105_10828.CombinedDecomp

/-!
# Counterexamples for Combined Matrix Decompositions (Same-Row Bipartite and Phantom Walk)

This module formalizes two compiling Lean 4 counterexamples on genuine `LabelledDigraph`,
`AlignedCartesianBlock`, `BipartiteGridSubgraph`, and `CombinedMatrixGraph` carriers for
Section 5 (Claim 2, and Theorem 5) of `arXiv:2105.10828`:
- `thm7_same_row_bip_counterexample`: on a 9-vertex acyclic weakly connected graph free of
  isolated vertices, banning same-row/column bipartite arcs only inside `V(G_{M_x})` (line 2568)
  still allows a same-row bipartite arc `(0,0) →₀ (0,1)`, while satisfying maximal/isolated
  `AlignedCartesianBlock`, disjoint bipartite arcs, and bipartite source/sink uniformity; yet
  Claim 2 and Theorem 5 fail under `induce Z`, `vrspIn`, and `vrsp`;
- `thm7_phantom_walk_counterexample`: on an 8-vertex acyclic weakly connected `CombinedMatrixGraph`
  with two isolated maximal Cartesian blocks `{0,1} × {0,3}` and `{2,3} × {1,2}`, a single
  bipartite arc `(2,1) →₄ (1,3)`, no isolated vertices, and bipartite source/sink uniformity,
  the phantom subgraph contains a directed boundary walk `(0,1) →₂ (0,2) →₁ (1,2)` from an
  in-Box source to an out-Box sink, so all 4 phantoms survive both `vrsp` and `vrspIn` (`12 ≤`
  vertices vs `8`).

## Main declarations

- `errCombSameRowG`, `errCombSameRowBlock`, `errCombSameRowBip`,
  `thm7_same_row_bip_counterexample`
- `errPhWalkG`, `errPhWalkMatrix`, `thm7_phantom_walk_counterexample`

## Source correspondence

- `threenewgraphdecomposition.tex` (lines 2561–2572, 2916–2996).

## Formalization Notes

Corresponding entries are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Helpers

private lemma isAcyclic_of_rank_lt_comb {V L : Type*} (G : LabelledDigraph V L)
    (rank : V → ℕ) (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

private lemma iso_arc_label_ncard_eq_comb {V₁ V₂ L : Type*} [Finite V₁] [Finite V₂]
    {G : LabelledDigraph V₁ L} {H : LabelledDigraph V₂ L} (φ : Iso G H) (l₀ : L) :
    {e : G.arcSet | e.1.2.2 = l₀}.ncard = {e : H.arcSet | e.1.2.2 = l₀}.ncard := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  let sG : Set G.arcSet := {e | e.1.2.2 = l₀}
  let sH : Set H.arcSet := {e | e.1.2.2 = l₀}
  have himg : φ.arcEquiv '' sG = sH := by
    ext ⟨⟨a, b, l⟩, hab⟩
    constructor
    · rintro ⟨⟨⟨u, v, l'⟩, huv⟩, hl', heq⟩
      exact (congrArg (fun x ↦ x.1.2.2) heq : l' = l) ▸ hl'
    · intro hl
      refine ⟨⟨(φ.toEquiv.symm a, φ.toEquiv.symm b, l),
        (φ.symm.map_adj_iff a b l).mpr hab⟩, hl, Subtype.ext ?_⟩
      exact Prod.ext (φ.toEquiv.apply_symm_apply a)
        (Prod.ext (φ.toEquiv.apply_symm_apply b) rfl)
  change sG.ncard = sH.ncard
  rw [← himg, Set.ncard_image_of_injective sG φ.arcEquiv.injective]

private lemma reachable_of_adj_comb {V L : Type*} {G : LabelledDigraph V L} {u v : V}
    (hne : u ≠ v) (h : G.HasEdge u v) :
    G.toDigraph.toSimpleGraphInclusive.Reachable u v :=
  SimpleGraph.Adj.reachable ⟨hne, Or.inl h⟩

private lemma errCombSlice_const {V K : Type*} (coord : V → K) (ks : List K) :
    ∀ s ∈ ks.map (matrixRow coord), ∃ k : K, ∀ v ∈ s, coord v = k := by
  intro s hs; rw [List.mem_map] at hs; obtain ⟨k, _, rfl⟩ := hs; exact ⟨k, fun _ hv ↦ hv⟩

private lemma errCombSlice_overlap {V K : Type*} (coord : V → K) (ks : List K)
    (hcov : ∀ v, coord v ∈ ks) {u v : V} (h : coord u = coord v) :
    OverlapRel (ks.map (matrixRow coord)) u v :=
  EqvGen.rel u v
    ⟨matrixRow coord (coord u), List.mem_map.mpr ⟨coord u, hcov u, rfl⟩, rfl, h.symm⟩

end Helpers

section SameRowBipCombinedErratum

/-- Matrix coordinates of the 9-vertex counterexample `errCombSameRowG`: `{0,1}×{0,1}` bipartite
region (`0..3`), `{2,3}×{2,3}` Cartesian block (`4..7`), and source `8 = (4,4)`. -/
@[expose] def errCombSameRowCoord : Fin 9 → Fin 5 × Fin 5
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  | 4 => (2, 2) | 5 => (2, 3) | 6 => (3, 2) | 7 => (3, 3) | 8 => (4, 4)

/-- Matrix row projection for `errCombSameRowG`. -/
@[expose] def errCombSameRow (v : Fin 9) : Fin 5 := (errCombSameRowCoord v).1

/-- Matrix column projection for `errCombSameRowG`. -/
@[expose] def errCombSameCol (v : Fin 9) : Fin 5 := (errCombSameRowCoord v).2

/-- Explicit arc list for `errCombSameRowG`. -/
@[expose] def errCombSameRowArcs : List (Fin 9 × Fin 9 × Fin 5) :=
  [ (0, 1, 0),
    (8, 0, 1), (8, 1, 1), (8, 2, 1), (8, 3, 1),
    (0, 4, 2), (1, 4, 2), (2, 4, 2), (3, 4, 2),
    (4, 5, 3), (6, 7, 3),
    (4, 6, 4), (5, 7, 4) ]

/-- A 9-vertex acyclic weakly connected graph containing an isolated maximal `2×2` Cartesian block
`{2,3} × {2,3}` and a single same-row bipartite arc `(0, 1, 0)` outside the Cartesian block. -/
@[expose] def errCombSameRowG : LabelledDigraph (Fin 9) (Fin 5) where
  Adj u v l := (u, v, l) ∈ errCombSameRowArcs

private def errCombSameRowRank : Fin 9 → ℕ
  | 8 => 0 | 0 => 1 | 2 => 1 | 3 => 1 | 1 => 2 | 4 => 3 | 5 => 4 | 6 => 4 | 7 => 5

private lemma errCombSameRow_rank_all :
    errCombSameRowArcs.all
      (fun e ↦ decide (errCombSameRowRank e.1 < errCombSameRowRank e.2.1)) = true := by
  decide

private lemma errCombSameRow_l3_all :
    errCombSameRowArcs.all (fun e ↦ !(e.2.2 == 3) ||
      ((errCombSameRow e.1 == 2 || errCombSameRow e.1 == 3) &&
       (errCombSameRow e.2.1 == errCombSameRow e.1) &&
       (errCombSameCol e.1 == 2) && (errCombSameCol e.2.1 == 3))) = true := by
  decide

private lemma errCombSameRow_l4_all :
    errCombSameRowArcs.all (fun e ↦ !(e.2.2 == 4) ||
      ((errCombSameCol e.1 == 2 || errCombSameCol e.1 == 3) &&
       (errCombSameCol e.2.1 == errCombSameCol e.1) &&
       (errCombSameRow e.1 == 2) && (errCombSameRow e.2.1 == 3))) = true := by
  decide

private lemma errCombSameRow_bip_tail_all :
    errCombSameRowArcs.all (fun e ↦ !(e.2.2 == 0 || e.2.2 == 1 || e.2.2 == 2) ||
      (e.1.1 < 4 || e.1 == 8)) = true := by
  decide

private lemma errCombSameRow_sink7_row_all :
    errCombSameRowArcs.all
      (fun e ↦ !(errCombSameRow e.1 == 3) || (errCombSameRow e.2.1 == 3)) = true := by
  decide

private lemma errCombSameRow_sink7_col_all :
    errCombSameRowArcs.all
      (fun e ↦ !(errCombSameCol e.1 == 3) || (errCombSameCol e.2.1 == 3)) = true := by
  decide

private lemma errCombSameRow_l3_char {u v : Fin 9} :
    errCombSameRowG.Adj u v 3 ↔
      errCombSameRow u ∈ ({2, 3} : Set (Fin 5)) ∧ errCombSameRow v = errCombSameRow u ∧
      errCombSameCol u = 2 ∧ errCombSameCol v = 3 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errCombSameRow_l3_all (u, v, 3) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hr, hrv⟩, hcu⟩, hcv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr, hrv, hcu, hcv⟩
  · rintro ⟨hu, hrv, hcu, hcv⟩
    have hu_case : u = 4 ∨ u = 6 := by
      fin_cases u <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hu hcu ⊢
    rcases hu_case with rfl | rfl
    · have hv5 : v = 5 := by
        fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hrv hcv ⊢
      subst hv5; simp [errCombSameRowG, errCombSameRowArcs]
    · have hv7 : v = 7 := by
        fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hrv hcv ⊢
      subst hv7; simp [errCombSameRowG, errCombSameRowArcs]

private lemma errCombSameRow_l4_char {u v : Fin 9} :
    errCombSameRowG.Adj u v 4 ↔
      errCombSameCol u ∈ ({2, 3} : Set (Fin 5)) ∧ errCombSameCol v = errCombSameCol u ∧
      errCombSameRow u = 2 ∧ errCombSameRow v = 3 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errCombSameRow_l4_all (u, v, 4) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hc, hcv⟩, hru⟩, hrv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc, hcv, hru, hrv⟩
  · rintro ⟨hu, hcv, hru, hrv⟩
    have hu_case : u = 4 ∨ u = 5 := by
      fin_cases u <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hu hru ⊢
    rcases hu_case with rfl | rfl
    · have hv6 : v = 6 := by
        fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hcv hrv ⊢
      subst hv6; simp [errCombSameRowG, errCombSameRowArcs]
    · have hv7 : v = 7 := by
        fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hcv hrv ⊢
      subst hv7; simp [errCombSameRowG, errCombSameRowArcs]

/-- Maximal isolated `AlignedCartesianBlock` `{2,3} × {2,3}` (`verts = {4, 5, 6, 7}`) inside
`errCombSameRowG`. -/
def errCombSameRowBlock :
    AlignedCartesianBlock errCombSameRowG errCombSameRow errCombSameCol where
  rowIndices := {2, 3}
  colIndices := {2, 3}
  rowIndices_nonempty := ⟨2, Or.inl rfl⟩
  colIndices_nonempty := ⟨2, Or.inl rfl⟩
  realizes i hi j hj := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
    · exact ⟨7, rfl, rfl⟩
  rowLabels := {3}
  colLabels := {4}
  labels_disjoint := by simp
  label_mem_iff u v l := by
    refine ⟨fun hl huv ↦ ?_, fun hl huv ↦ ?_⟩
    · subst hl
      obtain ⟨hu, hrv, hcu, hcv⟩ := errCombSameRow_l3_char.mp huv
      exact ⟨hu, by simp [hcu], by simp [hcv], hrv.symm⟩
    · subst hl
      obtain ⟨hu, hcv, hru, hrv⟩ := errCombSameRow_l4_char.mp huv
      exact ⟨by simp [hru], by simp [hrv], hu, hcv.symm⟩
  row_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hc₁ hc₂ := by
    cases hl
    rw [errCombSameRow_l3_char, errCombSameRow_l3_char]
    rw [hv₁, hv₂, hc₁, hc₂]
    simp only [hu₁, hu₂, true_and]
  col_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hr₁ hr₂ := by
    cases hl
    rw [errCombSameRow_l4_char, errCombSameRow_l4_char]
    rw [hv₁, hv₂, hr₁, hr₂]
    simp only [hu₁, hu₂, true_and]

lemma errCombSameRowBlock_maximal : errCombSameRowBlock.IsMaximal := by
  intro M' hV hA
  have h4 : (4 : Fin 9) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inl rfl⟩
  have h5 : (5 : Fin 9) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inr rfl⟩
  have h6 : (6 : Fin 9) ∈ M'.verts := hV ⟨Or.inr rfl, Or.inl rfl⟩
  have hrows : M'.rowIndices = {2, 3} := by
    refine subset_antisymm ?_ fun i hi ↦ ?_
    · intro i hi
      obtain ⟨w, hwr, hwc⟩ := M'.realizes i hi 2 h4.2
      fin_cases w <;> simp_all [errCombSameRow, errCombSameCol, errCombSameRowCoord]
    · rcases hi with rfl | rfl
      · exact h4.1
      · exact h6.1
  have hcols : M'.colIndices = {2, 3} := by
    refine subset_antisymm ?_ fun j hj ↦ ?_
    · intro j hj
      obtain ⟨w, hwr, hwc⟩ := M'.realizes 2 h4.1 j hj
      fin_cases w <;> simp_all [errCombSameRow, errCombSameCol, errCombSameRowCoord]
    · rcases hj with rfl | rfl
      · exact h4.2
      · exact h5.2
  have hverts : M'.verts = errCombSameRowBlock.verts := by
    ext v
    change (errCombSameRow v ∈ M'.rowIndices ∧ errCombSameCol v ∈ M'.colIndices) ↔
      (errCombSameRow v ∈ errCombSameRowBlock.rowIndices ∧
       errCombSameCol v ∈ errCombSameRowBlock.colIndices)
    rw [hrows, hcols]; rfl
  refine ⟨hverts, subset_antisymm ?_ hA⟩
  rintro ⟨u, v, l⟩ ⟨huv, hl⟩
  refine ⟨huv, ?_⟩
  by_contra hnl
  have hl012 : l = 0 ∨ l = 1 ∨ l = 2 := by
    fin_cases l <;> simp [errCombSameRowBlock] at hnl ⊢
  have hu_verts : u ∈ errCombSameRowBlock.verts := by
    rw [← hverts]
    rcases hl with hr | hc
    · have hm := (M'.label_mem_iff u v l).1 hr huv
      exact ⟨hm.1, hm.2.1⟩
    · have hm := (M'.label_mem_iff u v l).2 hc huv
      exact ⟨hm.1, hm.2.2.1⟩
  have hmem := List.all_eq_true.mp errCombSameRow_bip_tail_all (u, v, l) huv
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hmem
  rcases hmem with hnot | hu_out
  · rcases hl012 with rfl | rfl | rfl <;> simp at hnot
  · have hu_row : errCombSameRow u ∈ ({2, 3} : Set (Fin 5)) := hu_verts.1
    rcases hu_out with hlt | rfl
    · fin_cases u <;> simp [errCombSameRow, errCombSameRowCoord] at hu_row hlt
    · simp [errCombSameRow, errCombSameRowCoord] at hu_row

lemma errCombSameRowBlock_isolated : errCombSameRowBlock.IsIsolated := by
  intro v hv
  change errCombSameRow v ∈ ({2, 3} : Set (Fin 5)) ∨
    errCombSameCol v ∈ ({2, 3} : Set (Fin 5)) at hv
  change errCombSameRow v ∈ ({2, 3} : Set (Fin 5)) ∧
    errCombSameCol v ∈ ({2, 3} : Set (Fin 5))
  fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord] at hv ⊢

private lemma errCombSameRow_singleton_isGrid (v : Fin 9) :
    IsGrid errCombSameRow errCombSameCol {v} := by
  refine ⟨{errCombSameRow v}, {errCombSameCol v}, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun _ hi _ hj ↦ ⟨v, hi.symm, hj.symm⟩, ?_⟩
  ext w; fin_cases w <;> fin_cases v <;>
    simp [errCombSameRow, errCombSameCol, errCombSameRowCoord]

/-- The three `BipartiteGridSubgraph` parts covering labels `0, 1, 2` of `errCombSameRowG`. -/
def errCombSameRowBip (s : Fin 3) :
    BipartiteGridSubgraph errCombSameRowG errCombSameRow errCombSameCol where
  label := match s with | 0 => 0 | 1 => 1 | 2 => 2
  tailSet := match s with | 0 => {0} | 1 => {8} | 2 => {0, 1, 2, 3}
  headSet := match s with | 0 => {1} | 1 => {0, 1, 2, 3} | 2 => {4}
  tail_isGrid := by
    fin_cases s
    · exact errCombSameRow_singleton_isGrid 0
    · exact errCombSameRow_singleton_isGrid 8
    · refine ⟨{0, 1}, {0, 1}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord]
  head_isGrid := by
    fin_cases s
    · exact errCombSameRow_singleton_isGrid 1
    · refine ⟨{0, 1}, {0, 1}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errCombSameRow, errCombSameCol, errCombSameRowCoord]
    · exact errCombSameRow_singleton_isGrid 4
  disjoint := by
    rw [Set.disjoint_left]; fin_cases s <;> intro v hv1 hv2 <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2 <;>
      rcases hv1 with rfl | rfl | rfl | rfl <;> rcases hv2 with hv2 | hv2 | hv2 | hv2 <;>
      simp_all
  adj_mem u v huv := by
    fin_cases s <;>
      simp only [errCombSameRowG, errCombSameRowArcs, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at huv <;>
      rcases huv with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | (cases h.2.2; done) | exact ⟨by simp [h.1], by simp [h.2.1]⟩
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [errCombSameRowG, errCombSameRowArcs]

/-- Banning same-row/column bipartite arcs only inside Cartesian blocks `V(G_{M_x})` (line 2568)
leaves `errCombSameRowG` satisfying acyclicity, weak connectivity, no isolated vertices,
maximal and isolated `errCombSameRowBlock`, intra-block non-same-row/col bipartite arcs, and
bipartite source/sink uniformity, while `(1,0) →₀ (1,1)` appears spuriously in `induce Z`,
`vrspIn`, and `vrsp` (`≥ 2` vs `1` `0`-arc). -/
theorem thm7_same_row_bip_counterexample :
    errCombSameRowG.IsAcyclic ∧
    errCombSameRowG.IsWeaklyConnected ∧
    (∀ v : Fin 9, ¬ (v ∈ errCombSameRowG.sources ∧ v ∈ errCombSameRowG.sinks)) ∧
    errCombSameRowBlock.IsMaximal ∧
    errCombSameRowBlock.IsIsolated ∧
    (∀ s : Fin 3, ∀ u v, errCombSameRowG.Adj u v (errCombSameRowBip s).label →
      ¬ (u ∈ errCombSameRowBlock.verts ∧ v ∈ errCombSameRowBlock.verts ∧
         (errCombSameRow u = errCombSameRow v ∨ errCombSameCol u = errCombSameCol v))) ∧
    (∀ v ∈ errCombSameRowG.sources, ∀ s : Fin 3, ∀ x y : Fin 9,
      errCombSameRowG.Adj x y (errCombSameRowBip s).label →
      errCombSameRow y ≠ errCombSameRow v ∧ errCombSameCol y ≠ errCombSameCol v) ∧
    (∀ v ∈ errCombSameRowG.sinks, ∀ s : Fin 3, ∀ x y : Fin 9,
      errCombSameRowG.Adj x y (errCombSameRowBip s).label →
      errCombSameRow x ≠ errCombSameRow v ∧ errCombSameCol x ≠ errCombSameCol v) ∧
    IsEmpty (Iso errCombSameRowG ((intermProd
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixRow errCombSameRow)))
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errCombSameCol)))).induce
        (Set.range fun v : Fin 9 ↦
          (Quotient.mk (overlapSetoid ([0, 1, 2, 3, 4].map (matrixRow errCombSameRow))) v,
           Quotient.mk (overlapSetoid ([0, 1, 2, 3, 4].map (matrixCol errCombSameCol))) v)))) ∧
    IsEmpty (Iso errCombSameRowG (vrspIn
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixRow errCombSameRow)))
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errCombSameCol))))) ∧
    IsEmpty (Iso errCombSameRowG (vrsp
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixRow errCombSameRow)))
      (errCombSameRowG.contractSeq ([0, 1, 2, 3, 4].map (matrixCol errCombSameCol))))) := by
  have hacyc : errCombSameRowG.IsAcyclic := isAcyclic_of_rank_lt_comb errCombSameRowG
    errCombSameRowRank fun u v l huv ↦ by
      have hm := List.all_eq_true.mp errCombSameRow_rank_all (u, v, l) huv
      simpa using hm
  have hconn : errCombSameRowG.IsWeaklyConnected := by
    have h8 : ∀ v : Fin 9,
        errCombSameRowG.toDigraph.toSimpleGraphInclusive.Reachable 8 v := by
      have h80 : errCombSameRowG.toDigraph.toSimpleGraphInclusive.Reachable 8 0 :=
        reachable_of_adj_comb (by decide) ⟨1, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      have h04 : errCombSameRowG.toDigraph.toSimpleGraphInclusive.Reachable 0 4 :=
        reachable_of_adj_comb (by decide) ⟨2, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      have h45 : errCombSameRowG.toDigraph.toSimpleGraphInclusive.Reachable 4 5 :=
        reachable_of_adj_comb (by decide) ⟨3, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      intro v; fin_cases v
      · exact h80
      · exact reachable_of_adj_comb (by decide) ⟨1, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      · exact reachable_of_adj_comb (by decide) ⟨1, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      · exact reachable_of_adj_comb (by decide) ⟨1, by simp [errCombSameRowG, errCombSameRowArcs]⟩
      · exact h80.trans h04
      · exact (h80.trans h04).trans h45
      · exact (h80.trans h04).trans (reachable_of_adj_comb (by decide)
          ⟨4, by simp [errCombSameRowG, errCombSameRowArcs]⟩)
      · exact ((h80.trans h04).trans h45).trans (reachable_of_adj_comb (by decide)
          ⟨4, by simp [errCombSameRowG, errCombSameRowArcs]⟩)
      · exact SimpleGraph.Reachable.refl _
    exact ⟨fun u v ↦ (h8 u).symm.trans (h8 v)⟩
  have hno_iso : ∀ v : Fin 9, ¬ (v ∈ errCombSameRowG.sources ∧ v ∈ errCombSameRowG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 8 1
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 8 1
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 8 1
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 8 1
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 0 2
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 4 3
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 4 4
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sources_iff _).mp hs 5 4
        (by simp [errCombSameRowG, errCombSameRowArcs])
    · exact (errCombSameRowG.mem_sinks_iff _).mp hsn 0 1
        (by simp [errCombSameRowG, errCombSameRowArcs])
  have hno_intra : ∀ s : Fin 3, ∀ u v, errCombSameRowG.Adj u v (errCombSameRowBip s).label →
      ¬ (u ∈ errCombSameRowBlock.verts ∧ v ∈ errCombSameRowBlock.verts ∧
         (errCombSameRow u = errCombSameRow v ∨ errCombSameCol u = errCombSameCol v)) := by
    rintro s u v huv ⟨hu, -⟩
    have hm := List.all_eq_true.mp errCombSameRow_bip_tail_all
      (u, v, (errCombSameRowBip s).label) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hm
    rcases hm with hnot | hlt
    · exfalso; fin_cases s <;> simp [errCombSameRowBip] at hnot
    · have hur : errCombSameRow u ∈ ({2, 3} : Set (Fin 5)) := hu.1
      rcases hlt with hlt | rfl
      · fin_cases u <;> simp [errCombSameRow, errCombSameRowCoord] at hur hlt
      · simp [errCombSameRow, errCombSameRowCoord] at hur
  have hsrc_uniq : ∀ v ∈ errCombSameRowG.sources, v = 8 := fun v hv ↦ by
    fin_cases v
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 0).mp hv 8 1)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 1).mp hv 8 1)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 2).mp hv 8 1)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 3).mp hv 8 1)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 4).mp hv 0 2)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 5).mp hv 4 3)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 6).mp hv 4 4)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sources_iff 7).mp hv 5 4)
    · rfl
  have hsnk_uniq : ∀ v ∈ errCombSameRowG.sinks, v = 7 := fun v hv ↦ by
    fin_cases v
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 0).mp hv 4 2)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 1).mp hv 4 2)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 2).mp hv 4 2)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 3).mp hv 4 2)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 4).mp hv 5 3)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 5).mp hv 7 4)
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 6).mp hv 7 3)
    · rfl
    · exact absurd (by simp [errCombSameRowG, errCombSameRowArcs])
        ((errCombSameRowG.mem_sinks_iff 8).mp hv 0 1)
  have hbip_src : ∀ v ∈ errCombSameRowG.sources, ∀ s : Fin 3, ∀ x y : Fin 9,
      errCombSameRowG.Adj x y (errCombSameRowBip s).label →
      errCombSameRow y ≠ errCombSameRow v ∧ errCombSameCol y ≠ errCombSameCol v := by
    intro v hv s x y hxy
    obtain rfl := hsrc_uniq v hv
    have hy := (errCombSameRowBip s).adj_mem x y hxy |>.2
    fin_cases s <;> simp only [errCombSameRowBip, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    · rw [hy]; decide
    · rcases hy with rfl | rfl | rfl | rfl <;> decide
    · rw [hy]; decide
  have hbip_snk : ∀ v ∈ errCombSameRowG.sinks, ∀ s : Fin 3, ∀ x y : Fin 9,
      errCombSameRowG.Adj x y (errCombSameRowBip s).label →
      errCombSameRow x ≠ errCombSameRow v ∧ errCombSameCol x ≠ errCombSameCol v := by
    intro v hv s x y hxy
    obtain rfl := hsnk_uniq v hv
    have hx := (errCombSameRowBip s).adj_mem x y hxy |>.1
    fin_cases s <;> simp only [errCombSameRowBip, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    · rw [hx]; decide
    · rw [hx]; decide
    · rcases hx with rfl | rfl | rfl | rfl <;> decide
  let rowSlices := ([0, 1, 2, 3, 4] : List (Fin 5)).map (matrixRow errCombSameRow)
  let colSlices := ([0, 1, 2, 3, 4] : List (Fin 5)).map (matrixCol errCombSameCol)
  let H := coordQuotient errCombSameRowG errCombSameRow
  let K := coordQuotient errCombSameRowG errCombSameCol
  let hrowIso : Iso (errCombSameRowG.contractSeq rowSlices) H :=
    contractSeqIsoCoordQuotient errCombSameRowG rowSlices errCombSameRow
      (overlapRel_iff_coord_eq errCombSameRow
        (errCombSlice_const errCombSameRow [0, 1, 2, 3, 4])
        fun _ _ h ↦ errCombSlice_overlap errCombSameRow [0, 1, 2, 3, 4]
          (fun v ↦ by fin_cases v <;> simp [errCombSameRow, errCombSameRowCoord]) h)
  let hcolIso : Iso (errCombSameRowG.contractSeq colSlices) K :=
    contractSeqIsoCoordQuotient errCombSameRowG colSlices errCombSameCol
      (overlapRel_iff_coord_eq errCombSameCol
        (errCombSlice_const errCombSameCol [0, 1, 2, 3, 4])
        fun _ _ h ↦ errCombSlice_overlap errCombSameCol [0, 1, 2, 3, 4]
          (fun v ↦ by fin_cases v <;> simp [errCombSameCol, errCombSameRowCoord]) h)
  let pair : Fin 9 → Set.range errCombSameRow × Set.range errCombSameCol := fun v ↦
    (⟨errCombSameRow v, v, rfl⟩, ⟨errCombSameCol v, v, rfl⟩)
  let Z : Set (Set.range errCombSameRow × Set.range errCombSameCol) := Set.range pair
  have h0nH : 0 ∉ H.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    simp only [errCombSameRowG, errCombSameRowArcs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at hxy
    rcases hxy with ⟨rfl, rfl, _⟩ | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hne (Subtype.ext (hx.symm.trans ((by decide :
        errCombSameRow 0 = errCombSameRow 1).trans hy)))
    all_goals cases h.2.2
  have h01_K : K.Adj (pair 0).2 (pair 1).2 0 :=
    ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 1, rfl, rfl,
      by simp [errCombSameRowG, errCombSameRowArcs]⟩
  have hadj0_01 : (intermProd H K).Adj (pair 0) (pair 1) 0 := Or.inr (Or.inl ⟨rfl, h01_K, h0nH⟩)
  have hadj0_23 : (intermProd H K).Adj (pair 2) (pair 3) 0 := Or.inr (Or.inl ⟨rfl, h01_K, h0nH⟩)
  have h3nH : 3 ∉ H.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    have hm := (errCombSameRow_l3_char.mp hxy).2.1
    exact hne (Subtype.ext (hx.symm.trans (hm.symm.trans hy)))
  have h4nK : 4 ∉ K.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    have hm := (errCombSameRow_l4_char.mp hxy).2.1
    exact hne (Subtype.ext (hx.symm.trans (hm.symm.trans hy)))
  have hZ_vrsp : Z ⊆ vrspSet H K := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
    · fin_cases v
      · exact ⟨pair 8, ⟨8, rfl⟩, 1, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 0, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 0, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 8, ⟨8, rfl⟩, 1, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 1, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 1, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 8, ⟨8, rfl⟩, 1, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 2, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 2, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 8, ⟨8, rfl⟩, 1, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 3, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 3, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 0, ⟨0, rfl⟩, 2, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 4, ⟨4, rfl⟩, 3, Or.inr (Or.inl ⟨rfl,
          ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 4, 5, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h3nH⟩)⟩
      · exact ⟨pair 4, ⟨4, rfl⟩, 4, Or.inl
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 4, 6, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h4nK, rfl⟩⟩
      · exact ⟨pair 5, ⟨5, rfl⟩, 4, Or.inl
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 5, 7, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h4nK, rfl⟩⟩
      · exfalso; obtain ⟨q, hbox⟩ := hbox; rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, hne, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, hne, x, y, -, hy, hxy⟩⟩
        · have hy8 : y = 8 := by
            fin_cases y <;> simp [pair, errCombSameRow, errCombSameRowCoord] at hy ⊢
          subst hy8; simp [errCombSameRowG, errCombSameRowArcs] at hxy
        · have hy8 : y = 8 := by
            fin_cases y <;> simp [pair, errCombSameCol, errCombSameRowCoord] at hy ⊢
          subst hy8; simp [errCombSameRowG, errCombSameRowArcs] at hxy
    · fin_cases v
      · exact ⟨pair 4, ⟨4, rfl⟩, 2, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 4, ⟨4, rfl⟩, 2, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 1, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 1, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 4, ⟨4, rfl⟩, 2, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 2, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 2, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 4, ⟨4, rfl⟩, 2, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 3, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 3, 4, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
      · exact ⟨pair 5, ⟨5, rfl⟩, 3, Or.inr (Or.inl ⟨rfl,
          ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 4, 5, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h3nH⟩)⟩
      · exact ⟨pair 7, ⟨7, rfl⟩, 4, Or.inl
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 5, 7, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h4nK, rfl⟩⟩
      · exact ⟨pair 7, ⟨7, rfl⟩, 3, Or.inr (Or.inl ⟨rfl,
          ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 6, 7, rfl, rfl,
            by simp [errCombSameRowG, errCombSameRowArcs]⟩, h3nH⟩)⟩
      · exfalso; obtain ⟨q, hbox⟩ := hbox; rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, hne, x, y, hx, hy, hxy⟩, _⟩ | ⟨_, ⟨l, hne, x, y, hx, hy, hxy⟩⟩
        · have hm := List.all_eq_true.mp errCombSameRow_sink7_row_all (x, y, l) hxy
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
            beq_iff_eq] at hm
          rcases hm with hnot | hy3
          · exact hnot hx
          · exact hne (Subtype.ext (hy3.symm.trans hy))
        · have hm := List.all_eq_true.mp errCombSameRow_sink7_col_all (x, y, l) hxy
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
            beq_iff_eq] at hm
          rcases hm with hnot | hy3
          · exact hnot hx
          · exact hne (Subtype.ext (hy3.symm.trans hy))
      · exact ⟨pair 0, ⟨0, rfl⟩, 1, Or.inr (Or.inr
          ⟨⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 0, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩,
           ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 8, 0, rfl, rfl,
              by simp [errCombSameRowG, errCombSameRowArcs]⟩⟩)⟩
  have hG_cnt0 : {e : errCombSameRowG.arcSet | e.1.2.2 = 0}.ncard ≤ 1 := by
    let e0 : errCombSameRowG.arcSet := ⟨(0, 1, 0), by simp [errCombSameRowG, errCombSameRowArcs]⟩
    have hsub : {e : errCombSameRowG.arcSet | e.1.2.2 = 0} ⊆ {e0} := by
      rintro ⟨⟨u, v, l⟩, huv⟩ hl
      change l = 0 at hl
      subst hl
      simp only [errCombSameRowG, errCombSameRowArcs, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at huv
      rcases huv with ⟨hu, hv, _⟩ | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Subtype.ext (Prod.ext hu (Prod.ext hv rfl))
      all_goals cases h.2.2
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  have htwo : ∀ (S : Set (Set.range errCombSameRow × Set.range errCombSameCol)),
      Z ⊆ S → 2 ≤ {e : ((intermProd H K).induce S).arcSet | e.1.2.2 = 0}.ncard := by
    intro S hZS
    let f1 : ((intermProd H K).induce S).arcSet :=
      ⟨(⟨pair 0, hZS ⟨0, rfl⟩⟩, ⟨pair 1, hZS ⟨1, rfl⟩⟩, 0), hadj0_01⟩
    let f2 : ((intermProd H K).induce S).arcSet :=
      ⟨(⟨pair 2, hZS ⟨2, rfl⟩⟩, ⟨pair 3, hZS ⟨3, rfl⟩⟩, 0), hadj0_23⟩
    have h12 : f1 ≠ f2 := fun h ↦ by
      have h' := congrArg (fun x ↦ x.1.1.1.1.1) h
      simp [f1, f2, pair, errCombSameRow, errCombSameRowCoord] at h'
    have hsub : ({f1, f2} : Set ((intermProd H K).induce S).arcSet) ⊆
        {e | e.1.2.2 = 0} := by
      rintro e (rfl | rfl) <;> rfl
    have : Finite S := Subtype.finite
    have hc2 : ({f1, f2} : Set ((intermProd H K).induce S).arcSet).ncard = 2 :=
      Set.ncard_pair h12
    exact hc2 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨hacyc, hconn, hno_iso, errCombSameRowBlock_maximal, errCombSameRowBlock_isolated,
    hno_intra, hbip_src, hbip_snk, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · let ψ := intermProdCongr hrowIso hcolIso
    let Zs := Set.range fun v : Fin 9 ↦
      (Quotient.mk (overlapSetoid rowSlices) v, Quotient.mk (overlapSetoid colSlices) v)
    have hpair : ∀ v : Fin 9,
        ψ.toEquiv (Quotient.mk (overlapSetoid rowSlices) v,
          Quotient.mk (overlapSetoid colSlices) v) = pair v := fun v ↦ by
      simp only [ψ, intermProdCongr_apply, hrowIso, hcolIso, contractSeqIsoCoordQuotient_apply]
      rfl
    have himg : ψ.toEquiv '' Zs = Z := by
      ext p
      simp only [Set.mem_image, Zs, Z, Set.mem_range]
      constructor
      · rintro ⟨q, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (hpair v).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, hpair v⟩
    let eZ : Zs ≃ Z :=
      { toFun := fun p ↦ ⟨ψ.toEquiv p.1, himg ▸ ⟨p.1, p.2, rfl⟩⟩
        invFun := fun q ↦ ⟨ψ.toEquiv.symm q.1, by
          have hq : q.1 ∈ ψ.toEquiv '' Zs := himg.symm ▸ q.2
          obtain ⟨x, hx, hxeq⟩ := hq
          exact (ψ.toEquiv.symm_apply_eq.mpr hxeq.symm) ▸ hx⟩
        left_inv := fun p ↦ Subtype.ext (ψ.toEquiv.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (ψ.toEquiv.apply_symm_apply q.1) }
    let φZ : Iso ((intermProd (errCombSameRowG.contractSeq rowSlices)
        (errCombSameRowG.contractSeq colSlices)).induce Zs) ((intermProd H K).induce Z) :=
      { toEquiv := eZ
        map_adj_iff := fun u v l ↦ by
          simp only [LabelledDigraph.induce_adj, eZ]
          exact ψ.map_adj_iff u.1 v.1 l }
    have hcnt := iso_arc_label_ncard_eq_comb (φ.trans φZ) 0
    have h2 := htwo Z Subset.rfl
    exact absurd ((h2.trans_eq hcnt.symm).trans hG_cnt0) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_comb (φ.trans (vrspInCongr hrowIso hcolIso)) 0
    have h2 := htwo (vrspInSet H K) (hZ_vrsp.trans (vrspSet_subset_vrspInSet H K))
    exact absurd ((h2.trans_eq hcnt.symm).trans hG_cnt0) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_comb (φ.trans (vrspCongr hrowIso hcolIso)) 0
    have h2 := htwo (vrspSet H K) hZ_vrsp
    exact absurd ((h2.trans_eq hcnt.symm).trans hG_cnt0) (by decide)

end SameRowBipCombinedErratum

section PhantomWalkCombinedErratum

/-- Matrix coordinates of the 8-vertex counterexample `errPhWalkG` (`B₀ = {0,1} × {0,3}`,
`B₁ = {2,3} × {1,2}`). -/
@[expose] def errPhWalkCoord : Fin 8 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 3) | 2 => (1, 0) | 3 => (1, 3)
  | 4 => (2, 1) | 5 => (2, 2) | 6 => (3, 1) | 7 => (3, 2)

/-- Matrix row projection for the phantom-walk counterexample `errPhWalkG`. -/
@[expose] def errPhWalkRow (v : Fin 8) : Fin 4 := (errPhWalkCoord v).1

/-- Matrix column projection for the phantom-walk counterexample `errPhWalkG`. -/
@[expose] def errPhWalkCol (v : Fin 8) : Fin 4 := (errPhWalkCoord v).2

/-- Explicit arc list for `errPhWalkG`. -/
@[expose] def errPhWalkArcs : List (Fin 8 × Fin 8 × Fin 5) :=
  [ (0, 1, 0), (2, 3, 0),
    (0, 2, 1), (1, 3, 1),
    (4, 5, 2), (6, 7, 2),
    (4, 6, 3), (5, 7, 3),
    (4, 3, 4) ]

/-- An 8-vertex acyclic weakly connected combined matrix graph with two isolated maximal
Cartesian blocks `{0,1} × {0,3}` and `{2,3} × {1,2}` and a single bipartite arc `(2,1) →₄ (1,3)`.
Its phantom subgraph has a directed boundary walk `(0,1) →₂ (0,2) →₁ (1,2)`. -/
@[expose] def errPhWalkG : LabelledDigraph (Fin 8) (Fin 5) where
  Adj u v l := (u, v, l) ∈ errPhWalkArcs

private def errPhWalkRank : Fin 8 → ℕ
  | 0 => 0 | 4 => 0 | 1 => 1 | 2 => 1 | 5 => 1 | 6 => 1 | 3 => 2 | 7 => 2

private lemma errPhWalk_rank_all :
    errPhWalkArcs.all (fun e ↦ decide (errPhWalkRank e.1 < errPhWalkRank e.2.1)) = true := by
  decide

private lemma errPhWalk_l0_all :
    errPhWalkArcs.all (fun e ↦ !(e.2.2 == 0) ||
      ((errPhWalkRow e.1 == 0 || errPhWalkRow e.1 == 1) &&
       (errPhWalkRow e.2.1 == errPhWalkRow e.1) &&
       (errPhWalkCol e.1 == 0) && (errPhWalkCol e.2.1 == 3))) = true := by
  decide

private lemma errPhWalk_l1_all :
    errPhWalkArcs.all (fun e ↦ !(e.2.2 == 1) ||
      ((errPhWalkCol e.1 == 0 || errPhWalkCol e.1 == 3) &&
       (errPhWalkCol e.2.1 == errPhWalkCol e.1) &&
       (errPhWalkRow e.1 == 0) && (errPhWalkRow e.2.1 == 1))) = true := by
  decide

private lemma errPhWalk_l2_all :
    errPhWalkArcs.all (fun e ↦ !(e.2.2 == 2) ||
      ((errPhWalkRow e.1 == 2 || errPhWalkRow e.1 == 3) &&
       (errPhWalkRow e.2.1 == errPhWalkRow e.1) &&
       (errPhWalkCol e.1 == 1) && (errPhWalkCol e.2.1 == 2))) = true := by
  decide

private lemma errPhWalk_l3_all :
    errPhWalkArcs.all (fun e ↦ !(e.2.2 == 3) ||
      ((errPhWalkCol e.1 == 1 || errPhWalkCol e.1 == 2) &&
       (errPhWalkCol e.2.1 == errPhWalkCol e.1) &&
       (errPhWalkRow e.1 == 2) && (errPhWalkRow e.2.1 == 3))) = true := by
  decide

private lemma errPhWalk_src_row_all :
    errPhWalkArcs.all (fun e ↦ (errPhWalkRow e.1 == errPhWalkRow e.2.1) ||
      !(errPhWalkRow e.2.1 == 0 || errPhWalkRow e.2.1 == 2)) = true := by
  decide

private lemma errPhWalk_src_col_all :
    errPhWalkArcs.all (fun e ↦ (errPhWalkCol e.1 == errPhWalkCol e.2.1) ||
      !(errPhWalkCol e.2.1 == 0 || errPhWalkCol e.2.1 == 1)) = true := by
  decide

private lemma errPhWalk_snk_row_all :
    errPhWalkArcs.all (fun e ↦ (errPhWalkRow e.1 == errPhWalkRow e.2.1) ||
      !(errPhWalkRow e.1 == 1 || errPhWalkRow e.1 == 3)) = true := by
  decide

private lemma errPhWalk_snk_col_all :
    errPhWalkArcs.all (fun e ↦ (errPhWalkCol e.1 == errPhWalkCol e.2.1) ||
      !(errPhWalkCol e.1 == 2 || errPhWalkCol e.1 == 3)) = true := by
  decide

private lemma errPhWalk_l0_char {u v : Fin 8} :
    errPhWalkG.Adj u v 0 ↔
      errPhWalkRow u ∈ ({0, 1} : Set (Fin 4)) ∧ errPhWalkRow v = errPhWalkRow u ∧
      errPhWalkCol u = 0 ∧ errPhWalkCol v = 3 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errPhWalk_l0_all (u, v, 0) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hr, hrv⟩, hcu⟩, hcv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr, hrv, hcu, hcv⟩
  · rintro ⟨hu, hrv, hcu, hcv⟩
    have hu_case : u = 0 ∨ u = 2 := by
      fin_cases u <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hu hcu ⊢
    rcases hu_case with rfl | rfl
    · have hv1 : v = 1 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hrv hcv ⊢
      subst hv1; simp [errPhWalkG, errPhWalkArcs]
    · have hv3 : v = 3 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hrv hcv ⊢
      subst hv3; simp [errPhWalkG, errPhWalkArcs]

private lemma errPhWalk_l1_char {u v : Fin 8} :
    errPhWalkG.Adj u v 1 ↔
      errPhWalkCol u ∈ ({0, 3} : Set (Fin 4)) ∧ errPhWalkCol v = errPhWalkCol u ∧
      errPhWalkRow u = 0 ∧ errPhWalkRow v = 1 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errPhWalk_l1_all (u, v, 1) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hc, hcv⟩, hru⟩, hrv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc, hcv, hru, hrv⟩
  · rintro ⟨hu, hcv, hru, hrv⟩
    have hu_case : u = 0 ∨ u = 1 := by
      fin_cases u <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hu hru ⊢
    rcases hu_case with rfl | rfl
    · have hv2 : v = 2 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hcv hrv ⊢
      subst hv2; simp [errPhWalkG, errPhWalkArcs]
    · have hv3 : v = 3 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hcv hrv ⊢
      subst hv3; simp [errPhWalkG, errPhWalkArcs]

private lemma errPhWalk_l2_char {u v : Fin 8} :
    errPhWalkG.Adj u v 2 ↔
      errPhWalkRow u ∈ ({2, 3} : Set (Fin 4)) ∧ errPhWalkRow v = errPhWalkRow u ∧
      errPhWalkCol u = 1 ∧ errPhWalkCol v = 2 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errPhWalk_l2_all (u, v, 2) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hr, hrv⟩, hcu⟩, hcv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr, hrv, hcu, hcv⟩
  · rintro ⟨hu, hrv, hcu, hcv⟩
    have hu_case : u = 4 ∨ u = 6 := by
      fin_cases u <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hu hcu ⊢
    rcases hu_case with rfl | rfl
    · have hv5 : v = 5 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hrv hcv ⊢
      subst hv5; simp [errPhWalkG, errPhWalkArcs]
    · have hv7 : v = 7 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hrv hcv ⊢
      subst hv7; simp [errPhWalkG, errPhWalkArcs]

private lemma errPhWalk_l3_char {u v : Fin 8} :
    errPhWalkG.Adj u v 3 ↔
      errPhWalkCol u ∈ ({1, 2} : Set (Fin 4)) ∧ errPhWalkCol v = errPhWalkCol u ∧
      errPhWalkRow u = 2 ∧ errPhWalkRow v = 3 := by
  constructor
  · intro huv
    have hm := List.all_eq_true.mp errPhWalk_l3_all (u, v, 3) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with hnot | ⟨⟨⟨hc, hcv⟩, hru⟩, hrv⟩
    · simp at hnot
    · exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hc, hcv, hru, hrv⟩
  · rintro ⟨hu, hcv, hru, hrv⟩
    have hu_case : u = 4 ∨ u = 5 := by
      fin_cases u <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hu hru ⊢
    rcases hu_case with rfl | rfl
    · have hv6 : v = 6 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hcv hrv ⊢
      subst hv6; simp [errPhWalkG, errPhWalkArcs]
    · have hv7 : v = 7 := by
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hcv hrv ⊢
      subst hv7; simp [errPhWalkG, errPhWalkArcs]

/-- The two maximal isolated Cartesian blocks `{0,1} × {0,3}` and `{2,3} × {1,2}` of
`errPhWalkG`. -/
def errPhWalkBlocks (k : Fin 2) :
    AlignedCartesianBlock errPhWalkG errPhWalkRow errPhWalkCol where
  rowIndices := match k with | 0 => {0, 1} | 1 => {2, 3}
  colIndices := match k with | 0 => {0, 3} | 1 => {1, 2}
  rowIndices_nonempty := by fin_cases k <;> exact ⟨_, Or.inl rfl⟩
  colIndices_nonempty := by fin_cases k <;> exact ⟨_, Or.inl rfl⟩
  realizes i hi j hj := by
    fin_cases k <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
    · exact ⟨7, rfl, rfl⟩
  rowLabels := match k with | 0 => {0} | 1 => {2}
  colLabels := match k with | 0 => {1} | 1 => {3}
  labels_disjoint := by fin_cases k <;> simp
  label_mem_iff u v l := by
    fin_cases k
    · refine ⟨fun hl huv ↦ ?_, fun hl huv ↦ ?_⟩
      · subst hl
        obtain ⟨hu, hrv, hcu, hcv⟩ := errPhWalk_l0_char.mp huv
        exact ⟨hu, by simp [hcu], by simp [hcv], hrv.symm⟩
      · subst hl
        obtain ⟨hu, hcv, hru, hrv⟩ := errPhWalk_l1_char.mp huv
        exact ⟨by simp [hru], by simp [hrv], hu, hcv.symm⟩
    · refine ⟨fun hl huv ↦ ?_, fun hl huv ↦ ?_⟩
      · subst hl
        obtain ⟨hu, hrv, hcu, hcv⟩ := errPhWalk_l2_char.mp huv
        exact ⟨hu, by simp [hcu], by simp [hcv], hrv.symm⟩
      · subst hl
        obtain ⟨hu, hcv, hru, hrv⟩ := errPhWalk_l3_char.mp huv
        exact ⟨by simp [hru], by simp [hrv], hu, hcv.symm⟩
  row_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hc₁ hc₂ := by
    fin_cases k <;> cases hl
    · rw [errPhWalk_l0_char, errPhWalk_l0_char, hv₁, hv₂, hc₁, hc₂]
      simp only [hu₁, hu₂, true_and]
    · rw [errPhWalk_l2_char, errPhWalk_l2_char, hv₁, hv₂, hc₁, hc₂]
      simp only [hu₁, hu₂, true_and]
  col_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hr₁ hr₂ := by
    fin_cases k <;> cases hl
    · rw [errPhWalk_l1_char, errPhWalk_l1_char, hv₁, hv₂, hr₁, hr₂]
      simp only [hu₁, hu₂, true_and]
    · rw [errPhWalk_l3_char, errPhWalk_l3_char, hv₁, hv₂, hr₁, hr₂]
      simp only [hu₁, hu₂, true_and]

private lemma errPhWalkBlocks_maximal (k : Fin 2) : (errPhWalkBlocks k).IsMaximal := by
  intro M' hV hA
  fin_cases k
  · have h0 : (0 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inl rfl⟩
    have h1 : (1 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inr rfl⟩
    have h2 : (2 : Fin 8) ∈ M'.verts := hV ⟨Or.inr rfl, Or.inl rfl⟩
    have hrows : M'.rowIndices = {0, 1} := by
      refine subset_antisymm ?_ fun i hi ↦ ?_
      · intro i hi
        obtain ⟨w, hwr, hwc⟩ := M'.realizes i hi 0 h0.2
        fin_cases w <;>
          simp only [Fin.isValue, errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hwr hwc
        all_goals first
          | exact absurd hwc (by decide)
          | exact hwr ▸ (by simp)
      · rcases hi with rfl | rfl
        · exact h0.1
        · exact h2.1
    have hcols : M'.colIndices = {0, 3} := by
      refine subset_antisymm ?_ fun j hj ↦ ?_
      · intro j hj
        obtain ⟨w, hwr, hwc⟩ := M'.realizes 0 h0.1 j hj
        fin_cases w <;>
          simp only [Fin.isValue, errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hwr hwc
        all_goals first
          | exact absurd hwr (by decide)
          | exact hwc ▸ (by simp)
      · rcases hj with rfl | rfl
        · exact h0.2
        · exact h1.2
    have hverts : M'.verts = (errPhWalkBlocks 0).verts := by
      ext v
      change (errPhWalkRow v ∈ M'.rowIndices ∧ errPhWalkCol v ∈ M'.colIndices) ↔
        (errPhWalkRow v ∈ (errPhWalkBlocks 0).rowIndices ∧
         errPhWalkCol v ∈ (errPhWalkBlocks 0).colIndices)
      rw [hrows, hcols]; rfl
    refine ⟨hverts, subset_antisymm ?_ hA⟩
    rintro ⟨u, v, l⟩ ⟨huv, hl⟩
    refine ⟨huv, ?_⟩
    by_contra hnl
    have hl234 : l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp [errPhWalkBlocks] at hnl ⊢
    have hu_verts : u ∈ (errPhWalkBlocks 0).verts := by
      rw [← hverts]
      rcases hl with hr | hc
      · have hm := (M'.label_mem_iff u v l).1 hr huv
        exact ⟨hm.1, hm.2.1⟩
      · have hm := (M'.label_mem_iff u v l).2 hc huv
        exact ⟨hm.1, hm.2.2.1⟩
    have h4 : u = 4 ∨ u = 5 ∨ u = 6 := by
      simp only [errPhWalkG, errPhWalkArcs, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at huv
      rcases hl234 with rfl | rfl | rfl <;>
        rcases huv with h | h | h | h | h | h | h | h | h <;>
        first | (cases h.2.2; done) | simp [h.1]
    rcases h4 with rfl | rfl | rfl <;>
      exact absurd hu_verts.1 (by simp [errPhWalkBlocks, errPhWalkRow, errPhWalkCoord])
  · have h4 : (4 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inl rfl⟩
    have h5 : (5 : Fin 8) ∈ M'.verts := hV ⟨Or.inl rfl, Or.inr rfl⟩
    have h6 : (6 : Fin 8) ∈ M'.verts := hV ⟨Or.inr rfl, Or.inl rfl⟩
    have hrows : M'.rowIndices = {2, 3} := by
      refine subset_antisymm ?_ fun i hi ↦ ?_
      · intro i hi
        obtain ⟨w, hwr, hwc⟩ := M'.realizes i hi 1 h4.2
        fin_cases w <;>
          simp only [Fin.isValue, errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hwr hwc
        all_goals first
          | exact absurd hwc (by decide)
          | exact hwr ▸ (by simp)
      · rcases hi with rfl | rfl
        · exact h4.1
        · exact h6.1
    have hcols : M'.colIndices = {1, 2} := by
      refine subset_antisymm ?_ fun j hj ↦ ?_
      · intro j hj
        obtain ⟨w, hwr, hwc⟩ := M'.realizes 2 h4.1 j hj
        fin_cases w <;>
          simp only [Fin.isValue, errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hwr hwc
        all_goals first
          | exact absurd hwr (by decide)
          | exact hwc ▸ (by simp)
      · rcases hj with rfl | rfl
        · exact h4.2
        · exact h5.2
    have hverts : M'.verts = (errPhWalkBlocks 1).verts := by
      ext v
      change (errPhWalkRow v ∈ M'.rowIndices ∧ errPhWalkCol v ∈ M'.colIndices) ↔
        (errPhWalkRow v ∈ (errPhWalkBlocks 1).rowIndices ∧
         errPhWalkCol v ∈ (errPhWalkBlocks 1).colIndices)
      rw [hrows, hcols]; rfl
    refine ⟨hverts, subset_antisymm ?_ hA⟩
    rintro ⟨u, v, l⟩ ⟨huv, hl⟩
    refine ⟨huv, ?_⟩
    by_contra hnl
    have hl014 : l = 0 ∨ l = 1 ∨ l = 4 := by
      fin_cases l <;> simp [errPhWalkBlocks] at hnl ⊢
    have hv_verts : v ∈ (errPhWalkBlocks 1).verts := by
      rw [← hverts]
      rcases hl with hr | hc
      · have hm := (M'.label_mem_iff u v l).1 hr huv
        exact ⟨hm.2.2.2 ▸ hm.1, hm.2.2.1⟩
      · have hm := (M'.label_mem_iff u v l).2 hc huv
        exact ⟨hm.2.1, hm.2.2.2 ▸ hm.2.2.1⟩
    have hv_out : v = 1 ∨ v = 2 ∨ v = 3 := by
      simp only [errPhWalkG, errPhWalkArcs, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at huv
      rcases hl014 with rfl | rfl | rfl <;>
        rcases huv with h | h | h | h | h | h | h | h | h <;>
        first | (cases h.2.2; done) | simp [h.2.1]
    rcases hv_out with rfl | rfl | rfl <;>
      exact absurd hv_verts.1 (by simp [errPhWalkBlocks, errPhWalkRow, errPhWalkCoord])

private lemma errPhWalkBlocks_isolated (k : Fin 2) : (errPhWalkBlocks k).IsIsolated := by
  fin_cases k <;> intro v hv
  · change errPhWalkRow v ∈ ({0, 1} : Set (Fin 4)) ∨
      errPhWalkCol v ∈ ({0, 3} : Set (Fin 4)) at hv
    change errPhWalkRow v ∈ ({0, 1} : Set (Fin 4)) ∧
      errPhWalkCol v ∈ ({0, 3} : Set (Fin 4))
    fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hv ⊢
  · change errPhWalkRow v ∈ ({2, 3} : Set (Fin 4)) ∨
      errPhWalkCol v ∈ ({1, 2} : Set (Fin 4)) at hv
    change errPhWalkRow v ∈ ({2, 3} : Set (Fin 4)) ∧
      errPhWalkCol v ∈ ({1, 2} : Set (Fin 4))
    fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord] at hv ⊢

private lemma errPhWalk_singleton_isGrid (v : Fin 8) :
    IsGrid errPhWalkRow errPhWalkCol {v} := by
  refine ⟨{errPhWalkRow v}, {errPhWalkCol v}, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun _ hi _ hj ↦ ⟨v, hi.symm, hj.symm⟩, ?_⟩
  ext w; fin_cases w <;> fin_cases v <;> simp [errPhWalkRow, errPhWalkCol, errPhWalkCoord]

private def errPhWalkBip (_ : Unit) :
    BipartiteGridSubgraph errPhWalkG errPhWalkRow errPhWalkCol where
  label := 4
  tailSet := {4}
  headSet := {3}
  tail_isGrid := errPhWalk_singleton_isGrid 4
  head_isGrid := errPhWalk_singleton_isGrid 3
  disjoint := by simp
  adj_mem u v huv := by
    simp only [errPhWalkG, errPhWalkArcs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at huv
    rcases huv with h | h | h | h | h | h | h | h | h
    all_goals first | (cases h.2.2; done) | exact ⟨by simp [h.1], by simp [h.2.1]⟩
  semicomplete := Or.inl fun u hu v hv ↦ by
    cases hu; cases hv; simp [errPhWalkG, errPhWalkArcs]

/-- Valid `CombinedMatrixGraph` structure on `errPhWalkG` (`IsMaximal`, `IsIsolated`, and
`bip_no_same_row_col` all hold). -/
def errPhWalkMatrix :
    CombinedMatrixGraph (I := Fin 4) (J := Fin 4) (ι_M := Fin 2) (ι_B := Unit) errPhWalkG :=
  CombinedMatrixGraph.ofLists errPhWalkRow errPhWalkCol
    (fun u v h ↦ by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases u <;> fin_cases v <;> simp_all [errPhWalkRow, errPhWalkCol, errPhWalkCoord])
    errPhWalkBlocks errPhWalkBip errPhWalkBlocks_maximal
    (fun x y hxy ↦ by
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · rw [Set.disjoint_left]; intro v hv1 hv2
        have h1 : errPhWalkRow v ∈ ({0, 1} : Set (Fin 4)) := hv1.1
        have h2 : errPhWalkRow v ∈ ({2, 3} : Set (Fin 4)) := hv2.1
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCoord] at h1 h2
      · rw [Set.disjoint_left]; intro v hv1 hv2
        have h1 : errPhWalkRow v ∈ ({2, 3} : Set (Fin 4)) := hv1.1
        have h2 : errPhWalkRow v ∈ ({0, 1} : Set (Fin 4)) := hv2.1
        fin_cases v <;> simp [errPhWalkRow, errPhWalkCoord] at h1 h2
      · exact absurd rfl hxy)
    errPhWalkBlocks_isolated
    (fun x y ↦ by
      rw [Set.disjoint_left]; intro l hl1 hl2
      fin_cases x <;> fin_cases y <;>
        simp only [errPhWalkBlocks, Set.mem_singleton_iff] at hl1 hl2 <;>
        exact absurd (hl1.symm.trans hl2) (by decide))
    (fun x _ ↦ by
      fin_cases x <;> simp only [errPhWalkBlocks, errPhWalkBip, Set.mem_singleton_iff] <;>
        exact ⟨by decide, by decide⟩)
    (fun u v l huv ↦ by
      fin_cases l
      · exact Or.inl ⟨0, Or.inl rfl⟩
      · exact Or.inl ⟨0, Or.inr rfl⟩
      · exact Or.inl ⟨1, Or.inl rfl⟩
      · exact Or.inl ⟨1, Or.inr rfl⟩
      · exact Or.inr ⟨(), rfl⟩)
    (fun u v l ⟨_, hs⟩ huv ↦ by
      dsimp only [errPhWalkBip] at hs
      subst hs
      simp only [errPhWalkG, errPhWalkArcs, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at huv
      rcases huv with h | h | h | h | h | h | h | h | ⟨rfl, rfl, -⟩
      all_goals first | cases h.2.2 | decide)
    [0, 1, 2, 3] [0, 1, 2, 3]
    (fun v ↦ by fin_cases v <;> simp [errPhWalkRow, errPhWalkCoord])
    (fun v ↦ by fin_cases v <;> simp [errPhWalkCol, errPhWalkCoord])

private def errPhWalkPts12 : Fin 12 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 3) | 2 => (1, 0) | 3 => (1, 3)
  | 4 => (2, 1) | 5 => (2, 2) | 6 => (3, 1) | 7 => (3, 2)
  | 8 => (0, 1) | 9 => (0, 2) | 10 => (1, 1) | 11 => (1, 2)

private lemma errPhWalkPts12_inj :
    ∀ i j : Fin 12, errPhWalkPts12 i = errPhWalkPts12 j → i = j := by
  decide

/-- On `errPhWalkG`, acyclicity, weak connectivity, absence of isolated vertices, all
`CombinedMatrixGraph` axioms (via `errPhWalkMatrix`), and bipartite source/sink uniformity hold,
yet a directed boundary walk `(0,1) →₂ (0,2) →₁ (1,2)` exists in the phantom subgraph and both
`vrsp` and `vrspIn` retain at least `12` vertices (`≠ 8`). -/
theorem thm7_phantom_walk_counterexample :
    errPhWalkG.IsAcyclic ∧
    errPhWalkG.IsWeaklyConnected ∧
    (∀ v : Fin 8, ¬ (v ∈ errPhWalkG.sources ∧ v ∈ errPhWalkG.sinks)) ∧
    (∀ v ∈ errPhWalkG.sources, ∀ s : Unit, ∀ x y : Fin 8,
      errPhWalkG.Adj x y (errPhWalkMatrix.bipParts s).label →
      errPhWalkMatrix.row y ≠ errPhWalkMatrix.row v ∧
      errPhWalkMatrix.col y ≠ errPhWalkMatrix.col v) ∧
    (∀ v ∈ errPhWalkG.sinks, ∀ s : Unit, ∀ x y : Fin 8,
      errPhWalkG.Adj x y (errPhWalkMatrix.bipParts s).label →
      errPhWalkMatrix.row x ≠ errPhWalkMatrix.row v ∧
      errPhWalkMatrix.col x ≠ errPhWalkMatrix.col v) ∧
    (∃ p₀ p₁ : ↑(Set.range errPhWalkMatrix.coordPair :
        Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col))ᶜ,
      (¬ ∃ r, (cartesianProd (coordQuotient errPhWalkG errPhWalkMatrix.row)
        (coordQuotient errPhWalkG errPhWalkMatrix.col)).HasEdge r p₀.1) ∧
      (¬ ∃ r, (cartesianProd (coordQuotient errPhWalkG errPhWalkMatrix.row)
        (coordQuotient errPhWalkG errPhWalkMatrix.col)).HasEdge p₁.1 r) ∧
      ReflTransGen ((intermProd (coordQuotient errPhWalkG errPhWalkMatrix.row)
        (coordQuotient errPhWalkG errPhWalkMatrix.col)).induce
        (Set.range errPhWalkMatrix.coordPair)ᶜ).toDigraph.Adj p₀ p₁) ∧
    IsEmpty (Iso errPhWalkG (vrsp (errPhWalkG.contractSeq errPhWalkMatrix.rowSlices)
      (errPhWalkG.contractSeq errPhWalkMatrix.colSlices))) ∧
    IsEmpty (Iso errPhWalkG (vrspIn (errPhWalkG.contractSeq errPhWalkMatrix.rowSlices)
      (errPhWalkG.contractSeq errPhWalkMatrix.colSlices))) := by
  have hacyc : errPhWalkG.IsAcyclic := isAcyclic_of_rank_lt_comb errPhWalkG errPhWalkRank
    fun u v l huv ↦ by
      have hm := List.all_eq_true.mp errPhWalk_rank_all (u, v, l) huv
      simpa using hm
  have hconn : errPhWalkG.IsWeaklyConnected := by
    have h4 : ∀ v : Fin 8, errPhWalkG.toDigraph.toSimpleGraphInclusive.Reachable 4 v := by
      have h43 : errPhWalkG.toDigraph.toSimpleGraphInclusive.Reachable 4 3 :=
        reachable_of_adj_comb (by decide) ⟨4, by simp [errPhWalkG, errPhWalkArcs]⟩
      have h31 : errPhWalkG.toDigraph.toSimpleGraphInclusive.Reachable 3 1 :=
        (reachable_of_adj_comb (by decide) ⟨1, by simp [errPhWalkG, errPhWalkArcs]⟩).symm
      have h10 : errPhWalkG.toDigraph.toSimpleGraphInclusive.Reachable 1 0 :=
        (reachable_of_adj_comb (by decide) ⟨0, by simp [errPhWalkG, errPhWalkArcs]⟩).symm
      have h45 : errPhWalkG.toDigraph.toSimpleGraphInclusive.Reachable 4 5 :=
        reachable_of_adj_comb (by decide) ⟨2, by simp [errPhWalkG, errPhWalkArcs]⟩
      intro v; fin_cases v
      · exact (h43.trans h31).trans h10
      · exact h43.trans h31
      · exact h43.trans (reachable_of_adj_comb (by decide)
          ⟨0, by simp [errPhWalkG, errPhWalkArcs]⟩).symm
      · exact h43
      · exact SimpleGraph.Reachable.refl _
      · exact h45
      · exact reachable_of_adj_comb (by decide) ⟨3, by simp [errPhWalkG, errPhWalkArcs]⟩
      · exact h45.trans (reachable_of_adj_comb (by decide)
          ⟨3, by simp [errPhWalkG, errPhWalkArcs]⟩)
    exact ⟨fun u v ↦ (h4 u).symm.trans (h4 v)⟩
  have hno_iso : ∀ v : Fin 8, ¬ (v ∈ errPhWalkG.sources ∧ v ∈ errPhWalkG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (errPhWalkG.mem_sinks_iff _).mp hsn 1 0 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 0 0 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 0 1 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 1 1 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sinks_iff _).mp hsn 5 2 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 4 2 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 4 3 (by simp [errPhWalkG, errPhWalkArcs])
    · exact (errPhWalkG.mem_sources_iff _).mp hs 5 3 (by simp [errPhWalkG, errPhWalkArcs])
  have hsrc_uniq : ∀ v ∈ errPhWalkG.sources, v = 0 ∨ v = 4 := fun v hv ↦ by
    fin_cases v
    · exact Or.inl rfl
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 1).mp hv 0 0)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 2).mp hv 0 1)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 3).mp hv 1 1)
    · exact Or.inr rfl
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 5).mp hv 4 2)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 6).mp hv 4 3)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sources_iff 7).mp hv 5 3)
  have hsnk_uniq : ∀ v ∈ errPhWalkG.sinks, v = 3 ∨ v = 7 := fun v hv ↦ by
    fin_cases v
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 0).mp hv 1 0)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 1).mp hv 3 1)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 2).mp hv 3 0)
    · exact Or.inl rfl
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 4).mp hv 5 2)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 5).mp hv 7 3)
    · exact absurd (by simp [errPhWalkG, errPhWalkArcs])
        ((errPhWalkG.mem_sinks_iff 6).mp hv 7 2)
    · exact Or.inr rfl
  have hbip_src : ∀ v ∈ errPhWalkG.sources, ∀ s : Unit, ∀ x y : Fin 8,
      errPhWalkG.Adj x y (errPhWalkMatrix.bipParts s).label →
      errPhWalkMatrix.row y ≠ errPhWalkMatrix.row v ∧
      errPhWalkMatrix.col y ≠ errPhWalkMatrix.col v := by
    intro v hv s x y hxy
    have hy3 : y = 3 := (errPhWalkBip ()).adj_mem x y hxy |>.2
    subst hy3
    rcases hsrc_uniq v hv with rfl | rfl <;> decide
  have hbip_snk : ∀ v ∈ errPhWalkG.sinks, ∀ s : Unit, ∀ x y : Fin 8,
      errPhWalkG.Adj x y (errPhWalkMatrix.bipParts s).label →
      errPhWalkMatrix.row x ≠ errPhWalkMatrix.row v ∧
      errPhWalkMatrix.col x ≠ errPhWalkMatrix.col v := by
    intro v hv s x y hxy
    have hx4 : x = 4 := (errPhWalkBip ()).adj_mem x y hxy |>.1
    subst hx4
    rcases hsnk_uniq v hv with rfl | rfl <;> decide
  let H := coordQuotient errPhWalkG errPhWalkMatrix.row
  let K := coordQuotient errPhWalkG errPhWalkMatrix.col
  have hrow_surj : ∀ i : Fin 4, i ∈ Set.range errPhWalkMatrix.row := fun i ↦ by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
  have hcol_surj : ∀ j : Fin 4, j ∈ Set.range errPhWalkMatrix.col := fun j ↦ by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨1, rfl⟩
  let rIdx : Fin 4 → Set.range errPhWalkMatrix.row := fun i ↦ ⟨i, hrow_surj i⟩
  let cIdx : Fin 4 → Set.range errPhWalkMatrix.col := fun j ↦ ⟨j, hcol_surj j⟩
  let mkPt : Fin 4 × Fin 4 → Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col :=
    fun p ↦ (rIdx p.1, cIdx p.2)
  have hmkPt_notZ : ∀ i j : Fin 4,
      (i = 0 ∨ i = 1) → (j = 1 ∨ j = 2) →
      mkPt (i, j) ∉ Set.range errPhWalkMatrix.coordPair := by
    have hbad : ∀ v : Fin 8,
        ¬ ((errPhWalkRow v = 0 ∨ errPhWalkRow v = 1) ∧
           (errPhWalkCol v = 1 ∨ errPhWalkCol v = 2)) := by
      decide
    intro i j hi hj ⟨v, hv⟩
    have hi' : errPhWalkRow v = i := congrArg (fun x ↦ x.1.1) hv
    have hj' : errPhWalkCol v = j := congrArg (fun x ↦ x.2.1) hv
    exact hbad v ⟨hi.imp (fun h ↦ hi'.trans h) (fun h ↦ hi'.trans h),
      hj.imp (fun h ↦ hj'.trans h) (fun h ↦ hj'.trans h)⟩
  have h0nH : 0 ∉ H.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    exact hne (Subtype.ext (hx.symm.trans ((errPhWalk_l0_char.mp hxy).2.1.symm.trans hy)))
  have h1nK : 1 ∉ K.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    exact hne (Subtype.ext (hx.symm.trans ((errPhWalk_l1_char.mp hxy).2.1.symm.trans hy)))
  have h2nH : 2 ∉ H.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    exact hne (Subtype.ext (hx.symm.trans ((errPhWalk_l2_char.mp hxy).2.1.symm.trans hy)))
  have h3nK : 3 ∉ K.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    exact hne (Subtype.ext (hx.symm.trans ((errPhWalk_l3_char.mp hxy).2.1.symm.trans hy)))
  have hbox_src : ∀ {i j : Fin 4}, (i = 0 ∨ i = 2) → (j = 0 ∨ j = 1) →
      ¬ ∃ r, (cartesianProd H K).HasEdge r (mkPt (i, j)) := by
    rintro i j hi hj ⟨r, l, hr⟩
    rw [cartesianProd_adj] at hr
    rcases hr with ⟨⟨hne, x, y, hx, hy, hxy⟩, _⟩ | ⟨_, ⟨hne, x, y, hx, hy, hxy⟩⟩
    · have hm := List.all_eq_true.mp errPhWalk_src_row_all (x, y, l) hxy
      have hyi : errPhWalkRow y = i := hy
      have hne' : errPhWalkRow x ≠ errPhWalkRow y := fun h ↦
        hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      rcases hm with h | hm
      · exact hne' h
      · rcases hi with rfl | rfl <;> simp [hyi] at hm
    · have hm := List.all_eq_true.mp errPhWalk_src_col_all (x, y, l) hxy
      have hyj : errPhWalkCol y = j := hy
      have hne' : errPhWalkCol x ≠ errPhWalkCol y := fun h ↦
        hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      rcases hm with h | hm
      · exact hne' h
      · rcases hj with rfl | rfl <;> simp [hyj] at hm
  have hbox_snk : ∀ {i j : Fin 4}, (i = 1 ∨ i = 3) → (j = 2 ∨ j = 3) →
      ¬ ∃ r, (cartesianProd H K).HasEdge (mkPt (i, j)) r := by
    rintro i j hi hj ⟨r, l, hr⟩
    rw [cartesianProd_adj] at hr
    rcases hr with ⟨⟨hne, x, y, hx, hy, hxy⟩, _⟩ | ⟨_, ⟨hne, x, y, hx, hy, hxy⟩⟩
    · have hm := List.all_eq_true.mp errPhWalk_snk_row_all (x, y, l) hxy
      have hxi : errPhWalkRow x = i := hx
      have hne' : errPhWalkRow x ≠ errPhWalkRow y := fun h ↦
        hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      rcases hm with h | hm
      · exact hne' h
      · rcases hi with rfl | rfl <;> simp [hxi] at hm
    · have hm := List.all_eq_true.mp errPhWalk_snk_col_all (x, y, l) hxy
      have hxj : errPhWalkCol x = j := hx
      have hne' : errPhWalkCol x ≠ errPhWalkCol y := fun h ↦
        hne (Subtype.ext (hx.symm.trans (h.trans hy)))
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      rcases hm with h | hm
      · exact hne' h
      · rcases hj with rfl | rfl <;> simp [hxj] at hm
  have h_row0 : ∀ j, (intermProd H K).Adj (mkPt (0, j)) (mkPt (1, j)) 1 := fun j ↦
    Or.inl ⟨⟨fun h ↦ (by cases congrArg Subtype.val h), 0, 2, rfl, rfl,
      by simp [errPhWalkG, errPhWalkArcs]⟩, h1nK, rfl⟩
  have h_row2 : ∀ j, (intermProd H K).Adj (mkPt (2, j)) (mkPt (3, j)) 3 := fun j ↦
    Or.inl ⟨⟨fun h ↦ (by cases congrArg Subtype.val h), 4, 6, rfl, rfl,
      by simp [errPhWalkG, errPhWalkArcs]⟩, h3nK, rfl⟩
  have h_col0 : ∀ i, (intermProd H K).Adj (mkPt (i, 0)) (mkPt (i, 3)) 0 := fun i ↦
    Or.inr (Or.inl ⟨rfl, ⟨fun h ↦ (by cases congrArg Subtype.val h), 0, 1, rfl, rfl,
      by simp [errPhWalkG, errPhWalkArcs]⟩, h0nH⟩)
  have h_col1 : ∀ i, (intermProd H K).Adj (mkPt (i, 1)) (mkPt (i, 2)) 2 := fun i ↦
    Or.inr (Or.inl ⟨rfl, ⟨fun h ↦ (by cases congrArg Subtype.val h), 4, 5, rfl, rfl,
      by simp [errPhWalkG, errPhWalkArcs]⟩, h2nH⟩)
  have hwalk : ∃ p₀ p₁ : ↑(Set.range errPhWalkMatrix.coordPair :
        Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col))ᶜ,
      (¬ ∃ r, (cartesianProd H K).HasEdge r p₀.1) ∧
      (¬ ∃ r, (cartesianProd H K).HasEdge p₁.1 r) ∧
      ReflTransGen ((intermProd H K).induce
        (Set.range errPhWalkMatrix.coordPair)ᶜ).toDigraph.Adj p₀ p₁ := by
    let p01 : ↑(Set.range errPhWalkMatrix.coordPair :
        Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col))ᶜ :=
      ⟨mkPt (0, 1), hmkPt_notZ 0 1 (Or.inl rfl) (Or.inl rfl)⟩
    let p02 : ↑(Set.range errPhWalkMatrix.coordPair :
        Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col))ᶜ :=
      ⟨mkPt (0, 2), hmkPt_notZ 0 2 (Or.inl rfl) (Or.inr rfl)⟩
    let p12 : ↑(Set.range errPhWalkMatrix.coordPair :
        Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col))ᶜ :=
      ⟨mkPt (1, 2), hmkPt_notZ 1 2 (Or.inr rfl) (Or.inr rfl)⟩
    refine ⟨p01, p12, hbox_src (Or.inl rfl) (Or.inr rfl), hbox_snk (Or.inl rfl) (Or.inl rfl), ?_⟩
    have h1 : ((intermProd H K).induce
        (Set.range errPhWalkMatrix.coordPair)ᶜ).toDigraph.Adj p01 p02 := ⟨2, h_col1 0⟩
    have h2 : ((intermProd H K).induce
        (Set.range errPhWalkMatrix.coordPair)ᶜ).toDigraph.Adj p02 p12 := ⟨1, h_row0 2⟩
    exact (ReflTransGen.single h1).tail h2
  let lift12 : Fin 12 → Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col :=
    fun i ↦ mkPt (errPhWalkPts12 i)
  have hlift12_inj : Injective lift12 := by
    intro i j h
    have heq : errPhWalkPts12 i = errPhWalkPts12 j := Prod.ext (congrArg (fun x ↦ x.1.1) h)
      (congrArg (fun x ↦ x.2.1) h)
    exact errPhWalkPts12_inj i j heq
  let S12 : Set (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col) :=
    Set.range lift12
  have hS12_vrsp : S12 ⊆ vrspSet H K := by
    refine subset_vrspSet ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
    · fin_cases i
      · exact absurd hbox (hbox_src (Or.inl rfl) (Or.inl rfl))
      · exact ⟨lift12 0, ⟨0, rfl⟩, 0, h_col0 0⟩
      · exact ⟨lift12 0, ⟨0, rfl⟩, 1, h_row0 0⟩
      · exact ⟨lift12 1, ⟨1, rfl⟩, 1, h_row0 3⟩
      · exact absurd hbox (hbox_src (Or.inr rfl) (Or.inr rfl))
      · exact ⟨lift12 4, ⟨4, rfl⟩, 2, h_col1 2⟩
      · exact ⟨lift12 4, ⟨4, rfl⟩, 3, h_row2 1⟩
      · exact ⟨lift12 5, ⟨5, rfl⟩, 3, h_row2 2⟩
      · exact absurd hbox (hbox_src (Or.inl rfl) (Or.inr rfl))
      · exact ⟨lift12 8, ⟨8, rfl⟩, 2, h_col1 0⟩
      · exact ⟨lift12 8, ⟨8, rfl⟩, 1, h_row0 1⟩
      · exact ⟨lift12 9, ⟨9, rfl⟩, 1, h_row0 2⟩
    · fin_cases i
      · exact ⟨lift12 1, ⟨1, rfl⟩, 0, h_col0 0⟩
      · exact ⟨lift12 3, ⟨3, rfl⟩, 1, h_row0 3⟩
      · exact ⟨lift12 3, ⟨3, rfl⟩, 0, h_col0 1⟩
      · exact absurd hbox (hbox_snk (Or.inl rfl) (Or.inr rfl))
      · exact ⟨lift12 5, ⟨5, rfl⟩, 2, h_col1 2⟩
      · exact ⟨lift12 7, ⟨7, rfl⟩, 3, h_row2 2⟩
      · exact ⟨lift12 7, ⟨7, rfl⟩, 2, h_col1 3⟩
      · exact absurd hbox (hbox_snk (Or.inr rfl) (Or.inl rfl))
      · exact ⟨lift12 9, ⟨9, rfl⟩, 2, h_col1 0⟩
      · exact ⟨lift12 11, ⟨11, rfl⟩, 1, h_row0 2⟩
      · exact ⟨lift12 11, ⟨11, rfl⟩, 2, h_col1 1⟩
      · exact absurd hbox (hbox_snk (Or.inl rfl) (Or.inl rfl))
  have h12_vrsp : 12 ≤ Nat.card (vrspSet H K) := by
    have : Finite (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col) := inferInstance
    let eS12 : Fin 12 ≃ S12 :=
      Equiv.ofBijective (fun i : Fin 12 ↦ (⟨lift12 i, i, rfl⟩ : S12))
        ⟨fun i j hij ↦ hlift12_inj (congrArg Subtype.val hij), fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
    have hcard_S : Nat.card S12 = 12 := by
      rw [Nat.card_congr eS12.symm, Nat.card_fin]
    have hle : S12.ncard ≤ (vrspSet H K).ncard := Set.ncard_le_ncard hS12_vrsp (Set.toFinite _)
    rw [← Nat.card_coe_set_eq S12, ← Nat.card_coe_set_eq (vrspSet H K), hcard_S] at hle
    exact hle
  refine ⟨hacyc, hconn, hno_iso, hbip_src, hbip_snk, hwalk, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · have hcongr := vrspCongr errPhWalkMatrix.rowSeqIso errPhWalkMatrix.colSeqIso
    have heq := Nat.card_congr (φ.trans hcongr).toEquiv
    rw [Nat.card_fin] at heq
    exact absurd (h12_vrsp.trans_eq heq.symm) (by decide)
  · have hcongr := vrspInCongr errPhWalkMatrix.rowSeqIso errPhWalkMatrix.colSeqIso
    have heq := Nat.card_congr (φ.trans hcongr).toEquiv
    have hsub : vrspSet H K ⊆ vrspInSet H K := vrspSet_subset_vrspInSet H K
    have : Finite (Set.range errPhWalkMatrix.row × Set.range errPhWalkMatrix.col) := inferInstance
    have hle : (vrspSet H K).ncard ≤ (vrspInSet H K).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← Nat.card_coe_set_eq (vrspSet H K), ← Nat.card_coe_set_eq (vrspInSet H K)] at hle
    rw [Nat.card_fin] at heq
    exact absurd ((h12_vrsp.trans hle).trans_eq heq.symm) (by decide)

end PhantomWalkCombinedErratum

end Papers.arxiv_2105_10828
