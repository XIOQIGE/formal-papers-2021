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
# Worked Example: Figure 2 Bipartite Matrix Graph (`arXiv:2105.10828`)

This module formalizes the 30-vertex, 41-arc bipartite matrix graph example from Section 5 of
`arXiv:2105.10828` (`\label{BiPartiteExampleDecomposition1}`, lines 1748–2085):
- `fig2Graph`, `fig2Matrix`, `fig2_decomp`: proves `fig2Graph ≅ vrsp` (`30` vertices) via
  `theorem_5_vrsp_of_no_isolated`;
- `fig2_vrspIn_37`: proves that in-degree-only deletion (`vrspIn`) retains `37` vertices (all
  `36` pairs `(i, j)` with `i < 6, j < 6` together with `(6, 6)`) and therefore is not
  isomorphic to `fig2Graph`.

## Main declarations

- `fig2Mem`, `Fig2V`, `fig2Graph`, `fig2Matrix`, `fig2_decomp`, `fig2_vrspIn_37`

## Source correspondence

- `threenewgraphdecomposition.tex` (Section 5, Figure 2,
  lines 1748–2085).

## Formalization Notes

`fig2_vrspIn_37` confirms the discrepancy at line 1755 where in-degree-only deletion (`vrspIn`)
is claimed to yield a 30-vertex graph isomorphic to `fig2Graph`, whereas it retains 37 vertices.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Figure2Example

/-- Membership predicate for the 30 vertices of the 7×7 bipartite matrix graph example
(`u_{1,1}` through `u_{7,7}`, 0-indexed). -/
@[expose] def fig2Mem (p : Fin 7 × Fin 7) : Bool :=
  match p.1 with
  | 0 => p.2.1 < 4
  | 1 => p.2.1 < 5
  | 2 => p.2.1 < 4
  | 3 => p.2.1 < 4 || p.2.1 == 5
  | 4 => p.2.1 < 6
  | 5 => 1 ≤ p.2.1 && p.2.1 < 6
  | 6 => p.2.1 == 6

/-- Vertex subtype of the 30-vertex bipartite matrix graph example. -/
abbrev Fig2V : Type := {p : Fin 7 × Fin 7 // fig2Mem p = true}

/-- Boolean membership predicate for the Figure 2 part `X₃` (label `0 = a`). -/
@[expose] def fig2InX3 (p : Fin 7 × Fin 7) : Bool :=
  (3 ≤ p.1.1 && p.1.1 ≤ 5) && (p.2.1 == 1 || p.2.1 == 2 || p.2.1 == 3 || p.2.1 == 5)

/-- Boolean membership predicate for the Figure 2 part `X₂` (label `1 = b`). -/
@[expose] def fig2InX2 (p : Fin 7 × Fin 7) : Bool :=
  p.1.1 ≤ 4 && p.2.1 ≤ 3

/-- Boolean membership predicate for the Figure 2 part `X₁` (label `2 = c`). -/
@[expose] def fig2InX1 (p : Fin 7 × Fin 7) : Bool :=
  (p.1.1 == 1 || p.1.1 == 4 || p.1.1 == 5) && (p.2.1 == 1 || p.2.1 == 3 || p.2.1 == 4)

/-- The 30-vertex, 41-arc bipartite matrix graph example (labels `0 = a`, `1 = b`, `2 = c`). -/
@[expose] def fig2Graph : LabelledDigraph Fig2V (Fin 3) where
  Adj u v l := v.1 = (6, 6) ∧
    ((l = 0 ∧ fig2InX3 u.1 = true) ∨ (l = 1 ∧ fig2InX2 u.1 = true) ∨
      (l = 2 ∧ fig2InX1 u.1 = true))

lemma fig2_mem_66 : fig2Mem (6, 6) = true := rfl

lemma fig2_mem_of_X1 {p : Fin 7 × Fin 7} (h : fig2InX1 p = true) :
    fig2Mem p = true := by
  revert p h; decide

lemma fig2_mem_of_X2 {p : Fin 7 × Fin 7} (h : fig2InX2 p = true) :
    fig2Mem p = true := by
  revert p h; decide

lemma fig2_mem_of_X3 {p : Fin 7 × Fin 7} (h : fig2InX3 p = true) :
    fig2Mem p = true := by
  revert p h; decide

lemma fig2_mem_lt6 {p : Fin 7 × Fin 7} (hp : fig2Mem p = true) (hne : p ≠ (6, 6)) :
    p.1.1 < 6 ∧ p.2.1 < 6 := by
  revert p hp hne; decide

lemma fig2_mem_cov {p : Fin 7 × Fin 7} (hp : fig2Mem p = true) (hne : p ≠ (6, 6)) :
    fig2InX3 p = true ∨ fig2InX2 p = true ∨ fig2InX1 p = true := by
  revert p hp hne; decide

lemma fig2_X3_ne_66 {p : Fin 7 × Fin 7} (h : fig2InX3 p = true) : p ≠ (6, 6) := by
  revert p h; decide

lemma fig2_X2_ne_66 {p : Fin 7 × Fin 7} (h : fig2InX2 p = true) : p ≠ (6, 6) := by
  revert p h; decide

lemma fig2_X1_ne_66 {p : Fin 7 × Fin 7} (h : fig2InX1 p = true) : p ≠ (6, 6) := by
  revert p h; decide

private lemma fig2_row_cov0 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 0) :
    fig2InX2 p = true := by revert p hp h; decide

private lemma fig2_row_cov1 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 1) :
    fig2InX1 p = true ∨ fig2InX2 p = true := by revert p hp h; decide

private lemma fig2_row_cov2 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 2) :
    fig2InX2 p = true := by revert p hp h; decide

private lemma fig2_row_cov3 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 3) :
    fig2InX2 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_row_cov4 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 4) :
    fig2InX1 p = true ∨ fig2InX2 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_row_cov5 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 5) :
    fig2InX1 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_row_cov6 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.1 = 6) :
    p = (6, 6) := by revert p hp h; decide

private lemma fig2_col_cov0 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 0) :
    fig2InX2 p = true := by revert p hp h; decide

private lemma fig2_col_cov1 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 1) :
    fig2InX1 p = true ∨ fig2InX2 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_col_cov2 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 2) :
    fig2InX2 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_col_cov3 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 3) :
    fig2InX1 p = true ∨ fig2InX2 p = true ∨ fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_col_cov4 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 4) :
    fig2InX1 p = true := by revert p hp h; decide

private lemma fig2_col_cov5 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 5) :
    fig2InX3 p = true := by revert p hp h; decide

private lemma fig2_col_cov6 (p : Fin 7 × Fin 7) (hp : fig2Mem p = true) (h : p.2 = 6) :
    p = (6, 6) := by revert p hp h; decide

/-- Matrix row coordinate projection for vertices of the Figure 2 graph. -/
@[expose] def fig2Row (v : Fig2V) : Fin 7 := v.1.1

/-- Matrix column coordinate projection for vertices of the Figure 2 graph. -/
@[expose] def fig2Col (v : Fig2V) : Fin 7 := v.1.2

/-- Tail vertex subset `X₁` (label `2 = c`) in the Figure 2 graph. -/
@[expose] def fig2X1 : Set Fig2V := {v | fig2InX1 v.1 = true}

/-- Tail vertex subset `X₂` (label `1 = b`) in the Figure 2 graph. -/
@[expose] def fig2X2 : Set Fig2V := {v | fig2InX2 v.1 = true}

/-- Tail vertex subset `X₃` (label `0 = a`) in the Figure 2 graph. -/
@[expose] def fig2X3 : Set Fig2V := {v | fig2InX3 v.1 = true}

/-- Common singleton head vertex subset `{(6, 6)}` in the Figure 2 graph. -/
@[expose] def fig2X4 : Set Fig2V := {v | v.1 = (6, 6)}

/-- The three bipartite grid subgraphs decomposing the Figure 2 graph. -/
@[expose] def fig2Parts (s : Fin 3) : BipartiteGridSubgraph fig2Graph fig2Row fig2Col where
  label := s
  tailSet := match s with | 0 => fig2X3 | 1 => fig2X2 | 2 => fig2X1
  headSet := fig2X4
  tail_isGrid := by
    fin_cases s
    · refine ⟨{i | 3 ≤ i.1 ∧ i.1 ≤ 5}, {j | j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 5},
        ⟨3, by decide⟩, ⟨1, by decide⟩, fun i hi j hj ↦ ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at hi hj
        have hm : fig2Mem (i, j) = true := fig2_mem_of_X3 (by
          simp only [fig2InX3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq, or_assoc]
          exact ⟨hi, hj⟩)
        exact ⟨⟨(i, j), hm⟩, rfl, rfl⟩
      · ext ⟨⟨r, c⟩, hm⟩
        simp [fig2X3, fig2InX3, fig2Row, fig2Col, Bool.and_eq_true, Bool.or_eq_true, or_assoc]
    · refine ⟨{i | i.1 ≤ 4}, {j | j.1 ≤ 3}, ⟨0, by decide⟩, ⟨0, by decide⟩,
        fun i hi j hj ↦ ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at hi hj
        have hm : fig2Mem (i, j) = true := fig2_mem_of_X2 (by
          simp only [fig2InX2, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hi, hj⟩)
        exact ⟨⟨(i, j), hm⟩, rfl, rfl⟩
      · ext ⟨⟨r, c⟩, hm⟩
        simp [fig2X2, fig2InX2, fig2Row, fig2Col, Bool.and_eq_true]
    · refine ⟨{i | i.1 = 1 ∨ i.1 = 4 ∨ i.1 = 5}, {j | j.1 = 1 ∨ j.1 = 3 ∨ j.1 = 4},
        ⟨1, by decide⟩, ⟨1, by decide⟩, fun i hi j hj ↦ ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at hi hj
        have hm : fig2Mem (i, j) = true := fig2_mem_of_X1 (by
          simp only [fig2InX1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc]
          exact ⟨hi, hj⟩)
        exact ⟨⟨(i, j), hm⟩, rfl, rfl⟩
      · ext ⟨⟨r, c⟩, hm⟩
        simp [fig2X1, fig2InX1, fig2Row, fig2Col, Bool.and_eq_true, Bool.or_eq_true, or_assoc]
  head_isGrid := ⟨{6}, {6}, ⟨6, rfl⟩, ⟨6, rfl⟩,
    fun i hi j hj ↦ ⟨⟨(6, 6), fig2_mem_66⟩, hi.symm, hj.symm⟩,
    by ext v; simp [fig2X4, fig2Row, fig2Col, Prod.ext_iff]⟩
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hv66 : v.1 = (6, 6) := hv2
    fin_cases s
    · exact fig2_X3_ne_66 hv1 hv66
    · exact fig2_X2_ne_66 hv1 hv66
    · exact fig2_X1_ne_66 hv1 hv66
  adj_mem u v huv := by
    fin_cases s <;>
      rcases huv with ⟨hv, ⟨h, hu⟩ | ⟨h, hu⟩ | ⟨h, hu⟩⟩ <;>
      first | exact absurd h (by decide) | exact ⟨hu, hv⟩
  semicomplete := Or.inl fun u hu v hv ↦ ⟨hv, by
    fin_cases s
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inr (Or.inl ⟨rfl, hu⟩)
    · exact Or.inr (Or.inr ⟨rfl, hu⟩)⟩

/-- Explicit list of row grid slices covering the Figure 2 graph. -/
@[expose] def fig2RowSlices : List (Set Fig2V) :=
  ([1, 4, 5] : List (Fin 7)).map (gridRowSlice fig2Row fig2X1) ++
  ([0, 1, 2, 3, 4] : List (Fin 7)).map (gridRowSlice fig2Row fig2X2) ++
  ([3, 4, 5] : List (Fin 7)).map (gridRowSlice fig2Row fig2X3) ++
  [gridRowSlice fig2Row fig2X4 6]

/-- Explicit list of column grid slices covering the Figure 2 graph. -/
@[expose] def fig2ColSlices : List (Set Fig2V) :=
  ([1, 3, 4] : List (Fin 7)).map (gridColSlice fig2Col fig2X1) ++
  ([0, 1, 2, 3] : List (Fin 7)).map (gridColSlice fig2Col fig2X2) ++
  ([1, 2, 3, 5] : List (Fin 7)).map (gridColSlice fig2Col fig2X3) ++
  [gridColSlice fig2Col fig2X4 6]

lemma fig2_mem_row_iff (s : Set Fig2V) (hs : s ∈ fig2RowSlices) :
    ∃ i : Fin 7, ∀ v ∈ s, fig2Row v = i := by
  simp only [fig2RowSlices, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | rfl
  · exact ⟨i, fun _ hv ↦ hv.2⟩
  · exact ⟨i, fun _ hv ↦ hv.2⟩
  · exact ⟨i, fun _ hv ↦ hv.2⟩
  · exact ⟨6, fun _ hv ↦ hv.2⟩

lemma fig2_mem_col_iff (s : Set Fig2V) (hs : s ∈ fig2ColSlices) :
    ∃ j : Fin 7, ∀ v ∈ s, fig2Col v = j := by
  simp only [fig2ColSlices, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | rfl
  · exact ⟨j, fun _ hv ↦ hv.2⟩
  · exact ⟨j, fun _ hv ↦ hv.2⟩
  · exact ⟨j, fun _ hv ↦ hv.2⟩
  · exact ⟨6, fun _ hv ↦ hv.2⟩

lemma fig2_row_overlap_rel (u v : Fig2V) (heq : fig2Row u = fig2Row v) :
    OverlapRel fig2RowSlices u v := by
  have hx1 : ∀ i ∈ ([1, 4, 5] : List (Fin 7)),
      gridRowSlice fig2Row fig2X1 i ∈ fig2RowSlices := fun i hi ↦ by
    simp only [fig2RowSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
  have hx2 : ∀ i ∈ ([0, 1, 2, 3, 4] : List (Fin 7)),
      gridRowSlice fig2Row fig2X2 i ∈ fig2RowSlices := fun i hi ↦ by
    simp only [fig2RowSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  have hx3 : ∀ i ∈ ([3, 4, 5] : List (Fin 7)),
      gridRowSlice fig2Row fig2X3 i ∈ fig2RowSlices := fun i hi ↦ by
    simp only [fig2RowSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have bridge : ∀ {X Y : Set Fig2V} {i : Fin 7},
      (u ∈ X ∨ u ∈ Y) → (v ∈ X ∨ v ∈ Y) →
      gridRowSlice fig2Row X i ∈ fig2RowSlices → gridRowSlice fig2Row Y i ∈ fig2RowSlices →
      ∀ w : Fig2V, w ∈ X → w ∈ Y → fig2Row u = i → fig2Row w = i →
      OverlapRel fig2RowSlices u v := by
    intro X Y i hu hv hX hY w hwX hwY hui hwi
    have hvi : fig2Row v = i := heq.symm.trans hui
    have huw : OverlapRel fig2RowSlices u w := by
      rcases hu with hu | hu
      · exact EqvGen.rel _ _ ⟨_, hX, ⟨hu, hui⟩, ⟨hwX, hwi⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hY, ⟨hu, hui⟩, ⟨hwY, hwi⟩⟩
    have hwv : OverlapRel fig2RowSlices w v := by
      rcases hv with hv | hv
      · exact EqvGen.rel _ _ ⟨_, hX, ⟨hwX, hwi⟩, ⟨hv, hvi⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hY, ⟨hwY, hwi⟩, ⟨hv, hvi⟩⟩
    exact EqvGen.trans _ _ _ huw hwv
  have h11 : (⟨(1, 1), rfl⟩ : Fig2V) ∈ fig2X1 ∧ (⟨(1, 1), rfl⟩ : Fig2V) ∈ fig2X2 :=
    ⟨rfl, rfl⟩
  have h31 : (⟨(3, 1), rfl⟩ : Fig2V) ∈ fig2X2 ∧ (⟨(3, 1), rfl⟩ : Fig2V) ∈ fig2X3 :=
    ⟨rfl, rfl⟩
  have h41 : (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X1 ∧ (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X2 ∧
      (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X3 := ⟨rfl, rfl, rfl⟩
  have h51 : (⟨(5, 1), rfl⟩ : Fig2V) ∈ fig2X1 ∧ (⟨(5, 1), rfl⟩ : Fig2V) ∈ fig2X3 :=
    ⟨rfl, rfl⟩
  rcases u with ⟨pu, hpu⟩; rcases v with ⟨pv, hpv⟩
  change pu.1 = pv.1 at heq
  obtain ⟨i, hui⟩ : ∃ i, pu.1 = i := ⟨pu.1, rfl⟩
  have hvi : pv.1 = i := heq.symm.trans hui
  fin_cases i
  · exact EqvGen.rel _ _ ⟨_, hx2 0 (by simp), ⟨fig2_row_cov0 pu hpu hui, hui⟩,
      ⟨fig2_row_cov0 pv hpv hvi, hvi⟩⟩
  · exact bridge (fig2_row_cov1 pu hpu hui) (fig2_row_cov1 pv hpv hvi)
      (hx1 1 (by simp)) (hx2 1 (by simp)) ⟨(1, 1), rfl⟩ h11.1 h11.2 hui rfl
  · exact EqvGen.rel _ _ ⟨_, hx2 2 (by simp), ⟨fig2_row_cov2 pu hpu hui, hui⟩,
      ⟨fig2_row_cov2 pv hpv hvi, hvi⟩⟩
  · exact bridge (fig2_row_cov3 pu hpu hui) (fig2_row_cov3 pv hpv hvi)
      (hx2 3 (by simp)) (hx3 3 (by simp)) ⟨(3, 1), rfl⟩ h31.1 h31.2 hui rfl
  · have huw : OverlapRel fig2RowSlices ⟨pu, hpu⟩ ⟨(4, 1), rfl⟩ := by
      rcases fig2_row_cov4 pu hpu hui with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 4 (by simp), ⟨h, hui⟩, ⟨h41.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 4 (by simp), ⟨h, hui⟩, ⟨h41.2.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 4 (by simp), ⟨h, hui⟩, ⟨h41.2.2, rfl⟩⟩
    have hwv : OverlapRel fig2RowSlices ⟨(4, 1), rfl⟩ ⟨pv, hpv⟩ := by
      rcases fig2_row_cov4 pv hpv hvi with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 4 (by simp), ⟨h41.1, rfl⟩, ⟨h, hvi⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 4 (by simp), ⟨h41.2.1, rfl⟩, ⟨h, hvi⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 4 (by simp), ⟨h41.2.2, rfl⟩, ⟨h, hvi⟩⟩
    exact EqvGen.trans _ _ _ huw hwv
  · exact bridge (fig2_row_cov5 pu hpu hui) (fig2_row_cov5 pv hpv hvi)
      (hx1 5 (by simp)) (hx3 5 (by simp)) ⟨(5, 1), rfl⟩ h51.1 h51.2 hui rfl
  · have h1 := fig2_row_cov6 pu hpu hui
    have h2 := fig2_row_cov6 pv hpv hvi
    subst h1; subst h2; exact EqvGen.refl _

lemma fig2_col_overlap_rel (u v : Fig2V) (heq : fig2Col u = fig2Col v) :
    OverlapRel fig2ColSlices u v := by
  have hx1 : ∀ j ∈ ([1, 3, 4] : List (Fin 7)),
      gridColSlice fig2Col fig2X1 j ∈ fig2ColSlices := fun j hj ↦ by
    simp only [fig2ColSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩))
  have hx2 : ∀ j ∈ ([0, 1, 2, 3] : List (Fin 7)),
      gridColSlice fig2Col fig2X2 j ∈ fig2ColSlices := fun j hj ↦ by
    simp only [fig2ColSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))
  have hx3 : ∀ j ∈ ([1, 2, 3, 5] : List (Fin 7)),
      gridColSlice fig2Col fig2X3 j ∈ fig2ColSlices := fun j hj ↦ by
    simp only [fig2ColSlices, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  rcases u with ⟨pu, hpu⟩; rcases v with ⟨pv, hpv⟩
  change pu.2 = pv.2 at heq
  obtain ⟨j, huj⟩ : ∃ j, pu.2 = j := ⟨pu.2, rfl⟩
  have hvj : pv.2 = j := heq.symm.trans huj
  fin_cases j
  · exact EqvGen.rel _ _ ⟨_, hx2 0 (by simp), ⟨fig2_col_cov0 pu hpu huj, huj⟩,
      ⟨fig2_col_cov0 pv hpv hvj, hvj⟩⟩
  · have h41 : (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X1 ∧ (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X2 ∧
        (⟨(4, 1), rfl⟩ : Fig2V) ∈ fig2X3 := ⟨rfl, rfl, rfl⟩
    have huw : OverlapRel fig2ColSlices ⟨pu, hpu⟩ ⟨(4, 1), rfl⟩ := by
      rcases fig2_col_cov1 pu hpu huj with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 1 (by simp), ⟨h, huj⟩, ⟨h41.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 1 (by simp), ⟨h, huj⟩, ⟨h41.2.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 1 (by simp), ⟨h, huj⟩, ⟨h41.2.2, rfl⟩⟩
    have hwv : OverlapRel fig2ColSlices ⟨(4, 1), rfl⟩ ⟨pv, hpv⟩ := by
      rcases fig2_col_cov1 pv hpv hvj with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 1 (by simp), ⟨h41.1, rfl⟩, ⟨h, hvj⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 1 (by simp), ⟨h41.2.1, rfl⟩, ⟨h, hvj⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 1 (by simp), ⟨h41.2.2, rfl⟩, ⟨h, hvj⟩⟩
    exact EqvGen.trans _ _ _ huw hwv
  · have h32 : (⟨(3, 2), rfl⟩ : Fig2V) ∈ fig2X2 ∧ (⟨(3, 2), rfl⟩ : Fig2V) ∈ fig2X3 :=
      ⟨rfl, rfl⟩
    have huw : OverlapRel fig2ColSlices ⟨pu, hpu⟩ ⟨(3, 2), rfl⟩ := by
      rcases fig2_col_cov2 pu hpu huj with h | h
      · exact EqvGen.rel _ _ ⟨_, hx2 2 (by simp), ⟨h, huj⟩, ⟨h32.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 2 (by simp), ⟨h, huj⟩, ⟨h32.2, rfl⟩⟩
    have hwv : OverlapRel fig2ColSlices ⟨(3, 2), rfl⟩ ⟨pv, hpv⟩ := by
      rcases fig2_col_cov2 pv hpv hvj with h | h
      · exact EqvGen.rel _ _ ⟨_, hx2 2 (by simp), ⟨h32.1, rfl⟩, ⟨h, hvj⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 2 (by simp), ⟨h32.2, rfl⟩, ⟨h, hvj⟩⟩
    exact EqvGen.trans _ _ _ huw hwv
  · have h43 : (⟨(4, 3), rfl⟩ : Fig2V) ∈ fig2X1 ∧ (⟨(4, 3), rfl⟩ : Fig2V) ∈ fig2X2 ∧
        (⟨(4, 3), rfl⟩ : Fig2V) ∈ fig2X3 := ⟨rfl, rfl, rfl⟩
    have huw : OverlapRel fig2ColSlices ⟨pu, hpu⟩ ⟨(4, 3), rfl⟩ := by
      rcases fig2_col_cov3 pu hpu huj with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 3 (by simp), ⟨h, huj⟩, ⟨h43.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 3 (by simp), ⟨h, huj⟩, ⟨h43.2.1, rfl⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 3 (by simp), ⟨h, huj⟩, ⟨h43.2.2, rfl⟩⟩
    have hwv : OverlapRel fig2ColSlices ⟨(4, 3), rfl⟩ ⟨pv, hpv⟩ := by
      rcases fig2_col_cov3 pv hpv hvj with h | h | h
      · exact EqvGen.rel _ _ ⟨_, hx1 3 (by simp), ⟨h43.1, rfl⟩, ⟨h, hvj⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx2 3 (by simp), ⟨h43.2.1, rfl⟩, ⟨h, hvj⟩⟩
      · exact EqvGen.rel _ _ ⟨_, hx3 3 (by simp), ⟨h43.2.2, rfl⟩, ⟨h, hvj⟩⟩
    exact EqvGen.trans _ _ _ huw hwv
  · exact EqvGen.rel _ _ ⟨_, hx1 4 (by simp), ⟨fig2_col_cov4 pu hpu huj, huj⟩,
      ⟨fig2_col_cov4 pv hpv hvj, hvj⟩⟩
  · exact EqvGen.rel _ _ ⟨_, hx3 5 (by simp), ⟨fig2_col_cov5 pu hpu huj, huj⟩,
      ⟨fig2_col_cov5 pv hpv hvj, hvj⟩⟩
  · have h1 := fig2_col_cov6 pu hpu huj
    have h2 := fig2_col_cov6 pv hpv hvj
    subst h1; subst h2; exact EqvGen.refl _

/-- Bipartite matrix graph decomposition structure on the 30-vertex example `fig2Graph`. -/
@[expose] def fig2Matrix :
    BipartiteMatrixGraph (I := Fin 7) (J := Fin 7) (ι := Fin 3) fig2Graph where
  row := fig2Row
  col := fig2Col
  coord_inj u v h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext h1 h2)
  parts := fig2Parts
  parts_cover_arcs _ _ l _ := ⟨l, rfl⟩
  no_same_row_col u v l huv := by
    rcases huv with ⟨hv, h⟩
    have hne : u.1 ≠ (6, 6) := by
      intro hu
      rw [hu] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hlt := fig2_mem_lt6 u.2 hne
    change u.1.1 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2
    rw [hv]
    exact ⟨fun hr ↦ by have hr' := congrArg Fin.val hr; dsimp at hr'; omega,
      fun hc ↦ by have hc' := congrArg Fin.val hc; dsimp at hc'; omega⟩
  rowSlices := fig2RowSlices
  colSlices := fig2ColSlices
  rowSlices_const := fig2_mem_row_iff
  colSlices_const := fig2_mem_col_iff
  rowSlices_overlap := fig2_row_overlap_rel
  colSlices_overlap := fig2_col_overlap_rel

/-- Decomposition of the 30-vertex bipartite matrix graph example under full `vrsp`. -/
noncomputable def fig2_decomp :
    Iso fig2Graph (vrsp (fig2Graph.contractSeq fig2Matrix.rowSlices)
      (fig2Graph.contractSeq fig2Matrix.colSlices)) := by
  have hhas_out : ∀ v : Fig2V, v.1 ≠ (6, 6) → ∃ l, fig2Graph.Adj v ⟨(6, 6), fig2_mem_66⟩ l := by
    intro v hne
    rcases fig2_mem_cov v.2 hne with h3 | h2 | h1
    · exact ⟨0, rfl, Or.inl ⟨rfl, h3⟩⟩
    · exact ⟨1, rfl, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    · exact ⟨2, rfl, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
  have hno_iso : ∀ v : Fig2V, ¬ (v ∈ fig2Graph.sources ∧ v ∈ fig2Graph.sinks) := by
    intro v ⟨hs, hsn⟩
    by_cases hv : v.1 = (6, 6)
    · have hv' : v = ⟨(6, 6), fig2_mem_66⟩ := Subtype.ext hv
      subst hv'
      exact (fig2Graph.mem_sources_iff _).mp hs ⟨(0, 0), rfl⟩ 1
        ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨l, hl⟩ := hhas_out v hv
      exact (fig2Graph.mem_sinks_iff v).mp hsn ⟨(6, 6), fig2_mem_66⟩ l hl
  have hsrc_unif : ∀ v ∈ fig2Graph.sources,
      (∀ u, fig2Matrix.row u = fig2Matrix.row v → u ∈ fig2Graph.sources) ∧
      (∀ u, fig2Matrix.col u = fig2Matrix.col v → u ∈ fig2Graph.sources) := by
    intro v hv
    have hv66 : v.1 ≠ (6, 6) := fun h ↦
      (fig2Graph.mem_sources_iff v).mp hv ⟨(0, 0), rfl⟩ 1 ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hvlt := fig2_mem_lt6 v.2 hv66
    refine ⟨fun u hu ↦ (fig2Graph.mem_sources_iff u).mpr fun w l hwu ↦ ?_,
      fun u hu ↦ (fig2Graph.mem_sources_iff u).mpr fun w l hwu ↦ ?_⟩
    · have hu6 : u.1 = (6, 6) := hwu.1
      change u.1.1 = v.1.1 at hu
      rw [hu6] at hu
      have hu' := congrArg Fin.val hu; dsimp at hu'; omega
    · have hu6 : u.1 = (6, 6) := hwu.1
      change u.1.2 = v.1.2 at hu
      rw [hu6] at hu
      have hu' := congrArg Fin.val hu; dsimp at hu'; omega
  have hsnk_unif : ∀ v ∈ fig2Graph.sinks,
      (∀ u, fig2Matrix.row u = fig2Matrix.row v → u ∈ fig2Graph.sinks) ∧
      (∀ u, fig2Matrix.col u = fig2Matrix.col v → u ∈ fig2Graph.sinks) := by
    intro v hv
    have hv66 : v.1 = (6, 6) := by
      by_contra hne
      obtain ⟨l, hl⟩ := hhas_out v hne
      exact (fig2Graph.mem_sinks_iff v).mp hv ⟨(6, 6), fig2_mem_66⟩ l hl
    refine ⟨fun u hu ↦ (fig2Graph.mem_sinks_iff u).mpr fun w l ⟨_, h⟩ ↦ ?_,
      fun u hu ↦ (fig2Graph.mem_sinks_iff u).mpr fun w l ⟨_, h⟩ ↦ ?_⟩
    · have hu6 : u = ⟨(6, 6), fig2_mem_66⟩ := by
        apply Subtype.ext
        by_contra hne
        have hlt := fig2_mem_lt6 u.2 hne
        change u.1.1 = v.1.1 at hu
        rw [hv66] at hu
        have hu' := congrArg Fin.val hu; dsimp at hu'; omega
      subst hu6
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have hu6 : u = ⟨(6, 6), fig2_mem_66⟩ := by
        apply Subtype.ext
        by_contra hne
        have hlt := fig2_mem_lt6 u.2 hne
        change u.1.2 = v.1.2 at hu
        rw [hv66] at hu
        have hu' := congrArg Fin.val hu; dsimp at hu'; omega
      subst hu6
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  exact theorem_5_vrsp_of_no_isolated fig2Matrix hno_iso hsrc_unif hsnk_unif

/-- Under in-degree-only `vrspIn`, the product of the 30-vertex bipartite matrix graph contractions
retains all 36 pairs `(i, j)` with `i < 6, j < 6` together with `(6, 6)` (`37` vertices in total),
and is therefore not isomorphic to `fig2Graph`. -/
theorem fig2_vrspIn_37 :
    Nat.card (vrspInSet (fig2Graph.contractSeq fig2Matrix.rowSlices)
      (fig2Graph.contractSeq fig2Matrix.colSlices)) = 37 ∧
    IsEmpty (Iso fig2Graph (vrspIn (fig2Graph.contractSeq fig2Matrix.rowSlices)
      (fig2Graph.contractSeq fig2Matrix.colSlices))) := by
  let H := coordQuotient fig2Graph fig2Row
  let K := coordQuotient fig2Graph fig2Col
  let S37 : Set (Set.range fig2Row × Set.range fig2Col) :=
    {p | (p.1.1.1 < 6 ∧ p.2.1.1 < 6) ∨ (p.1.1 = 6 ∧ p.2.1 = 6)}
  have hrow_all : ∀ a b l, H.Adj a b l → b.1 = 6 := by
    rintro a b l ⟨_, u, v, _, hv, huv⟩
    rw [← hv, show fig2Row v = 6 from congrArg Prod.fst huv.1]
  have hcol_all : ∀ a b l, K.Adj a b l → b.1 = 6 := by
    rintro a b l ⟨_, u, v, _, hv, huv⟩
    rw [← hv, show fig2Col v = 6 from congrArg Prod.snd huv.1]
  have hcol_lbls : ∀ l : Fin 3, l ∈ K.labels := by
    intro l
    dsimp only [K]
    rw [LabelledDigraph.mem_labels]
    fin_cases l
    · exact ⟨⟨1, ⟨(3, 1), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(3, 1), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨0, ⟨(0, 0), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(0, 0), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨⟨1, ⟨(1, 1), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(1, 1), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hrow_lbls : ∀ l : Fin 3, l ∈ H.labels := by
    intro l
    dsimp only [H]
    rw [LabelledDigraph.mem_labels]
    fin_cases l
    · exact ⟨⟨3, ⟨(3, 1), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(3, 1), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨0, ⟨(0, 0), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(0, 0), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨⟨1, ⟨(1, 1), rfl⟩, rfl⟩, ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(1, 1), rfl⟩,
        ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hS_eq : vrspInSet H K = S37 := by
    have hsub : S37 ⊆ vrspInSet H K := by
      refine subset_vrspInSet fun p hp ↦ ⟨hp, fun ⟨q, hq⟩ ↦ ?_⟩
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        rw [cartesianProd_hasEdge_iff] at hq
        rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
        · have := hrow_all q.1 p.1 l hl; omega
        · have := hcol_all q.2 p.2 l hl; omega
      · have hp1 : p.1 = ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩ := Subtype.ext h1
        have hp2 : p.2 = ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩ := Subtype.ext h2
        refine ⟨(⟨0, ⟨(0, 0), rfl⟩, rfl⟩, ⟨0, ⟨(0, 0), rfl⟩, rfl⟩),
          Or.inl ⟨by decide, by decide⟩, 1, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [hp1]
          exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(0, 0), rfl⟩,
            ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · rw [hp2]
          exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), ⟨(0, 0), rfl⟩,
            ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    refine subset_antisymm ?_ hsub
    intro p hp
    have hp' := (vrspInSet_fixed H K).symm ▸ hp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.1.1.isLt) with h1 | h1 <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.2.1.isLt) with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      have hp2 : p.2 = ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩ := Subtype.ext (Fin.ext h2)
      have hbox : ∃ q, (cartesianProd H K).HasEdge q p := by
        refine ⟨(p.1, ⟨0, ⟨(0, 0), rfl⟩, rfl⟩), 1, Or.inr ⟨rfl, ?_⟩⟩
        rw [hp2]
        exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by simp), ⟨(0, 0), rfl⟩,
          ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      obtain ⟨q, _, l, hl⟩ := hp'.2 hbox
      rcases hl with ⟨hrow_adj, _⟩ | ⟨_, hcol_adj, hlH⟩ | ⟨hrow_adj, _⟩
      · have := hrow_all q.1 p.1 l hrow_adj; omega
      · exact absurd (hrow_lbls l) hlH
      · have := hrow_all q.1 p.1 l hrow_adj; omega
    · exfalso
      have hp1 : p.1 = ⟨6, ⟨(6, 6), fig2_mem_66⟩, rfl⟩ := Subtype.ext (Fin.ext h1)
      have hbox : ∃ q, (cartesianProd H K).HasEdge q p := by
        refine ⟨(⟨0, ⟨(0, 0), rfl⟩, rfl⟩, p.2), 1, Or.inl ⟨?_, rfl⟩⟩
        rw [hp1]
        exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by simp), ⟨(0, 0), rfl⟩,
          ⟨(6, 6), fig2_mem_66⟩, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      obtain ⟨q, _, l, hl⟩ := hp'.2 hbox
      rcases hl with ⟨hrow_adj, hlK, _⟩ | ⟨_, hcol_adj, _⟩ | ⟨_, hcol_adj⟩
      · exact absurd (hcol_lbls l) hlK
      · have := hcol_all q.2 p.2 l hcol_adj; omega
      · have := hcol_all q.2 p.2 l hcol_adj; omega
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  have hrow_surj : ∀ i : Fin 7, i ∈ Set.range fig2Row := fun i ↦ by
    fin_cases i
    · exact ⟨⟨(0, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(2, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(3, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(4, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(5, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(6, 6), rfl⟩, rfl⟩
  have hcol_surj : ∀ j : Fin 7, j ∈ Set.range fig2Col := fun j ↦ by
    fin_cases j
    · exact ⟨⟨(0, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(0, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(0, 2), rfl⟩, rfl⟩
    · exact ⟨⟨(0, 3), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 4), rfl⟩, rfl⟩
    · exact ⟨⟨(3, 5), rfl⟩, rfl⟩
    · exact ⟨⟨(6, 6), rfl⟩, rfl⟩
  let e37 : S37 ≃ {p : Fin 7 × Fin 7 // (p.1.1 < 6 ∧ p.2.1 < 6) ∨ (p.1.1 = 6 ∧ p.2.1 = 6)} :=
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), by
        rcases p.2 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩⟩
      invFun := fun p ↦ ⟨(⟨p.1.1, hrow_surj p.1.1⟩, ⟨p.1.2, hcol_surj p.1.2⟩), by
        rcases p.2 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_S : Nat.card S37 = 37 := by
    rw [Nat.card_congr e37, Nat.card_eq_fintype_card]
    decide
  have hrowIso : Iso (fig2Graph.contractSeq fig2Matrix.rowSlices) H :=
    contractSeqIsoCoordQuotient fig2Graph fig2Matrix.rowSlices fig2Row
      (overlapRel_iff_coord_eq fig2Row fig2Matrix.rowSlices_const fig2Matrix.rowSlices_overlap)
  have hcolIso : Iso (fig2Graph.contractSeq fig2Matrix.colSlices) K :=
    contractSeqIsoCoordQuotient fig2Graph fig2Matrix.colSlices fig2Col
      (overlapRel_iff_coord_eq fig2Col fig2Matrix.colSlices_const fig2Matrix.colSlices_overlap)
  have hcongr := vrspInCongr hrowIso hcolIso
  have hcard_vrsp : Nat.card (vrspInSet (fig2Graph.contractSeq fig2Matrix.rowSlices)
      (fig2Graph.contractSeq fig2Matrix.colSlices)) = 37 := by
    rw [Nat.card_congr hcongr.toEquiv, hS_eq, hcard_S]
  have hcard_V : Nat.card Fig2V = 30 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨hcard_vrsp, ⟨fun φ ↦ ?_⟩⟩
  have h := Nat.card_congr φ.toEquiv
  rw [hcard_V, hcard_vrsp] at h
  omega

end Figure2Example

end Papers.arxiv_2105_10828
