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
# Worked Example: Figure 4 Combined Matrix Graph (`arXiv:2105.10828`)

This module formalizes the 14-vertex, 26-arc combined Cartesian-and-bipartite matrix graph example
from Section 5 of `arXiv:2105.10828` (`\label{FourthDecomposition}`, lines 2554–2904):
- `fig4Mem`, `Fig4V`, `fig4Graph`, `fig4Matrix`, `fig4_decomp`: verifies `IsMaximal`,
  `IsIsolated`, bipartite source and sink uniformity, and positive phantom Cartesian in-degree,
  deducing `claim4`, `theorem_7_vrspIn`, and `theorem_7_vrsp_of_phant_in` (in the TikZ source
  at lines 2703 and 2710, `(u_5)(u_12)` renders arc `h : u_{2,3} → u_{3,5}` in the top panel
  `G`).

## Main declarations

- `fig4Mem`, `Fig4V`, `fig4Graph`, `fig4Matrix`, `fig4_decomp`

## Source correspondence

- `threenewgraphdecomposition.tex` (Section 5, Figure 4,
  lines 2554–2904).

## Formalization Notes

See `README.md#formalization-notes` for the omitted structural hypotheses formalized in
`CombinedMatrixGraph` and
`theorem_7_vrsp`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Figure4Example

private lemma isAcyclic_of_rank_lt_fig4 {V L : Type*} (G : LabelledDigraph V L)
    (rank : V → ℕ) (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

/-- Membership predicate for the 14 vertices of the combined Cartesian-and-bipartite example
(`u_{1,1}` through `u_{5,6}`, 0-indexed). -/
@[expose] def fig4Mem (p : Fin 5 × Fin 6) : Bool :=
  (p == (0, 0)) || (1 ≤ p.1.1 && p.1.1 ≤ 3 && 1 ≤ p.2.1 && p.2.1 ≤ 4) || (p == (4, 5))

/-- Vertex subtype of the 14-vertex combined matrix graph example. -/
abbrev Fig4V : Type := {p : Fin 5 × Fin 6 // fig4Mem p = true}

/-- Explicit arc list for the 14-vertex, 26-arc combined matrix graph in Figure 4. -/
@[expose] def fig4Arcs : List ((Fin 5 × Fin 6) × (Fin 5 × Fin 6) × Fin 10) :=
  [ ((1, 1), (2, 1), 1), ((1, 2), (2, 2), 1), ((1, 3), (2, 3), 1), ((1, 4), (2, 4), 1),
    ((2, 1), (3, 1), 2), ((2, 2), (3, 2), 2), ((2, 3), (3, 3), 2), ((2, 4), (3, 4), 2),
    ((1, 1), (1, 2), 3), ((2, 1), (2, 2), 3), ((3, 1), (3, 2), 3),
    ((1, 2), (1, 3), 4), ((2, 2), (2, 3), 4), ((3, 2), (3, 3), 4),
    ((1, 3), (1, 4), 5), ((2, 3), (2, 4), 5), ((3, 3), (3, 4), 5),
    ((0, 0), (1, 1), 0), ((0, 0), (2, 1), 0), ((0, 0), (1, 2), 0), ((0, 0), (2, 2), 0),
    ((1, 1), (3, 2), 6),
    ((1, 2), (2, 4), 7),
    ((0, 0), (4, 5), 8),
    ((3, 3), (4, 5), 9), ((3, 4), (4, 5), 9) ]

/-- The 14-vertex, 26-arc combined Cartesian-and-bipartite matrix graph example
(labels `0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g, 7=h, 8=i, 9=j`). -/
@[expose] def fig4Graph : LabelledDigraph Fig4V (Fin 10) where
  Adj u v l := (u.1, v.1, l) ∈ fig4Arcs

/-- Matrix row coordinate projection for vertices of the Figure 4 graph. -/
@[expose] def fig4Row (v : Fig4V) : Fin 5 := v.1.1

/-- Matrix column coordinate projection for vertices of the Figure 4 graph. -/
@[expose] def fig4Col (v : Fig4V) : Fin 6 := v.1.2

private lemma fig4_row_arcs_all :
    fig4Arcs.all (fun e ↦
      !(e.2.2 == 3 || e.2.2 == 4 || e.2.2 == 5) ||
      ((1 ≤ e.1.1.1 && e.1.1.1 ≤ 3) &&
       (1 ≤ e.1.2.1 && e.1.2.1 ≤ 4) &&
       (1 ≤ e.2.1.2.1 && e.2.1.2.1 ≤ 4) &&
       (e.1.1 == e.2.1.1) &&
       ((e.2.2 == 3 && e.1.2 == 1 && e.2.1.2 == 2) ||
        (e.2.2 == 4 && e.1.2 == 2 && e.2.1.2 == 3) ||
        (e.2.2 == 5 && e.1.2 == 3 && e.2.1.2 == 4)))) = true := by
  decide

private lemma fig4_col_arcs_all :
    fig4Arcs.all (fun e ↦
      !(e.2.2 == 1 || e.2.2 == 2) ||
      ((1 ≤ e.1.1.1 && e.1.1.1 ≤ 3) &&
       (1 ≤ e.2.1.1.1 && e.2.1.1.1 ≤ 3) &&
       (1 ≤ e.1.2.1 && e.1.2.1 ≤ 4) &&
       (e.1.2 == e.2.1.2) &&
       ((e.2.2 == 1 && e.1.1 == 1 && e.2.1.1 == 2) ||
        (e.2.2 == 2 && e.1.1 == 2 && e.2.1.1 == 3)))) = true := by
  decide

private lemma fig4_rank_all :
    fig4Arcs.all (fun e ↦ decide (e.1.1.1 + e.1.2.1 < e.2.1.1.1 + e.2.1.2.1)) = true := by
  decide

private lemma fig4_bip_all :
    fig4Arcs.all (fun e ↦
      !(e.2.2 == 0 || e.2.2 == 6 || e.2.2 == 7 || e.2.2 == 8 || e.2.2 == 9) ||
      ((e.1.1 != e.2.1.1) && (e.1.2 != e.2.1.2) &&
       (e.2.1 != (0, 0)) && (e.1 != (4, 5)))) = true := by
  decide

private lemma fig4_row_char {u v : Fig4V} {l : Fin 10} (hl : l = 3 ∨ l = 4 ∨ l = 5) :
    fig4Graph.Adj u v l ↔
      u.1.1 ∈ ({1, 2, 3} : Set (Fin 5)) ∧ v.1.1 = u.1.1 ∧
      ((l = 3 ∧ u.1.2 = 1 ∧ v.1.2 = 2) ∨
       (l = 4 ∧ u.1.2 = 2 ∧ v.1.2 = 3) ∨
       (l = 5 ∧ u.1.2 = 3 ∧ v.1.2 = 4)) := by
  constructor
  · intro huv
    have hmem := List.all_eq_true.mp fig4_row_arcs_all (u.1, v.1, l) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, and_assoc, or_assoc] at hmem
    rcases hmem with hnot | ⟨hu1, hu2, -, -, -, -, hr, hcase⟩
    · rcases hl with rfl | rfl | rfl <;> simp at hnot
    · refine ⟨?_, hr.symm, hcase⟩
      have : u.1.1 = 1 ∨ u.1.1 = 2 ∨ u.1.1 = 3 := by omega
      rcases this with h | h | h <;> simp [h]
  · rintro ⟨hu, hrv, hcase⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases u with ⟨⟨ur, uc⟩, hum⟩; rcases v with ⟨⟨vr, vc⟩, hvm⟩
    dsimp only at hu hrv hcase
    subst hrv
    rcases hu with rfl | rfl | rfl <;>
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [fig4Graph, fig4Arcs]

private lemma fig4_col_char {u v : Fig4V} {l : Fin 10} (hl : l = 1 ∨ l = 2) :
    fig4Graph.Adj u v l ↔
      u.1.2 ∈ ({1, 2, 3, 4} : Set (Fin 6)) ∧ v.1.2 = u.1.2 ∧
      ((l = 1 ∧ u.1.1 = 1 ∧ v.1.1 = 2) ∨
       (l = 2 ∧ u.1.1 = 2 ∧ v.1.1 = 3)) := by
  constructor
  · intro huv
    have hmem := List.all_eq_true.mp fig4_col_arcs_all (u.1, v.1, l) huv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, and_assoc] at hmem
    rcases hmem with hnot | ⟨-, -, -, -, hc1, hc2, hc, hcase⟩
    · rcases hl with rfl | rfl <;> simp at hnot
    · refine ⟨?_, hc.symm, hcase⟩
      have : u.1.2 = 1 ∨ u.1.2 = 2 ∨ u.1.2 = 3 ∨ u.1.2 = 4 := by omega
      rcases this with h | h | h | h <;> simp [h]
  · rintro ⟨hu, hcv, hcase⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases u with ⟨⟨ur, uc⟩, hum⟩; rcases v with ⟨⟨vr, vc⟩, hvm⟩
    dsimp only at hu hcv hcase
    subst hcv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [fig4Graph, fig4Arcs]

/-- The `3 × 4` aligned Cartesian block in the Figure 4 combined matrix graph. -/
def fig4CartBlock : AlignedCartesianBlock fig4Graph fig4Row fig4Col where
  rowIndices := {1, 2, 3}
  colIndices := {1, 2, 3, 4}
  rowIndices_nonempty := ⟨1, Or.inl rfl⟩
  colIndices_nonempty := ⟨1, Or.inl rfl⟩
  realizes i hi j hj := by
    have hm : fig4Mem (i, j) = true := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨⟨(i, j), hm⟩, rfl, rfl⟩
  rowLabels := {3, 4, 5}
  colLabels := {1, 2}
  labels_disjoint := by
    rw [Set.disjoint_left]; intro l hl1 hl2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl1 hl2
    rcases hl1 with rfl | rfl | rfl <;> rcases hl2 with hl2 | hl2 <;> simp_all
  label_mem_iff u v l := by
    constructor
    · intro hl huv
      have hmem := List.all_eq_true.mp fig4_row_arcs_all (u.1, v.1, l) huv
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, and_assoc] at hmem
      rcases hmem with hnot | ⟨hu1, hu2, hc1, hc2, hv1, hv2, hr, -⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
        rcases hl with rfl | rfl | rfl <;> simp at hnot
      · refine ⟨?_, ?_, ?_, hr⟩
        · have : u.1.1 = 1 ∨ u.1.1 = 2 ∨ u.1.1 = 3 := by omega
          rcases this with h | h | h <;> simp [fig4Row, h]
        · have : u.1.2 = 1 ∨ u.1.2 = 2 ∨ u.1.2 = 3 ∨ u.1.2 = 4 := by omega
          rcases this with h | h | h | h <;> simp [fig4Col, h]
        · have : v.1.2 = 1 ∨ v.1.2 = 2 ∨ v.1.2 = 3 ∨ v.1.2 = 4 := by omega
          rcases this with h | h | h | h <;> simp [fig4Col, h]
    · intro hl huv
      have hmem := List.all_eq_true.mp fig4_col_arcs_all (u.1, v.1, l) huv
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, and_assoc] at hmem
      rcases hmem with hnot | ⟨hu1, hu2, hv1, hv2, hc1, hc2, hc, -⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
        rcases hl with rfl | rfl <;> simp at hnot
      · refine ⟨?_, ?_, ?_, hc⟩
        · have : u.1.1 = 1 ∨ u.1.1 = 2 ∨ u.1.1 = 3 := by omega
          rcases this with h | h | h <;> simp [fig4Row, h]
        · have : v.1.1 = 1 ∨ v.1.1 = 2 ∨ v.1.1 = 3 := by omega
          rcases this with h | h | h <;> simp [fig4Row, h]
        · have : u.1.2 = 1 ∨ u.1.2 = 2 ∨ u.1.2 = 3 ∨ u.1.2 = 4 := by omega
          rcases this with h | h | h | h <;> simp [fig4Col, h]
  row_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hc₁ hc₂ := by
    rw [fig4_row_char hl, fig4_row_char hl]
    dsimp only [fig4Row] at hu₁ hu₂
    change v₁.1.1 = u₁.1.1 at hv₁
    change v₂.1.1 = u₂.1.1 at hv₂
    change u₁.1.2 = u₂.1.2 at hc₁
    change v₁.1.2 = v₂.1.2 at hc₂
    rw [hv₁, hv₂, hc₁, hc₂]
    simp only [hu₁, hu₂, true_and]
  col_aligned u₁ v₁ u₂ v₂ l hl hu₁ hv₁ hu₂ hv₂ hr₁ hr₂ := by
    rw [fig4_col_char hl, fig4_col_char hl]
    dsimp only [fig4Col] at hu₁ hu₂
    change v₁.1.2 = u₁.1.2 at hv₁
    change v₂.1.2 = u₂.1.2 at hv₂
    change u₁.1.1 = u₂.1.1 at hr₁
    change v₁.1.1 = v₂.1.1 at hr₂
    rw [hv₁, hv₂, hr₁, hr₂]
    simp only [hu₁, hu₂, true_and]

/-- Arc label assignment for the five bipartite parts in the Figure 4 graph. -/
@[expose] def fig4BipLbl : Fin 5 → Fin 10
  | 0 => 0 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9

private lemma fig4_singleton_isGrid (p : Fin 5 × Fin 6) (hm : fig4Mem p = true)
    {S : Set Fig4V} (hS : S = {v | v.1 = p}) : IsGrid fig4Row fig4Col S := by
  subst hS
  refine ⟨{p.1}, {p.2}, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩,
    fun _ hi _ hj ↦ ⟨⟨p, hm⟩, hi.symm, hj.symm⟩, ?_⟩
  ext v; simp [fig4Row, fig4Col, Prod.ext_iff]

private def fig4BipTail (s : Fin 5) : Set Fig4V :=
  match s with
  | 0 => {v | v.1 = (0, 0)}
  | 1 => {v | v.1 = (1, 1)}
  | 2 => {v | v.1 = (1, 2)}
  | 3 => {v | v.1 = (0, 0)}
  | 4 => {v | v.1 = (3, 3) ∨ v.1 = (3, 4)}

private def fig4BipHead (s : Fin 5) : Set Fig4V :=
  match s with
  | 0 => {v | (v.1.1 = 1 ∨ v.1.1 = 2) ∧ (v.1.2 = 1 ∨ v.1.2 = 2)}
  | 1 => {v | v.1 = (3, 2)}
  | 2 => {v | v.1 = (2, 4)}
  | 3 => {v | v.1 = (4, 5)}
  | 4 => {v | v.1 = (4, 5)}

/-- The five bipartite grid subgraphs outside the Cartesian block in Figure 4. -/
def fig4BipParts (s : Fin 5) : BipartiteGridSubgraph fig4Graph fig4Row fig4Col where
  label := fig4BipLbl s
  tailSet := fig4BipTail s
  headSet := fig4BipHead s
  tail_isGrid := by
    fin_cases s
    · exact fig4_singleton_isGrid (0, 0) rfl rfl
    · exact fig4_singleton_isGrid (1, 1) rfl rfl
    · exact fig4_singleton_isGrid (1, 2) rfl rfl
    · exact fig4_singleton_isGrid (0, 0) rfl rfl
    · refine ⟨{3}, {3, 4}, ⟨3, rfl⟩, ⟨3, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i rfl j (rfl | rfl)
        · exact ⟨⟨(3, 3), rfl⟩, rfl, rfl⟩
        · exact ⟨⟨(3, 4), rfl⟩, rfl, rfl⟩
      · ext v; simp [fig4BipTail, fig4Row, fig4Col, Prod.ext_iff]; tauto
  head_isGrid := by
    fin_cases s
    · refine ⟨{1, 2}, {1, 2}, ⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨⟨(1, 1), rfl⟩, rfl, rfl⟩
        · exact ⟨⟨(1, 2), rfl⟩, rfl, rfl⟩
        · exact ⟨⟨(2, 1), rfl⟩, rfl, rfl⟩
        · exact ⟨⟨(2, 2), rfl⟩, rfl, rfl⟩
      · ext v; simp [fig4BipHead, fig4Row, fig4Col]
    · exact fig4_singleton_isGrid (3, 2) rfl rfl
    · exact fig4_singleton_isGrid (2, 4) rfl rfl
    · exact fig4_singleton_isGrid (4, 5) rfl rfl
    · exact fig4_singleton_isGrid (4, 5) rfl rfl
  disjoint := by
    rw [Set.disjoint_left]
    fin_cases s <;> intro v hv1 hv2 <;>
      simp only [fig4BipTail, fig4BipHead, Set.mem_ofPred_eq] at hv1 hv2
    · rcases hv2 with ⟨h | h, _⟩ <;> rw [hv1] at h <;> cases h
    · rw [hv1] at hv2; cases hv2
    · rw [hv1] at hv2; cases hv2
    · rw [hv1] at hv2; cases hv2
    · rcases hv1 with h | h <;> rw [h] at hv2 <;> cases hv2
  adj_mem u v huv := by
    fin_cases s <;>
      · simp only [fig4Graph, fig4BipLbl, fig4Arcs, List.mem_cons, List.not_mem_nil, or_false,
          Prod.ext_iff] at huv
        rcases huv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h <;>
          first
          | exact False.elim (absurd h.2.2 (by decide))
          | exact ⟨by simp [fig4BipTail, Prod.ext_iff, h.1],
              by simp [fig4BipHead, Prod.ext_iff, h.2.1]⟩
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp only [fig4BipTail, fig4BipHead, Set.mem_ofPred_eq] at hu hv
    · rcases hv with ⟨hv1 | hv1, hv2 | hv2⟩
      · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv1, hv2])
      · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv1, hv2])
      · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv1, hv2])
      · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv1, hv2])
    · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv])
    · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv])
    · exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv])
    · rcases hu with hu | hu <;>
        exact (by simp [fig4Graph, fig4BipLbl, fig4Arcs, Prod.ext_iff, hu, hv])

lemma fig4CartBlock_maximal : fig4CartBlock.IsMaximal := by
  intro M' hV hA
  have h11 : (⟨(1, 1), rfl⟩ : Fig4V) ∈ M'.verts :=
    hV (⟨Or.inl rfl, Or.inl rfl⟩ : (⟨(1, 1), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)
  have hrows : M'.rowIndices = {1, 2, 3} := by
    refine subset_antisymm ?_ fun i hi ↦ ?_
    · intro i hi
      by_contra hni
      obtain ⟨w, hwr, hwc⟩ := M'.realizes i hi 1 h11.2
      change fig4Row w = i at hwr
      change fig4Col w = 1 at hwc
      rcases w with ⟨⟨r, c⟩, hm⟩
      dsimp only [fig4Row, fig4Col] at hwr hwc
      subst hwr; subst hwc
      fin_cases r <;> simp_all [fig4Mem]
    · rcases hi with rfl | rfl | rfl
      · exact h11.1
      · exact (hV (⟨Or.inr (Or.inl rfl), Or.inl rfl⟩ :
          (⟨(2, 1), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)).1
      · exact (hV (⟨Or.inr (Or.inr rfl), Or.inl rfl⟩ :
          (⟨(3, 1), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)).1
  have hcols : M'.colIndices = {1, 2, 3, 4} := by
    refine subset_antisymm ?_ fun j hj ↦ ?_
    · intro j hj
      by_contra hnj
      obtain ⟨w, hwr, hwc⟩ := M'.realizes 1 h11.1 j hj
      change fig4Row w = 1 at hwr
      change fig4Col w = j at hwc
      rcases w with ⟨⟨r, c⟩, hm⟩
      dsimp only [fig4Row, fig4Col] at hwr hwc
      subst hwr; subst hwc
      fin_cases c <;> simp_all [fig4Mem]
    · rcases hj with rfl | rfl | rfl | rfl
      · exact h11.2
      · exact (hV (⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩ :
          (⟨(1, 2), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)).2
      · exact (hV (⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩ :
          (⟨(1, 3), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)).2
      · exact (hV (⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩ :
          (⟨(1, 4), rfl⟩ : Fig4V) ∈ fig4CartBlock.verts)).2
  have hverts : M'.verts = fig4CartBlock.verts := by
    ext v
    change (fig4Row v ∈ M'.rowIndices ∧ fig4Col v ∈ M'.colIndices) ↔
      (fig4Row v ∈ fig4CartBlock.rowIndices ∧ fig4Col v ∈ fig4CartBlock.colIndices)
    rw [hrows, hcols]; rfl
  refine ⟨hverts, subset_antisymm ?_ hA⟩
  rintro ⟨u, v, l⟩ ⟨huv, hl⟩
  refine ⟨huv, ?_⟩
  by_contra hnl
  have hnl_cases : l = 0 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 := by
    fin_cases l <;> simp [fig4CartBlock] at hnl ⊢
  have hmem := List.all_eq_true.mp fig4_bip_all (u.1, v.1, l) huv
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
    and_assoc] at hmem
  rcases hmem with hnot | ⟨hru, hcu, -⟩
  · rcases hnl_cases with rfl | rfl | rfl | rfl | rfl <;> simp at hnot
  · rcases hl with hlr | hlc
    · exact hru ((M'.label_mem_iff u v l).1 hlr huv).2.2.2
    · exact hcu ((M'.label_mem_iff u v l).2 hlc huv).2.2.2

private lemma fig4_row_or_col_block (p : Fin 5 × Fin 6) (hm : fig4Mem p = true)
    (h : (p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) ∨ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4)) :
    (p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4) := by
  revert p hm h; decide

lemma fig4CartBlock_isolated : fig4CartBlock.IsIsolated := by
  rintro ⟨p, hm⟩ hp
  change p.1 ∈ ({1, 2, 3} : Set (Fin 5)) ∨ p.2 ∈ ({1, 2, 3, 4} : Set (Fin 6)) at hp
  change p.1 ∈ ({1, 2, 3} : Set (Fin 5)) ∧ p.2 ∈ ({1, 2, 3, 4} : Set (Fin 6))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  exact fig4_row_or_col_block p hm hp

private lemma fig4_ne_00_bounds {p : Fin 5 × Fin 6} (hm : fig4Mem p = true) (h0 : p ≠ (0, 0)) :
    0 < p.1.1 ∧ 0 < p.2.1 := by
  revert p hm h0; decide

private lemma fig4_ne_45_bounds {p : Fin 5 × Fin 6} (hm : fig4Mem p = true) (h4 : p ≠ (4, 5)) :
    p.1.1 < 4 ∧ p.2.1 < 5 := by
  revert p hm h4; decide

/-- Combined matrix graph decomposition structure on the 14-vertex example `fig4Graph`. -/
def fig4Matrix :
    CombinedMatrixGraph (I := Fin 5) (J := Fin 6) (ι_M := Unit) (ι_B := Fin 5) fig4Graph :=
  CombinedMatrixGraph.ofLists fig4Row fig4Col
    (fun u v h ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
    (fun _ ↦ fig4CartBlock) fig4BipParts
    (fun _ ↦ fig4CartBlock_maximal) (fun _ _ h ↦ absurd rfl h) (fun _ ↦ fig4CartBlock_isolated)
    (fun _ _ ↦ fig4CartBlock.labels_disjoint)
    (fun _ s ↦ by
      fin_cases s <;> dsimp [fig4BipParts, fig4BipLbl, fig4CartBlock] <;> decide)
    (fun u v l huv ↦ by
      fin_cases l
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨(), Or.inr (Or.inl rfl)⟩
      · exact Or.inl ⟨(), Or.inr (Or.inr rfl)⟩
      · exact Or.inl ⟨(), Or.inl (Or.inl rfl)⟩
      · exact Or.inl ⟨(), Or.inl (Or.inr (Or.inl rfl))⟩
      · exact Or.inl ⟨(), Or.inl (Or.inr (Or.inr rfl))⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩
      · exact Or.inr ⟨4, rfl⟩)
    (fun u v l ⟨s, hs⟩ huv ↦ by
      have hmem := List.all_eq_true.mp fig4_bip_all (u.1, v.1, l) huv
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
        and_assoc] at hmem
      rcases hmem with hnot | ⟨hru, hcu, -⟩
      · exfalso
        fin_cases s <;> subst hs <;> simp [fig4BipParts, fig4BipLbl] at hnot
      · exact ⟨hru, hcu⟩)
    [0, 1, 2, 3, 4] [0, 1, 2, 3, 4, 5]
    (fun ⟨⟨r, c⟩, _⟩ ↦ by fin_cases r <;> simp [fig4Row])
    (fun ⟨⟨r, c⟩, _⟩ ↦ by fin_cases c <;> simp [fig4Col])

/-- Decomposition of the 14-vertex combined matrix graph `fig4Graph` via `claim4`,
`theorem_7_vrspIn`, and `theorem_7_vrsp_of_phant_in`. -/
noncomputable def fig4_decomp :
    Iso fig4Graph ((intermProd (fig4Graph.contractSeq fig4Matrix.rowSlices)
      (fig4Graph.contractSeq fig4Matrix.colSlices)).induce
        (Set.range fun v : Fig4V ↦
          (Quotient.mk (overlapSetoid fig4Matrix.rowSlices) v,
            Quotient.mk (overlapSetoid fig4Matrix.colSlices) v))) ×
    Iso fig4Graph (vrspIn (fig4Graph.contractSeq fig4Matrix.rowSlices)
      (fig4Graph.contractSeq fig4Matrix.colSlices)) ×
    Iso fig4Graph (vrsp (fig4Graph.contractSeq fig4Matrix.rowSlices)
      (fig4Graph.contractSeq fig4Matrix.colSlices)) := by
  have hacyc : fig4Graph.IsAcyclic := isAcyclic_of_rank_lt_fig4 fig4Graph
    (fun v ↦ v.1.1.1 + v.1.2.1) fun u v l huv ↦ by
      have hmem := List.all_eq_true.mp fig4_rank_all (u.1, v.1, l) huv
      simpa using hmem
  have hsrc_uniq : ∀ v ∈ fig4Graph.sources, v.1 = (0, 0) := by
    intro v hv
    rcases v with ⟨⟨r, c⟩, hm⟩
    fin_cases r <;> fin_cases c <;> simp only [fig4Mem] at hm <;> cases hm
    · rfl
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(0, 0), rfl⟩ 0)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(0, 0), rfl⟩ 0)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(1, 2), rfl⟩ 4)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(1, 3), rfl⟩ 5)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(0, 0), rfl⟩ 0)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(0, 0), rfl⟩ 0)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(2, 2), rfl⟩ 4)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(1, 4), rfl⟩ 1)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(2, 1), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(2, 2), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(2, 3), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(2, 4), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sources_iff _).mp hv ⟨(0, 0), rfl⟩ 8)
  have hsnk_uniq : ∀ v ∈ fig4Graph.sinks, v.1 = (4, 5) := by
    intro v hv
    rcases v with ⟨⟨r, c⟩, hm⟩
    fin_cases r <;> fin_cases c <;> simp only [fig4Mem] at hm <;> cases hm
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(1, 1), rfl⟩ 0)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(2, 1), rfl⟩ 1)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(2, 2), rfl⟩ 1)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(2, 3), rfl⟩ 1)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(2, 4), rfl⟩ 1)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 1), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 2), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 3), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 4), rfl⟩ 2)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 2), rfl⟩ 3)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(3, 3), rfl⟩ 4)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(4, 5), rfl⟩ 9)
    · exact absurd (by simp [fig4Graph, fig4Arcs])
        ((fig4Graph.mem_sinks_iff _).mp hv ⟨(4, 5), rfl⟩ 9)
    · rfl
  have hbip_src : ∀ v ∈ fig4Graph.sources, ∀ s : Fin 5, ∀ x y : Fig4V,
      fig4Graph.Adj x y (fig4Matrix.bipParts s).label →
      fig4Matrix.row y ≠ fig4Matrix.row v ∧ fig4Matrix.col y ≠ fig4Matrix.col v := by
    intro v hv s x y hxy
    have hv0 := hsrc_uniq v hv
    change fig4Graph.Adj x y (fig4BipLbl s) at hxy
    have hmem := List.all_eq_true.mp fig4_bip_all (x.1, y.1, fig4BipLbl s) hxy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
      and_assoc] at hmem
    have hy0 : y.1 ≠ (0, 0) := by
      rcases hmem with hnot | ⟨_, _, hyne, _⟩
      · exfalso; fin_cases s <;> simp [fig4BipLbl] at hnot
      · exact hyne
    have hy1 := fig4_ne_00_bounds y.2 hy0
    change fig4Row y ≠ fig4Row v ∧ fig4Col y ≠ fig4Col v
    dsimp only [fig4Row, fig4Col]
    rw [hv0]
    exact ⟨fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega,
      fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
  have hbip_snk : ∀ v ∈ fig4Graph.sinks, ∀ s : Fin 5, ∀ x y : Fig4V,
      fig4Graph.Adj x y (fig4Matrix.bipParts s).label →
      fig4Matrix.row x ≠ fig4Matrix.row v ∧ fig4Matrix.col x ≠ fig4Matrix.col v := by
    intro v hv s x y hxy
    have hv4 := hsnk_uniq v hv
    change fig4Graph.Adj x y (fig4BipLbl s) at hxy
    have hmem := List.all_eq_true.mp fig4_bip_all (x.1, y.1, fig4BipLbl s) hxy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne,
      and_assoc] at hmem
    have hx4 : x.1 ≠ (4, 5) := by
      rcases hmem with hnot | ⟨_, _, _, hxne⟩
      · exfalso; fin_cases s <;> simp [fig4BipLbl] at hnot
      · exact hxne
    have hx3 := fig4_ne_45_bounds x.2 hx4
    change fig4Row x ≠ fig4Row v ∧ fig4Col x ≠ fig4Col v
    dsimp only [fig4Row, fig4Col]
    rw [hv4]
    exact ⟨fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega,
      fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
  have hrow_surj : ∀ i : Fin 5, i ∈ Set.range fig4Matrix.row := fun i ↦ by
    fin_cases i
    · exact ⟨⟨(0, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(2, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(3, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(4, 5), rfl⟩, rfl⟩
  have hcol_surj : ∀ j : Fin 6, j ∈ Set.range fig4Matrix.col := fun j ↦ by
    fin_cases j
    · exact ⟨⟨(0, 0), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 1), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 2), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 3), rfl⟩, rfl⟩
    · exact ⟨⟨(1, 4), rfl⟩, rfl⟩
    · exact ⟨⟨(4, 5), rfl⟩, rfl⟩
  have hrow_in : ∀ i : Fin 5, i ≠ 0 →
      ∃ r, (coordQuotient fig4Graph fig4Matrix.row).HasEdge r ⟨i, hrow_surj i⟩ := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨⟨0, hrow_surj 0⟩, 0, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(1, 1), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨0, hrow_surj 0⟩, 0, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(2, 1), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨2, hrow_surj 2⟩, 2, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(2, 1), rfl⟩, ⟨(3, 1), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨0, hrow_surj 0⟩, 8, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(4, 5), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
  have hcol_in : ∀ j : Fin 6, j ≠ 0 →
      ∃ r, (coordQuotient fig4Graph fig4Matrix.col).HasEdge r ⟨j, hcol_surj j⟩ := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨⟨0, hcol_surj 0⟩, 0, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(1, 1), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨0, hcol_surj 0⟩, 0, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(1, 2), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨2, hcol_surj 2⟩, 4, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(1, 2), rfl⟩, ⟨(1, 3), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨3, hcol_surj 3⟩, 5, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(1, 3), rfl⟩, ⟨(1, 4), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
    · exact ⟨⟨0, hcol_surj 0⟩, 8, fun h ↦ absurd (congrArg Subtype.val h) (by simp),
        ⟨(0, 0), rfl⟩, ⟨(4, 5), rfl⟩, rfl, rfl, by simp [fig4Graph, fig4Arcs]⟩
  have hphant_in : ∀ p ∉ Set.range fig4Matrix.coordPair,
      ∃ q, (cartesianProd (coordQuotient fig4Graph fig4Matrix.row)
        (coordQuotient fig4Graph fig4Matrix.col)).HasEdge q p := by
    rintro ⟨⟨i, hi_mem⟩, ⟨j, hj_mem⟩⟩ hpZ
    by_cases hi : i = 0
    · subst hi
      have hj0 : j ≠ 0 := by
        intro hj
        subst hj
        exact hpZ ⟨⟨(0, 0), rfl⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
      obtain ⟨r, l, hr⟩ := hcol_in j hj0
      refine ⟨(⟨0, hi_mem⟩, r), l, Or.inr ⟨rfl, ?_⟩⟩
      simpa using hr
    · obtain ⟨r, l, hr⟩ := hrow_in i hi
      refine ⟨(r, ⟨j, hj_mem⟩), l, Or.inl ⟨?_, rfl⟩⟩
      simpa using hr
  exact ⟨claim4 hacyc fig4Matrix, theorem_7_vrspIn hacyc fig4Matrix hbip_src hphant_in,
    theorem_7_vrsp_of_phant_in hacyc fig4Matrix hbip_src hbip_snk hphant_in⟩

end Figure4Example

end Papers.arxiv_2105_10828
