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
# Counterexamples for Bipartite Matrix Decompositions (Same-Row and Source Uniformity)

This module formalizes two compiling Lean 4 counterexamples on genuine `LabelledDigraph` and
`BipartiteMatrixGraph` carriers for Section 5 (Theorem 3, and Claim 1) of `arXiv:2105.10828`:
- `thm5_same_row_counterexample`: banning same-row/same-column arcs only inside each `X_a` and
  `X_b` (line 2104) rather than globally across `B(X_a, X_b)` allows a single same-row arc
  `(0, 0) →₀ (0, 2)` on an 8-vertex graph satisfying acyclicity, no isolated vertices,
  `SliceFiberConnected`, source/sink uniformity, pairwise grid intersections, and no intra-part
  arcs, yet Claim 1 and Theorem 3 fail under both `vrspIn` and `vrsp`;
- `thm5_non_unif_source_counterexample`: omitting row/column source uniformity breaks Theorem 3
  under both `vrsp` (`3 ≠ 4` vertices) and `vrspIn` (which retains an isolated vertex `(0, 1)`).

## Main declarations

- `errSameRowG`, `errSameRowParts`, `thm5_same_row_counterexample`
- `errNonUnifG`, `errNonUnifMatrix`, `thm5_non_unif_source_counterexample`

## Source correspondence

- `threenewgraphdecomposition.tex` (lines 2099–2180).

## Formalization Notes

Corresponding entries are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Helpers

private lemma isAcyclic_of_rank_lt_bip {V L : Type*} (G : LabelledDigraph V L)
    (rank : V → ℕ) (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

private lemma iso_arc_label_ncard_eq_bip {V₁ V₂ L : Type*} [Finite V₁] [Finite V₂]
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

end Helpers

section SameRowErratum

/-- Explicit arc list for the same-row bipartite counterexample `errSameRowG`. -/
@[expose] def errSameRowArcs : List (Fin 8 × Fin 8 × Fin 5) :=
  [ (1, 5, 0),
    (0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1),
    (2, 7, 2), (4, 7, 2), (5, 7, 2), (6, 7, 2),
    (0, 2, 3), (0, 4, 3), (0, 5, 3), (0, 6, 3),
    (1, 7, 4), (2, 7, 4), (3, 7, 4), (4, 7, 4) ]

/-- An 8-vertex acyclic connected graph containing a single same-row arc `(1, 5, 0)` between
singleton grids `{(0, 0)}` and `{(0, 2)}` (zero intra-grid arcs). -/
@[expose] def errSameRowG : LabelledDigraph (Fin 8) (Fin 5) where
  Adj u v l := (u, v, l) ∈ errSameRowArcs

/-- Matrix coordinates for the 8 vertices of `errSameRowG`. -/
@[expose] def errSameRowCoord : Fin 8 → Fin 4 × Fin 5
  | 0 => (3, 4) | 1 => (0, 0) | 2 => (0, 1) | 3 => (1, 0)
  | 4 => (1, 1) | 5 => (0, 2) | 6 => (1, 2) | 7 => (2, 3)

/-- Matrix row projection for `errSameRowG`. -/
@[expose] def errSameRow (v : Fin 8) : Fin 4 := (errSameRowCoord v).1

/-- Matrix column projection for `errSameRowG`. -/
@[expose] def errSameCol (v : Fin 8) : Fin 5 := (errSameRowCoord v).2

private def errSameRowRank : Fin 8 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3

private lemma errSameRow_rank_all :
    errSameRowArcs.all (fun e ↦ decide (errSameRowRank e.1 < errSameRowRank e.2.1)) = true := by
  decide

private lemma errSameRow_l0_all :
    errSameRowArcs.all (fun e ↦ !(e.2.2 == 0) || (e.1 == 1 && e.2.1 == 5)) = true := by
  decide

private lemma errSameRow_ne_all :
    errSameRowArcs.all (fun e ↦
      (e.2.2 == 0) ||
        ((errSameRow e.1 != errSameRow e.2.1) && (errSameCol e.1 != errSameCol e.2.1))) =
      true := by
  decide

private lemma errSameRow_singleton_isGrid (v : Fin 8) :
    IsGrid errSameRow errSameCol {v} := by
  refine ⟨{errSameRow v}, {errSameCol v}, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun _ hi _ hj ↦ ⟨v, hi.symm, hj.symm⟩, ?_⟩
  ext w; fin_cases v <;> fin_cases w <;> simp [errSameRow, errSameCol, errSameRowCoord]

private def errSameRowTail : Fin 5 → Set (Fin 8)
  | 0 => {1} | 1 => {0} | 2 => {2, 4, 5, 6} | 3 => {0} | 4 => {1, 2, 3, 4}

private def errSameRowHead : Fin 5 → Set (Fin 8)
  | 0 => {5} | 1 => {1, 2, 3, 4} | 2 => {7} | 3 => {2, 4, 5, 6} | 4 => {7}

/-- Explicit `BipartiteGridSubgraph` decomposition of `errSameRowG`: every part is a valid
rectangular vertex grid, all labels are distinct, and no arc has both ends in the same part. -/
def errSameRowParts (s : Fin 5) :
    BipartiteGridSubgraph errSameRowG errSameRow errSameCol where
  label := s
  tailSet := errSameRowTail s
  headSet := errSameRowHead s
  tail_isGrid := by
    fin_cases s
    · exact errSameRow_singleton_isGrid 1
    · exact errSameRow_singleton_isGrid 0
    · refine ⟨{0, 1}, {1, 2}, ⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
        · exact ⟨6, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errSameRowTail, errSameRow, errSameCol, errSameRowCoord]
    · exact errSameRow_singleton_isGrid 0
    · refine ⟨{0, 1}, {0, 1}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errSameRowTail, errSameRow, errSameCol, errSameRowCoord]
  head_isGrid := by
    fin_cases s
    · exact errSameRow_singleton_isGrid 5
    · refine ⟨{0, 1}, {0, 1}, ⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errSameRowHead, errSameRow, errSameCol, errSameRowCoord]
    · exact errSameRow_singleton_isGrid 7
    · refine ⟨{0, 1}, {1, 2}, ⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ?_, ?_⟩
      · rintro i (rfl | rfl) j (rfl | rfl)
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨5, rfl, rfl⟩
        · exact ⟨4, rfl, rfl⟩
        · exact ⟨6, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errSameRowHead, errSameRow, errSameCol, errSameRowCoord]
    · exact errSameRow_singleton_isGrid 7
  disjoint := by
    rw [Set.disjoint_left]; fin_cases s <;> intro x hx hy <;>
      simp only [errSameRowTail, errSameRowHead, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy <;>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with hy | hy | hy | hy <;> simp_all
  adj_mem u v huv := by
    simp only [errSameRowG, errSameRowArcs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at huv
    rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [errSameRowTail, errSameRowHead]
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp only [errSameRowTail, errSameRowHead, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv <;>
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [errSameRowG, errSameRowArcs]

/-- Explicit list of row grid slices for `errSameRowG`. -/
@[expose] def errSameRowSlices : List (Set (Fin 8)) :=
  [{0}, {1, 2}, {2, 5}, {3, 4}, {4, 6}, {7}]

/-- Explicit list of column grid slices for `errSameRowG`. -/
@[expose] def errSameColSlices : List (Set (Fin 8)) :=
  [{0}, {1, 3}, {2, 4}, {5, 6}, {7}]

private lemma errSameRow_mem_row (s : Set (Fin 8)) (hs : s ∈ errSameRowSlices) :
    ∃ i : Fin 4, ∀ v ∈ s, errSameRow v = i := by
  simp only [errSameRowSlices, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, fun v hv ↦ by subst hv; rfl⟩
  · exact ⟨0, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨0, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨1, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨1, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨2, fun v hv ↦ by subst hv; rfl⟩

private lemma errSameRow_mem_col (s : Set (Fin 8)) (hs : s ∈ errSameColSlices) :
    ∃ j : Fin 5, ∀ v ∈ s, errSameCol v = j := by
  simp only [errSameColSlices, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨4, fun v hv ↦ by subst hv; rfl⟩
  · exact ⟨0, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨1, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨2, fun v hv ↦ by rcases hv with rfl | rfl <;> rfl⟩
  · exact ⟨3, fun v hv ↦ by subst hv; rfl⟩

private lemma errSameRow_overlap_row (u v : Fin 8) (heq : errSameRow u = errSameRow v) :
    OverlapRel errSameRowSlices u v := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact EqvGen.refl _
    | exact EqvGen.rel _ _ ⟨{1, 2}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{1, 2}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.rel _ _ ⟨{2, 5}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{2, 5}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.rel _ _ ⟨{3, 4}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{3, 4}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.rel _ _ ⟨{4, 6}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{4, 6}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.trans _ 2 _
        (EqvGen.rel _ _ ⟨{1, 2}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩)
        (EqvGen.rel _ _ ⟨{2, 5}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩)
    | exact EqvGen.trans _ 2 _
        (EqvGen.rel _ _ ⟨{2, 5}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩)
        (EqvGen.rel _ _ ⟨{1, 2}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩)
    | exact EqvGen.trans _ 4 _
        (EqvGen.rel _ _ ⟨{3, 4}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩)
        (EqvGen.rel _ _ ⟨{4, 6}, by simp [errSameRowSlices], Or.inl rfl, Or.inr rfl⟩)
    | exact EqvGen.trans _ 4 _
        (EqvGen.rel _ _ ⟨{4, 6}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩)
        (EqvGen.rel _ _ ⟨{3, 4}, by simp [errSameRowSlices], Or.inr rfl, Or.inl rfl⟩)
    | exact absurd heq (by decide)

private lemma errSameRow_overlap_col (u v : Fin 8) (heq : errSameCol u = errSameCol v) :
    OverlapRel errSameColSlices u v := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact EqvGen.refl _
    | exact EqvGen.rel _ _ ⟨{1, 3}, by simp [errSameColSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{1, 3}, by simp [errSameColSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.rel _ _ ⟨{2, 4}, by simp [errSameColSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{2, 4}, by simp [errSameColSlices], Or.inr rfl, Or.inl rfl⟩
    | exact EqvGen.rel _ _ ⟨{5, 6}, by simp [errSameColSlices], Or.inl rfl, Or.inr rfl⟩
    | exact EqvGen.rel _ _ ⟨{5, 6}, by simp [errSameColSlices], Or.inr rfl, Or.inl rfl⟩
    | exact absurd heq (by decide)

/-- `errSameRowG` is acyclic, has no isolated vertices, satisfies source/sink uniformity and has no
intra-part arcs, yet fails under `induce Z`, `vrspIn`, and `vrsp` because `(1, 5, 0)` duplicates
at `(3, 6, 0)`. -/
theorem thm5_same_row_counterexample :
    errSameRowG.IsAcyclic ∧
    (∀ v : Fin 8, ¬ (v ∈ errSameRowG.sources ∧ v ∈ errSameRowG.sinks)) ∧
    (∀ s : Fin 5, ∀ u v l, errSameRowG.Adj u v l →
      ¬ (u ∈ (errSameRowParts s).tailSet ∧ v ∈ (errSameRowParts s).tailSet) ∧
      ¬ (u ∈ (errSameRowParts s).headSet ∧ v ∈ (errSameRowParts s).headSet)) ∧
    (∀ v ∈ errSameRowG.sources,
      (∀ u, errSameRow u = errSameRow v → u ∈ errSameRowG.sources) ∧
      (∀ u, errSameCol u = errSameCol v → u ∈ errSameRowG.sources)) ∧
    (∀ v ∈ errSameRowG.sinks,
      (∀ u, errSameRow u = errSameRow v → u ∈ errSameRowG.sinks) ∧
      (∀ u, errSameCol u = errSameCol v → u ∈ errSameRowG.sinks)) ∧
    IsEmpty (Iso errSameRowG ((intermProd (errSameRowG.contractSeq errSameRowSlices)
      (errSameRowG.contractSeq errSameColSlices)).induce
        (Set.range fun v : Fin 8 ↦
          (Quotient.mk (overlapSetoid errSameRowSlices) v,
            Quotient.mk (overlapSetoid errSameColSlices) v)))) ∧
    IsEmpty (Iso errSameRowG (vrspIn (errSameRowG.contractSeq errSameRowSlices)
      (errSameRowG.contractSeq errSameColSlices))) ∧
    IsEmpty (Iso errSameRowG (vrsp (errSameRowG.contractSeq errSameRowSlices)
      (errSameRowG.contractSeq errSameColSlices))) := by
  have hacyc : errSameRowG.IsAcyclic := isAcyclic_of_rank_lt_bip errSameRowG errSameRowRank
    fun u v l huv ↦ by
      have h := List.all_eq_true.mp errSameRow_rank_all (u, v, l) huv
      simpa using h
  have hno_iso : ∀ v : Fin 8, ¬ (v ∈ errSameRowG.sources ∧ v ∈ errSameRowG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (errSameRowG.mem_sinks_iff 0).mp hsn 1 1 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 1).mp hs 0 1 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 2).mp hs 0 1 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 3).mp hs 0 1 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 4).mp hs 0 1 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 5).mp hs 1 0 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 6).mp hs 0 3 (by simp [errSameRowG, errSameRowArcs])
    · exact (errSameRowG.mem_sources_iff 7).mp hs 2 2 (by simp [errSameRowG, errSameRowArcs])
  have hno_intra : ∀ s : Fin 5, ∀ u v l, errSameRowG.Adj u v l →
      ¬ (u ∈ (errSameRowParts s).tailSet ∧ v ∈ (errSameRowParts s).tailSet) ∧
      ¬ (u ∈ (errSameRowParts s).headSet ∧ v ∈ (errSameRowParts s).headSet) := by
    intro s u v l huv
    have hrank : errSameRowRank u < errSameRowRank v := by
      have h := List.all_eq_true.mp errSameRow_rank_all (u, v, l) huv
      simpa using h
    have hUV : ∀ {a b : Fin 8}, errSameRowG.Adj a b l → errSameRowRank a ≠ errSameRowRank b :=
      fun hadj heq ↦ by
        have h := List.all_eq_true.mp errSameRow_rank_all (_, _, l) hadj
        simp only [decide_eq_true_eq] at h
        omega
    fin_cases s
    · refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · cases hu; cases hv; exact hUV huv rfl
      · cases hu; cases hv; exact hUV huv rfl
    · refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · cases hu; cases hv; exact hUV huv rfl
      · simp only [errSameRowParts, errSameRowHead, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          exact hUV huv rfl
    · refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · simp only [errSameRowParts, errSameRowTail, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first
          | exact hUV huv rfl
          | exact absurd huv (by simp [errSameRowG, errSameRowArcs])
      · cases hu; cases hv; exact hUV huv rfl
    · refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · cases hu; cases hv; exact hUV huv rfl
      · simp only [errSameRowParts, errSameRowHead, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first
          | exact hUV huv rfl
          | exact absurd huv (by simp [errSameRowG, errSameRowArcs])
    · refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · simp only [errSameRowParts, errSameRowTail, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          exact hUV huv rfl
      · cases hu; cases hv; exact hUV huv rfl
  have hsrc_uniq : ∀ v ∈ errSameRowG.sources, v = 0 := fun v hv ↦ by
    fin_cases v
    · rfl
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 1).mp hv 0 1)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 2).mp hv 0 1)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 3).mp hv 0 1)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 4).mp hv 0 1)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 5).mp hv 1 0)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 6).mp hv 0 3)
    · exact absurd (by simp [errSameRowG, errSameRowArcs])
        ((errSameRowG.mem_sources_iff 7).mp hv 2 2)
  have hsnk_uniq : ∀ v ∈ errSameRowG.sinks, v = 7 := fun v hv ↦ by
    fin_cases v
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 0).mp hv 1 1)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 1).mp hv 5 0)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 2).mp hv 7 2)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 3).mp hv 7 4)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 4).mp hv 7 2)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 5).mp hv 7 2)
    · exact absurd (by simp [errSameRowG, errSameRowArcs]) ((errSameRowG.mem_sinks_iff 6).mp hv 7 2)
    · rfl
  have hsrc_unif : ∀ v ∈ errSameRowG.sources,
      (∀ u, errSameRow u = errSameRow v → u ∈ errSameRowG.sources) ∧
      (∀ u, errSameCol u = errSameCol v → u ∈ errSameRowG.sources) := by
    intro v hv; obtain rfl := hsrc_uniq v hv
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hu0 : u = 0 := by fin_cases u <;> simp [errSameRow, errSameRowCoord] at hu; rfl
      subst hu0; exact hv
    · have hu0 : u = 0 := by fin_cases u <;> simp [errSameCol, errSameRowCoord] at hu; rfl
      subst hu0; exact hv
  have hsnk_unif : ∀ v ∈ errSameRowG.sinks,
      (∀ u, errSameRow u = errSameRow v → u ∈ errSameRowG.sinks) ∧
      (∀ u, errSameCol u = errSameCol v → u ∈ errSameRowG.sinks) := by
    intro v hv; obtain rfl := hsnk_uniq v hv
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hu7 : u = 7 := by fin_cases u <;> simp [errSameRow, errSameRowCoord] at hu; rfl
      subst hu7; exact hv
    · have hu7 : u = 7 := by fin_cases u <;> simp [errSameCol, errSameRowCoord] at hu; rfl
      subst hu7; exact hv
  let H := coordQuotient errSameRowG errSameRow
  let K := coordQuotient errSameRowG errSameCol
  let pair : Fin 8 → Set.range errSameRow × Set.range errSameCol := fun v ↦
    (⟨errSameRow v, v, rfl⟩, ⟨errSameCol v, v, rfl⟩)
  let Z : Set (Set.range errSameRow × Set.range errSameCol) := Set.range pair
  have h0nH : 0 ∉ H.labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    simp only [errSameRowG, errSameRowArcs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at hxy
    rcases hxy with ⟨rfl, rfl, _⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact hne (Subtype.ext (hx.symm.trans ((by decide : errSameRow 1 = errSameRow 5).trans hy)))
    all_goals cases h
  have h05_K : K.Adj (pair 1).2 (pair 5).2 0 :=
    ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 1, 5, rfl, rfl,
      by simp [errSameRowG, errSameRowArcs]⟩
  have hadj0_15 : (intermProd H K).Adj (pair 1) (pair 5) 0 := Or.inr (Or.inl ⟨rfl, h05_K, h0nH⟩)
  have hadj0_36 : (intermProd H K).Adj (pair 3) (pair 6) 0 := Or.inr (Or.inl ⟨rfl, h05_K, h0nH⟩)
  have hZ_vrsp : Z ⊆ vrspSet H K := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
    · by_cases hv0 : v = 0
      · subst hv0; exfalso
        obtain ⟨q, hbox⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩
        · have hx' : errSameRow y = 3 := hy
          have hy0 : y = 0 := by fin_cases y <;> simp [errSameRow, errSameRowCoord] at hx'; rfl
          subst hy0; simp [errSameRowG, errSameRowArcs] at hxy
        · have hx' : errSameCol y = 4 := hy
          have hy0 : y = 0 := by fin_cases y <;> simp [errSameCol, errSameRowCoord] at hx'; rfl
          subst hy0; simp [errSameRowG, errSameRowArcs] at hxy
      · have hns : v ∉ errSameRowG.sources := fun hs ↦ hv0 (hsrc_uniq v hs)
        obtain ⟨u, l, huv⟩ := (errSameRowG.notMem_sources_iff v).mp hns
        refine ⟨pair u, ⟨u, rfl⟩, l, ?_⟩
        by_cases hl0 : l = 0
        · subst hl0
          have hm := List.all_eq_true.mp errSameRow_l0_all (u, v, 0) huv
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
          rcases hm with hnot | ⟨rfl, rfl⟩
          · simp at hnot
          · exact hadj0_15
        · have hm := List.all_eq_true.mp errSameRow_ne_all (u, v, l) huv
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
          rcases hm with rfl | ⟨hne_r, hne_c⟩
          · exact absurd rfl hl0
          · exact Or.inr (Or.inr
              ⟨⟨fun h ↦ hne_r (congrArg Subtype.val h), u, v, rfl, rfl, huv⟩,
               ⟨fun h ↦ hne_c (congrArg Subtype.val h), u, v, rfl, rfl, huv⟩⟩)
    · by_cases hv7 : v = 7
      · subst hv7; exfalso
        obtain ⟨q, hbox⟩ := hbox
        rw [cartesianProd_hasEdge_iff] at hbox
        rcases hbox with ⟨⟨l, -, x, y, hx, -, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, hx, -, hxy⟩⟩
        · have hx' : errSameRow x = 2 := hx
          have hx7 : x = 7 := by fin_cases x <;> simp [errSameRow, errSameRowCoord] at hx'; rfl
          subst hx7; simp [errSameRowG, errSameRowArcs] at hxy
        · have hx' : errSameCol x = 3 := hx
          have hx7 : x = 7 := by fin_cases x <;> simp [errSameCol, errSameRowCoord] at hx'; rfl
          subst hx7; simp [errSameRowG, errSameRowArcs] at hxy
      · have hns : v ∉ errSameRowG.sinks := fun hs ↦ hv7 (hsnk_uniq v hs)
        obtain ⟨w, l, hvw⟩ := (errSameRowG.notMem_sinks_iff v).mp hns
        refine ⟨pair w, ⟨w, rfl⟩, l, ?_⟩
        by_cases hl0 : l = 0
        · subst hl0
          have hm := List.all_eq_true.mp errSameRow_l0_all (v, w, 0) hvw
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hm
          rcases hm with hnot | ⟨rfl, rfl⟩
          · simp at hnot
          · exact hadj0_15
        · have hm := List.all_eq_true.mp errSameRow_ne_all (v, w, l) hvw
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
          rcases hm with rfl | ⟨hne_r, hne_c⟩
          · exact absurd rfl hl0
          · exact Or.inr (Or.inr
              ⟨⟨fun h ↦ hne_r (congrArg Subtype.val h), v, w, rfl, rfl, hvw⟩,
               ⟨fun h ↦ hne_c (congrArg Subtype.val h), v, w, rfl, rfl, hvw⟩⟩)
  have hG_cnt0 : {e : errSameRowG.arcSet | e.1.2.2 = 0}.ncard = 1 := by
    have hset : {e : errSameRowG.arcSet | e.1.2.2 = 0} =
        {⟨(1, 5, 0), by simp [errSameRowG, errSameRowArcs]⟩} := by
      ext ⟨⟨u, v, l⟩, huv⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff]
      constructor
      · rintro rfl
        fin_cases u <;> fin_cases v <;> simp [errSameRowG, errSameRowArcs] at huv
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    rw [hset, Set.ncard_singleton]
  have htwo : ∀ (S : Set (Set.range errSameRow × Set.range errSameCol)),
      Z ⊆ S → 2 ≤ {e : ((intermProd H K).induce S).arcSet | e.1.2.2 = 0}.ncard := by
    intro S hZS
    have hp1 : pair 1 ∈ S := hZS ⟨1, rfl⟩
    have hp5 : pair 5 ∈ S := hZS ⟨5, rfl⟩
    have hp3 : pair 3 ∈ S := hZS ⟨3, rfl⟩
    have hp6 : pair 6 ∈ S := hZS ⟨6, rfl⟩
    let e₁ : ((intermProd H K).induce S).arcSet := ⟨(⟨pair 1, hp1⟩, ⟨pair 5, hp5⟩, 0), hadj0_15⟩
    let e₂ : ((intermProd H K).induce S).arcSet := ⟨(⟨pair 3, hp3⟩, ⟨pair 6, hp6⟩, 0), hadj0_36⟩
    have hne_e : e₁ ≠ e₂ := fun h ↦ by
      have hr := congrArg (fun x ↦ x.1.1.1.1.1) h
      simp [e₁, e₂, pair, errSameRow, errSameRowCoord] at hr
    have hpair_sub : ({e₁, e₂} : Set ((intermProd H K).induce S).arcSet) ⊆
        {e | e.1.2.2 = 0} := by
      rintro e (rfl | rfl) <;> rfl
    have hfin : Finite S := Subtype.finite
    rw [← Set.ncard_pair hne_e]
    exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)
  let hrowIso := contractSeqIsoCoordQuotient errSameRowG errSameRowSlices errSameRow
    (overlapRel_iff_coord_eq errSameRow errSameRow_mem_row errSameRow_overlap_row)
  let hcolIso := contractSeqIsoCoordQuotient errSameRowG errSameColSlices errSameCol
    (overlapRel_iff_coord_eq errSameCol errSameRow_mem_col errSameRow_overlap_col)
  refine ⟨hacyc, hno_iso, hno_intra, hsrc_unif, hsnk_unif, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · let ψ := intermProdCongr hrowIso hcolIso
    let Zs := Set.range fun v : Fin 8 ↦
      (Quotient.mk (overlapSetoid errSameRowSlices) v,
        Quotient.mk (overlapSetoid errSameColSlices) v)
    have hpair : ∀ v : Fin 8,
        ψ.toEquiv (Quotient.mk (overlapSetoid errSameRowSlices) v,
          Quotient.mk (overlapSetoid errSameColSlices) v) = pair v := fun v ↦ by
      simp only [ψ, intermProdCongr_apply, hrowIso, hcolIso, contractSeqIsoCoordQuotient_apply]
      rfl
    have himg : ψ.toEquiv '' Zs = Z := by
      ext p
      simp only [Set.mem_image, Zs, Z, Set.mem_range]
      constructor
      · rintro ⟨q, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, (hpair v).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨_, ⟨v, rfl⟩, hpair v⟩
    let eZ : Zs ≃ Z :=
      { toFun := fun p ↦ ⟨ψ.toEquiv p.1, himg ▸ ⟨p.1, p.2, rfl⟩⟩
        invFun := fun q ↦ ⟨ψ.toEquiv.symm q.1, by
          have hq : q.1 ∈ ψ.toEquiv '' Zs := himg.symm ▸ q.2
          obtain ⟨x, hx, hxeq⟩ := hq
          exact (ψ.toEquiv.symm_apply_eq.mpr hxeq.symm) ▸ hx⟩
        left_inv := fun p ↦ Subtype.ext (ψ.toEquiv.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (ψ.toEquiv.apply_symm_apply q.1) }
    let φZ : Iso ((intermProd (errSameRowG.contractSeq errSameRowSlices)
        (errSameRowG.contractSeq errSameColSlices)).induce Zs) ((intermProd H K).induce Z) :=
      { toEquiv := eZ
        map_adj_iff := fun u v l ↦ by
          simp only [LabelledDigraph.induce_adj, eZ]
          exact ψ.map_adj_iff u.1 v.1 l }
    have hcnt := iso_arc_label_ncard_eq_bip (φ.trans φZ) 0
    have h2' := htwo Z Subset.rfl
    rw [hG_cnt0] at hcnt
    exact absurd (h2'.trans_eq hcnt.symm) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_bip (φ.trans (vrspInCongr hrowIso hcolIso)) 0
    have h2' := htwo (vrspInSet H K) (hZ_vrsp.trans (vrspSet_subset_vrspInSet H K))
    rw [hG_cnt0] at hcnt
    exact absurd (h2'.trans_eq hcnt.symm) (by decide)
  · have hcnt := iso_arc_label_ncard_eq_bip (φ.trans (vrspCongr hrowIso hcolIso)) 0
    have h2' := htwo (vrspSet H K) hZ_vrsp
    rw [hG_cnt0] at hcnt
    exact absurd (h2'.trans_eq hcnt.symm) (by decide)

end SameRowErratum

section NonUnifSourceErratum

/-- A 4-vertex acyclic connected bipartite matrix graph (`0 →₀ 2`, `1 →₁ 3`, `2 →₁ 3`) failing
row source uniformity (`1 = (1, 1)` is a source, `2 = (1, 2)` is not). -/
@[expose] def errNonUnifG : LabelledDigraph (Fin 4) (Fin 2) where
  Adj u v l := (u = 0 ∧ v = 2 ∧ l = 0) ∨ (u = 1 ∧ v = 3 ∧ l = 1) ∨ (u = 2 ∧ v = 3 ∧ l = 1)

/-- Matrix row projection for the non-uniform-source counterexample `errNonUnifG`. -/
@[expose] def errNonUnifRow : Fin 4 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2

/-- Matrix column projection for the non-uniform-source counterexample `errNonUnifG`. -/
@[expose] def errNonUnifCol : Fin 4 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

private def errNonUnifParts (s : Fin 2) :
    BipartiteGridSubgraph errNonUnifG errNonUnifRow errNonUnifCol where
  label := s
  tailSet := match s with | 0 => {0} | 1 => {1, 2}
  headSet := match s with | 0 => {2} | 1 => {3}
  tail_isGrid := by
    fin_cases s
    · refine ⟨{0}, {0}, ⟨0, rfl⟩, ⟨0, rfl⟩,
        fun _ hi _ hj ↦ ⟨0, by cases hi; rfl, by cases hj; rfl⟩, ?_⟩
      ext v; fin_cases v <;> simp [errNonUnifRow, errNonUnifCol]
    · refine ⟨{1}, {1, 2}, ⟨1, rfl⟩, ⟨1, Or.inl rfl⟩, ?_, ?_⟩
      · rintro _ rfl j (rfl | rfl)
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errNonUnifRow, errNonUnifCol]
  head_isGrid := by
    fin_cases s
    · refine ⟨{1}, {2}, ⟨1, rfl⟩, ⟨2, rfl⟩,
        fun _ hi _ hj ↦ ⟨2, by cases hi; rfl, by cases hj; rfl⟩, ?_⟩
      ext v; fin_cases v <;> simp [errNonUnifRow, errNonUnifCol]
    · refine ⟨{2}, {3}, ⟨2, rfl⟩, ⟨3, rfl⟩,
        fun _ hi _ hj ↦ ⟨3, by cases hi; rfl, by cases hj; rfl⟩, ?_⟩
      ext v; fin_cases v <;> simp [errNonUnifRow, errNonUnifCol]
  disjoint := by
    rw [Set.disjoint_left]
    fin_cases s <;> intro x hx hy <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy <;>
      rcases hx with rfl | rfl <;> cases hy
  adj_mem u v huv := by
    fin_cases s <;> fin_cases u <;> fin_cases v <;> simp [errNonUnifG] at huv ⊢
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;>
      rcases hu with rfl | rfl <;> cases hv <;> simp [errNonUnifG]

private lemma errSlice_const_bip {V K : Type*} (coord : V → K) (ks : List K) :
    ∀ s ∈ ks.map (matrixRow coord), ∃ k : K, ∀ v ∈ s, coord v = k := by
  intro s hs; rw [List.mem_map] at hs; obtain ⟨k, _, rfl⟩ := hs; exact ⟨k, fun _ hv ↦ hv⟩

private lemma errSlice_overlap_bip {V K : Type*} (coord : V → K) (ks : List K)
    (hcov : ∀ v, coord v ∈ ks) {u v : V} (h : coord u = coord v) :
    OverlapRel (ks.map (matrixRow coord)) u v :=
  EqvGen.rel u v ⟨matrixRow coord (coord u), List.mem_map.mpr ⟨coord u, hcov u, rfl⟩, rfl, h.symm⟩

/-- Valid `BipartiteMatrixGraph` on `errNonUnifG`. -/
def errNonUnifMatrix :
    BipartiteMatrixGraph (I := Fin 3) (J := Fin 4) (ι := Fin 2) errNonUnifG where
  row := errNonUnifRow
  col := errNonUnifCol
  coord_inj u v h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases u <;> fin_cases v <;> simp_all [errNonUnifRow, errNonUnifCol]
  parts := errNonUnifParts
  parts_cover_arcs _ _ l _ := ⟨l, rfl⟩
  no_same_row_col u v l h := by
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  rowSlices := ([0, 1, 2] : List (Fin 3)).map (matrixRow errNonUnifRow)
  colSlices := ([0, 1, 2, 3] : List (Fin 4)).map (matrixCol errNonUnifCol)
  rowSlices_const := errSlice_const_bip errNonUnifRow [0, 1, 2]
  colSlices_const := errSlice_const_bip errNonUnifCol [0, 1, 2, 3]
  rowSlices_overlap _ _ h := errSlice_overlap_bip errNonUnifRow [0, 1, 2]
    (fun v ↦ by fin_cases v <;> simp [errNonUnifRow]) h
  colSlices_overlap _ _ h := errSlice_overlap_bip errNonUnifCol [0, 1, 2, 3]
    (fun v ↦ by fin_cases v <;> simp [errNonUnifCol]) h

/-- Omitting row/column source uniformity breaks Theorem 3 under both `vrsp` (`3 ≠ 4` vertices)
and `vrspIn` (which retains an isolated vertex `(0, 1)`). -/
theorem thm5_non_unif_source_counterexample :
    errNonUnifG.IsAcyclic ∧
    (∀ v : Fin 4, ¬ (v ∈ errNonUnifG.sources ∧ v ∈ errNonUnifG.sinks)) ∧
    (∀ v ∈ errNonUnifG.sinks,
      (∀ u, errNonUnifMatrix.row u = errNonUnifMatrix.row v → u ∈ errNonUnifG.sinks) ∧
      (∀ u, errNonUnifMatrix.col u = errNonUnifMatrix.col v → u ∈ errNonUnifG.sinks)) ∧
    IsEmpty (Iso errNonUnifG (vrsp (errNonUnifG.contractSeq errNonUnifMatrix.rowSlices)
      (errNonUnifG.contractSeq errNonUnifMatrix.colSlices))) ∧
    IsEmpty (Iso errNonUnifG (vrspIn (errNonUnifG.contractSeq errNonUnifMatrix.rowSlices)
      (errNonUnifG.contractSeq errNonUnifMatrix.colSlices))) := by
  have hacyc : errNonUnifG.IsAcyclic := isAcyclic_of_rank_lt_bip errNonUnifG Fin.val
    fun u v l h ↦ by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  have hno_iso : ∀ v : Fin 4, ¬ (v ∈ errNonUnifG.sources ∧ v ∈ errNonUnifG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (errNonUnifG.mem_sinks_iff 0).mp hsn 2 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact (errNonUnifG.mem_sinks_iff 1).mp hsn 3 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact (errNonUnifG.mem_sources_iff 2).mp hs 0 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact (errNonUnifG.mem_sources_iff 3).mp hs 1 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have hsnk_unif : ∀ v ∈ errNonUnifG.sinks,
      (∀ u, errNonUnifMatrix.row u = errNonUnifMatrix.row v → u ∈ errNonUnifG.sinks) ∧
      (∀ u, errNonUnifMatrix.col u = errNonUnifMatrix.col v → u ∈ errNonUnifG.sinks) := by
    intro v hv
    have hv3 : v = 3 := by
      fin_cases v
      · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) ((errNonUnifG.mem_sinks_iff 0).mp hv 2 0)
      · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ((errNonUnifG.mem_sinks_iff 1).mp hv 3 1)
      · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ((errNonUnifG.mem_sinks_iff 2).mp hv 3 1)
      · rfl
    subst hv3
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · dsimp only [errNonUnifMatrix] at hu
      have hu3 : u = 3 := by fin_cases u <;> simp [errNonUnifRow] at hu; rfl
      subst hu3; exact hv
    · dsimp only [errNonUnifMatrix] at hu
      have hu3 : u = 3 := by fin_cases u <;> simp [errNonUnifCol] at hu; rfl
      subst hu3; exact hv
  let H := coordQuotient errNonUnifG errNonUnifRow
  let K := coordQuotient errNonUnifG errNonUnifCol
  have hlblH : ∀ l : Fin 2, l ∈ H.labels := fun l ↦ by
    fin_cases l
    · exact ⟨⟨0, 0, rfl⟩, ⟨1, 2, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 2, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨1, 1, rfl⟩, ⟨2, 3, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), 1, 3, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hlblK : ∀ l : Fin 2, l ∈ K.labels := fun l ↦ by
    fin_cases l
    · exact ⟨⟨0, 0, rfl⟩, ⟨2, 2, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 2, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨⟨1, 1, rfl⟩, ⟨3, 3, rfl⟩,
        fun h ↦ absurd (congrArg Subtype.val h) (by decide), 1, 3, rfl, rfl,
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hrowIso : Iso (errNonUnifG.contractSeq errNonUnifMatrix.rowSlices) H :=
    contractSeqIsoCoordQuotient errNonUnifG _ errNonUnifRow
      (overlapRel_iff_coord_eq errNonUnifRow errNonUnifMatrix.rowSlices_const
        errNonUnifMatrix.rowSlices_overlap)
  have hcolIso : Iso (errNonUnifG.contractSeq errNonUnifMatrix.colSlices) K :=
    contractSeqIsoCoordQuotient errNonUnifG _ errNonUnifCol
      (overlapRel_iff_coord_eq errNonUnifCol errNonUnifMatrix.colSlices_const
        errNonUnifMatrix.colSlices_overlap)
  have hcongr_vrsp := vrspCongr hrowIso hcolIso
  have hcongr_vrspIn := vrspInCongr hrowIso hcolIso
  refine ⟨hacyc, hno_iso, hsnk_unif, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · let S3 : Set (Set.range errNonUnifRow × Set.range errNonUnifCol) :=
      {(⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩),
       (⟨1, 2, rfl⟩, ⟨2, 2, rfl⟩),
       (⟨2, 3, rfl⟩, ⟨3, 3, rfl⟩)}
    have hsub : vrspSet H K ⊆ S3 := by
      intro p hp
      have hp' := (vrspSet_fixed H K).symm ▸ hp
      rcases p with ⟨⟨i, hi_m⟩, ⟨j, hj_m⟩⟩
      fin_cases i
      · by_cases hj0 : j = 0
        · subst hj0; exact Or.inl rfl
        · exfalso
          have hbox : ∃ q, (cartesianProd H K).HasEdge (⟨0, hi_m⟩, ⟨j, hj_m⟩) q :=
            ⟨(⟨1, 2, rfl⟩, ⟨j, hj_m⟩), 0, Or.inl
              ⟨⟨by intro h; have h' := congrArg Subtype.val h; simp at h',
                0, 2, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩⟩
          obtain ⟨q, -, l, hl⟩ := hp'.2.2 hbox
          rcases hl with ⟨_, hnlK, _⟩ | ⟨_, ⟨-, x, y, hx, -, hxy⟩, hnlH⟩ |
              ⟨⟨-, x, y, hx, -, hxy⟩, ⟨-, x', y', hx', -, hx'y'⟩⟩
          · exact absurd (hlblK l) hnlK
          · exact absurd (hlblH l) hnlH
          · rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rcases hx'y' with ⟨rfl, rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
              · exact hj0 hx'.symm
              all_goals cases h
            · cases hx
            · cases hx
      · by_cases hj2 : j = 2
        · subst hj2; exact Or.inr (Or.inl rfl)
        · exfalso
          have hbox : ∃ q, (cartesianProd H K).HasEdge q (⟨1, hi_m⟩, ⟨j, hj_m⟩) :=
            ⟨(⟨0, 0, rfl⟩, ⟨j, hj_m⟩), 0, Or.inl
              ⟨⟨by intro h; have h' := congrArg Subtype.val h; simp at h',
                0, 2, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩⟩
          obtain ⟨q, -, l, hl⟩ := hp'.2.1 hbox
          rcases hl with ⟨_, hnlK, _⟩ | ⟨_, _, hnlH⟩ |
              ⟨⟨-, x, y, -, hy, hxy⟩, ⟨-, x', y', -, hy', hx'y'⟩⟩
          · exact absurd (hlblK l) hnlK
          · exact absurd (hlblH l) hnlH
          · rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
            · rcases hx'y' with ⟨rfl, rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
              · exact hj2 hy'.symm
              all_goals cases h
            · cases hy
            · cases hy
      · by_cases hj3 : j = 3
        · subst hj3; exact Or.inr (Or.inr rfl)
        · exfalso
          have hbox : ∃ q, (cartesianProd H K).HasEdge q (⟨2, hi_m⟩, ⟨j, hj_m⟩) :=
            ⟨(⟨1, 1, rfl⟩, ⟨j, hj_m⟩), 1, Or.inl
              ⟨⟨by intro h; have h' := congrArg Subtype.val h; simp at h',
                1, 3, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl⟩⟩
          obtain ⟨q, -, l, hl⟩ := hp'.2.1 hbox
          rcases hl with ⟨_, hnlK, _⟩ | ⟨_, _, hnlH⟩ |
              ⟨⟨-, x, y, -, hy, hxy⟩, ⟨-, x', y', -, hy', hx'y'⟩⟩
          · exact absurd (hlblK l) hnlK
          · exact absurd (hlblH l) hnlH
          · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · cases hy
            · rcases hx'y' with ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
              · cases h
              · exact hj3 hy'.symm
              · exact hj3 hy'.symm
            · rcases hx'y' with ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
              · cases h
              · exact hj3 hy'.symm
              · exact hj3 hy'.symm
    have hcard_le : Nat.card (vrspSet H K) ≤ 3 := by
      have : Finite (Set.range errNonUnifRow × Set.range errNonUnifCol) := inferInstance
      rw [Nat.card_coe_set_eq]
      calc (vrspSet H K).ncard ≤ S3.ncard := Set.ncard_le_ncard hsub (Set.toFinite S3)
        _ ≤ 3 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          have h2 : ({(⟨1, 2, rfl⟩, ⟨2, 2, rfl⟩),
              (⟨2, 3, rfl⟩, ⟨3, 3, rfl⟩)} :
              Set (Set.range errNonUnifRow × Set.range errNonUnifCol)).ncard ≤ 2 :=
            (Set.ncard_insert_le _ _).trans (by simp)
          omega
    have heq := Nat.card_congr (φ.trans hcongr_vrsp).toEquiv
    rw [Nat.card_fin] at heq
    omega
  · let p01 : Set.range errNonUnifRow × Set.range errNonUnifCol :=
      (⟨0, 0, rfl⟩, ⟨1, 1, rfl⟩)
    have hp01_in : p01 ∈ vrspInSet H K := by
      refine subset_vrspInSet (Z := {p01}) (fun q hq ↦ ⟨hq, fun ⟨r, hr⟩ ↦ ?_⟩) rfl
      subst hq; exfalso
      rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hy
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hy
    let v_iso : vrspInSet H K := ⟨p01, hp01_in⟩
    let ψ := φ.trans hcongr_vrspIn
    let u := ψ.toEquiv.symm v_iso
    have hu_iso : u ∈ errNonUnifG.sources ∧ u ∈ errNonUnifG.sinks := by
      refine ⟨(errNonUnifG.mem_sources_iff u).mpr fun x l hxu ↦ ?_,
        (errNonUnifG.mem_sinks_iff u).mpr fun w l huw ↦ ?_⟩
      · have h := (ψ.map_adj_iff x u l).mpr hxu
        simp only [u, Equiv.apply_symm_apply, vrspIn_adj] at h
        rcases h with ⟨⟨-, a, b, -, hb, hab⟩, hnl, -⟩ | ⟨-, _, hnl⟩ |
            ⟨⟨-, a, b, -, hb, hab⟩, _⟩
        · exact absurd (hlblK l) hnl
        · exact absurd (hlblH l) hnl
        · rcases hab with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hb
      · have h := (ψ.map_adj_iff u w l).mpr huw
        simp only [u, Equiv.apply_symm_apply, vrspIn_adj] at h
        rcases h with ⟨⟨-, a, b, ha, -, hab⟩, hnl, -⟩ | ⟨-, ⟨-, a, b, ha, -, hab⟩, hnl⟩ |
            ⟨⟨-, a, b, ha, -, hab⟩, ⟨-, a', b', ha', -, ha'b'⟩⟩
        · exact absurd (hlblK l) hnl
        · exact absurd (hlblH l) hnl
        · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
          · rcases ha'b' with ⟨rfl, rfl, -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
            · cases ha'
            all_goals cases h'
          · cases ha
          · cases ha
    exact hno_iso u hu_iso

end NonUnifSourceErratum

end Papers.arxiv_2105_10828
