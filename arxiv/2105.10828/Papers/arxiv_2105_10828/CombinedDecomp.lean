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

public import Papers.arxiv_2105_10828.CombinedMatrix

/-!
# The Fifth (Combined Matrix) VRSP Decomposition Theorem

This module formalizes Theorem 5 of Section 5 of `arXiv:2105.10828` on top
of `CombinedMatrixGraph` and `claim4`:
- `combined_Z_isolated`: `Z` and its complement have no edges between them in `intermProd`;
- `combined_phantoms_acyclic`: the induced subgraph on phantom coordinate pairs is acyclic;
- `theorem_7_vrspIn`: repaired fifth decomposition theorem under `vrspIn` (bipartite source
  uniformity plus positive Cartesian in-degree at every phantom coordinate pair);
- `theorem_7_vrsp`, `theorem_7_vrsp_of_phant_in`, `theorem_7_vrsp_of_phant_out`: repaired fifth
  decomposition theorem under full `vrsp` (bipartite source and sink uniformity plus absence of
  phantom boundary walks from `0`-in-degree-Box to `0`-out-degree-Box vertices).

## Main declarations

- `theorem_7_vrspIn`, `theorem_7_vrsp`
- `theorem_7_vrsp_of_phant_in`, `theorem_7_vrsp_of_phant_out`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_7}`,
  lines 2550–2996).

## Formalization Notes

See `README.md#formalization-notes`, `ErrataMatrix.lean`, and `ErrataCombined.lean` for the omitted
hypotheses for
Theorem 5: Cartesian block row/column isolation, global
non-same-row/column bipartite arcs, bipartite source/sink uniformity, and absence of boundary
walks in the phantom subgraph.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section CombinedMainTheorems

universe u u₁ u₂ u₃ u₄ v

private lemma combined_Z_isolated {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {p q : Set.range M.row × Set.range M.col}
    (hp : p ∉ Set.range M.coordPair) (hq : q ∈ Set.range M.coordPair) :
    ¬ (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p ∧
    ¬ (intermProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p q := by
  obtain ⟨u, rfl⟩ := hq
  refine ⟨fun ⟨l, h⟩ ↦ hp ?_, fun ⟨l, h⟩ ↦ hp ?_⟩
  · rcases interm_adj_cases M h with ⟨hcol, z, hz, h1⟩ | ⟨hrow, z, hz, h2⟩ | ⟨s, rfl, h1, h2⟩
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h1
      change M.row x = M.row u at hx
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := hx ▸ hmx.1
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := (M.cart_isolated z u (Or.inl hur)).2
      have hpr : p.1.1 ∈ (M.cartBlocks z).rowIndices := (hy : M.row y = p.1.1) ▸ hmx.2.1
      obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks z).realizes p.1.1 hpr (M.col u) huc
      exact ⟨v, Prod.ext (Subtype.ext hvr) (Subtype.ext (hvc.trans (congrArg Subtype.val hcol)))⟩
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h2
      change M.col x = M.col u at hx
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := hx ▸ hmx.2.1
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := (M.cart_isolated z u (Or.inr huc)).1
      have hpc : p.2.1 ∈ (M.cartBlocks z).colIndices := (hy : M.col y = p.2.1) ▸ hmx.2.2.1
      obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks z).realizes (M.row u) hur p.2.1 hpc
      exact ⟨v, Prod.ext (Subtype.ext (hvr.trans (congrArg Subtype.val hrow))) (Subtype.ext hvc)⟩
    · obtain ⟨-, x₁, y₁, -, hy₁, h₁⟩ := h1
      obtain ⟨-, x₂, y₂, -, hy₂, h₂⟩ := h2
      have hm₁ := (M.bipParts s).adj_mem x₁ y₁ h₁
      have hm₂ := (M.bipParts s).adj_mem x₂ y₂ h₂
      rcases (M.bipParts s).head_isGrid with ⟨I_h, J_h, -, -, hreal, hhead⟩
      rw [hhead] at hm₁ hm₂
      obtain ⟨v, hvr, hvc⟩ := hreal (M.row y₁) hm₁.2.1 (M.col y₂) hm₂.2.2
      exact ⟨v, Prod.ext (Subtype.ext (hvr.trans hy₁)) (Subtype.ext (hvc.trans hy₂))⟩
  · rcases interm_adj_cases M h with ⟨hcol, z, hz, h1⟩ | ⟨hrow, z, hz, h2⟩ | ⟨s, rfl, h1, h2⟩
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h1
      change M.row y = M.row u at hy
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := hy ▸ hmx.2.1
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := (M.cart_isolated z u (Or.inl hur)).2
      have hpr : p.1.1 ∈ (M.cartBlocks z).rowIndices := (hx : M.row x = p.1.1) ▸ hmx.1
      obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks z).realizes p.1.1 hpr (M.col u) huc
      exact ⟨v, Prod.ext (Subtype.ext hvr)
        (Subtype.ext (hvc.trans (congrArg Subtype.val hcol).symm))⟩
    · obtain ⟨-, x, y, hx, hy, hxy⟩ := h2
      change M.col y = M.col u at hy
      have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
      have huc : M.col u ∈ (M.cartBlocks z).colIndices := hy ▸ hmx.2.2.1
      have hur : M.row u ∈ (M.cartBlocks z).rowIndices := (M.cart_isolated z u (Or.inr huc)).1
      have hpc : p.2.1 ∈ (M.cartBlocks z).colIndices := (hx : M.col x = p.2.1) ▸ hmx.2.1
      obtain ⟨v, hvr, hvc⟩ := (M.cartBlocks z).realizes (M.row u) hur p.2.1 hpc
      exact ⟨v, Prod.ext (Subtype.ext (hvr.trans (congrArg Subtype.val hrow).symm))
        (Subtype.ext hvc)⟩
    · obtain ⟨-, x₁, y₁, hx₁, -, h₁⟩ := h1
      obtain ⟨-, x₂, y₂, hx₂, -, h₂⟩ := h2
      have hm₁ := (M.bipParts s).adj_mem x₁ y₁ h₁
      have hm₂ := (M.bipParts s).adj_mem x₂ y₂ h₂
      rcases (M.bipParts s).tail_isGrid with ⟨I_t, J_t, -, -, hreal, htail⟩
      rw [htail] at hm₁ hm₂
      obtain ⟨v, hvr, hvc⟩ := hreal (M.row x₁) hm₁.1.1 (M.col x₂) hm₂.1.2
      exact ⟨v, Prod.ext (Subtype.ext (hvr.trans hx₁)) (Subtype.ext (hvc.trans hx₂))⟩

private lemma combined_phantom_step_cases {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    {p q : ↑(Set.range M.coordPair : Set (Set.range M.row × Set.range M.col))ᶜ} {l : L}
    (hadj : ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce
      (Set.range M.coordPair)ᶜ).Adj p q l) :
    (p.1.2 = q.1.2 ∧ ∃ z : ι_M, l ∈ (M.cartBlocks z).colLabels ∧
      p.1.1.1 ∈ (M.cartBlocks z).rowIndices ∧ q.1.1.1 ∈ (M.cartBlocks z).rowIndices ∧
      (coordQuotient G M.row).Adj p.1.1 q.1.1 l) ∨
    (p.1.1 = q.1.1 ∧ ∃ z : ι_M, l ∈ (M.cartBlocks z).rowLabels ∧
      p.1.2.1 ∈ (M.cartBlocks z).colIndices ∧ q.1.2.1 ∈ (M.cartBlocks z).colIndices ∧
      (coordQuotient G M.col).Adj p.1.2 q.1.2 l) := by
  rcases interm_adj_cases M hadj with ⟨hcol, z, hz, h1⟩ | ⟨hrow, z, hz, h2⟩ | ⟨s, rfl, h1, h2⟩
  · obtain ⟨hne, x, y, hx, hy, hxy⟩ := h1
    have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
    exact Or.inl ⟨hcol, z, hz, hx ▸ hmx.1, hy ▸ hmx.2.1, ⟨hne, x, y, hx, hy, hxy⟩⟩
  · obtain ⟨hne, x, y, hx, hy, hxy⟩ := h2
    have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
    exact Or.inr ⟨hrow, z, hz, hx ▸ hmx.2.1, hy ▸ hmx.2.2.1, ⟨hne, x, y, hx, hy, hxy⟩⟩
  · exfalso
    apply p.2
    obtain ⟨-, x₁, y₁, hx₁, -, h₁⟩ := h1
    obtain ⟨-, x₂, y₂, hx₂, -, h₂⟩ := h2
    have hm₁ := (M.bipParts s).adj_mem x₁ y₁ h₁
    have hm₂ := (M.bipParts s).adj_mem x₂ y₂ h₂
    rcases (M.bipParts s).tail_isGrid with ⟨I_t, J_t, -, -, hreal, htail⟩
    rw [htail] at hm₁ hm₂
    obtain ⟨v, hvr, hvc⟩ := hreal (M.row x₁) hm₁.1.1 (M.col x₂) hm₂.1.2
    exact ⟨v, Prod.ext (Subtype.ext (hvr.trans hx₁)) (Subtype.ext (hvc.trans hx₂))⟩

private lemma combined_phantom_walk_row {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (z : ι_M) {j₀ : J} (hj₀ : j₀ ∈ (M.cartBlocks z).colIndices)
    {x y : ↑(Set.range M.coordPair : Set (Set.range M.row × Set.range M.col))ᶜ}
    (hwalk : ReflTransGen ((intermProd (coordQuotient G M.row)
      (coordQuotient G M.col)).induce (Set.range M.coordPair)ᶜ).toDigraph.Adj x y)
    (hx : x.1.1.1 ∈ (M.cartBlocks z).rowIndices) :
    y.1.1.1 ∈ (M.cartBlocks z).rowIndices ∧
      ∀ u v : V, M.row u = x.1.1.1 → M.col u = j₀ →
        M.row v = y.1.1.1 → M.col v = j₀ → ReflTransGen G.toDigraph.Adj u v := by
  induction hwalk with
  | refl =>
    refine ⟨hx, fun u v hru hcu hrv hcv ↦ ?_⟩
    have huv : u = v := M.coord_inj (Prod.ext (hru.trans hrv.symm) (hcu.trans hcv.symm))
    rw [huv]
  | @tail b c _ hbc ih =>
    obtain ⟨hb_mem, hwalk_xb⟩ := ih
    obtain ⟨l, hl⟩ := hbc
    rcases combined_phantom_step_cases M hl with
      ⟨-, z', hz', hbr, hcr, h1⟩ | ⟨hrow, -, -, -, -, -⟩
    · have hz_eq : z' = z := by
        by_contra hne
        exact (M.cart_rowIndices_disjoint hne).le_bot ⟨hbr, hb_mem⟩
      subst z'
      refine ⟨hcr, fun u w hru hcu hrw hcw ↦ ?_⟩
      obtain ⟨v, hrv, hcv⟩ := (M.cartBlocks z).realizes b.1.1.1 hb_mem j₀ hj₀
      obtain ⟨-, x', y', hx', hy', hx'y'⟩ := h1
      have hmx' := ((M.cartBlocks z).label_mem_iff x' y' l).2 hz' hx'y'
      have hvw : G.Adj v w l := ((M.cartBlocks z).col_aligned v w x' y' l hz'
        (hcv.symm ▸ hj₀) (hcw.trans hcv.symm) hmx'.2.2.1 hmx'.2.2.2.symm
        (hrv.trans hx'.symm) (hrw.trans hy'.symm)).mpr hx'y'
      exact (hwalk_xb u v hru hcu hrv hcv).tail ⟨l, hvw⟩
    · refine ⟨hrow ▸ hb_mem, fun u w hru hcu hrw hcw ↦ ?_⟩
      exact hwalk_xb u w hru hcu (hrw.trans (congrArg Subtype.val hrow.symm)) hcw

private lemma combined_phantom_walk_col {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (z : ι_M) {i₀ : I} (hi₀ : i₀ ∈ (M.cartBlocks z).rowIndices)
    {x y : ↑(Set.range M.coordPair : Set (Set.range M.row × Set.range M.col))ᶜ}
    (hwalk : ReflTransGen ((intermProd (coordQuotient G M.row)
      (coordQuotient G M.col)).induce (Set.range M.coordPair)ᶜ).toDigraph.Adj x y)
    (hx : x.1.2.1 ∈ (M.cartBlocks z).colIndices) :
    y.1.2.1 ∈ (M.cartBlocks z).colIndices ∧
      ∀ u v : V, M.row u = i₀ → M.col u = x.1.2.1 →
        M.row v = i₀ → M.col v = y.1.2.1 → ReflTransGen G.toDigraph.Adj u v := by
  induction hwalk with
  | refl =>
    refine ⟨hx, fun u v hru hcu hrv hcv ↦ ?_⟩
    have huv : u = v := M.coord_inj (Prod.ext (hru.trans hrv.symm) (hcu.trans hcv.symm))
    rw [huv]
  | @tail b c _ hbc ih =>
    obtain ⟨hb_mem, hwalk_xb⟩ := ih
    obtain ⟨l, hl⟩ := hbc
    rcases combined_phantom_step_cases M hl with
      ⟨hcol, -, -, -, -, -⟩ | ⟨-, z', hz', hbc', hcc', h2⟩
    · refine ⟨hcol ▸ hb_mem, fun u w hru hcu hrw hcw ↦ ?_⟩
      exact hwalk_xb u w hru hcu hrw (hcw.trans (congrArg Subtype.val hcol.symm))
    · have hz_eq : z' = z := by
        by_contra hne
        exact (M.cart_colIndices_disjoint hne).le_bot ⟨hbc', hb_mem⟩
      subst z'
      refine ⟨hcc', fun u w hru hcu hrw hcw ↦ ?_⟩
      obtain ⟨v, hrv, hcv⟩ := (M.cartBlocks z).realizes i₀ hi₀ b.1.2.1 hb_mem
      obtain ⟨-, x', y', hx', hy', hx'y'⟩ := h2
      have hmx' := ((M.cartBlocks z).label_mem_iff x' y' l).1 hz' hx'y'
      have hvw : G.Adj v w l := ((M.cartBlocks z).row_aligned v w x' y' l hz'
        (hrv.symm ▸ hi₀) (hrw.trans hrv.symm) hmx'.1 hmx'.2.2.2.symm
        (hcv.trans hx'.symm) (hcw.trans hy'.symm)).mpr hx'y'
      exact (hwalk_xb u v hru hcu hrv hcv).tail ⟨l, hvw⟩

private lemma combined_phantoms_acyclic {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G) :
    ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce
      (Set.range M.coordPair)ᶜ).IsAcyclic := by
  intro a ha
  cases ha with
  | single hl =>
    obtain ⟨l, hl⟩ := hl
    rcases combined_phantom_step_cases M hl with
      ⟨-, -, -, -, -, hne, -⟩ | ⟨-, -, -, -, -, hne, -⟩
    · exact hne rfl
    · exact hne rfl
  | @tail b _ hab hba =>
    obtain ⟨l, hl⟩ := hba
    rcases combined_phantom_step_cases M hl with
      ⟨-, z, hz, hbr, har, h1⟩ | ⟨-, z, hz, hbc, hac, h2⟩
    · obtain ⟨j₀, hj₀⟩ := (M.cartBlocks z).colIndices_nonempty
      obtain ⟨u, hru, hcu⟩ := (M.cartBlocks z).realizes a.1.1.1 har j₀ hj₀
      obtain ⟨v, hrv, hcv⟩ := (M.cartBlocks z).realizes b.1.1.1 hbr j₀ hj₀
      obtain ⟨-, x', y', hx', hy', hx'y'⟩ := h1
      have hmx' := ((M.cartBlocks z).label_mem_iff x' y' l).2 hz hx'y'
      have hvu : G.Adj v u l := ((M.cartBlocks z).col_aligned v u x' y' l hz
        (hcv.symm ▸ hj₀) (hcu.trans hcv.symm) hmx'.2.2.1 hmx'.2.2.2.symm
        (hrv.trans hx'.symm) (hru.trans hy'.symm)).mpr hx'y'
      have huv := (combined_phantom_walk_row M z hj₀ hab.to_reflTransGen har).2
        u v hru hcu hrv hcv
      exact hacyc u (TransGen.tail' huv ⟨l, hvu⟩)
    · obtain ⟨i₀, hi₀⟩ := (M.cartBlocks z).rowIndices_nonempty
      obtain ⟨u, hru, hcu⟩ := (M.cartBlocks z).realizes i₀ hi₀ a.1.2.1 hac
      obtain ⟨v, hrv, hcv⟩ := (M.cartBlocks z).realizes i₀ hi₀ b.1.2.1 hbc
      obtain ⟨-, x', y', hx', hy', hx'y'⟩ := h2
      have hmx' := ((M.cartBlocks z).label_mem_iff x' y' l).1 hz hx'y'
      have hvu : G.Adj v u l := ((M.cartBlocks z).row_aligned v u x' y' l hz
        (hrv.symm ▸ hi₀) (hru.trans hrv.symm) hmx'.1 hmx'.2.2.2.symm
        (hcv.trans hx'.symm) (hcu.trans hy'.symm)).mpr hx'y'
      have huv := (combined_phantom_walk_col M z hi₀ hab.to_reflTransGen hac).2
        u v hru hcu hrv hcv
      exact hacyc u (TransGen.tail' huv ⟨l, hvu⟩)

private lemma Z_subset_vrspInSet {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v) :
    Set.range M.coordPair ⊆ vrspInSet (coordQuotient G M.row) (coordQuotient G M.col) := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  refine subset_vrspInSet ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨⟨v, rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [cartesianProd_hasEdge_iff] at hq
  rcases hq with ⟨⟨l, hne, x, y, hx, hy, hxy⟩, hcol⟩ | ⟨hrow, ⟨l, hne, x, y, hx, hy, hxy⟩⟩
  · change M.row y = M.row v at hy
    rcases M.arcs_covered x y l hxy with ⟨z, hz | hz⟩ | ⟨s, hs⟩
    · exfalso
      have hr : M.row x ≠ M.row y := fun heq ↦ hne (Subtype.ext (hx.symm.trans (heq.trans hy)))
      exact hr ((M.cartBlocks z).label_mem_iff x y l |>.1 hz hxy).2.2.2
    · have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
      have hvr : M.row v ∈ (M.cartBlocks z).rowIndices := hy ▸ hmx.2.1
      have hvc : M.col v ∈ (M.cartBlocks z).colIndices := (M.cart_isolated z v (Or.inl hvr)).2
      obtain ⟨u, hur, huc⟩ := (M.cartBlocks z).realizes q.1.1 (hx ▸ hmx.1) (M.col v) hvc
      have huv : G.Adj u v l := ((M.cartBlocks z).col_aligned u v x y l hz
        (huc.symm ▸ hvc) (huc.symm) hmx.2.2.1 hmx.2.2.2.symm
        (hur.trans hx.symm) hy.symm).mpr hxy
      exact ⟨M.coordPair u, ⟨u, rfl⟩, l, (combined_adj_iff_interm hacyc M u v l).mpr huv⟩
    · have hv_ns : v ∉ G.sources := fun hvs ↦
        (hbip_src v hvs s x y (hs ▸ hxy)).1 hy
      obtain ⟨u, l', huv⟩ := (G.notMem_sources_iff v).mp hv_ns
      exact ⟨M.coordPair u, ⟨u, rfl⟩, l', (combined_adj_iff_interm hacyc M u v l').mpr huv⟩
  · change M.col y = M.col v at hy
    rcases M.arcs_covered x y l hxy with ⟨z, hz | hz⟩ | ⟨s, hs⟩
    · have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
      have hvc : M.col v ∈ (M.cartBlocks z).colIndices := hy ▸ hmx.2.2.1
      have hvr : M.row v ∈ (M.cartBlocks z).rowIndices := (M.cart_isolated z v (Or.inr hvc)).1
      obtain ⟨u, hur, huc⟩ := (M.cartBlocks z).realizes (M.row v) hvr q.2.1 (hx ▸ hmx.2.1)
      have huv : G.Adj u v l := ((M.cartBlocks z).row_aligned u v x y l hz
        (hur.symm ▸ hvr) (hur.symm) hmx.1 hmx.2.2.2.symm
        (huc.trans hx.symm) hy.symm).mpr hxy
      exact ⟨M.coordPair u, ⟨u, rfl⟩, l, (combined_adj_iff_interm hacyc M u v l).mpr huv⟩
    · exfalso
      have hc : M.col x ≠ M.col y := fun heq ↦ hne (Subtype.ext (hx.symm.trans (heq.trans hy)))
      exact hc ((M.cartBlocks z).label_mem_iff x y l |>.2 hz hxy).2.2.2
    · have hv_ns : v ∉ G.sources := fun hvs ↦
        (hbip_src v hvs s x y (hs ▸ hxy)).2 hy
      obtain ⟨u, l', huv⟩ := (G.notMem_sources_iff v).mp hv_ns
      exact ⟨M.coordPair u, ⟨u, rfl⟩, l', (combined_adj_iff_interm hacyc M u v l').mpr huv⟩

private lemma Z_subset_vrspSet {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v)
    (hbip_snk : ∀ v ∈ G.sinks, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row x ≠ M.row v ∧ M.col x ≠ M.col v) :
    Set.range M.coordPair ⊆ vrspSet (coordQuotient G M.row) (coordQuotient G M.col) := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  have hin : Set.range M.coordPair ⊆ vrspInSet H K := Z_subset_vrspInSet hacyc M hbip_src
  refine subset_vrspSet ?_
  rintro _ ⟨v, rfl⟩
  have hv_in := (vrspInSet_fixed H K).symm ▸ hin ⟨v, rfl⟩
  refine ⟨⟨v, rfl⟩, fun hbox ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨u, _, hu_adj⟩ := hv_in.2 hbox
    by_cases huZ : u ∈ Set.range M.coordPair
    · exact ⟨u, huZ, hu_adj⟩
    · exact absurd hu_adj (combined_Z_isolated M huZ ⟨v, rfl⟩).2
  · rw [cartesianProd_hasEdge_iff] at hq
    rcases hq with ⟨⟨l, hne, x, y, hx, hy, hxy⟩, _⟩ | ⟨_, ⟨l, hne, x, y, hx, hy, hxy⟩⟩
    · change M.row x = M.row v at hx
      rcases M.arcs_covered x y l hxy with ⟨z, hz | hz⟩ | ⟨s, hs⟩
      · exfalso
        have hr : M.row x ≠ M.row y := fun heq ↦ hne (Subtype.ext (hx.symm.trans (heq.trans hy)))
        exact hr ((M.cartBlocks z).label_mem_iff x y l |>.1 hz hxy).2.2.2
      · have hmx := ((M.cartBlocks z).label_mem_iff x y l).2 hz hxy
        have hvr : M.row v ∈ (M.cartBlocks z).rowIndices := hx ▸ hmx.1
        have hvc : M.col v ∈ (M.cartBlocks z).colIndices := (M.cart_isolated z v (Or.inl hvr)).2
        obtain ⟨w, hwr, hwc⟩ := (M.cartBlocks z).realizes q.1.1 (hy ▸ hmx.2.1) (M.col v) hvc
        have hvw : G.Adj v w l := ((M.cartBlocks z).col_aligned v w x y l hz hvc hwc
          hmx.2.2.1 hmx.2.2.2.symm hx.symm (hwr.trans hy.symm)).mpr hxy
        exact ⟨M.coordPair w, ⟨w, rfl⟩, l, (combined_adj_iff_interm hacyc M v w l).mpr hvw⟩
      · have hv_ns : v ∉ G.sinks := fun hvs ↦
          (hbip_snk v hvs s x y (hs ▸ hxy)).1 hx
        obtain ⟨w, l', hvw⟩ := (G.notMem_sinks_iff v).mp hv_ns
        exact ⟨M.coordPair w, ⟨w, rfl⟩, l', (combined_adj_iff_interm hacyc M v w l').mpr hvw⟩
    · change M.col x = M.col v at hx
      rcases M.arcs_covered x y l hxy with ⟨z, hz | hz⟩ | ⟨s, hs⟩
      · have hmx := ((M.cartBlocks z).label_mem_iff x y l).1 hz hxy
        have hvc : M.col v ∈ (M.cartBlocks z).colIndices := hx ▸ hmx.2.1
        have hvr : M.row v ∈ (M.cartBlocks z).rowIndices := (M.cart_isolated z v (Or.inr hvc)).1
        obtain ⟨w, hwr, hwc⟩ := (M.cartBlocks z).realizes (M.row v) hvr q.2.1 (hy ▸ hmx.2.2.1)
        have hvw : G.Adj v w l := ((M.cartBlocks z).row_aligned v w x y l hz hvr hwr
          hmx.1 hmx.2.2.2.symm hx.symm (hwc.trans hy.symm)).mpr hxy
        exact ⟨M.coordPair w, ⟨w, rfl⟩, l, (combined_adj_iff_interm hacyc M v w l).mpr hvw⟩
      · exfalso
        have hc : M.col x ≠ M.col y := fun heq ↦ hne (Subtype.ext (hx.symm.trans (heq.trans hy)))
        exact hc ((M.cartBlocks z).label_mem_iff x y l |>.2 hz hxy).2.2.2
      · have hv_ns : v ∉ G.sinks := fun hvs ↦
          (hbip_snk v hvs s x y (hs ▸ hxy)).2 hx
        obtain ⟨w, l', hvw⟩ := (G.notMem_sinks_iff v).mp hv_ns
        exact ⟨M.coordPair w, ⟨w, rfl⟩, l', (combined_adj_iff_interm hacyc M v w l').mpr hvw⟩

/-- Repaired fifth decomposition theorem under `vrspIn`: requires bipartite source uniformity
and positive Cartesian in-degree at every phantom coordinate pair. -/
noncomputable def theorem_7_vrspIn {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    [Finite V] (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v)
    (hphant_in : ∀ p ∉ Set.range M.coordPair,
      ∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) :
    Iso G (vrspIn (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  let W : Set (Set.range M.row × Set.range M.col) := (Set.range M.coordPair)ᶜ
  have : Finite (Set.range M.row) := Set.finite_range M.row |>.to_subtype
  have : Finite (Set.range M.col) := Set.finite_range M.col |>.to_subtype
  have : Finite W := Subtype.finite
  have hW_disj : Disjoint W (vrspInSet H K) := by
    refine vrspInSet_disjoint_of_inClosed (hacyc := combined_phantoms_acyclic hacyc M)
      (fun p hp ↦ hphant_in p hp) fun p hp q _ hqp ↦ ?_
    by_contra hnq
    have hqZ : q ∈ Set.range M.coordPair := not_not.mp hnq
    exact (combined_Z_isolated M hp hqZ).1 hqp
  have hset : vrspInSet H K = Set.range M.coordPair := by
    refine subset_antisymm ?_ (Z_subset_vrspInSet hacyc M hbip_src)
    intro p hp
    by_contra hpZ
    exact hW_disj.le_bot ⟨hpZ, hp⟩
  exact (isoVrspInOfSetEq hset (Equiv.ofInjective M.coordPair M.coordPair_inj)
    (combined_adj_iff_interm hacyc M)).trans (vrspInCongr M.rowSeqIso M.colSeqIso).symm

/-- Repaired fifth decomposition theorem under full `vrsp`: requires bipartite source and sink
uniformity and no directed walk in the phantom subgraph from a `0`-in-degree-Box phantom to a
`0`-out-degree-Box phantom. -/
noncomputable def theorem_7_vrsp {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    [Finite V] (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v)
    (hbip_snk : ∀ v ∈ G.sinks, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row x ≠ M.row v ∧ M.col x ≠ M.col v)
    (hnowalk : ∀ p₀ p₁ : ↑(Set.range M.coordPair : Set (Set.range M.row × Set.range M.col))ᶜ,
      (¬ ∃ r, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge r p₀.1) →
      (¬ ∃ r, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p₁.1 r) →
      ¬ ReflTransGen ((intermProd (coordQuotient G M.row) (coordQuotient G M.col)).induce
        (Set.range M.coordPair)ᶜ).toDigraph.Adj p₀ p₁) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) := by
  let H := coordQuotient G M.row
  let K := coordQuotient G M.col
  let P : Set (Set.range M.row × Set.range M.col) := (Set.range M.coordPair)ᶜ
  have : Finite (Set.range M.row) := Set.finite_range M.row |>.to_subtype
  have : Finite (Set.range M.col) := Set.finite_range M.col |>.to_subtype
  have : Finite P := Subtype.finite
  have hP_disj : Disjoint P (vrspSet H K) := by
    refine vrspSet_disjoint_of_no_boundary_walk (hacyc := combined_phantoms_acyclic hacyc M)
      (fun p hp q _ hnq ↦ ?_) hnowalk
    have hqZ : q ∈ Set.range M.coordPair := not_not.mp hnq
    exact combined_Z_isolated M hp hqZ
  have hset : vrspSet H K = Set.range M.coordPair := by
    refine subset_antisymm ?_ (Z_subset_vrspSet hacyc M hbip_src hbip_snk)
    intro p hp
    by_contra hpZ
    exact hP_disj.le_bot ⟨hpZ, hp⟩
  exact (isoVrspOfSetEq hset (Equiv.ofInjective M.coordPair M.coordPair_inj)
    (combined_adj_iff_interm hacyc M)).trans (vrspCongr M.rowSeqIso M.colSeqIso).symm

/-- Corollary of `theorem_7_vrsp` when every phantom has positive `cartesianProd` in-degree. -/
noncomputable def theorem_7_vrsp_of_phant_in {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    [Finite V] (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v)
    (hbip_snk : ∀ v ∈ G.sinks, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row x ≠ M.row v ∧ M.col x ≠ M.col v)
    (hphant_in : ∀ p ∉ Set.range M.coordPair,
      ∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge q p) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  theorem_7_vrsp hacyc M hbip_src hbip_snk fun p₀ _ hin _ _ ↦ hin (hphant_in p₀.1 p₀.2)

/-- Corollary of `theorem_7_vrsp` when every phantom has positive `cartesianProd` out-degree. -/
noncomputable def theorem_7_vrsp_of_phant_out {V : Type u} {I : Type u₁} {J : Type u₂}
    {ι_M : Type u₃} {ι_B : Type u₄} {L : Type v} {G : LabelledDigraph V L}
    [Finite V] (hacyc : G.IsAcyclic)
    (M : CombinedMatrixGraph (I := I) (J := J) (ι_M := ι_M) (ι_B := ι_B) G)
    (hbip_src : ∀ v ∈ G.sources, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row y ≠ M.row v ∧ M.col y ≠ M.col v)
    (hbip_snk : ∀ v ∈ G.sinks, ∀ s : ι_B, ∀ x y : V,
      G.Adj x y (M.bipParts s).label → M.row x ≠ M.row v ∧ M.col x ≠ M.col v)
    (hphant_out : ∀ p ∉ Set.range M.coordPair,
      ∃ q, (cartesianProd (coordQuotient G M.row) (coordQuotient G M.col)).HasEdge p q) :
    Iso G (vrsp (G.contractSeq M.rowSlices) (G.contractSeq M.colSlices)) :=
  theorem_7_vrsp hacyc M hbip_src hbip_snk fun _ p₁ _ hout _ ↦ hout (hphant_out p₁.1 p₁.2)

end CombinedMainTheorems

end Papers.arxiv_2105_10828
