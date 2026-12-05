module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PartBlowup
public import Papers.arxiv_2112_14943.IrrationalHost

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 4.1 Star-Replacement Reduction and Subgraph Bound (`arXiv:2112.14943v1`)

Star-replacement majorization inside the `(2k + 1)`-st vertex part `V_{2k + 1}` and the `α_k / 6`
Lagrangian upper bound for bounded-order subhypergraphs of `G^*(t)` in Section 4.1 of Zilong Yan
and Yuejian Peng, *"Non-jumping Turán densities of hypergraphs"* (`arXiv:2112.14943v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengSec4StarEdges`, `yanPengSec4StarEdges_def`,
  `yanPengSec4StarReplace`, `yanPengSec4StarReplace_def`, `mem_edges_yanPengSec4StarReplace_iff`.
- `Papers.arxiv_2112_14943.lagrangian_le_yanPengSec4StarReplace_of_antitone`,
  `lagrangian_induceFinset_le_yanPengSec4StarReplace`.
- `Papers.arxiv_2112_14943.lagrangian_yanPengSec4StarReplace_induceFinset_le`,
  `lagrangian_le_yanPengAlpha_div_six_of_embeds_yanPengSec4AlteredHost`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  (Section 4.1, lines 437–439): `yanPengSec4StarEdges`, `yanPengSec4StarReplace`,
  `lagrangian_le_yanPengSec4StarReplace_of_antitone`,
  `lagrangian_induceFinset_le_yanPengSec4StarReplace`.
-  &  (Section 4 & 4.1, lines 419–488):
  `lagrangian_yanPengSec4StarReplace_induceFinset_le`,
  `lagrangian_le_yanPengAlpha_div_six_of_embeds_yanPengSec4AlteredHost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Star-replacement construction and Lagrangian majorization -/

/-- Set of star `3`-edges `{v 0, v 1, v j}` (`2 ≤ j.1`) on `↥U` determined by an enumeration `v`
of `U ∩ yanPengSec4LastPart k t`. -/
noncomputable def yanPengSec4StarEdges {k t : ℕ} {U : Finset (Fin t)}
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    Finset (Finset ↥U) :=
  ((univ : Finset (Fin #(U ∩ yanPengSec4LastPart k t))).filter (fun j ↦ 2 ≤ j.1)).attach.image
    fun ⟨j, hj⟩ ↦
      have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
      {⟨(v ⟨0, by omega⟩).1, (mem_inter.mp (v ⟨0, by omega⟩).2).1⟩,
        ⟨(v ⟨1, by omega⟩).1, (mem_inter.mp (v ⟨1, by omega⟩).2).1⟩,
        ⟨(v j).1, (mem_inter.mp (v j).2).1⟩}

/-- Unapplied structural equation for `yanPengSec4StarEdges`. -/
theorem yanPengSec4StarEdges_def {k t : ℕ} {U : Finset (Fin t)}
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    yanPengSec4StarEdges v =
      ((univ : Finset (Fin #(U ∩ yanPengSec4LastPart k t))).filter (fun j ↦ 2 ≤ j.1)).attach.image
        fun ⟨j, hj⟩ ↦
          have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
          {⟨(v ⟨0, by omega⟩).1, (mem_inter.mp (v ⟨0, by omega⟩).2).1⟩,
            ⟨(v ⟨1, by omega⟩).1, (mem_inter.mp (v ⟨1, by omega⟩).2).1⟩,
            ⟨(v j).1, (mem_inter.mp (v j).2).1⟩} := by rfl

private lemma yanPengSec4StarEdges_card {k t : ℕ} {U : Finset (Fin t)}
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t))
    {e : Finset ↥U} (he : e ∈ yanPengSec4StarEdges v) : #e = 3 := by
  rw [yanPengSec4StarEdges_def] at he
  rcases mem_image.mp he with ⟨⟨j, hj⟩, _, rfl⟩
  have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
  let i0 : Fin #(U ∩ yanPengSec4LastPart k t) := ⟨0, by omega⟩
  let i1 : Fin #(U ∩ yanPengSec4LastPart k t) := ⟨1, by omega⟩
  let uOf (i : Fin #(U ∩ yanPengSec4LastPart k t)) : ↥U := ⟨(v i).1, (mem_inter.mp (v i).2).1⟩
  have huOf_inj : Function.Injective uOf := fun a b hab ↦
    v.injective (Subtype.ext (show (uOf a).1 = (uOf b).1 from congr_arg Subtype.val hab))
  have hne : ∀ a b : Fin #(U ∩ yanPengSec4LastPart k t), a.1 ≠ b.1 → uOf a ≠ uOf b :=
    fun a b hab h ↦ hab (congr_arg Fin.val (huOf_inj h))
  have h01 : uOf i0 ≠ uOf i1 := hne i0 i1 (by dsimp [i0, i1]; omega)
  have h0j : uOf i0 ≠ uOf j := hne i0 j (by dsimp [i0]; omega)
  have h1j : uOf i1 ≠ uOf j := hne i1 j (by dsimp [i1]; omega)
  change #({uOf i0, uOf i1, uOf j} : Finset ↥U) = 3
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h01, h0j⟩),
    card_insert_of_notMem (by simp only [mem_singleton]; exact h1j), card_singleton]

/-- Star-replaced `3`-uniform hypergraph `N` on `↥U`, obtained from `M` by deleting all edges
contained in `U ∩ yanPengSec4LastPart k t` and inserting the star triples `{v 0, v 1, v j}` for
all `2 ≤ j.1`. -/
noncomputable def yanPengSec4StarReplace {k t : ℕ} {U : Finset (Fin t)}
    (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    UniformHypergraph 3 ↥U where
  edges := (M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) ∪
    yanPengSec4StarEdges v
  edge_card e he := by
    rcases mem_union.mp he with heM | heS
    · exact M.edge_card e (mem_filter.mp heM).1
    · exact yanPengSec4StarEdges_card v heS

/-- Unapplied structural equation for `yanPengSec4StarReplace`. -/
theorem yanPengSec4StarReplace_def {k t : ℕ} {U : Finset (Fin t)} (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    yanPengSec4StarReplace M v =
      ⟨(M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) ∪
        yanPengSec4StarEdges v,
      fun e he ↦ by
        rcases mem_union.mp he with heM | heS
        · exact M.edge_card e (mem_filter.mp heM).1
        · exact yanPengSec4StarEdges_card v heS⟩ := by rfl

/-- Characterization of edge membership in `yanPengSec4StarReplace M v`. -/
@[simp, grind =] theorem mem_edges_yanPengSec4StarReplace_iff {k t : ℕ} {U : Finset (Fin t)}
    {M : UniformHypergraph 3 ↥U}
    {v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)}
    {e : Finset ↥U} :
    e ∈ (yanPengSec4StarReplace M v).edges ↔
      (e ∈ M.edges ∧ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) ∨
      ∃ (j : Fin #(U ∩ yanPengSec4LastPart k t)) (hj : 2 ≤ j.1),
        e = {⟨(v ⟨0, by omega⟩).1, (mem_inter.mp (v ⟨0, by omega⟩).2).1⟩,
          ⟨(v ⟨1, by omega⟩).1, (mem_inter.mp (v ⟨1, by omega⟩).2).1⟩,
          ⟨(v j).1, (mem_inter.mp (v j).2).1⟩} := by
  rw [yanPengSec4StarReplace_def]; dsimp only
  rw [mem_union, mem_filter]; refine or_congr_right ?_
  rw [yanPengSec4StarEdges_def, mem_image]
  exact ⟨fun ⟨⟨j, hj⟩, _, h⟩ ↦ ⟨j, (mem_filter.mp hj).2, h.symm⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩, mem_attach _ _, h.symm⟩⟩

private lemma disjoint_cross_starEdges {k t : ℕ} {U : Finset (Fin t)}
    (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    Disjoint (M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t)
      (yanPengSec4StarEdges v) := by
  rw [Finset.disjoint_left]; intro e heM heS
  have hnot := (mem_filter.mp heM).2; rw [yanPengSec4StarEdges_def] at heS
  rcases mem_image.mp heS with ⟨⟨j, hj⟩, _, rfl⟩
  apply hnot; intro u hu; simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact (mem_inter.mp (v ⟨0, by have := (mem_filter.mp hj).2; omega⟩).2).2
  · exact (mem_inter.mp (v ⟨1, by have := (mem_filter.mp hj).2; omega⟩).2).2
  · exact (mem_inter.mp (v j).2).2

private lemma sum_yanPengSec4StarEdges_eq {k t : ℕ} {U : Finset (Fin t)}
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t))
    (z : ↥U → ℝ) :
    let uOf (i : Fin #(U ∩ yanPengSec4LastPart k t)) : ↥U :=
      ⟨(v i).1, (mem_inter.mp (v i).2).1⟩
    ∑ e ∈ yanPengSec4StarEdges v, ∏ u ∈ e, z u =
      ∑ j ∈ (univ : Finset (Fin #(U ∩ yanPengSec4LastPart k t))).filter (fun j ↦ 2 ≤ j.1),
        (∏ i ∈ (univ : Finset (Fin #(U ∩ yanPengSec4LastPart k t))).filter (fun i ↦ i.1 < 2),
          z (uOf i)) * z (uOf j) := by
  intro uOf
  have huOf_inj : Function.Injective uOf := fun a b hab ↦
    v.injective (Subtype.ext (show (uOf a).1 = (uOf b).1 from congr_arg Subtype.val hab))
  rw [yanPengSec4StarEdges_def, sum_image]
  · rw [← sum_attach (univ.filter fun j : Fin #(U ∩ yanPengSec4LastPart k t) ↦ 2 ≤ j.1)]
    refine sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
    let i0 : Fin #(U ∩ yanPengSec4LastPart k t) := ⟨0, by omega⟩
    let i1 : Fin #(U ∩ yanPengSec4LastPart k t) := ⟨1, by omega⟩
    have hne : ∀ a b : Fin #(U ∩ yanPengSec4LastPart k t), a.1 ≠ b.1 → uOf a ≠ uOf b :=
      fun a b hab h ↦ hab (congr_arg Fin.val (huOf_inj h))
    have h01 : uOf i0 ≠ uOf i1 := hne i0 i1 (by dsimp [i0, i1]; omega)
    have h0j : uOf i0 ≠ uOf j := hne i0 j (by dsimp [i0]; omega)
    have h1j : uOf i1 ≠ uOf j := hne i1 j (by dsimp [i1]; omega)
    have hlt2 : (univ : Finset (Fin #(U ∩ yanPengSec4LastPart k t))).filter (fun i ↦ i.1 < 2) =
        {i0, i1} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
        i0, i1]; omega
    rw [hlt2, prod_pair (show i0 ≠ i1 by simp [Fin.ext_iff, i0, i1])]
    change ∏ u ∈ {uOf i0, uOf i1, uOf j}, z u = (z (uOf i0) * z (uOf i1)) * z (uOf j)
    rw [prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h01, h0j⟩),
      prod_pair h1j, mul_assoc]
  · rintro ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ heq
    have h1 : 2 ≤ j₁.1 := (mem_filter.mp hj₁).2; have h2 : 2 ≤ j₂.1 := (mem_filter.mp hj₂).2
    change ({uOf ⟨0, by omega⟩, uOf ⟨1, by omega⟩, uOf j₁} : Finset ↥U) =
      {uOf ⟨0, by omega⟩, uOf ⟨1, by omega⟩, uOf j₂} at heq
    have hmem : uOf j₁ ∈ ({uOf ⟨0, by omega⟩, uOf ⟨1, by omega⟩, uOf j₂} : Finset ↥U) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h0 | h1' | hj12
    · have := congr_arg Fin.val (huOf_inj h0); dsimp only at this; omega
    · have := congr_arg Fin.val (huOf_inj h1'); dsimp only at this; omega
    · exact Subtype.ext (huOf_inj hj12)

/-- For any `3`-uniform hypergraph `M` on `↥U` whose induced subhypergraphs inside
`U ∩ yanPengSec4LastPart k t` satisfy `#edges ≤ #V₀ - 2` whenever `3 ≤ #V₀`, if `v` enumerates
`U ∩ yanPengSec4LastPart k t` so that an optimal weight of `M` is antitone along `v`, then
`M.lagrangian ≤ (yanPengSec4StarReplace M v).lagrangian`. -/
theorem lagrangian_le_yanPengSec4StarReplace_of_antitone {k t : ℕ} {U : Finset (Fin t)}
    (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t))
    (hsparse : ∀ V₀ : Finset ↥U,
      (∀ u ∈ V₀, u.1 ∈ yanPengSec4LastPart k t) → 3 ≤ #V₀ → #(M.induce V₀).edges ≤ #V₀ - 2)
    {z : ↥U → ℝ} (hz : M.IsOptimalWeight z)
    (hanti : Antitone (fun i : Fin #(U ∩ yanPengSec4LastPart k t) ↦
      z ⟨(v i).1, (mem_inter.mp (v i).2).1⟩)) :
    M.lagrangian ≤ (yanPengSec4StarReplace M v).lagrangian := by
  rcases isOptimalWeight_iff.mp hz with ⟨hzSimp, hzEq⟩
  rcases mem_simplexSet_iff.mp hzSimp with ⟨hz_nn, _⟩
  let sLast := #(U ∩ yanPengSec4LastPart k t)
  let uOf : Fin sLast ↪ ↥U :=
    ⟨fun i ↦ ⟨(v i).1, (mem_inter.mp (v i).2).1⟩, fun a b h ↦ by
      have hval : (⟨(v a).1, (mem_inter.mp (v a).2).1⟩ : ↥U).1 =
          (⟨(v b).1, (mem_inter.mp (v b).2).1⟩ : ↥U).1 := congr_arg Subtype.val h
      exact v.injective (Subtype.ext hval)⟩
  let H_last : UniformHypergraph 3 (Fin sLast) :=
    ⟨(univ.powersetCard 3).filter fun f ↦ f.map uOf ∈ M.edges,
      fun _ hf ↦ (mem_powersetCard.mp (mem_filter.mp hf).1).2⟩
  have hH_sparse : ∀ V₀ : Finset (Fin sLast), 3 ≤ #V₀ → #(H_last.induce V₀).edges ≤ #V₀ - 3 + 1 :=
    fun V₀ hV₀ ↦ by
      have hmap_sub : (H_last.induce V₀).edges.map (Finset.mapEmbedding uOf).toEmbedding ⊆
          (M.induce (V₀.map uOf)).edges := by
        intro e he; rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
        rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfV₀⟩
        exact mem_induce_edges_iff.mpr ⟨(mem_filter.mp hfH).2, fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩; exact mem_map_of_mem uOf (hfV₀ hi)⟩
      have hle1 : #(H_last.induce V₀).edges ≤ #(M.induce (V₀.map uOf)).edges := by
        rw [← card_map (Finset.mapEmbedding uOf).toEmbedding]; exact card_le_card hmap_sub
      have hle2 := hsparse (V₀.map uOf)
        (fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩; exact (mem_inter.mp (v i).2).2)
        (by rw [card_map]; exact hV₀)
      rw [card_map] at hle2; omega
  have hM_split : M.lagrangianPoly z =
      (∑ e ∈ M.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t), ∏ u ∈ e, z u) +
      H_last.lagrangianPoly (z ∘ uOf) := by
    rw [lagrangianPoly_def, ← sum_filter_not_add_sum_filter M.edges
      (fun e ↦ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t)]
    congr 1; rw [lagrangianPoly_def]
    refine (sum_bij (fun (f : Finset (Fin sLast)) _ ↦ f.map uOf) ?_ ?_ ?_ ?_).symm
    · intro f hf; refine mem_filter.mpr ⟨(mem_filter.mp hf).2, fun u hu ↦ ?_⟩
      rcases Finset.mem_map.mp hu with ⟨i, _, rfl⟩; exact (mem_inter.mp (v i).2).2
    · intro f₁ _ f₂ _ h; exact (Finset.mapEmbedding uOf).injective h
    · intro e he; rcases mem_filter.mp he with ⟨heM, heL⟩
      let invU (u : ↥U) (hu : u.1 ∈ yanPengSec4LastPart k t) : Fin sLast :=
        v.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩
      let f : Finset (Fin sLast) := e.attach.image fun ⟨u, hu⟩ ↦ invU u (heL u hu)
      have hf_map : f.map uOf = e := by
        ext u; rw [Finset.mem_map]; constructor
        · rintro ⟨i, hi, rfl⟩; rcases mem_image.mp hi with ⟨⟨w, hw⟩, _, rfl⟩
          have heq : uOf (invU w (heL w hw)) = w := Subtype.ext (by
            change (v (v.symm ⟨w.1, mem_inter.mpr ⟨w.2, heL w hw⟩⟩)).1 = w.1; simp)
          rw [heq]; exact hw
        · intro hu
          refine ⟨invU u (heL u hu), mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩, Subtype.ext ?_⟩
          change (v (v.symm ⟨u.1, mem_inter.mpr ⟨u.2, heL u hu⟩⟩)).1 = u.1; simp
      refine ⟨f, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, hf_map⟩
      · rw [← card_map uOf, hf_map]; exact M.edge_card e heM
      · rwa [hf_map]
    · intro f _; exact (prod_map f uOf z).symm
  have hstar := lagrangianPoly_le_star_of_sparse (r := 3) (by norm_num) H_last hH_sparse hanti
    (fun i ↦ hz_nn (uOf i))
  have hN_poly : (yanPengSec4StarReplace M v).lagrangianPoly z =
      (∑ e ∈ M.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t), ∏ u ∈ e, z u) +
      ∑ j ∈ (univ : Finset (Fin sLast)).filter (fun j ↦ 2 ≤ j.1),
        (∏ i ∈ (univ : Finset (Fin sLast)).filter (fun i ↦ i.1 < 2), z (uOf i)) * z (uOf j) := by
    rw [lagrangianPoly_def, yanPengSec4StarReplace_def]; dsimp only
    rw [sum_union (disjoint_cross_starEdges M v), sum_yanPengSec4StarEdges_eq v z]; rfl
  rw [← hzEq, hM_split]
  exact (add_le_add_right hstar _).trans
    (hN_poly ▸ (yanPengSec4StarReplace M v).lagrangianPoly_le_lagrangian hzSimp)

private lemma induceFinset_cross_edges_eq {k t : ℕ}
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) (U : Finset (Fin t)) :
    (((yanPengSec4AlteredHost k t A).induceFinset U).edges.filter
      fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) =
    (((yanPengSec4Host k t).induceFinset U).edges.filter
      fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) := by
  ext e; simp only [mem_filter, mem_edges_induceFinset_iff, mem_edges_yanPengSec4AlteredHost_iff]
  refine and_congr_left fun hnot ↦ ⟨?_, Or.inl⟩
  rintro (hG | ⟨f, _, hf_eq⟩)
  · exact hG
  · exfalso; apply hnot; intro u hu
    have hmem : u.1 ∈ f.map (yanPengSec4LastPartEmb k t) := by
      rw [hf_eq]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hmem with ⟨j, _, hj_eq⟩
    rw [← hj_eq, mem_yanPengSec4LastPart_iff, yanPengSec4LastPartEmb_apply_val]; omega

private noncomputable def lastPartRelabelEquiv {k t : ℕ} {U : Finset (Fin t)}
    (v₁ v₂ : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) : ↥U ≃ ↥U where
  toFun u :=
    if hu : u.1 ∈ yanPengSec4LastPart k t then
      let j := v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩
      ⟨(v₂ j).1, (mem_inter.mp (v₂ j).2).1⟩
    else u
  invFun u :=
    if hu : u.1 ∈ yanPengSec4LastPart k t then
      let j := v₂.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩
      ⟨(v₁ j).1, (mem_inter.mp (v₁ j).2).1⟩
    else u
  left_inv u := by
    dsimp only; split_ifs with hu h2
    · apply Subtype.ext; dsimp only
      have hsub : (⟨(v₂ (v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).1,
          mem_inter.mpr ⟨(mem_inter.mp (v₂ _).2).1, h2⟩⟩ : ↥(U ∩ yanPengSec4LastPart k t)) =
          v₂ (v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩) := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · exact absurd (mem_inter.mp (v₂ (v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).2).2 h2
    · rfl
  right_inv u := by
    dsimp only; split_ifs with hu h2
    · apply Subtype.ext; dsimp only
      have hsub : (⟨(v₁ (v₂.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).1,
          mem_inter.mpr ⟨(mem_inter.mp (v₁ _).2).1, h2⟩⟩ : ↥(U ∩ yanPengSec4LastPart k t)) =
          v₁ (v₂.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩) := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · exact absurd (mem_inter.mp (v₁ (v₂.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).2).2 h2
    · rfl

private lemma lastPartRelabelEquiv_apply {k t : ℕ} {U : Finset (Fin t)}
    (v₁ v₂ : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) (u : ↥U) :
    lastPartRelabelEquiv v₁ v₂ u =
      if hu : u.1 ∈ yanPengSec4LastPart k t then
        ⟨(v₂ (v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).1,
          (mem_inter.mp (v₂ (v₁.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)).2).1⟩
      else u := rfl

private lemma lastPartRelabelEquiv_apply_uOf {k t : ℕ} {U : Finset (Fin t)}
    (v₁ v₂ : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t))
    (j : Fin #(U ∩ yanPengSec4LastPart k t)) :
    lastPartRelabelEquiv v₁ v₂ ⟨(v₁ j).1, (mem_inter.mp (v₁ j).2).1⟩ =
      ⟨(v₂ j).1, (mem_inter.mp (v₂ j).2).1⟩ := by
  rw [lastPartRelabelEquiv_apply]; split_ifs with hj
  · apply Subtype.ext; dsimp only
    have hsub : (⟨(v₁ j).1, mem_inter.mpr ⟨(mem_inter.mp (v₁ j).2).1, hj⟩⟩ :
        ↥(U ∩ yanPengSec4LastPart k t)) = v₁ j := Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]
  · exact absurd (mem_inter.mp (v₁ j).2).2 hj

private lemma card_map_equiv_inter_eq {α : Type*} [DecidableEq α] {U : Finset α}
    (τ : ↥U ≃ ↥U) (f : Finset ↥U) (S : Finset α)
    (hS : ∀ u : ↥U, (τ u).1 ∈ S ↔ u.1 ∈ S) :
    #(((f.map τ.toEmbedding).map (Function.Embedding.subtype _)) ∩ S) =
      #((f.map (Function.Embedding.subtype _)) ∩ S) := by
  refine card_bij (fun x hx ↦ (τ.symm ⟨x, by
      rcases Finset.mem_map.mp (mem_inter.mp hx).1 with ⟨u, _, rfl⟩; exact u.2⟩).1) ?_ ?_ ?_
  · intro x hx; rcases mem_inter.mp hx with ⟨hx_map, hxS⟩
    rcases Finset.mem_map.mp hx_map with ⟨w, hw_map, rfl⟩
    rcases Finset.mem_map.mp hw_map with ⟨u, hu_f, rfl⟩
    have hsym_eq : (τ.symm ⟨(Function.Embedding.subtype _ (τ.toEmbedding u)),
        (τ u).2⟩).1 = u.1 := congr_arg Subtype.val (Equiv.symm_apply_apply τ u)
    refine mem_inter.mpr ⟨Finset.mem_map.mpr ⟨u, hu_f, hsym_eq.symm⟩, ?_⟩
    rw [hsym_eq]; exact (hS u).mp hxS
  · intro _ _ _ _ hval; exact congr_arg Subtype.val (τ.symm.injective (Subtype.ext hval))
  · intro y hy; rcases mem_inter.mp hy with ⟨hy_map, hyS⟩
    rcases Finset.mem_map.mp hy_map with ⟨u, hu_f, rfl⟩
    refine ⟨(τ u).1, mem_inter.mpr ⟨Finset.mem_map.mpr ⟨τ u,
      Finset.mem_map.mpr ⟨u, hu_f, rfl⟩, rfl⟩, (hS u).mpr hyS⟩, ?_⟩
    exact congr_arg Subtype.val (Equiv.symm_apply_apply τ u)

private lemma map_starReplace_induceFinset_subset {k t : ℕ}
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) (U : Finset (Fin t))
    (v₁ v₂ : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    let M := (yanPengSec4AlteredHost k t A).induceFinset U
    ((yanPengSec4StarReplace M v₁).mapEquiv (lastPartRelabelEquiv v₁ v₂)).edges ⊆
      (yanPengSec4StarReplace M v₂).edges := by
  intro M e he
  let τ := lastPartRelabelEquiv v₁ v₂
  have hτ_last : ∀ u : ↥U, (τ u).1 ∈ yanPengSec4LastPart k t ↔ u.1 ∈ yanPengSec4LastPart k t :=
    fun u ↦ by
      dsimp only [τ]; rw [lastPartRelabelEquiv_apply]; split_ifs with hu
      · exact ⟨fun _ ↦ hu, fun _ ↦ (mem_inter.mp (v₂ _).2).2⟩
      · exact Iff.rfl
  have hτ_part : ∀ (i : Fin (2 * k)) (u : ↥U),
      (τ u).1 ∈ yanPengSec4Part k t i ↔ u.1 ∈ yanPengSec4Part k t i := fun i u ↦ by
    dsimp only [τ]; rw [lastPartRelabelEquiv_apply]; split_ifs with hu
    · exact iff_of_false
        (Finset.disjoint_right.mp (disjoint_yanPengSec4Part_lastPart k t i)
          (mem_inter.mp (v₂ _).2).2)
        (Finset.disjoint_right.mp (disjoint_yanPengSec4Part_lastPart k t i) hu)
    · exact Iff.rfl
  rw [edges_mapEquiv] at he; rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
  change f.map τ.toEmbedding ∈ (yanPengSec4StarReplace M v₂).edges
  rcases mem_edges_yanPengSec4StarReplace_iff.mp hf with ⟨hfM, hf_not⟩ | ⟨j, hj, rfl⟩
  · refine mem_edges_yanPengSec4StarReplace_iff.mpr (Or.inl ⟨?_, ?_⟩)
    · have hf_cross : f ∈ (((yanPengSec4AlteredHost k t A).induceFinset U).edges.filter
          fun g ↦ ¬ ∀ u ∈ g, u.1 ∈ yanPengSec4LastPart k t) := mem_filter.mpr ⟨hfM, hf_not⟩
      rw [induceFinset_cross_edges_eq] at hf_cross
      have hfH := mem_edges_yanPengSec4Host_iff_inter.mp
        (mem_edges_induceFinset_iff.mp (mem_filter.mp hf_cross).1)
      rw [mem_edges_induceFinset_iff, mem_edges_yanPengSec4AlteredHost_iff]
      refine Or.inl (mem_edges_yanPengSec4Host_iff_inter.mpr ⟨by
          rw [card_map, card_map]; exact M.edge_card f hfM,
        by rw [card_map_equiv_inter_eq τ f _ hτ_last]; exact hfH.2.1,
        fun i ↦ by rw [card_map_equiv_inter_eq τ f _ (hτ_part i)]; exact hfH.2.2 i⟩)
    · intro h_all; apply hf_not; intro u hu
      exact (hτ_last u).mp (h_all (τ u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
  · refine mem_edges_yanPengSec4StarReplace_iff.mpr (Or.inr ⟨j, hj, ?_⟩)
    ext w; simp only [Finset.mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (lastPartRelabelEquiv_apply_uOf v₁ v₂ ⟨0, by omega⟩)
      · exact Or.inr (Or.inl (lastPartRelabelEquiv_apply_uOf v₁ v₂ ⟨1, by omega⟩))
      · exact Or.inr (Or.inr (lastPartRelabelEquiv_apply_uOf v₁ v₂ j))
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, Or.inl rfl, lastPartRelabelEquiv_apply_uOf v₁ v₂ ⟨0, by omega⟩⟩
      · exact ⟨_, Or.inr (Or.inl rfl), lastPartRelabelEquiv_apply_uOf v₁ v₂ ⟨1, by omega⟩⟩
      · exact ⟨_, Or.inr (Or.inr rfl), lastPartRelabelEquiv_apply_uOf v₁ v₂ j⟩

/-- For any induced subhypergraph `M = (yanPengSec4AlteredHost k t A).induceFinset U` with
`#(U ∩ yanPengSec4LastPart k t) ≤ s` where `A` is `s`-locally-sparse, and for any enumeration `v`
of `U ∩ yanPengSec4LastPart k t`, `M.lagrangian ≤ (yanPengSec4StarReplace M v).lagrangian`. -/
theorem lagrangian_induceFinset_le_yanPengSec4StarReplace {k t s : ℕ}
    {A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))} (hA : A.IsLocallySparse s)
    {U : Finset (Fin t)} (hU : #(U ∩ yanPengSec4LastPart k t) ≤ s)
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    ((yanPengSec4AlteredHost k t A).induceFinset U).lagrangian ≤
      (yanPengSec4StarReplace ((yanPengSec4AlteredHost k t A).induceFinset U) v).lagrangian := by
  classical
  let M := (yanPengSec4AlteredHost k t A).induceFinset U
  by_cases hUne : U.Nonempty
  · have : Nonempty ↥U := hUne.to_subtype
    rcases M.exists_isOptimalWeight with ⟨z, hz⟩
    let sLast := #(U ∩ yanPengSec4LastPart k t)
    let uOf (i : Fin sLast) : ↥U := ⟨(v i).1, (mem_inter.mp (v i).2).1⟩
    let σ : Equiv.Perm (Fin sLast) := Tuple.sortDesc (fun i ↦ z (uOf i))
    let v' : Fin sLast ≃ ↥(U ∩ yanPengSec4LastPart k t) := σ.trans v
    have hanti : Antitone (fun i : Fin sLast ↦ z ⟨(v' i).1, (mem_inter.mp (v' i).2).1⟩) :=
      Tuple.antitone_sortDesc (fun i ↦ z (uOf i))
    have hsparse : ∀ V₀ : Finset ↥U,
        (∀ u ∈ V₀, u.1 ∈ yanPengSec4LastPart k t) → 3 ≤ #V₀ → #(M.induce V₀).edges ≤ #V₀ - 2 := by
      intro V₀ hV₀L hV₀3
      have hV₀_le_sLast : #V₀ ≤ sLast := by
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun x hx ↦ ?_
        rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; exact mem_inter.mpr ⟨u.2, hV₀L u hu⟩
      let pull (u : ↥U) (hu : u.1 ∈ yanPengSec4LastPart k t) : Fin (yanPengPartLarge k t) :=
        ⟨u.1.1 - 2 * k * yanPengPartSmall k t, by
          have h1 := mem_yanPengSec4LastPart_iff.mp hu; have h2 := u.1.2
          rw [yanPengPartLarge_def]; omega⟩
      have hpull_emb : ∀ (u : ↥U) (hu : u.1 ∈ yanPengSec4LastPart k t),
          yanPengSec4LastPartEmb k t (pull u hu) = u.1 := fun u hu ↦ by
        exact Fin.ext (by simp [pull, Nat.add_sub_of_le (mem_yanPengSec4LastPart_iff.mp hu)])
      let W₀ : Finset (Fin (yanPengPartLarge k t)) :=
        V₀.attach.image fun ⟨u, hu⟩ ↦ pull u (hV₀L u hu)
      have hW₀_card : #W₀ = #V₀ := by
        dsimp only [W₀]; rw [card_image_of_injOn, card_attach]
        rintro ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ _ heq
        have h1 := congr_arg (yanPengSec4LastPartEmb k t) heq
        rw [hpull_emb u₁ (hV₀L u₁ hu₁), hpull_emb u₂ (hV₀L u₂ hu₂)] at h1
        exact Subtype.ext (Subtype.ext h1)
      have hM_le_A : #(M.induce V₀).edges ≤ #(A.induce W₀).edges := by
        let liftMap (f : Finset (Fin (yanPengPartLarge k t))) : Finset ↥U :=
          (univ : Finset ↥U).filter fun u ↦ u.1 ∈ f.map (yanPengSec4LastPartEmb k t)
        have hsub_img : (M.induce V₀).edges ⊆ (A.induce W₀).edges.image liftMap := by
          intro e he; rcases mem_induce_edges_iff.mp he with ⟨heM, heV₀⟩
          rcases mem_edges_yanPengSec4AlteredHost_iff.mp (mem_edges_induceFinset_iff.mp heM) with
            heG | ⟨f, hfA, hfe⟩
          · exfalso; rcases mem_edges_yanPengSec4Host_iff_inter.mp heG with ⟨hc, hL, _⟩
            have hsubL : e.map (Function.Embedding.subtype _) ⊆ yanPengSec4LastPart k t := by
              intro x hx; rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hV₀L u (heV₀ hu)
            rw [inter_eq_left.mpr hsubL] at hL; omega
          · refine mem_image.mpr ⟨f, mem_induce_edges_iff.mpr ⟨hfA, ?_⟩, ?_⟩
            · intro j hj
              have hmem : yanPengSec4LastPartEmb k t j ∈ e.map (Function.Embedding.subtype _) := by
                rw [← hfe]; exact mem_map_of_mem _ hj
              rcases Finset.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
              have hj_eq : pull u (hV₀L u (heV₀ hu)) = j :=
                (yanPengSec4LastPartEmb k t).injective
                  ((hpull_emb u (hV₀L u (heV₀ hu))).trans hu_eq)
              exact mem_image.mpr ⟨⟨u, heV₀ hu⟩, mem_attach _ _, hj_eq⟩
            · ext u; simp only [liftMap, mem_filter, mem_univ, true_and]
              rw [hfe, Finset.mem_map]
              exact ⟨fun ⟨w, hw, hwu⟩ ↦ Subtype.ext hwu ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
        exact (card_le_card hsub_img).trans card_image_le
      have hA_bound := isLocallySparse_iff.mp hA W₀ (by rw [hW₀_card]; exact hV₀3)
        (by rw [hW₀_card]; exact hV₀_le_sLast.trans hU)
      rw [hW₀_card] at hA_bound; omega
    have h1 := lagrangian_le_yanPengSec4StarReplace_of_antitone M v' hsparse hz hanti
    have h2 : (yanPengSec4StarReplace M v').lagrangian ≤
        (yanPengSec4StarReplace M v).lagrangian := by
      rw [← lagrangian_mapEquiv (lastPartRelabelEquiv v' v)]
      exact lagrangian_mono_subset (map_starReplace_induceFinset_subset A U v' v)
    exact h1.trans h2
  · rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
    have : IsEmpty ↥(∅ : Finset (Fin t)) := ⟨fun u ↦ notMem_empty u.1 u.2⟩
    rw [lagrangian_of_isEmpty, lagrangian_of_isEmpty]

/-! ### 2. Reduced simplex bound `≤ α_k / 6` for bounded-order subhypergraphs -/

/-- For `k ≥ 2`, the star-replaced subhypergraph of `(yanPengSec4AlteredHost k t A).induceFinset U`
has Lagrangian at most `yanPengAlpha k / 6`. -/
theorem lagrangian_yanPengSec4StarReplace_induceFinset_le {k t : ℕ} (hk : 2 ≤ k)
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) (U : Finset (Fin t))
    (v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t)) :
    (yanPengSec4StarReplace ((yanPengSec4AlteredHost k t A).induceFinset U) v).lagrangian ≤
      yanPengAlpha k / 6 := by
  have hk1 : 1 ≤ k := by omega
  let M := (yanPengSec4AlteredHost k t A).induceFinset U
  let N := yanPengSec4StarReplace M v
  by_cases hUne : U.Nonempty
  · have : Nonempty ↥U := hUne.to_subtype
    rcases N.exists_isOptimalWeight with ⟨z, hzOpt⟩
    rcases isOptimalWeight_iff.mp hzOpt with ⟨hzSimp, hzEq⟩
    rcases mem_simplexSet_iff.mp hzSimp with ⟨hz_nn, hz_sum⟩
    let sLast := #(U ∩ yanPengSec4LastPart k t)
    let uOf (i : Fin sLast) : ↥U := ⟨(v i).1, (mem_inter.mp (v i).2).1⟩
    have huOf_inj : Function.Injective uOf := fun a b hab ↦
      v.injective (Subtype.ext (show (uOf a).1 = (uOf b).1 from congr_arg Subtype.val hab))
    let S₁ : Finset ↥U := ((univ : Finset (Fin sLast)).filter fun i ↦ i.1 < 2).image uOf
    let S₂ : Finset ↥U := ((univ : Finset (Fin sLast)).filter fun i ↦ 2 ≤ i.1).image uOf
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases mem_image.mp hu1 with ⟨i1, hi1, rfl⟩; rcases mem_image.mp hu2 with ⟨i2, hi2, h2⟩
      have heq := huOf_inj h2
      have h1 := (mem_filter.mp hi1).2; have h2' := (mem_filter.mp hi2).2; omega
    let B (i : Fin (2 * k)) : Finset ↥U := univ.filter fun u : ↥U ↦ u.1 ∈ yanPengSec4Part k t i
    let P_U : Finset ↥U := univ.biUnion B
    let Q_U : Finset ↥U := univ.filter fun u : ↥U ↦ u.1 ∈ yanPengSec4LastPart k t
    have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro u hui huj
      exact Finset.disjoint_left.mp (disjoint_yanPengSec4Part hij)
        (mem_filter.mp hui).2 (mem_filter.mp huj).2
    have hPQ_disj : Disjoint P_U Q_U := by
      rw [Finset.disjoint_left]; intro u huP huQ
      rcases mem_biUnion.mp huP with ⟨i, _, hui⟩
      exact Finset.disjoint_left.mp (disjoint_yanPengSec4Part_lastPart k t i)
        (mem_filter.mp hui).2 (mem_filter.mp huQ).2
    have hPQ_union : P_U ∪ Q_U = univ := by
      ext u; simp only [P_U, Q_U, B, mem_union, mem_biUnion, mem_filter, mem_univ, true_and,
        iff_true]
      by_cases hL : u.1 ∈ yanPengSec4LastPart k t
      · exact Or.inr hL
      · left
        have hlt : u.1.1 < 2 * k * yanPengPartSmall k t := by
          rw [mem_yanPengSec4LastPart_iff] at hL; omega
        have hmem : u.1 ∈ univ.biUnion (yanPengSec4Part k t) := by
          rw [biUnion_yanPengSec4Part_eq]; exact mem_filter.mpr ⟨mem_univ _, hlt⟩
        rcases mem_biUnion.mp hmem with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    have hS_union : S₁ ∪ S₂ = Q_U := by
      ext u; simp only [S₁, S₂, Q_U, mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (mem_inter.mp (v i).2).2
      · intro huL
        let j := v.symm ⟨u.1, mem_inter.mpr ⟨u.2, huL⟩⟩
        have huj : uOf j = u := Subtype.ext (by
          change (v (v.symm ⟨u.1, mem_inter.mpr ⟨u.2, huL⟩⟩)).1 = u.1; simp)
        rcases lt_or_ge j.1 2 with hlt | hge
        · exact Or.inl ⟨j, hlt, huj⟩
        · exact Or.inr ⟨j, hge, huj⟩
    let p : Fin (2 * k) → ℝ := fun i ↦ ∑ u ∈ B i, z u
    let w₁ : ℝ := ∑ i : Fin (2 * k), p i
    let a : ℝ := ∑ u ∈ S₁, z u
    let b : ℝ := ∑ u ∈ S₂, z u
    have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ sum_nonneg fun u _ ↦ hz_nn u
    have hw₁_eq : w₁ = ∑ u ∈ P_U, z u := by
      dsimp only [w₁, p, P_U]; exact (sum_biUnion fun i _ j _ hij ↦ hB_disj hij).symm
    have hw₁_nn : 0 ≤ w₁ := sum_nonneg fun i _ ↦ hp_nn i
    have ha_nn : 0 ≤ a := sum_nonneg fun u _ ↦ hz_nn u
    have hb_nn : 0 ≤ b := sum_nonneg fun u _ ↦ hz_nn u
    have hab_eq : a + b = ∑ u ∈ Q_U, z u := by rw [← sum_union hS₁₂_disj, hS_union]
    have hsum1 : w₁ + a + b = 1 := by
      rw [add_assoc, hw₁_eq, hab_eq, ← sum_union hPQ_disj, hPQ_union]; exact hz_sum
    let T_U (r : ℕ) := (P_U.powersetCard r).filter fun g ↦ ∀ i : Fin (2 * k), #(g ∩ B i) ≤ 1
    let E_U (r s : ℕ) := ((P_U ∪ Q_U).powersetCard (r + s)).filter
      fun e ↦ e ∩ P_U ∈ T_U r ∧ #(e ∩ Q_U) = s
    have hcross_eq : M.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec4LastPart k t) =
        E_U 3 0 ∪ (E_U 2 1 ∪ E_U 1 2) := by
      rw [induceFinset_cross_edges_eq]; ext e
      have hcard_split : #e = #(e ∩ P_U) + #(e ∩ Q_U) := by
        rw [← card_union_of_disjoint (hPQ_disj.mono inter_subset_right inter_subset_right),
          ← inter_union_distrib_left, hPQ_union, inter_univ]
      have hsub_card : ∀ (S : Finset (Fin t)),
          #((e.map (Function.Embedding.subtype _)) ∩ S) =
            #(e ∩ univ.filter fun u : ↥U ↦ u.1 ∈ S) := fun S ↦ by
        refine (card_bij (fun (u : ↥U) _ ↦ u.1)
          (fun u hu ↦ mem_inter.mpr ⟨Finset.mem_map.mpr ⟨u, (mem_inter.mp hu).1, rfl⟩,
            (mem_filter.mp (mem_inter.mp hu).2).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_).symm
        rcases mem_inter.mp hx with ⟨hx_map, hxS⟩
        rcases Finset.mem_map.mp hx_map with ⟨u, hue, rfl⟩
        exact ⟨u, mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩, rfl⟩
      have hB_inter : ∀ i : Fin (2 * k), (e ∩ P_U) ∩ B i = e ∩ B i := fun i ↦ by
        rw [inter_assoc, inter_eq_right.mpr (subset_biUnion_of_mem B (mem_univ i))]
      simp only [mem_filter, mem_edges_induceFinset_iff, mem_edges_yanPengSec4Host_iff_inter,
        card_map, hsub_card, E_U, T_U, hPQ_union, mem_union, mem_powersetCard, subset_univ,
        true_and, inter_subset_right, hB_inter]
      change ((#e = 3 ∧ #(e ∩ Q_U) ≤ 2 ∧ _) ∧ _) ↔ _
      constructor
      · rintro ⟨⟨hc, hL, hall⟩, _⟩
        rcases (by omega : #(e ∩ Q_U) = 0 ∨ #(e ∩ Q_U) = 1 ∨ #(e ∩ Q_U) = 2) with h0 | h1 | h2
        · exact Or.inl ⟨hc, ⟨by omega, hall⟩, h0⟩
        · exact Or.inr (Or.inl ⟨hc, ⟨by omega, hall⟩, h1⟩)
        · exact Or.inr (Or.inr ⟨hc, ⟨by omega, hall⟩, h2⟩)
      · rintro (⟨hc, ⟨_, hall⟩, h0⟩ | ⟨hc, ⟨_, hall⟩, h1⟩ | ⟨hc, ⟨_, hall⟩, h2⟩) <;>
          refine ⟨⟨hc, by omega, hall⟩, fun h_all ↦ ?_⟩
        · rw [inter_eq_left.mpr fun u hu ↦ mem_filter.mpr ⟨mem_univ _, h_all u hu⟩] at h0; omega
        · rw [inter_eq_left.mpr fun u hu ↦ mem_filter.mpr ⟨mem_univ _, h_all u hu⟩] at h1; omega
        · rw [inter_eq_left.mpr fun u hu ↦ mem_filter.mpr ⟨mem_univ _, h_all u hu⟩] at h2; omega
    have hE_disj : ∀ r₁ s₁ r₂ s₂, s₁ ≠ s₂ → Disjoint (E_U r₁ s₁) (E_U r₂ s₂) :=
      fun r₁ s₁ r₂ s₂ hne ↦ by
        rw [Finset.disjoint_left]; intro e he₁ he₂
        exact hne (((mem_filter.mp he₁).2.2).symm.trans (mem_filter.mp he₂).2.2)
    have hQ_pair_bound :
        ∑ f ∈ Q_U.powersetCard 2, ∏ u ∈ f, z u ≤ a ^ 2 / 4 + a * b + b ^ 2 / 2 := by
      let F20 := ((S₁ ∪ S₂).powersetCard (2 + 0)).filter
        fun f ↦ f ∩ S₁ ∈ S₁.powersetCard 2 ∧ #(f ∩ S₂) = 0
      let F11 := ((S₁ ∪ S₂).powersetCard (1 + 1)).filter
        fun f ↦ f ∩ S₁ ∈ S₁.powersetCard 1 ∧ #(f ∩ S₂) = 1
      let F02 := ((S₁ ∪ S₂).powersetCard (0 + 2)).filter
        fun f ↦ f ∩ S₁ ∈ S₁.powersetCard 0 ∧ #(f ∩ S₂) = 2
      have hQ2_part : Q_U.powersetCard 2 = F20 ∪ (F11 ∪ F02) := by
        ext f
        have hsplit : f ⊆ Q_U → #f = #(f ∩ S₁) + #(f ∩ S₂) := fun hfQ ↦ by
          rw [← card_union_of_disjoint (hS₁₂_disj.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hS_union, inter_eq_left.mpr hfQ]
        simp only [F20, F11, F02, hS_union, mem_union, mem_filter, mem_powersetCard,
          inter_subset_right, true_and]
        constructor
        · rintro ⟨hfQ, hc⟩; have hs := hsplit hfQ
          rcases (by omega : #(f ∩ S₁) = 2 ∨ #(f ∩ S₁) = 1 ∨ #(f ∩ S₁) = 0) with h2 | h1 | h0
          · exact Or.inl ⟨⟨hfQ, hc⟩, h2, by omega⟩
          · exact Or.inr (Or.inl ⟨⟨hfQ, hc⟩, h1, by omega⟩)
          · exact Or.inr (Or.inr ⟨⟨hfQ, hc⟩, h0, by omega⟩)
        · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact h
      have hF_disj : Disjoint F20 (F11 ∪ F02) ∧ Disjoint F11 F02 := by
        refine ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩ <;>
          (rw [Finset.disjoint_left]; intro f h1 h2
           have c1 := (mem_filter.mp h1).2.2; have c2 := (mem_filter.mp h2).2.2; omega)
      have hS₁_pair : ∑ g ∈ S₁.powersetCard 2, ∏ u ∈ g, z u ≤ a ^ 2 / 4 := by
        by_cases hcard2 : #S₁ = 2
        · rcases card_eq_two.mp hcard2 with ⟨x, y, hxy, hS₁eq⟩
          have hpc : ({x, y} : Finset ↥U).powersetCard 2 = {{x, y}} := by
            ext g; simp only [mem_powersetCard, mem_singleton]
            exact ⟨fun ⟨hsub, hc⟩ ↦ eq_of_subset_of_card_le hsub (by rw [hc, card_pair hxy]),
              fun h ↦ by subst h; exact ⟨Subset.refl _, card_pair hxy⟩⟩
          rw [hS₁eq, hpc, sum_singleton, prod_pair hxy]
          have ha_xy : a = z x + z y := by dsimp only [a]; rw [hS₁eq, sum_pair hxy]
          nlinarith [sq_nonneg (z x - z y)]
        · have hle2 : #S₁ ≤ 2 := by
            dsimp only [S₁]
            exact card_image_le.trans ((card_fin_filter_lt 2 sLast).le.trans (min_le_right _ _))
          rw [powersetCard_eq_empty.mpr (lt_of_le_of_ne hle2 hcard2), sum_empty]; positivity
      have hS₁_one : ∑ g ∈ S₁.powersetCard 1, ∏ u ∈ g, z u = a := by
        rw [powersetCard_one, sum_map]; simp [a]
      have hS₂_one : ∑ f ∈ S₂.powersetCard 1, ∏ u ∈ f, z u = b := by
        rw [powersetCard_one, sum_map]; simp [b]
      rw [hQ2_part, sum_union hF_disj.1, sum_union hF_disj.2]
      dsimp only [F20, F11, F02]
      rw [sum_disjoint_split_powersetCard hS₁₂_disj (Subset.refl _) (s := 0) z,
        sum_disjoint_split_powersetCard hS₁₂_disj (Subset.refl _) (s := 1) z,
        sum_disjoint_split_powersetCard hS₁₂_disj (Subset.refl _) (s := 2) z]
      simp only [powersetCard_zero, sum_singleton, prod_empty, mul_one, one_mul, hS₁_one, hS₂_one]
      linarith [hS₁_pair, sum_powersetCard_two_le_sq_div_two S₂ z]
    have hstar_bound : ∑ e ∈ yanPengSec4StarEdges v, ∏ u ∈ e, z u ≤ a ^ 2 * b / 4 := by
      rw [sum_yanPengSec4StarEdges_eq v z]
      by_cases hs2 : sLast < 2
      · have hemp : (univ : Finset (Fin sLast)).filter (fun j ↦ 2 ≤ j.1) = ∅ := by
          ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        rw [hemp, sum_empty]; positivity
      · push Not at hs2
        let i0 : Fin sLast := ⟨0, by omega⟩; let i1 : Fin sLast := ⟨1, by omega⟩
        have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
        have hlt2 : (univ : Finset (Fin sLast)).filter (fun i ↦ i.1 < 2) = {i0, i1} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
            i0, i1]; omega
        have ha_eq : a = z (uOf i0) + z (uOf i1) := by
          dsimp only [a, S₁]; rw [hlt2, image_insert, image_singleton, sum_pair (huOf_inj.ne h01)]
        have hsum_b :
            ∑ j ∈ (univ : Finset (Fin sLast)).filter (fun j ↦ 2 ≤ j.1), z (uOf j) = b := by
          dsimp only [b, S₂]; rw [sum_image (fun x _ y _ h ↦ huOf_inj h)]
        rw [hlt2, prod_pair h01, ← mul_sum, hsum_b]
        change (z (uOf i0) * z (uOf i1)) * b ≤ a ^ 2 * b / 4
        have hprod_le : z (uOf i0) * z (uOf i1) ≤ a ^ 2 / 4 := by
          nlinarith [sq_nonneg (z (uOf i0) - z (uOf i1))]
        calc (z (uOf i0) * z (uOf i1)) * b ≤ (a ^ 2 / 4) * b :=
              mul_le_mul_of_nonneg_right hprod_le hb_nn
          _ = a ^ 2 * b / 4 := by ring
    have hN_poly_le : N.lagrangianPoly z ≤ yanPengSec4BoundPoly k w₁ a b := by
      dsimp only [N]; rw [lagrangianPoly_def, yanPengSec4StarReplace_def]; dsimp only
      rw [sum_union (disjoint_cross_starEdges M v), hcross_eq,
        sum_union (disjoint_union_right.mpr
          ⟨hE_disj 3 0 2 1 (by omega), hE_disj 3 0 1 2 (by omega)⟩),
        sum_union (hE_disj 2 1 1 2 (by omega))]
      dsimp only [E_U]
      rw [sum_disjoint_split_powersetCard hPQ_disj (filter_subset _ (P_U.powersetCard 3)) (s := 0)
            z,
        sum_disjoint_split_powersetCard hPQ_disj (filter_subset _ (P_U.powersetCard 2)) (s := 1) z,
        sum_disjoint_split_powersetCard hPQ_disj (filter_subset _ (P_U.powersetCard 1)) (s := 2) z]
      have hT3 : ∑ g ∈ T_U 3, ∏ u ∈ g, z u = (complete 3 (Fin (2 * k))).lagrangianPoly p :=
        sum_transversals_eq B hB_disj 3 z
      have hT2 : ∑ g ∈ T_U 2, ∏ u ∈ g, z u = (complete 2 (Fin (2 * k))).lagrangianPoly p :=
        sum_transversals_eq B hB_disj 2 z
      have hT1 : ∑ g ∈ T_U 1, ∏ u ∈ g, z u = w₁ := by
        rw [sum_transversals_eq B hB_disj 1 z, lagrangianPoly_def]
        have hc1 : (complete 1 (Fin (2 * k))).edges =
            (univ : Finset (Fin (2 * k))).powersetCard 1 := by
          ext I; simp [mem_edges_complete, mem_powersetCard]
        rw [hc1, powersetCard_one, sum_map]; simp [w₁, p]
      have hQ1 : ∑ f ∈ Q_U.powersetCard 1, ∏ u ∈ f, z u = 1 - w₁ := by
        rw [powersetCard_one, sum_map]; simp only [Function.Embedding.coeFn_mk, prod_singleton]
        linarith [hab_eq, hsum1]
      rw [hT3, hT2, hT1, hQ1, powersetCard_zero, sum_singleton, prod_empty, mul_one,
        yanPengSec4BoundPoly_def]
      have hK3 :=
        lagrangianPoly_complete_le_pow (r := 3) (n := 2 * k) (by norm_num) (by omega) hp_nn
      have hK2 :=
        lagrangianPoly_complete_le_pow (r := 2) (n := 2 * k) (by norm_num) (by omega) hp_nn
      rw [Nat.cast_mul, Nat.cast_ofNat] at hK3 hK2
      linarith [hK3, mul_le_mul_of_nonneg_right hK2 (by linarith : 0 ≤ 1 - w₁),
        mul_le_mul_of_nonneg_left hQ_pair_bound hw₁_nn, hstar_bound]
    rw [← hzEq]
    exact hN_poly_le.trans
      (yanPengSec4BoundPoly_le_yanPengAlpha_div_six hk hw₁_nn ha_nn hb_nn hsum1)
  · rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
    have : IsEmpty ↥(∅ : Finset (Fin t)) := ⟨fun u ↦ notMem_empty u.1 u.2⟩
    rw [lagrangian_of_isEmpty]; exact (div_pos (yanPengAlpha_pos hk1) (by norm_num)).le

/-- Every `3`-uniform hypergraph `M` on at most `s` vertices embedding into
`yanPengSec4AlteredHost k t A` (with `k ≥ 2` and `A` locally `s`-sparse) satisfies
`M.lagrangian ≤ yanPengAlpha k / 6`. -/
theorem lagrangian_le_yanPengAlpha_div_six_of_embeds_yanPengSec4AlteredHost
    {k t s : ℕ} (hk : 2 ≤ k) {A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))}
    (hA : A.IsLocallySparse s) {W : Type*} [Fintype W] {M : UniformHypergraph 3 W}
    (hW : Fintype.card W ≤ s) (hemb : M.Embeds (yanPengSec4AlteredHost k t A)) :
    M.lagrangian ≤ yanPengAlpha k / 6 := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
  let U : Finset (Fin t) := univ.image f
  have hU_card : #U ≤ s := by rw [card_image_of_injective _ hf_inj, card_univ]; exact hW
  have hU_last : #(U ∩ yanPengSec4LastPart k t) ≤ s :=
    (card_le_card inter_subset_left).trans hU_card
  let g : W → ↥U := fun w ↦ ⟨f w, mem_image_of_mem f (mem_univ w)⟩
  have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ hf_inj (congr_arg Subtype.val h)
  have hg_hom : M.IsHom ((yanPengSec4AlteredHost k t A).induceFinset U) g := by
    rw [isHom_iff]; intro e he; rw [mem_edges_induceFinset_iff]
    have hmap : (e.image g).map (Function.Embedding.subtype _) = e.image f := by ext x; simp [g]
    rw [hmap]; exact hf_hom.image_mem he
  have h1 : M.lagrangian ≤ ((yanPengSec4AlteredHost k t A).induceFinset U).lagrangian :=
    lagrangian_mono_of_embeds (embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hg_inj, hg_hom⟩⟩)
  let v : Fin #(U ∩ yanPengSec4LastPart k t) ≃ ↥(U ∩ yanPengSec4LastPart k t) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  exact h1.trans ((lagrangian_induceFinset_le_yanPengSec4StarReplace hA hU_last v).trans
    (lagrangian_yanPengSec4StarReplace_induceFinset_le hk A U v))

end Papers.arxiv_2112_14943
