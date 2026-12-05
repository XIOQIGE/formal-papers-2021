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
public import PaperLib.Combinatorics.Hypergraph.SparseAlteration
public import Papers.arxiv_2112_14943.RationalHost

import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2112_14943.SimplexKKT

/-!
# Section 3.1 Star-Replacement Reduction and Subgraph Bound (`arXiv:2112.14943v1`)

Star-replacement majorization inside the first vertex part `V₁` and the uniform `2 / 25` Lagrangian
upper bound for bounded-order subhypergraphs of `G^*(5m)` in Section 3.1 of Zilong Yan and Yuejian
Peng, *"Non-jumping Turán densities of hypergraphs"* (`arXiv:2112.14943v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengSec3StarEdges`, `yanPengSec3StarReplace`,
  `lagrangian_le_yanPengSec3StarReplace_of_antitone`,
  `lagrangian_induceFinset_le_yanPengSec3StarReplace`.
- `Papers.arxiv_2112_14943.lagrangian_yanPengSec3StarReplace_le_two_div_twentyFive`,
  `lagrangian_induceFinset_yanPengSec3AlteredHost_le_two_div_twentyFive`,
  `lagrangian_le_two_div_twentyFive_of_embeds_yanPengSec3AlteredHost`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  (Section 3.1, lines 298–301): `yanPengSec3StarEdges`,
  `yanPengSec3StarReplace`, `lagrangian_le_yanPengSec3StarReplace_of_antitone`,
  `lagrangian_induceFinset_le_yanPengSec3StarReplace`.
-  &  (Section 3 & 3.1, lines 282–358):
  `lagrangian_yanPengSec3StarReplace_le_two_div_twentyFive`,
  `lagrangian_induceFinset_yanPengSec3AlteredHost_le_two_div_twentyFive`,
  `lagrangian_le_two_div_twentyFive_of_embeds_yanPengSec3AlteredHost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Star-replacement construction and Lagrangian majorization -/

private def subPart1Emb {m : ℕ} {U : Finset (Fin (5 * m))} :
    ↥(U ∩ yanPengSec3Part1 m) ↪ ↥U :=
  ⟨fun u ↦ ⟨u.1, (mem_inter.mp u.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

@[simp] private lemma subPart1Emb_apply {m : ℕ} {U : Finset (Fin (5 * m))}
    (u : ↥(U ∩ yanPengSec3Part1 m)) :
    subPart1Emb u = ⟨u.1, (mem_inter.mp u.2).1⟩ := rfl

private lemma fin_filter_lt_two {n : ℕ} (hn : 2 ≤ n) :
    (univ.filter fun i : Fin n ↦ i.1 < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega

private def subPart1 (m : ℕ) (U : Finset (Fin (5 * m))) : Finset ↥U :=
  univ.filter fun u ↦ u.1 ∈ yanPengSec3Part1 m

private def subPart2 (m : ℕ) (U : Finset (Fin (5 * m))) : Finset ↥U :=
  univ.filter fun u ↦ u.1 ∈ yanPengSec3Part2 m

private def subPart3 (m : ℕ) (U : Finset (Fin (5 * m))) : Finset ↥U :=
  univ.filter fun u ↦ u.1 ∈ yanPengSec3Part3 m

private lemma subPart_disjoint_and_cov (m : ℕ) (U : Finset (Fin (5 * m))) :
    Disjoint (subPart1 m U) (subPart2 m U) ∧ Disjoint (subPart1 m U) (subPart3 m U) ∧
      Disjoint (subPart2 m U) (subPart3 m U) ∧
      subPart1 m U ∪ subPart2 m U ∪ subPart3 m U = univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u h1 h2; simp only [subPart1, subPart2, mem_filter] at h1 h2
    exact Finset.disjoint_left.mp (disjoint_yanPengSec3Part1_yanPengSec3Part2 m) h1.2 h2.2
  · rw [Finset.disjoint_left]; intro u h1 h3; simp only [subPart1, subPart3, mem_filter] at h1 h3
    exact Finset.disjoint_left.mp (disjoint_yanPengSec3Part1_yanPengSec3Part3 m) h1.2 h3.2
  · rw [Finset.disjoint_left]; intro u h2 h3; simp only [subPart2, subPart3, mem_filter] at h2 h3
    exact Finset.disjoint_left.mp (disjoint_yanPengSec3Part2_yanPengSec3Part3 m) h2.2 h3.2
  · ext u; simp only [subPart1, subPart2, subPart3, mem_union, mem_filter, mem_univ, true_and,
      iff_true, mem_yanPengSec3Part1_iff, mem_yanPengSec3Part2_iff, mem_yanPengSec3Part3_iff]
    omega

/-- Star hyperedges `{v 0, v 1, v j}` (`2 ≤ j.1`) inside `U ∩ yanPengSec3Part1 m` under an
enumeration `v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)`. -/
def yanPengSec3StarEdges {m : ℕ} {U : Finset (Fin (5 * m))}
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    Finset (Finset ↥U) :=
  if h : 2 ≤ #(U ∩ yanPengSec3Part1 m) then
    (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1).image fun j ↦
      {⟨(v ⟨0, by omega⟩).1, (mem_inter.mp (v ⟨0, by omega⟩).2).1⟩,
       ⟨(v ⟨1, by omega⟩).1, (mem_inter.mp (v ⟨1, by omega⟩).2).1⟩,
       ⟨(v j).1, (mem_inter.mp (v j).2).1⟩}
  else ∅

theorem yanPengSec3StarEdges_def {m : ℕ} {U : Finset (Fin (5 * m))}
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    yanPengSec3StarEdges v =
      if h : 2 ≤ #(U ∩ yanPengSec3Part1 m) then
        (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1).image fun j ↦
          {⟨(v ⟨0, by omega⟩).1, (mem_inter.mp (v ⟨0, by omega⟩).2).1⟩,
           ⟨(v ⟨1, by omega⟩).1, (mem_inter.mp (v ⟨1, by omega⟩).2).1⟩,
           ⟨(v j).1, (mem_inter.mp (v j).2).1⟩}
      else ∅ := by rfl

private lemma card_of_mem_yanPengSec3StarEdges {m : ℕ} {U : Finset (Fin (5 * m))}
    {v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)}
    {e : Finset ↥U} (he : e ∈ yanPengSec3StarEdges v) : #e = 3 := by
  rw [yanPengSec3StarEdges_def] at he; split_ifs at he with h
  · rcases mem_image.mp he with ⟨j, hj, rfl⟩
    have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
    have h01 : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v ⟨1, by omega⟩) := fun hEq ↦ by
      have := v.injective (subPart1Emb.injective hEq); simp at this
    have h0j : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v j) := fun hEq ↦ by
      have := congrArg Fin.val (v.injective (subPart1Emb.injective hEq)); dsimp at this; omega
    have h1j : subPart1Emb (v ⟨1, by omega⟩) ≠ subPart1Emb (v j) := fun hEq ↦ by
      have := congrArg Fin.val (v.injective (subPart1Emb.injective hEq)); dsimp at this; omega
    change #{subPart1Emb (v ⟨0, by omega⟩), subPart1Emb (v ⟨1, by omega⟩), subPart1Emb (v j)} = 3
    rw [card_insert_of_notMem
        (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h01, h0j⟩),
      card_insert_of_notMem (by simp only [mem_singleton]; exact h1j), card_singleton]
  · exact False.elim (notMem_empty e he)

private lemma mem_part1_of_mem_yanPengSec3StarEdges {m : ℕ} {U : Finset (Fin (5 * m))}
    {v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)}
    {e : Finset ↥U} (he : e ∈ yanPengSec3StarEdges v) :
    ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m := by
  rw [yanPengSec3StarEdges_def] at he; split_ifs at he with h
  · rcases mem_image.mp he with ⟨j, _, rfl⟩
    intro u hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (mem_inter.mp (v ⟨0, by omega⟩).2).2
    · exact (mem_inter.mp (v ⟨1, by omega⟩).2).2
    · exact (mem_inter.mp (v j).2).2
  · exact False.elim (notMem_empty e he)

/-- Star-replaced `3`-uniform hypergraph formed from `M : UniformHypergraph 3 ↥U` by removing all
edges contained in `U ∩ yanPengSec3Part1 m` and inserting `yanPengSec3StarEdges v`. -/
def yanPengSec3StarReplace {m : ℕ} {U : Finset (Fin (5 * m))}
    (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    UniformHypergraph 3 ↥U where
  edges := (M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) ∪
    yanPengSec3StarEdges v
  edge_card e he := by
    rcases mem_union.mp he with hM | hS
    · exact M.edge_card e (mem_filter.mp hM).1
    · exact card_of_mem_yanPengSec3StarEdges hS

theorem yanPengSec3StarReplace_def {m : ℕ} {U : Finset (Fin (5 * m))}
    (M : UniformHypergraph 3 ↥U)
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    yanPengSec3StarReplace M v =
      ⟨(M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) ∪
        yanPengSec3StarEdges v,
      fun e he ↦ by
        rcases mem_union.mp he with hM | hS
        · exact M.edge_card e (mem_filter.mp hM).1
        · exact card_of_mem_yanPengSec3StarEdges hS⟩ := by rfl

@[simp, grind =] theorem mem_edges_yanPengSec3StarReplace_iff {m : ℕ}
    {U : Finset (Fin (5 * m))} {M : UniformHypergraph 3 ↥U}
    {v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)} {e : Finset ↥U} :
    e ∈ (yanPengSec3StarReplace M v).edges ↔
      (e ∈ M.edges ∧ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) ∨ e ∈ yanPengSec3StarEdges v := by
  rw [yanPengSec3StarReplace_def, mem_union, mem_filter]

private lemma sum_yanPengSec3StarEdges_eq {m : ℕ} {U : Finset (Fin (5 * m))}
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) (z : ↥U → ℝ) :
    ∑ e ∈ yanPengSec3StarEdges v, ∏ u ∈ e, z u =
      ∑ j ∈ univ.filter (fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1),
        (∏ i ∈ univ.filter (fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2),
          z (subPart1Emb (v i))) * z (subPart1Emb (v j)) := by
  rw [yanPengSec3StarEdges_def]; split_ifs with h
  · let g : Fin #(U ∩ yanPengSec3Part1 m) → Finset ↥U := fun j ↦
      {subPart1Emb (v ⟨0, by omega⟩), subPart1Emb (v ⟨1, by omega⟩), subPart1Emb (v j)}
    have hinj : Set.InjOn g (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁2 : 2 ≤ j₁.1 := (mem_filter.mp hj₁).2; have hj₂2 : 2 ≤ j₂.1 := (mem_filter.mp hj₂).2
      have hmem : subPart1Emb (v j₁) ∈ g j₂ := hEq ▸ by simp [g]
      simp only [g, mem_insert, mem_singleton] at hmem
      rcases hmem with h0 | h1 | h12
      · have := congrArg Fin.val (v.injective (subPart1Emb.injective h0)); dsimp at this; omega
      · have := congrArg Fin.val (v.injective (subPart1Emb.injective h1)); dsimp at this; omega
      · exact v.injective (subPart1Emb.injective h12)
    change ∑ e ∈ (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1).image g,
        ∏ u ∈ e, z u = _
    rw [sum_image hinj, fin_filter_lt_two h]; refine sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j.1 := (mem_filter.mp hj).2
    have h01 : (⟨0, by omega⟩ : Fin #(U ∩ yanPengSec3Part1 m)) ≠ ⟨1, by omega⟩ := by simp
    have hu01 : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v ⟨1, by omega⟩) := fun hEq ↦
      h01 (v.injective (subPart1Emb.injective hEq))
    have hu0j : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v j) := fun hEq ↦ by
      have := congrArg Fin.val (v.injective (subPart1Emb.injective hEq)); dsimp at this; omega
    have hu1j : subPart1Emb (v ⟨1, by omega⟩) ≠ subPart1Emb (v j) := fun hEq ↦ by
      have := congrArg Fin.val (v.injective (subPart1Emb.injective hEq)); dsimp at this; omega
    simp only [g]
    rw [prod_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hu01, hu0j⟩),
      prod_insert (by simp only [mem_singleton]; exact hu1j), prod_singleton,
      prod_insert (by simp only [mem_singleton]; exact h01), prod_singleton, mul_assoc]
  · have hemp : (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty, sum_empty]

/-- Star-replacement Lagrangian inequality for any subhypergraph `M` of
`(G^*(5m)).induceFinset U` when `A` is `s`-locally sparse, `#U ≤ s`, and `v` enumerates
`U ∩ yanPengSec3Part1 m` in nonincreasing order of an optimal weight `z` of `M`. -/
theorem lagrangian_le_yanPengSec3StarReplace_of_antitone
    {m s : ℕ} {A : UniformHypergraph 3 (Fin (2 * m))} (hA : A.IsLocallySparse s)
    {U : Finset (Fin (5 * m))} (hU : #U ≤ s)
    {M : UniformHypergraph 3 ↥U}
    (hM : M.edges ⊆ ((yanPengSec3AlteredHost m A).induceFinset U).edges)
    {z : ↥U → ℝ} (hz : M.IsOptimalWeight z)
    {v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)}
    (hanti : Antitone (fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦
      z ⟨(v i).1, (mem_inter.mp (v i).2).1⟩)) :
    M.lagrangian ≤ (yanPengSec3StarReplace M v).lagrangian := by
  rcases isOptimalWeight_iff.mp hz with ⟨hzSimp, hzEq⟩
  rcases mem_simplexSet_iff.mp hzSimp with ⟨hzNN, _⟩
  rw [← hzEq]
  refine le_trans ?_ ((yanPengSec3StarReplace M v).lagrangianPoly_le_lagrangian hzSimp)
  let H : UniformHypergraph 3 (Fin #(U ∩ yanPengSec3Part1 m)) :=
    ⟨((univ : Finset (Fin #(U ∩ yanPengSec3Part1 m))).powersetCard 3).filter fun e₀ ↦
        e₀.map (v.toEmbedding.trans subPart1Emb) ∈ M.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  let ψ : Fin #(U ∩ yanPengSec3Part1 m) → Fin (2 * m) := fun i ↦
    ⟨((v i).1).1, mem_yanPengSec3Part1_iff.mp (mem_inter.mp (v i).2).2⟩
  have hψ_inj : Function.Injective ψ := fun _ _ hEq ↦
    v.injective (Subtype.ext (Fin.ext (Fin.mk.inj hEq)))
  have hψ_emb : H.IsEmbed A ψ := isEmbed_iff.mpr ⟨hψ_inj, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩
  · have hH_sp : H.IsLocallySparse s := hA.of_isEmbed hψ_emb
    have hs₁_le : #(U ∩ yanPengSec3Part1 m) ≤ s := (card_le_card inter_subset_left).trans hU
    have hstar : H.lagrangianPoly (fun i ↦ z (subPart1Emb (v i))) ≤
        ∑ j ∈ univ.filter (fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1),
          (∏ i ∈ univ.filter (fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2),
            z (subPart1Emb (v i))) * z (subPart1Emb (v j)) := by
      simpa only [Nat.reduceSub, subPart1Emb_apply] using
        lagrangianPoly_le_star_of_sparse (by norm_num : 2 ≤ 3) H
          (fun V₀ h3 ↦ isLocallySparse_iff.mp hH_sp V₀ h3
            ((card_le_univ V₀).trans (by rw [Fintype.card_fin]; exact hs₁_le)))
          hanti (fun i ↦ hzNN (subPart1Emb (v i)))
    have hH_poly : H.lagrangianPoly (fun i ↦ z (subPart1Emb (v i))) =
        ∑ e ∈ M.edges.filter (fun e ↦ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), ∏ u ∈ e, z u := by
      rw [lagrangianPoly_def]
      refine sum_bij (fun e₀ _ ↦ e₀.map (v.toEmbedding.trans subPart1Emb)) ?_ ?_ ?_
        (fun _ _ ↦ by rw [prod_map]; rfl)
      · intro e₀ he₀; refine mem_filter.mpr ⟨(mem_filter.mp he₀).2, fun u hu ↦ ?_⟩
        rcases mem_map.mp hu with ⟨i, _, rfl⟩; exact (mem_inter.mp (v i).2).2
      · intro _ _ _ _ hEq; exact Finset.map_injective _ hEq
      · intro e he; rcases mem_filter.mp he with ⟨heM, he1⟩
        let e₀ : Finset (Fin #(U ∩ yanPengSec3Part1 m)) :=
          univ.filter fun i ↦ subPart1Emb (v i) ∈ e
        have hmap : e₀.map (v.toEmbedding.trans subPart1Emb) = e := by
          ext u; simp only [e₀, mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi, fun hu ↦ ?_⟩
          let u₁ : ↥(U ∩ yanPengSec3Part1 m) := ⟨u.1, mem_inter.mpr ⟨u.2, he1 u hu⟩⟩
          have hsub : subPart1Emb (v (v.symm u₁)) = u := Subtype.ext (by simp [u₁])
          exact ⟨v.symm u₁, hsub.symm ▸ hu, hsub⟩
        exact ⟨e₀, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [← card_map (v.toEmbedding.trans subPart1Emb), hmap, M.edge_card e heM]⟩,
          hmap ▸ heM⟩, hmap⟩
    have hdisj : Disjoint (M.edges.filter fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m)
        (yanPengSec3StarEdges v) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_filter.mp h1).2 (mem_part1_of_mem_yanPengSec3StarEdges h2)
    have hM_split : M.lagrangianPoly z =
        (∑ e ∈ M.edges.filter (fun e ↦ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), ∏ u ∈ e, z u) +
        (∑ e ∈ M.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), ∏ u ∈ e, z u) := by
      rw [lagrangianPoly_def, sum_filter_add_sum_filter_not]
    have hN_split : (yanPengSec3StarReplace M v).lagrangianPoly z =
        (∑ e ∈ M.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), ∏ u ∈ e, z u) +
        (∑ e ∈ yanPengSec3StarEdges v, ∏ u ∈ e, z u) := by
      rw [lagrangianPoly_def, yanPengSec3StarReplace_def, sum_union hdisj]
    rw [hM_split, hN_split, sum_yanPengSec3StarEdges_eq, ← hH_poly]; linarith [hstar]
  · have heM : e₀.map (v.toEmbedding.trans subPart1Emb) ∈ M.edges := (mem_filter.mp he₀).2
    have heAlt : (e₀.map (v.toEmbedding.trans subPart1Emb)).map (Function.Embedding.subtype _) ∈
        (yanPengSec3AlteredHost m A).edges := mem_edges_induceFinset_iff.mp (hM heM)
    have hsub1 : (e₀.map (v.toEmbedding.trans subPart1Emb)).map (Function.Embedding.subtype _) ⊆
        yanPengSec3Part1 m := by
      intro x hx; rcases mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases mem_map.mp hu with ⟨i, _, rfl⟩; exact (mem_inter.mp (v i).2).2
    have heMapA : (e₀.map (v.toEmbedding.trans subPart1Emb)).map (Function.Embedding.subtype _) ∈
        A.edges.map (Finset.mapEmbedding (yanPengSec3Part1Emb m)).toEmbedding :=
      (mem_edges_yanPengSec3AlteredHost_iff.mp heAlt).resolve_left fun hG ↦
        not_subset_yanPengSec3Part1_of_mem_edges_yanPengSec3Host hG hsub1
    have himgEq : (e₀.image ψ).map (yanPengSec3Part1Emb m) =
        (e₀.map (v.toEmbedding.trans subPart1Emb)).map (Function.Embedding.subtype _) := by
      ext x; simp only [mem_map, mem_image, Function.Embedding.coe_subtype, ψ,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, subPart1Emb_apply,
        yanPengSec3Part1Emb_apply]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, Fin.ext rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, Fin.ext rfl⟩
    rcases mem_map.mp heMapA with ⟨f, hf, hfEq⟩
    have hmapEq : f.map (yanPengSec3Part1Emb m) = (e₀.image ψ).map (yanPengSec3Part1Emb m) := by
      simpa using hfEq.trans himgEq.symm
    exact (Finset.map_injective (yanPengSec3Part1Emb m) hmapEq) ▸ hf

private lemma induceFinset_yanPengSec3AlteredHost_not_part1_iff {m : ℕ}
    {A : UniformHypergraph 3 (Fin (2 * m))} {U : Finset (Fin (5 * m))} {e : Finset ↥U} :
    (e ∈ ((yanPengSec3AlteredHost m A).induceFinset U).edges ∧
      ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) ↔
      e ∈ ((yanPengSec3Host m).induceFinset U).edges := by
  rw [mem_edges_induceFinset_iff, mem_edges_induceFinset_iff,
    ← mem_edges_yanPengSec3AlteredHost_and_not_subset_part1_iff]
  refine and_congr_right' (not_congr ⟨fun h x hx ↦ ?_, fun h u hu ↦ h (mem_map.mpr ⟨u, hu, rfl⟩)⟩)
  rcases mem_map.mp hx with ⟨u, hu, rfl⟩; exact h u hu

private lemma card_inter_map_subtype {m : ℕ} {U P : Finset (Fin (5 * m))} (e : Finset ↥U) :
    #((e.map (Function.Embedding.subtype _)) ∩ P) =
      #(e ∩ univ.filter (fun u : ↥U ↦ u.1 ∈ P)) :=
  (card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ mem_inter.mpr ⟨mem_map.mpr ⟨u, (mem_inter.mp hu).1, rfl⟩,
      (mem_filter.mp (mem_inter.mp hu).2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ by
      rcases mem_inter.mp hx with ⟨hxe, hxP⟩; rcases mem_map.mp hxe with ⟨u, hue, rfl⟩
      exact ⟨u, mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ u, hxP⟩⟩, rfl⟩)).symm

private lemma mem_edges_induceFinset_yanPengSec3Host_iff {m : ℕ} {U : Finset (Fin (5 * m))}
    {e : Finset ↥U} :
    e ∈ ((yanPengSec3Host m).induceFinset U).edges ↔ #e = 3 ∧
      ((#(e ∩ subPart1 m U) = 1 ∧ #(e ∩ subPart2 m U) = 1 ∧ #(e ∩ subPart3 m U) = 1) ∨
      (#(e ∩ subPart1 m U) = 2 ∧ #(e ∩ subPart2 m U) = 1) ∨
      (#(e ∩ subPart2 m U) = 2 ∧ #(e ∩ subPart3 m U) = 1)) := by
  rw [mem_edges_induceFinset_iff, mem_edges_yanPengSec3Host_iff, card_map,
    card_inter_map_subtype, card_inter_map_subtype, card_inter_map_subtype]
  rfl

private def isoStarReplaceInduceFinset {m : ℕ} (A : UniformHypergraph 3 (Fin (2 * m)))
    (U : Finset (Fin (5 * m)))
    (v₀ v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    (yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v₀).Iso
      (yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v) := by
  let τ : ↥(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m) := v₀.symm.trans v
  let toF : ↥U → ↥U := fun u ↦
    if hu : u.1 ∈ yanPengSec3Part1 m then subPart1Emb (τ ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩) else u
  let invF : ↥U → ↥U := fun u ↦
    if hu : u.1 ∈ yanPengSec3Part1 m then
      subPart1Emb (τ.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩)
    else u
  let π : ↥U ≃ ↥U :=
    { toFun := toF
      invFun := invF
      left_inv := fun u ↦ by
        dsimp only [toF, invF]; split_ifs with hu hu'
        · exact Subtype.ext (by simp)
        · exact False.elim (hu' (mem_inter.mp (τ ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩).2).2)
        · rfl
      right_inv := fun u ↦ by
        dsimp only [toF, invF]; split_ifs with hu hu'
        · exact Subtype.ext (by simp)
        · exact False.elim (hu' (mem_inter.mp (τ.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩).2).2)
        · rfl }
  have hπ_v₀ : ∀ i : Fin #(U ∩ yanPengSec3Part1 m), π (subPart1Emb (v₀ i)) = subPart1Emb (v i) :=
    fun i ↦ by
      have hi1 : (subPart1Emb (v₀ i)).1 ∈ yanPengSec3Part1 m := (mem_inter.mp (v₀ i).2).2
      change toF (subPart1Emb (v₀ i)) = subPart1Emb (v i)
      simp only [toF, hi1, ↓reduceDIte]
      have hsub : (⟨(subPart1Emb (v₀ i)).1, mem_inter.mpr ⟨(subPart1Emb (v₀ i)).2, hi1⟩⟩ :
          ↥(U ∩ yanPengSec3Part1 m)) = v₀ i := Subtype.ext rfl
      rw [hsub]; simp [τ]
  have hπ_p1 : ∀ u : ↥U, π u ∈ subPart1 m U ↔ u ∈ subPart1 m U := fun u ↦ by
    simp only [subPart1, mem_filter, mem_univ, true_and]; change (toF u).1 ∈ _ ↔ _
    dsimp only [toF]; split_ifs with hu
    · exact ⟨fun _ ↦ hu, fun _ ↦ (mem_inter.mp (τ ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩).2).2⟩
    · rfl
  have hπ_p2 : ∀ u : ↥U, π u ∈ subPart2 m U ↔ u ∈ subPart2 m U := fun u ↦ by
    simp only [subPart2, mem_filter, mem_univ, true_and]; change (toF u).1 ∈ _ ↔ _
    dsimp only [toF]; split_ifs with hu
    · have h1 := (mem_inter.mp (τ ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩).2).2
      exact ⟨fun h2 ↦ False.elim (Finset.disjoint_left.mp
          (disjoint_yanPengSec3Part1_yanPengSec3Part2 m) h1 h2),
        fun h2 ↦ False.elim (Finset.disjoint_left.mp
          (disjoint_yanPengSec3Part1_yanPengSec3Part2 m) hu h2)⟩
    · rfl
  have hπ_p3 : ∀ u : ↥U, π u ∈ subPart3 m U ↔ u ∈ subPart3 m U := fun u ↦ by
    simp only [subPart3, mem_filter, mem_univ, true_and]; change (toF u).1 ∈ _ ↔ _
    dsimp only [toF]; split_ifs with hu
    · have h1 := (mem_inter.mp (τ ⟨u.1, mem_inter.mpr ⟨u.2, hu⟩⟩).2).2
      exact ⟨fun h3 ↦ False.elim (Finset.disjoint_left.mp
          (disjoint_yanPengSec3Part1_yanPengSec3Part3 m) h1 h3),
        fun h3 ↦ False.elim (Finset.disjoint_left.mp
          (disjoint_yanPengSec3Part1_yanPengSec3Part3 m) hu h3)⟩
    · rfl
  refine ⟨π, fun e _ ↦ ?_⟩
  have hcard_inter : ∀ (P : Finset ↥U), (∀ u, π u ∈ P ↔ u ∈ P) →
      #((e.map π.toEmbedding) ∩ P) = #(e ∩ P) := fun P hP ↦
    (card_bij (fun u _ ↦ π u)
      (fun u hu ↦ mem_inter.mpr ⟨mem_map.mpr ⟨u, (mem_inter.mp hu).1, rfl⟩,
        (hP u).mpr (mem_inter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun w hw ↦ by
        rcases mem_inter.mp hw with ⟨hwe, hwP⟩; rcases mem_map.mp hwe with ⟨u, hue, rfl⟩
        exact ⟨u, mem_inter.mpr ⟨hue, (hP u).mp hwP⟩, rfl⟩)).symm
  have hcross : e ∈ ((yanPengSec3Host m).induceFinset U).edges ↔
      e.map π.toEmbedding ∈ ((yanPengSec3Host m).induceFinset U).edges := by
    rw [mem_edges_induceFinset_yanPengSec3Host_iff, mem_edges_induceFinset_yanPengSec3Host_iff,
      card_map, hcard_inter _ hπ_p1, hcard_inter _ hπ_p2, hcard_inter _ hπ_p3]
  have hstar_img : yanPengSec3StarEdges v =
      (yanPengSec3StarEdges v₀).image (fun d ↦ d.map π.toEmbedding) := by
    rw [yanPengSec3StarEdges_def, yanPengSec3StarEdges_def]; split_ifs with h2
    · rw [image_image]; refine image_congr fun j _ ↦ ?_
      change {subPart1Emb (v ⟨0, by omega⟩), subPart1Emb (v ⟨1, by omega⟩), subPart1Emb (v j)} =
        ({subPart1Emb (v₀ ⟨0, by omega⟩), subPart1Emb (v₀ ⟨1, by omega⟩),
          subPart1Emb (v₀ j)} : Finset ↥U).map π.toEmbedding
      ext w; simp only [mem_insert, mem_singleton, mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun hw ↦ ?_, fun ⟨a, ha, haEq⟩ ↦ ?_⟩
      · rcases hw with rfl | rfl | rfl
        · exact ⟨_, Or.inl rfl, hπ_v₀ _⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hπ_v₀ _⟩
        · exact ⟨_, Or.inr (Or.inr rfl), hπ_v₀ _⟩
      · rcases ha with rfl | rfl | rfl
        · exact Or.inl ((haEq.symm).trans (hπ_v₀ _))
        · exact Or.inr (Or.inl ((haEq.symm).trans (hπ_v₀ _)))
        · exact Or.inr (Or.inr ((haEq.symm).trans (hπ_v₀ _)))
    · simp
  have hstar : e ∈ yanPengSec3StarEdges v₀ ↔ e.map π.toEmbedding ∈ yanPengSec3StarEdges v := by
    rw [hstar_img, mem_image]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩,
      fun ⟨d, hd, hEq⟩ ↦ (Finset.map_injective π.toEmbedding hEq) ▸ hd⟩
  rw [mem_edges_yanPengSec3StarReplace_iff, mem_edges_yanPengSec3StarReplace_iff,
    induceFinset_yanPengSec3AlteredHost_not_part1_iff,
    induceFinset_yanPengSec3AlteredHost_not_part1_iff, hcross, hstar]

/-- For the induced subhypergraph `M = (G^*(5m)).induceFinset U` with `#U ≤ s` and `A` `s`-locally
sparse, `M.lagrangian ≤ (yanPengSec3StarReplace M v).lagrangian` holds for every enumeration `v`
of `U ∩ yanPengSec3Part1 m`. -/
theorem lagrangian_induceFinset_le_yanPengSec3StarReplace
    {m s : ℕ} {A : UniformHypergraph 3 (Fin (2 * m))} (hA : A.IsLocallySparse s)
    {U : Finset (Fin (5 * m))} (hU : #U ≤ s)
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    ((yanPengSec3AlteredHost m A).induceFinset U).lagrangian ≤
      (yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v).lagrangian := by
  let M := (yanPengSec3AlteredHost m A).induceFinset U
  by_cases hUne : U.Nonempty
  · have : Nonempty ↥U := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩
    rcases M.exists_isOptimalWeight with ⟨z, hz⟩
    let g : Fin #(U ∩ yanPengSec3Part1 m) → ℝᵒᵈ :=
      fun i ↦ OrderDual.toDual (z (subPart1Emb (v i)))
    let σ : Equiv.Perm (Fin #(U ∩ yanPengSec3Part1 m)) := Tuple.sort g
    let v₀ : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m) := σ.trans v
    have hanti : Antitone (fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦
        z ⟨(v₀ i).1, (mem_inter.mp (v₀ i).2).1⟩) := fun _ _ hij ↦ Tuple.monotone_sort g hij
    exact (lagrangian_le_yanPengSec3StarReplace_of_antitone hA hU subset_rfl hz hanti).trans_eq
      (isoStarReplaceInduceFinset A U v₀ v).lagrangian_eq
  · rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
    have : IsEmpty ↥(∅ : Finset (Fin (5 * m))) := ⟨fun u ↦ notMem_empty u.1 u.2⟩
    rw [lagrangian_of_isEmpty, lagrangian_of_isEmpty]

/-! ### 2. Pairwise symmetry reduction and `2 / 25` upper bound -/

private lemma two_mul_sum_powersetCard_two_add_sum_sq {α : Type*} (T : Finset α) (z : α → ℝ) :
    2 * (∑ e ∈ T.powersetCard 2, ∏ u ∈ e, z u) + ∑ u ∈ T, z u ^ 2 = (∑ u ∈ T, z u) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert x T hx ih =>
      have hdisj : Disjoint (T.powersetCard 2) ((T.powersetCard 1).image (insert x)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases mem_image.mp h2 with ⟨d, _, rfl⟩
        exact hx ((mem_powersetCard.mp h1).1 (mem_insert_self x d))
      have hinj : Set.InjOn (insert x) (T.powersetCard 1 : Set (Finset α)) := by
        intro d₁ hd₁ d₂ hd₂ hEq
        have hx₁ : x ∉ d₁ := fun hm ↦ hx ((mem_powersetCard.mp (mem_coe.mp hd₁)).1 hm)
        have hx₂ : x ∉ d₂ := fun hm ↦ hx ((mem_powersetCard.mp (mem_coe.mp hd₂)).1 hm)
        have := congrArg (·.erase x) hEq; rwa [erase_insert hx₁, erase_insert hx₂] at this
      have hlin : ∑ d ∈ T.powersetCard 1, ∏ v ∈ insert x d, z v = z x * ∑ u ∈ T, z u := by
        rw [powersetCard_one, sum_map, mul_sum]; refine sum_congr rfl fun u hu ↦ ?_
        have hxu : x ≠ u := fun hEq ↦ hx (hEq ▸ hu)
        simp [prod_insert (show x ∉ ({u} : Finset α) by simp [hxu])]
      rw [powersetCard_succ_insert hx, sum_union hdisj, sum_image hinj, hlin, sum_insert hx,
        sum_insert hx]
      linarith [ih]

private lemma card_le_two_sq_sum_le {α : Type*} (S : Finset α) (z : α → ℝ) (hc : #S ≤ 2) :
    (∑ u ∈ S, z u) ^ 2 ≤ 2 * ∑ u ∈ S, z u ^ 2 := by
  classical
  rcases (show #S = 0 ∨ #S = 1 ∨ #S = 2 by omega) with h | h | h
  · rw [card_eq_zero.mp h]; simp
  · rcases card_eq_one.mp h with ⟨x, hS⟩; rw [hS]; simp; nlinarith [sq_nonneg (z x)]
  · rcases card_eq_two.mp h with ⟨x, y, hxy, hS⟩
    rw [hS, sum_pair hxy, sum_pair hxy]; nlinarith [sq_nonneg (z x - z y)]

private lemma mem_yanPengSec3StarEdges_iff_subPart1 {m : ℕ} {U : Finset (Fin (5 * m))}
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) (e : Finset ↥U) :
    e ∈ yanPengSec3StarEdges v ↔ #e = 3 ∧ e ⊆ subPart1 m U ∧
      ((univ.filter fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2).image
        (subPart1Emb ∘ v)) ⊆ e := by
  let S₀ := (univ.filter fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2).image (subPart1Emb ∘ v)
  constructor
  · intro he
    refine ⟨card_of_mem_yanPengSec3StarEdges he,
      fun u hu ↦ mem_filter.mpr ⟨mem_univ u, mem_part1_of_mem_yanPengSec3StarEdges he u hu⟩, ?_⟩
    rw [yanPengSec3StarEdges_def] at he; split_ifs at he with h2
    · rcases mem_image.mp he with ⟨j, _, rfl⟩
      intro u hu; rw [fin_filter_lt_two h2, image_insert, image_singleton] at hu
      rcases mem_insert.mp hu with rfl | hu1
      · simp
      · rw [mem_singleton.mp hu1]; simp
    · exact False.elim (notMem_empty e he)
  · rintro ⟨hc, he1, hS₀⟩
    rw [yanPengSec3StarEdges_def]; split_ifs with h2
    · have hS₀_eq : S₀ = {subPart1Emb (v ⟨0, by omega⟩), subPart1Emb (v ⟨1, by omega⟩)} := by
        dsimp only [S₀]; rw [fin_filter_lt_two h2, image_insert, image_singleton]; rfl
      have hu01 : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v ⟨1, by omega⟩) := fun hEq ↦ by
        have := v.injective (subPart1Emb.injective hEq); simp at this
      have hcS₀ : #S₀ = 2 := by rw [hS₀_eq, card_pair hu01]
      rcases card_eq_one.mp (show #(e \ S₀) = 1 by
        rw [card_sdiff_of_subset hS₀, hc, hcS₀]) with ⟨w, hw⟩
      rcases mem_sdiff.mp (hw ▸ mem_singleton_self w) with ⟨hwe, hwnS₀⟩
      have hw1 : w.1 ∈ yanPengSec3Part1 m := (mem_filter.mp (he1 hwe)).2
      let j := v.symm ⟨w.1, mem_inter.mpr ⟨w.2, hw1⟩⟩
      have hj_eq : subPart1Emb (v j) = w := Subtype.ext (by simp [j])
      have hj2 : 2 ≤ j.1 := by
        by_contra hlt; push Not at hlt
        exact hwnS₀ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hlt⟩, hj_eq⟩)
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj2⟩, ?_⟩
      have he_eq : e = insert w S₀ := by
        rw [← union_sdiff_of_subset hS₀, hw, union_comm, insert_eq]
      rw [he_eq, hS₀_eq, ← hj_eq]
      ext a; simp only [mem_insert, mem_singleton, subPart1Emb_apply]; tauto
    · exfalso
      have hc1 : #(subPart1 m U) = #(U ∩ yanPengSec3Part1 m) :=
        card_bij (fun u _ ↦ u.1) (fun u hu ↦ mem_inter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (mem_inter.mp hx).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).2⟩, rfl⟩)
      have := card_le_card he1; omega

private lemma isPairwiseSymmetric_starReplace_parts {m : ℕ}
    (A : UniformHypergraph 3 (Fin (2 * m))) (U : Finset (Fin (5 * m)))
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    let N := yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v
    let S₀ :=
      (univ.filter fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2).image (subPart1Emb ∘ v)
    let S₁ :=
      (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1).image (subPart1Emb ∘ v)
    N.IsPairwiseSymmetric S₀ ∧ N.IsPairwiseSymmetric S₁ := by
  intro N S₀ S₁
  have hS₀_sub : S₀ ⊆ subPart1 m U := fun u hu ↦ by
    rcases mem_image.mp hu with ⟨i, _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (v i).2).2⟩
  have hS₁_sub : S₁ ⊆ subPart1 m U := fun u hu ↦ by
    rcases mem_image.mp hu with ⟨j, _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (v j).2).2⟩
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro u h0 h1
    rcases mem_image.mp h0 with ⟨i, hi, hiEq⟩; rcases mem_image.mp h1 with ⟨j, hj, hjEq⟩
    have hij : i = j := v.injective (subPart1Emb.injective (hiEq.trans hjEq.symm))
    subst hij; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
  have hswap_cross : ∀ {x y : ↥U} {f : Finset ↥U},
      x ∈ subPart1 m U → y ∈ subPart1 m U → x ∉ f → y ∉ f →
      insert x f ∈ ((yanPengSec3Host m).induceFinset U).edges →
      insert y f ∈ ((yanPengSec3Host m).induceFinset U).edges := by
    intro x y f hx1 hy1 hxf hyf hmem
    rcases subPart_disjoint_and_cov m U with ⟨hd12, hd13, _, _⟩
    have hi1 : ∀ z (hz1 : z ∈ subPart1 m U) (hzf : z ∉ f),
        #(insert z f ∩ subPart1 m U) = #(f ∩ subPart1 m U) + 1 := fun z hz1 hzf ↦ by
      rw [insert_inter_of_mem hz1, card_insert_of_notMem (fun hm ↦ hzf (mem_inter.mp hm).1)]
    rw [mem_edges_induceFinset_yanPengSec3Host_iff] at hmem ⊢
    rw [card_insert_of_notMem hxf, hi1 x hx1 hxf,
      insert_inter_of_notMem (Finset.disjoint_left.mp hd12 hx1),
      insert_inter_of_notMem (Finset.disjoint_left.mp hd13 hx1)] at hmem
    rw [card_insert_of_notMem hyf, hi1 y hy1 hyf,
      insert_inter_of_notMem (Finset.disjoint_left.mp hd12 hy1),
      insert_inter_of_notMem (Finset.disjoint_left.mp hd13 hy1)]
    exact hmem
  have hsym0 : ∀ {x y : ↥U}, x ∈ S₀ → y ∈ S₀ → x ≠ y → N.shiftLink x y = ∅ := by
    intro x y hx hy hxy; ext f; simp only [mem_shiftLink_iff, notMem_empty, iff_false]
    rintro ⟨hyf, hxf, hmem, hnmem⟩; apply hnmem
    rw [mem_edges_yanPengSec3StarReplace_iff,
      induceFinset_yanPengSec3AlteredHost_not_part1_iff] at hmem ⊢
    rcases hmem with hcross | hstar
    · exact Or.inl (hswap_cross (hS₀_sub hx) (hS₀_sub hy) hxf hyf hcross)
    · exfalso
      have hS₀_in := ((mem_yanPengSec3StarEdges_iff_subPart1 v (insert x f)).mp hstar).2.2 hy
      exact (mem_insert.mp hS₀_in).elim (fun h ↦ hxy h.symm) hyf
  have hsym1 : ∀ {x y : ↥U}, x ∈ S₁ → y ∈ S₁ → x ≠ y → N.shiftLink x y = ∅ := by
    intro x y hx hy _; ext f; simp only [mem_shiftLink_iff, notMem_empty, iff_false]
    rintro ⟨hyf, hxf, hmem, hnmem⟩; apply hnmem
    rw [mem_edges_yanPengSec3StarReplace_iff,
      induceFinset_yanPengSec3AlteredHost_not_part1_iff] at hmem ⊢
    rcases hmem with hcross | hstar
    · exact Or.inl (hswap_cross (hS₁_sub hx) (hS₁_sub hy) hxf hyf hcross)
    · refine Or.inr ((mem_yanPengSec3StarEdges_iff_subPart1 v (insert y f)).mpr ?_)
      rcases (mem_yanPengSec3StarEdges_iff_subPart1 v (insert x f)).mp hstar with
        ⟨hc, hsub1, hS₀_in⟩
      rw [card_insert_of_notMem hxf] at hc
      refine ⟨by rw [card_insert_of_notMem hyf, hc],
        insert_subset (hS₁_sub hy) ((subset_insert x f).trans hsub1), fun z hz ↦ ?_⟩
      have hzx : z ≠ x := fun hEq ↦ Finset.disjoint_left.mp hdisj01 hz (hEq ▸ hx)
      exact mem_insert_of_mem ((mem_insert.mp (hS₀_in hz)).resolve_left hzx)
  exact ⟨isPairwiseSymmetric_iff.mpr fun _ hi _ hj hij ↦ ⟨hsym0 hi hj hij, hsym0 hj hi hij.symm⟩,
    isPairwiseSymmetric_iff.mpr fun _ hi _ hj hij ↦ ⟨hsym1 hi hj hij, hsym1 hj hi hij.symm⟩⟩

/-- Global upper bound `≤ 2 / 25` on the Lagrangian of the star-replaced hypergraph
`yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v`. -/
theorem lagrangian_yanPengSec3StarReplace_le_two_div_twentyFive
    {m : ℕ} (A : UniformHypergraph 3 (Fin (2 * m))) (U : Finset (Fin (5 * m)))
    (v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m)) :
    (yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v).lagrangian ≤
      2 / 25 := by
  let N := yanPengSec3StarReplace ((yanPengSec3AlteredHost m A).induceFinset U) v
  by_cases hUne : U.Nonempty
  · have : Nonempty ↥U := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩
    let S₀ : Finset ↥U :=
      (univ.filter fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2).image (subPart1Emb ∘ v)
    let S₁ : Finset ↥U :=
      (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1).image (subPart1Emb ∘ v)
    have hdisj01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro u h0 h1
      rcases mem_image.mp h0 with ⟨i, hi, hiEq⟩; rcases mem_image.mp h1 with ⟨j, hj, hjEq⟩
      have hij : i = j := v.injective (subPart1Emb.injective (hiEq.trans hjEq.symm))
      subst hij; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
    have hS01_union : S₀ ∪ S₁ = subPart1 m U := by
      ext u; simp only [S₀, S₁, subPart1, mem_union, mem_image, mem_filter, mem_univ, true_and,
        Function.comp_apply]
      refine ⟨?_, fun hu1 ↦ ?_⟩
      · rintro (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
        · exact (mem_inter.mp (v i).2).2
        · exact (mem_inter.mp (v j).2).2
      · let k := v.symm ⟨u.1, mem_inter.mpr ⟨u.2, hu1⟩⟩
        have hk_eq : subPart1Emb (v k) = u := Subtype.ext (by simp [k])
        by_cases hk2 : k.1 < 2
        · exact Or.inl ⟨k, hk2, hk_eq⟩
        · exact Or.inr ⟨k, by omega, hk_eq⟩
    rcases isPairwiseSymmetric_starReplace_parts A U v with ⟨hsym0, hsym1⟩
    let Sfam : Fin 2 → Finset ↥U := ![S₀, S₁]
    have hfam_disj : Pairwise (Function.onFun Disjoint Sfam) := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q
      · exact False.elim (hpq rfl)
      · exact hdisj01
      · exact hdisj01.symm
      · exact False.elim (hpq rfl)
    have hfam_sym : ∀ q : Fin 2, N.IsPairwiseSymmetric (Sfam q) := fun q ↦ by
      fin_cases q <;> [exact hsym0; exact hsym1]
    rcases N.exists_isOptimalWeight_const_on_family Sfam hfam_disj hfam_sym with ⟨z, hzOpt, hzC⟩
    rcases isOptimalWeight_iff.mp hzOpt with ⟨hzSimp, hzEq⟩
    rcases mem_simplexSet_iff.mp hzSimp with ⟨hzNN, hzSum⟩
    let a : ℝ := ∑ u ∈ S₀, z u; let b : ℝ := ∑ u ∈ S₁, z u
    let c : ℝ := ∑ u ∈ subPart2 m U, z u; let d : ℝ := ∑ u ∈ subPart3 m U, z u
    have ha : 0 ≤ a := sum_nonneg fun u _ ↦ hzNN u
    have hb : 0 ≤ b := sum_nonneg fun u _ ↦ hzNN u
    have hc : 0 ≤ c := sum_nonneg fun u _ ↦ hzNN u
    have hd : 0 ≤ d := sum_nonneg fun u _ ↦ hzNN u
    rcases subPart_disjoint_and_cov m U with ⟨hd12, hd13, hd23, hcov⟩
    have hab_eq : a + b = ∑ u ∈ subPart1 m U, z u := by rw [← sum_union hdisj01, hS01_union]
    have hsum : a + b + c + d = 1 := by
      rw [hab_eq, ← sum_union hd12, ← sum_union (disjoint_union_left.mpr ⟨hd13, hd23⟩),
        hcov, hzSum]
    have hcS₀_le : #S₀ ≤ 2 := by
      refine card_image_le.trans ?_
      by_cases h2 : 2 ≤ #(U ∩ yanPengSec3Part1 m)
      · rw [fin_filter_lt_two h2]; exact (card_insert_le _ _).trans (by simp)
      · exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]; omega)
    have hcross_eq : ∑ e ∈ N.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m),
          ∏ u ∈ e, z u =
        (a + b) * c * d + (∑ e₁ ∈ (subPart1 m U).powersetCard 2, ∏ u ∈ e₁, z u) * c +
          (∑ e₂ ∈ (subPart2 m U).powersetCard 2, ∏ u ∈ e₂, z u) * d := by
      have hfilt : N.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) =
          (((univ : Finset ↥U).powersetCard 3).filter fun e ↦
            (#(e ∩ subPart1 m U) = 1 ∧ #(e ∩ subPart2 m U) = 1 ∧ #(e ∩ subPart3 m U) = 1) ∨
            (#(e ∩ subPart1 m U) = 2 ∧ #(e ∩ subPart2 m U) = 1) ∨
            (#(e ∩ subPart2 m U) = 2 ∧ #(e ∩ subPart3 m U) = 1)) := by
        ext e; simp only [N, mem_filter, mem_edges_yanPengSec3StarReplace_iff,
          induceFinset_yanPengSec3AlteredHost_not_part1_iff, mem_powersetCard, subset_univ,
          true_and, ← mem_edges_induceFinset_yanPengSec3Host_iff]
        refine ⟨fun ⟨h, hnot⟩ ↦ h.elim id fun hs ↦
            False.elim (hnot (mem_part1_of_mem_yanPengSec3StarEdges hs)),
          fun h ↦ ⟨Or.inl h, fun hall ↦ ?_⟩⟩
        have he2 : e ∩ subPart2 m U = ∅ := by
          rw [← Finset.disjoint_iff_inter_eq_empty]
          exact hd12.mono_left fun u hu ↦ mem_filter.mpr ⟨mem_univ u, hall u hu⟩
        rcases mem_edges_induceFinset_yanPengSec3Host_iff.mp h with ⟨_, hp⟩
        rw [he2, card_empty] at hp; omega
      rw [hfilt, sum_three_part_host_eq hd12 hd13 hd23 hcov z, ← hab_eq]
    have hstar_le : ∑ e ∈ yanPengSec3StarEdges v, ∏ u ∈ e, z u ≤ a ^ 2 * b / 4 := by
      rw [sum_yanPengSec3StarEdges_eq]
      by_cases h2 : 2 ≤ #(U ∩ yanPengSec3Part1 m)
      · have h01 : (⟨0, by omega⟩ : Fin #(U ∩ yanPengSec3Part1 m)) ≠ ⟨1, by omega⟩ := by simp
        have hu01 : subPart1Emb (v ⟨0, by omega⟩) ≠ subPart1Emb (v ⟨1, by omega⟩) := fun hEq ↦
          h01 (v.injective (subPart1Emb.injective hEq))
        have hS₀_eq : S₀ = {subPart1Emb (v ⟨0, by omega⟩), subPart1Emb (v ⟨1, by omega⟩)} := by
          dsimp only [S₀]; rw [fin_filter_lt_two h2, image_insert, image_singleton]; rfl
        have hzC0 : ∀ i ∈ S₀, ∀ j ∈ S₀, z i = z j := hzC 0
        have hz01 : z (subPart1Emb (v ⟨0, by omega⟩)) = z (subPart1Emb (v ⟨1, by omega⟩)) :=
          hzC0 _ (by rw [hS₀_eq]; simp) _ (by rw [hS₀_eq]; simp)
        have ha_pair : a = 2 * z (subPart1Emb (v ⟨1, by omega⟩)) := by
          dsimp only [a]; rw [hS₀_eq, sum_pair hu01, hz01]; ring
        have hprod01 : (∏ i ∈ univ.filter (fun i : Fin #(U ∩ yanPengSec3Part1 m) ↦ i.1 < 2),
            z (subPart1Emb (v i))) = a ^ 2 / 4 := by
          rw [fin_filter_lt_two h2, prod_pair h01, hz01, ha_pair]; ring
        have hb_sum : ∑ j ∈ univ.filter (fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1),
            z (subPart1Emb (v j)) = b := by
          dsimp only [b, S₁]
          rw [sum_image (g := subPart1Emb ∘ v)
            (fun _ _ _ _ hEq ↦ v.injective (subPart1Emb.injective hEq))]
          simp only [Function.comp_apply]
        simp_rw [hprod01]; rw [← mul_sum, hb_sum]; ring_nf; exact le_rfl
      · have hemp : (univ.filter fun j : Fin #(U ∩ yanPengSec3Part1 m) ↦ 2 ≤ j.1) = ∅ := by
          ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        rw [hemp, sum_empty]; positivity
    have hN_split : N.lagrangianPoly z =
        (∑ e ∈ N.edges.filter (fun e ↦ ¬ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), ∏ u ∈ e, z u) +
        (∑ e ∈ yanPengSec3StarEdges v, ∏ u ∈ e, z u) := by
      have hfilt_star : N.edges.filter (fun e ↦ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m) =
          yanPengSec3StarEdges v := by
        ext e; simp only [N, mem_filter, mem_edges_yanPengSec3StarReplace_iff]
        exact ⟨fun ⟨h, hall⟩ ↦ h.elim (fun ⟨_, hnot⟩ ↦ False.elim (hnot hall)) id,
          fun hs ↦ ⟨Or.inr hs, mem_part1_of_mem_yanPengSec3StarEdges hs⟩⟩
      rw [lagrangianPoly_def, ← sum_filter_add_sum_filter_not N.edges
        (fun e ↦ ∀ u ∈ e, u.1 ∈ yanPengSec3Part1 m), hfilt_star, add_comm]
    have hp1_le : ∑ e₁ ∈ (subPart1 m U).powersetCard 2, ∏ u ∈ e₁, z u ≤
        a ^ 2 / 4 + a * b + b ^ 2 / 2 := by
      have hid := two_mul_sum_powersetCard_two_add_sum_sq (subPart1 m U) z
      rw [← hab_eq, ← hS01_union, sum_union hdisj01] at hid
      have hS₀_sq : a ^ 2 ≤ 2 * ∑ u ∈ S₀, z u ^ 2 := card_le_two_sq_sum_le S₀ z hcS₀_le
      have hS₁_sq : 0 ≤ ∑ u ∈ S₁, z u ^ 2 := sum_nonneg fun u _ ↦ sq_nonneg (z u)
      rw [hS01_union] at hid
      linarith
    have hp2_le : ∑ e₂ ∈ (subPart2 m U).powersetCard 2, ∏ u ∈ e₂, z u ≤ c ^ 2 / 2 := by
      have hid := two_mul_sum_powersetCard_two_add_sum_sq (subPart2 m U) z
      have hsq : 0 ≤ ∑ u ∈ subPart2 m U, z u ^ 2 := sum_nonneg fun u _ ↦ sq_nonneg (z u)
      linarith [show ∑ u ∈ subPart2 m U, z u = c from rfl]
    have hpoly_le : N.lagrangianPoly z ≤ yanPengSec3Poly a b c d := by
      rw [hN_split, hcross_eq, yanPengSec3Poly_def]
      linarith [mul_le_mul_of_nonneg_right hp1_le hc, mul_le_mul_of_nonneg_right hp2_le hd]
    exact (hzEq ▸ hpoly_le).trans (yanPengSec3Poly_le_two_div_twentyFive ha hb hc hd hsum)
  · rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
    have : IsEmpty ↥(∅ : Finset (Fin (5 * m))) := ⟨fun u ↦ notMem_empty u.1 u.2⟩
    rw [N.lagrangian_of_isEmpty]; norm_num

/-- Any induced subhypergraph `(yanPengSec3AlteredHost m A).induceFinset U` on `#U ≤ s` vertices
has Lagrangian at most `2 / 25` when `A` is `s`-locally sparse. -/
theorem lagrangian_induceFinset_yanPengSec3AlteredHost_le_two_div_twentyFive
    {m s : ℕ} {A : UniformHypergraph 3 (Fin (2 * m))} (hA : A.IsLocallySparse s)
    {U : Finset (Fin (5 * m))} (hU : #U ≤ s) :
    ((yanPengSec3AlteredHost m A).induceFinset U).lagrangian ≤ 2 / 25 := by
  let v : Fin #(U ∩ yanPengSec3Part1 m) ≃ ↥(U ∩ yanPengSec3Part1 m) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  exact (lagrangian_induceFinset_le_yanPengSec3StarReplace hA hU v).trans
    (lagrangian_yanPengSec3StarReplace_le_two_div_twentyFive A U v)

/-- Every `3`-uniform hypergraph `M` on at most `s` vertices embedding into
`yanPengSec3AlteredHost m A` (with `A` `s`-locally sparse) satisfies `M.lagrangian ≤ 2 / 25`. -/
theorem lagrangian_le_two_div_twentyFive_of_embeds_yanPengSec3AlteredHost
    {m s : ℕ} {A : UniformHypergraph 3 (Fin (2 * m))} (hA : A.IsLocallySparse s)
    {W : Type*} [Fintype W] {M : UniformHypergraph 3 W}
    (hW : Fintype.card W ≤ s) (hemb : M.Embeds (yanPengSec3AlteredHost m A)) :
    M.lagrangian ≤ 2 / 25 := by
  classical
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
  let U : Finset (Fin (5 * m)) := (univ : Finset W).image φ
  have hU : #U ≤ s := (card_image_le.trans_eq card_univ).trans hW
  let ψ : W → ↥U := fun w ↦ ⟨φ w, mem_image_of_mem φ (mem_univ w)⟩
  have hψ_emb : M.Embeds ((yanPengSec3AlteredHost m A).induceFinset U) :=
    embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨fun _ _ h ↦ hφinj (Subtype.mk.inj h),
      isHom_iff.mpr fun e he ↦ by
        rw [mem_edges_induceFinset_iff]
        have himg : (e.image ψ).map (Function.Embedding.subtype _) = e.image φ := by
          ext x; simp [ψ]
        rw [himg]; exact hφhom.image_mem he⟩⟩
  exact (lagrangian_mono_of_embeds hψ_emb).trans
    (lagrangian_induceFinset_yanPengSec3AlteredHost_le_two_div_twentyFive hA hU)

end Papers.arxiv_2112_14943
