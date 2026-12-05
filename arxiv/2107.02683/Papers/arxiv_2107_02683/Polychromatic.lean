module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02683.Model

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Superposition of Bernoulli Random Graphs: Monochromatic/Polychromatic Decomposition

Monochromatic vs. polychromatic copy decompositions, coupling error bounds
`|S̃_F - 𝒩_F| ≤ 𝒩^*_{F, P}`, symmetry identities `E[𝒩^*_{F, P}] = C(n, v_F) a_F h_F`, and exact
polychromatic expectation expansions over edge-set partitions.

## Main declarations

- `IsMonochromaticSubgraph`, `superpositionCopyCount`, `monoCopyCount`, `polyCopyCount`,
  `polyColoringCount`, `coloredPolyCopyCount`
- `superpositionCopyCount_eq_mono_add_poly`, `polyCopyCount_le_coloredPolyCopyCount`,
  `monoCopyCount_le_sumTruncatedLayerCopyCount`,
  `sumTruncatedLayerCopyCount_le_mono_add_coloredPoly`,
  `abs_sumTruncated_sub_superposition_le_coloredPoly`
- `canonicalCopy`, `expectedPolyColorings`, `quotientClasses`, `quotientCard`,
  `nontrivialEdgePartitions`, `classEdgeCount`, `classVertCount`
- `expectedPolyColorings_eq_sum`, `integral_polyColoringCount_eq_expectedPolyColorings`,
  `integral_coloredPolyCopyCount_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 2.1
(`\eqref{2021-05-18}`, `\eqref{2021-04-09+13}`) and Section 2.2 (`\eqref{2021-03-18+2}`,
`\eqref{2021-06-28+5}`, `\eqref{2021-03-01}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Monochromatic vs. Polychromatic Decomposition -/

section Decomposition

/-- Predicate expressing that a subgraph `H` of `⊤ : SimpleGraph (Fin n)` is monochromatic in the
coupled superposition `G^*_{[n, m]}`: all its edges lie in a unique layer `i < m` and none appear
in any other layer `j < m`. -/
@[expose]
def IsMonochromaticSubgraph {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : Prop :=
  ∃ i ∈ Finset.range m,
    H.edgeSet ⊆ (layerGraph X Q n i ω).edgeSet ∧
    ∀ j ∈ Finset.range m, j ≠ i → Disjoint H.edgeSet (layerGraph X Q n j ω).edgeSet

theorem isMonochromaticSubgraph_def {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    IsMonochromaticSubgraph X Q n m ω H ↔
      ∃ i ∈ Finset.range m,
        H.edgeSet ⊆ (layerGraph X Q n i ω).edgeSet ∧
        ∀ j ∈ Finset.range m, j ≠ i → Disjoint H.edgeSet (layerGraph X Q n j ω).edgeSet :=
  Iff.rfl

/-- Number `𝒩_F` of copies of `F` in the superposition graph `G_{[n, m]}`. -/
@[expose]
noncomputable def superpositionCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ :=
  (superpositionGraph X Q n m ω).copyCount F

theorem superpositionCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    superpositionCopyCount F X Q n m ω = (superpositionGraph X Q n m ω).copyCount F :=
  rfl

/-- Number `𝒩_{F, M}` of monochromatic copies of `F` in `G_{[n, m]}`. -/
@[expose]
noncomputable def monoCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ := by
  classical
  exact #{H : (⊤ : SimpleGraph (Fin n)).Subgraph |
    Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
    IsMonochromaticSubgraph X Q n m ω H}

theorem monoCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    monoCopyCount F X Q n m ω = by
      classical
      exact #{H : (⊤ : SimpleGraph (Fin n)).Subgraph |
        Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
        IsMonochromaticSubgraph X Q n m ω H} :=
  rfl

/-- Number `𝒩_{F, P}` of polychromatic copies of `F` in `G_{[n, m]}`. -/
@[expose]
noncomputable def polyCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ := by
  classical
  exact #{H : (⊤ : SimpleGraph (Fin n)).Subgraph |
    Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
    ¬ IsMonochromaticSubgraph X Q n m ω H}

theorem polyCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    polyCopyCount F X Q n m ω = by
      classical
      exact #{H : (⊤ : SimpleGraph (Fin n)).Subgraph |
        Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
        ¬ IsMonochromaticSubgraph X Q n m ω H} :=
  rfl

/-- Number of valid polychromatic colorings of a fixed subgraph `H` of `K_n` inside
`G^*_{[n, m]}`. -/
@[expose]
noncomputable def polyColoringCount {Ω₀ : Type*} {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  exact #{c : H.edgeSet → Fin m |
    (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
    ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂}

theorem polyColoringCount_def {Ω₀ : Type*} {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    polyColoringCount H X Q m ω = by
      classical
      let _ : Fintype H.edgeSet := Fintype.ofFinite _
      exact #{c : H.edgeSet → Fin m |
        (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
        ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂} :=
  rfl

/-- Total number `𝒩^*_{F, P}` of polychromatic colored copies of `F` in the multigraph
`G^*_{[n, m]}`. -/
@[expose]
noncomputable def coloredPolyCopyCount {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) : ℕ := by
  classical
  exact ∑ H ∈ Finset.univ.filter (fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦
    Nonempty (F ≃g H.coe)), polyColoringCount H X Q m ω

theorem coloredPolyCopyCount_def {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    coloredPolyCopyCount F X Q n m ω = by
      classical
      exact ∑ H ∈ Finset.univ.filter (fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦
        Nonempty (F ≃g H.coe)), polyColoringCount H X Q m ω :=
  rfl

/-- Exact partition identity `𝒩_F = 𝒩_{F, M} + 𝒩_{F, P}`. -/
theorem superpositionCopyCount_eq_mono_add_poly {W Ω₀ : Type*} (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    superpositionCopyCount F X Q n m ω =
      monoCopyCount F X Q n m ω + polyCopyCount F X Q n m ω := by
  classical
  rw [superpositionCopyCount, copyCount_eq_card_top_subgraphs, monoCopyCount, polyCopyCount]
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦
      Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet)
    (IsMonochromaticSubgraph X Q n m ω)
  simpa [Finset.filter_filter, and_assoc] using h.symm

private lemma exists_polyColoring_of_not_mono {Ω₀ : Type*} {n m : ℕ}
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} {ω : SuperpositionSpace Ω₀ n}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hsub : H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet)
    (hnot : ¬ IsMonochromaticSubgraph X Q n m ω H) (h2 : 2 ≤ H.edgeSet.ncard) :
    0 < polyColoringCount H X Q m ω := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  have hedge (e : H.edgeSet) : ∃ i : Fin m, e.1 ∈ (layerGraph X Q n i.val ω).edgeSet := by
    rcases e with ⟨e, heH⟩
    have he := hsub heH
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨i, hi, hadj⟩ := (superpositionGraph_adj X Q n m ω u v).mp he
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, hadj⟩
  rw [polyColoringCount, Finset.card_pos]
  by_cases hall : ∃ i : Fin m, H.edgeSet ⊆ (layerGraph X Q n i.val ω).edgeSet
  · obtain ⟨i, hi⟩ := hall
    have hj : ∃ j : Fin m, j ≠ i ∧ ∃ e₀ : H.edgeSet,
        e₀.1 ∈ (layerGraph X Q n j.val ω).edgeSet := by
      by_contra hnone; push Not at hnone; apply hnot
      refine ⟨i.val, Finset.mem_range.mpr i.isLt, hi, fun j hj hne ↦ Set.disjoint_left.mpr
        fun e he1 he2 ↦ hnone ⟨j, Finset.mem_range.mp hj⟩
          (fun heq ↦ hne (congrArg Fin.val heq)) ⟨e, he1⟩ he2⟩
    obtain ⟨j, hij, e₀, he₀⟩ := hj
    have hcard_gt : 1 < Fintype.card H.edgeSet := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    obtain ⟨e₁, he₁⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt e₀
    refine ⟨fun e ↦ if e = e₀ then j else i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun e ↦ by by_cases he : e = e₀ <;> simp [he, he₀, hi e.2],
        e₀, e₁, by simp [hij, he₁]⟩⟩⟩
  · push Not at hall
    let c : H.edgeSet → Fin m := fun e ↦ (hedge e).choose
    have hc_mem (e : H.edgeSet) : e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet :=
      (hedge e).choose_spec
    have hne : ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂ := by
      have hcard_pos : 0 < Fintype.card H.edgeSet := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
      obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hcard_pos
      by_contra hconst; push Not at hconst
      exact hall (c e₀) fun e he ↦ hconst ⟨e, he⟩ e₀ ▸ hc_mem ⟨e, he⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_mem, hne⟩⟩

/-- Polychromatic uncolored copies are bounded by colored polychromatic copies:
`𝒩_{F, P} ≤ 𝒩^*_{F, P}` whenever `2 ≤ e_F`. -/
theorem polyCopyCount_le_coloredPolyCopyCount {W Ω₀ : Type*} {F : SimpleGraph W}
    (h2 : 2 ≤ F.edgeSet.ncard) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) :
    polyCopyCount F X Q n m ω ≤ coloredPolyCopyCount F X Q n m ω := by
  classical
  rw [polyCopyCount, coloredPolyCopyCount]
  let P := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦
    Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
    ¬ IsMonochromaticSubgraph X Q n m ω H
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (F ≃g H.coe)
  calc #P = ∑ _H ∈ P, 1 := by simp
    _ ≤ ∑ H ∈ P, polyColoringCount H X Q m ω := Finset.sum_le_sum fun H hH ↦ by
      have hH' := (Finset.mem_filter.mp hH).2
      exact exists_polyColoring_of_not_mono hH'.2.1 hH'.2.2
        (by rw [subgraph_edgeSet_ncard_eq H hH'.1]; exact h2)
    _ ≤ ∑ H ∈ T, polyColoringCount H X Q m ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun H hH ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hH).2.1⟩) fun _ _ _ ↦ Nat.zero_le _

private def liftLayerSubgraph {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval)
    (n i : ℕ) (ω : SuperpositionSpace Ω₀ n)
    (H' : (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph) :
    (⊤ : SimpleGraph (Fin n)).Subgraph :=
  (H'.map (SimpleGraph.Embedding.map (layerEmb X n i ω)
    (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2)).toHom).map
    (SimpleGraph.Hom.ofLE le_top)

private lemma liftLayerSubgraph_inj {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval)
    (n i : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    Function.Injective (liftLayerSubgraph X Q n i ω) := by
  intro H₁ H₂ heq
  let f := layerEmb X n i ω
  ext a b
  · constructor <;> intro ha
    · have hm : f a ∈ (liftLayerSubgraph X Q n i ω H₁).verts := ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
      rw [heq] at hm; rcases hm with ⟨_, ⟨a', ha', rfl⟩, heqa⟩; exact f.injective heqa ▸ ha'
    · have hm : f a ∈ (liftLayerSubgraph X Q n i ω H₂).verts := ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
      rw [← heq] at hm; rcases hm with ⟨_, ⟨a', ha', rfl⟩, heqa⟩; exact f.injective heqa ▸ ha'
  · constructor <;> intro hab
    · have ha : (liftLayerSubgraph X Q n i ω H₁).Adj (f a) (f b) :=
        ⟨f a, f b, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
      rw [heq] at ha; rcases ha with ⟨_, _, ⟨a', b', hab', rfl, rfl⟩, ha', hb'⟩
      exact f.injective ha' ▸ f.injective hb' ▸ hab'
    · have ha : (liftLayerSubgraph X Q n i ω H₂).Adj (f a) (f b) :=
        ⟨f a, f b, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
      rw [← heq] at ha; rcases ha with ⟨_, _, ⟨a', b', hab', rfl, rfl⟩, ha', hb'⟩
      exact f.injective ha' ▸ f.injective hb' ▸ hab'

private lemma liftLayerSubgraph_iso {W Ω₀ : Type*} {F : SimpleGraph W}
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n i : ℕ) (ω : SuperpositionSpace Ω₀ n)
    {H' : (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph}
    (h : Nonempty (F ≃g H'.coe)) :
    Nonempty (F ≃g (liftLayerSubgraph X Q n i ω H').coe) := by
  let emb := SimpleGraph.Embedding.map (layerEmb X n i ω)
    (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2)
  let iso₂ : (H'.map emb.toHom).coe ≃g (liftLayerSubgraph X Q n i ω H').coe :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, ⟨x, hx, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, by rcases hx with ⟨y, hy, rfl⟩; exact hy⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        constructor
        · rintro ⟨_, _, hab, rfl, rfl⟩; exact hab
        · intro hab; exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
  exact ⟨h.some.trans ((SimpleGraph.Copy.isoSubgraphMap emb.toCopy H').trans iso₂)⟩

private lemma liftLayerSubgraph_edgeSet_subset {Ω₀ : Type*} (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval)
    (n i : ℕ) (ω : SuperpositionSpace Ω₀ n)
    (H' : (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph) :
    (liftLayerSubgraph X Q n i ω H').edgeSet ⊆ (layerGraph X Q n i ω).edgeSet := by
  intro e he; induction e using Sym2.ind with | _ u v =>
  rcases he with ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩
  rw [SimpleGraph.mem_edgeSet, layerGraph_def, SimpleGraph.map_adj]
  exact ⟨a, b, H'.adj_sub hab, rfl, rfl⟩

/-- Monochromatic copies are bounded by the sum of truncated layer copy counts:
`𝒩_{F, M} ≤ S̃_F` whenever `F` has no isolated vertices. -/
theorem monoCopyCount_le_sumTruncatedLayerCopyCount {W Ω₀ : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj]
    (hdeg : ∀ w : W, 0 < F.degree w) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) :
    monoCopyCount F X Q n m ω ≤ sumTruncatedLayerCopyCount F X Q n m ω := by
  classical
  rw [monoCopyCount, sumTruncatedLayerCopyCount_def]
  let M := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦
    Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
    IsMonochromaticSubgraph X Q n m ω H
  let S (i : ℕ) := Finset.univ.filter fun H' :
      (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph ↦
    Nonempty (F ≃g H'.coe)
  have hS_eq : ∑ i ∈ Finset.range m, truncatedLayerCopyCount F X Q n i ω =
      #((Finset.range m).sigma S) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [truncatedLayerCopyCount_def, SimpleGraph.copyCount, S]; convert rfl
  rw [hS_eq]
  have hmap_verts : ∀ H : (⊤ : SimpleGraph (Fin n)).Subgraph, Nonempty (F ≃g H.coe) →
      ∀ v ∈ H.verts, ∃ e ∈ H.edgeSet, v ∈ e := by
    intro H ⟨iso⟩ v hv
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj (iso.symm ⟨v, hv⟩)).mp
      (hdeg (iso.symm ⟨v, hv⟩))
    have hadj : H.Adj v (iso w).1 := by simpa using iso.map_adj_iff.mpr hw
    exact ⟨s(v, (iso w).1), SimpleGraph.Subgraph.mem_edgeSet.mpr hadj, by simp⟩
  have hpre : ∀ H ∈ M, ∃ p ∈ (Finset.range m).sigma S, liftLayerSubgraph X Q n p.1 ω p.2 = H := by
    intro H hH; have hM := (Finset.mem_filter.mp hH).2
    obtain ⟨i, hi, hisub, _⟩ := hM.2.2
    let f : Fin (min (X (ω.1 i).1) n) ↪ Fin n := layerEmb X n i ω
    have hv_range : H.verts ⊆ Set.range f := by
      intro v hv; obtain ⟨e, he, hve⟩ := hmap_verts H hM.1 v hv
      have he_layer := hisub he; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, layerGraph_def, SimpleGraph.map_adj] at he_layer
      obtain ⟨a', b', _, ha', hb'⟩ := he_layer
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨a', ha'⟩
      · exact ⟨b', hb'⟩
    let H' : (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph :=
      { verts := {a | f a ∈ H.verts}, Adj := fun a b ↦ H.Adj (f a) (f b),
        adj_sub := fun {a b} hab ↦ by
          have he : s(f a, f b) ∈ (layerGraph X Q n i ω).edgeSet := hisub hab
          rw [SimpleGraph.mem_edgeSet, layerGraph_def, SimpleGraph.map_adj] at he
          obtain ⟨a', b', hadj', ha', hb'⟩ := he; rwa [← f.injective ha', ← f.injective hb'],
        edge_vert := fun hab ↦ H.edge_vert hab, symm := ⟨fun _ _ hab ↦ H.adj_symm hab⟩ }
    have hiso : H'.coe ≃g H.coe :=
      { toFun := fun a ↦ ⟨f a.1, a.2⟩
        invFun := fun v ↦ ⟨(hv_range v.2).choose, by
          change f (hv_range v.2).choose ∈ H.verts; rw [(hv_range v.2).choose_spec]; exact v.2⟩
        left_inv := fun a ↦ Subtype.ext (f.injective (hv_range a.2).choose_spec)
        right_inv := fun v ↦ Subtype.ext (hv_range v.2).choose_spec
        map_rel_iff' := Iff.rfl }
    refine ⟨⟨i, H'⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hM.1.some.trans hiso.symm⟩⟩⟩, ?_⟩
    ext a b
    · simp only [liftLayerSubgraph, SimpleGraph.Subgraph.map_verts,
        SimpleGraph.Embedding.coe_toHom, SimpleGraph.Hom.coe_ofLE, id_eq, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a', ha', rfl⟩, rfl⟩; exact ha'
      · intro ha; obtain ⟨a', ha'⟩ := hv_range ha
        exact ⟨f a', ⟨a', by change f a' ∈ H.verts; rw [ha']; exact ha, rfl⟩, ha'⟩
    · simp only [liftLayerSubgraph, SimpleGraph.Subgraph.map_adj,
        SimpleGraph.Embedding.coe_toHom, SimpleGraph.Hom.coe_ofLE, id_eq,
        SimpleGraph.Embedding.map_apply, Relation.Map]
      constructor
      · rintro ⟨_, _, ⟨a', b', hab', rfl, rfl⟩, ha', hb'⟩; rw [← ha', ← hb']; exact hab'
      · intro hab
        obtain ⟨a', ha'⟩ := hv_range (H.edge_vert hab)
        obtain ⟨b', hb'⟩ := hv_range (H.edge_vert hab.symm)
        exact ⟨a, b, ⟨a', b', by change H.Adj (f a') (f b'); rw [ha', hb']; exact hab,
          by simpa [f] using ha', by simpa [f] using hb'⟩, rfl, rfl⟩
  let g : (⊤ : SimpleGraph (Fin n)).Subgraph →
      Σ i : ℕ, (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph :=
    fun H ↦ if h : H ∈ M then (hpre H h).choose else ⟨0, ⊥⟩
  refine Finset.card_le_card_of_injOn g (fun H hH ↦ by
    have hmem : H ∈ M := Finset.mem_coe.mp hH
    simp only [g, hmem, ↓reduceDIte]; exact (hpre H hmem).choose_spec.1) ?_
  intro H₁ h1' H₂ h2' heq
  have hm1 : H₁ ∈ M := Finset.mem_coe.mp h1'
  have hm2 : H₂ ∈ M := Finset.mem_coe.mp h2'
  simp only [g, hm1, hm2, ↓reduceDIte] at heq
  rw [← (hpre H₁ hm1).choose_spec.2, ← (hpre H₂ hm2).choose_spec.2]
  exact congrArg (fun p : Σ i : ℕ,
    (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph ↦
    liftLayerSubgraph X Q n p.1 ω p.2) heq

/-- Specialized version of `𝒩_{F, M} ≤ S̃_F` for `2`-vertex-connected graphs. -/
theorem monoCopyCount_le_sumTruncatedLayerCopyCount_of_isTwoConnected {W Ω₀ : Type*} [Finite W]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    monoCopyCount F X Q n m ω ≤ sumTruncatedLayerCopyCount F X Q n m ω := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact monoCopyCount_le_sumTruncatedLayerCopyCount
    (fun w ↦ Nat.lt_of_lt_of_le (by decide) (two_le_degree_of_isTwoConnected hF w))
    X Q n m ω

/-- Polychromatic upper bound on `S̃_F`:
`S̃_F ≤ 𝒩_{F, M} + 𝒩^*_{F, P}` whenever `2 ≤ e_F`. -/
theorem sumTruncatedLayerCopyCount_le_mono_add_coloredPoly {W Ω₀ : Type*}
    {F : SimpleGraph W} (h2 : 2 ≤ F.edgeSet.ncard) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval)
    (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    sumTruncatedLayerCopyCount F X Q n m ω ≤
      monoCopyCount F X Q n m ω + coloredPolyCopyCount F X Q n m ω := by
  classical
  rw [sumTruncatedLayerCopyCount_def, monoCopyCount, coloredPolyCopyCount]
  let S (i : ℕ) := Finset.univ.filter fun H' :
      (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph ↦
    Nonempty (F ≃g H'.coe)
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (F ≃g H.coe)
  let liftSub (p : Σ i : ℕ,
      (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph) :=
    liftLayerSubgraph X Q n p.1 ω p.2
  have hS_eq : ∑ i ∈ Finset.range m, truncatedLayerCopyCount F X Q n i ω =
      ∑ H ∈ T, #{p ∈ (Finset.range m).sigma S | liftSub p = H} := by
    have hlhs : ∑ i ∈ Finset.range m, truncatedLayerCopyCount F X Q n i ω =
        #((Finset.range m).sigma S) := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [truncatedLayerCopyCount_def, SimpleGraph.copyCount, S]; convert rfl
    have hfib := Finset.sum_card_fiberwise_eq_card_filter ((Finset.range m).sigma S) T liftSub
    rw [Finset.filter_true_of_mem fun ⟨i, H'⟩ hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, liftLayerSubgraph_iso X Q n i ω
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩] at hfib
    rw [hlhs, ← hfib]
  have hmono_eq : #{H : (⊤ : SimpleGraph (Fin n)).Subgraph |
      Nonempty (F ≃g H.coe) ∧ H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
      IsMonochromaticSubgraph X Q n m ω H} =
      ∑ H ∈ T, if H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet ∧
        IsMonochromaticSubgraph X Q n m ω H then 1 else 0 := by
    rw [← Finset.sum_filter]; simp [Finset.filter_filter, T]
  rw [hS_eq, hmono_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H hH ↦ ?_
  have h2H : 2 ≤ H.edgeSet.ncard := by
    rw [subgraph_edgeSet_ncard_eq H (Finset.mem_filter.mp hH).2]; exact h2
  let fib := ((Finset.range m).sigma S).filter fun p ↦ liftSub p = H
  let C : Finset ℕ := fib.image Sigma.fst
  have hfib_le_C : #fib ≤ #C := by
    have hinj : Set.InjOn Sigma.fst (fib : Set (Σ i : ℕ,
        (bernoulliGraphAt (min (X (ω.1 i).1) n) (Q (ω.1 i).1) (ω.1 i).2).Subgraph)) := by
      rintro ⟨i₁, H₁⟩ hp₁ ⟨i₂, H₂⟩ hp₂ hfst
      dsimp only at hfst; subst hfst; congr 1
      exact liftLayerSubgraph_inj X Q n i₁ ω
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    rw [← Finset.card_image_of_injOn hinj]
  have hC_sub : ∀ i ∈ C, i ∈ Finset.range m ∧ H.edgeSet ⊆ (layerGraph X Q n i ω).edgeSet := by
    intro i hi
    obtain ⟨⟨j, H'⟩, hp, hj⟩ := Finset.mem_image.mp hi; dsimp only at hj; subst hj
    have hp_mem := Finset.mem_filter.mp hp
    refine ⟨(Finset.mem_sigma.mp hp_mem.1).1, ?_⟩
    rw [← hp_mem.2]; exact liftLayerSubgraph_edgeSet_subset X Q n j ω H'
  have hH_sub_sup : C.Nonempty → H.edgeSet ⊆ (superpositionGraph X Q n m ω).edgeSet := by
    rintro ⟨i, hi⟩ e he; have ⟨him, hisub⟩ := hC_sub i hi
    induction e using Sym2.ind with | _ u v =>
    exact (superpositionGraph_adj X Q n m ω u v).mpr ⟨i, him, hisub he⟩
  by_cases hC0 : #C = 0
  · have hfib0 : #fib = 0 := Nat.eq_zero_of_le_zero (hC0 ▸ hfib_le_C)
    change #fib ≤ _; rw [hfib0]; exact Nat.zero_le _
  · by_cases hC1 : #C = 1
    · have hsub := hH_sub_sup (Finset.card_pos.mp (by omega))
      have hfib_le1 : #fib ≤ 1 := hC1 ▸ hfib_le_C
      change #fib ≤ _
      by_cases hmono : IsMonochromaticSubgraph X Q n m ω H
      · simp only [hsub, hmono, and_self, ↓reduceIte]; omega
      · have hpos := exists_polyColoring_of_not_mono hsub hmono h2H
        simp only [hsub, hmono, and_false, ↓reduceIte]; omega
    · obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < #C)
      let _ : Fintype H.edgeSet := Fintype.ofFinite _
      have hcard_gt : 1 < Fintype.card H.edgeSet := by
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hne_univ : (Finset.univ : Finset H.edgeSet) ≠ ∅ := fun he ↦ by
        rw [Finset.univ_eq_empty_iff] at he; rw [Fintype.card_eq_zero] at hcard_gt; omega
      obtain ⟨e₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hne_univ
      obtain ⟨e₁, he₁⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt e₀
      have hC_lt (i : ℕ) (hi : i ∈ C) : i < m := Finset.mem_range.mp (hC_sub i hi).1
      let col : C → (H.edgeSet → Fin m) := fun i e ↦
        if e = e₀ then if i.1 = i₁ then ⟨i₂, hC_lt i₂ hi₂⟩ else ⟨i₁, hC_lt i₁ hi₁⟩
        else ⟨i.1, hC_lt i.1 i.2⟩
      have hle_poly : #C ≤ polyColoringCount H X Q m ω := by
        rw [polyColoringCount]
        have hle : #(Finset.univ : Finset C) ≤ #(Finset.univ.filter fun c : H.edgeSet → Fin m ↦
            (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
              ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂) :=
          Finset.card_le_card_of_injOn (fun i : C ↦ col i)
            (fun i _ ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun e ↦ ?_, ⟨e₀, e₁, ?_⟩⟩
              · by_cases he : e = e₀
                · subst he; simp only [col, ↓reduceIte]; split_ifs
                  · exact (hC_sub i₂ hi₂).2 e.2
                  · exact (hC_sub i₁ hi₁).2 e.2
                · simp only [col, he, ↓reduceIte]; exact (hC_sub i.1 i.2).2 e.2
              · simp only [col, ↓reduceIte, he₁]; split_ifs with h
                · exact fun hv ↦ h12 (h.symm.trans (congrArg Fin.val hv).symm)
                · exact fun hv ↦ h (congrArg Fin.val hv).symm)
            (fun a _ b _ hab ↦ Subtype.ext (congrArg Fin.val (by
              have hfun := congrFun hab e₁
              simp only [col, he₁, ↓reduceIte] at hfun; exact hfun)))
        simpa using hle
      exact (hfib_le_C.trans hle_poly).trans (Nat.le_add_left _ _)

/-- Coupling error bound `\eqref{2021-04-09+13}`: `|S̃_F - 𝒩_F| ≤ 𝒩^*_{F, P}`. -/
theorem abs_sumTruncated_sub_superposition_le_coloredPoly {W Ω₀ : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] (h2 : 2 ≤ F.edgeSet.ncard)
    (hdeg : ∀ w : W, 0 < F.degree w) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (ω : SuperpositionSpace Ω₀ n) :
    |(sumTruncatedLayerCopyCount F X Q n m ω : ℝ) -
        (superpositionCopyCount F X Q n m ω : ℝ)| ≤
      (coloredPolyCopyCount F X Q n m ω : ℝ) := by
  have heq := superpositionCopyCount_eq_mono_add_poly F X Q n m ω
  have hm_le := monoCopyCount_le_sumTruncatedLayerCopyCount hdeg X Q n m ω
  have hp_le := polyCopyCount_le_coloredPolyCopyCount h2 X Q n m ω
  have hs_le := sumTruncatedLayerCopyCount_le_mono_add_coloredPoly h2 X Q n m ω
  have h1 : sumTruncatedLayerCopyCount F X Q n m ω ≤
      superpositionCopyCount F X Q n m ω + coloredPolyCopyCount F X Q n m ω := by omega
  have h2' : superpositionCopyCount F X Q n m ω ≤
      sumTruncatedLayerCopyCount F X Q n m ω + coloredPolyCopyCount F X Q n m ω := by omega
  have h1R : (sumTruncatedLayerCopyCount F X Q n m ω : ℝ) ≤
      (superpositionCopyCount F X Q n m ω : ℝ) +
        (coloredPolyCopyCount F X Q n m ω : ℝ) := by exact_mod_cast h1
  have h2R : (superpositionCopyCount F X Q n m ω : ℝ) ≤
      (sumTruncatedLayerCopyCount F X Q n m ω : ℝ) +
        (coloredPolyCopyCount F X Q n m ω : ℝ) := by exact_mod_cast h2'
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- Specialized coupling error bound `|S̃_F - 𝒩_F| ≤ 𝒩^*_{F, P}` for `2`-vertex-connected
graphs. -/
theorem abs_sumTruncated_sub_superposition_le_coloredPoly_of_isTwoConnected
    {W Ω₀ : Type*} [Finite W] {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (ω : SuperpositionSpace Ω₀ n) :
    |(sumTruncatedLayerCopyCount F X Q n m ω : ℝ) -
        (superpositionCopyCount F X Q n m ω : ℝ)| ≤
      (coloredPolyCopyCount F X Q n m ω : ℝ) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact abs_sumTruncated_sub_superposition_le_coloredPoly
    (le_trans (by decide) (three_le_ncard_edgeSet_of_isTwoConnected hF))
    (fun w ↦ Nat.lt_of_lt_of_le (by decide) (two_le_degree_of_isTwoConnected hF w))
    X Q n m ω

end Decomposition

/-! ### 2. Symmetry Identity and Exact Polychromatic Expectation Expansion -/

section PolychromaticExpectation

/-- Canonical copy `F₀` of `F` in `⊤ : SimpleGraph (Fin n)` when `v_F ≤ n`. -/
@[expose]
noncomputable def canonicalCopy {W : Type*} [Fintype W] (F : SimpleGraph W)
    (n : ℕ) (h : Fintype.card W ≤ n) : (⊤ : SimpleGraph (Fin n)).Subgraph :=
  let emb : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb h)
  (⟨⟨emb, fun {_ _} hne ↦ emb.injective.ne hne.ne⟩, emb.injective⟩ :
    SimpleGraph.Copy F (⊤ : SimpleGraph (Fin n))).toSubgraph

theorem canonicalCopy_iso {W : Type*} [Fintype W] (F : SimpleGraph W)
    (n : ℕ) (h : Fintype.card W ≤ n) :
    Nonempty (F ≃g (canonicalCopy F n h).coe) := by
  let emb : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb h)
  exact ⟨(⟨⟨emb, fun {_ _} hne ↦ emb.injective.ne hne.ne⟩, emb.injective⟩ :
    SimpleGraph.Copy F (⊤ : SimpleGraph (Fin n))).isoToSubgraph⟩

/-- Expected number `h_F` of polychromatic colorings of a fixed copy `F₀` of `F` in
`G^*_{[n, m]}` (equal to `0` when `n < v_F`). -/
@[expose]
noncomputable def expectedPolyColorings {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ)
    (P₀ : Measure Ω₀) : ℝ :=
  if h : Fintype.card W ≤ n then
    ∫ ω, (polyColoringCount (canonicalCopy F n h) X Q m ω : ℝ) ∂(superpositionMeasure P₀ n)
  else 0

theorem expectedPolyColorings_def {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (n m : ℕ) (P₀ : Measure Ω₀) :
    expectedPolyColorings F X Q n m P₀ =
      if h : Fintype.card W ≤ n then
        ∫ ω, (polyColoringCount (canonicalCopy F n h) X Q m ω : ℝ) ∂(superpositionMeasure P₀ n)
      else 0 :=
  rfl

theorem expectedPolyColorings_of_lt {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {n : ℕ} (m : ℕ)
    (P₀ : Measure Ω₀) (h : n < Fintype.card W) :
    expectedPolyColorings F X Q n m P₀ = 0 := by
  rw [expectedPolyColorings, dite_eq_right (Nat.not_le.mpr h)]

/-- Finite set of equivalence classes `Quotient s` for an equivalence relation `s` on a finite
type `E`. -/
@[expose]
noncomputable def quotientClasses {E : Type*} [Finite E] (s : Setoid E) :
    Finset (Quotient s) :=
  @Finset.univ (Quotient s) (Fintype.ofFinite (Quotient s))

theorem quotientClasses_def {E : Type*} [Finite E] (s : Setoid E) :
    quotientClasses s = @Finset.univ (Quotient s) (Fintype.ofFinite (Quotient s)) :=
  rfl

/-- Number of equivalence classes `r` of `s`. -/
@[expose]
noncomputable def quotientCard {E : Type*} (s : Setoid E) : ℕ :=
  Nat.card (Quotient s)

theorem quotientCard_def {E : Type*} (s : Setoid E) :
    quotientCard s = Nat.card (Quotient s) :=
  rfl

theorem quotientCard_eq_fintype_card {E : Type*} (s : Setoid E)
    [Fintype (Quotient s)] :
    quotientCard s = Fintype.card (Quotient s) :=
  Nat.card_eq_fintype_card

/-- Finite set of nontrivial edge-set equivalence relations (`r ≥ 2` classes) on `E`. -/
@[expose]
noncomputable def nontrivialEdgePartitions (E : Type*) [Finite E] : Finset (Setoid E) := by
  classical
  have instFin : Finite (Setoid E) :=
    Finite.of_injective (fun s : Setoid E ↦ s.r)
      (fun _ _ h ↦ Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b))
  let _ : Fintype (Setoid E) := @Fintype.ofFinite _ instFin
  exact Finset.univ.filter fun s : Setoid E ↦ 2 ≤ quotientCard s

theorem nontrivialEdgePartitions_def (E : Type*) [Finite E] :
    nontrivialEdgePartitions E = by
      classical
      have instFin : Finite (Setoid E) :=
        Finite.of_injective (fun s : Setoid E ↦ s.r)
          (fun _ _ h ↦ Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b))
      let _ : Fintype (Setoid E) := @Fintype.ofFinite _ instFin
      exact Finset.univ.filter fun s : Setoid E ↦ 2 ≤ quotientCard s :=
  rfl

theorem mem_nontrivialEdgePartitions_iff {E : Type*} [Finite E] (s : Setoid E) :
    s ∈ nontrivialEdgePartitions E ↔ 2 ≤ Nat.card (Quotient s) := by
  classical
  rw [nontrivialEdgePartitions, Finset.mem_filter]
  simp [Finset.mem_univ, quotientCard]

theorem mem_nontrivialEdgePartitions_iff_fintype {E : Type*} [Finite E] (s : Setoid E)
    [Fintype (Quotient s)] :
    s ∈ nontrivialEdgePartitions E ↔ 2 ≤ Fintype.card (Quotient s) := by
  rw [mem_nontrivialEdgePartitions_iff, Nat.card_eq_fintype_card]

/-- Number `b_q` of edges in equivalence class `q` of `s`. -/
@[expose]
noncomputable def classEdgeCount {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) : ℕ :=
  Nat.card {e : H.edgeSet // Quotient.mk s e = q}

theorem classEdgeCount_def {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    classEdgeCount s q = Nat.card {e : H.edgeSet // Quotient.mk s e = q} :=
  rfl

/-- Number `v_q` of vertices in `Fin n` incident to edges in equivalence class `q` of `s`. -/
@[expose]
noncomputable def classVertCount {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) : ℕ :=
  Nat.card {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}

theorem classVertCount_def {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    classVertCount s q = Nat.card {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1} :=
  rfl

private noncomputable def edgeClassFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (Fin n) ↦ ∃ he : e ∈ H.edgeSet, Quotient.mk s ⟨e, he⟩ = q

private lemma card_edgeClassFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    #(edgeClassFinset s q) = classEdgeCount s q := by
  classical
  rw [classEdgeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hne : Nonempty H.edgeSet
  · refine Finset.card_nbij'
      (fun e : Sym2 (Fin n) ↦ if h : e ∈ H.edgeSet then (⟨e, h⟩ : H.edgeSet)
        else Classical.arbitrary H.edgeSet)
      (fun e : H.edgeSet ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨he', hq⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      simp only [dite_eq_left he', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he⟩)
    · intro e he
      obtain ⟨he', _⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      dsimp only; rw [dite_eq_left he']
    · intro e _; simp
  · have hempty : H.edgeSet = ∅ := Set.isEmpty_coe_sort.mp (not_nonempty_iff.mp hne)
    have h1 : edgeClassFinset s q = ∅ := by ext e; simp [edgeClassFinset, hempty]
    have h2 : Finset.univ.filter (fun e : H.edgeSet ↦ Quotient.mk s e = q) = ∅ := by
      ext e; exact False.elim (hne ⟨e⟩)
    rw [h1, h2, Finset.card_empty, Finset.card_empty]

private lemma card_vertClassFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    #(Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ edgeClassFinset s q, v ∈ e) =
      classVertCount s q := by
  classical
  rw [classVertCount, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeClassFinset]
  exact ⟨fun ⟨e, ⟨he, hq⟩, hv⟩ ↦ ⟨⟨e, he⟩, hq, hv⟩, fun ⟨e, hq, hv⟩ ↦ ⟨e.1, ⟨e.2, hq⟩, hv⟩⟩

private lemma exists_perm_extending {n : ℕ} (S : Finset (Fin n)) (g : S ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ a : S, τ a.1 = g a := by
  classical
  let T : Finset (Fin n) := Finset.univ.map g
  have hcard : Fintype.card {a : Fin n // a ∉ S} = Fintype.card {b : Fin n // b ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_coe]
  let ψ := Fintype.equivOfCardEq hcard
  let toF : Fin n → Fin n := fun a ↦ if ha : a ∈ S then g ⟨a, ha⟩ else (ψ ⟨a, ha⟩).1
  have hinj : Function.Injective toF := fun a₁ a₂ h ↦ by
    by_cases h1 : a₁ ∈ S <;> by_cases h2 : a₂ ∈ S
    · simp only [toF, h1, h2, ↓reduceDIte] at h; exact congrArg Subtype.val (g.injective h)
    · simp only [toF, h1, h2, ↓reduceDIte] at h
      exact absurd (h ▸ Finset.mem_map_of_mem g (Finset.mem_univ _)) (ψ ⟨a₂, h2⟩).2
    · simp only [toF, h1, h2, ↓reduceDIte] at h
      exact absurd (h.symm ▸ Finset.mem_map_of_mem g (Finset.mem_univ _)) (ψ ⟨a₁, h1⟩).2
    · simp only [toF, h1, h2, ↓reduceDIte] at h
      exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
  refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩),
    fun a ↦ ?_⟩
  change toF a.1 = g a; simp [toF, a.2]

private lemma uniformOn_perm_subset_range_emb {n x : ℕ} (hx : x ≤ n) (S : Finset (Fin n)) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real
        {π : Equiv.Perm (Fin n) | (S : Set (Fin n)) ⊆
          Set.range ((Fin.castLEEmb hx).trans π.toEmbedding)} =
      (x.descFactorial #S : ℝ) / (n.descFactorial #S : ℝ) := by
  classical
  let res : Equiv.Perm (Fin n) → (S ↪ Fin n) := fun τ' ↦
    ⟨fun a ↦ τ' a.1, fun _ _ h ↦ Subtype.ext (τ'.injective h)⟩
  let c : ℕ := #{τ' : Equiv.Perm (Fin n) | ∀ a : S, τ' a.1 = a.1}
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨1, by simp⟩
  have hfib (g : S ↪ Fin n) : #{τ' : Equiv.Perm (Fin n) | res τ' = g} = c := by
    obtain ⟨τ, hτ⟩ := exists_perm_extending S g
    refine Finset.card_nbij' (fun τ' ↦ τ⁻¹ * τ') (fun τ' ↦ τ * τ') ?_ ?_ (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp)
    · intro τ' hτ'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
      intro a
      have hτ'a : τ' a.1 = g a := congrArg (fun φ : S ↪ Fin n ↦ φ a) hτ'
      rw [Equiv.Perm.mul_apply, hτ'a, ← hτ a]; simp
    · intro τ' hτ'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
      ext a; simp [res, Equiv.Perm.mul_apply, hτ' a, hτ a]
  have htot : Fintype.card (Equiv.Perm (Fin n)) = n.descFactorial #S * c := by
    have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Equiv.Perm (Fin n))) (Finset.univ : Finset (S ↪ Fin n)) res
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hfib_sum
    rw [← hfib_sum]
    have hsum : ∑ g : S ↪ Fin n, #{τ' ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) | res τ' = g} =
        ∑ _g : S ↪ Fin n, c :=
      Finset.sum_congr rfl fun g _ ↦ by simpa using hfib g
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe, smul_eq_mul, mul_comm]
  have hgood_eq : #{π : Equiv.Perm (Fin n) | (S : Set (Fin n)) ⊆
      Set.range ((Fin.castLEEmb hx).trans π.toEmbedding)} = x.descFactorial #S * c := by
    let B := Finset.univ.filter fun τ' : Equiv.Perm (Fin n) ↦ ∀ a ∈ S, (τ' a).val < x
    have hAB : #{π : Equiv.Perm (Fin n) | (S : Set (Fin n)) ⊆
        Set.range ((Fin.castLEEmb hx).trans π.toEmbedding)} = #B :=
      Finset.card_nbij' (fun π ↦ π.symm) (fun τ' ↦ τ'.symm)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ by
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hπ).2 ha
          have : π.symm a = Fin.castLEEmb hx j := hj ▸ π.symm_apply_apply _
          simp [this, j.isLt]⟩)
        (fun τ' hτ' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦
          ⟨⟨(τ' a).val, (Finset.mem_filter.mp hτ').2 a ha⟩, by simp⟩⟩)
        (fun _ _ ↦ Equiv.symm_symm _) (fun _ _ ↦ Equiv.symm_symm _)
    let G := Finset.univ.filter fun g : S ↪ Fin n ↦ ∀ a : S, (g a).val < x
    have hG_card : #G = x.descFactorial #S := by
      have hcard_emb : Fintype.card (S ↪ Fin x) = x.descFactorial #S := by
        simp [Fintype.card_embedding_eq]
      rw [← hcard_emb, ← Finset.card_univ]
      by_cases hne : Nonempty (S ↪ Fin x)
      · refine Finset.card_nbij' (fun g : S ↪ Fin n ↦ if hg : g ∈ G then
          (⟨fun a ↦ ⟨(g a).val, (Finset.mem_filter.mp hg).2 a⟩,
            fun _ _ h ↦ g.injective (Fin.ext (congrArg (Fin.val : Fin x → ℕ) h))⟩ : S ↪ Fin x)
          else Classical.arbitrary (S ↪ Fin x))
          (fun f : S ↪ Fin x ↦ f.trans (Fin.castLEEmb hx)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ (f a).isLt⟩
        · intro g hg; dsimp only; split_ifs with hg'
          · ext a; rfl
          · exact absurd hg hg'
        · intro f _
          have _hf : f.trans (Fin.castLEEmb hx) ∈ G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ (f a).isLt⟩
          dsimp only; split_ifs; ext a; rfl
      · have hG_empty : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ hne
          ⟨⟨fun a ↦ ⟨(g a).val, (Finset.mem_filter.mp hg).2 a⟩,
            fun _ _ h ↦ g.injective (Fin.ext (congrArg (Fin.val : Fin x → ℕ) h))⟩⟩
        have hU_empty : (Finset.univ : Finset (S ↪ Fin x)) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun f _ ↦ hne ⟨f⟩
        rw [hG_empty, hU_empty]; rfl
    have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter B G res
    rw [Finset.filter_true_of_mem fun τ' hτ' ↦ by
      have hB : ∀ a ∈ S, (τ' a).val < x := (Finset.mem_filter.mp hτ').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ hB a.1 a.2⟩] at hfib_sum
    have hterm : ∀ g ∈ G, #{τ' ∈ B | res τ' = g} = c := by
      intro g hg
      have hsub : Finset.filter (fun τ' ↦ res τ' = g) B =
          Finset.univ.filter (fun τ' ↦ res τ' = g) := by
        ext τ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun a ha ↦ by
          have := congrArg (fun φ : S ↪ Fin n ↦ φ ⟨a, ha⟩) h
          exact this ▸ (Finset.mem_filter.mp hg).2 ⟨a, ha⟩, h⟩⟩
      rw [hsub, hfib g]
    rw [hAB, ← hfib_sum, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hG_card]
  rw [measureReal_def, uniformOn_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_natCast,
    show (Set.toFinite _).toFinset = Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
      (S : Set (Fin n)) ⊆ Set.range ((Fin.castLEEmb hx).trans π.toEmbedding)) by
      ext; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]]
  have hcast : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      (S : Set (Fin n)) ⊆ Set.range ((Fin.castLEEmb hx).trans π.toEmbedding)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (x.descFactorial #S : ℝ) / (n.descFactorial #S : ℝ) := by
    rw [hgood_eq, htot]; push_cast
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    field_simp [hc0]
  simpa using hcast

private lemma measurableSet_layerGraphOfPair_edgeSet_subset {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    MeasurableSet {p : LayerSample Ω₀ × Equiv.Perm (Fin n) |
      ∀ e ∈ E, e ∈ (layerGraphOfPair X Q n p).edgeSet} := by
  have heq : {p : LayerSample Ω₀ × Equiv.Perm (Fin n) |
      ∀ e ∈ E, e ∈ (layerGraphOfPair X Q n p).edgeSet} =
      ⋂ e ∈ E, {p | e ∈ (layerGraphOfPair X Q n p).edgeSet} := by ext p; simp
  rw [heq]; refine Finset.measurableSet_biInter E fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [show {p : LayerSample Ω₀ × Equiv.Perm (Fin n) |
      s(u, v) ∈ (layerGraphOfPair X Q n p).edgeSet} =
      (fun p ↦ (layerGraphOfPair X Q n p).Adj u v) ⁻¹' {True} by ext p; simp]
  exact (SimpleGraph.measurable_iff_adj.mp (measurable_layerGraphOfPair hXQ n) u v)
    (measurableSet_singleton True)

private lemma layerGraphOfPair_edgeSet_iff {Ω₀ : Type*}
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (ω₀ : Ω₀) (u : Sym2 ℕ → ℝ) (π : Equiv.Perm (Fin n)) :
    (∀ e ∈ E, e ∈ (layerGraphOfPair X Q n ((ω₀, u), π)).edgeSet) ↔
      ((Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ E, v ∈ e : Finset (Fin n)) : Set (Fin n)) ⊆
          Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding) ∧
        ∀ e ∈ E, u (e.map fun v ↦ (π.symm v).val) < (Q ω₀ : ℝ) := by
  constructor
  · intro h; refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨e, he, hve⟩ := hv; have hadj := h e he
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, layerGraphOfPair_def, SimpleGraph.map_adj] at hadj
      obtain ⟨a', b', _, ha', hb'⟩ := hadj
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨a', ha'⟩
      · exact ⟨b', hb'⟩
    · have hadj := h e he; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, layerGraphOfPair_def, SimpleGraph.map_adj] at hadj
      obtain ⟨a', b', hadj', ha', hb'⟩ := hadj
      have ha_eq : π.symm a = Fin.castLEEmb (Nat.min_le_right (X ω₀) n) a' :=
        ha' ▸ π.symm_apply_apply _
      have hb_eq : π.symm b = Fin.castLEEmb (Nat.min_le_right (X ω₀) n) b' :=
        hb' ▸ π.symm_apply_apply _
      simpa [ha_eq, hb_eq] using ((bernoulliGraphAt_adj _ _ _ _ _).mp hadj').2
  · rintro ⟨hsub, hlt⟩ e he; have hnd := hE e he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    obtain ⟨a', ha'⟩ := hsub (by simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact ⟨s(a, b), he, Sym2.mem_mk_left a b⟩)
    obtain ⟨b', hb'⟩ := hsub (by simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact ⟨s(a, b), he, Sym2.mem_mk_right a b⟩)
    have ha'' : (π.symm a).val < min (X ω₀) n := by
      have : π.symm a = Fin.castLEEmb (Nat.min_le_right (X ω₀) n) a' :=
        ha' ▸ π.symm_apply_apply _
      simp [this, a'.isLt]
    have hb'' : (π.symm b).val < min (X ω₀) n := by
      have : π.symm b = Fin.castLEEmb (Nat.min_le_right (X ω₀) n) b' :=
        hb' ▸ π.symm_apply_apply _
      simp [this, b'.isLt]
    rw [SimpleGraph.mem_edgeSet, layerGraphOfPair_def, SimpleGraph.map_adj]
    refine ⟨⟨(π.symm a).val, ha''⟩, ⟨(π.symm b).val, hb''⟩, ?_, by simp, by simp⟩
    exact (bernoulliGraphAt_adj _ _ _ _ _).mpr
      ⟨fun heq ↦ hab (π.symm.injective
        (Fin.ext (congrArg (Fin.val : Fin (min (X ω₀) n) → ℕ) heq))), hlt s(a, b) he⟩

private lemma layerPair_edgeSet_prob {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ((layerMeasure P₀).prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).real
        {p | ∀ e ∈ E, e ∈ (layerGraphOfPair X Q n p).edgeSet} =
      (n.descFactorial #(Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ E, v ∈ e) : ℝ)⁻¹ *
        ∫ ω₀, ((min (X ω₀) n).descFactorial
          #(Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ E, v ∈ e) : ℝ) *
          (Q ω₀ : ℝ) ^ #E ∂P₀ := by
  classical
  let V_E : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ E, v ∈ e
  let μ_u : Measure (Sym2 ℕ → ℝ) := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue
  let μ_π : Measure (Equiv.Perm (Fin n)) := uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))
  let A := {p : LayerSample Ω₀ × Equiv.Perm (Fin n) |
    ∀ e ∈ E, e ∈ (layerGraphOfPair X Q n p).edgeSet}
  have hmA : MeasurableSet A := measurableSet_layerGraphOfPair_edgeSet_subset hXQ E
  have hintA : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) ((P₀.prod μ_u).prod μ_π) :=
    Integrable.of_bound (measurable_const.indicator hmA).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          Set.indicator_apply]
        split_ifs <;> simp)
  rw [show ((layerMeasure P₀).prod μ_π).real A =
      ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂((P₀.prod μ_u).prod μ_π) by
    rw [layerMeasure_def, integral_indicator hmA, setIntegral_const, smul_eq_mul, mul_one],
    integral_prod_symm _ hintA]
  have hint_s (π : Equiv.Perm (Fin n)) :
      Integrable (fun s : LayerSample Ω₀ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (s, π)) (P₀.prod μ_u) :=
    Integrable.of_bound ((measurable_const.indicator hmA).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        Set.indicator_apply]
      split_ifs <;> simp)
  have hinner (π : Equiv.Perm (Fin n)) :
      ∫ s, A.indicator (fun _ ↦ (1 : ℝ)) (s, π) ∂(P₀.prod μ_u) =
        ∫ ω₀, (if (V_E : Set (Fin n)) ⊆
            Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)
          then (Q ω₀ : ℝ) ^ #E else 0) ∂P₀ := by
    rw [integral_prod _ (hint_s π)]; congr 1 with ω₀
    let S : Finset (Sym2 ℕ) := E.image (Sym2.map fun v ↦ (π.symm v).val)
    have hcardS : #S = #E := Finset.card_image_of_injective _
      (Sym2.map.injective (Fin.val_injective.comp π.symm.injective))
    by_cases hsub : (V_E : Set (Fin n)) ⊆
        Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)
    · rw [ite_eq_left hsub]
      have hset : {u : Sym2 ℕ → ℝ | ((ω₀, u), π) ∈ A} =
          Set.pi (S : Set (Sym2 ℕ)) (fun _ ↦ Set.Iio (Q ω₀ : ℝ)) := by
        ext u
        simp only [Set.mem_ofPred_eq, A, layerGraphOfPair_edgeSet_iff E hE ω₀ u π,
          Set.mem_pi, Finset.mem_coe, Finset.mem_image, S]
        exact ⟨fun h _ ⟨e, he, heq⟩ ↦ heq ▸ h.2 e he,
          fun h ↦ ⟨hsub, fun e he ↦ h _ ⟨e, he, rfl⟩⟩⟩
      rw [show (fun u ↦ A.indicator (fun _ ↦ (1 : ℝ)) ((ω₀, u), π)) =
        {u | ((ω₀, u), π) ∈ A}.indicator (fun _ ↦ (1 : ℝ)) from rfl, hset,
        integral_indicator (MeasurableSet.pi (Finset.countable_toSet _)
          fun _ _ ↦ measurableSet_Iio),
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iio), Finset.prod_const,
        unitLebesgue_Iio, hcardS, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Q ω₀).2.1]
    · rw [ite_eq_right hsub]
      have hempty : ∀ u, A.indicator (fun _ ↦ (1 : ℝ)) ((ω₀, u), π) = 0 := fun u ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, A,
          layerGraphOfPair_edgeSet_iff E hE ω₀ u π]
        split_ifs with h
        · exact absurd h.1 hsub
        · rfl
      simp [hempty]
  simp_rw [hinner]
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  have hint_π (π : Equiv.Perm (Fin n)) : Integrable (fun ω₀ ↦
      if (V_E : Set (Fin n)) ⊆
          Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)
      then (Q ω₀ : ℝ) ^ #E else 0) P₀ := by
    have hm_set : MeasurableSet {ω₀ : Ω₀ | (V_E : Set (Fin n)) ⊆
        Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)} := by
      rw [show {ω₀ : Ω₀ | (V_E : Set (Fin n)) ⊆
          Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)} =
          ⋂ v ∈ V_E, {ω₀ | (π.symm v).val < min (X ω₀) n} by
        ext ω₀; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.subset_def, Set.mem_iInter,
          Set.mem_range, Function.Embedding.trans_apply, Fin.castLEEmb_apply, Equiv.coe_toEmbedding]
        refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ⟨⟨(π.symm v).val, h v hv⟩, by simp⟩⟩
        obtain ⟨j, hj⟩ := h v hv
        have : π.symm v = Fin.castLEEmb (Nat.min_le_right (X ω₀) n) j :=
          hj ▸ π.symm_apply_apply _
        simp [this, j.isLt]]
      exact Finset.measurableSet_biInter V_E fun _ _ ↦
        measurableSet_lt measurable_const (hX.min measurable_const)
    refine Integrable.of_bound
      (Measurable.ite hm_set (hQ.subtype_coe.pow_const #E)
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω₀ ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (pow_nonneg (Q ω₀).2.1 _)]
          exact pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2
        · simp)
  have hsum_π : ∀ g : Equiv.Perm (Fin n) → ℝ,
      ∫ π, g π ∂μ_π = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin n), g π :=
    fun g ↦ by
      rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [smul_eq_mul, measureReal_def, uniformOn_univ, Measure.count_singleton,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  rw [hsum_π, ← integral_finsetSum _ (fun π _ ↦ hint_π π), ← integral_const_mul]
  have hsum_ω₀ (ω₀ : Ω₀) :
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin n),
          (if (V_E : Set (Fin n)) ⊆
              Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)
          then (Q ω₀ : ℝ) ^ #E else 0) =
        (n.descFactorial #V_E : ℝ)⁻¹ *
          (((min (X ω₀) n).descFactorial #V_E : ℝ) * (Q ω₀ : ℝ) ^ #E) := by
    have hprob := uniformOn_perm_subset_range_emb (Nat.min_le_right (X ω₀) n) V_E
    rw [measureReal_def, uniformOn_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
      Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_natCast,
      show (Set.toFinite _).toFinset = Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        (V_E : Set (Fin n)) ⊆
          Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)) by
        ext; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]] at hprob
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, ← div_eq_inv_mul]
    change ((#{π : Equiv.Perm (Fin n) | (V_E : Set (Fin n)) ⊆
        Set.range ((Fin.castLEEmb (Nat.min_le_right (X ω₀) n)).trans π.toEmbedding)} : ℕ) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Q ω₀ : ℝ) ^ #E = _
    rw [hprob]; ring
  simp_rw [hsum_ω₀, integral_const_mul]; rfl

private lemma measurableSet_layerGraph_edgeClass {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (i : ℕ) :
    MeasurableSet {ω : SuperpositionSpace Ω₀ n |
      ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraph X Q n i ω).edgeSet} :=
  (measurableSet_layerGraphOfPair_edgeSet_subset hXQ (edgeClassFinset s q)).preimage
    ((measurable_pi_apply i |>.comp measurable_fst).prodMk
      (measurable_pi_apply i |>.comp measurable_snd))

private lemma heq_embedding_of_setoid_eq {α : Type*} {m : ℕ} {s₁ s₂ : Setoid α}
    (hs : s₁ = s₂) (f : Quotient s₁ ↪ Fin m) (g : Quotient s₂ ↪ Fin m)
    (hfg : ∀ a, f (Quotient.mk s₁ a) = g (Quotient.mk s₂ a)) : HEq f g := by
  subst hs; simp only [heq_eq_eq]; refine DFunLike.ext f g fun q ↦ ?_
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q; exact hfg a

private lemma integral_polyColoringCount_eq_sum_subgraph {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (m : ℕ) :
    ∫ ω, (polyColoringCount H X Q m ω : ℝ) ∂(superpositionMeasure P₀ n) =
      ∑ s ∈ nontrivialEdgePartitions H.edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : ∀ s : Setoid H.edgeSet, Fintype (Quotient s) := fun s ↦ Fintype.ofFinite _
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (polyColoringCount H X Q m ω : ℝ)) =
      fun ω ↦ ∑ s ∈ nontrivialEdgePartitions H.edgeSet, ∑ ι : Quotient s ↪ Fin m,
        ∏ q ∈ quotientClasses s, ({ω : SuperpositionSpace Ω₀ n |
          ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator
          (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; rw [polyColoringCount]
    let C := Finset.univ.filter fun c : H.edgeSet → Fin m ↦
      (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
      ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂
    let P := (nontrivialEdgePartitions H.edgeSet).sigma fun s ↦
      (Finset.univ : Finset (Quotient s ↪ Fin m))
    have hcard : #C = #{p ∈ P | ∀ q : Quotient p.1, ∀ e ∈ edgeClassFinset p.1 q,
        e ∈ (layerGraph X Q n (p.2 q).val ω).edgeSet} := by
      refine Finset.card_nbij'
        (fun c ↦ ⟨Setoid.ker c, ⟨Quotient.lift c (fun _ _ h ↦ h),
          fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hab ↦ Quotient.sound hab) h⟩⟩)
        (fun p e ↦ p.2 (Quotient.mk p.1 e)) ?_ ?_ (fun _ _ ↦ by ext; rfl) (fun ⟨s, ι⟩ _ ↦ by
          have hs : Setoid.ker (fun e ↦ ι (Quotient.mk s e)) = s := by
            ext a b; simp [Setoid.ker_def, ι.injective.eq_iff, Quotient.eq]
          exact Sigma.ext hs (heq_embedding_of_setoid_eq hs _ _ fun _ ↦ rfl))
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, C] at hc
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
          and_true, P, mem_nontrivialEdgePartitions_iff]
        obtain ⟨e₁, e₂, hne⟩ := hc.2
        refine ⟨(Fintype.one_lt_card_iff.mpr ⟨_, _, fun hq ↦ hne (Quotient.exact hq)⟩).trans_eq
          Nat.card_eq_fintype_card.symm, fun q e he ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeClassFinset] at he
        rw [← he.2]; exact hc.1 ⟨e, he.1⟩
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
          and_true, P, mem_nontrivialEdgePartitions_iff] at hp
        have hgt : 1 < Fintype.card (Quotient p.1) := by rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨q₁, q₂, hq⟩ := Fintype.one_lt_card_iff.mp hgt
        obtain ⟨e₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨e₂, rfl⟩ := Quotient.exists_rep q₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦
          hp.2 (Quotient.mk p.1 e) e.1 (by simp [edgeClassFinset]),
          e₁, e₂, fun heq ↦ hq (p.2.injective heq)⟩
    rw [hcard, Finset.card_filter, Finset.sum_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun ι _ ↦ ?_
    have hprod : (∏ q ∈ quotientClasses s, ({ω : SuperpositionSpace Ω₀ n |
        ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator
          (fun _ ↦ (1 : ℝ)) ω)) =
        if ∀ q : Quotient s, ∀ e ∈ edgeClassFinset s q,
            e ∈ (layerGraph X Q n (ι q).val ω).edgeSet then 1 else 0 := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.prod_boole, quotientClasses]
      by_cases h1 : ∀ q : Quotient s, ∀ e ∈ edgeClassFinset s q,
          e ∈ (layerGraph X Q n (ι q).val ω).edgeSet
      · simp only [Finset.mem_univ, forall_true_left]
      · have h1' : ¬ ∀ q ∈ (Finset.univ : Finset (Quotient s)), ∀ e ∈ edgeClassFinset s q,
            e ∈ (layerGraph X Q n (ι q).val ω).edgeSet := fun h ↦ h1 fun q ↦ h q (Finset.mem_univ _)
        simp only [h1, h1', ↓reduceIte]
    dsimp only; rw [hprod]; split_ifs <;> simp
  rw [hfn, integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hint_ι (ι : Quotient s ↪ Fin m) : Integrable (fun ω : SuperpositionSpace Ω₀ n ↦
        ∏ q ∈ quotientClasses s, {ω | ∀ e ∈ edgeClassFinset s q,
          e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator (fun _ ↦ (1 : ℝ)) ω)
        (superpositionMeasure P₀ n) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (Finset.measurable_prod _ fun q _ ↦
        measurable_const.indicator (measurableSet_layerGraph_edgeClass hXQ s q (ι q).val))) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp)
    rw [integral_finsetSum _ fun ι _ ↦ hint_ι ι]
    have hterm (ι : Quotient s ↪ Fin m) :
        ∫ ω, (∏ q ∈ quotientClasses s, {ω : SuperpositionSpace Ω₀ n |
          ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator
            (fun _ ↦ (1 : ℝ)) ω) ∂(superpositionMeasure P₀ n) =
          ∏ q ∈ quotientClasses s, (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
            ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
              (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
      let f : Quotient s → SuperpositionSpace Ω₀ n → ℝ := fun q ω ↦
        {ω : SuperpositionSpace Ω₀ n | ∀ e ∈ edgeClassFinset s q,
          e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator (fun _ ↦ (1 : ℝ)) ω
      have hind : iIndepFun f (superpositionMeasure P₀ n) :=
        ((iIndepFun_layerPair P₀ n).precomp (Fin.val_injective.comp ι.injective)).comp
          (fun q p ↦ {p : LayerSample Ω₀ × Equiv.Perm (Fin n) | ∀ e ∈ edgeClassFinset s q,
            e ∈ (layerGraphOfPair X Q n p).edgeSet}.indicator (fun _ ↦ (1 : ℝ)) p)
          fun q ↦ measurable_const.indicator
            (measurableSet_layerGraphOfPair_edgeSet_subset hXQ (edgeClassFinset s q))
      have hm_f (q : Quotient s) : AEStronglyMeasurable (f q) (superpositionMeasure P₀ n) :=
        (measurable_const.indicator
          (measurableSet_layerGraph_edgeClass hXQ s q (ι q).val)).aestronglyMeasurable
      have hprod_eq : (fun ω ↦ ∏ q ∈ quotientClasses s, f q ω) =
          fun ω ↦ ∏ q : Quotient s, f q ω := by ext ω; simp [quotientClasses]
      have hprod_rhs : (∏ q : Quotient s, ∫ ω, f q ω ∂(superpositionMeasure P₀ n)) =
          ∏ q ∈ quotientClasses s, ∫ ω, f q ω ∂(superpositionMeasure P₀ n) := by
        simp [quotientClasses]
      rw [hprod_eq, hind.integral_fun_prod_eq_prod_integral hm_f, hprod_rhs]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hmq := measurableSet_layerGraphOfPair_edgeSet_subset hXQ (edgeClassFinset s q)
      let g : LayerSample Ω₀ × Equiv.Perm (Fin n) → ℝ :=
        {p | ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraphOfPair X Q n p).edgeSet}.indicator
          (fun _ ↦ (1 : ℝ))
      have hf_eq : ∫ ω, f q ω ∂(superpositionMeasure P₀ n) =
          ((layerMeasure P₀).prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).real
            {p | ∀ e ∈ edgeClassFinset s q, e ∈ (layerGraphOfPair X Q n p).edgeSet} := by
        have hcomp : (fun ω : SuperpositionSpace Ω₀ n ↦ f q ω) =
            fun ω ↦ g (ω.1 (ι q).val, ω.2 (ι q).val) := rfl
        rw [hcomp, ← integral_map
          (measurePreserving_layerPair P₀ n (ι q).val).measurable.aemeasurable
          (by rw [(measurePreserving_layerPair P₀ n (ι q).val).map_eq]
              exact (measurable_const.indicator hmq).aestronglyMeasurable),
          (measurePreserving_layerPair P₀ n (ι q).val).map_eq,
          integral_indicator hmq, setIntegral_const, smul_eq_mul, mul_one]
      have hE : ∀ e ∈ edgeClassFinset s q, ¬ e.IsDiag := fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeClassFinset] at he
        have := H.edgeSet_subset he.1
        induction e using Sym2.ind with | _ a b => exact Sym2.mk_isDiag_iff.not.mpr this
      rw [hf_eq, layerPair_edgeSet_prob P₀ hXQ (edgeClassFinset s q) hE,
        card_vertClassFinset, card_edgeClassFinset]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul, quotientCard_eq_fintype_card]
  · intro s _
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (Finset.measurable_sum _ fun ι _ ↦
      Finset.measurable_prod _ fun q _ ↦ measurable_const.indicator
        (measurableSet_layerGraph_edgeClass hXQ s q (ι q).val)))
      (Fintype.card (Quotient s ↪ Fin m) : ℝ) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ ι : Quotient s ↪ Fin m, ∏ q ∈ quotientClasses s,
        {ω : SuperpositionSpace Ω₀ n | ∀ e ∈ edgeClassFinset s q,
          e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator (fun _ ↦ (1 : ℝ)) ω :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ∑ ι : Quotient s ↪ Fin m, ∏ q ∈ quotientClasses s,
          {ω : SuperpositionSpace Ω₀ n | ∀ e ∈ edgeClassFinset s q,
            e ∈ (layerGraph X Q n (ι q).val ω).edgeSet}.indicator (fun _ ↦ (1 : ℝ)) ω
        ≤ ∑ _ι : Quotient s ↪ Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
          Finset.prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp
      _ = Fintype.card (Quotient s ↪ Fin m) := by simp

private noncomputable def subgraphEdgeSetEquiv {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : H.coe.edgeSet ≃ H.edgeSet :=
  (Equiv.Set.image (Sym2.map (Subtype.val : H.verts → Fin n)) H.coe.edgeSet
    (Sym2.map.injective Subtype.val_injective)).trans
    (Set.equivOfEq H.image_coe_edgeSet_coe)

private lemma mem_subgraphEdgeSetEquiv_iff {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (v : H.verts) (y : H.coe.edgeSet) :
    v.1 ∈ (subgraphEdgeSetEquiv H y).1 ↔ v ∈ y.1 := by
  have heq : (subgraphEdgeSetEquiv H y).1 = Sym2.map Subtype.val y.1 := rfl
  rw [heq]
  simp only [Sym2.mem_map, Subtype.coe_inj, exists_eq_right]

private noncomputable def isoEdgeSetEquiv {n : ℕ}
    {H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (e : H₁.coe ≃g H₂.coe) :
    H₁.edgeSet ≃ H₂.edgeSet :=
  let eCoe : H₁.coe.edgeSet ≃ H₂.coe.edgeSet :=
    { toFun := fun y ↦ ⟨Sym2.map e y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact e.map_adj_iff.mpr hy⟩
      invFun := fun y ↦ ⟨Sym2.map e.symm y.1, by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.ind with | _ a b => exact e.symm.map_adj_iff.mpr hy⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by induction y using Sym2.ind; simp) }
  (subgraphEdgeSetEquiv H₁).symm.trans (eCoe.trans (subgraphEdgeSetEquiv H₂))

private lemma mem_isoEdgeSetEquiv_iff {n : ℕ}
    {H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (e : H₁.coe ≃g H₂.coe)
    (v : H₁.verts) (x : H₁.edgeSet) :
    (e v).1 ∈ (isoEdgeSetEquiv e x).1 ↔ v.1 ∈ x.1 := by
  let y := (subgraphEdgeSetEquiv H₁).symm x
  have hx : subgraphEdgeSetEquiv H₁ y = x := (subgraphEdgeSetEquiv H₁).apply_symm_apply x
  have h1 : (e v).1 ∈ (isoEdgeSetEquiv e x).1 ↔ e v ∈ Sym2.map e y.1 :=
    mem_subgraphEdgeSetEquiv_iff H₂ (e v) _
  have h2 : e v ∈ Sym2.map e y.1 ↔ v ∈ y.1 := by simp
  exact h1.trans (h2.trans (hx ▸ (mem_subgraphEdgeSetEquiv_iff H₁ v y).symm))

private lemma iso_poly_sum_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} {n m : ℕ}
    {H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (e : H₁.coe ≃g H₂.coe) :
    (∑ s ∈ nontrivialEdgePartitions H₁.edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀) =
      ∑ s ∈ nontrivialEdgePartitions H₂.edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
  classical
  let eEdge := isoEdgeSetEquiv e
  let mapS : Setoid H₁.edgeSet ≃ Setoid H₂.edgeSet :=
    { toFun := fun s ↦ Setoid.comap eEdge.symm s
      invFun := fun s ↦ Setoid.comap eEdge s
      left_inv := fun s ↦ Setoid.ext fun a b ↦ by
        change s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)) ↔ s.r a b; simp
      right_inv := fun s ↦ Setoid.ext fun a b ↦ by
        change s.r (eEdge (eEdge.symm a)) (eEdge (eEdge.symm b)) ↔ s.r a b; simp }
  refine Finset.sum_nbij' mapS mapS.symm ?_ ?_ (fun _ _ ↦ mapS.left_inv _)
    (fun _ _ ↦ mapS.right_inv _) ?_
  · intro s hs
    have hq : Quotient s ≃ Quotient (mapS s) :=
      Quotient.congr eEdge fun a b ↦ by
        change s.r a b ↔ s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)); simp
    rw [mem_nontrivialEdgePartitions_iff] at hs ⊢; rwa [← Nat.card_congr hq]
  · intro s hs
    have hq : Quotient s ≃ Quotient (mapS.symm s) :=
      Quotient.congr eEdge.symm fun a b ↦ by
        change s.r a b ↔ s.r (eEdge (eEdge.symm a)) (eEdge (eEdge.symm b)); simp
    rw [mem_nontrivialEdgePartitions_iff] at hs ⊢; rwa [← Nat.card_congr hq]
  · intro s _
    let hq : Quotient s ≃ Quotient (mapS s) :=
      Quotient.congr eEdge fun a b ↦ by
        change s.r a b ↔ s.r (eEdge.symm (eEdge a)) (eEdge.symm (eEdge b)); simp
    have hq_mk (x : H₁.edgeSet) : hq (Quotient.mk s x) = Quotient.mk (mapS s) (eEdge x) := rfl
    rw [show quotientCard s = quotientCard (mapS s) from Nat.card_congr hq]; congr 1
    refine Finset.prod_nbij' (fun q ↦ hq q) (fun q ↦ hq.symm q)
      (fun _ _ ↦ by simp [quotientClasses]) (fun _ _ ↦ by simp [quotientClasses])
      (fun _ _ ↦ hq.symm_apply_apply _) (fun _ _ ↦ hq.apply_symm_apply _) fun q _ ↦ ?_
    have hce : classEdgeCount s q = classEdgeCount (mapS s) (hq q) := Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨eEdge x, by rw [← hx, hq_mk]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨eEdge.symm y,
          hq.injective (by rw [hq_mk, eEdge.apply_symm_apply, hy])⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eEdge.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eEdge.apply_symm_apply y) }
    have hcv : classVertCount s q = classVertCount (mapS s) (hq q) := Nat.card_congr
      { toFun := fun v ↦
          ⟨(e ⟨v.1, by obtain ⟨x, _, hv⟩ := v.2; exact H₁.mem_verts_of_mem_edge x.2 hv⟩).1, by
            obtain ⟨x, hx, hv⟩ := v.2
            exact ⟨eEdge x, by rw [← hx, hq_mk],
              (mem_isoEdgeSetEquiv_iff e ⟨v.1, H₁.mem_verts_of_mem_edge x.2 hv⟩ x).mpr hv⟩⟩
        invFun := fun w ↦
          ⟨(e.symm ⟨w.1, by obtain ⟨y, _, hw⟩ := w.2; exact H₂.mem_verts_of_mem_edge y.2 hw⟩).1, by
            obtain ⟨y, hy, hw⟩ := w.2
            refine ⟨eEdge.symm y, hq.injective (by rw [hq_mk, eEdge.apply_symm_apply, hy]), ?_⟩
            have hw' : (e (e.symm ⟨w.1, H₂.mem_verts_of_mem_edge y.2 hw⟩)).1 ∈
                (isoEdgeSetEquiv e (eEdge.symm y)).1 := by
              simpa [eEdge, e.apply_symm_apply] using hw
            exact (mem_isoEdgeSetEquiv_iff e
              (e.symm ⟨w.1, H₂.mem_verts_of_mem_edge y.2 hw⟩) (eEdge.symm y)).mp hw'⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun w ↦ Subtype.ext (by simp) }
    rw [hce, hcv]

/-- Exact expansion `\eqref{2021-06-28+5}` and `\eqref{2021-03-01}` for `h_F` when `v_F ≤ n`. -/
theorem expectedPolyColorings_eq_sum {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (hn : Fintype.card W ≤ n) (m : ℕ) :
    expectedPolyColorings F X Q n m P₀ =
      ∑ s ∈ nontrivialEdgePartitions (canonicalCopy F n hn).edgeSet,
        (m.descFactorial (quotientCard s) : ℝ) *
          ∏ q ∈ quotientClasses s,
            (n.descFactorial (classVertCount s q) : ℝ)⁻¹ *
              ∫ ω₀, ((min (X ω₀) n).descFactorial (classVertCount s q) : ℝ) *
                (Q ω₀ : ℝ) ^ (classEdgeCount s q) ∂P₀ := by
  rw [expectedPolyColorings, dite_eq_left hn]
  exact integral_polyColoringCount_eq_sum_subgraph P₀ hXQ (canonicalCopy F n hn) m

/-- Every isomorphic copy `H` of `F` in `K_n` has expected polychromatic coloring count `h_F`. -/
theorem integral_polyColoringCount_eq_expectedPolyColorings {W Ω₀ : Type*} [Fintype W]
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (hH : Nonempty (F ≃g H.coe)) (m : ℕ) :
    ∫ ω, (polyColoringCount H X Q m ω : ℝ) ∂(superpositionMeasure P₀ n) =
      expectedPolyColorings F X Q n m P₀ := by
  obtain ⟨eH⟩ := hH
  have hn : Fintype.card W ≤ n := by
    calc Fintype.card W = Nat.card W := Nat.card_eq_fintype_card.symm
      _ = Nat.card H.verts := Nat.card_congr eH.toEquiv
      _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = n := by simp
  obtain ⟨e₀⟩ := canonicalCopy_iso F n hn
  rw [integral_polyColoringCount_eq_sum_subgraph P₀ hXQ H m,
    expectedPolyColorings_eq_sum P₀ F hXQ hn m]
  exact iso_poly_sum_eq P₀ (eH.symm.trans e₀)

/-- Symmetry identity `\eqref{2021-03-18+2}`:
`E[𝒩^*_{F, P}] = C(n, v_F) * a_F * h_F`. -/
theorem integral_coloredPolyCopyCount_eq {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (n m : ℕ) :
    ∫ ω, (coloredPolyCopyCount F X Q n m ω : ℝ) ∂(superpositionMeasure P₀ n) =
      (n.choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) *
        expectedPolyColorings F X Q n m P₀ := by
  classical
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (F ≃g H.coe)
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (coloredPolyCopyCount F X Q n m ω : ℝ)) =
      fun ω ↦ ∑ H ∈ T, (polyColoringCount H X Q m ω : ℝ) := by
    ext ω; simp [coloredPolyCopyCount, T]
  have hint (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
      Integrable (fun ω : SuperpositionSpace Ω₀ n ↦ (polyColoringCount H X Q m ω : ℝ))
        (superpositionMeasure P₀ n) := by
    let _ : Fintype H.edgeSet := Fintype.ofFinite _
    have hpoly_eq : (fun ω : SuperpositionSpace Ω₀ n ↦ (polyColoringCount H X Q m ω : ℝ)) =
        fun ω ↦ ∑ c : H.edgeSet → Fin m,
          if (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
            ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂ then (1 : ℝ) else 0 := by
      ext ω; rw [polyColoringCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> simp
    have hm : Measurable (fun ω : SuperpositionSpace Ω₀ n ↦ (polyColoringCount H X Q m ω : ℝ)) := by
      rw [hpoly_eq]
      refine Finset.measurable_sum _ fun c _ ↦ Measurable.ite ?_
        (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
      rw [show {ω : SuperpositionSpace Ω₀ n |
          (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
            ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂} =
          (⋂ e ∈ (Finset.univ : Finset H.edgeSet), {ω : SuperpositionSpace Ω₀ n |
            e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet}) ∩
            {ω : SuperpositionSpace Ω₀ n | ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂} by ext ω; simp]
      refine MeasurableSet.inter
        (Finset.measurableSet_biInter (Finset.univ : Finset H.edgeSet) fun e _ ↦ ?_)
        (MeasurableSet.const _)
      rcases e with ⟨e, heH⟩
      induction e using Sym2.ind with | _ u v =>
      rw [show {ω : SuperpositionSpace Ω₀ n |
          s(u, v) ∈ (layerGraph X Q n (c ⟨s(u, v), heH⟩).val ω).edgeSet} =
          (fun ω ↦ (layerGraph X Q n (c ⟨s(u, v), heH⟩).val ω).Adj u v) ⁻¹' {True} by
        ext; simp]
      exact (SimpleGraph.measurable_iff_adj.mp
        (measurable_layerGraph hXQ n (c ⟨s(u, v), heH⟩).val) u v)
        (measurableSet_singleton True)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Fintype.card (H.edgeSet → Fin m) : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), polyColoringCount]
        exact Nat.cast_le.mpr (Finset.card_filter_le _ _))
  rw [hfn, integral_finsetSum _ fun H _ ↦ hint H]
  have hterm : ∀ H ∈ T, ∫ ω, (polyColoringCount H X Q m ω : ℝ) ∂(superpositionMeasure P₀ n) =
      expectedPolyColorings F X Q n m P₀ := fun H hH ↦
    integral_polyColoringCount_eq_expectedPolyColorings P₀ F hXQ H (Finset.mem_filter.mp hH).2 m
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcardT : (#T : ℝ) = (n.choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) := by
    have : #T = (⊤ : SimpleGraph (Fin n)).copyCount F := by
      simp only [SimpleGraph.copyCount, T]; convert rfl
    rw [this, copyCount_top_eq_choose_mul_copyConst]
  rw [hcardT]

end PolychromaticExpectation

end Papers.arxiv_2107_02683
