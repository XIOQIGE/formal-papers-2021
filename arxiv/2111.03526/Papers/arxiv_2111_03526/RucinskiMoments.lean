module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.PairDecomposition
public import Papers.arxiv_2111_03526.RucinskiCounting

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Edge-Set Embedding, Moment Expansions, and Paired Tuples for Ruciński's Theorem

Bridges subgraph copy counts in `(⊤ : SimpleGraph (Fin n)).bondMeasure p` to `randIntSet` via
an injective edge numbering `edgeToInt n`, and establishes exact central-moment and variance
formulas, complement-indicator hitting-set bounds, paired-tuple factorizations, and distribution
transfer lemmas.

## Main declarations

* `edgeCard`, `edgeToInt`, `edgeIntSet`, `map_edgeIntSet_bondMeasure`: measure-preserving map
  from `(⊤ : SimpleGraph (Fin n)).bondMeasure p` to `randIntSet (edgeCard n) p`.
* `subEdgeInt`, `graphSubCount`, `copyCount_bondOpenGraph_eq_graphSubCount`: representation of
  `SimpleGraph.copyCount` in terms of edge-subset indicators on `Set ℤ`.
* `subEdgeCentered`, `subEdgeComplCentered`, `integral_prod_subEdgeCentered_eq_zero_of_isolated`,
  `integral_subEdgeCentered_mul_subEdgeCentered`,
  `integral_prod_one_sub_subsetIndicator_le`, `le_integral_prod_one_sub_subsetIndicator`,
  `integral_prod_one_sub_subsetIndicator_le_of_unique_min`: centered and complement moments.
* `graphGoodTuple`, `graphPairedTuple`, `centralMoment_graphSubCount_eq_sum`,
  `variance_graphSubCount_eq_sum`, `sum_graphPairedTuple_integral_eq`: moment decompositions.
* `tendstoInDistribution_stdRV_copyCount_of_graphSubCount`,
  `tendstoInDistribution_stdRV_graphSubCount_of_cases_Icc`,
  `tendstoInDistribution_stdRV_graphSubCount_of_moment_goal`: Gaussian convergence transfer and
  compactness reduction over `[0, 1]`.

## Source correspondence

* `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`,
  `\label{eq:kth_moment}`, and `\label{eq:moment_goal}`.

## Source notes

No source divergences.
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory Topology

/-! ### 1. Edge-set numbering and measure-preserving map to `randIntSet` -/

section EdgeEncoding

/-- Total number of edges in the complete graph `(⊤ : SimpleGraph (Fin n))`. -/
noncomputable def edgeCard (n : ℕ) : ℕ :=
  Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet)

theorem edgeCard_def (n : ℕ) :
    edgeCard n = Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet) := by rfl

private noncomputable def edgeEquivFin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet ≃ Fin (edgeCard n) :=
  (Fintype.equivFin _).trans (finCongr (Nat.card_eq_fintype_card.symm))

/-- Bijective encoding of edges of `(⊤ : SimpleGraph (Fin n))` into `{1, ..., edgeCard n}`. -/
noncomputable def edgeToInt (n : ℕ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : ℤ :=
  ((edgeEquivFin n e).1 : ℤ) + 1

private lemma edgeToInt_def (n : ℕ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    edgeToInt n e = ((edgeEquivFin n e).1 : ℤ) + 1 := rfl

theorem edgeToInt_injective (n : ℕ) : Function.Injective (edgeToInt n) := by
  intro e₁ e₂ h
  rw [edgeToInt_def, edgeToInt_def] at h
  have h1 : (edgeEquivFin n e₁).1 = (edgeEquivFin n e₂).1 := by omega
  exact (edgeEquivFin n).injective (Fin.ext h1)

theorem edgeToInt_mem_intInterval (n : ℕ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    edgeToInt n e ∈ intInterval (edgeCard n) := by
  rw [mem_intInterval, edgeToInt_def]
  have hlt : (edgeEquivFin n e).1 < edgeCard n := (edgeEquivFin n e).2
  omega

theorem image_edgeToInt_univ (n : ℕ) :
    edgeToInt n '' Set.univ = (intInterval (edgeCard n) : Set ℤ) := by
  ext z
  simp only [Set.mem_image, Set.mem_univ, true_and, Finset.mem_coe, mem_intInterval]
  constructor
  · rintro ⟨e, rfl⟩
    exact mem_intInterval.mp (edgeToInt_mem_intInterval n e)
  · rintro ⟨hz1, hz2⟩
    have hlt : (z - 1).toNat < edgeCard n := by omega
    refine ⟨(edgeEquivFin n).symm ⟨(z - 1).toNat, hlt⟩, ?_⟩
    rw [edgeToInt_def, Equiv.apply_symm_apply]
    change ((z - 1).toNat : ℤ) + 1 = z
    omega

/-- Image of the open edges of `ω` under `edgeToInt n` inside `Set ℤ`. -/
noncomputable def edgeIntSet (n : ℕ) (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) : Set ℤ :=
  edgeToInt n '' {e | ω e = true}

theorem edgeIntSet_def (n : ℕ) (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    edgeIntSet n ω = edgeToInt n '' {e | ω e = true} := by rfl

@[fun_prop]
theorem measurable_edgeIntSet (n : ℕ) : Measurable (edgeIntSet n) := by
  have h1 : Measurable (trueSetMeasurableEquiv ((⊤ : SimpleGraph (Fin n)).edgeSet)) :=
    (trueSetMeasurableEquiv _).measurable
  have h2 : Measurable (Set.image (edgeToInt n)) :=
    measurable_image_set_of_injective (edgeToInt_injective n)
  have heq : edgeIntSet n =
      Set.image (edgeToInt n) ∘ trueSetMeasurableEquiv ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
    ext ω z
    simp [edgeIntSet_def, trueSetMeasurableEquiv_apply]
  rw [heq]
  exact h2.comp h1

/-- Pushing `(⊤ : SimpleGraph (Fin n)).bondMeasure p` forward along `edgeIntSet n` yields
`randIntSet (edgeCard n) p`. -/
theorem map_edgeIntSet_bondMeasure (n : ℕ) (p : unitInterval) :
    ((⊤ : SimpleGraph (Fin n)).bondMeasure p).map (edgeIntSet n) = randIntSet (edgeCard n) p := by
  have h1 : Measurable (trueSetMeasurableEquiv ((⊤ : SimpleGraph (Fin n)).edgeSet)) :=
    (trueSetMeasurableEquiv _).measurable
  have h2 : Measurable (Set.image (edgeToInt n)) :=
    measurable_image_set_of_injective (edgeToInt_injective n)
  have heq : edgeIntSet n =
      Set.image (edgeToInt n) ∘ trueSetMeasurableEquiv ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
    ext ω z
    simp [edgeIntSet_def, trueSetMeasurableEquiv_apply]
  rw [heq, ← Measure.map_map h2 h1, bondMeasure_def,
    map_trueSetMeasurableEquiv_bernoulliHomMeasure, map_image_setBernoulli_of_injective
    (edgeToInt_injective n), image_edgeToInt_univ, randIntSet_def]

/-- Integer-encoded edge finset of a subgraph `H : (⊤ : SimpleGraph (Fin n)).Subgraph`. -/
noncomputable def subEdgeInt {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : Finset ℤ :=
  (subEdgeFinset H).image (edgeToInt n)

theorem subEdgeInt_def {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    subEdgeInt H = (subEdgeFinset H).image (edgeToInt n) := by rfl

@[simp, grind =]
theorem mem_subEdgeInt {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph} {z : ℤ} :
    z ∈ subEdgeInt H ↔ ∃ e ∈ subEdgeFinset H, edgeToInt n e = z := by
  simp [subEdgeInt_def]

theorem subEdgeInt_subset_intInterval {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    (subEdgeInt H : Set ℤ) ⊆ (intInterval (edgeCard n) : Set ℤ) := by
  intro z hz
  obtain ⟨e, _, rfl⟩ := mem_subEdgeInt.mp (Finset.mem_coe.mp hz)
  exact Finset.mem_coe.mpr (edgeToInt_mem_intInterval n e)

theorem card_subEdgeInt {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    #(subEdgeInt H) = #(subEdgeFinset H) := by
  rw [subEdgeInt_def, Finset.card_image_of_injective _ (edgeToInt_injective n)]

theorem disjoint_subEdgeInt_iff {n : ℕ} {H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} :
    Disjoint (subEdgeInt H₁) (subEdgeInt H₂) ↔
      Disjoint (subEdgeFinset H₁) (subEdgeFinset H₂) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h e he1 he2
    exact h (mem_subEdgeInt.mpr ⟨e, he1, rfl⟩) (mem_subEdgeInt.mpr ⟨e, he2, rfl⟩)
  · intro h z hz1 hz2
    obtain ⟨e₁, he₁, rfl⟩ := mem_subEdgeInt.mp hz1
    obtain ⟨e₂, he₂, heq⟩ := mem_subEdgeInt.mp hz2
    exact h he₁ ((edgeToInt_injective n heq) ▸ he₂)

theorem inter_subEdgeInt {n : ℕ} (H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    subEdgeInt H₁ ∩ subEdgeInt H₂ = (subEdgeFinset H₁ ∩ subEdgeFinset H₂).image (edgeToInt n) := by
  ext z
  simp only [Finset.mem_inter, mem_subEdgeInt, Finset.mem_image]
  constructor
  · rintro ⟨⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, heq⟩⟩
    exact ⟨e₁, ⟨he₁, (edgeToInt_injective n heq) ▸ he₂⟩, rfl⟩
  · rintro ⟨e, ⟨he₁, he₂⟩, rfl⟩
    exact ⟨⟨e, he₁, rfl⟩, ⟨e, he₂, rfl⟩⟩

theorem card_inter_subEdgeInt {n : ℕ} (H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    #(subEdgeInt H₁ ∩ subEdgeInt H₂) = #(subEdgeFinset H₁ ∩ subEdgeFinset H₂) := by
  rw [inter_subEdgeInt, Finset.card_image_of_injective _ (edgeToInt_injective n)]

theorem union_subEdgeInt {n : ℕ} (H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    subEdgeInt H₁ ∪ subEdgeInt H₂ = (subEdgeFinset H₁ ∪ subEdgeFinset H₂).image (edgeToInt n) := by
  rw [subEdgeInt_def, subEdgeInt_def, Finset.image_union]

theorem card_union_subEdgeInt {n : ℕ} (H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    #(subEdgeInt H₁ ∪ subEdgeInt H₂) = #(subEdgeFinset H₁ ∪ subEdgeFinset H₂) := by
  rw [union_subEdgeInt, Finset.card_image_of_injective _ (edgeToInt_injective n)]

theorem biUnion_subEdgeInt {ι : Type*} {n : ℕ} (I : Finset ι)
    (H : ι → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    (I.biUnion fun i ↦ subEdgeInt (H i)) =
      (I.biUnion fun i ↦ subEdgeFinset (H i)).image (edgeToInt n) := by
  ext z
  simp only [Finset.mem_biUnion, mem_subEdgeInt, Finset.mem_image]
  exact ⟨fun ⟨i, hi, e, he, h⟩ ↦ ⟨e, ⟨i, hi, he⟩, h⟩,
    fun ⟨e, ⟨i, hi, he⟩, h⟩ ↦ ⟨i, hi, e, he, h⟩⟩

theorem card_biUnion_subEdgeInt {ι : Type*} {n : ℕ} (I : Finset ι)
    (H : ι → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    #(I.biUnion fun i ↦ subEdgeInt (H i)) = #(I.biUnion fun i ↦ subEdgeFinset (H i)) := by
  rw [biUnion_subEdgeInt, Finset.card_image_of_injective _ (edgeToInt_injective n)]

theorem edgeSubInd_eq_subsetIndicator_edgeIntSet {n : ℕ}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    edgeSubInd (subEdgeFinset H) ω = subsetIndicator (subEdgeInt H) (edgeIntSet n ω) := by
  have hiff : (∀ e ∈ subEdgeFinset H, ω e = true) ↔
      ((subEdgeInt H : Set ℤ) ⊆ edgeIntSet n ω) := by
    simp only [Set.subset_def, Finset.mem_coe, mem_subEdgeInt, edgeIntSet_def, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro h z ⟨e, he, rfl⟩
      exact ⟨e, h e he, rfl⟩
    · rintro h e he
      obtain ⟨e', he', heq⟩ := h (edgeToInt n e) ⟨e, he, rfl⟩
      rwa [← edgeToInt_injective n heq]
  by_cases h : ∀ e ∈ subEdgeFinset H, ω e = true
  · rw [edgeSubInd_of_forall h, subsetIndicator_of_subset (hiff.mp h)]
  · rw [edgeSubInd_of_not_forall h, subsetIndicator_of_not_subset (mt hiff.mpr h)]

/-- Subgraph copy count functional defined on edge-integer subsets `S : Set ℤ`. -/
noncomputable def graphSubCount (n : ℕ) {W : Type*} (G₀ : SimpleGraph W) (S : Set ℤ) : ℝ :=
  ∑ H ∈ copySubgraphs n G₀, subsetIndicator (subEdgeInt H) S

theorem graphSubCount_def (n : ℕ) {W : Type*} (G₀ : SimpleGraph W) (S : Set ℤ) :
    graphSubCount n G₀ S = ∑ H ∈ copySubgraphs n G₀, subsetIndicator (subEdgeInt H) S := by rfl

@[fun_prop]
theorem measurable_graphSubCount (n : ℕ) {W : Type*} (G₀ : SimpleGraph W) :
    Measurable (graphSubCount n G₀) := by
  rw [show graphSubCount n G₀ = fun S ↦ ∑ H ∈ copySubgraphs n G₀, subsetIndicator (subEdgeInt H) S
    from rfl]
  exact Finset.measurable_sum _ fun H _ ↦ measurable_subsetIndicator (subEdgeInt H)

theorem copyCount_bondOpenGraph_eq_graphSubCount {n : ℕ} {W : Type*} (G₀ : SimpleGraph W)
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G₀ : ℝ) =
      graphSubCount n G₀ (edgeIntSet n ω) := by
  rw [copyCount_bondOpenGraph_eq_sum, graphSubCount_def]
  exact Finset.sum_congr rfl fun H _ ↦ edgeSubInd_eq_subsetIndicator_edgeIntSet H ω

theorem integral_graphSubCount {n : ℕ} {W : Type*} (G₀ : SimpleGraph W) (p : unitInterval) :
    ∫ S, graphSubCount n G₀ S ∂randIntSet (edgeCard n) p =
      ∑ H ∈ copySubgraphs n G₀, (p : ℝ) ^ #(subEdgeInt H) := by
  rw [show graphSubCount n G₀ = fun S ↦ ∑ H ∈ copySubgraphs n G₀, subsetIndicator (subEdgeInt H) S
    from rfl, integral_finsetSum]
  · refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [randIntSet_def]
    exact integral_subsetIndicator_setBernoulli p (subEdgeInt_subset_intInterval H)
  · intro H _
    refine Integrable.of_bound (measurable_subsetIndicator _).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (subsetIndicator_nonneg _ _)]
    exact subsetIndicator_le_one _ _

theorem integrable_graphSubCount_sub_pow {n k : ℕ} {W : Type*} (G₀ : SimpleGraph W)
    (p : unitInterval) :
    Integrable (fun S ↦
      (graphSubCount n G₀ S - ∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p) ^ k)
      (randIntSet (edgeCard n) p) := by
  refine Integrable.of_bound
    (((measurable_graphSubCount n G₀).sub measurable_const).pow_const k).aestronglyMeasurable
    ((2 * (#(copySubgraphs n G₀) : ℝ)) ^ k) (ae_of_all _ fun S ↦ ?_)
  have hle : |graphSubCount n G₀ S| ≤ #(copySubgraphs n G₀) := by
    rw [graphSubCount_def]
    calc |∑ H ∈ copySubgraphs n G₀, subsetIndicator (subEdgeInt H) S|
        ≤ ∑ H ∈ copySubgraphs n G₀, |subsetIndicator (subEdgeInt H) S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _H ∈ copySubgraphs n G₀, (1 : ℝ) := Finset.sum_le_sum fun H _ ↦ by
          rw [abs_of_nonneg (subsetIndicator_nonneg _ _)]; exact subsetIndicator_le_one _ _
      _ = #(copySubgraphs n G₀) := by simp
  have hint_le : |∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p| ≤
      #(copySubgraphs n G₀) := by
    rw [integral_graphSubCount]
    calc |∑ H ∈ copySubgraphs n G₀, (p : ℝ) ^ #(subEdgeInt H)|
        ≤ ∑ H ∈ copySubgraphs n G₀, |(p : ℝ) ^ #(subEdgeInt H)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _H ∈ copySubgraphs n G₀, (1 : ℝ) := Finset.sum_le_sum fun H _ ↦ by
          rw [abs_of_nonneg (pow_nonneg p.2.1 _)]; exact pow_le_one₀ p.2.1 p.2.2
      _ = #(copySubgraphs n G₀) := by simp
  have hsub : |graphSubCount n G₀ S - ∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p| ≤
      2 * (#(copySubgraphs n G₀) : ℝ) := by
    calc |graphSubCount n G₀ S - ∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p|
        ≤ |graphSubCount n G₀ S| +
            |∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p| := abs_sub _ _
      _ ≤ #(copySubgraphs n G₀) + #(copySubgraphs n G₀) := add_le_add hle hint_le
      _ = 2 * (#(copySubgraphs n G₀) : ℝ) := by ring
  simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hsub k

end EdgeEncoding

/-! ### 2. Centered and complement indicators on `randIntSet` -/

section CenteredIndicators

/-- Centered edge-subset indicator `subsetIndicator E S - p ^ #E`. -/
noncomputable def subEdgeCentered (p : unitInterval) (E : Finset ℤ) (S : Set ℤ) : ℝ :=
  subsetIndicator E S - (p : ℝ) ^ #E

theorem subEdgeCentered_def (p : unitInterval) (E : Finset ℤ) (S : Set ℤ) :
    subEdgeCentered p E S = subsetIndicator E S - (p : ℝ) ^ #E := by rfl

@[fun_prop]
theorem measurable_subEdgeCentered (p : unitInterval) (E : Finset ℤ) :
    Measurable (subEdgeCentered p E) :=
  (measurable_subsetIndicator E).sub measurable_const

theorem abs_subEdgeCentered_le_one (p : unitInterval) (E : Finset ℤ) (S : Set ℤ) :
    |subEdgeCentered p E S| ≤ 1 := by
  have h1 := subsetIndicator_nonneg E S
  have h2 := subsetIndicator_le_one E S
  have hp0 : 0 ≤ (p : ℝ) ^ #E := pow_nonneg p.2.1 _
  have hp1 : (p : ℝ) ^ #E ≤ 1 := pow_le_one₀ p.2.1 p.2.2
  rw [subEdgeCentered_def, abs_le]
  constructor <;> linarith

theorem memLp_prod_subEdgeCentered {ι : Type*} {M : ℕ} (p : unitInterval) (I : Finset ι)
    (E : ι → Finset ℤ) (q : ℝ≥0∞) :
    MemLp (fun S ↦ ∏ i ∈ I, subEdgeCentered p (E i) S) q (randIntSet M p) := by
  refine MemLp.of_bound ?_ 1 (ae_of_all _ fun S ↦ ?_)
  · exact (Finset.measurable_prod I fun i _ ↦
      measurable_subEdgeCentered p (E i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun i _ ↦ abs_subEdgeCentered_le_one p (E i) S

theorem integral_subEdgeCentered {M : ℕ} (p : unitInterval) {E : Finset ℤ}
    (hE : (E : Set ℤ) ⊆ (intInterval M : Set ℤ)) :
    ∫ S, subEdgeCentered p E S ∂randIntSet M p = 0 := by
  simp_rw [subEdgeCentered_def]
  have hint : Integrable (subsetIndicator E) (randIntSet M p) :=
    Integrable.of_bound (measurable_subsetIndicator E).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (subsetIndicator_nonneg E S)]
        exact subsetIndicator_le_one E S)
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    randIntSet_def, integral_subsetIndicator_setBernoulli p hE, sub_self]

theorem subEdgeCentered_inter_eq_of_subset (p : unitInterval) {E : Finset ℤ} {V : Set ℤ}
    (hV : (E : Set ℤ) ⊆ V) (S : Set ℤ) :
    subEdgeCentered p E (S ∩ V) = subEdgeCentered p E S := by
  rw [subEdgeCentered_def, subEdgeCentered_def]
  congr 1
  by_cases hS : (E : Set ℤ) ⊆ S
  · rw [subsetIndicator_of_subset (Set.subset_inter hS hV), subsetIndicator_of_subset hS]
  · rw [subsetIndicator_of_not_subset (fun h ↦ hS (h.trans Set.inter_subset_left)),
      subsetIndicator_of_not_subset hS]

theorem prod_subsetIndicator_eq_biUnion {ι : Type*} (I : Finset ι) (E : ι → Finset ℤ)
    (S : Set ℤ) :
    (∏ i ∈ I, subsetIndicator (E i) S) = subsetIndicator (I.biUnion E) S := by
  classical
  have hsub : ((I.biUnion E : Finset ℤ) : Set ℤ) ⊆ S ↔ ∀ i ∈ I, (E i : Set ℤ) ⊆ S := by
    simp only [Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]
  by_cases h : ∀ i ∈ I, (E i : Set ℤ) ⊆ S
  · rw [subsetIndicator_of_subset (hsub.mpr h)]
    exact Finset.prod_eq_one fun i hi ↦ subsetIndicator_of_subset (h i hi)
  · push Not at h
    obtain ⟨i₀, hi₀I, hi₀S⟩ := h
    rw [subsetIndicator_of_not_subset (fun hs ↦ hi₀S (hsub.mp hs i₀ hi₀I))]
    exact Finset.prod_eq_zero hi₀I (subsetIndicator_of_not_subset hi₀S)

theorem integral_prod_subsetIndicator {ι : Type*} {M : ℕ} (p : unitInterval) (I : Finset ι)
    {E : ι → Finset ℤ} (hE : ∀ i ∈ I, (E i : Set ℤ) ⊆ (intInterval M : Set ℤ)) :
    ∫ S, (∏ i ∈ I, subsetIndicator (E i) S) ∂randIntSet M p = (p : ℝ) ^ #(I.biUnion E) := by
  simp_rw [prod_subsetIndicator_eq_biUnion]
  rw [randIntSet_def]
  refine integral_subsetIndicator_setBernoulli p ?_
  simp only [Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]
  exact hE

theorem integral_prod_subEdgeCentered_eq_zero_of_isolated {ι : Type*} {M : ℕ} (p : unitInterval)
    (I : Finset ι) {E : ι → Finset ℤ} {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hE₀ : (E i₀ : Set ℤ) ⊆ (intInterval M : Set ℤ))
    (hdisj : ∀ j ∈ I, j ≠ i₀ → Disjoint (E i₀) (E j)) :
    ∫ S, (∏ i ∈ I, subEdgeCentered p (E i) S) ∂randIntSet M p = 0 := by
  classical
  let V : Bool → Set ℤ := fun b ↦
    if b then (E i₀ : Set ℤ) else ((I.erase i₀).biUnion E : Set ℤ)
  have hV : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint V := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun, V]
    have hdj : Disjoint (E i₀ : Set ℤ) ((I.erase i₀).biUnion E : Set ℤ) := by
      rw [Finset.coe_biUnion, Set.disjoint_iUnion₂_right]
      intro j hj
      rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hj
      exact Finset.disjoint_coe.mpr (hdisj j hj.1 hj.2)
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hdj.symm
    · exact hdj
    · exact absurd rfl hne
  let f : Bool → Set ℤ → ℝ := fun b S ↦
    if b then subEdgeCentered p (E i₀) S else ∏ j ∈ I.erase i₀, subEdgeCentered p (E j) S
  have hprod : (fun S ↦ ∏ i ∈ I, subEdgeCentered p (E i) S) = fun S ↦ ∏ b : Bool, f b S := by
    ext S
    rw [← Finset.mul_prod_erase I (fun i ↦ subEdgeCentered p (E i) S) hi₀, Fintype.prod_bool]
    rfl
  rw [hprod, integral_prod_eq_prod_integral_of_factors_disjoint p Finset.univ V hV
      f (fun b _ ↦ by
        cases b
        · simpa [f] using Finset.measurable_prod _ fun j _ ↦ measurable_subEdgeCentered p (E j)
        · simpa [f] using measurable_subEdgeCentered p (E i₀))
      (fun b _ S ↦ by
        cases b
        · simp only [f, V, Bool.false_eq_true, ↓reduceIte]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjV : (E j : Set ℤ) ⊆ ((I.erase i₀).biUnion E : Set ℤ) := by
            simpa using Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem E hj)
          exact (subEdgeCentered_inter_eq_of_subset p hjV S).symm
        · simpa [f, V] using (subEdgeCentered_inter_eq_of_subset p Set.Subset.rfl S).symm)]
  rw [Fintype.prod_bool]
  simp only [f, ↓reduceIte, Bool.false_eq_true]
  rw [integral_subEdgeCentered p hE₀, zero_mul]

theorem integral_subEdgeCentered_mul_subEdgeCentered {M : ℕ} (p : unitInterval) {A B : Finset ℤ}
    (hA : (A : Set ℤ) ⊆ (intInterval M : Set ℤ)) (hB : (B : Set ℤ) ⊆ (intInterval M : Set ℤ)) :
    ∫ S, subEdgeCentered p A S * subEdgeCentered p B S ∂randIntSet M p = pairCov p A B := by
  let x : ↥A → ℤ := Subtype.val
  let y : ↥B → ℤ := Subtype.val
  have hx : solImg x = A := by
    ext z; simp only [mem_solImg, x]; exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have hy : solImg y = B := by
    ext z; simp only [mem_solImg, y]; exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have h1 : subEdgeCentered p A = solSetCentered p x := by
    ext S; rw [subEdgeCentered_def, solSetCentered_def, solSetInd_def, hx]
  have h2 : subEdgeCentered p B = solSetCentered p y := by
    ext S; rw [subEdgeCentered_def, solSetCentered_def, solSetInd_def, hy]
  have hres := integral_solSetCentered_mul_solSetCentered p (hx ▸ hA) (hy ▸ hB)
  rwa [← h1, ← h2, hx, hy] at hres

theorem abs_integral_prod_subEdgeCentered_le_one {k M : ℕ} (p : unitInterval)
    (E : Fin k → Finset ℤ) :
    |∫ S, (∏ i : Fin k, subEdgeCentered p (E i) S) ∂randIntSet M p| ≤ 1 := by
  have hint : Integrable (fun S ↦ ∏ i : Fin k, subEdgeCentered p (E i) S) (randIntSet M p) :=
    (memLp_prod_subEdgeCentered p Finset.univ E 1).integrable le_rfl
  calc |∫ S, (∏ i : Fin k, subEdgeCentered p (E i) S) ∂randIntSet M p|
      ≤ ∫ S, |∏ i : Fin k, subEdgeCentered p (E i) S| ∂randIntSet M p := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun S ↦ ∏ i : Fin k, subEdgeCentered p (E i) S) (μ := randIntSet M p)
    _ ≤ ∫ _S, (1 : ℝ) ∂randIntSet M p := by
        refine integral_mono hint.abs (integrable_const 1) fun S ↦ ?_
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ abs_subEdgeCentered_le_one p (E i) S
    _ = 1 := by simp

/-- Complement-centered edge-subset indicator `(1 - subsetIndicator E S) - (1 - p ^ #E)`. -/
noncomputable def subEdgeComplCentered (p : unitInterval) (E : Finset ℤ) (S : Set ℤ) : ℝ :=
  (1 - subsetIndicator E S) - (1 - (p : ℝ) ^ #E)

theorem subEdgeComplCentered_def (p : unitInterval) (E : Finset ℤ) (S : Set ℤ) :
    subEdgeComplCentered p E S = (1 - subsetIndicator E S) - (1 - (p : ℝ) ^ #E) := by rfl

theorem prod_subEdgeCentered_eq_neg_one_pow_compl {k : ℕ} (p : unitInterval)
    (E : Fin k → Finset ℤ) (S : Set ℤ) :
    (∏ i : Fin k, subEdgeCentered p (E i) S) =
      (-1 : ℝ) ^ k * ∏ i : Fin k, subEdgeComplCentered p (E i) S := by
  calc ∏ i : Fin k, subEdgeCentered p (E i) S
      = ∏ i : Fin k, ((-1 : ℝ) * subEdgeComplCentered p (E i) S) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [subEdgeCentered_def, subEdgeComplCentered_def]; ring
    _ = (-1 : ℝ) ^ k * ∏ i : Fin k, subEdgeComplCentered p (E i) S := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integrable_prod_one_sub_subsetIndicator {ι : Type*} {M : ℕ} (p : unitInterval)
    (I : Finset ι) (E : ι → Finset ℤ) :
    Integrable (fun S ↦ ∏ i ∈ I, (1 - subsetIndicator (E i) S)) (randIntSet M p) := by
  have hmeas : Measurable (fun S ↦ ∏ i ∈ I, (1 - subsetIndicator (E i) S)) := by fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun S ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have h0 : 0 ≤ 1 - subsetIndicator (E i) S := sub_nonneg.mpr (subsetIndicator_le_one _ _)
  have h1 : 1 - subsetIndicator (E i) S ≤ 1 := sub_le_self 1 (subsetIndicator_nonneg _ _)
  rwa [abs_of_nonneg h0]

theorem integral_prod_subEdgeComplCentered_eq_sum {k M : ℕ} (p : unitInterval)
    (E : Fin k → Finset ℤ) :
    ∫ S, (∏ i : Fin k, subEdgeComplCentered p (E i) S) ∂randIntSet M p =
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(E j)))) *
          ∫ S, (∏ i ∈ J, (1 - subsetIndicator (E i) S)) ∂randIntSet M p := by
  classical
  have hexp (S : Set ℤ) :
      (∏ i : Fin k, subEdgeComplCentered p (E i) S) =
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(E j)))) * ∏ i ∈ J, (1 - subsetIndicator (E i) S) := by
    rw [show (∏ i : Fin k, subEdgeComplCentered p (E i) S) =
        ∏ i : Fin k, ((1 - subsetIndicator (E i) S) + (-(1 - (p : ℝ) ^ #(E i)))) from
      Finset.prod_congr rfl fun i _ ↦ by rw [subEdgeComplCentered_def, sub_eq_add_neg],
      Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, mul_comm]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun J _ ↦
    (integrable_prod_one_sub_subsetIndicator p J E).const_mul _]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul]

theorem integral_prod_one_sub_subsetIndicator_le {ι : Type*} {M : ℕ} (p : unitInterval)
    (I : Finset ι) (E : ι → Finset ℤ)
    (hE : ∀ i ∈ I, (E i : Set ℤ) ⊆ (intInterval M : Set ℤ)) :
    ∫ S, (∏ i ∈ I, (1 - subsetIndicator (E i) S)) ∂randIntSet M p ≤
      (2 : ℝ) ^ #(I.biUnion E) * (1 - (p : ℝ)) ^ minHitSetCard E I := by
  rw [integral_prod_one_sub_subsetIndicator_eq_sum p I E hE]
  let V := I.biUnion E
  have hle : ∑ H ∈ hitSetFinset E I, (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H ≤
      ∑ _H ∈ hitSetFinset E I, (1 - (p : ℝ)) ^ minHitSetCard E I := by
    refine Finset.sum_le_sum fun H hH ↦ ?_
    have hq : (1 - (p : ℝ)) ^ #H ≤ (1 - (p : ℝ)) ^ minHitSetCard E I :=
      pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
        (minHitSetCard_le_card hH)
    calc (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H
        ≤ 1 * (1 - (p : ℝ)) ^ #H :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2)
            (pow_nonneg (sub_nonneg.mpr p.2.2) _)
      _ = (1 - (p : ℝ)) ^ #H := one_mul _
      _ ≤ (1 - (p : ℝ)) ^ minHitSetCard E I := hq
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hcard : #(hitSetFinset E I) ≤ 2 ^ #V := by
    calc #(hitSetFinset E I) ≤ #V.powerset := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ #V := Finset.card_powerset V
  exact_mod_cast hcard

theorem le_integral_prod_one_sub_subsetIndicator {ι : Type*} {M : ℕ} (p : unitInterval)
    (I : Finset ι) (E : ι → Finset ℤ) (hE_ne : ∀ i ∈ I, (E i).Nonempty)
    (hE : ∀ i ∈ I, (E i : Set ℤ) ⊆ (intInterval M : Set ℤ)) :
    (p : ℝ) ^ #(I.biUnion E) * (1 - (p : ℝ)) ^ minHitSetCard E I ≤
      ∫ S, (∏ i ∈ I, (1 - subsetIndicator (E i) S)) ∂randIntSet M p := by
  rw [integral_prod_one_sub_subsetIndicator_eq_sum p I E hE]
  obtain ⟨H₀, hH₀, hcard₀⟩ := exists_card_eq_minHitSetCard (nonempty_hitSetFinset hE_ne)
  let V := I.biUnion E
  have hsingle := Finset.single_le_sum (f := fun H ↦ (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H)
    (fun H _ ↦ mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)) hH₀
  have hp_le : (p : ℝ) ^ #V ≤ (p : ℝ) ^ #(V \ H₀) :=
    pow_le_pow_of_le_one p.2.1 p.2.2 (Finset.card_le_card Finset.sdiff_subset)
  calc (p : ℝ) ^ #V * (1 - (p : ℝ)) ^ minHitSetCard E I
      ≤ (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ #H₀ := by
        rw [hcard₀]; exact mul_le_mul_of_nonneg_right hp_le (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    _ ≤ ∑ H ∈ hitSetFinset E I, (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H := hsingle

theorem integral_prod_one_sub_subsetIndicator_le_of_unique_min {ι : Type*} {M : ℕ}
    (p : unitInterval) (I : Finset ι) (E : ι → Finset ℤ)
    (hE : ∀ i ∈ I, (E i : Set ℤ) ⊆ (intInterval M : Set ℤ))
    {H₀ : Finset ℤ} {s : ℕ} (hH₀ : H₀ ∈ hitSetFinset E I) (hs : #H₀ = s)
    (huniq : ∀ H ∈ hitSetFinset E I, H ≠ H₀ → s + 1 ≤ #H) :
    ∫ S, (∏ i ∈ I, (1 - subsetIndicator (E i) S)) ∂randIntSet M p ≤
      (1 - (p : ℝ)) ^ s + (2 : ℝ) ^ #(I.biUnion E) * (1 - (p : ℝ)) ^ (s + 1) := by
  rw [integral_prod_one_sub_subsetIndicator_eq_sum p I E hE]
  let V := I.biUnion E
  let F := hitSetFinset E I
  rw [← Finset.add_sum_erase F (fun H ↦ (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H) hH₀]
  have hmain : (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ #H₀ ≤ (1 - (p : ℝ)) ^ s := by
    rw [hs]
    calc (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ s
        ≤ 1 * (1 - (p : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2)
            (pow_nonneg (sub_nonneg.mpr p.2.2) _)
      _ = (1 - (p : ℝ)) ^ s := one_mul _
  have hrem : ∑ H ∈ F.erase H₀, (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H ≤
      (2 : ℝ) ^ #V * (1 - (p : ℝ)) ^ (s + 1) := by
    have hsum : ∑ H ∈ F.erase H₀, (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H ≤
        ∑ _H ∈ F.erase H₀, (1 - (p : ℝ)) ^ (s + 1) := by
      refine Finset.sum_le_sum fun H hH ↦ ?_
      have hmem := Finset.mem_erase.mp hH
      have hq := pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])
        (huniq H hmem.2 hmem.1)
      calc (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H
          ≤ 1 * (1 - (p : ℝ)) ^ #H :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2)
              (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        _ = (1 - (p : ℝ)) ^ #H := one_mul _
        _ ≤ (1 - (p : ℝ)) ^ (s + 1) := hq
    refine hsum.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    have hcard : #(F.erase H₀) ≤ 2 ^ #V := by
      calc #(F.erase H₀) ≤ #F := Finset.card_erase_le
        _ ≤ #V.powerset := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ #V := Finset.card_powerset V
    exact_mod_cast hcard
  exact add_le_add hmain hrem

end CenteredIndicators

/-! ### 3. Graph good/paired tuples, central moments, and paired-tuple factorization -/

section GraphMomentTuples

/-- Finset of `k`-tuples of `G₀`-copies in `Fin n` where every copy shares at least one edge
with another coordinate. -/
noncomputable def graphGoodTuple {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    Finset (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  @Finset.filter _
    (fun χ ↦ ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧
      ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)))
    (Classical.decPred _) (Fintype.piFinset fun _ : Fin k ↦ copySubgraphs n G₀)

theorem graphGoodTuple_def {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    graphGoodTuple G₀ n k = @Finset.filter _
      (fun χ ↦ ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧
        ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)))
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin k ↦ copySubgraphs n G₀) := by rfl

@[simp, grind =]
theorem mem_graphGoodTuple {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ}
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} :
    χ ∈ graphGoodTuple G₀ n k ↔
      (∀ i, χ i ∈ copySubgraphs n G₀) ∧
        ∀ i, ∃ j, j ≠ i ∧ ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)) := by
  rw [graphGoodTuple_def, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]

@[simp]
theorem graphGoodTuple_one {W : Type*} (G₀ : SimpleGraph W) (n : ℕ) :
    graphGoodTuple G₀ n 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  obtain ⟨j, hj, _⟩ := (mem_graphGoodTuple.mp hχ).2 0
  exact hj (Subsingleton.elim j 0)

/-- Finset of `k`-tuples in `graphGoodTuple` whose coordinates partition into unique
edge-overlapping pairs. -/
noncomputable def graphPairedTuple {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    Finset (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  @Finset.filter _
    (fun χ ↦ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧
      ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)))
    (Classical.decPred _) (graphGoodTuple G₀ n k)

theorem graphPairedTuple_def {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    graphPairedTuple G₀ n k = @Finset.filter _
      (fun χ ↦ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧
        ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)))
      (Classical.decPred _) (graphGoodTuple G₀ n k) := by rfl

@[simp, grind =]
theorem mem_graphPairedTuple {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ}
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} :
    χ ∈ graphPairedTuple G₀ n k ↔
      (∀ i, χ i ∈ copySubgraphs n G₀) ∧
        ∀ i, ∃! j, j ≠ i ∧ ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)) := by
  rw [graphPairedTuple_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_graphGoodTuple]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ (h2 i).exists⟩, h2⟩⟩

theorem graphPairedTuple_subset_graphGoodTuple {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    graphPairedTuple G₀ n k ⊆ graphGoodTuple G₀ n k := fun _ hχ ↦
  mem_graphGoodTuple.mpr
    ⟨(mem_graphPairedTuple.mp hχ).1, fun i ↦ ((mem_graphPairedTuple.mp hχ).2 i).exists⟩

/-- Finset of `k`-tuples in `graphGoodTuple` that are not in `graphPairedTuple`. -/
noncomputable def graphNonPairedTuple {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    Finset (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  @Finset.filter _ (fun χ ↦ χ ∉ graphPairedTuple G₀ n k)
    (Classical.decPred _) (graphGoodTuple G₀ n k)

theorem graphNonPairedTuple_def {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    graphNonPairedTuple G₀ n k =
      @Finset.filter _ (fun χ ↦ χ ∉ graphPairedTuple G₀ n k)
        (Classical.decPred _) (graphGoodTuple G₀ n k) := by rfl

@[simp, grind =]
theorem mem_graphNonPairedTuple {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ}
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} :
    χ ∈ graphNonPairedTuple G₀ n k ↔
      χ ∈ graphGoodTuple G₀ n k ∧ χ ∉ graphPairedTuple G₀ n k := by
  rw [graphNonPairedTuple_def, @Finset.mem_filter _ _ (Classical.decPred _)]

theorem graphNonPairedTuple_subset_graphGoodTuple {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ) :
    graphNonPairedTuple G₀ n k ⊆ graphGoodTuple G₀ n k := fun _ hχ ↦
  (mem_graphNonPairedTuple.mp hχ).1

theorem sum_graphPairedTuple_add_nonPaired {β : Type*} [AddCommMonoid β] {W : Type*}
    (G₀ : SimpleGraph W) (n k : ℕ)
    (f : (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) → β) :
    (∑ χ ∈ graphPairedTuple G₀ n k, f χ) + ∑ χ ∈ graphNonPairedTuple G₀ n k, f χ =
      ∑ χ ∈ graphGoodTuple G₀ n k, f χ := by
  classical
  have h1 : graphPairedTuple G₀ n k =
      (graphGoodTuple G₀ n k).filter (fun χ ↦ χ ∈ graphPairedTuple G₀ n k) := by
    ext χ
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨graphPairedTuple_subset_graphGoodTuple G₀ n k h, h⟩, fun h ↦ h.2⟩
  have h2 : graphNonPairedTuple G₀ n k =
      (graphGoodTuple G₀ n k).filter (fun χ ↦ ¬ χ ∈ graphPairedTuple G₀ n k) := by
    ext χ
    simp only [mem_graphNonPairedTuple, Finset.mem_filter]
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not (graphGoodTuple G₀ n k)
    (fun χ ↦ χ ∈ graphPairedTuple G₀ n k) f

/-- Exact `k`-th central moment formula for `graphSubCount n G₀` under
`randIntSet (edgeCard n) p`. -/
theorem centralMoment_graphSubCount_eq_sum {W : Type*} (G₀ : SimpleGraph W) (n k : ℕ)
    (p : unitInterval) :
    centralMoment (graphSubCount n G₀) k (randIntSet (edgeCard n) p) =
      ∑ χ ∈ graphGoodTuple G₀ n k,
        ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p := by
  classical
  have hpow (S : Set ℤ) :
      (graphSubCount n G₀ S - ∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p) ^ k =
        ∑ χ ∈ Fintype.piFinset (fun _ : Fin k ↦ copySubgraphs n G₀),
          ∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S := by
    rw [graphSubCount_def, integral_graphSubCount, ← Finset.sum_sub_distrib]
    simp_rw [← subEdgeCentered_def]
    rw [Finset.sum_pow']
  change ∫ S, (graphSubCount n G₀ S -
      ∫ T, graphSubCount n G₀ T ∂randIntSet (edgeCard n) p) ^ k ∂randIntSet (edgeCard n) p = _
  simp_rw [hpow]
  rw [integral_finsetSum _ fun χ _ ↦
    (memLp_prod_subEdgeCentered p Finset.univ (fun i ↦ subEdgeInt (χ i)) 1).integrable le_rfl]
  symm
  refine Finset.sum_subset (fun χ hχ ↦ Fintype.mem_piFinset.mpr (mem_graphGoodTuple.mp hχ).1)
    fun χ hχ hχ' ↦ ?_
  rw [Fintype.mem_piFinset] at hχ
  rw [mem_graphGoodTuple, not_and] at hχ'
  have hnot := hχ' hχ
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  refine integral_prod_subEdgeCentered_eq_zero_of_isolated p Finset.univ (Finset.mem_univ i₀)
    (subEdgeInt_subset_intInterval (χ i₀)) fun j _ hji ↦ ?_
  rw [disjoint_subEdgeInt_iff]
  exact hi₀ j hji

/-- Exact variance of `graphSubCount n G₀` as a nonnegative sum of `pairCov` over
`graphGoodTuple G₀ n 2`. -/
theorem variance_graphSubCount_eq_sum {W : Type*} (G₀ : SimpleGraph W) (n : ℕ)
    (p : unitInterval) :
    Var[graphSubCount n G₀; randIntSet (edgeCard n) p] =
      ∑ χ ∈ graphGoodTuple G₀ n 2,
        pairCov p (subEdgeInt (χ 0)) (subEdgeInt (χ 1)) := by
  rw [← centralMoment_two_eq_variance (measurable_graphSubCount n G₀).aemeasurable,
    centralMoment_graphSubCount_eq_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  simp_rw [Fin.prod_univ_two]
  exact integral_subEdgeCentered_mul_subEdgeCentered p
    (subEdgeInt_subset_intInterval (χ 0)) (subEdgeInt_subset_intInterval (χ 1))

theorem sum_le_variance_graphSubCount {W : Type*} {G₀ : SimpleGraph W} {n : ℕ}
    (p : unitInterval) {S₂ : Finset (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)}
    (hS₂ : S₂ ⊆ graphGoodTuple G₀ n 2) :
    ∑ χ ∈ S₂, pairCov p (subEdgeInt (χ 0)) (subEdgeInt (χ 1)) ≤
      Var[graphSubCount n G₀; randIntSet (edgeCard n) p] := by
  rw [variance_graphSubCount_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS₂ fun _ _ _ ↦ pairCov_nonneg p _ _

theorem existsUnique_fpfInvolution_of_mem_graphPairedTuple {W : Type*} {G₀ : SimpleGraph W}
    {n k : ℕ} {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hχ : χ ∈ graphPairedTuple G₀ n k) :
    ∃! σ ∈ fpfInvolutionFinset k,
      ∀ i : Fin k, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i))) := by
  have huniq := (mem_graphPairedTuple.mp hχ).2
  choose f hf_prop using fun i ↦ (huniq i).exists
  have hf_inv (i : Fin k) : f (f i) = i :=
    (huniq (f i)).unique ⟨(hf_prop (f i)).1, (hf_prop (f i)).2⟩
      ⟨(hf_prop i).1.symm, fun hdj ↦ (hf_prop i).2 hdj.symm⟩
  let σ : Equiv.Perm (Fin k) :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }
  refine ⟨σ, ⟨mem_fpfInvolutionFinset.mpr fun i ↦ ⟨hf_inv i, (hf_prop i).1⟩,
    fun i ↦ (hf_prop i).2⟩, fun σ' ⟨hσ', hdj'⟩ ↦ ?_⟩
  refine Equiv.ext fun i ↦ ?_
  exact (huniq i).unique ⟨(mem_fpfInvolutionFinset.mp hσ' i).2, hdj' i⟩ (hf_prop i)

theorem graphPairedTuple_odd {W : Type*} (G₀ : SimpleGraph W) (n t : ℕ) :
    graphPairedTuple G₀ n (2 * t + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro χ hχ
  obtain ⟨σ, hσ, -⟩ := existsUnique_fpfInvolution_of_mem_graphPairedTuple hχ
  rw [fpfInvolutionFinset_odd] at hσ
  exact Finset.notMem_empty σ hσ.1

private lemma card_fpfLt {t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t)) :
    #(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i) = t := by
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  let R' := Finset.univ.filter fun i : Fin (2 * t) ↦ σ i < i
  have hdj : Disjoint R R' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at h1 h2; omega
  have hun : R ∪ R' = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R, R']
    exact lt_or_gt_of_ne (hσp i).2.symm
  have hcard_eq : #R = #R' :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hi ⊢
        rw [(hσp i).1]; exact hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hj ⊢
        rw [(hσp j).1]; exact hj, (hσp j).1⟩)
  have hsum : #R + #R' = 2 * t := by
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
  have h2 : 2 * #R = 2 * t := by
    calc 2 * #R = #R + #R := two_mul #R
      _ = #R + #R' := by rw [hcard_eq]
      _ = 2 * t := hsum
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2

private noncomputable def mkGraphPairedTuple {n t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (R : Finset (Fin (2 * t))) (e : Fin t ≃ ↥R)
    (u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)
    (i : Fin (2 * t)) : (⊤ : SimpleGraph (Fin n)).Subgraph := by
  classical
  exact if hi : i ∈ R then u (e.symm ⟨i, hi⟩) 0
  else if hsi : σ i ∈ R then u (e.symm ⟨σ i, hsi⟩) 1 else ⊥

private lemma mkGraphPairedTuple_apply_e {n t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    {R : Finset (Fin (2 * t))} (e : Fin t ≃ ↥R)
    (u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) (a : Fin t) :
    mkGraphPairedTuple σ R e u (e a).1 = u a 0 := by
  classical
  simp [mkGraphPairedTuple, (e a).2]

private lemma mkGraphPairedTuple_apply_sigma_e {n t : ℕ} {σ : Equiv.Perm (Fin (2 * t))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    (u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) (a : Fin t) :
    mkGraphPairedTuple σ _ e u (σ (e a).1) = u a 1 := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  have hnot : σ (e a).1 ∉ Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp _).1, not_lt]
    exact ((Finset.mem_filter.mp (e a).2).2).le
  have hss : σ (σ (e a).1) ∈ Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i := by
    rw [(hσp _).1]; exact (e a).2
  have heq : (⟨σ (σ (e a).1), hss⟩ :
      ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i)) = e a := Subtype.ext (hσp _).1
  simp only [mkGraphPairedTuple, dite_eq_right hnot, dite_eq_left hss, heq,
    Equiv.symm_apply_apply]

private lemma mkGraphPairedTuple_mem_lhs {W : Type*} {G₀ : SimpleGraph W} {n t : ℕ}
    {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    {u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hu1 : ∀ a, u a ∈ graphGoodTuple G₀ n 2)
    (hu2 : Pairwise fun a b : Fin t ↦
      Disjoint (subEdgeInt (u a 0) ∪ subEdgeInt (u a 1))
        (subEdgeInt (u b 0) ∪ subEdgeInt (u b 1))) :
    mkGraphPairedTuple σ _ e u ∈ (graphPairedTuple G₀ n (2 * t)).filter
      (fun χ ↦ ∀ i, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i)))) := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  have hget_orb (c : Fin (2 * t)) : ∃ a : Fin t, (c = (e a).1 ∨ c = σ (e a).1) ∧
      mkGraphPairedTuple σ R e u c = (if c = (e a).1 then u a 0 else u a 1) := by
    by_cases hc : c ∈ R
    · obtain ⟨a, ha⟩ := e.surjective ⟨c, hc⟩
      have hceq : c = (e a).1 := congrArg Subtype.val ha.symm
      exact ⟨a, Or.inl hceq, by simp [hceq, mkGraphPairedTuple_apply_e]⟩
    · have hsc : σ c ∈ R := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp c).1, R]
        exact lt_of_le_of_ne (not_lt.mp (by simpa [R] using hc)) (hσp c).2
      obtain ⟨a, ha⟩ := e.surjective ⟨σ c, hsc⟩
      have hceq : c = σ (e a).1 := by
        have := congrArg Subtype.val ha.symm; rw [← this, (hσp c).1]
      have hne : c ≠ (e a).1 := fun h ↦ hc (h ▸ (e a).2)
      exact ⟨a, Or.inr hceq, by
        rw [hceq, mkGraphPairedTuple_apply_sigma_e hσ e]; simp [← hceq, hne]⟩
  have h_ovl (i : Fin (2 * t)) :
      ¬ Disjoint (subEdgeFinset (mkGraphPairedTuple σ R e u i))
        (subEdgeFinset (mkGraphPairedTuple σ R e u (σ i))) := by
    obtain ⟨a, ha, _⟩ := hget_orb i
    have hovl_a : ¬ Disjoint (subEdgeFinset (u a 0)) (subEdgeFinset (u a 1)) := by
      obtain ⟨j, hj, hdj⟩ := (mem_graphGoodTuple.mp (hu1 a)).2 0
      fin_cases j
      · exact absurd rfl hj
      · exact hdj
    rcases ha with hi | hi
    · rw [hi, mkGraphPairedTuple_apply_e, mkGraphPairedTuple_apply_sigma_e hσ e]
      exact hovl_a
    · rw [hi, mkGraphPairedTuple_apply_sigma_e hσ e, (hσp _).1, mkGraphPairedTuple_apply_e]
      exact fun h ↦ hovl_a h.symm
  have hdisj (i j : Fin (2 * t)) (hji : j ≠ i) (hjs : j ≠ σ i) :
      Disjoint (subEdgeFinset (mkGraphPairedTuple σ R e u i))
        (subEdgeFinset (mkGraphPairedTuple σ R e u j)) := by
    obtain ⟨a₁, ha₁, hv₁⟩ := hget_orb i
    obtain ⟨a₂, ha₂, hv₂⟩ := hget_orb j
    have ha_ne : a₁ ≠ a₂ := by
      rintro rfl
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
      · exact hji h
      · exact hjs h
      · exact hjs (by rw [h, (hσp _).1])
      · exact hji (by rw [h])
    rw [← disjoint_subEdgeInt_iff]
    have hsub₁ : subEdgeInt (mkGraphPairedTuple σ R e u i) ⊆
        subEdgeInt (u a₁ 0) ∪ subEdgeInt (u a₁ 1) := by
      rw [hv₁]
      split_ifs <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
    have hsub₂ : subEdgeInt (mkGraphPairedTuple σ R e u j) ⊆
        subEdgeInt (u a₂ 0) ∪ subEdgeInt (u a₂ 1) := by
      rw [hv₂]
      split_ifs <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right
    exact (hu2 ha_ne).mono hsub₁ hsub₂
  rw [Finset.mem_filter, mem_graphPairedTuple]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, h_ovl⟩
  · obtain ⟨a, _, hv⟩ := hget_orb i
    rw [hv]
    split_ifs
    · exact (mem_graphGoodTuple.mp (hu1 a)).1 0
    · exact (mem_graphGoodTuple.mp (hu1 a)).1 1
  · refine ⟨σ i, ⟨(hσp i).2, h_ovl i⟩, fun j ⟨hji, hdj⟩ ↦ ?_⟩
    by_contra hjs
    exact hdj (hdisj i j hji hjs)

private lemma integral_prod_mkGraphPairedTuple_eq {n t : ℕ}
    (p : unitInterval) {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ fpfInvolutionFinset (2 * t))
    (e : Fin t ≃ ↥(Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i))
    {u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hu2 : Pairwise fun a b : Fin t ↦
      Disjoint (subEdgeInt (u a 0) ∪ subEdgeInt (u a 1))
        (subEdgeInt (u b 0) ∪ subEdgeInt (u b 1))) :
    ∫ S, (∏ i : Fin (2 * t),
        subEdgeCentered p (subEdgeInt (mkGraphPairedTuple σ _ e u i)) S)
        ∂randIntSet (edgeCard n) p =
      ∏ a : Fin t, pairCov p (subEdgeInt (u a 0)) (subEdgeInt (u a 1)) := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  let χ := mkGraphPairedTuple σ R e u
  have hV_disj : (R : Set (Fin (2 * t))).PairwiseDisjoint
      fun c ↦ (subEdgeInt (χ c) ∪ subEdgeInt (χ (σ c)) : Set ℤ) := by
    intro c₁ hc₁ c₂ hc₂ hcne
    obtain ⟨a₁, ha₁⟩ := e.surjective ⟨c₁, hc₁⟩
    obtain ⟨a₂, ha₂⟩ := e.surjective ⟨c₂, hc₂⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hcne <|
      congrArg Subtype.val (ha₁.symm.trans ((congrArg e h).trans ha₂))
    have hc₁e : c₁ = (e a₁).1 := congrArg Subtype.val ha₁.symm
    have hc₂e : c₂ = (e a₂).1 := congrArg Subtype.val ha₂.symm
    dsimp only [Function.onFun]
    rw [hc₁e, hc₂e]
    dsimp only [χ, R]
    rw [mkGraphPairedTuple_apply_e, mkGraphPairedTuple_apply_sigma_e hσ e,
      mkGraphPairedTuple_apply_e, mkGraphPairedTuple_apply_sigma_e hσ e,
      ← Finset.coe_union, ← Finset.coe_union]
    exact Finset.disjoint_coe.mpr (hu2 ha_ne)
  have hprod_split (S : Set ℤ) :
      (∏ i : Fin (2 * t), subEdgeCentered p (subEdgeInt (χ i)) S) =
        ∏ c ∈ R, (subEdgeCentered p (subEdgeInt (χ c)) S *
          subEdgeCentered p (subEdgeInt (χ (σ c))) S) := by
    let R' : Finset (Fin (2 * t)) := Finset.univ.filter fun i ↦ σ i < i
    have hdj : Disjoint R R' := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at h1 h2; omega
    have hun : R ∪ R' = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R, R']
      exact lt_or_gt_of_ne (hσp i).2.symm
    rw [← hun, Finset.prod_union hdj, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hi ⊢
        rw [(hσp i).1]; exact hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'] at hj ⊢
        rw [(hσp j).1]; exact hj, (hσp j).1⟩)
      (fun x _ ↦ by rw [(hσp x).1])
  change ∫ S, (∏ i : Fin (2 * t),
      subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p = _
  simp_rw [hprod_split]
  rw [integral_prod_eq_prod_integral_of_factors_disjoint p R
      (fun c ↦ (subEdgeInt (χ c) ∪ subEdgeInt (χ (σ c)) : Set ℤ)) hV_disj
      (fun c S ↦ subEdgeCentered p (subEdgeInt (χ c)) S *
        subEdgeCentered p (subEdgeInt (χ (σ c))) S)
      (fun c _ ↦ (measurable_subEdgeCentered p _).mul (measurable_subEdgeCentered p _))
      (fun c _ S ↦ by
        rw [subEdgeCentered_inter_eq_of_subset p Set.subset_union_left S,
          subEdgeCentered_inter_eq_of_subset p Set.subset_union_right S])]
  rw [← Finset.prod_coe_sort R]
  refine (Equiv.prod_comp e (fun c ↦ ∫ S, subEdgeCentered p (subEdgeInt (χ c.1)) S *
    subEdgeCentered p (subEdgeInt (χ (σ c.1))) S ∂randIntSet (edgeCard n) p)).symm.trans ?_
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  dsimp only [χ, R]
  rw [mkGraphPairedTuple_apply_e, mkGraphPairedTuple_apply_sigma_e hσ e]
  exact integral_subEdgeCentered_mul_subEdgeCentered p
    (subEdgeInt_subset_intInterval (u a 0)) (subEdgeInt_subset_intInterval (u a 1))

private lemma sum_graphPairedTupleBySigma_integral_eq {W : Type*} (G₀ : SimpleGraph W)
    (n t : ℕ) (p : unitInterval) {σ : Equiv.Perm (Fin (2 * t))}
    (hσ : σ ∈ fpfInvolutionFinset (2 * t)) :
    (∑ χ ∈ (graphPairedTuple G₀ n (2 * t)).filter
        (fun χ ↦ ∀ i, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i)))),
        ∫ S, (∏ i : Fin (2 * t), subEdgeCentered p (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard n) p) =
      disjointPairProdSum (graphGoodTuple G₀ n 2)
        (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
        (fun y ↦ pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1))) t := by
  classical
  have hσp := mem_fpfInvolutionFinset.mp hσ
  let R := Finset.univ.filter fun i : Fin (2 * t) ↦ i < σ i
  let e : Fin t ≃ ↥R :=
    (finCongr (card_fpfLt hσ)).symm.trans
      ((finCongr (Fintype.card_coe R)).symm.trans (Fintype.equivFin R).symm)
  rw [disjointPairProdSum_def]
  refine (Finset.sum_bij (fun u _ ↦ mkGraphPairedTuple σ _ e u) ?_ ?_ ?_ ?_).symm
  · intro u hu
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
    exact mkGraphPairedTuple_mem_lhs hσ e hu.1 hu.2
  · intro u₁ _ u₂ _ heq
    refine funext fun a ↦ funext fun b ↦ ?_
    fin_cases b
    · have h := congrFun heq (e a).1
      rwa [mkGraphPairedTuple_apply_e, mkGraphPairedTuple_apply_e] at h
    · have h := congrFun heq (σ (e a).1)
      rwa [mkGraphPairedTuple_apply_sigma_e hσ e, mkGraphPairedTuple_apply_sigma_e hσ e] at h
  · intro χ hχ
    rw [Finset.mem_filter, mem_graphPairedTuple] at hχ
    let u : Fin t → Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph := fun a b ↦
      if b = 0 then χ (e a).1 else χ (σ (e a).1)
    have hdisj_i (i j : Fin (2 * t)) (h1 : j ≠ i) (h2 : j ≠ σ i) :
        Disjoint (subEdgeInt (χ i)) (subEdgeInt (χ j)) := by
      rw [disjoint_subEdgeInt_iff]
      by_contra hndj
      exact h2 ((hχ.1.2 i).unique ⟨h1, hndj⟩ ⟨(hσp i).2, hχ.2 i⟩)
    refine ⟨u, ?_, ?_⟩
    · rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
      refine ⟨fun a ↦ mem_graphGoodTuple.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩, ?_⟩
      · fin_cases b <;> simp [u, hχ.1.1]
      · fin_cases b
        · exact ⟨1, by decide, by simpa [u] using hχ.2 (e a).1⟩
        · exact ⟨0, by decide, by
            have := hχ.2 (σ (e a).1)
            rw [(hσp _).1] at this
            simpa [u] using this⟩
      · intro a₁ a₂ hne
        have hea : (e a₁).1 ≠ (e a₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
        have hesa : σ (e a₁).1 ≠ (e a₂).1 := fun h ↦ hne <| e.injective <| Subtype.ext <| by
          have hlt1 := (Finset.mem_filter.mp (e a₁).2).2
          have hlt2 := (Finset.mem_filter.mp (e a₂).2).2
          have : (e a₁).1 = σ (e a₂).1 := by rw [← h, (hσp _).1]
          omega
        have hesa' : (e a₁).1 ≠ σ (e a₂).1 := fun h ↦ hesa (by rw [h, (hσp _).1])
        have hssa : σ (e a₁).1 ≠ σ (e a₂).1 := fun h ↦ hea (σ.injective h)
        simp only [u, ↓reduceIte, Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨hdisj_i _ _ hea.symm hesa.symm,
            hdisj_i _ _ hesa.symm (by rw [(hσp _).1]; exact hea.symm)⟩,
          ⟨hdisj_i _ _ hesa'.symm hssa.symm,
            hdisj_i _ _ hssa.symm (by rw [(hσp _).1]; exact hesa'.symm)⟩⟩
    · refine funext fun i ↦ ?_
      by_cases hi : i ∈ Finset.univ.filter fun j : Fin (2 * t) ↦ j < σ j
      · obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
        have hceq : i = (e a).1 := congrArg Subtype.val ha.symm
        rw [hceq, mkGraphPairedTuple_apply_e]
        simp [u]
      · have hsi : σ i ∈ Finset.univ.filter fun j : Fin (2 * t) ↦ j < σ j := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hσp i).1]
          exact lt_of_le_of_ne (not_lt.mp (by simpa using hi)) (hσp i).2
        obtain ⟨a, ha⟩ := e.surjective ⟨σ i, hsi⟩
        have hceq : i = σ (e a).1 := by
          have := congrArg Subtype.val ha.symm; rw [← this, (hσp i).1]
        rw [hceq, mkGraphPairedTuple_apply_sigma_e hσ e]
        simp [u]
  · intro u hu
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset] at hu
    exact (integral_prod_mkGraphPairedTuple_eq p hσ e hu.2).symm

/-- Exact evaluation of the `graphPairedTuple` contribution to the `2t`-th central moment. -/
theorem sum_graphPairedTuple_integral_eq {W : Type*} (G₀ : SimpleGraph W) (n t : ℕ)
    (p : unitInterval) :
    (∑ χ ∈ graphPairedTuple G₀ n (2 * t),
        ∫ S, (∏ i : Fin (2 * t), subEdgeCentered p (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard n) p) =
      (#(fpfInvolutionFinset (2 * t)) : ℝ) *
        disjointPairProdSum (graphGoodTuple G₀ n 2)
          (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
          (fun y ↦ pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1))) t := by
  classical
  have hpart : graphPairedTuple G₀ n (2 * t) =
      (fpfInvolutionFinset (2 * t)).biUnion fun σ ↦
        (graphPairedTuple G₀ n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i)))) := by
    ext χ
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun hχ ↦ ?_, fun ⟨_, _, hχ, _⟩ ↦ hχ⟩
    obtain ⟨σ, ⟨hσ, hdj⟩, _⟩ := existsUnique_fpfInvolution_of_mem_graphPairedTuple hχ
    exact ⟨σ, hσ, hχ, hdj⟩
  have hdisj :
      Set.PairwiseDisjoint (fpfInvolutionFinset (2 * t) : Set (Equiv.Perm (Fin (2 * t))))
        fun σ ↦ (graphPairedTuple G₀ n (2 * t)).filter
          (fun χ ↦ ∀ i, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i)))) := by
    intro σ₁ h₁ σ₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro χ hc₁ hc₂
    rw [Finset.mem_filter] at hc₁ hc₂
    obtain ⟨σ, _, huniq⟩ := existsUnique_fpfInvolution_of_mem_graphPairedTuple hc₁.1
    exact hne ((huniq σ₁ ⟨h₁, hc₁.2⟩).trans (huniq σ₂ ⟨h₂, hc₂.2⟩).symm)
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ σ ∈ fpfInvolutionFinset (2 * t),
        ∑ χ ∈ (graphPairedTuple G₀ n (2 * t)).filter
            (fun χ ↦ ∀ i, ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ (σ i)))),
          ∫ S, (∏ i : Fin (2 * t), subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p
      = ∑ _σ ∈ fpfInvolutionFinset (2 * t),
          disjointPairProdSum (graphGoodTuple G₀ n 2)
            (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
            (fun y ↦ pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1))) t :=
        Finset.sum_congr rfl fun σ hσ ↦ sum_graphPairedTupleBySigma_integral_eq G₀ n t p hσ
    _ = (#(fpfInvolutionFinset (2 * t)) : ℝ) *
          disjointPairProdSum (graphGoodTuple G₀ n 2)
            (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
            (fun y ↦ pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1))) t := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem abs_centralMoment_graphSubCount_sub_paired_le {W : Type*} (G₀ : SimpleGraph W)
    (n k : ℕ) (p : unitInterval) :
    |centralMoment (graphSubCount n G₀) k (randIntSet (edgeCard n) p) -
        ∑ χ ∈ graphPairedTuple G₀ n k,
          ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p| ≤
      (#(graphNonPairedTuple G₀ n k) : ℝ) := by
  rw [centralMoment_graphSubCount_eq_sum]
  have hdiff :
      (∑ χ ∈ graphGoodTuple G₀ n k,
          ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p) -
        (∑ χ ∈ graphPairedTuple G₀ n k,
          ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p) =
        ∑ χ ∈ graphNonPairedTuple G₀ n k,
          ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p := by
    rw [← sum_graphPairedTuple_add_nonPaired G₀ n k]
    ring
  rw [hdiff]
  calc |∑ χ ∈ graphNonPairedTuple G₀ n k,
          ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p|
      ≤ ∑ χ ∈ graphNonPairedTuple G₀ n k,
          |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard n) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _χ ∈ graphNonPairedTuple G₀ n k, (1 : ℝ) :=
        Finset.sum_le_sum fun χ _ ↦
          abs_integral_prod_subEdgeCentered_le_one p (fun i ↦ subEdgeInt (χ i))
    _ = (#(graphNonPairedTuple G₀ n k) : ℝ) := by simp

end GraphMomentTuples

/-! ### 4. Distribution transfer to `bondMeasure` and `[0, 1]` subsequence reduction -/

section DistributionTransfer

/-- Transfer `TendstoInDistribution` for `stdRV (graphSubCount (σ i) G₀)` under `randIntSet`
to `stdRV (copyCount G₀)` under `(⊤ : SimpleGraph (Fin (σ i))).bondMeasure`. -/
theorem tendstoInDistribution_stdRV_copyCount_of_graphSubCount {ι : Type*} {l : Filter ι}
    {W : Type*} (G₀ : SimpleGraph W) (σ : ι → ℕ) (p : ℕ → unitInterval)
    (h : TendstoInDistribution
      (fun i ↦ stdRV (graphSubCount (σ i) G₀) (randIntSet (edgeCard (σ i)) (p (σ i))))
      l id (fun i ↦ randIntSet (edgeCard (σ i)) (p (σ i))) (gaussianReal 0 1)) :
    TendstoInDistribution
      (fun i ω ↦ stdRV
        (fun ω' ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω').copyCount G₀ : ℝ))
        ((⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i))) ω)
      l id (fun i ↦ (⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i))) (gaussianReal 0 1) := by
  have hcopy (i : ι) :
      (fun ω ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω).copyCount G₀ : ℝ)) =
        graphSubCount (σ i) G₀ ∘ edgeIntSet (σ i) := by
    ext ω
    exact copyCount_bondOpenGraph_eq_graphSubCount G₀ ω
  have hmeas_copy (i : ι) : Measurable
      (fun ω ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω).copyCount G₀ : ℝ)) := by
    rw [hcopy i]
    exact (measurable_graphSubCount (σ i) G₀).comp (measurable_edgeIntSet (σ i))
  have hstd_eq (i : ι) :
      stdRV (fun ω' ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω').copyCount G₀ : ℝ))
          ((⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i))) =
        stdRV (graphSubCount (σ i) G₀) (randIntSet (edgeCard (σ i)) (p (σ i))) ∘
          edgeIntSet (σ i) := by
    have hmap := map_edgeIntSet_bondMeasure (σ i) (p (σ i))
    have hmφ : Measurable (edgeIntSet (σ i)) := measurable_edgeIntSet (σ i)
    have hmg : Measurable (graphSubCount (σ i) G₀) := measurable_graphSubCount (σ i) G₀
    have hint_eq :
        (∫ ω, (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω).copyCount G₀ : ℝ)
          ∂((⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i)))) =
          ∫ S, graphSubCount (σ i) G₀ S ∂randIntSet (edgeCard (σ i)) (p (σ i)) := by
      rw [hcopy i, ← hmap]
      exact (integral_map hmφ.aemeasurable hmg.aestronglyMeasurable).symm
    have hvar_eq :
        Var[fun ω ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω).copyCount G₀ : ℝ);
          (⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i))] =
          Var[graphSubCount (σ i) G₀; randIntSet (edgeCard (σ i)) (p (σ i))] := by
      rw [hcopy i, ← hmap, variance_map hmg.aemeasurable hmφ.aemeasurable]
    ext ω
    rw [stdRV_def, Function.comp_apply, stdRV_def, hint_eq, hvar_eq, congrFun (hcopy i) ω,
      Function.comp_apply]
  refine ⟨fun i ↦ (measurable_stdRV (hmeas_copy i) _).aemeasurable, aemeasurable_id,
    h.tendsto.congr fun i ↦ Subtype.ext ?_⟩
  change Measure.map (stdRV (graphSubCount (σ i) G₀) (randIntSet (edgeCard (σ i)) (p (σ i))))
      (randIntSet (edgeCard (σ i)) (p (σ i))) =
    Measure.map (stdRV
        (fun ω' ↦ (((⊤ : SimpleGraph (Fin (σ i))).bondOpenGraph ω').copyCount G₀ : ℝ))
        ((⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i))))
      ((⊤ : SimpleGraph (Fin (σ i))).bondMeasure (p (σ i)))
  rw [hstd_eq i, ← Measure.map_map
    (measurable_stdRV (measurable_graphSubCount (σ i) G₀) _) (measurable_edgeIntSet (σ i)),
    map_edgeIntSet_bondMeasure]

/-- Method-of-moments criterion specialized to `stdRV (graphSubCount (ψ k) G₀)` under
`randIntSet (edgeCard (ψ k)) (p (ψ k))`. -/
theorem tendstoInDistribution_stdRV_graphSubCount_of_moment_goal {W : Type*}
    (G₀ : SimpleGraph W) (ψ : ℕ → ℕ) (p : ℕ → unitInterval)
    (hVar : ∀ᶠ k in atTop,
      0 < Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (hEven : ∀ t : ℕ,
      Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t)
          (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ t) atTop
        (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))))
    (hOdd : ∀ t : ℕ,
      Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t + 1)
          (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
        (Real.sqrt Var[graphSubCount (ψ k) G₀;
          randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ (2 * t + 1)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1) :=
  tendstoInDistribution_gaussianReal_of_moment_goal
    (fun k ↦ (measurable_graphSubCount (ψ k) G₀).aemeasurable)
    (fun _ ↦ Eventually.of_forall fun k ↦ integrable_graphSubCount_sub_pow G₀ (p (ψ k)))
    hVar hEven hOdd

private lemma exists_strictMono_subseq_comp {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ StrictMono (f ∘ θ) := by
  have hstep (k : ℕ) : ∃ m, k < m ∧ f k < f m := by
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (f k + 1))
    exact ⟨max A (k + 1), lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
      lt_of_lt_of_le (Nat.lt_succ_self (f k)) (hA _ (le_max_left _ _))⟩
  let next (k : ℕ) : ℕ := Classical.choose (hstep k)
  let θ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hθ_lt (n : ℕ) : θ n < θ (n + 1) := (Classical.choose_spec (hstep (θ n))).1
  have hf_lt (n : ℕ) : f (θ n) < f (θ (n + 1)) := (Classical.choose_spec (hstep (θ n))).2
  exact ⟨θ, strictMono_nat_of_lt_succ hθ_lt, strictMono_nat_of_lt_succ hf_lt⟩

/-- `[0, 1]`-compactness subsequence reduction for `stdRV (graphSubCount n G₀)` under
`randIntSet (edgeCard n) (p n)`. -/
theorem tendstoInDistribution_stdRV_graphSubCount_of_cases_Icc {W : Type*}
    (G₀ : SimpleGraph W) (p : ℕ → unitInterval)
    (hMid : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 a) →
      TendstoInDistribution
        (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
        atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1))
    (hOne : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1) →
      TendstoInDistribution
        (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
        atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1))
    (hZero : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0) →
      TendstoInDistribution
        (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
        atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1)) :
    TendstoInDistribution
      (fun n ↦ stdRV (graphSubCount n G₀) (randIntSet (edgeCard n) (p n)))
      atTop id (fun n ↦ randIntSet (edgeCard n) (p n)) (gaussianReal 0 1) := by
  refine ⟨fun n ↦ (measurable_stdRV (measurable_graphSubCount n G₀) _).aemeasurable,
    aemeasurable_id, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  have hmem : ∀ k, (p (ns k) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ (p (ns k)).2
  obtain ⟨a, ha, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  obtain ⟨θ, hθ_mono, hcomp_mono⟩ :=
    exists_strictMono_subseq_comp (hns.comp hψ_mono.tendsto_atTop)
  refine ⟨ψ ∘ θ, ?_⟩
  have hp_lim : Tendsto (fun k ↦ (p ((ns ∘ (ψ ∘ θ)) k) : ℝ)) atTop (𝓝 a) :=
    hψ_lim.comp hθ_mono.tendsto_atTop
  have hdist : TendstoInDistribution
      (fun k ↦ stdRV (graphSubCount ((ns ∘ (ψ ∘ θ)) k) G₀)
        (randIntSet (edgeCard ((ns ∘ (ψ ∘ θ)) k)) (p ((ns ∘ (ψ ∘ θ)) k))))
      atTop id
      (fun k ↦ randIntSet (edgeCard ((ns ∘ (ψ ∘ θ)) k)) (p ((ns ∘ (ψ ∘ θ)) k)))
      (gaussianReal 0 1) := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · exact hZero (ns ∘ (ψ ∘ θ)) hcomp_mono hp_lim
    · rcases eq_or_lt_of_le ha.2 with rfl | ha1
      · exact hOne (ns ∘ (ψ ∘ θ)) hcomp_mono hp_lim
      · exact hMid (ns ∘ (ψ ∘ θ)) hcomp_mono a ha0 ha1 hp_lim
  exact hdist.tendsto

end DistributionTransfer

end Papers.arxiv_2111_03526
