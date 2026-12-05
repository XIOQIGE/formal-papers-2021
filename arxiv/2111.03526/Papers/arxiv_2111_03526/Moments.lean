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

public import PaperLib.Probability.Combinatorics.SchwartzJanson
public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2111_03526.ProperCounting

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Solution Images, Binomial Random Sets, and Hypergraph Hitting Sets

Develops the foundational `[n]_p` random-subset and hypergraph-hitting-set machinery used across
the three regimes of Section 3 (`\label{sec:mainProofIf}`) and Section 4 of
`solutions-systems-draft_06.tex`:

1. **Solution images, binomial random subsets, and covariance**: `solImg`,
   `randIntSet`, `solSetInd`,
   `solSetCentered`, `typeSolCount`,
   `pairCov`, exact expectation of disjoint-support factor products, and
   `=ᵐ[randIntSet n p]` agreement between `typeSolCount` and the literal `Set.ncard` count of
   solutions inside `[n]_p`.
2. **Hypergraph hitting sets and complement moments**: `hitSetFinset`,
   `minHitSetCard`, the exact cylinder expansion of
   `𝔼[∏ i ∈ I, (1 - solSetInd (x i))]`, universal `Θ(q ^ τ)` bounds, and unique-minimum
   hitting-set bounds for `s`-milky ways (`q = 1 - p`).

## Main declarations

* `solImg`, `card_solImg_eq_card_parts`: finite image `{x j}` of a solution vector
  and its cardinality equality `#P.parts`.
* `randIntSet`, `solSetInd`,
  `solSetCentered`, `typeSolCount`, `pairCov`,
  `integral_prod_eq_prod_integral_of_factors_disjoint`,
  `integral_prod_solSetCentered_eq_zero_of_isolated`,
  `typeSolCount_ae_eq_ncard`: binomial set measure `[n]_p`, centered solution
  indicators, pairwise covariance, and disjoint-region integral factorization.
* `hitSetFinset`, `minHitSetCard`,
  `integral_prod_one_sub_solSetInd_eq_sum`,
  `integral_prod_one_sub_solSetInd_le`,
  `le_integral_prod_one_sub_solSetInd`,
  `integral_prod_one_sub_solSetInd_le_of_unique_min`: hypergraph hitting-set
  expansion and `O(q ^ s)` bounds for Case 2.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`:
* `\label{eq:kth_moment}` vanishing criterion:
  `integral_prod_solSetCentered_eq_zero_of_isolated`.
* `\label{eq:if_case2_moment_terms}`: `prod_solSetCentered_eq_neg_one_pow_mul`,
  `integral_prod_one_sub_solSetInd_eq_sum`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Matrix ProbabilityTheory

/-! ### 1. Solution images, binomial subsets `[n]_p`, and disjoint factorization -/


section SolutionImage

/-- Finite image `{x j | j : col}` of a vector `x : col → ℤ`. -/
def solImg {col : Type*} [Fintype col] (x : col → ℤ) : Finset ℤ :=
  Finset.univ.image x

theorem solImg_def {col : Type*} [Fintype col] (x : col → ℤ) :
    solImg x = Finset.univ.image x := rfl

@[simp, grind =]
theorem mem_solImg {col : Type*} [Fintype col] {x : col → ℤ} {z : ℤ} :
    z ∈ solImg x ↔ ∃ j, x j = z := by
  simp [solImg_def]

theorem solImg_subset_intInterval {col : Type*} [Fintype col] {x : col → ℤ} {n : ℕ} :
    (solImg x : Set ℤ) ⊆ (intInterval n : Set ℤ) ↔ ∀ j, 1 ≤ x j ∧ x j ≤ (n : ℤ) := by
  simp only [Set.subset_def, Finset.mem_coe, mem_solImg, mem_intInterval]
  exact ⟨fun h j ↦ h (x j) ⟨j, rfl⟩, fun h _ ⟨j, hj⟩ ↦ hj ▸ h j⟩

theorem solImg_subset_intInterval_finset {col : Type*} [Fintype col] {x : col → ℤ} {n : ℕ} :
    solImg x ⊆ intInterval n ↔ ∀ j, 1 ≤ x j ∧ x j ≤ (n : ℤ) :=
  (Finset.coe_subset.symm).trans solImg_subset_intInterval

theorem card_solImg_le {col : Type*} [Fintype col] (x : col → ℤ) :
    #(solImg x) ≤ Fintype.card col := by
  simpa [solImg_def] using Finset.card_image_le (f := x) (s := Finset.univ)

theorem card_solImg_eq_of_injective {col : Type*} [Fintype col] {x : col → ℤ}
    (hx : Function.Injective x) : #(solImg x) = Fintype.card col := by
  rw [solImg_def, Finset.card_image_of_injective Finset.univ hx, Finset.card_univ]

theorem solImg_nonempty {col : Type*} [Fintype col] [Nonempty col] (x : col → ℤ) :
    (solImg x).Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty col›
  exact ⟨x j, mem_solImg.mpr ⟨j, rfl⟩⟩

/-- For any vector `x : Fin m → ℤ` with induced partition `P = solFinpartition x`, the distinct
coordinate image `solImg x` has cardinality `#P.parts`. -/
theorem card_solImg_eq_card_parts {m : ℕ} {x : Fin m → ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} (hx : solFinpartition x = P) :
    #(solImg x) = #P.parts := by
  let y : Fin #P.parts → ℤ := fun k ↦ x (partRepsEmb P k)
  have hy_inj : Function.Injective y := by
    intro k₁ k₂ h
    have hmem : partRepsEmb P k₂ ∈ partByIndex P k₁ := by
      rw [partByIndex_def P]
      exact (mem_part_iff_of_solFinpartition_eq hx).mpr h
    exact (indexOf_eq_iff.mpr hmem).symm.trans (indexOf_partRepsEmb k₂)
  have himg : solImg x = solImg y := by
    ext z
    simp only [mem_solImg, y]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨indexOf P j, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨partRepsEmb P k, hk⟩⟩
    have hmem : j ∈ P.part (partRepsEmb P (indexOf P j)) := by
      rw [← partByIndex_def P]; exact mem_partByIndex_indexOf P j
    rw [← hj]
    exact (mem_part_iff_of_solFinpartition_eq hx).mp hmem
  rw [himg, card_solImg_eq_of_injective hy_inj, Fintype.card_fin]

theorem card_solImg_eq_card_parts_of_mem_typeSolFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {P : Finpartition (Finset.univ : Finset (Fin m))} {b : Fin r → ℤ} {n : ℕ} {x : Fin m → ℤ}
    (hx : x ∈ typeSolFinset A {P} b n) : #(solImg x) = #P.parts :=
  card_solImg_eq_card_parts (Finset.mem_singleton.mp (mem_typeSolFinset.mp hx).2.1)

end SolutionImage


section RandomIntSet

/-- Binomial random subset `[n]_p` of `intInterval n = {1, ..., n}` inside `Set ℤ`. -/
noncomputable def randIntSet (n : ℕ) (p : unitInterval) : Measure (Set ℤ) :=
  setBer((intInterval n : Set ℤ), p)

theorem randIntSet_def (n : ℕ) (p : unitInterval) :
    randIntSet n p = setBer((intInterval n : Set ℤ), p) := rfl

/-- `randIntSet n p` is a probability measure on `Set ℤ`. -/
instance instIsProbabilityMeasureRandIntSet (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (randIntSet n p) := by
  rw [randIntSet_def]
  infer_instance

/-- Indicator random variable `𝕀_x` for `{x j | j} ⊆ S`. -/
noncomputable def solSetInd {col : Type*} [Fintype col] (x : col → ℤ) (S : Set ℤ) : ℝ :=
  subsetIndicator (solImg x) S

theorem solSetInd_def {col : Type*} [Fintype col] (x : col → ℤ) (S : Set ℤ) :
    solSetInd x S = subsetIndicator (solImg x) S := rfl

@[simp, grind =]
theorem solSetInd_of_subset {col : Type*} [Fintype col] {x : col → ℤ} {S : Set ℤ}
    (h : (solImg x : Set ℤ) ⊆ S) : solSetInd x S = 1 :=
  subsetIndicator_of_subset h

@[simp, grind =]
theorem solSetInd_of_not_subset {col : Type*} [Fintype col] {x : col → ℤ} {S : Set ℤ}
    (h : ¬ ((solImg x : Set ℤ) ⊆ S)) : solSetInd x S = 0 :=
  subsetIndicator_of_not_subset h

theorem solSetInd_nonneg {col : Type*} [Fintype col] (x : col → ℤ) (S : Set ℤ) :
    0 ≤ solSetInd x S :=
  subsetIndicator_nonneg (solImg x) S

theorem solSetInd_le_one {col : Type*} [Fintype col] (x : col → ℤ) (S : Set ℤ) :
    solSetInd x S ≤ 1 :=
  subsetIndicator_le_one (solImg x) S

theorem abs_solSetInd_le_one {col : Type*} [Fintype col] (x : col → ℤ) (S : Set ℤ) :
    |solSetInd x S| ≤ 1 := by
  rw [abs_of_nonneg (solSetInd_nonneg x S)]
  exact solSetInd_le_one x S

@[fun_prop]
theorem measurable_solSetInd {col : Type*} [Fintype col] (x : col → ℤ) :
    Measurable (solSetInd x) :=
  measurable_subsetIndicator (solImg x)

theorem solSetInd_inter_eq_of_subset {col : Type*} [Fintype col] {x : col → ℤ} {V : Set ℤ}
    (hV : (solImg x : Set ℤ) ⊆ V) (S : Set ℤ) :
    solSetInd x (S ∩ V) = solSetInd x S := by
  by_cases hS : (solImg x : Set ℤ) ⊆ S
  · rw [solSetInd_of_subset (Set.subset_inter hS hV), solSetInd_of_subset hS]
  · rw [solSetInd_of_not_subset (fun h ↦ hS (h.trans Set.inter_subset_left)),
      solSetInd_of_not_subset hS]

/-- Expectation `∫ solSetInd x ∂randIntSet n p = p ^ #(solImg x)` when `x` takes values in `[n]`. -/
theorem integral_solSetInd {col : Type*} [Fintype col] {n : ℕ} (p : unitInterval) {x : col → ℤ}
    (hx : (solImg x : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, solSetInd x S ∂randIntSet n p = (p : ℝ) ^ #(solImg x) := by
  rw [randIntSet_def]
  exact integral_subsetIndicator_setBernoulli p hx

theorem prod_solSetInd_eq_subsetIndicator_biUnion {ι col : Type*} [Fintype col] (I : Finset ι)
    (x : ι → col → ℤ) (S : Set ℤ) :
    (∏ i ∈ I, solSetInd (x i) S) = subsetIndicator (I.biUnion fun i ↦ solImg (x i)) S := by
  classical
  have hsub : ((I.biUnion fun i ↦ solImg (x i) : Finset ℤ) : Set ℤ) ⊆ S ↔
      ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ S := by
    simp only [Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]
  by_cases h : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ S
  · rw [subsetIndicator_of_subset (hsub.mpr h)]
    exact Finset.prod_eq_one fun i hi ↦ solSetInd_of_subset (h i hi)
  · push Not at h
    obtain ⟨i₀, hi₀I, hi₀S⟩ := h
    rw [subsetIndicator_of_not_subset (fun hs ↦ hi₀S (hsub.mp hs i₀ hi₀I))]
    exact Finset.prod_eq_zero hi₀I (solSetInd_of_not_subset hi₀S)

/-- Joint expectation `𝔼[∏ i ∈ I, 𝕀_{x_i}] = p ^ #⋃_{i ∈ I} {x_i}` for solutions in `[n]`. -/
theorem integral_prod_solSetInd {ι col : Type*} [Fintype col] {n : ℕ} (p : unitInterval)
    (I : Finset ι) {x : ι → col → ℤ}
    (hx : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, (∏ i ∈ I, solSetInd (x i) S) ∂randIntSet n p =
      (p : ℝ) ^ #(I.biUnion fun i ↦ solImg (x i)) := by
  simp_rw [prod_solSetInd_eq_subsetIndicator_biUnion]
  rw [randIntSet_def]
  refine integral_subsetIndicator_setBernoulli p ?_
  simp only [Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]
  exact hx

/-- Centered solution indicator `solSetInd x S - p ^ #(solImg x)`. -/
noncomputable def solSetCentered {col : Type*} [Fintype col] (p : unitInterval)
    (x : col → ℤ) (S : Set ℤ) : ℝ :=
  solSetInd x S - (p : ℝ) ^ #(solImg x)

theorem solSetCentered_def {col : Type*} [Fintype col] (p : unitInterval) (x : col → ℤ)
    (S : Set ℤ) :
    solSetCentered p x S = solSetInd x S - (p : ℝ) ^ #(solImg x) := rfl

@[fun_prop]
theorem measurable_solSetCentered {col : Type*} [Fintype col] (p : unitInterval) (x : col → ℤ) :
    Measurable (solSetCentered p x) :=
  (measurable_solSetInd x).sub measurable_const

theorem abs_solSetCentered_le_one {col : Type*} [Fintype col] (p : unitInterval) (x : col → ℤ)
    (S : Set ℤ) : |solSetCentered p x S| ≤ 1 := by
  have h1 := solSetInd_nonneg x S
  have h2 := solSetInd_le_one x S
  have hp0 : 0 ≤ (p : ℝ) ^ #(solImg x) := pow_nonneg p.2.1 _
  have hp1 : (p : ℝ) ^ #(solImg x) ≤ 1 := pow_le_one₀ p.2.1 p.2.2
  rw [solSetCentered_def, abs_le]
  constructor <;> linarith

theorem memLp_solSetCentered {col : Type*} [Fintype col] {n : ℕ} (p : unitInterval) (x : col → ℤ)
    (q : ℝ≥0∞) : MemLp (solSetCentered p x) q (randIntSet n p) :=
  MemLp.of_bound (measurable_solSetCentered p x).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ by simpa [Real.norm_eq_abs] using abs_solSetCentered_le_one p x S)

theorem memLp_prod_solSetCentered {ι col : Type*} [Fintype col] {n : ℕ} (p : unitInterval)
    (I : Finset ι) (x : ι → col → ℤ) (q : ℝ≥0∞) :
    MemLp (fun S ↦ ∏ i ∈ I, solSetCentered p (x i) S) q (randIntSet n p) := by
  refine MemLp.of_bound ?_ 1 (ae_of_all _ fun S ↦ ?_)
  · exact (Finset.measurable_prod I fun i _ ↦
      measurable_solSetCentered p (x i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun i _ ↦ abs_solSetCentered_le_one p (x i) S

/-- Centered indicators have mean `0` under `randIntSet n p` when `solImg x ⊆ [n]`. -/
theorem integral_solSetCentered {col : Type*} [Fintype col] {n : ℕ} (p : unitInterval)
    {x : col → ℤ} (hx : (solImg x : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, solSetCentered p x S ∂randIntSet n p = 0 := by
  simp_rw [solSetCentered_def]
  have hint : Integrable (solSetInd x) (randIntSet n p) :=
    Integrable.of_bound (measurable_solSetInd x).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by simpa [Real.norm_eq_abs] using abs_solSetInd_le_one x S)
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_solSetInd p hx, sub_self]

theorem solSetCentered_inter_eq_of_subset {col : Type*} [Fintype col] (p : unitInterval)
    {x : col → ℤ} {V : Set ℤ} (hV : (solImg x : Set ℤ) ⊆ V) (S : Set ℤ) :
    solSetCentered p x (S ∩ V) = solSetCentered p x S := by
  simp only [solSetCentered_def, solSetInd_inter_eq_of_subset hV]

/-- Complementation rewrite of a product of centered indicators for Case 2 (`a = 1`). -/
theorem prod_solSetCentered_eq_neg_one_pow_mul {k : ℕ} {col : Type*} [Fintype col]
    (p : unitInterval) (x : Fin k → col → ℤ) (S : Set ℤ) :
    (∏ i : Fin k, solSetCentered p (x i) S) =
      (-1 : ℝ) ^ k *
        ∏ i : Fin k, ((1 - solSetInd (x i) S) - (1 - (p : ℝ) ^ #(solImg (x i)))) := by
  calc ∏ i : Fin k, solSetCentered p (x i) S
      = ∏ i : Fin k,
          (-1 : ℝ) * ((1 - solSetInd (x i) S) - (1 - (p : ℝ) ^ #(solImg (x i)))) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [solSetCentered_def]; ring
    _ = (-1 : ℝ) ^ k *
          ∏ i : Fin k, ((1 - solSetInd (x i) S) - (1 - (p : ℝ) ^ #(solImg (x i)))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact factorization of `𝔼[∏ a ∈ s, f a]` under `randIntSet n p` when the measurable factors
`f a` depend only on pairwise disjoint subsets `V a ⊆ ℤ`. -/
theorem integral_prod_eq_prod_integral_of_factors_disjoint {α : Type*}
    {n : ℕ} (p : unitInterval) (s : Finset α) (V : α → Set ℤ)
    (hV : (s : Set α).PairwiseDisjoint V) (f : α → Set ℤ → ℝ)
    (hf_meas : ∀ a ∈ s, Measurable (f a))
    (hf_supp : ∀ a ∈ s, ∀ S, f a S = f a (S ∩ V a)) :
    ∫ S, (∏ a ∈ s, f a S) ∂randIntSet n p = ∏ a ∈ s, ∫ S, f a S ∂randIntSet n p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have ha_s : a ∈ insert a s' := Finset.mem_insert_self a s'
    have hs'_sub : s' ⊆ insert a s' := Finset.subset_insert a s'
    have hdj_W : Disjoint (V a) (⋃ b ∈ s', V b) := by
      refine Set.disjoint_iUnion₂_right.mpr fun b hb ↦ ?_
      exact hV ha_s (hs'_sub hb) (fun h ↦ ha (h ▸ hb))
    have hind : IndepFun (f a) (fun S ↦ ∏ b ∈ s', f b S) (randIntSet n p) := by
      let W₁ := V a
      let W₂ := ⋃ b ∈ s', V b
      let g₂ : Set ℤ → ℝ := fun T ↦ ∏ b ∈ s', f b T
      have h1 : f a = f a ∘ fun S ↦ S ∩ W₁ := funext fun S ↦ hf_supp a ha_s S
      have h2 : (fun S ↦ ∏ b ∈ s', f b S) = g₂ ∘ fun S ↦ S ∩ W₂ := by
        ext S
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        have hsub : V b ⊆ W₂ := Set.subset_biUnion_of_mem hb
        calc f b S = f b (S ∩ V b) := hf_supp b (hs'_sub hb) S
          _ = f b ((S ∩ W₂) ∩ V b) := by
              rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hsub]
          _ = f b (S ∩ W₂) := (hf_supp b (hs'_sub hb) (S ∩ W₂)).symm
      rw [h1, h2]
      refine (indepFun_inter_setBernoulli (intInterval n : Set ℤ) p hdj_W).comp
        (hf_meas a ha_s) (Finset.measurable_prod s' fun b hb ↦ hf_meas b (hs'_sub hb))
    have hmul : (fun S ↦ ∏ b ∈ insert a s', f b S) = fun S ↦ f a S * ∏ b ∈ s', f b S := by
      ext S; exact Finset.prod_insert ha
    rw [hmul, hind.integral_fun_mul_eq_mul_integral (hf_meas a ha_s).aestronglyMeasurable
      (Finset.measurable_prod s' fun b hb ↦ hf_meas b (hs'_sub hb)).aestronglyMeasurable,
      Finset.prod_insert ha,
      ih (hV.subset hs'_sub) (fun b hb ↦ hf_meas b (hs'_sub hb))
        (fun b hb ↦ hf_supp b (hs'_sub hb))]

/-- Any `k`-tuple containing a coordinate `i₀` disjoint from all others has centered product
expectation `0` (`\label{eq:kth_moment}` vanishing criterion). -/
theorem integral_prod_solSetCentered_eq_zero_of_isolated {ι col : Type*}
    [Fintype col] {n : ℕ} (p : unitInterval) (I : Finset ι) {x : ι → col → ℤ} {i₀ : ι}
    (hi₀ : i₀ ∈ I) (hx₀ : (solImg (x i₀) : Set ℤ) ⊆ (intInterval n : Set ℤ))
    (hdisj : ∀ j ∈ I, j ≠ i₀ → Disjoint (solImg (x i₀)) (solImg (x j))) :
    ∫ S, (∏ i ∈ I, solSetCentered p (x i) S) ∂randIntSet n p = 0 := by
  classical
  let V₁ : Set ℤ := (solImg (x i₀) : Set ℤ)
  let V₂ : Set ℤ := ((I.erase i₀).biUnion (fun j ↦ solImg (x j)) : Set ℤ)
  have hdj : Disjoint V₁ V₂ := by
    dsimp only [V₁, V₂]
    rw [Finset.coe_biUnion, Set.disjoint_iUnion₂_right]
    intro j hj
    rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hj
    exact Finset.disjoint_coe.mpr (hdisj j hj.1 hj.2)
  have hind : IndepFun (solSetCentered p (x i₀))
      (fun S ↦ ∏ j ∈ I.erase i₀, solSetCentered p (x j) S) (randIntSet n p) := by
    let g₂ : Set ℤ → ℝ := fun T ↦ ∏ j ∈ I.erase i₀, solSetCentered p (x j) T
    have h1 : solSetCentered p (x i₀) = solSetCentered p (x i₀) ∘ fun S ↦ S ∩ V₁ :=
      funext fun S ↦ (solSetCentered_inter_eq_of_subset p Set.Subset.rfl S).symm
    have h2 : (fun S ↦ ∏ j ∈ I.erase i₀, solSetCentered p (x j) S) = g₂ ∘ fun S ↦ S ∩ V₂ := by
      ext S
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjV : (solImg (x j) : Set ℤ) ⊆ V₂ := by
        simpa [V₂] using Finset.coe_subset.mpr
          (Finset.subset_biUnion_of_mem (fun j ↦ solImg (x j)) hj)
      exact (solSetCentered_inter_eq_of_subset p hjV S).symm
    rw [h1, h2]
    exact (indepFun_inter_setBernoulli (intInterval n : Set ℤ) p hdj).comp
      (measurable_solSetCentered p (x i₀))
      (Finset.measurable_prod _ fun j _ ↦ measurable_solSetCentered p (x j))
  have hprod : (fun S ↦ ∏ i ∈ I, solSetCentered p (x i) S) =
      fun S ↦ solSetCentered p (x i₀) S * ∏ j ∈ I.erase i₀, solSetCentered p (x j) S := by
    ext S; rw [← Finset.mul_prod_erase I (fun i ↦ solSetCentered p (x i) S) hi₀]
  rw [hprod, hind.integral_fun_mul_eq_mul_integral
    (measurable_solSetCentered p (x i₀)).aestronglyMeasurable
    (Finset.measurable_prod _ fun j _ ↦ measurable_solSetCentered p (x j)).aestronglyMeasurable,
    integral_solSetCentered p hx₀, zero_mul]

/-- Pairwise covariance `Cov(𝕀_A, 𝕀_B) = p ^ #(A ∪ B) - p ^ (#A + #B)` under `randIntSet n p`. -/
noncomputable def pairCov (p : unitInterval) (A B : Finset ℤ) : ℝ :=
  (p : ℝ) ^ #(A ∪ B) - (p : ℝ) ^ (#A + #B)

theorem pairCov_def (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B = (p : ℝ) ^ #(A ∪ B) - (p : ℝ) ^ (#A + #B) := rfl

theorem pairCov_comm (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B = pairCov p B A := by
  simp only [pairCov_def, Finset.union_comm, add_comm]

theorem pairCov_eq_pow_mul_one_sub (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B = (p : ℝ) ^ #(A ∪ B) * (1 - (p : ℝ) ^ #(A ∩ B)) := by
  have hcard : #(A ∪ B) + #(A ∩ B) = #A + #B := Finset.card_union_add_card_inter A B
  rw [pairCov_def, mul_one_sub, ← pow_add, hcard]

theorem pairCov_nonneg (p : unitInterval) (A B : Finset ℤ) : 0 ≤ pairCov p A B := by
  rw [pairCov_eq_pow_mul_one_sub]
  exact mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))

theorem pairCov_le_pow_union (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B ≤ (p : ℝ) ^ #(A ∪ B) := by
  rw [pairCov_def]
  exact sub_le_self _ (pow_nonneg p.2.1 _)

theorem pairCov_le_one (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B ≤ 1 :=
  (pairCov_le_pow_union p A B).trans (pow_le_one₀ p.2.1 p.2.2)

theorem pairCov_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {A B : Finset ℤ} (hAB : ¬ Disjoint A B) :
    0 < pairCov p A B := by
  rw [pairCov_eq_pow_mul_one_sub]
  have hinter : 0 < #(A ∩ B) := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro h
    exact hAB (Finset.disjoint_iff_inter_eq_empty.mpr h)
  exact mul_pos (pow_pos hp0 _) (sub_pos.mpr (pow_lt_one₀ hp0.le hp1 hinter.ne'))

theorem one_sub_pow_le_nat_mul_one_sub (p : unitInterval) (a : ℕ) :
    1 - (p : ℝ) ^ a ≤ (a : ℝ) * (1 - (p : ℝ)) := by
  have hgeom : (1 - (p : ℝ)) * ∑ i ∈ Finset.range a, (p : ℝ) ^ i = 1 - (p : ℝ) ^ a := by
    have h := mul_geom_sum (p : ℝ) a
    linarith
  have hsum : ∑ i ∈ Finset.range a, (p : ℝ) ^ i ≤ (a : ℝ) := by
    calc ∑ i ∈ Finset.range a, (p : ℝ) ^ i
        ≤ ∑ _i ∈ Finset.range a, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ p.2.1 p.2.2
      _ = (a : ℝ) := by simp
  rw [← hgeom, mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr p.2.2)

theorem pairCov_le_card_inter_mul_one_sub (p : unitInterval) (A B : Finset ℤ) :
    pairCov p A B ≤ (#(A ∩ B) : ℝ) * (1 - (p : ℝ)) := by
  rw [pairCov_eq_pow_mul_one_sub]
  calc (p : ℝ) ^ #(A ∪ B) * (1 - (p : ℝ) ^ #(A ∩ B))
      ≤ 1 * (1 - (p : ℝ) ^ #(A ∩ B)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2)
          (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))
    _ = 1 - (p : ℝ) ^ #(A ∩ B) := one_mul _
    _ ≤ (#(A ∩ B) : ℝ) * (1 - (p : ℝ)) := one_sub_pow_le_nat_mul_one_sub p #(A ∩ B)

theorem pow_mul_one_sub_le_pairCov (p : unitInterval) {A B : Finset ℤ} (hAB : ¬ Disjoint A B) :
    (p : ℝ) ^ (#A + #B - 1) * (1 - (p : ℝ)) ≤ pairCov p A B := by
  rw [pairCov_eq_pow_mul_one_sub]
  have hinter : 1 ≤ #(A ∩ B) := by
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, ← Finset.not_disjoint_iff_nonempty_inter]
    exact hAB
  have hp_inter : (p : ℝ) ^ #(A ∩ B) ≤ (p : ℝ) := by
    simpa only [pow_one] using pow_le_pow_of_le_one p.2.1 p.2.2 hinter
  have h1p : 1 - (p : ℝ) ≤ 1 - (p : ℝ) ^ #(A ∩ B) := sub_le_sub_left hp_inter 1
  have hcard : #(A ∪ B) ≤ #A + #B - 1 := by
    have h := Finset.card_union_add_card_inter A B
    omega
  have hp_le : (p : ℝ) ^ (#A + #B - 1) ≤ (p : ℝ) ^ #(A ∪ B) :=
    pow_le_pow_of_le_one p.2.1 p.2.2 hcard
  exact mul_le_mul hp_le h1p (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 _)

/-- Covariance of two centered solution indicators equals `pairCov p (solImg x) (solImg y)`. -/
theorem integral_solSetCentered_mul_solSetCentered {col₁ col₂ : Type*} [Fintype col₁]
    [Fintype col₂] {n : ℕ} (p : unitInterval) {x : col₁ → ℤ} {y : col₂ → ℤ}
    (hx : (solImg x : Set ℤ) ⊆ (intInterval n : Set ℤ))
    (hy : (solImg y : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, solSetCentered p x S * solSetCentered p y S ∂randIntSet n p =
      pairCov p (solImg x) (solImg y) := by
  let sx := solImg x
  let sy := solImg y
  have hprod_ind : ∀ S, solSetInd x S * solSetInd y S = subsetIndicator (sx ∪ sy) S := by
    intro S
    by_cases h1 : (sx : Set ℤ) ⊆ S <;> by_cases h2 : (sy : Set ℤ) ⊆ S
    · have hu : ((sx ∪ sy : Finset ℤ) : Set ℤ) ⊆ S := by
        rw [Finset.coe_union]; exact Set.union_subset h1 h2
      rw [solSetInd_of_subset h1, solSetInd_of_subset h2, subsetIndicator_of_subset hu, one_mul]
    · have hu : ¬ ((sx ∪ sy : Finset ℤ) : Set ℤ) ⊆ S := fun h ↦
        h2 (Set.Subset.trans (by rw [Finset.coe_union]; exact Set.subset_union_right) h)
      rw [solSetInd_of_subset h1, solSetInd_of_not_subset h2, subsetIndicator_of_not_subset hu,
        mul_zero]
    · have hu : ¬ ((sx ∪ sy : Finset ℤ) : Set ℤ) ⊆ S := fun h ↦
        h1 (Set.Subset.trans (by rw [Finset.coe_union]; exact Set.subset_union_left) h)
      rw [solSetInd_of_not_subset h1, subsetIndicator_of_not_subset hu, zero_mul]
    · have hu : ¬ ((sx ∪ sy : Finset ℤ) : Set ℤ) ⊆ S := fun h ↦
        h1 (Set.Subset.trans (by rw [Finset.coe_union]; exact Set.subset_union_left) h)
      rw [solSetInd_of_not_subset h1, subsetIndicator_of_not_subset hu, zero_mul]
  have hint_x : Integrable (solSetInd x) (randIntSet n p) :=
    Integrable.of_bound (measurable_solSetInd x).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by simpa [Real.norm_eq_abs] using abs_solSetInd_le_one x S)
  have hint_y : Integrable (solSetInd y) (randIntSet n p) :=
    Integrable.of_bound (measurable_solSetInd y).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by simpa [Real.norm_eq_abs] using abs_solSetInd_le_one y S)
  have hint_xy : Integrable (fun S ↦ solSetInd x S * solSetInd y S) (randIntSet n p) :=
    Integrable.of_bound
      ((measurable_solSetInd x).mul (measurable_solSetInd y)).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by
        rw [hprod_ind S, Real.norm_eq_abs, abs_of_nonneg (subsetIndicator_nonneg _ _)]
        exact subsetIndicator_le_one _ _)
  have hexpand (S : Set ℤ) : solSetCentered p x S * solSetCentered p y S =
      solSetInd x S * solSetInd y S - (p : ℝ) ^ #sy * solSetInd x S -
        (p : ℝ) ^ #sx * solSetInd y S + (p : ℝ) ^ (#sx + #sy) := by
    rw [solSetCentered_def, solSetCentered_def, pow_add]; ring
  have hint1 : Integrable (fun S ↦ solSetInd x S * solSetInd y S - (p : ℝ) ^ #sy * solSetInd x S)
      (randIntSet n p) :=
    hint_xy.sub (hint_x.const_mul _)
  have hint2 : Integrable (fun S ↦ solSetInd x S * solSetInd y S - (p : ℝ) ^ #sy * solSetInd x S -
      (p : ℝ) ^ #sx * solSetInd y S) (randIntSet n p) :=
    hint1.sub (hint_y.const_mul _)
  simp_rw [hexpand]
  rw [integral_add hint2 (integrable_const _),
    integral_sub hint1 (hint_y.const_mul _),
    integral_sub hint_xy (hint_x.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_solSetInd p hx, integral_solSetInd p hy]
  have hu : ∫ S, solSetInd x S * solSetInd y S ∂randIntSet n p = (p : ℝ) ^ #(sx ∪ sy) := by
    simp_rw [hprod_ind]
    rw [randIntSet_def]
    exact integral_subsetIndicator_setBernoulli p
      (by rw [Finset.coe_union]; exact Set.union_subset hx hy)
  rw [hu, pairCov_def, pow_add]
  ring

/-- Type-`Pset` solution counting random variable `∑ x ∈ typeSolFinset, solSetInd x` on `Set ℤ`. -/
noncomputable def typeSolCount {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (S : Set ℤ) : ℝ :=
  ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S

theorem typeSolCount_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (S : Set ℤ) :
    typeSolCount A Pset b n S = ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S := rfl

@[fun_prop]
theorem measurable_typeSolCount {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    Measurable (typeSolCount A Pset b n) := by
  rw [show typeSolCount A Pset b n = fun S ↦ ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S from rfl]
  exact Finset.measurable_sum _ fun x _ ↦ measurable_solSetInd x

theorem memLp_typeSolCount {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (p : unitInterval) (q : ℝ≥0∞) :
    MemLp (typeSolCount A Pset b n) q (randIntSet n p) := by
  refine MemLp.of_bound (measurable_typeSolCount A Pset b n).aestronglyMeasurable
    (#(typeSolFinset A Pset b n) : ℝ) (ae_of_all _ fun S ↦ ?_)
  rw [typeSolCount_def, Real.norm_eq_abs]
  calc |∑ x ∈ typeSolFinset A Pset b n, solSetInd x S|
      ≤ ∑ x ∈ typeSolFinset A Pset b n, |solSetInd x S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ typeSolFinset A Pset b n, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ abs_solSetInd_le_one x S
    _ = #(typeSolFinset A Pset b n) := by simp

/-- Almost-everywhere equality between `typeSolCount` and the literal `Set.ncard` count of
type-`Pset` solutions contained in the random subset `S ∼ [n]_p`. -/
theorem typeSolCount_ae_eq_ncard {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (p : unitInterval) :
    typeSolCount A Pset b n =ᵐ[randIntSet n p]
      fun S ↦ ({x ∈ typeSolSet A Pset b | ∀ j, x j ∈ S}.ncard : ℝ) := by
  rw [randIntSet_def]
  filter_upwards [setBernoulli_ae_subset] with S hSn
  classical
  have hset : {x ∈ typeSolSet A Pset b | ∀ j, x j ∈ S} =
      ((typeSolFinset A Pset b n).filter (fun x ↦ (solImg x : Set ℤ) ⊆ S) : Set (Fin m → ℤ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_typeSolSet,
      mem_typeSolFinset, Set.subset_def, mem_solImg]
    constructor
    · rintro ⟨⟨hx0, hxP⟩, hxS⟩
      refine ⟨⟨hx0, hxP, fun j ↦ mem_intInterval.mp (Finset.mem_coe.mp (hSn (hxS j)))⟩, ?_⟩
      rintro z ⟨j, rfl⟩; exact hxS j
    · rintro ⟨⟨hx0, hxP, _⟩, hxS⟩
      exact ⟨⟨hx0, hxP⟩, fun j ↦ hxS (x j) ⟨j, rfl⟩⟩
  rw [hset, Set.ncard_coe_finset, typeSolCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (solImg x : Set ℤ) ⊆ S <;> simp [hx]

theorem integral_typeSolCount {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (p : unitInterval) :
    ∫ S, typeSolCount A Pset b n S ∂randIntSet n p =
      ∑ x ∈ typeSolFinset A Pset b n, (p : ℝ) ^ #(solImg x) := by
  rw [show typeSolCount A Pset b n = fun S ↦ ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S from rfl]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x hx ↦ integral_solSetInd p ?_
    exact solImg_subset_intInterval.mpr (mem_typeSolFinset.mp hx).2.2
  · intro x _
    exact Integrable.of_bound (measurable_solSetInd x).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by simpa [Real.norm_eq_abs] using abs_solSetInd_le_one x S)

theorem integrable_typeSolCount_sub_pow {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n k : ℕ)
    (p : unitInterval) :
    Integrable (fun S ↦ (typeSolCount A Pset b n S -
      ∫ T, typeSolCount A Pset b n T ∂randIntSet n p) ^ k) (randIntSet n p) := by
  refine Integrable.of_bound
    (((measurable_typeSolCount A Pset b n).sub measurable_const).pow_const k).aestronglyMeasurable
    ((2 * (#(typeSolFinset A Pset b n) : ℝ)) ^ k) (ae_of_all _ fun S ↦ ?_)
  have hle : |typeSolCount A Pset b n S| ≤ #(typeSolFinset A Pset b n) := by
    rw [typeSolCount_def]
    calc |∑ x ∈ typeSolFinset A Pset b n, solSetInd x S|
        ≤ ∑ x ∈ typeSolFinset A Pset b n, |solSetInd x S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ typeSolFinset A Pset b n, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ abs_solSetInd_le_one x S
      _ = #(typeSolFinset A Pset b n) := by simp
  have hint_le : |∫ T, typeSolCount A Pset b n T ∂randIntSet n p| ≤
      #(typeSolFinset A Pset b n) := by
    rw [integral_typeSolCount]
    calc |∑ x ∈ typeSolFinset A Pset b n, (p : ℝ) ^ #(solImg x)|
        ≤ ∑ x ∈ typeSolFinset A Pset b n, |(p : ℝ) ^ #(solImg x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ typeSolFinset A Pset b n, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_of_nonneg (pow_nonneg p.2.1 _)]; exact pow_le_one₀ p.2.1 p.2.2
      _ = #(typeSolFinset A Pset b n) := by simp
  have hsub : |typeSolCount A Pset b n S - ∫ T, typeSolCount A Pset b n T ∂randIntSet n p| ≤
      2 * (#(typeSolFinset A Pset b n) : ℝ) := by
    calc |typeSolCount A Pset b n S - ∫ T, typeSolCount A Pset b n T ∂randIntSet n p|
        ≤ |typeSolCount A Pset b n S| + |∫ T, typeSolCount A Pset b n T ∂randIntSet n p| :=
          abs_sub _ _
      _ ≤ #(typeSolFinset A Pset b n) + #(typeSolFinset A Pset b n) := add_le_add hle hint_le
      _ = 2 * (#(typeSolFinset A Pset b n) : ℝ) := by ring
  simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hsub k

theorem typeSolCount_sub_integral {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ)
    (p : unitInterval) (S : Set ℤ) :
    typeSolCount A Pset b n S - ∫ T, typeSolCount A Pset b n T ∂randIntSet n p =
      ∑ x ∈ typeSolFinset A Pset b n, solSetCentered p x S := by
  rw [typeSolCount_def, integral_typeSolCount, ← Finset.sum_sub_distrib]
  rfl

end RandomIntSet

/-! ### 2. Hypergraph hitting sets and complement moments for Case 2 -/

section HypergraphHittingSets

/-- Finset of hitting sets `H ⊆ ⋃_{i ∈ I} E i` meeting every `E i` for `i ∈ I`. -/
def hitSetFinset {ι : Type*} (E : ι → Finset ℤ) (I : Finset ι) : Finset (Finset ℤ) :=
  (I.biUnion E).powerset.filter fun H ↦ ∀ i ∈ I, ¬ Disjoint H (E i)

theorem hitSetFinset_def {ι : Type*} (E : ι → Finset ℤ) (I : Finset ι) :
    hitSetFinset E I = (I.biUnion E).powerset.filter fun H ↦ ∀ i ∈ I, ¬ Disjoint H (E i) := rfl

@[simp, grind =]
theorem mem_hitSetFinset {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι} {H : Finset ℤ} :
    H ∈ hitSetFinset E I ↔ H ⊆ I.biUnion E ∧ ∀ i ∈ I, ¬ Disjoint H (E i) := by
  simp [hitSetFinset_def]

theorem biUnion_mem_hitSetFinset {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    (hE : ∀ i ∈ I, (E i).Nonempty) :
    I.biUnion E ∈ hitSetFinset E I := by
  refine mem_hitSetFinset.mpr ⟨Finset.Subset.rfl, fun i hi hdj ↦ ?_⟩
  obtain ⟨z, hz⟩ := hE i hi
  exact Finset.disjoint_left.mp hdj (Finset.mem_biUnion.mpr ⟨i, hi, hz⟩) hz

theorem nonempty_hitSetFinset {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    (hE : ∀ i ∈ I, (E i).Nonempty) :
    (hitSetFinset E I).Nonempty :=
  ⟨_, biUnion_mem_hitSetFinset hE⟩

/-- Minimum size `τ(H)` of a hitting set in `hitSetFinset E I`. -/
noncomputable def minHitSetCard {ι : Type*} (E : ι → Finset ℤ) (I : Finset ι) : ℕ :=
  sInf (Finset.card '' (hitSetFinset E I : Set (Finset ℤ)))

theorem minHitSetCard_def {ι : Type*} (E : ι → Finset ℤ) (I : Finset ι) :
    minHitSetCard E I = sInf (Finset.card '' (hitSetFinset E I : Set (Finset ℤ))) := rfl

theorem exists_card_eq_minHitSetCard {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    (hne : (hitSetFinset E I).Nonempty) :
    ∃ H ∈ hitSetFinset E I, #H = minHitSetCard E I := by
  have hmem : minHitSetCard E I ∈ (Finset.image Finset.card (hitSetFinset E I) : Set ℕ) := by
    rw [minHitSetCard_def, ← Finset.coe_image]
    exact Nat.sInf_mem (hne.image Finset.card).to_set
  rw [Finset.mem_coe, Finset.mem_image] at hmem
  exact hmem

theorem minHitSetCard_le_card {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    {H : Finset ℤ} (hH : H ∈ hitSetFinset E I) :
    minHitSetCard E I ≤ #H :=
  Nat.sInf_le ⟨H, hH, rfl⟩

theorem minHitSetCard_le_card_biUnion {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    (hE : ∀ i ∈ I, (E i).Nonempty) :
    minHitSetCard E I ≤ #(I.biUnion E) :=
  minHitSetCard_le_card (biUnion_mem_hitSetFinset hE)

theorem minHitSetCard_pos {ι : Type*} {E : ι → Finset ℤ} {I : Finset ι}
    (hI : I.Nonempty) (hE : ∀ i ∈ I, (E i).Nonempty) :
    0 < minHitSetCard E I := by
  obtain ⟨H, hH, hcard⟩ := exists_card_eq_minHitSetCard (nonempty_hitSetFinset hE)
  rw [← hcard, Finset.card_pos]
  obtain ⟨i, hi⟩ := hI
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  exact (mem_hitSetFinset.mp hH).2 i hi (by rw [h0]; exact Finset.disjoint_empty_left _)

theorem minHitSetCard_mono {ι : Type*} {E : ι → Finset ℤ} {I₁ I₂ : Finset ι}
    (hI : I₁ ⊆ I₂) (hE : ∀ i ∈ I₂, (E i).Nonempty) :
    minHitSetCard E I₁ ≤ minHitSetCard E I₂ := by
  obtain ⟨H₂, hH₂, hcard₂⟩ := exists_card_eq_minHitSetCard (nonempty_hitSetFinset hE)
  have hH₁ : H₂ ∩ (I₁.biUnion E) ∈ hitSetFinset E I₁ := by
    refine mem_hitSetFinset.mpr ⟨Finset.inter_subset_right, fun i hi hdj ↦ ?_⟩
    obtain ⟨z, hzH₂, hzi⟩ := Finset.not_disjoint_iff.mp ((mem_hitSetFinset.mp hH₂).2 i (hI hi))
    exact Finset.disjoint_left.mp hdj
      (Finset.mem_inter.mpr ⟨hzH₂, Finset.mem_biUnion.mpr ⟨i, hi, hzi⟩⟩) hzi
  calc minHitSetCard E I₁ ≤ #(H₂ ∩ (I₁.biUnion E)) := minHitSetCard_le_card hH₁
    _ ≤ #H₂ := Finset.card_le_card Finset.inter_subset_left
    _ = minHitSetCard E I₂ := hcard₂

theorem minHitSetCard_le_card_add {ι : Type*} [DecidableEq ι] {E : ι → Finset ℤ}
    {I J : Finset ι} (hJI : J ⊆ I) (hE : ∀ i ∈ I, (E i).Nonempty) :
    minHitSetCard E I ≤ minHitSetCard E J + #(I \ J) := by
  obtain ⟨H₀, hH₀, hcard₀⟩ := exists_card_eq_minHitSetCard
    (nonempty_hitSetFinset fun j hj ↦ hE j (hJI hj))
  choose v hv using fun i : ↥(I \ J) ↦ hE i.1 (Finset.mem_sdiff.mp i.2).1
  let H₁ : Finset ℤ := H₀ ∪ (Finset.univ : Finset ↥(I \ J)).image v
  have hH₁ : H₁ ∈ hitSetFinset E I := by
    refine mem_hitSetFinset.mpr ⟨Finset.union_subset ?_ ?_, fun i hi ↦ ?_⟩
    · exact (mem_hitSetFinset.mp hH₀).1.trans (Finset.biUnion_subset_biUnion_of_subset_left E hJI)
    · rw [Finset.image_subset_iff]
      rintro ⟨i, hii⟩ _
      exact (Finset.subset_biUnion_of_mem E (Finset.mem_sdiff.mp hii).1) (hv ⟨i, hii⟩)
    · by_cases hiJ : i ∈ J
      · exact fun hdj ↦ (mem_hitSetFinset.mp hH₀).2 i hiJ (hdj.mono_left Finset.subset_union_left)
      · have hii : i ∈ I \ J := Finset.mem_sdiff.mpr ⟨hi, hiJ⟩
        exact Finset.not_disjoint_iff.mpr ⟨v ⟨i, hii⟩,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, hii⟩, Finset.mem_univ _, rfl⟩),
          hv ⟨i, hii⟩⟩
  calc minHitSetCard E I ≤ #H₁ := minHitSetCard_le_card hH₁
    _ ≤ #H₀ + #((Finset.univ : Finset ↥(I \ J)).image v) := Finset.card_union_le _ _
    _ ≤ minHitSetCard E J + #(I \ J) := by
        have hle : #((Finset.univ : Finset ↥(I \ J)).image v) ≤ #(I \ J) := by
          calc #((Finset.univ : Finset ↥(I \ J)).image v)
              ≤ #(Finset.univ : Finset ↥(I \ J)) := Finset.card_image_le
            _ = #(I \ J) := by rw [Finset.card_univ, Fintype.card_coe]
        omega

/-- Exact cylinder-partition formula for the complement-product expectation
`𝔼[∏ i ∈ I, (1 - subsetIndicator (E i))]` under `randIntSet n p`. -/
theorem integral_prod_one_sub_subsetIndicator_eq_sum {ι : Type*} {n : ℕ} (p : unitInterval)
    (I : Finset ι) (E : ι → Finset ℤ)
    (hE : ∀ i ∈ I, (E i : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, (∏ i ∈ I, (1 - subsetIndicator (E i) S)) ∂randIntSet n p =
      ∑ H ∈ hitSetFinset E I,
        (p : ℝ) ^ #(I.biUnion E \ H) * (1 - (p : ℝ)) ^ #H := by
  classical
  let V : Finset ℤ := I.biUnion E
  let A : Set (Set ℤ) := {S : Set ℤ | ∀ i ∈ I, ¬ ((E i : Set ℤ) ⊆ S)}
  let P (H : Finset ℤ) : Set (Set ℤ) :=
    {S : Set ℤ | ((V \ H : Finset ℤ) : Set ℤ) ⊆ S ∧ Disjoint (H : Set ℤ) S}
  have hV_sub : (V : Set ℤ) ⊆ (intInterval n : Set ℤ) := by
    simp only [V, Finset.coe_biUnion, Set.iUnion_subset_iff, Finset.mem_coe]; exact hE
  have hprod_ind : (fun S : Set ℤ ↦ ∏ i ∈ I, (1 - subsetIndicator (E i) S)) =
      A.indicator (1 : Set ℤ → ℝ) := by
    ext S
    by_cases hS : ∀ i ∈ I, ¬ ((E i : Set ℤ) ⊆ S)
    · have hA : S ∈ A := hS
      rw [Set.indicator_of_mem hA, Pi.one_apply]
      exact Finset.prod_eq_one fun i hi ↦ by rw [subsetIndicator_of_not_subset (hS i hi), sub_zero]
    · push Not at hS
      obtain ⟨i₀, hi₀, hi₀S⟩ := hS
      have hA : S ∉ A := fun h ↦ h i₀ hi₀ hi₀S
      rw [Set.indicator_of_notMem hA]
      exact Finset.prod_eq_zero hi₀ (by rw [subsetIndicator_of_subset hi₀S, sub_self])
  have hA_eq : A = ⋃ H ∈ hitSetFinset E I, P H := by
    ext S
    simp only [A, P, Set.mem_iUnion, Set.mem_ofPred_eq, mem_hitSetFinset, exists_prop]
    constructor
    · intro hS
      let H : Finset ℤ := V.filter (· ∉ S)
      refine ⟨H, ⟨Finset.filter_subset _ _, fun i hi hdj ↦ ?_⟩, ?_, ?_⟩
      · obtain ⟨z, hzE, hzS⟩ := Set.not_subset.mp (hS i hi)
        exact Finset.disjoint_left.mp hdj
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hzE⟩, hzS⟩) hzE
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hz
        by_contra hnz
        exact hz.2 ⟨hz.1, hnz⟩
      · rw [Set.disjoint_left]
        intro z hzH
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hzH)).2
    · rintro ⟨H, ⟨_, hHE⟩, _, hHS⟩ i hi hES
      obtain ⟨z, hzH, hzE⟩ := Finset.not_disjoint_iff.mp (hHE i hi)
      exact Set.disjoint_left.mp hHS (Finset.mem_coe.mpr hzH) (hES (Finset.mem_coe.mpr hzE))
  have hmA : MeasurableSet A := by
    rw [hA_eq]
    refine Finset.measurableSet_biUnion _ fun H _ ↦ ?_
    exact (measurableSet_subset_finset (V \ H)).inter (measurableSet_disjoint_finset H)
  have hdisj : Set.PairwiseDisjoint (hitSetFinset E I : Set (Finset ℤ)) P := by
    intro H₁ hH₁ H₂ hH₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro S h1 h2
    apply hne
    ext z
    constructor <;> intro hz
    · by_contra hz2
      have hmem : z ∈ V \ H₂ := Finset.mem_sdiff.mpr ⟨(mem_hitSetFinset.mp hH₁).1 hz, hz2⟩
      exact Set.disjoint_left.mp h1.2 (Finset.mem_coe.mpr hz) (h2.1 (Finset.mem_coe.mpr hmem))
    · by_contra hz1
      have hmem : z ∈ V \ H₁ := Finset.mem_sdiff.mpr ⟨(mem_hitSetFinset.mp hH₂).1 hz, hz1⟩
      exact Set.disjoint_left.mp h2.2 (Finset.mem_coe.mpr hz) (h1.1 (Finset.mem_coe.mpr hmem))
  rw [hprod_ind, integral_indicator_one hmA, randIntSet_def, hA_eq,
    measureReal_biUnion_finset hdisj fun H _ ↦
      (measurableSet_subset_finset (V \ H)).inter (measurableSet_disjoint_finset H)]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hHV : (H : Set ℤ) ⊆ (intInterval n : Set ℤ) :=
    (Finset.coe_subset.mpr (mem_hitSetFinset.mp hH).1).trans hV_sub
  have hVHV : ((V \ H : Finset ℤ) : Set ℤ) ⊆ (intInterval n : Set ℤ) :=
    (Finset.coe_subset.mpr Finset.sdiff_subset).trans hV_sub
  exact setBernoulli_real_subset_inter_disjoint_finset p hVHV hHV disjoint_sdiff_self_left

theorem integral_prod_one_sub_solSetInd_eq_sum {ι col : Type*} [Fintype col] {n : ℕ}
    (p : unitInterval) (I : Finset ι) (x : ι → col → ℤ)
    (hx : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, (∏ i ∈ I, (1 - solSetInd (x i) S)) ∂randIntSet n p =
      ∑ H ∈ hitSetFinset (fun i ↦ solImg (x i)) I,
        (p : ℝ) ^ #(I.biUnion (fun i ↦ solImg (x i)) \ H) * (1 - (p : ℝ)) ^ #H :=
  integral_prod_one_sub_subsetIndicator_eq_sum p I (fun i ↦ solImg (x i)) hx

/-- Universal `O(q ^ τ)` upper bound on `𝔼[∏ i ∈ I, (1 - solSetInd (x i))]`. -/
theorem integral_prod_one_sub_solSetInd_le {ι col : Type*} [Fintype col] {n : ℕ}
    (p : unitInterval) (I : Finset ι) (x : ι → col → ℤ)
    (hx : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    ∫ S, (∏ i ∈ I, (1 - solSetInd (x i) S)) ∂randIntSet n p ≤
      (2 : ℝ) ^ #(I.biUnion fun i ↦ solImg (x i)) *
        (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I := by
  rw [integral_prod_one_sub_solSetInd_eq_sum p I x hx]
  let V := I.biUnion fun i ↦ solImg (x i)
  have hle : ∑ H ∈ hitSetFinset (fun i ↦ solImg (x i)) I,
        (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H ≤
      ∑ _H ∈ hitSetFinset (fun i ↦ solImg (x i)) I,
        (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I := by
    refine Finset.sum_le_sum fun H hH ↦ ?_
    have hq : (1 - (p : ℝ)) ^ #H ≤ (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I :=
      pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) (minHitSetCard_le_card hH)
    calc (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H
        ≤ 1 * (1 - (p : ℝ)) ^ #H :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2)
            (pow_nonneg (sub_nonneg.mpr p.2.2) _)
      _ = (1 - (p : ℝ)) ^ #H := one_mul _
      _ ≤ (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I := hq
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hcard : #(hitSetFinset (fun i ↦ solImg (x i)) I) ≤ 2 ^ #V := by
    calc #(hitSetFinset (fun i ↦ solImg (x i)) I)
        ≤ #V.powerset := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ #V := Finset.card_powerset V
  exact_mod_cast hcard

/-- Universal `Ω(q ^ τ)` lower bound on `𝔼[∏ i ∈ I, (1 - solSetInd (x i))]`. -/
theorem le_integral_prod_one_sub_solSetInd {ι col : Type*} [Fintype col] [Nonempty col]
    {n : ℕ} (p : unitInterval) (I : Finset ι) (x : ι → col → ℤ)
    (hx : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ (intInterval n : Set ℤ)) :
    (p : ℝ) ^ #(I.biUnion fun i ↦ solImg (x i)) *
        (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I ≤
      ∫ S, (∏ i ∈ I, (1 - solSetInd (x i) S)) ∂randIntSet n p := by
  rw [integral_prod_one_sub_solSetInd_eq_sum p I x hx]
  obtain ⟨H₀, hH₀, hcard₀⟩ := exists_card_eq_minHitSetCard
    (nonempty_hitSetFinset fun i _ ↦ solImg_nonempty (x i))
  let V := I.biUnion fun i ↦ solImg (x i)
  have hsingle := Finset.single_le_sum (f := fun H ↦ (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H)
    (fun H _ ↦ mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)) hH₀
  have hp_le : (p : ℝ) ^ #V ≤ (p : ℝ) ^ #(V \ H₀) :=
    pow_le_pow_of_le_one p.2.1 p.2.2 (Finset.card_le_card Finset.sdiff_subset)
  calc (p : ℝ) ^ #V * (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ solImg (x i)) I
      ≤ (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ #H₀ := by
        rw [hcard₀]; exact mul_le_mul_of_nonneg_right hp_le (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    _ ≤ ∑ H ∈ hitSetFinset (fun i ↦ solImg (x i)) I,
          (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H := hsingle

/-- Refined `q ^ s + O(q ^ (s + 1))` upper bound when `H₀` is the unique minimum hitting set of
size `s` (used for `s`-milky ways in Case 2). -/
theorem integral_prod_one_sub_solSetInd_le_of_unique_min {ι col : Type*} [Fintype col]
    {n : ℕ} (p : unitInterval) (I : Finset ι) (x : ι → col → ℤ)
    (hx : ∀ i ∈ I, (solImg (x i) : Set ℤ) ⊆ (intInterval n : Set ℤ))
    {H₀ : Finset ℤ} {s : ℕ} (hH₀ : H₀ ∈ hitSetFinset (fun i ↦ solImg (x i)) I) (hs : #H₀ = s)
    (huniq : ∀ H ∈ hitSetFinset (fun i ↦ solImg (x i)) I, H ≠ H₀ → s + 1 ≤ #H) :
    ∫ S, (∏ i ∈ I, (1 - solSetInd (x i) S)) ∂randIntSet n p ≤
      (1 - (p : ℝ)) ^ s +
        (2 : ℝ) ^ #(I.biUnion fun i ↦ solImg (x i)) * (1 - (p : ℝ)) ^ (s + 1) := by
  rw [integral_prod_one_sub_solSetInd_eq_sum p I x hx]
  let V := I.biUnion fun i ↦ solImg (x i)
  let F := hitSetFinset (fun i ↦ solImg (x i)) I
  rw [← Finset.add_sum_erase F (fun H ↦ (p : ℝ) ^ #(V \ H) * (1 - (p : ℝ)) ^ #H) hH₀]
  have hmain : (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ #H₀ ≤ (1 - (p : ℝ)) ^ s := by
    rw [hs]
    calc (p : ℝ) ^ #(V \ H₀) * (1 - (p : ℝ)) ^ s
        ≤ 1 * (1 - (p : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ p.2.1 p.2.2) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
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

end HypergraphHittingSets

end Papers.arxiv_2111_03526
