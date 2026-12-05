module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.ParisiDefs
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Generalized Gibbs Measure and Parisi Potential Properties

Combinatorial coordinate decompositions, boundedness and joint continuity of the Parisi
potentials, construction of the generalized Gibbs probability measure `G^T(m)` and its Markov
kernels `K^T_k`, and step-wise relative entropy identities.

## Main declarations

- `prefixPSet_eq_biUnion_levelSet`, `measurePreserving_coordSplitMeasurableEquiv`,
  `measurePreserving_patchCoord`: chain prefix partitions and product-measure splitting.
- `abs_parisiPhi_le`, `continuous_parisiPhi_joint`, `continuous_parisiPhi`,
  `continuous_parisiPhiZero`, `continuous_parisiFunctional`,
  `continuous_normalizedParisiFunctional`, `parisiPhi_eq_of_eqOn_prefixPSet`,
  `parisiPhi_zero_const`, `parisiPhiZero_eq_parisiPhi`: analytical properties of `\phi^T_k`.
- `integral_gibbsStepDensity_eq_one`, `gibbsStepKernel`, `isProbabilityMeasure_gibbsRawMeasure`,
  `gibbsMeasure`, `gibbsPrefixMarginal`, `stepKL`, `stepKL_eq_ofReal`,
  `klDiv_gibbs_eq_sum_stepKL`, `stepKL_eq_klDiv_marginal_compProd`: Gibbs measure & KL identities.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: Parisi recursion `\label{def_phik}`, Parisi functional `\label{func_Par}`.
- Section 4: generalized Gibbs measure `\label{G_meas}` and marginals `\label{G_marginal_P}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Combinatorial splitting and coordinate decompositions -/

section Splitting

theorem prefixPSet_mono {n : ℕ} (T : Chain n) {k l : Fin (n + 1)} (hkl : k ≤ l) :
    prefixPSet T k ⊆ prefixPSet T l := fun _ hJ ↦
  mem_prefixPSet.2 ((mem_prefixPSet.1 hJ).trans (T.strictMono.monotone hkl))

theorem levelSet_subset_prefixPSet_succ {n : ℕ} (T : Chain n) (k : Fin n) :
    levelSet T k ⊆ prefixPSet T k.succ := fun _ hJ ↦ mem_prefixPSet.2 (mem_levelSet.1 hJ).1

theorem prefixPSet_eq_biUnion_levelSet {n : ℕ} (T : Chain n) (k : Fin (n + 1)) :
    prefixPSet T k = (Finset.univ.filter fun j : Fin n ↦ j.1 < k.1).biUnion (levelSet T) := by
  ext J; simp only [mem_prefixPSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun hJ ↦ ?_, fun ⟨j, hjk, hj⟩ ↦ (mem_levelSet.1 hj).1.trans
    (T.strictMono.monotone (Fin.le_def.2 (by simpa [Fin.val_succ] using hjk)))⟩
  obtain ⟨j, hj, _⟩ := exists_unique_mem_levelSet T J
  refine ⟨j, ?_, hj⟩; by_contra hnot
  exact (mem_levelSet.1 hj).2 (hJ.trans (T.strictMono.monotone
    (Fin.le_def.2 (by simpa [Fin.val_castSucc] using not_lt.1 hnot))))

theorem disjoint_prefixPSet_levelSet_of_le {n : ℕ} (T : Chain n) {k : Fin (n + 1)} {j : Fin n}
    (hkj : k.1 ≤ j.1) : Disjoint (prefixPSet T k) (levelSet T j) :=
  Disjoint.mono_left (prefixPSet_mono T (Fin.le_def.2 (by simpa [Fin.val_castSucc] using hkj)))
    (disjoint_prefixPSet_levelSet T j)

theorem biUnion_levelSet_univ {n : ℕ} (T : Chain n) :
    (Finset.univ : Finset (Fin n)).biUnion (levelSet T) = Finset.univ := by
  have h := prefixPSet_eq_biUnion_levelSet T (Fin.last n)
  rw [prefixPSet_last, show (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) =
    Finset.univ from Finset.filter_eq_self.2 fun j _ ↦ by simp] at h; exact h.symm

/-- Canonical restriction of coordinates from `C : Finset ι` to `B ⊆ C`. -/
def subCoordProj {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C) (y : C → S) : B → S :=
  fun i ↦ y ⟨i.1, hBC i.2⟩

theorem subCoordProj_def {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C) :
    subCoordProj (S := S) hBC = fun y i ↦ y ⟨i.1, hBC i.2⟩ := by rfl

@[simp]
theorem subCoordProj_apply {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C) (y : C → S) (i : B) :
    subCoordProj hBC y i = y ⟨i.1, hBC i.2⟩ := by rfl

theorem continuous_subCoordProj {ι S : Type*} [TopologicalSpace S] {B C : Finset ι}
    (hBC : B ⊆ C) : Continuous (subCoordProj (S := S) hBC) :=
  continuous_pi fun i ↦ continuous_apply (⟨i.1, hBC i.2⟩ : C)

theorem measurable_subCoordProj {ι S : Type*} [MeasurableSpace S] {B C : Finset ι}
    (hBC : B ⊆ C) : Measurable (subCoordProj (S := S) hBC) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, hBC i.2⟩ : C)

theorem subCoordProj_comp_coordProj {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C) (x : ι → S) :
    subCoordProj hBC (coordProj C x) = coordProj B x := by ext i; simp [subCoordProj_apply]

theorem patchCoord_eq_coordSplitEquiv_symm {ι S : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (x : ι → S) (y : B → S) :
    patchCoord B x y = (coordSplitEquiv B).symm (y, coordProj Bᶜ x) := by
  ext i; by_cases hi : i ∈ B <;> simp [hi]

private theorem measurable_patchCoord {ι S : Type*} [MeasurableSpace S] (B : Finset ι) :
    Measurable (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_; by_cases hi : i ∈ B
  · rw [show (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2 i) =
        (fun q : B → S ↦ q ⟨i, hi⟩) ∘ Prod.snd from funext fun p ↦ patchCoord_apply_mem p.1 p.2 hi]
    exact (measurable_pi_apply (⟨i, hi⟩ : B)).comp measurable_snd
  · rw [show (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2 i) =
        (fun q : ι → S ↦ q i) ∘ Prod.fst from funext fun p ↦ patchCoord_apply_not_mem p.1 p.2 hi]
    exact (measurable_pi_apply i).comp measurable_fst

private theorem measurable_patchCoord_snd {ι S : Type*} [MeasurableSpace S]
    (B : Finset ι) (x : ι → S) : Measurable (patchCoord B x) :=
  (measurable_patchCoord B).comp (measurable_const.prodMk measurable_id)

@[simp]
theorem coordProj_patchCoord_eq_self {ι S : Type*} {B : Finset ι} (x : ι → S) (y : B → S) :
    coordProj B (patchCoord B x y) = y := by ext i; simp [i.2]

theorem coordProj_patchCoord_of_disjoint {ι S : Type*} {B C : Finset ι} (hCB : Disjoint C B)
    (x : ι → S) (y : B → S) : coordProj C (patchCoord B x y) = coordProj C x := by
  ext i; simp [Finset.disjoint_left.1 hCB i.2]

theorem coordProj_patchCoord_of_subset {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C)
    (x : ι → S) (y : C → S) : coordProj B (patchCoord C x y) = subCoordProj hBC y := by
  ext i; simp [hBC i.2]

theorem patchCoord_coordProj {ι S : Type*} {B : Finset ι} (x : ι → S) :
    patchCoord B x (coordProj B x) = x := by
  classical
  ext i; by_cases hi : i ∈ B <;> simp [hi]

theorem patchCoord_eqOn_union {ι S : Type*} [DecidableEq ι] {B C : Finset ι} {x x' : ι → S}
    (y : B → S) (h : coordProj C x = coordProj C x') :
    coordProj (C ∪ B) (patchCoord B x y) = coordProj (C ∪ B) (patchCoord B x' y) := by
  ext i; by_cases hiB : i.1 ∈ B
  · simp [hiB]
  · have hix := congr_fun h ⟨i.1, (Finset.mem_union.1 i.2).resolve_right hiB⟩
    simp only [coordProj_apply] at hix; simp [hiB, hix]

/-- Equivalence splitting `prefixPSet T k.succ → S` into
`(prefixPSet T k.castSucc → S) × (levelSet T k → S)`. -/
def prefixSuccEquiv {n : ℕ} {S : Type*} (T : Chain n) (k : Fin n) :
    ((prefixPSet T k.castSucc → S) × (levelSet T k → S)) ≃ (prefixPSet T k.succ → S) where
  toFun p i := if hi : i.1 ∈ prefixPSet T k.castSucc then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, (Finset.mem_union.1 ((prefixPSet_succ T k) ▸ i.2)).resolve_left hi⟩
  invFun w := (subCoordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)) w,
    subCoordProj (levelSet_subset_prefixPSet_succ T k) w)
  left_inv p := by
    ext i
    · dsimp [subCoordProj]; exact dite_eq_left_iff.mpr fun h ↦ absurd i.2 h
    · have hi := Finset.disjoint_right.1 (disjoint_prefixPSet_levelSet T k) i.2
      dsimp [subCoordProj]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hi
  right_inv w := by ext i; dsimp; split_ifs <;> rfl

theorem prefixSuccEquiv_apply_mem {n : ℕ} {S : Type*} (T : Chain n) (k : Fin n)
    (p : (prefixPSet T k.castSucc → S) × (levelSet T k → S))
    {i : prefixPSet T k.succ} (hi : i.1 ∈ prefixPSet T k.castSucc) :
    prefixSuccEquiv T k p i = p.1 ⟨i.1, hi⟩ := by
  simp only [prefixSuccEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]

theorem prefixSuccEquiv_apply_not_mem {n : ℕ} {S : Type*} (T : Chain n) (k : Fin n)
    (p : (prefixPSet T k.castSucc → S) × (levelSet T k → S))
    {i : prefixPSet T k.succ} (hi : i.1 ∉ prefixPSet T k.castSucc) (hi2 : i.1 ∈ levelSet T k) :
    prefixSuccEquiv T k p i = p.2 ⟨i.1, hi2⟩ := by
  simp only [prefixSuccEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]

/-- Measurable equivalence version of `prefixSuccEquiv`. -/
def prefixSuccMeasurableEquiv {n : ℕ} {S : Type*} [MeasurableSpace S] (T : Chain n)
    (k : Fin n) :
    ((prefixPSet T k.castSucc → S) × (levelSet T k → S)) ≃ᵐ (prefixPSet T k.succ → S) where
  toEquiv := prefixSuccEquiv T k
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_; by_cases hi : i.1 ∈ prefixPSet T k.castSucc
    · rw [show (fun p : (prefixPSet T k.castSucc → S) × (levelSet T k → S) ↦
          prefixSuccEquiv T k p i) = (fun q : prefixPSet T k.castSucc → S ↦ q ⟨i.1, hi⟩) ∘
          Prod.fst from funext fun p ↦ prefixSuccEquiv_apply_mem T k p hi]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : prefixPSet T k.castSucc)).comp measurable_fst
    · have hi2 : i.1 ∈ levelSet T k :=
        (Finset.mem_union.1 ((prefixPSet_succ T k) ▸ i.2)).resolve_left hi
      rw [show (fun p : (prefixPSet T k.castSucc → S) × (levelSet T k → S) ↦
          prefixSuccEquiv T k p i) = (fun q : levelSet T k → S ↦ q ⟨i.1, hi2⟩) ∘ Prod.snd
          from funext fun p ↦ prefixSuccEquiv_apply_not_mem T k p hi hi2]
      exact (measurable_pi_apply (⟨i.1, hi2⟩ : levelSet T k)).comp measurable_snd
  measurable_invFun := (measurable_subCoordProj _).prodMk (measurable_subCoordProj _)

@[simp]
theorem prefixSuccMeasurableEquiv_apply {n : ℕ} {S : Type*} [MeasurableSpace S] (T : Chain n)
    (k : Fin n) (p : (prefixPSet T k.castSucc → S) × (levelSet T k → S)) :
    prefixSuccMeasurableEquiv T k p = prefixSuccEquiv T k p := by rfl

theorem patchCoord_prefixSuccEquiv {n : ℕ} {S : Type*} (T : Chain n) (k : Fin n)
    (x : PSet n → S) (u : prefixPSet T k.castSucc → S) (v : levelSet T k → S) :
    patchCoord (prefixPSet T k.succ) x (prefixSuccEquiv T k (u, v)) =
      patchCoord (levelSet T k) (patchCoord (prefixPSet T k.castSucc) x u) v := by
  ext J; by_cases hJ1 : J ∈ prefixPSet T k.castSucc
  · rw [patchCoord_apply_mem _ _ (prefixPSet_mono T (Fin.castSucc_le_succ k) hJ1),
      patchCoord_apply_not_mem _ _ (Finset.disjoint_left.1 (disjoint_prefixPSet_levelSet T k) hJ1),
      patchCoord_apply_mem _ _ hJ1, prefixSuccEquiv_apply_mem T k _ hJ1]
  · by_cases hJ2 : J ∈ levelSet T k
    · rw [patchCoord_apply_mem _ _ (levelSet_subset_prefixPSet_succ T k hJ2),
        patchCoord_apply_mem _ _ hJ2, prefixSuccEquiv_apply_not_mem T k _ hJ1 hJ2]
    · have hJs : J ∉ prefixPSet T k.succ := by
        rw [prefixPSet_succ, Finset.mem_union]; exact not_or.2 ⟨hJ1, hJ2⟩
      rw [patchCoord_apply_not_mem _ _ hJs, patchCoord_apply_not_mem _ _ hJ2,
        patchCoord_apply_not_mem _ _ hJ1]

private theorem coordSplit_measurePreserving {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n)) :
    MeasurePreserving (coordSplitMeasurableEquiv B) (productPSet μ : Measure (PSet n → S))
      ((Measure.pi fun i : B ↦ (μ i.1 : Measure S)).prod
        (Measure.pi fun j : ↥Bᶜ ↦ (μ j.1 : Measure S))) := by
  rw [toMeasure_productPSet]
  let e := (coordSplitMeasurableEquiv (S := S) B).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have hpre : e ⁻¹' Set.pi Set.univ s =
      (Set.univ.pi fun i : B ↦ s i.1) ×ˢ (Set.univ.pi fun j : ↥Bᶜ ↦ s j.1) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, e, coordSplitMeasurableEquiv_symm_apply]
    refine ⟨fun hp ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ J ↦ ?_⟩
    · simpa [coordSplitEquiv_symm_apply_mem B _ i.2] using hp i.1
    · simpa [coordSplitEquiv_symm_apply_not_mem B _ (Finset.mem_compl.1 j.2)] using hp j.1
    · by_cases hJ : J ∈ B
      · simpa [coordSplitEquiv_symm_apply_mem B _ hJ] using hu ⟨J, hJ⟩
      · simpa [coordSplitEquiv_symm_apply_not_mem B _ hJ] using hv ⟨J, Finset.mem_compl.2 hJ⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← B.prod_mul_prod_compl (fun J ↦ (μ J : Measure S) (s J)),
    ← Finset.prod_coe_sort B, ← Finset.prod_coe_sort Bᶜ]

theorem toMeasure_marginal_productPSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n)) :
    (marginal (productPSet μ) B : Measure (B → S)) =
      Measure.pi fun i : B ↦ (μ i.1 : Measure S) := by
  have hcomp : (Prod.fst ∘ ⇑(coordSplitMeasurableEquiv B)) = coordProj (S := S) B := by
    ext x i; simp [coordProj_apply, coordSplitMeasurableEquiv_apply]
  rw [toMeasure_marginal, ← hcomp, (measurePreserving_fst.comp
    (coordSplit_measurePreserving μ B)).map_eq]

theorem measurePreserving_coordSplitMeasurableEquiv {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n)) :
    MeasurePreserving (coordSplitMeasurableEquiv B) (productPSet μ : Measure (PSet n → S))
      ((marginal (productPSet μ) B : Measure (B → S)).prod
        (marginal (productPSet μ) Bᶜ : Measure (↥Bᶜ → S))) := by
  rw [toMeasure_marginal_productPSet, toMeasure_marginal_productPSet]
  exact coordSplit_measurePreserving μ B

theorem measurePreserving_patchCoord {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n)) :
    MeasurePreserving (fun p : (PSet n → S) × (B → S) ↦ patchCoord B p.1 p.2)
      ((productPSet μ : Measure (PSet n → S)).prod (marginal (productPSet μ) B : Measure (B → S)))
      (productPSet μ : Measure (PSet n → S)) := by
  have h1 : MeasurePreserving (coordProj (S := S) Bᶜ) (productPSet μ : Measure (PSet n → S))
      (marginal (productPSet μ) Bᶜ : Measure (↥Bᶜ → S)) :=
    ⟨measurable_coordProj Bᶜ, (toMeasure_marginal (productPSet μ) Bᶜ).symm⟩
  have hcomp : ((coordSplitMeasurableEquiv B).symm ∘ Prod.swap ∘
      Prod.map (coordProj (S := S) Bᶜ) id) =
      fun p : (PSet n → S) × (B → S) ↦ patchCoord B p.1 p.2 := by
    ext p i; by_cases hi : i ∈ B <;> simp [coordSplitMeasurableEquiv_symm_apply, hi]
  rw [← hcomp]
  exact (measurePreserving_coordSplitMeasurableEquiv μ B).symm.comp
    (Measure.measurePreserving_swap.comp (h1.prod (MeasurePreserving.id _)))

theorem lintegral_productPSet_eq_patchCoord {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n))
    {f : (PSet n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(productPSet μ : Measure (PSet n → S)) =
      ∫⁻ x, ∫⁻ y : B → S, f (patchCoord B x y)
        ∂(marginal (productPSet μ) B : Measure (B → S))
        ∂(productPSet μ : Measure (PSet n → S)) := by
  rw [← (measurePreserving_patchCoord μ B).lintegral_comp hf]
  exact lintegral_prod _ (hf.comp (measurable_patchCoord B)).aemeasurable

theorem integral_productPSet_eq_patchCoord {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (B : Finset (PSet n))
    {f : (PSet n → S) → ℝ} (hf : Integrable f (productPSet μ : Measure (PSet n → S))) :
    ∫ x, f x ∂(productPSet μ : Measure (PSet n → S)) =
      ∫ x, ∫ y : B → S, f (patchCoord B x y)
        ∂(marginal (productPSet μ) B : Measure (B → S))
        ∂(productPSet μ : Measure (PSet n → S)) := by
  have hmp := measurePreserving_patchCoord μ B
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_patchCoord B).aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)]
  exact integral_prod _ (hmp.integrable_comp_of_integrable hf)

theorem measurePreserving_prefixSuccMeasurableEquiv {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (k : Fin n) :
    MeasurePreserving (prefixSuccMeasurableEquiv T k)
      ((marginal (productPSet μ) (prefixPSet T k.castSucc) :
          Measure (prefixPSet T k.castSucc → S)).prod
        (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)))
      (marginal (productPSet μ) (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) := by
  simp_rw [toMeasure_marginal_productPSet]
  refine ⟨(prefixSuccMeasurableEquiv T k).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have hpre : prefixSuccMeasurableEquiv T k ⁻¹' Set.pi Set.univ s =
      (Set.univ.pi fun i : prefixPSet T k.castSucc ↦ s ⟨i.1,
        prefixPSet_mono T (Fin.castSucc_le_succ k) i.2⟩) ×ˢ
      (Set.univ.pi fun j : levelSet T k ↦ s ⟨j.1, levelSet_subset_prefixPSet_succ T k j.2⟩) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, prefixSuccMeasurableEquiv_apply]
    refine ⟨fun huv ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ i ↦ ?_⟩
    · have h1 := huv ⟨i.1, prefixPSet_mono T (Fin.castSucc_le_succ k) i.2⟩
      rwa [prefixSuccEquiv_apply_mem T k (u, v) i.2] at h1
    · have hj := Finset.disjoint_right.1 (disjoint_prefixPSet_levelSet T k) j.2
      have h1 := huv ⟨j.1, levelSet_subset_prefixPSet_succ T k j.2⟩
      rwa [prefixSuccEquiv_apply_not_mem T k (u, v) hj j.2] at h1
    · by_cases hi : i.1 ∈ prefixPSet T k.castSucc
      · rw [prefixSuccEquiv_apply_mem T k (u, v) hi]; exact hu ⟨i.1, hi⟩
      · have hi2 : i.1 ∈ levelSet T k :=
          (Finset.mem_union.1 ((prefixPSet_succ T k) ▸ i.2)).resolve_left hi
        rw [prefixSuccEquiv_apply_not_mem T k (u, v) hi hi2]; exact hv ⟨i.1, hi2⟩
  let s' : PSet n → Set S := fun i ↦ if h : i ∈ prefixPSet T k.succ then s ⟨i, h⟩ else Set.univ
  have hprod (C : Finset (PSet n)) (hC : C ⊆ prefixPSet T k.succ) :
      (∏ i : C, (μ i.1 : Measure S) (s ⟨i.1, hC i.2⟩)) = ∏ i ∈ C, (μ i : Measure S) (s' i) :=
    (Fintype.prod_congr _ _ fun i ↦ by dsimp only [s']; simp [hC i.2]).trans
      (Finset.prod_coe_sort C fun i ↦ (μ i : Measure S) (s' i))
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, hprod _ Subset.rfl,
    hprod _ (prefixPSet_mono T (Fin.castSucc_le_succ k)),
    hprod _ (levelSet_subset_prefixPSet_succ T k),
    prefixPSet_succ, Finset.prod_union (disjoint_prefixPSet_levelSet T k)]

theorem toMeasure_marginal_map_subCoordProj {ι S : Type*} [MeasurableSpace S]
    (ν : ProbabilityMeasure (ι → S)) {B C : Finset ι} (hBC : B ⊆ C) :
    (marginal ν C : Measure (C → S)).map (subCoordProj hBC) =
      (marginal ν B : Measure (B → S)) := by
  have hcomp : subCoordProj hBC ∘ coordProj C = coordProj (S := S) B := by
    ext x i; simp [subCoordProj_apply, coordProj_apply]
  rw [toMeasure_marginal, toMeasure_marginal,
    Measure.map_map (measurable_subCoordProj hBC) (measurable_coordProj C), hcomp]

theorem piFinsetUnion_apply_left {ι S : Type*} [DecidableEq ι] [MeasurableSpace S]
    {B C : Finset ι} (hBC : Disjoint B C) (u : B → S) (v : C → S) {i : ↥(B ∪ C)}
    (hi : i.1 ∈ B) :
    MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ S) hBC (u, v) i = u ⟨i.1, hi⟩ := by
  change (Equiv.piCongrLeft (fun _ : ↥(B ∪ C) ↦ S) (Equiv.Finset.union B C hBC))
    ((Equiv.sumPiEquivProdPi fun _ ↦ S).symm (u, v))
    (Equiv.Finset.union B C hBC (Sum.inl ⟨i.1, hi⟩)) = u ⟨i.1, hi⟩
  rw [Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi_symm_apply]

theorem piFinsetUnion_apply_right {ι S : Type*} [DecidableEq ι] [MeasurableSpace S]
    {B C : Finset ι} (hBC : Disjoint B C) (u : B → S) (v : C → S) {i : ↥(B ∪ C)}
    (hi : i.1 ∈ C) :
    MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ S) hBC (u, v) i = v ⟨i.1, hi⟩ := by
  change (Equiv.piCongrLeft (fun _ : ↥(B ∪ C) ↦ S) (Equiv.Finset.union B C hBC))
    ((Equiv.sumPiEquivProdPi fun _ ↦ S).symm (u, v))
    (Equiv.Finset.union B C hBC (Sum.inr ⟨i.1, hi⟩)) = v ⟨i.1, hi⟩
  rw [Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi_symm_apply]

theorem toMeasure_marginal_marginalProd_union {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (ν μ : ProbabilityMeasure (ι → S)) {B₀ B C : Finset ι}
    (hB₀B : B₀ ⊆ B) (hBC : Disjoint B C) :
    (marginal (marginalProd ν μ B) (B₀ ∪ C) : Measure _) =
      ((marginal ν B₀ : Measure (B₀ → S)).prod (marginal μ C : Measure (C → S))).map
        (MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ S) (Disjoint.mono_left hB₀B hBC)) := by
  have hC : C ⊆ Bᶜ := Finset.subset_compl_iff_disjoint_right.2 hBC.symm
  have hmeas_symm : Measurable (⇑(coordSplitEquiv (S := S) B).symm) := by
    rw [show (⇑(coordSplitEquiv (S := S) B).symm) =
        ⇑(coordSplitMeasurableEquiv (S := S) B).symm from
      funext fun p ↦ (coordSplitMeasurableEquiv_symm_apply B p).symm]
    exact (coordSplitMeasurableEquiv B).symm.measurable
  have h2 : (coordProj (S := S) (B₀ ∪ C) ∘ ⇑(coordSplitEquiv (S := S) B).symm) =
      (MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ S) (Disjoint.mono_left hB₀B hBC)) ∘
        Prod.map (subCoordProj hB₀B) (subCoordProj hC) := by
    ext ⟨u, v⟩ i
    simp only [Function.comp_apply, coordProj_apply, Prod.map_apply]
    by_cases hi : i.1 ∈ B₀
    · rw [piFinsetUnion_apply_left _ _ _ hi, coordSplitEquiv_symm_apply_mem B (u, v) (hB₀B hi)]
      rfl
    · have hiC : i.1 ∈ C := (Finset.mem_union.1 i.2).resolve_left hi
      rw [piFinsetUnion_apply_right _ _ _ hiC,
        coordSplitEquiv_symm_apply_not_mem B (u, v) (Finset.disjoint_right.1 hBC hiC)]; rfl
  rw [toMeasure_marginal, toMeasure_marginalProd,
    Measure.map_map (measurable_coordProj _) hmeas_symm, h2,
    ← Measure.map_map (MeasurableEquiv.piFinsetUnion _ _).measurable
      ((measurable_subCoordProj hB₀B).prodMap (measurable_subCoordProj hC)),
    ← Measure.map_prod_map _ _ (measurable_subCoordProj hB₀B) (measurable_subCoordProj hC),
    toMeasure_marginal_map_subCoordProj ν hB₀B, toMeasure_marginal_map_subCoordProj μ hC]

private theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (e : α ≃ᵐ β) :
    (ρ.withDensity f).map e = (ρ.map e).withDensity (f ∘ e.symm) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  by_cases ha : e a ∈ s <;> simp [ha]

end Splitting

/-! ### 2. Boundedness, continuity, and coordinate dependence of `parisiPhi` -/

section ParisiProperties

theorem continuous_patchCoord_snd {ι S : Type*} [TopologicalSpace S]
    (B : Finset ι) (x : ι → S) : Continuous (patchCoord B x) :=
  (continuous_patchCoord B).comp (continuous_const.prodMk continuous_id)

theorem continuous_patchCoord_fst {ι S : Type*} [TopologicalSpace S]
    (B : Finset ι) (y : B → S) : Continuous (fun x ↦ patchCoord B x y) :=
  (continuous_patchCoord B).comp (continuous_id.prodMk continuous_const)

private theorem integrable_exp_mul_of_abs_le {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] {f : α → ℝ} (hf : AEStronglyMeasurable f ρ)
    (c B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun x ↦ Real.exp (c * f x)) ρ :=
  Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hf.const_mul c))
    (Real.exp (|c| * B)) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c))))

private theorem integral_exp_pos_of_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable (fun y ↦ Real.exp (f y)) μ) (C : ℝ) (hC : ∀ y, -C ≤ f y) :
    0 < ∫ y, Real.exp (f y) ∂μ :=
  lt_of_lt_of_le (Real.exp_pos _)
    (by simpa using integral_mono (integrable_const _) hf fun y ↦ Real.exp_le_exp.2 (hC y))

private theorem abs_inv_mul_log_integral_exp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (t B : ℝ) (ht : 0 < t) {f : α → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hf_b : ∀ y, |f y| ≤ B) :
    |t⁻¹ * Real.log (∫ y, Real.exp (t * f y) ∂μ)| ≤ B := by
  have hint : Integrable (fun y ↦ Real.exp (t * f y)) μ := by
    simpa [abs_of_pos ht] using integrable_exp_mul_of_abs_le μ hf_m t B hf_b
  have hlo : Real.exp (-(t * B)) ≤ ∫ y, Real.exp (t * f y) ∂μ := by
    simpa using integral_mono (integrable_const _) hint fun y ↦
      Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hf_b y)).1])
  have hhi : ∫ y, Real.exp (t * f y) ∂μ ≤ Real.exp (t * B) := by
    simpa using integral_mono hint (integrable_const _) fun y ↦
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hf_b y)).2 ht.le)
  have hpos : 0 < ∫ y, Real.exp (t * f y) ∂μ := lt_of_lt_of_le (Real.exp_pos _) hlo
  rw [abs_le, le_inv_mul_iff₀ ht, inv_mul_le_iff₀ ht, mul_neg,
    Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos]
  exact ⟨hlo, hhi⟩

section PhiCoord

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

theorem parisiPhi_eq_of_eqOn_prefixPSet (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ (r : ℕ) (k : Fin (n + 1)), n - k.1 = r →
      ∀ {x x' : PSet n → S}, coordProj (prefixPSet T k) x = coordProj (prefixPSet T k) x' →
        parisiPhi μ T m φ k x = parisiPhi μ T m φ k x'
  | 0, k, hk, x, x', h => by
    have hk_eq : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega); subst hk_eq
    have hxx' : x = x' := by ext J; simpa [coordProj_apply] using congr_fun h ⟨J, by simp⟩
    simp [parisiPhi_last, hxx']
  | r + 1, k, hk, x, x', h => by
    have hkn : k.1 < n := by omega
    let k0 : Fin n := ⟨k.1, hkn⟩; have hk0 : k0.castSucc = k := Fin.ext rfl
    rw [← hk0, parisiPhi_castSucc, parisiPhi_castSucc]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    have hcoord : coordProj (prefixPSet T k0.succ) (patchCoord (levelSet T k0) x y) =
        coordProj (prefixPSet T k0.succ) (patchCoord (levelSet T k0) x' y) := by
      rw [prefixPSet_succ]; exact patchCoord_eqOn_union y (hk0 ▸ h)
    rw [parisiPhi_eq_of_eqOn_prefixPSet m φ r k0.succ (by simp [k0]; omega) hcoord]

theorem parisiPhi_eq_of_coordProj (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1))
    {x x' : PSet n → S} (h : coordProj (prefixPSet T k) x = coordProj (prefixPSet T k) x') :
    parisiPhi μ T m φ k x = parisiPhi μ T m φ k x' :=
  parisiPhi_eq_of_eqOn_prefixPSet μ T m φ (n - k.1) k rfl h

theorem parisiPhi_zero_const (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (x x' : PSet n → S) :
    parisiPhi μ T m φ 0 x = parisiPhi μ T m φ 0 x' :=
  parisiPhi_eq_of_coordProj μ T m φ 0 (by ext i; have hi : i.1 ∈ prefixPSet T 0 := i.2; simp at hi)

theorem parisiPhiZero_eq_parisiPhi (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    parisiPhiZero μ T m φ = parisiPhi μ T m φ 0 x := by
  rw [parisiPhiZero_def, show (fun y ↦ parisiPhi μ T m φ 0 y) = fun _ ↦ parisiPhi μ T m φ 0 x from
    funext fun y ↦ parisiPhi_zero_const μ T m φ y x, integral_const, smul_eq_mul]; simp

end PhiCoord

section PolishProps

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

private theorem parisiPhi_bound_and_joint_cont (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ (r : ℕ) (k : Fin (n + 1)), n - k.1 = r →
      (∀ (m : Fin n → ℝ), (∀ j, 0 < m j) → ∀ x : PSet n → S, |parisiPhi μ T m φ k x| ≤ ‖φ‖) ∧
      Continuous (fun p : { m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S) ↦
        parisiPhi μ T p.1.1 φ k p.2)
  | 0, k, hk => by
    have hk_eq : k = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); subst hk_eq
    refine ⟨fun m _ x ↦ by simpa [parisiPhi_last] using φ.norm_coe_le_norm x, ?_⟩
    exact (φ.continuous.comp continuous_snd).congr fun p ↦ (parisiPhi_last ..).symm
  | r + 1, k, hk => by
    have hkn : k.1 < n := by omega
    let k0 : Fin n := ⟨k.1, hkn⟩; have hk0 : k0.castSucc = k := Fin.ext rfl
    obtain ⟨ih_bd, ih_cont⟩ := parisiPhi_bound_and_joint_cont φ r k0.succ (by simp [k0]; omega)
    let μk : Measure (levelSet T k0 → S) := (marginal (productPSet μ) (levelSet T k0) : Measure _)
    have hbound (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (x : PSet n → S) :
        |parisiPhi μ T m φ k x| ≤ ‖φ‖ := by
      rw [← hk0, parisiPhi_castSucc]
      exact abs_inv_mul_log_integral_exp_le (m k0) ‖φ‖ (hm k0)
        ((ih_cont.comp ((continuous_const (y := (⟨m, hm⟩ :
          { m : Fin n → ℝ // ∀ j, 0 < m j }))).prodMk continuous_id)).comp
            (continuous_patchCoord_snd (levelSet T k0) x)).aestronglyMeasurable
        fun y ↦ ih_bd m hm _
    refine ⟨hbound, continuous_iff_continuousAt.2 fun ⟨m₀, x₀⟩ ↦ ?_⟩
    let s : Set ({ m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S)) :=
      { p | p.1.1 k0 < m₀.1 k0 + 1 }
    have hs_open : IsOpen s := isOpen_lt
      ((continuous_apply k0).comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    let F (p : { m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S)) (y : levelSet T k0 → S) :=
      Real.exp (p.1.1 k0 * parisiPhi μ T p.1.1 φ k0.succ (patchCoord (levelSet T k0) p.2 y))
    have hF_cont : Continuous (Function.uncurry F) := Real.continuous_exp.comp (Continuous.mul
      ((continuous_apply k0).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
      (ih_cont.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_patchCoord
        (levelSet T k0)).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))
    have hF_int_cont : ContinuousOn (fun p ↦ ∫ y, F p y ∂μk) s :=
      continuousOn_of_dominated (bound := fun _ ↦ Real.exp ((m₀.1 k0 + 1) * ‖φ‖))
        (fun p _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun p hp ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (ih_bd p.1.1 p.1.2 _)) (p.1.2 k0).le).trans
            (mul_le_mul_of_nonneg_right (le_of_lt hp) (norm_nonneg φ))))
        (integrable_const _) (Filter.Eventually.of_forall fun y ↦
          (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    have hI_pos : 0 < ∫ y, F (m₀, x₀) y ∂μk := integral_exp_pos_of_bdd
      (integrable_exp_mul_of_abs_le μk ((ih_cont.comp ((continuous_const (y := m₀)).prodMk
        continuous_id)).comp (continuous_patchCoord_snd (levelSet T k0) x₀)).aestronglyMeasurable
        (m₀.1 k0) ‖φ‖ fun y ↦ ih_bd m₀.1 m₀.2 _) (m₀.1 k0 * ‖φ‖) fun y ↦ by
      have := abs_le.1 (ih_bd m₀.1 m₀.2 (patchCoord (levelSet T k0) x₀ y)); nlinarith [m₀.2 k0]
    have hinv : ContinuousAt (fun p : { m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S) ↦
        (p.1.1 k0)⁻¹) (m₀, x₀) :=
      ((continuous_apply k0).comp (continuous_subtype_val.comp continuous_fst)).continuousAt.inv₀
        (m₀.2 k0).ne'
    rw [show (fun p : { m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S) ↦
        parisiPhi μ T p.1.1 φ k p.2) = fun p ↦ (p.1.1 k0)⁻¹ * Real.log (∫ y, F p y ∂μk) from
      funext fun p ↦ by rw [← hk0, parisiPhi_castSucc]]
    exact hinv.mul ((hF_int_cont.continuousAt (hs_open.mem_nhds (by simp [s]))).log hI_pos.ne')

theorem abs_parisiPhi_le {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) (x : PSet n → S) : |parisiPhi μ T m φ k x| ≤ ‖φ‖ :=
  (parisiPhi_bound_and_joint_cont μ T φ (n - k.1) k rfl).1 m hm x

theorem continuous_parisiPhi_joint (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) :
    Continuous (fun p : { m : Fin n → ℝ // ∀ j, 0 < m j } × (PSet n → S) ↦
      parisiPhi μ T p.1.1 φ k p.2) :=
  (parisiPhi_bound_and_joint_cont μ T φ (n - k.1) k rfl).2

theorem continuous_parisiPhi {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) : Continuous (parisiPhi μ T m φ k) :=
  (continuous_parisiPhi_joint μ T φ k).comp ((continuous_const (y := (⟨m, hm⟩ :
    { m : Fin n → ℝ // ∀ j, 0 < m j }))).prodMk continuous_id)

theorem continuous_parisiPhiZero (φ : (PSet n → S) →ᵇ ℝ) :
    Continuous (fun m : { m : Fin n → ℝ // ∀ j, 0 < m j } ↦ parisiPhiZero μ T m.1 φ) := by
  simp_rw [parisiPhiZero_def]
  exact continuous_of_dominated (bound := fun _ ↦ ‖φ‖)
    (fun m ↦ (continuous_parisiPhi μ T m.2 φ 0).aestronglyMeasurable)
    (fun m ↦ Filter.Eventually.of_forall fun x ↦ abs_parisiPhi_le μ T m.2 φ 0 x)
    (integrable_const _) (Filter.Eventually.of_forall fun x ↦
      (continuous_parisiPhi_joint μ T φ 0).comp (continuous_id.prodMk continuous_const))

theorem continuous_parisiFunctional (φ : (PSet n → S) →ᵇ ℝ) :
    Continuous (fun m : { m : Fin n → ℝ // ∀ j, 0 < m j } ↦ parisiFunctional n μ T m.1 φ) := by
  simp_rw [parisiFunctional_def]
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_))
    (continuous_parisiPhiZero μ T φ)
  exact ((continuous_apply k).comp continuous_subtype_val).inv₀ (fun m ↦ (m.2 k).ne')

theorem continuous_normalizedParisiFunctional (φ : (PSet n → S) →ᵇ ℝ) :
    Continuous (fun m : { m : Fin n → ℝ // ∀ j, 0 < m j } ↦
      normalizedParisiFunctional n μ T m.1 φ) := by
  simp_rw [normalizedParisiFunctional_def]
  exact (continuous_parisiFunctional μ T φ).sub continuous_const

theorem abs_sub_parisiPhi_le {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x x' : PSet n → S) :
    |parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x'| ≤ 2 * ‖φ‖ :=
  (abs_sub _ _).trans (by
    linarith [abs_parisiPhi_le μ T hm φ k.succ x, abs_parisiPhi_le μ T hm φ k.castSucc x'])

theorem continuous_exp_parisiPhi_sub {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    Continuous (fun z : PSet n → S ↦
      Real.exp (m k * (parisiPhi μ T m φ k.succ z - parisiPhi μ T m φ k.castSucc z))) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((continuous_parisiPhi μ T hm φ k.succ).sub (continuous_parisiPhi μ T hm φ k.castSucc)))

private theorem integrable_mul_parisiPhi_sub {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (c : ℝ) (ρ : Measure (PSet n → S))
    [IsFiniteMeasure ρ] :
    Integrable (fun x ↦ c * (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)) ρ :=
  Integrable.of_bound ((continuous_const.mul ((continuous_parisiPhi μ T hm φ k.succ).sub
    (continuous_parisiPhi μ T hm φ k.castSucc))).aestronglyMeasurable) (|c| * (2 * ‖φ‖))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm φ k x x) (abs_nonneg c))

theorem integrable_exp_parisiPhi {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (t : ℝ) (x : PSet n → S) :
    Integrable (fun y : levelSet T k → S ↦
      Real.exp (t * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y)))
      (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) :=
  integrable_exp_mul_of_abs_le _ ((continuous_parisiPhi μ T hm φ k.succ).comp
    (continuous_patchCoord_snd (levelSet T k) x)).aestronglyMeasurable t ‖φ‖
    fun _ ↦ abs_parisiPhi_le μ T hm φ k.succ _

theorem integral_exp_parisiPhi_pos {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (t : ℝ) (x : PSet n → S) :
    0 < ∫ y : levelSet T k → S,
      Real.exp (t * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y))
      ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) :=
  integral_exp_pos_of_bdd (integrable_exp_parisiPhi μ T hm φ k t x) (|t| * ‖φ‖) fun y ↦ by
    have h : |t * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y)| ≤ |t| * ‖φ‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_parisiPhi_le μ T hm φ k.succ _)
        (abs_nonneg t)
    exact (abs_le.1 h).1

end PolishProps

end ParisiProperties

/-! ### 3. Markov kernels, Gibbs probability measure, and KL identities -/

theorem prod_lt_succ {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) (k : Fin n) :
    (∏ i : Fin n, if i.1 < k.succ.1 then f i else 1) =
      (∏ i : Fin n, if i.1 < k.1 then f i else 1) * f k := by
  simp only [Fin.val_succ]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self k.1) h), mul_comm,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ if i.1 < k.1 then f i else 1)
      (Finset.mem_univ k), ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl k.1)), one_mul]
  congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k.1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
  simp only [show i.1 < k.1 + 1 ↔ i.1 < k.1 by omega]

section GibbsMeasure

section GibbsDef

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

/-- Prefix product of Gibbs transition densities up to level `k`. -/
def gibbsPrefixDensity (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1))
    (x : PSet n → S) : ℝ≥0∞ :=
  ∏ j : Fin n, if j.1 < k.1 then gibbsStepDensity μ T m φ j x else 1

theorem gibbsPrefixDensity_def (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1))
    (x : PSet n → S) :
    gibbsPrefixDensity μ T m φ k x =
      ∏ j : Fin n, if j.1 < k.1 then gibbsStepDensity μ T m φ j x else 1 := by rfl

@[simp]
theorem gibbsPrefixDensity_zero (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    gibbsPrefixDensity μ T m φ 0 x = 1 := by simp [gibbsPrefixDensity_def]

@[simp]
theorem gibbsPrefixDensity_last (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    gibbsPrefixDensity μ T m φ (Fin.last n) x = gibbsDensity μ T m φ x := by
  rw [gibbsPrefixDensity_def, gibbsDensity_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]

theorem gibbsPrefixDensity_succ (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n)
    (x : PSet n → S) :
    gibbsPrefixDensity μ T m φ k.succ x =
      gibbsPrefixDensity μ T m φ k.castSucc x * gibbsStepDensity μ T m φ k x := by
  simpa only [gibbsPrefixDensity_def, Fin.val_castSucc] using
    prod_lt_succ (fun j ↦ gibbsStepDensity μ T m φ j x) k

theorem gibbsPrefixDensity_eq_of_coordProj (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) {x x' : PSet n → S}
    (h : coordProj (prefixPSet T k) x = coordProj (prefixPSet T k) x') :
    gibbsPrefixDensity μ T m φ k x = gibbsPrefixDensity μ T m φ k x' := by
  simp_rw [gibbsPrefixDensity_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hjs : j.succ ≤ k := Fin.le_def.2 (by simpa [Fin.val_succ] using hj)
    have hjc : j.castSucc ≤ k := (Fin.castSucc_le_succ j).trans hjs
    have hsub {l : Fin (n + 1)} (hl : l ≤ k) :
        coordProj (prefixPSet T l) x = coordProj (prefixPSet T l) x' := by
      rw [← subCoordProj_comp_coordProj (prefixPSet_mono T hl) x,
        ← subCoordProj_comp_coordProj (prefixPSet_mono T hl) x', h]
    simp_rw [gibbsStepDensity_def]
    rw [parisiPhi_eq_of_coordProj μ T m φ j.succ (hsub hjs),
      parisiPhi_eq_of_coordProj μ T m φ j.castSucc (hsub hjc)]
  · rfl

end GibbsDef

section GibbsPolish

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

theorem integrable_exp_parisiPhi_sub {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) :
    Integrable (fun y : levelSet T k → S ↦ Real.exp (m k *
      (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
        parisiPhi μ T m φ k.castSucc x)))
      (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) := by
  simpa [abs_of_pos (hm k)] using integrable_exp_mul_of_abs_le _
    (((continuous_parisiPhi μ T hm φ k.succ).comp
      (continuous_patchCoord_snd (levelSet T k) x)).sub continuous_const).aestronglyMeasurable
    (m k) (2 * ‖φ‖) fun y ↦ abs_sub_parisiPhi_le μ T hm φ k _ x

theorem integral_exp_parisiPhi_sub_eq_one {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) :
    ∫ y : levelSet T k → S, Real.exp (m k *
      (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
        parisiPhi μ T m φ k.castSucc x))
      ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) = 1 := by
  have hpos := integral_exp_parisiPhi_pos μ T hm φ k (m k) x
  have hlog : Real.exp (m k * parisiPhi μ T m φ k.castSucc x) =
      ∫ y : levelSet T k → S,
        Real.exp (m k * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure _) := by
    rw [parisiPhi_castSucc, ← mul_assoc, mul_inv_cancel₀ (hm k).ne', one_mul, Real.exp_log hpos]
  rw [show (fun y : levelSet T k → S ↦ Real.exp (m k *
      (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) - parisiPhi μ T m φ k.castSucc x)))
      = fun y ↦ (Real.exp (m k * parisiPhi μ T m φ k.castSucc x))⁻¹ *
        Real.exp (m k * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y)) from
    funext fun y ↦ by rw [mul_sub, Real.exp_sub, div_eq_inv_mul],
    integral_const_mul, hlog, inv_mul_cancel₀ hpos.ne']

theorem integral_gibbsStepDensity_eq_one {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) :
    ∫⁻ y : levelSet T k → S, gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y)
      ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) = 1 := by
  have hcast (y : levelSet T k → S) :
      parisiPhi μ T m φ k.castSucc (patchCoord (levelSet T k) x y) =
        parisiPhi μ T m φ k.castSucc x := parisiPhi_eq_of_coordProj μ T m φ k.castSucc
    (coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet T k) x y)
  rw [show (fun y : levelSet T k → S ↦
      gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y)) =
      fun y ↦ ENNReal.ofReal (Real.exp (m k *
        (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
          parisiPhi μ T m φ k.castSucc x))) from
      funext fun y ↦ by simp [gibbsStepDensity_def, hcast y],
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_parisiPhi_sub μ T hm φ k x)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_parisiPhi_sub_eq_one μ T hm φ k x, ENNReal.ofReal_one]

/-- Transition Markov kernel `K^T_k` from `PSet n → S` to `levelSet T k → S`. -/
def gibbsStepKernel (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    Kernel (PSet n → S) (levelSet T k → S) where
  toFun x := (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)).withDensity
    fun y ↦ gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    rw [show (fun x : PSet n → S ↦
        ((marginal (productPSet μ) (levelSet T k) : Measure _).withDensity
          fun y ↦ gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y)) s) =
        fun x ↦ ∫⁻ y : levelSet T k → S,
          s.indicator (fun y' ↦ gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y')) y
          ∂(marginal (productPSet μ) (levelSet T k) : Measure _) from
      funext fun x ↦ by rw [withDensity_apply _ hs, ← lintegral_indicator hs]]
    refine Measurable.lintegral_prod_right ?_
    have hmeas2 : Measurable (fun p : (PSet n → S) × (levelSet T k → S) ↦
        gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) p.1 p.2)) := by
      rw [show (fun p : (PSet n → S) × (levelSet T k → S) ↦
          gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) p.1 p.2)) =
          fun p ↦ ENNReal.ofReal (Real.exp (m k * (parisiPhi μ T m φ k.succ
            (patchCoord (levelSet T k) p.1 p.2) - parisiPhi μ T m φ k.castSucc
            (patchCoord (levelSet T k) p.1 p.2)))) from funext fun p ↦ gibbsStepDensity_def ..]
      exact ((continuous_exp_parisiPhi_sub μ T hm φ k).measurable.comp
        (measurable_patchCoord (levelSet T k))).ennreal_ofReal
    rw [show Function.uncurry (fun x : PSet n → S ↦ s.indicator (fun y' ↦
        gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y'))) =
        (Set.univ ×ˢ s).indicator (fun p : (PSet n → S) × (levelSet T k → S) ↦
          gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) p.1 p.2)) from
      by ext ⟨x, y⟩; by_cases hy : y ∈ s <;> simp [hy]]
    exact hmeas2.indicator (MeasurableSet.univ.prod hs)

theorem gibbsStepKernel_apply (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) (x : PSet n → S) :
    gibbsStepKernel μ T m hm φ k x =
      (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)).withDensity
        fun y ↦ gibbsStepDensity μ T m φ k (patchCoord (levelSet T k) x y) := by rfl

instance instIsMarkovKernel_gibbsStepKernel (m : Fin n → ℝ) (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    IsMarkovKernel (gibbsStepKernel μ T m hm φ k) := ⟨fun x ↦ ⟨by
  rw [gibbsStepKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integral_gibbsStepDensity_eq_one μ T hm φ k x⟩⟩

theorem measurable_gibbsStepDensity {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) : Measurable (gibbsStepDensity μ T m φ k) := by
  rw [show gibbsStepDensity μ T m φ k = fun x ↦ ENNReal.ofReal (Real.exp (m k *
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x))) from
    funext (gibbsStepDensity_def μ T m φ k)]
  exact (continuous_exp_parisiPhi_sub μ T hm φ k).measurable.ennreal_ofReal

theorem measurable_gibbsPrefixDensity {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) : Measurable (gibbsPrefixDensity μ T m φ k) := by
  rw [show gibbsPrefixDensity μ T m φ k = fun x ↦
      ∏ j : Fin n, if j.1 < k.1 then gibbsStepDensity μ T m φ j x else 1 from
    funext (gibbsPrefixDensity_def μ T m φ k)]
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  split_ifs; exacts [measurable_gibbsStepDensity μ T hm φ j, measurable_const]

private theorem lintegral_mul_gibbsPrefixDensity_step {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) {g : (prefixPSet T k → S) → ℝ≥0∞}
    (hg : Measurable g) (j : Fin n) (hkj : k.1 ≤ j.1) :
    ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ j.succ x
        ∂(productPSet μ : Measure (PSet n → S)) =
      ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ j.castSucc x
        ∂(productPSet μ : Measure (PSet n → S)) := by
  have hmeas : Measurable (fun x : PSet n → S ↦
      g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ j.succ x) :=
    (hg.comp (measurable_coordProj _)).mul (measurable_gibbsPrefixDensity μ T hm φ j.succ)
  rw [lintegral_productPSet_eq_patchCoord μ (levelSet T j) hmeas]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hcongr : (fun y : levelSet T j → S ↦
      g (coordProj (prefixPSet T k) (patchCoord (levelSet T j) x y)) *
        gibbsPrefixDensity μ T m φ j.succ (patchCoord (levelSet T j) x y)) =
      fun y ↦ (g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ j.castSucc x) *
        gibbsStepDensity μ T m φ j (patchCoord (levelSet T j) x y) := by
    ext y; rw [coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet_of_le T hkj),
      gibbsPrefixDensity_succ, gibbsPrefixDensity_eq_of_coordProj μ T m φ j.castSucc
        (coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet T j) x y), mul_assoc]
  have hm_y : Measurable (fun y : levelSet T j → S ↦
      gibbsStepDensity μ T m φ j (patchCoord (levelSet T j) x y)) :=
    (measurable_gibbsStepDensity μ T hm φ j).comp (measurable_patchCoord_snd (levelSet T j) x)
  dsimp only
  rw [hcongr, lintegral_const_mul _ hm_y, integral_gibbsStepDensity_eq_one μ T hm φ j x, mul_one]

theorem lintegral_mul_gibbsDensity_eq_lintegral_mul_gibbsPrefixDensity {m : Fin n → ℝ}
    (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1))
    {g : (prefixPSet T k → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsDensity μ T m φ x
        ∂(productPSet μ : Measure (PSet n → S)) =
      ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ k x
        ∂(productPSet μ : Measure (PSet n → S)) := by
  have aux : ∀ r : ℕ, ∀ l : Fin (n + 1), l.1 = k.1 + r → l ≤ Fin.last n →
      ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ l x
          ∂(productPSet μ : Measure (PSet n → S)) =
        ∫⁻ x, g (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ k x
          ∂(productPSet μ : Measure (PSet n → S)) := by
    intro r; induction r with
    | zero => intro l hl _; have hlk : l = k := Fin.ext (by omega); subst hlk; rfl
    | succ r ih =>
      intro l hl hln
      let j : Fin n := ⟨k.1 + r, by rw [Fin.le_def, Fin.val_last] at hln; omega⟩
      rw [← (Fin.ext (by simp [j, hl]; omega) : j.succ = l),
        lintegral_mul_gibbsPrefixDensity_step μ T hm φ k hg j (by simp [j])]
      exact ih j.castSucc (by simp [j]) (Fin.le_last _)
  simpa only [gibbsPrefixDensity_last] using aux (n - k.1) (Fin.last n) (by simp; omega) le_rfl

theorem isProbabilityMeasure_gibbsRawMeasure {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) : IsProbabilityMeasure (gibbsRawMeasure μ T m φ) := ⟨by
  rw [gibbsRawMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa only [one_mul, gibbsPrefixDensity_zero, lintegral_one, measure_univ] using
    lintegral_mul_gibbsDensity_eq_lintegral_mul_gibbsPrefixDensity μ T hm φ 0
      (g := fun _ ↦ 1) measurable_const⟩

/-- Generalized Gibbs probability measure `G^T(m)`. -/
def gibbsMeasure (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    ProbabilityMeasure (PSet n → S) :=
  ⟨gibbsRawMeasure μ T m φ, isProbabilityMeasure_gibbsRawMeasure μ T hm φ⟩

@[simp]
theorem toMeasure_gibbsMeasure (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    (gibbsMeasure μ T m hm φ : Measure (PSet n → S)) = gibbsRawMeasure μ T m φ := by rfl

/-- Prefix marginal `G^T_k` of the generalized Gibbs measure on `prefixPSet T k`. -/
def gibbsPrefixMarginal (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) : ProbabilityMeasure (prefixPSet T k → S) :=
  marginal (gibbsMeasure μ T m hm φ) (prefixPSet T k)

theorem gibbsPrefixMarginal_def (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) :
    gibbsPrefixMarginal μ T m hm φ k = marginal (gibbsMeasure μ T m hm φ) (prefixPSet T k) := by
  rfl

theorem toMeasure_gibbsPrefixMarginal (m : Fin n → ℝ) (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) :
    (gibbsPrefixMarginal μ T m hm φ k : Measure (prefixPSet T k → S)) =
      (gibbsMeasure μ T m hm φ : Measure (PSet n → S)).map (coordProj (prefixPSet T k)) := by
  rw [gibbsPrefixMarginal_def, toMeasure_marginal]

theorem toMeasure_gibbsPrefixMarginal_eq_withDensity {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) (x₀ : PSet n → S) :
    (gibbsPrefixMarginal μ T m hm φ k : Measure (prefixPSet T k → S)) =
      (marginal (productPSet μ) (prefixPSet T k) : Measure (prefixPSet T k → S)).withDensity
        fun u ↦ gibbsPrefixDensity μ T m φ k (patchCoord (prefixPSet T k) x₀ u) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [toMeasure_gibbsPrefixMarginal, toMeasure_gibbsMeasure, gibbsRawMeasure_def,
    Measure.map_apply (measurable_coordProj _) hs,
    withDensity_apply _ ((measurable_coordProj _) hs),
    ← lintegral_indicator ((measurable_coordProj _) hs),
    show (fun x : PSet n → S ↦ (coordProj (prefixPSet T k) ⁻¹' s).indicator
      (gibbsDensity μ T m φ) x) = fun x ↦ s.indicator (1 : (prefixPSet T k → S) → ℝ≥0∞)
      (coordProj (prefixPSet T k) x) * gibbsDensity μ T m φ x from
      by ext x; by_cases hx : coordProj (prefixPSet T k) x ∈ s <;> simp [hx],
    lintegral_mul_gibbsDensity_eq_lintegral_mul_gibbsPrefixDensity μ T hm φ k
      (measurable_one.indicator hs)]
  have h2 : (fun x : PSet n → S ↦ s.indicator (1 : (prefixPSet T k → S) → ℝ≥0∞)
      (coordProj (prefixPSet T k) x) * gibbsPrefixDensity μ T m φ k x) =
      fun x ↦ (fun u : prefixPSet T k → S ↦ s.indicator (1 : (prefixPSet T k → S) → ℝ≥0∞) u *
        gibbsPrefixDensity μ T m φ k (patchCoord (prefixPSet T k) x₀ u))
        (coordProj (prefixPSet T k) x) := by
    ext x; exact congrArg (_ * ·) (gibbsPrefixDensity_eq_of_coordProj μ T m φ k (by simp)).symm
  have hm_u : Measurable (fun u : prefixPSet T k → S ↦
      s.indicator (1 : (prefixPSet T k → S) → ℝ≥0∞) u *
        gibbsPrefixDensity μ T m φ k (patchCoord (prefixPSet T k) x₀ u)) :=
    (measurable_one.indicator hs).mul ((measurable_gibbsPrefixDensity μ T hm φ k).comp
      (measurable_patchCoord_snd (prefixPSet T k) x₀))
  rw [h2, ← lintegral_map hm_u (measurable_coordProj _), ← toMeasure_marginal,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ s <;> simp [hu]

/-- One-step conditional relative entropy `H(G^T_{k+1} | G^T_k ⊗ μ^{(T_k)})`. -/
def stepKL (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) : ℝ≥0∞ :=
  klDiv (gibbsPrefixMarginal μ T m hm φ k.succ : Measure (prefixPSet T k.succ → S))
    (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ) (prefixPSet T k.castSucc))
      (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S))

theorem stepKL_def (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    stepKL μ T m hm φ k =
      klDiv (gibbsPrefixMarginal μ T m hm φ k.succ : Measure (prefixPSet T k.succ → S))
        (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ) (prefixPSet T k.castSucc))
          (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) := by rfl

private theorem toMeasure_marginalProd_prefixSucc_eq_map_prod {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ) (prefixPSet T k.castSucc))
        (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
      ((gibbsPrefixMarginal μ T m hm φ k.castSucc : Measure (prefixPSet T k.castSucc → S)).prod
        (marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))).map
        (prefixSuccMeasurableEquiv T k) := by
  let G := gibbsMeasure μ T m hm φ
  let e1 := MeasurableEquiv.piFinsetUnion (fun _ : PSet n ↦ S) (disjoint_prefixPSet_levelSet T k)
  have hsub : prefixPSet T k.succ ⊆ prefixPSet T k.castSucc ∪ levelSet T k :=
    fun _ h ↦ (prefixPSet_succ T k) ▸ h
  have hcomp : (subCoordProj hsub ∘ e1) = prefixSuccMeasurableEquiv (S := S) T k := by
    ext ⟨u, v⟩ i; simp only [Function.comp_apply, subCoordProj_apply,
      prefixSuccMeasurableEquiv_apply]
    by_cases hi : i.1 ∈ prefixPSet T k.castSucc
    · rw [prefixSuccEquiv_apply_mem T k _ hi, piFinsetUnion_apply_left _ _ _ hi]
    · have hi2 : i.1 ∈ levelSet T k :=
        (Finset.mem_union.1 ((prefixPSet_succ T k) ▸ i.2)).resolve_left hi
      rw [prefixSuccEquiv_apply_not_mem T k _ hi hi2, piFinsetUnion_apply_right _ _ _ hi2]
  rw [← toMeasure_marginal_map_subCoordProj (marginalProd G (productPSet μ)
      (prefixPSet T k.castSucc)) hsub,
    toMeasure_marginal_marginalProd_union G (productPSet μ) Subset.rfl
      (disjoint_prefixPSet_levelSet T k),
    Measure.map_map (measurable_subCoordProj _) e1.measurable, hcomp]; rfl

private theorem toMeasure_marginalProd_prefixSucc_eq_withDensity {m : Fin n → ℝ}
    (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x₀ : PSet n → S) :
    (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ) (prefixPSet T k.castSucc))
        (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → S)) =
      (marginal (productPSet μ) (prefixPSet T k.succ) :
          Measure (prefixPSet T k.succ → S)).withDensity
        fun w ↦ gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w) := by
  let d_cast (u : prefixPSet T k.castSucc → S) : ℝ≥0∞ :=
    gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.castSucc) x₀ u)
  have hd_meas : Measurable d_cast := (measurable_gibbsPrefixDensity μ T hm φ k.castSucc).comp
    (measurable_patchCoord_snd (prefixPSet T k.castSucc) x₀)
  rw [toMeasure_marginalProd_prefixSucc_eq_map_prod,
    toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.castSucc x₀,
    prod_withDensity_left hd_meas,
    show (fun z : (prefixPSet T k.castSucc → S) × (levelSet T k → S) ↦ d_cast z.1) =
      d_cast ∘ Prod.fst from rfl,
    map_withDensity_equiv _ (hd_meas.comp measurable_fst) (prefixSuccMeasurableEquiv T k),
    (measurePreserving_prefixSuccMeasurableEquiv μ T k).map_eq]
  congr 1; ext w; refine gibbsPrefixDensity_eq_of_coordProj μ T m φ k.castSucc ?_
  ext i; simp only [coordProj_apply, patchCoord_apply_mem _ _ i.2,
    patchCoord_apply_mem _ _ (prefixPSet_mono T (Fin.castSucc_le_succ k) i.2)]; rfl

private theorem klDiv_withDensity_exp_eq {α : Type*} [MeasurableSpace α]
    (G P : Measure α) [IsProbabilityMeasure G] [IsProbabilityMeasure P] {f : α → ℝ}
    (hf : Measurable f) (hG : G = P.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x)))
    (hint : Integrable f G) :
    klDiv G P = ENNReal.ofReal (∫ x, f x ∂G) ∧ 0 ≤ ∫ x, f x ∂G := by
  have hac : G ≪ P := hG ▸ withDensity_absolutelyContinuous _ _
  have hllr : llr G P =ᵐ[G] f :=
    hG ▸ (withDensity_absolutelyContinuous _ _).ae_le (TauCeti.llr_withDensity_exp hf.aemeasurable)
  have hllr_int : Integrable (llr G P) G := (integrable_congr hllr).2 hint
  have hPu : P.real Set.univ = 1 := by simp [MeasureTheory.measureReal_def]
  have hGu : G.real Set.univ = 1 := by simp [MeasureTheory.measureReal_def]
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac hllr_int
  rw [hPu, hGu, add_sub_cancel_right, integral_congr_ae hllr] at hnn
  refine ⟨?_, hnn⟩
  rw [klDiv_of_ac_of_integrable hac hllr_int, hPu, hGu, add_sub_cancel_right,
    integral_congr_ae hllr]

private theorem stepKL_eq_ofReal_and_nonneg {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    stepKL μ T m hm φ k = ENNReal.ofReal (m k * ∫ x,
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
        ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S))) ∧
    0 ≤ m k * ∫ x, (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
      ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S)) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (productPSet μ : Measure (PSet n → S))
  let P_k : Measure (prefixPSet T k.succ → S) :=
    (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ) (prefixPSet T k.castSucc))
      (prefixPSet T k.succ) : Measure _)
  let G_k : Measure (prefixPSet T k.succ → S) := (gibbsPrefixMarginal μ T m hm φ k.succ : Measure _)
  let f (w : prefixPSet T k.succ → S) := m k *
    (parisiPhi μ T m φ k.succ (patchCoord (prefixPSet T k.succ) x₀ w) -
      parisiPhi μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w))
  have hf_cont : Continuous f := continuous_const.mul (((continuous_parisiPhi μ T hm φ k.succ).sub
    (continuous_parisiPhi μ T hm φ k.castSucc)).comp
    (continuous_patchCoord_snd (prefixPSet T k.succ) x₀))
  have hG_eq : G_k = P_k.withDensity fun w ↦ ENNReal.ofReal (Real.exp (f w)) := by
    have hc_m : Measurable (fun w : prefixPSet T k.succ → S ↦
        gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.succ) x₀ w)) :=
      (measurable_gibbsPrefixDensity μ T hm φ k.castSucc).comp
        (measurable_patchCoord_snd (prefixPSet T k.succ) x₀)
    have hs_m : Measurable (fun w : prefixPSet T k.succ → S ↦ ENNReal.ofReal (Real.exp (f w))) :=
      (Real.continuous_exp.comp hf_cont).measurable.ennreal_ofReal
    rw [show G_k = (gibbsPrefixMarginal μ T m hm φ k.succ : Measure _) from rfl,
      toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.succ x₀,
      show P_k = (marginal (marginalProd (gibbsMeasure μ T m hm φ) (productPSet μ)
        (prefixPSet T k.castSucc)) (prefixPSet T k.succ) : Measure _) from rfl,
      toMeasure_marginalProd_prefixSucc_eq_withDensity μ T hm φ k x₀,
      ← withDensity_mul₀ hc_m.aemeasurable hs_m.aemeasurable]
    congr 1; ext w; rw [Pi.mul_apply, gibbsPrefixDensity_succ, gibbsStepDensity_def]
  have hf_int : Integrable f G_k := Integrable.of_bound hf_cont.aestronglyMeasurable
    (m k * (2 * ‖φ‖)) (Filter.Eventually.of_forall fun w ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hm k).le]
      exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm φ k _ _) (hm k).le)
  have hkl := klDiv_withDensity_exp_eq G_k P_k hf_cont.measurable hG_eq hf_int
  have h_eq : ∫ w, f w ∂G_k = m k * ∫ x,
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
        ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S)) := by
    dsimp only [G_k]
    rw [toMeasure_gibbsPrefixMarginal μ T m hm φ k.succ,
      integral_map (measurable_coordProj _).aemeasurable hf_cont.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp [f]
    have hs_eq : coordProj (prefixPSet T k.succ) (patchCoord (prefixPSet T k.succ) x₀
        (coordProj (prefixPSet T k.succ) x)) = coordProj (prefixPSet T k.succ) x := by simp
    have hc_eq : coordProj (prefixPSet T k.castSucc) (patchCoord (prefixPSet T k.succ) x₀
        (coordProj (prefixPSet T k.succ) x)) = coordProj (prefixPSet T k.castSucc) x := by
      rw [← subCoordProj_comp_coordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)),
        ← subCoordProj_comp_coordProj (prefixPSet_mono T (Fin.castSucc_le_succ k)) x, hs_eq]
    rw [parisiPhi_eq_of_coordProj μ T m φ k.succ hs_eq,
      parisiPhi_eq_of_coordProj μ T m φ k.castSucc hc_eq]
  rw [stepKL_def]; rwa [h_eq] at hkl

theorem stepKL_eq_ofReal {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) :
    stepKL μ T m hm φ k = ENNReal.ofReal (m k * ∫ x,
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
        ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S))) :=
  (stepKL_eq_ofReal_and_nonneg μ T hm φ k).1

theorem stepKL_ne_top {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    stepKL μ T m hm φ k ≠ ∞ := by rw [stepKL_eq_ofReal]; exact ENNReal.ofReal_ne_top

theorem toReal_stepKL {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    (stepKL μ T m hm φ k).toReal = m k * ∫ x,
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
        ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S)) := by
  obtain ⟨heq, hnn⟩ := stepKL_eq_ofReal_and_nonneg μ T hm φ k; rw [heq, ENNReal.toReal_ofReal hnn]

theorem klDiv_gibbs_eq_ofReal {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    klDiv (gibbsMeasure μ T m hm φ : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) =
      ENNReal.ofReal (∑ k : Fin n, m k * ∫ x,
        (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)
          ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S))) := by
  let G := (gibbsMeasure μ T m hm φ : Measure (PSet n → S))
  let P := (productPSet μ : Measure (PSet n → S))
  have hf_cont : Continuous (fun x : PSet n → S ↦
      ∑ k : Fin n, m k * (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((continuous_parisiPhi μ T hm φ k.succ).sub (continuous_parisiPhi μ T hm φ k.castSucc))
  have hG_eq : G = P.withDensity fun x ↦ ENNReal.ofReal (Real.exp
      (∑ k : Fin n, m k * (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x))) := by
    rw [show G = gibbsRawMeasure μ T m φ from rfl, gibbsRawMeasure_def]
    congr 1; ext x; rw [gibbsDensity_def]
  have hf_int_k (k : Fin n) := integrable_mul_parisiPhi_sub μ T hm φ k (m k) G
  have hkl := (klDiv_withDensity_exp_eq G P hf_cont.measurable hG_eq
    (integrable_finsetSum _ fun k _ ↦ hf_int_k k)).1
  rw [integral_finsetSum _ fun k _ ↦ hf_int_k k] at hkl
  rw [hkl]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

theorem klDiv_gibbs_eq_sum_stepKL {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    klDiv (gibbsMeasure μ T m hm φ : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) =
      ∑ k : Fin n, stepKL μ T m hm φ k := by
  rw [klDiv_gibbs_eq_ofReal, ENNReal.ofReal_sum_of_nonneg
    (fun k _ ↦ (stepKL_eq_ofReal_and_nonneg μ T hm φ k).2)]
  exact Finset.sum_congr rfl fun k _ ↦ (stepKL_eq_ofReal μ T hm φ k).symm

theorem klDiv_gibbs_ne_top {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    klDiv (gibbsMeasure μ T m hm φ : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S)) ≠ ∞ := by
  rw [klDiv_gibbs_eq_ofReal]; exact ENNReal.ofReal_ne_top

theorem toReal_klDiv_gibbs_eq_sum {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ) :
    (klDiv (gibbsMeasure μ T m hm φ : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S))).toReal =
      ∑ k : Fin n, (stepKL μ T m hm φ k).toReal := by
  rw [klDiv_gibbs_eq_sum_stepKL, ENNReal.toReal_sum (fun k _ ↦ stepKL_ne_top μ T hm φ k)]

/-- Transition kernel from `prefixPSet T k.castSucc → S` to `levelSet T k → S`. -/
def gibbsPrefixStepKernel (m : Fin n → ℝ) (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) : Kernel (prefixPSet T k.castSucc → S) (levelSet T k → S) :=
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  Kernel.comap (gibbsStepKernel μ T m hm φ k) (patchCoord (prefixPSet T k.castSucc) x₀)
    (measurable_patchCoord_snd (prefixPSet T k.castSucc) x₀)

instance instIsMarkovKernel_gibbsPrefixStepKernel (m : Fin n → ℝ) (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    IsMarkovKernel (gibbsPrefixStepKernel μ T m hm φ k) := by
  dsimp [gibbsPrefixStepKernel]; infer_instance

theorem gibbsPrefixStepKernel_apply {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) (x : PSet n → S) :
    gibbsPrefixStepKernel μ T m hm φ k (coordProj (prefixPSet T k.castSucc) x) =
      gibbsStepKernel μ T m hm φ k x := by
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  change gibbsStepKernel μ T m hm φ k (patchCoord (prefixPSet T k.castSucc) x₀
    (coordProj (prefixPSet T k.castSucc) x)) = gibbsStepKernel μ T m hm φ k x
  rw [gibbsStepKernel_apply, gibbsStepKernel_apply]; congr 1; ext y
  have hdisj := disjoint_prefixPSet_levelSet T k
  have hcast : coordProj (prefixPSet T k.castSucc) (patchCoord (levelSet T k)
      (patchCoord (prefixPSet T k.castSucc) x₀ (coordProj (prefixPSet T k.castSucc) x)) y) =
      coordProj (prefixPSet T k.castSucc) (patchCoord (levelSet T k) x y) := by
    rw [coordProj_patchCoord_of_disjoint hdisj, coordProj_patchCoord_of_disjoint hdisj,
      coordProj_patchCoord_eq_self]
  have hsucc : coordProj (prefixPSet T k.succ) (patchCoord (levelSet T k)
      (patchCoord (prefixPSet T k.castSucc) x₀ (coordProj (prefixPSet T k.castSucc) x)) y) =
      coordProj (prefixPSet T k.succ) (patchCoord (levelSet T k) x y) := by
    rw [prefixPSet_succ]; exact patchCoord_eqOn_union y (by simp)
  simp_rw [gibbsStepDensity_def]
  rw [parisiPhi_eq_of_coordProj μ T m φ k.succ hsucc,
    parisiPhi_eq_of_coordProj μ T m φ k.castSucc hcast]

private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ σ : Measure α) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (e : α ≃ᵐ β) :
    klDiv (ρ.map e) (σ.map e) = klDiv ρ σ :=
  le_antisymm (klDiv_map_le _ _ e.measurable)
    (by simpa [Measure.map_map e.symm.measurable e.measurable] using
      klDiv_map_le (ρ.map e) (σ.map e) e.symm.measurable)

theorem stepKL_eq_klDiv_marginal_compProd {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    stepKL μ T m hm φ k =
      klDiv ((gibbsPrefixMarginal μ T m hm φ k.castSucc : Measure _) ⊗ₘ
          gibbsPrefixStepKernel μ T m hm φ k)
        ((gibbsPrefixMarginal μ T m hm φ k.castSucc : Measure _).prod
          (marginal (productPSet μ) (levelSet T k) : Measure _)) := by
  let x₀ : PSet n → S := (nonempty_of_isProbabilityMeasure (productPSet μ : Measure _)).some
  let e := prefixSuccMeasurableEquiv (S := S) T k
  have hLHS : (gibbsPrefixMarginal μ T m hm φ k.succ : Measure _) =
      ((gibbsPrefixMarginal μ T m hm φ k.castSucc : Measure _) ⊗ₘ
        gibbsPrefixStepKernel μ T m hm φ k).map e := by
    refine Measure.ext fun s hs ↦ ?_
    let d_succ (w : prefixPSet T k.succ → S) : ℝ≥0∞ :=
      gibbsPrefixDensity μ T m φ k.succ (patchCoord (prefixPSet T k.succ) x₀ w)
    have hd_succ : Measurable d_succ := (measurable_gibbsPrefixDensity μ T hm φ k.succ).comp
      (measurable_patchCoord_snd (prefixPSet T k.succ) x₀)
    have hd_cast : Measurable (fun u : prefixPSet T k.castSucc → S ↦
        gibbsPrefixDensity μ T m φ k.castSucc (patchCoord (prefixPSet T k.castSucc) x₀ u)) :=
      (measurable_gibbsPrefixDensity μ T hm φ k.castSucc).comp
        (measurable_patchCoord_snd (prefixPSet T k.castSucc) x₀)
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.succ x₀,
      toMeasure_gibbsPrefixMarginal_eq_withDensity μ T hm φ k.castSucc x₀,
      withDensity_apply _ hs, ← lintegral_indicator hs,
      ← (measurePreserving_prefixSuccMeasurableEquiv μ T k).lintegral_comp (hd_succ.indicator hs),
      lintegral_prod (fun z ↦ s.indicator d_succ (prefixSuccMeasurableEquiv T k z))
        ((hd_succ.indicator hs).comp e.measurable).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hd_cast (Kernel.measurable_kernel_prodMk_left
        (κ := gibbsPrefixStepKernel μ T m hm φ k) (e.measurable hs))]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hu_eq : gibbsPrefixStepKernel μ T m hm φ k u =
        (marginal (productPSet μ) (levelSet T k) : Measure _).withDensity fun v ↦
          gibbsStepDensity μ T m φ k (patchCoord (levelSet T k)
            (patchCoord (prefixPSet T k.castSucc) x₀ u) v) := by
      have h := gibbsPrefixStepKernel_apply μ T hm φ k (patchCoord (prefixPSet T k.castSucc) x₀ u)
      rwa [coordProj_patchCoord_eq_self, gibbsStepKernel_apply] at h
    let s_u : Set (levelSet T k → S) := Prod.mk u ⁻¹' (⇑e ⁻¹' s)
    have hset : MeasurableSet s_u := (e.measurable hs).preimage measurable_prodMk_left
    have hv_m : Measurable (fun v : levelSet T k → S ↦ gibbsStepDensity μ T m φ k
        (patchCoord (levelSet T k) (patchCoord (prefixPSet T k.castSucc) x₀ u) v)) :=
      (measurable_gibbsStepDensity μ T hm φ k).comp (measurable_patchCoord_snd (levelSet T k) _)
    dsimp only [Pi.mul_apply]
    rw [hu_eq, withDensity_apply _ hset, ← lintegral_indicator hset,
      ← lintegral_const_mul _ (hv_m.indicator hset)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
    by_cases hv : e (u, v) ∈ s
    · have hvu : v ∈ s_u := hv
      rw [Set.indicator_of_mem hvu, Set.indicator_of_mem (by simpa [e] using hv)]
      dsimp [d_succ, e]; rw [prefixSuccMeasurableEquiv_apply, patchCoord_prefixSuccEquiv,
        gibbsPrefixDensity_succ, gibbsPrefixDensity_eq_of_coordProj μ T m φ k.castSucc
          (coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet T k) _ v)]
    · have hvu : v ∉ s_u := hv
      rw [Set.indicator_of_notMem hvu, Set.indicator_of_notMem (by simpa [e] using hv), mul_zero]
  rw [stepKL_def, hLHS, toMeasure_marginalProd_prefixSucc_eq_map_prod,
    klDiv_map_measurableEquiv _ _ e]

end GibbsPolish

end GibbsMeasure

end Papers.arxiv_2106_07279
