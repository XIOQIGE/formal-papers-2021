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
public import PaperLib.Probability.LargeDeviations.SanovPolish
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Convex
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Relative Entropy Properties and Variational Constraint Structure

Product measure splitting, invariance and monotonicity of relative entropy under coordinate
projections and measurable equivalences, the conditional chain rule (Lemma 3.1), weak lower
semicontinuity (Lemma 3.2), compactness and closedness of entropic side-constraint sets, and
strictly interior convex mixtures for the Boltzmann-Gibbs variational principle.

## Main declarations

- `klDiv_map_measurableEquiv`, `measurePreserving_coordProj_pi`,
  `measurePreserving_coordSplitMeasurableEquiv_pi`, `klDiv_psetMarginal_univ`,
  `klDiv_marginal_mono`, `klDiv_psetMarginal_le_klDiv`:
  invariance, splitting, and data-processing monotonicity of relative entropy on marginals.
- `klDiv_eq_klDiv_marginal_add_klDiv_marginalProd`, `klDiv_eq_klDiv_psetMarginal_add`,
  `klDiv_marginal_le_klDiv`:
  chain rule and monotonicity for relative entropy (Lemma 3.1).
- `lowerSemicontinuous_klDiv_left`, `lowerSemicontinuous_klDiv_marginalProd`:
  weak lower semicontinuity of relative entropy and semidirect product entropy (Lemma 3.2).
- `isClosed_constraintSet`, `isClosed_feasibleSet`, `isClosed_chainFeasibleSet`,
  `isCompact_constraintSet_univ`, `isCompact_feasibleSet`, `isCompact_chainFeasibleSet`:
  closedness and Polish compactness of side-constraint sets.
- `mixProbMeasure`, `klDiv_mixProbMeasure_le`,
  `mix_mem_strictConstraintSet_of_mem_constraintSet`, `exists_strict_near_gibbsValue`,
  `exists_strict_near_chainGibbsValue`, `gibbsValue_le_chainGibbsValue`:
  convex mixtures, strict interior approximation, and comparison of Gibbs values.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 3: Lemma `\label{relen_basic_prop}`,
  Lemma `\label{semicont}`, and Section 3 proof of `\label{teor_Gibbs}` (compactness and strict
  interior convex approximation `\nu_\lambda`).
- Section 4: inequality `f(\phi) \le f^T(\phi)` via `feasibleSet \subseteq chainFeasibleSet`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Product measure splitting, equivalence invariance, and data processing -/

section SplitAndInvariance

private theorem measurable_coordSplitEquiv_symm {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (B : Finset ι) :
    Measurable (coordSplitEquiv (S := S) B).symm := by
  have h : ((coordSplitEquiv (S := S) B).symm : (B → S) × (↥Bᶜ → S) → ι → S) =
      (coordSplitMeasurableEquiv (S := S) B).symm :=
    funext fun p ↦ (coordSplitMeasurableEquiv_symm_apply B p).symm
  rw [h]
  exact (coordSplitMeasurableEquiv B).symm.measurable

theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  conv_lhs => rw [← hμ, ← hν]
  exact klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

theorem klDiv_map_measurableEquiv_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : ProbabilityMeasure α) :
    klDiv ((μ.map e : ProbabilityMeasure β) : Measure β)
        ((ν.map e : ProbabilityMeasure β) : Measure β) =
      klDiv (μ : Measure α) (ν : Measure α) := by
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact klDiv_map_measurableEquiv e (μ : Measure α) (ν : Measure α)

theorem measurePreserving_coordProj_pi {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    MeasurePreserving (coordProj (S := S) B)
      (Measure.pi fun i ↦ (μ i : Measure S))
      (Measure.pi fun i : B ↦ (μ i.1 : Measure S)) := by
  classical
  refine ⟨measurable_coordProj B, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_coordProj B) (MeasurableSet.univ_pi hs)]
  have hpre : (coordProj (S := S) B) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι ↦ if hi : i ∈ B then s ⟨i, hi⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, coordProj_apply,
      Subtype.forall]
    constructor
    · intro hx i
      split_ifs with hi
      · exact hx i hi
      · exact Set.mem_univ _
    · intro hx i hi
      simpa [hi] using hx i
  rw [hpre, Measure.pi_pi]
  rw [← B.prod_mul_prod_compl (fun i ↦ (μ i : Measure S)
    (if hi : i ∈ B then s ⟨i, hi⟩ else Set.univ))]
  have h1 : (∏ i ∈ B, (μ i : Measure S) (if hi : i ∈ B then s ⟨i, hi⟩ else Set.univ)) =
      ∏ i : B, (μ i.1 : Measure S) (s i) := by
    rw [← Finset.prod_coe_sort B]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.2]
  have h2 : (∏ i ∈ Bᶜ, (μ i : Measure S) (if hi : i ∈ B then s ⟨i, hi⟩ else Set.univ)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hni : i ∉ B := Finset.mem_compl.1 hi
    simp [hni]
  rw [h1, h2, mul_one]

theorem toMeasure_marginal_pi {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) =
      Measure.pi fun i : B ↦ (μ i.1 : Measure S) := by
  rw [toMeasure_marginal, ProbabilityMeasure.toMeasure_pi]
  exact (measurePreserving_coordProj_pi μ B).map_eq

@[simp]
theorem marginal_pi {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    marginal (ProbabilityMeasure.pi μ) B = ProbabilityMeasure.pi fun i : B ↦ μ i.1 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_marginal_pi, ProbabilityMeasure.toMeasure_pi]

theorem toMeasure_psetMarginal_productPSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) =
      Measure.pi fun A : subPSet J ↦ (μ A.1 : Measure S) := by
  rw [psetMarginal_def, productPSet_def, toMeasure_marginal_pi]

@[simp]
theorem psetMarginal_productPSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    psetMarginal (productPSet μ) J = ProbabilityMeasure.pi fun A : subPSet J ↦ μ A.1 := by
  rw [psetMarginal_def, productPSet_def, marginal_pi]

theorem measurePreserving_coordSplitMeasurableEquiv_pi {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    MeasurePreserving (coordSplitMeasurableEquiv (S := S) B)
      (Measure.pi fun i ↦ (μ i : Measure S))
      ((marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)).prod
        (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S))) := by
  rw [toMeasure_marginal_pi, toMeasure_marginal_pi]
  set e := (coordSplitMeasurableEquiv (S := S) B).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (e ⁻¹' Set.univ.pi s) =
      (Set.univ.pi fun i : B ↦ s i.1) ×ˢ (Set.univ.pi fun i : ↥Bᶜ ↦ s i.1) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      e, coordSplitMeasurableEquiv_symm_apply]
    constructor
    · intro hp
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [coordSplitEquiv_symm_apply_mem B p i.2] using hp i.1
      · simpa [coordSplitEquiv_symm_apply_not_mem B p (Finset.mem_compl.1 i.2)] using hp i.1
    · rintro ⟨hp1, hp2⟩ i
      by_cases hi : i ∈ B
      · simpa [coordSplitEquiv_symm_apply_mem B p hi] using hp1 ⟨i, hi⟩
      · simpa [coordSplitEquiv_symm_apply_not_mem B p hi] using hp2 ⟨i, Finset.mem_compl.2 hi⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  rw [← B.prod_mul_prod_compl (fun i ↦ (μ i : Measure S) (s i))]
  rw [← Finset.prod_coe_sort B, ← Finset.prod_coe_sort Bᶜ]

theorem map_coordSplit_marginalProd {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    (marginalProd ν μ B : Measure (ι → S)).map (coordSplitMeasurableEquiv (S := S) B) =
      (marginal ν B : Measure (B → S)).prod (marginal μ Bᶜ : Measure (↥Bᶜ → S)) := by
  rw [toMeasure_marginalProd, Measure.map_map (coordSplitMeasurableEquiv (S := S) B).measurable
    (measurable_coordSplitEquiv_symm B)]
  have hcomp : ((coordSplitMeasurableEquiv (S := S) B : (ι → S) → (B → S) × (↥Bᶜ → S)) ∘
      (coordSplitEquiv (S := S) B).symm) = id := by
    ext p <;> simp
  rw [hcomp, Measure.map_id]

@[simp]
theorem marginal_marginalProd_left {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    marginal (marginalProd ν μ B) B = marginal ν B := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_marginal, toMeasure_marginalProd,
    Measure.map_map (measurable_coordProj B) (measurable_coordSplitEquiv_symm B)]
  have hcomp : (coordProj (S := S) B ∘ (coordSplitEquiv (S := S) B).symm) = Prod.fst := by
    ext p i; simp [coordSplitEquiv_symm_apply_mem B p i.2]
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

@[simp]
theorem marginal_marginalProd_right {ι S : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    marginal (marginalProd ν μ B) Bᶜ = marginal μ Bᶜ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_marginal, toMeasure_marginalProd,
    Measure.map_map (measurable_coordProj Bᶜ) (measurable_coordSplitEquiv_symm B)]
  have hcomp : (coordProj (S := S) Bᶜ ∘ (coordSplitEquiv (S := S) B).symm) = Prod.snd := by
    ext p i
    simp [coordSplitEquiv_symm_apply_not_mem B p (Finset.mem_compl.1 i.2)]
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

/-- Restriction of coordinates from `C` to `B` for `B ⊆ C`. -/
private def coordRestrict {ι S : Type*} {B C : Finset ι} (hBC : B ⊆ C) (x : C → S) : B → S :=
  fun i ↦ x ⟨i.1, hBC i.2⟩

private theorem measurable_coordRestrict {ι S : Type*} [MeasurableSpace S] {B C : Finset ι}
    (hBC : B ⊆ C) : Measurable (coordRestrict (S := S) hBC) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

theorem klDiv_marginal_mono {ι S : Type*} [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (ι → S)) {B C : Finset ι} (hBC : B ⊆ C) :
    klDiv (marginal ν B : Measure (B → S)) (marginal μ B : Measure (B → S)) ≤
      klDiv (marginal ν C : Measure (C → S)) (marginal μ C : Measure (C → S)) := by
  have hcomp : coordRestrict (S := S) hBC ∘ coordProj C = coordProj B :=
    funext fun x ↦ funext fun i ↦ by simp [coordRestrict, coordProj_apply]
  have hmap (ρ : ProbabilityMeasure (ι → S)) :
      (marginal ρ C : Measure (C → S)).map (coordRestrict hBC) =
        (marginal ρ B : Measure (B → S)) := by
    rw [toMeasure_marginal, toMeasure_marginal,
      Measure.map_map (measurable_coordRestrict hBC) (measurable_coordProj C), hcomp]
  rw [← hmap ν, ← hmap μ]
  exact klDiv_map_le _ _ (measurable_coordRestrict hBC)

theorem klDiv_marginal_le_klDiv {ι S : Type*} [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    klDiv (marginal ν B : Measure (B → S)) (marginal μ B : Measure (B → S)) ≤
      klDiv (ν : Measure (ι → S)) (μ : Measure (ι → S)) := by
  rw [toMeasure_marginal, toMeasure_marginal]
  exact klDiv_map_le (ν : Measure (ι → S)) (μ : Measure (ι → S)) (measurable_coordProj B)

theorem klDiv_psetMarginal_mono {n : ℕ} {S : Type*} [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (PSet n → S)) {J K : Finset (Fin n)} (hJK : J ⊆ K) :
    klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal μ J : Measure (subPSet J → S)) ≤
      klDiv (psetMarginal ν K : Measure (subPSet K → S))
        (psetMarginal μ K : Measure (subPSet K → S)) := by
  simp only [psetMarginal_def]
  exact klDiv_marginal_mono ν μ (subPSet_mono hJK)

theorem klDiv_psetMarginal_le_klDiv {n : ℕ} {S : Type*} [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (PSet n → S)) (J : Finset (Fin n)) :
    klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal μ J : Measure (subPSet J → S)) ≤
      klDiv (ν : Measure (PSet n → S)) (μ : Measure (PSet n → S)) := by
  simp only [psetMarginal_def]
  exact klDiv_marginal_le_klDiv ν μ (subPSet J)

/-- Canonical measurable equivalence between `ι → S` and `↥(Finset.univ : Finset ι) → S`. -/
private def univCoordMeasurableEquiv (ι S : Type*) [Fintype ι] [MeasurableSpace S] :
    (ι → S) ≃ᵐ (↥(Finset.univ : Finset ι) → S) where
  toFun := coordProj Finset.univ
  invFun x i := x ⟨i, Finset.mem_univ i⟩
  left_inv x := funext fun i ↦ coordProj_apply _ x ⟨i, Finset.mem_univ i⟩
  right_inv _ := funext fun i ↦ coordProj_apply _ _ i
  measurable_toFun := measurable_coordProj Finset.univ
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

theorem klDiv_marginal_univ {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (ι → S)) :
    klDiv (marginal ν Finset.univ : Measure (↥(Finset.univ : Finset ι) → S))
        (marginal μ Finset.univ : Measure (↥(Finset.univ : Finset ι) → S)) =
      klDiv (ν : Measure (ι → S)) (μ : Measure (ι → S)) := by
  rw [toMeasure_marginal, toMeasure_marginal]
  exact klDiv_map_measurableEquiv (univCoordMeasurableEquiv ι S)
    (ν : Measure (ι → S)) (μ : Measure (ι → S))

theorem klDiv_psetMarginal_univ {n : ℕ} {S : Type*} [MeasurableSpace S]
    (ν μ : ProbabilityMeasure (PSet n → S)) :
    klDiv (psetMarginal ν Finset.univ : Measure (subPSet (Finset.univ : Finset (Fin n)) → S))
        (psetMarginal μ Finset.univ : Measure (subPSet (Finset.univ : Finset (Fin n)) → S)) =
      klDiv (ν : Measure (PSet n → S)) (μ : Measure (PSet n → S)) := by
  simp only [psetMarginal_def, toMeasure_marginal]
  have heq : (subPSet (Finset.univ : Finset (Fin n))) = Finset.univ := subPSet_univ
  let e : (PSet n → S) ≃ᵐ (subPSet (Finset.univ : Finset (Fin n)) → S) :=
    { toFun := coordProj (subPSet Finset.univ)
      invFun := fun x A ↦ x ⟨A, heq.symm ▸ Finset.mem_univ A⟩
      left_inv := fun x ↦ funext fun A ↦ coordProj_apply _ x ⟨A, heq.symm ▸ Finset.mem_univ A⟩
      right_inv := fun _ ↦ funext fun A ↦ coordProj_apply _ _ A
      measurable_toFun := measurable_coordProj (subPSet Finset.univ)
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
  exact klDiv_map_measurableEquiv e (ν : Measure (PSet n → S)) (μ : Measure (PSet n → S))

end SplitAndInvariance

/-! ### 2. Lemma 3.1: Chain rule and marginal monotonicity for relative entropy -/

section ChainRule

/-- **Lemma 3.1 (chain rule for relative entropy, `chain_rule`)**:
For any probability measure `ν` and product measure `μ = ⨂ᵢ μᵢ` on `ι → S` with `S` standard
Borel, and any subset `B ⊆ ι`,
`H(ν | μ) = H(ν^{(B)} | μ^{(B)}) + H(ν | ν^{(B)} ⊗ μ^{(Bᶜ)})`. -/
theorem klDiv_eq_klDiv_marginal_add_klDiv_marginalProd {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] [StandardBorelSpace S]
    (ν : ProbabilityMeasure (ι → S)) (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    klDiv (ν : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S)) =
      klDiv (marginal ν B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
      klDiv (ν : Measure (ι → S))
        (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)) := by
  let e := coordSplitMeasurableEquiv (S := S) B
  let νs : Measure ((B → S) × (↥Bᶜ → S)) := (ν : Measure (ι → S)).map e
  have hνs_prob : IsProbabilityMeasure νs :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hfst : νs.fst = (marginal ν B : Measure (B → S)) := by
    have hcomp : Prod.fst ∘ (e : (ι → S) → (B → S) × (↥Bᶜ → S)) = coordProj B := by
      ext x i
      simp [e, coordSplitMeasurableEquiv_apply, coordProj_apply]
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable, hcomp, toMeasure_marginal]
  have hne : Nonempty (↥Bᶜ → S) := by
    obtain ⟨x⟩ := ν.nonempty
    exact ⟨fun i ↦ x i.1⟩
  have hdis : νs.fst ⊗ₘ νs.condKernel = νs := Measure.disintegrate νs νs.condKernel
  have hπ_map : (ProbabilityMeasure.pi μ : Measure (ι → S)).map e =
      (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) ⊗ₘ
        Kernel.const (B → S) (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S)) := by
    rw [ProbabilityMeasure.toMeasure_pi,
      (measurePreserving_coordSplitMeasurableEquiv_pi μ B).map_eq,
      Measure.compProd_const]
  have hmp_map : νs.fst ⊗ₘ
      Kernel.const (B → S) (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S)) =
      (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)).map e := by
    rw [hfst, Measure.compProd_const, map_coordSplit_marginalProd]
  calc klDiv (ν : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S))
      = klDiv νs ((ProbabilityMeasure.pi μ : Measure (ι → S)).map e) :=
        (klDiv_map_measurableEquiv e _ _).symm
    _ = klDiv (νs.fst ⊗ₘ νs.condKernel)
          ((marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) ⊗ₘ
            Kernel.const (B → S)
              (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S))) := by
        rw [hdis, hπ_map]
    _ = klDiv νs.fst (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
          klDiv (νs.fst ⊗ₘ νs.condKernel)
            (νs.fst ⊗ₘ
              Kernel.const (B → S) (marginal (ProbabilityMeasure.pi μ) Bᶜ : Measure (↥Bᶜ → S))) :=
        InformationTheory.klDiv_compProd_eq_add _ _ _ _
    _ = klDiv (marginal ν B : Measure (B → S))
          (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
          klDiv νs ((marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)).map e) := by
        rw [hdis, hmp_map, hfst]
    _ = klDiv (marginal ν B : Measure (B → S))
          (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) +
          klDiv (ν : Measure (ι → S))
            (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)) := by
        rw [klDiv_map_measurableEquiv e]

/-- Chain rule specialized to `PSet n` and `subPSet J` (Lemma 3.1). -/
theorem klDiv_eq_klDiv_psetMarginal_add {n : ℕ} {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (ν : ProbabilityMeasure (PSet n → S))
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) =
      klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) +
      klDiv (ν : Measure (PSet n → S))
        (marginalProd ν (productPSet μ) (subPSet J) : Measure (PSet n → S)) := by
  simp only [productPSet_def, psetMarginal_def]
  exact klDiv_eq_klDiv_marginal_add_klDiv_marginalProd ν μ (subPSet J)

theorem toReal_klDiv_eq_toReal_klDiv_marginal_add {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] [StandardBorelSpace S]
    {ν : ProbabilityMeasure (ι → S)} {μ : ι → ProbabilityMeasure S} (B : Finset ι)
    (hfin : klDiv (ν : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S)) ≠ ∞) :
    (klDiv (ν : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S))).toReal =
      (klDiv (marginal ν B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S))).toReal +
      (klDiv (ν : Measure (ι → S))
        (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S))).toReal := by
  have heq := klDiv_eq_klDiv_marginal_add_klDiv_marginalProd ν μ B
  have h12 : klDiv (marginal ν B : Measure (B → S))
        (marginal (ProbabilityMeasure.pi μ) B : Measure (B → S)) ≠ ∞ ∧
      klDiv (ν : Measure (ι → S))
        (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)) ≠ ∞ := by
    rw [← ENNReal.add_ne_top, ← heq]
    exact hfin
  rw [heq, ENNReal.toReal_add h12.1 h12.2]

theorem klDiv_marginalProd_le {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S] [StandardBorelSpace S]
    (ν : ProbabilityMeasure (ι → S)) (μ : ι → ProbabilityMeasure S) (B : Finset ι) :
    klDiv (ν : Measure (ι → S)) (marginalProd ν (ProbabilityMeasure.pi μ) B : Measure (ι → S)) ≤
      klDiv (ν : Measure (ι → S)) (ProbabilityMeasure.pi μ : Measure (ι → S)) := by
  rw [klDiv_eq_klDiv_marginal_add_klDiv_marginalProd ν μ B]
  exact le_add_self

theorem toReal_klDiv_marginal_le_toReal_klDiv {ι S : Type*} [MeasurableSpace S]
    {ν μ : ProbabilityMeasure (ι → S)} (B : Finset ι)
    (hfin : klDiv (ν : Measure (ι → S)) (μ : Measure (ι → S)) ≠ ∞) :
    (klDiv (marginal ν B : Measure (B → S)) (marginal μ B : Measure (B → S))).toReal ≤
      (klDiv (ν : Measure (ι → S)) (μ : Measure (ι → S))).toReal :=
  ENNReal.toReal_mono hfin (klDiv_marginal_le_klDiv ν μ B)

theorem toReal_klDiv_psetMarginal_le_toReal_klDiv {n : ℕ} {S : Type*} [MeasurableSpace S]
    {ν μ : ProbabilityMeasure (PSet n → S)} (J : Finset (Fin n))
    (hfin : klDiv (ν : Measure (PSet n → S)) (μ : Measure (PSet n → S)) ≠ ∞) :
    (klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal μ J : Measure (subPSet J → S))).toReal ≤
      (klDiv (ν : Measure (PSet n → S)) (μ : Measure (PSet n → S))).toReal :=
  ENNReal.toReal_mono hfin (klDiv_psetMarginal_le_klDiv ν μ J)

end ChainRule

/-! ### 3. Lemma 3.2: Weak lower semicontinuity of relative entropies -/

section Semicontinuity

/-- **Lemma 3.2 (part 1, `semicont`)**: `ν ↦ H(ν | μ)` is weakly lower semicontinuous. -/
theorem lowerSemicontinuous_klDiv_left {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure E) :
    LowerSemicontinuous fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) (μ : Measure E) :=
  (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := E)).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ProbabilityMeasure E ↦ μ))

/-- **Lemma 3.2 (part 2, `semicont`)**: `ν ↦ H(ν | ν^{(B)} ⊗ μ^{(Bᶜ)})` is weakly lower
semicontinuous. -/
theorem lowerSemicontinuous_klDiv_marginalProd {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    LowerSemicontinuous fun ν : ProbabilityMeasure (ι → S) ↦
      klDiv (ν : Measure (ι → S)) (marginalProd ν μ B : Measure (ι → S)) :=
  (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ι → S)).comp
    (continuous_id.prodMk (continuous_marginalProd μ B))

theorem lowerSemicontinuous_klDiv_psetMarginal {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : ProbabilityMeasure (PSet n → S))
    (J : Finset (Fin n)) :
    LowerSemicontinuous fun ν : ProbabilityMeasure (PSet n → S) ↦
      klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal μ J : Measure (subPSet J → S)) := by
  have hcont : Continuous (fun ν : ProbabilityMeasure (PSet n → S) ↦ psetMarginal ν J) := by
    simpa only [psetMarginal_def] using continuous_marginal (S := S) (subPSet J)
  exact (lowerSemicontinuous_klDiv_left (psetMarginal μ J)).comp hcont

end Semicontinuity

/-! ### 4. Side constraints, compactness, convexity, and strict interior approximation -/

section ConstraintsAndConvexity

/-- On `n = 0`, `PSet 0` is empty so `PSet 0 → S` supports only a single probability measure. -/
private theorem eq_of_n_eq_zero {S : Type*} [MeasurableSpace S]
    (ν₁ ν₂ : ProbabilityMeasure (PSet 0 → S)) : ν₁ = ν₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  have : IsEmpty (PSet 0) := ⟨fun J ↦ by
    obtain ⟨i, _⟩ := J.2
    exact Fin.elim0 i⟩
  have : Subsingleton (PSet 0 → S) := ⟨fun _ _ ↦ funext fun x ↦ IsEmpty.elim inferInstance x⟩
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    rw [hs, measure_univ, measure_univ]

theorem klDiv_le_of_mem_constraintSet_univ {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ constraintSet n μ Finset.univ) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≤
      ENNReal.ofReal (Real.log 2) := by
  rw [← klDiv_psetMarginal_univ ν (productPSet μ)]
  have hle := (mem_constraintSet n μ Finset.univ ν).1 hν
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Real.log_pos one_lt_two).le]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [div_self hn0, one_mul]

theorem klDiv_ne_top_of_mem_constraintSet_univ {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ constraintSet n μ Finset.univ) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_of_mem_constraintSet_univ hν)

theorem feasibleSet_subset_constraintSet_univ {n : ℕ} {S : Type*} [MeasurableSpace S]
    (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S) :
    feasibleSet n μ ⊆ constraintSet n μ Finset.univ := fun ν hν ↦
  (mem_feasibleSet n μ ν).1 hν ⟨Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩

theorem chainFeasibleSet_subset_constraintSet_univ {n : ℕ} {S : Type*} [MeasurableSpace S]
    (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    chainFeasibleSet n μ T ⊆ constraintSet n μ Finset.univ := by
  intro ν hν
  let klast : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hklast : klast.succ = Fin.last n := Fin.ext (by simp [klast]; omega)
  have hmem := (mem_chainFeasibleSet n μ T ν).1 hν klast
  rwa [hklast, T.level_last] at hmem

theorem klDiv_le_of_mem_feasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ feasibleSet n μ) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≤
      ENNReal.ofReal (Real.log 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_of_n_eq_zero ν (productPSet μ), klDiv_self]
    exact bot_le
  · exact klDiv_le_of_mem_constraintSet_univ (feasibleSet_subset_constraintSet_univ hn μ hν)

theorem klDiv_ne_top_of_mem_feasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ feasibleSet n μ) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_of_mem_feasibleSet hν)

theorem klDiv_le_of_mem_chainFeasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ chainFeasibleSet n μ T) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≤
      ENNReal.ofReal (Real.log 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_of_n_eq_zero ν (productPSet μ), klDiv_self]
    exact bot_le
  · exact klDiv_le_of_mem_constraintSet_univ
      (chainFeasibleSet_subset_constraintSet_univ hn μ T hν)

theorem klDiv_ne_top_of_mem_chainFeasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ chainFeasibleSet n μ T) :
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_of_mem_chainFeasibleSet hν)

theorem strictConstraintSet_subset_constraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    strictConstraintSet n μ J ⊆ constraintSet n μ J := fun ν hν ↦
  (mem_constraintSet n μ J ν).2 ((mem_strictConstraintSet n μ J ν).1 hν).le

theorem iInter_strictConstraintSet_subset_feasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) :
    (⋂ J : PSet n, strictConstraintSet n μ J.1) ⊆ feasibleSet n μ := by
  intro ν hν
  rw [mem_feasibleSet]
  intro J
  exact strictConstraintSet_subset_constraintSet n μ J.1 ((Set.mem_iInter.1 hν) J)

theorem iInter_strictConstraintSet_subset_chainFeasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    (⋂ k : Fin n, strictConstraintSet n μ (T.level k.succ)) ⊆ chainFeasibleSet n μ T := by
  intro ν hν
  rw [mem_chainFeasibleSet]
  intro k
  exact strictConstraintSet_subset_constraintSet n μ (T.level k.succ) ((Set.mem_iInter.1 hν) k)

theorem productPSet_mem_constraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    productPSet μ ∈ constraintSet n μ J := by
  rw [mem_constraintSet, klDiv_self]
  exact bot_le

theorem productPSet_mem_feasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) :
    productPSet μ ∈ feasibleSet n μ := by
  rw [mem_feasibleSet]
  intro J
  exact productPSet_mem_constraintSet n μ J.1

theorem productPSet_mem_chainFeasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    productPSet μ ∈ chainFeasibleSet n μ T := by
  rw [mem_chainFeasibleSet]
  intro k
  exact productPSet_mem_constraintSet n μ (T.level k.succ)

theorem productPSet_mem_strictConstraintSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S) {J : Finset (Fin n)} (hJ : J.Nonempty) :
    productPSet μ ∈ strictConstraintSet n μ J := by
  rw [mem_strictConstraintSet, klDiv_self, ENNReal.ofReal_pos]
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hJ)
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  exact mul_pos (div_pos hcard hn') (Real.log_pos one_lt_two)

theorem isClosed_constraintSet (n : ℕ) {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S)
    (J : Finset (Fin n)) : IsClosed (constraintSet n μ J) := by
  rw [constraintSet_def]
  exact (lowerSemicontinuous_klDiv_psetMarginal (productPSet μ) J).isClosed_preimage _

theorem isClosed_feasibleSet (n : ℕ) {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) :
    IsClosed (feasibleSet n μ) := by
  rw [feasibleSet_def]
  exact isClosed_iInter fun J ↦ isClosed_constraintSet n μ J.1

theorem isClosed_chainFeasibleSet (n : ℕ) {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    IsClosed (chainFeasibleSet n μ T) := by
  rw [chainFeasibleSet_def]
  exact isClosed_iInter fun k ↦ isClosed_constraintSet n μ (T.level k.succ)

private theorem isCompact_of_isClosed_klDiv_le_log_two {n : ℕ} {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) {s : Set (ProbabilityMeasure (PSet n → S))}
    (hs_closed : IsClosed s)
    (hs_bound : ∀ ν ∈ s, klDiv (ν : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S)) ≤ ENNReal.ofReal (Real.log 2)) :
    IsCompact s := by
  have hsub_compact : IsCompact
      { ν : ProbabilityMeasure (PSet n → S) |
        TauCeti.Probability.sanovRate (productPSet μ) ν ≤ ENNReal.ofReal (Real.log 2) } :=
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish (productPSet μ)).isCompact_sublevel
      (ENNReal.ofReal (Real.log 2)) ENNReal.ofReal_ne_top
  refine hsub_compact.of_isClosed_subset hs_closed ?_
  intro ν hν
  rw [Set.mem_ofPred_eq, TauCeti.Probability.sanovRate_def]
  exact hs_bound ν hν

theorem isCompact_constraintSet_univ (n : ℕ) {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) :
    IsCompact (constraintSet n μ Finset.univ) :=
  isCompact_of_isClosed_klDiv_le_log_two μ (isClosed_constraintSet n μ Finset.univ)
    fun _ hν ↦ klDiv_le_of_mem_constraintSet_univ hν

theorem isCompact_feasibleSet (n : ℕ) {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) :
    IsCompact (feasibleSet n μ) :=
  isCompact_of_isClosed_klDiv_le_log_two μ (isClosed_feasibleSet n μ)
    fun _ hν ↦ klDiv_le_of_mem_feasibleSet hν

theorem isCompact_chainFeasibleSet (n : ℕ) {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    IsCompact (chainFeasibleSet n μ T) :=
  isCompact_of_isClosed_klDiv_le_log_two μ (isClosed_chainFeasibleSet n μ T)
    fun _ hν ↦ klDiv_le_of_mem_chainFeasibleSet hν

/-- Convex mixture `(1 - t) • μ + t • ν` of two probability measures for `0 ≤ t ≤ 1`. -/
def mixProbMeasure {E : Type*} [MeasurableSpace E] (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨NNReal.mk (1 - t) (sub_nonneg.2 ht₁) • (μ : Measure E) +
      NNReal.mk t ht₀ • (ν : Measure E), by
    constructor
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
    rw [← ENNReal.coe_add]
    have hsum : NNReal.mk (1 - t) (sub_nonneg.2 ht₁) + NNReal.mk t ht₀ = 1 :=
      Subtype.ext (by simp)
    rw [hsum, ENNReal.coe_one]⟩

theorem mixProbMeasure_def {E : Type*} [MeasurableSpace E] (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (μ ν : ProbabilityMeasure E) :
    (mixProbMeasure t ht₀ ht₁ μ ν : Measure E) =
      NNReal.mk (1 - t) (sub_nonneg.2 ht₁) • (μ : Measure E) +
        NNReal.mk t ht₀ • (ν : Measure E) := by rfl

@[simp]
theorem toMeasure_mixProbMeasure {E : Type*} [MeasurableSpace E] (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (μ ν : ProbabilityMeasure E) :
    (mixProbMeasure t ht₀ ht₁ μ ν : Measure E) =
      NNReal.mk (1 - t) (sub_nonneg.2 ht₁) • (μ : Measure E) +
        NNReal.mk t ht₀ • (ν : Measure E) := by rfl

theorem map_mixProbMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (μ ν : ProbabilityMeasure E)
    {f : E → F} (hf : Measurable f) :
    (mixProbMeasure t ht₀ ht₁ μ ν).map f =
      mixProbMeasure t ht₀ ht₁ (μ.map f) (ν.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_mixProbMeasure,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable,
    toMeasure_mixProbMeasure, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]

theorem marginal_mixProbMeasure {ι S : Type*} [MeasurableSpace S] (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (ν₁ ν₂ : ProbabilityMeasure (ι → S)) (B : Finset ι) :
    marginal (mixProbMeasure t ht₀ ht₁ ν₁ ν₂) B =
      mixProbMeasure t ht₀ ht₁ (marginal ν₁ B) (marginal ν₂ B) := by
  rw [marginal_def, marginal_def, marginal_def]
  exact map_mixProbMeasure t ht₀ ht₁ ν₁ ν₂ (measurable_coordProj B)

theorem psetMarginal_mixProbMeasure {n : ℕ} {S : Type*} [MeasurableSpace S] (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (ν₁ ν₂ : ProbabilityMeasure (PSet n → S)) (J : Finset (Fin n)) :
    psetMarginal (mixProbMeasure t ht₀ ht₁ ν₁ ν₂) J =
      mixProbMeasure t ht₀ ht₁ (psetMarginal ν₁ J) (psetMarginal ν₂ J) := by
  rw [psetMarginal_def, psetMarginal_def, psetMarginal_def]
  exact marginal_mixProbMeasure t ht₀ ht₁ ν₁ ν₂ (subPSet J)

theorem klDiv_mixProbMeasure_le {E : Type*} [MeasurableSpace E] (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (ν₁ ν₂ ρ : ProbabilityMeasure E) :
    klDiv (mixProbMeasure t ht₀ ht₁ ν₁ ν₂ : Measure E) (ρ : Measure E) ≤
      ENNReal.ofReal (1 - t) * klDiv (ν₁ : Measure E) (ρ : Measure E) +
        ENNReal.ofReal t * klDiv (ν₂ : Measure E) (ρ : Measure E) := by
  have hab : NNReal.mk (1 - t) (sub_nonneg.2 ht₁) + NNReal.mk t ht₀ = 1 :=
    Subtype.ext (by simp)
  rw [toMeasure_mixProbMeasure]
  have hle := TauCeti.klDiv_smul_add_smul_le (μ := (ν₁ : Measure E)) (ν := (ν₂ : Measure E))
    (ρ := (ρ : Measure E)) hab
  simpa [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 ht₁), ENNReal.ofReal_eq_coe_nnreal ht₀]
    using hle

theorem mix_mem_constraintSet_of_mem_constraintSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {J : Finset (Fin n)}
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ constraintSet n μ J)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    mixProbMeasure t ht₀ ht₁ ν (productPSet μ) ∈ constraintSet n μ J := by
  rw [mem_constraintSet, psetMarginal_mixProbMeasure]
  refine (klDiv_mixProbMeasure_le t ht₀ ht₁ _ _ _).trans ?_
  rw [klDiv_self, mul_zero, add_zero]
  have hle : klDiv (psetMarginal ν J : Measure (subPSet J → S))
      (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) ≤
      ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) :=
    (mem_constraintSet n μ J ν).1 hν
  calc ENNReal.ofReal (1 - t) * klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal (productPSet μ) J : Measure (subPSet J → S))
      ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hle bot_le
    _ ≤ 1 * ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.2 (by linarith)) bot_le
    _ = ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) := one_mul _

theorem mix_mem_strictConstraintSet_of_mem_constraintSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} {J : Finset (Fin n)} (hJ : J.Nonempty)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ constraintSet n μ J)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    mixProbMeasure t ht₀.le ht₁ ν (productPSet μ) ∈ strictConstraintSet n μ J := by
  rw [mem_strictConstraintSet, psetMarginal_mixProbMeasure]
  refine (klDiv_mixProbMeasure_le t ht₀.le ht₁ _ _ _).trans_lt ?_
  rw [klDiv_self, mul_zero, add_zero]
  have hbound_pos : 0 < (J.card : ℝ) / (n : ℝ) * Real.log 2 := by
    have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hJ)
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    exact mul_pos (div_pos hcard hn') (Real.log_pos one_lt_two)
  have hle : klDiv (psetMarginal ν J : Measure (subPSet J → S))
      (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) ≤
      ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) :=
    (mem_constraintSet n μ J ν).1 hν
  calc ENNReal.ofReal (1 - t) * klDiv (psetMarginal ν J : Measure (subPSet J → S))
        (psetMarginal (productPSet μ) J : Measure (subPSet J → S))
      ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hle bot_le
    _ = ENNReal.ofReal ((1 - t) * ((J.card : ℝ) / (n : ℝ) * Real.log 2)) :=
        (ENNReal.ofReal_mul (sub_nonneg.2 ht₁)).symm
    _ < ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) := by
        rw [ENNReal.ofReal_lt_ofReal_iff hbound_pos]
        nlinarith

theorem mix_mem_feasibleSet_of_mem_feasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ feasibleSet n μ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    mixProbMeasure t ht₀ ht₁ ν (productPSet μ) ∈ feasibleSet n μ := by
  rw [mem_feasibleSet] at hν ⊢
  intro J
  exact mix_mem_constraintSet_of_mem_constraintSet (hν J) ht₀ ht₁

theorem mix_mem_chainFeasibleSet_of_mem_chainFeasibleSet {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ chainFeasibleSet n μ T) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    mixProbMeasure t ht₀ ht₁ ν (productPSet μ) ∈ chainFeasibleSet n μ T := by
  rw [mem_chainFeasibleSet] at hν ⊢
  intro k
  exact mix_mem_constraintSet_of_mem_constraintSet (hν k) ht₀ ht₁

theorem gibbsObjective_le_norm {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (ν : ProbabilityMeasure (PSet n → S)) :
    gibbsObjective μ φ ν ≤ ‖φ‖ := by
  rw [gibbsObjective_def]
  have hint : ∫ x, φ x ∂(ν : Measure (PSet n → S)) ≤ ‖φ‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_integral_le_norm (ν : Measure (PSet n → S)) φ)
  have hkl : 0 ≤ (klDiv (ν : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S))).toReal :=
    ENNReal.toReal_nonneg
  linarith

theorem gibbsObjective_bddAbove_on {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (s : Set (ProbabilityMeasure (PSet n → S))) :
    BddAbove (gibbsObjective μ φ '' s) :=
  ⟨‖φ‖, fun _ ⟨ν, _, hν⟩ ↦ hν ▸ gibbsObjective_le_norm μ φ ν⟩

theorem gibbsObjective_bddAbove_on_feasibleSet {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    BddAbove (gibbsObjective μ φ '' feasibleSet n μ) :=
  gibbsObjective_bddAbove_on μ φ (feasibleSet n μ)

theorem gibbsObjective_bddAbove_on_chainFeasibleSet {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) :
    BddAbove (gibbsObjective μ φ '' chainFeasibleSet n μ T) :=
  gibbsObjective_bddAbove_on μ φ (chainFeasibleSet n μ T)

theorem gibbsValue_le_chainGibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsValue n μ φ ≤ chainGibbsValue n μ T φ := by
  rw [gibbsValue_def, chainGibbsValue_def]
  refine csSup_le_csSup (gibbsObjective_bddAbove_on_chainFeasibleSet μ T φ) ?_ ?_
  · exact ⟨_, ⟨productPSet μ, productPSet_mem_feasibleSet n μ, rfl⟩⟩
  · exact Set.image_mono (feasibleSet_subset_chainFeasibleSet n μ T)

theorem gibbsObjective_mix_ge {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {μ : PSet n → ProbabilityMeasure S} (φ : (PSet n → S) →ᵇ ℝ)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * gibbsObjective μ φ ν +
        t * (∫ x, φ x ∂(productPSet μ : Measure (PSet n → S))) ≤
      gibbsObjective μ φ (mixProbMeasure t ht₀ ht₁ ν (productPSet μ)) := by
  rw [gibbsObjective_def, gibbsObjective_def]
  have hint_ν : Integrable φ (ν : Measure (PSet n → S)) := φ.integrable _
  have hint_μ : Integrable φ (productPSet μ : Measure (PSet n → S)) := φ.integrable _
  let a : ℝ≥0 := NNReal.mk (1 - t) (sub_nonneg.2 ht₁)
  let b : ℝ≥0 := NNReal.mk t ht₀
  have hint_mix : ∫ x, φ x ∂(mixProbMeasure t ht₀ ht₁ ν (productPSet μ) :
      Measure (PSet n → S)) =
      (1 - t) * (∫ x, φ x ∂(ν : Measure (PSet n → S))) +
        t * (∫ x, φ x ∂(productPSet μ : Measure (PSet n → S))) := by
    rw [toMeasure_mixProbMeasure]
    change ∫ x, φ x ∂(a • (ν : Measure (PSet n → S)) +
      b • (productPSet μ : Measure (PSet n → S))) = _
    rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      integral_add_measure (hint_ν.smul_measure ENNReal.coe_ne_top)
      (hint_μ.smul_measure ENNReal.coe_ne_top),
      Measure.coe_nnreal_smul, Measure.coe_nnreal_smul,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp [a, b, NNReal.smul_def, smul_eq_mul]
  have hkl_le : klDiv (mixProbMeasure t ht₀ ht₁ ν (productPSet μ) : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S)) ≤
      ENNReal.ofReal (1 - t) *
        klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) := by
    have h := klDiv_mixProbMeasure_le t ht₀ ht₁ ν (productPSet μ) (productPSet μ)
    simpa [klDiv_self] using h
  have hkl_toReal :
      (klDiv (mixProbMeasure t ht₀ ht₁ ν (productPSet μ) : Measure (PSet n → S))
        (productPSet μ : Measure (PSet n → S))).toReal ≤
        (1 - t) *
          (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal := by
    have hrhs_ne : ENNReal.ofReal (1 - t) *
        klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have hmono := ENNReal.toReal_mono hrhs_ne hkl_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ht₁)] at hmono
  rw [hint_mix]
  linarith

/-- Lower semicontinuity of `ν ↦ (klDiv ν μ).toReal` on any set where `klDiv ν μ ≠ ∞`. -/
private theorem lowerSemicontinuousOn_toReal_klDiv {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure E) {s : Set (ProbabilityMeasure E)}
    (hfin : ∀ ν ∈ s, klDiv (ν : Measure E) (μ : Measure E) ≠ ∞) :
    LowerSemicontinuousOn (fun ν : ProbabilityMeasure E ↦
      (klDiv (ν : Measure E) (μ : Measure E)).toReal) s := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro b
  by_cases hb : b < 0
  · refine ⟨∅, isClosed_empty, ?_⟩
    ext ν
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
      and_false, iff_false, not_and, not_le]
    intro _
    exact lt_of_lt_of_le hb ENNReal.toReal_nonneg
  · have hb0 : 0 ≤ b := not_lt.1 hb
    refine ⟨{ ν : ProbabilityMeasure E |
        klDiv (ν : Measure E) (μ : Measure E) ≤ ENNReal.ofReal b },
      (lowerSemicontinuous_klDiv_left μ).isClosed_preimage (ENNReal.ofReal b), ?_⟩
    ext ν
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hν, hle⟩
      refine ⟨hν, ?_⟩
      rw [← ENNReal.ofReal_toReal (hfin ν hν)]
      exact ENNReal.ofReal_le_ofReal hle
    · rintro ⟨hν, hle⟩
      refine ⟨hν, ?_⟩
      exact ENNReal.toReal_le_of_le_ofReal hb0 hle

private theorem exists_isMaxOn_gibbsObjective_of_isCompact {n : ℕ} {S : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S)
    (φ : (PSet n → S) →ᵇ ℝ) {s : Set (ProbabilityMeasure (PSet n → S))}
    (hs_ne : s.Nonempty) (hs_cpt : IsCompact s)
    (hs_fin : ∀ ν ∈ s, klDiv (ν : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S)) ≠ ∞) :
    ∃ ν ∈ s, IsMaxOn (gibbsObjective μ φ) s ν := by
  have husc : UpperSemicontinuousOn (gibbsObjective μ φ) s := by
    have hcont : Continuous fun ν : ProbabilityMeasure (PSet n → S) ↦
        ∫ x, φ x ∂(ν : Measure (PSet n → S)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
    have hlsc : LowerSemicontinuousOn (fun ν : ProbabilityMeasure (PSet n → S) ↦
        (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal) s :=
      lowerSemicontinuousOn_toReal_klDiv (productPSet μ) hs_fin
    have hsub : gibbsObjective μ φ = fun ν : ProbabilityMeasure (PSet n → S) ↦
        (∫ x, φ x ∂(ν : Measure (PSet n → S))) +
          -(klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal := by
      ext ν
      rw [gibbsObjective_def, sub_eq_add_neg]
    rw [hsub]
    exact hcont.continuousOn.upperSemicontinuousOn.add hlsc.neg
  exact husc.exists_isMaxOn hs_ne hs_cpt

theorem exists_isMaxOn_gibbsObjective_feasibleSet {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    ∃ ν ∈ feasibleSet n μ, IsMaxOn (gibbsObjective μ φ) (feasibleSet n μ) ν :=
  exists_isMaxOn_gibbsObjective_of_isCompact μ φ
    ⟨productPSet μ, productPSet_mem_feasibleSet n μ⟩ (isCompact_feasibleSet n μ)
    fun _ hν ↦ klDiv_ne_top_of_mem_feasibleSet hν

theorem exists_isMaxOn_gibbsObjective_chainFeasibleSet {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) :
    ∃ ν ∈ chainFeasibleSet n μ T, IsMaxOn (gibbsObjective μ φ) (chainFeasibleSet n μ T) ν :=
  exists_isMaxOn_gibbsObjective_of_isCompact μ φ
    ⟨productPSet μ, productPSet_mem_chainFeasibleSet n μ T⟩ (isCompact_chainFeasibleSet n μ T)
    fun _ hν ↦ klDiv_ne_top_of_mem_chainFeasibleSet hν

/-- Helper: given any `ν` with finite KL divergence, a small positive mixture with `productPSet μ`
achieves at least `gibbsObjective μ φ ν - δ`. -/
private theorem exists_mix_ge_gibbsObjective {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1),
      gibbsObjective μ φ ν - δ ≤
        gibbsObjective μ φ (mixProbMeasure t ht₀.le ht₁.le ν (productPSet μ)) := by
  let Iμ : ℝ := ∫ x, φ x ∂(productPSet μ : Measure (PSet n → S))
  let D : ℝ := |gibbsObjective μ φ ν - Iμ| + 1
  have hD : 0 < D := by positivity
  let t : ℝ := min (1 / 2) (δ / D)
  have ht₀ : 0 < t := lt_min (by norm_num) (div_pos hδ hD)
  have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht₀, ht₁, ?_⟩
  have hmix := gibbsObjective_mix_ge φ hfin ht₀.le ht₁.le
  have hdiff : t * (gibbsObjective μ φ ν - Iμ) ≤ δ := by
    have h1 : t * (gibbsObjective μ φ ν - Iμ) ≤ t * |gibbsObjective μ φ ν - Iμ| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht₀.le
    have h2 : t * |gibbsObjective μ φ ν - Iμ| ≤ (δ / D) * D :=
      mul_le_mul (min_le_right _ _) (by dsimp [D]; linarith) (abs_nonneg _)
        (div_nonneg hδ.le hD.le)
    have h3 : (δ / D) * D = δ := div_mul_cancel₀ δ hD.ne'
    linarith
  have halg : (1 - t) * gibbsObjective μ φ ν + t * Iμ =
      gibbsObjective μ φ ν - t * (gibbsObjective μ φ ν - Iμ) := by ring
  dsimp [Iμ] at halg hdiff
  linarith

theorem exists_strict_near_gibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ (⋂ J : PSet n, strictConstraintSet n μ J.1),
      gibbsValue n μ φ - ε ≤ gibbsObjective μ φ ν := by
  have hne : (gibbsObjective μ φ '' feasibleSet n μ).Nonempty :=
    ⟨_, ⟨productPSet μ, productPSet_mem_feasibleSet n μ, rfl⟩⟩
  have hlt : gibbsValue n μ φ - ε / 2 < sSup (gibbsObjective μ φ '' feasibleSet n μ) := by
    rw [← gibbsValue_def]
    linarith
  obtain ⟨_, ⟨ν, hν, rfl⟩, hν_val⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨t, ht₀, ht₁, hmix⟩ := exists_mix_ge_gibbsObjective μ φ
    (klDiv_ne_top_of_mem_feasibleSet hν) (half_pos hε)
  refine ⟨mixProbMeasure t ht₀.le ht₁.le ν (productPSet μ), ?_, by linarith⟩
  rw [Set.mem_iInter]
  intro J
  have hn : 0 < n := by
    have hc : 0 < Fintype.card (Fin n) :=
      lt_of_lt_of_le (Finset.card_pos.2 J.2) (Finset.card_le_univ J.1)
    simpa only [Fintype.card_fin] using hc
  exact mix_mem_strictConstraintSet_of_mem_constraintSet hn J.2
    ((mem_feasibleSet n μ ν).1 hν J) ht₀ ht₁.le

theorem exists_strict_near_chainGibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ (⋂ k : Fin n, strictConstraintSet n μ (T.level k.succ)),
      chainGibbsValue n μ T φ - ε ≤ gibbsObjective μ φ ν := by
  have hne : (gibbsObjective μ φ '' chainFeasibleSet n μ T).Nonempty :=
    ⟨_, ⟨productPSet μ, productPSet_mem_chainFeasibleSet n μ T, rfl⟩⟩
  have hlt : chainGibbsValue n μ T φ - ε / 2 <
      sSup (gibbsObjective μ φ '' chainFeasibleSet n μ T) := by
    rw [← chainGibbsValue_def]
    linarith
  obtain ⟨_, ⟨ν, hν, rfl⟩, hν_val⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨t, ht₀, ht₁, hmix⟩ := exists_mix_ge_gibbsObjective μ φ
    (klDiv_ne_top_of_mem_chainFeasibleSet hν) (half_pos hε)
  refine ⟨mixProbMeasure t ht₀.le ht₁.le ν (productPSet μ), ?_, by linarith⟩
  rw [Set.mem_iInter]
  intro k
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  have hk_ne : (T.level k.succ).Nonempty := by
    rw [← Finset.card_pos, T.card_level]
    exact Nat.succ_pos k.1
  exact mix_mem_strictConstraintSet_of_mem_constraintSet hn hk_ne
    ((mem_chainFeasibleSet n μ T ν).1 hν k) ht₀ ht₁.le

end ConstraintsAndConvexity

end Papers.arxiv_2106_07279
