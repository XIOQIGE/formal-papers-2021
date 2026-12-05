module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Seshadri, Stephen Becker, "On the
   computation of a non-parametric estimator by convex optimization", arXiv:2112.03390,
   https://arxiv.org/abs/2112.03390v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from Akshay Seshadri and Stephen Becker, "On the computation of a non-parametric estimator
by convex optimization", arXiv:2112.03390 (v1, 2021-12-06), https://arxiv.org/abs/2112.03390v1.
Copyright © 2021 Akshay Seshadri and Stephen Becker; licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per Section 5
(Disclaimer of Warranties and Limitation of Liability). This Lean 4 file is an AI-generated
formalization adapted and modified from the source preprint; no endorsement by the original authors
is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2112_03390.GoodPair

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Direct Product of Good Pairs, Multiple-Outcomes Reduction, and Discrete Distributions

This module formalizes the direct product construction for Juditsky–Nemirovski good pairs
(`IsGoodPair`), its reduction for multiple independent measurement outcomes per measurement type,
and the concrete finite discrete distribution good pair on the open standard simplex.

## Main declarations

* `Papers.arxiv_2112_03390.directProductParamSet`,
  `Papers.arxiv_2112_03390.directProductDensity`,
  `Papers.arxiv_2112_03390.directProductSumLinearMap`,
  `Papers.arxiv_2112_03390.directProductSubmodule`:
  Cartesian product parameter domain $\prod_l \mathcal{M}^{(l)}$, product density family
  $p_\mu(\omega) = \prod_l p^{(l)}_{\mu_l}(\omega_l)$, and direct-sum estimator subspace
  $\{\omega \mapsto \sum_l \phi^{(l)}(\omega_l) : \phi^{(l)} \in \mathcal{F}^{(l)}\}$.
* `Papers.arxiv_2112_03390.intrinsicInterior_univ_pi`: product compatibility of intrinsic
  interiors, $\mathrm{ri}(\prod_l \mathcal{M}^{(l)}) = \prod_l \mathrm{ri}(\mathcal{M}^{(l)})$.
* `Papers.arxiv_2112_03390.integral_pi_prod_eq_prod`,
  `Papers.arxiv_2112_03390.isProbabilityDensity_directProduct`,
  `Papers.arxiv_2112_03390.logMgf_directProduct_sum`,
  `Papers.arxiv_2112_03390.hellingerAffinity_directProduct`: product integration under
  `Measure.pi`, unit normalization of product densities, additivity of $F_\phi(\mu)$, and
  multiplicativity of Hellinger affinity.
* `Papers.arxiv_2112_03390.IsGoodPair.directProduct`,
  `Papers.arxiv_2112_03390.polishSpace_and_borelSpace_directProduct`: closure of good pairs under
  nonempty finite direct products and preservation of Polish and Borel space structures.
* `Papers.arxiv_2112_03390.repeatedDirectProductEstimator`,
  `Papers.arxiv_2112_03390.IsGoodPair.repeatedDirectProduct`,
  `Papers.arxiv_2112_03390.logMgf_repeatedDirectProduct`,
  `Papers.arxiv_2112_03390.hellingerAffinity_repeatedDirectProduct`,
  `Papers.arxiv_2112_03390.log_hellingerAffinity_repeatedDirectProduct`: reduction of repeated
  observations $R_l$ per measurement type indexed over $\Sigma\, l, \mathrm{Fin}(R_l)$.
* `Papers.arxiv_2112_03390.openStdSimplex`, `Papers.arxiv_2112_03390.discreteDensity`,
  `Papers.arxiv_2112_03390.convex_openStdSimplex`,
  `Papers.arxiv_2112_03390.relOpen_openStdSimplex`,
  `Papers.arxiv_2112_03390.isGoodPair_discrete`,
  `Papers.arxiv_2112_03390.polishSpace_and_borelSpace_fin`,
  `Papers.arxiv_2112_03390.finrank_discreteEstimatorSubmodule`,
  `Papers.arxiv_2112_03390.hellingerAffinity_discrete`: the finite discrete distribution good
  pair on the relatively open standard simplex in $\mathbb{R}^n$ with counting measure on `Fin n`.

## Source correspondence

* `arXiv:2112.03390v1`, Section 1:
  * Definition 3:
    `Papers.arxiv_2112_03390.directProductParamSet`,
    `Papers.arxiv_2112_03390.directProductDensity`,
    `Papers.arxiv_2112_03390.directProductSubmodule`,
    `Papers.arxiv_2112_03390.IsGoodPair.directProduct`,
    `Papers.arxiv_2112_03390.polishSpace_and_borelSpace_directProduct`.
  * Multiple-outcomes reduction:
    `Papers.arxiv_2112_03390.repeatedDirectProductEstimator`,
    `Papers.arxiv_2112_03390.IsGoodPair.repeatedDirectProduct`,
    `Papers.arxiv_2112_03390.logMgf_repeatedDirectProduct`,
    `Papers.arxiv_2112_03390.hellingerAffinity_repeatedDirectProduct`,
    `Papers.arxiv_2112_03390.log_hellingerAffinity_repeatedDirectProduct`.
  * Section 1.1, Example 1 (Discrete distributions):
    `Papers.arxiv_2112_03390.openStdSimplex`, `Papers.arxiv_2112_03390.discreteDensity`,
    `Papers.arxiv_2112_03390.relOpen_openStdSimplex`,
    `Papers.arxiv_2112_03390.isGoodPair_discrete`,
    `Papers.arxiv_2112_03390.polishSpace_and_borelSpace_fin`,
    `Papers.arxiv_2112_03390.finrank_discreteEstimatorSubmodule`,
    `Papers.arxiv_2112_03390.hellingerAffinity_discrete`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace Papers.arxiv_2112_03390

/-! ### Direct product of good pairs -/

section DirectProductDefs

variable {ι : Type*} {M Ω : ι → Type*}

/-- The Cartesian product parameter set $\prod_l \mathcal{M}^{(l)}$ in `∀ l, M l`. -/
def directProductParamSet (ℳ : ∀ l, Set (M l)) : Set (∀ l, M l) :=
  Set.univ.pi ℳ

/-- Definitional unfolding of `directProductParamSet`. -/
theorem directProductParamSet_def (ℳ : ∀ l, Set (M l)) :
    directProductParamSet ℳ = Set.univ.pi ℳ := by
  rfl

/-- Membership criterion for `directProductParamSet`. -/
@[simp, grind =]
theorem mem_directProductParamSet_iff {ℳ : ∀ l, Set (M l)} {μ : ∀ l, M l} :
    μ ∈ directProductParamSet ℳ ↔ ∀ l, μ l ∈ ℳ l := by
  simp [directProductParamSet_def]

/-- The product parameter set `directProductParamSet ℳ` is convex whenever each factor `ℳ l` is
convex. -/
theorem convex_directProductParamSet {M : ι → Type*} [∀ l, AddCommGroup (M l)]
    [∀ l, Module ℝ (M l)] {ℳ : ∀ l, Set (M l)} (hconv : ∀ l, Convex ℝ (ℳ l)) :
    Convex ℝ (directProductParamSet ℳ) := by
  rw [directProductParamSet_def]
  exact convex_pi fun l _ ↦ hconv l

variable [Fintype ι]

/-- The direct-product parametric density family $p_\mu(\omega) = \prod_l p^{(l)}_{\mu_l}(\omega_l)$
on `∀ l, Ω l`. -/
noncomputable def directProductDensity (p : ∀ l, M l → Ω l → ℝ) (μ : ∀ l, M l)
    (ω : ∀ l, Ω l) : ℝ :=
  ∏ l, p l (μ l) (ω l)

/-- Definitional unfolding of `directProductDensity`. -/
theorem directProductDensity_def (p : ∀ l, M l → Ω l → ℝ) (μ : ∀ l, M l) :
    directProductDensity p μ = fun ω ↦ ∏ l, p l (μ l) (ω l) := by
  rfl

/-- Coordinatewise evaluation of `directProductDensity`. -/
@[simp, grind =]
theorem directProductDensity_apply (p : ∀ l, M l → Ω l → ℝ) (μ : ∀ l, M l) (ω : ∀ l, Ω l) :
    directProductDensity p μ ω = ∏ l, p l (μ l) (ω l) := by
  rfl

/-- The linear map sending a family of component estimators `φ : ∀ l, ℱ l` to the separable sum
`fun ω ↦ ∑ l, (φ l : Ω l → ℝ) (ω l)` on `∀ l, Ω l`. -/
def directProductSumLinearMap (ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)) :
    (∀ l, ℱ l) →ₗ[ℝ] ((∀ l, Ω l) → ℝ) where
  toFun φ ω := ∑ l, (φ l : Ω l → ℝ) (ω l)
  map_add' φ₁ φ₂ := by
    ext ω
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    ext ω
    simp [Finset.mul_sum]

/-- Evaluation of `directProductSumLinearMap`. -/
@[simp, grind =]
theorem directProductSumLinearMap_apply (ℱ : ∀ l, Submodule ℝ (Ω l → ℝ))
    (φ : ∀ l, ℱ l) (ω : ∀ l, Ω l) :
    directProductSumLinearMap ℱ φ ω = ∑ l, (φ l : Ω l → ℝ) (ω l) := by
  rfl

/-- The direct-product estimator subspace consisting of all functions
$\psi(\omega) = \sum_l \phi^{(l)}(\omega_l)$ with $\phi^{(l)} \in \mathcal{F}^{(l)}$. -/
def directProductSubmodule (ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)) : Submodule ℝ ((∀ l, Ω l) → ℝ) :=
  LinearMap.range (directProductSumLinearMap ℱ)

/-- Definitional unfolding of `directProductSubmodule`. -/
theorem directProductSubmodule_def (ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)) :
    directProductSubmodule ℱ = LinearMap.range (directProductSumLinearMap ℱ) := by
  rfl

/-- Membership characterization for `directProductSubmodule ℱ`. -/
theorem mem_directProductSubmodule_iff {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    {ψ : (∀ l, Ω l) → ℝ} :
    ψ ∈ directProductSubmodule ℱ ↔
      ∃ φ : ∀ l, Ω l → ℝ, (∀ l, φ l ∈ ℱ l) ∧ ∀ ω, ψ ω = ∑ l, φ l (ω l) := by
  rw [directProductSubmodule_def, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun l ↦ (φ l : Ω l → ℝ), fun l ↦ (φ l).2, fun ω ↦ rfl⟩
  · rintro ⟨φ, hφ, hψ⟩
    refine ⟨fun l ↦ ⟨φ l, hφ l⟩, ?_⟩
    ext ω
    exact (hψ ω).symm

/-- A separable sum `fun ω ↦ ∑ l, φ l (ω l)` with `φ l ∈ ℱ l` belongs to
`directProductSubmodule ℱ`. -/
theorem sum_mem_directProductSubmodule {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    {φ : ∀ l, Ω l → ℝ} (hφ : ∀ l, φ l ∈ ℱ l) :
    (fun ω ↦ ∑ l, φ l (ω l)) ∈ directProductSubmodule ℱ :=
  mem_directProductSubmodule_iff.2 ⟨φ, hφ, fun _ ↦ rfl⟩

/-- Finite dimensionality of `directProductSubmodule ℱ` when every component space `ℱ l` is
finite-dimensional. -/
instance instFiniteDimensionalDirectProductSubmodule (ℱ : ∀ l, Submodule ℝ (Ω l → ℝ))
    [∀ l, FiniteDimensional ℝ (ℱ l)] :
    FiniteDimensional ℝ (directProductSubmodule ℱ) := by
  rw [directProductSubmodule_def]
  exact LinearMap.finiteDimensional_range _

end DirectProductDefs

section IntrinsicInteriorPi

private lemma vectorSpan_univ_pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ l, AddCommGroup (M l)] [∀ l, Module ℝ (M l)]
    {ℳ : ∀ l, Set (M l)} (hne : ∀ l, (ℳ l).Nonempty) :
    vectorSpan ℝ (Set.univ.pi ℳ) = Submodule.pi Set.univ fun l ↦ vectorSpan ℝ (ℳ l) := by
  classical
  have := Fintype.ofFinite ι
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩ l _
    exact vsub_mem_vectorSpan ℝ (hx l (mem_univ l)) (hy l (mem_univ l))
  · intro w hw
    rw [← Finset.univ_sum_single w]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hwl : w l ∈ vectorSpan ℝ (ℳ l) := hw l (mem_univ l)
    have hmap : Submodule.map (LinearMap.single ℝ M l) (vectorSpan ℝ (ℳ l)) ≤
        vectorSpan ℝ (Set.univ.pi ℳ) := by
      rw [vectorSpan_def, Submodule.map_span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      choose z hz using fun j ↦ hne j
      have hza : Function.update z l a ∈ Set.univ.pi ℳ := by
        intro j _
        rcases eq_or_ne j l with rfl | hjl
        · simpa using ha
        · simpa [hjl] using hz j
      have hzb : Function.update z l b ∈ Set.univ.pi ℳ := by
        intro j _
        rcases eq_or_ne j l with rfl | hjl
        · simpa using hb
        · simpa [hjl] using hz j
      have heq : LinearMap.single ℝ M l (a -ᵥ b) =
          Function.update z l a -ᵥ Function.update z l b := by
        ext j
        rcases eq_or_ne j l with rfl | hjl
        · simp [vsub_eq_sub]
        · simp [hjl, vsub_eq_sub]
      rw [heq]
      exact vsub_mem_vectorSpan ℝ hza hzb
    exact hmap ⟨w l, hwl, rfl⟩

private lemma affineSpan_univ_pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ l, AddCommGroup (M l)] [∀ l, Module ℝ (M l)]
    {ℳ : ∀ l, Set (M l)} (hne : ∀ l, (ℳ l).Nonempty) :
    (affineSpan ℝ (Set.univ.pi ℳ) : Set (∀ l, M l)) =
      Set.univ.pi fun l ↦ (affineSpan ℝ (ℳ l) : Set (M l)) := by
  choose z hz using fun l ↦ hne l
  have hz_pi : z ∈ Set.univ.pi ℳ := fun l _ ↦ hz l
  ext x
  rw [mem_univ_pi]
  constructor
  · intro hx l
    have hdir : x -ᵥ z ∈ (affineSpan ℝ (Set.univ.pi ℳ)).direction :=
      AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ hz_pi)
    rw [direction_affineSpan, vectorSpan_univ_pi hne] at hdir
    have hl : x l -ᵥ z l ∈ (affineSpan ℝ (ℳ l)).direction := by
      rw [direction_affineSpan]
      exact hdir l (mem_univ l)
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hl (subset_affineSpan ℝ _ (hz l))
    simpa [vsub_vadd] using hadd
  · intro hx
    have hdir : x -ᵥ z ∈ (affineSpan ℝ (Set.univ.pi ℳ)).direction := by
      rw [direction_affineSpan, vectorSpan_univ_pi hne]
      intro l _
      change (x -ᵥ z) l ∈ vectorSpan ℝ (ℳ l)
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction (hx l) (subset_affineSpan ℝ _ (hz l))
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ hz_pi)
    simpa [vsub_vadd] using hadd

/-- The intrinsic interior of a finite Cartesian product `Set.univ.pi ℳ` is the Cartesian product
of the intrinsic interiors `intrinsicInterior ℝ (ℳ l)`. -/
theorem intrinsicInterior_univ_pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ l, AddCommGroup (M l)] [∀ l, Module ℝ (M l)] [∀ l, TopologicalSpace (M l)]
    (ℳ : ∀ l, Set (M l)) :
    intrinsicInterior ℝ (Set.univ.pi ℳ) = Set.univ.pi fun l ↦ intrinsicInterior ℝ (ℳ l) := by
  by_cases hne : ∀ l, (ℳ l).Nonempty
  · let e : affineSpan ℝ (Set.univ.pi ℳ) ≃ₜ ∀ l, affineSpan ℝ (ℳ l) :=
      { toFun x l := ⟨x.1 l, by
          have hx : (x : ∀ l, M l) ∈ (affineSpan ℝ (Set.univ.pi ℳ) : Set (∀ l, M l)) := x.2
          rw [affineSpan_univ_pi hne, mem_univ_pi] at hx
          exact hx l⟩
        invFun y := ⟨fun l ↦ (y l).1, by
          have hy : (fun l ↦ (y l).1) ∈
              (affineSpan ℝ (Set.univ.pi ℳ) : Set (∀ l, M l)) := by
            rw [affineSpan_univ_pi hne, mem_univ_pi]
            exact fun l ↦ (y l).2
          exact hy⟩
        left_inv x := Subtype.ext rfl
        right_inv y := funext fun l ↦ Subtype.ext rfl
        continuous_toFun := continuous_pi fun l ↦
          ((continuous_apply l).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := Continuous.subtype_mk
          (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l)) fun y ↦ by
            have hy : (fun l ↦ (y l).1) ∈
                (affineSpan ℝ (Set.univ.pi ℳ) : Set (∀ l, M l)) := by
              rw [affineSpan_univ_pi hne, mem_univ_pi]
              exact fun l ↦ (y l).2
            exact hy }
    have hpre : ((↑) ⁻¹' (Set.univ.pi ℳ) : Set (affineSpan ℝ (Set.univ.pi ℳ))) =
        e ⁻¹' (Set.univ.pi fun l ↦ ((↑) ⁻¹' ℳ l : Set (affineSpan ℝ (ℳ l)))) := rfl
    have heval : (Subtype.val ∘ e.symm : (∀ l, affineSpan ℝ (ℳ l)) → ∀ l, M l) =
        fun y l ↦ (y l : M l) := rfl
    rw [intrinsicInterior, hpre, ← e.preimage_interior, interior_pi_set finite_univ,
      ← e.image_symm, ← image_comp, heval]
    ext x
    simp only [mem_image, mem_univ_pi, intrinsicInterior]
    constructor
    · rintro ⟨y, hy, rfl⟩ l
      exact ⟨y l, hy l, rfl⟩
    · intro hx
      choose y hy_int hy_eq using fun l ↦ hx l
      exact ⟨y, hy_int, funext hy_eq⟩
  · push Not at hne
    obtain ⟨l₀, hl₀⟩ := hne
    have hpi : Set.univ.pi ℳ = ∅ := by
      ext x
      simp only [mem_univ_pi, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨l₀, by simp [hl₀]⟩
    have hint : intrinsicInterior ℝ (ℳ l₀) = ∅ := by
      rw [hl₀, intrinsicInterior_empty]
    rw [hpi, intrinsicInterior_empty]
    ext x
    simp only [mem_empty_iff_false, mem_univ_pi, false_iff, not_forall]
    exact ⟨l₀, by simp [hint]⟩

end IntrinsicInteriorPi

section DirectProductIntegration

variable {ι : Type*} [Fintype ι] {Ω M : ι → Type*} [∀ l, MeasurableSpace (Ω l)]
  {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)]

/-- Fubini product integral identity on `Measure.pi P` for separable products
`fun ω ↦ ∏ l, f l (ω l)`. -/
theorem integral_pi_prod_eq_prod (P : ∀ l, Measure (Ω l)) [∀ l, SigmaFinite (P l)]
    (f : ∀ l, Ω l → ℝ) :
    ∫ ω : ∀ l, Ω l, (∏ l, f l (ω l)) ∂(Measure.pi P) = ∏ l, ∫ x, f l x ∂(P l) :=
  MeasureTheory.integral_fintype_prod_eq_prod f

/-- A product of probability densities `p l (μ l)` with respect to `P l` is a probability density
with respect to `Measure.pi P`. -/
theorem isProbabilityDensity_directProduct {p : ∀ l, M l → Ω l → ℝ} {μ : ∀ l, M l}
    (hp : ∀ l, IsProbabilityDensity (P l) (p l (μ l))) :
    IsProbabilityDensity (Measure.pi P) (directProductDensity p μ) where
  measurable := by
    rw [directProductDensity_def]
    exact Finset.measurable_prod _ fun l _ ↦ (hp l).measurable.comp (measurable_pi_apply l)
  nonneg ω := by
    rw [directProductDensity_apply]
    exact Finset.prod_nonneg fun l _ ↦ (hp l).nonneg (ω l)
  integrable := by
    rw [directProductDensity_def]
    exact Integrable.fintype_prod_dep fun l ↦ (hp l).integrable
  integral_eq_one := by
    rw [directProductDensity_def, integral_pi_prod_eq_prod P (fun l x ↦ p l (μ l) x)]
    exact Finset.prod_eq_one fun l _ ↦ (hp l).integral_eq_one

/-- For a family of good pairs `(p l, ℱ l)`, `logMgf` on the direct product evaluated at a
separable sum `fun ω ↦ ∑ l, φ l (ω l)` with `φ l ∈ ℱ l` and `μ ∈ directProductParamSet ℳ`
splits as `∑ l, logMgf (P l) (p l) (φ l) (μ l)`. -/
theorem logMgf_directProduct_sum [∀ l, NormedAddCommGroup (M l)] [∀ l, NormedSpace ℝ (M l)]
    [∀ l, FiniteDimensional ℝ (M l)] {ℳ : ∀ l, Set (M l)} {p : ∀ l, M l → Ω l → ℝ}
    {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)} [∀ l, FiniteDimensional ℝ (ℱ l)]
    (hgood : ∀ l, IsGoodPair (P l) (ℳ l) (p l) (ℱ l))
    {φ : ∀ l, Ω l → ℝ} (hφ : ∀ l, φ l ∈ ℱ l)
    {μ : ∀ l, M l} (hμ : μ ∈ directProductParamSet ℳ) :
    logMgf (Measure.pi P) (directProductDensity p) (fun ω ↦ ∑ l, φ l (ω l)) μ =
      ∑ l, logMgf (P l) (p l) (φ l) (μ l) := by
  rw [logMgf_def]
  have hprod : (fun ω : ∀ l, Ω l ↦
      Real.exp (∑ l, φ l (ω l)) * directProductDensity p μ ω) =
      fun ω ↦ ∏ l, (Real.exp (φ l (ω l)) * p l (μ l) (ω l)) := by
    ext ω
    rw [directProductDensity_apply, Real.exp_sum, Finset.prod_mul_distrib]
  rw [hprod, integral_pi_prod_eq_prod P (fun l x ↦ Real.exp (φ l x) * p l (μ l) x)]
  have hne : ∀ l ∈ (Finset.univ : Finset ι),
      ∫ x, Real.exp (φ l x) * p l (μ l) x ∂(P l) ≠ 0 := by
    intro l _
    exact ((hgood l).integral_exp_mul_pos (hφ l) (mem_directProductParamSet_iff.1 hμ l)).ne'
  rw [Real.log_prod hne]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [logMgf_def]

/-- Multiplicativity of Hellinger affinity on the direct product of nonnegative parametric density
families. -/
theorem hellingerAffinity_directProduct {p : ∀ l, M l → Ω l → ℝ} {μ ν : ∀ l, M l}
    (hμ : ∀ l ω, 0 ≤ p l (μ l) ω) (hν : ∀ l ω, 0 ≤ p l (ν l) ω) :
    hellingerAffinity (Measure.pi P) (directProductDensity p) μ ν =
      ∏ l, hellingerAffinity (P l) (p l) (μ l) (ν l) := by
  rw [hellingerAffinity_def]
  have hpt : (fun ω : ∀ l, Ω l ↦
      √(directProductDensity p μ ω * directProductDensity p ν ω)) =
      fun ω ↦ ∏ l, √(p l (μ l) (ω l) * p l (ν l) (ω l)) := by
    ext ω
    rw [directProductDensity_apply, directProductDensity_apply, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun l _ ↦ mul_nonneg (hμ l (ω l)) (hν l (ω l))]
  rw [hpt, integral_pi_prod_eq_prod P (fun l x ↦ √(p l (μ l) x * p l (ν l) x))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [hellingerAffinity_def]

end DirectProductIntegration

section DirectProductGoodPair

/-- The direct product of a nonempty finite family of good pairs is a good pair. -/
theorem IsGoodPair.directProduct {ι : Type*} [Fintype ι] [Nonempty ι] {Ω M : ι → Type*}
    [∀ l, MeasurableSpace (Ω l)] [∀ l, NormedAddCommGroup (M l)] [∀ l, NormedSpace ℝ (M l)]
    [∀ l, FiniteDimensional ℝ (M l)] {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)]
    {ℳ : ∀ l, Set (M l)} {p : ∀ l, M l → Ω l → ℝ} {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    [∀ l, FiniteDimensional ℝ (ℱ l)]
    (hgood : ∀ l, IsGoodPair (P l) (ℳ l) (p l) (ℱ l)) :
    IsGoodPair (Measure.pi P) (directProductParamSet ℳ) (directProductDensity p)
      (directProductSubmodule ℱ) where
  convex_param := convex_directProductParamSet fun l ↦ (hgood l).convex_param
  relOpen_param := by
    rw [directProductParamSet_def, intrinsicInterior_univ_pi]
    ext μ
    simp only [mem_univ_pi]
    exact forall_congr' fun l ↦ by rw [(hgood l).relOpen_param]
  isProbabilityDensity μ hμ :=
    isProbabilityDensity_directProduct fun l ↦
      (hgood l).isProbabilityDensity (μ l) (mem_directProductParamSet_iff.1 hμ l)
  density_pos μ hμ ω := by
    rw [directProductDensity_apply]
    exact Finset.prod_pos fun l _ ↦
      (hgood l).density_pos (μ l) (mem_directProductParamSet_iff.1 hμ l) (ω l)
  measurable_mem ψ hψ := by
    obtain ⟨φ, hφ, hψ_eq⟩ := mem_directProductSubmodule_iff.1 hψ
    have heq : ψ = fun ω ↦ ∑ l, φ l (ω l) := funext hψ_eq
    rw [heq]
    exact Finset.measurable_sum _ fun l _ ↦
      ((hgood l).measurable_mem (φ l) (hφ l)).comp (measurable_pi_apply l)
  const_mem c := by
    classical
    let l₀ : ι := Classical.arbitrary ι
    let φ : ∀ l, Ω l → ℝ := fun l ↦ if l = l₀ then Function.const (Ω l) c else 0
    have hφ : ∀ l, φ l ∈ ℱ l := fun l ↦ by
      by_cases hl : l = l₀
      · subst hl
        simpa [φ] using (hgood l₀).const_mem c
      · simp [φ, hl]
    refine mem_directProductSubmodule_iff.2 ⟨φ, hφ, fun ω ↦ ?_⟩
    symm
    rw [Finset.sum_eq_single l₀]
    · simp [φ]
    · intro l _ hl
      simp [φ, hl]
    · intro hmem
      exact (hmem (Finset.mem_univ l₀)).elim
  log_div_mem μ hμ ν hν := by
    have hμ' := mem_directProductParamSet_iff.1 hμ
    have hν' := mem_directProductParamSet_iff.1 hν
    let φ : ∀ l, Ω l → ℝ := fun l x ↦ Real.log (p l (μ l) x / p l (ν l) x)
    have hφ : ∀ l, φ l ∈ ℱ l := fun l ↦ (hgood l).log_div_mem (μ l) (hμ' l) (ν l) (hν' l)
    refine mem_directProductSubmodule_iff.2 ⟨φ, hφ, fun ω ↦ ?_⟩
    rw [directProductDensity_apply, directProductDensity_apply, ← Finset.prod_div_distrib,
      Real.log_prod fun l _ ↦
        (div_pos ((hgood l).density_pos (μ l) (hμ' l) (ω l))
          ((hgood l).density_pos (ν l) (hν' l) (ω l))).ne']
  integrable_exp_mul ψ hψ μ hμ := by
    obtain ⟨φ, hφ, hψ_eq⟩ := mem_directProductSubmodule_iff.1 hψ
    have hμ' := mem_directProductParamSet_iff.1 hμ
    have heq : (fun ω : ∀ l, Ω l ↦ Real.exp (ψ ω) * directProductDensity p μ ω) =
        fun ω ↦ ∏ l, (Real.exp (φ l (ω l)) * p l (μ l) (ω l)) := by
      ext ω
      rw [hψ_eq ω, directProductDensity_apply, Real.exp_sum, Finset.prod_mul_distrib]
    rw [heq]
    exact Integrable.fintype_prod_dep fun l ↦
      (hgood l).integrable_exp_mul (φ l) (hφ l) (μ l) (hμ' l)
  concaveOn_logMgf ψ hψ := by
    obtain ⟨φ, hφ, hψ_eq⟩ := mem_directProductSubmodule_iff.1 hψ
    have hcongr_fn : logMgf (Measure.pi P) (directProductDensity p) ψ =
        logMgf (Measure.pi P) (directProductDensity p) (fun ω ↦ ∑ l, φ l (ω l)) := by
      ext μ
      exact logMgf_congr_ae μ (Filter.Eventually.of_forall hψ_eq)
    rw [hcongr_fn]
    have hsum_conc : ConcaveOn ℝ (directProductParamSet ℳ)
        (fun μ : ∀ l, M l ↦ ∑ l, logMgf (P l) (p l) (φ l) (μ l)) := by
      refine ⟨convex_directProductParamSet fun l ↦ (hgood l).convex_param,
        fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
      have hμ₁' := mem_directProductParamSet_iff.1 hμ₁
      have hμ₂' := mem_directProductParamSet_iff.1 hμ₂
      simp only [smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hl := ((hgood l).concaveOn_logMgf (φ l) (hφ l)).2 (hμ₁' l) (hμ₂' l) ha hb hab
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hl
    refine hsum_conc.congr fun μ hμ ↦ ?_
    exact (logMgf_directProduct_sum hgood hφ hμ).symm

/-- A countable product of Polish Borel spaces is again a Polish Borel space. -/
theorem polishSpace_and_borelSpace_directProduct {ι : Type*} [Countable ι] {Ω : ι → Type*}
    [∀ l, TopologicalSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)]
    [∀ l, PolishSpace (Ω l)] [∀ l, BorelSpace (Ω l)] :
    PolishSpace (∀ l, Ω l) ∧ BorelSpace (∀ l, Ω l) :=
  ⟨inferInstance, inferInstance⟩

end DirectProductGoodPair

/-! ### Multiple-outcomes reduction -/

section MultipleOutcomes

variable {ι : Type*} [Fintype ι] {Ω M : ι → Type*}

/-- Estimator on the repeated direct-product space `(q : Σ l, Fin (R l)) → Ω q.1` summing
component estimators `φ q.1 (ω q)`. -/
noncomputable def repeatedDirectProductEstimator {R : ι → ℕ} (φ : ∀ l, Ω l → ℝ)
    (ω : (q : Σ l, Fin (R l)) → Ω q.1) : ℝ :=
  ∑ q : Σ l, Fin (R l), φ q.1 (ω q)

/-- Definitional unfolding of `repeatedDirectProductEstimator`. -/
theorem repeatedDirectProductEstimator_def {R : ι → ℕ} (φ : ∀ l, Ω l → ℝ) :
    repeatedDirectProductEstimator (R := R) φ =
      fun ω : (q : Σ l, Fin (R l)) → Ω q.1 ↦ ∑ q : Σ l, Fin (R l), φ q.1 (ω q) := by
  rfl

/-- Coordinatewise evaluation of `repeatedDirectProductEstimator`. -/
@[simp, grind =]
theorem repeatedDirectProductEstimator_apply {R : ι → ℕ} (φ : ∀ l, Ω l → ℝ)
    (ω : (q : Σ l, Fin (R l)) → Ω q.1) :
    repeatedDirectProductEstimator φ ω = ∑ q : Σ l, Fin (R l), φ q.1 (ω q) := by
  rfl

/-- Membership of `repeatedDirectProductEstimator φ` in the repeated direct-product estimator
subspace whenever `φ l ∈ ℱ l` for all `l`. -/
theorem repeatedDirectProductEstimator_mem_directProductSubmodule {R : ι → ℕ}
    {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)} {φ : ∀ l, Ω l → ℝ} (hφ : ∀ l, φ l ∈ ℱ l) :
    repeatedDirectProductEstimator (R := R) φ ∈
      directProductSubmodule (fun q : Σ l, Fin (R l) ↦ ℱ q.1) :=
  sum_mem_directProductSubmodule fun q ↦ hφ q.1

/-- For a nonempty finite index type `ι` and positive repetition counts `R l > 0`, the repeated
direct product over `Σ l, Fin (R l)` is a good pair. -/
theorem IsGoodPair.repeatedDirectProduct [Nonempty ι]
    [∀ l, MeasurableSpace (Ω l)] [∀ l, NormedAddCommGroup (M l)] [∀ l, NormedSpace ℝ (M l)]
    [∀ l, FiniteDimensional ℝ (M l)] {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)]
    {ℳ : ∀ l, Set (M l)} {p : ∀ l, M l → Ω l → ℝ} {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    [∀ l, FiniteDimensional ℝ (ℱ l)]
    {R : ι → ℕ} (hR : ∀ l, 0 < R l)
    (hgood : ∀ l, IsGoodPair (P l) (ℳ l) (p l) (ℱ l)) :
    IsGoodPair (Measure.pi fun q : Σ l, Fin (R l) ↦ P q.1)
      (directProductParamSet fun q : Σ l, Fin (R l) ↦ ℳ q.1)
      (directProductDensity fun q : Σ l, Fin (R l) ↦ p q.1)
      (directProductSubmodule fun q : Σ l, Fin (R l) ↦ ℱ q.1) := by
  let l₀ : ι := Classical.arbitrary ι
  have : Nonempty (Σ l, Fin (R l)) := ⟨⟨l₀, ⟨0, hR l₀⟩⟩⟩
  exact IsGoodPair.directProduct fun q ↦ hgood q.1

/-- Multiple-outcomes reduction for `logMgf`: evaluating `logMgf` on the `Σ l, Fin (R l)` direct
product at `repeatedDirectProductEstimator φ` and replicated parameter `fun q ↦ μ q.1` gives
`∑ l, (R l : ℝ) * logMgf (P l) (p l) (φ l) (μ l)`. -/
theorem logMgf_repeatedDirectProduct [∀ l, MeasurableSpace (Ω l)]
    [∀ l, NormedAddCommGroup (M l)] [∀ l, NormedSpace ℝ (M l)] [∀ l, FiniteDimensional ℝ (M l)]
    {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)]
    {ℳ : ∀ l, Set (M l)} {p : ∀ l, M l → Ω l → ℝ} {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    [∀ l, FiniteDimensional ℝ (ℱ l)]
    (hgood : ∀ l, IsGoodPair (P l) (ℳ l) (p l) (ℱ l))
    {R : ι → ℕ} {φ : ∀ l, Ω l → ℝ} (hφ : ∀ l, φ l ∈ ℱ l)
    {μ : ∀ l, M l} (hμ : μ ∈ directProductParamSet ℳ) :
    logMgf (Measure.pi fun q : Σ l, Fin (R l) ↦ P q.1)
        (directProductDensity fun q : Σ l, Fin (R l) ↦ p q.1)
        (repeatedDirectProductEstimator φ) (fun q : Σ l, Fin (R l) ↦ μ q.1) =
      ∑ l, (R l : ℝ) * logMgf (P l) (p l) (φ l) (μ l) := by
  have hlog := logMgf_directProduct_sum (ι := Σ l, Fin (R l))
    (fun q ↦ hgood q.1) (fun q ↦ hφ q.1)
    (μ := fun q : Σ l, Fin (R l) ↦ μ q.1)
    (mem_directProductParamSet_iff.2 fun q ↦ mem_directProductParamSet_iff.1 hμ q.1)
  have hfn : repeatedDirectProductEstimator (R := R) φ =
      fun ω : (q : Σ l, Fin (R l)) → Ω q.1 ↦ ∑ q, φ q.1 (ω q) := rfl
  rw [hfn, hlog, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Fin.sum_const (R l) (logMgf (P l) (p l) (φ l) (μ l))).trans (by simp)

/-- Multiple-outcomes reduction for Hellinger affinity: on the `Σ l, Fin (R l)` direct product,
the Hellinger affinity between replicated parameters `fun q ↦ μ q.1` and `fun q ↦ ν q.1` equals
`∏ l, hellingerAffinity (P l) (p l) (μ l) (ν l) ^ R l`. -/
theorem hellingerAffinity_repeatedDirectProduct [∀ l, MeasurableSpace (Ω l)]
    {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)] {p : ∀ l, M l → Ω l → ℝ}
    {R : ι → ℕ} {μ ν : ∀ l, M l}
    (hμ : ∀ l ω, 0 ≤ p l (μ l) ω) (hν : ∀ l ω, 0 ≤ p l (ν l) ω) :
    hellingerAffinity (Measure.pi fun q : Σ l, Fin (R l) ↦ P q.1)
        (directProductDensity fun q : Σ l, Fin (R l) ↦ p q.1)
        (fun q : Σ l, Fin (R l) ↦ μ q.1) (fun q : Σ l, Fin (R l) ↦ ν q.1) =
      ∏ l, hellingerAffinity (P l) (p l) (μ l) (ν l) ^ R l := by
  have haff := hellingerAffinity_directProduct (ι := Σ l, Fin (R l))
    (P := fun q : Σ l, Fin (R l) ↦ P q.1) (p := fun q : Σ l, Fin (R l) ↦ p q.1)
    (μ := fun q : Σ l, Fin (R l) ↦ μ q.1) (ν := fun q : Σ l, Fin (R l) ↦ ν q.1)
    (fun q ω ↦ hμ q.1 ω) (fun q ω ↦ hν q.1 ω)
  rw [haff, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  exact Fin.prod_const (R l) (hellingerAffinity (P l) (p l) (μ l) (ν l))

/-- Logarithmic multiple-outcomes reduction for Hellinger affinity on good pairs:
`Real.log (hellingerAffinity ...)` equals `∑ l, (R l : ℝ) * Real.log (hellingerAffinity ...)`. -/
theorem log_hellingerAffinity_repeatedDirectProduct [∀ l, MeasurableSpace (Ω l)]
    [∀ l, NormedAddCommGroup (M l)] [∀ l, NormedSpace ℝ (M l)] [∀ l, FiniteDimensional ℝ (M l)]
    {P : ∀ l, Measure (Ω l)} [∀ l, SigmaFinite (P l)]
    {ℳ : ∀ l, Set (M l)} {p : ∀ l, M l → Ω l → ℝ} {ℱ : ∀ l, Submodule ℝ (Ω l → ℝ)}
    [∀ l, FiniteDimensional ℝ (ℱ l)]
    (hgood : ∀ l, IsGoodPair (P l) (ℳ l) (p l) (ℱ l))
    {R : ι → ℕ} {μ ν : ∀ l, M l}
    (hμ : μ ∈ directProductParamSet ℳ) (hν : ν ∈ directProductParamSet ℳ) :
    Real.log (hellingerAffinity (Measure.pi fun q : Σ l, Fin (R l) ↦ P q.1)
        (directProductDensity fun q : Σ l, Fin (R l) ↦ p q.1)
        (fun q : Σ l, Fin (R l) ↦ μ q.1) (fun q : Σ l, Fin (R l) ↦ ν q.1)) =
      ∑ l, (R l : ℝ) * Real.log (hellingerAffinity (P l) (p l) (μ l) (ν l)) := by
  have hμ' := mem_directProductParamSet_iff.1 hμ
  have hν' := mem_directProductParamSet_iff.1 hν
  rw [hellingerAffinity_repeatedDirectProduct
    (fun l ω ↦ ((hgood l).density_pos (μ l) (hμ' l) ω).le)
    (fun l ω ↦ ((hgood l).density_pos (ν l) (hν' l) ω).le)]
  have hne : ∀ l ∈ (Finset.univ : Finset ι),
      hellingerAffinity (P l) (p l) (μ l) (ν l) ^ R l ≠ 0 := fun l _ ↦
    pow_ne_zero _ ((hgood l).hellingerAffinity_pos (hμ' l) (hν' l)).ne'
  rw [Real.log_prod hne]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.log_pow]

end MultipleOutcomes

/-! ### Example 1: Discrete distributions -/

section DiscreteDistributions

/-- The relatively open standard simplex in `EuclideanSpace ℝ (Fin n)`: vectors `μ` with
`0 < μ i` for all `i` and `∑ i, μ i = 1`. -/
def openStdSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {μ | (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1}

/-- Definitional unfolding of `openStdSimplex`. -/
theorem openStdSimplex_def (n : ℕ) :
    openStdSimplex n = {μ : EuclideanSpace ℝ (Fin n) | (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1} := by
  rfl

/-- Membership criterion for `openStdSimplex n`. -/
@[simp, grind =]
theorem mem_openStdSimplex_iff {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ openStdSimplex n ↔ (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 := by
  rfl

/-- The discrete parametric density `discreteDensity n μ i = μ i` on `Fin n` with respect to
counting measure. -/
def discreteDensity (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  μ i

/-- Definitional unfolding of `discreteDensity`. -/
theorem discreteDensity_def (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) :
    discreteDensity n μ = fun i ↦ μ i := by
  rfl

/-- Coordinatewise evaluation of `discreteDensity`. -/
@[simp, grind =]
theorem discreteDensity_apply (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    discreteDensity n μ i = μ i := by
  rfl

/-- Convexity of the relatively open standard simplex `openStdSimplex n`. -/
theorem convex_openStdSimplex (n : ℕ) : Convex ℝ (openStdSimplex n) := by
  intro μ hμ ν hν a b ha hb hab
  rcases mem_openStdSimplex_iff.1 hμ with ⟨hμ_pos, hμ_sum⟩
  rcases mem_openStdSimplex_iff.1 hν with ⟨hν_pos, hν_sum⟩
  rw [mem_openStdSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · change 0 < a * μ i + b * ν i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hν_pos i
    · have haμ : 0 < a * μ i := mul_pos ha_pos (hμ_pos i)
      have hbν : 0 ≤ b * ν i := mul_nonneg hb (hν_pos i).le
      linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hμ_sum, hν_sum, mul_one]
    exact hab

private lemma affineSpan_openStdSimplex {n : ℕ} [NeZero n] :
    (affineSpan ℝ (openStdSimplex n) : Set (EuclideanSpace ℝ (Fin n))) =
      {μ | ∑ i, μ i = 1} := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {μ | ∑ i, μ i = 1}
      smul_vsub_vadd_mem' t p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
        change ∑ i : Fin n, (t • (p₁ -ᵥ p₂) +ᵥ p₃) i = 1
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hp₁' : ∑ i, p₁ i = 1 := hp₁
        have hp₂' : ∑ i, p₂ i = 1 := hp₂
        have hp₃' : ∑ i, p₃ i = 1 := hp₃
        rw [hp₁', hp₂', hp₃']
        ring }
  apply Subset.antisymm
  · have hle : affineSpan ℝ (openStdSimplex n) ≤ H :=
      affineSpan_le.2 fun μ hμ ↦ (mem_openStdSimplex_iff.1 hμ).2
    exact fun μ hμ ↦ hle hμ
  · intro μ hμ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹)
    have hc_mem : c ∈ openStdSimplex n := by
      refine mem_openStdSimplex_iff.2 ⟨fun _ ↦ inv_pos.2 hn_pos, ?_⟩
      simp [c, hn_pos.ne']
    let B : ℝ := 1 + ∑ j, |μ j|
    have hB_one : 1 ≤ B := by
      have hsum_nn : 0 ≤ ∑ j, |μ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      dsimp [B]
      linarith
    have hB_gt : ∀ i, -B < μ i := fun i ↦ by
      have hle : |μ i| ≤ ∑ j, |μ j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (μ j)) (Finset.mem_univ i)
      have hlt : |μ i| < B := by
        dsimp [B]
        linarith
      have hneg := neg_abs_le (μ i)
      linarith
    let t : ℝ := (2 * (n : ℝ) * B)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) * B := by nlinarith
      rw [one_div]
      exact inv_anti₀ (by positivity) h2
    let ν : EuclideanSpace ℝ (Fin n) := (1 - t) • c + t • μ
    have hν_mem : ν ∈ openStdSimplex n := by
      refine mem_openStdSimplex_iff.2 ⟨fun i ↦ ?_, ?_⟩
      · have h1 : (2 * (n : ℝ))⁻¹ ≤ (1 - t) * c i := by
          have hsub : (1 / 2 : ℝ) ≤ 1 - t := by linarith
          calc (2 * (n : ℝ))⁻¹
              = (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by ring
            _ ≤ (1 - t) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hsub (inv_nonneg.2 hn_pos.le)
            _ = (1 - t) * c i := rfl
        have h2 : -(2 * (n : ℝ))⁻¹ < t * μ i := by
          have hmul := mul_lt_mul_of_pos_left (hB_gt i) ht_pos
          have hcalc : t * (-B) = -(2 * (n : ℝ))⁻¹ := by
            dsimp [t]
            field_simp [hn_pos.ne', hB_one]
          linarith
        change 0 < (1 - t) * c i + t * μ i
        linarith
      · have hc_sum : ∑ i, c i = 1 := (mem_openStdSimplex_iff.1 hc_mem).2
        have hμ_sum : ∑ i, μ i = 1 := hμ
        change ∑ i, ((1 - t) * c i + t * μ i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc_sum, hμ_sum]
        ring
    have hline : AffineMap.lineMap c ν t⁻¹ = μ := by
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ν]
      field_simp [ht_pos.ne']
      ring
    rw [← hline]
    exact AffineMap.lineMap_mem t⁻¹
      (subset_affineSpan ℝ _ hc_mem) (subset_affineSpan ℝ _ hν_mem)

/-- Relative openness of `openStdSimplex n` inside its affine span for `[NeZero n]`. -/
theorem relOpen_openStdSimplex (n : ℕ) [NeZero n] :
    intrinsicInterior ℝ (openStdSimplex n) = openStdSimplex n := by
  refine Subset.antisymm intrinsicInterior_subset fun μ hμ ↦ ?_
  have hμ_span : μ ∈ affineSpan ℝ (openStdSimplex n) := subset_affineSpan ℝ _ hμ
  refine mem_intrinsicInterior.2 ⟨⟨μ, hμ_span⟩, ?_, rfl⟩
  let U : Set (affineSpan ℝ (openStdSimplex n)) :=
    ⋂ i : Fin n, {x : affineSpan ℝ (openStdSimplex n) | 0 < (x : EuclideanSpace ℝ (Fin n)) i}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun x : affineSpan ℝ (openStdSimplex n) ↦
        (x : EuclideanSpace ℝ (Fin n)) i) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_subtype_val
    exact isOpen_Ioi.preimage hcont
  have hU_eq : U = ((↑) ⁻¹' openStdSimplex n : Set (affineSpan ℝ (openStdSimplex n))) := by
    ext x
    have hx_sum : ∑ i, (x : EuclideanSpace ℝ (Fin n)) i = 1 := by
      have hx_span := x.2
      rw [← SetLike.mem_coe, affineSpan_openStdSimplex] at hx_span
      exact hx_span
    simp only [U, mem_iInter, mem_ofPred_eq, mem_preimage, mem_openStdSimplex_iff]
    exact ⟨fun h ↦ ⟨h, hx_sum⟩, fun h ↦ h.1⟩
  rw [← hU_eq, hU_open.interior_eq]
  simp only [U, mem_iInter, mem_ofPred_eq]
  intro i
  exact (mem_openStdSimplex_iff.1 hμ).1 i

/-- For `n ≥ 1`, the finite discrete parametric density family `discreteDensity n` on
`openStdSimplex n` with full estimator space `⊤ : Submodule ℝ (Fin n → ℝ)` and counting measure
`Measure.count` on `Fin n` forms a good pair. -/
theorem isGoodPair_discrete (n : ℕ) [NeZero n] :
    IsGoodPair (Measure.count : Measure (Fin n)) (openStdSimplex n) (discreteDensity n)
      (⊤ : Submodule ℝ (Fin n → ℝ)) where
  convex_param := convex_openStdSimplex n
  relOpen_param := relOpen_openStdSimplex n
  isProbabilityDensity μ hμ :=
    { measurable := Measurable.of_discrete
      nonneg i := by
        rw [discreteDensity_apply]
        exact ((mem_openStdSimplex_iff.1 hμ).1 i).le
      integrable := Integrable.of_finite
      integral_eq_one := by
        rw [integral_fintype Integrable.of_finite]
        simp [(mem_openStdSimplex_iff.1 hμ).2] }
  density_pos μ hμ i := by
    rw [discreteDensity_apply]
    exact (mem_openStdSimplex_iff.1 hμ).1 i
  measurable_mem _ _ := Measurable.of_discrete
  const_mem _ := Submodule.mem_top
  log_div_mem _ _ _ _ := Submodule.mem_top
  integrable_exp_mul _ _ _ _ := Integrable.of_finite
  concaveOn_logMgf φ _ := by
    refine ⟨convex_openStdSimplex n, fun μ hμ ν hν a b ha hb hab ↦ ?_⟩
    let L : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ ∑ i, Real.exp (φ i) * θ i
    have hval (θ : EuclideanSpace ℝ (Fin n)) :
        logMgf (Measure.count : Measure (Fin n)) (discreteDensity n) φ θ = Real.log (L θ) := by
      rw [logMgf_def, integral_fintype Integrable.of_finite]
      simp [L]
    have hL_pos {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ openStdSimplex n) : 0 < L θ := by
      refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      exact mul_pos (Real.exp_pos (φ i)) ((mem_openStdSimplex_iff.1 hθ).1 i)
    have hL_aff : L (a • μ + b • ν) = a • L μ + b • L ν := by
      dsimp [L]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Real.exp (φ i) * (a * μ i + b * ν i) =
        a * (Real.exp (φ i) * μ i) + b * (Real.exp (φ i) * ν i)
      ring
    rw [hval μ, hval ν, hval (a • μ + b • ν)]
    change a • Real.log (L μ) + b • Real.log (L ν) ≤ Real.log (L (a • μ + b • ν))
    rw [hL_aff]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (hL_pos hμ) (hL_pos hν) ha hb hab

/-- The finite discrete observation space `Fin n` is a Polish Borel space. -/
theorem polishSpace_and_borelSpace_fin (n : ℕ) :
    PolishSpace (Fin n) ∧ BorelSpace (Fin n) :=
  ⟨inferInstance, inferInstance⟩

/-- The dimension of the discrete estimator space `⊤ : Submodule ℝ (Fin n → ℝ)` is `n`. -/
theorem finrank_discreteEstimatorSubmodule (n : ℕ) :
    Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
  rw [finrank_top, Module.finrank_fin_fun]

/-- Closed-form formula for the Hellinger affinity of discrete distributions on `Fin n` with
respect to counting measure. -/
theorem hellingerAffinity_discrete (n : ℕ) (μ ν : EuclideanSpace ℝ (Fin n)) :
    hellingerAffinity (Measure.count : Measure (Fin n)) (discreteDensity n) μ ν =
      ∑ i, √(μ i * ν i) := by
  rw [hellingerAffinity_def, integral_fintype Integrable.of_finite]
  simp

end DiscreteDistributions

end Papers.arxiv_2112_03390
