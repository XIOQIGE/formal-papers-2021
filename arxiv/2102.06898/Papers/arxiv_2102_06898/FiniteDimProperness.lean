module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2102_06898.CountableDomination
public import Papers.arxiv_2102_06898.DimensionTransfer
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Sum
import Papers.arxiv_2102_06898.Axioms
import Papers.arxiv_2102_06898.ConeCharacterization
import Papers.arxiv_2102_06898.EfficientEmbedding
import Papers.arxiv_2102_06898.PositiveCone

/-!
# Finite-Dimensional Properness and Finite-Support Probability Measures

This module formalizes Shapley–Baucells finite-dimensional properness and the finite-support case
of Footnote `\label{n:SB DMO}` in McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Section 2):
1. Every pointed convex cone in a finite-dimensional real vector space has a nonempty relative
   algebraic interior (`nonempty_relativeAlgebraicInterior_of_finiteDimensional`).
2. Consequently, every finite-dimensional mixture preorder satisfies singleton domination `SD`
   (`finite_mixDim_imp_hasSingletonDomination`) and `MC → MR`
   (`finite_mixDim_isMixtureContinuous_imp_hasMultiRep`).
3. For any finite nonempty measurable space `X` with measurable singletons,
   `MeasureTheory.ProbabilityMeasure X` is mixture-isomorphic to `Convexity.StdSimplex ℝ X`, has
   mixture dimension `|X| - 1` (`mixDim_probabilityMeasure_finite`), and therefore satisfies
   `MC → MR` (`finite_probabilityMeasure_isMixtureContinuous_imp_hasMultiRep`).

## Main declarations

* `nonempty_relativeAlgebraicInterior_of_finiteDimensional`: finite-dimensional pointed cones have
  nonempty relative algebraic interior.
* `finite_mixDim_imp_hasSingletonDomination`: finite mixture dimension implies `SD` (properness).
* `finite_mixDim_isMixtureContinuous_imp_hasMultiRep`: Shapley–Baucells theorem (`dim M < ℵ₀`,
  `MC → MR`).
* `mixDim_probabilityMeasure_finite`: `mixDim (ProbabilityMeasure X) = |X| - 1` for finite
  nonempty `X` with measurable singletons (`\label{n:SB DMO}`).
* `finite_probabilityMeasure_isMixtureContinuous_imp_hasMultiRep`: `MC → MR` for finite `X`
  (`\label{n:SB DMO}`).

## Source correspondence

* `main.tex`:
  * Section 2 (lines 1032–1035, 1062–1066): Shapley–Baucells finite-dimensional properness,
    Footnote `\label{n:SB DMO}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set

universe u

section FiniteDimProperness

/-- Every pointed convex cone in a finite-dimensional real vector space has a nonempty relative
algebraic interior (`main.tex` line 1033). -/
theorem nonempty_relativeAlgebraicInterior_of_finiteDimensional
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (C : PointedCone ℝ V) :
    (RelativeAlgebraicInterior (C : Set V)).Nonempty := by
  let W : Submodule ℝ V := Submodule.span ℝ (C : Set V)
  let b := Module.finBasis ℝ W
  have hdecomp : ∀ i : Fin (Module.finrank ℝ W),
      ∃ x ∈ C, ∃ y ∈ C, (b i : V) = x - y := fun i ↦
    (mem_span_cone_iff_sub C (b i : V)).mp (b i).2
  let x : Fin (Module.finrank ℝ W) → V := fun i ↦ Classical.choose (hdecomp i)
  let y : Fin (Module.finrank ℝ W) → V :=
    fun i ↦ Classical.choose (Classical.choose_spec (hdecomp i)).2
  have hx : ∀ i, x i ∈ C := fun i ↦ (Classical.choose_spec (hdecomp i)).1
  have hy : ∀ i, y i ∈ C := fun i ↦ (Classical.choose_spec (Classical.choose_spec (hdecomp i)).2).1
  have hbi : ∀ i, (b i : V) = x i - y i := fun i ↦
    (Classical.choose_spec (Classical.choose_spec (hdecomp i)).2).2
  let v : V := ∑ i : Fin (Module.finrank ℝ W), (x i + y i)
  have hvC : v ∈ C := by
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ W)),
        (∑ i ∈ s, (x i + y i)) ∈ C := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp [C.zero_mem]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact C.add_mem (C.add_mem (hx i) (hy i)) ih
    exact hsum Finset.univ
  refine ⟨v, (mem_relativeAlgebraicInterior_pointedCone_iff C v).mpr ⟨hvC, fun w hw ↦ ?_⟩⟩
  have hwW : w ∈ W := by
    rw [affineSpan_pointedCone_eq_span, Submodule.coe_toAffineSubspace, SetLike.mem_coe] at hw
    exact hw
  let c : Fin (Module.finrank ℝ W) → ℝ := fun i ↦ b.repr ⟨w, hwW⟩ i
  have hw_eq : w = ∑ i : Fin (Module.finrank ℝ W), c i • (x i - y i) := by
    have hrep : (⟨w, hwW⟩ : W) = ∑ i : Fin (Module.finrank ℝ W), c i • b i := by
      simp [c]
    have hval := congrArg (fun u : W ↦ (u : V)) hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    rw [hval]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hbi i]
  let R : ℝ := 1 + ∑ i : Fin (Module.finrank ℝ W), |c i|
  have hsum_nn : 0 ≤ ∑ i : Fin (Module.finrank ℝ W), |c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)
  have hR_pos : 0 < R := by linarith
  refine ⟨R⁻¹, inv_pos.mpr hR_pos, ?_⟩
  have hcomb : v + R⁻¹ • w =
      ∑ i : Fin (Module.finrank ℝ W),
        ((1 + c i / R) • x i + (1 - c i / R) • y i) := by
    dsimp [v]
    rw [hw_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have hdiv : R⁻¹ * c i = c i / R := by ring
    rw [hdiv]
    module
  rw [hcomb]
  have hsum_mem : ∀ s : Finset (Fin (Module.finrank ℝ W)),
      (∑ i ∈ s, ((1 + c i / R) • x i + (1 - c i / R) • y i)) ∈ C := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [C.zero_mem]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hci_le : |c i| ≤ R := by
        have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)
        linarith
      have hci_bd := abs_le.mp hci_le
      have hdiv_le : c i / R ≤ 1 := (div_le_one hR_pos).mpr hci_bd.2
      have hneg_le : -1 ≤ c i / R := by
        rw [le_div_iff₀ hR_pos]
        linarith
      have h1 : 0 ≤ 1 + c i / R := by linarith
      have h2 : 0 ≤ 1 - c i / R := by linarith
      exact C.add_mem (C.add_mem (C.smul_mem h1 (hx i)) (C.smul_mem h2 (hy i))) ih
  exact hsum_mem Finset.univ

/-- Any finite-dimensional mixture preorder satisfies singleton domination `SD`
(`main.tex` line 1033). -/
theorem finite_mixDim_imp_hasSingletonDomination
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hdim : mixDim M < Cardinal.aleph0) :
    HasSingletonDomination M := by
  let e := EfficientEmbedding.canonicalEfficientEmbedding M
  let V := EfficientEmbedding.EfficientVectorSpace M
  have hrank : Module.rank ℝ V < Cardinal.aleph0 := by
    rwa [← mixDim_eq_rank e]
  have : FiniteDimensional ℝ V := Module.rank_lt_aleph0_iff.mp hrank
  exact (hasSingletonDomination_iff_nonempty_relativeAlgebraicInterior e).mpr
    (nonempty_relativeAlgebraicInterior_of_finiteDimensional (positiveCone e))

/-- Shapley–Baucells representation theorem (`main.tex` lines 1032–1035): every finite-dimensional
mixture preorder satisfying `MC` satisfies `SD`, `CD`, and `MR`. -/
theorem finite_mixDim_isMixtureContinuous_imp_hasMultiRep
    {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]
    (hdim : mixDim M < Cardinal.aleph0) (hMC : IsMixtureContinuous M) :
    HasMultiRep M :=
  isMixtureContinuous_and_hasCountableDomination_imp_hasMultiRep hMC
    (hasSingletonDomination_imp_hasCountableDomination
      (finite_mixDim_imp_hasSingletonDomination hdim))

open MeasureTheory in
private noncomputable def probToStdSimplex
    (X : Type u) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : ProbabilityMeasure X) : Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ ((p : Measure X) {x}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ x : X, ((p : Measure X) {x}).toReal = 1
    have hfin : ∀ x ∈ (Finset.univ : Finset X), (p : Measure X) {x} ≠ ⊤ := fun x _ ↦
      measure_ne_top _ _
    rw [← ENNReal.toReal_sum hfin]
    have hsum : ∑ x : X, (p : Measure X) {x} = (p : Measure X) Set.univ := by
      have hunion : (⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X)) = Set.univ := by
        ext x
        simp
      calc ∑ x : X, (p : Measure X) {x}
          = (p : Measure X) (⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X)) :=
            (measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
              fun x _ ↦ MeasurableSet.singleton x).symm
        _ = (p : Measure X) Set.univ := by rw [hunion]
    rw [hsum, measure_univ, ENNReal.toReal_one]

open MeasureTheory in
private noncomputable def probabilityMeasureMixtureEquivStdSimplex
    (X : Type u) [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    MixtureEquiv (ProbabilityMeasure X) (Convexity.StdSimplex ℝ X) where
  toFun := probToStdSimplex X
  invFun q :=
    ⟨Measure.sum fun x : X ↦ ENNReal.ofReal (q.weights x) • Measure.dirac x,
      { measure_univ := by
          rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
          simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
          have hnn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ q.weights x := fun x _ ↦
            q.weights_nonneg x
          rw [← ENNReal.ofReal_sum_of_nonneg hnn, q.total_of_fintype, ENNReal.ofReal_one] }⟩
  left_inv p := by
    classical
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext fun s hs ↦ ?_
    change (Measure.sum fun x : X ↦
        ENNReal.ofReal ((((probToStdSimplex X p).weights) x)) • Measure.dirac x) s =
      (p : Measure X) s
    rw [Measure.sum_apply _ hs, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hterm : ∀ x : X,
        ENNReal.ofReal ((probToStdSimplex X p).weights x) * s.indicator 1 x =
          if x ∈ s.toFinset then (p : Measure X) {x} else 0 := fun x ↦ by
      have hw : (probToStdSimplex X p).weights x = ((p : Measure X) {x}).toReal := rfl
      rw [hw]
      by_cases hx : x ∈ s
      · have hxf : x ∈ s.toFinset := Set.mem_toFinset.mpr hx
        simp [hx, hxf, ENNReal.ofReal_toReal (measure_ne_top (p : Measure X) {x})]
      · have hxf : x ∉ s.toFinset := fun h ↦ hx (Set.mem_toFinset.mp h)
        simp [hx, hxf]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs_union : (⋃ x ∈ s.toFinset, ({x} : Set X)) = s := by
      ext x
      simp
    calc ∑ x ∈ s.toFinset, (p : Measure X) {x}
        = (p : Measure X) (⋃ x ∈ s.toFinset, ({x} : Set X)) :=
          (measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            fun x _ ↦ MeasurableSet.singleton x).symm
      _ = (p : Measure X) s := by rw [hs_union]
  right_inv q := by
    classical
    ext x
    change ((Measure.sum fun y : X ↦
        ENNReal.ofReal (q.weights y) • Measure.dirac y) {x}).toReal = q.weights x
    rw [Measure.sum_apply _ (MeasurableSet.singleton x), tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton x)]
    have hterm : ∀ y : X,
        ENNReal.ofReal (q.weights y) * ({x} : Set X).indicator 1 y =
          if y = x then ENNReal.ofReal (q.weights x) else 0 := fun y ↦ by
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ENNReal.toReal_ofReal (q.weights_nonneg x)]
  map_mix' p₁ p₂ α := by
    ext x
    change (((MixtureSpace.mix p₁ p₂ α : ProbabilityMeasure X) : Measure X) {x}).toReal =
      (MixtureSpace.mix (probToStdSimplex X p₁) (probToStdSimplex X p₂) α).weights x
    rw [probabilityMeasure_mix_apply, MixtureSpace.stdSimplex_mix_apply]
    have h1 : (p₁ : Measure X) {x} ≠ ⊤ := measure_ne_top _ _
    have h2 : (p₂ : Measure X) {x} ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal α.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr α.2.2)]
    rfl

/-- Footnote `\label{n:SB DMO}` (`main.tex` line 1064): when `X` is finite and nonempty with
measurable singletons, `MeasureTheory.ProbabilityMeasure X` has mixture dimension `|X| - 1`. -/
theorem mixDim_probabilityMeasure_finite
    (X : Type u) [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    mixDim (MeasureTheory.ProbabilityMeasure X) =
      ((Fintype.card X - 1 : ℕ) : Cardinal.{u}) := by
  let eqv := probabilityMeasureMixtureEquivStdSimplex X
  let e_simp := EfficientEmbedding.canonicalEfficientEmbedding (Convexity.StdSimplex ℝ X)
  let e_prob :
      EfficientEmbedding (MeasureTheory.ProbabilityMeasure X)
        (EfficientEmbedding.EfficientVectorSpace (Convexity.StdSimplex ℝ X)) :=
    { toFun := fun p ↦ e_simp (eqv p)
      map_mix' := fun p q α ↦ by
        rw [eqv.map_mix, e_simp.map_mix]
      injective' := fun p q h ↦ eqv.injective (e_simp.injective h)
      span_sub_eq_top' := by
        rw [eq_top_iff]
        intro v _
        have hv : v ∈ Submodule.span ℝ {w | ∃ a b : Convexity.StdSimplex ℝ X,
            w = e_simp a - e_simp b} := by
          rw [e_simp.span_sub_eq_top]
          trivial
        refine Submodule.span_mono ?_ hv
        rintro _ ⟨a, b, rfl⟩
        exact ⟨eqv.symm a, eqv.symm b,
          congrArg₂ (fun x y ↦ e_simp x - e_simp y)
            (eqv.apply_symm_apply a).symm (eqv.apply_symm_apply b).symm⟩ }
  rw [mixDim_eq_rank e_prob, ← mixDim_eq_rank e_simp, mixDim_stdSimplex_finite X]

/-- Footnote `\label{n:SB DMO}` (`main.tex` lines 1062–1064): for finite `X`, any mixture preorder
on `MeasureTheory.ProbabilityMeasure X` satisfying `MC` satisfies `MR`. -/
theorem finite_probabilityMeasure_isMixtureContinuous_imp_hasMultiRep
    (X : Type u) [Finite X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Preorder (MeasureTheory.ProbabilityMeasure X)]
    [IsMixturePreorder (MeasureTheory.ProbabilityMeasure X)]
    (hMC : IsMixtureContinuous (MeasureTheory.ProbabilityMeasure X)) :
    HasMultiRep (MeasureTheory.ProbabilityMeasure X) := by
  let _ := Fintype.ofFinite X
  have hdim : mixDim (MeasureTheory.ProbabilityMeasure X) < Cardinal.aleph0 := by
    rw [mixDim_probabilityMeasure_finite X]
    exact Cardinal.natCast_lt_aleph0
  exact finite_mixDim_isMixtureContinuous_imp_hasMultiRep hdim hMC

end FiniteDimProperness

end Papers.arxiv_2102_06898
