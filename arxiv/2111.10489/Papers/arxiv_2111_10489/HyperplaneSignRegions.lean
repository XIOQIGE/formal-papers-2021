module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10489.HyperplaneGeneralPosition

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Powerset

/-!
# Strict Sign Regions of Central Hyperplane Arrangements

This module formalizes strict orthant-type sign regions of central hyperplane arrangements in
general position in `EuclideanSpace ℝ (Fin d)`, ray existence along arbitrary sign patterns,
nonemptiness inside every ball around the center, openness, convexity, pairwise disjointness,
the `2 ^ Fintype.card ι` count, and planar general-position benchmarks.

## Main declarations

* `Papers.arxiv_2111_10489.signRegion`, `Papers.arxiv_2111_10489.signRegion_def`,
  `Papers.arxiv_2111_10489.mem_signRegion_iff`.
* `Papers.arxiv_2111_10489.exists_ray_strict_signs_of_linearIndependent`,
  `Papers.arxiv_2111_10489.exists_ray_strict_signs_of_isInGeneralPosition`,
  `Papers.arxiv_2111_10489.nonempty_ball_inter_signRegion`,
  `Papers.arxiv_2111_10489.nonempty_signRegion`,
  `Papers.arxiv_2111_10489.pairwise_disjoint_signRegion`,
  `Papers.arxiv_2111_10489.isOpen_signRegion`,
  `Papers.arxiv_2111_10489.convex_signRegion`,
  `Papers.arxiv_2111_10489.injective_and_card_signRegion`.
* `Papers.arxiv_2111_10489.benchmark_finTwo_axes_central_generalPosition`,
  `Papers.arxiv_2111_10489.benchmark_finTwo_parallel_not_generalPosition`,
  `Papers.arxiv_2111_10489.benchmark_finTwo_dependent_central_not_generalPosition`.

## Source correspondence

Corresponds to `embedded.tex` (`arXiv:2111.10489v1`), Section 3.2,
lines 178–183 and 208–217 (Zaslavsky sign-region count for central arrangements of at most `d`
hyperplanes and the sign-region construction used in ``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_10489

open scoped InnerProductSpace RealInnerProductSpace

section SignRegions

/-- The open orthant-type sign region of a hyperplane arrangement `(a, b)` determined by the
subset `S` of hyperplanes on whose strictly positive side `a i ⋅ z > b i` a point lies. -/
def signRegion {d : ℕ} {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ)
    (S : Set ι) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | (∀ i ∈ S, b i < inner ℝ (a i) z) ∧ (∀ i, i ∉ S → inner ℝ (a i) z < b i)}

/-- Definitional unfolding of `signRegion`. -/
theorem signRegion_def {d : ℕ} {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ)
    (S : Set ι) :
    signRegion a b S =
      {z | (∀ i ∈ S, b i < inner ℝ (a i) z) ∧ (∀ i, i ∉ S → inner ℝ (a i) z < b i)} := rfl

@[simp, grind =]
theorem mem_signRegion_iff {d : ℕ} {ι : Type*} {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ}
    {S : Set ι} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ signRegion a b S ↔
      (∀ i ∈ S, b i < inner ℝ (a i) z) ∧ (∀ i, i ∉ S → inner ℝ (a i) z < b i) := Iff.rfl

/-- Given linearly independent normal vectors `a : ι → EuclideanSpace ℝ (Fin d)` and any target
values `s : ι → ℝ`, there exists a direction `v` achieving `⟪a i, v⟫ = s i` for every `i`. -/
theorem exists_ray_strict_signs_of_linearIndependent {d : ℕ} {ι : Type*}
    {a : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ a) (s : ι → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d), ∀ i : ι, inner ℝ (a i) v = s i := by
  let bSpan : Module.Basis ι ℝ (Submodule.span ℝ (Set.range a)) := Module.Basis.span hli
  let fSpan : Submodule.span ℝ (Set.range a) →ₗ[ℝ] ℝ := bSpan.constr ℝ s
  let P : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Submodule.span ℝ (Set.range a) :=
    (Submodule.span ℝ (Set.range a)).orthogonalProjectionOnto.toLinearMap
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (fSpan.comp P).toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f, ?_⟩
  intro i
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change fSpan ((Submodule.span ℝ (Set.range a)).orthogonalProjectionOnto (a i)) = s i
  have hmem : a i ∈ Submodule.span ℝ (Set.range a) := Submodule.subset_span ⟨i, rfl⟩
  have hproj : (Submodule.span ℝ (Set.range a)).orthogonalProjectionOnto (a i) = ⟨a i, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a i, hmem⟩
  rw [hproj]
  have hb : bSpan i = ⟨a i, hmem⟩ := Module.Basis.span_apply hli i
  rw [← hb]
  exact Module.Basis.constr_basis bSpan ℝ s i

/-- For a central hyperplane arrangement in general position centered at `x₀` and any index subset
`S`, there exists a ray direction `v` such that `x₀ + t • v` lies on the strictly positive side of
every hyperplane in `S` and on the strictly negative side of every hyperplane outside `S` for all
`t > 0`. -/
theorem exists_ray_strict_signs_of_isInGeneralPosition {d : ℕ} {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i : ι, x₀ ∈ hyperplaneSet (a i) (b i)) (hgp : IsInGeneralPosition a b)
    (S : Set ι) :
    ∃ v : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
      (∀ i ∈ S, b i < inner ℝ (a i) (x₀ + t • v)) ∧
      (∀ i, i ∉ S → inner ℝ (a i) (x₀ + t • v) < b i) := by
  classical
  have hcent : IsCentralArrangement a b :=
    isCentralArrangement_iff.mpr ⟨x₀, fun i ↦ mem_hyperplaneSet_iff.mp (hx₀ i)⟩
  have hli := linearIndependent_of_isCentralArrangement_of_isInGeneralPosition hcent hgp
  obtain ⟨v, hv⟩ :=
    exists_ray_strict_signs_of_linearIndependent hli (fun i ↦ if i ∈ S then 1 else -1)
  refine ⟨v, fun t ht ↦ ⟨?_, ?_⟩⟩
  · intro i hi
    rw [inner_add_right, inner_smul_right, mem_hyperplaneSet_iff.mp (hx₀ i), hv i]
    simp only [hi, ↓reduceIte]
    linarith
  · intro i hi
    rw [inner_add_right, inner_smul_right, mem_hyperplaneSet_iff.mp (hx₀ i), hv i]
    simp only [hi, ↓reduceIte]
    linarith

/-- Every open ball `Metric.ball x₀ δ` (`δ > 0`) centered at a common intersection point `x₀` of a
general-position hyperplane arrangement meets every strict sign region `signRegion a b S`. -/
theorem nonempty_ball_inter_signRegion {d : ℕ} {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i : ι, x₀ ∈ hyperplaneSet (a i) (b i)) (hgp : IsInGeneralPosition a b)
    (S : Set ι) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball x₀ δ ∩ signRegion a b S).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ray_strict_signs_of_isInGeneralPosition hx₀ hgp S
  let t : ℝ := δ / (2 * (‖v‖ + 1))
  have hdenom : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht : 0 < t := div_pos hδ hdenom
  refine ⟨x₀ + t • v, ?_, mem_signRegion_iff.mpr (hv t ht)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  have hv_lt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
  calc
    t * ‖v‖ = δ * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
    _ < δ * 1 := by
      gcongr
      exact (div_lt_one hdenom).mpr hv_lt
    _ = δ := mul_one δ

/-- Every strict sign region of a finite central arrangement in general position is nonempty. -/
theorem nonempty_signRegion {d : ℕ} {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b) (S : Set ι) :
    (signRegion a b S).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := isCentralArrangement_iff.mp hcent
  obtain ⟨z, _, hz⟩ :=
    nonempty_ball_inter_signRegion (fun i ↦ mem_hyperplaneSet_iff.mpr (hx₀ i)) hgp S one_pos
  exact ⟨z, hz⟩

/-- Distinct `Finset` sign patterns determine disjoint strict sign regions. -/
theorem pairwise_disjoint_signRegion {d : ℕ} {ι : Type*}
    (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ) :
    Pairwise (Function.onFun Disjoint fun S : Finset ι ↦ signRegion a b (S : Set ι)) := by
  intro S₁ S₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_signRegion_iff] at hz₁ hz₂
  have hnot : ¬ (S₁ = S₂) := hne
  rw [Finset.ext_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  by_cases hi₁ : i ∈ S₁
  · have hi₂ : i ∉ S₂ := by tauto
    have hgt : b i < inner ℝ (a i) z := hz₁.1 i hi₁
    have hlt : inner ℝ (a i) z < b i := hz₂.2 i hi₂
    linarith
  · have hi₂ : i ∈ S₂ := by tauto
    have hlt : inner ℝ (a i) z < b i := hz₁.2 i hi₁
    have hgt : b i < inner ℝ (a i) z := hz₂.1 i hi₂
    linarith

/-- Every strict sign region of a finite hyperplane arrangement is open. -/
theorem isOpen_signRegion {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ) (S : Set ι) :
    IsOpen (signRegion a b S) := by
  classical
  have heq : signRegion a b S =
      (⋂ i : ι, if i ∈ S then {z | b i < inner ℝ (a i) z} else {z | inner ℝ (a i) z < b i}) := by
    ext z
    simp only [mem_signRegion_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hpos, hneg⟩ i
      by_cases hi : i ∈ S
      · simpa [hi] using hpos i hi
      · simpa [hi] using hneg i hi
    · intro hz
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simpa [hi] using hz i
      · simpa [hi] using hz i
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (a i) z) :=
    continuous_const.inner continuous_id
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact isOpen_lt continuous_const hcont
  · simp only [hi, ↓reduceIte]
    exact isOpen_lt hcont continuous_const

/-- Every strict sign region of a hyperplane arrangement is convex. -/
theorem convex_signRegion {d : ℕ} {ι : Type*}
    (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → ℝ) (S : Set ι) :
    Convex ℝ (signRegion a b S) := by
  have heq : signRegion a b S =
      (⋂ i ∈ S, {z | b i < inner ℝ (a i) z}) ∩
        (⋂ i ∈ Sᶜ, {z | inner ℝ (a i) z < b i}) := by
    ext z
    simp [mem_signRegion_iff]
  rw [heq]
  refine Convex.inter ?_ ?_
  · refine convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
    exact convex_halfSpace_gt
      ⟨fun x y ↦ inner_add_right (a i) x y, fun c x ↦ inner_smul_right (a i) x c⟩ (b i)
  · refine convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_
    exact convex_halfSpace_lt
      ⟨fun x y ↦ inner_add_right (a i) x y, fun c x ↦ inner_smul_right (a i) x c⟩ (b i)

/-- For a finite central hyperplane arrangement in general position, the `Finset ι`-indexed
family `S ↦ signRegion a b S` is injective, so any two distinct `Finset` sign patterns determine
distinct nonempty open convex regions (yielding `2 ^ Fintype.card ι` distinct regions). -/
theorem injective_and_card_signRegion {d : ℕ} {ι : Type*} [Fintype ι]
    {a : ι → EuclideanSpace ℝ (Fin d)} {b : ι → ℝ}
    (hcent : IsCentralArrangement a b) (hgp : IsInGeneralPosition a b) :
    Function.Injective (fun S : Finset ι ↦ signRegion a b (S : Set ι)) ∧
      Fintype.card (Finset ι) = 2 ^ Fintype.card ι := by
  have hinj : Function.Injective (fun S : Finset ι ↦ signRegion a b (S : Set ι)) := by
    intro S₁ S₂ heq
    by_contra hne
    have hdisj := pairwise_disjoint_signRegion a b hne
    obtain ⟨z, hz⟩ := nonempty_signRegion hcent hgp (S₁ : Set ι)
    exact Set.disjoint_left.mp hdisj hz (heq ▸ hz)
  exact ⟨hinj, Fintype.card_finset⟩

end SignRegions

section Benchmarks

/-- Non-vacuity benchmark: the two coordinate axes in `EuclideanSpace ℝ (Fin 2)` form a central
arrangement in general position. -/
theorem benchmark_finTwo_axes_central_generalPosition :
    IsCentralArrangement (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ ↦ (0 : ℝ)) ∧
      IsInGeneralPosition (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ ↦ (0 : ℝ)) := by
  have hcent : IsCentralArrangement (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ ↦ (0 : ℝ)) := by
    rw [isCentralArrangement_iff]
    exact ⟨0, fun i ↦ by simp⟩
  have hli : LinearIndependent ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact isCentralArrangement_and_isInGeneralPosition_iff_linearIndependent.mpr ⟨hcent, hli⟩

/-- Negative benchmark: two distinct parallel lines (`x₀ = 0` and `x₀ = 1`) in
`EuclideanSpace ℝ (Fin 2)` are neither central nor in general position. -/
theorem benchmark_finTwo_parallel_not_generalPosition :
    ¬ IsCentralArrangement (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) ![0, 1] ∧
      ¬ IsInGeneralPosition (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) ![0, 1] := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  let b : Fin 2 → ℝ := ![0, 1]
  have hnot_cent : ¬ IsCentralArrangement a b := by
    rw [isCentralArrangement_iff]
    rintro ⟨x₀, hx₀⟩
    have h0 := hx₀ 0
    have h1 := hx₀ 1
    simp [a, b] at h0 h1
    linarith
  have hnot_gp : ¬ IsInGeneralPosition a b := by
    intro hgp
    have hpair := (isInGeneralPosition_iff.mp hgp Finset.univ).1 (by simp)
    obtain ⟨x₀, hx₀⟩ := hpair.1
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, mem_hyperplaneSet_iff] at hx₀
    have h0 := hx₀ 0
    have h1 := hx₀ 1
    simp [a, b] at h0 h1
    linarith
  exact ⟨hnot_cent, hnot_gp⟩

/-- Negative benchmark: two coincident lines through the origin (`x₀ = 0` repeated twice) in
`EuclideanSpace ℝ (Fin 2)` form a central arrangement that fails general position. -/
theorem benchmark_finTwo_dependent_central_not_generalPosition :
    IsCentralArrangement (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) (fun _ ↦ 0) ∧
      ¬ IsInGeneralPosition (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) (fun _ ↦ 0) := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  let b : Fin 2 → ℝ := fun _ ↦ 0
  have hcent : IsCentralArrangement a b := by
    rw [isCentralArrangement_iff]
    exact ⟨0, fun _ ↦ by simp [b]⟩
  refine ⟨hcent, ?_⟩
  intro hgp
  have hli := linearIndependent_of_isCentralArrangement_of_isInGeneralPosition hcent hgp
  have heq : (0 : Fin 2) = 1 := hli.injective rfl
  exact Fin.zero_ne_one heq

end Benchmarks

end Papers.arxiv_2111_10489
