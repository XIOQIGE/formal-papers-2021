module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2102_09856.Defs
public import Papers.arxiv_2102_09856.TechnicalLemmas
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial Coupling and Binomial Bounds for Random Geometric Neighborhoods

This module formalizes Section 3.3 of Bläsius–Friedrich–Krejca–Molitor (arXiv:2102.09856),
under standard Lean axioms:

1. **Multinomial law of disk-region counts**: For fixed endpoint positions `x, y : UnitTorus2`
   and radius `r`, the counts of `n - 2` remaining i.i.d. uniform vertices landing in
   `(commonRegion x y r, exclRegion x y r, exclRegion y x r, outerRegion x y r)` follow
   `TauCeti.Probability.multinomialMeasure (n - 2) (regionSimplex x y r)`, and coincide with
   `(N_{u ∩ v}, N_{u \ v} - 1, N_{v \ u} - 1, N_{\overline{u ∪ v}})` for adjacent `u, v`.
2. **Multinomial–binomial coupling (Lemma `lem:multi_vs_binom`)**: We prove a universal
   counterexample (`not_exists_multi_vs_binom_three`) showing that no coupling on any probability
   space achieves the paper's stated error bound `3 n max(p, q)²` (at `n = 1`, `p = q = 1/10`,
   every coupling has agreement probability `≤ 943 / 1000 < 970 / 1000`), and construct an
   explicit maximal coupling achieving the exact error `n (4pq + 2q² - 3pq²) ≤ 6 n max(p, q)²`
   together with an event-comparison corollary.
3. **Strict binomial comparison (Lemma `lem:equality_of_binomial_distributions`)**: Quantitative
   and asymptotic lower bounds on `P(X > Y)` for independent `X ~ Bin(n, p)` and `Y ~ Bin(n, q)`
   with `q ≤ p ≤ 1/2`.
4. **Lower bound on `P(X > 1)` (Lemma `lem:prob-x-more-than-1`)**: Quantitative bound
   `1 - e^{-c}(1 + c e^{c/n})`, uniform multiplicative bound with relative error
   `4 max(1/n, p)`, and `o(1)` asymptotic form for `c = p n = o(n)`.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 3.3.
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal ProbabilityTheory unitInterval Asymptotics
open Convexity MeasureTheory ProbabilityTheory

/-! ### 1. Multinomial Distribution of Neighborhood Sizes Given Vertex Positions -/

/-- Classifies a point `z : UnitTorus2` into one of the four disk regions determined by centers
`x, y` and radius `r`: `0` for `commonRegion`, `1` for `exclRegion x y`, `2` for
`exclRegion y x`, and `3` for `outerRegion x y`. -/
noncomputable def regionIndex (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) : Fin 4 :=
  @ite _ (dist z x ≤ r) (Classical.propDecidable _)
    (@ite _ (dist z y ≤ r) (Classical.propDecidable _) 0 1)
    (@ite _ (dist z y ≤ r) (Classical.propDecidable _) 2 3)

theorem regionIndex_def (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) :
    regionIndex x y r z =
      @ite _ (dist z x ≤ r) (Classical.propDecidable _)
        (@ite _ (dist z y ≤ r) (Classical.propDecidable _) 0 1)
        (@ite _ (dist z y ≤ r) (Classical.propDecidable _) 2 3) := by rfl

@[simp]
theorem regionIndex_eq_zero_iff (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) :
    regionIndex x y r z = 0 ↔ z ∈ commonRegion x y r := by
  rw [regionIndex_def, mem_commonRegion_iff]
  split_ifs <;> simp_all

@[simp]
theorem regionIndex_eq_one_iff (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) :
    regionIndex x y r z = 1 ↔ z ∈ exclRegion x y r := by
  rw [regionIndex_def, mem_exclRegion_iff]
  split_ifs <;> simp_all [lt_of_not_ge, not_le_of_gt]

@[simp]
theorem regionIndex_eq_two_iff (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) :
    regionIndex x y r z = 2 ↔ z ∈ exclRegion y x r := by
  rw [regionIndex_def, mem_exclRegion_iff]
  split_ifs <;> simp_all [lt_of_not_ge, not_le_of_gt]

@[simp]
theorem regionIndex_eq_three_iff (x y : UnitTorus2) (r : ℝ) (z : UnitTorus2) :
    regionIndex x y r z = 3 ↔ z ∈ outerRegion x y r := by
  rw [regionIndex_def, mem_outerRegion_iff]
  split_ifs <;> simp_all [lt_of_not_ge, not_le_of_gt]

theorem measurable_regionIndex (x y : UnitTorus2) (r : ℝ) :
    Measurable (regionIndex x y r) := by
  classical
  have hfun : regionIndex x y r = fun z ↦
      if z ∈ Metric.closedBall x r then
        if z ∈ Metric.closedBall y r then (0 : Fin 4) else 1
      else
        if z ∈ Metric.closedBall y r then 2 else 3 := by
    ext z; simp [regionIndex_def, Metric.mem_closedBall]
  rw [hfun]
  exact Measurable.ite Metric.isClosed_closedBall.measurableSet
    (Measurable.ite Metric.isClosed_closedBall.measurableSet measurable_const measurable_const)
    (Measurable.ite Metric.isClosed_closedBall.measurableSet measurable_const measurable_const)

/-- The 4-cell probability simplex `(p, q, q, 1 - p - 2q)` for nonnegative `p, q` with
`p + 2q ≤ 1`. -/
noncomputable def fourCellSimplex (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    ![⟨p, hp⟩, ⟨q, hq⟩, ⟨q, hq⟩, ⟨1 - p - 2 * q, by linarith⟩]
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four, Matrix.cons_val]
    apply NNReal.eq
    change p + q + q + (1 - p - 2 * q) = 1
    ring

@[simp]
theorem fourCellSimplex_weights_zero (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    ((fourCellSimplex p q hp hq hpq).weights 0 : ℝ) = p := by rfl

@[simp]
theorem fourCellSimplex_weights_one (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    ((fourCellSimplex p q hp hq hpq).weights 1 : ℝ) = q := by rfl

@[simp]
theorem fourCellSimplex_weights_two (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    ((fourCellSimplex p q hp hq hpq).weights 2 : ℝ) = q := by rfl

@[simp]
theorem fourCellSimplex_weights_three (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    ((fourCellSimplex p q hp hq hpq).weights 3 : ℝ) = 1 - p - 2 * q := by rfl

/-- The 4-cell probability simplex of the four disk regions around `x, y : UnitTorus2` of
radius `r`: `(μ(R_{u ∩ v}), μ(R_{u \ v}), μ(R_{v \ u}), μ(R_{\overline{u ∪ v}}))`. -/
noncomputable def regionSimplex (x y : UnitTorus2) (r : ℝ) : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    ![⟨commonRegionProb x y r, commonRegionProb_nonneg x y r⟩,
      ⟨exclRegionProb x y r, exclRegionProb_nonneg x y r⟩,
      ⟨exclRegionProb y x r, exclRegionProb_nonneg y x r⟩,
      ⟨outerRegionProb x y r, outerRegionProb_nonneg x y r⟩]
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four, Matrix.cons_val]
    apply NNReal.eq
    exact regionProbs_sum_eq_one x y r

@[simp]
theorem regionSimplex_weights_zero (x y : UnitTorus2) (r : ℝ) :
    ((regionSimplex x y r).weights 0 : ℝ) = commonRegionProb x y r := by rfl

@[simp]
theorem regionSimplex_weights_one (x y : UnitTorus2) (r : ℝ) :
    ((regionSimplex x y r).weights 1 : ℝ) = exclRegionProb x y r := by rfl

@[simp]
theorem regionSimplex_weights_two (x y : UnitTorus2) (r : ℝ) :
    ((regionSimplex x y r).weights 2 : ℝ) = exclRegionProb y x r := by rfl

@[simp]
theorem regionSimplex_weights_three (x y : UnitTorus2) (r : ℝ) :
    ((regionSimplex x y r).weights 3 : ℝ) = outerRegionProb x y r := by rfl

theorem commonRegionProb_add_two_exclRegionProb_le_one (x y : UnitTorus2) (r : ℝ) :
    commonRegionProb x y r + 2 * exclRegionProb x y r ≤ 1 := by
  linarith [regionProbs_sum_eq_one x y r, exclRegionProb_comm x y r, outerRegionProb_nonneg x y r]

theorem regionSimplex_eq_fourCellSimplex (x y : UnitTorus2) (r : ℝ) :
    regionSimplex x y r =
      fourCellSimplex (commonRegionProb x y r) (exclRegionProb x y r)
        (commonRegionProb_nonneg x y r) (exclRegionProb_nonneg x y r)
        (commonRegionProb_add_two_exclRegionProb_le_one x y r) := by
  ext i
  have hsum := regionProbs_sum_eq_one x y r
  have hsymm := exclRegionProb_comm x y r
  fin_cases i
  · exact (regionSimplex_weights_zero x y r).trans (fourCellSimplex_weights_zero _ _ _ _ _).symm
  · exact (regionSimplex_weights_one x y r).trans (fourCellSimplex_weights_one _ _ _ _ _).symm
  · change ((regionSimplex x y r).weights 2 : ℝ) = ((fourCellSimplex _ _ _ _ _).weights 2 : ℝ)
    rw [regionSimplex_weights_two, fourCellSimplex_weights_two, hsymm]
  · change ((regionSimplex x y r).weights 3 : ℝ) = ((fourCellSimplex _ _ _ _ _).weights 3 : ℝ)
    rw [regionSimplex_weights_three, fourCellSimplex_weights_three]; linarith

/-- A single uniformly distributed point on `UnitTorus2` lands in the four disk regions according
to `categoricalMeasure (regionSimplex x y r)`. -/
theorem hasLaw_regionIndex_unitTorus2 (x y : UnitTorus2) (r : ℝ) :
    HasLaw (regionIndex x y r)
      (TauCeti.Probability.categoricalMeasure (regionSimplex x y r)) unitTorus2Measure := by
  refine ⟨(measurable_regionIndex x y r).aemeasurable,
    Measure.ext_of_measureReal_singleton fun i ↦ ?_⟩
  rw [map_measureReal_apply (measurable_regionIndex x y r) MeasurableSet.of_discrete,
    TauCeti.Probability.categoricalMeasure_real_singleton]
  fin_cases i <;> dsimp
  · rw [show regionIndex x y r ⁻¹' {0} = commonRegion x y r by ext z; simp,
      ← commonRegionProb_def]
    exact (regionSimplex_weights_zero x y r).symm
  · rw [show regionIndex x y r ⁻¹' {1} = exclRegion x y r by ext z; simp, ← exclRegionProb_def]
    exact (regionSimplex_weights_one x y r).symm
  · rw [show regionIndex x y r ⁻¹' {2} = exclRegion y x r by ext z; simp, ← exclRegionProb_def]
    exact (regionSimplex_weights_two x y r).symm
  · rw [show regionIndex x y r ⁻¹' {3} = outerRegion x y r by ext z; simp, ← outerRegionProb_def]
    exact (regionSimplex_weights_three x y r).symm

/-- The 4-coordinate count vector of vertices in `ι` landing in each of the four disk regions
determined by `x, y : UnitTorus2` and radius `r`. -/
noncomputable def regionCounts {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) (k : Fin 4) : ℕ :=
  (Finset.univ.filter fun w : ι ↦ regionIndex x y r (Ψ w) = k).card

theorem regionCounts_def {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ) :
    regionCounts (ι := ι) x y r =
      fun Ψ k ↦ (Finset.univ.filter fun w : ι ↦ regionIndex x y r (Ψ w) = k).card := by rfl

@[simp]
theorem regionCounts_apply {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) (k : Fin 4) :
    regionCounts x y r Ψ k =
      (Finset.univ.filter fun w : ι ↦ regionIndex x y r (Ψ w) = k).card := by rfl

theorem regionCounts_zero_eq_card {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) [DecidablePred fun w : ι ↦ Ψ w ∈ commonRegion x y r] :
    regionCounts x y r Ψ 0 = (Finset.univ.filter fun w : ι ↦ Ψ w ∈ commonRegion x y r).card := by
  rw [regionCounts_apply]; congr 1; ext w; simp

theorem regionCounts_one_eq_card {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) [DecidablePred fun w : ι ↦ Ψ w ∈ exclRegion x y r] :
    regionCounts x y r Ψ 1 = (Finset.univ.filter fun w : ι ↦ Ψ w ∈ exclRegion x y r).card := by
  rw [regionCounts_apply]; congr 1; ext w; simp

theorem regionCounts_two_eq_card {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) [DecidablePred fun w : ι ↦ Ψ w ∈ exclRegion y x r] :
    regionCounts x y r Ψ 2 = (Finset.univ.filter fun w : ι ↦ Ψ w ∈ exclRegion y x r).card := by
  rw [regionCounts_apply]; congr 1; ext w; simp

theorem regionCounts_three_eq_card {ι : Type*} [Fintype ι] (x y : UnitTorus2) (r : ℝ)
    (Ψ : ι → UnitTorus2) [DecidablePred fun w : ι ↦ Ψ w ∈ outerRegion x y r] :
    regionCounts x y r Ψ 3 = (Finset.univ.filter fun w : ι ↦ Ψ w ∈ outerRegion x y r).card := by
  rw [regionCounts_apply]; congr 1; ext w; simp

/-- For i.i.d. uniform vertex positions `Ψ : ι → UnitTorus2`, the 4-region count vector has
multinomial law `multinomialMeasure (Fintype.card ι) (regionSimplex x y r)`. -/
theorem hasLaw_regionCounts_uniformSample {ι : Type*} [Fintype ι]
    (x y : UnitTorus2) (r : ℝ) :
    HasLaw (regionCounts (ι := ι) x y r)
      (TauCeti.Probability.multinomialMeasure (Fintype.card ι) (regionSimplex x y r))
      (ProbabilityTheory.uniformSampleMeasure ι unitTorus2Measure) := by
  have hind := (ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure (ι := ι)
    unitTorus2Measure).comp (fun _ ↦ regionIndex x y r) (fun _ ↦ measurable_regionIndex x y r)
  have hlaw : ∀ w : ι, HasLaw (fun Ψ : ι → UnitTorus2 ↦ regionIndex x y r (Ψ w))
      (TauCeti.Probability.categoricalMeasure (regionSimplex x y r))
      (ProbabilityTheory.uniformSampleMeasure ι unitTorus2Measure) := fun w ↦
    (hasLaw_regionIndex_unitTorus2 x y r).comp
      (ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure
        (ι := ι) unitTorus2Measure w).hasLaw
  simpa [regionCounts_def, Finset.card_univ] using
    hind.hasLaw_card_filter_multinomialMeasure hlaw Finset.univ

/-- The number of vertices in `Fin n` other than two distinct vertices `u ≠ v` is `n - 2`. -/
theorem card_otherVertices {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} = n - 2 := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v) =
      (Finset.univ : Finset (Fin n)) \ ({u, v} : Finset (Fin n)) by ext w; simp [not_or],
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair huv]

/-- Given two distinct vertices `u ≠ v` in `Fin n` at fixed positions `x, y : UnitTorus2`, the
region counts of the remaining `n - 2` i.i.d. uniform vertices follow
`multinomialMeasure (n - 2) (regionSimplex x y r)`. -/
theorem hasLaw_regionCounts_otherVertices {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (x y : UnitTorus2) (r : ℝ) :
    HasLaw (regionCounts (ι := {w : Fin n // w ≠ u ∧ w ≠ v}) x y r)
      (TauCeti.Probability.multinomialMeasure (n - 2) (regionSimplex x y r))
      (ProbabilityTheory.uniformSampleMeasure
        {w : Fin n // w ≠ u ∧ w ≠ v} unitTorus2Measure) := by
  rw [← card_otherVertices huv]
  exact hasLaw_regionCounts_uniformSample x y r

private lemma card_filter_eq_card_subtype_filter {n : ℕ} (u v : Fin n)
    (P : Fin n → Prop) [DecidablePred P] (hPu : ¬ P u) (hPv : ¬ P v) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ P w.1).card := by
  symm
  refine Finset.card_bij (fun w _ ↦ w.1) (fun _ hw ↦ by simpa using hw)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact ⟨⟨w, fun h ↦ hPu (h ▸ hw), fun h ↦ hPv (h ▸ hw)⟩, by simp [hw], rfl⟩

/-- Deterministic identity for the common neighborhood size in `geometricGraph Ψ r`:
when `Ψ u = x` and `Ψ v = y`, `N_{u ∩ v}` equals the number of vertices `w ∉ {u, v}` with
`Ψ w ∈ commonRegion x y r`. -/
theorem commonNeighborCard_geometricGraph_eq {n : ℕ} (Ψ : Fin n → UnitTorus2)
    {u v : Fin n} {r : ℝ} {x y : UnitTorus2} (hx : Ψ u = x) (hy : Ψ v = y) :
    commonNeighborCard (SimpleGraph.geometricGraph Ψ r) u v =
      regionCounts x y r (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ Ψ w.1) 0 := by
  classical
  rw [commonNeighborCard_def, regionCounts_zero_eq_card]
  have hfin : commonNeighborFinset (SimpleGraph.geometricGraph Ψ r) u v =
      Finset.univ.filter fun w : Fin n ↦
        (SimpleGraph.geometricGraph Ψ r).Adj u w ∧ (SimpleGraph.geometricGraph Ψ r).Adj v w := by
    ext w; simp
  rw [hfin, card_filter_eq_card_subtype_filter u v _ (by simp) (by simp)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.geometricGraph_adj,
    mem_commonRegion_iff, hx, hy, dist_comm, w.2.1.symm, w.2.2.symm, ne_eq, not_false_eq_true,
    true_and]

/-- Deterministic identity for the exclusive neighborhood size in `geometricGraph Ψ r`:
when `u` and `v` are adjacent with `Ψ u = x` and `Ψ v = y`, `N_{u \ v}` equals `1` plus the
number of vertices `w ∉ {u, v}` with `Ψ w ∈ exclRegion x y r`. -/
theorem exclNeighborCard_geometricGraph_eq {n : ℕ} (Ψ : Fin n → UnitTorus2)
    {u v : Fin n} {r : ℝ} {x y : UnitTorus2} (hx : Ψ u = x) (hy : Ψ v = y)
    (hadj : (SimpleGraph.geometricGraph Ψ r).Adj u v) :
    exclNeighborCard (SimpleGraph.geometricGraph Ψ r) u v =
      regionCounts x y r (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ Ψ w.1) 1 + 1 := by
  classical
  rw [exclNeighborCard_def, regionCounts_one_eq_card,
    ← Finset.card_erase_add_one (mem_exclNeighborFinset_of_adj hadj)]
  congr 1
  have hfin : (exclNeighborFinset (SimpleGraph.geometricGraph Ψ r) u v).erase v =
      Finset.univ.filter fun w : Fin n ↦
        w ≠ v ∧ (SimpleGraph.geometricGraph Ψ r).Adj u w ∧
          ¬ (SimpleGraph.geometricGraph Ψ r).Adj v w := by
    ext w; simp [and_assoc]
  rw [hfin, card_filter_eq_card_subtype_filter u v _ (by simp) (by simp)]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.geometricGraph_adj,
    mem_exclRegion_iff, hx, hy, dist_comm, w.2.1.symm, w.2.2, w.2.2.symm, ne_eq,
    not_false_eq_true, true_and, not_le]

/-- Deterministic identity for the symmetric exclusive neighborhood size `N_{v \ u}` in
`geometricGraph Ψ r`. -/
theorem exclNeighborCard_geometricGraph_symm_eq {n : ℕ} (Ψ : Fin n → UnitTorus2)
    {u v : Fin n} {r : ℝ} {x y : UnitTorus2} (hx : Ψ u = x) (hy : Ψ v = y)
    (hadj : (SimpleGraph.geometricGraph Ψ r).Adj u v) :
    exclNeighborCard (SimpleGraph.geometricGraph Ψ r) v u =
      regionCounts x y r (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ Ψ w.1) 2 + 1 := by
  classical
  rw [exclNeighborCard_geometricGraph_eq Ψ hy hx hadj.symm,
    regionCounts_one_eq_card, regionCounts_two_eq_card]
  congr 1
  refine Finset.card_bij (fun w _ ↦ (⟨w.1, w.2.2, w.2.1⟩ : {w : Fin n // w ≠ u ∧ w ≠ v}))
    (fun _ hw ↦ by simpa using hw) ?_
    (fun w hw ↦ ⟨⟨w.1, w.2.2, w.2.1⟩, by simpa using hw, Subtype.ext rfl⟩)
  intro w₁ _ w₂ _ h
  exact Subtype.ext (congrArg (fun z : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ z.1) h)

/-- Deterministic identity for the outside vertex count `N_{\overline{u ∪ v}}` in
`geometricGraph Ψ r` when `u` and `v` are adjacent. -/
theorem neitherNeighborCard_geometricGraph_eq {n : ℕ} (Ψ : Fin n → UnitTorus2)
    {u v : Fin n} {r : ℝ} {x y : UnitTorus2} (hx : Ψ u = x) (hy : Ψ v = y)
    (hadj : (SimpleGraph.geometricGraph Ψ r).Adj u v) :
    neitherNeighborCard (SimpleGraph.geometricGraph Ψ r) u v =
      regionCounts x y r (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ Ψ w.1) 3 := by
  classical
  rw [neitherNeighborCard_def, regionCounts_three_eq_card]
  have hfin : neitherNeighborFinset (SimpleGraph.geometricGraph Ψ r) u v =
      Finset.univ.filter fun w : Fin n ↦
        ¬ (SimpleGraph.geometricGraph Ψ r).Adj u w ∧
          ¬ (SimpleGraph.geometricGraph Ψ r).Adj v w := by
    ext w; simp
  have hnu : ¬ (¬ (SimpleGraph.geometricGraph Ψ r).Adj u u ∧
      ¬ (SimpleGraph.geometricGraph Ψ r).Adj v u) := fun h ↦ h.2 hadj.symm
  have hnv : ¬ (¬ (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
      ¬ (SimpleGraph.geometricGraph Ψ r).Adj v v) := fun h ↦ h.1 hadj
  rw [hfin, card_filter_eq_card_subtype_filter u v _ hnu hnv]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.geometricGraph_adj,
    mem_outerRegion_iff, hx, hy, dist_comm, w.2.1.symm, w.2.2.symm, ne_eq, not_false_eq_true,
    true_and, not_le]

/-! ### 2. Multinomial–Binomial Coupling (`lem:multi_vs_binom`) and Universal Counterexample -/

/-- Exact single-trial total variation excess `4pq + 2q² - 3pq²` between
`Multi(1, (p, q, q, 1 - p - 2q))` (projected to its first 3 coordinates) and independent
`(Bin(1, p), Bin(1, q), Bin(1, q))`. -/
def couplingExcess (p q : ℝ) : ℝ :=
  4 * p * q + 2 * q ^ 2 - 3 * p * q ^ 2

theorem couplingExcess_def (p q : ℝ) :
    couplingExcess p q = 4 * p * q + 2 * q ^ 2 - 3 * p * q ^ 2 := by rfl

theorem couplingExcess_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    0 ≤ couplingExcess p q := by
  rw [couplingExcess_def]
  have h1 : 0 ≤ p * q * (4 - 3 * q) := mul_nonneg (mul_nonneg hp hq) (by linarith)
  nlinarith

theorem couplingExcess_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) :
    couplingExcess p q ≤ 1 := by
  rw [couplingExcess_def]
  have h1 : 0 ≤ p * (1 - q) ^ 2 := mul_nonneg hp (sq_nonneg _)
  have h2 : 0 ≤ 2 * (1 - p) * q * (1 - q) :=
    mul_nonneg (mul_nonneg (by linarith) hq) (by linarith)
  nlinarith

theorem couplingExcess_le_six_max_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    couplingExcess p q ≤ 6 * max p q ^ 2 := by
  rw [couplingExcess_def]
  have hpm : p ≤ max p q := le_max_left p q
  have hqm : q ≤ max p q := le_max_right p q
  have hpq_le : p * q ≤ max p q ^ 2 := by
    rw [sq]; exact mul_le_mul hpm hqm hq (le_trans hp hpm)
  nlinarith [mul_nonneg hp (sq_nonneg q)]

/-- Sharp universal upper bound on any 1-trial coupling between
`X ~ Multi(1, (p, q, q, 1 - p - 2q))` and independent `Y₁ ~ Bin(1, p)`, `Y₂, Y₃ ~ Bin(1, q)`:
`P((X₀, X₁, X₂) = (Y₁, Y₂, Y₃)) ≤ 1 - (4pq + 2q² - 3pq²)`. -/
theorem multi_vs_binom_one_agreement_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1)
    {X : Ω → Fin 4 → ℕ} {Y₁ Y₂ Y₃ : Ω → ℕ}
    (hX : HasLaw X (TauCeti.Probability.multinomialMeasure 1
      (fourCellSimplex p q hp hq hpq)) P)
    (hind : iIndepFun ![Y₁, Y₂, Y₃] P)
    (hY₁ : HasLaw Y₁ (ProbabilityTheory.binomial 1 ⟨p, hp, by linarith⟩) P)
    (hY₂ : HasLaw Y₂ (ProbabilityTheory.binomial 1 ⟨q, hq, by linarith⟩) P)
    (hY₃ : HasLaw Y₃ (ProbabilityTheory.binomial 1 ⟨q, hq, by linarith⟩) P) :
    P.real {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} ≤
      1 - couplingExcess p q := by
  set pI : unitInterval := ⟨p, hp, by linarith⟩
  set qI : unitInterval := ⟨q, hq, by linarith⟩
  set w := fourCellSimplex p q hp hq hpq
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 w) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 w
  have : ∀ i : Fin 3, SigmaFinite (![Bin(1, pI), Bin(1, qI), Bin(1, qI)] i) :=
    fun i ↦ by fin_cases i <;> dsimp <;> infer_instance
  have hYpi : HasLaw (fun ω (i : Fin 3) ↦ ![Y₁, Y₂, Y₃] i ω)
      (Measure.pi ![Bin(1, pI), Bin(1, qI), Bin(1, qI)]) P :=
    hind.hasLaw_pi fun i ↦ by fin_cases i <;> assumption
  have hY_triple : ∀ a b c : ℕ, P.real {ω | Y₁ ω = a ∧ Y₂ ω = b ∧ Y₃ ω = c} =
      Bin(1, pI).real {a} * Bin(1, qI).real {b} * Bin(1, qI).real {c} := fun a b c ↦ by
    have hset : {ω | Y₁ ω = a ∧ Y₂ ω = b ∧ Y₃ ω = c} =
        (fun ω (i : Fin 3) ↦ ![Y₁, Y₂, Y₃] i ω) ⁻¹' {![a, b, c]} := by
      ext ω; simp [funext_iff, Fin.forall_fin_succ]
    rw [hset, ← map_measureReal_apply_of_aemeasurable hYpi.aemeasurable MeasurableSet.of_discrete,
      hYpi.map_eq, show ({![a, b, c]} : Set (Fin 3 → ℕ)) =
        Set.univ.pi fun i : Fin 3 ↦ {![a, b, c] i} by ext f; simp [funext_iff],
      measureReal_def, Measure.pi_pi, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ENNReal.toReal_mul, measureReal_def]
  have hX_zero : P.real {ω | X ω = ![0, 0, 0, 1]} = 1 - p - 2 * q := by
    rw [hX.measureReal_eq (p := fun k : Fin 4 → ℕ ↦ k = ![0, 0, 0, 1]) MeasurableSet.of_discrete]
    have hsum : ∑ i : Fin 4, (![0, 0, 0, 1] : Fin 4 → ℕ) i = 1 := by decide
    change (TauCeti.Probability.multinomialMeasure 1 w).real {![0, 0, 0, 1]} = 1 - p - 2 * q
    rw [TauCeti.Probability.multinomialMeasure_real_singleton,
      ite_eq_left_iff.mpr (fun h ↦ (h hsum).elim), Fin.prod_univ_four, Fin.prod_univ_four]
    simp [w]
  have hX_bad : P.real {ω | ∑ i : Fin 4, X ω i ≠ 1} = 0 := by
    rw [hX.measureReal_eq (p := fun k : Fin 4 → ℕ ↦ ∑ i : Fin 4, k i ≠ 1)
      MeasurableSet.of_discrete]
    change (TauCeti.Probability.multinomialMeasure 1 w).real
      ({k : Fin 4 → ℕ | ∑ i : Fin 4, k i = 1})ᶜ = 0
    rw [measureReal_compl MeasurableSet.of_discrete]
    have h1 : (TauCeti.Probability.multinomialMeasure 1 w).real {k : Fin 4 → ℕ | ∑ i, k i = 1} =
        1 := by rw [measureReal_def, TauCeti.Probability.multinomialMeasure_sum_eq]; simp
    rw [h1]; simp
  set A0 := {ω | X ω = ![0, 0, 0, 1]}
  set A1 := {ω | Y₁ ω = 1 ∧ Y₂ ω = 0 ∧ Y₃ ω = 0}
  set A2 := {ω | Y₁ ω = 0 ∧ Y₂ ω = 1 ∧ Y₃ ω = 0}
  set A3 := {ω | Y₁ ω = 0 ∧ Y₂ ω = 0 ∧ Y₃ ω = 1}
  set Ab := {ω | ∑ i : Fin 4, X ω i ≠ 1}
  have hsub : {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} ⊆ A0 ∪ A1 ∪ A2 ∪ A3 ∪ Ab := by
    intro ω hω
    by_cases hsum : ∑ i : Fin 4, X ω i = 1
    · rw [Fin.sum_univ_four] at hsum; simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hω
      rcases hω with ⟨h0, h1, h2⟩
      have hcases : (X ω 0 = 0 ∧ X ω 1 = 0 ∧ X ω 2 = 0 ∧ X ω 3 = 1) ∨
          (X ω 0 = 1 ∧ X ω 1 = 0 ∧ X ω 2 = 0) ∨ (X ω 0 = 0 ∧ X ω 1 = 1 ∧ X ω 2 = 0) ∨
          (X ω 0 = 0 ∧ X ω 1 = 0 ∧ X ω 2 = 1) := by omega
      rcases hcases with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
      · left; left; left; left; ext i; fin_cases i <;> simp [a0, a1, a2, a3]
      · left; left; left; right; exact ⟨h0 ▸ a0, h1 ▸ a1, h2 ▸ a2⟩
      · left; left; right; exact ⟨h0 ▸ a0, h1 ▸ a1, h2 ▸ a2⟩
      · left; right; exact ⟨h0 ▸ a0, h1 ▸ a1, h2 ▸ a2⟩
    · right; exact hsum
  have hbound : P.real {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} ≤
      P.real A0 + P.real A1 + P.real A2 + P.real A3 + P.real Ab := by
    linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) A0 A1,
      measureReal_union_le (μ := P) (A0 ∪ A1) A2, measureReal_union_le (μ := P) (A0 ∪ A1 ∪ A2) A3,
      measureReal_union_le (μ := P) (A0 ∪ A1 ∪ A2 ∪ A3) Ab]
  rw [hX_zero, hX_bad, hY_triple, hY_triple, hY_triple] at hbound
  simp only [ProbabilityTheory.binomial_real_singleton, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, pow_one, pow_zero, Nat.sub_self, Nat.sub_zero, one_mul, mul_one,
    pI, qI] at hbound
  rw [couplingExcess_def]; linarith

/-- Universal counterexample to the constant `3` in Lemma `lem:multi_vs_binom`: at `n = 1` and
`p = q = 1/10`, no probability space `(Ω, P)` and no random variables `(X, Y₁, Y₂, Y₃)` with
`X ~ Multi(1, (1/10, 1/10, 1/10, 7/10))` and independent `Y₁, Y₂, Y₃ ~ Bin(1, 1/10)` can satisfy
`P((X₀, X₁, X₂) = (Y₁, Y₂, Y₃)) ≥ 1 - 3 · 1 · max(1/10, 1/10)² = 970/1000`, because every such
coupling satisfies `P((X₀, X₁, X₂) = (Y₁, Y₂, Y₃)) ≤ 943/1000`. -/
theorem not_exists_multi_vs_binom_three.{u} :
    ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 4 → ℕ) (Y₁ Y₂ Y₃ : Ω → ℕ),
      HasLaw X (TauCeti.Probability.multinomialMeasure 1
        (fourCellSimplex (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num))) P ∧
      iIndepFun ![Y₁, Y₂, Y₃] P ∧
      HasLaw Y₁ (ProbabilityTheory.binomial 1 ⟨1 / 10, by norm_num, by norm_num⟩) P ∧
      HasLaw Y₂ (ProbabilityTheory.binomial 1 ⟨1 / 10, by norm_num, by norm_num⟩) P ∧
      HasLaw Y₃ (ProbabilityTheory.binomial 1 ⟨1 / 10, by norm_num, by norm_num⟩) P ∧
      1 - 3 * (1 : ℝ) * max (1 / 10 : ℝ) (1 / 10) ^ 2 ≤
        P.real {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} := by
  rintro ⟨Ω, _, P, _, X, Y₁, Y₂, Y₃, hX, hind, hY₁, hY₂, hY₃, hge⟩
  have hle := multi_vs_binom_one_agreement_le (by norm_num) (by norm_num) (by norm_num)
    hX hind hY₁ hY₂ hY₃
  rw [couplingExcess_def] at hle
  norm_num at hge hle
  linarith

/-! #### Explicit Maximal 1-Trial and `n`-Trial Coupling Construction -/

private def bern3Prob (p q : ℝ) (b : Bool × Bool × Bool) : ℝ :=
  (if b.1 then p else 1 - p) * (if b.2.1 then q else 1 - q) * (if b.2.2 then q else 1 - q)

private def multiCellProb (p q : ℝ) (i : Fin 4) : ℝ :=
  ![p, q, q, 1 - p - 2 * q] i

private def diagWeight (p q : ℝ) (i : Fin 4) (b : Bool × Bool × Bool) : ℝ :=
  if i = 0 ∧ b = (true, false, false) then p * (1 - q) ^ 2
  else if i = 1 ∧ b = (false, true, false) then (1 - p) * q * (1 - q)
  else if i = 2 ∧ b = (false, false, true) then (1 - p) * q * (1 - q)
  else if i = 3 ∧ b = (false, false, false) then 1 - p - 2 * q
  else 0

private def resX (p q : ℝ) (i : Fin 4) : ℝ :=
  ![p * q * (2 - q), q * (p + q - p * q), q * (p + q - p * q), 0] i

private def resY (p q : ℝ) (b : Bool × Bool × Bool) : ℝ :=
  match b with
  | (true, false, false) => 0
  | (false, true, false) => 0
  | (false, false, true) => 0
  | (false, false, false) => 2 * p * q + q ^ 2 * (1 - p)
  | _ => bern3Prob p q b

private noncomputable def singleTrialWeight (p q : ℝ) (a : Fin 4 × (Bool × Bool × Bool)) : ℝ :=
  diagWeight p q a.1 a.2 +
    if couplingExcess p q = 0 then 0
    else resX p q a.1 * resY p q a.2 / couplingExcess p q

private lemma resX_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) (i : Fin 4) :
    0 ≤ resX p q i := by
  have h2q : 0 ≤ 2 - q := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hmid : 0 ≤ p + q - p * q := by nlinarith [mul_nonneg hp h1q]
  fin_cases i
  · change 0 ≤ p * q * (2 - q); positivity
  · change 0 ≤ q * (p + q - p * q); exact mul_nonneg hq hmid
  · change 0 ≤ q * (p + q - p * q); exact mul_nonneg hq hmid
  · change (0 : ℝ) ≤ 0; exact le_rfl

private lemma resY_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1)
    (b : Bool × Bool × Bool) : 0 ≤ resY p q b := by
  have hp1 : 0 ≤ 1 - p := by linarith
  have hq1 : 0 ≤ 1 - q := by linarith
  rcases b with ⟨b₁, b₂, b₃⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [resY, bern3Prob] <;> positivity

private lemma diagWeight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1)
    (i : Fin 4) (b : Bool × Bool × Bool) : 0 ≤ diagWeight p q i b := by
  have hp1 : 0 ≤ 1 - p := by linarith
  have hq1 : 0 ≤ 1 - q := by linarith
  have hrem : 0 ≤ 1 - p - 2 * q := by linarith
  rw [diagWeight]; split_ifs <;> positivity

private lemma sum_resX (p q : ℝ) : ∑ i : Fin 4, resX p q i = couplingExcess p q := by
  rw [Fin.sum_univ_four, couplingExcess_def]
  simp only [resX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma sum_resY (p q : ℝ) : ∑ b : Bool × Bool × Bool, resY p q b = couplingExcess p q := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [resY, bern3Prob, couplingExcess_def]; norm_num; ring

private lemma sum_diagWeight_snd (p q : ℝ) (i : Fin 4) :
    (∑ b : Bool × Bool × Bool, diagWeight p q i b) + resX p q i = multiCellProb p q i := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases i <;> simp only [diagWeight, resX, multiCellProb] <;> norm_num <;> ring

private lemma sum_diagWeight_fst (p q : ℝ) (b : Bool × Bool × Bool) :
    (∑ i : Fin 4, diagWeight p q i b) + resY p q b = bern3Prob p q b := by
  rw [Fin.sum_univ_four]
  rcases b with ⟨b₁, b₂, b₃⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [diagWeight, resY, bern3Prob] <;> norm_num <;> ring

private lemma singleTrialWeight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1)
    (a : Fin 4 × (Bool × Bool × Bool)) : 0 ≤ singleTrialWeight p q a := by
  rw [singleTrialWeight]
  refine add_nonneg (diagWeight_nonneg hp hq hpq a.1 a.2) ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (resX_nonneg hp hq hpq a.1) (resY_nonneg hp hq hpq a.2))
      (couplingExcess_nonneg hp hq hpq)

private lemma sum_singleTrialWeight_snd {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) (i : Fin 4) :
    ∑ b : Bool × Bool × Bool, singleTrialWeight p q (i, b) = multiCellProb p q i := by
  simp only [singleTrialWeight, Finset.sum_add_distrib]
  by_cases hδ : couplingExcess p q = 0
  · have hzero : resX p q i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ resX_nonneg hp hq hpq j).mp
        ((sum_resX p q).trans hδ) i (Finset.mem_univ i)
    simp only [hδ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    linarith [sum_diagWeight_snd p q i]
  · simp only [hδ, ↓reduceIte]
    have hfact : ∑ b : Bool × Bool × Bool, resX p q i * resY p q b / couplingExcess p q =
        resX p q i * (∑ b : Bool × Bool × Bool, resY p q b) / couplingExcess p q := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hfact, sum_resY, mul_div_cancel_right₀ _ hδ]
    exact sum_diagWeight_snd p q i

private lemma sum_singleTrialWeight_fst {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) (b : Bool × Bool × Bool) :
    ∑ i : Fin 4, singleTrialWeight p q (i, b) = bern3Prob p q b := by
  simp only [singleTrialWeight, Finset.sum_add_distrib]
  by_cases hδ : couplingExcess p q = 0
  · have hzero : resY p q b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ resY_nonneg hp hq hpq c).mp
        ((sum_resY p q).trans hδ) b (Finset.mem_univ b)
    simp only [hδ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    linarith [sum_diagWeight_fst p q b]
  · simp only [hδ, ↓reduceIte]
    have hfact : ∑ i : Fin 4, resX p q i * resY p q b / couplingExcess p q =
        (∑ i : Fin 4, resX p q i) * resY p q b / couplingExcess p q := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hfact, sum_resX, mul_div_cancel_left₀ _ hδ]
    exact sum_diagWeight_fst p q b

private lemma sum_singleTrialWeight_eq_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) :
    ∑ a : Fin 4 × (Bool × Bool × Bool), singleTrialWeight p q a = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_singleTrialWeight_snd hp hq hpq]
  rw [Fin.sum_univ_four]
  simp only [multiCellProb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private noncomputable def bernBoolMeasure (t : unitInterval) : Measure Bool :=
  ENNReal.ofReal (t : ℝ) • Measure.dirac true + ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac false

private lemma isProbabilityMeasure_bernBoolMeasure (t : unitInterval) :
    IsProbabilityMeasure (bernBoolMeasure t) := by
  constructor
  rw [bernBoolMeasure]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add t.2.1 (sub_nonneg.mpr t.2.2)]; simp

private lemma bernBoolMeasure_singleton (t : unitInterval) (b : Bool) :
    bernBoolMeasure t {b} = ENNReal.ofReal (if b then (t : ℝ) else 1 - (t : ℝ)) := by
  rw [bernBoolMeasure]; cases b <;> simp

private lemma bernBoolMeasure_real_true (t : unitInterval) :
    (bernBoolMeasure t).real {true} = (t : ℝ) := by
  rw [measureReal_def, bernBoolMeasure_singleton]; simp [ENNReal.toReal_ofReal t.2.1]

private noncomputable def singleTrialCouplingMeasure (p q : ℝ) :
    Measure (Fin 4 × (Bool × Bool × Bool)) :=
  ∑ a : Fin 4 × (Bool × Bool × Bool), ENNReal.ofReal (singleTrialWeight p q a) • Measure.dirac a

private lemma isProbabilityMeasure_singleTrialCouplingMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) : IsProbabilityMeasure (singleTrialCouplingMeasure p q) := by
  constructor
  rw [singleTrialCouplingMeasure, _root_.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ singleTrialWeight_nonneg hp hq hpq a,
    sum_singleTrialWeight_eq_one hp hq hpq, ENNReal.ofReal_one]

private lemma singleTrialCouplingMeasure_apply_set (p q : ℝ)
    (s : Set (Fin 4 × (Bool × Bool × Bool))) [DecidablePred (· ∈ s)] :
    singleTrialCouplingMeasure p q s =
      ∑ a : Fin 4 × (Bool × Bool × Bool),
        if a ∈ s then ENNReal.ofReal (singleTrialWeight p q a) else 0 := by
  rw [singleTrialCouplingMeasure, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma singleTrialCouplingMeasure_map_fst {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) :
    (singleTrialCouplingMeasure p q).map Prod.fst =
      TauCeti.Probability.categoricalMeasure (fourCellSimplex p q hp hq hpq) := by
  classical
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
    TauCeti.Probability.categoricalMeasure_singleton, singleTrialCouplingMeasure_apply_set,
    Fintype.sum_prod_type]
  have hinner : ∀ j : Fin 4,
      (∑ b : Bool × Bool × Bool, if (j, b) ∈ Prod.fst ⁻¹' ({i} : Set (Fin 4)) then
          ENNReal.ofReal (singleTrialWeight p q (j, b)) else 0) =
        if j = i then ENNReal.ofReal (multiCellProb p q i) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Set.mem_preimage, Set.mem_singleton_iff, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ singleTrialWeight_nonneg hp hq hpq (j, b),
        sum_singleTrialWeight_snd hp hq hpq j]
    · simp [hji]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  fin_cases i <;> dsimp [multiCellProb]
  · exact ENNReal.ofReal_eq_coe_nnreal hp
  · exact ENNReal.ofReal_eq_coe_nnreal hq
  · exact ENNReal.ofReal_eq_coe_nnreal hq
  · exact ENNReal.ofReal_eq_coe_nnreal (by linarith)

private lemma singleTrialCouplingMeasure_preimage_snd {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) (b : Bool × Bool × Bool) :
    singleTrialCouplingMeasure p q {a | a.2 = b} = ENNReal.ofReal (bern3Prob p q b) := by
  classical
  rw [singleTrialCouplingMeasure_apply_set, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin 4,
      (∑ c : Bool × Bool × Bool, if (i, c) ∈ {a : Fin 4 × (Bool × Bool × Bool) | a.2 = b} then
          ENNReal.ofReal (singleTrialWeight p q (i, c)) else 0) =
        ENNReal.ofReal (singleTrialWeight p q (i, b)) := fun i ↦
    Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb])
      (fun h ↦ (h (Finset.mem_univ b)).elim) |>.trans (by simp)
  simp_rw [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ singleTrialWeight_nonneg hp hq hpq (i, b),
    sum_singleTrialWeight_fst hp hq hpq b]

private def goodCouplingAtoms : Set (Fin 4 × (Bool × Bool × Bool)) :=
  {(0, (true, false, false)), (1, (false, true, false)),
   (2, (false, false, true)), (3, (false, false, false))}

private lemma singleTrialCouplingMeasure_goodCouplingAtoms {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) :
    ENNReal.ofReal (1 - couplingExcess p q) ≤
      singleTrialCouplingMeasure p q goodCouplingAtoms := by
  classical
  have hle_pt : ∀ a : Fin 4 × (Bool × Bool × Bool), ENNReal.ofReal (diagWeight p q a.1 a.2) ≤
      if a ∈ goodCouplingAtoms then ENNReal.ofReal (singleTrialWeight p q a) else 0 := by
    rintro ⟨i, b₁, b₂, b₃⟩
    have hdiag_le : diagWeight p q i (b₁, b₂, b₃) ≤ singleTrialWeight p q (i, (b₁, b₂, b₃)) := by
      rw [singleTrialWeight]; refine le_add_of_nonneg_right ?_; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (resX_nonneg hp hq hpq i)
            (resY_nonneg hp hq hpq (b₁, b₂, b₃))) (couplingExcess_nonneg hp hq hpq)
    by_cases hmem : (i, (b₁, b₂, b₃)) ∈ goodCouplingAtoms
    · simp only [hmem, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal hdiag_le
    · have hzero : diagWeight p q i (b₁, b₂, b₃) = 0 := by
        fin_cases i <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
          simp_all [goodCouplingAtoms, diagWeight]
      simp [hmem, hzero]
  rw [singleTrialCouplingMeasure_apply_set]
  have hsum : 1 - couplingExcess p q =
      ∑ a : Fin 4 × (Bool × Bool × Bool), diagWeight p q a.1 a.2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [diagWeight, couplingExcess_def]; norm_num; ring
  rw [hsum, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ diagWeight_nonneg hp hq hpq a.1 a.2]
  exact Finset.sum_le_sum fun a _ ↦ hle_pt a

private noncomputable def multiBinomCouplingMeasure (n : ℕ) (p q : ℝ) :
    Measure (Fin n → Fin 4 × (Bool × Bool × Bool)) :=
  Measure.pi fun _ : Fin n ↦ singleTrialCouplingMeasure p q

private def multiBinomCouplingX {n : ℕ}
    (ω : Fin n → Fin 4 × (Bool × Bool × Bool)) (k : Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (ω j).1 = k).card

private def multiBinomCouplingY₁ {n : ℕ} (ω : Fin n → Fin 4 × (Bool × Bool × Bool)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (ω j).2.1 = true).card

private def multiBinomCouplingY₂ {n : ℕ} (ω : Fin n → Fin 4 × (Bool × Bool × Bool)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (ω j).2.2.1 = true).card

private def multiBinomCouplingY₃ {n : ℕ} (ω : Fin n → Fin 4 × (Bool × Bool × Bool)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (ω j).2.2.2 = true).card

private lemma hasLaw_multiBinomCoupling (n : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) :
    let P := multiBinomCouplingMeasure n p q
    let pI : unitInterval := ⟨p, hp, by linarith⟩
    let qI : unitInterval := ⟨q, hq, by linarith⟩
    IsProbabilityMeasure P ∧
      HasLaw (multiBinomCouplingX (n := n))
        (TauCeti.Probability.multinomialMeasure n (fourCellSimplex p q hp hq hpq)) P ∧
      iIndepFun ![multiBinomCouplingY₁ (n := n), multiBinomCouplingY₂ (n := n),
        multiBinomCouplingY₃ (n := n)] P ∧
      HasLaw (multiBinomCouplingY₁ (n := n)) (ProbabilityTheory.binomial n pI) P ∧
      HasLaw (multiBinomCouplingY₂ (n := n)) (ProbabilityTheory.binomial n qI) P ∧
      HasLaw (multiBinomCouplingY₃ (n := n)) (ProbabilityTheory.binomial n qI) P ∧
      HasLaw (fun ω ↦ (multiBinomCouplingY₁ ω,
          (multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)))
        ((ProbabilityTheory.binomial n pI).prod
          ((ProbabilityTheory.binomial n qI).prod (ProbabilityTheory.binomial n qI))) P ∧
      1 - (n : ℝ) * couplingExcess p q ≤
        P.real {ω | (multiBinomCouplingX ω 0, multiBinomCouplingX ω 1,
          multiBinomCouplingX ω 2) =
          (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)} := by
  have : IsProbabilityMeasure (singleTrialCouplingMeasure p q) :=
    isProbabilityMeasure_singleTrialCouplingMeasure hp hq hpq
  set pI : unitInterval := ⟨p, hp, by linarith⟩
  set qI : unitInterval := ⟨q, hq, by linarith⟩
  have hPprob : IsProbabilityMeasure (multiBinomCouplingMeasure n p q) := by
    rw [multiBinomCouplingMeasure]; infer_instance
  have hXlaw : HasLaw (multiBinomCouplingX (n := n))
      (TauCeti.Probability.multinomialMeasure n (fourCellSimplex p q hp hq hpq))
      (multiBinomCouplingMeasure n p q) := by
    have hind : iIndepFun (fun (j : Fin n) (ω : Fin n → Fin 4 × (Bool × Bool × Bool)) ↦ (ω j).1)
        (multiBinomCouplingMeasure n p q) :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ singleTrialCouplingMeasure p q)
        (X := fun _ ↦ Prod.fst) (fun _ ↦ (measurable_of_finite _).aemeasurable)
    have h1 : HasLaw Prod.fst
        (TauCeti.Probability.categoricalMeasure (fourCellSimplex p q hp hq hpq))
        (singleTrialCouplingMeasure p q) :=
      ⟨(measurable_of_finite _).aemeasurable, singleTrialCouplingMeasure_map_fst hp hq hpq⟩
    have hcell : ∀ j : Fin n, HasLaw (fun ω : Fin n → Fin 4 × (Bool × Bool × Bool) ↦ (ω j).1)
        (TauCeti.Probability.categoricalMeasure (fourCellSimplex p q hp hq hpq))
        (multiBinomCouplingMeasure n p q) := fun j ↦
      h1.comp (measurePreserving_eval (fun _ : Fin n ↦ singleTrialCouplingMeasure p q) j).hasLaw
    have hraw := hind.hasLaw_card_filter_multinomialMeasure hcell Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hraw; exact hraw
  have : IsProbabilityMeasure (bernBoolMeasure pI) := isProbabilityMeasure_bernBoolMeasure pI
  have : IsProbabilityMeasure (bernBoolMeasure qI) := isProbabilityMeasure_bernBoolMeasure qI
  set μ₁ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernBoolMeasure pI
  set μ₂ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernBoolMeasure qI
  have : ∀ i : Fin 3, IsProbabilityMeasure (![μ₁, μ₂, μ₂] i) :=
    fun i ↦ by fin_cases i <;> dsimp [μ₁, μ₂] <;> infer_instance
  have : ∀ i : Fin 3, IsProbabilityMeasure (![Bin(n, pI), Bin(n, qI), Bin(n, qI)] i) :=
    fun i ↦ by fin_cases i <;> dsimp <;> infer_instance
  let φ : (Fin n → Fin 4 × (Bool × Bool × Bool)) → (Fin 3 → (Fin n → Bool)) :=
    fun ω ↦ ![fun j ↦ (ω j).2.1, fun j ↦ (ω j).2.2.1, fun j ↦ (ω j).2.2.2]
  have hφ : HasLaw φ (Measure.pi ![μ₁, μ₂, μ₂]) (multiBinomCouplingMeasure n p q) := by
    refine ⟨(measurable_of_finite _).aemeasurable, Measure.ext_of_singleton fun v ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
    have hpre : φ ⁻¹' {v} = Set.univ.pi fun j : Fin n ↦
        {a : Fin 4 × (Bool × Bool × Bool) | a.2 = (v 0 j, v 1 j, v 2 j)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi,
        Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_succ, φ, Matrix.cons_val_zero, Prod.ext_iff]
      exact ⟨fun h j ↦ ⟨h.1 j, h.2.1 j, h.2.2.1 j⟩,
        fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2.1, fun j ↦ (h j).2.2, fun i ↦ Fin.elim0 i⟩⟩
    rw [hpre, show ({v} : Set (Fin 3 → (Fin n → Bool))) = Set.univ.pi fun i : Fin 3 ↦ {v i} by
      ext f; simp [funext_iff], multiBinomCouplingMeasure, Measure.pi_pi, Measure.pi_pi,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hbox : ∀ (t : unitInterval) (u : Fin n → Bool),
        (Measure.pi fun _ : Fin n ↦ bernBoolMeasure t) {u} =
          ∏ j : Fin n, bernBoolMeasure t {u j} := fun t u ↦ by
      have : IsProbabilityMeasure (bernBoolMeasure t) := isProbabilityMeasure_bernBoolMeasure t
      rw [show ({u} : Set (Fin n → Bool)) = Set.univ.pi fun j : Fin n ↦ {u j} by
        ext g; simp [funext_iff], Measure.pi_pi]
    rw [hbox pI (v 0), hbox qI (v 1), hbox qI (v 2),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [singleTrialCouplingMeasure_preimage_snd hp hq hpq, bern3Prob,
      bernBoolMeasure_singleton, bernBoolMeasure_singleton, bernBoolMeasure_singleton]
    have hn1 : 0 ≤ (if v 0 j then (pI : ℝ) else 1 - (pI : ℝ)) := by
      cases v 0 j <;> simp [pI.2.1, sub_nonneg.mpr pI.2.2]
    have hn2 : 0 ≤ (if v 1 j then (qI : ℝ) else 1 - (qI : ℝ)) := by
      cases v 1 j <;> simp [qI.2.1, sub_nonneg.mpr qI.2.2]
    rw [ENNReal.ofReal_mul (mul_nonneg hn1 hn2), ENNReal.ofReal_mul hn1]
  let cnt : (Fin n → Bool) → ℕ := fun u ↦ (Finset.univ.filter fun j : Fin n ↦ u j = true).card
  have hcnt : ∀ (t : unitInterval), HasLaw cnt (ProbabilityTheory.binomial n t)
      (Measure.pi fun _ : Fin n ↦ bernBoolMeasure t) := fun t ↦ by
    have : IsProbabilityMeasure (bernBoolMeasure t) := isProbabilityMeasure_bernBoolMeasure t
    have ht : (⟨(bernBoolMeasure t).real {true}, measureReal_nonneg, measureReal_le_one⟩ :
        unitInterval) = t := Subtype.ext (bernBoolMeasure_real_true t)
    simpa [ProbabilityTheory.uniformSampleMeasure_def, Fintype.card_fin, ht, cnt] using
      ProbabilityTheory.hasLaw_card_filter_mem_uniformSample (ι := Fin n)
        (bernBoolMeasure t) (s := {true}) MeasurableSet.of_discrete
  have hYpi : HasLaw (fun ω (i : Fin 3) ↦
      ![multiBinomCouplingY₁ (n := n), multiBinomCouplingY₂ (n := n),
        multiBinomCouplingY₃ (n := n)] i ω)
      (Measure.pi ![Bin(n, pI), Bin(n, qI), Bin(n, qI)]) (multiBinomCouplingMeasure n p q) := by
    have hind_q := iIndepFun_pi (μ := ![μ₁, μ₂, μ₂]) (X := fun _ ↦ cnt)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
    have hpsi : HasLaw (fun (f : Fin 3 → (Fin n → Bool)) (i : Fin 3) ↦ cnt (f i))
        (Measure.pi ![Bin(n, pI), Bin(n, qI), Bin(n, qI)]) (Measure.pi ![μ₁, μ₂, μ₂]) :=
      hind_q.hasLaw_pi fun i ↦ by
        fin_cases i
        · exact (hcnt pI).comp (measurePreserving_eval ![μ₁, μ₂, μ₂] 0).hasLaw
        · exact (hcnt qI).comp (measurePreserving_eval ![μ₁, μ₂, μ₂] 1).hasLaw
        · exact (hcnt qI).comp (measurePreserving_eval ![μ₁, μ₂, μ₂] 2).hasLaw
    convert hpsi.comp hφ using 1; funext ω i; fin_cases i <;> rfl
  have hY₁law := (measurePreserving_eval ![Bin(n, pI), Bin(n, qI), Bin(n, qI)] 0).hasLaw.comp hYpi
  have hY₂law := (measurePreserving_eval ![Bin(n, pI), Bin(n, qI), Bin(n, qI)] 1).hasLaw.comp hYpi
  have hY₃law := (measurePreserving_eval ![Bin(n, pI), Bin(n, qI), Bin(n, qI)] 2).hasLaw.comp hYpi
  have hindY : iIndepFun ![multiBinomCouplingY₁ (n := n), multiBinomCouplingY₂ (n := n),
      multiBinomCouplingY₃ (n := n)] (multiBinomCouplingMeasure n p q) :=
    (iIndepFun_iff_hasLaw_pi_pi (μ := ![Bin(n, pI), Bin(n, qI), Bin(n, qI)]) fun i ↦ by
      fin_cases i <;> assumption).mpr hYpi
  have hYprod : HasLaw (fun ω ↦ (multiBinomCouplingY₁ ω,
      (multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)))
      (Bin(n, pI).prod (Bin(n, qI).prod Bin(n, qI))) (multiBinomCouplingMeasure n p q) := by
    have hfin := hindY.indepFun_finset {0} {1, 2} (by decide) fun _ ↦ measurable_of_finite _
    have h1_23 : IndepFun (multiBinomCouplingY₁ (n := n))
        (fun ω ↦ (multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω))
        (multiBinomCouplingMeasure n p q) :=
      hfin.comp (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 3))))
        ((measurable_pi_apply (⟨1, by simp⟩ : ({1, 2} : Finset (Fin 3)))).prodMk
          (measurable_pi_apply (⟨2, by simp⟩ : ({1, 2} : Finset (Fin 3)))))
    exact h1_23.hasLaw_prod hY₁law
      ((hindY.indepFun (show (1 : Fin 3) ≠ 2 by decide)).hasLaw_prod hY₂law hY₃law)
  have hagree : 1 - (n : ℝ) * couplingExcess p q ≤
      (multiBinomCouplingMeasure n p q).real {ω | (multiBinomCouplingX ω 0,
        multiBinomCouplingX ω 1, multiBinomCouplingX ω 2) =
        (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)} := by
    have hsub : Set.univ.pi (fun _ : Fin n ↦ goodCouplingAtoms) ⊆
        {ω | (multiBinomCouplingX ω 0, multiBinomCouplingX ω 1, multiBinomCouplingX ω 2) =
          (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)} := by
      intro ω hω; simp only [Set.mem_univ_pi] at hω
      have hpt : ∀ j : Fin n, ((ω j).1 = 0 ↔ (ω j).2.1 = true) ∧
          ((ω j).1 = 1 ↔ (ω j).2.2.1 = true) ∧ ((ω j).1 = 2 ↔ (ω j).2.2.2 = true) := fun j ↦ by
        have hj := hω j
        simp only [goodCouplingAtoms, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
        rcases hj with h | h | h | h <;> rw [h] <;> decide
      simp only [Prod.mk.injEq, multiBinomCouplingX, multiBinomCouplingY₁,
        multiBinomCouplingY₂, multiBinomCouplingY₃]
      exact ⟨by congr 1; ext j; simp [(hpt j).1], by congr 1; ext j; simp [(hpt j).2.1],
        by congr 1; ext j; simp [(hpt j).2.2]⟩
    set B := Set.univ.pi fun _ : Fin n ↦ goodCouplingAtoms
    have hbox_enn : ENNReal.ofReal ((1 - couplingExcess p q) ^ n) ≤
        multiBinomCouplingMeasure n p q B := by
      rw [multiBinomCouplingMeasure, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.ofReal_pow (sub_nonneg.mpr (couplingExcess_le_one hp hq hpq))]
      exact pow_le_pow_left' (singleTrialCouplingMeasure_goodCouplingAtoms hp hq hpq) n
    have hbox_real : (1 - couplingExcess p q) ^ n ≤ (multiBinomCouplingMeasure n p q).real B := by
      have h := ENNReal.toReal_mono (measure_ne_top (multiBinomCouplingMeasure n p q) _) hbox_enn
      have hnn := pow_nonneg (sub_nonneg.mpr (couplingExcess_le_one hp hq hpq)) n
      rwa [ENNReal.toReal_ofReal hnn, ← measureReal_def] at h
    have hbern : 1 - (n : ℝ) * couplingExcess p q ≤ (1 - couplingExcess p q) ^ n := by
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -couplingExcess p q by
        linarith [couplingExcess_le_one hp hq hpq]) n
      linarith [show (1 + -couplingExcess p q) ^ n = (1 - couplingExcess p q) ^ n by ring]
    exact le_trans hbern (le_trans hbox_real (measureReal_mono hsub))
  exact ⟨hPprob, hXlaw, hindY, hY₁law, hY₂law, hY₃law, hYprod, hagree⟩

/-- Repaired Lemma `lem:multi_vs_binom`: for `n : ℕ` and `p, q ≥ 0` with `p + 2q ≤ 1`, there
exists a probability space carrying `X ~ Multi(n, (p, q, q, 1 - p - 2q))` and mutually
independent `Y₁ ~ Bin(n, p)`, `Y₂, Y₃ ~ Bin(n, q)` such that
`P((X₀, X₁, X₂) = (Y₁, Y₂, Y₃)) ≥ 1 - n (4pq + 2q² - 3pq²) ≥ 1 - 6 n max(p, q)²`. -/
theorem multi_vs_binom_coupling (n : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + 2 * q ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 4 → ℕ) (Y₁ Y₂ Y₃ : Ω → ℕ),
      HasLaw X (TauCeti.Probability.multinomialMeasure n (fourCellSimplex p q hp hq hpq)) P ∧
      iIndepFun ![Y₁, Y₂, Y₃] P ∧
      HasLaw Y₁ (ProbabilityTheory.binomial n ⟨p, hp, by linarith⟩) P ∧
      HasLaw Y₂ (ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩) P ∧
      HasLaw Y₃ (ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩) P ∧
      1 - (n : ℝ) * couplingExcess p q ≤
        P.real {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} ∧
      1 - 6 * (n : ℝ) * max p q ^ 2 ≤
        P.real {ω | (X ω 0, X ω 1, X ω 2) = (Y₁ ω, Y₂ ω, Y₃ ω)} := by
  rcases hasLaw_multiBinomCoupling n hp hq hpq with
    ⟨hPprob, hXlaw, hindY, hY₁law, hY₂law, hY₃law, _, hagree⟩
  refine ⟨Fin n → Fin 4 × (Bool × Bool × Bool), inferInstance, multiBinomCouplingMeasure n p q,
    hPprob, multiBinomCouplingX, multiBinomCouplingY₁, multiBinomCouplingY₂,
    multiBinomCouplingY₃, hXlaw, hindY, hY₁law, hY₂law, hY₃law, hagree, ?_⟩
  linarith [mul_le_mul_of_nonneg_left (couplingExcess_le_six_max_sq hp hq) (Nat.cast_nonneg n)]

/-- Total-variation event comparison between `X ~ Multi(n, (p, q, q, 1 - p - 2q))` and the product
law `Bin(n, p) × Bin(n, q) × Bin(n, q)`, with exact error `n (4pq + 2q² - 3pq²)`. -/
theorem abs_multinomial_prob_sub_binomial_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) {X : Ω → Fin 4 → ℕ}
    (hX : HasLaw X (TauCeti.Probability.multinomialMeasure n
      (fourCellSimplex p q hp hq hpq)) P)
    (E : ℕ × ℕ × ℕ → Prop) :
    |P.real {ω | E (X ω 0, X ω 1, X ω 2)} -
      ((ProbabilityTheory.binomial n ⟨p, hp, by linarith⟩).prod
        ((ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩).prod
          (ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩))).real
        {y : ℕ × (ℕ × ℕ) | E (y.1, y.2.1, y.2.2)}| ≤
      (n : ℝ) * couplingExcess p q := by
  rcases hasLaw_multiBinomCoupling n hp hq hpq with
    ⟨hPprob, hXc, _, _, _, _, hYprod, hagree⟩
  set Pc := multiBinomCouplingMeasure n p q
  let Ωc := Fin n → Fin 4 × (Bool × Bool × Bool)
  let EqSet : Set Ωc :=
    {ω : Ωc | (multiBinomCouplingX ω 0, multiBinomCouplingX ω 1, multiBinomCouplingX ω 2) =
      (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)}
  let ExSet : Set Ωc :=
    {ω : Ωc | E (multiBinomCouplingX ω 0, multiBinomCouplingX ω 1, multiBinomCouplingX ω 2)}
  let EySet : Set Ωc :=
    {ω : Ωc | E (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)}
  have hXeq : P.real {ω | E (X ω 0, X ω 1, X ω 2)} = Pc.real ExSet := by
    rw [hX.measureReal_eq (p := fun k : Fin 4 → ℕ ↦ E (k 0, k 1, k 2)) MeasurableSet.of_discrete,
      hXc.measureReal_eq (p := fun k : Fin 4 → ℕ ↦ E (k 0, k 1, k 2)) MeasurableSet.of_discrete]
  have hYeq := (hYprod.measureReal_eq (p := fun y : ℕ × (ℕ × ℕ) ↦ E (y.1, y.2.1, y.2.2))
    MeasurableSet.of_discrete).symm
  have hne : Pc.real EqSetᶜ ≤ (n : ℝ) * couplingExcess p q := by
    rw [measureReal_compl MeasurableSet.of_discrete]
    linarith [show Pc.real Set.univ = 1 by simp, hagree]
  have hsub1 : ExSet ⊆ EySet ∪ EqSetᶜ := fun ω hω ↦ by
    by_cases heq : ω ∈ EqSet
    · left; change E (multiBinomCouplingY₁ ω, multiBinomCouplingY₂ ω, multiBinomCouplingY₃ ω)
      rw [← heq]; exact hω
    · right; exact heq
  have hsub2 : EySet ⊆ ExSet ∪ EqSetᶜ := fun ω hω ↦ by
    by_cases heq : ω ∈ EqSet
    · left; change E (multiBinomCouplingX ω 0, multiBinomCouplingX ω 1, multiBinomCouplingX ω 2)
      rw [heq]; exact hω
    · right; exact heq
  rw [hXeq, hYeq, abs_sub_le_iff]
  exact ⟨by
      linarith [measureReal_mono (μ := Pc) hsub1, measureReal_union_le (μ := Pc) EySet EqSetᶜ],
    by linarith [measureReal_mono (μ := Pc) hsub2, measureReal_union_le (μ := Pc) ExSet EqSetᶜ]⟩

/-- Functional/event comparison corollary of the repaired multinomial–binomial coupling:
for any `X ~ Multi(n, (p, q, q, 1 - p - 2q))` and any event `E : ℕ × ℕ × ℕ → Prop`,
`P(E(X₀, X₁, X₂)) ≥ (Bin(n, p) × Bin(n, q) × Bin(n, q))(E) - 6 n max(p, q)²`. -/
theorem multinomial_prob_ge_binomial_sub_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + 2 * q ≤ 1) {X : Ω → Fin 4 → ℕ}
    (hX : HasLaw X (TauCeti.Probability.multinomialMeasure n
      (fourCellSimplex p q hp hq hpq)) P)
    (E : ℕ × ℕ × ℕ → Prop) :
    ((ProbabilityTheory.binomial n ⟨p, hp, by linarith⟩).prod
      ((ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩).prod
        (ProbabilityTheory.binomial n ⟨q, hq, by linarith⟩))).real
      {y : ℕ × (ℕ × ℕ) | E (y.1, y.2.1, y.2.2)} - 6 * (n : ℝ) * max p q ^ 2 ≤
      P.real {ω | E (X ω 0, X ω 1, X ω 2)} := by
  have habs := abs_multinomial_prob_sub_binomial_le hp hq hpq hX E
  have hex := mul_le_mul_of_nonneg_left (couplingExcess_le_six_max_sq hp hq) (Nat.cast_nonneg n)
  linarith [(abs_sub_le_iff.mp habs).2]

/-! ### 3. Strict Binomial Comparison (`lem:equality_of_binomial_distributions`) -/

/-- Elementary Gibbs/AM-GM inequality: for `1 ≤ d < n` and `p ∈ [0, 1]`,
`p^d (1 - p)^{n - d} ≤ (d/n)^d (1 - d/n)^{n - d}`. -/
theorem pow_mul_one_sub_pow_le_div {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ d * (1 - p) ^ (n - d) ≤ ((d : ℝ) / n) ^ d * (1 - (d : ℝ) / n) ^ (n - d) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht_pos : (0 : ℝ) < (d : ℝ) / n := div_pos hd_pos hn_pos
  have h1t_pos : (0 : ℝ) < 1 - (d : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hdn
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [zero_pow (by omega), zero_mul]; positivity
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rw [sub_self, zero_pow (by omega), mul_zero]; positivity
    · set t : ℝ := (d : ℝ) / n
      have hA : (p / t) ^ d ≤ Real.exp ((n : ℝ) * p - d) := by
        have h1 : p / t ≤ Real.exp (p / t - 1) := by linarith [Real.add_one_le_exp (p / t - 1)]
        calc (p / t) ^ d
            ≤ (Real.exp (p / t - 1)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
          _ = Real.exp ((d : ℝ) * (p / t - 1)) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp ((n : ℝ) * p - d) := by congr 1; simp only [t]; field_simp
      have hB : ((1 - p) / (1 - t)) ^ (n - d) ≤ Real.exp ((d : ℝ) - (n : ℝ) * p) := by
        have h1 : (1 - p) / (1 - t) ≤ Real.exp ((1 - p) / (1 - t) - 1) := by
          linarith [Real.add_one_le_exp ((1 - p) / (1 - t) - 1)]
        have hsub_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hdn)
        have hne : (n : ℝ) - (d : ℝ) ≠ 0 := by
          linarith [show (d : ℝ) < n by exact_mod_cast hdn]
        calc ((1 - p) / (1 - t)) ^ (n - d)
            ≤ (Real.exp ((1 - p) / (1 - t) - 1)) ^ (n - d) :=
              pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hp1) (le_of_lt h1t_pos)) h1 (n - d)
          _ = Real.exp (((n - d : ℕ) : ℝ) * ((1 - p) / (1 - t) - 1)) :=
              (Real.exp_nat_mul _ (n - d)).symm
          _ = Real.exp ((d : ℝ) - (n : ℝ) * p) := by
              congr 1; rw [hsub_cast]; simp only [t]; field_simp; ring
      have hprod : (p / t) ^ d * ((1 - p) / (1 - t)) ^ (n - d) ≤ 1 := by
        calc (p / t) ^ d * ((1 - p) / (1 - t)) ^ (n - d)
            ≤ Real.exp ((n : ℝ) * p - d) * Real.exp ((d : ℝ) - (n : ℝ) * p) :=
              mul_le_mul hA hB (by positivity) (by positivity)
          _ = Real.exp (((n : ℝ) * p - d) + ((d : ℝ) - (n : ℝ) * p)) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      have hden_pos : (0 : ℝ) < t ^ d * (1 - t) ^ (n - d) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt hden_pos)
      rw [one_mul] at hmul
      have hrew : (p / t) ^ d * ((1 - p) / (1 - t)) ^ (n - d) *
          (t ^ d * (1 - t) ^ (n - d)) = p ^ d * (1 - p) ^ (n - d) := by
        calc (p / t) ^ d * ((1 - p) / (1 - t)) ^ (n - d) * (t ^ d * (1 - t) ^ (n - d))
            = ((p / t) * t) ^ d * (((1 - p) / (1 - t)) * (1 - t)) ^ (n - d) := by
                rw [mul_pow, mul_pow]; ring
          _ = p ^ d * (1 - p) ^ (n - d) := by
                rw [div_mul_cancel₀ _ (ne_of_gt ht_pos), div_mul_cancel₀ _ (ne_of_gt h1t_pos)]
      linarith

/-- Stirling upper bound on any point probability of `Bin(n, p)` at `1 ≤ d < n`:
`P(Bin(n, p) = d) ≤ 1 / (√(2π d) (1 - d/n)^d)`. -/
theorem binomial_real_singleton_le_stirling {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (p : unitInterval) :
    (ProbabilityTheory.binomial n p).real {d} ≤
      1 / (Real.sqrt (2 * Real.pi * d) * (1 - (d : ℝ) / n) ^ d) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1t_pos : (0 : ℝ) < 1 - (d : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hdn
  rw [ProbabilityTheory.binomial_real_singleton, mul_assoc]
  have hch : (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := Nat.choose_le_pow_div d n
  have hmax := pow_mul_one_sub_pow_le_div hd hdn p.2.1 p.2.2
  have hstep1 :
      (n.choose d : ℝ) * ((p : ℝ) ^ d * (1 - (p : ℝ)) ^ (n - d)) ≤
        ((n : ℝ) ^ d / (d.factorial : ℝ)) *
          (((d : ℝ) / n) ^ d * (1 - (d : ℝ) / n) ^ (n - d)) :=
    mul_le_mul hch hmax (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
      (by positivity)
  have hsplit : (1 - (d : ℝ) / n) ^ (n - d) =
      (1 - (d : ℝ) / n) ^ n / (1 - (d : ℝ) / n) ^ d := by
    rw [eq_div_iff (pow_ne_zero d (ne_of_gt h1t_pos)), ← pow_add,
      Nat.sub_add_cancel (le_of_lt hdn)]
  have hexp : (1 - (d : ℝ) / n) ^ n ≤ Real.exp (-(d : ℝ)) := by
    have h1 : 1 - (d : ℝ) / n ≤ Real.exp (-((d : ℝ) / n)) := by
      linarith [Real.add_one_le_exp (-((d : ℝ) / n))]
    calc (1 - (d : ℝ) / n) ^ n
        ≤ (Real.exp (-((d : ℝ) / n))) ^ n := pow_le_pow_left₀ (le_of_lt h1t_pos) h1 n
      _ = Real.exp ((n : ℝ) * -((d : ℝ) / n)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-(d : ℝ)) := by congr 1; field_simp
  have hst_rew :
      Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d * Real.exp (-(d : ℝ)) < (d.factorial : ℝ) := by
    have heq : Real.sqrt (2 * Real.pi * d) * (d : ℝ) ^ d =
        Real.sqrt (2 * Real.pi) * (d : ℝ) ^ ((d : ℝ) + 1 / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.rpow_add hd_pos, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
      ring
    rw [heq]; exact stirling_factorial_lower hd
  have hstep2 :
      ((n : ℝ) ^ d / (d.factorial : ℝ)) *
        (((d : ℝ) / n) ^ d * (1 - (d : ℝ) / n) ^ (n - d)) ≤
      ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) / (1 - (d : ℝ) / n) ^ d := by
    rw [hsplit]
    have hsimp :
        ((n : ℝ) ^ d / (d.factorial : ℝ)) *
          (((d : ℝ) / n) ^ d * ((1 - (d : ℝ) / n) ^ n / (1 - (d : ℝ) / n) ^ d)) =
        ((d : ℝ) ^ d * (1 - (d : ℝ) / n) ^ n / (d.factorial : ℝ)) / (1 - (d : ℝ) / n) ^ d := by
      rw [div_pow]
      have hne : (n : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hn_pos)
      field_simp
    rw [hsimp]; gcongr
  have hstep3 :
      ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) / (1 - (d : ℝ) / n) ^ d ≤
        1 / (Real.sqrt (2 * Real.pi * d) * (1 - (d : ℝ) / n) ^ d) := by
    have hcore : (d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ) ≤
        1 / Real.sqrt (2 * Real.pi * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith
    calc ((d : ℝ) ^ d * Real.exp (-(d : ℝ)) / (d.factorial : ℝ)) / (1 - (d : ℝ) / n) ^ d
        ≤ (1 / Real.sqrt (2 * Real.pi * d)) / (1 - (d : ℝ) / n) ^ d :=
          div_le_div_of_nonneg_right hcore (by positivity)
      _ = 1 / (Real.sqrt (2 * Real.pi * d) * (1 - (d : ℝ) / n) ^ d) := by rw [div_div]
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Equality probability bound for independent `X ~ Bin(n, p)` and `Y ~ Bin(n, q)` (`p < 1`):
`P(X = Y) ≤ P(X = ⌊p (n + 1)⌋)`. -/
theorem binomial_eq_prob_le_mode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {p q : unitInterval} {X Y : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P)
    (hY : HasLaw Y (ProbabilityTheory.binomial n q) P)
    (hind : IndepFun X Y P) (hp : (p : ℝ) < 1) :
    P.real {ω | X ω = Y ω} ≤
      (ProbabilityTheory.binomial n p).real {Nat.floor ((p : ℝ) * (n + 1))} := by
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q)) P :=
    hind.hasLaw_prod hX hY
  rw [hXY.measureReal_eq (p := fun z : ℕ × ℕ ↦ z.1 = z.2) MeasurableSet.of_discrete]
  set d := Nat.floor ((p : ℝ) * (n + 1))
  have henn :
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q))
        {z : ℕ × ℕ | z.1 = z.2} ≤ (ProbabilityTheory.binomial n p) {d} := by
    rw [Measure.prod_apply_symm MeasurableSet.of_discrete]
    calc ∫⁻ y, (ProbabilityTheory.binomial n p) ((fun x : ℕ ↦ (x, y)) ⁻¹' {z | z.1 = z.2})
            ∂(ProbabilityTheory.binomial n q)
        ≤ ∫⁻ _y, (ProbabilityTheory.binomial n p) {d} ∂(ProbabilityTheory.binomial n q) := by
          refine lintegral_mono fun y ↦ ?_
          rw [show (fun x : ℕ ↦ (x, y)) ⁻¹' {z : ℕ × ℕ | z.1 = z.2} = {y} by ext x; simp]
          have hreal := binomial_real_singleton_le_mode (n := n) hp y
          rw [measureReal_def, measureReal_def] at hreal
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
      _ = (ProbabilityTheory.binomial n p) {d} := by simp
  exact ENNReal.toReal_mono (measure_ne_top _ _) henn

/-- Quantitative Lemma `lem:equality_of_binomial_distributions`: for `n ≥ 2`, `q ≤ p ≤ 1/2`,
independent `X ~ Bin(n, p)` and `Y ~ Bin(n, q)`, and mode `d = ⌊p (n + 1)⌋ ≥ 1`,
`1/2 - 1 / (√(2π d) (1 - d/n)^d) ≤ P(Y < X)`. -/
theorem binomial_gt_prob_ge_quant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {p q : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hqp : q ≤ p) (hd : 1 ≤ Nat.floor ((p : ℝ) * (n + 1)))
    {X Y : Ω → ℕ} (hX : HasLaw X (ProbabilityTheory.binomial n p) P)
    (hY : HasLaw Y (ProbabilityTheory.binomial n q) P) (hind : IndepFun X Y P) :
    1 / 2 - 1 / (Real.sqrt (2 * Real.pi * (Nat.floor ((p : ℝ) * (n + 1)) : ℝ)) *
      (1 - (Nat.floor ((p : ℝ) * (n + 1)) : ℝ) / n) ^ Nat.floor ((p : ℝ) * (n + 1))) ≤
      P.real {ω | Y ω < X ω} := by
  set d := Nat.floor ((p : ℝ) * (n + 1))
  have hdn : d < n := (Nat.floor_lt (mul_nonneg p.2.1 (by positivity))).mpr (by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((ProbabilityTheory.binomial n p).prod (ProbabilityTheory.binomial n q)) P :=
    hind.hasLaw_prod hX hY
  have hsplit : P.real {ω | Y ω ≤ X ω} = P.real {ω | Y ω < X ω} + P.real {ω | X ω = Y ω} := by
    rw [hXY.measureReal_eq (p := fun z : ℕ × ℕ ↦ z.2 ≤ z.1) MeasurableSet.of_discrete,
      hXY.measureReal_eq (p := fun z : ℕ × ℕ ↦ z.2 < z.1) MeasurableSet.of_discrete,
      hXY.measureReal_eq (p := fun z : ℕ × ℕ ↦ z.1 = z.2) MeasurableSet.of_discrete]
    have hunion : {z : ℕ × ℕ | z.2 ≤ z.1} =
        {z : ℕ × ℕ | z.2 < z.1} ∪ {z : ℕ × ℕ | z.1 = z.2} := by
      ext ⟨a, b⟩; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint {z : ℕ × ℕ | z.2 < z.1} {z : ℕ × ℕ | z.1 = z.2} := by
      rw [Set.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
    rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete]
  linarith [binomial_ge_prob_ge_half hX hY hind hqp,
    binomial_eq_prob_le_mode hX hY hind (by linarith),
    binomial_real_singleton_le_stirling hd hdn p]

/-- Bernoulli-simplified quantitative version of Lemma `lem:equality_of_binomial_distributions`:
when additionally `d² < n`, `1/2 - 1 / (√(2π d) (1 - d²/n)) ≤ P(Y < X)`. -/
theorem binomial_gt_prob_ge_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {p q : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hqp : q ≤ p) (hd : 1 ≤ Nat.floor ((p : ℝ) * (n + 1)))
    (hd2 : (Nat.floor ((p : ℝ) * (n + 1)) : ℝ) ^ 2 < n) {X Y : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P)
    (hY : HasLaw Y (ProbabilityTheory.binomial n q) P) (hind : IndepFun X Y P) :
    1 / 2 - 1 / (Real.sqrt (2 * Real.pi * (Nat.floor ((p : ℝ) * (n + 1)) : ℝ)) *
      (1 - (Nat.floor ((p : ℝ) * (n + 1)) : ℝ) ^ 2 / n)) ≤
      P.real {ω | Y ω < X ω} := by
  set d := Nat.floor ((p : ℝ) * (n + 1))
  have hquant := binomial_gt_prob_ge_quant hn hp hqp hd hX hY hind
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : d < n := (Nat.floor_lt (mul_nonneg p.2.1 (by positivity))).mpr (by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  have hbern : 1 - (d : ℝ) ^ 2 / n ≤ (1 - (d : ℝ) / n) ^ d := by
    have h1 : (-2 : ℝ) ≤ -((d : ℝ) / n) := by
      have : (d : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast le_of_lt hdn)
      linarith
    have h2 := one_add_mul_le_pow h1 d
    linarith [show 1 + (d : ℝ) * -((d : ℝ) / n) = 1 - (d : ℝ) ^ 2 / n by ring,
      show (1 + -((d : ℝ) / n)) ^ d = (1 - (d : ℝ) / n) ^ d by ring]
  have hden_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi * d) * (1 - (d : ℝ) ^ 2 / n) := by
    have h1 : (0 : ℝ) < 1 - (d : ℝ) ^ 2 / n := by rw [sub_pos, div_lt_one hn_pos]; exact hd2
    positivity
  have hdiv := one_div_le_one_div_of_le hden_pos
    (mul_le_mul_of_nonneg_left hbern (Real.sqrt_nonneg _))
  linarith

/-- Asymptotic Lemma `lem:equality_of_binomial_distributions`: for sequences with
`q_n ≤ p_n ≤ 1/2`, mode `d_n = ⌊p_n (n + 1)⌋ ≥ 1`, and `d_n = o(√n)`, there exists `ε_n → 0`
such that eventually `(1/2 - 1 / √(2π d_n)) (1 - ε_n) ≤ P_n(Y_n < X_n)`. -/
theorem binomial_gt_prob_asymptotic {p q : ℕ → unitInterval}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X Y : ∀ n, Ω n → ℕ}
    (hp : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ 1 / 2)
    (hqp : ∀ᶠ n in Filter.atTop, q n ≤ p n)
    (hd_pos : ∀ᶠ n in Filter.atTop, 1 ≤ Nat.floor ((p n : ℝ) * ((n : ℝ) + 1)))
    (hd_small : (fun n : ℕ ↦ (Nat.floor ((p n : ℝ) * ((n : ℝ) + 1)) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n))
    (hX : ∀ᶠ n in Filter.atTop, HasLaw (X n) (ProbabilityTheory.binomial n (p n)) (P n))
    (hY : ∀ᶠ n in Filter.atTop, HasLaw (Y n) (ProbabilityTheory.binomial n (q n)) (P n))
    (hind : ∀ᶠ n in Filter.atTop, IndepFun (X n) (Y n) (P n)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor ((p n : ℝ) * ((n : ℝ) + 1)) : ℝ))) *
          (1 - ε n) ≤ (P n).real {ω | Y n ω < X n ω} := by
  let d : ℕ → ℕ := fun n ↦ Nat.floor ((p n : ℝ) * ((n : ℝ) + 1))
  let t : ℕ → ℝ := fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)
  have ht_zero : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hsq := (hd_small.tendsto_div_nhds_zero).pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    simp only [t, d, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨fun n ↦ 8 * t n, by simpa using ht_zero.const_mul 8, ?_⟩
  have ht_half : ∀ᶠ n in Filter.atTop, t n < 1 / 2 :=
    ht_zero.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop 2, hp, hqp, hd_pos, ht_half, hX, hY, hind] with
    n hn hpn hqpn hdn ht_lt hXn hYn hindn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd2_lt : (d n : ℝ) ^ 2 < n := (div_lt_one hn_pos).mp (by linarith)
  have hbern := binomial_gt_prob_ge_bernoulli hn hpn hqpn hdn hd2_lt hXn hYn hindn
  set S := Real.sqrt (2 * Real.pi * (d n : ℝ))
  have hS_gt : (5 / 2 : ℝ) < S := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast (show 1 ≤ d n from hdn)
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < S := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hS_pos : (0 : ℝ) < S := by linarith
  have hinv_lt : 1 / S < 2 / 5 := (div_lt_div_iff₀ hS_pos (by norm_num)).mpr (by linarith)
  have ht_nonneg : 0 ≤ t n := by positivity
  have hdiff : 1 / (S * (1 - t n)) - 1 / S ≤ 8 * t n * (1 / 2 - 1 / S) := by
    have heq : 1 / (S * (1 - t n)) - 1 / S = (1 / S) * (t n / (1 - t n)) := by
      have h1t_ne : 1 - t n ≠ 0 := by linarith
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      field_simp; ring
    rw [heq]
    have h1 : t n / (1 - t n) ≤ 2 * t n := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 1 / S ≤ 4 * (1 / 2 - 1 / S) := by linarith
    calc (1 / S) * (t n / (1 - t n))
        ≤ (4 * (1 / 2 - 1 / S)) * (2 * t n) :=
          mul_le_mul h2 h1 (div_nonneg ht_nonneg (by linarith)) (by linarith)
      _ = 8 * t n * (1 / 2 - 1 / S) := by ring
  linarith

/-! ### 4. Lower Bound on `P(X > 1)` (`lem:prob-x-more-than-1`) -/

/-- Quantitative Lemma `lem:prob-x-more-than-1`: for `n ≥ 1`, `p ∈ [0, 1]`, `c = p n`, and
`X ~ Bin(n, p)`, `1 - e^{-c} (1 + c e^{c/n}) ≤ P(1 < X)`. -/
theorem binomial_gt_one_prob_ge_quant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P) :
    1 - Real.exp (-((p : ℝ) * n)) *
      (1 + (p : ℝ) * n * Real.exp (((p : ℝ) * n) / n)) ≤
      P.real {ω | 1 < X ω} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ 1 < k) MeasurableSet.of_discrete]
  have hcompl : {k : ℕ | 1 < k} = ({0, 1} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete]
  have huniv : (ProbabilityTheory.binomial n p).real Set.univ = 1 := by simp
  rw [huniv, show ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ ({1} : Set ℕ) from rfl,
    measureReal_union (by simp) MeasurableSet.of_discrete,
    ProbabilityTheory.binomial_real_zero, ProbabilityTheory.binomial_real_singleton,
    Nat.choose_one_right, pow_one]
  have h1p_le : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have h1p_nonneg : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpow0 : (1 - (p : ℝ)) ^ n ≤ Real.exp (-((p : ℝ) * n)) := by
    calc (1 - (p : ℝ)) ^ n
        ≤ (Real.exp (-(p : ℝ))) ^ n := pow_le_pow_left₀ h1p_nonneg h1p_le n
      _ = Real.exp ((n : ℝ) * -(p : ℝ)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-((p : ℝ) * n)) := by congr 1; ring
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow1 : (1 - (p : ℝ)) ^ (n - 1) ≤
      Real.exp (-((p : ℝ) * n)) * Real.exp (((p : ℝ) * n) / n) := by
    calc (1 - (p : ℝ)) ^ (n - 1)
        ≤ (Real.exp (-(p : ℝ))) ^ (n - 1) := pow_le_pow_left₀ h1p_nonneg h1p_le (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * -(p : ℝ)) := (Real.exp_nat_mul _ (n - 1)).symm
      _ = Real.exp (-((p : ℝ) * n) + ((p : ℝ) * n) / n) := by
          congr 1; rw [Nat.cast_sub hn, Nat.cast_one, mul_div_cancel_right₀ _ hn_ne]; ring
      _ = Real.exp (-((p : ℝ) * n)) * Real.exp (((p : ℝ) * n) / n) := Real.exp_add _ _
  have hterm1 : (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤
      (p : ℝ) * n * (Real.exp (-((p : ℝ) * n)) * Real.exp (((p : ℝ) * n) / n)) := by
    calc (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)
        = (p : ℝ) * n * (1 - (p : ℝ)) ^ (n - 1) := by ring
      _ ≤ (p : ℝ) * n * (Real.exp (-((p : ℝ) * n)) * Real.exp (((p : ℝ) * n) / n)) :=
          mul_le_mul_of_nonneg_left hpow1 (mul_nonneg p.2.1 (Nat.cast_nonneg n))
  linarith

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private lemma sq_div_two_mul_exp_neg_le {c : ℝ} (hc : 0 ≤ c) :
    c ^ 2 / 2 * Real.exp (-c) ≤ 1 - Real.exp (-c) * (1 + c) := by
  have htaylor := Real.sum_le_exp_of_nonneg hc 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  norm_num at htaylor
  have hmul := mul_le_mul_of_nonneg_right htaylor (le_of_lt (Real.exp_pos (-c)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma quarter_le_one_sub_exp_neg_mul_one_add {c : ℝ} (hc : 1 ≤ c) :
    1 / 4 ≤ 1 - Real.exp (-c) * (1 + c) := by
  have htaylor := Real.sum_le_exp_of_nonneg (show 0 ≤ c by linarith) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  norm_num at htaylor
  have hpoly : (4 / 3 : ℝ) * (1 + c) ≤ 1 + c + c ^ 2 / 2 + c ^ 3 / 6 := by
    have hnn : 0 ≤ (c - 1) * (c ^ 2 + 4 * c + 2) / 6 := by nlinarith
    linarith [show (1 + c + c ^ 2 / 2 + c ^ 3 / 6) - (4 / 3 : ℝ) * (1 + c) =
      (c - 1) * (c ^ 2 + 4 * c + 2) / 6 by ring]
  have hmul := mul_le_mul_of_nonneg_right (le_trans hpoly htaylor) (le_of_lt (Real.exp_pos (-c)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma mul_exp_neg_le_half {c : ℝ} (hc : 0 ≤ c) : c * Real.exp (-c) ≤ 1 / 2 := by
  have htaylor := Real.sum_le_exp_of_nonneg hc 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  norm_num at htaylor
  have hmul := mul_le_mul_of_nonneg_right (show 2 * c ≤ Real.exp c by nlinarith)
    (le_of_lt (Real.exp_pos (-c)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Uniform multiplicative bound for Lemma `lem:prob-x-more-than-1`: for all `n ≥ 1` and
`p ∈ [0, 1]`, with `c = p n` and `X ~ Bin(n, p)`,
`(1 - e^{-c} (1 + c)) (1 - 4 max(1/n, p)) ≤ P(1 < X)`. -/
theorem binomial_gt_one_prob_ge_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} {X : Ω → ℕ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P) :
    (1 - Real.exp (-((p : ℝ) * n)) * (1 + (p : ℝ) * n)) *
      (1 - 4 * max (1 / (n : ℝ)) (p : ℝ)) ≤
      P.real {ω | 1 < X ω} := by
  have hquant := binomial_gt_one_prob_ge_quant hn hX
  set c := (p : ℝ) * n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [mul_div_cancel_right₀ (p : ℝ) hn_ne] at hquant
  have hc0 : 0 ≤ c := mul_nonneg p.2.1 (Nat.cast_nonneg n)
  have hM0 : 0 ≤ 1 - Real.exp (-c) * (1 + c) :=
    le_trans (by positivity) (sq_div_two_mul_exp_neg_le hc0)
  have hexp_p : Real.exp (p : ℝ) - 1 ≤ 2 * (p : ℝ) := exp_sub_one_le_two_mul p.2.1 p.2.2
  have hΔ : c * Real.exp (-c) * (Real.exp (p : ℝ) - 1) ≤
      4 * max (1 / (n : ℝ)) (p : ℝ) * (1 - Real.exp (-c) * (1 + c)) := by
    rcases le_total c 1 with hc1 | hc1
    · have h1 : c * Real.exp (-c) * (Real.exp (p : ℝ) - 1) ≤
          (4 / (n : ℝ)) * (c ^ 2 / 2 * Real.exp (-c)) := by
        calc c * Real.exp (-c) * (Real.exp (p : ℝ) - 1)
            ≤ c * Real.exp (-c) * (2 * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_p (mul_nonneg hc0 (le_of_lt (Real.exp_pos _)))
          _ = (4 / (n : ℝ)) * (c ^ 2 / 2 * Real.exp (-c)) := by simp only [c]; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left (sq_div_two_mul_exp_neg_le hc0)
        (show 0 ≤ 4 / (n : ℝ) by positivity)
      have h3 : (4 / (n : ℝ)) * (1 - Real.exp (-c) * (1 + c)) ≤
          4 * max (1 / (n : ℝ)) (p : ℝ) * (1 - Real.exp (-c) * (1 + c)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left (1 / (n : ℝ)) (p : ℝ),
          show 4 * (1 / (n : ℝ)) = 4 / (n : ℝ) by ring]) hM0
      exact le_trans h1 (le_trans h2 h3)
    · have h1 : c * Real.exp (-c) * (Real.exp (p : ℝ) - 1) ≤ (p : ℝ) := by
        calc c * Real.exp (-c) * (Real.exp (p : ℝ) - 1)
            ≤ (1 / 2) * (2 * (p : ℝ)) := mul_le_mul (mul_exp_neg_le_half hc0) hexp_p
              (sub_nonneg.mpr (Real.one_le_exp p.2.1)) (by norm_num)
          _ = (p : ℝ) := by ring
      have h2 : (p : ℝ) ≤ 4 * (p : ℝ) * (1 - Real.exp (-c) * (1 + c)) := by
        nlinarith [quarter_le_one_sub_exp_neg_mul_one_add hc1, p.2.1]
      have h3 : 4 * (p : ℝ) * (1 - Real.exp (-c) * (1 + c)) ≤
          4 * max (1 / (n : ℝ)) (p : ℝ) * (1 - Real.exp (-c) * (1 + c)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hM0
      exact le_trans h1 (le_trans h2 h3)
  linarith

/-- Asymptotic Lemma `lem:prob-x-more-than-1`: if `X_n ~ Bin(n, p_n)` with
`c_n = p_n n = o(n)`, then there exists `ε_n → 0` such that eventually
`(1 - e^{-c_n} (1 + c_n)) (1 - ε_n) ≤ P_n(1 < X_n)`. -/
theorem binomial_gt_one_prob_asymptotic {p : ℕ → unitInterval}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℕ}
    (hc : (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hX : ∀ᶠ n in Filter.atTop, HasLaw (X n) (ProbabilityTheory.binomial n (p n)) (P n)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (1 - Real.exp (-((p n : ℝ) * n)) * (1 + (p n : ℝ) * n)) * (1 - ε n) ≤
          (P n).real {ω | 1 < X n ω} := by
  have hp_zero : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
    refine hc.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact mul_div_cancel_right₀ (p n : ℝ) (by exact_mod_cast (show n ≠ 0 by omega))
  have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto ((fun r : ℝ ↦ r⁻¹) ∘ (Nat.cast : ℕ → ℝ))
        Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div] using hcomp
  refine ⟨fun n ↦ 4 * max (1 / (n : ℝ)) (p n : ℝ),
    by simpa using (hinv_zero.max hp_zero).const_mul 4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hX] with n hn hXn
  exact binomial_gt_one_prob_ge_mul_sub hn hXn

end Papers.arxiv_2102_09856
