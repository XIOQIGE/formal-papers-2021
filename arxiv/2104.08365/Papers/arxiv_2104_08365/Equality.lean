/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2104_08365.Defs
public import Papers.arxiv_2104_08365.SemiMetric
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sion
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment

/-!
# Equality of the Dobrushin and Steif Metrics

This module completes the proof that the Dobrushin distance $D(\mu, \nu)$ and the Steif distance
$\bar{d}(\mu, \nu)$ coincide on Borel probability measures over countable products
$X = \prod_{s \in S} X_s$ of Polish metric spaces of uniformly bounded diameter.

Starting from the single-site coordinate suprema in $\bar{d}(\mu, \nu)$, we rewrite
$\sup_{s \in S} m(d_s)$ as a supremum over the sub-probability weight simplex $E$, interchange
countable summation with Bochner integration to identify $\sum_{s \in S} e_s m(d_s)$ with $m(c_e)$,
establish the minimax swap $\inf_{m \in M} \sup_{e \in E} m(c_e) = \sup_{e \in E} \inf_{m \in M}
m(c_e)$ unconditionally via Prokhorov compactness of the coupling set and Sion's minimax theorem,
and combine strong Kantorovich duality (`TauCeti.isGreatest_kantorovichDualValue_integrable`) with
the single-potential semi-metric reduction from `SemiMetric.lean` to equate each inner infimum
$\inf_{m \in M} m(c_e)$ with $\sup_{f \in F_e} (\mu(f) - \nu(f))$. We conclude with an explicit
non-Dirac benchmark on the countably infinite product $[0, 1]^{\mathbb{N}}$ attaining the common
value $D(\mu, \nu) = \bar{d}(\mu, \nu) = 1 / 2$.

## Main declarations

* `Papers.«arxiv-2104.08365».sSup_range_integral_coordDist_eq_sSup_dobrushinSimplex`,
  `Papers.«arxiv-2104.08365».steifDist_eq_sInf_sSup_dobrushinSimplex`: simplex supremum
  representation $\sup_{s \in S} m(d_s) = \sup_{e \in E} \sum_{s \in S} e_s m(d_s)$ and resulting
  expression for $\bar{d}(\mu, \nu)$.
* `Papers.«arxiv-2104.08365».integral_weightedCoordCost`: Bochner series-integral interchange
  $\int c_e \, dm = \sum_{s \in S} e_s \int d_s \, dm$ for $e \in E$ and finite measures $m$.
* `Papers.«arxiv-2104.08365».sSup_sInf_weightedCoordCost_le_steifDist`,
  `Papers.«arxiv-2104.08365».steifDist_eq_sSup_sInf_tsum`,
  `Papers.«arxiv-2104.08365».steifDist_eq_sSup_sInf_weightedCoordCost`,
  `Papers.«arxiv-2104.08365».isLUB_steifDist_sInf_weightedCoordCost`: weak minimax inequality and
  exact Sion minimax identity $\bar{d}(\mu, \nu) = \sup_{e \in E} \inf_{m \in M} m(c_e)$ on
  countable products of Polish spaces of uniformly bounded diameter.
* `Papers.«arxiv-2104.08365».isSemiMetricCost_weightedCoordCost`,
  `Papers.«arxiv-2104.08365».sSup_weightedLipschitzSet_eq_sInf_weightedCoordCost`: directed
  semi-metric verification for $c_e$ and Kantorovich--Rubinstein duality
  $\sup_{f \in F_e} (\mu(f) - \nu(f)) = \inf_{m \in M} m(c_e)$.
* `Papers.«arxiv-2104.08365».dobrushinDist_eq_steifDist`,
  `Papers.«arxiv-2104.08365».dobrushinDist_eq_steifDist_fun`: equality $D(\mu, \nu) = \bar{d}(\mu,
  \nu)$ for all Borel probability measures $\mu, \nu$ on $\prod_{s \in S} X_s$, and equality of
  the two distance functions $D = \bar{d}$.
* `Papers.«arxiv-2104.08365».iSup_ediam_unitInterval_lt_top`,
  `Papers.«arxiv-2104.08365».exists_probabilityMeasure_nat_unitInterval_dobrushinDist_eq_one_half`:
  intended-domain non-vacuity witness on $[0, 1]^{\mathbb{N}}$ with a non-Dirac two-point mixture
  attaining $D(\mu, \nu) = \bar{d}(\mu, \nu) = 1 / 2$.

## Source correspondence

* `main.tex`:
  - Section 2, line 76 (main equality $D = \bar{d}$):
    `dobrushinDist_eq_steifDist`, `dobrushinDist_eq_steifDist_fun`.
  - Section 3 (`\label{sec:proof}`), lines 96–97 (simplex supremum representation of
    $\sup_{s \in S} m(d_s)$ and $\bar{d}(\mu, \nu)$):
    `summable_mul_integral_coordDist`, `bddAbove_image_tsum_integral_coordDist`,
    `sSup_range_integral_coordDist_eq_sSup_dobrushinSimplex`,
    `steifDist_eq_sInf_sSup_dobrushinSimplex`.
  - Section 3 (`\label{sec:proof}`), lines 98–110 and `\label{eq:db2}` (minimax swap and
    series-integral interchange):
    `bddBelow_image_integral_weightedCoordCost`, `bddAbove_image_sInf_weightedCoordCost`,
    `integral_weightedCoordCost`, `sSup_sInf_weightedCoordCost_le_steifDist`,
    `steifDist_eq_sSup_sInf_tsum`, `steifDist_eq_sSup_sInf_weightedCoordCost`,
    `isLUB_steifDist_sInf_weightedCoordCost`.
  - Section 3 (`\label{sec:proof}`), lines 112–117 (semi-metric Kantorovich--Rubinstein duality for
    $c_e$ and conclusion $D(\mu, \nu) = \bar{d}(\mu, \nu)$):
    `isSemiMetricCost_weightedCoordCost`, `sSup_weightedLipschitzSet_eq_sInf_weightedCoordCost`,
    `dobrushinDist_eq_steifDist`.

## Formalization notes

* Lines 99–103 of `main.tex` argue for the upper bound
  $\bar{d}(\mu, \nu) \le \sup_{e \in E} \inf_{m \in M} \sum_{s \in S} e_s m(d_s)$ by choosing, for
  each $\varepsilon > 0$ and $e \in E$, a coupling $m'_{e, \varepsilon} \in M$ almost minimizing
  $\sum_{s \in S} e_s m(d_s)$ and then writing
  $\sup_{e \in E} \sum_{s \in S} e_s m'_{e, \varepsilon}(d_s) \ge \inf_{m \in M} \sup_{e \in E}
  \sum_{s \in S} e_s m(d_s)$. Because $m'_{e, \varepsilon}$ depends on $e$, no single coupling in
  $M$ witnesses that lower bound across all $e \in E$ simultaneously. Nevertheless, under the
  paper's standing Polish hypotheses, the coupling set $M(\mu, \nu)$ is weakly compact by
  Prokhorov's theorem (`TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace`) and convex, while
  $E$ embeds as a convex subset of $\ell^1(S)$ on which $(m, e) \mapsto m(c_e)$ is continuous and
  bilinear, so Sion's minimax theorem (`Sion.minimax'`) yields the exact equality unconditionally
  (see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2104_08365

/-! ### Simplex supremum representation of single-site coordinate integrals -/

section SimplexSupremum

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Under uniformly bounded site diameters, the weighted site-integral series
`fun s ↦ e s * ∫ z, coordDist X s z ∂m` is summable for every `e ∈ dobrushinSimplex S` and every
finite measure `m` on `X × X`. -/
theorem summable_mul_integral_coordDist
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsFiniteMeasure m] :
    Summable fun s : S ↦ e s * ∫ z, coordDist X s z ∂m := by
  obtain ⟨he0, hesum, -⟩ := mem_dobrushinSimplex_iff.mp he
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  refine Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (he0 s) (integral_nonneg (coordDist_nonneg X s)))
    (fun s ↦ mul_le_mul_of_nonneg_left ?_ (he0 s))
    (hesum.mul_right (m.real Set.univ * D))
  calc
    ∫ z, coordDist X s z ∂m ≤ ∫ _, D ∂m :=
      integral_mono (integrable_coordDist hdiam s m) (integrable_const D)
        (coordDist_le_toReal_iSup_ediam hdiam s)
    _ = m.real Set.univ * D := by simp [smul_eq_mul]

/-- Under uniformly bounded site diameters, the image of `dobrushinSimplex S` under
`e ↦ ∑' s, e s * ∫ z, coordDist X s z ∂m` is bounded above for any probability measure `m`. -/
theorem bddAbove_image_tsum_integral_coordDist
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsProbabilityMeasure m] :
    BddAbove ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m) '' dobrushinSimplex S) := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  refine ⟨D, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨he0, hesum, he1⟩ := mem_dobrushinSimplex_iff.mp he
  calc
    (∑' s : S, e s * ∫ z, coordDist X s z ∂m) ≤ ∑' s : S, e s * D :=
      (summable_mul_integral_coordDist hdiam he m).tsum_le_tsum
        (fun s ↦ mul_le_mul_of_nonneg_left (integral_coordDist_le_toReal_iSup_ediam hdiam s m)
          (he0 s))
        (hesum.mul_right D)
    _ = (∑' s : S, e s) * D := tsum_mul_right
    _ ≤ 1 * D := mul_le_mul_of_nonneg_right he1 ENNReal.toReal_nonneg
    _ = D := one_mul D

/-- Under uniformly bounded site diameters, for any probability measure `m` on `X × X`, the
supremum of single-site expected distances `∫ d_s dm` over `s : S` equals the supremum of
`∑' s, e s * ∫ d_s dm` over sub-probability weights `e ∈ dobrushinSimplex S`. -/
theorem sSup_range_integral_coordDist_eq_sSup_dobrushinSimplex
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsProbabilityMeasure m] :
    sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m) =
      sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m) '' dobrushinSimplex S) := by
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have himg : ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m) ''
        dobrushinSimplex S) = {0} := by
      ext r
      simp only [mem_image, tsum_empty, exists_and_right, mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨nonempty_dobrushinSimplex S, hr.symm⟩⟩
    rw [Set.range_eq_empty, Real.sSup_empty, himg, csSup_singleton]
  · classical
    have hne_simplex := (nonempty_dobrushinSimplex S).image
      (fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m)
    have hbdd_range := bddAbove_range_integral_coordDist hdiam m
    have hbdd_simplex := bddAbove_image_tsum_integral_coordDist hdiam m
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le hne_simplex ?_)
    · rintro _ ⟨s₀, rfl⟩
      let e₀ : S → ℝ := fun s ↦ if s = s₀ then 1 else 0
      have he₀ : e₀ ∈ dobrushinSimplex S := by
        rw [mem_dobrushinSimplex_iff]
        refine ⟨fun s ↦ by dsimp only [e₀]; split_ifs <;> norm_num,
          summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ ?_, ?_⟩
        · simp only [Finset.mem_singleton] at hs
          simp [e₀, hs]
        · rw [tsum_eq_single s₀] <;> simp +contextual [e₀]
      have hval : (∑' s : S, e₀ s * ∫ z, coordDist X s z ∂m) = ∫ z, coordDist X s₀ z ∂m := by
        rw [tsum_eq_single s₀] <;> simp +contextual [e₀]
      dsimp only
      rw [← hval]
      exact le_csSup hbdd_simplex (mem_image_of_mem _ he₀)
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨s₁⟩ := hNonempty
      obtain ⟨he0, hesum, he1⟩ := mem_dobrushinSimplex_iff.mp he
      set u : ℝ := sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)
      have hu0 : 0 ≤ u := (integral_nonneg (coordDist_nonneg X s₁)).trans
        (le_csSup hbdd_range (mem_range_self s₁))
      calc
        (∑' s : S, e s * ∫ z, coordDist X s z ∂m) ≤ ∑' s : S, e s * u :=
          (summable_mul_integral_coordDist hdiam he m).tsum_le_tsum
            (fun s ↦ mul_le_mul_of_nonneg_left (le_csSup hbdd_range (mem_range_self s)) (he0 s))
            (hesum.mul_right u)
        _ = (∑' s : S, e s) * u := tsum_mul_right
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right he1 hu0
        _ = u := one_mul u

/-- Representation of `steifDist μ ν` by replacing the inner site supremum with a supremum over
`dobrushinSimplex S`. -/
theorem steifDist_eq_sInf_sSup_dobrushinSimplex
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν =
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
        sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m) ''
          dobrushinSimplex S)) ''
        {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
  rw [steifDist_def]
  congr 1
  refine Set.image_congr fun m hm ↦ ?_
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure
  exact sSup_range_integral_coordDist_eq_sSup_dobrushinSimplex hdiam m

end SimplexSupremum

/-! ### Series-integral interchange and weak minimax inequality -/

section CouplingCostBounds

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] [∀ s, MeasurableSpace (X s)]

/-- For `e ∈ dobrushinSimplex S`, the set of coupling integrals `∫ z, weightedCoordCost e z ∂m` is
bounded below by `0`. -/
theorem bddBelow_image_integral_weightedCoordCost {e : S → ℝ} (he : e ∈ dobrushinSimplex S)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddBelow ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
      {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, -, rfl⟩
  exact integral_nonneg (weightedCoordCost_nonneg he)

/-- Under uniformly bounded site diameters, the set of infimum coupling costs over
`dobrushinSimplex S` is bounded above by `(⨆ s, Metric.ediam Set.univ).toReal`. -/
theorem bddAbove_image_sInf_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddAbove ((fun e : S → ℝ ↦
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
        {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  refine ⟨D, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  let m₀ := (TauCeti.Coupling.prod μ ν).1.toMeasure
  have hm₀ : m₀ ∈ {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure} :=
    (TauCeti.Coupling.prod μ ν).2
  refine (csInf_le (bddBelow_image_integral_weightedCoordCost he μ ν)
    (mem_image_of_mem _ hm₀)).trans ?_
  by_cases hint : Integrable (weightedCoordCost (X := X) e) m₀
  · calc
      ∫ z, weightedCoordCost e z ∂m₀ ≤ ∫ _, D ∂m₀ :=
        integral_mono hint (integrable_const D) (weightedCoordCost_le_toReal_iSup_ediam hdiam he)
      _ = D := by simp [m₀]
  · rw [integral_undef hint]
    exact ENNReal.toReal_nonneg

end CouplingCostBounds

section SeriesIntegral

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Bochner series-integral interchange for `weightedCoordCost`: on a countable product of
second-countable Borel pseudo-metric spaces of uniformly bounded diameter, for every
`e ∈ dobrushinSimplex S` and every finite measure `m` on `X × X`,
`∫ z, weightedCoordCost e z ∂m = ∑' s, e s * ∫ z, coordDist X s z ∂m`. -/
theorem integral_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsFiniteMeasure m] :
    ∫ z, weightedCoordCost e z ∂m = ∑' s : S, e s * ∫ z, coordDist X s z ∂m := by
  obtain ⟨he0, hesum, -⟩ := mem_dobrushinSimplex_iff.mp he
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  have hF_int : ∀ s : S, Integrable (fun z ↦ e s * coordDist X s z) m := fun s ↦
    (integrable_coordDist hdiam s m).const_mul (e s)
  have hF_sum : Summable fun s : S ↦ ∫ z, ‖e s * coordDist X s z‖ ∂m := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ integral_nonneg fun z ↦ norm_nonneg _)
      (fun s ↦ ?_)
      (hesum.mul_right (m.real Set.univ * D))
    calc
      ∫ z, ‖e s * coordDist X s z‖ ∂m ≤ ∫ _, e s * D ∂m := by
        refine integral_mono (hF_int s).norm (integrable_const _) fun z ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (he0 s) (coordDist_nonneg X s z))]
        exact mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (he0 s)
      _ = e s * (m.real Set.univ * D) := by
        rw [integral_const, smul_eq_mul]
        ring
  have htsum := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  simp_rw [← weightedCoordCost_apply, integral_const_mul] at htsum
  exact htsum

/-- Weak minimax inequality: the supremum over `e ∈ dobrushinSimplex S` of the infimum coupling cost
`∫ z, weightedCoordCost e z ∂m` is at most `steifDist μ ν`. -/
theorem sSup_sInf_weightedCoordCost_le_steifDist
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    sSup ((fun e : S → ℝ ↦
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
        {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) ≤
      steifDist μ ν := by
  refine csSup_le ((nonempty_dobrushinSimplex S).image _) ?_
  rintro _ ⟨e, he, rfl⟩
  rw [steifDist_eq_sInf_sSup_dobrushinSimplex hdiam μ ν]
  refine le_csInf ((nonempty_setOf_isCoupling μ ν).image _) ?_
  rintro _ ⟨m, hm, rfl⟩
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure
  calc
    sInf ((fun m' : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m') ''
        {m' | TauCeti.IsCoupling m' μ.toMeasure ν.toMeasure}) ≤
        ∫ z, weightedCoordCost e z ∂m :=
      csInf_le (bddBelow_image_integral_weightedCoordCost he μ ν) (mem_image_of_mem _ hm)
    _ = ∑' s : S, e s * ∫ z, coordDist X s z ∂m := integral_weightedCoordCost hdiam he m
    _ ≤ sSup ((fun e' : S → ℝ ↦ ∑' s : S, e' s * ∫ z, coordDist X s z ∂m) ''
          dobrushinSimplex S) :=
      le_csSup (bddAbove_image_tsum_integral_coordDist hdiam m) (mem_image_of_mem _ he)

end SeriesIntegral

/-! ### Semi-metric property of `weightedCoordCost` -/

section SemiMetricWeightedCost

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]

/-- Under uniformly bounded site diameters, `weightedCoordCost e` is a directed Kantorovich
semi-metric for every `e ∈ dobrushinSimplex S`. -/
theorem isSemiMetricCost_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) :
    IsSemiMetricCost (weightedCoordCost (X := X) e) :=
  isSemiMetricCost_iff.mpr ⟨weightedCoordCost_triangle hdiam he, weightedCoordCost_self e⟩

end SemiMetricWeightedCost

/-! ### Sion minimax swap, Kantorovich--Rubinstein duality, and equality of metrics -/

section MinimaxAndEquality

private lemma biInf_image_eq {α β γ : Type*} [CompleteLattice γ] (s : Set α) (f : α → β)
    (g : β → γ) :
    (⨅ b ∈ f '' s, g b) = ⨅ a ∈ s, g (f a) :=
  le_antisymm (le_iInf₂ fun a ha ↦ iInf₂_le (f a) (mem_image_of_mem f ha))
    (le_iInf₂ fun b hb ↦ by rcases hb with ⟨a, ha, rfl⟩; exact iInf₂_le a ha)

private lemma biSup_coe_ereal_eq_coe_sSup {α : Type*} {A : Set α} {g : α → ℝ} (hA : A.Nonempty)
    (hbdd : BddAbove (g '' A)) :
    (⨆ a ∈ A, (g a : EReal)) = ((sSup (g '' A) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr
    (le_csSup hbdd (mem_image_of_mem g ha))) ?_
  obtain ⟨a₀, ha₀⟩ := hA
  set u : EReal := ⨆ a ∈ A, (g a : EReal)
  have hu_bot : u ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (g a₀))
    (le_iSup₂_of_le a₀ ha₀ le_rfl)
  have hu_top : u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (sSup (g '' A)))
    (iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd (mem_image_of_mem g ha)))
  lift u to ℝ using ⟨hu_top, hu_bot⟩ with r hr
  refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨a₀, ha₀⟩) ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact EReal.coe_le_coe_iff.mp (hr ▸ le_iSup₂_of_le a ha le_rfl)

private lemma biInf_coe_ereal_eq_coe_sInf {α : Type*} {A : Set α} {g : α → ℝ} (hA : A.Nonempty)
    (hbdd : BddBelow (g '' A)) :
    (⨅ a ∈ A, (g a : EReal)) = ((sInf (g '' A) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr
    (csInf_le hbdd (mem_image_of_mem g ha)))
  obtain ⟨a₀, ha₀⟩ := hA
  set l : EReal := ⨅ a ∈ A, (g a : EReal)
  have hl_top : l ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (g a₀))
    (iInf₂_le a₀ ha₀)
  have hl_bot : l ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (sInf (g '' A)))
    (le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd (mem_image_of_mem g ha)))
  lift l to ℝ using ⟨hl_top, hl_bot⟩ with r hr
  refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨a₀, ha₀⟩) ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact EReal.coe_le_coe_iff.mp (hr ▸ iInf₂_le a ha)

section LpHelpers

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]

private lemma summable_norm_of_lp_one (y : lp (fun _ : S ↦ ℝ) 1) :
    Summable fun s : S ↦ ‖y s‖ := by
  simpa using y.2.summable (by simp)

private lemma tsum_norm_eq_norm_of_lp_one (y : lp (fun _ : S ↦ ℝ) 1) :
    (∑' s : S, ‖y s‖) = ‖y‖ := by
  simpa using (lp.norm_rpow_eq_tsum (p := 1) (by simp) y).symm

private lemma summable_mul_coordDist_of_lp_one
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) (z : (∀ s, X s) × (∀ s, X s)) :
    Summable fun s : S ↦ y s * coordDist X s z := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  refine ((summable_norm_of_lp_one y).mul_right D).of_norm_bounded fun s ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (coordDist_nonneg X s z)]
  exact mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (norm_nonneg _)

private lemma continuous_weightedCoordCost_of_lp_one
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) :
    Continuous (weightedCoordCost (X := X) y) := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  rw [funext (weightedCoordCost_apply y)]
  refine continuous_tsum (fun s ↦ continuous_const.mul (continuous_coordDist X s))
    ((summable_norm_of_lp_one y).mul_right D) fun s z ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (coordDist_nonneg X s z)]
  exact mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (norm_nonneg _)

private lemma norm_weightedCoordCost_le_of_lp_one
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) (z : (∀ s, X s) × (∀ s, X s)) :
    ‖weightedCoordCost (X := X) y z‖ ≤
      (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal * ‖y‖ := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  rw [weightedCoordCost_apply]
  have hsum_norm : Summable fun s : S ↦ ‖y s * coordDist X s z‖ :=
    (summable_mul_coordDist_of_lp_one hdiam y z).norm
  calc
    ‖∑' s : S, y s * coordDist X s z‖ ≤ ∑' s : S, ‖y s * coordDist X s z‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' s : S, ‖y s‖ * D := by
      refine hsum_norm.tsum_le_tsum (fun s ↦ ?_) ((summable_norm_of_lp_one y).mul_right D)
      rw [norm_mul, Real.norm_of_nonneg (coordDist_nonneg X s z)]
      exact mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (norm_nonneg _)
    _ = (∑' s : S, ‖y s‖) * D := tsum_mul_right
    _ = D * ‖y‖ := by rw [tsum_norm_eq_norm_of_lp_one, mul_comm]

private noncomputable def weightedCoordCostBCF
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) : ((∀ s, X s) × (∀ s, X s)) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (weightedCoordCost (X := X) y) (continuous_weightedCoordCost_of_lp_one hdiam y)
    ((⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal * ‖y‖)
    (norm_weightedCoordCost_le_of_lp_one hdiam y)

private lemma coe_weightedCoordCostBCF
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) :
    (weightedCoordCostBCF hdiam y : (∀ s, X s) × (∀ s, X s) → ℝ) =
      weightedCoordCost (X := X) y :=
  rfl

private lemma memℓp_one_of_mem_dobrushinSimplex {e : S → ℝ} (he : e ∈ dobrushinSimplex S) :
    Memℓp e 1 := by
  obtain ⟨he0, hesum, -⟩ := mem_dobrushinSimplex_iff.mp he
  rw [memℓp_gen_iff (by simp)]
  refine hesum.congr fun s ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (he0 s)]

private lemma convex_lp_dobrushinSimplex :
    Convex ℝ {y : lp (fun _ : S ↦ ℝ) 1 | (y : S → ℝ) ∈ dobrushinSimplex S} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨hy₁0, hy₁s, hy₁1⟩ := mem_dobrushinSimplex_iff.mp hy₁
  obtain ⟨hy₂0, hy₂s, hy₂1⟩ := mem_dobrushinSimplex_iff.mp hy₂
  change (↑(a • y₁ + b • y₂) : S → ℝ) ∈ dobrushinSimplex S
  rw [mem_dobrushinSimplex_iff]
  refine ⟨fun s ↦ add_nonneg (mul_nonneg ha (hy₁0 s)) (mul_nonneg hb (hy₂0 s)),
    (hy₁s.mul_left a).add (hy₂s.mul_left b), ?_⟩
  calc
    (∑' s : S, (a • y₁ + b • y₂ : lp (fun _ : S ↦ ℝ) 1) s) =
        (∑' s : S, a * y₁ s) + ∑' s : S, b * y₂ s :=
      (hy₁s.mul_left a).tsum_add (hy₂s.mul_left b)
    _ = a * (∑' s : S, y₁ s) + b * ∑' s : S, y₂ s := by rw [tsum_mul_left, tsum_mul_left]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy₁1 ha)
        (mul_le_mul_of_nonneg_left hy₂1 hb)
    _ = 1 := by linarith

end LpHelpers

section CouplingFunctionalHelpers

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace (Z × Z)]

private noncomputable def bcfIntegralFunctional (π : ProbabilityMeasure (Z × Z)) :
    ((Z × Z) →ᵇ ℝ) → ℝ :=
  fun g ↦ ∫ z, g z ∂π.toMeasure

private lemma continuous_bcfIntegralFunctional :
    Continuous (bcfIntegralFunctional (Z := Z)) :=
  continuous_pi fun g ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

private lemma convex_image_bcfIntegralFunctional
    (μ ν : ProbabilityMeasure Z) :
    Convex ℝ (bcfIntegralFunctional ''
      {π : ProbabilityMeasure (Z × Z) |
        TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure}) := by
  rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  have hcomb : TauCeti.IsCoupling (a' • π₁.toMeasure + b' • π₂.toMeasure)
      μ.toMeasure ν.toMeasure := hπ₁.smul_add_smul hπ₂ hab'
  let π : ProbabilityMeasure (Z × Z) :=
    ⟨a' • π₁.toMeasure + b' • π₂.toMeasure, hcomb.isProbabilityMeasure⟩
  refine ⟨π, hcomb, funext fun g ↦ ?_⟩
  simp only [bcfIntegralFunctional, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show π.toMeasure = a' • π₁.toMeasure + b' • π₂.toMeasure from rfl,
    integral_add_measure (g.integrable _) (g.integrable _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def]
  rfl

end CouplingFunctionalHelpers

section LpIntegralLinearMap

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

private lemma integrable_weightedCoordCost_of_lp_one
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (y : lp (fun _ : S ↦ ℝ) 1) (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsFiniteMeasure m] :
    Integrable (weightedCoordCost (X := X) y) m := by
  rw [← coe_weightedCoordCostBCF hdiam y]
  exact (weightedCoordCostBCF hdiam y).integrable m

private noncomputable def lpWeightedCostIntegralLM
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) :
    lp (fun _ : S ↦ ℝ) 1 →ₗ[ℝ] ℝ where
  toFun y := ∫ z, weightedCoordCost (X := X) y z ∂π.toMeasure
  map_add' y₁ y₂ := by
    have hpt : weightedCoordCost (X := X) (↑(y₁ + y₂)) =
        fun z ↦ weightedCoordCost (X := X) y₁ z + weightedCoordCost (X := X) y₂ z := by
      ext z
      simp only [weightedCoordCost_apply, lp.coeFn_add, Pi.add_apply, add_mul]
      exact (summable_mul_coordDist_of_lp_one hdiam y₁ z).tsum_add
        (summable_mul_coordDist_of_lp_one hdiam y₂ z)
    rw [hpt, integral_add (integrable_weightedCoordCost_of_lp_one hdiam y₁ π.toMeasure)
      (integrable_weightedCoordCost_of_lp_one hdiam y₂ π.toMeasure)]
  map_smul' c y := by
    have hpt : weightedCoordCost (X := X) (↑(c • y)) =
        fun z ↦ c * weightedCoordCost (X := X) y z := by
      ext z
      simp only [weightedCoordCost_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        tsum_mul_left]
    simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul]

private lemma lpWeightedCostIntegralLM_apply
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) (y : lp (fun _ : S ↦ ℝ) 1) :
    lpWeightedCostIntegralLM hdiam π y = ∫ z, weightedCoordCost (X := X) y z ∂π.toMeasure :=
  rfl

private lemma continuous_lpWeightedCostIntegralLM
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) :
    Continuous (lpWeightedCostIntegralLM hdiam π) := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal D) fun y₁ y₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal D ENNReal.toReal_nonneg, dist_eq_norm, dist_eq_norm,
    ← map_sub (lpWeightedCostIntegralLM hdiam π) y₁ y₂, lpWeightedCostIntegralLM_apply]
  calc
    ‖∫ z, weightedCoordCost (X := X) (↑(y₁ - y₂)) z ∂π.toMeasure‖ ≤
        ∫ z, ‖weightedCoordCost (X := X) (↑(y₁ - y₂)) z‖ ∂π.toMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, D * ‖y₁ - y₂‖ ∂π.toMeasure :=
      integral_mono
        (integrable_weightedCoordCost_of_lp_one hdiam (y₁ - y₂) π.toMeasure).norm
        (integrable_const _) (norm_weightedCoordCost_le_of_lp_one hdiam (y₁ - y₂))
    _ = D * ‖y₁ - y₂‖ := by simp

end LpIntegralLinearMap

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Exact minimax swap for the Steif distance on countable products of Polish spaces of uniformly
bounded diameter:
`steifDist μ ν = sup_{e ∈ E} inf_{m ∈ M(μ, ν)} ∫ c_e dm`. -/
theorem steifDist_eq_sSup_sInf_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν =
      sSup ((fun e : S → ℝ ↦
        sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) := by
  set K₀ : Set (ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) :=
    {π | TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure}
  have hK₀_ne : K₀.Nonempty := ⟨(TauCeti.Coupling.prod μ ν).1, (TauCeti.Coupling.prod μ ν).2⟩
  have hK₀_compact : IsCompact K₀ := TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace μ ν
  set X_img : Set ((((∀ s, X s) × (∀ s, X s)) →ᵇ ℝ) → ℝ) := bcfIntegralFunctional '' K₀
  have hX_ne : X_img.Nonempty := hK₀_ne.image bcfIntegralFunctional
  have hX_compact : IsCompact X_img := hK₀_compact.image continuous_bcfIntegralFunctional
  have hX_conv : Convex ℝ X_img := convex_image_bcfIntegralFunctional μ ν
  set Y : Set (lp (fun _ : S ↦ ℝ) 1) :=
    {y : lp (fun _ : S ↦ ℝ) 1 | (y : S → ℝ) ∈ dobrushinSimplex S}
  have hY_ne : Y.Nonempty := ⟨0, zero_mem_dobrushinSimplex S⟩
  have hY_conv : Convex ℝ Y := convex_lp_dobrushinSimplex
  set Φ : ((((∀ s, X s) × (∀ s, X s)) →ᵇ ℝ) → ℝ) → lp (fun _ : S ↦ ℝ) 1 → EReal :=
    fun ℓ y ↦ ((ℓ (weightedCoordCostBCF (X := X) hdiam y) : ℝ) : EReal)
  have hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun ℓ ↦ Φ ℓ y) X_img := fun y _ ↦
    (continuous_coe_real_ereal.comp
      (continuous_apply (weightedCoordCostBCF (X := X) hdiam y))).continuousOn.lowerSemicontinuousOn
  have hΦ_qconv : ∀ y ∈ Y, QuasiconvexOn ℝ X_img (fun ℓ ↦ Φ ℓ y) := fun y _ ↦ by
    change QuasiconvexOn ℝ X_img
      (Real.toEReal ∘ LinearMap.proj (R := ℝ) (weightedCoordCostBCF (X := X) hdiam y))
    exact ((LinearMap.proj (R := ℝ)
      (weightedCoordCostBCF (X := X) hdiam y)).convexOn hX_conv).quasiconvexOn.monotone_comp
      EReal.coe_strictMono.monotone
  have heval (π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) (y : lp (fun _ : S ↦ ℝ) 1) :
      bcfIntegralFunctional π (weightedCoordCostBCF (X := X) hdiam y) =
        ∫ z, weightedCoordCost (y : S → ℝ) z ∂π.toMeasure := by
    simp only [bcfIntegralFunctional, coe_weightedCoordCostBCF]
  have hΦ_x (ℓ : (((∀ s, X s) × (∀ s, X s)) →ᵇ ℝ) → ℝ) (hℓ : ℓ ∈ X_img) :
      UpperSemicontinuousOn (fun y ↦ Φ ℓ y) Y ∧ QuasiconcaveOn ℝ Y (fun y ↦ Φ ℓ y) := by
    obtain ⟨π, -, rfl⟩ := hℓ
    have hEq : (fun y ↦ Φ (bcfIntegralFunctional π) y) =
        Real.toEReal ∘ lpWeightedCostIntegralLM (X := X) hdiam π := by
      ext y
      simp only [Φ, Function.comp_apply, lpWeightedCostIntegralLM_apply, heval]
    rw [hEq]
    exact ⟨(continuous_coe_real_ereal.comp
        (continuous_lpWeightedCostIntegralLM hdiam π)).continuousOn.upperSemicontinuousOn,
      ((lpWeightedCostIntegralLM hdiam π).concaveOn hY_conv).quasiconcaveOn.monotone_comp
        EReal.coe_strictMono.monotone⟩
  have hsion : (⨅ ℓ ∈ X_img, ⨆ y ∈ Y, Φ ℓ y) = ⨆ y ∈ Y, ⨅ ℓ ∈ X_img, Φ ℓ y :=
    Sion.minimax' hX_ne hX_conv hX_compact hΦ_lsc hΦ_qconv hY_conv
      (fun ℓ hℓ ↦ (hΦ_x ℓ hℓ).1) (fun ℓ hℓ ↦ (hΦ_x ℓ hℓ).2)
  have hY_img (m : Measure ((∀ s, X s) × (∀ s, X s))) :
      ((fun y : lp (fun _ : S ↦ ℝ) 1 ↦ ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) '' Y) =
      ((fun e : S → ℝ ↦ ∫ z, weightedCoordCost e z ∂m) '' dobrushinSimplex S) := by
    ext r
    simp only [mem_image]
    exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, hr⟩,
      fun ⟨e, he, hr⟩ ↦ ⟨⟨e, memℓp_one_of_mem_dobrushinSimplex he⟩, he, hr⟩⟩
  have hK₀_img (g : Measure ((∀ s, X s) × (∀ s, X s)) → ℝ) :
      ((fun π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s)) ↦ g π.toMeasure) '' K₀) =
      (g '' {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
    ext r
    simp only [mem_image, K₀, Set.mem_ofPred_eq]
    exact ⟨fun ⟨π, hπ, hr⟩ ↦ ⟨π.toMeasure, hπ, hr⟩,
      fun ⟨m, hm, hr⟩ ↦ ⟨⟨m, hm.isProbabilityMeasure⟩, hm, hr⟩⟩
  have hLHS : (⨅ ℓ ∈ X_img, ⨆ y ∈ Y, Φ ℓ y) = ((steifDist μ ν : ℝ) : EReal) := by
    have hinner (π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s))) :
        (⨆ y ∈ Y, Φ (bcfIntegralFunctional π) y) =
          ((sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂π.toMeasure) ''
            dobrushinSimplex S) : ℝ) : EReal) := by
      have hEq_img : ((fun y : lp (fun _ : S ↦ ℝ) 1 ↦
            bcfIntegralFunctional π (weightedCoordCostBCF (X := X) hdiam y)) '' Y) =
          ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂π.toMeasure) ''
            dobrushinSimplex S) := by
        simp_rw [heval π]
        rw [hY_img]
        exact Set.image_congr fun e he ↦ integral_weightedCoordCost hdiam he π.toMeasure
      have hbdd_inner : BddAbove ((fun y : lp (fun _ : S ↦ ℝ) 1 ↦
          bcfIntegralFunctional π (weightedCoordCostBCF (X := X) hdiam y)) '' Y) := by
        rw [hEq_img]
        exact bddAbove_image_tsum_integral_coordDist hdiam π.toMeasure
      rw [biSup_coe_ereal_eq_coe_sSup hY_ne hbdd_inner, hEq_img]
    rw [biInf_image_eq]
    simp_rw [hinner]
    have hInnerFun_eq := hK₀_img (fun m ↦
      sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂m) '' dobrushinSimplex S))
    have hEq_outer : ((fun π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s)) ↦
          sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂π.toMeasure) ''
            dobrushinSimplex S)) '' K₀) =
        ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
          sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
      rw [hInnerFun_eq]
      refine Set.image_congr fun m hm ↦ ?_
      have : IsProbabilityMeasure m := hm.isProbabilityMeasure
      exact (sSup_range_integral_coordDist_eq_sSup_dobrushinSimplex hdiam m).symm
    have hbdd_outer : BddBelow ((fun π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s)) ↦
        sSup ((fun e : S → ℝ ↦ ∑' s : S, e s * ∫ z, coordDist X s z ∂π.toMeasure) ''
          dobrushinSimplex S)) '' K₀) := by
      rw [hEq_outer]
      exact bddBelow_steifDist_image μ ν
    rw [biInf_coe_ereal_eq_coe_sInf hK₀_ne hbdd_outer,
      steifDist_eq_sInf_sSup_dobrushinSimplex hdiam μ ν, hInnerFun_eq]
  have hRHS : (⨆ y ∈ Y, ⨅ ℓ ∈ X_img, Φ ℓ y) =
      ((sSup ((fun e : S → ℝ ↦
        sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) : ℝ) :
        EReal) := by
    have hinner (y : lp (fun _ : S ↦ ℝ) 1) (hy : y ∈ Y) :
        (⨅ ℓ ∈ X_img, Φ ℓ y) =
          ((sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
            ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) ''
            {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) : ℝ) : EReal) := by
      rw [biInf_image_eq]
      have hEq_img : ((fun π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s)) ↦
            bcfIntegralFunctional π (weightedCoordCostBCF (X := X) hdiam y)) '' K₀) =
          ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
            ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) ''
            {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
        simp_rw [heval _ y]
        exact hK₀_img (fun m ↦ ∫ z, weightedCoordCost (y : S → ℝ) z ∂m)
      have hbdd_inner : BddBelow ((fun π : ProbabilityMeasure ((∀ s, X s) × (∀ s, X s)) ↦
          bcfIntegralFunctional π (weightedCoordCostBCF (X := X) hdiam y)) '' K₀) := by
        rw [hEq_img]
        exact bddBelow_image_integral_weightedCoordCost hy μ ν
      rw [biInf_coe_ereal_eq_coe_sInf hK₀_ne hbdd_inner, hEq_img]
    have hcongr : (⨆ y ∈ Y, ⨅ ℓ ∈ X_img, Φ ℓ y) =
        ⨆ y ∈ Y, ((sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
          ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) : ℝ) : EReal) :=
      biSup_congr hinner
    rw [hcongr]
    have hEq_outer : ((fun y : lp (fun _ : S ↦ ℝ) 1 ↦
          sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
            ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) ''
            {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' Y) =
        ((fun e : S → ℝ ↦
          sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
            ∫ z, weightedCoordCost e z ∂m) ''
            {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) := by
      ext r
      simp only [mem_image]
      exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, hr⟩,
        fun ⟨e, he, hr⟩ ↦ ⟨⟨e, memℓp_one_of_mem_dobrushinSimplex he⟩, he, hr⟩⟩
    have hbdd_outer : BddAbove ((fun y : lp (fun _ : S ↦ ℝ) 1 ↦
        sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
          ∫ z, weightedCoordCost (y : S → ℝ) z ∂m) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' Y) := by
      rw [hEq_outer]
      exact bddAbove_image_sInf_weightedCoordCost hdiam μ ν
    rw [biSup_coe_ereal_eq_coe_sSup hY_ne hbdd_outer, hEq_outer]
  exact EReal.coe_eq_coe_iff.mp (hLHS.symm.trans (hsion.trans hRHS))

/-- Series form of the minimax swap for the Steif distance on countable products of Polish spaces
of uniformly bounded diameter:
`steifDist μ ν = sup_{e ∈ E} inf_{m ∈ M(μ, ν)} ∑' s, e s * ∫ d_s dm`. -/
theorem steifDist_eq_sSup_sInf_tsum
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν =
      sSup ((fun e : S → ℝ ↦
        sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
          ∑' s : S, e s * ∫ z, coordDist X s z ∂m) ''
          {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S) := by
  rw [steifDist_eq_sSup_sInf_weightedCoordCost hdiam μ ν]
  congr 1
  refine Set.image_congr fun e he ↦ ?_
  congr 1
  refine Set.image_congr fun m hm ↦ ?_
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure
  exact integral_weightedCoordCost hdiam he m

/-- `steifDist μ ν` is the least upper bound of
`{inf_{m ∈ M(μ, ν)} ∫ c_e dm : e ∈ dobrushinSimplex S}`. -/
theorem isLUB_steifDist_sInf_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    IsLUB ((fun e : S → ℝ ↦
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
        {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})) '' dobrushinSimplex S)
      (steifDist μ ν) := by
  rw [steifDist_eq_sSup_sInf_weightedCoordCost hdiam μ ν]
  exact isLUB_csSup ((nonempty_dobrushinSimplex S).image _)
    (bddAbove_image_sInf_weightedCoordCost hdiam μ ν)

/-- Kantorovich--Rubinstein duality for `weightedCoordCost e` (`e ∈ dobrushinSimplex S`) on a
countable product of Polish spaces of uniformly bounded diameter:
`sup_{f ∈ F_e} (μ(f) - ν(f)) = inf_{m ∈ M(μ, ν)} ∫ c_e dm`. -/
theorem sSup_weightedLipschitzSet_eq_sInf_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (μ ν : ProbabilityMeasure (∀ s, X s)) :
    sSup ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e) =
    sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, weightedCoordCost e z ∂m) ''
      {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
  set c : (∀ s, X s) × (∀ s, X s) → ℝ := weightedCoordCost (X := X) e
  have hc_semi : IsSemiMetricCost c := isSemiMetricCost_weightedCoordCost hdiam he
  have hc_cont : Continuous c := continuous_weightedCoordCost hdiam he
  have hc_nonneg : ∀ z, 0 ≤ c z := weightedCoordCost_nonneg he
  have hc_bdd : BddAbove (Set.range c) := bddAbove_range_weightedCoordCost hdiam he
  have hGreat := TauCeti.isGreatest_kantorovichDualValue_integrable
    (μ := μ.toMeasure) (ν := ν.toMeasure) hc_cont hc_nonneg hc_bdd
  have hset_pair : {r : ℝ | ∃ φ ψ : (∀ s, X s) → ℝ,
      Integrable φ μ.toMeasure ∧ Integrable ψ ν.toMeasure ∧
      (∀ x y, φ x + ψ y ≤ c (x, y)) ∧
      TauCeti.kantorovichDualValue μ.toMeasure ν.toMeasure φ ψ = r} =
      dualPairValues c μ ν := by
    ext r
    rw [mem_dualPairValues_iff, Set.mem_ofPred_eq]
    simp_rw [TauCeti.kantorovichDualValue_def]
  rw [hset_pair] at hGreat
  have hdual_pair : sSup (dualPairValues c μ ν) =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure ν.toMeasure).toReal :=
    hGreat.isLUB.csSup_eq (dualPairValues_nonempty hc_semi hc_bdd μ ν)
  have hdual_single : sSup (dualPairValues c μ ν) = sSup (dualSingleValues c μ ν) :=
    sSup_dualPairValues_eq_sSup_dualSingleValues_of_continuous hc_semi hc_bdd hc_cont μ ν
  have hset_single : dualSingleValues c μ ν =
      ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
        weightedLipschitzSet e) := by
    ext r
    rw [mem_dualSingleValues_iff, mem_image]
    constructor
    · rintro ⟨f, -, -, hfc, hval⟩
      exact ⟨f, mem_weightedLipschitzSet_iff.mpr hfc, hval⟩
    · rintro ⟨f, hf, hval⟩
      exact ⟨f, integrable_of_mem_weightedLipschitzSet hdiam he hf μ.toMeasure,
        integrable_of_mem_weightedLipschitzSet hdiam he hf ν.toMeasure,
        mem_weightedLipschitzSet_iff.mp hf, hval⟩
  have hlint (m : Measure ((∀ s, X s) × (∀ s, X s)))
      (hm : TauCeti.IsCoupling m μ.toMeasure ν.toMeasure) :
      (∫⁻ z, ENNReal.ofReal (c z) ∂m) = ENNReal.ofReal (∫ z, c z ∂m) := by
    have : IsProbabilityMeasure m := hm.isProbabilityMeasure
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_weightedCoordCost hdiam he m)
      (Eventually.of_forall hc_nonneg)).symm
  set M : Set (Measure ((∀ s, X s) × (∀ s, X s))) :=
    {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}
  have hM_ne : M.Nonempty := nonempty_setOf_isCoupling μ ν
  have hM_bdd : BddBelow ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, c z ∂m) '' M) :=
    bddBelow_image_integral_weightedCoordCost he μ ν
  have htc_ne_top :
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure ν.toMeasure ≠ ⊤ := by
    obtain ⟨m₀, hm₀⟩ := hM_ne
    exact ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ z, c z ∂m₀)) ENNReal.ofReal_ne_top
      ((TauCeti.transportCost_le_lintegral hm₀ _).trans_eq (hlint m₀ hm₀))
  have hprimal :
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure ν.toMeasure).toReal =
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦ ∫ z, c z ∂m) '' M) := by
    refine le_antisymm (le_csInf (hM_ne.image _) ?_) ?_
    · rintro _ ⟨m, hm, rfl⟩
      have hle := (TauCeti.transportCost_le_lintegral hm _).trans_eq (hlint m hm)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (integral_nonneg hc_nonneg))
    · refine (ENNReal.ofReal_le_iff_le_toReal htc_ne_top).mp
        (TauCeti.le_transportCost fun m hm ↦ ?_)
      rw [hlint m hm]
      exact ENNReal.ofReal_le_ofReal (csInf_le hM_bdd (mem_image_of_mem _ hm))
  rw [← hset_single, ← hdual_single, hdual_pair, hprimal]

/-- Equality of the Dobrushin and Steif metrics: on any countable product of Polish metric spaces
of uniformly bounded diameter, `dobrushinDist μ ν = steifDist μ ν` for all Borel probability
measures `μ` and `ν`. -/
theorem dobrushinDist_eq_steifDist
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν = steifDist μ ν := by
  rw [dobrushinDist_eq_sSup_weightedLipschitzSet hdiam μ ν,
    steifDist_eq_sSup_sInf_weightedCoordCost hdiam μ ν]
  congr 1
  exact Set.image_congr fun e he ↦ sSup_weightedLipschitzSet_eq_sInf_weightedCoordCost hdiam he μ ν

/-- Functional equality `dobrushinDist = steifDist` on Borel probability measures over a countable
product of Polish metric spaces of uniformly bounded diameter. -/
theorem dobrushinDist_eq_steifDist_fun
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) :
    dobrushinDist (S := S) (X := X) = steifDist (S := S) (X := X) :=
  funext₂ (dobrushinDist_eq_steifDist hdiam)

end MinimaxAndEquality

/-! ### Intended-domain non-vacuity witness on $[0, 1]^{\mathbb{N}}$ -/

section IntendedDomainWitness

/-- The countably infinite family of unit intervals $[0, 1]$ indexed by $\mathbb{N}$ has uniformly
bounded site diameter. -/
theorem iSup_ediam_unitInterval_lt_top :
    (⨆ _ : ℕ, Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) < ⊤ := by
  refine iSup_ediam_univ_lt_top_iff.mpr ⟨1, fun _ x y ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one]
  exact abs_sub_le_iff.mpr ⟨by linarith [x.2.2, y.2.1], by linarith [y.2.2, x.2.1]⟩

/-- Intended-domain non-vacuity witness on the infinite Polish product $[0, 1]^{\mathbb{N}}$:
the two-point mixture $\mu = \frac{1}{2} \delta_{\mathbf{0}} + \frac{1}{2} \delta_{\mathbf{1}}$
(which is strictly non-Dirac) and $\nu = \delta_{\mathbf{1}}$ satisfy all hypotheses of
`dobrushinDist_eq_steifDist` jointly and attain the strictly positive common distance
$D(\mu, \nu) = \bar{d}(\mu, \nu) = 1 / 2$. -/
theorem exists_probabilityMeasure_nat_unitInterval_dobrushinDist_eq_one_half :
    (⨆ _ : ℕ, Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) < ⊤ ∧
    ∃ μ ν : ProbabilityMeasure (ℕ → Set.Icc (0 : ℝ) 1),
      (∀ x, μ.toMeasure ≠ Measure.dirac x) ∧
      μ.toMeasure =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) ∧
      ν.toMeasure =
        Measure.dirac (fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) ∧
      dobrushinDist μ ν = 1 / 2 ∧
      steifDist μ ν = 1 / 2 := by
  set x₀ : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  set x₁ : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  set mμ : Measure (ℕ → Set.Icc (0 : ℝ) 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hmμ_prob : IsProbabilityMeasure mμ := by
    refine ⟨?_⟩
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
      Pi.smul_apply, Measure.dirac_apply' x₀ MeasurableSet.univ,
      Measure.dirac_apply' x₁ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]
  let μ : ProbabilityMeasure (ℕ → Set.Icc (0 : ℝ) 1) := ⟨mμ, hmμ_prob⟩
  let ν : ProbabilityMeasure (ℕ → Set.Icc (0 : ℝ) 1) := ⟨Measure.dirac x₁, inferInstance⟩
  have hnon_dirac (x : ℕ → Set.Icc (0 : ℝ) 1) : μ.toMeasure ≠ Measure.dirac x := by
    intro hEq
    set A : Set (ℕ → Set.Icc (0 : ℝ) 1) :=
      (fun y : ℕ → Set.Icc (0 : ℝ) 1 ↦ y 0) ⁻¹' {⟨0, Set.left_mem_Icc.mpr zero_le_one⟩}
    have hA_meas : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton _)
    have hx₀ : x₀ ∈ A := rfl
    have hx₁ : x₁ ∉ A := fun hmem ↦ one_ne_zero (congrArg Subtype.val hmem)
    have hlhs : mμ A = 1 / 2 := by
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
        Pi.smul_apply, Measure.dirac_apply' x₀ hA_meas, Measure.dirac_apply' x₁ hA_meas,
        Set.indicator_of_mem hx₀, Set.indicator_of_notMem hx₁]
      simp only [Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hrhs : (Measure.dirac x) A = 1 / 2 :=
      hlhs ▸ (congrArg (fun m : Measure (ℕ → Set.Icc (0 : ℝ) 1) ↦ m A) hEq).symm
    rw [Measure.dirac_apply' x hA_meas] at hrhs
    have hval := congrArg ENNReal.toReal hrhs
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply] at hval
      norm_num [ENNReal.toReal_div] at hval
    · rw [Set.indicator_of_notMem hx] at hval
      norm_num [ENNReal.toReal_div] at hval
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hlower : (1 / 2 : ℝ) ≤ dobrushinDist μ ν := by
    let e₀ : ℕ → ℝ := fun s ↦ if s = 0 then 1 else 0
    have he₀ : e₀ ∈ dobrushinSimplex ℕ := by
      rw [mem_dobrushinSimplex_iff]
      refine ⟨fun s ↦ by dsimp only [e₀]; split_ifs <;> norm_num,
        summable_of_ne_finset_zero (s := {0}) fun s hs ↦ ?_, ?_⟩
      · simp only [Finset.mem_singleton] at hs
        simp [e₀, hs]
      · rw [tsum_eq_single 0] <;> simp +contextual [e₀]
    let f₀ : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ := fun x ↦ 1 - (x 0 : ℝ)
    have hf₀ : f₀ ∈ weightedLipschitzSet e₀ := by
      rw [mem_weightedLipschitzSet_iff]
      intro x y
      have hcost : weightedCoordCost e₀ (x, y) = |(x 0 : ℝ) - (y 0 : ℝ)| := by
        rw [weightedCoordCost_apply, tsum_eq_single 0]
        · simp [e₀, Subtype.dist_eq, Real.dist_eq]
        · intro s hs; simp [e₀, hs]
      rw [hcost]
      dsimp only [f₀]
      linarith [neg_abs_le ((x 0 : ℝ) - (y 0 : ℝ))]
    have hf₀_cont : Continuous f₀ :=
      continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))
    have hf₀_int (m : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure m] : Integrable f₀ m :=
      integrable_of_mem_weightedLipschitzSet iSup_ediam_unitInterval_lt_top he₀ hf₀ m
    have hint_μ : ∫ x, f₀ x ∂μ.toMeasure = 1 / 2 := by
      change ∫ x, f₀ x ∂mμ = 1 / 2
      rw [integral_add_measure ((hf₀_int _).smul_measure hhalf_ne_top)
          ((hf₀_int _).smul_measure hhalf_ne_top),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ x₀ hf₀_cont.measurable.stronglyMeasurable,
        integral_dirac' _ x₁ hf₀_cont.measurable.stronglyMeasurable]
      simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        f₀, x₀, x₁]
      norm_num
    have hint_ν : ∫ x, f₀ x ∂ν.toMeasure = 0 := by
      change ∫ x, f₀ x ∂(Measure.dirac x₁) = 0
      rw [integral_dirac' _ x₁ hf₀_cont.measurable.stronglyMeasurable]
      simp only [f₀, x₁, sub_self]
    have hval : ∫ x, f₀ x ∂μ.toMeasure - ∫ x, f₀ x ∂ν.toMeasure = 1 / 2 := by linarith
    rw [dobrushinDist_eq_sSup_weightedLipschitzSet iSup_ediam_unitInterval_lt_top μ ν, ← hval]
    exact (le_csSup (bddAbove_image_weightedLipschitzSet iSup_ediam_unitInterval_lt_top he₀ μ ν)
      (mem_image_of_mem _ hf₀)).trans
      (le_csSup (bddAbove_image_sSup_weightedLipschitzSet iSup_ediam_unitInterval_lt_top μ ν)
        (mem_image_of_mem _ he₀))
  have hupper : steifDist μ ν ≤ 1 / 2 := by
    set m₀ : Measure ((ℕ → Set.Icc (0 : ℝ) 1) × (ℕ → Set.Icc (0 : ℝ) 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x₀, x₁) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, x₁)
    have hm₀_coup : TauCeti.IsCoupling m₀ μ.toMeasure ν.toMeasure := by
      have h₁ := (TauCeti.isCoupling_dirac_dirac x₀ x₁).smul (1 / 2 : ℝ≥0∞)
      have h₂ := (TauCeti.isCoupling_dirac_dirac x₁ x₁).smul (1 / 2 : ℝ≥0∞)
      have hadd := h₁.add h₂
      have hrhs : (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ =
          Measure.dirac x₁ := by
        rw [← add_smul, ENNReal.add_halves, one_smul]
      rw [hrhs] at hadd
      exact hadd
    have hsite (s : ℕ) :
        ∫ z, coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) s z ∂m₀ = 1 / 2 := by
      have hmeas := (measurable_coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) s).stronglyMeasurable
      have hint₁ : Integrable (coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) s)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₀, x₁)) :=
        (integrable_coordDist iSup_ediam_unitInterval_lt_top s _).smul_measure hhalf_ne_top
      have hint₂ : Integrable (coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) s)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, x₁)) :=
        (integrable_coordDist iSup_ediam_unitInterval_lt_top s _).smul_measure hhalf_ne_top
      rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ (x₀, x₁) hmeas, integral_dirac' _ (x₁, x₁) hmeas]
      simp only [coordDist_apply, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, x₀, x₁, Subtype.dist_eq, Real.dist_eq]
      norm_num
    refine ((isGLB_steifDist μ ν).1 (mem_image_of_mem _ hm₀_coup)).trans ?_
    simp_rw [hsite]
    rw [Set.range_const, csSup_singleton]
  have heq := dobrushinDist_eq_steifDist iSup_ediam_unitInterval_lt_top μ ν
  exact ⟨iSup_ediam_unitInterval_lt_top, μ, ν, hnon_dirac, rfl, rfl,
    by linarith, by linarith⟩

end IntendedDomainWitness

end Papers.arxiv_2104_08365
