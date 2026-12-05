module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DirichletLogMoments
public import Papers.arxiv_2106_14643.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Limited Adversaries with Unknown Correlations and Dirichlet Priors

Formalization of Sections 5.1–5.3 and Section 6.3 of Duan–Xu–Yan–Topcu (`arXiv:2106.14643v1`) in
standard Lean axioms. When the adversary's perceived joint distribution $\hat{p}_{X,Y}$ is
unknown and modeled by a (possibly zero-padded nonnegative) Dirichlet prior over the probability
simplex, the expected posterior cost $\mathbb{E}[\hat{c}_Z]$ does not admit a closed-form
expression; we formalize the well-posedness support condition, the expected posterior cost, its
Jensen/log-sum-exp lower bound, the asymptotic known-prior limit, the difference-of-convex (DC)
decomposition, attainment of an optimal privacy mapping for the lower-bound problem, and the
census Dirichlet instantiation.

## Main declarations

- **Dirichlet preliminaries**: `dirichletAdPriorMeasure`, `dirichletAdPriorMeasure_def`,
  `dirichletAdPriorMeasure_of_pos`, `isProbabilityMeasure_dirichletAdPriorMeasure`, `αMargY`,
  `αMargY_def`, `αTotal`, `αTotal_def`, `αTotal_eq_sum_αMargY`,
  `integral_eval_dirichletAdPriorMeasure`, `variance_eval_dirichletAdPriorMeasure`,
  `integrable_log_eval_dirichletAdPriorMeasure`, `integral_log_eval_dirichletAdPriorMeasure`,
  `integrable_log_margY_dirichletAdPriorMeasure`, `integral_log_margY_dirichletAdPriorMeasure`,
  `map_euclideanFiberSum_dirichletAdPriorMeasure_of_pos`,
  `map_euclideanFiberSum_dirichletAdPriorMeasure`.
- **Bayesian posterior cost and support assumption**: `Assump3`, `assump3_def`, `assump3_iff`,
  `exists_pos_of_assump3`, `αTotal_pos_of_assump3`, `αMargY_pos`,
  `isProbabilityMeasure_dirichletAdPriorMeasure_of_assump3`, `adPostCostOnSimplex`,
  `adPostCostOnSimplex_def`, `adPostCostOnSimplex_eq_adPostCostReal`,
  `adPostCostOnSimplex_jointEuclidean`, `integrable_adPostCostOnSimplex`, `expectedAdPostCost`,
  `expectedAdPostCost_def`, `IsProblem2Optimal`, `isProblem2Optimal_def`.
- **Lower bound, general simplex bound, known-prior limit, DC decomposition, and attainment**:
  `lowerBoundMargWeight`, `lowerBoundMargWeight_def`, `lowerBoundMargWeight_nonneg`,
  `lowerBoundMargWeight_of_pos`, `lowerBoundMargWeight_pos_of_assump3`,
  `lowerBoundExpectedCost`, `lowerBoundExpectedCost_def`,
  `general_expected_adPostCost_ge_lowerBound`, `theorem4_expectedAdPostCost_ge_lowerBound`,
  `remark3_tendsto_lowerBoundExpectedCost_atTop`, `lowerBoundDCFirst`, `lowerBoundDCFirst_def`,
  `lowerBoundDCSecond`, `lowerBoundDCSecond_def`, `neg_lowerBoundExpectedCost_eq_dc`,
  `lowerBoundDCFirstMatrix`, `lowerBoundDCSecondMatrix`, `convexOn_lowerBoundDCFirst`,
  `convexOn_lowerBoundDCSecond`, `lowerBoundDCFirst_channelMix_le`,
  `lowerBoundDCSecond_channelMix_le`, `IsProblem3Optimal`, `isProblem3Optimal_def`,
  `exists_problem3_optimal`.
- **Census Dirichlet instantiation and degenerate-boundary witness**: `assump3_pmfOfCounts_smul`,
  `census_assump3`, `integral_eval_census_dirichlet`, `census_dirichlet_lowerBound`,
  `witnessCounts`, `witnessPXY`, `witnessAlpha`, `witnessChannel`, `witness_assump1_and_assump3`,
  `witness_theorem4_pos`, `witness_degenerate_alpha_zero`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Section 5.1 (`Preliminaries of Dirichlet distribution`, `\eqref{eq:dirichlet}`):
  `dirichletAdPriorMeasure`, `αMargY`, `αTotal`, coordinate mean/variance/log-expectation,
  `Y`-marginal log-expectation, and Dirichlet aggregation.
- Section 5.2 (`Expected posterior costs and problem of interest`, `\ref{assump:dirichletpara}`,
  `\ref{prob:privacyutilitymultiple}`): `Assump3`, `adPostCostOnSimplex`,
  `integrable_adPostCostOnSimplex`, `expectedAdPostCost`, and `IsProblem2Optimal`.
- Section 5.3 (`Lower bounding the expected posterior cost`, `\eqref{eq:lowerbound}`,
  `\ref{prob:privacyutilitymultiplelower}`, `\eqref{eq:lowerboundconvex}`):
  `lowerBoundExpectedCost`, Remark 4 (`general_expected_adPostCost_ge_lowerBound`), Theorem 4
  (`theorem4_expectedAdPostCost_ge_lowerBound`), Remark 3
  (`remark3_tendsto_lowerBoundExpectedCost_atTop`), DC decomposition (`lowerBoundDCFirst`,
  `lowerBoundDCSecond`, `neg_lowerBoundExpectedCost_eq_dc`, `convexOn_lowerBoundDCFirst`,
  `convexOn_lowerBoundDCSecond`), and Problem 3 attainment (`IsProblem3Optimal`,
  `exists_problem3_optimal`).
- Section 6.3 (`Limited adversaries with unknown correlations`): `census_assump3`,
  `integral_eval_census_dirichlet`, `census_dirichlet_lowerBound`, and the degenerate-boundary
  witness.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2106_14643

/-! ### Section 5.1: Dirichlet Preliminaries -/

section DirichletPrelims

variable {X Y : Type*}

/-- Nonnegative zero-padded Dirichlet prior measure over `EuclideanSpace ℝ (X × Y)` representing
the unknown adversary correlation distribution with concentration parameters `α`. -/
def dirichletAdPriorMeasure [Fintype X] [Fintype Y] (α : X × Y → ℝ) :
    Measure (EuclideanSpace ℝ (X × Y)) :=
  ProbabilityTheory.dirichletNonnegMeasure α

/-- Definitional unfolding of `dirichletAdPriorMeasure`. -/
lemma dirichletAdPriorMeasure_def [Fintype X] [Fintype Y] (α : X × Y → ℝ) :
    dirichletAdPriorMeasure α = ProbabilityTheory.dirichletNonnegMeasure α := rfl

/-- When every concentration parameter `α xy` is strictly positive, `dirichletAdPriorMeasure α`
coincides with `TauCeti.Probability.dirichletMeasure α`. -/
theorem dirichletAdPriorMeasure_of_pos [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 < α xy) :
    dirichletAdPriorMeasure α = TauCeti.Probability.dirichletMeasure α :=
  ProbabilityTheory.dirichletNonnegMeasure_of_pos hα

/-- When all concentration parameters are nonnegative and at least one is positive,
`dirichletAdPriorMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) (hpos : ∃ xy, 0 < α xy) :
    IsProbabilityMeasure (dirichletAdPriorMeasure α) :=
  ProbabilityTheory.isProbabilityMeasure_dirichletNonnegMeasure hα hpos

/-- Aggregated `Y`-marginal Dirichlet concentration parameter `α_y = ∑ x, α (x, y)`. -/
def αMargY [Fintype X] (α : X × Y → ℝ) (y : Y) : ℝ := ∑ x : X, α (x, y)

/-- Definitional unfolding of `αMargY`. -/
lemma αMargY_def [Fintype X] (α : X × Y → ℝ) (y : Y) : αMargY α y = ∑ x : X, α (x, y) := rfl

/-- Total Dirichlet concentration parameter `α_0 = ∑ xy, α xy`. -/
def αTotal [Fintype X] [Fintype Y] (α : X × Y → ℝ) : ℝ := ∑ xy : X × Y, α xy

/-- Definitional unfolding of `αTotal`. -/
lemma αTotal_def [Fintype X] [Fintype Y] (α : X × Y → ℝ) : αTotal α = ∑ xy : X × Y, α xy := rfl

/-- Total concentration `αTotal α` equals the sum of the `Y`-marginal concentrations `αMargY α y`.
-/
theorem αTotal_eq_sum_αMargY [Fintype X] [Fintype Y] (α : X × Y → ℝ) :
    αTotal α = ∑ y : Y, αMargY α y := by
  rw [αTotal_def, Fintype.sum_prod_type_right]; rfl

/-- Mean of coordinate `(x, y)` under `dirichletAdPriorMeasure α`. -/
theorem integral_eval_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) (hpos : ∃ xy, 0 < α xy) (x : X) (y : Y) :
    ∫ q : EuclideanSpace ℝ (X × Y), q (x, y) ∂dirichletAdPriorMeasure α =
      α (x, y) / αTotal α :=
  ProbabilityTheory.integral_eval_dirichletNonnegMeasure hα hpos (x, y)

/-- Variance of coordinate `(x, y)` under `dirichletAdPriorMeasure α`. -/
theorem variance_eval_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) (hpos : ∃ xy, 0 < α xy) (x : X) (y : Y) :
    Var[fun q : EuclideanSpace ℝ (X × Y) ↦ q (x, y); dirichletAdPriorMeasure α] =
      α (x, y) * (αTotal α - α (x, y)) / (αTotal α ^ 2 * (αTotal α + 1)) :=
  ProbabilityTheory.variance_eval_dirichletNonnegMeasure hα hpos (x, y)

/-- Coordinate logarithm `q ↦ Real.log (q (x, y))` is integrable under `dirichletAdPriorMeasure α`
whenever `0 < α (x, y)`. -/
theorem integrable_log_eval_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) {x : X} {y : Y} (hxy : 0 < α (x, y)) :
    Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (q (x, y)))
      (dirichletAdPriorMeasure α) :=
  ProbabilityTheory.integrable_log_eval_dirichletNonnegMeasure hα hxy

/-- Expected coordinate logarithm under `dirichletAdPriorMeasure α` equals
`Real.digamma (α (x, y)) - Real.digamma (αTotal α)`. -/
theorem integral_log_eval_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) {x : X} {y : Y} (hxy : 0 < α (x, y)) :
    ∫ q : EuclideanSpace ℝ (X × Y), Real.log (q (x, y)) ∂dirichletAdPriorMeasure α =
      Real.digamma (α (x, y)) - Real.digamma (αTotal α) :=
  ProbabilityTheory.integral_log_eval_dirichletNonnegMeasure hα hxy

private lemma sum_fiber_eq_sum_fst [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X × Y → ℝ) (y : Y) :
    ∑ p ∈ Finset.univ.filter (fun p : X × Y ↦ p.2 = y), f p = ∑ x : X, f (x, y) := by
  symm
  refine Finset.sum_bij (fun x _ ↦ (x, y))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun p hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩)
    (fun _ _ ↦ rfl)

/-- When `y` has at least one positive concentration entry `0 < α (x, y)`, the marginal logarithm
`q ↦ Real.log (∑ x : X, q (x, y))` is integrable under `dirichletAdPriorMeasure α`. -/
theorem integrable_log_margY_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) {y : Y} (hy : ∃ x : X, 0 < α (x, y)) :
    Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ x : X, q (x, y)))
      (dirichletAdPriorMeasure α) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hy
  let s : Finset (X × Y) := Finset.univ.filter (fun p : X × Y ↦ p.2 = y)
  have heq : (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ p ∈ s, q p)) =
      fun q ↦ Real.log (∑ x : X, q (x, y)) := by
    funext q; congr 1; exact sum_fiber_eq_sum_fst (fun p ↦ q p) y
  rw [← heq]
  exact ProbabilityTheory.integrable_log_sum_dirichletNonnegMeasure hα
    ⟨(x₀, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx₀⟩

/-- When `y` has at least one positive concentration entry `0 < α (x, y)`, the expected
`Y`-marginal logarithm under `dirichletAdPriorMeasure α` equals
`Real.digamma (αMargY α y) - Real.digamma (αTotal α)`. -/
theorem integral_log_margY_dirichletAdPriorMeasure [Fintype X] [Fintype Y] {α : X × Y → ℝ}
    (hα : ∀ xy, 0 ≤ α xy) {y : Y} (hy : ∃ x : X, 0 < α (x, y)) :
    ∫ q : EuclideanSpace ℝ (X × Y), Real.log (∑ x : X, q (x, y)) ∂dirichletAdPriorMeasure α =
      Real.digamma (αMargY α y) - Real.digamma (αTotal α) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hy
  let s : Finset (X × Y) := Finset.univ.filter (fun p : X × Y ↦ p.2 = y)
  have hs : ∃ p ∈ s, 0 < α p := ⟨(x₀, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx₀⟩
  have heq : (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ p ∈ s, q p)) =
      fun q ↦ Real.log (∑ x : X, q (x, y)) := by
    funext q; congr 1; exact sum_fiber_eq_sum_fst (fun p ↦ q p) y
  rw [← heq, dirichletAdPriorMeasure_def,
    ProbabilityTheory.integral_log_sum_dirichletNonnegMeasure hα hs,
    sum_fiber_eq_sum_fst α y, αMargY_def, αTotal_def]

/-- Under strictly positive concentration parameters, aggregating `dirichletAdPriorMeasure α` along
the `Y`-projection yields `TauCeti.Probability.dirichletMeasure (αMargY α)`. -/
theorem map_euclideanFiberSum_dirichletAdPriorMeasure_of_pos [Fintype X] [Fintype Y] [Nonempty X]
    {α : X × Y → ℝ} (hα : ∀ xy, 0 < α xy) :
    (dirichletAdPriorMeasure α).map (TauCeti.euclideanFiberSum Prod.snd) =
      TauCeti.Probability.dirichletMeasure (αMargY α) := by
  classical
  rw [dirichletAdPriorMeasure_of_pos hα,
    TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure Prod.snd_surjective hα]
  congr 1; ext y; exact sum_fiber_eq_sum_fst α y

private lemma sum_subtype_fiber_eq [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X × Y → Prop) [DecidablePred p] (g : X × Y → ℝ) (y : Y)
    (hg : ∀ xy, ¬p xy → g xy = 0) :
    ∑ u : {xy : X × Y // p xy} with u.1.2 = y, g u.1 = ∑ x : X, g (x, y) := by
  have h1 : ∑ u : {xy : X × Y // p xy} with u.1.2 = y, g u.1 =
      ∑ xy ∈ (Finset.univ.filter (fun xy : X × Y ↦ xy.2 = y)).filter p, g xy :=
    Finset.sum_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, u.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun xy hxy ↦ ⟨⟨xy, (Finset.mem_filter.mp hxy).2⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, Finset.sum_filter, ← sum_fiber_eq_sum_fst g y]
  exact Finset.sum_congr rfl fun xy _ ↦ by
    split_ifs with hxy <;> [rfl; exact (hg xy hxy).symm]

/-- Under nonnegative concentration parameters with positive `Y`-marginal totals `αMargY α y > 0`,
aggregating `dirichletAdPriorMeasure α` along the `Y`-projection yields
`TauCeti.Probability.dirichletMeasure (αMargY α)`. -/
theorem map_euclideanFiberSum_dirichletAdPriorMeasure [Fintype X] [Fintype Y]
    {α : X × Y → ℝ} (hα : ∀ xy, 0 ≤ α xy) (hαY : ∀ y : Y, 0 < αMargY α y) :
    (dirichletAdPriorMeasure α).map (TauCeti.euclideanFiberSum Prod.snd) =
      TauCeti.Probability.dirichletMeasure (αMargY α) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hinvalid_xy : ¬((∀ xy : X × Y, 0 ≤ α xy) ∧ (∃ xy : X × Y, 0 < α xy)) := by
      rintro ⟨_, xy, _⟩; exact isEmptyElim xy.2
    have hinvalid_y : ¬(Nonempty Y ∧ ∀ y : Y, 0 < αMargY α y) :=
      fun h ↦ (not_nonempty_iff.mpr hY) h.1
    rw [dirichletAdPriorMeasure_def,
      ProbabilityTheory.dirichletNonnegMeasure_eq_zero_of_invalid hinvalid_xy,
      Measure.map_zero, TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid hinvalid_y]
  · obtain ⟨y₀⟩ := hY
    have hpos_y : ∀ y : Y, ∃ x : X, 0 < α (x, y) := fun y ↦ by
      by_contra hnone; push Not at hnone
      exact not_lt.mpr (Finset.sum_nonpos fun x _ ↦ hnone x) (hαY y)
    obtain ⟨x₀, hx₀⟩ := hpos_y y₀
    let p : X × Y → Prop := fun xy ↦ 0 < α xy
    let f : {xy : X × Y // p xy} → Y := fun u ↦ u.1.2
    have hf : Function.Surjective f := fun y ↦ by
      obtain ⟨x, hx⟩ := hpos_y y; exact ⟨⟨(x, y), hx⟩, rfl⟩
    have hcomp : TauCeti.euclideanFiberSum (𝕜 := ℝ) Prod.snd ∘
        ProbabilityTheory.dirichletZeroPad p = TauCeti.euclideanFiberSum f := by
      funext u; ext y
      rw [Function.comp_apply, TauCeti.euclideanFiberSum_apply, TauCeti.euclideanFiberSum_apply]
      have hL := sum_fiber_eq_sum_fst (fun xy ↦ ProbabilityTheory.dirichletZeroPad p u xy) y
      have hsub := sum_subtype_fiber_eq p (fun xy ↦ ProbabilityTheory.dirichletZeroPad p u xy) y
        (fun xy hxy ↦ ProbabilityTheory.dirichletZeroPad_apply_of_not u hxy)
      rw [hL, ← hsub]
      exact Finset.sum_congr rfl fun v _ ↦ ProbabilityTheory.dirichletZeroPad_apply_of_pos u v.2
    have hagg : (fun y : Y ↦ ∑ u : {xy : X × Y // p xy} with f u = y, α u.1) = αMargY α := by
      ext y; exact sum_subtype_fiber_eq p α y fun xy hxy ↦ le_antisymm (not_lt.mp hxy) (hα xy)
    rw [dirichletAdPriorMeasure_def,
      ProbabilityTheory.dirichletNonnegMeasure_of_nonneg hα ⟨(x₀, y₀), hx₀⟩,
      Measure.map_map (TauCeti.measurable_euclideanFiberSum _)
        (ProbabilityTheory.measurable_dirichletZeroPad p),
      hcomp, TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hf (fun u ↦ u.2), hagg]

end DirichletPrelims

/-! ### Section 5.2: Bayesian Posterior Cost, Support Assumption, and Optimal Trade-Off -/

section BayesianPosteriorCost

variable {X Y Z : Type*}

/-- Dirichlet parameter support assumption: every concentration parameter `α xy` is nonnegative,
and `α (x, y) > 0` whenever the true joint distribution satisfies `pXY (x, y) ≠ 0`. -/
def Assump3 (pXY : PMF (X × Y)) (α : X × Y → ℝ) : Prop :=
  (∀ xy, 0 ≤ α xy) ∧ ∀ x y, pXY (x, y) ≠ 0 → 0 < α (x, y)

/-- Definitional unfolding of `Assump3`. -/
lemma assump3_def (pXY : PMF (X × Y)) (α : X × Y → ℝ) :
    Assump3 pXY α ↔ (∀ xy, 0 ≤ α xy) ∧ ∀ x y, pXY (x, y) ≠ 0 → 0 < α (x, y) := Iff.rfl

/-- Real-valued characterization of `Assump3`. -/
theorem assump3_iff (pXY : PMF (X × Y)) (α : X × Y → ℝ) :
    Assump3 pXY α ↔
      (∀ xy, 0 ≤ α xy) ∧ ∀ x y, 0 < (pXY (x, y)).toReal → 0 < α (x, y) := by
  rw [assump3_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  exact ⟨fun h hp ↦ h (ENNReal.toReal_ne_zero.mp hp.ne').1,
    fun h hp ↦ h (ENNReal.toReal_pos hp (pXY.apply_ne_top (x, y)))⟩

/-- Under `Assump3 pXY α`, there exists at least one coordinate with strictly positive concentration
parameter. -/
theorem exists_pos_of_assump3 {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    ∃ xy, 0 < α xy := by
  obtain ⟨⟨x, y⟩, hxy⟩ := pXY.support_nonempty
  exact ⟨(x, y), h3.2 x y ((pXY.mem_support_iff (x, y)).mp hxy)⟩

/-- Under `Assump3 pXY α`, the total concentration `αTotal α` is strictly positive. -/
theorem αTotal_pos_of_assump3 [Fintype X] [Fintype Y] {pXY : PMF (X × Y)} {α : X × Y → ℝ}
    (h3 : Assump3 pXY α) : 0 < αTotal α := by
  obtain ⟨xy, hxy⟩ := exists_pos_of_assump3 h3
  exact Finset.sum_pos' (fun p _ ↦ h3.1 p) ⟨xy, Finset.mem_univ xy, hxy⟩

/-- Under `Assump1 pXY` and `Assump3 pXY α`, every `Y`-marginal concentration `αMargY α y` is
strictly positive. -/
theorem αMargY_pos [Fintype X] {pXY : PMF (X × Y)} {α : X × Y → ℝ}
    (h1 : Assump1 pXY) (h3 : Assump3 pXY α) (y : Y) : 0 < αMargY α y := by
  have hmy : margY pXY y ≠ 0 := h1.2 y
  rw [margY_apply] at hmy
  have hex : ∃ x : X, pXY (x, y) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hmy (Finset.sum_eq_zero fun x _ ↦ hnone x)
  obtain ⟨x, hx⟩ := hex
  exact Finset.sum_pos' (fun x' _ ↦ h3.1 (x', y)) ⟨x, Finset.mem_univ x, h3.2 x y hx⟩

/-- Under `Assump3 pXY α`, `dirichletAdPriorMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_dirichletAdPriorMeasure_of_assump3 [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    IsProbabilityMeasure (dirichletAdPriorMeasure α) :=
  isProbabilityMeasure_dirichletAdPriorMeasure h3.1 (exists_pos_of_assump3 h3)

/-- Real-valued adversary posterior cost `\hat{c}_Z(q)` evaluated at a vector
`q : EuclideanSpace ℝ (X × Y)` representing the adversary's joint belief `\hat{p}_{X,Y}`. -/
def adPostCostOnSimplex [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (q : EuclideanSpace ℝ (X × Y)) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
    Real.log ((∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) /
      (∑ y : Y, q (x, y) * (m y z).toReal))

/-- Definitional unfolding of `adPostCostOnSimplex`. -/
lemma adPostCostOnSimplex_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (q : EuclideanSpace ℝ (X × Y)) :
    adPostCostOnSimplex pXY m q =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) /
          (∑ y : Y, q (x, y) * (m y z).toReal)) := rfl

/-- On any probability simplex vector `q`, `adPostCostOnSimplex pXY m q` equals
`adPostCostReal pXY (toPMFOfSimplex q hq_nn hq_sum) m`. -/
theorem adPostCostOnSimplex_eq_adPostCostReal [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy : X × Y, q xy = 1) :
    adPostCostOnSimplex pXY m q = adPostCostReal pXY (toPMFOfSimplex q hq_nn hq_sum) m := by
  rw [adPostCostOnSimplex_def, adPostCostReal_def]
  simp_rw [toReal_margZ_apply, toReal_jointXZ_apply, toReal_margY_apply,
    toReal_toPMFOfSimplex_apply q hq_nn hq_sum]

/-- At the Euclidean embedding `jointEuclidean phatXY` of any joint PMF `phatXY`,
`adPostCostOnSimplex pXY m (jointEuclidean phatXY)` equals `adPostCostReal pXY phatXY m`. -/
theorem adPostCostOnSimplex_jointEuclidean [Fintype X] [Fintype Y] [Fintype Z]
    (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    adPostCostOnSimplex pXY m (jointEuclidean phatXY) = adPostCostReal pXY phatXY m := by
  rw [adPostCostOnSimplex_eq_adPostCostReal pXY m (jointEuclidean phatXY)
    (fun _ ↦ ENNReal.toReal_nonneg) (by simp [jointEuclidean_apply, PMF.sum_toReal_eq_one]),
    toPMFOfSimplex_jointEuclidean]

private lemma exists_pos_of_jointXZ_ne_zero [Finite Y] {pXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    ∃ y : Y, pXY (x, y) ≠ 0 ∧ m y z ≠ 0 := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [jointXZ_apply] at hxz
  by_contra hnone; push Not at hnone
  exact hxz (Finset.sum_eq_zero fun y _ ↦ by
    by_cases hpx : pXY (x, y) = 0 <;> simp [hpx, hnone y])

private lemma ae_log_div_eq_sub [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {μ : Measure (EuclideanSpace ℝ (X × Y))}
    (hμ_nn : ∀ᵐ q ∂μ, ∀ xy, 0 ≤ q xy)
    (hμ_pos : ∀ x y, pXY (x, y) ≠ 0 → ∀ᵐ q ∂μ, 0 < q (x, y))
    {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    (fun q : EuclideanSpace ℝ (X × Y) ↦
        Real.log ((∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) /
          (∑ y : Y, q (x, y) * (m y z).toReal))) =ᵐ[μ]
      fun q ↦ Real.log (∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) -
        Real.log (∑ y : Y, q (x, y) * (m y z).toReal) := by
  obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
  have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
  filter_upwards [hμ_nn, hμ_pos x y₀ hpx₀] with q hq_nn hq₀
  have hden_pos : 0 < ∑ y : Y, q (x, y) * (m y z).toReal :=
    lt_of_lt_of_le (mul_pos hq₀ hm₀)
      (Finset.single_le_sum (f := fun y ↦ q (x, y) * (m y z).toReal)
        (fun y _ ↦ mul_nonneg (hq_nn (x, y)) ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
  have hmarg₀_pos : 0 < ∑ x' : X, q (x', y₀) :=
    lt_of_lt_of_le hq₀ (Finset.single_le_sum (f := fun x' ↦ q (x', y₀))
      (fun x' _ ↦ hq_nn (x', y₀)) (Finset.mem_univ x))
  have hnum_pos : 0 < ∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal :=
    lt_of_lt_of_le (mul_pos hmarg₀_pos hm₀)
      (Finset.single_le_sum (f := fun y ↦ (∑ x' : X, q (x', y)) * (m y z).toReal)
        (fun y _ ↦ mul_nonneg (Finset.sum_nonneg fun x' _ ↦ hq_nn (x', y))
          ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
  exact Real.log_div hnum_pos.ne' hden_pos.ne'

private lemma integrable_log_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g base : Ω → ℝ} (hg_meas : Measurable g)
    (hbase : Integrable (fun q ↦ Real.log (base q)) μ)
    {c C : ℝ} (hc : 0 < c) (hbase_pos : ∀ᵐ q ∂μ, 0 < base q)
    (hsand : ∀ᵐ q ∂μ, c * base q ≤ g q ∧ g q ≤ C) :
    Integrable (fun q ↦ Real.log (g q)) μ := by
  have hbound : Integrable (fun q ↦ |Real.log c + Real.log (base q)| + |Real.log C|) μ :=
    (((integrable_const (Real.log c)).add hbase).norm).add (integrable_const _)
  refine hbound.mono' (Real.measurable_log.comp hg_meas).aestronglyMeasurable ?_
  filter_upwards [hbase_pos, hsand] with q hbq ⟨hlow, hupp⟩
  have hg_pos : 0 < g q := (mul_pos hc hbq).trans_le hlow
  have hlog_low : Real.log c + Real.log (base q) ≤ Real.log (g q) := by
    rw [← Real.log_mul hc.ne' hbq.ne']; exact Real.log_le_log (mul_pos hc hbq) hlow
  have hlog_upp : Real.log (g q) ≤ Real.log C := Real.log_le_log hg_pos hupp
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log c + Real.log (base q)), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c + Real.log (base q))]⟩

private lemma integrable_log_den_of_simplices [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {μ : Measure (EuclideanSpace ℝ (X × Y))}
    [IsFiniteMeasure μ]
    (hμ_nn : ∀ᵐ q ∂μ, ∀ xy, 0 ≤ q xy) (hμ_sum : ∀ᵐ q ∂μ, ∑ xy : X × Y, q xy = 1)
    (hμ_pos : ∀ x y, pXY (x, y) ≠ 0 → ∀ᵐ q ∂μ, 0 < q (x, y))
    (hlog_coord : ∀ x y, pXY (x, y) ≠ 0 →
      Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (q (x, y))) μ)
    {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
      Real.log (∑ y : Y, q (x, y) * (m y z).toReal)) μ := by
  obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
  have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
  have hg_meas : Measurable fun q : EuclideanSpace ℝ (X × Y) ↦
      ∑ y : Y, q (x, y) * (m y z).toReal :=
    Finset.measurable_sum Finset.univ fun y _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (x, y)).continuous.measurable.mul measurable_const
  refine integrable_log_sandwich (C := ∑ y : Y, (m y z).toReal) hg_meas
    (hlog_coord x y₀ hpx₀) hm₀ (hμ_pos x y₀ hpx₀) ?_
  filter_upwards [hμ_nn, hμ_sum] with q hq_nn hq_sum
  refine ⟨?_, Finset.sum_le_sum fun y _ ↦ ?_⟩
  · rw [mul_comm]
    exact Finset.single_le_sum (f := fun y ↦ q (x, y) * (m y z).toReal)
      (fun y _ ↦ mul_nonneg (hq_nn (x, y)) ENNReal.toReal_nonneg) (Finset.mem_univ y₀)
  · have hle : q (x, y) ≤ 1 := hq_sum ▸
      Finset.single_le_sum (f := fun p ↦ q p) (fun p _ ↦ hq_nn p) (Finset.mem_univ (x, y))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg

private lemma integrable_log_num_of_simplices [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {μ : Measure (EuclideanSpace ℝ (X × Y))}
    [IsFiniteMeasure μ]
    (hμ_nn : ∀ᵐ q ∂μ, ∀ xy, 0 ≤ q xy) (hμ_sum : ∀ᵐ q ∂μ, ∑ xy : X × Y, q xy = 1)
    (hμ_pos : ∀ x y, pXY (x, y) ≠ 0 → ∀ᵐ q ∂μ, 0 < q (x, y))
    (hlog_marg : ∀ y : Y,
      Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ x' : X, q (x', y))) μ)
    {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
      Real.log (∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal)) μ := by
  obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
  have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
  have hg_meas : Measurable fun q : EuclideanSpace ℝ (X × Y) ↦
      ∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal :=
    Finset.measurable_sum Finset.univ fun y _ ↦
      (Finset.measurable_sum Finset.univ fun x' _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (x', y)).continuous.measurable).mul measurable_const
  have hbase_pos : ∀ᵐ q ∂μ, 0 < ∑ x' : X, q (x', y₀) := by
    filter_upwards [hμ_nn, hμ_pos x y₀ hpx₀] with q hq_nn hq₀
    exact lt_of_lt_of_le hq₀ (Finset.single_le_sum (f := fun x' ↦ q (x', y₀))
      (fun x' _ ↦ hq_nn (x', y₀)) (Finset.mem_univ x))
  refine integrable_log_sandwich (C := ∑ y : Y, (m y z).toReal) hg_meas
    (hlog_marg y₀) hm₀ hbase_pos ?_
  filter_upwards [hμ_nn, hμ_sum] with q hq_nn hq_sum
  have hmarg_nn (y : Y) : 0 ≤ ∑ x' : X, q (x', y) := Finset.sum_nonneg fun x' _ ↦ hq_nn (x', y)
  refine ⟨?_, Finset.sum_le_sum fun y _ ↦ ?_⟩
  · rw [mul_comm]
    exact Finset.single_le_sum (f := fun y ↦ (∑ x' : X, q (x', y)) * (m y z).toReal)
      (fun y _ ↦ mul_nonneg (hmarg_nn y) ENNReal.toReal_nonneg) (Finset.mem_univ y₀)
  · have hle : ∑ x' : X, q (x', y) ≤ 1 := by
      rw [← hq_sum, Fintype.sum_prod_type_right]
      exact Finset.single_le_sum (f := fun y' ↦ ∑ x' : X, q (x', y'))
        (fun y' _ ↦ hmarg_nn y') (Finset.mem_univ y)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg

/-- Under `Assump3 pXY α`, `adPostCostOnSimplex pXY m` is integrable against
`dirichletAdPriorMeasure α` for every privacy mapping `m : DiscreteChannel Y Z`. -/
theorem integrable_adPostCostOnSimplex [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) (m : DiscreteChannel Y Z) :
    Integrable (adPostCostOnSimplex pXY m) (dirichletAdPriorMeasure α) := by
  classical
  let _ : IsProbabilityMeasure (dirichletAdPriorMeasure α) :=
    isProbabilityMeasure_dirichletAdPriorMeasure_of_assump3 h3
  change Integrable (fun q ↦ adPostCostOnSimplex pXY m q) (dirichletAdPriorMeasure α)
  simp_rw [adPostCostOnSimplex_def]
  refine integrable_finsetSum Finset.univ fun x _ ↦
    integrable_finsetSum Finset.univ fun z _ ↦ ?_
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
    have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
    have hα₀ : 0 < α (x, y₀) := h3.2 x y₀ hpx₀
    let cDen : X × Y → ℝ := fun p ↦ if p.1 = x then (m p.2 z).toReal else 0
    have hcDen_nn : ∀ p, 0 ≤ cDen p := fun p ↦ by
      dsimp only [cDen]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hden_int : Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
        Real.log (∑ y : Y, q (x, y) * (m y z).toReal)) (dirichletAdPriorMeasure α) := by
      have heq : (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ p : X × Y, cDen p * q p)) =
          fun q ↦ Real.log (∑ y : Y, q (x, y) * (m y z).toReal) := by
        funext q; congr 1; rw [Fintype.sum_prod_type]
        calc ∑ x' : X, ∑ y : Y, cDen (x', y) * q (x', y)
            = ∑ x' : X, if x' = x then ∑ y : Y, q (x', y) * (m y z).toReal else 0 := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              split_ifs with hx'
              · exact Finset.sum_congr rfl fun y _ ↦ by simp [cDen, hx', mul_comm]
              · exact Finset.sum_eq_zero fun y _ ↦ by simp [cDen, hx']
          _ = ∑ y : Y, q (x, y) * (m y z).toReal := by simp
      rw [← heq]
      exact ProbabilityTheory.integrable_log_linear_dirichletNonnegMeasure h3.1 hcDen_nn
        ⟨(x, y₀), by simpa [cDen] using hm₀, hα₀⟩
    let cNum : X × Y → ℝ := fun p ↦ (m p.2 z).toReal
    have hnum_int : Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
        Real.log (∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal))
        (dirichletAdPriorMeasure α) := by
      have heq : (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ p : X × Y, cNum p * q p)) =
          fun q ↦ Real.log (∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) := by
        funext q; congr 1; rw [Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by simp [cNum, mul_comm]
      rw [← heq]
      exact ProbabilityTheory.integrable_log_linear_dirichletNonnegMeasure h3.1
        (fun _ ↦ ENNReal.toReal_nonneg) ⟨(x, y₀), hm₀, hα₀⟩
    have hae := (ae_log_div_eq_sub
      (μ := dirichletAdPriorMeasure α) ProbabilityTheory.ae_nonneg_dirichletNonnegMeasure
      (fun x' y' hxy' ↦ by
        filter_upwards [ProbabilityTheory.ae_pos_of_pos_dirichletNonnegMeasure (a := α)] with q hq
        exact hq (x', y') (h3.2 x' y' hxy')) hxz).symm
    exact ((hnum_int.sub hden_int).congr hae).const_mul _

/-- Expected adversary posterior cost `\mathbb{E}[\hat{c}_Z]` under the Dirichlet prior
`dirichletAdPriorMeasure α`. -/
def expectedAdPostCost [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) : ℝ :=
  ∫ q : EuclideanSpace ℝ (X × Y), adPostCostOnSimplex pXY m q ∂dirichletAdPriorMeasure α

/-- Definitional unfolding of `expectedAdPostCost`. -/
lemma expectedAdPostCost_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    expectedAdPostCost pXY α m =
      ∫ q : EuclideanSpace ℝ (X × Y), adPostCostOnSimplex pXY m q ∂dirichletAdPriorMeasure α :=
  rfl

/-- Optimality predicate for maximizing the expected posterior cost `expectedAdPostCost pXY α`
over feasible privacy mappings satisfying `IsFeasibleMapping pXY d δ`. -/
def IsProblem2Optimal [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (d : Y → Z → ℝ) (δ : ℝ)
    (m₀ : DiscreteChannel Y Z) : Prop :=
  IsFeasibleMapping pXY d δ m₀ ∧
    ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
      expectedAdPostCost pXY α m ≤ expectedAdPostCost pXY α m₀

/-- Definitional unfolding of `IsProblem2Optimal`. -/
lemma isProblem2Optimal_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (d : Y → Z → ℝ) (δ : ℝ)
    (m₀ : DiscreteChannel Y Z) :
    IsProblem2Optimal pXY α d δ m₀ ↔
      IsFeasibleMapping pXY d δ m₀ ∧
        ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
          expectedAdPostCost pXY α m ≤ expectedAdPostCost pXY α m₀ := Iff.rfl

end BayesianPosteriorCost

/-! ### Section 5.3: Lower Bound, General Simplex Bound, Known-Prior Limit, and DC Program -/

section LowerBoundAndDC

variable {X Y Z : Type*}

/-- Guarded `Y`-marginal exponent weight `exp(digamma(α_y) - digamma(α_0))` vanishing whenever
`αMargY α y ≤ 0` or `αTotal α ≤ 0`, avoiding Mathlib's totalized `Real.digamma 0` junk value. -/
def lowerBoundMargWeight [Fintype X] [Fintype Y] (α : X × Y → ℝ) (y : Y) : ℝ :=
  if 0 < αMargY α y ∧ 0 < αTotal α then
    Real.exp (Real.digamma (αMargY α y) - Real.digamma (αTotal α))
  else 0

/-- Definitional unfolding of `lowerBoundMargWeight`. -/
lemma lowerBoundMargWeight_def [Fintype X] [Fintype Y] (α : X × Y → ℝ) (y : Y) :
    lowerBoundMargWeight α y = if 0 < αMargY α y ∧ 0 < αTotal α then
      Real.exp (Real.digamma (αMargY α y) - Real.digamma (αTotal α)) else 0 := rfl

/-- Nonnegativity of `lowerBoundMargWeight α y`. -/
lemma lowerBoundMargWeight_nonneg [Fintype X] [Fintype Y] (α : X × Y → ℝ) (y : Y) :
    0 ≤ lowerBoundMargWeight α y := by
  rw [lowerBoundMargWeight_def]; split_ifs <;> positivity

/-- Unfolding of `lowerBoundMargWeight α y` under positive marginal and total concentration. -/
theorem lowerBoundMargWeight_of_pos [Fintype X] [Fintype Y] {α : X × Y → ℝ} {y : Y}
    (hy : 0 < αMargY α y) (h0 : 0 < αTotal α) :
    lowerBoundMargWeight α y = Real.exp (Real.digamma (αMargY α y) - Real.digamma (αTotal α)) := by
  simp [lowerBoundMargWeight_def, hy, h0]

/-- Under `Assump3 pXY α`, `lowerBoundMargWeight α y` is positive whenever `pXY (x, y) ≠ 0`. -/
lemma lowerBoundMargWeight_pos_of_assump3 [Fintype X] [Fintype Y]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) {x : X} {y : Y}
    (hpxy : pXY (x, y) ≠ 0) : 0 < lowerBoundMargWeight α y := by
  have hy : 0 < αMargY α y :=
    Finset.sum_pos' (fun x' _ ↦ h3.1 (x', y)) ⟨x, Finset.mem_univ x, h3.2 x y hpxy⟩
  rw [lowerBoundMargWeight_of_pos hy (αTotal_pos_of_assump3 h3)]
  exact Real.exp_pos _

/-- Lower bound `\underline{\hat{c}}_Z` for the expected adversary posterior cost under Dirichlet
parameters `α`. -/
def lowerBoundExpectedCost [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
    (Real.log (∑ y : Y, lowerBoundMargWeight α y * (m y z).toReal) -
      Real.log (∑ y : Y, (α (x, y) / αTotal α) * (m y z).toReal))

/-- Definitional unfolding of `lowerBoundExpectedCost`. -/
lemma lowerBoundExpectedCost_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    lowerBoundExpectedCost pXY α m =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        (Real.log (∑ y : Y, lowerBoundMargWeight α y * (m y z).toReal) -
          Real.log (∑ y : Y, (α (x, y) / αTotal α) * (m y z).toReal)) := rfl

private lemma integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hf_int : Integrable f μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (f ω)) μ) :
    ∫ ω, Real.log (f ω) ∂μ ≤ Real.log (∫ ω, f ω ∂μ) := by
  have hf_nn : 0 ≤ᵐ[μ] f := hf_pos.mono fun _ h ↦ h.le
  have hI_pos : 0 < ∫ ω, f ω ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hf_nn) fun h0 ↦ ?_
    obtain ⟨ω, hω_pos, hω_z⟩ :=
      (hf_pos.and ((integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp h0.symm)).exists
    exact hω_pos.ne' hω_z
  have hpt : ∀ᵐ ω ∂μ, Real.log (f ω) - Real.log (∫ ω', f ω' ∂μ) ≤
      f ω / (∫ ω', f ω' ∂μ) - 1 := by
    filter_upwards [hf_pos] with ω hω
    rw [← Real.log_div hω.ne' hI_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hω hI_pos)
  have hint_le := integral_mono_ae (hlog_int.sub (integrable_const _))
    ((hf_int.div_const _).sub (integrable_const _)) hpt
  change ∫ ω, Real.log (f ω) - Real.log (∫ ω', f ω' ∂μ) ∂μ ≤
      ∫ ω, f ω / (∫ ω', f ω' ∂μ) - 1 ∂μ at hint_le
  rw [integral_sub hlog_int (integrable_const _),
    integral_sub (hf_int.div_const _) (integrable_const _), integral_div,
    div_self hI_pos.ne'] at hint_le
  simp only [integral_const, probReal_univ, one_smul, sub_self] at hint_le
  linarith

/-- General lower bound for any probability distribution `μ` concentrated on the nonnegative
probability simplex whose coordinates are `μ`-a.e. positive on `pXY`'s support, whose
`Y`-marginals are `μ`-a.e. positive, and whose coordinate and `Y`-marginal logarithms are
`μ`-integrable. -/
theorem general_expected_adPostCost_ge_lowerBound [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (μ : Measure (EuclideanSpace ℝ (X × Y)))
    [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ q ∂μ, ∀ xy, 0 ≤ q xy) (hμ_sum : ∀ᵐ q ∂μ, ∑ xy : X × Y, q xy = 1)
    (hμ_pos : ∀ x y, pXY (x, y) ≠ 0 → ∀ᵐ q ∂μ, 0 < q (x, y))
    (hμ_marg_pos : ∀ y : Y, ∀ᵐ q ∂μ, 0 < ∑ x : X, q (x, y))
    (hlog_coord : ∀ x y, pXY (x, y) ≠ 0 →
      Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (q (x, y))) μ)
    (hlog_marg : ∀ y : Y,
      Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ Real.log (∑ x' : X, q (x', y))) μ) :
    ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
      (Real.log (∑ y : Y, Real.exp (∫ q, Real.log (∑ x' : X, q (x', y)) ∂μ) * (m y z).toReal) -
        Real.log (∑ y : Y, (∫ q, q (x, y) ∂μ) * (m y z).toReal)) ≤
      ∫ q, adPostCostOnSimplex pXY m q ∂μ := by
  classical
  have hq_int : ∀ xy : X × Y, Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦ q xy) μ :=
    fun xy ↦ Integrable.of_bound
      ((EuclideanSpace.proj (𝕜 := ℝ) xy).continuous.measurable.aestronglyMeasurable) 1 (by
        filter_upwards [hμ_nn, hμ_sum] with q hq_nn hq_sum
        rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn xy)]
        exact hq_sum ▸ Finset.single_le_sum (f := fun p ↦ q p) (fun p _ ↦ hq_nn p)
          (Finset.mem_univ xy))
  have hterm_int : ∀ (x : X) (z : Z), Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
      (jointXZ pXY m (x, z)).toReal *
        Real.log ((∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) /
          (∑ y : Y, q (x, y) * (m y z).toReal))) μ := fun x z ↦ by
    by_cases hxz : jointXZ pXY m (x, z) = 0
    · simp [hxz]
    · exact (((integrable_log_num_of_simplices hμ_nn hμ_sum hμ_pos hlog_marg hxz).sub
        (integrable_log_den_of_simplices hμ_nn hμ_sum hμ_pos hlog_coord hxz)).congr
        (ae_log_div_eq_sub hμ_nn hμ_pos hxz).symm).const_mul _
  have hint_eq : ∫ q, adPostCostOnSimplex pXY m q ∂μ = ∑ x : X, ∑ z : Z,
      (jointXZ pXY m (x, z)).toReal *
        ∫ q, Real.log ((∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) /
          (∑ y : Y, q (x, y) * (m y z).toReal)) ∂μ := by
    simp_rw [adPostCostOnSimplex_def]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun z _ ↦ hterm_int x z]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [integral_finsetSum _ fun z _ ↦ hterm_int x z]
      exact Finset.sum_congr rfl fun z _ ↦ integral_const_mul _ _
  rw [hint_eq]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
    have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
    have hnum_int := integrable_log_num_of_simplices hμ_nn hμ_sum hμ_pos hlog_marg hxz
    have hden_int := integrable_log_den_of_simplices hμ_nn hμ_sum hμ_pos hlog_coord hxz
    rw [integral_congr_ae (ae_log_div_eq_sub hμ_nn hμ_pos hxz), integral_sub hnum_int hden_int]
    have hden_pos_ae : ∀ᵐ q ∂μ, 0 < ∑ y : Y, q (x, y) * (m y z).toReal := by
      filter_upwards [hμ_nn, hμ_pos x y₀ hpx₀] with q hq_nn hq₀
      exact lt_of_lt_of_le (mul_pos hq₀ hm₀)
        (Finset.single_le_sum (f := fun y ↦ q (x, y) * (m y z).toReal)
          (fun y _ ↦ mul_nonneg (hq_nn (x, y)) ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
    have hden_sum_int : Integrable (fun q : EuclideanSpace ℝ (X × Y) ↦
        ∑ y : Y, q (x, y) * (m y z).toReal) μ :=
      integrable_finsetSum _ fun y _ ↦ (hq_int (x, y)).mul_const _
    have hjensen_den := integral_log_le_log_integral hden_pos_ae hden_sum_int hden_int
    have hden_int_eq : ∫ q, (∑ y : Y, q (x, y) * (m y z).toReal) ∂μ =
        ∑ y : Y, (∫ q, q (x, y) ∂μ) * (m y z).toReal := by
      rw [integral_finsetSum _ fun y _ ↦ (hq_int (x, y)).mul_const _]
      exact Finset.sum_congr rfl fun y _ ↦ integral_mul_const _ _
    rw [hden_int_eq] at hjensen_den
    let S_z : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < (m y z).toReal)
    have hSz : S_z.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hm₀⟩⟩
    have hS_ext : ∀ w : Y → ℝ,
        ∑ y ∈ S_z, w y * (m y z).toReal = ∑ y : Y, w y * (m y z).toReal := fun w ↦ by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by
        split_ifs with hy <;> [rfl; simp [le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg]]
    let F : EuclideanSpace ℝ (X × Y) → Y → ℝ := fun q y ↦
      Real.log (∑ x' : X, q (x', y)) + Real.log (m y z).toReal
    have hF_coord : ∀ y : Y, Integrable (fun q ↦ F q y) μ := fun y ↦
      (hlog_marg y).add (integrable_const _)
    have hF_mean : ∀ y : Y, (∫ q, F q ∂μ) y =
        (∫ q, Real.log (∑ x' : X, q (x', y)) ∂μ) + Real.log (m y z).toReal := fun y ↦ by
      rw [MeasureTheory.eval_integral hF_coord y]
      dsimp only [F]
      rw [integral_add (hlog_marg y) (integrable_const _), integral_const, probReal_univ, one_smul]
    have hlse_cont : Continuous (S_z.logSumExp : (Y → ℝ) → ℝ) := by
      rw [show (S_z.logSumExp : (Y → ℝ) → ℝ) = fun f ↦ Real.log (∑ y ∈ S_z, Real.exp (f y)) from
        funext (Finset.logSumExp_def S_z)]
      exact Continuous.log (continuous_finsetSum _ fun y _ ↦
        Real.continuous_exp.comp (continuous_apply y)) fun f ↦ (Finset.sum_exp_pos hSz f).ne'
    have hae_lse : (S_z.logSumExp ∘ F) =ᵐ[μ] fun q : EuclideanSpace ℝ (X × Y) ↦
        Real.log (∑ y : Y, (∑ x' : X, q (x', y)) * (m y z).toReal) := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr hμ_marg_pos] with q hq_marg
      rw [Function.comp_apply, Finset.logSumExp_def, ← hS_ext]
      exact congrArg Real.log (Finset.sum_congr rfl fun y hy ↦ by
        dsimp only [F]; rw [Real.exp_add, Real.exp_log (hq_marg y),
          Real.exp_log (Finset.mem_filter.mp hy).2])
    have hjensen_num := (Finset.convexOn_univ_logSumExp hSz).map_integral_le
      hlse_cont.continuousOn isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (integrable_pi_iff.mpr hF_coord) (hnum_int.congr hae_lse.symm)
    change S_z.logSumExp (∫ q, F q ∂μ) ≤ ∫ q, (S_z.logSumExp ∘ F) q ∂μ at hjensen_num
    rw [integral_congr_ae hae_lse] at hjensen_num
    have hlse_mean : S_z.logSumExp (∫ q, F q ∂μ) =
        Real.log (∑ y : Y, Real.exp (∫ q, Real.log (∑ x' : X, q (x', y)) ∂μ) * (m y z).toReal) := by
      rw [Finset.logSumExp_def, ← hS_ext]
      exact congrArg Real.log (Finset.sum_congr rfl fun y hy ↦ by
        rw [hF_mean y, Real.exp_add, Real.exp_log (Finset.mem_filter.mp hy).2])
    rw [hlse_mean] at hjensen_num; linarith

/-- Lower bound for the expected adversary posterior cost under a Dirichlet prior satisfying
`Assump1` and `Assump3`. -/
theorem theorem4_expectedAdPostCost_ge_lowerBound [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h1 : Assump1 pXY) (h3 : Assump3 pXY α)
    (m : DiscreteChannel Y Z) :
    lowerBoundExpectedCost pXY α m ≤ expectedAdPostCost pXY α m := by
  let _ : IsProbabilityMeasure (dirichletAdPriorMeasure α) :=
    isProbabilityMeasure_dirichletAdPriorMeasure_of_assump3 h3
  have hmarg_ex : ∀ y : Y, ∃ x : X, 0 < α (x, y) := fun y ↦ by
    have hmy : margY pXY y ≠ 0 := h1.2 y
    rw [margY_apply] at hmy
    by_contra hnone; push Not at hnone
    exact hmy (Finset.sum_eq_zero fun x _ ↦
      by_contra fun hpx ↦ not_lt.mpr (hnone x) (h3.2 x y hpx))
  have hμ_pos : ∀ x y, pXY (x, y) ≠ 0 →
      ∀ᵐ q ∂dirichletAdPriorMeasure α, 0 < q (x, y) := fun x y hxy ↦ by
    filter_upwards [ProbabilityTheory.ae_pos_of_pos_dirichletNonnegMeasure (a := α)] with q hq
    exact hq (x, y) (h3.2 x y hxy)
  have hμ_marg_pos : ∀ y : Y, ∀ᵐ q ∂dirichletAdPriorMeasure α, 0 < ∑ x : X, q (x, y) :=
    fun y ↦ by
      obtain ⟨x₀, hx₀⟩ := hmarg_ex y
      filter_upwards [ProbabilityTheory.ae_nonneg_dirichletNonnegMeasure (a := α),
        ProbabilityTheory.ae_pos_of_pos_dirichletNonnegMeasure (a := α)] with q hq_nn hq_pos
      exact lt_of_lt_of_le (hq_pos (x₀, y) hx₀)
        (Finset.single_le_sum (f := fun x ↦ q (x, y)) (fun x _ ↦ hq_nn (x, y))
          (Finset.mem_univ x₀))
  have hgen := general_expected_adPostCost_ge_lowerBound pXY m (dirichletAdPriorMeasure α)
    ProbabilityTheory.ae_nonneg_dirichletNonnegMeasure
    ProbabilityTheory.ae_sum_eq_one_dirichletNonnegMeasure hμ_pos hμ_marg_pos
    (fun x y hxy ↦ integrable_log_eval_dirichletAdPriorMeasure h3.1 (h3.2 x y hxy))
    (fun y ↦ integrable_log_margY_dirichletAdPriorMeasure h3.1 (hmarg_ex y))
  have hbound_eq : (∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
      (Real.log (∑ y : Y, Real.exp (∫ q, Real.log (∑ x' : X, q (x', y))
          ∂dirichletAdPriorMeasure α) * (m y z).toReal) -
        Real.log (∑ y : Y, (∫ q, q (x, y) ∂dirichletAdPriorMeasure α) * (m y z).toReal))) =
      lowerBoundExpectedCost pXY α m := by
    rw [lowerBoundExpectedCost_def]
    simp_rw [integral_log_margY_dirichletAdPriorMeasure h3.1 (hmarg_ex _),
      ← lowerBoundMargWeight_of_pos (αMargY_pos h1 h3 _) (αTotal_pos_of_assump3 h3),
      integral_eval_dirichletAdPriorMeasure h3.1 (exists_pos_of_assump3 h3)]
  rw [hbound_eq, ← expectedAdPostCost_def] at hgen
  exact hgen

/-- As total concentration scales to infinity along `c ↦ c * (phatXY ·).toReal`, the lower bound
`lowerBoundExpectedCost` converges to the known-prior adversary posterior cost
`adPostCostReal pXY phatXY m`. -/
theorem remark3_tendsto_lowerBoundExpectedCost_atTop [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (m : DiscreteChannel Y Z) :
    Tendsto (fun c : ℝ ↦ lowerBoundExpectedCost pXY (fun xy ↦ c * (phatXY xy).toReal) m)
      atTop (𝓝 (adPostCostReal pXY phatXY m)) := by
  have h2a : Assump2a phatXY := (assump2c_implies_assump2a_and_assump2b h1 h2c).1
  have hw_nn : ∀ y : Y, 0 ≤ (margY phatXY y).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hw_pos : ∀ y : Y, 0 < (margY phatXY y).toReal := (assump2a_iff phatXY).mp h2a
  have hw_sum : ∑ y : Y, (margY phatXY y).toReal = 1 := (margY phatXY).sum_toReal_eq_one
  have hαMarg_eq : ∀ (c : ℝ) (y : Y),
      αMargY (fun xy ↦ c * (phatXY xy).toReal) y = c * (margY phatXY y).toReal := fun c y ↦ by
    rw [αMargY_def, toReal_margY_apply, Finset.mul_sum]
  have hαTot_eq : ∀ c : ℝ, αTotal (fun xy ↦ c * (phatXY xy).toReal) = c := fun c ↦ by
    rw [αTotal_def, ← Finset.mul_sum, phatXY.sum_toReal_eq_one, mul_one]
  have hexp_tendsto : ∀ y : Y, Tendsto (fun c : ℝ ↦
      lowerBoundMargWeight (fun xy ↦ c * (phatXY xy).toReal) y)
      atTop (𝓝 (margY phatXY y).toReal) := fun y ↦ by
    have ht := ProbabilityTheory.tendsto_integral_log_eval_dirichletNonnegMeasure_atTop
      hw_nn (hw_pos y)
    rw [hw_sum, div_one] at ht
    have hdig : Tendsto (fun c : ℝ ↦
        Real.digamma (αMargY (fun xy ↦ c * (phatXY xy).toReal) y) -
          Real.digamma (αTotal (fun xy ↦ c * (phatXY xy).toReal)))
        atTop (𝓝 (Real.log (margY phatXY y).toReal)) := by
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [ProbabilityTheory.integral_log_eval_dirichletNonnegMeasure
          (fun y' ↦ mul_nonneg hc.le (hw_nn y')) (mul_pos hc (hw_pos y)),
        ← Finset.mul_sum, hw_sum, mul_one, hαMarg_eq c y, hαTot_eq c]
    have h := (Real.continuous_exp.tendsto _).comp hdig
    rw [Function.comp_def, Real.exp_log (hw_pos y)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    refine (lowerBoundMargWeight_of_pos ?_ ?_).symm
    · rw [hαMarg_eq c y]; exact mul_pos hc (hw_pos y)
    · rw [hαTot_eq c]; exact hc
  rw [adPostCostReal_def]
  simp_rw [lowerBoundExpectedCost_def]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_finsetSum Finset.univ fun z _ ↦ ?_
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
    have hhat₀_pos : 0 < (phatXY (x, y₀)).toReal :=
      ENNReal.toReal_pos (h2c x y₀ hpx₀) (phatXY.apply_ne_top (x, y₀))
    have hm₀_pos : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
    have hxz_hat_pos : 0 < (jointXZ phatXY m (x, z)).toReal := by
      rw [toReal_jointXZ_apply]
      exact lt_of_lt_of_le (mul_pos hhat₀_pos hm₀_pos)
        (Finset.single_le_sum (f := fun y ↦ (phatXY (x, y)).toReal * (m y z).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
    have hz_hat_pos : 0 < (margZ phatXY m z).toReal := by
      rw [toReal_margZ_apply]
      exact lt_of_lt_of_le (mul_pos (hw_pos y₀) hm₀_pos)
        (Finset.single_le_sum (f := fun y ↦ (margY phatXY y).toReal * (m y z).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ y₀))
    have hsum_tendsto : Tendsto (fun c : ℝ ↦
        ∑ y : Y, lowerBoundMargWeight (fun xy ↦ c * (phatXY xy).toReal) y * (m y z).toReal)
        atTop (𝓝 (margZ phatXY m z).toReal) := by
      rw [toReal_margZ_apply]
      exact tendsto_finsetSum Finset.univ fun y _ ↦ (hexp_tendsto y).mul_const _
    have hlog1_tendsto : Tendsto (fun c : ℝ ↦ Real.log (∑ y : Y,
        lowerBoundMargWeight (fun xy ↦ c * (phatXY xy).toReal) y * (m y z).toReal))
        atTop (𝓝 (Real.log (margZ phatXY m z).toReal)) :=
      (Real.continuousAt_log hz_hat_pos.ne').tendsto.comp hsum_tendsto
    have hlog2_tendsto : Tendsto (fun c : ℝ ↦
        Real.log (∑ y : Y, (c * (phatXY (x, y)).toReal /
          αTotal (fun xy ↦ c * (phatXY xy).toReal)) * (m y z).toReal))
        atTop (𝓝 (Real.log (jointXZ phatXY m (x, z)).toReal)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [hαTot_eq c, toReal_jointXZ_apply]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_div_cancel_left₀ _ hc.ne']
    have hdiff := hlog1_tendsto.sub hlog2_tendsto
    rw [← Real.log_div hz_hat_pos.ne' hxz_hat_pos.ne'] at hdiff
    exact tendsto_const_nhds.mul hdiff

/-- First convex term in the difference-of-convex decomposition of `-lowerBoundExpectedCost`. -/
def lowerBoundDCFirst [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
    Real.log ((jointXZ pXY m (x, z)).toReal / (∑ y : Y, lowerBoundMargWeight α y * (m y z).toReal))

/-- Definitional unfolding of `lowerBoundDCFirst`. -/
lemma lowerBoundDCFirst_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    lowerBoundDCFirst pXY α m =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((jointXZ pXY m (x, z)).toReal /
          (∑ y : Y, lowerBoundMargWeight α y * (m y z).toReal)) := rfl

/-- Second convex term in the difference-of-convex decomposition of `-lowerBoundExpectedCost`. -/
def lowerBoundDCSecond [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
    Real.log ((jointXZ pXY m (x, z)).toReal /
      (∑ y : Y, (α (x, y) / αTotal α) * (m y z).toReal))

/-- Definitional unfolding of `lowerBoundDCSecond`. -/
lemma lowerBoundDCSecond_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    lowerBoundDCSecond pXY α m =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((jointXZ pXY m (x, z)).toReal /
          (∑ y : Y, (α (x, y) / αTotal α) * (m y z).toReal)) := rfl

/-- Under `Assump3 pXY α`, `-lowerBoundExpectedCost pXY α m` decomposes as
`lowerBoundDCFirst pXY α m - lowerBoundDCSecond pXY α m`. -/
theorem neg_lowerBoundExpectedCost_eq_dc [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) (m : DiscreteChannel Y Z) :
    -lowerBoundExpectedCost pXY α m = lowerBoundDCFirst pXY α m - lowerBoundDCSecond pXY α m := by
  have hαTot : 0 < αTotal α := αTotal_pos_of_assump3 h3
  rw [lowerBoundExpectedCost_def, lowerBoundDCFirst_def, lowerBoundDCSecond_def,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · obtain ⟨y₀, hpx₀, hmy₀⟩ := exists_pos_of_jointXZ_ne_zero hxz
    have hm₀ : 0 < (m y₀ z).toReal := ENNReal.toReal_pos hmy₀ ((m y₀).apply_ne_top z)
    have hxz_pos : 0 < (jointXZ pXY m (x, z)).toReal :=
      ENNReal.toReal_pos hxz ((jointXZ pXY m).apply_ne_top (x, z))
    have hb1_pos : 0 < ∑ y : Y, lowerBoundMargWeight α y * (m y z).toReal :=
      Finset.sum_pos' (f := fun y ↦ lowerBoundMargWeight α y * (m y z).toReal)
        (fun y _ ↦ mul_nonneg (lowerBoundMargWeight_nonneg α y) ENNReal.toReal_nonneg)
        ⟨y₀, Finset.mem_univ y₀, mul_pos (lowerBoundMargWeight_pos_of_assump3 h3 hpx₀) hm₀⟩
    have hb2_pos : 0 < ∑ y : Y, (α (x, y) / αTotal α) * (m y z).toReal :=
      Finset.sum_pos' (f := fun y ↦ (α (x, y) / αTotal α) * (m y z).toReal)
        (fun y _ ↦ mul_nonneg (div_nonneg (h3.1 (x, y)) hαTot.le) ENNReal.toReal_nonneg)
        ⟨y₀, Finset.mem_univ y₀, mul_pos (div_pos (h3.2 x y₀ hpx₀) hαTot) hm₀⟩
    rw [Real.log_div hxz_pos.ne' hb1_pos.ne', Real.log_div hxz_pos.ne' hb2_pos.ne']
    ring

/-- Matrix-variable form of `lowerBoundDCFirst` on `M : Y → Z → ℝ`. -/
def lowerBoundDCFirstMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ z : Z, (∑ y : Y, (pXY (x, y)).toReal * M y z) *
    Real.log ((∑ y : Y, (pXY (x, y)).toReal * M y z) /
      (∑ y : Y, lowerBoundMargWeight α y * M y z))

/-- Definitional unfolding of `lowerBoundDCFirstMatrix`. -/
lemma lowerBoundDCFirstMatrix_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) :
    lowerBoundDCFirstMatrix pXY α M =
      ∑ x : X, ∑ z : Z, (∑ y : Y, (pXY (x, y)).toReal * M y z) *
        Real.log ((∑ y : Y, (pXY (x, y)).toReal * M y z) /
          (∑ y : Y, lowerBoundMargWeight α y * M y z)) := rfl

/-- Matrix-variable form of `lowerBoundDCSecond` on `M : Y → Z → ℝ`. -/
def lowerBoundDCSecondMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ z : Z, (∑ y : Y, (pXY (x, y)).toReal * M y z) *
    Real.log ((∑ y : Y, (pXY (x, y)).toReal * M y z) /
      (∑ y : Y, (α (x, y) / αTotal α) * M y z))

/-- Definitional unfolding of `lowerBoundDCSecondMatrix`. -/
lemma lowerBoundDCSecondMatrix_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) :
    lowerBoundDCSecondMatrix pXY α M =
      ∑ x : X, ∑ z : Z, (∑ y : Y, (pXY (x, y)).toReal * M y z) *
        Real.log ((∑ y : Y, (pXY (x, y)).toReal * M y z) /
          (∑ y : Y, (α (x, y) / αTotal α) * M y z)) := rfl

/-- Matrix representation of `lowerBoundDCFirst pXY α m`. -/
theorem lowerBoundDCFirst_eq_matrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    lowerBoundDCFirst pXY α m = lowerBoundDCFirstMatrix pXY α (fun y z ↦ (m y z).toReal) := by
  rw [lowerBoundDCFirst_def, lowerBoundDCFirstMatrix_def]; simp_rw [toReal_jointXZ_apply]

/-- Evaluation of `lowerBoundDCFirst` on `channelOfMatrix M hM`. -/
theorem lowerBoundDCFirst_channelOfMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M) :
    lowerBoundDCFirst pXY α (channelOfMatrix M hM) = lowerBoundDCFirstMatrix pXY α M := by
  rw [lowerBoundDCFirst_eq_matrix]; simp_rw [toReal_channelOfMatrix_apply]

/-- Matrix representation of `lowerBoundDCSecond pXY α m`. -/
theorem lowerBoundDCSecond_eq_matrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (m : DiscreteChannel Y Z) :
    lowerBoundDCSecond pXY α m = lowerBoundDCSecondMatrix pXY α (fun y z ↦ (m y z).toReal) := by
  rw [lowerBoundDCSecond_def, lowerBoundDCSecondMatrix_def]; simp_rw [toReal_jointXZ_apply]

/-- Evaluation of `lowerBoundDCSecond` on `channelOfMatrix M hM`. -/
theorem lowerBoundDCSecond_channelOfMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M) :
    lowerBoundDCSecond pXY α (channelOfMatrix M hM) = lowerBoundDCSecondMatrix pXY α M := by
  rw [lowerBoundDCSecond_eq_matrix]; simp_rw [toReal_channelOfMatrix_apply]

private lemma convex_nonneg_matrix {Y Z : Type*} :
    Convex ℝ {M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z} :=
  fun _ h₁ _ h₂ _ _ ht hs _ y z ↦ add_nonneg (mul_nonneg ht (h₁ y z)) (mul_nonneg hs (h₂ y z))

private lemma convex_isSimplexRowMatrix {Y Z : Type*} [Fintype Z] :
    Convex ℝ {M : Y → Z → ℝ | IsSimplexRowMatrix M} := fun _ h₁ _ h₂ _ _ ht hs hts ↦ by
  refine ⟨fun y z ↦ add_nonneg (mul_nonneg ht (h₁.1 y z)) (mul_nonneg hs (h₂.1 y z)), fun y ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁.2 y, h₂.2 y, mul_one, hts]

private lemma channelMix_toReal_eq {Y Z : Type*} {a b : ℝ≥0} (hab : a + b = 1)
    (m₁ m₂ : DiscreteChannel Y Z) :
    (fun y z ↦ (channelMix hab m₁ m₂ y z).toReal) =
      (a : ℝ) • (fun y z ↦ (m₁ y z).toReal) + (b : ℝ) • (fun y z ↦ (m₂ y z).toReal) := by
  ext y z
  rw [channelMix_apply, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₁ y).apply_ne_top z))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₂ y).apply_ne_top z)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  rfl

private lemma fin2_sum_filter_pos {b : Fin 2 → ℝ} (hb : ∀ i, 0 ≤ b i)
    (f : Fin 2 → ℝ) (hf : ∀ i, b i = 0 → f i = 0) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 < b i), f i = f 0 + f 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  congr 1 <;> split_ifs with hi <;>
    first | rfl | exact (hf _ (le_antisymm (not_lt.mp hi) (hb _))).symm

private lemma perspective_log_div_convex_comb [Fintype Y] {u v : Y → ℝ}
    (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y) (huv : ∀ y, u y ≠ 0 → 0 < v y)
    {r₁ r₂ : Y → ℝ} (hr₁ : ∀ y, 0 ≤ r₁ y) (hr₂ : ∀ y, 0 ≤ r₂ y)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∑ y : Y, u y * (t * r₁ y + s * r₂ y)) *
        Real.log ((∑ y : Y, u y * (t * r₁ y + s * r₂ y)) /
          (∑ y : Y, v y * (t * r₁ y + s * r₂ y))) ≤
      t * ((∑ y : Y, u y * r₁ y) * Real.log ((∑ y : Y, u y * r₁ y) / (∑ y : Y, v y * r₁ y))) +
        s * ((∑ y : Y, u y * r₂ y) * Real.log ((∑ y : Y, u y * r₂ y) / (∑ y : Y, v y * r₂ y))) := by
  classical
  let A₁ : ℝ := ∑ y : Y, u y * r₁ y
  let A₂ : ℝ := ∑ y : Y, u y * r₂ y
  let B₁ : ℝ := ∑ y : Y, v y * r₁ y
  let B₂ : ℝ := ∑ y : Y, v y * r₂ y
  have hB_zero : ∀ {r : Y → ℝ}, (∀ y, 0 ≤ r y) → ∑ y : Y, v y * r y = 0 →
      ∑ y : Y, u y * r y = 0 := fun hr hB ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      fun y _ ↦ mul_nonneg (hv_nn y) (hr y)).mp hB
    exact Finset.sum_eq_zero fun y hy ↦ by
      by_cases huy : u y = 0
      · simp [huy]
      · simp [(mul_eq_zero.mp (hterm y hy)).resolve_left (huv y huy).ne']
  let a : Fin 2 → ℝ := ![t * A₁, s * A₂]
  let b : Fin 2 → ℝ := ![t * B₁, s * B₂]
  have ha_nn : ∀ i : Fin 2, 0 ≤ a i := fun i ↦ by
    fin_cases i
    · exact mul_nonneg ht (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hu_nn _) (hr₁ _))
    · exact mul_nonneg hs (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hu_nn _) (hr₂ _))
  have hb_nn : ∀ i : Fin 2, 0 ≤ b i := fun i ↦ by
    fin_cases i
    · exact mul_nonneg ht (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hv_nn _) (hr₁ _))
    · exact mul_nonneg hs (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hv_nn _) (hr₂ _))
  have hb_zero : ∀ i : Fin 2, b i = 0 → a i = 0 := fun i hi ↦ by
    fin_cases i <;> rcases mul_eq_zero.mp hi with h0 | hB <;>
      first | simp [a, h0] | simp [a, A₁, hB_zero hr₁ hB] | simp [a, A₂, hB_zero hr₂ hB]
  have hsumA_eq : ∑ y : Y, u y * (t * r₁ y + s * r₂ y) = a 0 + a 1 := by
    simp_rw [mul_add, mul_left_comm (u _), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [a, A₁, A₂]
  have hsumB_eq : ∑ y : Y, v y * (t * r₁ y + s * r₂ y) = b 0 + b 1 := by
    simp_rw [mul_add, mul_left_comm (v _), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [b, B₁, B₂]
  have hterm0 : a 0 * Real.log (a 0 / b 0) = t * (A₁ * Real.log (A₁ / B₁)) := by
    rcases ht.eq_or_lt with rfl | h
    · simp [a]
    · simp [a, b, mul_div_mul_left _ _ h.ne', mul_assoc]
  have hterm1 : a 1 * Real.log (a 1 / b 1) = s * (A₂ * Real.log (A₂ / B₂)) := by
    rcases hs.eq_or_lt with rfl | h
    · simp [a]
    · simp [a, b, mul_div_mul_left _ _ h.ne', mul_assoc]
  rw [hsumA_eq, hsumB_eq, ← hterm0, ← hterm1]
  let S : Finset (Fin 2) := Finset.univ.filter (fun i : Fin 2 ↦ 0 < b i)
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hnot : ∀ i : Fin 2, b i = 0 := fun i ↦ le_antisymm (not_lt.mp fun hi ↦
      Finset.notMem_empty i (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) (hb_nn i)
    simp [hb_zero 0 (hnot 0), hb_zero 1 (hnot 1)]
  · rw [← fin2_sum_filter_pos hb_nn a hb_zero, ← fin2_sum_filter_pos hb_nn b (fun _ h ↦ h),
      ← fin2_sum_filter_pos hb_nn (fun i ↦ a i * Real.log (a i / b i))
        (fun i hi ↦ by simp [hb_zero i hi])]
    exact InformationTheory.sum_mul_log_div_le hS (fun i _ ↦ ha_nn i)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)

/-- Convexity of `lowerBoundDCFirstMatrix pXY α` on the nonnegative matrix cone
`{M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z}` under `Assump3 pXY α`. -/
theorem convexOn_lowerBoundDCFirst_nonneg [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    ConvexOn ℝ {M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z} (lowerBoundDCFirstMatrix pXY α) := by
  refine ⟨convex_nonneg_matrix, fun M₁ h₁ M₂ h₂ t s ht hs _ ↦ ?_⟩
  simp only [lowerBoundDCFirstMatrix_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    perspective_log_div_convex_comb
      (u := fun y ↦ (pXY (x, y)).toReal) (v := fun y ↦ lowerBoundMargWeight α y)
      (fun _ ↦ ENNReal.toReal_nonneg) (lowerBoundMargWeight_nonneg α)
      (fun y huy ↦ lowerBoundMargWeight_pos_of_assump3 h3 (ENNReal.toReal_ne_zero.mp huy).1)
      (fun y ↦ h₁ y z) (fun y ↦ h₂ y z) ht hs

/-- Convexity of `lowerBoundDCFirstMatrix pXY α` on the simplex-row matrix polytope
`{M : Y → Z → ℝ | IsSimplexRowMatrix M}` under `Assump3 pXY α`. -/
theorem convexOn_lowerBoundDCFirst [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    ConvexOn ℝ {M : Y → Z → ℝ | IsSimplexRowMatrix M} (lowerBoundDCFirstMatrix pXY α) :=
  (convexOn_lowerBoundDCFirst_nonneg h3).subset (fun _ h ↦ h.1) convex_isSimplexRowMatrix

/-- Channel-mixture convexity of `lowerBoundDCFirst` under `Assump3 pXY α`. -/
theorem lowerBoundDCFirst_channelMix_le [Fintype X] [Fintype Y] [Fintype Z]
    {a b : ℝ≥0} (hab : a + b = 1) {pXY : PMF (X × Y)} {α : X × Y → ℝ}
    (h3 : Assump3 pXY α) (m₁ m₂ : DiscreteChannel Y Z) :
    lowerBoundDCFirst pXY α (channelMix hab m₁ m₂) ≤
      (a : ℝ) * lowerBoundDCFirst pXY α m₁ + (b : ℝ) * lowerBoundDCFirst pXY α m₂ := by
  rw [lowerBoundDCFirst_eq_matrix, lowerBoundDCFirst_eq_matrix, lowerBoundDCFirst_eq_matrix,
    channelMix_toReal_eq hab m₁ m₂]
  exact (convexOn_lowerBoundDCFirst h3).2
    (isSimplexRowMatrix_channelMatrix m₁) (isSimplexRowMatrix_channelMatrix m₂)
    a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)

/-- Convexity of `lowerBoundDCSecondMatrix pXY α` on the nonnegative matrix cone
`{M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z}` under `Assump3 pXY α`. -/
theorem convexOn_lowerBoundDCSecond_nonneg [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    ConvexOn ℝ {M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z} (lowerBoundDCSecondMatrix pXY α) := by
  have hαTot : 0 < αTotal α := αTotal_pos_of_assump3 h3
  refine ⟨convex_nonneg_matrix, fun M₁ h₁ M₂ h₂ t s ht hs _ ↦ ?_⟩
  simp only [lowerBoundDCSecondMatrix_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    perspective_log_div_convex_comb
      (u := fun y ↦ (pXY (x, y)).toReal) (v := fun y ↦ α (x, y) / αTotal α)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun y ↦ div_nonneg (h3.1 (x, y)) hαTot.le)
      (fun y huy ↦ div_pos (h3.2 x y (ENNReal.toReal_ne_zero.mp huy).1) hαTot)
      (fun y ↦ h₁ y z) (fun y ↦ h₂ y z) ht hs

/-- Convexity of `lowerBoundDCSecondMatrix pXY α` on the simplex-row matrix polytope
`{M : Y → Z → ℝ | IsSimplexRowMatrix M}` under `Assump3 pXY α`. -/
theorem convexOn_lowerBoundDCSecond [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α) :
    ConvexOn ℝ {M : Y → Z → ℝ | IsSimplexRowMatrix M} (lowerBoundDCSecondMatrix pXY α) :=
  (convexOn_lowerBoundDCSecond_nonneg h3).subset (fun _ h ↦ h.1) convex_isSimplexRowMatrix

/-- Channel-mixture convexity of `lowerBoundDCSecond` under `Assump3 pXY α`. -/
theorem lowerBoundDCSecond_channelMix_le [Fintype X] [Fintype Y] [Fintype Z]
    {a b : ℝ≥0} (hab : a + b = 1) {pXY : PMF (X × Y)} {α : X × Y → ℝ}
    (h3 : Assump3 pXY α) (m₁ m₂ : DiscreteChannel Y Z) :
    lowerBoundDCSecond pXY α (channelMix hab m₁ m₂) ≤
      (a : ℝ) * lowerBoundDCSecond pXY α m₁ + (b : ℝ) * lowerBoundDCSecond pXY α m₂ := by
  rw [lowerBoundDCSecond_eq_matrix, lowerBoundDCSecond_eq_matrix, lowerBoundDCSecond_eq_matrix,
    channelMix_toReal_eq hab m₁ m₂]
  exact (convexOn_lowerBoundDCSecond h3).2
    (isSimplexRowMatrix_channelMatrix m₁) (isSimplexRowMatrix_channelMatrix m₂)
    a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)

/-- Optimality predicate for maximizing the lower bound `lowerBoundExpectedCost pXY α` over
feasible privacy mappings satisfying `IsFeasibleMapping pXY d δ`. -/
def IsProblem3Optimal [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (d : Y → Z → ℝ) (δ : ℝ)
    (m₀ : DiscreteChannel Y Z) : Prop :=
  IsFeasibleMapping pXY d δ m₀ ∧
    ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
      lowerBoundExpectedCost pXY α m ≤ lowerBoundExpectedCost pXY α m₀

/-- Definitional unfolding of `IsProblem3Optimal`. -/
lemma isProblem3Optimal_def [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (α : X × Y → ℝ) (d : Y → Z → ℝ) (δ : ℝ)
    (m₀ : DiscreteChannel Y Z) :
    IsProblem3Optimal pXY α d δ m₀ ↔
      IsFeasibleMapping pXY d δ m₀ ∧
        ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
          lowerBoundExpectedCost pXY α m ≤ lowerBoundExpectedCost pXY α m₀ := Iff.rfl

private lemma continuousOn_mul_log_of_le_mul {E : Type*} [TopologicalSpace E] {K : Set E}
    {A B : E → ℝ} (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hA_nn : ∀ M ∈ K, 0 ≤ A M) (hB_nn : ∀ M ∈ K, 0 ≤ B M)
    {C : ℝ} (hAB : ∀ M ∈ K, A M ≤ C * B M) :
    ContinuousOn (fun M ↦ A M * Real.log (B M)) K := by
  intro M₀ hM₀
  by_cases hB₀ : 0 < B M₀
  · exact (hA M₀ hM₀).mul ((hB M₀ hM₀).log hB₀.ne')
  · have hB₀_eq : B M₀ = 0 := le_antisymm (not_lt.mp hB₀) (hB_nn M₀ hM₀)
    have hA₀_eq : A M₀ = 0 :=
      le_antisymm ((hAB M₀ hM₀).trans_eq (by rw [hB₀_eq, mul_zero])) (hA_nn M₀ hM₀)
    have hB_tend : Tendsto B (𝓝[K] M₀) (𝓝 0) := by
      simpa [ContinuousWithinAt, hB₀_eq] using hB M₀ hM₀
    have hmul_log_tendsto : Tendsto (fun M ↦ C * |B M * Real.log (B M)|) (𝓝[K] M₀) (𝓝 0) := by
      simpa using ((Real.continuous_mul_log.abs.tendsto 0).comp hB_tend).const_mul C
    rw [ContinuousWithinAt, hA₀_eq, zero_mul]
    refine squeeze_zero_norm' ?_ hmul_log_tendsto
    filter_upwards [self_mem_nhdsWithin] with M hMK
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA_nn M hMK)]
    rcases (hB_nn M hMK).eq_or_lt with hBM | hBM
    · have hAM : A M = 0 :=
        le_antisymm ((hAB M hMK).trans_eq (by rw [← hBM, mul_zero])) (hA_nn M hMK)
      simp [hAM, ← hBM]
    · calc A M * |Real.log (B M)|
          ≤ (C * B M) * |Real.log (B M)| :=
            mul_le_mul_of_nonneg_right (hAB M hMK) (abs_nonneg _)
        _ = C * |B M * Real.log (B M)| := by rw [mul_assoc, abs_mul, abs_of_pos hBM]

private lemma linear_sum_le_mul_of_nonneg [Fintype Y] {u v : Y → ℝ}
    (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y) (huv : ∀ y, 0 < u y → 0 < v y) :
    ∃ C : ℝ, ∀ r : Y → ℝ, (∀ y, 0 ≤ r y) → ∑ y : Y, u y * r y ≤ C * ∑ y : Y, v y * r y := by
  classical
  let s : Finset Y := Finset.univ.filter (fun y : Y ↦ 0 < u y)
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨0, fun r _ ↦ by
      rw [zero_mul]; exact le_of_eq (Finset.sum_eq_zero fun y _ ↦ by
        simp [le_antisymm (not_lt.mp fun h ↦ Finset.notMem_empty y
          (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hu_nn y)])⟩
  · let C : ℝ := s.sup' hs (fun y ↦ u y / v y)
    have hC_nn : 0 ≤ C := by
      obtain ⟨y₀, hy₀⟩ := hs
      exact le_trans (div_nonneg (hu_nn y₀) (hv_nn y₀)) (Finset.le_sup' (fun y ↦ u y / v y) hy₀)
    refine ⟨C, fun r hr ↦ ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases huy : 0 < u y
    · have hle : u y ≤ C * v y :=
        (div_le_iff₀ (huv y huy)).mp
          (Finset.le_sup' (fun y' ↦ u y' / v y') (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle (hr y)
    · rw [le_antisymm (not_lt.mp huy) (hu_nn y), zero_mul]
      exact mul_nonneg hC_nn (mul_nonneg (hv_nn y) (hr y))

/-- Under `Assump3 pXY α` (and guarded `lowerBoundMargWeight`), and a valid distortion `(ι, d)`
with tolerance `δ ≥ 0`, there exists a feasible privacy mapping maximizing
`lowerBoundExpectedCost pXY α`. -/
theorem exists_problem3_optimal [Fintype X] [Fintype Y] [Fintype Z]
    {pXY : PMF (X × Y)} {α : X × Y → ℝ} (h3 : Assump3 pXY α)
    {ι : Y ↪ Z} {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ m₀ : DiscreteChannel Y Z, IsProblem3Optimal pXY α d δ m₀ := by
  have hαTot : 0 < αTotal α := αTotal_pos_of_assump3 h3
  let K : Set (Y → Z → ℝ) :=
    {M : Y → Z → ℝ | IsSimplexRowMatrix M ∧
      (∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z) ≤ δ}
  have hK_eq : K = (⋂ y : Y, ⋂ z : Z, {M : Y → Z → ℝ | 0 ≤ M y z}) ∩
      (⋂ y : Y, {M : Y → Z → ℝ | ∑ z : Z, M y z = 1}) ∩
      {M : Y → Z → ℝ | (∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z) ≤ δ} := by
    ext M; simp [K, isSimplexRowMatrix_def, and_assoc]
  have heval_cont : ∀ y z, Continuous (fun M : Y → Z → ℝ ↦ M y z) := fun y z ↦
    (continuous_apply z).comp (continuous_apply y)
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    refine ((isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_le continuous_const (heval_cont y z)).inter
      (isClosed_iInter fun y ↦ isClosed_eq
        (continuous_finsetSum _ fun z _ ↦ heval_cont y z) continuous_const)).inter ?_
    exact isClosed_le (continuous_finsetSum _ fun y _ ↦ continuous_finsetSum _ fun z _ ↦
      (continuous_const.mul (heval_cont y z)).mul continuous_const) continuous_const
  have hK_sub : K ⊆ Set.Icc (0 : Y → Z → ℝ) 1 := fun M hM ↦
    ⟨hM.1.1, fun y z ↦ (Finset.single_le_sum (f := fun z' ↦ M y z')
      (fun z' _ ↦ hM.1.1 y z') (Finset.mem_univ z)).trans_eq (hM.1.2 y)⟩
  have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed hK_sub
  let M_id : Y → Z → ℝ := fun y z ↦ channelMatrix (identityChannel ι) y z
  have hM_id : M_id ∈ K := by
    refine ⟨isSimplexRowMatrix_channelMatrix _, ?_⟩
    have hid := identityChannel_isFeasible pXY hd hδ
    rw [isFeasibleMapping_def, expectedDistortion_def] at hid
    simpa only [M_id, channelMatrix_apply] using hid
  let Φ : (Y → Z → ℝ) → ℝ := fun M ↦
    ∑ x : X, ∑ z : Z, (∑ y : Y, (pXY (x, y)).toReal * M y z) *
      (Real.log (∑ y : Y, lowerBoundMargWeight α y * M y z) -
        Real.log (∑ y : Y, (α (x, y) / αTotal α) * M y z))
  have hΦ_cont : ContinuousOn Φ K := by
    dsimp only [Φ]
    refine continuousOn_finsetSum Finset.univ fun x _ ↦
      continuousOn_finsetSum Finset.univ fun z _ ↦ ?_
    have hlin_term : ∀ w : Y → ℝ, (∀ y, 0 ≤ w y) → (∀ y, 0 < (pXY (x, y)).toReal → 0 < w y) →
        ContinuousOn (fun M : Y → Z → ℝ ↦
          (∑ y : Y, (pXY (x, y)).toReal * M y z) * Real.log (∑ y : Y, w y * M y z)) K :=
      fun w hw_nn hw_pos ↦ by
        obtain ⟨C, hC⟩ := linear_sum_le_mul_of_nonneg (u := fun y ↦ (pXY (x, y)).toReal)
          (fun _ ↦ ENNReal.toReal_nonneg) hw_nn hw_pos
        exact continuousOn_mul_log_of_le_mul
          (continuous_finsetSum _ fun y _ ↦ continuous_const.mul (heval_cont y z)).continuousOn
          (continuous_finsetSum _ fun y _ ↦ continuous_const.mul (heval_cont y z)).continuousOn
          (fun M hM ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM.1.1 y z))
          (fun M hM ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw_nn y) (hM.1.1 y z))
          (fun M hM ↦ hC (fun y ↦ M y z) (fun y ↦ hM.1.1 y z))
    have ht1 := hlin_term (lowerBoundMargWeight α) (lowerBoundMargWeight_nonneg α)
      (fun y huy ↦ lowerBoundMargWeight_pos_of_assump3 h3 (ENNReal.toReal_ne_zero.mp huy.ne').1)
    have ht2 := hlin_term (fun y ↦ α (x, y) / αTotal α)
      (fun y ↦ div_nonneg (h3.1 (x, y)) hαTot.le)
      (fun y huy ↦ div_pos (h3.2 x y (ENNReal.toReal_ne_zero.mp huy.ne').1) hαTot)
    exact (ht1.sub ht2).congr fun _ _ ↦ by simp only [Pi.sub_apply, mul_sub]
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := hK_comp.exists_isMaxOn ⟨M_id, hM_id⟩ hΦ_cont
  have hΦ_eq (m : DiscreteChannel Y Z) :
      Φ (fun y z ↦ (m y z).toReal) = lowerBoundExpectedCost pXY α m := by
    dsimp only [Φ]; rw [lowerBoundExpectedCost_def]; simp_rw [toReal_jointXZ_apply]
  refine ⟨channelOfMatrix M₀ hM₀_mem.1, ?_, fun m hm ↦ ?_⟩
  · rw [isFeasibleMapping_def, expectedDistortion_def]
    simpa only [toReal_channelOfMatrix_apply] using hM₀_mem.2
  · rw [isFeasibleMapping_def, expectedDistortion_def] at hm
    rw [← hΦ_eq m, show lowerBoundExpectedCost pXY α (channelOfMatrix M₀ hM₀_mem.1) = Φ M₀ by
      rw [← hΦ_eq]; simp_rw [toReal_channelOfMatrix_apply]]
    exact hM₀_max ⟨isSimplexRowMatrix_channelMatrix m, hm⟩

end LowerBoundAndDC

/-! ### Section 6.3: Census Dirichlet Instantiation and Degenerate-Boundary Witness -/

section CensusAndWitnesses

/-- Any finite integer count table `counts : X × Y → ℕ` with positive total count and scale `ν > 0`
automatically satisfies `Assump3` for `pXY := pmfOfCounts counts hpos` and
`α := fun xy ↦ ν * (counts xy : ℝ)`, even when some `counts xy = 0`. -/
theorem assump3_pmfOfCounts_smul {X Y : Type*} [Fintype X] [Fintype Y]
    (counts : X × Y → ℕ) (hpos : 0 < ∑ xy : X × Y, counts xy) {ν : ℝ} (hν : 0 < ν) :
    Assump3 (pmfOfCounts counts hpos) (fun xy ↦ ν * (counts xy : ℝ)) := by
  refine ⟨fun xy ↦ mul_nonneg hν.le (Nat.cast_nonneg _), fun x y hxy ↦ ?_⟩
  rw [pmfOfCounts_apply] at hxy
  exact mul_pos hν (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hxy (by simp [h0])))

/-- Census Dirichlet parameter assumption: for any census count table
`counts : CensusPrivate × CensusPublic → ℕ` with `0 < ∑ xy, counts xy` and scale `ν > 0`,
`Assump3 (pmfOfCounts counts hpos) (fun xy ↦ ν * (counts xy : ℝ))` holds automatically. -/
theorem census_assump3 (counts : CensusPrivate × CensusPublic → ℕ)
    (hpos : 0 < ∑ xy : CensusPrivate × CensusPublic, counts xy) {ν : ℝ} (hν : 0 < ν) :
    Assump3 (pmfOfCounts counts hpos) (fun xy ↦ ν * (counts xy : ℝ)) :=
  assump3_pmfOfCounts_smul counts hpos hν

/-- Under the census Dirichlet prior `α xy = ν * counts xy`, the expected joint belief equals the
empirical census distribution `pmfOfCounts counts hpos`. -/
theorem integral_eval_census_dirichlet (counts : CensusPrivate × CensusPublic → ℕ)
    (hpos : 0 < ∑ xy : CensusPrivate × CensusPublic, counts xy) {ν : ℝ} (hν : 0 < ν)
    (x : CensusPrivate) (y : CensusPublic) :
    ∫ q : EuclideanSpace ℝ (CensusPrivate × CensusPublic), q (x, y)
        ∂dirichletAdPriorMeasure (fun xy ↦ ν * (counts xy : ℝ)) =
      (pmfOfCounts counts hpos (x, y)).toReal := by
  have h3 := census_assump3 counts hpos hν
  rw [integral_eval_dirichletAdPriorMeasure h3.1 (exists_pos_of_assump3 h3) x y,
    αTotal_def, ← Finset.mul_sum, mul_div_mul_left _ _ hν.ne', toReal_pmfOfCounts_apply,
    Nat.cast_sum]

/-- Whenever the census empirical law `pXY := pmfOfCounts counts hpos` satisfies `Assump1 pXY`,
`lowerBoundExpectedCost` bounds `expectedAdPostCost` from below for every census privacy mapping
`m : DiscreteChannel CensusPublic CensusReleased` and Dirichlet scale `ν > 0`. -/
theorem census_dirichlet_lowerBound (counts : CensusPrivate × CensusPublic → ℕ)
    (hpos : 0 < ∑ xy : CensusPrivate × CensusPublic, counts xy)
    (h1 : Assump1 (pmfOfCounts counts hpos)) {ν : ℝ} (hν : 0 < ν)
    (m : DiscreteChannel CensusPublic CensusReleased) :
    lowerBoundExpectedCost (pmfOfCounts counts hpos) (fun xy ↦ ν * (counts xy : ℝ)) m ≤
      expectedAdPostCost (pmfOfCounts counts hpos) (fun xy ↦ ν * (counts xy : ℝ)) m :=
  theorem4_expectedAdPostCost_ge_lowerBound h1 (census_assump3 counts hpos hν) m

/-- Asymmetric `Fin 2 × Fin 2` count table with a zero cell `(0, 1)`. -/
def witnessCounts : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 1
  | (0, 1) => 0
  | (1, 0) => 1
  | (1, 1) => 1

/-- Positivity of the total count of `witnessCounts`. -/
lemma sum_witnessCounts_pos : 0 < ∑ xy : Fin 2 × Fin 2, witnessCounts xy := by decide

/-- Empirical joint distribution associated with `witnessCounts`. -/
def witnessPXY : PMF (Fin 2 × Fin 2) := pmfOfCounts witnessCounts sum_witnessCounts_pos

/-- Boundary Dirichlet concentration vector equal to `witnessCounts` cast to `ℝ`, vanishing at
`(0, 1)`. -/
def witnessAlpha : Fin 2 × Fin 2 → ℝ := fun xy ↦ 1 * (witnessCounts xy : ℝ)

/-- Constant privacy mapping on `Fin 2 → PMF (Fin 2)` concentrating all mass on `0`. -/
def witnessChannel : DiscreteChannel (Fin 2) (Fin 2) := fun _ ↦ PMF.pure 0

/-- The `Fin 2 × Fin 2` boundary witness satisfies `Assump1`, `Assump3`, and
`witnessAlpha (0, 1) = 0`. -/
theorem witness_assump1_and_assump3 :
    Assump1 witnessPXY ∧ Assump3 witnessPXY witnessAlpha ∧ witnessAlpha (0, 1) = 0 := by
  refine ⟨?_, assump3_pmfOfCounts_smul witnessCounts sum_witnessCounts_pos one_pos,
    by norm_num [witnessAlpha, witnessCounts]⟩
  rw [assump1_def]; refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · fin_cases x <;> simp [margX_apply, Fin.sum_univ_two, witnessPXY, witnessCounts]
  · fin_cases y <;> simp [margY_apply, Fin.sum_univ_two, witnessPXY, witnessCounts]

/-- On the degenerate-boundary `Fin 2 × Fin 2` witness (`witnessAlpha (0, 1) = 0`), the
Dirichlet lower bound is strictly positive and bounds `expectedAdPostCost` from below. -/
theorem witness_theorem4_pos :
    0 < lowerBoundExpectedCost witnessPXY witnessAlpha witnessChannel ∧
      lowerBoundExpectedCost witnessPXY witnessAlpha witnessChannel ≤
        expectedAdPostCost witnessPXY witnessAlpha witnessChannel := by
  obtain ⟨h1, h3, _⟩ := witness_assump1_and_assump3
  have hα0 : αMargY witnessAlpha 0 = 2 := by
    norm_num [αMargY_def, Fin.sum_univ_two, witnessAlpha, witnessCounts]
  have hα1 : αMargY witnessAlpha 1 = 1 := by
    norm_num [αMargY_def, Fin.sum_univ_two, witnessAlpha, witnessCounts]
  have hαT : αTotal witnessAlpha = 3 := by
    norm_num [αTotal_eq_sum_αMargY, Fin.sum_univ_two, hα0, hα1]
  have hmw0 : lowerBoundMargWeight witnessAlpha 0 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [lowerBoundMargWeight_of_pos (by linarith) (by linarith), hα0, hαT,
      show (3 : ℝ) = 2 + 1 by norm_num, Real.digamma_apply_add_one
        (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]; congr 1; ring
  have hmw1 : lowerBoundMargWeight witnessAlpha 1 = Real.exp (-(3 / 2 : ℝ)) := by
    rw [lowerBoundMargWeight_of_pos (by linarith) (by linarith), hα1, hαT,
      show (3 : ℝ) = 2 + 1 by norm_num, Real.digamma_apply_add_one
        (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.digamma_apply_add_one
        (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]; congr 1; ring
  have hj (x z : Fin 2) : (jointXZ witnessPXY witnessChannel (x, z)).toReal =
      if z = 0 then (if x = 0 then (1 / 3 : ℝ) else 2 / 3) else 0 := by
    rw [toReal_jointXZ_apply, Fin.sum_univ_two, witnessPXY]
    simp_rw [toReal_pmfOfCounts_apply,
      show ∑ xy : Fin 2 × Fin 2, witnessCounts xy = 3 by decide]
    fin_cases x <;> fin_cases z <;> simp [witnessCounts, witnessChannel, PMF.pure_apply];
      norm_num
  have hlb_eq : lowerBoundExpectedCost witnessPXY witnessAlpha witnessChannel =
      Real.log (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(3 / 2 : ℝ))) -
        (1 / 3 : ℝ) * Real.log (1 / 3 : ℝ) - (2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) := by
    rw [lowerBoundExpectedCost_def]; simp_rw [Fin.sum_univ_two, hj, hmw0, hmw1, hαT]
    simp only [witnessChannel, witnessAlpha, witnessCounts, PMF.pure_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, zero_div, add_zero,
      zero_mul, Nat.cast_one, Nat.cast_zero, show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num]
    ring
  have hlog_gt : -(1 / 2 : ℝ) <
      Real.log (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(3 / 2 : ℝ))) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_right _ (Real.exp_pos _))
  have hexp32_lt : Real.exp (3 / 2 : ℝ) < 27 / 4 := by
    have he := Real.exp_one_lt_d9
    have hexp3_lt : Real.exp 3 < (27 / 4 : ℝ) ^ 2 := by
      rw [show (3 : ℝ) = ↑(3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    refine (sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp ?_
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (3 / 2) = 3 by norm_num] using hexp3_lt
  have hlog27 : (3 / 2 : ℝ) < Real.log (27 / 4 : ℝ) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp32_lt
  have hlog_comb : (1 / 2 : ℝ) <
      -(1 / 3 : ℝ) * Real.log (1 / 3 : ℝ) - (2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) := by
    rw [show -(1 / 3 : ℝ) * Real.log (1 / 3 : ℝ) - (2 / 3 : ℝ) * Real.log (2 / 3 : ℝ) =
        (1 / 3 : ℝ) * Real.log (27 / 4 : ℝ) from by
      rw [show (27 / 4 : ℝ) = 3 * (3 / 2) ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat,
        show (1 / 3 : ℝ) = 3⁻¹ by norm_num, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
        Real.log_inv, Real.log_inv]; ring]
    linarith
  exact ⟨by rw [hlb_eq]; linarith,
    theorem4_expectedAdPostCost_ge_lowerBound h1 h3 witnessChannel⟩

/-- On a degenerate prior violating `Assump1` with `α (0, 1) = 0`, `lowerBoundMargWeight` zeroes
the unpopulated `y = 1` weight so `lowerBoundExpectedCost` matches `expectedAdPostCost` (`0`)
without `Real.digamma 0` artifacts. -/
theorem witness_degenerate_alpha_zero :
    let p : PMF (Fin 1 × Fin 2) := PMF.pure (0, 0)
    let α : Fin 1 × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 1 else 0
    let m : DiscreteChannel (Fin 2) (Fin 2) := fun _ ↦ PMF.pure 0
    Assump3 p α ∧ lowerBoundMargWeight α 1 = 0 ∧
      lowerBoundExpectedCost p α m = 0 ∧ expectedAdPostCost p α m = 0 := by
  intro p α m
  have h1 : αMargY α 1 = 0 := by simp [αMargY_def, α]
  have h0 : αMargY α 0 = 1 := by simp [αMargY_def, α]
  have ht : αTotal α = 1 := by simp [αTotal_eq_sum_αMargY, h0, h1]
  have hmw0 : lowerBoundMargWeight α 0 = 1 := by
    rw [lowerBoundMargWeight_of_pos (by linarith) (by linarith), h0, ht, sub_self, Real.exp_zero]
  have hmw1 : lowerBoundMargWeight α 1 = 0 := by simp [lowerBoundMargWeight_def, h1]
  refine ⟨⟨fun q ↦ by dsimp [α]; split_ifs <;> norm_num, fun x y h ↦ ?_⟩, hmw1, ?_, ?_⟩
  · have hy : y = 0 := by by_contra h0; exact h (by simp [p, PMF.pure_apply, Prod.ext_iff, h0])
    simp [α, hy]
  · simp [lowerBoundExpectedCost_def, Fin.sum_univ_two, m, PMF.pure_apply, hmw0, hmw1, ht, α, p]
  · have hzero : ∀ q : EuclideanSpace ℝ (Fin 1 × Fin 2), adPostCostOnSimplex p m q = 0 := fun q ↦ by
      simp only [adPostCostOnSimplex_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, m,
        PMF.pure_apply, ↓reduceIte, one_ne_zero, ENNReal.toReal_one, ENNReal.toReal_zero, mul_one,
        mul_zero, add_zero]
      rcases eq_or_ne (q (0, 0)) 0 with hq | hq <;> simp [hq]
    simp [expectedAdPostCost_def, hzero]

end CensusAndWitnesses

end Papers.arxiv_2106_14643
