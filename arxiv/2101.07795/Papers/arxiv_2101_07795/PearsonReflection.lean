module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Pearson Chi-Squared Projections, Reflections, and Multinomial Gaussian Limits

Lean 4 formalization (under standard Lean axioms) of Section 2.2 ("Rotating from one $\chi^2$
test to another") of Leigh A Roberts, *On the derivation of the Khmaladze transforms*
(`arXiv:2101.07795`), over an arbitrary finite cell index type `ι`.

Given a cell probability simplex point `p : StdSimplex ℝ≥0 ι`, the coordinatewise square-root
vector `sqrtProbVec p` (`sqrtProbEuclid p : EuclideanSpace ℝ ι`) has unit Euclidean norm. For
sample size `n` and observed cell counts `ν : ι → ℕ`, the normalized Pearson residual vector
`pearsonVec n p ν` squares in Euclidean norm to the classical Pearson goodness-of-fit statistic
`chiSqStat n p ν`. Under `multinomialMeasure n p` with `0 < n` and strictly positive cell weights,
`pearsonVec n p` has zero mean and exact covariance matrix `1 - √p √pᵀ`, coinciding with the
orthogonal projection matrix `pearsonProjMatrix p := orthoProjMatrix (sqrtProbVec p)` onto the
hyperplane `(ℝ ∙ sqrtProbEuclid p)ᗮ`. Projecting a standard Gaussian vector `Z` via
`pearsonGaussianMap p` reproduces this singular Gaussian covariance, yields a
`chiSquaredMeasure (Fintype.card ι - 1)` squared norm with mean `(Fintype.card ι : ℝ) - 1`, and
provides the weak limit as `n → ∞` of empirical Pearson residual vectors from i.i.d.
`categoricalMeasure p` trials. Finally, the Householder reflection matrix
`pearsonReflectMatrix p r := unitReflectMatrix (sqrtProbVec p) (sqrtProbVec r)` is symmetric,
orthogonal, and involutive, swaps `√p` and `√r`, fixes vectors orthogonal to both, conjugates
`pearsonProjMatrix p` to `pearsonProjMatrix r`, and reversibly maps the limiting `p`-projected
Gaussian process onto the `r`-projected Gaussian law in distribution.

## Main declarations

* `Papers.arxiv_2101_07795.sqrtProbVec`, `Papers.arxiv_2101_07795.sqrtProbEuclid`,
  `Papers.arxiv_2101_07795.dotProduct_sqrtProbVec_self`,
  `Papers.arxiv_2101_07795.norm_sqrtProbEuclid`,
  `Papers.arxiv_2101_07795.norm_sq_sqrtProbEuclid`: coordinatewise square-root probability vector
  `√p` and its unit Euclidean norm.
* `Papers.arxiv_2101_07795.pearsonVec`, `Papers.arxiv_2101_07795.chiSqStat`,
  `Papers.arxiv_2101_07795.chiSqStat_eq_norm_sq`,
  `Papers.arxiv_2101_07795.chiSqStat_eq_dotProduct`,
  `Papers.arxiv_2101_07795.dotProduct_sqrtProbVec_pearsonVec_of_sum_eq`: normalized Pearson
  residual vector, Pearson $\chi^2$ statistic, unconditional norm-squared and dot-product
  identities, and orthogonality to `√p` on the count simplex.
* `Papers.arxiv_2101_07795.integral_id_map_pearsonVec_multinomialMeasure`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonVec_multinomialMeasure`,
  `Papers.arxiv_2101_07795.hasLaw_pearsonVec_card_filter_multinomialMeasure`: exact zero mean,
  rank-`(N - 1)` covariance matrix `1 - √p √pᵀ` under `multinomialMeasure n p`, and finite-sample
  multinomial law of i.i.d. categorical cell counts.
* `Papers.arxiv_2101_07795.orthoProjMatrix`, `Papers.arxiv_2101_07795.pearsonProjMatrix`,
  `Papers.arxiv_2101_07795.pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.pearsonGaussianMap_eq_starProjection`,
  `Papers.arxiv_2101_07795.map_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.map_norm_sq_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.integral_norm_sq_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.not_injective_pearsonGaussianMap`: orthogonal projection algebra,
  `starProjection` identification, projected Gaussian law and covariance, exact $\chi^2_{N - 1}$
  law and mean, and non-reversibility of the projection.
* `Papers.arxiv_2101_07795.tendstoInDistribution_pearsonVec_card_filter`,
  `Papers.arxiv_2101_07795.tendstoInDistribution_chiSqStat_card_filter`,
  `Papers.arxiv_2101_07795.tendstoInDistribution_chiSqStat_card_filter_chiSquared`: i.i.d.
  categorical Pearson vector central limit theorem and asymptotic $\chi^2_{N - 1}$ convergence.
* `Papers.arxiv_2101_07795.unitReflectCoeff`, `Papers.arxiv_2101_07795.unitReflectMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectEquiv`,
  `Papers.arxiv_2101_07795.unitReflectCoeff_eq_one_div`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_mul_self`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_conj_orthoProjMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix_conj_pearsonProjMatrix`,
  `Papers.arxiv_2101_07795.identDistrib_pearsonReflectMatrix_pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix_toEuclideanCLM_involutive`,
  `Papers.arxiv_2101_07795.tendstoInDistribution_pearsonReflectMatrix_pearsonVec_card_filter`,
  `Papers.arxiv_2101_07795.exists_fin_three_pearson_reflection_witness`: Householder reflection
  algebra across unit vectors, simplex projection conjugation, Gaussian distributional equivalence
  and reversibility, rotated multinomial CLT, and a concrete non-degenerate `Fin 3` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.07795`, Section 2.2,
``, lines 114–242):
* `` and line 130 (`Y'`, `√p`, `√pᵀ √p = 1`):
  `Papers.arxiv_2101_07795.sqrtProbVec`, `Papers.arxiv_2101_07795.sqrtProbEuclid`,
  `Papers.arxiv_2101_07795.dotProduct_sqrtProbVec_self`,
  `Papers.arxiv_2101_07795.norm_sqrtProbEuclid`, `Papers.arxiv_2101_07795.pearsonVec`.
* `` (`\chi^2 = \sum (O_j - E_j)^2 / E_j = {Y'}ᵀ Y'`):
  `Papers.arxiv_2101_07795.chiSqStat`, `Papers.arxiv_2101_07795.chiSqStat_eq_norm_sq`,
  `Papers.arxiv_2101_07795.chiSqStat_eq_dotProduct`.
* `` (`E[Y' {Y'}ᵀ] = I - √p √pᵀ` under multinomial sampling):
  `Papers.arxiv_2101_07795.integral_id_map_pearsonVec_multinomialMeasure`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonVec_multinomialMeasure`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonVec_eq_pearsonProjMatrix`.
* `` and `` (`\pi_{\sqrt{p}} = I - √p √pᵀ`, symmetry, idempotence,
  `√pᵀ Y = 0`): `Papers.arxiv_2101_07795.orthoProjMatrix`,
  `Papers.arxiv_2101_07795.pearsonProjMatrix`,
  `Papers.arxiv_2101_07795.transpose_orthoProjMatrix`,
  `Papers.arxiv_2101_07795.orthoProjMatrix_mul_self`,
  `Papers.arxiv_2101_07795.dotProduct_sqrtProbVec_pearsonProjMatrix_mulVec`,
  `Papers.arxiv_2101_07795.pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.pearsonGaussianMap_eq_starProjection`.
* `` and `` ($\chi^2_{N - 1}$ law, `E[Yᵀ Y] = N - 1`, and
  `E[Y Yᵀ] = \pi_{\sqrt{p}}`): `Papers.arxiv_2101_07795.map_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.map_norm_sq_pearsonGaussianMap_stdGaussian`,
  `Papers.arxiv_2101_07795.integral_norm_sq_pearsonGaussianMap_stdGaussian`.
* Section 2.2.1 weak convergence (`Y' \xrightarrow{d} Y` as `n \to \infty`, lines 210–212):
  `Papers.arxiv_2101_07795.tendstoInDistribution_pearsonVec_card_filter`,
  `Papers.arxiv_2101_07795.tendstoInDistribution_chiSqStat_card_filter`,
  `Papers.arxiv_2101_07795.tendstoInDistribution_chiSqStat_card_filter_chiSquared`.
* Section 2.2.2 reflection operator (`U_{\sqrt{p}, \sqrt{r}} = U_0`, lines 214–242):
  `Papers.arxiv_2101_07795.unitReflectCoeff`, `Papers.arxiv_2101_07795.unitReflectMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectEquiv`,
  `Papers.arxiv_2101_07795.unitReflectCoeff_eq_one_div`,
  `Papers.arxiv_2101_07795.transpose_unitReflectMatrix`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_mul_self`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_mulVec_left`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_mulVec_right`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_mulVec_of_dotProduct_eq_zero`,
  `Papers.arxiv_2101_07795.unitReflectMatrix_conj_orthoProjMatrix`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix_conj_pearsonProjMatrix`,
  `Papers.arxiv_2101_07795.covMatrix_map_pearsonReflectMatrix_pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.identDistrib_pearsonReflectMatrix_pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.pearsonReflectMatrix_toEuclideanCLM_involutive`,
  `Papers.arxiv_2101_07795.not_injective_pearsonGaussianMap`,
  `Papers.arxiv_2101_07795.exists_fin_three_pearson_reflection_witness`.

## Formalization notes

* Typographical notation note (Section 2.2.1, lines 130, 133, 183, and 189): Section 2.2 introduces
  lowercase `n` for the sample size and uppercase `N` for the number of cells (`1 ≤ j ≤ N` in
  `\eqref{e 9}`, `p = (p_1, …, p_N)ᵀ` on line 128, and `N × N` covariance matrices in `\eqref{e 1}`
  and lines 200–208), whereas lines 130, 133, 183, and 189 print lowercase `n` in place of `N` in
  `\sum_{j=1}^n p_j = 1`, `\sum_{j=1}^n`, `\chi^2_{n-1}`, and `E Zᵀ Z - √pᵀ √p = n - 1`. Over a
  finite cell index type `ι`, cell sums run over `ι` and the limiting chi-squared degrees of
  freedom and mean equal `(Fintype.card ι : ℝ) - 1`.
-/

@[expose] public section

noncomputable section

open Convexity Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_07795

/-! ### 1. Square-Root Cell Probability Vector -/

section SqrtProbVec

variable {ι : Type*}

/-- Coordinatewise square-root vector `j ↦ √(p_j)` of a cell probability simplex point
`p : StdSimplex ℝ≥0 ι`. -/
def sqrtProbVec (p : StdSimplex ℝ≥0 ι) (j : ι) : ℝ :=
  √(p.weights j : ℝ)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.sqrtProbVec`. -/
lemma sqrtProbVec_def (p : StdSimplex ℝ≥0 ι) :
    sqrtProbVec p = fun j ↦ √(p.weights j : ℝ) :=
  rfl

@[simp, grind =]
lemma sqrtProbVec_apply (p : StdSimplex ℝ≥0 ι) (j : ι) :
    sqrtProbVec p j = √(p.weights j : ℝ) :=
  rfl

/-- Every coordinate of `sqrtProbVec p` is nonnegative. -/
lemma sqrtProbVec_nonneg (p : StdSimplex ℝ≥0 ι) (j : ι) :
    0 ≤ sqrtProbVec p j :=
  Real.sqrt_nonneg _

/-- A coordinate of `sqrtProbVec p` is strictly positive iff the cell weight `p.weights j` is. -/
@[grind =]
lemma sqrtProbVec_pos_iff (p : StdSimplex ℝ≥0 ι) (j : ι) :
    0 < sqrtProbVec p j ↔ 0 < p.weights j := by
  rw [sqrtProbVec_apply, Real.sqrt_pos, NNReal.coe_pos]

/-- Multiplying `sqrtProbVec p j` by itself recovers `(p.weights j : ℝ)`. -/
@[grind =]
lemma mul_self_sqrtProbVec_apply (p : StdSimplex ℝ≥0 ι) (j : ι) :
    sqrtProbVec p j * sqrtProbVec p j = (p.weights j : ℝ) :=
  Real.mul_self_sqrt (NNReal.coe_nonneg _)

/-- Squaring `sqrtProbVec p j` recovers `(p.weights j : ℝ)`. -/
@[grind =]
lemma sq_sqrtProbVec_apply (p : StdSimplex ℝ≥0 ι) (j : ι) :
    sqrtProbVec p j ^ 2 = (p.weights j : ℝ) :=
  Real.sq_sqrt (NNReal.coe_nonneg _)

/-- The square-root map `sqrtProbVec` is injective on `StdSimplex ℝ≥0 ι`. -/
theorem sqrtProbVec_injective : Function.Injective (sqrtProbVec (ι := ι)) := by
  intro p r h
  cases p
  cases r
  congr 1
  refine Finsupp.ext fun j ↦ NNReal.coe_injective ?_
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (congrFun h j)
  dsimp only [sqrtProbVec] at hsq
  rwa [Real.sq_sqrt (NNReal.coe_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _)] at hsq

@[simp, grind =]
lemma sqrtProbVec_eq_iff {p r : StdSimplex ℝ≥0 ι} :
    sqrtProbVec p = sqrtProbVec r ↔ p = r :=
  sqrtProbVec_injective.eq_iff

/-- Euclidean-space embedding `WithLp.toLp 2 (sqrtProbVec p)` of the square-root probability
vector `√p`. -/
def sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) : EuclideanSpace ℝ ι :=
  toLp 2 (sqrtProbVec p)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.sqrtProbEuclid`. -/
lemma sqrtProbEuclid_def (p : StdSimplex ℝ≥0 ι) :
    sqrtProbEuclid p = toLp 2 (sqrtProbVec p) :=
  rfl

@[simp, grind =]
lemma ofLp_sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) :
    (sqrtProbEuclid p).ofLp = sqrtProbVec p :=
  rfl

@[simp, grind =]
lemma sqrtProbEuclid_apply (p : StdSimplex ℝ≥0 ι) (j : ι) :
    sqrtProbEuclid p j = √(p.weights j : ℝ) :=
  rfl

/-- For every simplex point `p : StdSimplex ℝ≥0 ι`, the vector `sqrtProbEuclid p` is nonzero. -/
theorem sqrtProbEuclid_ne_zero (p : StdSimplex ℝ≥0 ι) :
    sqrtProbEuclid p ≠ 0 := by
  intro h
  have hw : p.weights = 0 := by
    refine Finsupp.ext fun j ↦ NNReal.coe_injective ?_
    have hj : √(p.weights j : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v j) h
    rw [← sq_sqrtProbVec_apply, sqrtProbVec_apply, hj, sq, zero_mul]
    rfl
  have htot := p.total
  rw [hw, Finsupp.sum_zero_index] at htot
  exact zero_ne_one htot

end SqrtProbVec

section SqrtProbVecFintype

variable {ι : Type*} [Fintype ι]

private lemma sum_coe_weights_eq_one (p : StdSimplex ℝ≥0 ι) :
    ∑ j : ι, (p.weights j : ℝ) = 1 := by
  have h := p.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  exact_mod_cast h

private lemma card_pos_of_stdSimplex (p : StdSimplex ℝ≥0 ι) :
    0 < Fintype.card ι := by
  by_contra h
  have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  have hsum := sum_coe_weights_eq_one p
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at hsum

/-- The dot product `√p ⬝ᵥ √p` equals `∑ j, p_j = 1`. -/
@[simp, grind =]
theorem dotProduct_sqrtProbVec_self (p : StdSimplex ℝ≥0 ι) :
    sqrtProbVec p ⬝ᵥ sqrtProbVec p = 1 := by
  simp only [dotProduct, mul_self_sqrtProbVec_apply]
  exact sum_coe_weights_eq_one p

/-- The Euclidean inner product `⟪√p, √p⟫` equals `1`. -/
@[grind =]
theorem inner_sqrtProbEuclid_self (p : StdSimplex ℝ≥0 ι) :
    ⟪sqrtProbEuclid p, sqrtProbEuclid p⟫ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sqrtProbEuclid,
    dotProduct_sqrtProbVec_self]

/-- The Euclidean norm of `sqrtProbEuclid p` equals `1`. -/
@[simp, grind =]
theorem norm_sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) :
    ‖sqrtProbEuclid p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_sqrtProbEuclid_self, Real.sqrt_one]

/-- The squared Euclidean norm of `sqrtProbEuclid p` equals `1`. -/
theorem norm_sq_sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) :
    ‖sqrtProbEuclid p‖ ^ 2 = 1 := by
  rw [norm_sqrtProbEuclid, one_pow]

end SqrtProbVecFintype

/-! ### 2. Normalized Pearson Residual Vector and Chi-Squared Statistic -/

section PearsonStatistic

variable {ι : Type*}

/-- Normalized Pearson cell-frequency residual vector `Y'` in `EuclideanSpace ℝ ι` with coordinates
`((ν j : ℝ) - n * p_j) / √(n * p_j)` for sample size `n`, cell probabilities `p`, and observed cell
counts `ν`. -/
def pearsonVec (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) : EuclideanSpace ℝ ι :=
  toLp 2 fun j ↦ ((ν j : ℝ) - (n : ℝ) * p.weights j) / √((n : ℝ) * p.weights j)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonVec`. -/
lemma pearsonVec_def (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    pearsonVec n p ν =
      toLp 2 fun j ↦ ((ν j : ℝ) - (n : ℝ) * p.weights j) / √((n : ℝ) * p.weights j) :=
  rfl

@[simp, grind =]
lemma pearsonVec_apply (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) (j : ι) :
    pearsonVec n p ν j = ((ν j : ℝ) - (n : ℝ) * p.weights j) / √((n : ℝ) * p.weights j) :=
  rfl

@[simp, grind =]
lemma pearsonVec_zero_left (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    pearsonVec 0 p ν = 0 := by
  ext j
  simp [pearsonVec_apply]

/-- The map `pearsonVec n p : (ι → ℕ) → EuclideanSpace ℝ ι` is measurable. -/
@[fun_prop]
theorem measurable_pearsonVec (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    Measurable (pearsonVec n p) :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp <|
    Measurable.of_eval fun j ↦ by
      have hcast : Measurable fun ν : ι → ℕ ↦ (ν j : ℝ) :=
        measurable_from_nat.comp (measurable_pi_apply j)
      fun_prop

section Fintype

variable [Fintype ι]

/-- Conventional Pearson chi-squared goodness-of-fit statistic
`∑ j, ((ν j : ℝ) - n * p_j) ^ 2 / (n * p_j)`. -/
def chiSqStat (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) : ℝ :=
  ∑ j, ((ν j : ℝ) - (n : ℝ) * p.weights j) ^ 2 / ((n : ℝ) * p.weights j)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.chiSqStat`. -/
lemma chiSqStat_def (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    chiSqStat n p ν = ∑ j, ((ν j : ℝ) - (n : ℝ) * p.weights j) ^ 2 / ((n : ℝ) * p.weights j) :=
  rfl

/-- The Pearson chi-squared statistic `chiSqStat n p : (ι → ℕ) → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_chiSqStat (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    Measurable (chiSqStat n p) := by
  unfold chiSqStat
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hcast : Measurable fun ν : ι → ℕ ↦ (ν j : ℝ) :=
    measurable_from_nat.comp (measurable_pi_apply j)
  fun_prop

/-- Unconditional dot-product decomposition `chiSqStat n p ν = Y' ⬝ᵥ Y'` (valid even at `n = 0` or
zero cell weights since `(n : ℝ) * p_j ≥ 0`). -/
theorem chiSqStat_eq_dotProduct (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    chiSqStat n p ν = (pearsonVec n p ν).ofLp ⬝ᵥ (pearsonVec n p ν).ofLp := by
  simp only [chiSqStat, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ (n : ℝ) * p.weights j := by positivity
  change _ = pearsonVec n p ν j * pearsonVec n p ν j
  rw [pearsonVec_apply, ← sq, div_pow, Real.sq_sqrt hnn]

/-- Unconditional Euclidean squared-norm identity `chiSqStat n p ν = ‖pearsonVec n p ν‖ ^ 2`. -/
theorem chiSqStat_eq_norm_sq (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    chiSqStat n p ν = ‖pearsonVec n p ν‖ ^ 2 := by
  rw [chiSqStat_eq_dotProduct, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- The Pearson chi-squared statistic is always nonnegative. -/
theorem chiSqStat_nonneg (n : ℕ) (p : StdSimplex ℝ≥0 ι) (ν : ι → ℕ) :
    0 ≤ chiSqStat n p ν := by
  rw [chiSqStat_eq_norm_sq]
  exact sq_nonneg _

/-- Whenever observed counts sum to `n` (`∑ j, ν j = n`) and all cell weights are strictly positive,
the Pearson residual vector is orthogonal to `sqrtProbVec p`. -/
theorem dotProduct_sqrtProbVec_pearsonVec_of_sum_eq {n : ℕ} {p : StdSimplex ℝ≥0 ι} {ν : ι → ℕ}
    (hp : ∀ j, 0 < p.weights j) (hν : ∑ j, ν j = n) :
    sqrtProbVec p ⬝ᵥ (pearsonVec n p ν).ofLp = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm (j : ι) :
        sqrtProbVec p j * pearsonVec n p ν j =
          ((ν j : ℝ) - (n : ℝ) * p.weights j) / √(n : ℝ) := by
      have hpj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
      have hsp : √(p.weights j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
      rw [sqrtProbVec_apply, pearsonVec_apply, Real.sqrt_mul hn_pos.le]
      field_simp [hsp]
    simp only [dotProduct]
    change ∑ j, sqrtProbVec p j * pearsonVec n p ν j = 0
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_coe_weights_eq_one p, mul_one]
    have hcast : (∑ j, (ν j : ℝ)) = (n : ℝ) := by exact_mod_cast hν
    rw [hcast, sub_self, zero_div]

end Fintype

end PearsonStatistic

/-! ### 3. Orthogonal Projection Matrices and Multinomial Pearson Moments -/

section OrthoProjMatrix

variable {ι : Type*}

/-- Matrix `I - u uᵀ` representing orthogonal projection perpendicular to a unit vector `u`. -/
def orthoProjMatrix [DecidableEq ι] (u : ι → ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.vecMulVec u u

/-- Unfolding lemma for `Papers.arxiv_2101_07795.orthoProjMatrix`. -/
lemma orthoProjMatrix_def [DecidableEq ι] (u : ι → ℝ) :
    orthoProjMatrix u = 1 - Matrix.vecMulVec u u :=
  rfl

@[simp, grind =]
lemma orthoProjMatrix_apply [DecidableEq ι] (u : ι → ℝ) (i j : ι) :
    orthoProjMatrix u i j = (1 : Matrix ι ι ℝ) i j - u i * u j :=
  rfl

/-- Diagonal entry `(i, i)` of `orthoProjMatrix u` equals `1 - u i ^ 2`. -/
lemma orthoProjMatrix_apply_diag [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    orthoProjMatrix u i i = 1 - u i ^ 2 := by
  simp [orthoProjMatrix_apply, sq]

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `orthoProjMatrix u` equals `-(u i * u j)`. -/
lemma orthoProjMatrix_apply_of_ne [DecidableEq ι] (u : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    orthoProjMatrix u i j = -(u i * u j) := by
  simp [orthoProjMatrix_apply, Matrix.one_apply_ne hij]

/-- Orthogonal projection matrix `π_{√p} = I - √p √pᵀ` perpendicular to `sqrtProbVec p`. -/
def pearsonProjMatrix [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  orthoProjMatrix (sqrtProbVec p)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonProjMatrix`. -/
lemma pearsonProjMatrix_def [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) :
    pearsonProjMatrix p = orthoProjMatrix (sqrtProbVec p) :=
  rfl

/-- Explicit rank-one subtraction formula `1 - √p √pᵀ` for `pearsonProjMatrix p`. -/
lemma pearsonProjMatrix_eq_one_sub_vecMulVec [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) :
    pearsonProjMatrix p = 1 - Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p) :=
  rfl

@[simp, grind =]
lemma pearsonProjMatrix_apply_diag [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) (j : ι) :
    pearsonProjMatrix p j j = 1 - (p.weights j : ℝ) := by
  rw [pearsonProjMatrix_def, orthoProjMatrix_apply_diag, sq_sqrtProbVec_apply]

/-- Off-diagonal entry `(j, k)` (`j ≠ k`) of `pearsonProjMatrix p` equals `-(√p_j * √p_k)`. -/
lemma pearsonProjMatrix_apply_of_ne [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) {j k : ι}
    (hjk : j ≠ k) :
    pearsonProjMatrix p j k = -(sqrtProbVec p j * sqrtProbVec p k) :=
  orthoProjMatrix_apply_of_ne (sqrtProbVec p) hjk

/-- The matrix `orthoProjMatrix u` is symmetric (`(orthoProjMatrix u)ᵀ = orthoProjMatrix u`). -/
@[simp, grind =]
theorem transpose_orthoProjMatrix [DecidableEq ι] (u : ι → ℝ) :
    (orthoProjMatrix u)ᵀ = orthoProjMatrix u := by
  ext i j
  simp [orthoProjMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- The Pearson projection matrix `pearsonProjMatrix p` is symmetric. -/
@[simp, grind =]
theorem transpose_pearsonProjMatrix [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) :
    (pearsonProjMatrix p)ᵀ = pearsonProjMatrix p :=
  transpose_orthoProjMatrix (sqrtProbVec p)

section FintypeHelpers

variable [Fintype ι]

private lemma vecMulVec_mulVec (u v z : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ z = (v ⬝ᵥ z) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  exact mul_comm _ _

private lemma vecMulVec_mul_vecMulVec (a b c d : ι → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end FintypeHelpers

section Fintype

variable [Fintype ι] [DecidableEq ι]

/-- Action of `orthoProjMatrix u` on a vector: `(I - u uᵀ) z = z - (u ⬝ᵥ z) u`. -/
@[simp]
theorem orthoProjMatrix_mulVec (u z : ι → ℝ) :
    orthoProjMatrix u *ᵥ z = z - (u ⬝ᵥ z) • u := by
  rw [orthoProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec]

/-- For a unit vector `u` (`u ⬝ᵥ u = 1`), `orthoProjMatrix u` is idempotent. -/
theorem orthoProjMatrix_mul_self {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) :
    orthoProjMatrix u * orthoProjMatrix u = orthoProjMatrix u := by
  rw [orthoProjMatrix_def, mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul,
    vecMulVec_mul_vecMulVec, hu, one_smul]
  abel

/-- A unit vector `u` lies in the kernel of `orthoProjMatrix u`. -/
theorem orthoProjMatrix_mulVec_self {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) :
    orthoProjMatrix u *ᵥ u = 0 := by
  rw [orthoProjMatrix_mulVec, hu, one_smul, sub_self]

/-- Every image `orthoProjMatrix u *ᵥ z` is orthogonal to a unit vector `u` on the right. -/
theorem dotProduct_orthoProjMatrix_mulVec_right {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (z : ι → ℝ) :
    (orthoProjMatrix u *ᵥ z) ⬝ᵥ u = 0 := by
  rw [orthoProjMatrix_mulVec, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul, mul_one,
    dotProduct_comm, sub_self]

/-- Every image `orthoProjMatrix u *ᵥ z` is orthogonal to a unit vector `u` on the left. -/
theorem dotProduct_orthoProjMatrix_mulVec_left {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) (z : ι → ℝ) :
    u ⬝ᵥ (orthoProjMatrix u *ᵥ z) = 0 := by
  rw [dotProduct_comm, dotProduct_orthoProjMatrix_mulVec_right hu]

/-- For a unit vector `u`, `orthoProjMatrix u` is positive semidefinite. -/
theorem posSemidef_orthoProjMatrix {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) :
    (orthoProjMatrix u).PosSemidef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_orthoProjMatrix, orthoProjMatrix_mul_self hu] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (orthoProjMatrix u)

/-- For a unit vector `u`, the trace of `orthoProjMatrix u` equals `(Fintype.card ι : ℝ) - 1`. -/
theorem trace_orthoProjMatrix {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) :
    (orthoProjMatrix u).trace = (Fintype.card ι : ℝ) - 1 := by
  rw [orthoProjMatrix_def, Matrix.trace_sub, Matrix.trace_one]
  exact congrArg ((Fintype.card ι : ℝ) - ·) hu

/-- Idempotence `π_{√p} ^ 2 = π_{√p}` of the Pearson projection matrix. -/
@[simp, grind =]
theorem pearsonProjMatrix_mul_self (p : StdSimplex ℝ≥0 ι) :
    pearsonProjMatrix p * pearsonProjMatrix p = pearsonProjMatrix p :=
  orthoProjMatrix_mul_self (dotProduct_sqrtProbVec_self p)

/-- `pearsonProjMatrix p` annihilates `sqrtProbVec p`. -/
@[simp, grind =]
theorem pearsonProjMatrix_mulVec_sqrtProbVec (p : StdSimplex ℝ≥0 ι) :
    pearsonProjMatrix p *ᵥ sqrtProbVec p = 0 :=
  orthoProjMatrix_mulVec_self (dotProduct_sqrtProbVec_self p)

/-- Orthogonality `√p ⬝ᵥ (π_{√p} z) = 0` for every vector `z : ι → ℝ`. -/
@[simp]
theorem dotProduct_sqrtProbVec_pearsonProjMatrix_mulVec (p : StdSimplex ℝ≥0 ι) (z : ι → ℝ) :
    sqrtProbVec p ⬝ᵥ (pearsonProjMatrix p *ᵥ z) = 0 :=
  dotProduct_orthoProjMatrix_mulVec_left (dotProduct_sqrtProbVec_self p) z

/-- Orthogonality `(π_{√p} z) ⬝ᵥ √p = 0` for every vector `z : ι → ℝ`. -/
@[simp]
theorem dotProduct_pearsonProjMatrix_mulVec_sqrtProbVec (p : StdSimplex ℝ≥0 ι) (z : ι → ℝ) :
    (pearsonProjMatrix p *ᵥ z) ⬝ᵥ sqrtProbVec p = 0 :=
  dotProduct_orthoProjMatrix_mulVec_right (dotProduct_sqrtProbVec_self p) z

/-- The trace of `pearsonProjMatrix p` equals `(Fintype.card ι : ℝ) - 1`. -/
@[simp]
theorem trace_pearsonProjMatrix (p : StdSimplex ℝ≥0 ι) :
    (pearsonProjMatrix p).trace = (Fintype.card ι : ℝ) - 1 :=
  trace_orthoProjMatrix (dotProduct_sqrtProbVec_self p)

end Fintype

/-- The Pearson projection matrix `pearsonProjMatrix p` is positive semidefinite. -/
theorem posSemidef_pearsonProjMatrix [Finite ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) :
    (pearsonProjMatrix p).PosSemidef := by
  let _ := Fintype.ofFinite ι
  exact posSemidef_orthoProjMatrix (dotProduct_sqrtProbVec_self p)

end OrthoProjMatrix

section MultinomialMoments

variable {ι : Type*} [Fintype ι]

/-- The pushforward law `(multinomialMeasure n p).map (pearsonVec n p)` has finite second moment. -/
theorem memLp_id_map_pearsonVec_multinomialMeasure (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    MemLp id 2 ((multinomialMeasure n p).map (pearsonVec n p)) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_pearsonVec n p).aemeasurable]
  apply (memLp_two_iff_integrable_sq_norm (measurable_pearsonVec n p).aestronglyMeasurable).mpr
  exact integrable_multinomialMeasure (fun ν ↦ ‖pearsonVec n p ν‖ ^ 2) n p

/-- Under `multinomialMeasure n p`, the normalized Pearson residual vector `pearsonVec n p` has
zero Bochner mean. -/
@[simp]
theorem integral_id_map_pearsonVec_multinomialMeasure (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    ∫ y, y ∂((multinomialMeasure n p).map (pearsonVec n p)) = 0 := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hint : Integrable (fun y : EuclideanSpace ℝ ι ↦ y)
      ((multinomialMeasure n p).map (pearsonVec n p)) :=
    (memLp_id_map_pearsonVec_multinomialMeasure n p).integrable one_le_two
  ext j
  rw [eval_integral_piLp (fun k ↦ hint.eval_piLp k) j,
    integral_map (measurable_pearsonVec n p).aemeasurable (by fun_prop)]
  simp only [pearsonVec_apply, PiLp.zero_apply]
  rw [integral_div, integral_sub (integrable_multinomialMeasure _ n p) (integrable_const _),
    integral_cast_apply_multinomialMeasure, integral_const, probReal_univ, one_smul, sub_self,
    zero_div]

/-- Exact covariance matrix of `pearsonVec n p` under `multinomialMeasure n p` when `0 < n` and all
cell weights are strictly positive: `covMatrix = 1 - √p √pᵀ`, with diagonal entries `1 - p_j` and
off-diagonal entries `-√p_j √p_k`. -/
theorem covMatrix_map_pearsonVec_multinomialMeasure [DecidableEq ι] {n : ℕ}
    {p : StdSimplex ℝ≥0 ι} (hn : 0 < n) (hp : ∀ j, 0 < p.weights j) :
    TauCeti.covMatrix ((multinomialMeasure n p).map (pearsonVec n p)) =
      1 - Matrix.vecMulVec (sqrtProbVec p) (sqrtProbVec p) := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) (measurable_pearsonVec n p).aemeasurable]
  have hrew (k : ι) :
      ((fun y : EuclideanSpace ℝ ι ↦ y k) ∘ pearsonVec n p) =
        fun ν : ι → ℕ ↦
          ((ν k : ℝ) - (n : ℝ) * p.weights k) * (√((n : ℝ) * p.weights k))⁻¹ := by
    ext ν
    simp [Function.comp_apply, pearsonVec_apply, div_eq_mul_inv]
  rw [hrew i, hrew j, covariance_mul_const_left, covariance_mul_const_right,
    covariance_sub_const_left (integrable_multinomialMeasure _ n p),
    covariance_sub_const_right (integrable_multinomialMeasure _ n p),
    covariance_cast_apply_multinomialMeasure]
  have hpi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.mpr (hp i)
  have hpj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.mpr (hp j)
  by_cases hij : i = j
  · subst hij
    have hni_ne : (n : ℝ) * p.weights i ≠ 0 := (mul_pos hn_pos hpi).ne'
    simp only [↓reduceIte, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
      mul_self_sqrtProbVec_apply]
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (mul_pos hn_pos hpi).le]
    field_simp [hni_ne]
  · have hsi : √(p.weights i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hsj : √(p.weights j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    simp only [hij, ↓reduceIte, zero_sub, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.vecMulVec_apply, sqrtProbVec_apply]
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
    field_simp [hsn, hsi, hsj]
    rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hpj.le, Real.sq_sqrt hpi.le]
    ring

/-- Identification of the multinomial Pearson covariance matrix with `pearsonProjMatrix p`. -/
theorem covMatrix_map_pearsonVec_eq_pearsonProjMatrix [DecidableEq ι] {n : ℕ}
    {p : StdSimplex ℝ≥0 ι} (hn : 0 < n) (hp : ∀ j, 0 < p.weights j) :
    TauCeti.covMatrix ((multinomialMeasure n p).map (pearsonVec n p)) = pearsonProjMatrix p :=
  covMatrix_map_pearsonVec_multinomialMeasure hn hp

/-- Finite-sample law of the normalized Pearson residual vector constructed from `n` independent
`categoricalMeasure p` trials. -/
theorem hasLaw_pearsonVec_card_filter_multinomialMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}
    {p : StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P) (n : ℕ) :
    HasLaw (fun ω ↦ pearsonVec n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card))
      ((multinomialMeasure n p).map (pearsonVec n p)) P := by
  have hcounts := hindep.hasLaw_card_filter_multinomialMeasure hX (Finset.range n)
  rw [Finset.card_range] at hcounts
  exact (HasLaw.mk (measurable_pearsonVec n p).aemeasurable rfl).fun_comp hcounts

end MultinomialMoments

/-! ### 4. Projected Gaussian Vector and Chi-Squared Distribution -/

section ProjectedGaussian

variable {ι : Type*} [Fintype ι]

private lemma finrank_orthogonal_sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) :
    (Module.finrank ℝ (Submodule.span ℝ {sqrtProbEuclid p})ᗮ : ℝ) =
      (Fintype.card ι : ℝ) - 1 := by
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {sqrtProbEuclid p}
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton (sqrtProbEuclid_ne_zero p)
  have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ ι) := K.finrank_add_finrank_orthogonal
  rw [hK, finrank_euclideanSpace] at hsum
  have hcast : (1 : ℝ) + (Module.finrank ℝ Kᗮ : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hsum
  linarith

variable [DecidableEq ι]

/-- Continuous linear map on `EuclideanSpace ℝ ι` induced by `pearsonProjMatrix p`, sending a
standard Gaussian vector `Z` to `Y = π_{√p} Z`. -/
def pearsonGaussianMap (p : StdSimplex ℝ≥0 ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonProjMatrix p)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonGaussianMap`. -/
lemma pearsonGaussianMap_def (p : StdSimplex ℝ≥0 ι) :
    pearsonGaussianMap p = Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonProjMatrix p) :=
  rfl

@[simp, grind =]
lemma ofLp_pearsonGaussianMap (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    (pearsonGaussianMap p z).ofLp = pearsonProjMatrix p *ᵥ z.ofLp :=
  rfl

/-- Explicit Euclidean decomposition `pearsonGaussianMap p z = z - ⟪√p, z⟫ • √p`. -/
theorem pearsonGaussianMap_apply_eq_sub_inner_smul (p : StdSimplex ℝ≥0 ι)
    (z : EuclideanSpace ℝ ι) :
    pearsonGaussianMap p z = z - ⟪sqrtProbEuclid p, z⟫ • sqrtProbEuclid p := by
  ext j
  have hinner : ⟪sqrtProbEuclid p, z⟫ = sqrtProbVec p ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_sqrtProbEuclid,
      dotProduct_comm]
  change (pearsonGaussianMap p z).ofLp j = _
  rw [ofLp_pearsonGaussianMap, pearsonProjMatrix_def, orthoProjMatrix_mulVec, hinner]
  rfl

/-- Orthogonality `⟪√p, pearsonGaussianMap p z⟫ = 0` for every `z : EuclideanSpace ℝ ι`. -/
@[simp]
theorem inner_sqrtProbEuclid_pearsonGaussianMap (p : StdSimplex ℝ≥0 ι)
    (z : EuclideanSpace ℝ ι) :
    ⟪sqrtProbEuclid p, pearsonGaussianMap p z⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_pearsonGaussianMap,
    ofLp_sqrtProbEuclid, dotProduct_pearsonProjMatrix_mulVec_sqrtProbVec]

/-- `pearsonGaussianMap p` annihilates `sqrtProbEuclid p`. -/
@[simp, grind =]
theorem pearsonGaussianMap_sqrtProbEuclid (p : StdSimplex ℝ≥0 ι) :
    pearsonGaussianMap p (sqrtProbEuclid p) = 0 := by
  ext j
  change (pearsonGaussianMap p (sqrtProbEuclid p)).ofLp j = 0
  rw [ofLp_pearsonGaussianMap, ofLp_sqrtProbEuclid, pearsonProjMatrix_mulVec_sqrtProbVec]
  rfl

/-- The projection `pearsonGaussianMap p` is not injective because it kills the unit vector
`sqrtProbEuclid p`. -/
theorem not_injective_pearsonGaussianMap (p : StdSimplex ℝ≥0 ι) :
    ¬ Function.Injective (pearsonGaussianMap p) := by
  intro hinj
  apply sqrtProbEuclid_ne_zero p
  apply hinj
  rw [pearsonGaussianMap_sqrtProbEuclid, map_zero]

/-- Bridge identifying `pearsonGaussianMap p` with the orthogonal projection
`Submodule.starProjection` onto the hyperplane `(ℝ ∙ sqrtProbEuclid p)ᗮ`. -/
theorem pearsonGaussianMap_eq_starProjection (p : StdSimplex ℝ≥0 ι)
    (z : EuclideanSpace ℝ ι) :
    pearsonGaussianMap p z = (Submodule.span ℝ {sqrtProbEuclid p})ᗮ.starProjection z := by
  rw [Submodule.starProjection_orthogonal, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply,
    Submodule.starProjection_unit_singleton ℝ (norm_sqrtProbEuclid p),
    pearsonGaussianMap_apply_eq_sub_inner_smul]

/-- Pushforward of `stdGaussian (EuclideanSpace ℝ ι)` under `pearsonGaussianMap p` is the centered
multivariate Gaussian law with covariance `pearsonProjMatrix p`. -/
theorem map_pearsonGaussianMap_stdGaussian (p : StdSimplex ℝ≥0 ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (pearsonGaussianMap p) =
      multivariateGaussian 0 (pearsonProjMatrix p) := by
  have hfun : (pearsonGaussianMap p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun x ↦ (pearsonProjMatrix p).toEuclideanLin x + 0 := by
    ext x j
    simp [pearsonGaussianMap]
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    simp
  rw [hstd, hfun, map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (pearsonProjMatrix p) 0]
  simp [transpose_pearsonProjMatrix, pearsonProjMatrix_mul_self]

/-- Random-variable form: if `Z` has law `stdGaussian (EuclideanSpace ℝ ι)` under `P`, then
`ω ↦ pearsonGaussianMap p (Z ω)` has law `multivariateGaussian 0 (pearsonProjMatrix p)`. -/
theorem hasLaw_pearsonGaussianMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (p : StdSimplex ℝ≥0 ι)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ pearsonGaussianMap p (Z ω))
      (multivariateGaussian 0 (pearsonProjMatrix p)) P :=
  (HasLaw.mk (by fun_prop) (map_pearsonGaussianMap_stdGaussian p)).fun_comp hZ

/-- The covariance matrix of `Y = pearsonGaussianMap p Z` for `Z ~ N(0, I)` equals
`pearsonProjMatrix p = 1 - √p √pᵀ`. -/
@[simp]
theorem covMatrix_map_pearsonGaussianMap_stdGaussian (p : StdSimplex ℝ≥0 ι) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map (pearsonGaussianMap p)) =
      pearsonProjMatrix p := by
  rw [map_pearsonGaussianMap_stdGaussian,
    covMatrix_multivariateGaussian 0 (posSemidef_pearsonProjMatrix p)]

/-- For `Z ~ stdGaussian (EuclideanSpace ℝ ι)`, the squared norm `‖pearsonGaussianMap p Z‖ ^ 2`
has exact law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem map_norm_sq_pearsonGaussianMap_stdGaussian (p : StdSimplex ℝ≥0 ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖pearsonGaussianMap p z‖ ^ 2) =
      chiSquaredMeasure ((Fintype.card ι : ℝ) - 1) := by
  simp_rw [pearsonGaussianMap_eq_starProjection p]
  rw [Submodule.map_norm_sq_starProjection_stdGaussian, finrank_orthogonal_sqrtProbEuclid]

/-- Random-variable form: if `Z` has law `stdGaussian (EuclideanSpace ℝ ι)` under `P`, then
`ω ↦ ‖pearsonGaussianMap p (Z ω)‖ ^ 2` has law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem hasLaw_norm_sq_pearsonGaussianMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (p : StdSimplex ℝ≥0 ι)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw (fun ω ↦ ‖pearsonGaussianMap p (Z ω)‖ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_pearsonGaussianMap_stdGaussian p)).fun_comp hZ

/-- For `Z ~ stdGaussian (EuclideanSpace ℝ ι)`, the expected squared norm
`∫ z, ‖pearsonGaussianMap p z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))` equals
`(Fintype.card ι : ℝ) - 1`. -/
@[simp]
theorem integral_norm_sq_pearsonGaussianMap_stdGaussian (p : StdSimplex ℝ≥0 ι) :
    ∫ z, ‖pearsonGaussianMap p z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      (Fintype.card ι : ℝ) - 1 := by
  have hdf : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have hpos : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_pos_of_stdSimplex p
    linarith
  calc
    ∫ z, ‖pearsonGaussianMap p z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))
        = ∫ x, x ∂((stdGaussian (EuclideanSpace ℝ ι)).map
            (fun z ↦ ‖pearsonGaussianMap p z‖ ^ 2)) :=
      (integral_map (by fun_prop) aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂(chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
      rw [map_norm_sq_pearsonGaussianMap_stdGaussian]
    _ = (Fintype.card ι : ℝ) - 1 := integral_id_chiSquaredMeasure hdf

end ProjectedGaussian

/-! ### 5. Weak Convergence of Multinomial Pearson Vectors and Chi-Squared Statistics -/

section MultivariateCLT

private lemma map_inner_right_multivariateGaussian_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m u : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) =
      gaussianReal ⟪m, u⟫ ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ := by
  have hcomm : (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) = fun z ↦ ⟪u, z⟫ := by
    ext z; exact real_inner_comm u z
  have hv : ⟪u, S.toEuclideanLin u⟫.toNNReal =
      ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ := by
    apply NNReal.coe_injective
    have heq : ⟪u, S.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ S.mulVec u.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, mul_comm]
    have hnn : 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp := hS.dotProduct_mulVec_nonneg u.ofLp
    rw [heq, Real.coe_toNNReal _ hnn]
    rfl
  rw [hcomm, TauCeti.Probability.map_inner_multivariateGaussian m u hS, real_inner_comm m u, hv]

private lemma variance_inner_right_eq_dotProduct_covMatrix_map_aux
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (u : EuclideanSpace ℝ ι) :
    Var[fun ω ↦ ⟪X ω, u⟫; P] = u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map X)).mulVec u.ofLp := by
  classical
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hcomm : (fun ω ↦ ⟪X ω, u⟫) = (fun z : EuclideanSpace ℝ ι ↦ ⟪u, z⟫) ∘ X := by
    ext ω; exact real_inner_comm u (X ω)
  rw [hcomm, ← variance_map (by fun_prop) hXm, ← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov hmap, TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmap u u]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

private lemma tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_aux
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hLp : MemLp (X 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P))
      atTop Z (fun _ ↦ P) P' := by
  have hS : (TauCeti.covMatrix (P.map (X 0))).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map (X 0))
      ((memLp_map_measure_iff aestronglyMeasurable_id hLp.aestronglyMeasurable.aemeasurable).mpr
        hLp)
  let F : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)
  have hmeas_sum (n : ℕ) : AEMeasurable (F n) P := by
    have hsum : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hident k).aemeasurable_fst
    exact (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (hsum.sub_const ((n : ℝ) • ∫ ω', X 0 ω' ∂P))
  have h1d_dir (u : EuclideanSpace ℝ ι) :
      TendstoInDistribution (fun n ω ↦ ⟪F n ω, u⟫) atTop (fun ω' ↦ ⟪Z ω', u⟫) (fun _ ↦ P) P' := by
    let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, u⟫
    have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
      (continuous_id.inner continuous_const).measurable
    have hY_indep : iIndepFun Y P := hindep.comp (fun _ z ↦ ⟪z, u⟫) (fun _ ↦ hproj_meas)
    have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P := (hident k).comp hproj_meas
    have hY_Lp : MemLp (Y 0) 2 P := by
      have h1 : Y 0 = ⇑(innerSL ℝ u) ∘ X 0 := by ext ω; exact real_inner_comm u (X 0 ω)
      rw [h1]; exact (innerSL ℝ u).comp_memLp' hLp
    have hY_mean : ∫ ω', Y 0 ω' ∂P = ⟪∫ ω', X 0 ω' ∂P, u⟫ := by
      have h1 : (fun ω' ↦ Y 0 ω') = fun ω' ↦ innerSL ℝ u (X 0 ω') := by
        ext ω'; exact real_inner_comm u (X 0 ω')
      rw [h1, (innerSL ℝ u).integral_comp_comm (hLp.integrable one_le_two), innerSL_apply_apply,
        real_inner_comm]
    let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp)
      (hS.dotProduct_mulVec_nonneg u.ofLp)
    have hv_eq : Var[Y 0; P].toNNReal = vu := by
      apply NNReal.coe_injective
      have hnn : 0 ≤ u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp :=
        hS.dotProduct_mulVec_nonneg u.ofLp
      rw [variance_inner_right_eq_dotProduct_covMatrix_map_aux hLp u, Real.coe_toNNReal _ hnn]
      rfl
    have h1d := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P' := gaussianReal 0 vu) (Y := id) (hv_eq ▸ HasLaw.id) hY_Lp hY_indep hY_ident
    have hpt (n : ℕ) (ω : Ω) :
        (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * ∫ ω', Y 0 ω' ∂P) = ⟪F n ω, u⟫ := by
      rw [real_inner_smul_left, inner_sub_left, sum_inner, real_inner_smul_left, hY_mean]
    have h1d' : TendstoInDistribution (fun n ω ↦ ⟪F n ω, u⟫) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 vu) := by simpa only [hpt] using h1d
    have hZu_map : P'.map (fun ω' ↦ ⟪Z ω', u⟫) = (gaussianReal 0 vu).map id := by
      change P'.map ((fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) ∘ Z) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hZ.aemeasurable,
        hZ.map_eq, map_inner_right_multivariateGaussian_aux 0 u hS, inner_zero_left,
        Measure.map_id]
      rfl
    have hpm : (⟨(gaussianReal 0 vu).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map (fun ω' ↦ ⟪Z ω', u⟫), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hZu_map.symm
    exact ⟨h1d'.forall_aemeasurable, hproj_meas.comp_aemeasurable hZ.aemeasurable,
      hpm ▸ h1d'.tendsto⟩
  rw [tendstoInDistribution_iff_forall_seq_tendsto hmeas_sum hZ.aemeasurable]
  intro s hs
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ hmeas_sum (s n))
    hZ.aemeasurable fun u ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one hZ.aemeasurable]
  exact (((h1d_dir u).comp_tendsto hs).tendsto_charFun 1).congr fun n ↦
    (charFun_map_eq_charFun_map_inner_one (hmeas_sum (s n)) u).symm

end MultivariateCLT

section WeakConvergence

private lemma inv_sqrt_smul_sum_pearsonVec_piSingle {ι Ω : Type*} [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) :
    (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, pearsonVec 1 p (Pi.single (X k ω) 1) =
      pearsonVec n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    ext j
    have heval : (∑ k ∈ Finset.range n, pearsonVec 1 p (Pi.single (X k ω) 1)) j =
        ∑ k ∈ Finset.range n, pearsonVec 1 p (Pi.single (X k ω) 1) j := by
      simp
    have hcount : (∑ k ∈ Finset.range n,
        ((Pi.single (M := fun _ : ι ↦ ℕ) (X k ω) 1 j : ℕ) : ℝ)) =
        (((Finset.range n).filter (fun k ↦ X k ω = j)).card : ℝ) := by
      have hnat := congrFun (Finset.sum_pi_single_one_eq_card_filter (Finset.range n)
        (fun k ↦ X k ω)) j
      simp only [Finset.sum_apply] at hnat
      exact_mod_cast hnat
    change (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, pearsonVec 1 p (Pi.single (X k ω) 1)) j = _
    rw [heval]
    simp only [pearsonVec_apply, Nat.cast_one, one_mul]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hcount, Real.sqrt_mul hn_pos.le, ← div_div]
    ring

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Multinomial Pearson vector central limit theorem**: for an i.i.d. sequence `X : ℕ → Ω → ι`
drawn from `categoricalMeasure p` with strictly positive cell weights `hp : ∀ j, 0 < p.weights j`,
the normalized Pearson cell-frequency residual vectors `pearsonVec n p (ν n ω)` converge in
distribution as `n → ∞` to `pearsonGaussianMap p (Z ω')` for any standard Gaussian vector `Z`. -/
theorem tendstoInDistribution_pearsonVec_card_filter {p : StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} {Z : Ω' → EuclideanSpace ℝ ι} (hp : ∀ j, 0 < p.weights j)
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P') :
    TendstoInDistribution
      (fun n ω ↦ pearsonVec n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card))
      atTop (fun ω' ↦ pearsonGaussianMap p (Z ω')) (fun _ ↦ P) P' := by
  let f : ι → EuclideanSpace ℝ ι := fun x ↦ pearsonVec 1 p (Pi.single x 1)
  have hf : Measurable f := (measurable_pearsonVec 1 p).comp (measurable_of_countable _)
  let W : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ f (X k ω)
  have hW_indep : iIndepFun W P := hindep.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hW_law (k : ℕ) : HasLaw (W k) ((multinomialMeasure 1 p).map (pearsonVec 1 p)) P := by
    have h1 : HasLaw (fun ω ↦ Pi.single (X k ω) (1 : ℕ)) (multinomialMeasure 1 p) P :=
      (hasLaw_piSingle_categoricalMeasure p).comp (hX k)
    exact (HasLaw.mk (measurable_pearsonVec 1 p).aemeasurable rfl).fun_comp h1
  have hW_ident (k : ℕ) : IdentDistrib (W k) (W 0) P P :=
    ⟨(hW_law k).aemeasurable, (hW_law 0).aemeasurable,
      (hW_law k).map_eq.trans (hW_law 0).map_eq.symm⟩
  have hW_Lp : MemLp (W 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hW_law 0).aemeasurable).mp
      ((hW_law 0).map_eq.symm ▸ memLp_id_map_pearsonVec_multinomialMeasure 1 p)
  have hW_mean : ∫ ω', W 0 ω' ∂P = 0 := by
    rw [(hW_law 0).integral_eq, integral_id_map_pearsonVec_multinomialMeasure]
  have hW_cov : TauCeti.covMatrix (P.map (W 0)) = pearsonProjMatrix p := by
    rw [(hW_law 0).map_eq, covMatrix_map_pearsonVec_eq_pearsonProjMatrix zero_lt_one hp]
  have hZ_proj : HasLaw (fun ω' ↦ pearsonGaussianMap p (Z ω'))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (W 0)))) P' := by
    rw [hW_cov]
    exact hasLaw_pearsonGaussianMap p hZ
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_aux
    hW_indep hW_ident hW_Lp hZ_proj
  have hpt : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, W k ω - (n : ℝ) • ∫ ω', W 0 ω' ∂P)) =
      fun n ω ↦ pearsonVec n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card) := by
    ext n ω j
    rw [hW_mean, smul_zero, sub_zero]
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v j)
      (inv_sqrt_smul_sum_pearsonVec_piSingle p X n ω)
  rwa [hpt] at hclt

/-- **Pearson chi-squared asymptotic convergence (projected Gaussian form)**: under the hypotheses
of `tendstoInDistribution_pearsonVec_card_filter`, `chiSqStat n p (ν n ω)` converges in
distribution as `n → ∞` to `‖pearsonGaussianMap p (Z ω')‖ ^ 2`. -/
theorem tendstoInDistribution_chiSqStat_card_filter {p : StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} {Z : Ω' → EuclideanSpace ℝ ι} (hp : ∀ j, 0 < p.weights j)
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P') :
    TendstoInDistribution
      (fun n ω ↦ chiSqStat n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card))
      atTop (fun ω' ↦ ‖pearsonGaussianMap p (Z ω')‖ ^ 2) (fun _ ↦ P) P' := by
  have h := (tendstoInDistribution_pearsonVec_card_filter hp hindep hX hZ).continuous_comp
    (g := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (continuous_norm.pow 2)
  simpa only [Function.comp_def, ← chiSqStat_eq_norm_sq] using h

/-- **Pearson's classical chi-squared limit theorem**: for an i.i.d. categorical sequence with
strictly positive cell weights `hp`, `chiSqStat n p (ν n ω)` converges in distribution as `n → ∞`
to any random variable `Q` with law `chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)`. -/
theorem tendstoInDistribution_chiSqStat_card_filter_chiSquared {p : StdSimplex ℝ≥0 ι}
    {X : ℕ → Ω → ι} {Q : Ω' → ℝ} (hp : ∀ j, 0 < p.weights j)
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hQ : HasLaw Q (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) P') :
    TendstoInDistribution
      (fun n ω ↦ chiSqStat n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card))
      atTop Q (fun _ ↦ P) P' := by
  have hZ_id : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) := HasLaw.id
  have hlim := tendstoInDistribution_chiSqStat_card_filter hp hindep hX hZ_id
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖pearsonGaussianMap p z‖ ^ 2) =
      P'.map Q := (map_norm_sq_pearsonGaussianMap_stdGaussian p).trans hQ.map_eq.symm
  have hpm : (⟨(stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖pearsonGaussianMap p z‖ ^ 2),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hlim.forall_aemeasurable, hQ.aemeasurable, hpm ▸ hlim.tendsto⟩

end WeakConvergence

/-! ### 6. Householder Reflection Operator Between Chi-Squared Projections -/

section ReflectionOperator

variable {ι : Type*} [Fintype ι]

/-- Scalar normalization coefficient `c₀ = 2 / ((u - v) ⬝ᵥ (u - v))` of the Householder reflection
between vectors `u` and `v` (evaluating to `0` at `u = v`). -/
def unitReflectCoeff (u v : ι → ℝ) : ℝ :=
  2 / ((u - v) ⬝ᵥ (u - v))

/-- Unfolding lemma for `Papers.arxiv_2101_07795.unitReflectCoeff`. -/
lemma unitReflectCoeff_def (u v : ι → ℝ) :
    unitReflectCoeff u v = 2 / ((u - v) ⬝ᵥ (u - v)) :=
  rfl

@[simp, grind =]
lemma unitReflectCoeff_self (u : ι → ℝ) :
    unitReflectCoeff u u = 0 := by
  simp [unitReflectCoeff]

/-- Symmetry `unitReflectCoeff u v = unitReflectCoeff v u`. -/
theorem unitReflectCoeff_comm (u v : ι → ℝ) :
    unitReflectCoeff u v = unitReflectCoeff v u := by
  have hsub : v - u = -(u - v) := (neg_sub u v).symm
  rw [unitReflectCoeff_def, unitReflectCoeff_def, hsub, neg_dotProduct_neg]

private lemma dotProduct_sub_self_nonneg (u v : ι → ℝ) :
    0 ≤ (u - v) ⬝ᵥ (u - v) :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i - v i)

private lemma dotProduct_sub_self_eq_zero_iff (u v : ι → ℝ) :
    (u - v) ⬝ᵥ (u - v) = 0 ↔ u = v := by
  simp only [dotProduct, Pi.sub_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (u i - v i))]
  simp only [Finset.mem_univ, mul_self_eq_zero, sub_eq_zero, true_implies, funext_iff]

/-- Whenever `u ≠ v`, the squared Euclidean distance `(u - v) ⬝ᵥ (u - v)` is strictly positive. -/
theorem dotProduct_sub_self_pos_of_ne {u v : ι → ℝ} (huv : u ≠ v) :
    0 < (u - v) ⬝ᵥ (u - v) :=
  lt_of_le_of_ne (dotProduct_sub_self_nonneg u v)
    (Ne.symm ((dotProduct_sub_self_eq_zero_iff u v).not.mpr huv))

/-- Whenever `u ≠ v`, `unitReflectCoeff u v` is strictly positive. -/
theorem unitReflectCoeff_pos_of_ne {u v : ι → ℝ} (huv : u ≠ v) :
    0 < unitReflectCoeff u v :=
  div_pos two_pos (dotProduct_sub_self_pos_of_ne huv)

/-- For unit vectors `u` and `v`, `(u - v) ⬝ᵥ (u - v) = 2 * (1 - u ⬝ᵥ v)`. -/
theorem dotProduct_sub_self_of_unit {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (u - v) ⬝ᵥ (u - v) = 2 * (1 - u ⬝ᵥ v) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, dotProduct_comm v u]
  ring

/-- For distinct unit vectors `u ≠ v`, `1 - u ⬝ᵥ v` is strictly positive (hence nonzero). -/
theorem one_sub_dotProduct_pos_of_ne {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ≠ v) :
    0 < 1 - u ⬝ᵥ v := by
  have h := dotProduct_sub_self_pos_of_ne huv
  rw [dotProduct_sub_self_of_unit hu hv] at h
  linarith

/-- For all unit vectors `u` and `v` (`u ⬝ᵥ u = 1`, `v ⬝ᵥ v = 1`),
`unitReflectCoeff u v = 1 / (1 - u ⬝ᵥ v)` unconditionally (including at `u = v`, where both sides
equal `0`). -/
theorem unitReflectCoeff_eq_one_div {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    unitReflectCoeff u v = 1 / (1 - u ⬝ᵥ v) := by
  rw [unitReflectCoeff_def, dotProduct_sub_self_of_unit hu hv]
  by_cases hx : 1 - u ⬝ᵥ v = 0
  · simp [hx]
  · simpa using mul_div_mul_left (1 : ℝ) (1 - u ⬝ᵥ v) (two_ne_zero : (2 : ℝ) ≠ 0)

private lemma mul_vecMulVec_mul_transpose (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    A * Matrix.vecMulVec x y * Bᵀ = Matrix.vecMulVec (A *ᵥ x) (B *ᵥ y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

section DecidableEq

variable [DecidableEq ι]

/-- Householder reflection matrix `I - unitReflectCoeff u v • (u - v) (u - v)ᵀ` swapping unit
vectors `u` and `v` (and reducing to `1` when `u = v`). -/
def unitReflectMatrix (u v : ι → ℝ) : Matrix ι ι ℝ :=
  1 - unitReflectCoeff u v • Matrix.vecMulVec (u - v) (u - v)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.unitReflectMatrix`. -/
lemma unitReflectMatrix_def (u v : ι → ℝ) :
    unitReflectMatrix u v = 1 - unitReflectCoeff u v • Matrix.vecMulVec (u - v) (u - v) :=
  rfl

@[simp, grind =]
lemma unitReflectMatrix_apply (u v : ι → ℝ) (i j : ι) :
    unitReflectMatrix u v i j =
      (1 : Matrix ι ι ℝ) i j - unitReflectCoeff u v * ((u i - v i) * (u j - v j)) :=
  rfl

@[simp, grind =]
lemma unitReflectMatrix_self (u : ι → ℝ) :
    unitReflectMatrix u u = 1 := by
  simp [unitReflectMatrix]

/-- Symmetry in the vector arguments: `unitReflectMatrix u v = unitReflectMatrix v u`. -/
theorem unitReflectMatrix_comm (u v : ι → ℝ) :
    unitReflectMatrix u v = unitReflectMatrix v u := by
  ext i j
  rw [unitReflectMatrix_apply, unitReflectMatrix_apply, unitReflectCoeff_comm]
  ring

/-- Matrix symmetry `(unitReflectMatrix u v)ᵀ = unitReflectMatrix u v`. -/
@[simp, grind =]
theorem transpose_unitReflectMatrix (u v : ι → ℝ) :
    (unitReflectMatrix u v)ᵀ = unitReflectMatrix u v := by
  ext i j
  simp [unitReflectMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Action of `unitReflectMatrix u v` on an arbitrary vector `w : ι → ℝ`. -/
theorem unitReflectMatrix_mulVec (u v w : ι → ℝ) :
    unitReflectMatrix u v *ᵥ w =
      w - (unitReflectCoeff u v * ((u - v) ⬝ᵥ w)) • (u - v) := by
  rw [unitReflectMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, smul_smul]

/-- Involutive orthogonality `unitReflectMatrix u v * unitReflectMatrix u v = 1` for all vectors
`u, v : ι → ℝ` (including `u = v` and `u = -v`). -/
@[simp, grind =]
theorem unitReflectMatrix_mul_self (u v : ι → ℝ) :
    unitReflectMatrix u v * unitReflectMatrix u v = 1 := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hd : (u - v) ⬝ᵥ (u - v) ≠ 0 := (dotProduct_sub_self_pos_of_ne huv).ne'
    rw [unitReflectMatrix_def, mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, vecMulVec_mul_vecMulVec, smul_smul]
    have hcoeff : unitReflectCoeff u v * unitReflectCoeff u v * ((u - v) ⬝ᵥ (u - v)) =
        2 * unitReflectCoeff u v := by
      rw [unitReflectCoeff_def]
      field_simp [hd]
    rw [hcoeff, two_mul, add_smul]
    abel

/-- For unit vectors `u` and `v`, `unitReflectMatrix u v` maps `u` to `v`. -/
theorem unitReflectMatrix_mulVec_left {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    unitReflectMatrix u v *ᵥ u = v := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hd : (u - v) ⬝ᵥ (u - v) ≠ 0 := (dotProduct_sub_self_pos_of_ne huv).ne'
    have hdu : 2 * ((u - v) ⬝ᵥ u) = (u - v) ⬝ᵥ (u - v) := by
      rw [sub_dotProduct, hu, dotProduct_comm v u, dotProduct_sub_self_of_unit hu hv]
    have hc : unitReflectCoeff u v * ((u - v) ⬝ᵥ u) = 1 := by
      rw [unitReflectCoeff_def]
      field_simp [hd]
      exact hdu
    rw [unitReflectMatrix_mulVec, hc, one_smul, sub_sub_cancel]

/-- For unit vectors `u` and `v`, `unitReflectMatrix u v` maps `v` to `u`. -/
theorem unitReflectMatrix_mulVec_right {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    unitReflectMatrix u v *ᵥ v = u := by
  rw [unitReflectMatrix_comm, unitReflectMatrix_mulVec_left hv hu]

/-- Any vector `w` orthogonal to both `u` and `v` is fixed by `unitReflectMatrix u v`. -/
theorem unitReflectMatrix_mulVec_of_dotProduct_eq_zero {u v w : ι → ℝ} (huw : u ⬝ᵥ w = 0)
    (hvw : v ⬝ᵥ w = 0) :
    unitReflectMatrix u v *ᵥ w = w := by
  rw [unitReflectMatrix_mulVec, sub_dotProduct, huw, hvw, sub_zero, mul_zero, zero_smul, sub_zero]

/-- Conjugation of orthogonal projections: for unit vectors `u` and `v`,
`unitReflectMatrix u v * orthoProjMatrix u * unitReflectMatrix u v = orthoProjMatrix v`. -/
theorem unitReflectMatrix_conj_orthoProjMatrix {u v : ι → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) :
    unitReflectMatrix u v * orthoProjMatrix u * unitReflectMatrix u v = orthoProjMatrix v := by
  have hvec : unitReflectMatrix u v * Matrix.vecMulVec u u * unitReflectMatrix u v =
      Matrix.vecMulVec v v := by
    simpa only [transpose_unitReflectMatrix, unitReflectMatrix_mulVec_left hu hv] using
      mul_vecMulVec_mul_transpose (unitReflectMatrix u v) (unitReflectMatrix u v) u u
  rw [orthoProjMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    unitReflectMatrix_mul_self, hvec, orthoProjMatrix_def]

/-- Pearson reflection matrix `U_{√p, √r} = U₀` rotating between simplex probabilities `p` and
`r`. -/
def pearsonReflectMatrix (p r : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  unitReflectMatrix (sqrtProbVec p) (sqrtProbVec r)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonReflectMatrix`. -/
lemma pearsonReflectMatrix_def (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r = unitReflectMatrix (sqrtProbVec p) (sqrtProbVec r) :=
  rfl

@[simp, grind =]
lemma pearsonReflectMatrix_self (p : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p p = 1 :=
  unitReflectMatrix_self (sqrtProbVec p)

/-- Symmetry `pearsonReflectMatrix p r = pearsonReflectMatrix r p`. -/
theorem pearsonReflectMatrix_comm (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r = pearsonReflectMatrix r p :=
  unitReflectMatrix_comm (sqrtProbVec p) (sqrtProbVec r)

/-- Matrix symmetry `(pearsonReflectMatrix p r)ᵀ = pearsonReflectMatrix p r`. -/
@[simp, grind =]
theorem transpose_pearsonReflectMatrix (p r : StdSimplex ℝ≥0 ι) :
    (pearsonReflectMatrix p r)ᵀ = pearsonReflectMatrix p r :=
  transpose_unitReflectMatrix (sqrtProbVec p) (sqrtProbVec r)

/-- Involutive orthogonality `pearsonReflectMatrix p r * pearsonReflectMatrix p r = 1`. -/
@[simp, grind =]
theorem pearsonReflectMatrix_mul_self (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r * pearsonReflectMatrix p r = 1 :=
  unitReflectMatrix_mul_self (sqrtProbVec p) (sqrtProbVec r)

/-- `pearsonReflectMatrix p r` maps `sqrtProbVec p` to `sqrtProbVec r`. -/
@[simp, grind =]
theorem pearsonReflectMatrix_mulVec_sqrtProbVec_left (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r *ᵥ sqrtProbVec p = sqrtProbVec r :=
  unitReflectMatrix_mulVec_left (dotProduct_sqrtProbVec_self p) (dotProduct_sqrtProbVec_self r)

/-- `pearsonReflectMatrix p r` maps `sqrtProbVec r` to `sqrtProbVec p`. -/
@[simp, grind =]
theorem pearsonReflectMatrix_mulVec_sqrtProbVec_right (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r *ᵥ sqrtProbVec r = sqrtProbVec p :=
  unitReflectMatrix_mulVec_right (dotProduct_sqrtProbVec_self p) (dotProduct_sqrtProbVec_self r)

/-- `pearsonReflectMatrix p r` fixes every vector `w` orthogonal to both `sqrtProbVec p` and
`sqrtProbVec r`. -/
theorem pearsonReflectMatrix_mulVec_of_dotProduct_eq_zero (p r : StdSimplex ℝ≥0 ι) {w : ι → ℝ}
    (hpw : sqrtProbVec p ⬝ᵥ w = 0) (hrw : sqrtProbVec r ⬝ᵥ w = 0) :
    pearsonReflectMatrix p r *ᵥ w = w :=
  unitReflectMatrix_mulVec_of_dotProduct_eq_zero hpw hrw

/-- Covariance conjugation `U₀ π_{√p} U₀ = π_{√r}` between the `p`- and `r`-projected chi-squared
covariance matrices. -/
theorem pearsonReflectMatrix_conj_pearsonProjMatrix (p r : StdSimplex ℝ≥0 ι) :
    pearsonReflectMatrix p r * pearsonProjMatrix p * pearsonReflectMatrix p r =
      pearsonProjMatrix r :=
  unitReflectMatrix_conj_orthoProjMatrix (dotProduct_sqrtProbVec_self p)
    (dotProduct_sqrtProbVec_self r)

/-- Applying `Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)` twice is the identity on
`EuclideanSpace ℝ ι`, recovering `Y` from `U₀ Y` without loss of information. -/
@[simp]
theorem pearsonReflectMatrix_toEuclideanCLM_involutive (p r : StdSimplex ℝ≥0 ι)
    (y : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r) y) = y := by
  have hmul := map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) (pearsonReflectMatrix p r)
    (pearsonReflectMatrix p r)
  rw [pearsonReflectMatrix_mul_self, map_one] at hmul
  exact DFunLike.congr_fun hmul.symm y

/-- Involutive continuous linear equivalence on `EuclideanSpace ℝ ι` induced by
`pearsonReflectMatrix p r`, witnessing exact reversibility of the `p ↔ r` rotation. -/
def pearsonReflectEquiv (p r : StdSimplex ℝ≥0 ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearEquiv.equivOfInverse
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r))
    (pearsonReflectMatrix_toEuclideanCLM_involutive p r)
    (pearsonReflectMatrix_toEuclideanCLM_involutive p r)

/-- Unfolding lemma for `Papers.arxiv_2101_07795.pearsonReflectEquiv`. -/
lemma pearsonReflectEquiv_def (p r : StdSimplex ℝ≥0 ι) :
    (pearsonReflectEquiv p r : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r) :=
  rfl

@[simp, grind =]
lemma pearsonReflectEquiv_apply (p r : StdSimplex ℝ≥0 ι) (y : EuclideanSpace ℝ ι) :
    pearsonReflectEquiv p r y =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r) y :=
  rfl

@[simp, grind =]
lemma pearsonReflectEquiv_symm (p r : StdSimplex ℝ≥0 ι) :
    (pearsonReflectEquiv p r).symm = pearsonReflectEquiv p r :=
  rfl

/-- Pushforward of the `p`-projected standard Gaussian law under `pearsonReflectMatrix p r` equals
`multivariateGaussian 0 (pearsonProjMatrix r)`. -/
theorem map_pearsonReflectMatrix_pearsonGaussianMap_stdGaussian (p r : StdSimplex ℝ≥0 ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
          (pearsonGaussianMap p z)) =
      multivariateGaussian 0 (pearsonProjMatrix r) := by
  have hcomp :
      (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
        (pearsonGaussianMap p z)) =
      (fun y ↦ (pearsonReflectMatrix p r).toEuclideanLin y + 0) ∘ pearsonGaussianMap p := by
    ext z j
    simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_pearsonGaussianMap_stdGaussian,
    map_affine_multivariateGaussian 0 (posSemidef_pearsonProjMatrix p) (pearsonReflectMatrix p r) 0]
  simp [transpose_pearsonReflectMatrix, pearsonReflectMatrix_conj_pearsonProjMatrix]

/-- Covariance of `U₀ Y` (`Y = pearsonGaussianMap p Z`, `Z ~ N(0, I)`) equals
`pearsonProjMatrix r = I - √r √rᵀ`. -/
theorem covMatrix_map_pearsonReflectMatrix_pearsonGaussianMap (p r : StdSimplex ℝ≥0 ι) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map
        (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
          (pearsonGaussianMap p z))) =
      pearsonProjMatrix r := by
  rw [map_pearsonReflectMatrix_pearsonGaussianMap_stdGaussian,
    covMatrix_multivariateGaussian 0 (posSemidef_pearsonProjMatrix r)]

/-- If `Z` has law `stdGaussian (EuclideanSpace ℝ ι)` under `P`, then the reflected vector
`ω ↦ U₀ (π_{√p} (Z ω))` has law `multivariateGaussian 0 (pearsonProjMatrix r)`. -/
theorem hasLaw_pearsonReflectMatrix_pearsonGaussianMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} (p r : StdSimplex ℝ≥0 ι)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) :
    HasLaw
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
        (pearsonGaussianMap p (Z ω)))
      (multivariateGaussian 0 (pearsonProjMatrix r)) P :=
  (HasLaw.mk (by fun_prop)
    (map_pearsonReflectMatrix_pearsonGaussianMap_stdGaussian p r)).fun_comp hZ

/-- **Gaussian distributional equivalence under Pearson reflection**: if `Z` and `Z₁` are standard
Gaussian random vectors on probability spaces `(Ω, P)` and `(Ω₁, P₁)`, then the reflected
`p`-projected Gaussian vector `U₀ (π_{√p} Z)` and the `r`-projected Gaussian vector `T = π_{√r} Z₁`
are identically distributed. -/
theorem identDistrib_pearsonReflectMatrix_pearsonGaussianMap {Ω Ω₁ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω} {P₁ : Measure Ω₁}
    {Z : Ω → EuclideanSpace ℝ ι} {Z₁ : Ω₁ → EuclideanSpace ℝ ι}
    (p r : StdSimplex ℝ≥0 ι) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hZ₁ : HasLaw Z₁ (stdGaussian (EuclideanSpace ℝ ι)) P₁) :
    IdentDistrib
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
        (pearsonGaussianMap p (Z ω)))
      (fun ω₁ ↦ pearsonGaussianMap r (Z₁ ω₁)) P P₁ := by
  have h1 := hasLaw_pearsonReflectMatrix_pearsonGaussianMap p r hZ
  have h2 := hasLaw_pearsonGaussianMap r hZ₁
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- **Asymptotic multinomial rotation**: applying `pearsonReflectMatrix p r` to empirical
`p`-normalized Pearson residuals from i.i.d. `categoricalMeasure p` observations (`hp`) converges in
distribution as `n → ∞` to `T = pearsonGaussianMap r (Z₁ ω₁)`. -/
theorem tendstoInDistribution_pearsonReflectMatrix_pearsonVec_card_filter
    {Ω Ω₁ : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {p r : StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    {Z₁ : Ω₁ → EuclideanSpace ℝ ι} (hp : ∀ j, 0 < p.weights j)
    (hindep : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (categoricalMeasure p) P)
    (hZ₁ : HasLaw Z₁ (stdGaussian (EuclideanSpace ℝ ι)) P₁) :
    TendstoInDistribution
      (fun n ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
        (pearsonVec n p (fun j ↦ ((Finset.range n).filter (fun k ↦ X k ω = j)).card)))
      atTop (fun ω₁ ↦ pearsonGaussianMap r (Z₁ ω₁)) (fun _ ↦ P) P₁ := by
  have hstep := (tendstoInDistribution_pearsonVec_card_filter hp hindep hX hZ₁).continuous_comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)).continuous
  have hid := identDistrib_pearsonReflectMatrix_pearsonGaussianMap p r hZ₁ hZ₁
  have hpm : (⟨P₁.map (fun ω₁ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (pearsonReflectMatrix p r)
      (pearsonGaussianMap p (Z₁ ω₁))), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) =
      ⟨P₁.map (fun ω₁ ↦ pearsonGaussianMap r (Z₁ ω₁)), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hid.map_eq
  exact ⟨hstep.forall_aemeasurable, hid.aemeasurable_snd, hpm ▸ hstep.tendsto⟩

end DecidableEq

end ReflectionOperator

/-! ### 7. Concrete Non-Degenerate Three-Cell Witness -/

section Witness

/-- Concrete non-degenerate `Fin 3` witness with distinct strictly positive probability vectors
`p = (1/9, 4/9, 4/9)` and `r = (4/9, 1/9, 4/9)`, verifying `p ≠ r`, positive reflection
coefficient, swapping of `√p` and `√r`, projection covariance conjugation, and exact `χ²₂` law and
mean `2` under `stdGaussian (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_fin_three_pearson_reflection_witness :
    ∃ p r : StdSimplex ℝ≥0 (Fin 3),
      p ≠ r ∧
      (∀ j, 0 < p.weights j) ∧
      (∀ j, 0 < r.weights j) ∧
      0 < unitReflectCoeff (sqrtProbVec p) (sqrtProbVec r) ∧
      pearsonReflectMatrix p r *ᵥ sqrtProbVec p = sqrtProbVec r ∧
      pearsonReflectMatrix p r * pearsonProjMatrix p * pearsonReflectMatrix p r =
        pearsonProjMatrix r ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun z ↦ ‖pearsonGaussianMap p z‖ ^ 2) =
        chiSquaredMeasure 2 ∧
      ∫ z, ‖pearsonGaussianMap p z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 3))) = 2 := by
  let wp : Fin 3 → ℝ≥0 := ![1 / 9, 4 / 9, 4 / 9]
  let wr : Fin 3 → ℝ≥0 := ![4 / 9, 1 / 9, 4 / 9]
  let p : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wp
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        simp only [Finsupp.coe_equivFunOnFinite_symm, wp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ext
        push_cast
        norm_num }
  let r : StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm wr
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        simp only [Finsupp.coe_equivFunOnFinite_symm, wr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ext
        push_cast
        norm_num }
  have hne : p ≠ r := by
    intro h
    have h0 : p.weights 0 = r.weights 0 :=
      congrArg (fun q : StdSimplex ℝ≥0 (Fin 3) ↦ q.weights 0) h
    simp only [p, r, Finsupp.coe_equivFunOnFinite_symm, wp, wr, Matrix.cons_val_zero] at h0
    have h0' : ((1 / 9 : ℝ≥0) : ℝ) = ((4 / 9 : ℝ≥0) : ℝ) := congrArg NNReal.toReal h0
    norm_num at h0'
  have hp_pos : ∀ j : Fin 3, 0 < p.weights j := by
    intro j
    rw [← NNReal.coe_pos]
    fin_cases j <;> simp [p, wp]
  have hr_pos : ∀ j : Fin 3, 0 < r.weights j := by
    intro j
    rw [← NNReal.coe_pos]
    fin_cases j <;> simp [r, wr]
  have huv_ne : sqrtProbVec p ≠ sqrtProbVec r := mt sqrtProbVec_eq_iff.mp hne
  refine ⟨p, r, hne, hp_pos, hr_pos, unitReflectCoeff_pos_of_ne huv_ne,
    pearsonReflectMatrix_mulVec_sqrtProbVec_left p r,
    pearsonReflectMatrix_conj_pearsonProjMatrix p r, ?_, ?_⟩
  · rw [map_norm_sq_pearsonGaussianMap_stdGaussian]
    norm_num
  · rw [integral_norm_sq_pearsonGaussianMap_stdGaussian]
    norm_num

end Witness

end Papers.arxiv_2101_07795
