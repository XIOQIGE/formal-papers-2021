module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Probability.Moments.Central
public import TauCeti.Probability.Distributions.LogarithmicSeries.Transforms
public import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Innovation Distributions: Logarithmic, Kemp Poissonian Binomial, and Heine

Formalization of the innovation distributions and auxiliary infinite-product infrastructure from
Emad-Eldin A. A. Aly and Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the
backward approach* (`arXiv:2103.10471v1`):

1. **Logarithmic($p$) innovation properties**: probability generating function on `[-1, 1]`, zero in
   the interior of the exponential-integrability set, mean, true variance (together with a concrete
   counterexample at `p = 1 / 2` to the printed variance missing the numerator factor `p`),
   dispersion index, sharp dispersion trichotomy at `1 - exp (-1)`, factorial moments, and Stirling
   raw moments.
2. **Finite product expansions and Kemp's Poissonian Binomial$(m, q, c)$ distribution**:
   product-to-sum elementary symmetric expansion, $q$-binomial subset sum evaluation,
   `kempPoissonianBinomialMeasure` with normalization, global exponential integrability, product
   and expanded probability generating functions, explicit alternating probability mass function,
   mean, variance, and strict underdispersion.
3. **Heine$(\lambda, q)$ distribution and double infinite products**: `heineBeta`, `heineZeroMass`,
   `heineWeightReal`, `heineMeasure`, infinite-product evaluation of `heineZeroMass` via Euler's
   second $q$-exponential series (together with a counterexample at `lam = 1 / 2, q = 1 / 2` to the
   printed sign in the zero mass), normalization, singleton masses, infinite-product probability
   generating function for all `z : ℝ`, global exponential integrability, series formulas for the
   mean and variance, strict underdispersion, and double infinite product convergence and Fubini
   interchange theorems.

## Main declarations

- **Logarithmic($p$) innovations**:
  `Papers.arxiv_2103_10471.pgf_logarithmicSeriesMeasure_of_mem_Icc`,
  `Papers.arxiv_2103_10471.zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure`,
  `Papers.arxiv_2103_10471.integral_natCast_logarithmicSeriesMeasure`,
  `Papers.arxiv_2103_10471.variance_natCast_logarithmicSeriesMeasure`,
  `Papers.arxiv_2103_10471.logarithmicSeriesMeasure_printed_variance_counterexample`,
  `Papers.arxiv_2103_10471.dispersionIndex_logarithmicSeriesMeasure`,
  `Papers.arxiv_2103_10471.variance_lt_integral_logarithmicSeriesMeasure_iff`,
  `Papers.arxiv_2103_10471.variance_eq_integral_logarithmicSeriesMeasure_iff`,
  `Papers.arxiv_2103_10471.integral_lt_variance_logarithmicSeriesMeasure_iff`,
  `Papers.arxiv_2103_10471.factorialMoment_natCast_logarithmicSeriesMeasure`,
  `Papers.arxiv_2103_10471.moment_natCast_logarithmicSeriesMeasure`.
- **Lemma 2 and Kemp's Poissonian Binomial$(m, q, c)$**:
  `Papers.arxiv_2103_10471.prod_one_sub_eq_one_add_sum_powersetCard`,
  `Papers.arxiv_2103_10471.sum_powersetCard_pow_eq`,
  `Papers.arxiv_2103_10471.kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.kempPoissonianBinomialMeasure_def`,
  `Papers.arxiv_2103_10471.isProbabilityMeasure_kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.integrableExpSet_id_map_cast_kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.pgf_kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.pgf_kempPoissonianBinomialMeasure_eq_sum`,
  `Papers.arxiv_2103_10471.kempPoissonianBinomialMeasure_real_singleton`,
  `Papers.arxiv_2103_10471.integral_natCast_kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.variance_natCast_kempPoissonianBinomialMeasure`,
  `Papers.arxiv_2103_10471.variance_lt_integral_kempPoissonianBinomialMeasure`.
- **Heine$(\lambda, q)$ and double infinite products**: `Papers.arxiv_2103_10471.heineBeta`,
  `Papers.arxiv_2103_10471.heineZeroMass`, `Papers.arxiv_2103_10471.heineWeightReal`,
  `Papers.arxiv_2103_10471.heineMeasure`, `Papers.arxiv_2103_10471.hasProd_one_add_mul_pow`,
  `Papers.arxiv_2103_10471.hasProd_inv_one_add_mul_pow_heineZeroMass`,
  `Papers.arxiv_2103_10471.heine_printed_zero_mass_counterexample`,
  `Papers.arxiv_2103_10471.isProbabilityMeasure_heineMeasure`,
  `Papers.arxiv_2103_10471.heineMeasure_real_singleton`,
  `Papers.arxiv_2103_10471.integrable_pow_heineMeasure`,
  `Papers.arxiv_2103_10471.pgf_heineMeasure_eq_qPochhammerInf`,
  `Papers.arxiv_2103_10471.hasProd_heineBeta_pgf_heineMeasure`,
  `Papers.arxiv_2103_10471.pgf_heineMeasure_eq_tprod`,
  `Papers.arxiv_2103_10471.integrableExpSet_id_map_cast_heineMeasure`,
  `Papers.arxiv_2103_10471.integral_natCast_heineMeasure`,
  `Papers.arxiv_2103_10471.variance_natCast_heineMeasure`,
  `Papers.arxiv_2103_10471.variance_lt_integral_heineMeasure`,
  `Papers.arxiv_2103_10471.hasProd_one_add_of_summable_abs`,
  `Papers.arxiv_2103_10471.tendsto_prod_Iic_one_add_of_summable_abs`,
  `Papers.arxiv_2103_10471.hasProd_tprod_one_add_left_of_summable_abs`,
  `Papers.arxiv_2103_10471.hasProd_tprod_one_add_right_of_summable_abs`,
  `Papers.arxiv_2103_10471.tprod_one_add_comm_of_summable_abs`,
  `Papers.arxiv_2103_10471.tendsto_prod_Iic_iterated_of_tendsto_prod_Iic`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2103.10471v1`):

- Section 3, `\label{logpgf}`, `\label{factmom_log}`, `\label{mom_log}`:
  `TauCeti.Probability.pgf_logarithmicSeriesMeasure`, `pgf_logarithmicSeriesMeasure_of_mem_Icc`,
  `zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure`,
  `integral_natCast_logarithmicSeriesMeasure`, `variance_natCast_logarithmicSeriesMeasure`,
  `logarithmicSeriesMeasure_printed_variance_counterexample`,
  `dispersionIndex_logarithmicSeriesMeasure`,
  `variance_lt_integral_logarithmicSeriesMeasure_iff`,
  `variance_eq_integral_logarithmicSeriesMeasure_iff`,
  `integral_lt_variance_logarithmicSeriesMeasure_iff`,
  `factorialMoment_natCast_logarithmicSeriesMeasure`,
  `moment_natCast_logarithmicSeriesMeasure`.
- Section 6 and Appendix Lemma 2, `\label{temp_1}`, `\label{temp_2}`, `\label{pgf_Po_Bin}`,
  `\label{temp_3}`, `\label{pmf_Po_Bin}`:
  `prod_one_sub_eq_one_add_sum_powersetCard`, `sum_powersetCard_pow_eq`,
  `kempPoissonianBinomialMeasure`, `pgf_kempPoissonianBinomialMeasure`,
  `pgf_kempPoissonianBinomialMeasure_eq_sum`, `kempPoissonianBinomialMeasure_real_singleton`,
  `integral_natCast_kempPoissonianBinomialMeasure`,
  `variance_natCast_kempPoissonianBinomialMeasure`,
  `variance_lt_integral_kempPoissonianBinomialMeasure`.
- Section 7, `\label{Heine_pgf}`, `\label{Heine_pmf}`, `\label{Heine_mean_var}`:
  `heineBeta`, `heineZeroMass`, `heineWeightReal`, `heineMeasure`, `hasProd_one_add_mul_pow`,
  `hasProd_inv_one_add_mul_pow_heineZeroMass`, `heine_printed_zero_mass_counterexample`,
  `isProbabilityMeasure_heineMeasure`, `heineMeasure_real_singleton`, `integrable_pow_heineMeasure`,
  `pgf_heineMeasure_eq_qPochhammerInf`, `hasProd_heineBeta_pgf_heineMeasure`,
  `pgf_heineMeasure_eq_tprod`, `integrableExpSet_id_map_cast_heineMeasure`,
  `integral_natCast_heineMeasure`, `variance_natCast_heineMeasure`,
  `variance_lt_integral_heineMeasure`, `hasProd_one_add_of_summable_abs`,
  `tendsto_prod_Iic_one_add_of_summable_abs`, `hasProd_tprod_one_add_left_of_summable_abs`,
  `hasProd_tprod_one_add_right_of_summable_abs`, `tprod_one_add_comm_of_summable_abs`,
  `tendsto_prod_Iic_iterated_of_tendsto_prod_Iic`.

## Formalization notes

- **Logarithmic variance (Section 3, line 471)**: the printed expression
  `-(p + \ln \overline{p}) / (\overline{p} \ln \overline{p})^2` omits a numerator factor `p`;
  the true variance is `-p * (p + Real.log (1 - p)) / ((1 - p) ^ 2 * Real.log (1 - p) ^ 2)`
  (disproved as printed at `p = 1 / 2` in
  `logarithmicSeriesMeasure_printed_variance_counterexample`).
- **Heine zero mass (Section 7, line 1235, `\label{Heine_pmf}`)**: the printed expression
  `\prod_{j=0}^\infty (1 - \lambda q^j)^{-1}` has `-` instead of `+`; for `lam = 1 / 2` and
  `q = 1 / 2`, the product converges to a value strictly greater than `1`
  (`heine_printed_zero_mass_counterexample`), whereas the repaired zero mass is
  `\prod_{j=0}^\infty (1 + \lambda q^j)^{-1} = ((-\lambda; q)_\infty)^{-1}`.
- **Poissonian Binomial parameter label (Section 6, lines 1120–1122)**: `n` appears in place of
  `m` in `(1 - q^n) c / (1 - q)` and `(1 - q^{2n}) c^2 / (1 - q^2)`.
- **Appendix Lemma 2(2) (`\label{temp_2}`)**: stated with `∀ l ∈ Finset.range k, α ^ (l + 1) ≠ 1`
  (automatically satisfied under the standing assumption `0 < α < 1`) to exclude division by `0`
  at `α = -1` when `2 ≤ k`.
-/

@[expose] public section

namespace Papers.arxiv_2103_10471

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Section 1: Logarithmic(p) innovation properties -/

section Logarithmic

open TauCeti.Probability

/-- Probability-generating function of `logarithmicSeriesMeasure p` on `[-1, 1]` for `0 < p < 1`.
See also `TauCeti.Probability.pgf_logarithmicSeriesMeasure` for the full disk `|p * z| < 1`. -/
theorem pgf_logarithmicSeriesMeasure_of_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) :
    pgf id (logarithmicSeriesMeasure p) z = Real.log (1 - p * z) / Real.log (1 - p) := by
  have habs : |p * z| < 1 := by
    rw [abs_mul, abs_of_pos hp0]
    exact (mul_le_of_le_one_right hp0.le (abs_le.mpr hz)).trans_lt hp1
  exact pgf_logarithmicSeriesMeasure hp0 hp1 habs

/-- Zero belongs to the interior of the exponential-integrability domain of the real cast of
`logarithmicSeriesMeasure p` for `0 < p < 1`. -/
theorem zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (0 : ℝ) ∈ interior
      (integrableExpSet id ((logarithmicSeriesMeasure p).map (Nat.cast : ℕ → ℝ))) := by
  rw [integrableExpSet_id_map_cast_logarithmicSeriesMeasure hp0 hp1, interior_Iio]
  exact neg_pos.mpr (Real.log_neg hp0 hp1)

/-- Mean of `logarithmicSeriesMeasure p` for `0 < p < 1`:
`∫ k, (k : ℝ) ∂logarithmicSeriesMeasure p = -p / ((1 - p) * Real.log (1 - p))`. -/
theorem integral_natCast_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p = -p / ((1 - p) * Real.log (1 - p)) := by
  have h := integral_id_map_cast_logarithmicSeriesMeasure hp0 hp1
  rw [integral_map (f := fun x : ℝ ↦ x) (Measurable.of_discrete.aemeasurable)
    (continuous_id.aestronglyMeasurable)] at h
  exact h

/-- Variance of `logarithmicSeriesMeasure p` for `0 < p < 1`:
`Var[Nat.cast; logarithmicSeriesMeasure p] =
  -p * (p + log (1 - p)) / ((1 - p)^2 * log (1 - p)^2)`. -/
theorem variance_natCast_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) =
      -p * (p + Real.log (1 - p)) / ((1 - p) ^ 2 * Real.log (1 - p) ^ 2) := by
  have h := variance_id_map_cast_logarithmicSeriesMeasure hp0 hp1
  rw [variance_id_map (Measurable.of_discrete.aemeasurable)] at h
  exact h

/-- Counterexample at `p = 1 / 2` (which satisfies `0 < p < 1`) showing that the printed variance
formula `-(p + log (1 - p)) / ((1 - p) * log (1 - p))^2` (omitting a factor of `p` in the
numerator) is unequal to the true variance of `logarithmicSeriesMeasure (1 / 2)`. -/
theorem logarithmicSeriesMeasure_printed_variance_counterexample :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure (1 / 2)) ≠
      -(1 / 2 + Real.log (1 - 1 / 2)) / ((1 - 1 / 2) * Real.log (1 - 1 / 2)) ^ 2 := by
  rw [variance_natCast_logarithmicSeriesMeasure (by norm_num) (by norm_num)]
  have hexp_lt : Real.exp (1 / 2) < 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hlog2 : 1 / 2 < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log two_pos]
    exact hexp_lt
  have hlog_half : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hnum : (1 / 2 : ℝ) + Real.log (1 - 1 / 2) ≠ 0 := by linarith
  have hlog_ne : Real.log (1 - 1 / 2 : ℝ) ≠ 0 := by
    have : Real.log 2 > 0 := Real.log_pos one_lt_two
    linarith
  have hhalf : (1 - 1 / 2 : ℝ) ≠ 0 := by norm_num
  intro heq
  have hmul := congrArg (· * ((1 - 1 / 2 : ℝ) ^ 2 * Real.log (1 - 1 / 2 : ℝ) ^ 2)) heq
  field_simp at hmul
  linarith

/-- Dispersion index `Var / E` of `logarithmicSeriesMeasure p` for `0 < p < 1`:
`I = (p + log (1 - p)) / ((1 - p) * log (1 - p))`. -/
theorem dispersionIndex_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) /
        (∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p) =
      (p + Real.log (1 - p)) / ((1 - p) * Real.log (1 - p)) := by
  rw [variance_natCast_logarithmicSeriesMeasure hp0 hp1,
    integral_natCast_logarithmicSeriesMeasure hp0 hp1]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  field_simp

private lemma variance_sub_integral_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) -
        (∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p) =
      -(p ^ 2 * (1 + Real.log (1 - p))) / ((1 - p) ^ 2 * Real.log (1 - p) ^ 2) := by
  rw [variance_natCast_logarithmicSeriesMeasure hp0 hp1,
    integral_natCast_logarithmicSeriesMeasure hp0 hp1]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  field_simp
  ring

/-- `logarithmicSeriesMeasure p` is strictly underdispersed if and only if `p < 1 - exp (-1)`. -/
theorem variance_lt_integral_logarithmicSeriesMeasure_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) <
        ∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p ↔
      p < 1 - Real.exp (-1) := by
  have hden : 0 < (1 - p) ^ 2 * Real.log (1 - p) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp1.ne'))
      (sq_pos_of_ne_zero (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne)
  rw [← sub_neg, variance_sub_integral_logarithmicSeriesMeasure hp0 hp1, div_neg_iff,
    or_iff_right (not_and_of_not_right _ hden.not_gt)]
  simp only [hden, and_true, neg_lt_zero]
  rw [mul_pos_iff_of_pos_left (sq_pos_of_pos hp0), ← neg_lt_iff_pos_add',
    Real.lt_log_iff_exp_lt (sub_pos.mpr hp1)]
  constructor <;> intro h <;> linarith

/-- `logarithmicSeriesMeasure p` is equidispersed if and only if `p = 1 - exp (-1)`. -/
theorem variance_eq_integral_logarithmicSeriesMeasure_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) =
        ∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p ↔
      p = 1 - Real.exp (-1) := by
  have hden : (1 - p) ^ 2 * Real.log (1 - p) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp1.ne'))
      (pow_ne_zero 2 (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne)
  rw [← sub_eq_zero, variance_sub_integral_logarithmicSeriesMeasure hp0 hp1, div_eq_zero_iff,
    or_iff_left hden, neg_eq_zero, mul_eq_zero, or_iff_right (pow_ne_zero 2 hp0.ne')]
  rw [add_eq_zero_iff_eq_neg']
  constructor
  · intro h
    have he := congrArg Real.exp h
    rw [Real.exp_log (sub_pos.mpr hp1)] at he
    linarith
  · intro h
    have h1p : 1 - p = Real.exp (-1) := by linarith
    rw [h1p, Real.log_exp]

/-- `logarithmicSeriesMeasure p` is strictly overdispersed if and only if `1 - exp (-1) < p`. -/
theorem integral_lt_variance_logarithmicSeriesMeasure_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p <
        variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) ↔
      1 - Real.exp (-1) < p := by
  have h1 := (variance_lt_integral_logarithmicSeriesMeasure_iff hp0 hp1).not
  have h2 := (variance_eq_integral_logarithmicSeriesMeasure_iff hp0 hp1).not
  constructor
  · intro h
    have hle : 1 - Real.exp (-1) ≤ p := not_lt.mp (h1.mp (not_lt_of_gt h))
    exact lt_of_le_of_ne hle (Ne.symm (h2.mp (ne_of_gt h)))
  · intro h
    have hle : ∫ k : ℕ, (k : ℝ) ∂logarithmicSeriesMeasure p ≤
        variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) :=
      not_lt.mp (h1.mpr (not_lt_of_gt h))
    exact lt_of_le_of_ne hle (Ne.symm (h2.mpr (ne_of_gt h)))

private lemma iteratedDeriv_log_one_sub_mul {p : ℝ} (hp0 : 0 < p) (k : ℕ) :
    ∀ z < p⁻¹, iteratedDeriv (k + 1) (fun u : ℝ ↦ Real.log (1 - p * u)) z =
      -(p ^ (k + 1) * (k.factorial : ℝ)) / (1 - p * z) ^ (k + 1) := by
  induction k with
  | zero =>
    intro z hz
    have hpos : 0 < 1 - p * z := sub_pos.mpr
      ((mul_lt_mul_of_pos_left hz hp0).trans_eq (mul_inv_cancel₀ hp0.ne'))
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 - p * u)) (-p / (1 - p * z)) z := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - p * u) (-p) z := by
        simpa using ((hasDerivAt_id z).const_mul p).const_sub 1
      exact h1.log hpos.ne'
    simpa [iteratedDeriv_one] using hd.deriv
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ Real.log (1 - p * u)) =ᶠ[𝓝 z]
        fun u ↦ -(p ^ (k + 1) * (k.factorial : ℝ)) * ((1 - p * u) ^ (k + 1))⁻¹ := by
      filter_upwards [Iio_mem_nhds hz] with u hu
      rw [ih u hu, div_eq_mul_inv]
    have hpos : 0 < 1 - p * z := sub_pos.mpr
      ((mul_lt_mul_of_pos_left hz hp0).trans_eq (mul_inv_cancel₀ hp0.ne'))
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 - p * u) ^ (k + 1))
        ((k + 1 : ℕ) * (1 - p * z) ^ k * (-p)) z := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - p * u) (-p) z := by
        simpa using ((hasDerivAt_id z).const_mul p).const_sub 1
      exact h1.pow (k + 1)
    have hinv : HasDerivAt (fun u : ℝ ↦ -(p ^ (k + 1) * (k.factorial : ℝ)) *
          ((1 - p * u) ^ (k + 1))⁻¹)
        (-(p ^ (k + 1) * (k.factorial : ℝ)) *
          (-((k + 1 : ℕ) * (1 - p * z) ^ k * (-p)) / ((1 - p * z) ^ (k + 1)) ^ 2)) z :=
      (HasDerivAt.inv hpow (pow_ne_zero (k + 1) hpos.ne')).const_mul
        (-(p ^ (k + 1) * (k.factorial : ℝ)))
    rw [iteratedDeriv_succ, hev.deriv_eq, hinv.deriv]
    have h1pz : 1 - p * z ≠ 0 := hpos.ne'
    rw [Nat.factorial_succ, pow_succ p (k + 1), pow_succ (1 - p * z) (k + 1)]
    push_cast
    field_simp
    ring

/-- Factorial moments of `logarithmicSeriesMeasure p` for `0 < p < 1` and `1 ≤ r`:
`μ_{[r]} = - (p ^ r * (r - 1)!) / ((1 - p) ^ r * log (1 - p))`. -/
theorem factorialMoment_natCast_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r (logarithmicSeriesMeasure p) =
      -(p ^ r * ((r - 1).factorial : ℝ)) / ((1 - p) ^ r * Real.log (1 - p)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have ht0 : 0 < -Real.log p / 2 := half_pos (neg_pos.mpr (Real.log_neg hp0 hp1))
  have ht_mem : -Real.log p / 2 ∈
      integrableExpSet id ((logarithmicSeriesMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [integrableExpSet_id_map_cast_logarithmicSeriesMeasure hp0 hp1]
    change -Real.log p / 2 < -Real.log p
    linarith
  have hExp : Integrable (fun n : ℕ ↦ Real.exp ((-Real.log p / 2) * (n : ℝ)))
      (logarithmicSeriesMeasure p) := by
    have ht' : Integrable (fun x : ℝ ↦ Real.exp ((-Real.log p / 2) * x))
        ((logarithmicSeriesMeasure p).map (Nat.cast : ℕ → ℝ)) := ht_mem
    exact (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp ht'
  have hpgf := iteratedDeriv_pgf_one ht0 hExp (k + 1)
  have hev : pgf id (logarithmicSeriesMeasure p) =ᶠ[𝓝 (1 : ℝ)]
      fun z ↦ (Real.log (1 - p))⁻¹ * Real.log (1 - p * z) := by
    have h1_lt : (1 : ℝ) < p⁻¹ := one_lt_inv₀ hp0 |>.mpr hp1
    have hneg_lt : -p⁻¹ < (1 : ℝ) := by linarith
    filter_upwards [Ioo_mem_nhds hneg_lt h1_lt] with z hz
    have habs : |p * z| < 1 := by
      have hzabs : |z| < p⁻¹ := abs_lt.mpr hz
      rw [abs_mul, abs_of_pos hp0]
      exact (mul_lt_mul_of_pos_left hzabs hp0).trans_eq (mul_inv_cancel₀ hp0.ne')
    rw [pgf_logarithmicSeriesMeasure hp0 hp1 habs, div_eq_inv_mul]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  rw [factorialMoment_natCast, ← hpgf, hev.iteratedDeriv_eq,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_log_one_sub_mul hp0 k 1 (one_lt_inv₀ hp0 |>.mpr hp1)]
  simp only [Nat.add_sub_cancel, mul_one]
  field_simp

/-- Raw moments of `logarithmicSeriesMeasure p` for `0 < p < 1` and `1 ≤ r`, expressed via
Stirling numbers of the second kind:
`μ_r = -(1 / log (1 - p)) * ∑ j ∈ Icc 1 r, S(r, j) * p^j * (j - 1)! / (1 - p)^j`. -/
theorem moment_natCast_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    moment (fun k : ℕ ↦ (k : ℝ)) r (logarithmicSeriesMeasure p) =
      -(1 / Real.log (1 - p)) * ∑ j ∈ Finset.Icc 1 r,
        (Nat.stirlingSecond r j : ℝ) * (p ^ j * ((j - 1).factorial : ℝ) / (1 - p) ^ j) := by
  have _ := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have hz := zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure hp0 hp1
  have hpow : ∀ j ≤ r, Integrable (fun k : ℕ ↦ (k : ℝ) ^ j) (logarithmicSeriesMeasure p) := by
    intro j _
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hj_lp : MemLp (id : ℝ → ℝ) j ((logarithmicSeriesMeasure p).map (Nat.cast : ℕ → ℝ)) :=
        memLp_of_mem_interior_integrableExpSet hz j
      have hj_pow : Integrable (fun x : ℝ ↦ x ^ j)
          ((logarithmicSeriesMeasure p).map (Nat.cast : ℕ → ℝ)) :=
        (hj_lp.integrable_norm_pow hj0).mono' (hj_lp.aestronglyMeasurable.pow j)
          (Eventually.of_forall fun _ ↦ by simp)
      exact (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp hj_pow
  rw [moment_eq_sum_stirlingSecond_factorialMoment hpow, Finset.sum_range_succ']
  have hst0 : Nat.stirlingSecond r 0 = 0 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
    exact Nat.stirlingSecond_succ_zero r'
  simp only [hst0, Nat.cast_zero, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 r = (Finset.range r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hj1, hjr⟩
      exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hir, h⟩
      subst h
      omega
  rw [hIcc, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [factorialMoment_natCast_logarithmicSeriesMeasure hp0 hp1 (Nat.succ_pos j)]
  ring

end Logarithmic

/-! ### Section 2: Appendix Lemma 2 and Kemp's Poissonian Binomial(m, q, c) -/

section KempPoissonianBinomial

open TauCeti.Probability

/-- Elementary symmetric expansion of a finite product `∏_{i=0}^{n-1} (1 - a_i)`. -/
theorem prod_one_sub_eq_one_add_sum_powersetCard (n : ℕ) (a : ℕ → ℝ) :
    ∏ i ∈ Finset.range n, (1 - a i) =
      1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, a j := by
  classical
  have h1 : ∏ i ∈ Finset.range n, (1 - a i) =
      ∑ s ∈ (Finset.range n).powerset, ∏ j ∈ s, (-a j) := by
    simp_rw [sub_eq_add_neg]
    exact Finset.prod_one_add (Finset.range n)
  rw [h1, Finset.powerset_card_biUnion, Finset.card_range, Finset.sum_biUnion]
  · have hterm : ∀ k ∈ Finset.range (n + 1),
        (∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, (-a j)) =
          (-1 : ℝ) ^ k * ∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, a j := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      calc ∏ j ∈ s, (-a j)
          = ∏ j ∈ s, (-1 : ℝ) * a j := Finset.prod_congr rfl fun j _ ↦ neg_eq_neg_one_mul (a j)
        _ = (-1 : ℝ) ^ k * ∏ j ∈ s, a j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
    rw [add_comm]
    congr 1
    have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_map]
    rfl
  · exact ((Finset.range n).pairwise_disjoint_powersetCard).set_pairwise _

private lemma sum_powersetCard_pow_mul_prod_one_sub (n k : ℕ) (hk : k ≤ n) (α : ℝ) :
    (∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, α ^ j) *
        ∏ l ∈ Finset.range k, (1 - α ^ (l + 1)) =
      α ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - α ^ (n - l)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [Finset.powersetCard_zero]
  | succ n ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Finset.powersetCard_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rcases eq_or_lt_of_le hk with heq | hlt
    · have hmn : m = n := Nat.succ.inj heq
      subst hmn
      have hpc : (Finset.range (m + 1)).powersetCard (m + 1) = {Finset.range (m + 1)} := by
        simpa [Finset.card_range] using Finset.powersetCard_self (Finset.range (m + 1))
      rw [hpc, Finset.sum_singleton, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
        ← Nat.choose_two_right]
      congr 1
      rw [← Finset.prod_range_reflect (fun l ↦ 1 - α ^ (m + 1 - l)) (m + 1)]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hln : l < m + 1 := Finset.mem_range.mp hl
      rw [show m + 1 - (m + 1 - 1 - l) = l + 1 by omega]
    · have hm1_le : m + 1 ≤ n := Nat.lt_succ_iff.mp hlt
      have hm_le : m ≤ n := Nat.le_of_succ_le hm1_le
      have hrec : ∑ s ∈ (Finset.range (n + 1)).powersetCard (m + 1), ∏ j ∈ s, α ^ j =
          (∑ s ∈ (Finset.range n).powersetCard (m + 1), ∏ j ∈ s, α ^ j) +
            α ^ n * ∑ s ∈ (Finset.range n).powersetCard m, ∏ j ∈ s, α ^ j := by
        rw [Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self]
        rw [Finset.sum_union]
        · congr 1
          rw [Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hns : n ∉ s := fun hmem ↦ Finset.notMem_range_self
              ((Finset.mem_powersetCard.mp hs).1 hmem)
            rw [Finset.prod_insert hns]
          · intro s₁ hs₁ s₂ hs₂ hseq
            have h1 : n ∉ s₁ := fun hmem ↦ Finset.notMem_range_self
              ((Finset.mem_powersetCard.mp hs₁).1 hmem)
            have h2 : n ∉ s₂ := fun hmem ↦ Finset.notMem_range_self
              ((Finset.mem_powersetCard.mp hs₂).1 hmem)
            exact by rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hseq]
        · exact Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs₂
            exact Finset.notMem_range_self
              ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self n t))
      rw [hrec, add_mul, ih (m + 1) hm1_le]
      have hterm2 : α ^ n * (∑ s ∈ (Finset.range n).powersetCard m, ∏ j ∈ s, α ^ j) *
            ∏ l ∈ Finset.range (m + 1), (1 - α ^ (l + 1)) =
          α ^ n * α ^ (m.choose 2) * (1 - α ^ (m + 1)) *
            ∏ l ∈ Finset.range m, (1 - α ^ (n - l)) := by
        rw [Finset.prod_range_succ (fun l ↦ 1 - α ^ (l + 1)) m]
        calc α ^ n * (∑ s ∈ (Finset.range n).powersetCard m, ∏ j ∈ s, α ^ j) *
              ((∏ l ∈ Finset.range m, (1 - α ^ (l + 1))) * (1 - α ^ (m + 1)))
            = α ^ n * ((∑ s ∈ (Finset.range n).powersetCard m, ∏ j ∈ s, α ^ j) *
                ∏ l ∈ Finset.range m, (1 - α ^ (l + 1))) * (1 - α ^ (m + 1)) := by ring
          _ = α ^ n * (α ^ (m.choose 2) * ∏ l ∈ Finset.range m, (1 - α ^ (n - l))) *
                (1 - α ^ (m + 1)) := by rw [ih m hm_le]
          _ = α ^ n * α ^ (m.choose 2) * (1 - α ^ (m + 1)) *
                ∏ l ∈ Finset.range m, (1 - α ^ (n - l)) := by ring
      rw [hterm2, Finset.prod_range_succ (fun l ↦ 1 - α ^ (n - l)) m,
        Finset.prod_range_succ' (fun l ↦ 1 - α ^ (n + 1 - l)) m]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
      have hpow_nm : α ^ m * α ^ (n - m) = α ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hm_le]
      rw [hchoose, pow_add α (m.choose 2) m]
      calc α ^ (m.choose 2) * α ^ m * ((∏ l ∈ Finset.range m, (1 - α ^ (n - l))) *
            (1 - α ^ (n - m))) +
          α ^ n * α ^ (m.choose 2) * (1 - α ^ (m + 1)) *
            ∏ l ∈ Finset.range m, (1 - α ^ (n - l))
          = (α ^ (m.choose 2) * (α ^ m * (1 - α ^ (n - m)) + α ^ n * (1 - α ^ (m + 1)))) *
              ∏ l ∈ Finset.range m, (1 - α ^ (n - l)) := by ring
        _ = (α ^ (m.choose 2) * (α ^ m - α ^ m * α ^ (n - m) + α ^ n - α ^ n * α ^ (m + 1))) *
              ∏ l ∈ Finset.range m, (1 - α ^ (n - l)) := by ring
        _ = (α ^ (m.choose 2) * (α ^ m - α ^ n + α ^ n - α ^ n * (α ^ m * α))) *
              ∏ l ∈ Finset.range m, (1 - α ^ (n - l)) := by rw [hpow_nm, pow_succ]
        _ = α ^ (m.choose 2) * α ^ m * ((∏ l ∈ Finset.range m, (1 - α ^ (n - l))) *
              (1 - α ^ (n + 1))) := by rw [pow_succ α n]; ring

/-- Closed-form product evaluation for the elementary symmetric sum of powers `α ^ j`:
for `k ≤ n` and `∀ l ∈ Finset.range k, α ^ (l + 1) ≠ 1`,
`∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, α ^ j =
  α ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - α ^ (n - l)) / (1 - α ^ (l + 1))`.
Under the paper's standing assumption `0 < α < 1`, the nonvanishing condition holds for all `k`. -/
theorem sum_powersetCard_pow_eq {n k : ℕ} {α : ℝ} (hk : k ≤ n)
    (hα : ∀ l ∈ Finset.range k, α ^ (l + 1) ≠ 1) :
    ∑ s ∈ (Finset.range n).powersetCard k, ∏ j ∈ s, α ^ j =
      α ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - α ^ (n - l)) / (1 - α ^ (l + 1)) := by
  have hden : ∏ l ∈ Finset.range k, (1 - α ^ (l + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr (hα l hl).symm
  rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden]
  exact sum_powersetCard_pow_mul_prod_one_sub n k hk α

private lemma pow_succ_ne_one_of_nonneg_of_ne_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1) (l : ℕ) :
    q ^ (l + 1) ≠ 1 := by
  intro heq
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have : q ^ (l + 1) < 1 := pow_lt_one₀ hq0 hlt (Nat.succ_ne_zero l)
    linarith
  · exact hq1 rfl
  · have : 1 < q ^ (l + 1) := one_lt_pow₀ hgt (Nat.succ_ne_zero l)
    linarith

/-- Kemp's Poissonian Binomial$(m, q, c)$ distribution on `ℕ`, defined as the law of a sum of
independent Bernoulli$(c q^i)$ trials for `i = 0, ..., m - 1` when `q, c ∈ [0, 1]`, and
totalized to the zero measure otherwise. -/
noncomputable def kempPoissonianBinomialMeasure (m : ℕ) (q c : ℝ) : Measure ℕ :=
  if h : q ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1 then
    poissonBinomialMeasure fun i : Fin m ↦
      ⟨c * q ^ (i : ℕ), ⟨mul_nonneg h.2.1 (pow_nonneg h.1.1 _),
        (mul_le_of_le_one_left (pow_nonneg h.1.1 _) h.2.2).trans (pow_le_one₀ h.1.1 h.1.2)⟩⟩
  else 0

/-- Unfolding formula for `kempPoissonianBinomialMeasure`. -/
theorem kempPoissonianBinomialMeasure_def (m : ℕ) (q c : ℝ) :
    kempPoissonianBinomialMeasure m q c =
      if h : q ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1 then
        poissonBinomialMeasure fun i : Fin m ↦
          ⟨c * q ^ (i : ℕ), ⟨mul_nonneg h.2.1 (pow_nonneg h.1.1 _),
            (mul_le_of_le_one_left (pow_nonneg h.1.1 _) h.2.2).trans (pow_le_one₀ h.1.1 h.1.2)⟩⟩
      else 0 :=
  rfl

/-- Outside `[0, 1] × [0, 1]`, `kempPoissonianBinomialMeasure` is totalized to the zero measure. -/
@[grind =]
theorem kempPoissonianBinomialMeasure_eq_zero_of_not_mem (m : ℕ) {q c : ℝ}
    (h : ¬ (q ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1)) :
    kempPoissonianBinomialMeasure m q c = 0 := by
  rw [kempPoissonianBinomialMeasure_def, dite_eq_right]
  intro h'
  exact (h h').elim

/-- With `m = 0` trials in the valid parameter range, `kempPoissonianBinomialMeasure` is the
Dirac mass at `0`. -/
@[simp, grind =]
theorem kempPoissonianBinomialMeasure_zero_left {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    kempPoissonianBinomialMeasure 0 q c = Measure.dirac 0 := by
  rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
  exact poissonBinomialMeasure_of_isEmpty _

/-- `kempPoissonianBinomialMeasure m q c` is a probability measure for `q, c ∈ [0, 1]`. -/
theorem isProbabilityMeasure_kempPoissonianBinomialMeasure (m : ℕ) {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (kempPoissonianBinomialMeasure m q c) := by
  rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
  infer_instance

/-- Every exponential moment of the real cast of `kempPoissonianBinomialMeasure m q c` is finite,
since the measure has finite support. -/
@[simp, grind =]
theorem integrableExpSet_id_map_cast_kempPoissonianBinomialMeasure (m : ℕ) (q c : ℝ) :
    integrableExpSet id ((kempPoissonianBinomialMeasure m q c).map (Nat.cast : ℕ → ℝ)) =
      Set.univ := by
  by_cases h : q ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1
  · rw [kempPoissonianBinomialMeasure_def, dite_eq_left h]
    exact integrableExpSet_id_map_cast_poissonBinomialMeasure _
  · rw [kempPoissonianBinomialMeasure_eq_zero_of_not_mem m h]
    simp [integrableExpSet]

/-- Product form of the probability generating function of `kempPoissonianBinomialMeasure m q c`:
`pgf id (kempPoissonianBinomialMeasure m q c) z = ∏_{i=0}^{m-1} (1 - c q^i (1 - z))`. -/
theorem pgf_kempPoissonianBinomialMeasure (m : ℕ) {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    pgf id (kempPoissonianBinomialMeasure m q c) z =
      ∏ i ∈ Finset.range m, (1 - c * q ^ i * (1 - z)) := by
  rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩, pgf_poissonBinomialMeasure]
  dsimp only
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - c * q ^ i + c * q ^ i * z) m]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

private noncomputable def kempCoeff (m : ℕ) (q c : ℝ) (k : ℕ) : ℝ :=
  c ^ k * q ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1))

private lemma kempCoeff_zero (m : ℕ) (q c : ℝ) : kempCoeff m q c 0 = 1 := by
  simp [kempCoeff]

/-- Expanded polynomial form of the probability generating function of
`kempPoissonianBinomialMeasure m q c` for `q, c ∈ [0, 1]` and `q ≠ 1`. -/
theorem pgf_kempPoissonianBinomialMeasure_eq_sum (m : ℕ) {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq1 : q ≠ 1) (z : ℝ) :
    pgf id (kempPoissonianBinomialMeasure m q c) z =
      1 + ∑ k ∈ Finset.Icc 1 m, c ^ k * (z - 1) ^ k * q ^ (k.choose 2) *
        ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1)) := by
  rw [pgf_kempPoissonianBinomialMeasure m hq hc z,
    prod_one_sub_eq_one_add_sum_powersetCard m fun i ↦ c * q ^ i * (1 - z)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hfactor : ∑ s ∈ (Finset.range m).powersetCard k, ∏ j ∈ s, (c * q ^ j * (1 - z)) =
      c ^ k * (1 - z) ^ k * ∑ s ∈ (Finset.range m).powersetCard k, ∏ j ∈ s, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    ring
  rw [hfactor, sum_powersetCard_pow_eq hkm
    (fun l _ ↦ pow_succ_ne_one_of_nonneg_of_ne_one hq.1 hq1 l)]
  have hpow : (-1 : ℝ) ^ k * (c ^ k * (1 - z) ^ k) = c ^ k * (z - 1) ^ k := by
    rw [mul_left_comm, ← mul_pow]
    congr 2
    ring
  calc (-1 : ℝ) ^ k * (c ^ k * (1 - z) ^ k *
        (q ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1))))
      = ((-1 : ℝ) ^ k * (c ^ k * (1 - z) ^ k)) *
          (q ^ (k.choose 2) * ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1))) := by
        ring
    _ = c ^ k * (z - 1) ^ k * q ^ (k.choose 2) *
          ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1)) := by rw [hpow]; ring

/-- Explicit alternating probability mass function of `kempPoissonianBinomialMeasure m q c` for
`q, c ∈ [0, 1]` and `q < 1`, valid for all `r : ℕ` (including `r > m`, where both sides vanish). -/
theorem kempPoissonianBinomialMeasure_real_singleton (m : ℕ) {q c : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hq1 : q < 1) (r : ℕ) :
    (kempPoissonianBinomialMeasure m q c).real {r} =
      ∑ k ∈ Finset.Icc r m, (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * c ^ k * q ^ (k.choose 2) *
        ∏ l ∈ Finset.range k, (1 - q ^ (m - l)) / (1 - q ^ (l + 1)) := by
  by_cases hrm : m < r
  · have hzero : kempPoissonianBinomialMeasure m q c {r} = 0 := by
      rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
      exact poissonBinomialMeasure_singleton_eq_zero _ (by simpa using hrm)
    rw [measureReal_def, hzero, ENNReal.toReal_zero, Finset.Icc_eq_empty_of_lt hrm,
      Finset.sum_empty]
  have hr_le : r ≤ m := Nat.le_of_not_lt hrm
  let μ := kempPoissonianBinomialMeasure m q c
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_kempPoissonianBinomialMeasure m hq hc
  let P₁ : Polynomial ℝ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (μ.real {j}) * Polynomial.X ^ j
  let P₂ : Polynomial ℝ := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (kempCoeff m q c k) * (Polynomial.X - 1) ^ k
  have heval_eq : ∀ z : ℝ, P₁.eval z = P₂.eval z := by
    intro z
    have hP1 : P₁.eval z = pgf id μ z := by
      rw [Polynomial.eval_finsetSum]
      have hsum : HasSum (fun j : ℕ ↦ μ.real {j} * z ^ j) (pgf id μ z) := by
        refine hasSum_pgf_of_integrable μ ?_
        dsimp only [μ]
        rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
        exact integrable_poissonBinomialMeasure _ _
      rw [← hsum.tsum_eq, tsum_eq_sum (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      · intro j hj
        have hmj : m < j := by
          rw [Finset.mem_range, not_lt] at hj
          exact hj
        have hzero : μ {j} = 0 := by
          dsimp only [μ]
          rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
          exact poissonBinomialMeasure_singleton_eq_zero _ (by simpa using hmj)
        simp [measureReal_def, hzero]
    have hP2 : P₂.eval z = pgf id μ z := by
      rw [Polynomial.eval_finsetSum, pgf_kempPoissonianBinomialMeasure_eq_sum m hq hc hq1.ne z,
        Finset.sum_range_succ']
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, pow_zero, mul_one, kempCoeff_zero]
      rw [add_comm]
      congr 1
      have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, hm⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, kempCoeff]
      ring
    exact hP1.trans hP2.symm
  have hpoly_eq : P₁ = P₂ := Polynomial.funext heval_eq
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff r) hpoly_eq
  have hcoeff_lhs : P₁.coeff r = μ.real {r} := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_iff.mpr hr_le]
  have hcoeff_rhs : P₂.coeff r = ∑ k ∈ Finset.Icc r m,
      (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * kempCoeff m q c k := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hXsub : ∀ k : ℕ, ((Polynomial.X - 1 : Polynomial ℝ) ^ k).coeff r =
        if r ≤ k then (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) else 0 := by
      intro k
      have hsub : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C (-1 : ℝ) := by
        rw [sub_eq_add_neg, map_neg, map_one]
      rw [hsub, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          Polynomial.lcoeff ℝ r
            (Polynomial.X ^ j * Polynomial.C (-1 : ℝ) ^ (k - j) * (k.choose j : Polynomial ℝ)) =
            if r = j then (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) else 0 := by
        intro j _
        rw [Polynomial.lcoeff_apply, mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
          ← Polynomial.C_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
        split_ifs with hjr
        · subst hjr; rfl
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      by_cases hrk : r ≤ k
      · simp [Finset.mem_range, hrk]
      · simp [Finset.mem_range, hrk]
    simp_rw [hXsub, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun k ↦ r ≤ k) = Finset.Icc r m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcoeff_lhs, hcoeff_rhs] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [kempCoeff]
  ring

/-- Mean of `kempPoissonianBinomialMeasure m q c` for `0 ≤ q < 1` and `c ∈ [0, 1]`:
`∫ k, (k : ℝ) ∂kempPoissonianBinomialMeasure m q c = (1 - q ^ m) * c / (1 - q)`. -/
theorem integral_natCast_kempPoissonianBinomialMeasure (m : ℕ) {q c : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ k : ℕ, (k : ℝ) ∂kempPoissonianBinomialMeasure m q c = (1 - q ^ m) * c / (1 - q) := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
  have h := integral_id_map_cast_poissonBinomialMeasure fun i : Fin m ↦
    (⟨c * q ^ (i : ℕ), ⟨mul_nonneg hc.1 (pow_nonneg hq0 _),
      (mul_le_of_le_one_left (pow_nonneg hq0 _) hc.2).trans (pow_le_one₀ hq0 hq1.le)⟩⟩ :
      unitInterval)
  rw [integral_map (f := fun x : ℝ ↦ x) (Measurable.of_discrete.aemeasurable)
    (continuous_id.aestronglyMeasurable)] at h
  dsimp only at h
  rw [h, Fin.sum_univ_eq_sum_range (fun i ↦ c * q ^ i), ← Finset.mul_sum,
    geom_sum_eq hq1.ne m]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
  field_simp
  ring

/-- Variance of `kempPoissonianBinomialMeasure m q c` for `0 ≤ q < 1` and `c ∈ [0, 1]`:
`Var[Nat.cast; kempPoissonianBinomialMeasure m q c] =
  (1 - q ^ m) * c / (1 - q) - (1 - q ^ (2 * m)) * c ^ 2 / (1 - q ^ 2)`. -/
theorem variance_natCast_kempPoissonianBinomialMeasure (m : ℕ) {q c : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (kempPoissonianBinomialMeasure m q c) =
      (1 - q ^ m) * c / (1 - q) - (1 - q ^ (2 * m)) * c ^ 2 / (1 - q ^ 2) := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  rw [kempPoissonianBinomialMeasure_def, dite_eq_left ⟨hq, hc⟩]
  have h := variance_id_map_cast_poissonBinomialMeasure fun i : Fin m ↦
    (⟨c * q ^ (i : ℕ), ⟨mul_nonneg hc.1 (pow_nonneg hq0 _),
      (mul_le_of_le_one_left (pow_nonneg hq0 _) hc.2).trans (pow_le_one₀ hq0 hq1.le)⟩⟩ :
      unitInterval)
  rw [variance_id_map (Measurable.of_discrete.aemeasurable)] at h
  dsimp only at h
  rw [h]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin m, c * q ^ (i : ℕ)) = (1 - q ^ m) * c / (1 - q) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ c * q ^ i), ← Finset.mul_sum, geom_sum_eq hq1.ne m]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    field_simp
    ring
  have h2 : (∑ i : Fin m, c * q ^ (i : ℕ) * (c * q ^ (i : ℕ))) =
      (1 - q ^ (2 * m)) * c ^ 2 / (1 - q ^ 2) := by
    have hq2_ne : q ^ 2 ≠ 1 := by
      nlinarith [pow_nonneg hq0 2]
    have hterm : ∀ i : Fin m, c * q ^ (i : ℕ) * (c * q ^ (i : ℕ)) = c ^ 2 * (q ^ 2) ^ (i : ℕ) := by
      intro i
      rw [← pow_mul, mul_comm 2 (i : ℕ), pow_mul]
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ c ^ 2 * (q ^ 2) ^ i), ← Finset.mul_sum,
      geom_sum_eq hq2_ne m, ← pow_mul]
    have h1q2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2_ne.symm
    have hq21 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2_ne
    field_simp
    ring
  rw [h1, h2]

/-- Strict underdispersion of `kempPoissonianBinomialMeasure m q c` for `1 ≤ m`, `0 < q < 1`, and
`0 < c ≤ 1` (in fact for all `q ∈ [0, 1]` and `0 < c ≤ 1`). -/
theorem variance_lt_integral_kempPoissonianBinomialMeasure {m : ℕ} (hm : 1 ≤ m) {q c : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (kempPoissonianBinomialMeasure m q c) <
      ∫ k : ℕ, (k : ℝ) ∂kempPoissonianBinomialMeasure m q c := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1⟩
  rw [variance_natCast_kempPoissonianBinomialMeasure m hq0.le hq1 hc,
    integral_natCast_kempPoissonianBinomialMeasure m hq0.le hq1 hc]
  have hpos : 0 < (1 - q ^ (2 * m)) * c ^ 2 / (1 - q ^ 2) := by
    have hq2m : q ^ (2 * m) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
    exact div_pos (mul_pos (sub_pos.mpr hq2m) (sq_pos_of_pos hc0)) (sub_pos.mpr hq2)
  linarith

end KempPoissonianBinomial

/-! ### Section 3: Heine(λ, q) distribution and double infinite products -/

section HeineAndDoubleProducts

open TauCeti.Probability

/-- Bernoulli component parameter `β_j(λ, q) = λ q^j / (1 + λ q^j)` of the Heine$(\lambda, q)$
distribution. -/
noncomputable def heineBeta (lam q : ℝ) (j : ℕ) : ℝ :=
  lam * q ^ j / (1 + lam * q ^ j)

/-- Unfolding formula for `heineBeta`. -/
theorem heineBeta_def (lam q : ℝ) (j : ℕ) :
    heineBeta lam q j = lam * q ^ j / (1 + lam * q ^ j) :=
  rfl

/-- Zero-mass parameter `f_0(λ, q) = ((-λ; q)_∞)⁻¹` of the Heine$(\lambda, q)$ distribution. -/
noncomputable def heineZeroMass (lam q : ℝ) : ℝ :=
  (TauCeti.qPochhammerInf (-lam) q)⁻¹

/-- Unfolding formula for `heineZeroMass`. -/
theorem heineZeroMass_def (lam q : ℝ) :
    heineZeroMass lam q = (TauCeti.qPochhammerInf (-lam) q)⁻¹ :=
  rfl

/-- Real-valued singleton mass of the Heine$(\lambda, q)$ distribution at `r : ℕ`:
`(λ^r q^{\binom{r}{2}} / \prod_{l=1}^r (1 - q^l)) * f_0(λ, q)`. -/
noncomputable def heineWeightReal (lam q : ℝ) (r : ℕ) : ℝ :=
  (lam ^ r * q ^ (r.choose 2) / ∏ l ∈ Finset.Icc 1 r, (1 - q ^ l)) * heineZeroMass lam q

/-- Unfolding formula for `heineWeightReal`. -/
theorem heineWeightReal_def (lam q : ℝ) (r : ℕ) :
    heineWeightReal lam q r =
      (lam ^ r * q ^ (r.choose 2) / ∏ l ∈ Finset.Icc 1 r, (1 - q ^ l)) * heineZeroMass lam q :=
  rfl

/-- At `r = 0`, `heineWeightReal lam q 0` equals `heineZeroMass lam q`. -/
@[simp, grind =]
theorem heineWeightReal_zero (lam q : ℝ) :
    heineWeightReal lam q 0 = heineZeroMass lam q := by
  simp [heineWeightReal_def]

/-- Expression of `heineWeightReal` using `r * (r - 1) / 2` in place of `r.choose 2`. -/
theorem heineWeightReal_eq_mul_pred_div_two (lam q : ℝ) (r : ℕ) :
    heineWeightReal lam q r =
      (lam ^ r * q ^ (r * (r - 1) / 2) / ∏ l ∈ Finset.Icc 1 r, (1 - q ^ l)) *
        heineZeroMass lam q := by
  rw [heineWeightReal_def, Nat.choose_two_right]

private lemma prod_Icc_one_sub_eq_qPochhammer (q : ℝ) (r : ℕ) :
    (∏ l ∈ Finset.Icc 1 r, (1 - q ^ l)) = TauCeti.qPochhammer q q r := by
  rw [TauCeti.qPochhammer_def]
  symm
  refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [← pow_succ']

/-- Equivalence of `heineWeightReal` with the finite $q$-Pochhammer quotient formula
`(λ^r q^{\binom{r}{2}} / (q; q)_r) * f_0(λ, q)`. -/
theorem heineWeightReal_eq_div_qPochhammer (lam q : ℝ) (r : ℕ) :
    heineWeightReal lam q r =
      (lam ^ r * q ^ (r.choose 2) / TauCeti.qPochhammer q q r) * heineZeroMass lam q := by
  rw [heineWeightReal_def, prod_Icc_one_sub_eq_qPochhammer]

/-- The Heine$(\lambda, q)$ probability distribution on `ℕ` for `λ > 0` and `0 < q < 1`, totalized
to the zero measure outside its valid parameter domain. -/
noncomputable def heineMeasure (lam q : ℝ) : Measure ℕ :=
  if 0 < lam ∧ 0 < q ∧ q < 1 then
    Measure.sum (fun r : ℕ ↦ ENNReal.ofReal (heineWeightReal lam q r) • Measure.dirac r)
  else 0

/-- Unfolding formula for `heineMeasure`. -/
theorem heineMeasure_def (lam q : ℝ) :
    heineMeasure lam q =
      if 0 < lam ∧ 0 < q ∧ q < 1 then
        Measure.sum (fun r : ℕ ↦ ENNReal.ofReal (heineWeightReal lam q r) • Measure.dirac r)
      else 0 :=
  rfl

/-- Outside `0 < lam ∧ 0 < q ∧ q < 1`, `heineMeasure` is totalized to the zero measure. -/
@[simp, grind =]
theorem heineMeasure_eq_zero_of_invalid {lam q : ℝ} (h : ¬ (0 < lam ∧ 0 < q ∧ q < 1)) :
    heineMeasure lam q = 0 := by
  rw [heineMeasure_def, ite_eq_right]
  exact h

/-- Infinite product identity `HasProd (fun j ↦ 1 + lam * q ^ j * z) ((-lam * z; q)_∞)` for
`‖q‖ < 1` over `ℝ`. -/
theorem hasProd_one_add_mul_pow (lam : ℝ) {q : ℝ} (hq : ‖q‖ < 1) (z : ℝ) :
    HasProd (fun j : ℕ ↦ 1 + lam * q ^ j * z) (TauCeti.qPochhammerInf (-lam * z) q) := by
  have hsum : Summable fun n : ℕ ↦ ‖-(q ^ (n + 1) * (-lam * z))‖ := by
    simpa [norm_neg] using TauCeti.summable_norm_pow_succ_mul hq (-lam * z)
  have hprod : HasProd (fun n : ℕ ↦ 1 + lam * q ^ (n + 1) * z)
      (∏' n : ℕ, (1 - q ^ (n + 1) * (-lam * z))) := by
    have hp := (multipliable_one_add_of_summable hsum).hasProd
    refine hp.congr_fun fun n ↦ ?_
    ring
  have hzero := HasProd.zero_mul (f := fun j : ℕ ↦ 1 + lam * q ^ j * z) hprod
  rw [TauCeti.qPochhammerInf_def]
  convert hzero using 2
  simp [pow_zero]

private lemma qPochhammerInf_neg_gt_one {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    1 < TauCeti.qPochhammerInf (-lam) q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs := QCalculus.hasSum_euler_qPochhammerInf hq (-lam)
  have hnn : ∀ r : ℕ, 0 ≤ (-1 : ℝ) ^ r * q ^ (r.choose 2) * (-lam) ^ r /
      TauCeti.qPochhammer q q r := fun r ↦ by
    have hnum : (-1 : ℝ) ^ r * q ^ (r.choose 2) * (-lam) ^ r = lam ^ r * q ^ (r.choose 2) := by
      rw [neg_eq_neg_one_mul lam, mul_pow]
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ r * q ^ (r.choose 2) * ((-1 : ℝ) ^ r * lam ^ r)
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (lam ^ r * q ^ (r.choose 2)) := by ring
        _ = lam ^ r * q ^ (r.choose 2) := by rw [hsq, one_mul]
    rw [hnum]
    have hden := TauCeti.qPochhammer_pos hq1 hq0.le hq1.le r
    exact div_nonneg (mul_nonneg (pow_nonneg hlam.le r) (pow_nonneg hq0.le _)) hden.le
  have hsub := hs.summable.sum_le_tsum (Finset.range 2) (fun r _ ↦ hnn r)
  rw [hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsub
  have hc12 : Nat.choose 1 2 = 0 := Nat.choose_eq_zero_of_lt one_lt_two
  simp only [pow_zero, Nat.choose_zero_succ, TauCeti.qPochhammer_zero, mul_one, div_one, pow_one,
    hc12, TauCeti.qPochhammer_one, neg_mul, one_mul] at hsub
  have hsub' : 1 + lam / (1 - q) ≤ TauCeti.qPochhammerInf (-lam) q := by
    simpa [neg_div, sub_eq_add_neg] using hsub
  have hpos : 0 < lam / (1 - q) := div_pos hlam (sub_pos.mpr hq1)
  linarith

/-- For `lam > 0` and `0 < q < 1`, the repaired Heine zero mass `heineZeroMass lam q` is the
convergent infinite product `∏_{j=0}^\infty (1 + lam * q ^ j)⁻¹`. -/
theorem hasProd_inv_one_add_mul_pow_heineZeroMass {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) :
    HasProd (fun j : ℕ ↦ (1 + lam * q ^ j)⁻¹) (heineZeroMass lam q) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hp := hasProd_one_add_mul_pow lam hq 1
  simp only [mul_one] at hp
  have hne : TauCeti.qPochhammerInf (-lam) q ≠ 0 :=
    (zero_lt_one.trans (qPochhammerInf_neg_gt_one hlam hq0 hq1)).ne'
  rw [heineZeroMass_def]
  exact hp.inv₀ hne

/-- Counterexample at `lam = 1 / 2` and `q = 1 / 2` (which satisfy `0 < lam ∧ 0 < q ∧ q < 1`)
showing that the printed Heine zero mass `∏_{j=0}^\infty (1 - lam * q^j)⁻¹` converges to a limit
strictly greater than `1`, and therefore cannot be a probability mass. -/
theorem heine_printed_zero_mass_counterexample :
    ∃ P > 1, HasProd (fun j : ℕ ↦ (1 - (1 / 2 : ℝ) * (1 / 2) ^ j)⁻¹) P := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hp : HasProd (fun j : ℕ ↦ 1 - (1 / 2 : ℝ) * (1 / 2) ^ j)
      (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2)) := by
    have h := hasProd_one_add_mul_pow (-1 / 2 : ℝ) hq 1
    have heq1 : (fun j : ℕ ↦ 1 + (-1 / 2 : ℝ) * (1 / 2) ^ j * 1) =
        fun j : ℕ ↦ 1 - (1 / 2 : ℝ) * (1 / 2) ^ j := by
      funext j
      ring
    have heq2 : -(-1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
    rwa [heq1, heq2] at h
  have hne : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hpos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
    have hge : 0 ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
      refine ge_of_tendsto hp.tendsto_prod_nat (Eventually.of_forall fun n ↦ ?_)
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have hj : (1 / 2 : ℝ) * (1 / 2) ^ j ≤ 1 / 2 :=
        mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      linarith
    exact lt_of_le_of_ne hge hne.symm
  have hle_half : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤ 1 / 2 := by
    refine le_of_tendsto hp.tendsto_prod_nat (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.prod_range_succ']
    have h0 : 1 - (1 / 2 : ℝ) * (1 / 2) ^ 0 = 1 / 2 := by norm_num
    have htail : ∏ k ∈ Finset.range m, (1 - (1 / 2 : ℝ) * (1 / 2) ^ (k + 1)) ≤ 1 := by
      refine Finset.prod_le_one₀ ?_ ?_
      · intro k _
        have hk : (1 / 2 : ℝ) * (1 / 2) ^ (k + 1) ≤ 1 / 2 :=
          mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      · intro k _
        have hk : 0 ≤ (1 / 2 : ℝ) * (1 / 2) ^ (k + 1) := by positivity
        linarith
    nlinarith
  refine ⟨(TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹, ?_, hp.inv₀ hne⟩
  have hlt1 : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) < 1 := hle_half.trans_lt (by norm_num)
  exact one_lt_inv₀ hpos |>.mpr hlt1

/-- Weighted power series identity for `heineWeightReal` valid for all `lam, z : ℝ` when
`0 ≤ q < 1`. -/
theorem hasSum_heineWeightReal_mul_pow (lam : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (z : ℝ) :
    HasSum (fun r : ℕ ↦ heineWeightReal lam q r * z ^ r)
      (TauCeti.qPochhammerInf (-lam * z) q / TauCeti.qPochhammerInf (-lam) q) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hs := (QCalculus.hasSum_euler_qPochhammerInf hq (-lam * z)).mul_right (heineZeroMass lam q)
  rw [heineZeroMass_def] at hs
  rw [div_eq_mul_inv]
  refine hs.congr_fun fun r ↦ ?_
  rw [heineWeightReal_eq_div_qPochhammer, heineZeroMass_def]
  have hnum : (-1 : ℝ) ^ r * q ^ (r.choose 2) * (-lam * z) ^ r =
      lam ^ r * q ^ (r.choose 2) * z ^ r := by
    rw [show -lam * z = (-1 : ℝ) * (lam * z) by ring, mul_pow, mul_pow]
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ r * q ^ (r.choose 2) * ((-1 : ℝ) ^ r * (lam ^ r * z ^ r))
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (lam ^ r * q ^ (r.choose 2) * z ^ r) := by ring
      _ = lam ^ r * q ^ (r.choose 2) * z ^ r := by rw [hsq, one_mul]
  rw [hnum]
  ring

private lemma heineWeightReal_nonneg {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (r : ℕ) : 0 ≤ heineWeightReal lam q r := by
  rw [heineWeightReal_eq_div_qPochhammer, heineZeroMass_def]
  have h0 : 0 < TauCeti.qPochhammerInf (-lam) q := zero_lt_one.trans
    (qPochhammerInf_neg_gt_one hlam hq0 hq1)
  have hden := TauCeti.qPochhammer_pos hq1 hq0.le hq1.le r
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hlam.le r) (pow_nonneg hq0.le _))
    hden.le) (inv_pos.mpr h0).le

private lemma heineMeasure_eq_sum {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    heineMeasure lam q =
      Measure.sum (fun r : ℕ ↦ ENNReal.ofReal (heineWeightReal lam q r) • Measure.dirac r) := by
  rw [heineMeasure_def, ite_eq_left]
  exact ⟨hlam, hq0, hq1⟩

/-- `heineMeasure lam q` is a probability measure for `lam > 0` and `0 < q < 1`. -/
theorem isProbabilityMeasure_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) : IsProbabilityMeasure (heineMeasure lam q) := by
  rw [heineMeasure_eq_sum hlam hq0 hq1]
  refine HasSum.isProbabilityMeasure_sum_dirac (heineWeightReal_nonneg hlam hq0 hq1) ?_
  have hsum := hasSum_heineWeightReal_mul_pow lam hq0.le hq1 1
  have hne : TauCeti.qPochhammerInf (-lam) q ≠ 0 :=
    (zero_lt_one.trans (qPochhammerInf_neg_gt_one hlam hq0 hq1)).ne'
  simpa [hne] using hsum

/-- Singleton `ℝ≥0∞`-valued mass of `heineMeasure lam q` for `lam > 0` and `0 < q < 1`. -/
@[simp, grind =]
theorem heineMeasure_singleton {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (r : ℕ) :
    heineMeasure lam q {r} = ENNReal.ofReal (heineWeightReal lam q r) := by
  rw [heineMeasure_eq_sum hlam hq0 hq1]
  exact Measure.sum_smul_dirac_singleton

/-- Explicit real-valued singleton mass of `heineMeasure lam q` for `lam > 0` and `0 < q < 1`. -/
theorem heineMeasure_real_singleton {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (r : ℕ) :
    (heineMeasure lam q).real {r} = heineWeightReal lam q r := by
  rw [measureReal_def, heineMeasure_singleton hlam hq0 hq1,
    ENNReal.toReal_ofReal (heineWeightReal_nonneg hlam hq0 hq1 r)]

/-- Integrability of `r ↦ z ^ r` under `heineMeasure lam q` for every `z : ℝ`, `lam > 0`, and
`0 < q < 1`. -/
theorem integrable_pow_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℝ) :
    Integrable (fun r : ℕ ↦ z ^ r) (heineMeasure lam q) := by
  rw [heineMeasure_eq_sum hlam hq0 hq1,
    integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hsum := (hasSum_heineWeightReal_mul_pow lam hq0.le hq1 |z|).summable
  refine hsum.congr fun r ↦ ?_
  rw [ENNReal.toReal_ofReal (heineWeightReal_nonneg hlam hq0 hq1 r), norm_pow, Real.norm_eq_abs]

/-- Closed-form ratio of infinite $q$-Pochhammer symbols for the probability generating function
of `heineMeasure lam q`, valid for all `z : ℝ`. -/
theorem pgf_heineMeasure_eq_qPochhammerInf {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) (z : ℝ) :
    pgf id (heineMeasure lam q) z =
      TauCeti.qPochhammerInf (-lam * z) q / TauCeti.qPochhammerInf (-lam) q := by
  have hint := integrable_pow_heineMeasure hlam hq0 hq1 z
  rw [heineMeasure_eq_sum hlam hq0 hq1] at hint ⊢
  rw [pgf_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [id_eq, smul_eq_mul]
  have hsum := hasSum_heineWeightReal_mul_pow lam hq0.le hq1 z
  rw [← hsum.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [ENNReal.toReal_ofReal (heineWeightReal_nonneg hlam hq0 hq1 r)]

/-- `HasProd` representation of the probability generating function of `heineMeasure lam q` in
terms of the Bernoulli parameters `heineBeta lam q j`, valid for all `z : ℝ`. -/
theorem hasProd_heineBeta_pgf_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) (z : ℝ) :
    HasProd (fun j : ℕ ↦ 1 - heineBeta lam q j + heineBeta lam q j * z)
      (pgf id (heineMeasure lam q) z) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hnum := hasProd_one_add_mul_pow lam hq z
  have hden := hasProd_inv_one_add_mul_pow_heineZeroMass hlam hq0 hq1
  have hmul := hnum.mul hden
  rw [heineZeroMass_def, ← div_eq_mul_inv, ← pgf_heineMeasure_eq_qPochhammerInf hlam hq0 hq1 z]
    at hmul
  refine hmul.congr_fun fun j ↦ ?_
  have hpos : 1 + lam * q ^ j ≠ 0 := by positivity
  rw [heineBeta_def]
  field_simp
  ring

/-- Infinite-product formula `\prod_{j=0}^\infty (1 - \beta_j + \beta_j z)` for the probability
generating function of `heineMeasure lam q`, valid for all `z : ℝ`. -/
theorem pgf_heineMeasure_eq_tprod {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℝ) :
    pgf id (heineMeasure lam q) z =
      ∏' j : ℕ, (1 - heineBeta lam q j + heineBeta lam q j * z) :=
  (hasProd_heineBeta_pgf_heineMeasure hlam hq0 hq1 z).tprod_eq.symm

/-- Global exponential integrability of the real cast of `heineMeasure lam q`:
`integrableExpSet id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ)) = Set.univ`. -/
@[simp, grind =]
theorem integrableExpSet_id_map_cast_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) :
    integrableExpSet id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
  have hcomp : ((fun x : ℝ ↦ Real.exp (t * id x)) ∘ (Nat.cast : ℕ → ℝ)) =
      fun r : ℕ ↦ (Real.exp t) ^ r := by
    funext r
    simp only [Function.comp_apply, id_eq, mul_comm t (r : ℝ), Real.exp_nat_mul]
  rw [hcomp]
  exact integrable_pow_heineMeasure hlam hq0 hq1 (Real.exp t)

/-- Summability of the mean series `∑_{r=0}^\infty λ q^r / (1 + λ q^r)` for `λ ≥ 0` and
`0 ≤ q < 1`. -/
theorem summable_heineMean_term {lam q : ℝ} (hlam : 0 ≤ lam) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun r : ℕ ↦ lam * q ^ r / (1 + lam * q ^ r) := by
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left lam).of_nonneg_of_le ?_ ?_
  · intro r
    positivity
  · intro r
    have hge : 1 ≤ 1 + lam * q ^ r := by linarith [mul_nonneg hlam (pow_nonneg hq0 r)]
    exact div_le_self (by positivity) hge

/-- Summability of the variance series `∑_{r=0}^\infty λ q^r / (1 + λ q^r)^2` for `λ ≥ 0` and
`0 ≤ q < 1`. -/
theorem summable_heineVar_term {lam q : ℝ} (hlam : 0 ≤ lam) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun r : ℕ ↦ lam * q ^ r / (1 + lam * q ^ r) ^ 2 := by
  refine (summable_heineMean_term hlam hq0 hq1).of_nonneg_of_le ?_ ?_
  · intro r
    positivity
  · intro r
    have hge : 1 ≤ 1 + lam * q ^ r := by linarith [mul_nonneg hlam (pow_nonneg hq0 r)]
    have hsq : 1 + lam * q ^ r ≤ (1 + lam * q ^ r) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

private lemma cgf_heineMeasure_eq_tsum {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℝ) :
    cgf id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ)) t =
      ∑' j : ℕ, (Real.log (1 + lam * q ^ j * Real.exp t) - Real.log (1 + lam * q ^ j)) := by
  let u : ℕ → ℝ := fun j ↦ lam * q ^ j * (Real.exp t - 1) / (1 + lam * q ^ j)
  have hu_sum : Summable u := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left
        (lam * |Real.exp t - 1|)) fun j ↦ ?_
    have h1 : 1 ≤ 1 + lam * q ^ j := by linarith [mul_nonneg hlam.le (pow_nonneg hq0.le j)]
    have hpos : 0 < 1 + lam * q ^ j := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_mul, abs_mul,
      abs_of_pos hlam, abs_of_nonneg (pow_nonneg hq0.le j)]
    calc lam * q ^ j * |Real.exp t - 1| / (1 + lam * q ^ j)
        ≤ lam * q ^ j * |Real.exp t - 1| := div_le_self (by positivity) h1
      _ = lam * |Real.exp t - 1| * q ^ j := by ring
  have h1u_pos : ∀ j : ℕ, 0 < 1 + u j := fun j ↦ by
    have hpos : 0 < 1 + lam * q ^ j := by positivity
    have hnum : 0 < 1 + lam * q ^ j * Real.exp t := by positivity
    have heq : 1 + u j = (1 + lam * q ^ j * Real.exp t) / (1 + lam * q ^ j) := by
      dsimp only [u]
      field_simp
      ring
    rw [heq]
    exact div_pos hnum hpos
  have hlog_sum : Summable fun j : ℕ ↦ Real.log (1 + u j) :=
    Real.summable_log_one_add_of_summable hu_sum
  have hexp_eq : Real.exp (∑' j : ℕ, Real.log (1 + u j)) = ∏' j : ℕ, (1 + u j) :=
    Real.rexp_tsum_eq_tprod h1u_pos hlog_sum
  have hprod_mgf : HasProd (fun j : ℕ ↦ 1 + u j)
      (mgf id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ)) t) := by
    rw [mgf_id_map_natCast]
    refine (hasProd_heineBeta_pgf_heineMeasure hlam hq0 hq1 (Real.exp t)).congr_fun fun j ↦ ?_
    have hpos : 1 + lam * q ^ j ≠ 0 := by positivity
    rw [heineBeta_def]
    dsimp only [u]
    field_simp
    ring
  rw [cgf, ← hprod_mgf.tprod_eq, ← hexp_eq, Real.log_exp]
  refine tsum_congr fun j ↦ ?_
  have hpos : 0 < 1 + lam * q ^ j := by positivity
  have hnum : 0 < 1 + lam * q ^ j * Real.exp t := by positivity
  have heq : 1 + u j = (1 + lam * q ^ j * Real.exp t) / (1 + lam * q ^ j) := by
    dsimp only [u]
    field_simp [hpos.ne']
    ring
  rw [heq, Real.log_div hnum.ne' hpos.ne']

private lemma hasDerivAt_cgf_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (cgf id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ)))
        (∑' j : ℕ, lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t)) t := by
  let g : ℕ → ℝ → ℝ :=
    fun j t ↦ Real.log (1 + lam * q ^ j * Real.exp t) - Real.log (1 + lam * q ^ j)
  let g' : ℕ → ℝ → ℝ := fun j t ↦ lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t)
  let u : ℕ → ℝ := fun j ↦ lam * Real.exp 1 * q ^ j
  have hu : Summable u := (summable_geometric_of_lt_one hq0.le hq1).mul_left (lam * Real.exp 1)
  have hg : ∀ j : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g j) (g' j t) t := by
    intro j t _
    have hpos : 0 < 1 + lam * q ^ j * Real.exp t := by positivity
    have hd : HasDerivAt (fun s ↦ 1 + lam * q ^ j * Real.exp s) (lam * q ^ j * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul (lam * q ^ j)).const_add 1
    simpa [g, g'] using (hd.log hpos.ne').sub_const (Real.log (1 + lam * q ^ j))
  have hbound : ∀ j : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g' j t‖ ≤ u j := by
    intro j t ht
    have h1 : 1 ≤ 1 + lam * q ^ j * Real.exp t := le_add_of_nonneg_right (by positivity)
    have hexp : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2.le
    dsimp only [g']
    rw [Real.norm_of_nonneg (by positivity)]
    calc lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t)
        ≤ lam * q ^ j * Real.exp t := div_le_self (by positivity) h1
      _ ≤ lam * q ^ j * Real.exp 1 := by gcongr
      _ = u j := by ring
  have hg0 : Summable fun j : ℕ ↦ g j 0 := by
    simp [g, summable_zero]
  intro t ht
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hbound
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩) hg0 ht
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards with s
  exact cgf_heineMeasure_eq_tsum hlam hq0 hq1 s

/-- Mean of the Heine$(\lambda, q)$ distribution (`lam > 0`, `0 < q < 1`):
`∫ k, (k : ℝ) ∂heineMeasure lam q = ∑' r, lam * q ^ r / (1 + lam * q ^ r)`. -/
theorem integral_natCast_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ k : ℕ, (k : ℝ) ∂heineMeasure lam q = ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r) := by
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  have hz : (0 : ℝ) ∈ interior
      (integrableExpSet id ((heineMeasure lam q).map (Nat.cast : ℕ → ℝ))) := by
    simp [integrableExpSet_id_map_cast_heineMeasure hlam hq0 hq1]
  have hcgf := deriv_cgf_zero hz
  rw [probReal_univ, div_one] at hcgf
  have hderiv := (hasDerivAt_cgf_heineMeasure hlam hq0 hq1 0
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)).deriv
  rw [hcgf, integral_map Measurable.of_discrete.aemeasurable
    continuous_id.aestronglyMeasurable] at hderiv
  simpa using hderiv

/-- Variance of the Heine$(\lambda, q)$ distribution (`lam > 0`, `0 < q < 1`):
`Var[Nat.cast; heineMeasure lam q] = ∑' r, lam * q ^ r / (1 + lam * q ^ r) ^ 2`. -/
theorem variance_natCast_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (heineMeasure lam q) =
      ∑' r : ℕ, lam * q ^ r / (1 + lam * q ^ r) ^ 2 := by
  let ν := (heineMeasure lam q).map (Nat.cast : ℕ → ℝ)
  have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
  have hz : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    simp [ν, integrableExpSet_id_map_cast_heineMeasure hlam hq0 hq1]
  have hlp : MemLp (id : ℝ → ℝ) 2 ν := memLp_of_mem_interior_integrableExpSet hz 2
  have hcgf2 := iteratedDeriv_two_cgf hz
  simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one] at hcgf2
  have hcgf1 := deriv_cgf_zero hz
  rw [probReal_univ, div_one] at hcgf1
  have hvar_eq : variance id ν = (∫ x : ℝ, id x ^ 2 ∂ν) - (∫ x : ℝ, id x ∂ν) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hlp
  rw [hcgf1, ← hvar_eq] at hcgf2
  have hvar : variance (fun k : ℕ ↦ (k : ℝ)) (heineMeasure lam q) = variance id ν :=
    (variance_id_map Measurable.of_discrete.aemeasurable).symm
  rw [hvar, ← hcgf2]
  let g' : ℕ → ℝ → ℝ := fun j t ↦ lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t)
  let g'' : ℕ → ℝ → ℝ := fun j t ↦ lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t) ^ 2
  let u : ℕ → ℝ := fun j ↦ lam * Real.exp 1 * q ^ j
  have hu : Summable u := (summable_geometric_of_lt_one hq0.le hq1).mul_left (lam * Real.exp 1)
  have hg' : ∀ j : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g' j) (g'' j t) t := by
    intro j t _
    have hpos : 0 < 1 + lam * q ^ j * Real.exp t := by positivity
    have hn : HasDerivAt (fun s ↦ lam * q ^ j * Real.exp s) (lam * q ^ j * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul (lam * q ^ j)
    have hd : HasDerivAt (fun s ↦ 1 + lam * q ^ j * Real.exp s) (lam * q ^ j * Real.exp t) t := by
      simpa using hn.const_add 1
    convert hn.div hd hpos.ne' using 1
    dsimp only [g'']
    field_simp
    ring
  have hbound : ∀ j : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g'' j t‖ ≤ u j := by
    intro j t ht
    have h1 : 1 ≤ (1 + lam * q ^ j * Real.exp t) ^ 2 := by
      have : 1 ≤ 1 + lam * q ^ j * Real.exp t := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hexp : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2.le
    dsimp only [g'']
    rw [Real.norm_of_nonneg (by positivity)]
    calc lam * q ^ j * Real.exp t / (1 + lam * q ^ j * Real.exp t) ^ 2
        ≤ lam * q ^ j * Real.exp t := div_le_self (by positivity) h1
      _ ≤ lam * q ^ j * Real.exp 1 := by gcongr
      _ = u j := by ring
  have hg'0 : Summable fun j : ℕ ↦ g' j 0 := by
    simpa [g'] using summable_heineMean_term hlam.le hq0.le hq1
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
  have hderiv2 := (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg' hbound
    h0mem hg'0 h0mem).deriv
  have hev : deriv (cgf id ν) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ∑' j : ℕ, g' j t := by
    filter_upwards [isOpen_Ioo.mem_nhds h0mem] with t ht
    exact (hasDerivAt_cgf_heineMeasure hlam hq0 hq1 t ht).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hderiv2]
  simp [g'']

/-- Strict underdispersion of the Heine$(\lambda, q)$ distribution (`lam > 0`, `0 < q < 1`). -/
theorem variance_lt_integral_heineMeasure {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (heineMeasure lam q) <
      ∫ k : ℕ, (k : ℝ) ∂heineMeasure lam q := by
  rw [variance_natCast_heineMeasure hlam hq0 hq1, integral_natCast_heineMeasure hlam hq0 hq1]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun _ ↦ by positivity) (fun r ↦ ?_) ?_
    (summable_heineMean_term hlam.le hq0.le hq1)
  · have hge : 1 ≤ 1 + lam * q ^ r := by linarith [mul_nonneg hlam.le (pow_nonneg hq0.le r)]
    have hsq : 1 + lam * q ^ r ≤ (1 + lam * q ^ r) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  · simp only [pow_zero, mul_one]
    have h1 : 1 < 1 + lam := by linarith
    have hsq : 1 + lam < (1 + lam) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hlam (by positivity) hsq

/-- Unconditional convergence of the double infinite product `∏_{i, j} (1 + a_{ij})` under
absolute summability `∑ |a_{ij}| < ∞`. -/
theorem hasProd_one_add_of_summable_abs {a : ℕ → ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ |a p.1 p.2|) :
    HasProd (fun p : ℕ × ℕ ↦ 1 + a p.1 p.2) (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) :=
  (multipliable_one_add_of_summable (by simpa only [Real.norm_eq_abs] using ha)).hasProd

/-- Convergence of the rectangular double partial products `∏_{i ≤ m} ∏_{j ≤ n} (1 + a_{ij})` as
`(m, n) → atTop ×ˢ atTop` under absolute summability `∑ |a_{ij}| < ∞`. -/
theorem tendsto_prod_Iic_one_add_of_summable_abs {a : ℕ → ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ |a p.1 p.2|) :
    Tendsto (fun mn : ℕ × ℕ ↦ ∏ i ∈ Finset.Iic mn.1, ∏ j ∈ Finset.Iic mn.2, (1 + a i j))
      (atTop ×ˢ atTop) (𝓝 (∏' p : ℕ × ℕ, (1 + a p.1 p.2))) := by
  have hprod := hasProd_one_add_of_summable_abs ha
  have hrect : Tendsto (fun mn : ℕ × ℕ ↦ Finset.Iic mn.1 ×ˢ Finset.Iic mn.2)
      (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]
    intro s
    rw [eventually_prod_iff]
    refine ⟨fun m ↦ (s.sup Prod.fst) ≤ m, eventually_ge_atTop _,
      fun n ↦ (s.sup Prod.snd) ≤ n, eventually_ge_atTop _, fun {m} hm {n} hn p hp ↦ ?_⟩
    rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
    exact ⟨(Finset.le_sup (f := Prod.fst) hp).trans hm,
      (Finset.le_sup (f := Prod.snd) hp).trans hn⟩
  have hcomp := hprod.comp hrect
  refine hcomp.congr fun mn ↦ ?_
  rw [Function.comp_apply, Finset.prod_product]

/-- Row-wise iterated product convergence to the double product under `∑ |a_{ij}| < ∞`. -/
theorem hasProd_tprod_one_add_left_of_summable_abs {a : ℕ → ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ |a p.1 p.2|) :
    (∀ i : ℕ, Multipliable fun j : ℕ ↦ 1 + a i j) ∧
      HasProd (fun i : ℕ ↦ ∏' j : ℕ, (1 + a i j)) (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) := by
  have hrow : ∀ i : ℕ, Multipliable fun j : ℕ ↦ 1 + a i j := fun i ↦ by
    have hsi : Summable fun j : ℕ ↦ ‖a i j‖ :=
      (ha.comp_injective (Prod.mk_right_injective i)).congr fun j ↦ (Real.norm_eq_abs (a i j)).symm
    exact multipliable_one_add_of_summable hsi
  exact ⟨hrow, (hasProd_one_add_of_summable_abs ha).prod_fiberwise fun i ↦ (hrow i).hasProd⟩

/-- Column-wise iterated product convergence to the double product under `∑ |a_{ij}| < ∞`. -/
theorem hasProd_tprod_one_add_right_of_summable_abs {a : ℕ → ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ |a p.1 p.2|) :
    (∀ j : ℕ, Multipliable fun i : ℕ ↦ 1 + a i j) ∧
      HasProd (fun j : ℕ ↦ ∏' i : ℕ, (1 + a i j)) (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) := by
  have hcol : ∀ j : ℕ, Multipliable fun i : ℕ ↦ 1 + a i j := fun j ↦ by
    have hsj : Summable fun i : ℕ ↦ ‖a i j‖ :=
      (ha.comp_injective (Prod.mk_left_injective j)).congr fun i ↦ (Real.norm_eq_abs (a i j)).symm
    exact multipliable_one_add_of_summable hsj
  have hprod_swap : HasProd (fun p : ℕ × ℕ ↦ 1 + a p.2 p.1) (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) :=
    ((Equiv.prodComm ℕ ℕ).hasProd_iff (f := fun p : ℕ × ℕ ↦ 1 + a p.1 p.2)).mpr
      (hasProd_one_add_of_summable_abs ha)
  exact ⟨hcol, hprod_swap.prod_fiberwise fun j ↦ (hcol j).hasProd⟩

/-- Fubini interchange equality for iterated infinite products under `∑ |a_{ij}| < ∞`. -/
theorem tprod_one_add_comm_of_summable_abs {a : ℕ → ℕ → ℝ}
    (ha : Summable fun p : ℕ × ℕ ↦ |a p.1 p.2|) :
    (∏' i : ℕ, ∏' j : ℕ, (1 + a i j)) = (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) ∧
      (∏' j : ℕ, ∏' i : ℕ, (1 + a i j)) = (∏' p : ℕ × ℕ, (1 + a p.1 p.2)) :=
  ⟨(hasProd_tprod_one_add_left_of_summable_abs ha).2.tprod_eq,
    (hasProd_tprod_one_add_right_of_summable_abs ha).2.tprod_eq⟩

private lemma tendsto_prod_Iic_row_of_tendsto_prod_Iic {a : ℕ → ℕ → ℝ} {P : ℝ} {g : ℕ → ℝ}
    (hP : Tendsto (fun mn : ℕ × ℕ ↦ ∏ i ∈ Finset.Iic mn.1, ∏ j ∈ Finset.Iic mn.2, (1 + a i j))
      (atTop ×ˢ atTop) (𝓝 P))
    (hg : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.Iic n, (1 + a i j)) atTop (𝓝 (g i))) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.Iic m, g i) atTop (𝓝 P) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp, q, hq, hPQ⟩ := Filter.eventually_prod_iff.mp
    (hP (Metric.closedBall_mem_nhds P (half_pos hε)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hq
  refine ⟨M, fun m hm ↦ ?_⟩
  have hrow_lim : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.Iic m, ∏ j ∈ Finset.Iic n, (1 + a i j))
      atTop (𝓝 (∏ i ∈ Finset.Iic m, g i)) :=
    tendsto_finsetProd (Finset.Iic m) fun i _ ↦ hg i
  have hclosed : (∏ i ∈ Finset.Iic m, g i) ∈ Metric.closedBall P (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hrow_lim
      (eventually_atTop.mpr ⟨N, fun n hn ↦ hPQ (hM m hm) (hN n hn)⟩)
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hclosed) (half_lt_self hε)

/-- Pringsheim double-limit interchange for infinite products: if the rectangular partial products
`∏_{i ≤ m} ∏_{j ≤ n} (1 + a_{ij})` converge to `P` as `(m, n) → atTop ×ˢ atTop`, and the row
and column partial products converge individually to `g i` and `h j`, then both iterated products
converge to `P`. -/
theorem tendsto_prod_Iic_iterated_of_tendsto_prod_Iic {a : ℕ → ℕ → ℝ} {P : ℝ} {g h : ℕ → ℝ}
    (hP : Tendsto (fun mn : ℕ × ℕ ↦ ∏ i ∈ Finset.Iic mn.1, ∏ j ∈ Finset.Iic mn.2, (1 + a i j))
      (atTop ×ˢ atTop) (𝓝 P))
    (hg : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.Iic n, (1 + a i j)) atTop (𝓝 (g i)))
    (hh : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.Iic m, (1 + a i j)) atTop (𝓝 (h j))) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.Iic m, g i) atTop (𝓝 P) ∧
      Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.Iic n, h j) atTop (𝓝 P) := by
  refine ⟨tendsto_prod_Iic_row_of_tendsto_prod_Iic hP hg, ?_⟩
  have hP' : Tendsto (fun nm : ℕ × ℕ ↦ ∏ j ∈ Finset.Iic nm.1, ∏ i ∈ Finset.Iic nm.2, (1 + a i j))
      (atTop ×ˢ atTop) (𝓝 P) := by
    have hswap : Tendsto (fun nm : ℕ × ℕ ↦ (nm.2, nm.1)) (atTop ×ˢ atTop) (atTop ×ˢ atTop) :=
      tendsto_snd.prodMk tendsto_fst
    refine (hP.comp hswap).congr fun nm ↦ ?_
    exact Finset.prod_comm
  exact tendsto_prod_Iic_row_of_tendsto_prod_Iic hP' hh

end HeineAndDoubleProducts

end Papers.arxiv_2103_10471
