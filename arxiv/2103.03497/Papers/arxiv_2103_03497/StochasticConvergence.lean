module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Zhou, "Multiagent based state
   transition algorithm for global optimization", arXiv:2103.03497v1,
   https://arxiv.org/abs/2103.03497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_03497.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic-Rate MASTA Convergence

This module formalizes Section III.A.3 of Xiaojun Zhou, *Multiagent based state transition
algorithm for global optimization* (`arXiv:2103.03497v1`), establishing almost-sure convergence
and convergence in probability for multiagent state transition algorithms with stochastic learning
rates, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.03497».stochasticRateSeq` and
  `Papers.«arxiv-2103.03497».multiStochasticRateSeq`: single-parameter and `L`-parameter
  stochastic-rate MASTA update sequences (`MASTA.tex`, Eqs. (12)–(13)).
* `Papers.«arxiv-2103.03497».tendsto_stochasticRateSeq_ae_of_abs_lt_one` and
  `tendstoInMeasure_stochasticRateSeq_of_abs_lt_one`: general `(-1, 1)` stochastic-rate
  convergence (`MASTA.tex:688`), including laws with point mass at `0` or non-integrable log tails.
* `Papers.«arxiv-2103.03497».tendsto_prod_abs_zero_ae_of_integral_log_lt_zero`,
  `tendsto_stochasticRateSeq_ae_of_integral_log_lt_zero`, and
  `tendstoInMeasure_stochasticRateSeq_of_integral_log_lt_zero`: SLLN product-contraction criterion
  and its divergence counterpart when `0 < ∫ ω, Real.log |r 0 ω| ∂P`.
* Log-moment lemmas for `uniformMeasure (-a) a`, `truncatedNormalMeasure 0 v (Set.Ioo (-2) 2)`,
  and `gaussianReal 0 v`.
* `Papers.«arxiv-2103.03497».tendsto_stochasticRateSeq_uniform_ae`,
  `tendsto_multiStochasticRateSeq_uniform_ae`,
  `tendsto_multiStochasticRateSeq_truncatedNormal_ae`, and
  `tendsto_multiStochasticRateSeq_gaussianReal_ae` (plus `TendstoInMeasure` counterparts):
  Propositions 1–3 and Example 3.
* `Papers.«arxiv-2103.03497».exists_truncatedNormal_noncentered_not_tendsto` and
  `Papers.«arxiv-2103.03497».exists_gaussianReal_large_var_not_tendsto`: counterexamples
  showing that Proposition 3 requires centeredness (for truncated Gaussian) and bounded variance
  (for untruncated Gaussian; `v < exp 1` is sufficient, while `v = 100` diverges).

## Source correspondence

* `MASTA.tex` (`arXiv:2103.03497v1`, Section III.A.3 lines 680–734,
  Eqs. (12)–(14), Propositions 1–3, Example 3).

## Formalization notes

* Proposition 3 (`MASTA.tex:722-724`, `arXiv:2103.03497v1`) states that if `η^1, ..., η^L` are
  "Gaussian distributed random numbers in the interval `(-2, 2)`", the sequence converges to
  `Best`, omitting the zero-mean requirement (a truncated normal with mean `3/2` and variance
  `1/100` on `(-2, 2)` diverges almost surely) and, for untruncated Gaussians, variance control
  (`v < exp 1` is proved sufficient, whereas the exact log-moment threshold is `2 * exp γ ≈ 3.562`
  and `N(0, 100)` diverges almost surely).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2103_03497

section StochasticSequences

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-parameter stochastic-rate MASTA update sequence (Eq. (12), `MASTA.tex:682–685`;
Eq. (14), `MASTA.tex:706–708`): `x_{k+1}(ω) = η_k(ω) • x_k(ω) + (1 - η_k(ω)) • best`. -/
def stochasticRateSeq (η : ℕ → Ω → ℝ) (best x₀ : E) (k : ℕ) (ω : Ω) : E :=
  varyingRateSeq (fun j ↦ η j ω) best x₀ k

theorem stochasticRateSeq_def (η : ℕ → Ω → ℝ) (best x₀ : E) (k : ℕ) (ω : Ω) :
    stochasticRateSeq η best x₀ k ω = varyingRateSeq (fun j ↦ η j ω) best x₀ k := by
  rw [stochasticRateSeq]

@[simp]
theorem stochasticRateSeq_zero (η : ℕ → Ω → ℝ) (best x₀ : E) (ω : Ω) :
    stochasticRateSeq η best x₀ 0 ω = x₀ := by
  rw [stochasticRateSeq_def, varyingRateSeq_zero]

@[simp]
theorem stochasticRateSeq_succ (η : ℕ → Ω → ℝ) (best x₀ : E) (k : ℕ) (ω : Ω) :
    stochasticRateSeq η best x₀ (k + 1) ω =
      η k ω • stochasticRateSeq η best x₀ k ω + (1 - η k ω) • best := by
  rw [stochasticRateSeq_def, varyingRateSeq_succ, stochasticRateSeq_def]

/-- Closed-form expression for the stochastic-rate MASTA sequence:
`x_k(ω) = best + (∏_{j < k} η_j(ω)) • (x₀ - best)`. -/
theorem stochasticRateSeq_eq (η : ℕ → Ω → ℝ) (best x₀ : E) (k : ℕ) (ω : Ω) :
    stochasticRateSeq η best x₀ k ω =
      best + (∏ j ∈ Finset.range k, η j ω) • (x₀ - best) := by
  rw [stochasticRateSeq_def, varyingRateSeq_eq]

/-- Difference from the leader in the stochastic-rate MASTA sequence. -/
theorem stochasticRateSeq_sub (η : ℕ → Ω → ℝ) (best x₀ : E) (k : ℕ) (ω : Ω) :
    stochasticRateSeq η best x₀ k ω - best =
      (∏ j ∈ Finset.range k, η j ω) • (x₀ - best) := by
  rw [stochasticRateSeq_eq, add_sub_cancel_left]

theorem measurable_stochasticRateSeq [MeasurableSpace Ω] [MeasurableSpace E]
    [BorelSpace E] {η : ℕ → Ω → ℝ} (hη : ∀ j, Measurable (η j))
    (best x₀ : E) (k : ℕ) :
    Measurable (stochasticRateSeq η best x₀ k) := by
  have hcont : Continuous (fun t : ℝ ↦ best + t • (x₀ - best)) := by fun_prop
  have hprod : Measurable (fun ω ↦ ∏ j ∈ Finset.range k, η j ω) :=
    Finset.measurable_fun_prod (Finset.range k) fun j _ ↦ hη j
  have hcomp : stochasticRateSeq η best x₀ k =
      fun ω ↦ best + (∏ j ∈ Finset.range k, η j ω) • (x₀ - best) :=
    funext (stochasticRateSeq_eq η best x₀ k)
  rw [hcomp]
  exact hcont.measurable.comp hprod

theorem aestronglyMeasurable_stochasticRateSeq [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ → Ω → ℝ} (hη : ∀ j, AEMeasurable (η j) P) (best x₀ : E) (k : ℕ) :
    AEStronglyMeasurable (stochasticRateSeq η best x₀ k) P := by
  have hcont : Continuous (fun t : ℝ ↦ best + t • (x₀ - best)) := by fun_prop
  have hprod : AEMeasurable (fun ω ↦ ∏ j ∈ Finset.range k, η j ω) P :=
    Finset.aemeasurable_fun_prod (Finset.range k) fun j _ ↦ hη j
  have hcomp : stochasticRateSeq η best x₀ k =
      fun ω ↦ best + (∏ j ∈ Finset.range k, η j ω) • (x₀ - best) :=
    funext (stochasticRateSeq_eq η best x₀ k)
  rw [hcomp]
  exact hcont.comp_aestronglyMeasurable hprod.aestronglyMeasurable

/-- Generalized `L`-parameter stochastic-rate MASTA update sequence
(Eq. (13), `MASTA.tex:695–698`): `x_{k+1}(ω) = best + (∏ l, η_k^l(ω)) • (x_k(ω) - best)`. -/
def multiStochasticRateSeq (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) : E :=
  varyingRateSeq (fun j ↦ ∏ l : Fin L, η j l ω) best x₀ k

theorem multiStochasticRateSeq_def (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ k ω =
      varyingRateSeq (fun j ↦ ∏ l : Fin L, η j l ω) best x₀ k := by
  rw [multiStochasticRateSeq]

theorem multiStochasticRateSeq_eq_stochasticRateSeq (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) :
    multiStochasticRateSeq L η best x₀ =
      stochasticRateSeq (fun j ω ↦ ∏ l : Fin L, η j l ω) best x₀ := by
  funext k ω
  rw [multiStochasticRateSeq_def, stochasticRateSeq_def]

@[simp]
theorem multiStochasticRateSeq_zero (L : ℕ) (η : ℕ → Fin L → Ω → ℝ) (best x₀ : E) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ 0 ω = x₀ := by
  rw [multiStochasticRateSeq_def, varyingRateSeq_zero]

@[simp]
theorem multiStochasticRateSeq_succ (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ (k + 1) ω =
      (∏ l : Fin L, η k l ω) • multiStochasticRateSeq L η best x₀ k ω +
        (1 - ∏ l : Fin L, η k l ω) • best := by
  rw [multiStochasticRateSeq_def, varyingRateSeq_succ, multiStochasticRateSeq_def]

/-- Eq. (13) (`MASTA.tex:695–698`) written in increment form around `best`. -/
theorem multiStochasticRateSeq_succ_eq (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ (k + 1) ω =
      best + (∏ l : Fin L, η k l ω) • (multiStochasticRateSeq L η best x₀ k ω - best) := by
  rw [multiStochasticRateSeq_succ]
  module

/-- Closed-form expression for the `L`-parameter stochastic-rate MASTA sequence. -/
theorem multiStochasticRateSeq_eq (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ k ω =
      best + (∏ j ∈ Finset.range k, ∏ l : Fin L, η j l ω) • (x₀ - best) := by
  rw [multiStochasticRateSeq_def, varyingRateSeq_eq]

/-- Difference from the leader in the `L`-parameter stochastic-rate MASTA sequence. -/
theorem multiStochasticRateSeq_sub (L : ℕ) (η : ℕ → Fin L → Ω → ℝ)
    (best x₀ : E) (k : ℕ) (ω : Ω) :
    multiStochasticRateSeq L η best x₀ k ω - best =
      (∏ j ∈ Finset.range k, ∏ l : Fin L, η j l ω) • (x₀ - best) := by
  rw [multiStochasticRateSeq_eq, add_sub_cancel_left]

theorem measurable_multiStochasticRateSeq [MeasurableSpace Ω] [MeasurableSpace E]
    [BorelSpace E] {L : ℕ} {η : ℕ → Fin L → Ω → ℝ}
    (hη : ∀ j l, Measurable (η j l)) (best x₀ : E) (k : ℕ) :
    Measurable (multiStochasticRateSeq L η best x₀ k) := by
  rw [multiStochasticRateSeq_eq_stochasticRateSeq]
  exact measurable_stochasticRateSeq
    (fun j ↦ Finset.measurable_fun_prod Finset.univ fun l _ ↦ hη j l) best x₀ k

theorem aestronglyMeasurable_multiStochasticRateSeq [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {η : ℕ → Fin L → Ω → ℝ} (hη : ∀ j l, AEMeasurable (η j l) P)
    (best x₀ : E) (k : ℕ) :
    AEStronglyMeasurable (multiStochasticRateSeq L η best x₀ k) P := by
  rw [multiStochasticRateSeq_eq_stochasticRateSeq]
  exact aestronglyMeasurable_stochasticRateSeq
    (fun j ↦ Finset.aemeasurable_fun_prod Finset.univ fun l _ ↦ hη j l) best x₀ k

end StochasticSequences

section StrongLawContraction

private lemma measurable_log_abs : Measurable (fun x : ℝ ↦ Real.log |x|) :=
  Real.measurable_log.comp continuous_abs.measurable

/-- General SLLN product contraction: if `(r k)` is pairwise independent and identically
distributed with `Integrable (fun ω ↦ Real.log |r 0 ω|) P` and `∫ ω, Real.log |r 0 ω| ∂P < 0`,
then the cumulative absolute product `∏ j ∈ Finset.range k, |r j ω|` converges a.s. to `0`. -/
theorem tendsto_prod_abs_zero_ae_of_integral_log_lt_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (r : ℕ → Ω → ℝ)
    (hint : Integrable (fun ω ↦ Real.log |r 0 ω|) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on r))
    (hident : ∀ k, IdentDistrib (r k) (r 0) P P)
    (hmean : ∫ ω, Real.log |r 0 ω| ∂P < 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∏ j ∈ Finset.range k, |r j ω|) atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ Real.log |r j ω|
  have hXindep : Pairwise ((· ⟂ᵢ[P] ·) on X) :=
    fun i j hij ↦ (hindep hij).comp measurable_log_abs measurable_log_abs
  have hXident : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp measurable_log_abs
  filter_upwards [strong_law_ae_real X hint hXindep hXident] with ω hω
  by_cases hzero : ∃ j, r j ω = 0
  · obtain ⟨j, hj⟩ := hzero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hj])
  · push Not at hzero
    have hprod_eq : ∀ k, ∏ j ∈ Finset.range k, |r j ω| =
        Real.exp (∑ j ∈ Finset.range k, X j ω) := by
      intro k
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (abs_pos.mpr (hzero j))).symm
    simp_rw [hprod_eq]
    have hsum_bot : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, X j ω) atTop atBot := by
      have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((∑ j ∈ Finset.range k, X j ω) / k))
          atTop atBot :=
        Tendsto.atTop_mul_neg hmean tendsto_natCast_atTop_atTop hω
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    exact Real.tendsto_exp_atBot.comp hsum_bot

/-- Almost-sure convergence of `stochasticRateSeq` to `best` whenever `∫ log |η 0| < 0`. -/
theorem tendsto_stochasticRateSeq_ae_of_integral_log_lt_zero
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℕ → Ω → ℝ)
    (hint : Integrable (fun ω ↦ Real.log |η 0 ω|) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hident : ∀ k, IdentDistrib (η k) (η 0) P P)
    (hmean : ∫ ω, Real.log |η 0 ω| ∂P < 0)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ stochasticRateSeq η best x₀ k ω) atTop (𝓝 best) := by
  filter_upwards [tendsto_prod_abs_zero_ae_of_integral_log_lt_zero
    η hint hindep hident hmean] with ω hω
  have hprod : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, η j ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs, Finset.abs_prod] using hω
  simpa only [stochasticRateSeq_def] using tendsto_varyingRateSeq_of_tendsto_prod hprod best x₀

/-- Convergence in probability (`TendstoInMeasure`) of `stochasticRateSeq` to `best` whenever
`∫ log |η 0| < 0`. -/
theorem tendstoInMeasure_stochasticRateSeq_of_integral_log_lt_zero
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℕ → Ω → ℝ)
    (hint : Integrable (fun ω ↦ Real.log |η 0 ω|) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hident : ∀ k, IdentDistrib (η k) (η 0) P P)
    (hmean : ∫ ω, Real.log |η 0 ω| ∂P < 0)
    (best x₀ : E) :
    TendstoInMeasure P (stochasticRateSeq η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_stochasticRateSeq_ae_of_integral_log_lt_zero η hint hindep hident hmean best x₀)
  exact fun k ↦ aestronglyMeasurable_stochasticRateSeq
    (fun j ↦ (hident j).aemeasurable_fst) best x₀ k

private lemma measurable_max_abs_half : Measurable (fun x : ℝ ↦ max |x| (1 / 2 : ℝ)) :=
  (continuous_abs.max continuous_const).measurable

/-- Almost-sure convergence of `stochasticRateSeq` to `best` whenever the i.i.d. random rate
`η` lies almost surely in `(-1, 1)` (`MASTA.tex:688`), requiring neither `η ≠ 0` nor
integrability of `log |η 0|`. -/
theorem tendsto_stochasticRateSeq_ae_of_abs_lt_one
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℕ → Ω → ℝ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hident : ∀ k, IdentDistrib (η k) (η 0) P P)
    (habs : ∀ᵐ ω ∂P, |η 0 ω| < 1)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ stochasticRateSeq η best x₀ k ω) atTop (𝓝 best) := by
  let r : ℕ → Ω → ℝ := fun k ω ↦ max |η k ω| (1 / 2 : ℝ)
  have hr_indep : Pairwise ((· ⟂ᵢ[P] ·) on r) :=
    fun i j hij ↦ (hindep hij).comp measurable_max_abs_half measurable_max_abs_half
  have hr_ident : ∀ k, IdentDistrib (r k) (r 0) P P :=
    fun k ↦ (hident k).comp measurable_max_abs_half
  have hr_aemeas : AEMeasurable (fun ω ↦ Real.log |r 0 ω|) P :=
    measurable_log_abs.comp_aemeasurable
      (measurable_max_abs_half.comp_aemeasurable (hident 0).aemeasurable_fst)
  have hr_lt_one : ∀ᵐ ω ∂P, r 0 ω < 1 := by
    filter_upwards [habs] with ω hω
    exact max_lt hω (by norm_num)
  have hr_log_neg : ∀ᵐ ω ∂P, Real.log |r 0 ω| < 0 := by
    filter_upwards [hr_lt_one] with ω hω
    have hpos : (0 : ℝ) < r 0 ω := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    rw [abs_of_pos hpos]
    exact Real.log_neg hpos hω
  have hr_int : Integrable (fun ω ↦ Real.log |r 0 ω|) P := by
    refine (integrable_const (Real.log 2)).mono' hr_aemeas.aestronglyMeasurable ?_
    filter_upwards [hr_lt_one] with ω hω
    have hhalf : (1 / 2 : ℝ) ≤ r 0 ω := le_max_right _ _
    have hpos : (0 : ℝ) < r 0 ω := lt_of_lt_of_le (by norm_num) hhalf
    rw [Real.norm_eq_abs, abs_of_pos hpos, abs_of_neg (Real.log_neg hpos hω)]
    have hlog : Real.log (1 / 2 : ℝ) ≤ Real.log (r 0 ω) := Real.log_le_log (by norm_num) hhalf
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hr_mean : ∫ ω, Real.log |r 0 ω| ∂P < 0 := by
    have hneg_int : Integrable (fun ω ↦ -Real.log |r 0 ω|) P := hr_int.neg
    have hpos_int : 0 < ∫ ω, -Real.log |r 0 ω| ∂P := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : {ω : Ω | Real.log |r 0 ω| < 0} ⊆
            Function.support (fun ω ↦ -Real.log |r 0 ω|) := by
          intro ω hω
          rw [Function.mem_support]
          exact neg_ne_zero.mpr (ne_of_lt hω)
        have hfull : P {ω : Ω | Real.log |r 0 ω| < 0} = 1 := by
          rw [← measure_univ (μ := P)]
          exact measure_congr (ae_eq_univ.mpr hr_log_neg)
        have hle : (1 : ℝ≥0∞) ≤ P (Function.support (fun ω ↦ -Real.log |r 0 ω|)) :=
          hfull ▸ measure_mono hsub
        exact zero_lt_one.trans_le hle
      · filter_upwards [hr_log_neg] with ω hω
        exact neg_nonneg.mpr (le_of_lt hω)
      · exact hneg_int
    rw [integral_neg] at hpos_int
    linarith
  filter_upwards [tendsto_prod_abs_zero_ae_of_integral_log_lt_zero r hr_int hr_indep
    hr_ident hr_mean] with ω hω
  have hprod_abs : Tendsto (fun k ↦ |∏ j ∈ Finset.range k, η j ω|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hω
    rw [Finset.abs_prod]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih ?_ (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (le_max_right |η k ω| (1 / 2 : ℝ)))]
        exact le_max_left _ _
  have hprod : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, η j ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hprod_abs
  simpa only [stochasticRateSeq_def] using tendsto_varyingRateSeq_of_tendsto_prod hprod best x₀

/-- Convergence in probability (`TendstoInMeasure`) of `stochasticRateSeq` to `best` whenever
the i.i.d. random rate `η` lies almost surely in `(-1, 1)` (`MASTA.tex:688`). -/
theorem tendstoInMeasure_stochasticRateSeq_of_abs_lt_one
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℕ → Ω → ℝ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hident : ∀ k, IdentDistrib (η k) (η 0) P P)
    (habs : ∀ᵐ ω ∂P, |η 0 ω| < 1)
    (best x₀ : E) :
    TendstoInMeasure P (stochasticRateSeq η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_stochasticRateSeq_ae_of_abs_lt_one η hindep hident habs best x₀)
  exact fun k ↦ aestronglyMeasurable_stochasticRateSeq
    (fun j ↦ (hident j).aemeasurable_fst) best x₀ k

/-- General `L`-parameter SLLN contraction when step vectors are pairwise independent and
identically distributed across steps `k` and each coordinate of step `0` has marginal `μ` with
`μ {0} = 0` and `∫ x, Real.log |x| ∂μ < 0` (no independence within step `k` required). -/
theorem tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) (η : ℕ → Fin L → Ω → ℝ) {μ : Measure ℝ}
    (hμ_zero : μ {0} = 0)
    (hμ_int : Integrable (fun x ↦ Real.log |x|) μ)
    (hμ_mean : ∫ x, Real.log |x| ∂μ < 0)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) μ P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiStochasticRateSeq L η best x₀ k ω) atTop (𝓝 best) := by
  let r : ℕ → Ω → ℝ := fun k ω ↦ ∏ l : Fin L, η k l ω
  let prodFn : (Fin L → ℝ) → ℝ := fun v ↦ ∏ l : Fin L, v l
  have hprod_meas : Measurable prodFn :=
    Finset.measurable_fun_prod Finset.univ fun l _ ↦ measurable_pi_apply l
  have hr_indep : Pairwise ((· ⟂ᵢ[P] ·) on r) :=
    fun i j hij ↦ (hindep hij).comp hprod_meas hprod_meas
  have hr_ident : ∀ k, IdentDistrib (r k) (r 0) P P :=
    fun k ↦ (hident k).comp hprod_meas
  have hne_l : ∀ l : Fin L, ∀ᵐ ω ∂P, η 0 l ω ≠ 0 := fun l ↦ by
    have h0 : P {ω | η 0 l ω = 0} = 0 := by
      simpa [hμ_zero] using (hlaw l).measure_eq (p := (· = 0)) (measurableSet_singleton (0 : ℝ))
    rw [ae_iff]
    simpa using h0
  have hne_all : ∀ᵐ ω ∂P, ∀ l : Fin L, η 0 l ω ≠ 0 := ae_all_iff.mpr hne_l
  have hae_eq : (fun ω ↦ ∑ l : Fin L, Real.log |η 0 l ω|) =ᵐ[P]
      (fun ω ↦ Real.log |r 0 ω|) := by
    filter_upwards [hne_all] with ω hω
    dsimp only [r]
    rw [Finset.abs_prod, Real.log_prod fun l _ ↦ abs_ne_zero.mpr (hω l)]
  have hsum_int : Integrable (fun ω ↦ ∑ l : Fin L, Real.log |η 0 l ω|) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hlaw l).integrable_comp hμ_int
  have hr_int : Integrable (fun ω ↦ Real.log |r 0 ω|) P := hsum_int.congr hae_eq
  have hr_mean : ∫ ω, Real.log |r 0 ω| ∂P < 0 := by
    rw [← integral_congr_ae hae_eq,
      integral_finsetSum Finset.univ (f := fun l ω ↦ Real.log |η 0 l ω|)
        (fun l _ ↦ (hlaw l).integrable_comp hμ_int)]
    have hterm : ∀ l : Fin L, ∫ ω, Real.log |η 0 l ω| ∂P = ∫ x, Real.log |x| ∂μ := by
      intro l
      change ∫ ω, ((fun x : ℝ ↦ Real.log |x|) ∘ η 0 l) ω ∂P = ∫ x, Real.log |x| ∂μ
      exact (hlaw l).integral_comp measurable_log_abs.aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hL) hμ_mean
  simpa only [multiStochasticRateSeq_eq_stochasticRateSeq] using
    tendsto_stochasticRateSeq_ae_of_integral_log_lt_zero r hr_int hr_indep hr_ident hr_mean
      best x₀

/-- Convergence in probability (`TendstoInMeasure`) of `multiStochasticRateSeq` under the same
hypotheses as `tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero`. -/
theorem tendstoInMeasure_multiStochasticRateSeq_of_integral_log_lt_zero
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) (η : ℕ → Fin L → Ω → ℝ) {μ : Measure ℝ}
    (hμ_zero : μ {0} = 0)
    (hμ_int : Integrable (fun x ↦ Real.log |x|) μ)
    (hμ_mean : ∫ x, Real.log |x| ∂μ < 0)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) μ P)
    (best x₀ : E) :
    TendstoInMeasure P (multiStochasticRateSeq L η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero hL η hμ_zero hμ_int hμ_mean
      hindep hident hlaw best x₀)
  intro k
  exact aestronglyMeasurable_multiStochasticRateSeq
    (fun j l ↦ ((hident j).comp (measurable_pi_apply l)).aemeasurable_fst) best x₀ k

/-- General SLLN product divergence: if `0 < ∫ ω, Real.log |r 0 ω| ∂P` and `r 0 ω ≠ 0` a.s.,
then `∏ j ∈ Finset.range k, |r j ω|` diverges almost surely to `+∞`. -/
theorem tendsto_prod_abs_atTop_ae_of_integral_log_gt_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (r : ℕ → Ω → ℝ)
    (hint : Integrable (fun ω ↦ Real.log |r 0 ω|) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on r))
    (hident : ∀ k, IdentDistrib (r k) (r 0) P P)
    (hne : ∀ᵐ ω ∂P, r 0 ω ≠ 0)
    (hmean : 0 < ∫ ω, Real.log |r 0 ω| ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∏ j ∈ Finset.range k, |r j ω|) atTop atTop := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ Real.log |r j ω|
  have hXindep : Pairwise ((· ⟂ᵢ[P] ·) on X) :=
    fun i j hij ↦ (hindep hij).comp measurable_log_abs measurable_log_abs
  have hXident : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp measurable_log_abs
  have hne_all : ∀ᵐ ω ∂P, ∀ j, r j ω ≠ 0 := by
    rw [ae_all_iff]
    intro j
    exact (hident j).symm.ae_snd (measurableSet_singleton (0 : ℝ)).compl hne
  filter_upwards [strong_law_ae_real X hint hXindep hXident, hne_all] with ω hω hω_ne
  have hprod_eq : ∀ k, ∏ j ∈ Finset.range k, |r j ω| =
      Real.exp (∑ j ∈ Finset.range k, X j ω) := by
    intro k
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (abs_pos.mpr (hω_ne j))).symm
  simp_rw [hprod_eq]
  have hsum_top : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, X j ω) atTop atTop := by
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((∑ j ∈ Finset.range k, X j ω) / k))
        atTop atTop :=
      Tendsto.atTop_mul_pos hmean tendsto_natCast_atTop_atTop hω
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  exact Real.tendsto_exp_atTop.comp hsum_top

/-- Almost-sure divergence of `stochasticRateSeq` when `0 < ∫ ω, Real.log |r 0 ω| ∂P`, `r 0 ≠ 0`
a.s., and `x₀ ≠ best`. -/
theorem not_tendsto_stochasticRateSeq_ae_of_integral_log_gt_zero
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ → Ω → ℝ)
    (hint : Integrable (fun ω ↦ Real.log |r 0 ω|) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on r))
    (hident : ∀ k, IdentDistrib (r k) (r 0) P P)
    (hne : ∀ᵐ ω ∂P, r 0 ω ≠ 0)
    (hmean : 0 < ∫ ω, Real.log |r 0 ω| ∂P)
    {best x₀ : E} (hx : x₀ ≠ best) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ ‖stochasticRateSeq r best x₀ k ω - best‖) atTop atTop ∧
      ¬ Tendsto (fun k ↦ stochasticRateSeq r best x₀ k ω) atTop (𝓝 best) := by
  have hx_pos : 0 < ‖x₀ - best‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  filter_upwards [tendsto_prod_abs_atTop_ae_of_integral_log_gt_zero
    r hint hindep hident hne hmean] with ω hω
  have hnorm_eq : ∀ k, ‖stochasticRateSeq r best x₀ k ω - best‖ =
      (∏ j ∈ Finset.range k, |r j ω|) * ‖x₀ - best‖ := by
    intro k
    rw [stochasticRateSeq_sub, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hdiv : Tendsto (fun k ↦ ‖stochasticRateSeq r best x₀ k ω - best‖) atTop atTop := by
    simp_rw [hnorm_eq]
    exact hω.atTop_mul_const hx_pos
  refine ⟨hdiv, fun hconv ↦ ?_⟩
  have hzero : Tendsto (fun k ↦ ‖stochasticRateSeq r best x₀ k ω - best‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hconv.sub (tendsto_const_nhds (x := best))).norm
  obtain ⟨k, hk1, hk2⟩ :=
    ((hdiv.eventually (eventually_gt_atTop 1)).and
      (hzero.eventually (gt_mem_nhds zero_lt_one))).exists
  linarith

end StrongLawContraction

section LogMoments

private lemma intervalIntegrable_gaussianPDFReal_mul_log_abs (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ gaussianPDFReal m v x * Real.log |x|) volume a b := by
  have hg : Continuous (gaussianPDFReal m v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hlog : IntervalIntegrable (fun x : ℝ ↦ Real.log |x|) volume a b := by
    simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'
  exact hlog.continuousOn_mul hg.continuousOn

private lemma gaussianPDFReal_le_const (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hsqrt : 0 ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  have hexp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hsqrt

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma integrableOn_log_abs_Ioo (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.log |x|) (Set.Ioo a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Set.Ioo_eq_empty_of_le hab.le]
    exact integrableOn_empty
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mp (by
      simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log')).mono_set
      Set.Ioo_subset_Ioc_self

/-- `Real.log |x|` is integrable against `uniformMeasure (-a) a` for every `a : ℝ`. -/
theorem integrable_log_abs_uniformMeasure (a : ℝ) :
    Integrable (fun x ↦ Real.log |x|) (uniformMeasure (-a) a) := by
  rcases lt_or_ge a (-a) with ha | ha
  · rw [uniformMeasure_eq_zero_of_le ha.le]
    exact integrable_zero_measure
  · refine integrable_uniformMeasure ?_
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'

/-- Exact logarithmic moment of the symmetric uniform law on `(-a, a)`: `Real.log a - 1`. -/
theorem integral_log_abs_uniformMeasure {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log |x| ∂uniformMeasure (-a) a = Real.log a - 1 := by
  rw [integral_uniformMeasure (by linarith)]
  simp only [Real.log_abs, integral_log, Real.log_neg_eq_log, smul_eq_mul]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [ha0]
  ring

/-- The uniform distribution on `(-2, 2)` has negative log-moment `Real.log 2 - 1 < 0`. -/
theorem integral_log_abs_uniformMeasure_two_lt_zero :
    ∫ x, Real.log |x| ∂uniformMeasure (-2) 2 < 0 := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, integral_log_abs_uniformMeasure (by norm_num)]
  have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr two_lt_exp_one
  linarith

/-- First absolute moment of `uniformMeasure (-2) 2` equals `1`. -/
theorem integral_abs_uniformMeasure_two :
    ∫ x, |x| ∂uniformMeasure (-2) 2 = 1 := by
  rw [integral_uniformMeasure (by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-2) 0) (continuous_abs.intervalIntegrable 0 2)]
  have hleft : ∫ x in (-2 : ℝ)..0, |x| = ∫ x in (-2 : ℝ)..0, (-x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonpos hx.2
  have hright : ∫ x in (0 : ℝ)..2, |x| = ∫ x in (0 : ℝ)..2, x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonneg hx.1
  rw [hleft, hright, intervalIntegral.integral_neg, integral_id, integral_id]
  norm_num

/-- Second moment of `uniformMeasure (-2) 2` equals `4 / 3`. -/
theorem integral_sq_uniformMeasure_two :
    ∫ x, x ^ 2 ∂uniformMeasure (-2) 2 = 4 / 3 := by
  rw [integral_uniformMeasure (by norm_num), integral_pow]
  norm_num

/-- Half of the mass of `uniformMeasure (-2) 2` lies in `{x | 1 ≤ |x|}` (so non-resampled `η`
fails convergence with probability `1/2`, even though i.i.d. resampling converges a.s.). -/
theorem uniformMeasure_two_abs_ge_one :
    uniformMeasure (-2) 2 {x | 1 ≤ |x|} = 1 / 2 := by
  have hinter : {x : ℝ | 1 ≤ |x|} ∩ Set.Ioc (-2) 2 = Set.Ioc (-2) (-1) ∪ Set.Icc 1 2 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_union, Set.mem_Icc,
      le_abs]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · right; exact ⟨h1, h3⟩
      · left; exact ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), h1, by linarith⟩
      · exact ⟨Or.inl h1, by linarith, h2⟩
  have hdisj : Disjoint (Set.Ioc (-2 : ℝ) (-1)) (Set.Icc 1 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [uniformMeasure_apply, hinter, measure_union hdisj measurableSet_Icc,
    Real.volume_Ioc, Real.volume_Icc]
  norm_num
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma integrable_log_abs_truncatedNormal_Ioo (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ Real.log |x|) (truncatedNormalMeasure m v (Set.Ioo (-2) 2)) := by
  by_cases hv : v = 0
  · classical
    subst hv
    rw [truncatedNormalMeasure_zero_var]
    split_ifs
    · exact integrable_dirac (by simp)
    · exact integrable_zero_measure
  · have hpdf : truncatedNormalPDF m v (Set.Ioo (-2) 2) =
        fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal m v (Set.Ioo (-2) 2) x) :=
      funext (truncatedNormalPDF_eq_ofReal m v (Set.Ioo (-2) 2))
    rw [truncatedNormalMeasure_eq_withDensity m hv measurableSet_Ioo, hpdf,
      integrable_withDensity_ofReal_iff
        (measurable_truncatedNormalPDFReal m v measurableSet_Ioo).aemeasurable
        (ae_of_all _ fun _ ↦ truncatedNormalPDFReal_nonneg m v _ _)]
    have hsupp : (fun x ↦ truncatedNormalPDFReal m v (Set.Ioo (-2) 2) x • Real.log |x|) =
        (Set.Ioo (-2 : ℝ) 2).indicator (fun x ↦
          (gaussianPDFReal m v x / (gaussianReal m v).real (Set.Ioo (-2) 2)) * Real.log |x|) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (-2 : ℝ) 2 <;> simp [hx]
    rw [hsupp, integrable_indicator_iff measurableSet_Ioo]
    have hZ : 0 ≤ (gaussianReal m v).real (Set.Ioo (-2) 2) := measureReal_nonneg
    refine ((integrableOn_log_abs_Ioo (-2) 2).norm.const_mul
      ((√(2 * Real.pi * (v : ℝ)))⁻¹ / (gaussianReal m v).real (Set.Ioo (-2) 2))).mono' ?_ ?_
    · exact (((measurable_gaussianPDFReal m v).div_const _).mul
        measurable_log_abs).aestronglyMeasurable.restrict
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (div_nonneg (gaussianPDFReal_nonneg m v x) hZ)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (gaussianPDFReal_le_const m v x) hZ) (abs_nonneg _)

private lemma integral_log_abs_truncatedNormal_Ioo_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, Real.log |x| ∂truncatedNormalMeasure m v (Set.Ioo (-2) 2) =
      ∫ x in (-2 : ℝ)..2,
        (gaussianPDFReal m v x / (gaussianReal m v).real (Set.Ioo (-2) 2)) * Real.log |x| := by
  set Z : ℝ := (gaussianReal m v).real (Set.Ioo (-2) 2)
  have hpdf : truncatedNormalPDF m v (Set.Ioo (-2) 2) =
      fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal m v (Set.Ioo (-2) 2) x) :=
    funext (truncatedNormalPDF_eq_ofReal m v (Set.Ioo (-2) 2))
  rw [truncatedNormalMeasure_eq_withDensity m hv measurableSet_Ioo, hpdf,
    integral_withDensity_ofReal
      (measurable_truncatedNormalPDFReal m v measurableSet_Ioo).aemeasurable
      (ae_of_all _ fun _ ↦ truncatedNormalPDFReal_nonneg m v _ _)]
  have hsupp : (fun x ↦ truncatedNormalPDFReal m v (Set.Ioo (-2) 2) x • Real.log |x|) =
      (Set.Ioo (-2 : ℝ) 2).indicator (fun x ↦ (gaussianPDFReal m v x / Z) * Real.log |x|) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-2 : ℝ) 2 <;> simp [hx, Z]
  rw [hsupp, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-- `Real.log |x|` is integrable against `truncatedNormalMeasure 0 v (Set.Ioo (-2) 2)` for every
`v : ℝ≥0`. -/
theorem integrable_log_abs_truncatedNormalMeasure_zero_Ioo (v : ℝ≥0) :
    Integrable (fun x ↦ Real.log |x|) (truncatedNormalMeasure 0 v (Set.Ioo (-2) 2)) :=
  integrable_log_abs_truncatedNormal_Ioo 0 v

/-- Every centered truncated normal law on `(-2, 2)` with positive variance has negative
logarithmic moment. -/
theorem integral_log_abs_truncatedNormalMeasure_zero_Ioo_lt_zero {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, Real.log |x| ∂truncatedNormalMeasure 0 v (Set.Ioo (-2) 2) < 0 := by
  set Z : ℝ := (gaussianReal 0 v).real (Set.Ioo (-2) 2)
  have hZ : 0 < Z := measureReal_gaussianReal_pos 0 hv
    (l := ((-2 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (by norm_num)) (by rw [EReal.preimage_coe_Ioo])
  rw [integral_log_abs_truncatedNormal_Ioo_eq 0 hv]
  have hint_fn : ∀ a b : ℝ,
      IntervalIntegrable (fun x ↦ (gaussianPDFReal 0 v x / Z) * Real.log |x|) volume a b :=
    fun a b ↦ by
      simpa only [div_eq_mul_inv, mul_right_comm] using
        (intervalIntegrable_gaussianPDFReal_mul_log_abs 0 v a b).mul_const Z⁻¹
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn (-2) 0) (hint_fn 0 2)]
  have hsymm : ∫ x in (-2 : ℝ)..0, (gaussianPDFReal 0 v x / Z) * Real.log |x| =
      ∫ x in (0 : ℝ)..2, (gaussianPDFReal 0 v x / Z) * Real.log |x| := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x ↦ (gaussianPDFReal 0 v x / Z) * Real.log |x|) (a := (0 : ℝ)) (b := 2)
    simp only [neg_zero, gaussianPDFReal_zero_neg, abs_neg] at hcomp
    exact hcomp.symm
  rw [hsymm, ← two_mul]
  let p : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 v x / Z
  have hmono : AntitoneOn p (Set.Ici 0) := fun x hx y hy hxy ↦
    div_le_div_of_nonneg_right (antitoneOn_gaussianPDFReal 0 v hx hy hxy) hZ.le
  have hsplit : ∫ x in (0 : ℝ)..2, p x * Real.log |x| =
      (∫ x in (0 : ℝ)..2, (p x - p 1) * Real.log |x|) +
        ∫ x in (0 : ℝ)..2, p 1 * Real.log |x| := by
    have h1 : IntervalIntegrable (fun x ↦ (p x - p 1) * Real.log |x|) volume 0 2 := by
      have hsub : (fun x ↦ (p x - p 1) * Real.log |x|) =
          fun x ↦ p x * Real.log |x| - p 1 * Real.log |x| := by ext x; ring
      rw [hsub]
      refine (hint_fn 0 2).sub ?_
      simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'.const_mul _
    have h2 : IntervalIntegrable (fun x ↦ p 1 * Real.log |x|) volume 0 2 := by
      simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'.const_mul _
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hle0 : ∫ x in (0 : ℝ)..2, (p x - p 1) * Real.log |x| ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    rw [Real.log_abs, neg_nonneg]
    rcases le_or_gt x 1 with hx1 | hx1
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hmono hx.1 (by norm_num) hx1)) (Real.log_nonpos hx.1 hx1)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmono (by norm_num) hx.1 hx1.le)) (Real.log_nonneg hx1.le)
  have hmain_lt : ∫ x in (0 : ℝ)..2, p 1 * Real.log |x| < 0 := by
    rw [intervalIntegral.integral_const_mul]
    simp only [Real.log_abs, integral_log_from_zero]
    have hp1 : 0 < p 1 := div_pos (gaussianPDFReal_pos 0 v 1 hv) hZ
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr two_lt_exp_one
    exact mul_neg_of_pos_of_neg hp1 (by linarith)
  exact mul_neg_of_pos_of_neg two_pos (by rw [hsplit]; linarith)

/-- `Real.log |x|` is integrable against `gaussianReal 0 v` for every `v : ℝ≥0`. -/
theorem integrable_log_abs_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x ↦ Real.log |x|) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  · rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
    have hmeas : AEStronglyMeasurable (fun x ↦ gaussianPDFReal 0 v x • Real.log |x|) volume :=
      ((measurable_gaussianPDFReal 0 v).mul measurable_log_abs).aestronglyMeasurable
    have hIcc : IntegrableOn (fun x ↦ gaussianPDFReal 0 v x • Real.log |x|) (Set.Icc (-1) 1) := by
      have hlogIcc : IntegrableOn (fun x : ℝ ↦ Real.log |x|) (Set.Icc (-1) 1) := by
        refine (IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm)
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'
      refine (hlogIcc.norm.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹).mono' hmeas.restrict ?_
      refine ae_of_all _ fun x ↦ ?_
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
      exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le_const 0 v x) (abs_nonneg _)
    have hCompl :
        IntegrableOn (fun x ↦ gaussianPDFReal 0 v x • Real.log |x|) (Set.Icc (-1) 1)ᶜ := by
      have hid_int : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * |x|) volume := by
        have h1 : Integrable id (gaussianReal 0 v) :=
          memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
        rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h1
        simpa only [id_eq, Real.norm_eq_abs, smul_eq_mul, abs_mul,
          abs_of_nonneg (gaussianPDFReal_nonneg 0 v _)] using h1.norm
      refine hid_int.integrableOn.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hx
      have hx1 : 1 < |x| := by
        rcases le_or_gt (-1) x with h | h
        · exact lt_abs.mpr (Or.inl (hx h))
        · exact lt_abs.mpr (Or.inr (by linarith))
      have hlog_le : |Real.log (|x|)| ≤ |x| := by
        rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hx1)]
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
      exact mul_le_mul_of_nonneg_left hlog_le (gaussianPDFReal_nonneg 0 v x)
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    exact hIcc.union hCompl

private lemma integral_gaussianReal_zero_eq_two_mul_Ioi {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, Real.log |x| ∂gaussianReal 0 v =
      2 * ((∫ x in Set.Ioc (0 : ℝ) 1, gaussianPDFReal 0 v x * Real.log |x|) +
        ∫ x in Set.Ioi (1 : ℝ), gaussianPDFReal 0 v x * Real.log |x|) := by
  let p : ℝ → ℝ := gaussianPDFReal 0 v
  have hint : Integrable (fun x ↦ p x * Real.log |x|) volume := by
    have h := integrable_log_abs_gaussianReal_zero v
    rwa [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hIic : ∫ x in Set.Iic (0 : ℝ), p x * Real.log |x| =
      ∫ x in Set.Ioi (0 : ℝ), p x * Real.log |x| := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ p x * Real.log |x|)
    simp only [neg_zero, p, gaussianPDFReal_zero_neg, abs_neg] at h
    exact h.symm
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, hIic, ← two_mul]
  have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact zero_lt_one.trans hx
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2
    linarith [hx1.2, hx2]
  rw [hsplit_Ioi]
  congr 1
  exact setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn

/-- Every centered Gaussian with `0 < v < exp 1` has negative logarithmic moment. -/
theorem integral_log_abs_gaussianReal_zero_lt_zero {v : ℝ≥0} (hv0 : 0 < v)
    (hv1 : (v : ℝ) < Real.exp 1) :
    ∫ x, Real.log |x| ∂gaussianReal 0 v < 0 := by
  have hv : v ≠ 0 := hv0.ne'
  let p : ℝ → ℝ := gaussianPDFReal 0 v
  have hint : Integrable (fun x ↦ p x * Real.log |x|) volume := by
    have h := integrable_log_abs_gaussianReal_zero v
    rwa [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h
  rw [integral_gaussianReal_zero_eq_two_mul_Ioi hv]
  have h_left : ∫ x in Set.Ioc (0 : ℝ) 1, p x * Real.log |x| ≤ -p 1 := by
    have hmono : ∀ x ∈ Set.Ioc (0 : ℝ) 1, p x * Real.log |x| ≤ p 1 * Real.log |x| := by
      intro x hx
      rw [Real.log_abs]
      have hp : p 1 ≤ p x := antitoneOn_gaussianPDFReal 0 v hx.1.le (by norm_num) hx.2
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
      nlinarith
    have hint2 : IntegrableOn (fun x ↦ p 1 * Real.log |x|) (Set.Ioc 0 1) :=
      ((integrableOn_log_abs_Ioo 0 1).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul (p 1)
    have hle := setIntegral_mono_on hint.integrableOn hint2 measurableSet_Ioc hmono
    have hcalc : ∫ x in Set.Ioc (0 : ℝ) 1, p 1 * Real.log |x| = -p 1 := by
      rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
      simp only [Real.log_abs, integral_log_from_zero, Real.log_one, mul_zero, zero_sub,
        mul_neg, mul_one]
    exact hle.trans_eq hcalc
  have hx_p_int : Integrable (fun x : ℝ ↦ x * p x) volume := by
    have h1 : Integrable id (gaussianReal 0 v) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h1
    simpa only [id_eq, smul_eq_mul, mul_comm] using h1
  have h_ftc : ∫ x in Set.Ioi (1 : ℝ), x * p x = (v : ℝ) * p 1 := by
    have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt (fun t ↦ -(v : ℝ) * p t) (x * p x) x := by
      intro x _
      have hd := (hasDerivAt_gaussianPDFReal 0 v x).const_mul (-(v : ℝ))
      have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv0).ne'
      convert hd using 1
      field_simp [hv_ne]
      ring
    have htend : Tendsto (fun t : ℝ ↦ -(v : ℝ) * p t) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * (v : ℝ))) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hneg : Tendsto (fun t : ℝ ↦ -(t ^ 2 / (2 * (v : ℝ)))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (hsq.atTop_div_const (by positivity : 0 < 2 * (v : ℝ)))
        simpa only [sub_zero, neg_div] using hneg
      have hexp : Tendsto p atTop (𝓝 0) := by
        simp only [p, gaussianPDFReal_def]
        simpa only [Function.comp_apply, mul_zero] using
          tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hpow)
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hx_p_int.integrableOn htend
    simpa only [zero_sub, neg_mul, neg_neg] using hres
  have h_right : ∫ x in Set.Ioi (1 : ℝ), p x * Real.log |x| ≤ ((v : ℝ) / Real.exp 1) * p 1 := by
    have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
        p x * Real.log |x| ≤ (Real.exp 1)⁻¹ * (x * p x) := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.log_abs]
      have hlog : Real.log x ≤ x / Real.exp 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hx0 (Real.exp_pos 1))
        rw [Real.log_div hx0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
        linarith
      calc
        p x * Real.log x ≤ p x * (x / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hlog (gaussianPDFReal_nonneg 0 v x)
        _ = (Real.exp 1)⁻¹ * (x * p x) := by ring
    have hle := setIntegral_mono_on hint.integrableOn (hx_p_int.integrableOn.const_mul _)
      measurableSet_Ioi hpt
    rw [integral_const_mul, h_ftc] at hle
    ring_nf at hle ⊢
    exact hle
  have hp1 : 0 < p 1 := gaussianPDFReal_pos 0 v 1 hv
  have hcoef : (v : ℝ) / Real.exp 1 - 1 < 0 := by
    rw [sub_neg, div_lt_one (Real.exp_pos 1)]
    exact hv1
  have hmul_neg : ((v : ℝ) / Real.exp 1 - 1) * p 1 < 0 := mul_neg_of_neg_of_pos hcoef hp1
  exact mul_neg_of_pos_of_neg two_pos (by linarith)

end LogMoments

section PropositionsAndExamples

/-- **Proposition 1** (`MASTA.tex:690-692`): if `(η k)` are pairwise independent and uniformly
distributed on `(-2, 2)`, then `stochasticRateSeq η best x₀` converges almost surely to `best`. -/
theorem tendsto_stochasticRateSeq_uniform_ae
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℕ → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hlaw : ∀ k, HasLaw (η k) (uniformMeasure (-2) 2) P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ stochasticRateSeq η best x₀ k ω) atTop (𝓝 best) :=
  tendsto_stochasticRateSeq_ae_of_integral_log_lt_zero η
    ((hlaw 0).integrable_comp (integrable_log_abs_uniformMeasure 2))
    hindep (fun k ↦ (hlaw k).identDistrib (hlaw 0))
    (by
      change ∫ ω, ((fun x : ℝ ↦ Real.log |x|) ∘ η 0) ω ∂P < 0
      rw [(hlaw 0).integral_comp measurable_log_abs.aestronglyMeasurable]
      exact integral_log_abs_uniformMeasure_two_lt_zero)
    best x₀

/-- **Proposition 1** (`MASTA.tex:690-692`), convergence in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_stochasticRateSeq_uniform
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℕ → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hlaw : ∀ k, HasLaw (η k) (uniformMeasure (-2) 2) P)
    (best x₀ : E) :
    TendstoInMeasure P (stochasticRateSeq η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_stochasticRateSeq_uniform_ae hindep hlaw best x₀)
  exact fun k ↦ aestronglyMeasurable_stochasticRateSeq (fun j ↦ (hlaw j).aemeasurable) best x₀ k

/-- **Example 3** (`MASTA.tex:704-720`, Eq. (14)): with `η k ~ U(-2, 2)` and
`Best = examBest = [1, 2]ᵀ`, every trajectory converges almost surely to `examBest`. -/
theorem tendsto_stochasticRateSeq_exam_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hlaw : ∀ k, HasLaw (η k) (uniformMeasure (-2) 2) P)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ stochasticRateSeq η examBest x₀ k ω) atTop (𝓝 examBest) :=
  tendsto_stochasticRateSeq_uniform_ae hindep hlaw examBest x₀

/-- **Example 3** (`MASTA.tex:704-720`, Eq. (14)), convergence in probability. -/
theorem tendstoInMeasure_stochasticRateSeq_exam
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℕ → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on η))
    (hlaw : ∀ k, HasLaw (η k) (uniformMeasure (-2) 2) P)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    TendstoInMeasure P (stochasticRateSeq η examBest x₀) atTop (fun _ ↦ examBest) :=
  tendstoInMeasure_stochasticRateSeq_uniform hindep hlaw examBest x₀

private lemma uniformMeasure_two_singleton_zero : uniformMeasure (-2) 2 {0} = 0 := by
  rw [uniformMeasure_apply, Set.singleton_inter_of_mem (by norm_num : (0 : ℝ) ∈ Set.Ioc (-2) 2),
    Real.volume_singleton, mul_zero]

/-- **Proposition 2** (`MASTA.tex:700-702`): for `0 < L`, if the step vectors `fun k ω l ↦ η k l ω`
are pairwise independent and identically distributed across `k` with coordinate marginals
`uniformMeasure (-2) 2`, then `multiStochasticRateSeq L η best x₀` converges a.s. to `best`. -/
theorem tendsto_multiStochasticRateSeq_uniform_ae
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (uniformMeasure (-2) 2) P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiStochasticRateSeq L η best x₀ k ω) atTop (𝓝 best) :=
  tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero hL η
    uniformMeasure_two_singleton_zero (integrable_log_abs_uniformMeasure 2)
    integral_log_abs_uniformMeasure_two_lt_zero hindep hident hlaw best x₀

/-- **Proposition 2** (`MASTA.tex:700-702`), convergence in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_multiStochasticRateSeq_uniform
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (uniformMeasure (-2) 2) P)
    (best x₀ : E) :
    TendstoInMeasure P (multiStochasticRateSeq L η best x₀) atTop (fun _ ↦ best) :=
  tendstoInMeasure_multiStochasticRateSeq_of_integral_log_lt_zero hL η
    uniformMeasure_two_singleton_zero (integrable_log_abs_uniformMeasure 2)
    integral_log_abs_uniformMeasure_two_lt_zero hindep hident hlaw best x₀

/-- **Proposition 2** (`MASTA.tex:700-702`) for a jointly `iIndepFun` 2D array of `U(-2, 2)`
parameters `(p : ℕ × Fin L) ↦ η p.1 p.2`. -/
theorem tendsto_multiStochasticRateSeq_uniform_of_iIndepFun_ae
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {η : ℕ → Fin L → Ω → ℝ}
    (hindep : iIndepFun (fun (p : ℕ × Fin L) ω ↦ η p.1 p.2 ω) P)
    (hlaw : ∀ k l, HasLaw (η k l) (uniformMeasure (-2) 2) P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiStochasticRateSeq L η best x₀ k ω) atTop (𝓝 best) := by
  have hindep_step : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)) := by
    intro i j hij
    let S : Finset (ℕ × Fin L) := Finset.univ.map ⟨fun l ↦ (i, l),
      fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    let T : Finset (ℕ × Fin L) := Finset.univ.map ⟨fun l ↦ (j, l),
      fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and] at ha hb
      obtain ⟨_, ha'⟩ := ha
      obtain ⟨_, hb'⟩ := hb
      have h1 : a = i := (Prod.ext_iff.mp ha').1.symm
      have h2 : a = j := (Prod.ext_iff.mp hb').1.symm
      exact hij (h1.symm.trans h2)
    have hfin := hindep.indepFun_finset₀ S T hST fun p ↦ (hlaw p.1 p.2).aemeasurable
    let φ : (S → ℝ) → (Fin L → ℝ) := fun f l ↦
      f ⟨(i, l), Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
    let ψ : (T → ℝ) → (Fin L → ℝ) := fun f l ↦
      f ⟨(j, l), Finset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hfin.comp hφ hψ
  have hlaw_vec : ∀ k,
      HasLaw (fun ω l ↦ η k l ω) (Measure.pi fun _ : Fin L ↦ uniformMeasure (-2) 2) P := by
    intro k
    have hpre : iIndepFun (fun l ω ↦ η k l ω) P :=
      hindep.precomp (g := fun l : Fin L ↦ (k, l)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
    exact hpre.hasLaw_pi (fun l ↦ hlaw k l)
  have hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P :=
    fun k ↦ (hlaw_vec k).identDistrib (hlaw_vec 0)
  exact tendsto_multiStochasticRateSeq_uniform_ae hL hindep_step hident (hlaw 0) best x₀

private lemma truncatedNormalMeasure_zero_Ioo_singleton_zero {v : ℝ≥0} (hv : v ≠ 0) :
    truncatedNormalMeasure 0 v (Set.Ioo (-2) 2) {0} = 0 := by
  have hac : truncatedNormalMeasure 0 v (Set.Ioo (-2) 2) ≪ volume := by
    rw [truncatedNormalMeasure_def]
    exact cond_absolutelyContinuous.trans (gaussianReal_absolutelyContinuous 0 hv)
  exact hac Real.volume_singleton

/-- **Proposition 3 (truncated Gaussian, `MASTA.tex:722-724`)**: for `0 < L` and any `v : ℝ≥0`,
if the step vectors have centered truncated normal marginals on `(-2, 2)`, then
`multiStochasticRateSeq L η best x₀` converges almost surely to `best`. -/
theorem tendsto_multiStochasticRateSeq_truncatedNormal_ae
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {v : ℝ≥0} {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (truncatedNormalMeasure 0 v (Set.Ioo (-2) 2)) P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiStochasticRateSeq L η best x₀ k ω) atTop (𝓝 best) := by
  by_cases hv : v = 0
  · subst hv
    have hdirac : HasLaw (η 0 ⟨0, hL⟩) (Measure.dirac 0) P := by
      classical
      have h0 := hlaw ⟨0, hL⟩
      rw [truncatedNormalMeasure_zero_var] at h0
      split_ifs at h0 with hmem
      · exact h0
      · exact absurd (by norm_num : (0 : ℝ) ∈ Set.Ioo (-2) 2) hmem
    filter_upwards [hdirac.ae_eq_of_dirac] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    symm
    rw [multiStochasticRateSeq_eq]
    have hprod_zero : ∏ j ∈ Finset.range k, ∏ l : Fin L, η j l ω = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk)
        (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hL⟩) hω)
    rw [hprod_zero, zero_smul, add_zero]
  · exact tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero hL η
      (truncatedNormalMeasure_zero_Ioo_singleton_zero hv)
      (integrable_log_abs_truncatedNormalMeasure_zero_Ioo v)
      (integral_log_abs_truncatedNormalMeasure_zero_Ioo_lt_zero hv)
      hindep hident hlaw best x₀

/-- **Proposition 3 (truncated Gaussian, `MASTA.tex:722-724`)**, convergence in probability. -/
theorem tendstoInMeasure_multiStochasticRateSeq_truncatedNormal
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {v : ℝ≥0} {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (truncatedNormalMeasure 0 v (Set.Ioo (-2) 2)) P)
    (best x₀ : E) :
    TendstoInMeasure P (multiStochasticRateSeq L η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_multiStochasticRateSeq_truncatedNormal_ae hL hindep hident hlaw best x₀)
  intro k
  exact aestronglyMeasurable_multiStochasticRateSeq
    (fun j l ↦ ((hident j).comp (measurable_pi_apply l)).aemeasurable_fst) best x₀ k

/-- **Proposition 3 (untruncated centered Gaussian, `MASTA.tex:722-724`)**: for `0 < L` and
`(v : ℝ) < Real.exp 1`, if the step vectors have marginals `gaussianReal 0 v`, then
`multiStochasticRateSeq L η best x₀` converges almost surely to `best`. -/
theorem tendsto_multiStochasticRateSeq_gaussianReal_ae
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {v : ℝ≥0} (hv : (v : ℝ) < Real.exp 1) {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (gaussianReal 0 v) P)
    (best x₀ : E) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ multiStochasticRateSeq L η best x₀ k ω) atTop (𝓝 best) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hdirac : HasLaw (η 0 ⟨0, hL⟩) (Measure.dirac 0) P := by
      simpa only [gaussianReal_zero_var] using hlaw ⟨0, hL⟩
    filter_upwards [hdirac.ae_eq_of_dirac] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    symm
    rw [multiStochasticRateSeq_eq]
    have hprod_zero : ∏ j ∈ Finset.range k, ∏ l : Fin L, η j l ω = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hk)
        (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hL⟩) hω)
    rw [hprod_zero, zero_smul, add_zero]
  · have hsing : gaussianReal 0 v {0} = 0 :=
      (gaussianReal_absolutelyContinuous 0 hv0) Real.volume_singleton
    exact tendsto_multiStochasticRateSeq_ae_of_integral_log_lt_zero hL η hsing
      (integrable_log_abs_gaussianReal_zero v)
      (integral_log_abs_gaussianReal_zero_lt_zero (pos_iff_ne_zero.mpr hv0) hv)
      hindep hident hlaw best x₀

/-- **Proposition 3 (untruncated centered Gaussian, `MASTA.tex:722-724`)**, convergence in
probability. -/
theorem tendstoInMeasure_multiStochasticRateSeq_gaussianReal
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) {v : ℝ≥0} (hv : (v : ℝ) < Real.exp 1) {η : ℕ → Fin L → Ω → ℝ}
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)))
    (hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P)
    (hlaw : ∀ l : Fin L, HasLaw (η 0 l) (gaussianReal 0 v) P)
    (best x₀ : E) :
    TendstoInMeasure P (multiStochasticRateSeq L η best x₀) atTop (fun _ ↦ best) := by
  refine tendstoInMeasure_of_tendsto_ae ?_
    (tendsto_multiStochasticRateSeq_gaussianReal_ae hL hv hindep hident hlaw best x₀)
  intro k
  exact aestronglyMeasurable_multiStochasticRateSeq
    (fun j l ↦ ((hident j).comp (measurable_pi_apply l)).aemeasurable_fst) best x₀ k

private lemma exists_infinitePi_not_tendsto {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hne : Q {0} = 0) (hintQ : Integrable (fun x ↦ Real.log |x|) Q)
    (hpos : 0 < ∫ x, Real.log |x| ∂Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Fin 1 → Ω → ℝ),
      Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)) ∧
      (∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P) ∧
      (∀ l, HasLaw (η 0 l) Q P) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ ‖multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω - 0‖) atTop atTop ∧
        ¬ Tendsto (fun k ↦ multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω) atTop (𝓝 0)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let η : ℕ → Fin 1 → (ℕ → ℝ) → ℝ := fun k _ ω ↦ ω k
  have hcoord : Pairwise ((· ⟂ᵢ[P] ·) on (fun k (ω : ℕ → ℝ) ↦ ω k)) :=
    fun i j hij ↦ (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).indepFun hij
  have hmeas_vec : Measurable (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)) :=
    fun i j hij ↦ (hcoord hij).comp hmeas_vec hmeas_vec
  have hident_coord : ∀ k, IdentDistrib (fun ω : ℕ → ℝ ↦ ω k) (fun ω : ℕ → ℝ ↦ ω 0) P P :=
    fun k ↦ Q.identDistrib_eval_infinitePi k 0
  have hident : ∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P :=
    fun k ↦ (hident_coord k).comp hmeas_vec
  have hlaw : ∀ l : Fin 1, HasLaw (η 0 l) Q P := fun _ ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).hasLaw
  have hne_ae : ∀ᵐ ω ∂P, (ω 0 : ℝ) ≠ 0 := by
    have h0 : P {ω : ℕ → ℝ | ω 0 = 0} = 0 := by
      simpa [hne] using (hlaw 0).measure_eq (p := (· = 0)) (measurableSet_singleton (0 : ℝ))
    rw [ae_iff]
    simpa using h0
  have hint : Integrable (fun ω : ℕ → ℝ ↦ Real.log |ω 0|) P := (hlaw 0).integrable_comp hintQ
  have hmean : 0 < ∫ ω : ℕ → ℝ, Real.log |ω 0| ∂P := by
    change 0 < ∫ ω : ℕ → ℝ, ((fun x : ℝ ↦ Real.log |x|) ∘ η 0 0) ω ∂P
    rw [(hlaw 0).integral_comp measurable_log_abs.aestronglyMeasurable]
    exact hpos
  have hdiv := not_tendsto_stochasticRateSeq_ae_of_integral_log_gt_zero
    (fun k (ω : ℕ → ℝ) ↦ ω k) hint hcoord hident_coord hne_ae hmean (best := (0 : ℝ)) (x₀ := 1)
    one_ne_zero
  have hseq_eq : ∀ k ω, multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω =
      stochasticRateSeq (fun k ω ↦ ω k) (0 : ℝ) 1 k ω := by
    intro k ω
    rw [multiStochasticRateSeq_def, stochasticRateSeq_def]
    congr 1
    funext j
    simp [η]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, η, hindep, hident, hlaw, ?_⟩
  filter_upwards [hdiv] with ω hω
  simpa only [hseq_eq] using hω

/-- Positive log-moment for the non-centered truncated normal `N(3/2, 1/100)` on `(-2, 2)`. -/
theorem integral_log_abs_truncatedNormalMeasure_noncentered_pos :
    0 < ∫ x, Real.log |x| ∂truncatedNormalMeasure (3 / 2) (1 / 100) (Set.Ioo (-2) 2) := by
  have hv : (1 / 100 : ℝ≥0) ≠ 0 := by norm_num
  set Z : ℝ := (gaussianReal (3 / 2) (1 / 100)).real (Set.Ioo (-2) 2)
  have hZ : 0 < Z := measureReal_gaussianReal_pos (3 / 2) hv
    (l := ((-2 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (by norm_num)) (by rw [EReal.preimage_coe_Ioo])
  rw [integral_log_abs_truncatedNormal_Ioo_eq (3 / 2) hv]
  let f : ℝ → ℝ := fun x ↦ (gaussianPDFReal (3 / 2) (1 / 100) x / Z) * Real.log |x|
  have hf : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    simpa only [f, div_eq_mul_inv, mul_right_comm] using
      (intervalIntegrable_gaussianPDFReal_mul_log_abs (3 / 2) (1 / 100) a b).mul_const Z⁻¹
  have hsplit : ∫ x in (-2 : ℝ)..2, f x =
      (∫ x in (-2 : ℝ)..(-1), f x) + (∫ x in (-1 : ℝ)..1, f x) +
        (∫ x in (1 : ℝ)..(6 / 5), f x) + (∫ x in (6 / 5 : ℝ)..(9 / 5), f x) +
          ∫ x in (9 / 5 : ℝ)..2, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-2) (-1)) (hf (-1) 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hf (-1) 1) (hf 1 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hf 1 (6 / 5)) (hf (6 / 5) 2),
      ← intervalIntegral.integral_add_adjacent_intervals (hf (6 / 5) (9 / 5)) (hf (9 / 5) 2)]
    ring
  have hnonneg_I1 : 0 ≤ ∫ x in (-2 : ℝ)..(-1), f x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    exact mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ x) hZ.le)
      (Real.log_nonneg (le_abs.mpr (Or.inr (by linarith [hx.2]))))
  have hnonneg_I3 : 0 ≤ ∫ x in (1 : ℝ)..(6 / 5), f x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    exact mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ x) hZ.le)
      (Real.log_nonneg (le_abs.mpr (Or.inl hx.1)))
  have hnonneg_I5 : 0 ≤ ∫ x in (9 / 5 : ℝ)..2, f x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
    exact mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ x) hZ.le)
      (Real.log_nonneg (le_abs.mpr (Or.inl (by linarith [hx.1]))))
  let C : ℝ := (√(2 * Real.pi * ((1 / 100 : ℝ≥0) : ℝ)))⁻¹ / Z
  have hC : 0 < C := div_pos (by positivity) hZ
  have hp_eval : ∀ x : ℝ, gaussianPDFReal (3 / 2) (1 / 100) x / Z =
      C * Real.exp (-(x - 3 / 2) ^ 2 / (2 * ((1 / 100 : ℝ≥0) : ℝ))) := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [C, div_eq_mul_inv]
    ring
  have hlow_I2 : -(2 * C * Real.exp (-25 / 2)) ≤ ∫ x in (-1 : ℝ)..1, f x := by
    have hp_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        gaussianPDFReal (3 / 2) (1 / 100) x / Z ≤ C * Real.exp (-25 / 2) := by
      intro x hx
      rw [hp_eval]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hsq : (1 / 4 : ℝ) ≤ (x - 3 / 2) ^ 2 := by
        have hxle : x - 3 / 2 ≤ -(1 / 2) := by linarith [hx.2]
        nlinarith
      norm_num at hsq ⊢
      linarith
    have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, C * Real.exp (-25 / 2) * Real.log |x| ≤ f x :=
      fun x hx ↦ mul_le_mul_of_nonpos_right (hp_le x hx)
        (Real.log_nonpos (abs_nonneg x) (abs_le.mpr hx))
    have hint_rhs :
        IntervalIntegrable (fun x ↦ C * Real.exp (-25 / 2) * Real.log |x|) volume (-1) 1 := by
      simpa only [Real.log_abs] using intervalIntegral.intervalIntegrable_log'.const_mul _
    have hle := intervalIntegral.integral_mono_on (by norm_num) hint_rhs (hf (-1) 1) hpt
    have hcalc : ∫ x in (-1 : ℝ)..1, C * Real.exp (-25 / 2) * Real.log |x| =
        -(2 * C * Real.exp (-25 / 2)) := by
      rw [intervalIntegral.integral_const_mul]
      simp only [Real.log_abs, integral_log, Real.log_one, Real.log_neg_eq_log]
      ring
    exact hcalc.symm.le.trans hle
  have hlow_I4 : (1 / 10 : ℝ) * C * Real.exp (-9 / 2) ≤ ∫ x in (6 / 5 : ℝ)..(9 / 5), f x := by
    have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
      rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hpt : ∀ x ∈ Set.Icc (6 / 5 : ℝ) (9 / 5),
        (1 / 6 : ℝ) * C * Real.exp (-9 / 2) ≤ f x := by
      intro x hx
      have hlog : (1 / 6 : ℝ) ≤ Real.log |x| := by
        rw [abs_of_pos (by linarith [hx.1])]
        exact hlog65.trans (Real.log_le_log (by norm_num) hx.1)
      have hp : C * Real.exp (-9 / 2) ≤ gaussianPDFReal (3 / 2) (1 / 100) x / Z := by
        rw [hp_eval]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have hsq : (x - 3 / 2) ^ 2 ≤ 9 / 100 := by
          have h1 : -(3 / 10 : ℝ) ≤ x - 3 / 2 := by linarith [hx.1]
          have h2 : x - 3 / 2 ≤ 3 / 10 := by linarith [hx.2]
          nlinarith
        norm_num at hsq ⊢
        linarith
      calc
        (1 / 6 : ℝ) * C * Real.exp (-9 / 2) = (C * Real.exp (-9 / 2)) * (1 / 6) := by ring
        _ ≤ f x := mul_le_mul hp hlog (by norm_num)
            (div_nonneg (gaussianPDFReal_nonneg _ _ x) hZ.le)
    have hle := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hf (6 / 5) (9 / 5)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hexp8 : 256 < Real.exp 8 := by
    have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hcmp : 2 * C * Real.exp (-25 / 2) < (1 / 10 : ℝ) * C * Real.exp (-9 / 2) := by
    have hdecomp : Real.exp (-25 / 2) = Real.exp (-8) * Real.exp (-9 / 2) := by
      rw [← Real.exp_add]; norm_num
    have hexp_neg8 : Real.exp (-8) < 1 / 256 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)).mpr (by linarith)
    rw [hdecomp]
    have hmul : 2 * Real.exp (-8) < 1 / 10 := by linarith
    have hexp92 : 0 < C * Real.exp (-9 / 2) := mul_pos hC (Real.exp_pos _)
    nlinarith
  rw [hsplit]
  linarith

/-- **Counterexample 3a** (`MASTA.tex:722-724`): a non-centered truncated Gaussian on `(-2, 2)`
(here `N(3/2, 1/100)` conditioned on `(-2, 2)`) violates Proposition 3 and diverges a.s. -/
theorem exists_truncatedNormal_noncentered_not_tendsto :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Fin 1 → Ω → ℝ),
      Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)) ∧
      (∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P) ∧
      (∀ l, HasLaw (η 0 l) (truncatedNormalMeasure (3 / 2) (1 / 100) (Set.Ioo (-2) 2)) P) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ ‖multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω - 0‖) atTop atTop ∧
        ¬ Tendsto (fun k ↦ multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure (truncatedNormalMeasure (3 / 2) (1 / 100) (Set.Ioo (-2) 2)) :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt (by norm_num)
      (l := ((-2 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.mpr (by norm_num)) (by rw [EReal.preimage_coe_Ioo])
  have hne : truncatedNormalMeasure (3 / 2) (1 / 100) (Set.Ioo (-2) 2) {0} = 0 := by
    rw [truncatedNormalMeasure_def]
    exact (cond_absolutelyContinuous.trans (gaussianReal_absolutelyContinuous _ (by norm_num)))
      Real.volume_singleton
  exact exists_infinitePi_not_tendsto hne (integrable_log_abs_truncatedNormal_Ioo (3 / 2) (1 / 100))
    integral_log_abs_truncatedNormalMeasure_noncentered_pos

/-- Positive log-moment for the large-variance centered Gaussian `N(0, 100)`. -/
theorem integral_log_abs_gaussianReal_large_var_pos :
    0 < ∫ x, Real.log |x| ∂gaussianReal 0 100 := by
  have hv : (100 : ℝ≥0) ≠ 0 := by norm_num
  let p : ℝ → ℝ := gaussianPDFReal 0 100
  have hint : Integrable (fun x ↦ p x * Real.log |x|) volume := by
    have h := integrable_log_abs_gaussianReal_zero 100
    rwa [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at h
  rw [integral_gaussianReal_zero_eq_two_mul_Ioi hv]
  let C : ℝ := (√(2 * Real.pi * ((100 : ℝ≥0) : ℝ)))⁻¹
  have hC : 0 < C := by positivity
  have h_left : -C ≤ ∫ x in Set.Ioc (0 : ℝ) 1, p x * Real.log |x| := by
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1, C * Real.log |x| ≤ p x * Real.log |x| := by
      intro x hx
      rw [Real.log_abs]
      exact mul_le_mul_of_nonpos_right (by simpa only [C] using gaussianPDFReal_le_const 0 100 x)
        (Real.log_nonpos hx.1.le hx.2)
    have hint1 : IntegrableOn (fun x ↦ C * Real.log |x|) (Set.Ioc 0 1) :=
      ((integrableOn_log_abs_Ioo 0 1).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul C
    have hle := setIntegral_mono_on hint1 hint.integrableOn measurableSet_Ioc hpt
    have hcalc : ∫ x in Set.Ioc (0 : ℝ) 1, C * Real.log |x| = -C := by
      rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
      simp only [Real.log_abs, integral_log_from_zero, Real.log_one, mul_zero, zero_sub,
        mul_neg, mul_one]
    exact hcalc.symm.le.trans hle
  have h_right : 3 * C ≤ ∫ x in Set.Ioi (1 : ℝ), p x * Real.log |x| := by
    have hsub_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun x ↦ p x * Real.log |x| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (gaussianPDFReal_nonneg 0 100 x)
        (Real.log_nonneg (le_abs.mpr (Or.inl (le_of_lt hx))))
    have hmono_set : ∫ x in Set.Icc (4 : ℝ) 10, p x * Real.log |x| ≤
        ∫ x in Set.Ioi (1 : ℝ), p x * Real.log |x| :=
      setIntegral_mono_set hint.integrableOn hsub_nn
        (Filter.Eventually.of_forall fun x (hx : x ∈ Set.Icc (4 : ℝ) 10) ↦
          show x ∈ Set.Ioi (1 : ℝ) from lt_of_lt_of_le (by norm_num) hx.1)
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      have hlt2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      conv_lhs => rw [one_div]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mpr hlt2
    have hpt : ∀ x ∈ Set.Icc (4 : ℝ) 10, (1 / 2 : ℝ) * C ≤ p x * Real.log |x| := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlog : 1 ≤ Real.log |x| := by
        rw [abs_of_pos hx_pos, ← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hx.1])
      have hp : (1 / 2 : ℝ) * C ≤ p x := by
        have hp_eval : p x = C * Real.exp (-x ^ 2 / 200) := by
          simp only [p, gaussianPDFReal_def, C]
          norm_num [sub_zero]
        rw [hp_eval, mul_comm (1 / 2 : ℝ) C]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        refine hexp_half.le.trans (Real.exp_le_exp.mpr ?_)
        have hxsq : x ^ 2 ≤ 100 := by nlinarith [hx.1, hx.2]
        linarith
      calc
        (1 / 2 : ℝ) * C = ((1 / 2 : ℝ) * C) * 1 := (mul_one _).symm
        _ ≤ p x * Real.log |x| := mul_le_mul hp hlog zero_le_one (gaussianPDFReal_nonneg 0 100 x)
    have hIcc_low : 3 * C ≤ ∫ x in Set.Icc (4 : ℝ) 10, p x * Real.log |x| := by
      have hintC : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * C) (Set.Icc (4 : ℝ) 10) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hle := setIntegral_mono_on hintC hint.integrableOn measurableSet_Icc hpt
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc] at hle
      simp only [Real.log_abs] at hle ⊢
      norm_num at hle
      linarith
    exact hIcc_low.trans hmono_set
  linarith

/-- **Counterexample 3b** (`MASTA.tex:722-724`): an untruncated centered Gaussian with large
variance (`N(0, 100)`, exceeding `2 * exp γ ≈ 3.562`) violates Proposition 3 and diverges a.s. -/
theorem exists_gaussianReal_large_var_not_tendsto :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (η : ℕ → Fin 1 → Ω → ℝ),
      Pairwise ((· ⟂ᵢ[P] ·) on (fun k ω l ↦ η k l ω)) ∧
      (∀ k, IdentDistrib (fun ω l ↦ η k l ω) (fun ω l ↦ η 0 l ω) P P) ∧
      (∀ l, HasLaw (η 0 l) (gaussianReal 0 100) P) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ ‖multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω - 0‖) atTop atTop ∧
        ¬ Tendsto (fun k ↦ multiStochasticRateSeq 1 η (0 : ℝ) 1 k ω) atTop (𝓝 0)) :=
  exists_infinitePi_not_tendsto
    ((gaussianReal_absolutelyContinuous 0 (by norm_num)) Real.volume_singleton)
    (integrable_log_abs_gaussianReal_zero 100)
    integral_log_abs_gaussianReal_large_var_pos

end PropositionsAndExamples

end Papers.arxiv_2103_03497
