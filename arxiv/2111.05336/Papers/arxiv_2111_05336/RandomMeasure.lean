module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.Independence
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Random Measures and Fixed-Atom Additive Models

Foundational random-measure action, Laplace-functional moment recovery, and additive random
measures with countable fixed atoms (`csch.tex`, Section 2,
``, lines 152–160), formalized in Lean with standard axioms on genuine
`MeasureTheory.Measure` and `ProbabilityTheory` carriers.

## Main declarations

- **Random-measure evaluation and Laplace-transform moment recovery**:
  `MeasureTheory.Measure.randomMeasureLIntegral`, `MeasureTheory.Measure.randomMeasureIntegral`,
  `MeasureTheory.Measure.laplaceFunctional_const_mul`,
  `MeasureTheory.Measure.integral_exp_neg_mul_randomMeasureIntegral`,
  `MeasureTheory.Measure.lintegral_pow_randomMeasureLIntegral_eq_iSup_exp`,
  `MeasureTheory.Measure.tendsto_setIntegral_Ioi_pow_mul_exp_neg`,
  `MeasureTheory.Measure.tendsto_neg_one_pow_mul_iteratedDeriv_laplace`.
- **Additive random measures with countable fixed atoms and independent weights**:
  `MeasureTheory.Measure.fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.fixedAtomSetRandomMeasure`,
  `ProbabilityTheory.iIndepFun.laplaceFunctional_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.laplaceFunctional_fixedAtomRandomMeasure_sum_indicator`,
  `ProbabilityTheory.iIndepFun.iIndepFun_eval_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.lintegral_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.integral_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_exp_neg_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integrable_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.memLp_two_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.variance_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_sq_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.covariance_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.covariance_tsum_fixedAtomRandomMeasure_eq_zero_iff`,
  `ProbabilityTheory.exists_covariance_fixedAtomRandomMeasure_eq_zero_not_disjoint`.


## Source correspondence

Anchored to `csch.tex` (Section 2, ``,
lines 152–162):

- Lines 153–155 (random measure action, Laplace functional, and Laplace transform `F(α) = L(α f)`):
  `MeasureTheory.Measure.randomMeasureLIntegral`, `MeasureTheory.Measure.randomMeasureIntegral`,
  `MeasureTheory.Measure.laplaceFunctional_const_mul`,
  `MeasureTheory.Measure.integral_exp_neg_mul_randomMeasureIntegral`, and
  `MeasureTheory.Measure.map_eq_iff_laplaceFunctional_eq` (from `TauCeti`).
- `\eqref{eq:moments}` (line 155, moment recovery via `q ↓ 0` and iterated derivatives):
  `MeasureTheory.Measure.lintegral_pow_randomMeasureLIntegral_eq_iSup_exp`,
  `MeasureTheory.Measure.tendsto_setIntegral_Ioi_pow_mul_exp_neg`,
  `MeasureTheory.Measure.tendsto_neg_one_pow_mul_iteratedDeriv_laplace`.
- `\eqref{eq:fixed}` (line 157, additive random measure with countable fixed atoms and independent
  weights): `MeasureTheory.Measure.fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.fixedAtomSetRandomMeasure`,
  `ProbabilityTheory.iIndepFun.laplaceFunctional_fixedAtomRandomMeasure_sum_indicator`,
  `ProbabilityTheory.iIndepFun.iIndepFun_eval_fixedAtomRandomMeasure`.
- `\eqref{eq:fixedlaplace}` (line 157, Laplace functional factorization):
  `ProbabilityTheory.iIndepFun.laplaceFunctional_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_exp_neg_tsum_fixedAtomRandomMeasure`.
- `\eqref{eq:Nf}` and lines 159–160 (action, mean, variance, second moment, covariance, and
  zero-covariance criterion): `MeasureTheory.Measure.lintegral_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.integral_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integrable_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.memLp_two_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.variance_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.integral_sq_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.covariance_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.iIndepFun.covariance_tsum_fixedAtomRandomMeasure_eq_zero_iff`,
  `ProbabilityTheory.exists_covariance_fixedAtomRandomMeasure_eq_zero_not_disjoint`.


## Source discrepancies

- **Line 160 (zero-covariance criterion)**: the source states that assuming at least one weight
  `W_x` is non-degenerate (`∃ x, 0 < Var(W_x)`), `Cov(Nf, Ng) = 0` holds if and only if `f` and
  `g` are disjoint (`∀ x, f(x) = 0 ∨ g(x) = 0` on `D`). Under the existential assumption alone, a
  zero-variance atom `x₀` can lie in the common support of `f` and `g` while contributing zero to
  the covariance
  (`ProbabilityTheory.exists_covariance_fixedAtomRandomMeasure_eq_zero_not_disjoint`).
  The equivalence holds when every atom weight is non-degenerate (`∀ i, 0 < Var[W i; P]`,
  `ProbabilityTheory.iIndepFun.covariance_tsum_fixedAtomRandomMeasure_eq_zero_iff`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2111_05336

namespace MeasureTheory.Measure

open _root_.MeasureTheory.Measure

/-! ### 1. Random-measure action, Laplace transform bridge, and moments -/

section RandomMeasureAction

variable {Ω E : Type*} [MeasurableSpace E]

/-- Extended-real integral action `ω ↦ ∫⁻ x, f x ∂N ω` of a random measure `N` on `f : E → ℝ≥0∞`. -/
def randomMeasureLIntegral (N : Ω → Measure E) (f : E → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, f x ∂N ω

/-- Defining identity for `MeasureTheory.Measure.randomMeasureLIntegral`. -/
theorem randomMeasureLIntegral_def (N : Ω → Measure E) (f : E → ℝ≥0∞) (ω : Ω) :
    randomMeasureLIntegral N f ω = ∫⁻ x, f x ∂N ω := rfl

/-- Evaluation formula for `MeasureTheory.Measure.randomMeasureLIntegral`. -/
@[simp, grind =]
theorem randomMeasureLIntegral_apply (N : Ω → Measure E) (f : E → ℝ≥0∞) (ω : Ω) :
    randomMeasureLIntegral N f ω = ∫⁻ x, f x ∂N ω := rfl

/-- Measurability of `randomMeasureLIntegral N f` when `N` and `f` are measurable. -/
@[fun_prop]
theorem measurable_randomMeasureLIntegral [MeasurableSpace Ω] {N : Ω → Measure E}
    (hN : Measurable N) {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (randomMeasureLIntegral N f) :=
  (measurable_lintegral hf).comp hN

/-- Real Bochner integral action `ω ↦ ∫ x, f x ∂N ω` of a random measure `N` on `f : E → ℝ`. -/
def randomMeasureIntegral (N : Ω → Measure E) (f : E → ℝ) (ω : Ω) : ℝ :=
  ∫ x, f x ∂N ω

/-- Defining identity for `MeasureTheory.Measure.randomMeasureIntegral`. -/
theorem randomMeasureIntegral_def (N : Ω → Measure E) (f : E → ℝ) (ω : Ω) :
    randomMeasureIntegral N f ω = ∫ x, f x ∂N ω := rfl

/-- Evaluation formula for `MeasureTheory.Measure.randomMeasureIntegral`. -/
@[simp, grind =]
theorem randomMeasureIntegral_apply (N : Ω → Measure E) (f : E → ℝ) (ω : Ω) :
    randomMeasureIntegral N f ω = ∫ x, f x ∂N ω := rfl

/-- For a nonnegative measurable function `f`, `randomMeasureIntegral N f ω` equals the real part
of `randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω`. -/
theorem randomMeasureIntegral_eq_toReal_randomMeasureLIntegral {N : Ω → Measure E}
    {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    randomMeasureIntegral N f ω =
      (randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable

/-- Measurability of `randomMeasureIntegral N f` when `N` is measurable and `f` is measurable and
nonnegative. -/
@[fun_prop]
theorem measurable_randomMeasureIntegral_of_nonneg [MeasurableSpace Ω] {N : Ω → Measure E}
    (hN : Measurable N) {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    Measurable (randomMeasureIntegral N f) := by
  have heq : randomMeasureIntegral N f =
      fun ω ↦ (randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω).toReal :=
    funext (randomMeasureIntegral_eq_toReal_randomMeasureLIntegral hf hf0)
  rw [heq]
  exact (measurable_randomMeasureLIntegral hN hf.ennreal_ofReal).ennreal_toReal

/-- Measurability of `randomMeasureIntegral N f` for an arbitrary measurable `f : E → ℝ` when
`f` is integrable against every realization `N ω`. -/
theorem measurable_randomMeasureIntegral_of_integrable [MeasurableSpace Ω] {N : Ω → Measure E}
    (hN : Measurable N) {f : E → ℝ} (hf : Measurable f)
    (hint : ∀ ω, Integrable f (N ω)) :
    Measurable (randomMeasureIntegral N f) := by
  let fP : E → ℝ := fun x ↦ max (f x) 0
  let fN : E → ℝ := fun x ↦ max (-f x) 0
  have hfP_m : Measurable fP := hf.max measurable_const
  have hfN_m : Measurable fN := hf.neg.max measurable_const
  have heq : randomMeasureIntegral N f =
      fun ω ↦ randomMeasureIntegral N fP ω - randomMeasureIntegral N fN ω := by
    funext ω
    have hωP : Integrable fP (N ω) := (hint ω).pos_part
    have hωN : Integrable fN (N ω) := (hint ω).neg_part
    rw [randomMeasureIntegral_apply, randomMeasureIntegral_apply, randomMeasureIntegral_apply,
      ← integral_sub hωP hωN]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  rw [heq]
  exact (measurable_randomMeasureIntegral_of_nonneg hN hfP_m fun _ ↦ le_max_right _ _).sub
    (measurable_randomMeasureIntegral_of_nonneg hN hfN_m fun _ ↦ le_max_right _ _)

/-- Rescaling the test function `f` by `α : ℝ≥0` inside `P.laplaceFunctional N` recovers the
extended-real Laplace transform of `Nf`. -/
theorem laplaceFunctional_const_mul [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure E)
    (α : ℝ≥0) {f : E → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N (fun x ↦ (α : ℝ≥0∞) * f x) =
      ∫⁻ ω, (ENNReal.expNeg ((α : ℝ≥0∞) * randomMeasureLIntegral N f ω) : ℝ≥0∞) ∂P := by
  simp only [laplaceFunctional_def, randomMeasureLIntegral_apply]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_const_mul _ hf]

/-- Real Bochner Laplace transform identity `F(α) = E[exp (-α · Nf)] = L(α f).toReal` when `f ≥ 0`
is measurable and `N ω`-integrable for `P`-almost every `ω`. -/
theorem integral_exp_neg_mul_randomMeasureIntegral [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → Measure E} (hN : Measurable N) {f : E → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hint : ∀ᵐ ω ∂P, Integrable f (N ω)) {α : ℝ} (hα : 0 ≤ α) :
    ∫ ω, Real.exp (-α * randomMeasureIntegral N f ω) ∂P =
      (P.laplaceFunctional N (fun x ↦ ENNReal.ofReal (α * f x))).toReal := by
  have hm_f : Measurable (fun x ↦ ENNReal.ofReal (f x)) := hf.ennreal_ofReal
  have hlint_lt : ∀ᵐ ω ∂P, randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω < ∞ := by
    filter_upwards [hint] with ω hω
    rw [randomMeasureLIntegral_apply]
    have hnorm : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ := by
      funext x
      rw [← ofReal_norm, Real.norm_of_nonneg (hf0 x)]
    rw [hnorm]
    exact hω.2
  have hae : (fun ω ↦ ENNReal.ofReal (Real.exp (-α * randomMeasureIntegral N f ω))) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (α * f x) ∂N ω) : ℝ≥0∞) := by
    filter_upwards [hlint_lt] with ω hω
    have hmul_eq : (∫⁻ x, ENNReal.ofReal (α * f x) ∂N ω) =
        ENNReal.ofReal α * randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω := by
      simp_rw [ENNReal.ofReal_mul hα]
      rw [randomMeasureLIntegral_apply, lintegral_const_mul _ hm_f]
    have hnf : randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω ≠ ∞ := hω.ne
    set aNN : ℝ≥0 := α.toNNReal
    set bNN : ℝ≥0 := (randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω).toNNReal
    have ha : ENNReal.ofReal α = (aNN : ℝ≥0∞) := rfl
    have hb : randomMeasureLIntegral N (fun x ↦ ENNReal.ofReal (f x)) ω = (bNN : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hnf).symm
    have hcoe : (bNN : ℝ) = randomMeasureIntegral N f ω := by
      rw [randomMeasureIntegral_eq_toReal_randomMeasureLIntegral hf hf0]
      rfl
    have ha_real : (aNN : ℝ) = α := Real.coe_toNNReal α hα
    rw [hmul_eq, ha, hb, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
    have hnn : (Real.exp (-α * randomMeasureIntegral N f ω)).toNNReal =
        Real.toNNReal (Real.exp (-((aNN * bNN : ℝ≥0) : ℝ))) := by
      rw [NNReal.coe_mul, ha_real, hcoe, neg_mul]
    change ENNReal.ofReal (Real.exp (-α * randomMeasureIntegral N f ω)) =
      ((Real.toNNReal (Real.exp (-((aNN * bNN : ℝ≥0) : ℝ))) : ℝ≥0) : ℝ≥0∞)
    rw [← hnn, ENNReal.ofReal]
  have heq_lint :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-α * randomMeasureIntegral N f ω)) ∂P).toReal =
        (P.laplaceFunctional N fun x ↦ ENNReal.ofReal (α * f x)).toReal := by
    rw [lintegral_congr_ae hae, laplaceFunctional_def]
  rw [← heq_lint]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    ((Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_randomMeasureIntegral_of_nonneg hN hf hf0))).aestronglyMeasurable)

/-- Monotone-convergence identity for extended-real moments of `randomMeasureLIntegral N f` when
`randomMeasureLIntegral N f` is almost surely finite:
`∫⁻ ω, (Nf ω)^n ∂P = ⨆ k : ℕ, ∫⁻ ω, (Nf ω)^n * exp (-(k + 1)⁻¹ · Nf ω) ∂P`. -/
theorem lintegral_pow_randomMeasureLIntegral_eq_iSup_exp [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → Measure E} (hN : Measurable N) {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ᵐ ω ∂P, randomMeasureLIntegral N f ω < ∞) (n : ℕ) :
    ∫⁻ ω, randomMeasureLIntegral N f ω ^ n ∂P =
      ⨆ k : ℕ, ∫⁻ ω, randomMeasureLIntegral N f ω ^ n *
        (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * randomMeasureLIntegral N f ω) : ℝ≥0∞) ∂P := by
  have hmono : Monotone fun k : ℕ ↦ fun ω ↦
      randomMeasureLIntegral N f ω ^ n *
        (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * randomMeasureLIntegral N f ω) : ℝ≥0∞) := by
    intro a b hab ω
    refine mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg ?_)) bot_le
    gcongr
  have hmeas (k : ℕ) : Measurable fun ω ↦
      randomMeasureLIntegral N f ω ^ n *
        (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * randomMeasureLIntegral N f ω) : ℝ≥0∞) := by
    refine ((measurable_randomMeasureLIntegral hN hf).pow_const n).mul ?_
    exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (measurable_randomMeasureLIntegral hN hf)))
  have hsup : (fun ω ↦ randomMeasureLIntegral N f ω ^ n) =ᵐ[P]
      fun ω ↦ ⨆ k : ℕ, randomMeasureLIntegral N f ω ^ n *
        (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * randomMeasureLIntegral N f ω) : ℝ≥0∞) := by
    filter_upwards [hfin] with ω hω
    set xNN : ℝ≥0 := (randomMeasureLIntegral N f ω).toNNReal
    have hx : randomMeasureLIntegral N f ω = (xNN : ℝ≥0∞) := (ENNReal.coe_toNNReal hω.ne).symm
    rw [hx]
    have hlim : Tendsto (fun k : ℕ ↦ (xNN : ℝ≥0∞) ^ n *
        (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (xNN : ℝ≥0∞)) : ℝ≥0∞))
        atTop (𝓝 ((xNN : ℝ≥0∞) ^ n)) := by
      have harg : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (xNN : ℝ≥0∞)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
          ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa using ENNReal.Tendsto.mul_const hinv (Or.inr ENNReal.coe_ne_top)
      have hexp : Tendsto (fun k : ℕ ↦
          (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (xNN : ℝ≥0∞)) : ℝ≥0∞)) atTop (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ≥0∞ ↦ (ENNReal.expNeg t : ℝ≥0∞)) 0 :=
          (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt
        have hcomp : Tendsto (fun k : ℕ ↦
            (fun t : ℝ≥0∞ ↦ (ENNReal.expNeg t : ℝ≥0∞))
              (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (xNN : ℝ≥0∞))) atTop
            (𝓝 (ENNReal.expNeg 0 : ℝ≥0∞)) :=
          hc.tendsto.comp harg
        simpa using hcomp
      have hmul : Tendsto (fun k : ℕ ↦ (xNN : ℝ≥0∞) ^ n *
            (ENNReal.expNeg (((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (xNN : ℝ≥0∞)) :
              ℝ≥0∞))
          atTop (𝓝 ((xNN : ℝ≥0∞) ^ n * 1)) := by
        refine ENNReal.Tendsto.const_mul hexp ?_
        exact Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      simpa only [mul_one] using hmul
    refine (iSup_eq_of_tendsto (fun a b hab ↦ ?_) hlim).symm
    simpa only [hx] using hmono hab ω
  rw [lintegral_congr_ae hsup, lintegral_iSup hmeas hmono]

/-- Moment recovery from the Laplace transform of `η = P.map (randomMeasureIntegral N f)` as
`q ↓ 0`,
matching `\eqref{eq:moments}` right-hand identity for `n ≥ 1`. -/
theorem tendsto_setIntegral_Ioi_pow_mul_exp_neg [MeasurableSpace Ω] (P : Measure Ω)
    {N : Ω → Measure E} {f : E → ℝ} (hf : AEMeasurable (randomMeasureIntegral N f) P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ randomMeasureIntegral N f ω)
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun ω ↦ randomMeasureIntegral N f ω ^ n) P) :
    Tendsto
      (fun q : ℝ ↦
        ∫ x in Ioi 0, x ^ n * Real.exp (-q * x) ∂(P.map (randomMeasureIntegral N f)))
      (𝓝[>] 0) (𝓝 (∫ ω, randomMeasureIntegral N f ω ^ n ∂P)) := by
  let η : Measure ℝ := P.map (randomMeasureIntegral N f)
  have hη0 : ∀ᵐ x ∂η, 0 ≤ x := (ae_map_iff hf measurableSet_Ici).mpr h0
  have hint_η : Integrable (fun x : ℝ ↦ x ^ n) η :=
    (integrable_map_measure (continuous_pow n).aestronglyMeasurable hf).mpr hint
  have hlim_zero :
      Tendsto (fun q : ℝ ↦ ∫ x in Ioi 0, x ^ n * Real.exp (-q * x) ∂η)
        (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, x ^ n ∂η)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x ^ n‖)
      (Eventually.of_forall fun q ↦ ((continuous_pow n).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ?_ hint_η.norm.integrableOn ?_
    · filter_upwards [eventually_mem_nhdsWithin] with q (hq : 0 < q)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have harg : Tendsto (fun q : ℝ ↦ -q * x) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun q : ℝ ↦ (-q) * x) (𝓝[>] (0 : ℝ)) (𝓝 ((-0) * x)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).neg.mul_const x
        simpa using h1
      simpa using tendsto_const_nhds.mul harg.rexp
  have heq_int : ∫ x in Ioi 0, x ^ n ∂η = ∫ ω, randomMeasureIntegral N f ω ^ n ∂P := by
    have hsplit : (fun x : ℝ ↦ x ^ n) =ᵐ[η] (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ n) := by
      filter_upwards [hη0] with x hx
      by_cases hx0 : 0 < x
      · simp [hx0]
      · have hxz : x = 0 := le_antisymm (not_lt.mp hx0) hx
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
        simp [hxz]
    rw [← integral_indicator measurableSet_Ioi, ← integral_congr_ae hsplit,
      integral_map hf (continuous_pow n).aestronglyMeasurable]
  simpa only [heq_int] using hlim_zero

/-- Iterated-derivative moment recovery from the real Laplace transform `q ↦ E[exp (-q · Nf)]` as
`q ↓ 0`, matching `\eqref{eq:moments}` left-hand identity. -/
theorem tendsto_neg_one_pow_mul_iteratedDeriv_laplace [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → Measure E} {f : E → ℝ}
    (hf : AEMeasurable (randomMeasureIntegral N f) P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ randomMeasureIntegral N f ω)
    (n : ℕ) (hint : Integrable (fun ω ↦ randomMeasureIntegral N f ω ^ n) P) :
    Tendsto
      (fun q : ℝ ↦ (-1 : ℝ) ^ n *
        iteratedDeriv n (fun r ↦ ∫ ω, Real.exp (-r * randomMeasureIntegral N f ω) ∂P) q)
      (𝓝[>] 0) (𝓝 (∫ ω, randomMeasureIntegral N f ω ^ n ∂P)) := by
  let X : Ω → ℝ := fun ω ↦ -randomMeasureIntegral N f ω
  have hX_meas : AEMeasurable X P := hf.neg
  have hint_pos : ∀ r : ℝ, 0 < r → r ∈ interior (integrableExpSet X P) := by
    intro r hr
    have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet X P := by
      intro s (hs : 0 < s)
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable
          hX_meas) ?_
      filter_upwards [h0] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr hω)
    exact interior_mono hsub (by simpa [interior_Ioi] using hr)
  have hderiv_eq : ∀ q ∈ Ioi (0 : ℝ),
      (-1 : ℝ) ^ n *
          iteratedDeriv n (fun r ↦ ∫ ω, Real.exp (-r * randomMeasureIntegral N f ω) ∂P) q =
        ∫ ω, randomMeasureIntegral N f ω ^ n *
          Real.exp (-q * randomMeasureIntegral N f ω) ∂P := by
    intro q hq
    have hfun : (fun r ↦ ∫ ω, Real.exp (-r * randomMeasureIntegral N f ω) ∂P) = mgf X P := by
      funext r
      simp only [mgf, X, mul_neg, neg_mul]
    rw [hfun, iteratedDeriv_mgf (hint_pos q hq) n, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hneg : X ω ^ n = (-1 : ℝ) ^ n * (∫ x, f x ∂N ω) ^ n := by
      dsimp [X, randomMeasureIntegral]
      rw [neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (∫ x, f x ∂N ω) ^ n) =
        (∫ x, f x ∂N ω) ^ n := by
      rw [← mul_assoc, ← mul_pow]
      simp
    change (-1 : ℝ) ^ n * (X ω ^ n * Real.exp (q * X ω)) =
      randomMeasureIntegral N f ω ^ n * Real.exp (-q * randomMeasureIntegral N f ω)
    rw [hneg]
    dsimp [X, randomMeasureIntegral]
    rw [← mul_assoc, hpow, mul_neg, neg_mul]
  have hlim : Tendsto
      (fun q : ℝ ↦ ∫ ω, randomMeasureIntegral N f ω ^ n *
        Real.exp (-q * randomMeasureIntegral N f ω) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, randomMeasureIntegral N f ω ^ n ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ ‖randomMeasureIntegral N f ω ^ n‖)
      (Eventually.of_forall fun q ↦
        ((continuous_pow n).aestronglyMeasurable.comp_aemeasurable hf).mul
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable hf))
      ?_ hint.norm ?_
    · filter_upwards [eventually_mem_nhdsWithin] with q (hq : 0 < q)
      filter_upwards [h0] with ω hω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards with ω
      have harg : Tendsto (fun q : ℝ ↦ -q * randomMeasureIntegral N f ω) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun q : ℝ ↦ (-q) * randomMeasureIntegral N f ω) (𝓝[>] (0 : ℝ))
            (𝓝 ((-0) * randomMeasureIntegral N f ω)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).neg.mul_const
            (randomMeasureIntegral N f ω)
        simpa using h1
      simpa using tendsto_const_nhds.mul harg.rexp
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun q hq ↦ (hderiv_eq q hq).symm)

end RandomMeasureAction

/-! ### 2. Additive random measures with countable fixed atoms and independent weights -/

section FixedAtomRandomMeasure

variable {Ω E ι : Type*} [MeasurableSpace E]

/-- Additive random measure with countable fixed atoms `d : ι → E` and random weights
`W : ι → Ω → ℝ`: `N(ω) = ∑_{i : ι} ENNReal.ofReal (W i ω) • δ_{d i}`. -/
def fixedAtomRandomMeasure (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω) : Measure E :=
  Measure.sum fun i : ι ↦ ENNReal.ofReal (W i ω) • Measure.dirac (d i)

/-- Defining identity for `MeasureTheory.Measure.fixedAtomRandomMeasure`. -/
theorem fixedAtomRandomMeasure_def (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω) :
    fixedAtomRandomMeasure d W ω =
      Measure.sum fun i : ι ↦ ENNReal.ofReal (W i ω) • Measure.dirac (d i) := rfl

/-- Evaluation formula for `fixedAtomRandomMeasure` on a measurable set (`\eqref{eq:fixed}`). -/
@[simp, grind =]
theorem fixedAtomRandomMeasure_apply (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω)
    {A : Set E} (hA : MeasurableSet A) :
    fixedAtomRandomMeasure d W ω A =
      ∑' i : ι, ENNReal.ofReal (W i ω) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (d i) := by
  simp only [fixedAtomRandomMeasure_def, Measure.sum_apply _ hA, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  rfl

/-- Specialization of `fixedAtomRandomMeasure` to a countable atom subset `D : Set E`. -/
def fixedAtomSetRandomMeasure (D : Set E) (W : D → Ω → ℝ) (ω : Ω) : Measure E :=
  fixedAtomRandomMeasure Subtype.val W ω

/-- Defining identity for `MeasureTheory.Measure.fixedAtomSetRandomMeasure`. -/
theorem fixedAtomSetRandomMeasure_def (D : Set E) (W : D → Ω → ℝ) (ω : Ω) :
    fixedAtomSetRandomMeasure D W ω = fixedAtomRandomMeasure Subtype.val W ω := rfl

/-- Evaluation formula for `fixedAtomSetRandomMeasure` on a measurable set. -/
@[simp, grind =]
theorem fixedAtomSetRandomMeasure_apply (D : Set E) (W : D → Ω → ℝ) (ω : Ω)
    {A : Set E} (hA : MeasurableSet A) :
    fixedAtomSetRandomMeasure D W ω A =
      ∑' x : D, ENNReal.ofReal (W x ω) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x.1 :=
  fixedAtomRandomMeasure_apply Subtype.val W ω hA

/-- Measurability of `fixedAtomRandomMeasure d W` in the Giry sigma-algebra when `ι` is countable
and each weight `W i` is measurable. -/
@[fun_prop]
theorem measurable_fixedAtomRandomMeasure [MeasurableSpace Ω] [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (fixedAtomRandomMeasure d W) :=
  TauCeti.MeasureTheory.measurable_sum_smul_dirac fun i ↦ (hW i).ennreal_ofReal

/-- Measurability of `fixedAtomSetRandomMeasure D W` when `D` is countable and each weight `W x` is
measurable. -/
@[fun_prop]
theorem measurable_fixedAtomSetRandomMeasure [MeasurableSpace Ω] {D : Set E}
    (hD : D.Countable) {W : D → Ω → ℝ} (hW : ∀ x, Measurable (W x)) :
    Measurable (fixedAtomSetRandomMeasure D W) := by
  have : Countable D := hD.to_subtype
  exact measurable_fixedAtomRandomMeasure Subtype.val hW

/-- Lebesgue integral of a measurable function `f : E → ℝ≥0∞` against `fixedAtomRandomMeasure`
(`\eqref{eq:Nf}`). -/
theorem lintegral_fixedAtomRandomMeasure (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂fixedAtomRandomMeasure d W ω = ∑' i : ι, ENNReal.ofReal (W i ω) * f (d i) := by
  simp only [fixedAtomRandomMeasure_def, lintegral_sum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac' _ hf]

/-- Real Bochner integral of `f : E → ℝ` against `fixedAtomRandomMeasure d W ω` (`\eqref{eq:Nf}`),
for nonnegative weights and summable terms. -/
theorem integral_fixedAtomRandomMeasure [Countable ι] (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω)
    {f : E → ℝ} (hf : Measurable f) (hW0 : ∀ i, 0 ≤ W i ω)
    (hf0 : ∀ i, 0 ≤ f (d i)) (hs : Summable fun i : ι ↦ W i ω * f (d i)) :
    ∫ x, f x ∂fixedAtomRandomMeasure d W ω = ∑' i : ι, W i ω * f (d i) := by
  have hpart (i : ι) : Integrable f (ENNReal.ofReal (W i ω) • Measure.dirac (d i)) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac' _ hf.eNorm, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top
  have heq : ∫ x, f x ∂fixedAtomRandomMeasure d W ω =
      ∑' i : ι, ∫ x, f x ∂(ENNReal.ofReal (W i ω) • Measure.dirac (d i)) := by
    refine integral_sum_measure (integrable_sum_measure hpart ?_)
    have hnorm : (fun i : ι ↦ ∫ x, ‖f x‖ ∂(ENNReal.ofReal (W i ω) • Measure.dirac (d i))) =
        fun i : ι ↦ W i ω * f (d i) := by
      funext i
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hW0 i),
        integral_dirac' _ _ hf.norm.stronglyMeasurable, smul_eq_mul, Real.norm_of_nonneg (hf0 i)]
    simpa only [hnorm] using hs
  rw [heq]
  refine tsum_congr fun i ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hW0 i),
    integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul]

end FixedAtomRandomMeasure

end MeasureTheory.Measure

open Papers.arxiv_2111_05336.MeasureTheory.Measure

namespace ProbabilityTheory

section FixedAtomLaplaceAndCRM

variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- **Laplace functional factorization (`\eqref{eq:fixedlaplace}`)** for `fixedAtomRandomMeasure`
with countable fixed atoms and independent nonnegative weights, expressed via marginal pushforward
laws `P.map (W i)`. -/
theorem iIndepFun.laplaceFunctional_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional (fixedAtomRandomMeasure d W) f =
      ∏' i : ι, ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * f (d i)) : ℝ≥0∞) ∂(P.map (W i)) := by
  let _ := hind.isProbabilityMeasure
  let N : ι → Ω → Measure E := fun i ω ↦ ENNReal.ofReal (W i ω) • Measure.dirac (d i)
  have hN (i : ι) : Measurable (N i) := by
    have h1 : Measurable fun ω ↦ Measure.sum fun _ : Unit ↦
        ENNReal.ofReal (W i ω) • Measure.dirac (d i) :=
      TauCeti.MeasureTheory.measurable_sum_smul_dirac (ι := Unit) (g := fun _ ↦ d i)
        fun _ ↦ (hW i).ennreal_ofReal
    have h2 : (fun ω ↦ Measure.sum fun _ : Unit ↦
        ENNReal.ofReal (W i ω) • Measure.dirac (d i)) = N i := by
      funext ω
      simp [N]
    rwa [← h2]
  have hindN : iIndepFun N P := by
    refine hind.comp (fun i z ↦ ENNReal.ofReal z • Measure.dirac (d i)) fun i ↦ ?_
    have h1 : Measurable fun z : ℝ ↦ Measure.sum fun _ : Unit ↦
        ENNReal.ofReal z • Measure.dirac (d i) :=
      TauCeti.MeasureTheory.measurable_sum_smul_dirac (ι := Unit) (g := fun _ ↦ d i)
        fun _ ↦ ENNReal.measurable_ofReal
    have h2 : (fun z : ℝ ↦ Measure.sum fun _ : Unit ↦
        ENNReal.ofReal z • Measure.dirac (d i)) =
        fun z ↦ ENNReal.ofReal z • Measure.dirac (d i) := by
      funext z
      simp
    rwa [← h2]
  have hsum : fixedAtomRandomMeasure d W = fun ω ↦ Measure.sum fun i ↦ N i ω := rfl
  rw [hsum, ProbabilityTheory.iIndepFun.laplaceFunctional_sum hindN hN hf]
  refine tprod_congr fun i ↦ ?_
  rw [_root_.MeasureTheory.Measure.laplaceFunctional_def,
    lintegral_map (by fun_prop : Measurable fun z : ℝ ↦
      (ENNReal.expNeg (ENNReal.ofReal z * f (d i)) : ℝ≥0∞)) (hW i)]
  refine lintegral_congr fun ω ↦ ?_
  simp only [N, lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hf]

/-- **Additive-measure Laplace functional factorization on disjoint measurable sets**: for
`fixedAtomRandomMeasure d W` with countable fixed atoms and independent weights, the Laplace
functional of a finite sum `∑ j, (A j).indicator (f j)` on pairwise disjoint measurable sets `A j`
factors as `∏ j, P.laplaceFunctional (fixedAtomRandomMeasure d W) ((A j).indicator (f j))`. -/
theorem iIndepFun.laplaceFunctional_fixedAtomRandomMeasure_sum_indicator
    [IsProbabilityMeasure P] [Countable ι] (d : ι → E) {W : ι → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P) {κ : Type*} [Fintype κ]
    {A : κ → Set E} (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Function.onFun Disjoint A))
    {f : κ → E → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    P.laplaceFunctional (fixedAtomRandomMeasure d W) (fun x ↦ ∑ j : κ, (A j).indicator (f j) x) =
      ∏ j : κ, P.laplaceFunctional (fixedAtomRandomMeasure d W) ((A j).indicator (f j)) := by
  let fsum : E → ℝ≥0∞ := fun x ↦ ∑ j : κ, (A j).indicator (f j) x
  have hfsum : Measurable fsum :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ (hf j).indicator (hA j)
  rw [iIndepFun.laplaceFunctional_fixedAtomRandomMeasure d hW hind hfsum]
  have hm_fac (j : κ) :
      P.laplaceFunctional (fixedAtomRandomMeasure d W) ((A j).indicator (f j)) =
        ∏' i : ι, ∫⁻ z,
          (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
            ∂(P.map (W i)) :=
    iIndepFun.laplaceFunctional_fixedAtomRandomMeasure d hW hind ((hf j).indicator (hA j))
  simp_rw [hm_fac]
  have hterm (j : κ) (i : ι) :
      (∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
          ∂(P.map (W i))) ≤ 1 := by
    calc
      ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
          ∂(P.map (W i)) ≤ ∫⁻ _ : ℝ, 1 ∂(P.map (W i)) :=
        lintegral_mono fun z ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have hprod_comm :
      (∏ j : κ, ∏' i : ι,
          ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
            ∂(P.map (W i))) =
        ∏' i : ι, ∏ j : κ,
          ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
            ∂(P.map (W i)) := by
    let F : κ → ι → ℝ≥0∞ := fun j i ↦
      ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
        ∂(P.map (W i))
    have hlim (j : κ) : Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, F j i) atTop (𝓝 (∏' i, F j i)) :=
      (ENNReal.multipliable_of_le_one (hterm j)).hasProd
    have hle_one (j : κ) : ∏' i, F j i ≤ 1 :=
      le_of_tendsto' (hlim j) fun s ↦ Finset.prod_le_one (fun i _ ↦ hterm j i)
    have hlim_prod := ENNReal.tendsto_finsetProd_of_ne_top Finset.univ (fun j _ ↦ hlim j)
      (fun j _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one j))
    have hlim_rhs : Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, ∏ j : κ, F j i)
        atTop (𝓝 (∏' i : ι, ∏ j : κ, F j i)) :=
      (ENNReal.multipliable_of_le_one fun i ↦
        Finset.prod_le_one fun j _ ↦ hterm j i).hasProd
    have heq_fin (s : Finset ι) :
        (∏ j : κ, ∏ i ∈ s, F j i) = ∏ i ∈ s, ∏ j : κ, F j i :=
      Finset.prod_comm
    exact tendsto_nhds_unique (hlim_prod.congr heq_fin) hlim_rhs
  rw [hprod_comm]
  refine tprod_congr fun i ↦ ?_
  by_cases hmem : ∃ j₀ : κ, d i ∈ A j₀
  · obtain ⟨j₀, hj₀⟩ := hmem
    have huniq : ∀ j : κ, j ≠ j₀ → d i ∉ A j := fun j hj hdj ↦
      Set.disjoint_left.mp (hd hj) hdj hj₀
    have hind_sum : fsum (d i) = (A j₀).indicator (f j₀) (d i) := by
      simp only [fsum]
      refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)
      simp [huniq j hj]
    have hother (j : κ) (hj : j ≠ j₀) :
        ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
            ∂(P.map (W i)) = 1 := by
      simp [huniq j hj]
    rw [hind_sum, Finset.prod_eq_single j₀ (fun j _ hj ↦ hother j hj)
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
  · push Not at hmem
    have hind_sum : fsum (d i) = 0 := by
      simp only [fsum]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hmem j]
    have h_one (j : κ) :
        ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * (A j).indicator (f j) (d i)) : ℝ≥0∞)
            ∂(P.map (W i)) = 1 := by
      simp [hmem j]
    simp [hind_sum, h_one]

/-- **Complete randomness (mutual independence on disjoint measurable sets)**: for
`fixedAtomRandomMeasure d W` with countable fixed atoms and independent weights, the evaluations
`j ↦ (ω ↦ fixedAtomRandomMeasure d W ω (A j))` on any pairwise disjoint family of measurable sets
`A : κ → Set E` are mutually independent. -/
theorem iIndepFun.iIndepFun_eval_fixedAtomRandomMeasure
    [IsProbabilityMeasure P] [Countable ι] (d : ι → E) {W : ι → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P) {κ : Type*}
    {A : κ → Set E} (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun j ω ↦ fixedAtomRandomMeasure d W ω (A j)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have hmeas_j (j : s) : Measurable fun ω ↦ fixedAtomRandomMeasure d W ω (A j.1) :=
    (Measure.measurable_coe (hA j.1)).comp (measurable_fixedAtomRandomMeasure d hW)
  have hmeas_vec : Measurable fun ω (j : s) ↦ fixedAtomRandomMeasure d W ω (A j.1) :=
    measurable_pi_iff.mpr hmeas_j
  change iIndepFun (fun (j : s) ω ↦ fixedAtomRandomMeasure d W ω (A j.1)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_j j).aemeasurable)]
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun c ↦ ?_
  have hexp_pow (z : ℝ≥0∞) (n : ℕ) :
      EReal.exp (-(z : EReal)) ^ n = (ENNReal.expNeg ((n : ℝ≥0∞) * z) : ℝ≥0∞) := by
    have h1 : EReal.exp (-(z : EReal)) = (ENNReal.expNeg z : ℝ≥0∞) :=
      (ENNReal.coe_expNeg z).symm
    rw [h1, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, mul_comm]
  have hf_meas : Measurable fun x : s → ℝ≥0∞ ↦ ∏ j : s, EReal.exp (-(x j : EReal)) ^ c j := by
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    simp_rw [hexp_pow]
    exact measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul (measurable_pi_apply j)))
  have hLHS :
      (∫⁻ x : s → ℝ≥0∞, ∏ j : s, EReal.exp (-(x j : EReal)) ^ c j
          ∂(P.map fun ω (j : s) ↦ fixedAtomRandomMeasure d W ω (A j.1))) =
        P.laplaceFunctional (fixedAtomRandomMeasure d W)
          (fun x ↦ ∑ j : s, (A j.1).indicator (fun _ ↦ (c j : ℝ≥0∞)) x) := by
    rw [lintegral_map hf_meas hmeas_vec,
      P.laplaceFunctional_sum_indicator_natCast (fixedAtomRandomMeasure d W) (fun j ↦ hA j.1) c]
  have hRHS :
      (∫⁻ x : s → ℝ≥0∞, ∏ j : s, EReal.exp (-(x j : EReal)) ^ c j
          ∂(Measure.pi fun j : s ↦ P.map fun ω ↦ fixedAtomRandomMeasure d W ω (A j.1))) =
        ∏ j : s, P.laplaceFunctional (fixedAtomRandomMeasure d W)
          ((A j.1).indicator (fun _ ↦ (c j : ℝ≥0∞))) := by
    have hterm_meas (j : s) :
        Measurable fun z : ℝ≥0∞ ↦ EReal.exp (-(z : EReal)) ^ c j := by
      simp_rw [hexp_pow]
      exact measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ hterm_meas]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [lintegral_map (hterm_meas j) (hmeas_j j),
      P.laplaceFunctional_indicator_const (fixedAtomRandomMeasure d W) (hA j.1) (c j : ℝ≥0∞)]
    refine lintegral_congr fun ω ↦ ?_
    exact hexp_pow (fixedAtomRandomMeasure d W ω (A j.1)) (c j)
  rw [hLHS, hRHS]
  exact iIndepFun.laplaceFunctional_fixedAtomRandomMeasure_sum_indicator d hW hind
    (A := fun j : s ↦ A j.1) (fun j ↦ hA j.1)
    (fun i j hij ↦ @hd i.1 j.1 (fun h ↦ hij (Subtype.ext h))) (fun _ ↦ measurable_const)

/-- Real Bochner form of the Laplace functional factorization (`\eqref{eq:fixedlaplace}`) for
`fixedAtomRandomMeasure`:
`∫ ω, exp (- ∑' i, W i ω * f (d i)) ∂P = ∏' i, ∫ ω, exp (- f (d i) * W i ω) ∂P`. -/
theorem iIndepFun.integral_exp_neg_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω) {f : E → ℝ} (hf : Measurable f)
    (hf0 : ∀ i, 0 ≤ f (d i))
    (hs : ∀ᵐ ω ∂P, Summable fun i : ι ↦ W i ω * f (d i)) :
    ∫ ω, Real.exp (-(∑' i : ι, W i ω * f (d i))) ∂P =
      ∏' i : ι, ∫ ω, Real.exp (-f (d i) * W i ω) ∂P := by
  let _ := hind.isProbabilityMeasure
  let u : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (f x) 0)
  have hu : Measurable u := (hf.max measurable_const).ennreal_ofReal
  have hall : ∀ᵐ ω ∂P, ∀ i, 0 ≤ W i ω := ae_all_iff.mpr hW0
  have hLHS_ae : (fun ω ↦ ENNReal.ofReal (Real.exp (-(∑' i : ι, W i ω * f (d i))))) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (∫⁻ x, u x ∂fixedAtomRandomMeasure d W ω) : ℝ≥0∞) := by
    filter_upwards [hall, hs] with ω hω0 hωs
    rw [lintegral_fixedAtomRandomMeasure d W ω hu]
    have hnonneg : ∀ i, 0 ≤ W i ω * f (d i) := fun i ↦ mul_nonneg (hω0 i) (hf0 i)
    have htsum_eq : (∑' i : ι, ENNReal.ofReal (W i ω) * u (d i)) =
        ENNReal.ofReal (∑' i : ι, W i ω * f (d i)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hωs]
      refine tsum_congr fun i ↦ ?_
      rw [← ENNReal.ofReal_mul (hω0 i)]
      congr 1
      simp [max_eq_left (hf0 i)]
    rw [htsum_eq]
    set SNN : ℝ≥0 := (∑' i : ι, W i ω * f (d i)).toNNReal
    have hS0 : 0 ≤ ∑' i : ι, W i ω * f (d i) := tsum_nonneg hnonneg
    have hS : ENNReal.ofReal (∑' i : ι, W i ω * f (d i)) = (SNN : ℝ≥0∞) := rfl
    rw [hS, ENNReal.expNeg_coe]
    have hcoe : (SNN : ℝ) = ∑' i : ι, W i ω * f (d i) := Real.coe_toNNReal _ hS0
    have hnn : (Real.exp (-(∑' i : ι, W i ω * f (d i)))).toNNReal =
        Real.toNNReal (Real.exp (-(SNN : ℝ))) := by
      rw [hcoe]
    calc
      ENNReal.ofReal (Real.exp (-(∑' i : ι, W i ω * f (d i)))) =
          ((Real.exp (-(∑' i : ι, W i ω * f (d i)))).toNNReal : ℝ≥0∞) := rfl
      _ = ((Real.toNNReal (Real.exp (-(SNN : ℝ))) : ℝ≥0) : ℝ≥0∞) :=
          congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
  have hLHS_meas : Measurable (fun ω ↦ ∑' i : ι, W i ω * f (d i)) :=
    Measurable.tsum fun i ↦ (hW i).mul_const (f (d i))
  have hLHS_toReal :
      (∫ ω, Real.exp (-(∑' i : ι, W i ω * f (d i))) ∂P) =
        (P.laplaceFunctional (fixedAtomRandomMeasure d W) u).toReal := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑' i : ι, W i ω * f (d i)))) ∂P).toReal =
        (P.laplaceFunctional (fixedAtomRandomMeasure d W) u).toReal := by
      rw [lintegral_congr_ae hLHS_ae, _root_.MeasureTheory.Measure.laplaceFunctional_def]
    rw [← h1]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.measurable.comp hLHS_meas.neg).aestronglyMeasurable
  rw [hLHS_toReal, iIndepFun.laplaceFunctional_fixedAtomRandomMeasure d hW hind hu]
  let a : ι → ℝ := fun i ↦ ∫ ω, Real.exp (-f (d i) * W i ω) ∂P
  have ha_01 (i : ι) : a i ∈ Set.Icc (0 : ℝ) 1 := by
    have hae_le : ∀ᵐ ω ∂P, Real.exp (-f (d i) * W i ω) ≤ 1 := by
      filter_upwards [hW0 i] with ω hω0
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 i)) hω0)
    have hint_i : Integrable (fun ω ↦ Real.exp (-f (d i) * W i ω)) P :=
      Integrable.of_mem_Icc 0 1
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (hW i))).aemeasurable)
        (hae_le.mono fun ω hω ↦ ⟨(Real.exp_pos _).le, hω⟩)
    refine ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, ?_⟩
    calc
      a i ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono_ae hint_i (integrable_const 1) hae_le
      _ = 1 := by simp
  have ha_eq (i : ι) :
      ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * u (d i)) : ℝ≥0∞) ∂(P.map (W i)) =
        ENNReal.ofReal (a i) := by
    have hae_i : (fun ω ↦ ENNReal.ofReal (Real.exp (-f (d i) * W i ω))) =ᵐ[P]
        fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (W i ω) * u (d i)) : ℝ≥0∞) := by
      filter_upwards [hW0 i] with ω hω0
      have hmul : ENNReal.ofReal (W i ω) * u (d i) = ENNReal.ofReal (f (d i) * W i ω) := by
        dsimp [u]
        rw [max_eq_left (hf0 i), ← ENNReal.ofReal_mul hω0, mul_comm]
      set tNN : ℝ≥0 := (f (d i) * W i ω).toNNReal
      have ht : ENNReal.ofReal (f (d i) * W i ω) = (tNN : ℝ≥0∞) := rfl
      have hcoe : (tNN : ℝ) = f (d i) * W i ω :=
        Real.coe_toNNReal _ (mul_nonneg (hf0 i) hω0)
      rw [hmul, ht, ENNReal.expNeg_coe]
      have hnn : (Real.exp (-f (d i) * W i ω)).toNNReal =
          Real.toNNReal (Real.exp (-(tNN : ℝ))) := by
        rw [hcoe, neg_mul]
      calc
        ENNReal.ofReal (Real.exp (-f (d i) * W i ω)) =
            ((Real.exp (-f (d i) * W i ω)).toNNReal : ℝ≥0∞) := rfl
        _ = ((Real.toNNReal (Real.exp (-(tNN : ℝ))) : ℝ≥0) : ℝ≥0∞) :=
            congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
    have hmap :
        ∫⁻ z, (ENNReal.expNeg (ENNReal.ofReal z * u (d i)) : ℝ≥0∞) ∂(P.map (W i)) =
          ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (W i ω) * u (d i)) : ℝ≥0∞) ∂P :=
      lintegral_map (by fun_prop) (hW i)
    rw [hmap, ← lintegral_congr_ae hae_i]
    have hint_i : Integrable (fun ω ↦ Real.exp (-f (d i) * W i ω)) P := by
      refine Integrable.of_mem_Icc 0 1
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (hW i))).aemeasurable) ?_
      filter_upwards [hW0 i] with ω hω0
      exact ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 i)) hω0)⟩
    exact (ofReal_integral_eq_lintegral_ofReal hint_i
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  simp_rw [ha_eq]
  have ha_le1 (i : ι) : ENNReal.ofReal (a i) ≤ 1 := ENNReal.ofReal_le_one.mpr (ha_01 i).2
  have hprod_enn : HasProd (fun i ↦ ENNReal.ofReal (a i)) (∏' i, ENNReal.ofReal (a i)) :=
    (ENNReal.multipliable_of_le_one ha_le1).hasProd
  have hprod_ne_top : (∏' i, ENNReal.ofReal (a i)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_tendsto' hprod_enn fun s ↦ ?_)
    exact Finset.prod_le_one fun i _ ↦ ha_le1 i
  have hlim_real :
      Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, a i) atTop
        (𝓝 (∏' i, ENNReal.ofReal (a i)).toReal) := by
    have ht := (ENNReal.tendsto_toReal hprod_ne_top).comp hprod_enn
    refine ht.congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (ha_01 i).1,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (ha_01 i).1)]
  have hhas_prod_real : HasProd a (∏' i, ENNReal.ofReal (a i)).toReal := hlim_real
  exact hhas_prod_real.tprod_eq.symm

end FixedAtomLaplaceAndCRM

section FixedAtomMoments

variable {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma ae_summable_and_integrable_tsum_mul [Countable ι]
    {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (c : ι → ℝ)
    (hW_int : ∀ i, Integrable (W i) P)
    (hs : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |c i|) :
    (∀ᵐ ω ∂P, Summable fun i : ι ↦ W i ω * c i) ∧
      Integrable (fun ω ↦ ∑' i : ι, W i ω * c i) P ∧
      ∫ ω, (∑' i : ι, W i ω * c i) ∂P = ∑' i : ι, (∫ ω, W i ω ∂P) * c i := by
  have hnorm_sum : Summable fun i : ι ↦ ∫ ω, ‖W i ω * c i‖ ∂P := by
    refine hs.congr fun i ↦ ?_
    simp only [norm_mul, Real.norm_eq_abs, integral_mul_const]
  have hF_int (i : ι) : Integrable (fun ω ↦ W i ω * c i) P := (hW_int i).mul_const (c i)
  have hlint_lt : ∫⁻ ω, ∑' i : ι, ‖W i ω * c i‖ₑ ∂P < ∞ := by
    rw [lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm]
    have heq (i : ι) : ∫⁻ ω, ‖W i ω * c i‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖W i ω * c i‖ ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int i).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp only [ofReal_norm]
    simp_rw [heq]
    exact hnorm_sum.tsum_ofReal_lt_top
  have hae_enorm : ∀ᵐ ω ∂P, ∑' i : ι, ‖W i ω * c i‖ₑ < ∞ := ae_lt_top
    (Measurable.tsum fun i ↦ ((hW i).mul_const (c i)).eNorm) hlint_lt.ne
  have hae_sum : ∀ᵐ ω ∂P, Summable fun i : ι ↦ W i ω * c i := by
    filter_upwards [hae_enorm] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne).of_norm
  refine ⟨hae_sum, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' i : ι, W i ω * c i) P :=
      (Measurable.tsum fun i ↦ (hW i).mul_const (c i)).aestronglyMeasurable
    have hle : ∫⁻ ω, ‖∑' i : ι, W i ω * c i‖ₑ ∂P ≤ ∫⁻ ω, ∑' i : ι, ‖W i ω * c i‖ₑ ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_sum] with ω hω
      have habs : |∑' i : ι, W i ω * c i| ≤ ∑' i : ι, |W i ω * c i| := by
        have h1 := norm_tsum_le_tsum_norm (f := fun i ↦ W i ω * c i) hω.norm
        simpa only [Real.norm_eq_abs] using h1
      have htsum_eq : ENNReal.ofReal (∑' i : ι, |W i ω * c i|) = ∑' i : ι, ‖W i ω * c i‖ₑ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hω.abs]
        simp only [Real.eNorm_eq_ofReal_abs]
      rw [Real.eNorm_eq_ofReal_abs, ← htsum_eq]
      exact ENNReal.ofReal_le_ofReal habs
    exact ⟨hmeas, hle.trans_lt hlint_lt⟩
  · have hsum_int := integral_tsum_of_summable_integral_norm hF_int hnorm_sum
    rw [← hsum_int]
    exact tsum_congr fun i ↦ integral_mul_const (c i) (W i)

/-- Almost-everywhere summability and `L¹(P)` integrability (line 159) for
`∑' i, W i ω * f (d i)`. -/
theorem iIndepFun.integrable_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (_hind : iIndepFun W P)
    (hW_int : ∀ i, Integrable (W i) P) (f : E → ℝ)
    (hs : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|) :
    (∀ᵐ ω ∂P, Summable fun i : ι ↦ W i ω * f (d i)) ∧
      Integrable (fun ω ↦ ∑' i : ι, W i ω * f (d i)) P :=
  let h := ae_summable_and_integrable_tsum_mul hW (fun i ↦ f (d i)) hW_int hs
  ⟨h.1, h.2.1⟩

/-- **First moment formula** (line 159) for `∑' i, W i ω * f (d i)`. -/
theorem iIndepFun.integral_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (_hind : iIndepFun W P)
    (hW_int : ∀ i, Integrable (W i) P) (f : E → ℝ)
    (hs : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|) :
    ∫ ω, (∑' i : ι, W i ω * f (d i)) ∂P = ∑' i : ι, (∫ ω, W i ω ∂P) * f (d i) :=
  (ae_summable_and_integrable_tsum_mul hW (fun i ↦ f (d i)) hW_int hs).2.2

private lemma memLp_two_and_variance_tsum_mul [Countable ι]
    {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (c : ι → ℝ)
    (hs1 : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |c i|)
    (hs2 : Summable fun i : ι ↦ Var[W i; P] * c i ^ 2) :
    MemLp (fun ω ↦ ∑' i : ι, W i ω * c i) 2 P ∧
      Var[fun ω ↦ ∑' i : ι, W i ω * c i; P] = ∑' i : ι, Var[W i; P] * c i ^ 2 := by
  classical
  let _ := hind.isProbabilityMeasure
  have hW_int (i : ι) : Integrable (W i) P := (hW2 i).integrable one_le_two
  have h1 := ae_summable_and_integrable_tsum_mul hW c hW_int hs1
  let F : Ω → ℝ := fun ω ↦ ∑' i : ι, W i ω * c i
  have hF_meas : Measurable F := Measurable.tsum fun i ↦ (hW i).mul_const (c i)
  let μ : ι → ℝ := fun i ↦ (∫ ω, W i ω ∂P) * c i
  have hμ_sum : Summable μ := by
    refine Summable.of_norm_bounded hs1 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_integral_le_integral_abs).trans_eq (by simp [Real.norm_eq_abs])) (abs_nonneg _)
  let S : Finset ι → Ω → ℝ := fun s ω ↦ ∑ i ∈ s, W i ω * c i
  have hS_memLp (s : Finset ι) : MemLp (S s) 2 P :=
    memLp_finsetSum s fun i _ ↦ (hW2 i).mul_const (c i)
  have hS_var (s : Finset ι) : Var[S s; P] = ∑ i ∈ s, Var[W i; P] * c i ^ 2 := by
    have hsum_eq : S s = ∑ i ∈ s, (fun ω ↦ W i ω * c i) := by
      ext ω
      simp [S]
    rw [hsum_eq, IndepFun.variance_sum (fun i _ ↦ (hW2 i).mul_const (c i))
      (fun i _ j _ hij ↦ (hind.indepFun hij).comp (measurable_id.mul_const (c i))
        (measurable_id.mul_const (c j)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_mul_const, mul_comm (Var[W i; P])]
  have hS_mean (s : Finset ι) : ∫ ω, S s ω ∂P = ∑ i ∈ s, μ i := by
    dsimp only [S, μ]
    rw [integral_finsetSum _ fun i _ ↦ (hW_int i).mul_const (c i)]
    refine Finset.sum_congr rfl fun i _ ↦ integral_mul_const (c i) (W i)
  have hS_tendsto_ae : ∀ᵐ ω ∂P, Tendsto (fun s : Finset ι ↦ S s ω) atTop (𝓝 (F ω)) := by
    filter_upwards [h1.1] with ω hω
    exact hω.hasSum
  have heLp_cent (s : Finset ι) :
      eLpNorm (fun ω ↦ S s ω - ∑ i ∈ s, μ i) 2 P =
        ENNReal.ofReal √(∑ i ∈ s, Var[W i; P] * c i ^ 2) := by
    have hsub_meas : AEStronglyMeasurable (fun ω ↦ S s ω - ∑ i ∈ s, μ i) P :=
      ((hS_memLp s).aestronglyMeasurable).sub aestronglyMeasurable_const
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsub_meas]
    have hev : (∫⁻ ω, ‖S s ω - ∑ i ∈ s, μ i‖ₑ ^ (2 : ℝ) ∂P) =
        ENNReal.ofReal (Var[S s; P]) := by
      have hvar_eq : Var[S s; P] = (eVar[S s; P]).toReal := rfl
      have hev_def : eVar[S s; P] = ∫⁻ ω, ‖S s ω - ∑ i ∈ s, μ i‖ₑ ^ (2 : ℝ) ∂P := by
        change (∫⁻ ω, ‖S s ω - ∫ x, S s x ∂P‖ₑ ^ 2 ∂P) = _
        rw [hS_mean]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.rpow_two]
      have hlt : eVar[S s; P] < ∞ := (hS_memLp s).evariance_lt_top
      rw [← hev_def, hvar_eq, ENNReal.ofReal_toReal hlt.ne]
    rw [ENNReal.toReal_ofNat, hev, hS_var]
    have hnn : 0 ≤ ∑ i ∈ s, Var[W i; P] * c i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _)
    rw [Real.sqrt_eq_rpow, one_div, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
  have hS_sub_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun s : Finset ι ↦ S s ω - ∑ i ∈ s, μ i) atTop (𝓝 (F ω - ∑' i : ι, μ i)) := by
    filter_upwards [hS_tendsto_ae] with ω hω
    exact hω.sub hμ_sum.hasSum
  have hC_bound : ∀ s : Finset ι,
      eLpNorm (fun ω ↦ S s ω - ∑ i ∈ s, μ i) 2 P ≤
        ENNReal.ofReal √(∑' i : ι, Var[W i; P] * c i ^ 2) := by
    intro s
    rw [heLp_cent]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact hs2.sum_le_tsum s fun i _ ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hF_cent_memLp : MemLp (fun ω ↦ F ω - ∑' i : ι, μ i) 2 P := by
    have hle : eLpNorm (fun ω ↦ F ω - ∑' i : ι, μ i) 2 P ≤
        ENNReal.ofReal √(∑' i : ι, Var[W i; P] * c i ^ 2) :=
      Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hC_bound)
        (fun s ↦ ((hS_memLp s).aestronglyMeasurable).sub aestronglyMeasurable_const)
        (hF_meas.aestronglyMeasurable.sub aestronglyMeasurable_const) hS_sub_tendsto
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hF_memLp : MemLp F 2 P := by
    have heq : F = fun ω ↦ (F ω - ∑' i : ι, μ i) + ∑' i : ι, μ i := by
      funext ω
      ring
    rw [heq]
    exact hF_cent_memLp.add (memLp_const _)
  refine ⟨hF_memLp, ?_⟩
  have htail_eLp : Tendsto (fun s : Finset ι ↦ eLpNorm (fun ω ↦ S s ω - F ω) 2 P) atTop (𝓝 0) := by
    have hdiff_bound (s t : Finset ι) (hst : s ⊆ t) :
        eLpNorm (fun ω ↦ S t ω - S s ω) 2 P =
          ENNReal.ofReal √(∑ i ∈ t \ s, Var[W i; P] * c i ^ 2 +
            (∑ i ∈ t \ s, μ i) ^ 2) := by
      have hts_eq : (fun ω ↦ S t ω - S s ω) = S (t \ s) := by
        funext ω
        dsimp [S]
        rw [Finset.sum_sdiff_eq_sub hst]
      rw [hts_eq]
      have hmem := hS_memLp (t \ s)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem.aestronglyMeasurable]
      have hint_sq : Integrable (fun ω ↦ S (t \ s) ω ^ 2) P :=
        (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
      have hsq_eq : ∫⁻ ω, ‖S (t \ s) ω‖ₑ ^ (2 : ℝ) ∂P =
          ENNReal.ofReal (∫ ω, S (t \ s) ω ^ 2 ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
      have hvar_plus : ∫ ω, S (t \ s) ω ^ 2 ∂P =
          ∑ i ∈ t \ s, Var[W i; P] * c i ^ 2 + (∑ i ∈ t \ s, μ i) ^ 2 := by
        have hv := variance_eq_sub hmem
        simp only [Pi.pow_apply] at hv
        rw [hS_var, hS_mean] at hv
        linarith
      have hnn_sum : 0 ≤ ∑ i ∈ t \ s, Var[W i; P] * c i ^ 2 + (∑ i ∈ t \ s, μ i) ^ 2 :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _))
          (sq_nonneg _)
      rw [ENNReal.toReal_ofNat, hsq_eq, hvar_plus, Real.sqrt_eq_rpow, one_div,
        ENNReal.ofReal_rpow_of_nonneg hnn_sum (by norm_num)]
    have htail_le (s : Finset ι) :
        eLpNorm (fun ω ↦ F ω - S s ω) 2 P ≤
          ENNReal.ofReal √((∑' i : ι, Var[W i; P] * c i ^ 2 -
              ∑ i ∈ s, Var[W i; P] * c i ^ 2) +
            (∑' i : ι, |μ i| - ∑ i ∈ s, |μ i|) ^ 2) := by
      have hsub_tendsto : ∀ᵐ ω ∂P,
          Tendsto (fun t : Finset ι ↦ S t ω - S s ω) atTop (𝓝 (F ω - S s ω)) := by
        filter_upwards [hS_tendsto_ae] with ω hω
        exact hω.sub tendsto_const_nhds
      refine Lp.eLpNorm_le_of_ae_tendsto ?_
        (fun t ↦ ((hS_memLp t).aestronglyMeasurable).sub ((hS_memLp s).aestronglyMeasurable))
        (hF_meas.aestronglyMeasurable.sub ((hS_memLp s).aestronglyMeasurable)) hsub_tendsto
      filter_upwards [eventually_ge_atTop s] with t (hst : s ⊆ t)
      change eLpNorm (fun ω ↦ S t ω - S s ω) 2 P ≤ _
      rw [hdiff_bound s t hst]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (add_le_add ?_ ?_))
      · have hsum_le : ∑ i ∈ t, Var[W i; P] * c i ^ 2 ≤ ∑' i : ι, Var[W i; P] * c i ^ 2 :=
          hs2.sum_le_tsum t fun i _ ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _)
        rw [Finset.sum_sdiff_eq_sub hst]
        linarith
      · have habs_sum : |∑ i ∈ t \ s, μ i| ≤ ∑ i ∈ t \ s, |μ i| := Finset.abs_sum_le_sum_abs _ _
        have hsq1 : (∑ i ∈ t \ s, μ i) ^ 2 ≤ (∑ i ∈ t \ s, |μ i|) ^ 2 := by
          rw [← sq_abs (∑ i ∈ t \ s, μ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
        have hsum_abs_le : ∑ i ∈ t, |μ i| ≤ ∑' i : ι, |μ i| :=
          hμ_sum.abs.sum_le_tsum t fun i _ ↦ abs_nonneg _
        have hdiff_le : ∑ i ∈ t \ s, |μ i| ≤ ∑' i : ι, |μ i| - ∑ i ∈ s, |μ i| := by
          rw [Finset.sum_sdiff_eq_sub hst]
          linarith
        exact hsq1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hdiff_le 2)
    have hrhs_tendsto :
        Tendsto (fun s : Finset ι ↦ ENNReal.ofReal √((∑' i : ι, Var[W i; P] * c i ^ 2 -
            ∑ i ∈ s, Var[W i; P] * c i ^ 2) +
          (∑' i : ι, |μ i| - ∑ i ∈ s, |μ i|) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : Finset ι ↦
          ∑' i : ι, Var[W i; P] * c i ^ 2 - ∑ i ∈ s, Var[W i; P] * c i ^ 2) atTop (𝓝 0) := by
        have hs2' : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, Var[W i; P] * c i ^ 2)
            atTop (𝓝 (∑' i : ι, Var[W i; P] * c i ^ 2)) := hs2.hasSum
        have hsub : Tendsto (fun s : Finset ι ↦
            ∑' i : ι, Var[W i; P] * c i ^ 2 - ∑ i ∈ s, Var[W i; P] * c i ^ 2)
            atTop (𝓝 (∑' i : ι, Var[W i; P] * c i ^ 2 - ∑' i : ι, Var[W i; P] * c i ^ 2)) :=
          tendsto_const_nhds.sub hs2'
        rwa [sub_self] at hsub
      have h2 : Tendsto (fun s : Finset ι ↦
          (∑' i : ι, |μ i| - ∑ i ∈ s, |μ i|) ^ 2) atTop (𝓝 0) := by
        have h2a : Tendsto (fun s : Finset ι ↦ ∑' i : ι, |μ i| - ∑ i ∈ s, |μ i|) atTop (𝓝 0) := by
          have hμ' : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, |μ i|)
              atTop (𝓝 (∑' i : ι, |μ i|)) := hμ_sum.abs.hasSum
          have hsub : Tendsto (fun s : Finset ι ↦ ∑' i : ι, |μ i| - ∑ i ∈ s, |μ i|)
              atTop (𝓝 (∑' i : ι, |μ i| - ∑' i : ι, |μ i|)) :=
            tendsto_const_nhds.sub hμ'
          rwa [sub_self] at hsub
        simpa using h2a.pow 2
      have hsum_lim := (h1.add h2).sqrt
      have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hsum_lim
      simpa only [Function.comp_def, add_zero, Real.sqrt_zero, ENNReal.ofReal_zero] using hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
      (fun _ ↦ bot_le) fun s ↦ ?_
    have heq_neg : eLpNorm (fun ω ↦ S s ω - F ω) 2 P = eLpNorm (fun ω ↦ F ω - S s ω) 2 P := by
      have hneg : (fun ω ↦ S s ω - F ω) = -(fun ω ↦ F ω - S s ω) := by
        funext ω
        simp [neg_sub]
      rw [hneg, eLpNorm_neg]
    rw [heq_neg]
    exact htail_le s
  have hvar_lim := tendsto_variance_of_tendsto_eLpNorm_sub hF_memLp hS_memLp htail_eLp
  simp_rw [hS_var] at hvar_lim
  exact tendsto_nhds_unique hvar_lim hs2.hasSum

/-- `L²(P)` membership (line 159) for `∑' i, W i ω * f (d i)`. -/
theorem iIndepFun.memLp_two_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (f : E → ℝ)
    (hs1 : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|)
    (hs2 : Summable fun i : ι ↦ Var[W i; P] * f (d i) ^ 2) :
    MemLp (fun ω ↦ ∑' i : ι, W i ω * f (d i)) 2 P :=
  (memLp_two_and_variance_tsum_mul hW hind hW2 (fun i ↦ f (d i)) hs1 hs2).1

/-- **Variance formula** (line 159) for `∑' i, W i ω * f (d i)`:
`Var[Nf; P] = ∑' i, Var[W i; P] * f (d i) ^ 2`. -/
theorem iIndepFun.variance_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (f : E → ℝ)
    (hs1 : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|)
    (hs2 : Summable fun i : ι ↦ Var[W i; P] * f (d i) ^ 2) :
    Var[fun ω ↦ ∑' i : ι, W i ω * f (d i); P] = ∑' i : ι, Var[W i; P] * f (d i) ^ 2 :=
  (memLp_two_and_variance_tsum_mul hW hind hW2 (fun i ↦ f (d i)) hs1 hs2).2

/-- **Second moment formula** (line 159): `E[(Nf)^2] = Var(Nf) + (E[Nf])^2`. -/
theorem iIndepFun.integral_sq_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (f : E → ℝ)
    (hs1 : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|)
    (hs2 : Summable fun i : ι ↦ Var[W i; P] * f (d i) ^ 2) :
    ∫ ω, (∑' i : ι, W i ω * f (d i)) ^ 2 ∂P =
      Var[fun ω ↦ ∑' i : ι, W i ω * f (d i); P] +
        (∫ ω, (∑' i : ι, W i ω * f (d i)) ∂P) ^ 2 := by
  let _ := hind.isProbabilityMeasure
  have hmem := iIndepFun.memLp_two_tsum_fixedAtomRandomMeasure d hW hind hW2 f hs1 hs2
  have hv := variance_eq_sub hmem
  simp only [Pi.pow_apply] at hv
  linarith

/-- **Covariance formula** (line 160) for two test functions `f, g : E → ℝ`:
`cov[Nf, Ng; P] = ∑' i, Var[W i; P] * f (d i) * g (d i)`. -/
theorem iIndepFun.covariance_tsum_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (f g : E → ℝ)
    (hs1f : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|)
    (hs1g : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |g (d i)|)
    (hs2f : Summable fun i : ι ↦ Var[W i; P] * f (d i) ^ 2)
    (hs2g : Summable fun i : ι ↦ Var[W i; P] * g (d i) ^ 2) :
    cov[fun ω ↦ ∑' i : ι, W i ω * f (d i), fun ω ↦ ∑' i : ι, W i ω * g (d i); P] =
      ∑' i : ι, Var[W i; P] * f (d i) * g (d i) := by
  let _ := hind.isProbabilityMeasure
  have hW_int (i : ι) : Integrable (W i) P := (hW2 i).integrable one_le_two
  have h1f := ae_summable_and_integrable_tsum_mul hW (fun i ↦ f (d i)) hW_int hs1f
  have h1g := ae_summable_and_integrable_tsum_mul hW (fun i ↦ g (d i)) hW_int hs1g
  have h2f := memLp_two_and_variance_tsum_mul hW hind hW2 (fun i ↦ f (d i)) hs1f hs2f
  have h2g := memLp_two_and_variance_tsum_mul hW hind hW2 (fun i ↦ g (d i)) hs1g hs2g
  have hs1fg : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i) + g (d i)| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hs1f.add hs1g)
    have hle : |f (d i) + g (d i)| ≤ |f (d i)| + |g (d i)| := abs_add_le _ _
    have hint_nn : 0 ≤ ∫ ω, ‖W i ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    calc
      (∫ ω, ‖W i ω‖ ∂P) * |f (d i) + g (d i)| ≤
          (∫ ω, ‖W i ω‖ ∂P) * (|f (d i)| + |g (d i)|) :=
        mul_le_mul_of_nonneg_left hle hint_nn
      _ = (∫ ω, ‖W i ω‖ ∂P) * |f (d i)| + (∫ ω, ‖W i ω‖ ∂P) * |g (d i)| := by ring
  have hs2fg : Summable fun i : ι ↦ Var[W i; P] * (f (d i) + g (d i)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (fun i ↦ ?_) ((hs2f.add hs2g).mul_left 2)
    have hsq : (f (d i) + g (d i)) ^ 2 ≤ 2 * (f (d i) ^ 2 + g (d i) ^ 2) := by
      nlinarith [sq_nonneg (f (d i) - g (d i))]
    have hv : 0 ≤ Var[W i; P] := variance_nonneg _ _
    calc
      Var[W i; P] * (f (d i) + g (d i)) ^ 2 ≤
          Var[W i; P] * (2 * (f (d i) ^ 2 + g (d i) ^ 2)) := mul_le_mul_of_nonneg_left hsq hv
      _ = 2 * (Var[W i; P] * f (d i) ^ 2 + Var[W i; P] * g (d i) ^ 2) := by ring
  have h2fg := memLp_two_and_variance_tsum_mul hW hind hW2 (fun i ↦ f (d i) + g (d i)) hs1fg hs2fg
  have hprod_sum : Summable fun i : ι ↦ Var[W i; P] * f (d i) * g (d i) := by
    refine Summable.of_norm_bounded (hs2f.add hs2g) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (variance_nonneg _ _)]
    have hsq : |f (d i)| * |g (d i)| ≤ f (d i) ^ 2 + g (d i) ^ 2 := by
      nlinarith [sq_nonneg (|f (d i)| - |g (d i)|), sq_abs (f (d i)), sq_abs (g (d i))]
    calc
      Var[W i; P] * |f (d i)| * |g (d i)| = Var[W i; P] * (|f (d i)| * |g (d i)|) := by ring
      _ ≤ Var[W i; P] * (f (d i) ^ 2 + g (d i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (variance_nonneg _ _)
      _ = Var[W i; P] * f (d i) ^ 2 + Var[W i; P] * g (d i) ^ 2 := by ring
  have hae_sum :
      (fun ω ↦ ∑' i : ι, W i ω * (f (d i) + g (d i))) =ᵐ[P]
        fun ω ↦ (∑' i : ι, W i ω * f (d i)) + ∑' i : ι, W i ω * g (d i) := by
    filter_upwards [h1f.1, h1g.1] with ω hωf hωg
    have heq : (fun i ↦ W i ω * (f (d i) + g (d i))) =
        fun i ↦ W i ω * f (d i) + W i ω * g (d i) := by
      funext i
      ring
    rw [heq, hωf.tsum_add hωg]
  have hvar_eq := h2fg.2
  rw [variance_congr hae_sum, variance_fun_add h2f.1 h2g.1, h2f.2, h2g.2] at hvar_eq
  have hrhs_eq :
      (∑' i : ι, Var[W i; P] * (f (d i) + g (d i)) ^ 2) =
        (∑' i : ι, Var[W i; P] * f (d i) ^ 2) +
          (∑' i : ι, Var[W i; P] * g (d i) ^ 2) +
          2 * ∑' i : ι, Var[W i; P] * f (d i) * g (d i) := by
    have hpt : (fun i : ι ↦ Var[W i; P] * (f (d i) + g (d i)) ^ 2) =
        fun i : ι ↦ (Var[W i; P] * f (d i) ^ 2 + Var[W i; P] * g (d i) ^ 2) +
          2 * (Var[W i; P] * f (d i) * g (d i)) := by
      funext i
      ring
    rw [hpt, (hs2f.add hs2g).tsum_add (hprod_sum.mul_left 2), hs2f.tsum_add hs2g, tsum_mul_left]
  rw [hrhs_eq] at hvar_eq
  linarith

/-- Sharp covariance-zero characterization (line 160): when every atom weight is non-degenerate
(`∀ i, 0 < Var[W i; P]`), and `f, g ≥ 0` on the atoms, the covariance vanishes if and only if
`f (d i) = 0 ∨ g (d i) = 0` for every `i`. -/
theorem iIndepFun.covariance_tsum_fixedAtomRandomMeasure_eq_zero_iff [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (hW2 : ∀ i, MemLp (W i) 2 P) (hvar_pos : ∀ i, 0 < Var[W i; P])
    {f g : E → ℝ} (hf0 : ∀ i, 0 ≤ f (d i)) (hg0 : ∀ i, 0 ≤ g (d i))
    (hs1f : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |f (d i)|)
    (hs1g : Summable fun i : ι ↦ (∫ ω, ‖W i ω‖ ∂P) * |g (d i)|)
    (hs2f : Summable fun i : ι ↦ Var[W i; P] * f (d i) ^ 2)
    (hs2g : Summable fun i : ι ↦ Var[W i; P] * g (d i) ^ 2) :
    cov[fun ω ↦ ∑' i : ι, W i ω * f (d i), fun ω ↦ ∑' i : ι, W i ω * g (d i); P] = 0 ↔
      ∀ i : ι, f (d i) = 0 ∨ g (d i) = 0 := by
  rw [iIndepFun.covariance_tsum_fixedAtomRandomMeasure d hW hind hW2 f g hs1f hs1g hs2f hs2g]
  have hs_nonneg (i : ι) : 0 ≤ Var[W i; P] * f (d i) * g (d i) :=
    mul_nonneg (mul_nonneg (hvar_pos i).le (hf0 i)) (hg0 i)
  have hs_sum : Summable fun i : ι ↦ Var[W i; P] * f (d i) * g (d i) := by
    refine Summable.of_nonneg_of_le hs_nonneg (fun i ↦ ?_) (hs2f.add hs2g)
    have hsq : f (d i) * g (d i) ≤ f (d i) ^ 2 + g (d i) ^ 2 := by
      nlinarith [sq_nonneg (f (d i) - g (d i))]
    calc
      Var[W i; P] * f (d i) * g (d i) = Var[W i; P] * (f (d i) * g (d i)) := by ring
      _ ≤ Var[W i; P] * (f (d i) ^ 2 + g (d i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hvar_pos i).le
      _ = Var[W i; P] * f (d i) ^ 2 + Var[W i; P] * g (d i) ^ 2 := by ring
  constructor
  · intro hsum i
    by_contra hne
    push Not at hne
    have hpos : 0 < Var[W i; P] * f (d i) * g (d i) :=
      mul_pos (mul_pos (hvar_pos i) (lt_of_le_of_ne (hf0 i) (Ne.symm hne.1)))
        (lt_of_le_of_ne (hg0 i) (Ne.symm hne.2))
    have hle : Var[W i; P] * f (d i) * g (d i) ≤ ∑' j : ι, Var[W j; P] * f (d j) * g (d j) :=
      hs_sum.le_tsum i fun j _ ↦ hs_nonneg j
    linarith
  · intro h
    have hz : (fun i : ι ↦ Var[W i; P] * f (d i) * g (d i)) = fun _ ↦ 0 := by
      funext i
      rcases h i with hfi | hgi
      · simp [hfi]
      · simp [hgi]
    simp [hz]

/-- Counterexample for line 160 under the weaker hypothesis `∃ i, 0 < Var[W i; P]`: on
`ι = Fin 2`, `E = ℝ`, `d = ![1, 2]`, `W 0 ~ expMeasure 1` (`Var = 1 > 0`) independent of `W 1 = 1`
(`Var = 0`), and `f = g = Set.indicator {2} 1`, we have `(∃ i, 0 < Var[W i; P])`,
`cov[Nf, Ng; P] = 0`, yet `f (d 1) ≠ 0 ∧ g (d 1) ≠ 0` (and `{x | f x ≠ 0}` is not disjoint from
`{x | g x ≠ 0}`). -/
theorem exists_covariance_fixedAtomRandomMeasure_eq_zero_not_disjoint :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : Fin 2 → Ω → ℝ) (d : Fin 2 → ℝ) (f g : ℝ → ℝ),
      Function.Injective d ∧
      (∀ i, Measurable (W i)) ∧ iIndepFun W P ∧ (∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω) ∧
      (∀ i, MemLp (W i) 2 P) ∧ (∃ i, 0 < Var[W i; P]) ∧
      Measurable f ∧ Measurable g ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      cov[fun ω ↦ ∑' i : Fin 2, W i ω * f (d i),
          fun ω ↦ ∑' i : Fin 2, W i ω * g (d i); P] = 0 ∧
      ¬ Disjoint {x | f x ≠ 0} {x | g x ≠ 0} ∧ ∃ i : Fin 2, f (d i) ≠ 0 ∧ g (d i) ≠ 0 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let ν : Fin 2 → Measure ℝ := ![expMeasure (1 : ℝ), Measure.dirac 1]
  have hν_prob : ∀ i : Fin 2, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i <;> dsimp [ν] <;> infer_instance
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let W : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ measurable_pi_apply i
  have hW_indep : iIndepFun W P := iIndepFun_pi fun i ↦ measurable_id.aemeasurable
  have hW0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω := by
    intro i
    have hm : QuasiMeasurePreserving (Function.eval i) P (ν i) :=
      (measurePreserving_eval ν i).quasiMeasurePreserving
    refine hm.ae ?_
    fin_cases i
    · filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      exact hx.le
    · simp [ν]
  have hW2 : ∀ i, MemLp (W i) 2 P := by
    intro i
    have hmp := measurePreserving_eval ν i
    have hid : MemLp (id : ℝ → ℝ) 2 (ν i) := by
      fin_cases i
      · exact TauCeti.Probability.memLp_id_expMeasure one_pos
      · simp [ν]
    exact hid.comp_measurePreserving hmp
  have hvar0 : 0 < Var[W 0; P] := by
    have hmp := measurePreserving_eval ν 0
    have hvar_eq : Var[W 0; P] = Var[id; expMeasure 1] :=
      (hmp.variance_fun_comp (f := id) measurable_id.aemeasurable).symm ▸ rfl
    rw [hvar_eq, TauCeti.Probability.variance_id_expMeasure one_pos]
    norm_num
  have hvar1 : Var[W 1; P] = 0 := by
    have hmp := measurePreserving_eval ν 1
    have hvar_eq : Var[W 1; P] = Var[id; Measure.dirac (1 : ℝ)] :=
      (hmp.variance_fun_comp (f := id) measurable_id.aemeasurable).symm ▸ rfl
    rw [hvar_eq]
    simp
  let d : Fin 2 → ℝ := ![1, 2]
  have hd_inj : Function.Injective d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let f : ℝ → ℝ := Set.indicator {(2 : ℝ)} (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_singleton 2)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hcov : cov[fun ω ↦ ∑' i : Fin 2, W i ω * f (d i),
      fun ω ↦ ∑' i : Fin 2, W i ω * f (d i); P] = 0 := by
    rw [iIndepFun.covariance_tsum_fixedAtomRandomMeasure d hW_meas hW_indep hW2 f f
      (Summable.of_finite) (Summable.of_finite) (Summable.of_finite) (Summable.of_finite)]
    rw [tsum_fintype, Fin.sum_univ_two, hvar1]
    simp [d, f]
  have hndisj : ¬ Disjoint {x | f x ≠ 0} {x | f x ≠ 0} := by
    rw [Set.not_disjoint_iff]
    exact ⟨2, by simp [f], by simp [f]⟩
  refine ⟨Fin 2 → ℝ, inferInstance, P, hP_prob, W, d, f, f, hd_inj, hW_meas, hW_indep, hW0, hW2,
    ⟨0, hvar0⟩, hf_meas, hf_meas, hf0, hf0, hcov, hndisj, ⟨1, by simp [d, f]⟩⟩

end FixedAtomMoments

end ProbabilityTheory

end Papers.arxiv_2111_05336

