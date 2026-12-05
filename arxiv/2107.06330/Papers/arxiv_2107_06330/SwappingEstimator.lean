module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Variance Swap-Rate Estimator: Unbiasedness, Itô SDE, Sign Typo, and Correlation

Formalization of the unbiased multi-variance swap-rate estimator from Lin–Wang–Zhang
(`arXiv:2107.06330v1`, Section 4, Theorem 4.1, Eq. (14)), covering:

1. Direct Gaussian moment-generating-function unbiasedness for `multiVarSwapEst` (both for
   arbitrary weights `a₁ + a₂ = 1` and specialized to `a₁, a₂ > 0`).
2. Continuous-time martingale property (`martingale_multiVarSwapProcess`), constant expectation
   (`integral_multiVarSwapProcess_eq`), driftless Itô SDE (`multiVarSwapProcess_ito_sde`), and
   martingale evaluation at `t = 1` (`integral_multiVarSwapEst_eq_via_martingale`).
3. Exact expectation and explicit counterexample refuting the literal sign `- a₂ (...)` in
   `literalMultiVarSwapEst` (`literalMultiVarSwapEst_biased_counterexample`).
4. General correlated-estimator unbiasedness for `ρ ∈ [-1, 1]` (`corrMultiVarSwapEst`,
   `integral_corrMultiVarSwapEst_eq`) and variance-minimizing weights in the independent case
   (`indep_weight_variance_optimal`, `indep_weight_variance_eq_iff`).

## Source correspondence

* `main26.tex`:
  Section 4, Theorem 4.1 (Eq. (14), lines 289–335). Eq. (14) (`main26.tex:294`) writes
  `- a_2 (\hat{U}_2(\beta^1) - \hat{U}_2(\beta^2))`, which produces a biased estimator
  (`literalMultiVarSwapEst_biased_counterexample`), whereas the proof (`main26.tex:312-313`) uses
  `+ a_2 (\dots)` (`multiVarSwapEst`), which is unbiased.
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

section DirectGaussianMGF

private lemma exp_mul_gaussianReal_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * W ω)) P :=
  hW.integrable_fun_comp (integrable_exp_mul_gaussianReal t)

private lemma integral_exp_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) P) (t : ℝ) :
    ∫ ω, Real.exp (t * W ω) ∂P = Real.exp (t ^ 2 / 2) := by
  have hmgf := mgf_gaussianReal hW t
  simpa [mgf] using hmgf

private lemma multiVarSwapEst_eq_const_mul_exp {a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ}
    (ha : a₁ + a₂ = 1) (x : ℝ) :
    multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * x) (dU + Real.sqrt 2 * σ₂ * x) =
      Real.exp (tempGap τ₁ τ₂ * dU - (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2) *
        Real.exp ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) * x) := by
  rw [multiVarSwapEst_def, ← Real.exp_add]
  congr 1
  have h1 : dU = (a₁ + a₂) * dU := by rw [ha, one_mul]
  calc
    tempGap τ₁ τ₂ *
        (a₁ * (dU + Real.sqrt 2 * σ₁ * x) + a₂ * (dU + Real.sqrt 2 * σ₂ * x) -
          (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂)
      = tempGap τ₁ τ₂ *
          ((a₁ + a₂) * dU + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * x -
            (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂) := by ring
    _ = tempGap τ₁ τ₂ *
          (dU + Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * x -
            (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂) := by rw [← h1]
    _ = (tempGap τ₁ τ₂ * dU - (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2) +
          (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) * x := by ring

private lemma multiVarSwapEst_eq_const_mul_exp_gen (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU x : ℝ) :
    multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * x) (dU + Real.sqrt 2 * σ₂ * x) =
      Real.exp (tempGap τ₁ τ₂ * ((a₁ + a₂) * dU -
        (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂)) *
        Real.exp ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) * x) := by
  rw [multiVarSwapEst_def, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of the repaired multi-variance swap estimator `multiVarSwapEst` under the
common-noise standard Gaussian model. -/
theorem integrable_multiVarSwapEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
      (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω)) P := by
  simp_rw [multiVarSwapEst_eq_const_mul_exp_gen]
  exact (exp_mul_gaussianReal_integrable hW₁ _).const_mul _

/-- Direct Gaussian MGF unbiasedness of the repaired multi-variance swap estimator
`multiVarSwapEst` for any weights satisfying `a₁ + a₂ = 1`. -/
theorem integral_multiVarSwapEst_eq_swapRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) (ha : a₁ + a₂ = 1) {W₁ : Ω → ℝ}
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    ∫ ω, multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω) ∂P =
      Real.exp (tempGap τ₁ τ₂ * dU) := by
  simp_rw [multiVarSwapEst_eq_const_mul_exp ha]
  rw [integral_const_mul, integral_exp_mul_gaussianReal hW₁, ← Real.exp_add]
  congr 1
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    tempGap τ₁ τ₂ * dU - (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 +
        (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 / 2
      = tempGap τ₁ τ₂ * dU - (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 +
          ((Real.sqrt 2) ^ 2 / 2) * (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 := by ring
    _ = tempGap τ₁ τ₂ * dU := by rw [hsq]; ring

/-- Specialization of `integral_multiVarSwapEst_eq_swapRate` to an energy function `U : E → ℝ`
and states `β₁, β₂ : E`, yielding `swapRate U τ₁ τ₂ β₁ β₂`. -/
theorem integral_multiVarSwapEst_eq_swapRate_eval {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (U : E → ℝ) (β₁ β₂ : E) (a₁ a₂ τ₁ τ₂ σ₁ σ₂ : ℝ) (ha : a₁ + a₂ = 1)
    {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    ∫ ω, multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        ((U β₁ - U β₂) + Real.sqrt 2 * σ₁ * W₁ ω)
        ((U β₁ - U β₂) + Real.sqrt 2 * σ₂ * W₁ ω) ∂P =
      swapRate U τ₁ τ₂ β₁ β₂ := by
  rw [swapRate_def]
  exact integral_multiVarSwapEst_eq_swapRate a₁ a₂ τ₁ τ₂ σ₁ σ₂ (U β₁ - U β₂) ha hW₁

/-- Theorem 1 specialization for positive convex weights `a₁, a₂ > 0` with `a₁ + a₂ = 1`:
weights lie strictly in `(0, 1)` and the estimator is integrable and unbiased. -/
theorem multiVarSwapEst_convex_weights_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha : a₁ + a₂ = 1) {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    a₁ ∈ Set.Ioo 0 1 ∧ a₂ ∈ Set.Ioo 0 1 ∧
      Integrable (fun ω ↦ multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω)) P ∧
      ∫ ω, multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
          (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω) ∂P =
        Real.exp (tempGap τ₁ τ₂ * dU) :=
  ⟨⟨ha₁, by linarith⟩, ⟨ha₂, by linarith⟩,
    integrable_multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU hW₁,
    integral_multiVarSwapEst_eq_swapRate a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU ha hW₁⟩

end DirectGaussianMGF

section MartingaleAndItoProof

/-- Identification of `multiVarSwapProcess` as a driftless geometric Brownian motion with initial
value `exp (tempGap τ₁ τ₂ * dU)` and volatility `√2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)`. -/
theorem multiVarSwapProcess_eq_geometricBrownianMotion {Ω : Type*}
    (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W =
      TauCeti.Probability.geometricBrownianMotion (Real.exp (tempGap τ₁ τ₂ * dU)) 0
        (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) W := by
  ext t ω
  rw [multiVarSwapProcess_eq_exp, TauCeti.Probability.geometricBrownianMotion_def,
    ← Real.exp_add]
  congr 1
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    tempGap τ₁ τ₂ *
        (dU - tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) ^ 2 * (t : ℝ) +
          Real.sqrt 2 * (a₁ * σ₁ + a₂ * σ₂) * W t ω)
      = tempGap τ₁ τ₂ * dU -
          ((Real.sqrt 2) ^ 2 / 2) * (tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 * (t : ℝ) +
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) * W t ω := by
          rw [hsq]; ring
    _ = tempGap τ₁ τ₂ * dU +
          ((0 - (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) ^ 2 / 2) * (t : ℝ) +
            Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) * W t ω) := by ring

/-- Strict positivity of `multiVarSwapProcess`. -/
theorem multiVarSwapProcess_pos {Ω : Type*} (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω := by
  rw [multiVarSwapProcess_eq_exp]
  exact Real.exp_pos _

/-- The continuous-time swapping process `multiVarSwapProcess` is an `(ℱ, P)`-martingale. -/
theorem martingale_multiVarSwapProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) :
    Martingale (multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W) ℱ P := by
  have hm := hW.martingale_discounted_geometricBrownianMotion
    (Real.exp (tempGap τ₁ τ₂ * dU)) 0
    (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂))
  have heq :
      (fun (t : ℝ≥0) ω ↦ Real.exp (-(0 * (t : ℝ))) *
        TauCeti.Probability.geometricBrownianMotion (Real.exp (tempGap τ₁ τ₂ * dU)) 0
          (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂)) W t ω) =
      multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W := by
    ext t ω
    simp [multiVarSwapProcess_eq_geometricBrownianMotion]
  simpa only [heq] using hm

/-- Integrability of `multiVarSwapProcess` at every time `t : ℝ≥0`. -/
theorem integrable_multiVarSwapProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) (t : ℝ≥0) :
    Integrable (multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t) P := by
  rw [multiVarSwapProcess_eq_geometricBrownianMotion]
  exact hW.integrable_geometricBrownianMotion _ 0 _ t

/-- Constant expectation of `multiVarSwapProcess` across all times `t : ℝ≥0`. -/
theorem integral_multiVarSwapProcess_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) (t : ℝ≥0) :
    ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω ∂P =
      Real.exp (tempGap τ₁ τ₂ * dU) := by
  rw [multiVarSwapProcess_eq_geometricBrownianMotion,
    hW.integral_geometricBrownianMotion, zero_mul, Real.exp_zero, mul_one]

/-- Pathwise all-time Itô SDE for `multiVarSwapProcess` on a raw filtration `ℱ` using the
canonical predictable left-sample regularization of `multiVarSwapProcess`. -/
theorem multiVarSwapProcess_ito_sde_predictableLeftSample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω =
        Real.exp (tempGap τ₁ τ₂ * dU) +
          hW.localItoIntegral (fun s ω' ↦
            Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) *
              predictableLeftSample (multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W) s ω')
            t ω := by
  let σbar : ℝ := a₁ * σ₁ + a₂ * σ₂
  let τδ : ℝ := tempGap τ₁ τ₂
  let c : ℝ := τδ * σbar ^ 2
  let κ : ℝ := Real.sqrt 2 * σbar
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ -c * (t : ℝ) + κ * W t ω
  let f : ℝ → ℝ := fun y ↦ Real.exp (τδ * (dU + y))
  have hf : ContDiff ℝ 2 f := by fun_prop
  have hderiv1 : ∀ y : ℝ, deriv f y = τδ * f y := fun y ↦ by
    have hd : HasDerivAt f (Real.exp (τδ * (dU + y)) * (τδ * (0 + 1))) y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ τδ * (dU + z)) (τδ * (0 + 1)) y :=
        ((hasDerivAt_const y dU).add (hasDerivAt_id y)).const_mul τδ
      exact hlin.exp
    simpa [f, mul_comm] using hd.deriv
  have hderiv2 : ∀ y : ℝ, deriv (deriv f) y = τδ ^ 2 * f y := fun y ↦ by
    have hfun : deriv f = fun z ↦ τδ * f z := funext hderiv1
    rw [hfun, deriv_const_mul _ (hf.differentiable (by norm_num) y), hderiv1]
    ring
  have hY_ad : Adapted ℱ Y := fun t ↦
    measurable_const.add (measurable_const.mul (hW.adapted t))
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
    hc.mono fun ω hω ↦ (continuous_const.mul NNReal.continuous_coe).add
      (continuous_const.mul hω)
  have hσ_loc : TauCeti.LocallyBrownianIntegrable ℱ P (fun _ _ ↦ κ) :=
    TauCeti.locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hb_int : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun _ ↦ -c) (Set.Iic T) TauCeti.nnvolume :=
    fun T ↦ .of_forall fun _ ↦
      integrableOn_const (by rw [TauCeti.nnvolume_Iic]; exact ENNReal.coe_ne_top)
  have hb_eval (t : ℝ≥0) : ∫ _ in Set.Iic t, (-c) ∂TauCeti.nnvolume = -c * (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Iic,
      ENNReal.coe_toReal, mul_comm]
  have hloc_const := hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ κ) stronglyMeasurable_const
  have hY_sde : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω = Y 0 ω + hW.localItoIntegral (fun _ _ ↦ κ) t ω +
        ∫ _ in Set.Iic t, (-c) ∂TauCeti.nnvolume := by
    filter_upwards [hloc_const, hW.eval_zero_ae_eq_zero] with ω hloc h0 t
    have hloc_t : hW.localItoIntegral (fun _ _ ↦ κ) t ω = κ * (W t ω - W 0 ω) := hloc t
    rw [hloc_t, hb_eval t]
    simp [Y, h0]
    ring
  have hito := hW.ito_formula_contDiff_all_time hc hf hY_ad hY_cont hσ_loc hb_int hY_sde
  have hS_sa : StronglyAdapted ℱ (multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable[ℱ t] (multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t) := by
      simp_rw [funext (multiVarSwapProcess_eq_exp τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t)]
      exact Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.add (measurable_const.mul (hW.adapted t))))
    exact hm.stronglyMeasurable
  have hS_pred := isStronglyPredictable_predictableLeftSample hS_sa
  have hH1_loc := locallyBrownianIntegrable_deriv_comp_mul hf hY_ad hY_cont hσ_loc
  have hS_cont : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω) :=
    hc.mono fun ω hω ↦ by
      have heq : (fun t : ℝ≥0 ↦ multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω) =
          fun t : ℝ≥0 ↦ Real.exp (τδ * (dU - c * (t : ℝ) + κ * W t ω)) := by
        ext t
        rw [multiVarSwapProcess_eq_exp]
      rw [heq]
      exact Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.sub
          (continuous_const.mul NNReal.continuous_coe)).add (continuous_const.mul hω)))
  have hcongr := hW.localItoIntegral_congr_indist hc hH1_loc
    (hS_pred.const_mul (Real.sqrt 2 * τδ * σbar)) fun T ↦ by
    filter_upwards [hY_cont, hS_cont] with ω hcY hcS
    refine .of_forall fun s ↦ ?_
    rw [predictableLeftSample_eq_of_continuous hcY s,
      predictableLeftSample_eq_of_continuous hcS s, hderiv1]
    have hfY : f (Y s ω) = multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W s ω := by
      rw [multiVarSwapProcess_eq_exp]
      dsimp only [f, Y, τδ, c, κ, σbar]
      congr 1
      ring
    rw [hfY]
    dsimp only [κ, τδ, σbar]
    ring
  filter_upwards [hito, hcongr, hW.eval_zero_ae_eq_zero] with ω hω hcongrω h0 t
  have hito_t := hω t
  have hdrift0 : ∫ s in Set.Iic t,
      (deriv f (Y s ω) * (-c) + (1 / 2) * deriv (deriv f) (Y s ω) * κ ^ 2)
        ∂TauCeti.nnvolume = 0 := by
    have hzero : ∀ s : ℝ≥0,
        deriv f (Y s ω) * (-c) + (1 / 2) * deriv (deriv f) (Y s ω) * κ ^ 2 = 0 := by
      intro s
      rw [hderiv1, hderiv2]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        τδ * f (Y s ω) * (-c) + (1 / 2) * (τδ ^ 2 * f (Y s ω)) * κ ^ 2
          = τδ ^ 2 * f (Y s ω) * (-(σbar ^ 2) + (1 / 2) * (Real.sqrt 2) ^ 2 * σbar ^ 2) := by
              dsimp only [c, κ]; ring
        _ = 0 := by rw [hsq]; ring
    simp_rw [hzero, integral_zero]
  have hfYt : f (Y t ω) = multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω := by
    rw [multiVarSwapProcess_eq_exp]
    dsimp only [f, Y, τδ, c, κ, σbar]
    congr 1
    ring
  have hfY0 : f (Y 0 ω) = Real.exp (tempGap τ₁ τ₂ * dU) := by
    dsimp only [f, Y, τδ, c, κ, σbar]
    simp [h0]
  rw [hfYt, hfY0, hdrift0, add_zero, hcongrω t] at hito_t
  exact eq_add_of_sub_eq' hito_t

/-- Indistinguishable driftless Itô SDE for `multiVarSwapProcess` when `W` is strongly
predictable (`IsStronglyPredictable ℱ W`). -/
theorem multiVarSwapProcess_ito_sde_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) :
    multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W ≡ᵐ[P] fun t ω ↦
      Real.exp (tempGap τ₁ τ₂ * dU) +
        hW.localItoIntegral (fun s ω' ↦
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) *
            multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W s ω') t ω := by
  let σbar : ℝ := a₁ * σ₁ + a₂ * σ₂
  let τδ : ℝ := tempGap τ₁ τ₂
  let S := multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W
  have hS_pred : IsStronglyPredictable ℱ S := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have heq : (fun p : ℝ≥0 × Ω ↦ S p.1 p.2) =
        fun p ↦ Real.exp (τδ * (dU - τδ * σbar ^ 2 * (p.1 : ℝ) +
          Real.sqrt 2 * σbar * W p.1 p.2)) := by
      ext ⟨t, ω⟩
      exact multiVarSwapProcess_eq_exp τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ S p.1 p.2)
    rw [heq]
    have htime : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable
    have hW_meas : Measurable[ℱ.predictable] (Function.uncurry W) := hWp.measurable
    have hexp : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        Real.exp (τδ * (dU - τδ * σbar ^ 2 * (p.1 : ℝ) +
          Real.sqrt 2 * σbar * Function.uncurry W p))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_const.sub (measurable_const.mul htime)).add
          (measurable_const.mul hW_meas)))
    exact hexp.stronglyMeasurable
  have hS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ S t ω) :=
    hc.mono fun ω hω ↦ by
      have heq : (fun t : ℝ≥0 ↦ S t ω) =
          fun t : ℝ≥0 ↦ Real.exp (τδ * (dU - τδ * σbar ^ 2 * (t : ℝ) +
            Real.sqrt 2 * σbar * W t ω)) :=
        funext fun t ↦ multiVarSwapProcess_eq_exp τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t ω
      rw [heq]
      exact Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.sub
          (continuous_const.mul NNReal.continuous_coe)).add (continuous_const.mul hω)))
  have hH_loc : TauCeti.LocallyBrownianIntegrable ℱ P (fun s ω ↦
      Real.sqrt 2 * τδ * σbar * predictableLeftSample S s ω) := by
    have hS_sa : StronglyAdapted ℱ S := hS_pred.stronglyAdapted
    have h1 : TauCeti.LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
      (TauCeti.locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    have hmul := h1.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample hS_sa)
      (hS_cont.mono fun ω hcS ↦
        hcS.congr fun s ↦ (predictableLeftSample_eq_of_continuous hcS s).symm)
    simpa only [mul_one] using hmul.const_mul (Real.sqrt 2 * τδ * σbar)
  have hcongr := hW.localItoIntegral_congr_indist hc hH_loc
    (hS_pred.const_mul (Real.sqrt 2 * τδ * σbar)) fun T ↦
    hS_cont.mono fun ω hcS ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcS s]
  filter_upwards [multiVarSwapProcess_ito_sde_predictableLeftSample hW hc τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU,
    hcongr] with ω hω hcongrω t
  exact (hω t).trans (congrArg (Real.exp (tempGap τ₁ τ₂ * dU) + ·) (hcongrω t))

/-- Driftless Itô integral equation for `multiVarSwapProcess` from Section 4 (`main26.tex:322-333`)
under `IsStronglyPredictable ℱ W`. -/
theorem multiVarSwapProcess_ito_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) :
    ∀ t : ℝ≥0, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t =ᵐ[P] fun ω ↦
      Real.exp (tempGap τ₁ τ₂ * dU) +
        hW.localItoIntegral (fun s ω' ↦
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) *
            multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W s ω') t ω :=
  fun t ↦ (multiVarSwapProcess_ito_sde_indist hW hc hWp τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU).ae_eq_eval t

/-- Driftless Itô integral equation for `multiVarSwapProcess` when every sample path `t ↦ W t ω`
is continuous. -/
theorem multiVarSwapProcess_ito_sde_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU : ℝ) :
    ∀ t : ℝ≥0, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W t =ᵐ[P] fun ω ↦
      Real.exp (tempGap τ₁ τ₂ * dU) +
        hW.localItoIntegral (fun s ω' ↦
          Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + a₂ * σ₂) *
            multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W s ω') t ω :=
  multiVarSwapProcess_ito_sde hW (.of_forall hc)
    (hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hc) τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU

/-- Continuous-time martingale derivation of Theorem 1 (`a₁ + a₂ = 1`) via
`multiVarSwapProcess` evaluated at `t = 1`. -/
theorem integral_multiVarSwapEst_eq_via_martingale {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) (ha : a₁ + a₂ = 1) :
    ∫ ω, multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W 1 ω) (dU + Real.sqrt 2 * σ₂ * W 1 ω) ∂P =
      Real.exp (tempGap τ₁ τ₂ * dU) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm := martingale_multiVarSwapProcess hW τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU
  have hmart_eq :
      ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 1 ω ∂P =
        ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 0 ω ∂P := by
    have hset := hm.setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
    simpa only [setIntegral_univ] using hset.symm
  have hzero_ae :
      multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 0 =ᵐ[P]
        fun _ ↦ Real.exp (tempGap τ₁ τ₂ * dU) := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    rw [multiVarSwapProcess_eq_exp]
    simp [h0]
  have hzero_int :
      ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 0 ω ∂P =
        Real.exp (tempGap τ₁ τ₂ * dU) := by
    rw [integral_congr_ae hzero_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc
    ∫ ω, multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W 1 ω) (dU + Real.sqrt 2 * σ₂ * W 1 ω) ∂P
      = ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 1 ω ∂P := by
          simp_rw [multiVarSwapProcess_one_eq_est ha]
    _ = ∫ ω, multiVarSwapProcess τ₁ τ₂ a₁ a₂ σ₁ σ₂ dU W 0 ω ∂P := hmart_eq
    _ = Real.exp (tempGap τ₁ τ₂ * dU) := hzero_int

end MartingaleAndItoProof

section LiteralEq10Disproof

private lemma literalMultiVarSwapEst_eq_const_mul_exp (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU x : ℝ) :
    literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * x) (dU + Real.sqrt 2 * σ₂ * x) =
      Real.exp (tempGap τ₁ τ₂ * ((a₁ - a₂) * dU -
        (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂)) *
        Real.exp ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ - a₂ * σ₂)) * x) := by
  rw [literalMultiVarSwapEst_def, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of the literal eq. (10) estimator `literalMultiVarSwapEst`. -/
theorem integrable_literalMultiVarSwapEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
      (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω)) P := by
  simp_rw [literalMultiVarSwapEst_eq_const_mul_exp]
  exact (exp_mul_gaussianReal_integrable hW₁ _).const_mul _

/-- Exact expectation of the literal eq. (10) estimator `literalMultiVarSwapEst`, displaying its
systematic bias `-4 a₁ a₂ σ₁ σ₂ τ_δ²` relative to `exp (τ_δ ((a₁ - a₂) dU))`. -/
theorem integral_literalMultiVarSwapEst_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    ∫ ω, literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω) ∂P =
      Real.exp (tempGap τ₁ τ₂ *
        ((a₁ - a₂) * dU - 4 * a₁ * a₂ * σ₁ * σ₂ * tempGap τ₁ τ₂)) := by
  simp_rw [literalMultiVarSwapEst_eq_const_mul_exp]
  rw [integral_const_mul, integral_exp_mul_gaussianReal hW₁, ← Real.exp_add]
  congr 1
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    tempGap τ₁ τ₂ * ((a₁ - a₂) * dU - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂) +
        (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ - a₂ * σ₂)) ^ 2 / 2
      = tempGap τ₁ τ₂ * ((a₁ - a₂) * dU - (a₁ * σ₁ + a₂ * σ₂) ^ 2 * tempGap τ₁ τ₂) +
          ((Real.sqrt 2) ^ 2 / 2) * (tempGap τ₁ τ₂ * (a₁ * σ₁ - a₂ * σ₂)) ^ 2 := by ring
    _ = tempGap τ₁ τ₂ *
          ((a₁ - a₂) * dU - 4 * a₁ * a₂ * σ₁ * σ₂ * tempGap τ₁ τ₂) := by
          rw [hsq]; ring

/-- For all valid positive Theorem 1 parameters (`0 < a₁, a₂`, `a₁ + a₂ = 1`, `0 < τ₁ < τ₂`,
`0 < σ₁, σ₂`), the literal eq. (10) estimator is strictly biased downward at `dU = 0`. -/
theorem literalMultiVarSwapEst_lt_swapRate_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a₁ a₂ τ₁ τ₂ σ₁ σ₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W₁ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) :
    ∫ ω, literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (0 + Real.sqrt 2 * σ₁ * W₁ ω) (0 + Real.sqrt 2 * σ₂ * W₁ ω) ∂P <
      Real.exp (tempGap τ₁ τ₂ * 0) := by
  rw [integral_literalMultiVarSwapEst_eq _ _ _ _ _ _ _ hW₁, mul_zero, zero_sub, mul_neg, mul_zero]
  have hgap : 0 < tempGap τ₁ τ₂ := tempGap_pos hτ₁ hτ₁₂
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos (mul_pos ha₁ ha₂) (mul_pos hσ₁ hσ₂), sq_pos_of_pos hgap]

/-- Explicit counterexample disproving unbiasedness of the literal eq. (10) formula
`literalMultiVarSwapEst` under all Theorem 1 hypotheses (`a₁ = a₂ = 1/2`, `τ₁ = 1`, `τ₂ = 2`,
`σ₁ = σ₂ = 1`, `dU = 0`, `W₁ = id` under `gaussianReal 0 1`). -/
theorem literalMultiVarSwapEst_biased_counterexample :
    ∫ ω, literalMultiVarSwapEst (1 / 2) (1 / 2) 1 2 1 1
        (0 + Real.sqrt 2 * 1 * ω) (0 + Real.sqrt 2 * 1 * ω) ∂(gaussianReal 0 1) ≠
      Real.exp (tempGap 1 2 * 0) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hlt := literalMultiVarSwapEst_lt_swapRate_zero
    (a₁ := 1 / 2) (a₂ := 1 / 2) (τ₁ := 1) (τ₂ := 2) (σ₁ := 1) (σ₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlaw
  exact ne_of_lt hlt

/-- Joint witness showing all Theorem 1 standing hypotheses (`a₁, a₂ > 0`, `a₁ + a₂ = 1`,
`0 < τ₁ < τ₂`, `0 < σ₁, σ₂`, standard Gaussian law) are satisfied while
`literalMultiVarSwapEst` is biased. -/
theorem literalMultiVarSwapEst_biased_witness :
    ∃ (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) (W₁ : ℝ → ℝ),
      0 < a₁ ∧ 0 < a₂ ∧ a₁ + a₂ = 1 ∧ 0 < τ₁ ∧ τ₁ < τ₂ ∧ 0 < σ₁ ∧ 0 < σ₂ ∧
        HasLaw W₁ (gaussianReal 0 1) (gaussianReal 0 1) ∧
        ∫ ω, literalMultiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂
            (dU + Real.sqrt 2 * σ₁ * W₁ ω) (dU + Real.sqrt 2 * σ₂ * W₁ ω)
            ∂(gaussianReal 0 1) ≠
          Real.exp (tempGap τ₁ τ₂ * dU) :=
  ⟨1 / 2, 1 / 2, 1, 2, 1, 1, 0, id,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    HasLaw.id, literalMultiVarSwapEst_biased_counterexample⟩

end LiteralEq10Disproof

section CorrelatedEstimatorsAndOptimalWeights

/-- Correlated multi-variance swap estimator with correlation parameter `ρ ∈ [-1, 1]`:
$\hat{S}_\rho = \exp(\tau_\delta (a_1 dU_1 + a_2 dU_2 -
  (a_1^2 \sigma_1^2 + 2 \rho a_1 a_2 \sigma_1 \sigma_2 + a_2^2 \sigma_2^2) \tau_\delta))$. -/
def corrMultiVarSwapEst (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) : ℝ :=
  Real.exp (tempGap τ₁ τ₂ *
    (a₁ * dU₁ + a₂ * dU₂ -
      (a₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * a₁ * a₂ * σ₁ * σ₂ + a₂ ^ 2 * σ₂ ^ 2) * tempGap τ₁ τ₂))

/-- Definitional unfolding of `corrMultiVarSwapEst`. -/
theorem corrMultiVarSwapEst_def (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) :
    corrMultiVarSwapEst ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ =
      Real.exp (tempGap τ₁ τ₂ *
        (a₁ * dU₁ + a₂ * dU₂ -
          (a₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * a₁ * a₂ * σ₁ * σ₂ + a₂ ^ 2 * σ₂ ^ 2) *
            tempGap τ₁ τ₂)) := by
  rfl

/-- Strict positivity of `corrMultiVarSwapEst`. -/
theorem corrMultiVarSwapEst_pos (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) :
    0 < corrMultiVarSwapEst ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ :=
  Real.exp_pos _

/-- At full positive correlation `ρ = 1`, `corrMultiVarSwapEst` reduces to `multiVarSwapEst`. -/
theorem corrMultiVarSwapEst_one (a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ : ℝ) :
    corrMultiVarSwapEst 1 a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ =
      multiVarSwapEst a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU₁ dU₂ := by
  rw [corrMultiVarSwapEst_def, multiVarSwapEst_def]
  congr 2
  ring

private lemma corrMultiVarSwapEst_eq_const_mul_exp (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU w₁ w₂ : ℝ) :
    corrMultiVarSwapEst ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * w₁)
        (dU + Real.sqrt 2 * σ₂ * (ρ * w₁ + Real.sqrt (1 - ρ ^ 2) * w₂)) =
      Real.exp (tempGap τ₁ τ₂ * ((a₁ + a₂) * dU -
          (a₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * a₁ * a₂ * σ₁ * σ₂ + a₂ ^ 2 * σ₂ ^ 2) * tempGap τ₁ τ₂)) *
        (Real.exp ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + ρ * a₂ * σ₂)) * w₁) *
          Real.exp ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₂ * σ₂ * Real.sqrt (1 - ρ ^ 2))) * w₂)) := by
  rw [corrMultiVarSwapEst_def, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Integrability of `corrMultiVarSwapEst` for independent standard Gaussian variables
`W₁, W₂`. -/
theorem integrable_corrMultiVarSwapEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) {W₁ W₂ : Ω → ℝ}
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hindep : W₁ ⟂ᵢ[P] W₂) :
    Integrable (fun ω ↦ corrMultiVarSwapEst ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂
      (dU + Real.sqrt 2 * σ₁ * W₁ ω)
      (dU + Real.sqrt 2 * σ₂ * (ρ * W₁ ω + Real.sqrt (1 - ρ ^ 2) * W₂ ω))) P := by
  simp_rw [corrMultiVarSwapEst_eq_const_mul_exp]
  refine Integrable.const_mul ?_ _
  have hi₁ := exp_mul_gaussianReal_integrable hW₁
    (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + ρ * a₂ * σ₂))
  have hi₂ := exp_mul_gaussianReal_integrable hW₂
    (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₂ * σ₂ * Real.sqrt (1 - ρ ^ 2)))
  have hind : (fun ω ↦ Real.exp
      ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + ρ * a₂ * σ₂)) * W₁ ω)) ⟂ᵢ[P]
      (fun ω ↦ Real.exp
        ((Real.sqrt 2 * tempGap τ₁ τ₂ * (a₂ * σ₂ * Real.sqrt (1 - ρ ^ 2))) * W₂ ω)) :=
    hindep.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  exact hind.integrable_mul hi₁ hi₂

/-- Unbiasedness of `corrMultiVarSwapEst` for arbitrary correlation `|ρ| ≤ 1` and weights
`a₁ + a₂ = 1` when `W₁, W₂` are independent standard Gaussian random variables. -/
theorem integral_corrMultiVarSwapEst_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂ dU : ℝ) (hρ : |ρ| ≤ 1) (ha : a₁ + a₂ = 1)
    {W₁ W₂ : Ω → ℝ} (hW₁ : HasLaw W₁ (gaussianReal 0 1) P)
    (hW₂ : HasLaw W₂ (gaussianReal 0 1) P) (hindep : W₁ ⟂ᵢ[P] W₂) :
    ∫ ω, corrMultiVarSwapEst ρ a₁ a₂ τ₁ τ₂ σ₁ σ₂
        (dU + Real.sqrt 2 * σ₁ * W₁ ω)
        (dU + Real.sqrt 2 * σ₂ * (ρ * W₁ ω + Real.sqrt (1 - ρ ^ 2) * W₂ ω)) ∂P =
      Real.exp (tempGap τ₁ τ₂ * dU) := by
  simp_rw [corrMultiVarSwapEst_eq_const_mul_exp]
  rw [integral_const_mul]
  let c₁ : ℝ := Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + ρ * a₂ * σ₂)
  let c₂ : ℝ := Real.sqrt 2 * tempGap τ₁ τ₂ * (a₂ * σ₂ * Real.sqrt (1 - ρ ^ 2))
  have hi₁ := exp_mul_gaussianReal_integrable hW₁ c₁
  have hi₂ := exp_mul_gaussianReal_integrable hW₂ c₂
  have hind : (fun ω ↦ Real.exp (c₁ * W₁ ω)) ⟂ᵢ[P] (fun ω ↦ Real.exp (c₂ * W₂ ω)) :=
    hindep.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hprod :
      ∫ ω, Real.exp (c₁ * W₁ ω) * Real.exp (c₂ * W₂ ω) ∂P =
        (∫ ω, Real.exp (c₁ * W₁ ω) ∂P) * ∫ ω, Real.exp (c₂ * W₂ ω) ∂P :=
    hind.integral_mul_eq_mul_integral hi₁.aestronglyMeasurable hi₂.aestronglyMeasurable
  change _ * ∫ ω, Real.exp (c₁ * W₁ ω) * Real.exp (c₂ * W₂ ω) ∂P = _
  rw [hprod, integral_exp_mul_gaussianReal hW₁, integral_exp_mul_gaussianReal hW₂,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    have ⟨hlo, hhi⟩ := abs_le.mp hρ
    nlinarith [sq_nonneg ρ]
  have h1m : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hρ_sq
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqr : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m
  have hmgf_sum :
      c₁ ^ 2 / 2 + c₂ ^ 2 / 2 =
        (a₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * a₁ * a₂ * σ₁ * σ₂ + a₂ ^ 2 * σ₂ ^ 2) *
          (tempGap τ₁ τ₂) ^ 2 := by
    dsimp only [c₁, c₂]
    calc
      (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₁ * σ₁ + ρ * a₂ * σ₂)) ^ 2 / 2 +
          (Real.sqrt 2 * tempGap τ₁ τ₂ * (a₂ * σ₂ * Real.sqrt (1 - ρ ^ 2))) ^ 2 / 2
        = ((Real.sqrt 2) ^ 2 / 2) * (tempGap τ₁ τ₂) ^ 2 *
            ((a₁ * σ₁ + ρ * a₂ * σ₂) ^ 2 +
              (a₂ * σ₂) ^ 2 * (Real.sqrt (1 - ρ ^ 2)) ^ 2) := by ring
      _ = (tempGap τ₁ τ₂) ^ 2 *
            ((a₁ * σ₁ + ρ * a₂ * σ₂) ^ 2 + (a₂ * σ₂) ^ 2 * (1 - ρ ^ 2)) := by
            rw [hsq2, hsqr]; ring
      _ = (a₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * a₁ * a₂ * σ₁ * σ₂ + a₂ ^ 2 * σ₂ ^ 2) *
            (tempGap τ₁ τ₂) ^ 2 := by ring
  rw [hmgf_sum, ha, one_mul]
  ring

private lemma indep_weight_variance_identity {a₁ a₂ σ₁ σ₂ : ℝ}
    (ha : a₁ + a₂ = 1) (hs : σ₁ ^ 2 + σ₂ ^ 2 ≠ 0) :
    a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 - σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) =
      (a₁ * σ₁ ^ 2 - a₂ * σ₂ ^ 2) ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
  have h1 : (a₁ + a₂) ^ 2 = 1 := by rw [ha, one_pow]
  field_simp [hs]
  calc
    (a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2) * (σ₁ ^ 2 + σ₂ ^ 2) - σ₁ ^ 2 * σ₂ ^ 2
      = (a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2) * (σ₁ ^ 2 + σ₂ ^ 2) -
          (a₁ + a₂) ^ 2 * (σ₁ ^ 2 * σ₂ ^ 2) := by rw [h1, one_mul]
    _ = (a₁ * σ₁ ^ 2 - a₂ * σ₂ ^ 2) ^ 2 := by ring

/-- Variance minimization for independent estimators (`ρ = 0`): for `0 < σ₁, σ₂` and
`a₁ + a₂ = 1`, `a₁² σ₁² + a₂² σ₂² ≥ σ₁² σ₂² / (σ₁² + σ₂²)`. -/
theorem indep_weight_variance_optimal {a₁ a₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (ha : a₁ + a₂ = 1) :
    σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ≤ a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 := by
  have hs : 0 < σ₁ ^ 2 + σ₂ ^ 2 := add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)
  rw [← sub_nonneg, indep_weight_variance_identity ha hs.ne']
  positivity

/-- Equality characterization for `indep_weight_variance_optimal`: equality holds if and only if
`a₁ = σ₂² / (σ₁² + σ₂²)` and `a₂ = σ₁² / (σ₁² + σ₂²)`. -/
theorem indep_weight_variance_eq_iff {a₁ a₂ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (ha : a₁ + a₂ = 1) :
    a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 = σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ↔
      a₁ = σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ∧ a₂ = σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
  have hs : 0 < σ₁ ^ 2 + σ₂ ^ 2 := add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)
  have hne : σ₁ ^ 2 + σ₂ ^ 2 ≠ 0 := hs.ne'
  rw [← sub_eq_zero, indep_weight_variance_identity ha hne, div_eq_zero_iff, sq_eq_zero_iff]
  simp only [hne, or_false]
  constructor
  · intro h
    have ha₁ : a₁ * (σ₁ ^ 2 + σ₂ ^ 2) = σ₂ ^ 2 := by
      have ha₂ : a₂ = 1 - a₁ := eq_sub_of_add_eq' ha
      rw [ha₂] at h
      linarith
    have ha₁' : a₁ = σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := eq_div_of_mul_eq hne ha₁
    have ha₂' : a₂ = σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
      rw [eq_sub_of_add_eq' ha, ha₁']
      field_simp [hne]
      ring
    exact ⟨ha₁', ha₂'⟩
  · rintro ⟨rfl, rfl⟩
    field_simp [hne]
    ring

/-- Explicit attainment of the minimal independent-estimator variance at the inverse-variance
weights `a₁ = σ₂² / (σ₁² + σ₂²)` and `a₂ = σ₁² / (σ₁² + σ₂²)`. -/
theorem indep_weight_variance_at_opt {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let a₁ := σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    let a₂ := σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
    a₁ + a₂ = 1 ∧ 0 < a₁ ∧ 0 < a₂ ∧
      a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 = σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) := by
  have hs : 0 < σ₁ ^ 2 + σ₂ ^ 2 := add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)
  have hne : σ₁ ^ 2 + σ₂ ^ 2 ≠ 0 := hs.ne'
  have hsum : σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) + σ₁ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) = 1 := by
    field_simp [hne]
    ring
  refine ⟨hsum, div_pos (sq_pos_of_pos hσ₂) hs, div_pos (sq_pos_of_pos hσ₁) hs, ?_⟩
  exact (indep_weight_variance_eq_iff hσ₁ hσ₂ hsum).mpr ⟨rfl, rfl⟩

end CorrelatedEstimatorsAndOptimalWeights

end

end

end Papers.arxiv_2107_06330
