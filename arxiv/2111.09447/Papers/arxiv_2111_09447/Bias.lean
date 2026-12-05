module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.Smoothness

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bias of Efron's Estimator and the Coupled Bootstrap Risk Estimator

Exact bias representations, upper bounds, fourth-moment and Jensen counterexamples, and closed-form
orthogonal-projection formulas for bootstrap risk estimation in the isotropic normal means model on
`EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms:

1. **Efron's estimator marginal expectation**: `L^p` monotonicity across noise-inflation levels,
   marginal expectation of `efronEstimator` via $A_\alpha$ and `degreesOfFreedom`, and linear
   smoother bias `2 * (α - 1) * σ ^ 2 * S.trace` with exact unbiasedness at `α = 1`.
2. **Chi-square moments under noise inflation**: exact mean and variance of `‖y - θ‖ ^ 2` and its
   normalized `χ²_n` counterpart `‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))` under `elevatedNormalLaw`.
3. **Coupled-bootstrap bias**: Leibniz derivative and Fundamental Theorem
   of Calculus representations of `elevatedRisk θ σ α g - risk θ σ g` (both centered-product under
   second moments and Pearson-correlation under fourth moments), an explicit counterexample showing
   weighted second moments at `β` do not imply finite fourth moment on `[0, β)`, the monotone-
   variance linear bias bound, smooth variance regularity, and the `O(α ^ (3 / 2))` Taylor bound.
4. **Relative bias and orthogonal-projection smoothers**: a genuine
   counterexample to the reversed Jensen display `\eqref{eq:var_jensen}` paired with the repaired
   fourth-moment identity and bounds, and exact formulas for risk, loss variance, and Pearson
   correlation of rank-`p` orthogonal-projection smoothers `g(y) = Sy` for arbitrary `θ`.

## Main declarations

- `memLp_elevatedNormalLaw_of_le`, `integral_efronEstimator_eq`,
  `integral_efronEstimator_eq_risk_add`, `integral_efronEstimator_eq_risk_add_df`,
  `integral_efronEstimator_linear`, `integral_efronEstimator_linear_one`
- `memLp_two_norm_sub_sq_elevatedNormalLaw`, `integral_norm_sub_sq_elevatedNormalLaw`,
  `variance_norm_sub_sq_elevatedNormalLaw`, `integral_norm_sub_sq_div_elevatedNormalLaw`,
  `variance_norm_sub_sq_div_elevatedNormalLaw`
- `memLp_two_norm_sub_sq_iff_memLp_four`, `hasDerivAt_elevatedRisk_eq_integral_mul`,
  `hasDerivAt_elevatedRisk_eq_cov`, `hasDerivAt_elevatedRisk_eq_pearsonCorr`,
  `elevatedRisk_sub_risk_eq_integral_mul`, `elevatedRisk_sub_risk_eq_integral_pearsonCorr`,
  `exists_memLp_two_mul_not_memLp_four`, `abs_elevatedRisk_sub_risk_le_of_monotoneOn`,
  `contDiffOn_variance_norm_sub_sq_elevatedNormalLaw`,
  `exists_abs_elevatedRisk_sub_risk_le_add_rpow`, `isBigO_abs_elevatedRisk_sub_risk`
- `integral_norm_sub_pow_four_eq_variance_add_risk_sq`,
  `sqrt_variance_le_sqrt_fourthMoment_and_risk_le`, `exists_risk_lt_sqrt_fourthMoment`,
  `exists_abs_elevatedRisk_sub_risk_div_risk_le`, `IsOrthProjMatrix`,
  `IsOrthProjMatrix.trace_eq_rank`, `norm_sub_orthProj_sq_eq`, `risk_orthProj`,
  `elevatedRisk_sub_risk_orthProj`, `cov_norm_sub_sq_orthProj_elevatedNormalLaw`,
  `variance_norm_sub_sq_orthProj_elevatedNormalLaw`, `variance_norm_sub_sq_orthProj`,
  `sqrt_variance_norm_sub_sq_orthProj`, `pearsonCorr_norm_sub_sq_orthProj`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_toarxiv.tex`):
  - Section 1.5.1 (`\label{sec:efron}`, `\eqref{eq:efron_cov_mean}`, `\eqref{eq:ab_linear}`),
  - Section 4.1 (`\label{prop:cb_bias}`, `\eqref{eq:cb_bias}`, `\eqref{eq:cb_bias_bd1}`,
    `\eqref{eq:cb_bias_bd2}`, `\eqref{eq:var_jensen}`,
    `\eqref{eq:cb_bias_bd3}`),
  - Appendix E.1.

## Formalization Notes

1. In `\label{prop:cb_bias}`, the stated second-moment condition
   $\mathbb{E}[\|g(Y_\beta)\|_2^2 \|Y_\beta - \theta\|_2^{2m}] < \infty$ ($m = 0, 1$) suffices for
   the centered-product integral representation of $\mathrm{Risk}_\alpha(g) - \mathrm{Risk}(g)$,
   whereas finite variance $\mathrm{Var}(\|\theta - g(Y_t)\|_2^2) < \infty$ in `\eqref{eq:cb_bias}`
   requires $g \in L^4(N(\theta, (1 + t)\sigma^2 I_n))$ (`exists_memLp_two_mul_not_memLp_four`).
2. In `\label{rem:cb_bias_rel}` (`\eqref{eq:var_jensen}`), the inequality
   $\sqrt{\mathbb{E}\|\theta - g(Y)\|_2^4} \leq \mathrm{Risk}(g)$ reverses Jensen's inequality; the
   valid direction is $\mathrm{Risk}(g) \leq \sqrt{\mathbb{E}\|\theta - g(Y)\|_2^4}$
   (`exists_risk_lt_sqrt_fourthMoment`, `sqrt_variance_le_sqrt_fourthMoment_and_risk_le`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

/-! ### 1. Absolute continuity, `L^p` monotonicity, and Efron's estimator marginal expectation -/

private lemma absolutelyContinuous_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) :
    Measure.AbsolutelyContinuous (elevatedNormalLaw θ σ α) (elevatedNormalLaw θ σ β) := by
  by_cases hσ : σ = 0
  · subst hσ
    have heq : elevatedNormalLaw θ 0 α = elevatedNormalLaw θ 0 β := by simp [elevatedNormalLaw_def]
    rw [heq]
  · have hcα : 0 < (1 + α) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
    have hcβ : 0 < (1 + β) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
    have hposα : (((1 + α) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hcα
    have hposβ : (((1 + β) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hcβ
    rw [elevatedNormalLaw_def θ σ α, elevatedNormalLaw_def θ σ β,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hposα θ,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hposβ θ]
    refine Measure.AbsolutelyContinuous.mk fun s hs hβs ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)] at hβs
    have hvol : volume s = 0 := by
      by_contra hne
      have hfalse : ∀ᵐ _y ∂volume.restrict s, False := hβs.mono fun y hy ↦
        (TauCeti.Probability.multivariateGaussianPDF_pos hposβ.det_pos θ y).ne' hy
      rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hne hfalse
    exact withDensity_absolutelyContinuous volume _ hvol

/-- Monotonicity of `MemLp` across noise-inflation levels: if `-1 < α ≤ β` and `g ∈ L^p` under
`elevatedNormalLaw θ σ β` (`p ≠ 0`, `p ≠ ⊤`), then `g ∈ L^p` under `elevatedNormalLaw θ σ α`. -/
theorem memLp_elevatedNormalLaw_of_le {E : Type*} [NormedAddCommGroup E] {n : ℕ} {θ : Euc n}
    {σ α β : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hα : -1 < α) (hαβ : α ≤ β)
    {g : Euc n → E} (hg : MemLp g p (elevatedNormalLaw θ σ β)) :
    MemLp g p (elevatedNormalLaw θ σ α) := by
  have haesm : AEStronglyMeasurable g (elevatedNormalLaw θ σ α) :=
    hg.aestronglyMeasurable.mono_ac (absolutelyContinuous_elevatedNormalLaw θ σ hα
      (hα.trans_le hαβ))
  exact (integrable_norm_rpow_iff haesm hp0 hptop).mp
    (integrable_elevatedNormalLaw_of_le hα hαβ
      ((integrable_norm_rpow_iff hg.aestronglyMeasurable hp0 hptop).mpr hg))

private lemma integrable_bootstrapSampleCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hα : 0 ≤ α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P) (hYω : IndepFun Y (fun x b ↦ ω b x) P)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) (i : Fin n) :
    Integrable (bootstrapSampleCov α Y ω g i) P := by
  have hYb (b : Fin B) : HasLaw (bootstrapDraw α Y ω b) (elevatedNormalLaw θ σ α) P :=
    hasLaw_bootstrapDraw hα b hY (hω b) (hYω.comp measurable_id (measurable_pi_apply b))
  have hu_b (b : Fin B) : MemLp (fun x ↦ bootstrapDraw α Y ω b x i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hYb b).memLp IsGaussian.memLp_two_id)
  have hv_b (b : Fin B) : MemLp (fun x ↦ g (bootstrapDraw α Y ω b x) i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' ((hYb b).memLp_fun_comp hg)
  have hmean : MemLp (bootstrapMeanCoord α Y ω i) 2 P := by
    rw [bootstrapMeanCoord_def]
    exact (memLp_finsetSum Finset.univ fun c _ ↦ hu_b c).const_mul (B : ℝ)⁻¹
  rw [bootstrapSampleCov_def]
  exact (integrable_finsetSum _ fun b _ ↦ ((hu_b b).sub hmean).integrable_mul (hv_b b)).const_mul _

/-- Marginal expectation of Efron's bootstrap risk estimator: for `2 ≤ B` and `0 ≤ α`,
`efronEstimator` has expectation equal to the expected training residual sum of squares plus
`2 * optimismPartA θ σ α g - n * σ ^ 2`. -/
theorem integral_efronEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 ≤ α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, efronEstimator σ α Y ω g x ∂P =
      (∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ) + 2 * optimismPartA θ σ α g - (n : ℝ) * σ ^ 2 := by
  have hg0 : MemLp g 2 (normalMeansLaw θ σ) := by
    rw [← elevatedNormalLaw_zero]
    exact memLp_elevatedNormalLaw_of_le two_ne_zero ENNReal.ofNat_ne_top (by norm_num) hα hg
  have htrain_int : Integrable (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) P :=
    ((hY.memLp IsGaussian.memLp_two_id).sub (hY.memLp_fun_comp hg0)).norm.integrable_sq
  have hsum_int : Integrable (fun x ↦ 2 * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x) P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_bootstrapSampleCov hα hY hω hYω hg i).const_mul 2
  have htrain_eq : ∫ x, ‖Y x - g (Y x)‖ ^ 2 ∂P = ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ :=
    hY.integral_comp (f := fun y ↦ ‖y - g y‖ ^ 2)
      (IsGaussian.memLp_two_id.sub hg0).norm.integrable_sq.aestronglyMeasurable
  simp_rw [efronEstimator_apply]
  rw [integral_sub (f := fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
        2 * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x) (htrain_int.add hsum_int)
      (integrable_const _),
    integral_add htrain_int hsum_int, integral_const_mul, integral_const, probReal_univ, one_smul,
    htrain_eq, integral_sum_bootstrapSampleCov hB hα hY hω hYω hω_indep hg_meas hg]

/-- Bias decomposition of Efron's estimator relative to `risk θ σ g`: its expectation equals
`risk θ σ g` plus twice the discrepancy between `optimismPartA θ σ α g` and the true coordinate
covariance sum under `normalMeansLaw θ σ`. -/
theorem integral_efronEstimator_eq_risk_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 ≤ α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, efronEstimator σ α Y ω g x ∂P = risk θ σ g + 2 * (optimismPartA θ σ α g -
      ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ]) := by
  have hg0 : MemLp g 2 (normalMeansLaw θ σ) := by
    rw [← elevatedNormalLaw_zero]
    exact memLp_elevatedNormalLaw_of_le two_ne_zero ENNReal.ofNat_ne_top (by norm_num) hα hg
  rw [integral_efronEstimator_eq hB hα hY hω hYω hω_indep hg_meas hg,
    efron_covariance_decomposition θ σ hg0]
  ring

/-- Bias decomposition of Efron's estimator in terms of `degreesOfFreedom θ σ g` when `σ ≠ 0`. -/
theorem integral_efronEstimator_eq_risk_add_df {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hσ : σ ≠ 0) (hB : 2 ≤ B)
    (hα : 0 ≤ α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, efronEstimator σ α Y ω g x ∂P =
      risk θ σ g + 2 * (optimismPartA θ σ α g - σ ^ 2 * degreesOfFreedom θ σ g) := by
  have hg0 : MemLp g 2 (normalMeansLaw θ σ) := by
    rw [← elevatedNormalLaw_zero]
    exact memLp_elevatedNormalLaw_of_le two_ne_zero ENNReal.ofNat_ne_top (by norm_num) hα hg
  rw [integral_efronEstimator_eq hB hα hY hω hYω hω_indep hg_meas hg,
    efron_covariance_decomposition_df θ hσ hg0]
  ring

/-- Closed-form expectation of Efron's estimator for a linear smoother `g(y) = Sy` (`2 ≤ B`,
`0 ≤ α`), exhibiting the `2 * (α - 1) * σ ^ 2 * S.trace` bias. -/
theorem integral_efronEstimator_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 ≤ α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, efronEstimator σ α Y ω (fun y ↦ S.toEuclideanLin y) x ∂P =
      risk θ σ (fun y ↦ S.toEuclideanLin y) + 2 * (α - 1) * σ ^ 2 * S.trace := by
  let g : Euc n → Euc n := fun y ↦ S.toEuclideanLin y
  have hg_meas : Measurable g := S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hg_elev : MemLp g 2 (elevatedNormalLaw θ σ α) :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
  have hg0 : MemLp g 2 (elevatedNormalLaw θ σ 0) :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
  have hcov0 := sum_cov_bootstrap_eq_add θ σ le_rfl hg_meas hg0
  rw [elevatedNormalLaw_zero, optimismPartA_linear θ σ le_rfl S, optimismPartB_linear θ σ 0 S,
    zero_mul, zero_mul, zero_add] at hcov0
  rw [integral_efronEstimator_eq_risk_add hB hα hY hω hYω hω_indep hg_meas hg_elev,
    optimismPartA_linear θ σ hα S, hcov0]
  ring

/-- At `α = 1` (`2 ≤ B`), Efron's bootstrap risk estimator is unbiased for `risk θ σ` on any
linear smoother `g(y) = Sy`. -/
theorem integral_efronEstimator_linear_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ : ℝ} (hB : 2 ≤ B)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, efronEstimator σ 1 Y ω (fun y ↦ S.toEuclideanLin y) x ∂P =
      risk θ σ (fun y ↦ S.toEuclideanLin y) := by
  rw [integral_efronEstimator_linear hB zero_le_one hY hω hYω hω_indep S]; ring

/-! ### 2. Chi-square moments and variance of `‖y - θ‖ ^ 2` under `elevatedNormalLaw` -/

private abbrev stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

private lemma memLp_sq_coord_stdGaussianPi {n : ℕ} (i : Fin n) :
    MemLp (fun z : Fin n → ℝ ↦ (z i) ^ 2) 2 (stdGaussianPi n) := by
  have heval : HasLaw (Function.eval i) (gaussianReal 0 1) (stdGaussianPi n) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hcomp4 : MemLp (fun z : Fin n → ℝ ↦ z i) (4 : ℕ) (stdGaussianPi n) :=
    heval.memLp_fun_comp (memLp_id_gaussianReal (4 : ℕ))
  have hint4 : Integrable (fun z : Fin n → ℝ ↦ ((z i) ^ 2) ^ 2) (stdGaussianPi n) := by
    refine (hcomp4.integrable_norm_pow (by positivity)).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]; ring
  exact (memLp_two_iff_integrable_sq
    (((measurable_pi_apply i).pow_const 2).aestronglyMeasurable)).2 hint4

private lemma integral_sq_coord_stdGaussianPi {n : ℕ} (i : Fin n) :
    ∫ z : Fin n → ℝ, (z i) ^ 2 ∂stdGaussianPi n = 1 := by
  have heval : HasLaw (Function.eval i) (gaussianReal 0 1) (stdGaussianPi n) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hcomp := heval.integral_comp (f := fun x : ℝ ↦ x ^ 2)
    ((memLp_id_gaussianReal 2).integrable_sq.aestronglyMeasurable)
  simpa [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal] using hcomp

private lemma variance_sq_coord_stdGaussianPi {n : ℕ} (i : Fin n) :
    Var[fun z : Fin n → ℝ ↦ (z i) ^ 2; stdGaussianPi n] = 2 := by
  have heval : HasLaw (Function.eval i) (gaussianReal 0 1) (stdGaussianPi n) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hint4 : Integrable (fun x : ℝ ↦ (x - 0) ^ 4) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal (4 : ℕ) (μ := 0) (v := 1)).integrable_norm_pow
      (by positivity)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [id_eq]; rw [sub_zero, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have hmom4 : ∫ z : Fin n → ℝ, ((z i) ^ 2) ^ 2 ∂stdGaussianPi n = 3 := by
    have hcomp := heval.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 4) hint4.aestronglyMeasurable
    simp only [Function.comp_def, sub_zero, show ∀ u : ℝ, u ^ 4 = (u ^ 2) ^ 2 by intro u; ring]
      at hcomp
    rw [hcomp]
    simpa [sub_zero, show ∀ u : ℝ, u ^ 4 = (u ^ 2) ^ 2 by intro u; ring] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [variance_eq_sub (memLp_sq_coord_stdGaussianPi i), Pi.pow_def, hmom4,
    integral_sq_coord_stdGaussianPi i]
  norm_num

private lemma integral_weighted_sum_sq_stdGaussianPi {n : ℕ} (w : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (∑ i : Fin n, w i * (z i) ^ 2) ∂stdGaussianPi n = ∑ i : Fin n, w i := by
  rw [integral_finsetSum _ fun i _ ↦
    (((memLp_sq_coord_stdGaussianPi i).integrable one_le_two).const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_sq_coord_stdGaussianPi i, mul_one]

private lemma cov_weighted_sum_sq_stdGaussianPi {n : ℕ} (w₁ w₂ : Fin n → ℝ) :
    cov[fun z : Fin n → ℝ ↦ ∑ i : Fin n, w₁ i * (z i) ^ 2,
        fun z : Fin n → ℝ ↦ ∑ j : Fin n, w₂ j * (z j) ^ 2; stdGaussianPi n] =
      2 * ∑ i : Fin n, w₁ i * w₂ i := by
  have hind : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) ↦ (z i) ^ 2) (stdGaussianPi n) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have h1 (i : Fin n) : MemLp (fun z : Fin n → ℝ ↦ w₁ i * (z i) ^ 2) 2 (stdGaussianPi n) :=
    (memLp_sq_coord_stdGaussianPi i).const_mul (w₁ i)
  have h2 (j : Fin n) : MemLp (fun z : Fin n → ℝ ↦ w₂ j * (z j) ^ 2) 2 (stdGaussianPi n) :=
    (memLp_sq_coord_stdGaussianPi j).const_mul (w₂ j)
  rw [covariance_fun_sum_left h1 (memLp_finsetSum _ fun j _ ↦ h2 j)]
  calc
    (∑ i : Fin n, cov[fun z ↦ w₁ i * (z i) ^ 2, fun z ↦ ∑ j : Fin n, w₂ j * (z j) ^ 2;
        stdGaussianPi n])
      = ∑ i : Fin n, w₁ i * w₂ i * 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_fun_sum_right h2 (h1 i)]
        have hterm (j : Fin n) :
            cov[fun z : Fin n → ℝ ↦ w₁ i * (z i) ^ 2, fun z ↦ w₂ j * (z j) ^ 2; stdGaussianPi n] =
              if i = j then w₁ i * w₂ i * 2 else 0 := by
          split_ifs with hij
          · subst hij
            rw [covariance_const_mul_left, covariance_const_mul_right,
              covariance_self ((measurable_pi_apply i).pow_const 2).aemeasurable,
              variance_sq_coord_stdGaussianPi i]
            ring
          · rw [covariance_const_mul_left, covariance_const_mul_right,
              (hind.indepFun hij).covariance_eq_zero (memLp_sq_coord_stdGaussianPi i)
                (memLp_sq_coord_stdGaussianPi j), mul_zero, mul_zero]
        simp [hterm]
    _ = 2 * ∑ i : Fin n, w₁ i * w₂ i := by rw [← Finset.sum_mul, mul_comm]

private lemma map_stdGaussianPi_eq_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) :
    (stdGaussianPi n).map (fun z : Fin n → ℝ ↦
      θ + Real.sqrt ((1 + t) * σ ^ 2) • WithLp.toLp 2 z) = elevatedNormalLaw θ σ t := by
  have hc : 0 ≤ (1 + t) * σ ^ 2 := mul_nonneg ht (sq_nonneg σ)
  have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : Euc n)
  simp only [PiLp.zero_apply] at h1
  have h2 := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc n)
    Matrix.PosSemidef.one θ (Real.sqrt ((1 + t) * σ ^ 2))
  simp only [smul_zero, add_zero, Real.sq_sqrt hc] at h2
  have haff : Measurable (fun z : Euc n ↦ θ + Real.sqrt ((1 + t) * σ ^ 2) • z) := by fun_prop
  rw [elevatedNormalLaw_def, ← h2, h1, Measure.map_map haff (PiLp.continuous_toLp 2 _).measurable]
  rfl

/-- Square-integrability of `y ↦ ‖y - θ‖ ^ 2` under `elevatedNormalLaw θ σ t`. -/
theorem memLp_two_norm_sub_sq_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ t : ℝ) :
    MemLp (fun y : Euc n ↦ ‖y - θ‖ ^ 2) 2 (elevatedNormalLaw θ σ t) := by
  have h4 : MemLp (fun y : Euc n ↦ y - θ) (4 : ℕ) (elevatedNormalLaw θ σ t) :=
    (IsGaussian.memLp_id (elevatedNormalLaw θ σ t) (4 : ℕ)
      (ENNReal.natCast_ne_top 4)).sub (memLp_const θ)
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2
    ((h4.integrable_norm_pow (by positivity)).congr (Eventually.of_forall fun _ ↦ by ring))

/-- Exact expectation of `‖y - θ‖ ^ 2` under `elevatedNormalLaw θ σ t` (`0 ≤ 1 + t`). -/
theorem integral_norm_sub_sq_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) :
    ∫ y, ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ t = (n : ℝ) * ((1 + t) * σ ^ 2) := by
  have hc : 0 ≤ (1 + t) * σ ^ 2 := mul_nonneg ht (sq_nonneg σ)
  set Φ : (Fin n → ℝ) → Euc n := fun z ↦ θ + Real.sqrt ((1 + t) * σ ^ 2) • WithLp.toLp 2 z
  have hΦ_meas : Measurable Φ := by fun_prop
  rw [← map_stdGaussianPi_eq_elevatedNormalLaw θ σ ht,
    integral_map hΦ_meas.aemeasurable (f := fun y : Euc n ↦ ‖y - θ‖ ^ 2) (by fun_prop)]
  have hpt (z : Fin n → ℝ) : ‖Φ z - θ‖ ^ 2 = ∑ i : Fin n, ((1 + t) * σ ^ 2) * (z i) ^ 2 := by
    dsimp only [Φ]
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hc, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hpt, integral_weighted_sum_sq_stdGaussianPi, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- Exact variance of `‖y - θ‖ ^ 2` under `elevatedNormalLaw θ σ t` (`0 ≤ 1 + t`), matching the
scaled `χ²_n` variance `2 * n * ((1 + t) * σ ^ 2) ^ 2`. -/
theorem variance_norm_sub_sq_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) :
    Var[fun y : Euc n ↦ ‖y - θ‖ ^ 2; elevatedNormalLaw θ σ t] =
      2 * (n : ℝ) * ((1 + t) * σ ^ 2) ^ 2 := by
  have hc : 0 ≤ (1 + t) * σ ^ 2 := mul_nonneg ht (sq_nonneg σ)
  set Φ : (Fin n → ℝ) → Euc n := fun z ↦ θ + Real.sqrt ((1 + t) * σ ^ 2) • WithLp.toLp 2 z
  have hΦ_meas : Measurable Φ := by fun_prop
  rw [← map_stdGaussianPi_eq_elevatedNormalLaw θ σ ht,
    variance_map (X := fun y : Euc n ↦ ‖y - θ‖ ^ 2) (by fun_prop) hΦ_meas.aemeasurable]
  have hpt : (fun y : Euc n ↦ ‖y - θ‖ ^ 2) ∘ Φ =
      fun z : Fin n → ℝ ↦ ∑ i : Fin n, ((1 + t) * σ ^ 2) * (z i) ^ 2 := by
    ext z; dsimp only [Function.comp_apply, Φ]
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hc, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsum_meas : AEMeasurable
      (fun z : Fin n → ℝ ↦ ∑ i : Fin n, ((1 + t) * σ ^ 2) * (z i) ^ 2) (stdGaussianPi n) :=
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).pow_const 2).const_mul _).aemeasurable
  rw [hpt, ← covariance_self hsum_meas, cov_weighted_sum_sq_stdGaussianPi]
  simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Normalized `χ²_n` mean: for `σ ≠ 0` and `-1 < t`, `‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))` has mean
`n` under `elevatedNormalLaw θ σ t`. -/
theorem integral_norm_sub_sq_div_elevatedNormalLaw {n : ℕ} (θ : Euc n) {σ t : ℝ}
    (hσ : σ ≠ 0) (ht : -1 < t) :
    ∫ y, (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))) ∂elevatedNormalLaw θ σ t = (n : ℝ) := by
  have h1t : 0 < 1 + t := by linarith
  rw [integral_div, integral_norm_sub_sq_elevatedNormalLaw θ σ h1t.le]
  field_simp [hσ, h1t.ne']

/-- Normalized `χ²_n` variance: for `σ ≠ 0` and `-1 < t`, `‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))` has
variance `2 * n` under `elevatedNormalLaw θ σ t`. -/
theorem variance_norm_sub_sq_div_elevatedNormalLaw {n : ℕ} (θ : Euc n) {σ t : ℝ}
    (hσ : σ ≠ 0) (ht : -1 < t) :
    Var[fun y : Euc n ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t));
      elevatedNormalLaw θ σ t] = 2 * (n : ℝ) := by
  have h1t : 0 < 1 + t := by linarith
  have hrew : (fun y : Euc n ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))) =
      fun y : Euc n ↦ (σ ^ 2 * (1 + t))⁻¹ * ‖y - θ‖ ^ 2 := by ext y; ring
  rw [hrew, variance_const_mul, variance_norm_sub_sq_elevatedNormalLaw θ σ h1t.le]
  field_simp [hσ, h1t.ne']

/-! ### 3. Coupled-bootstrap bias: integral representations, fourth-moment counterexample, and
upper bounds -/

private lemma memLp_two_norm_sub_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {θ : Euc n} {g : Ω → Euc n} (hg : MemLp g 4 μ) :
    MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 μ := by
  have hsub : MemLp (fun y ↦ θ - g y) (4 : ℕ) μ := (memLp_const θ).sub (by simpa using hg)
  exact (memLp_two_iff_integrable_sq (hsub.aestronglyMeasurable.norm.pow 2)).2
    ((hsub.integrable_norm_pow (by positivity)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.pow_apply]; ring))

private lemma memLp_four_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {g : Ω → Euc n} (hg_meas : Measurable g) (h : Integrable (fun y ↦ ‖g y‖ ^ 4) μ) :
    MemLp g 4 μ := by
  refine (integrable_norm_rpow_iff hg_meas.aestronglyMeasurable (by norm_num)
    ENNReal.ofNat_ne_top).mp (h.congr (Eventually.of_forall fun y ↦ ?_))
  dsimp only; rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Equivalence between square-integrability of the squared estimation error `y ↦ ‖θ - g y‖ ^ 2`
and fourth-power integrability `MemLp g 4 μ` on any finite measure space. -/
theorem memLp_two_norm_sub_sq_iff_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {θ : Euc n} {g : Ω → Euc n} (hg_meas : Measurable g) :
    MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 μ ↔ MemLp g 4 μ := by
  refine ⟨fun h2 ↦ memLp_four_of_integrable_pow_four hg_meas ?_,
    memLp_two_norm_sub_sq_of_memLp_four⟩
  have hint4 : Integrable (fun y ↦ ‖θ - g y‖ ^ 4) μ :=
    h2.integrable_sq.congr (Eventually.of_forall fun y ↦ by dsimp only [Pi.pow_apply]; ring)
  refine ((integrable_const (8 * ‖θ‖ ^ 4)).add (hint4.const_mul 8)).mono'
    (hg_meas.norm.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : ‖g y‖ ≤ ‖θ‖ + ‖θ - g y‖ := by simpa [sub_sub_cancel] using norm_sub_le θ (θ - g y)
  have hsq : ‖g y‖ ^ 2 ≤ 2 * ‖θ‖ ^ 2 + 2 * ‖θ - g y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖θ‖ - ‖θ - g y‖), norm_nonneg (g y), norm_nonneg θ,
      norm_nonneg (θ - g y)]
  nlinarith [sq_nonneg (2 * ‖θ‖ ^ 2 - 2 * ‖θ - g y‖ ^ 2), sq_nonneg ‖g y‖]

private lemma leibniz_eq_centered_integral {n : ℕ} {θ : Euc n} {σ β t : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (ht : t ∈ Set.Ioo (-1) β)
    (hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β)) :
    -(n : ℝ) / (2 * (1 + t)) * (∫ y, ‖θ - g y‖ ^ 2 ∂elevatedNormalLaw θ σ t) +
        (1 / (2 * σ ^ 2 * (1 + t) ^ 2)) *
          ∫ y, ‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ 2 ∂elevatedNormalLaw θ σ t =
      (1 / (2 * (1 + t))) *
        ∫ y, ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))
          ∂elevatedNormalLaw θ σ t := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hf_t := integrable_elevatedNormalLaw_of_le ht.1 ht.2.le hf
  have hfmul_t := integrable_mul_norm_sub_pow_elevatedNormalLaw_of_lt ht.1 ht.2 hf 2
  have hrew : (fun y : Euc n ↦ ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))) =
      fun y ↦ (σ ^ 2 * (1 + t))⁻¹ * (‖θ - g y‖ ^ 2 * ‖y - θ‖ ^ 2) -
        (n : ℝ) * ‖θ - g y‖ ^ 2 := by ext y; ring
  rw [hrew, integral_sub (hfmul_t.const_mul _) (hf_t.const_mul _),
    integral_const_mul, integral_const_mul]
  field_simp [hσ, h1t.ne']; ring

private lemma centered_integral_eq_cov {n : ℕ} {θ : Euc n} {σ t : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (ht : -1 < t)
    (hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t)) :
    (∫ y, ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))
        ∂elevatedNormalLaw θ σ t) =
      cov[fun y ↦ ‖θ - g y‖ ^ 2, fun y ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t));
        elevatedNormalLaw θ σ t] := by
  let Z : Euc n → ℝ := fun y ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))
  have hZ : MemLp Z 2 (elevatedNormalLaw θ σ t) := by
    have hrew : Z = fun y ↦ (σ ^ 2 * (1 + t))⁻¹ * ‖y - θ‖ ^ 2 := by ext y; dsimp [Z]; ring
    rw [hrew]; exact (memLp_two_norm_sub_sq_elevatedNormalLaw θ σ t).const_mul _
  have hsub : (fun y : Euc n ↦ ‖θ - g y‖ ^ 2 * (Z y - (n : ℝ))) =
      fun y ↦ ‖θ - g y‖ ^ 2 * Z y - ‖θ - g y‖ ^ 2 * (n : ℝ) := by ext y; ring
  rw [covariance_eq_sub hX hZ, integral_norm_sub_sq_div_elevatedNormalLaw θ hσ ht, hsub,
    integral_sub (f := fun y ↦ ‖θ - g y‖ ^ 2 * Z y) (hX.integrable_mul hZ)
      ((hX.integrable one_le_two).mul_const _),
    integral_mul_const]
  rfl

private lemma cov_div_eq_pearsonCorr {n : ℕ} {θ : Euc n} {σ t : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (ht : -1 < t)
    (hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t)) :
    (1 / (2 * (1 + t))) *
        cov[fun y ↦ ‖θ - g y‖ ^ 2, fun y ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t));
          elevatedNormalLaw θ σ t] =
      (Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
        ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
          (elevatedNormalLaw θ σ t) := by
  set μt := elevatedNormalLaw θ σ t
  let X : Euc n → ℝ := fun y ↦ ‖θ - g y‖ ^ 2
  let W : Euc n → ℝ := fun y ↦ ‖y - θ‖ ^ 2
  have h1t : 0 < 1 + t := by linarith
  have hZrew : (fun y : Euc n ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t))) =
      fun y ↦ (σ ^ 2 * (1 + t))⁻¹ * W y := by ext y; dsimp [W]; ring
  rw [hZrew, covariance_const_mul_right]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hW0 : W = 0 := by
      ext y; dsimp [W]; rw [Subsingleton.elim (y - θ) 0, norm_zero, zero_pow two_ne_zero]
    simp [hW0]
  · by_cases hVX : Var[X; μt] = 0
    · have hcs := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX
        (memLp_two_norm_sub_sq_elevatedNormalLaw θ σ t)
      rw [hVX, Real.sqrt_zero, zero_mul, abs_nonpos_iff] at hcs
      simp [X, W, hVX, hcs]
    · have hsX_ne : Real.sqrt (Var[X; μt]) ≠ 0 :=
        (Real.sqrt_pos.mpr ((variance_nonneg X μt).lt_of_ne' hVX)).ne'
      have hsN_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hc_pos : 0 < (1 + t) * σ ^ 2 := mul_pos h1t (sq_pos_of_ne_zero hσ)
      have hVW : Real.sqrt (Var[W; μt]) = Real.sqrt 2 * Real.sqrt n * ((1 + t) * σ ^ 2) := by
        rw [variance_norm_sub_sq_elevatedNormalLaw θ σ h1t.le,
          Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hc_pos.le]
      rw [ProbabilityTheory.pearsonCorr_def, hVW]
      change (1 / (2 * (1 + t))) * ((σ ^ 2 * (1 + t))⁻¹ * cov[X, W; μt]) =
        (Real.sqrt n / (Real.sqrt 2 * (1 + t))) * Real.sqrt (Var[X; μt]) *
          (cov[X, W; μt] /
            (Real.sqrt (Var[X; μt]) * (Real.sqrt 2 * Real.sqrt n * ((1 + t) * σ ^ 2))))
      field_simp [hsX_ne, hsN_ne, hs2_ne, h1t.ne', hσ]
      rw [Real.sq_sqrt zero_le_two]; ring

/-- First derivative of `t ↦ elevatedRisk θ σ t g` at `t ∈ [0, β)` in centered-product expectation
form under polynomial-weighted second moments of `g` at level `β`. -/
theorem hasDerivAt_elevatedRisk_eq_integral_mul {n : ℕ} {θ : Euc n} {σ β t : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (ht : t ∈ Set.Ico 0 β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    HasDerivAt (fun s ↦ elevatedRisk θ σ s g)
      ((1 / (2 * (1 + t))) *
        ∫ y, ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))
          ∂elevatedNormalLaw θ σ t) t := by
  have hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β) := by
    simpa using integrable_norm_sub_sq_elevatedNormalLaw hg_meas (hg 0 (by omega))
  have ht_oo : t ∈ Set.Ioo (-1) β := ⟨by linarith [ht.1], ht.2⟩
  simp_rw [elevatedRisk_def]
  exact (hasDerivAt_integral_elevatedNormalLaw hσ hf ht_oo).congr_deriv
    (leibniz_eq_centered_integral hσ ht_oo hf)

/-- First derivative of `t ↦ elevatedRisk θ σ t g` at `t ∈ [0, β)` in covariance form when
`y ↦ ‖θ - g y‖ ^ 2` is square-integrable at level `t`. -/
theorem hasDerivAt_elevatedRisk_eq_cov {n : ℕ} {θ : Euc n} {σ β t : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (ht : t ∈ Set.Ico 0 β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β))
    (hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t)) :
    HasDerivAt (fun s ↦ elevatedRisk θ σ s g)
      ((1 / (2 * (1 + t))) *
        cov[fun y ↦ ‖θ - g y‖ ^ 2, fun y ↦ ‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t));
          elevatedNormalLaw θ σ t]) t := by
  refine (hasDerivAt_elevatedRisk_eq_integral_mul hσ ht hg_meas hg).congr_deriv ?_
  rw [centered_integral_eq_cov hσ (by linarith [ht.1]) hX]

/-- First derivative of `t ↦ elevatedRisk θ σ t g` at `t ∈ [0, β)` in Pearson-correlation form
when `g ∈ L⁴(elevatedNormalLaw θ σ β)`. -/
theorem hasDerivAt_elevatedRisk_eq_pearsonCorr {n : ℕ} {θ : Euc n} {σ β t : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (ht : t ∈ Set.Ico 0 β)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    HasDerivAt (fun s ↦ elevatedRisk θ σ s g)
      ((Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
        ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
          (elevatedNormalLaw θ σ t)) t := by
  have hg2 : MemLp g 2 (elevatedNormalLaw θ σ β) := hg4.mono_exponent (by norm_num)
  have hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β) :=
    ((memLp_const θ).sub hg2).norm.integrable_sq
  have ht_oo : t ∈ Set.Ioo (-1) β := ⟨by linarith [ht.1], ht.2⟩
  have hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t) :=
    memLp_two_norm_sub_sq_of_memLp_four
      (memLp_elevatedNormalLaw_of_le (by norm_num) ENNReal.ofNat_ne_top ht_oo.1 ht_oo.2.le hg4)
  simp_rw [elevatedRisk_def]
  refine (hasDerivAt_integral_elevatedNormalLaw hσ hf ht_oo).congr_deriv ?_
  rw [leibniz_eq_centered_integral hσ ht_oo hf, centered_integral_eq_cov hσ ht_oo.1 hX,
    cov_div_eq_pearsonCorr hσ ht_oo.1 hX]

private lemma continuousOn_centered_deriv {n : ℕ} {θ : Euc n} {σ β α : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (hα : α ∈ Set.Ico 0 β)
    (hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β)) :
    ContinuousOn
      (fun t ↦ (1 / (2 * (1 + t))) *
        ∫ y, ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))
          ∂elevatedNormalLaw θ σ t)
      (Set.Icc 0 α) := by
  let β' := (α + β) / 2
  have hαβ' : α < β' := by dsimp [β']; linarith [hα.2]
  have hβ'β : β' < β := by dsimp [β']; linarith [hα.2]
  have hβ'gt : -1 < β' := by linarith [hα.1, hαβ']
  have hsub : Set.Icc 0 α ⊆ Set.Ioo (-1) β' :=
    fun t ht ↦ ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hαβ'⟩
  have hc1 := (contDiffOn_integral_elevatedNormalLaw_Ioo_top hβ'gt
    (integrable_elevatedNormalLaw_of_le hβ'gt hβ'β.le hf)).continuousOn.mono hsub
  have hc2 := (contDiffOn_integral_elevatedNormalLaw_Ioo_top hβ'gt
    (integrable_mul_norm_sub_pow_elevatedNormalLaw_of_lt hβ'gt hβ'β hf 2)).continuousOn.mono hsub
  have hrat1 : ContinuousOn (fun t : ℝ ↦ -(n : ℝ) / (2 * (1 + t))) (Set.Icc 0 α) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      fun _ ht ↦ by linarith [ht.1]
  have hrat2 : ContinuousOn (fun t : ℝ ↦ 1 / (2 * σ ^ 2 * (1 + t) ^ 2)) (Set.Icc 0 α) :=
    continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2))
      fun _ ht ↦ mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ))
        (pow_ne_zero 2 (by linarith [ht.1]))
  exact ((hrat1.mul hc1).add (hrat2.mul hc2)).congr fun t ht ↦
    (leibniz_eq_centered_integral hσ ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hα.2⟩ hf).symm

/-- Centered-product integral representation of the coupled-bootstrap bias
`elevatedRisk θ σ α g - risk θ σ g` (`α ∈ [0, β)`) under polynomial-weighted second moments of `g`
(`m ≤ 1`) at level `β`. -/
theorem elevatedRisk_sub_risk_eq_integral_mul {n : ℕ} {θ : Euc n} {σ β α : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (hα : α ∈ Set.Ico 0 β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    elevatedRisk θ σ α g - risk θ σ g =
      ∫ t in (0 : ℝ)..α, (1 / (2 * (1 + t))) *
        ∫ y, ‖θ - g y‖ ^ 2 * (‖y - θ‖ ^ 2 / (σ ^ 2 * (1 + t)) - (n : ℝ))
          ∂elevatedNormalLaw θ σ t := by
  have hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β) := by
    simpa using integrable_norm_sub_sq_elevatedNormalLaw hg_meas (hg 0 (by omega))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ elevatedRisk θ σ s g)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le hα.1] at ht
      exact hasDerivAt_elevatedRisk_eq_integral_mul hσ ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩ hg_meas hg)
    ((continuousOn_centered_deriv hσ hα hf).intervalIntegrable_of_Icc hα.1)
  rw [elevatedRisk_zero] at hftc
  exact hftc.symm

/-- Pearson-correlation integral representation of the coupled-bootstrap bias (`α ∈ [0, β)`) when
`g ∈ L⁴(elevatedNormalLaw θ σ β)`. Holds for all `n : ℕ` without positivity side conditions on `n`
or on the loss variance. -/
theorem elevatedRisk_sub_risk_eq_integral_pearsonCorr {n : ℕ} {θ : Euc n} {σ β α : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (hα : α ∈ Set.Ico 0 β)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    elevatedRisk θ σ α g - risk θ σ g =
      ∫ t in (0 : ℝ)..α, (Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
        ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
          (elevatedNormalLaw θ σ t) := by
  have hf : Integrable (fun y ↦ ‖θ - g y‖ ^ 2) (elevatedNormalLaw θ σ β) :=
    ((memLp_const θ).sub (hg4.mono_exponent (by norm_num))).norm.integrable_sq
  have hcont_corr : ContinuousOn
      (fun t ↦ (Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
        ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
          (elevatedNormalLaw θ σ t))
      (Set.Icc 0 α) :=
    (continuousOn_centered_deriv hσ hα hf).congr fun t ht ↦ by
      dsimp only
      have ht_lt : t < β := lt_of_le_of_lt ht.2 hα.2
      have hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t) :=
        memLp_two_norm_sub_sq_of_memLp_four (memLp_elevatedNormalLaw_of_le (by norm_num)
          ENNReal.ofNat_ne_top (by linarith [ht.1]) ht_lt.le hg4)
      rw [centered_integral_eq_cov hσ (by linarith [ht.1]) hX,
        cov_div_eq_pearsonCorr hσ (by linarith [ht.1]) hX]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ elevatedRisk θ σ s g)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le hα.1] at ht
      exact hasDerivAt_elevatedRisk_eq_pearsonCorr hσ ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩ hg4)
    (hcont_corr.intervalIntegrable_of_Icc hα.1)
  rw [elevatedRisk_zero] at hftc
  exact hftc.symm

/-- Counterexample showing that polynomial-weighted second moments
`∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m)) (elevatedNormalLaw θ σ β)` do not
imply finite fourth moment `Integrable (fun y ↦ ‖θ - g y‖ ^ 4)` (or `MemLp (‖θ - g ·‖ ^ 2) 2`) at
any `t ∈ [0, β)`: on `Euc 1` with `θ = 0`, `σ = 1`, `β = 1 / 2`, and
`g y = exp (7 * (y 0) ^ 2 / 48) • single 0 1`, `‖g y‖ ^ 2` is integrable against polynomial weights
under `N(0, 3 / 2)` while `‖θ - g y‖ ^ 4` diverges under `N(0, 1 + t)` for every `t ≥ 0`. -/
theorem exists_memLp_two_mul_not_memLp_four :
    ∃ (θ : Euc 1) (σ β : ℝ) (g : Euc 1 → Euc 1),
      σ ≠ 0 ∧ 0 < β ∧ Measurable g ∧
      (∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 2 * ‖y - θ‖ ^ (2 * m))
        (elevatedNormalLaw θ σ β)) ∧
      ∀ t ∈ Set.Ico 0 β,
        ¬ MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t) ∧
        ¬ Integrable (fun y ↦ ‖θ - g y‖ ^ 4) (elevatedNormalLaw θ σ t) := by
  let g : Euc 1 → Euc 1 := fun y ↦ Real.exp (7 * (y 0) ^ 2 / 48) • EuclideanSpace.single 0 1
  have hy0_cont : Continuous (fun y : Euc 1 ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hg_meas : Measurable g :=
    ((Real.continuous_exp.comp (((hy0_cont.pow 2).const_mul 7).div_const 48)).smul
      continuous_const).measurable
  have hnorm_e : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hnorm_g (y : Euc 1) : ‖g y‖ = Real.exp (7 * (y 0) ^ 2 / 48) := by
    dsimp [g]; rw [norm_smul, hnorm_e, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm_y_sq (y : Euc 1) : ‖y‖ ^ 2 = (y 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have heval0 : (stdGaussianPi 1).map (Function.eval 0) = gaussianReal 0 1 :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  refine ⟨0, 1, 1 / 2, g, one_ne_zero, by norm_num, hg_meas, ?_, ?_⟩
  · intro m _hm
    rw [← map_stdGaussianPi_eq_elevatedNormalLaw (0 : Euc 1) 1 (t := 1 / 2) (by norm_num),
      integrable_map_measure (by fun_prop : AEStronglyMeasurable
        (fun y : Euc 1 ↦ ‖g y‖ ^ 2 * ‖y - 0‖ ^ (2 * m)) _) (by fun_prop)]
    let h1 : ℝ → ℝ := fun x ↦ Real.exp (7 * x ^ 2 / 16) * ((3 / 2 : ℝ) * x ^ 2) ^ m
    have h1_meas : Measurable h1 := by fun_prop
    have hcomp_eq : ((fun y : Euc 1 ↦ ‖g y‖ ^ 2 * ‖y - 0‖ ^ (2 * m)) ∘
        fun z : Fin 1 → ℝ ↦ (0 : Euc 1) + Real.sqrt ((1 + 1 / 2) * 1 ^ 2) • WithLp.toLp 2 z) =
        h1 ∘ Function.eval 0 := by
      ext z; dsimp only [Function.comp_apply, h1]
      rw [zero_add, sub_zero, hnorm_g, pow_mul, hnorm_y_sq]
      have hz0 : (Real.sqrt ((1 + 1 / 2) * 1 ^ 2) • WithLp.toLp 2 z) 0 =
          Real.sqrt (3 / 2) * z 0 := by simp [PiLp.smul_apply]; norm_num
      rw [hz0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Real.exp_nat_mul]
      congr 2; ring
    rw [hcomp_eq, ← integrable_map_measure h1_meas.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable, heval0, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have hdom_g8 : Integrable (fun x : ℝ ↦ |x| ^ (2 * m)) (gaussianReal 0 8) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · exact (memLp_id_gaussianReal (2 * m : ℕ) (μ := 0) (v := 8)).integrable_norm_pow
          (by positivity)
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (8 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff (measurable_gaussianPDF 0 8)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hdom_g8
    refine (hdom_g8.const_mul ((3 / 2 : ℝ) ^ m * Real.sqrt 8)).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [h1]
    rw [gaussianPDF_def, gaussianPDF_def,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 8 x),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only
    rw [pow_mul, sq_abs, sub_zero, mul_pow, NNReal.coe_one, NNReal.coe_ofNat]
    have hsqrt : (Real.sqrt (2 * Real.pi * 8))⁻¹ * Real.sqrt 8 =
        (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
      have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      rw [show 2 * Real.pi * (8 : ℝ) = (2 * Real.pi * 1) * 8 by ring,
        Real.sqrt_mul (by positivity), mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    have hexp : Real.exp (-x ^ 2 / (2 * 8)) =
        Real.exp (7 * x ^ 2 / 16) * Real.exp (-x ^ 2 / (2 * 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (3 / 2 : ℝ) ^ m * Real.sqrt 8 *
          ((x ^ 2) ^ m * ((Real.sqrt (2 * Real.pi * 8))⁻¹ * Real.exp (-x ^ 2 / (2 * 8))))
        = ((Real.sqrt (2 * Real.pi * 8))⁻¹ * Real.sqrt 8) *
            ((3 / 2 : ℝ) ^ m * (x ^ 2) ^ m *
              (Real.exp (7 * x ^ 2 / 16) * Real.exp (-x ^ 2 / (2 * 1)))) := by
          rw [hexp]; ring
      _ = Real.exp (7 * x ^ 2 / 16) * ((3 / 2 : ℝ) ^ m * (x ^ 2) ^ m) *
            ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1))) := by
          rw [hsqrt]; ring
  · intro t ht
    have hnot_int : ¬ Integrable (fun y : Euc 1 ↦ ‖(0 : Euc 1) - g y‖ ^ 4)
        (elevatedNormalLaw 0 1 t) := by
      intro hint
      have h1t : 0 < 1 + t := by linarith [ht.1]
      rw [← map_stdGaussianPi_eq_elevatedNormalLaw (0 : Euc 1) 1 (t := t) h1t.le,
        integrable_map_measure (by fun_prop : AEStronglyMeasurable
          (fun y : Euc 1 ↦ ‖(0 : Euc 1) - g y‖ ^ 4) _) (by fun_prop)] at hint
      let h2 : ℝ → ℝ := fun x ↦ Real.exp (7 * (1 + t) * x ^ 2 / 12)
      have h2_meas : Measurable h2 := by fun_prop
      have hcomp_eq : ((fun y : Euc 1 ↦ ‖(0 : Euc 1) - g y‖ ^ 4) ∘
          fun z : Fin 1 → ℝ ↦ (0 : Euc 1) + Real.sqrt ((1 + t) * 1 ^ 2) • WithLp.toLp 2 z) =
          h2 ∘ Function.eval 0 := by
        ext z; dsimp only [Function.comp_apply, h2]
        rw [zero_sub, norm_neg, zero_add, hnorm_g]
        have hz0 : (Real.sqrt ((1 + t) * 1 ^ 2) • WithLp.toLp 2 z) 0 =
            Real.sqrt (1 + t) * z 0 := by simp [PiLp.smul_apply]
        rw [hz0, mul_pow, Real.sq_sqrt h1t.le, ← Real.exp_nat_mul]; congr 1; ring
      rw [hcomp_eq, ← integrable_map_measure h2_meas.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable, heval0, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hint
      let c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
      have hc0_pos : 0 < c0 := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hconst_int : Integrable (fun _ : ℝ ↦ c0) volume := by
        refine hint.mono' continuous_const.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        dsimp only [h2]
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
          gaussianPDFReal_def]
        dsimp only
        rw [Real.norm_of_nonneg hc0_pos.le]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hexp_ge : 1 ≤ Real.exp (7 * (1 + t) * x ^ 2 / 12) * Real.exp (-x ^ 2 / 2) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [ht.1, sq_nonneg x])
        calc
          c0 = c0 * 1 := (mul_one c0).symm
          _ ≤ c0 * (Real.exp (7 * (1 + t) * x ^ 2 / 12) * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge hc0_pos.le
          _ = Real.exp (7 * (1 + t) * x ^ 2 / 12) * (c0 * Real.exp (-x ^ 2 / 2)) := by ring
      rcases integrable_const_iff.mp hconst_int with hc0_eq | _
      · exact hc0_pos.ne' hc0_eq
      · exact (measure_lt_top (μ := (volume : Measure ℝ)) Set.univ).ne Real.volume_univ
    exact ⟨fun hmem ↦ hnot_int (hmem.integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by dsimp [Pi.pow_apply]; ring)), hnot_int⟩

private lemma abs_elevatedRisk_sub_risk_le_of_sqrt_var_le {n : ℕ} {θ : Euc n} {σ β α M : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (hα : α ∈ Set.Ico 0 β) (hM : 0 ≤ M)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hvar : ∀ t ∈ Set.Icc 0 α,
      Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) ≤ M) :
    |elevatedRisk θ σ α g - risk θ σ g| ≤ (Real.sqrt n * α / Real.sqrt 2) * M := by
  rw [elevatedRisk_sub_risk_eq_integral_pearsonCorr hσ hα hg4]
  let B := (Real.sqrt n / Real.sqrt 2) * M
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := α) (C := B)
    (f := fun t ↦ (Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
      Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
      ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
        (elevatedNormalLaw θ σ t))
    fun t ht ↦ by
      rw [Set.uIoc_of_le hα.1] at ht
      have ht_lt : t < β := lt_of_le_of_lt ht.2 hα.2
      have hX : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ t) :=
        memLp_two_norm_sub_sq_of_memLp_four (memLp_elevatedNormalLaw_of_le (by norm_num)
          ENNReal.ofNat_ne_top (by linarith [ht.1]) ht_lt.le hg4)
      have hcorr := ProbabilityTheory.abs_pearsonCorr_le_one hX
        (memLp_two_norm_sub_sq_elevatedNormalLaw θ σ t)
      have hfrac : Real.sqrt n / (Real.sqrt 2 * (1 + t)) ≤ Real.sqrt n / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg n) (Real.sqrt_pos.mpr zero_lt_two)
          (by nlinarith [ht.1, Real.sqrt_nonneg 2])
      have hden_nn : 0 ≤ Real.sqrt 2 * (1 + t) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_nn),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        (Real.sqrt n / (Real.sqrt 2 * (1 + t))) *
            Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) *
            |ProbabilityTheory.pearsonCorr (fun y ↦ ‖θ - g y‖ ^ 2) (fun y ↦ ‖y - θ‖ ^ 2)
              (elevatedNormalLaw θ σ t)|
          ≤ (Real.sqrt n / Real.sqrt 2) * M * 1 :=
            mul_le_mul (mul_le_mul hfrac (hvar t ⟨ht.1.le, ht.2⟩) (Real.sqrt_nonneg _)
              (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hcorr (abs_nonneg _)
              (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM)
        _ = B := mul_one B
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hα.1] at hbd
  exact hbd.trans_eq (by dsimp [B]; ring)

/-- Monotone-variance linear upper bound on coupled-bootstrap bias: when
`t ↦ Var[‖θ - g ·‖ ^ 2; elevatedNormalLaw θ σ t]` is monotone on `[0, α]`, the absolute bias is at
most `(√n * α / √2) * √Var[‖θ - g ·‖ ^ 2; elevatedNormalLaw θ σ α]`. -/
theorem abs_elevatedRisk_sub_risk_le_of_monotoneOn {n : ℕ} {θ : Euc n} {σ β α : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (hα : α ∈ Set.Ico 0 β)
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hmono : MonotoneOn
      (fun t ↦ Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]) (Set.Icc 0 α)) :
    |elevatedRisk θ σ α g - risk θ σ g| ≤
      (Real.sqrt n * α / Real.sqrt 2) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ α]) :=
  abs_elevatedRisk_sub_risk_le_of_sqrt_var_le hσ hα (Real.sqrt_nonneg _) hg4
    fun _ ht ↦ Real.sqrt_le_sqrt (hmono ht ⟨hα.1, le_rfl⟩ ht.2)

private lemma contDiffOn_variance_Ioo {n : ℕ} {θ : Euc n} {σ β : ℝ} {g : Euc n → Euc n}
    (hβ : -1 < β) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t])
      (Set.Ioo (-1) β) := by
  have hXβ : MemLp (fun y ↦ ‖θ - g y‖ ^ 2) 2 (elevatedNormalLaw θ σ β) :=
    memLp_two_norm_sub_sq_of_memLp_four hg4
  have hc_sq := contDiffOn_integral_elevatedNormalLaw_Ioo_top hβ hXβ.integrable_sq
  have hc_mean := contDiffOn_integral_elevatedNormalLaw_Ioo_top hβ (hXβ.integrable one_le_two)
  refine (hc_sq.sub (hc_mean.pow 2)).congr fun t ht ↦ ?_
  exact variance_eq_sub (memLp_two_norm_sub_sq_of_memLp_four
    (memLp_elevatedNormalLaw_of_le (by norm_num) ENNReal.ofNat_ne_top ht.1 ht.2.le hg4))

/-- Smoothness (`C^∞`) of the squared-error variance
`t ↦ Var[‖θ - g ·‖ ^ 2; elevatedNormalLaw θ σ t]` on `[0, β)` under polynomial-weighted fourth
moments of `g` at level `β`. -/
theorem contDiffOn_variance_norm_sub_sq_elevatedNormalLaw {n : ℕ} {θ : Euc n} {σ β : ℝ}
    {g : Euc n → Euc n} (hβ : 0 < β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 4 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t])
      (Set.Ico 0 β) := by
  have hg4 := memLp_four_of_integrable_pow_four hg_meas (by simpa using hg 0 (by omega))
  exact (contDiffOn_variance_Ioo (by linarith) hg4).mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Local Taylor upper bound on coupled-bootstrap bias: under polynomial-weighted fourth-moment
integrability at `β > 0`, for every compact subinterval `[0, δ]` (`δ ∈ (0, β)`), there exists a
constant `C > 0` such that for all `α ∈ [0, δ]`, `|elevatedRisk θ σ α g - risk θ σ g|` is bounded
by `(√n * α / √2) * √Var[‖θ - g ·‖ ^ 2; normalMeansLaw θ σ] + C * α ^ (3 / 2)`. -/
theorem exists_abs_elevatedRisk_sub_risk_le_add_rpow {n : ℕ} {θ : Euc n} {σ β : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (hβ : 0 < β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 4 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    ∀ δ ∈ Set.Ioo 0 β, ∃ C > 0, ∀ α ∈ Set.Icc 0 δ,
      |elevatedRisk θ σ α g - risk θ σ g| ≤
        (Real.sqrt n * α / Real.sqrt 2) *
          Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) +
          C * α ^ ((3 : ℝ) / 2) := by
  have hg4 := memLp_four_of_integrable_pow_four hg_meas (by simpa using hg 0 (by omega))
  let V : ℝ → ℝ := fun t ↦ Var[fun y ↦ ‖θ - g y‖ ^ 2; elevatedNormalLaw θ σ t]
  have hV_c1 : ContDiffOn ℝ 1 V (Set.Ioo (-1) β) :=
    (contDiffOn_variance_Ioo (by linarith) hg4).of_le (by simp)
  intro δ hδ
  have hsub : Set.Icc 0 δ ⊆ Set.Ioo (-1) β :=
    fun t ht ↦ ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hδ.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hV_c1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)
  let L := max M 0
  have hL_nn : 0 ≤ L := le_max_right M 0
  have hdiff_on : ∀ t ∈ Set.Icc 0 δ, DifferentiableAt ℝ V t := fun t ht ↦
    ((hV_c1 t (hsub ht)).differentiableWithinAt one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))
  have hV_lip : ∀ t ∈ Set.Icc 0 δ, V t ≤ V 0 + L * t := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on
      (fun s hs ↦ (hM s hs).trans (le_max_left M 0)) (convex_Icc 0 δ) ⟨le_rfl, hδ.1.le⟩ ht
    rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    linarith [(abs_le.mp hmvt).2]
  let C : ℝ := (Real.sqrt n / Real.sqrt 2) * Real.sqrt L + 1
  refine ⟨C, by positivity, fun α hα ↦ ?_⟩
  have hsqrt_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    exact Real.sqrt_le_sqrt
      (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b])
  have hstep := abs_elevatedRisk_sub_risk_le_of_sqrt_var_le hσ ⟨hα.1, lt_of_le_of_lt hα.2 hδ.2⟩
    (M := Real.sqrt (V 0) + Real.sqrt L * Real.sqrt α) (by positivity) hg4 fun t ht ↦ by
      calc
        Real.sqrt (V t) ≤ Real.sqrt (V 0 + L * t) :=
          Real.sqrt_le_sqrt (hV_lip t ⟨ht.1, ht.2.trans hα.2⟩)
        _ ≤ Real.sqrt (V 0) + Real.sqrt (L * t) :=
          hsqrt_add _ _ (variance_nonneg _ _) (mul_nonneg hL_nn ht.1)
        _ = Real.sqrt (V 0) + Real.sqrt L * Real.sqrt t := by rw [Real.sqrt_mul hL_nn]
        _ ≤ Real.sqrt (V 0) + Real.sqrt L * Real.sqrt α :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
            (Real.sqrt_nonneg L))
  have hrpow : α * Real.sqrt α = α ^ ((3 : ℝ) / 2) := by
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · simp
    · rw [Real.sqrt_eq_rpow, show α * α ^ ((1 : ℝ) / 2) = α ^ (1 : ℝ) * α ^ ((1 : ℝ) / 2) by
        rw [Real.rpow_one], ← Real.rpow_add hα_pos]
      norm_num
  have hV0 : V 0 = Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ] := by
    dsimp [V]; rw [elevatedNormalLaw_zero]
  have hrpow_nn : 0 ≤ α ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hα.1 _
  calc
    |elevatedRisk θ σ α g - risk θ σ g|
      ≤ (Real.sqrt n * α / Real.sqrt 2) * (Real.sqrt (V 0) + Real.sqrt L * Real.sqrt α) := hstep
    _ = (Real.sqrt n * α / Real.sqrt 2) *
          Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) +
          ((Real.sqrt n / Real.sqrt 2) * Real.sqrt L) * α ^ ((3 : ℝ) / 2) := by
        rw [← hV0, ← hrpow]; ring
    _ ≤ (Real.sqrt n * α / Real.sqrt 2) *
          Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) +
          C * α ^ ((3 : ℝ) / 2) := by dsimp [C]; linarith

/-- Asymptotic `IsBigO` bound at `𝓝[≥] 0`: under polynomial-weighted fourth-moment integrability at
`β > 0`, the positive excess of `|elevatedRisk θ σ α g - risk θ σ g|` above
`(√n * α / √2) * √Var[‖θ - g ·‖ ^ 2; normalMeansLaw θ σ]` is `O(α ^ (3 / 2))`. -/
theorem isBigO_abs_elevatedRisk_sub_risk {n : ℕ} {θ : Euc n} {σ β : ℝ} {g : Euc n → Euc n}
    (hσ : σ ≠ 0) (hβ : 0 < β) (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 4 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    (fun α ↦ max 0 (|elevatedRisk θ σ α g - risk θ σ g| -
      (Real.sqrt n * α / Real.sqrt 2) *
        Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]))) =O[𝓝[≥] (0 : ℝ)]
      (fun α ↦ α ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_elevatedRisk_sub_risk_le_add_rpow hσ hβ hg_meas hg
    (β / 2) ⟨by linarith, by linarith⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Icc_mem_nhdsGE (by linarith : (0 : ℝ) < β / 2)] with α hα
  have h1 := hbd α hα
  have hrpow_nn : 0 ≤ α ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hα.1 _
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg hrpow_nn]
  exact max_le (mul_nonneg hC.le hrpow_nn) (by linarith)

/-! ### 4. Relative bias, fourth-moment comparison, and orthogonal-projection smoothers -/

/-- Exact fourth-moment decomposition of squared estimation error under `normalMeansLaw θ σ`,
relating the fourth moment to `Var[‖θ - g ·‖ ^ 2]` plus `(risk θ σ g) ^ 2`. -/
theorem integral_norm_sub_pow_four_eq_variance_add_risk_sq {n : ℕ} (θ : Euc n) (σ : ℝ)
    {g : Euc n → Euc n} (hg : MemLp g 4 (normalMeansLaw θ σ)) :
    ∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ =
      Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ] + (risk θ σ g) ^ 2 := by
  have hv := variance_eq_sub (memLp_two_norm_sub_sq_of_memLp_four (θ := θ) hg)
  have h4 : (∫ y, ((fun z ↦ ‖θ - g z‖ ^ 2) ^ 2) y ∂normalMeansLaw θ σ) =
      ∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [Pi.pow_apply]; ring)
  rw [h4, ← risk_def] at hv
  linarith

/-- Fourth-moment upper bounds on standard deviation and quadratic risk: for any
`g ∈ L⁴(normalMeansLaw θ σ)`, both `√Var[‖θ - g ·‖ ^ 2]` and `risk θ σ g` are bounded above by
`√(∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ)`. -/
theorem sqrt_variance_le_sqrt_fourthMoment_and_risk_le {n : ℕ} (θ : Euc n) (σ : ℝ)
    {g : Euc n → Euc n} (hg : MemLp g 4 (normalMeansLaw θ σ)) :
    Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) ≤
        Real.sqrt (∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ) ∧
      risk θ σ g ≤ Real.sqrt (∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ) := by
  have hid := integral_norm_sub_pow_four_eq_variance_add_risk_sq θ σ hg
  have hvar_nn : 0 ≤ Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ] := variance_nonneg _ _
  have hrisk_nn : 0 ≤ risk θ σ g := by rw [risk_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨Real.sqrt_le_sqrt (by linarith [sq_nonneg (risk θ σ g)]), ?_⟩
  rw [← Real.sqrt_sq hrisk_nn]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Counterexample showing that neither `√(∫ y, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ)` nor
`√Var[‖θ - g ·‖ ^ 2; normalMeansLaw θ σ]` is bounded above by `risk θ σ g` in general: on `Euc 1`
with `θ = 0`, `σ = 1`, and `g = id`, `risk 0 1 id = 1`, `√Var[‖0 - id ·‖ ^ 2] = √2`, and
`√(∫ y, ‖0 - id y‖ ^ 4) = √3`. -/
theorem exists_risk_lt_sqrt_fourthMoment :
    ∃ (θ : Euc 1) (σ : ℝ) (g : Euc 1 → Euc 1),
      σ ≠ 0 ∧ Measurable g ∧ MemLp g 4 (normalMeansLaw θ σ) ∧
      risk θ σ g = 1 ∧
      Real.sqrt (Var[fun y : Euc 1 ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) = Real.sqrt 2 ∧
      Real.sqrt (∫ y : Euc 1, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ) = Real.sqrt 3 ∧
      risk θ σ g < Real.sqrt (Var[fun y : Euc 1 ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) ∧
      Real.sqrt (Var[fun y : Euc 1 ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) <
        Real.sqrt (∫ y : Euc 1, ‖θ - g y‖ ^ 4 ∂normalMeansLaw θ σ) := by
  have hid4 : MemLp (id : Euc 1 → Euc 1) 4 (normalMeansLaw 0 1) := by
    simpa using IsGaussian.memLp_id (normalMeansLaw (0 : Euc 1) 1) (4 : ℕ)
      (ENNReal.natCast_ne_top 4)
  have hsymm : (fun y : Euc 1 ↦ ‖(0 : Euc 1) - y‖ ^ 2) = fun y ↦ ‖y - 0‖ ^ 2 := by
    ext y; rw [zero_sub, sub_zero, norm_neg]
  have hrisk : risk (0 : Euc 1) 1 id = 1 := by
    rw [risk_def]; dsimp only [id_eq]
    rw [hsymm, ← elevatedNormalLaw_zero, integral_norm_sub_sq_elevatedNormalLaw 0 1 (by norm_num)]
    norm_num
  have hvar : Var[fun y : Euc 1 ↦ ‖(0 : Euc 1) - y‖ ^ 2; normalMeansLaw 0 1] = 2 := by
    rw [hsymm, ← elevatedNormalLaw_zero, variance_norm_sub_sq_elevatedNormalLaw 0 1 (by norm_num)]
    norm_num
  have hmom4 : ∫ y : Euc 1, ‖(0 : Euc 1) - y‖ ^ 4 ∂normalMeansLaw 0 1 = 3 := by
    have h := integral_norm_sub_pow_four_eq_variance_add_risk_sq (0 : Euc 1) 1 hid4
    dsimp only [id_eq] at h; rw [h, hvar, hrisk]; norm_num
  refine ⟨0, 1, id, one_ne_zero, measurable_id, hid4, hrisk, ?_, ?_, ?_, ?_⟩
  · dsimp only [id_eq]; rw [hvar]
  · dsimp only [id_eq]; rw [hmom4]
  · dsimp only [id_eq]; rw [hrisk, hvar]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · dsimp only [id_eq]; rw [hvar, hmom4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Local relative-bias upper bound when `0 < risk θ σ g`: on every compact subinterval `[0, δ]`
(`δ ∈ (0, β)`), `|elevatedRisk θ σ α g - risk θ σ g| / risk θ σ g` is bounded by
`(√n * α / √2) * (√Var[‖θ - g ·‖ ^ 2; normalMeansLaw θ σ] / risk θ σ g) + C * α ^ (3 / 2)`. -/
theorem exists_abs_elevatedRisk_sub_risk_div_risk_le {n : ℕ} {θ : Euc n} {σ β : ℝ}
    {g : Euc n → Euc n} (hσ : σ ≠ 0) (hβ : 0 < β) (hrisk : 0 < risk θ σ g)
    (hg_meas : Measurable g)
    (hg : ∀ m ≤ 1, Integrable (fun y ↦ ‖g y‖ ^ 4 * ‖y - θ‖ ^ (2 * m))
      (elevatedNormalLaw θ σ β)) :
    ∀ δ ∈ Set.Ioo 0 β, ∃ C > 0, ∀ α ∈ Set.Icc 0 δ,
      |elevatedRisk θ σ α g - risk θ σ g| / risk θ σ g ≤
        (Real.sqrt n * α / Real.sqrt 2) *
          (Real.sqrt (Var[fun y ↦ ‖θ - g y‖ ^ 2; normalMeansLaw θ σ]) / risk θ σ g) +
          C * α ^ ((3 : ℝ) / 2) := by
  intro δ hδ
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_elevatedRisk_sub_risk_le_add_rpow hσ hβ hg_meas hg δ hδ
  refine ⟨C₀ / risk θ σ g, div_pos hC₀ hrisk, fun α hα ↦ ?_⟩
  exact (div_le_div_of_nonneg_right (hbd α hα) hrisk.le).trans_eq (by ring)

/-- Predicate characterizing an orthogonal-projection matrix `S ∈ ℝ^{n × n}`: symmetric
(`S.IsHermitian`) and idempotent (`S * S = S`). -/
def IsOrthProjMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.IsHermitian ∧ S * S = S

/-- Definitional equality for `IsOrthProjMatrix`. -/
theorem isOrthProjMatrix_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsOrthProjMatrix S = (S.IsHermitian ∧ S * S = S) := by rfl

/-- Characterization of `IsOrthProjMatrix` by symmetry and idempotence. -/
@[grind =]
theorem isOrthProjMatrix_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsOrthProjMatrix S ↔ S.IsHermitian ∧ S * S = S := by rfl

/-- The zero matrix is an orthogonal projection matrix. -/
theorem isOrthProjMatrix_zero (n : ℕ) : IsOrthProjMatrix (0 : Matrix (Fin n) (Fin n) ℝ) :=
  isOrthProjMatrix_iff.mpr ⟨Matrix.isHermitian_zero, mul_zero 0⟩

/-- The identity matrix is an orthogonal projection matrix. -/
theorem isOrthProjMatrix_one (n : ℕ) : IsOrthProjMatrix (1 : Matrix (Fin n) (Fin n) ℝ) :=
  isOrthProjMatrix_iff.mpr ⟨Matrix.isHermitian_one, mul_one 1⟩

/-- Complement of an orthogonal projection matrix: `1 - S` is an orthogonal projection whenever `S`
is. -/
theorem IsOrthProjMatrix.one_sub {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsOrthProjMatrix S) : IsOrthProjMatrix (1 - S) := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  refine isOrthProjMatrix_iff.mpr ⟨Matrix.isHermitian_one.sub hH, ?_⟩
  rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]

private lemma eigenvalues_sq_eq_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hH : S.IsHermitian) (hidem : S * S = S) (i : Fin n) :
    (hH.eigenvalues i) ^ 2 = hH.eigenvalues i := by
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star hH.eigenvectorUnitary)
  have hdiag : φ S = Matrix.diagonal hH.eigenvalues := by
    simpa [φ] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hsq : Matrix.diagonal hH.eigenvalues * Matrix.diagonal hH.eigenvalues =
      Matrix.diagonal hH.eigenvalues := by rw [← hdiag, ← map_mul, hidem]
  simpa [sq, Matrix.diagonal_mul_diagonal] using congrFun (congrArg Matrix.diag hsq) i

/-- For any orthogonal-projection matrix `S`, `S.trace = (S.rank : ℝ)`. -/
theorem IsOrthProjMatrix.trace_eq_rank {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsOrthProjMatrix S) : S.trace = (S.rank : ℝ) := by
  classical
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have heig (i : Fin n) : (hH.eigenvalues i : ℝ) = if hH.eigenvalues i ≠ 0 then 1 else 0 := by
    have hsq := eigenvalues_sq_eq_self hH hidem i
    split_ifs with hne
    · rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by
        linarith) with h0 | h1
      · exact absurd h0 hne
      · exact sub_eq_zero.mp h1
    · push Not at hne; exact hne
  exact (Finset.sum_congr rfl fun i _ ↦ by simpa using heig i).trans
    (Finset.sum_boole (R := ℝ) (fun i ↦ hH.eigenvalues i ≠ 0) Finset.univ)

/-- Pointwise Pythagorean decomposition for an orthogonal-projection smoother: because
`(I - S)θ ⊥ S(y - θ)` identically for every `θ, y ∈ ℝ^n`,
`‖θ - S.toEuclideanLin y‖ ^ 2 = ‖θ - S.toEuclideanLin θ‖ ^ 2 + ‖S.toEuclideanLin (y - θ)‖ ^ 2`. -/
theorem norm_sub_orthProj_sq_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsOrthProjMatrix S) (θ y : Euc n) :
    ‖θ - S.toEuclideanLin y‖ ^ 2 =
      ‖θ - S.toEuclideanLin θ‖ ^ 2 + ‖S.toEuclideanLin (y - θ)‖ ^ 2 := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  let u : Euc n := θ - S.toEuclideanLin θ
  let w : Euc n := S.toEuclideanLin (y - θ)
  have hsplit : θ - S.toEuclideanLin y = u - w := by dsimp [u, w]; rw [map_sub]; abel
  have hS_tr : S.transpose = S := by simpa using hH.eq
  have horth : ⟪u, w⟫ = 0 := by
    have hdot : ⟪u, w⟫ = dotProduct u.ofLp (S *ᵥ (y - θ).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hker : S.transpose *ᵥ u.ofLp = 0 := by
      have hu_lp : u.ofLp = θ.ofLp - S *ᵥ θ.ofLp := rfl
      rw [hS_tr, hu_lp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidem, sub_self]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hker, zero_dotProduct]
  rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero]

/-- Exact quadratic risk of an orthogonal-projection smoother `g(y) = Sy` for arbitrary `θ : Euc n`:
`risk θ σ (fun y ↦ S.toEuclideanLin y) = ‖θ - S.toEuclideanLin θ‖ ^ 2 + S.rank * σ ^ 2`. -/
theorem risk_orthProj {n : ℕ} (θ : Euc n) (σ : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsOrthProjMatrix S) :
    risk θ σ (fun y ↦ S.toEuclideanLin y) =
      ‖θ - S.toEuclideanLin θ‖ ^ 2 + (S.rank : ℝ) * σ ^ 2 := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  have hS_tr : S.transpose = S := by simpa using hH.eq
  rw [← elevatedRisk_zero, elevatedRisk_linear θ σ (by norm_num) S, hS_tr, hidem,
    hS.trace_eq_rank]
  ring

/-- Exact coupled-bootstrap bias `elevatedRisk θ σ α g - risk θ σ g = α * S.rank * σ ^ 2` for any
orthogonal-projection smoother `g(y) = Sy` (`0 ≤ 1 + α`) and arbitrary `θ : Euc n`. -/
theorem elevatedRisk_sub_risk_orthProj {n : ℕ} (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ 1 + α)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsOrthProjMatrix S) :
    elevatedRisk θ σ α (fun y ↦ S.toEuclideanLin y) - risk θ σ (fun y ↦ S.toEuclideanLin y) =
      α * (S.rank : ℝ) * σ ^ 2 := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  have hS_tr : S.transpose = S := by simpa using hH.eq
  rw [elevatedRisk_linear θ σ hα S, risk_orthProj θ σ hS, hS_tr, hidem, hS.trace_eq_rank]
  ring

private lemma spectral_quad_orthProj {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hH : S.IsHermitian) (hidem : S * S = S) (v : Euc n) :
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    ‖S.toEuclideanLin v‖ ^ 2 =
        (∑ i : Fin n, hH.eigenvalues i * ((U.transpose.toEuclideanLin v) i) ^ 2) ∧
      ‖v‖ ^ 2 = ∑ i : Fin n, 1 * ((U.transpose.toEuclideanLin v) i) ^ 2 := by
  intro U
  have hU_mul_tr : U * U.transpose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec_v : S *ᵥ v.ofLp = (U * (Matrix.diagonal hH.eigenvalues * U.transpose)) *ᵥ v.ofLp := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hspec : S = U * Matrix.diagonal hH.eigenvalues * U.transpose := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h
    exact congrArg (· *ᵥ v.ofLp) (hspec.trans (Matrix.mul_assoc _ _ _))
  have hS_tr : S.transpose = S := by simpa using hH.eq
  have hnorm_dot (w : Euc n) : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  constructor
  · rw [hnorm_dot, show (S.toEuclideanLin v).ofLp = S *ᵥ v.ofLp from rfl,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hS_tr, hidem,
      dotProduct_comm, hspec_v, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_diagonal, Matrix.toLpLin_apply, sq]; ring
  · calc
      ‖v‖ ^ 2 = dotProduct v.ofLp ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp) := by
        rw [Matrix.one_mulVec, ← hnorm_dot]
      _ = dotProduct v.ofLp ((U * U.transpose) *ᵥ v.ofLp) := by rw [hU_mul_tr]
      _ = dotProduct (U.transpose *ᵥ v.ofLp) (U.transpose *ᵥ v.ofLp) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin n, 1 * ((U.transpose.toEuclideanLin v) i) ^ 2 := by
        rw [dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, sq]

private lemma cov_orthogonal_quad_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.transpose * U = 1)
    (w₁ w₂ : Fin n → ℝ) :
    cov[fun y : Euc n ↦ ∑ i : Fin n, w₁ i * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2,
        fun y : Euc n ↦ ∑ i : Fin n, w₂ i * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2;
        elevatedNormalLaw θ σ t] =
      2 * (∑ i : Fin n, w₁ i * w₂ i) * ((1 + t) * σ ^ 2) ^ 2 := by
  have hc : 0 ≤ (1 + t) * σ ^ 2 := mul_nonneg ht (sq_nonneg σ)
  let Ψ : Euc n → Euc n := fun y ↦ U.transpose.toEuclideanLin (y - θ)
  let q₁ : Euc n → ℝ := fun w ↦ ∑ i : Fin n, w₁ i * (w i) ^ 2
  let q₂ : Euc n → ℝ := fun w ↦ ∑ i : Fin n, w₂ i * (w i) ^ 2
  have hΨ_meas : Measurable Ψ :=
    U.transpose.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (continuous_id.sub continuous_const).measurable
  have hq₁_meas : Measurable q₁ := Finset.measurable_sum _ fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.pow_const 2).const_mul _)
  have hq₂_meas : Measurable q₂ := Finset.measurable_sum _ fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.pow_const 2).const_mul _)
  have hmapΨ : (elevatedNormalLaw θ σ t).map Ψ = elevatedNormalLaw 0 σ t := by
    have hfun : Ψ = fun y ↦ U.transpose.toEuclideanLin y + (-U.transpose.toEuclideanLin θ) := by
      funext y; dsimp [Ψ]; rw [map_sub, sub_eq_add_neg]
    rw [hfun, elevatedNormalLaw_def θ σ t, elevatedNormalLaw_def 0 σ t,
      TauCeti.Probability.map_affine_multivariateGaussian θ (Matrix.PosSemidef.one.smul hc)
        U.transpose (-U.transpose.toEuclideanLin θ),
      add_neg_cancel, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_transpose,
      hU]
  set Φ₀ : (Fin n → ℝ) → Euc n :=
    fun z ↦ (0 : Euc n) + Real.sqrt ((1 + t) * σ ^ 2) • WithLp.toLp 2 z
  have hΦ₀_meas : Measurable Φ₀ := by fun_prop
  change cov[q₁ ∘ Ψ, q₂ ∘ Ψ; elevatedNormalLaw θ σ t] = _
  rw [← covariance_map hq₁_meas.aestronglyMeasurable hq₂_meas.aestronglyMeasurable
      hΨ_meas.aemeasurable, hmapΨ, ← map_stdGaussianPi_eq_elevatedNormalLaw 0 σ ht,
    covariance_map hq₁_meas.aestronglyMeasurable hq₂_meas.aestronglyMeasurable
      hΦ₀_meas.aemeasurable]
  have hqΦ (w : Fin n → ℝ) : (fun x : Euc n ↦ ∑ i : Fin n, w i * (x i) ^ 2) ∘ Φ₀ =
      fun z : Fin n → ℝ ↦ ∑ i : Fin n, (w i * ((1 + t) * σ ^ 2)) * (z i) ^ 2 := by
    ext z; dsimp only [Function.comp_apply, Φ₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc]
    ring
  rw [hqΦ w₁, hqΦ w₂, cov_weighted_sum_sq_stdGaussianPi]
  have hsum : (∑ i : Fin n, w₁ i * ((1 + t) * σ ^ 2) * (w₂ i * ((1 + t) * σ ^ 2))) =
      (∑ i : Fin n, w₁ i * w₂ i) * ((1 + t) * σ ^ 2) ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Exact covariance between `‖θ - S.toEuclideanLin y‖ ^ 2` and `‖y - θ‖ ^ 2` under
`elevatedNormalLaw θ σ t` (`0 ≤ 1 + t`) for any orthogonal projection `S` and arbitrary
`θ : Euc n`. -/
theorem cov_norm_sub_sq_orthProj_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsOrthProjMatrix S) :
    cov[fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2, fun y ↦ ‖y - θ‖ ^ 2;
        elevatedNormalLaw θ σ t] =
      2 * (S.rank : ℝ) * ((1 + t) * σ ^ 2) ^ 2 := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hSn_L2 : MemLp (fun y : Euc n ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2) 2
      (elevatedNormalLaw θ σ t) := by
    have hL4 := S.toEuclideanLin.toContinuousLinearMap.comp_memLp'
      ((IsGaussian.memLp_id (elevatedNormalLaw θ σ t) (4 : ℕ)
        (ENNReal.natCast_ne_top 4)).sub (memLp_const θ))
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2
      ((hL4.integrable_norm_pow (by positivity)).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq,
            LinearMap.coe_toContinuousLinearMap']; ring))
  have hshift : (fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2) =
      fun y ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2 + ‖θ - S.toEuclideanLin θ‖ ^ 2 := by
    ext y; rw [norm_sub_orthProj_sq_eq hS θ y, add_comm]
  have h1 : (fun y : Euc n ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2) =
      fun y ↦ ∑ i : Fin n, hH.eigenvalues i * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2 := by
    ext y; exact (spectral_quad_orthProj hH hidem (y - θ)).1
  have h2 : (fun y : Euc n ↦ ‖y - θ‖ ^ 2) =
      fun y ↦ ∑ i : Fin n, 1 * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2 := by
    ext y; exact (spectral_quad_orthProj hH hidem (y - θ)).2
  rw [hshift, covariance_add_const_left (hSn_L2.integrable one_le_two), h1, h2,
    cov_orthogonal_quad_elevatedNormalLaw θ σ ht hU]
  have htrace : S.trace = ∑ i : Fin n, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have htr : (∑ i : Fin n, hH.eigenvalues i * 1) = (S.rank : ℝ) := by
    simp only [mul_one]; rw [← htrace, hS.trace_eq_rank]
  rw [htr]

/-- Exact variance of `‖θ - S.toEuclideanLin y‖ ^ 2` under `elevatedNormalLaw θ σ t` (`0 ≤ 1 + t`)
for any orthogonal projection `S` and arbitrary `θ : Euc n`:
`Var[‖θ - S ·‖ ^ 2; elevatedNormalLaw θ σ t] = 2 * S.rank * ((1 + t) * σ ^ 2) ^ 2`. -/
theorem variance_norm_sub_sq_orthProj_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ}
    (ht : 0 ≤ 1 + t) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsOrthProjMatrix S) :
    Var[fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2; elevatedNormalLaw θ σ t] =
      2 * (S.rank : ℝ) * ((1 + t) * σ ^ 2) ^ 2 := by
  obtain ⟨hH, hidem⟩ := isOrthProjMatrix_iff.mp hS
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hSn_meas : Measurable (fun y : Euc n ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2) :=
    ((S.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (continuous_id.sub continuous_const).measurable).norm).pow_const 2
  have hshift : (fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2) =
      fun y ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2 + ‖θ - S.toEuclideanLin θ‖ ^ 2 := by
    ext y; rw [norm_sub_orthProj_sq_eq hS θ y, add_comm]
  have h1 : (fun y : Euc n ↦ ‖S.toEuclideanLin (y - θ)‖ ^ 2) =
      fun y ↦ ∑ i : Fin n, hH.eigenvalues i * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2 := by
    ext y; exact (spectral_quad_orthProj hH hidem (y - θ)).1
  have hq_meas : AEMeasurable
      (fun y : Euc n ↦ ∑ i : Fin n, hH.eigenvalues i * ((U.transpose.toEuclideanLin (y - θ)) i) ^ 2)
      (elevatedNormalLaw θ σ t) := by rw [← h1]; exact hSn_meas.aemeasurable
  rw [hshift, variance_add_const hSn_meas.aestronglyMeasurable, h1, ← covariance_self hq_meas,
    cov_orthogonal_quad_elevatedNormalLaw θ σ ht hU]
  have htrace : S.trace = ∑ i : Fin n, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  have htr : (∑ i : Fin n, hH.eigenvalues i * hH.eigenvalues i) = (S.rank : ℝ) := by
    have hsq_sum : (∑ i : Fin n, hH.eigenvalues i * hH.eigenvalues i) =
        ∑ i : Fin n, hH.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simpa [sq] using eigenvalues_sq_eq_self hH hidem i
    rw [hsq_sum, ← htrace, hS.trace_eq_rank]
  rw [htr]

/-- Exact variance of `‖θ - S.toEuclideanLin y‖ ^ 2` under `normalMeansLaw θ σ` for any orthogonal
projection `S` and arbitrary `θ : Euc n`: `2 * S.rank * σ ^ 4`. -/
theorem variance_norm_sub_sq_orthProj {n : ℕ} (θ : Euc n) (σ : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsOrthProjMatrix S) :
    Var[fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2; normalMeansLaw θ σ] =
      2 * (S.rank : ℝ) * σ ^ 4 := by
  rw [← elevatedNormalLaw_zero,
    variance_norm_sub_sq_orthProj_elevatedNormalLaw θ σ (by norm_num) hS]
  ring

/-- Exact standard deviation `√Var[‖θ - S ·‖ ^ 2; normalMeansLaw θ σ] = √(2 * S.rank) * σ ^ 2` for
any orthogonal-projection smoother `S` and arbitrary `θ : Euc n`. -/
theorem sqrt_variance_norm_sub_sq_orthProj {n : ℕ} (θ : Euc n) (σ : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsOrthProjMatrix S) :
    Real.sqrt (Var[fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2; normalMeansLaw θ σ]) =
      Real.sqrt (2 * (S.rank : ℝ)) * σ ^ 2 := by
  rw [variance_norm_sub_sq_orthProj θ σ hS, show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg σ)]

/-- Exact Pearson correlation between `‖θ - S.toEuclideanLin y‖ ^ 2` and `‖y - θ‖ ^ 2` under
`elevatedNormalLaw θ σ t` (`-1 < t`, `σ ≠ 0`) for any orthogonal-projection smoother `S` with
`0 < S.rank` (ensuring `0 < n` and non-degenerate positive variances) and any `θ : Euc n`. -/
theorem pearsonCorr_norm_sub_sq_orthProj {n : ℕ} (θ : Euc n) {σ t : ℝ}
    (ht : -1 < t) (hσ : σ ≠ 0) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsOrthProjMatrix S) (hp : 0 < S.rank) :
    ProbabilityTheory.pearsonCorr (fun y : Euc n ↦ ‖θ - S.toEuclideanLin y‖ ^ 2)
        (fun y ↦ ‖y - θ‖ ^ 2) (elevatedNormalLaw θ σ t) =
      Real.sqrt ((S.rank : ℝ) / (n : ℝ)) := by
  obtain ⟨hH, _⟩ := isOrthProjMatrix_iff.mp hS
  have h1t : 0 < 1 + t := by linarith
  have hc_pos : 0 < (1 + t) * σ ^ 2 := mul_pos h1t (sq_pos_of_ne_zero hσ)
  rw [ProbabilityTheory.pearsonCorr_def,
    cov_norm_sub_sq_orthProj_elevatedNormalLaw θ σ h1t.le hS,
    variance_norm_sub_sq_orthProj_elevatedNormalLaw θ σ h1t.le hS,
    variance_norm_sub_sq_elevatedNormalLaw θ σ h1t.le]
  have hn : 0 < n := by
    have hle : S.rank ≤ n := by
      rw [hH.rank_eq_card_non_zero_eigs]
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    omega
  have hp_pos : (0 : ℝ) < S.rank := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsp_ne : Real.sqrt (S.rank : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hc_pos.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hc_pos.le,
    Real.sqrt_div hp_pos.le]
  field_simp [hs2_ne, hsp_ne, hsn_ne, hc_pos.ne']
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hp_pos.le]

end Papers.arxiv_2111_09447
