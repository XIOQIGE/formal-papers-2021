module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.Defs
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.Performative.Sensitivity
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Bases

/-!
# Worked Examples, Performative Prediction, and Regime Optimality (`arxiv-2108.07356`)

Formalizes the worked mathematical examples, Wasserstein-1 distributional and performative gradient
variation bounds, and parameter-regime optimality counterexamples from Joshua Cutler, Dmitriy
Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023), proved under standard Lean axioms.

## Main declarations

* `norm_adjoint_sq_le_of_norm_sq_le`, `norm_adjoint_comp_self_le`,
  `strongConvexOn_half_norm_clm_sq_add`, `hasFDerivAt_leastSquaresObj`: shifted linear
  least-squares regularity helpers on `Optimization.leastSquaresObj` and `TauCeti.leastSquaresGrad`.
* `trackingObsLoss`, `trackingObsLoss_le_of_convex_even`, `trackingObsLoss_quad_eq`,
  `trackingObsLoss_linear_quad_eq`: stochastic target-tracking observation losses.
* `distDriftGrad`, `norm_distDriftGrad_sub_le`, `isGradDriftBdd_distDriftGrad`,
  `gradDrift_distDriftGrad_le`, `integral_gradDrift_distDriftGrad_sq_le`: Kantorovich–Rubinstein
  distributional drift bounds.
* `perfPredObj`, `perfPredGrad`, `norm_perfPredGrad_sub_le`, `norm_perfPredGrad_sub_decision_le`,
  `perfPred_eqPoint_spec`, `isGradDriftBdd_perfPredGrad`, `gradDrift_perfPredGrad_le`,
  `norm_eqPoint_perfPred_sub_le`, `gradDrift_perfPredGrad_le_muHat_mul`: performative prediction
  under time drift.
* `quadDecObj`, `quadDecGrad`, `isSmoothStronglyConvex_quadDecObj`, `quadDec_sensitivity_sSup_eq`,
  `eqMap_quadDecObj_charIndicator_of_mem`, `eqMap_quadDecObj_zero_reg`,
  `quadDecObj_no_equilibrium_boundary`, `eqMap_quadDecObj_nonnegOrthant_of_nonneg`,
  `quadDecObj_no_equilibrium_supercritical`: sharpness of the parameter regime `γ < μ` across
  `γ ∈ [μ, ∞)` using `VariationalAnalysis.charIndicator` and `ProperCone.nonnegOrthant`.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):
- Example 1 (`ex:1`, lines 223–229): `trackingObsLoss`, `trackingObsLoss_le_of_convex_even`,
  `trackingObsLoss_quad_eq`, `trackingObsLoss_linear_quad_eq`.
- Example 2 (`ex:2`, lines 231–236, 271, 441): `distDriftGrad`, `norm_distDriftGrad_sub_le`,
  `gradDrift_distDriftGrad_le`, `integral_gradDrift_distDriftGrad_sq_le`.
- Example 3 (`ex:perfpred`, lines 546–562, `distvar`, `jointgradvar`, & lines 585, 654, 764,
  825, 866): `perfPredObj`, `perfPredGrad`, `norm_perfPredGrad_sub_le`,
  `norm_perfPredGrad_sub_decision_le`, `perfPred_eqPoint_spec`, `gradDrift_perfPredGrad_le`,
  `norm_eqPoint_perfPred_sub_le`, `gradDrift_perfPredGrad_le_muHat_mul`.
- Example 4 (`Optimality of the regime γ < μ`, lines 604–616): `quadDecObj`, `quadDecGrad`,
  `quadDec_sensitivity_sSup_eq`, `quadDecObj_no_equilibrium_boundary`,
  `eqMap_quadDecObj_nonnegOrthant_of_nonneg`, `quadDecObj_no_equilibrium_supercritical`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_07356

open MeasureTheory ProbabilityTheory Filter Set
open VariationalAnalysis (InGamma0 charIndicator)
open scoped Topology ENNReal NNReal InnerProductSpace

/-! ### Shifted Least-Squares Primitives -/

section LeastSquaresHelpers

/-- Squared-norm upper bound for the Hilbert-space adjoint `A.adjoint` induced by a quadratic
operator bound `∀ v, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2`. -/
theorem norm_adjoint_sq_le_of_norm_sq_le {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : H →L[ℝ] E} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ v : H, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2) (y : E) :
    ‖A.adjoint y‖ ^ 2 ≤ L * ‖y‖ ^ 2 := by
  set z : H := A.adjoint y
  by_cases hz : z = 0
  · simp [hz, mul_nonneg hL0 (sq_nonneg _)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : ‖z‖ ^ 2 ≤ ‖A z‖ * ‖y‖ := by
      calc ‖z‖ ^ 2 = ⟪z, A.adjoint y⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
        _ = ⟪A z, y⟫_ℝ := ContinuousLinearMap.adjoint_inner_right A z y
        _ ≤ ‖A z‖ * ‖y‖ := real_inner_le_norm (A z) y
    have hAz : ‖A z‖ ≤ Real.sqrt L * ‖z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (A z)), ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hL0]
      exact Real.sqrt_le_sqrt (hL z)
    have h2 : ‖z‖ ^ 2 ≤ Real.sqrt L * ‖y‖ * ‖z‖ := by
      calc ‖z‖ ^ 2 ≤ ‖A z‖ * ‖y‖ := h1
        _ ≤ (Real.sqrt L * ‖z‖) * ‖y‖ := mul_le_mul_of_nonneg_right hAz (norm_nonneg y)
        _ = Real.sqrt L * ‖y‖ * ‖z‖ := by ring
    have h3 : ‖z‖ ≤ Real.sqrt L * ‖y‖ := le_of_mul_le_mul_right (by simpa [sq] using h2) hz_pos
    calc ‖z‖ ^ 2 ≤ (Real.sqrt L * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h3 2
      _ = L * ‖y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hL0]

/-- Norm bound `‖A.adjoint (A w)‖ ≤ L * ‖w‖` induced by `∀ v, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2`. -/
theorem norm_adjoint_comp_self_le {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : H →L[ℝ] E} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ v : H, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2) (w : H) :
    ‖A.adjoint (A w)‖ ≤ L * ‖w‖ := by
  have hsq : ‖A.adjoint (A w)‖ ^ 2 ≤ (L * ‖w‖) ^ 2 := by
    calc ‖A.adjoint (A w)‖ ^ 2 ≤ L * ‖A w‖ ^ 2 := norm_adjoint_sq_le_of_norm_sq_le hL0 hL (A w)
      _ ≤ L * (L * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (hL w) hL0
      _ = (L * ‖w‖) ^ 2 := by ring
  have hnn : 0 ≤ L * ‖w‖ := mul_nonneg hL0 (norm_nonneg w)
  nlinarith [norm_nonneg (A.adjoint (A w))]

/-- Strong convexity `StrongConvexOn Set.univ μ (fun x ↦ Optimization.leastSquaresObj A b x + c)`
from lower quadratic coercivity `∀ v, μ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2`. -/
theorem strongConvexOn_half_norm_clm_sq_add {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] E) (b : E) (c : ℝ) {μ : ℝ} (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) :
    StrongConvexOn Set.univ μ (fun x ↦ Optimization.leastSquaresObj A b x + c) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [Optimization.leastSquaresObj_apply, smul_eq_mul]
  set u : E := A x - b
  set v : E := A y - b
  have hAcomb : A (p • x + q • y) - b = p • u + q • v := by
    calc A (p • x + q • y) - b
        = p • A x + q • A y - (p + q) • b := by rw [map_add, map_smul, map_smul, hpq, one_smul]
      _ = p • u + q • v := by simp only [u, v, add_smul, smul_sub]; abel
  have hAsub : u - v = A (x - y) := by
    simp only [u, v, map_sub]; abel
  have hnorm_comb : ‖p • u + q • v‖ ^ 2 =
      p * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 - p * q * ‖u - v‖ ^ 2 := by
    have hq_eq : q = 1 - p := by linarith
    rw [norm_add_sq_real (p • u) (q • v), norm_sub_sq_real u v, norm_smul, norm_smul,
      Real.norm_of_nonneg hp, Real.norm_of_nonneg hq, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hq_eq]
    ring
  have hcoerc : p * q * (μ * ‖x - y‖ ^ 2) ≤ p * q * ‖u - v‖ ^ 2 := by
    rw [hAsub]
    exact mul_le_mul_of_nonneg_left (hμ (x - y)) (mul_nonneg hp hq)
  rw [hAcomb, hnorm_comb]
  have hc_comb : p * c + q * c = c := by linear_combination c * hpq
  linarith

/-- Fréchet derivative of `fun z ↦ Optimization.leastSquaresObj A b z + c` represented via
`TauCeti.leastSquaresGrad A b`. -/
theorem hasFDerivAt_leastSquaresObj {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : H →L[ℝ] E) (b : E) (c : ℝ) (x : H) :
    HasFDerivAt (fun z ↦ Optimization.leastSquaresObj A b z + c)
      (innerSL ℝ (TauCeti.leastSquaresGrad A b x)) x := by
  simpa only [TauCeti.leastSquaresGrad_apply] using
    ((Optimization.hasLipschitzGrad_leastSquaresObj A b).hasFDerivAt x).add_const c

end LeastSquaresHelpers

/-! ### Examples 1 & 2: Drifting Target Tracking and Kantorovich–Rubinstein Drift -/

section ExamplesOneAndTwo

/-- Expected observation loss `f(x) = ∫ ε, ℓ (c xStar + ε - c x) ∂Pε` for target `xStar`,
measurement map `c`, and additive noise law `Pε`. -/
def trackingObsLoss {H E : Type*} [AddGroup E] [MeasurableSpace E]
    (Pε : Measure E) (ℓ : E → ℝ) (c : H → E) (xStar x : H) : ℝ :=
  ∫ ε, ℓ (c xStar + ε - c x) ∂Pε

/-- Unfolding identity for `trackingObsLoss`. -/
theorem trackingObsLoss_def {H E : Type*} [AddGroup E] [MeasurableSpace E]
    (Pε : Measure E) (ℓ : E → ℝ) (c : H → E) (xStar : H) :
    trackingObsLoss Pε ℓ c xStar = fun x ↦ ∫ ε, ℓ (c xStar + ε - c x) ∂Pε := by
  rfl

/-- Evaluation formula for `trackingObsLoss`. -/
@[simp, grind =]
theorem trackingObsLoss_apply {H E : Type*} [AddGroup E] [MeasurableSpace E]
    (Pε : Measure E) (ℓ : E → ℝ) (c : H → E) (xStar x : H) :
    trackingObsLoss Pε ℓ c xStar x = ∫ ε, ℓ (c xStar + ε - c x) ∂Pε := by
  rfl

/-- When the observation loss `ℓ` is convex and even and the noise law `Pε` is symmetric
(`Pε.map Neg.neg = Pε`), the true target `xStar` globally minimizes `trackingObsLoss Pε ℓ c xStar`
among integrable query points. -/
theorem trackingObsLoss_le_of_convex_even {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Pε : Measure E} {ℓ : E → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ) (heven : ∀ z, ℓ (-z) = ℓ z)
    (hsym : Pε.map Neg.neg = Pε) (c : H → E) (xStar x : H)
    (hint₀ : Integrable ℓ Pε)
    (hint : Integrable (fun ε ↦ ℓ (c xStar + ε - c x)) Pε) :
    trackingObsLoss Pε ℓ c xStar xStar ≤ trackingObsLoss Pε ℓ c xStar x := by
  set w : E := c xStar - c x
  have hrew : ∀ ε : E, c xStar + ε - c x = w + ε := fun ε ↦ by simp only [w]; abel
  have hself : trackingObsLoss Pε ℓ c xStar xStar = ∫ ε, ℓ ε ∂Pε := by
    simp [trackingObsLoss_apply]
  rw [hself, trackingObsLoss_apply]
  simp_rw [hrew] at hint ⊢
  let e : E ≃ᵐ E := (Homeomorph.neg E).toMeasurableEquiv
  have he_coe : (e : E → E) = Neg.neg := rfl
  have hmap : Pε.map e = Pε := by rwa [he_coe]
  have hint_neg : Integrable (fun ε ↦ ℓ (w - ε)) Pε := by
    have hcomp : (fun ε ↦ ℓ (w + ε)) ∘ e = fun ε ↦ ℓ (w - ε) := by
      ext ε
      simp [Function.comp_apply, he_coe, sub_eq_add_neg]
    rw [← hcomp, ← integrable_map_equiv e (fun ε ↦ ℓ (w + ε)), hmap]
    exact hint
  have hint_eq : ∫ ε, ℓ (w - ε) ∂Pε = ∫ ε, ℓ (w + ε) ∂Pε := by
    have h1 := integral_map_equiv e (fun u ↦ ℓ (w + u)) (μ := Pε)
    rw [hmap] at h1
    simpa only [he_coe, sub_eq_add_neg] using h1.symm
  have hpt : ∀ ε : E, ℓ ε ≤ (1 / 2 : ℝ) * ℓ (w + ε) + (1 / 2 : ℝ) * ℓ (w - ε) := fun ε ↦ by
    have hmid : (1 / 2 : ℝ) • (w + ε) + (1 / 2 : ℝ) • (-(w - ε)) = ε := by
      calc (1 / 2 : ℝ) • (w + ε) + (1 / 2 : ℝ) • (-(w - ε))
          = (1 / 2 : ℝ) • ((w + ε) + (-(w - ε))) := (smul_add _ _ _).symm
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • ε) := by
            congr 1
            rw [two_smul]
            abel
        _ = ε := by rw [smul_smul]; norm_num
    have hc := hconv.2 (mem_univ (w + ε)) (mem_univ (-(w - ε)))
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul, heven (w - ε)] at hc
    exact hc
  calc ∫ ε, ℓ ε ∂Pε
      ≤ ∫ ε, ((1 / 2 : ℝ) * ℓ (w + ε) + (1 / 2 : ℝ) * ℓ (w - ε)) ∂Pε :=
        integral_mono hint₀ ((hint.const_mul _).add (hint_neg.const_mul _)) hpt
    _ = (1 / 2 : ℝ) * (∫ ε, ℓ (w + ε) ∂Pε) + (1 / 2 : ℝ) * (∫ ε, ℓ (w - ε) ∂Pε) := by
        rw [integral_add (hint.const_mul _) (hint_neg.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = ∫ ε, ℓ (w + ε) ∂Pε := by rw [hint_eq]; ring

/-- For quadratic loss `ℓ(z) = (1 / 2) * ‖z‖ ^ 2` and mean-zero square-integrable noise `ε ~ Pε`,
`trackingObsLoss` decomposes into `(1 / 2) * ‖c x - c xStar‖ ^ 2 + (1 / 2) * ∫ ε, ‖ε‖ ^ 2 ∂Pε`. -/
theorem trackingObsLoss_quad_eq {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {Pε : Measure E} [IsProbabilityMeasure Pε]
    (hL2 : MemLp (fun ε : E ↦ ε) 2 Pε) (hmean : ∫ ε, ε ∂Pε = 0)
    (c : H → E) (xStar x : H) :
    trackingObsLoss Pε (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) c xStar x =
      (1 / 2 : ℝ) * ‖c x - c xStar‖ ^ 2 + (1 / 2 : ℝ) * ∫ ε, ‖ε‖ ^ 2 ∂Pε := by
  set d : E := c x - c xStar
  have hexpand : ∀ ε : E, (1 / 2 : ℝ) * ‖c xStar + ε - c x‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖d‖ ^ 2 + (1 / 2 : ℝ) * ‖ε‖ ^ 2) - ⟪d, ε⟫_ℝ := fun ε ↦ by
    have hsub : c xStar + ε - c x = ε - d := by simp only [d]; abel
    rw [hsub, norm_sub_sq_real, real_inner_comm]
    ring
  have hint_eps : Integrable (fun ε : E ↦ ε) Pε := hL2.integrable one_le_two
  have hint_sq : Integrable (fun ε : E ↦ ‖ε‖ ^ 2) Pε := hL2.integrable_norm_pow two_ne_zero
  have hint_inner : Integrable (fun ε : E ↦ ⟪d, ε⟫_ℝ) Pε :=
    (innerSL ℝ d).integrable_comp hint_eps
  have hint_lhs : Integrable (fun ε : E ↦ (1 / 2 : ℝ) * ‖d‖ ^ 2 + (1 / 2 : ℝ) * ‖ε‖ ^ 2) Pε :=
    (integrable_const _).add (hint_sq.const_mul (1 / 2 : ℝ))
  have hinner_zero : ∫ ε, ⟪d, ε⟫_ℝ ∂Pε = 0 := by
    change ∫ ε, innerSL ℝ d ε ∂Pε = 0
    rw [(innerSL ℝ d).integral_comp_comm hint_eps, hmean, map_zero]
  rw [trackingObsLoss_apply]
  simp_rw [hexpand]
  rw [integral_sub hint_lhs hint_inner, hinner_zero, sub_zero,
    integral_add (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]

/-- For a coercive bounded linear measurement map `A : H →L[ℝ] E` with singular-value bounds
`0 < μ ≤ L`, the expected quadratic observation loss coincides with `Optimization.leastSquaresObj`
plus the noise variance constant and has unique unregularized composite minimizer `xStar`. -/
theorem trackingObsLoss_linear_quad_eq {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {Pε : Measure E} [IsProbabilityMeasure Pε]
    (hL2 : MemLp (fun ε : E ↦ ε) 2 Pε) (hmean : ∫ ε, ε ∂Pε = 0)
    (A : H →L[ℝ] E) {μ L : ℝ} (hμ_pos : 0 < μ) (hL_pos : 0 < L)
    (hμ : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) (hL : ∀ v : H, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (xStar : H) :
    trackingObsLoss Pε (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) A xStar =
        (fun x ↦ Optimization.leastSquaresObj A (A xStar) x + (1 / 2 : ℝ) * ∫ ε, ‖ε‖ ^ 2 ∂Pε) ∧
      compMinimizer (trackingObsLoss Pε (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) A xStar) 0 = xStar := by
  have hfun : trackingObsLoss Pε (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) A xStar =
      fun x ↦ Optimization.leastSquaresObj A (A xStar) x + (1 / 2 : ℝ) * ∫ ε, ‖ε‖ ^ 2 ∂Pε := by
    ext x
    rw [trackingObsLoss_quad_eq hL2 hmean A xStar x, Optimization.leastSquaresObj_apply]
  refine ⟨hfun, ?_⟩
  rw [hfun]
  have hf : IsSmoothStronglyConvex μ L
      (fun x ↦ Optimization.leastSquaresObj A (A xStar) x + (1 / 2 : ℝ) * ∫ ε, ‖ε‖ ^ 2 ∂Pε)
      (TauCeti.leastSquaresGrad A (A xStar)) := by
    rw [isSmoothStronglyConvex_iff]
    refine ⟨hμ_pos, hL_pos, strongConvexOn_half_norm_clm_sq_add A (A xStar) _ hμ, ?_⟩
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨hL_pos.le, hasFDerivAt_leastSquaresObj A (A xStar) _, fun u v ↦ ?_⟩
    have hsub : TauCeti.leastSquaresGrad A (A xStar) u - TauCeti.leastSquaresGrad A (A xStar) v =
        A.adjoint (A (u - v)) := by
      simp only [TauCeti.leastSquaresGrad_apply, ← map_sub]; congr 2; abel
    rw [hsub]
    exact norm_adjoint_comp_self_le hL_pos.le hL (u - v)
  have hr0 : InGamma0 (0 : H → EReal) := by
    rw [← VariationalAnalysis.charIndicator_univ]
    exact VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨0, trivial⟩, isClosed_univ, convex_univ⟩
  symm
  refine eq_compMinimizer_of_isMin hf hr0 fun z ↦ ?_
  simp only [TauCeti.erealCompositeObj_zero_right, EReal.coe_le_coe_iff,
    Optimization.leastSquaresObj_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, le_add_iff_nonneg_left]
  positivity

/-- Expected gradient `distDriftGrad 𝒟 v gradℓ t _ u = ∫ ξ, gradℓ u ξ ∂(𝒟 (v t))` under
parameter-driven distributional drift. -/
def distDriftGrad {V M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : V → Measure M) (v : ℕ → V) (gradℓ : H → M → H)
    (t : ℕ) (_ u : H) : H :=
  ∫ ξ, gradℓ u ξ ∂(𝒟 (v t))

/-- Unfolding identity for `distDriftGrad`. -/
theorem distDriftGrad_def {V M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : V → Measure M) (v : ℕ → V) (gradℓ : H → M → H) :
    distDriftGrad 𝒟 v gradℓ = fun t _ u ↦ ∫ ξ, gradℓ u ξ ∂(𝒟 (v t)) := by
  rfl

/-- Evaluation formula for `distDriftGrad`. -/
@[simp, grind =]
theorem distDriftGrad_apply {V M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : V → Measure M) (v : ℕ → V) (gradℓ : H → M → H) (t : ℕ) (x u : H) :
    distDriftGrad 𝒟 v gradℓ t x u = ∫ ξ, gradℓ u ξ ∂(𝒟 (v t)) := by
  rfl

/-- Pointwise Kantorovich–Rubinstein gradient drift bound: if `𝒟` is `ε`-sensitive in Wasserstein-1
distance and `ξ ↦ gradℓ u ξ` is `β`-Lipschitz, then
`‖distDriftGrad 𝒟 v gradℓ i x u - distDriftGrad 𝒟 v gradℓ t y u‖ ≤ ε * β * dist (v i) (v t)`. -/
theorem norm_distDriftGrad_sub_le {V M H : Type*} [PseudoMetricSpace V]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒟 : V → Measure M} {ε β : ℝ} (h𝒟 : Performative.IsEpsilonSensitive 𝒟 ε) (hβ : 0 ≤ β)
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    {v : ℕ → V} (hint : ∀ k u, Integrable (gradℓ u) (𝒟 (v k)))
    (i t : ℕ) (x y u : H) :
    ‖distDriftGrad 𝒟 v gradℓ i x u - distDriftGrad 𝒟 v gradℓ t y u‖ ≤
      ε * β * dist (v i) (v t) := by
  rw [distDriftGrad_apply, distDriftGrad_apply, show ε * β = β * ε from mul_comm ε β]
  exact Performative.norm_integral_sub_integral_le_of_isEpsilonSensitive h𝒟 hβ (hlip u)
    measurable_edist (hint i u) (hint t u)

/-- Boundedness of `gradDrift` for `distDriftGrad` under Wasserstein-1 `ε`-sensitivity. -/
theorem isGradDriftBdd_distDriftGrad {V M H : Type*} [PseudoMetricSpace V]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒟 : V → Measure M} {ε β : ℝ} (h𝒟 : Performative.IsEpsilonSensitive 𝒟 ε) (hβ : 0 ≤ β)
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    {v : ℕ → V} (hint : ∀ k u, Integrable (gradℓ u) (𝒟 (v k))) (i t : ℕ) :
    IsGradDriftBdd (distDriftGrad 𝒟 v gradℓ) i t :=
  ⟨ε * β * dist (v i) (v t), by
    rintro _ ⟨⟨x, u⟩, rfl⟩
    exact norm_distDriftGrad_sub_le h𝒟 hβ hlip hint i t x x u⟩

/-- Supremum gradient drift bound
`gradDrift (distDriftGrad 𝒟 v gradℓ) i t ≤ ε * β * dist (v i) (v t)`. -/
theorem gradDrift_distDriftGrad_le {V M H : Type*} [PseudoMetricSpace V]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒟 : V → Measure M} {ε β : ℝ} (h𝒟 : Performative.IsEpsilonSensitive 𝒟 ε) (hβ : 0 ≤ β)
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    {v : ℕ → V} (hint : ∀ k u, Integrable (gradℓ u) (𝒟 (v k))) (i t : ℕ) :
    gradDrift (distDriftGrad 𝒟 v gradℓ) i t ≤ ε * β * dist (v i) (v t) := by
  rw [gradDrift_def]
  exact ciSup_le fun ⟨x, u⟩ ↦ norm_distDriftGrad_sub_le h𝒟 hβ hlip hint i t x x u

private theorem ciSup_eq_iSup_denseSeq {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {g : α → ℝ} (hcont : Continuous g)
    (hbdd : BddAbove (Set.range g)) :
    (⨆ x : α, g x) = ⨆ n : ℕ, g (TopologicalSpace.denseSeq α n) := by
  have hbdd_nat : BddAbove (Set.range fun n : ℕ ↦ g (TopologicalSpace.denseSeq α n)) := by
    rcases hbdd with ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨TopologicalSpace.denseSeq α n, rfl⟩⟩
  refine le_antisymm (ciSup_le fun x ↦ ?_)
    (ciSup_le fun n ↦ le_ciSup hbdd (TopologicalSpace.denseSeq α n))
  set S := ⨆ n : ℕ, g (TopologicalSpace.denseSeq α n)
  have hsub : Set.range (TopologicalSpace.denseSeq α) ⊆ {z : α | g z ≤ S} := by
    rintro _ ⟨n, rfl⟩
    exact le_ciSup hbdd_nat n
  have hclosed : IsClosed {z : α | g z ≤ S} := isClosed_Iic.preimage hcont
  have hmem : x ∈ closure (Set.range (TopologicalSpace.denseSeq α)) :=
    (TopologicalSpace.denseRange_denseSeq α) x
  exact (hclosed.closure_subset_iff.2 hsub) hmem

/-- Expected squared gradient drift bound
`∫ ω, gradDrift (distDriftGrad 𝒟 (v · ω) gradℓ) i t ^ 2 ∂P ≤`
`(ε * β) ^ 2 * ∫ ω, dist (v i ω) (v t ω) ^ 2 ∂P` for any measurable parameter process `v`. -/
theorem integral_gradDrift_distDriftGrad_sq_le {Ω V M H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    {𝒟 : V → Measure M} {ε β : ℝ} (h𝒟 : Performative.IsEpsilonSensitive 𝒟 ε) (hβ : 0 ≤ β)
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ w u, Integrable (gradℓ u) (𝒟 w))
    (hcont_u : ∀ w, Continuous (fun u : H ↦ ∫ ξ, gradℓ u ξ ∂(𝒟 w)))
    {v : ℕ → Ω → V} (hv_meas : ∀ k, Measurable (v k))
    {i t : ℕ} (hv_int : Integrable (fun ω ↦ dist (v i ω) (v t ω) ^ 2) P) :
    Integrable (fun ω ↦ gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2) P ∧
      ∫ ω, gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2 ∂P ≤
        (ε * β) ^ 2 * ∫ ω, dist (v i ω) (v t ω) ^ 2 ∂P := by
  have hΦ_cont : ∀ u : H, Continuous (fun w : V ↦ ∫ ξ, gradℓ u ξ ∂(𝒟 w)) := fun u ↦ by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (β * ε)) fun w₁ w₂ ↦ ?_).continuous
    rw [dist_eq_norm]
    exact (Performative.norm_integral_sub_integral_le_of_isEpsilonSensitive h𝒟 hβ (hlip u)
      measurable_edist (hint w₁ u) (hint w₂ u)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hG_eq : ∀ ω : Ω, gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t =
      ⨆ n : ℕ, ‖distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ i
          (TopologicalSpace.denseSeq (H × H) n).1 (TopologicalSpace.denseSeq (H × H) n).2 -
        distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ t
          (TopologicalSpace.denseSeq (H × H) n).1 (TopologicalSpace.denseSeq (H × H) n).2‖ := by
    intro ω
    rw [gradDrift_def]
    refine ciSup_eq_iSup_denseSeq ?_
      (isGradDriftBdd_distDriftGrad h𝒟 hβ hlip (fun k u ↦ hint (v k ω) u) i t)
    exact (((hcont_u (v i ω)).comp continuous_snd).sub
      ((hcont_u (v t ω)).comp continuous_snd)).norm
  have hG_meas : Measurable (fun ω ↦ gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t) := by
    simp_rw [hG_eq]
    refine Measurable.iSup fun n ↦ ?_
    set uₙ := (TopologicalSpace.denseSeq (H × H) n).2
    exact (((hΦ_cont uₙ).measurable.comp (hv_meas i)).sub
      ((hΦ_cont uₙ).measurable.comp (hv_meas t))).norm
  have hpt : ∀ ω : Ω, gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2 ≤
      (ε * β) ^ 2 * dist (v i ω) (v t ω) ^ 2 := fun ω ↦ by
    have h1 := gradDrift_distDriftGrad_le h𝒟 hβ hlip (fun k u ↦ hint (v k ω) u) i t
    have h0 := gradDrift_nonneg (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t
    calc gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2
        ≤ (ε * β * dist (v i ω) (v t ω)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (ε * β) ^ 2 * dist (v i ω) (v t ω) ^ 2 := by ring
  have hG_int : Integrable (fun ω ↦ gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2) P :=
    (hv_int.const_mul ((ε * β) ^ 2)).mono' (hG_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  refine ⟨hG_int, ?_⟩
  calc ∫ ω, gradDrift (distDriftGrad 𝒟 (fun k ↦ v k ω) gradℓ) i t ^ 2 ∂P
      ≤ ∫ ω, (ε * β) ^ 2 * dist (v i ω) (v t ω) ^ 2 ∂P :=
        integral_mono hG_int (hv_int.const_mul _) hpt
    _ = (ε * β) ^ 2 * ∫ ω, dist (v i ω) (v t ω) ^ 2 ∂P := integral_const_mul _ _

end ExamplesOneAndTwo

/-! ### Example 3: Performative Prediction under Time Drift (`ex:perfpred`) -/

section PerformativePrediction

/-- Expected performative objective `perfPredObj 𝒟 ℓ t x u = ∫ ξ, ℓ u ξ ∂(𝒟 t x)`. -/
def perfPredObj {M H : Type*} [MeasurableSpace M]
    (𝒟 : ℕ → H → Measure M) (ℓ : H → M → ℝ) (t : ℕ) (x u : H) : ℝ :=
  ∫ ξ, ℓ u ξ ∂(𝒟 t x)

/-- Unfolding identity for `perfPredObj`. -/
theorem perfPredObj_def {M H : Type*} [MeasurableSpace M]
    (𝒟 : ℕ → H → Measure M) (ℓ : H → M → ℝ) :
    perfPredObj 𝒟 ℓ = fun t x u ↦ ∫ ξ, ℓ u ξ ∂(𝒟 t x) := by
  rfl

/-- Evaluation formula for `perfPredObj`. -/
@[simp, grind =]
theorem perfPredObj_apply {M H : Type*} [MeasurableSpace M]
    (𝒟 : ℕ → H → Measure M) (ℓ : H → M → ℝ) (t : ℕ) (x u : H) :
    perfPredObj 𝒟 ℓ t x u = ∫ ξ, ℓ u ξ ∂(𝒟 t x) := by
  rfl

/-- Expected performative gradient `perfPredGrad 𝒟 gradℓ t x u = ∫ ξ, gradℓ u ξ ∂(𝒟 t x)`. -/
def perfPredGrad {M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : ℕ → H → Measure M) (gradℓ : H → M → H) (t : ℕ) (x u : H) : H :=
  ∫ ξ, gradℓ u ξ ∂(𝒟 t x)

/-- Unfolding identity for `perfPredGrad`. -/
theorem perfPredGrad_def {M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : ℕ → H → Measure M) (gradℓ : H → M → H) :
    perfPredGrad 𝒟 gradℓ = fun t x u ↦ ∫ ξ, gradℓ u ξ ∂(𝒟 t x) := by
  rfl

/-- Evaluation formula for `perfPredGrad`. -/
@[simp, grind =]
theorem perfPredGrad_apply {M H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (𝒟 : ℕ → H → Measure M) (gradℓ : H → M → H) (t : ℕ) (x u : H) :
    perfPredGrad 𝒟 gradℓ t x u = ∫ ξ, gradℓ u ξ ∂(𝒟 t x) := by
  rfl

/-- Joint gradient variation under time-and-decision Wasserstein-1 sensitivity
`W₁(𝒟(i, x), 𝒟(t, y)) ≤ θ |i - t| + ε ‖x - y‖` and `β`-Lipschitz loss gradients `ξ ↦ gradℓ u ξ`:
`‖perfPredGrad 𝒟 gradℓ i x u - perfPredGrad 𝒟 gradℓ t y u‖ ≤ θ * β * |i - t| + ε * β * ‖x - y‖`. -/
theorem norm_perfPredGrad_sub_le {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝒟 : ℕ → H → Measure M} {θ ε β : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x))
    (i t : ℕ) (x y u : H) :
    ‖perfPredGrad 𝒟 gradℓ i x u - perfPredGrad 𝒟 gradℓ t y u‖ ≤
      θ * β * |(i : ℝ) - (t : ℝ)| + ε * β * ‖x - y‖ := by
  have hr : 0 ≤ θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖ := by positivity
  have h := Performative.norm_integral_sub_integral_le_of_wassersteinEDist_le hβ hr (hlip u)
    (hint i x u) (hint t y u) measurable_edist (hW i t x y)
  rw [perfPredGrad_apply, perfPredGrad_apply]
  linarith

/-- Decision-variable gradient sensitivity `γ = ε * β` at fixed time `t`. -/
theorem norm_perfPredGrad_sub_decision_le {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝒟 : ℕ → H → Measure M} {θ ε β : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x))
    (t : ℕ) (x y u : H) :
    ‖perfPredGrad 𝒟 gradℓ t x u - perfPredGrad 𝒟 gradℓ t y u‖ ≤ (ε * β) * ‖x - y‖ := by
  simpa using norm_perfPredGrad_sub_le hθ hε hβ hW hlip hint t t x y u

/-- Whenever `ε * β < μ`, the decoupled best-response map `eqMap (f t) (r t)` is
`(ε * β / μ)`-contractive and `eqPoint (f t) (r t)` is its unique fixed point, approached
linearly by repeated minimization. -/
theorem perfPred_eqPoint_spec {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {𝒟 : ℕ → H → Measure M} {θ ε β μ L : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hεβ : ε * β < μ)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x))
    {f : ℕ → H → H → ℝ} (hf : ∀ t x, IsSmoothStronglyConvex μ L (f t x) (perfPredGrad 𝒟 gradℓ t x))
    {r : ℕ → H → EReal} (hr : ∀ t, InGamma0 (r t)) (t : ℕ) :
    ContractingWith (Real.toNNReal ((ε * β) / μ)) (eqMap (f t) (r t)) ∧
      Function.IsFixedPt (eqMap (f t) (r t)) (eqPoint (f t) (r t)) ∧
      (∀ y : H, Function.IsFixedPt (eqMap (f t) (r t)) y → y = eqPoint (f t) (r t)) ∧
      (∀ y₀ : H, Tendsto (fun k ↦ (eqMap (f t) (r t))^[k] y₀) atTop (𝓝 (eqPoint (f t) (r t)))) ∧
      (∀ y₀ : H, ∀ k : ℕ,
        ‖(eqMap (f t) (r t))^[k] y₀ - eqPoint (f t) (r t)‖ ≤
          ‖y₀ - eqMap (f t) (r t) y₀‖ * ((ε * β) / μ) ^ k / (1 - (ε * β) / μ)) := by
  have hdec := norm_perfPredGrad_sub_decision_le hθ hε hβ hW hlip hint t
  exact ⟨eqMap_contractingWith (hf t) (hr t) (mul_nonneg hε hβ) hεβ hdec,
    eqPoint_spec (hf t) (hr t) (mul_nonneg hε hβ) hεβ hdec⟩

/-- Boundedness of `gradDrift` for `perfPredGrad`. -/
theorem isGradDriftBdd_perfPredGrad {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝒟 : ℕ → H → Measure M} {θ ε β : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x)) (i t : ℕ) :
    IsGradDriftBdd (perfPredGrad 𝒟 gradℓ) i t :=
  ⟨θ * β * |(i : ℝ) - (t : ℝ)|, by
    rintro _ ⟨⟨x, u⟩, rfl⟩
    simpa using norm_perfPredGrad_sub_le hθ hε hβ hW hlip hint i t x x u⟩

/-- Temporal gradient drift bound `gradDrift (perfPredGrad 𝒟 gradℓ) i t ≤ θ * β * |i - t|`. -/
theorem gradDrift_perfPredGrad_le {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝒟 : ℕ → H → Measure M} {θ ε β : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x)) (i t : ℕ) :
    gradDrift (perfPredGrad 𝒟 gradℓ) i t ≤ θ * β * |(i : ℝ) - (t : ℝ)| := by
  rw [gradDrift_def]
  exact ciSup_le fun ⟨x, u⟩ ↦ by
    simpa using norm_perfPredGrad_sub_le hθ hε hβ hW hlip hint i t x x u

/-- One-step performative equilibrium drift bound
`‖eqPoint (f t) r₀ - eqPoint (f (t + 1)) r₀‖ ≤ θ * β / (μ - ε * β)` for shared regularizer `r₀`
under `ε * β < μ`. -/
theorem norm_eqPoint_perfPred_sub_le {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {𝒟 : ℕ → H → Measure M} {θ ε β μ L : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hεβ : ε * β < μ)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x))
    {f : ℕ → H → H → ℝ} (hf : ∀ t x, IsSmoothStronglyConvex μ L (f t x) (perfPredGrad 𝒟 gradℓ t x))
    {r₀ : H → EReal} (hr : InGamma0 r₀) (t : ℕ) :
    ‖eqPoint (f t) r₀ - eqPoint (f (t + 1)) r₀‖ ≤ θ * β / (μ - ε * β) := by
  have hμBar : 0 < μ - ε * β := sub_pos.2 hεβ
  have hmul : (μ - ε * β) * ‖eqPoint (f t) r₀ - eqPoint (f (t + 1)) r₀‖ ≤
      gradDrift (perfPredGrad 𝒟 gradℓ) t (t + 1) :=
    mul_norm_eqPoint_sub_le_gradDrift hf hr (mul_nonneg hε hβ) hεβ
      (norm_perfPredGrad_sub_decision_le hθ hε hβ hW hlip hint)
      (isGradDriftBdd_perfPredGrad hθ hε hβ hW hlip hint t (t + 1))
  have hG : gradDrift (perfPredGrad 𝒟 gradℓ) t (t + 1) ≤ θ * β := by
    have h1 := gradDrift_perfPredGrad_le hθ hε hβ hW hlip hint t (t + 1)
    have habs : |(t : ℝ) - ((t + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (t : ℝ) - ((t : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    rwa [habs, mul_one] at h1
  exact (le_div_iff₀ hμBar).2 (by linarith)

/-- Equilibrium-value drift regime under `2 * (ε * β) < μ`: setting
`ΔBar = θ * β / (μ - 2 * (ε * β))` bounds `gradDrift (perfPredGrad 𝒟 gradℓ) i t` by
`(μ - 2 * (ε * β)) * ΔBar * ((t : ℝ) - (i : ℝ))` for all `i < t`, yielding the corresponding
sub-exponential squared-drift bound for all `s ≥ 0`. -/
theorem gradDrift_perfPredGrad_le_muHat_mul {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝒟 : ℕ → H → Measure M} {θ ε β μ : ℝ}
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hεβ : 2 * (ε * β) < μ)
    (hW : ∀ i t x y, TauCeti.wassersteinEDist 1 (𝒟 i x) (𝒟 t y) ≤
      ENNReal.ofReal (θ * |(i : ℝ) - (t : ℝ)| + ε * ‖x - y‖))
    {gradℓ : H → M → H} (hlip : ∀ u ξ₁ ξ₂, ‖gradℓ u ξ₁ - gradℓ u ξ₂‖ ≤ β * dist ξ₁ ξ₂)
    (hint : ∀ t x u, Integrable (gradℓ u) (𝒟 t x)) {i t : ℕ} (hit : i < t) :
    let μHat := μ - 2 * (ε * β)
    let ΔBar := θ * β / μHat
    gradDrift (perfPredGrad 𝒟 gradℓ) i t ≤ μHat * ΔBar * ((t : ℝ) - (i : ℝ)) ∧
      ∀ s : ℝ, 0 ≤ s →
        Real.exp (s * gradDrift (perfPredGrad 𝒟 gradℓ) i t ^ 2) ≤
          Real.exp (s * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2) := by
  intro μHat ΔBar
  have hμHat : 0 < μHat := sub_pos.2 hεβ
  have hsub_pos : 0 < (t : ℝ) - (i : ℝ) := sub_pos.2 (Nat.cast_lt.2 hit)
  have habs : |(i : ℝ) - (t : ℝ)| = (t : ℝ) - (i : ℝ) := by
    rw [abs_sub_comm, abs_of_pos hsub_pos]
  have h1 : gradDrift (perfPredGrad 𝒟 gradℓ) i t ≤ μHat * ΔBar * ((t : ℝ) - (i : ℝ)) := by
    calc gradDrift (perfPredGrad 𝒟 gradℓ) i t
        ≤ θ * β * |(i : ℝ) - (t : ℝ)| := gradDrift_perfPredGrad_le hθ hε hβ hW hlip hint i t
      _ = μHat * ΔBar * ((t : ℝ) - (i : ℝ)) := by
          rw [habs, mul_div_cancel₀ _ hμHat.ne']
  refine ⟨h1, fun s hs ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gradDrift_nonneg _ i t) h1 2) hs)⟩

end PerformativePrediction

/-! ### Example 4: Optimality of the Parameter Regime `γ < μ` -/

section RegimeOptimality

/-- Shifted quadratic decision-dependent objective
`quadDecObj a b x u = (1 / 2) * ‖u - a • x - b‖ ^ 2`. -/
def quadDecObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (b : H) (x u : H) : ℝ :=
  (1 / 2 : ℝ) * ‖u - a • x - b‖ ^ 2

/-- Unfolding identity for `quadDecObj`. -/
theorem quadDecObj_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (a : ℝ) (b : H) :
    quadDecObj a b = fun x u ↦ (1 / 2 : ℝ) * ‖u - a • x - b‖ ^ 2 := by
  rfl

/-- Evaluation formula for `quadDecObj`. -/
@[simp, grind =]
theorem quadDecObj_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (b x u : H) :
    quadDecObj a b x u = (1 / 2 : ℝ) * ‖u - a • x - b‖ ^ 2 := by
  rfl

/-- Gradient `quadDecGrad a b x u = u - a • x - b` of `quadDecObj a b x`. -/
def quadDecGrad {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℝ) (b : H) (x u : H) : H :=
  u - a • x - b

/-- Unfolding identity for `quadDecGrad`. -/
theorem quadDecGrad_def {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℝ) (b : H) :
    quadDecGrad a b = fun x u ↦ u - a • x - b := by
  rfl

/-- Evaluation formula for `quadDecGrad`. -/
@[simp, grind =]
theorem quadDecGrad_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (a : ℝ) (b x u : H) :
    quadDecGrad a b x u = u - a • x - b := by
  rfl

/-- For every `x : H`, `quadDecObj a b x` is `1`-strongly convex and `1`-smooth with gradient
`quadDecGrad a b x`. -/
theorem isSmoothStronglyConvex_quadDecObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : ℝ) (b x : H) :
    IsSmoothStronglyConvex 1 1 (quadDecObj a b x) (quadDecGrad a b x) := by
  have heq : quadDecObj a b x =
      fun u ↦ Optimization.leastSquaresObj (ContinuousLinearMap.id ℝ H) (a • x + b) u + 0 := by
    ext u
    simp only [quadDecObj_apply, Optimization.leastSquaresObj_apply, ContinuousLinearMap.id_apply,
      add_zero]
    congr 2; abel_nf
  rw [isSmoothStronglyConvex_iff, heq]
  refine ⟨one_pos, one_pos,
    strongConvexOn_half_norm_clm_sq_add (ContinuousLinearMap.id ℝ H) (a • x + b) 0
      (fun v ↦ by simp), ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hnorm : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ (u - (a • x + b))) (u - (a • x + b)) := by
      simpa only [one_div, one_smul] using
        (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H) (L := 1) zero_le_one).hasFDerivAt
          (u - (a • x + b))
    have hsub_aff : HasFDerivAt (fun z : H ↦ z - (a • x + b)) (ContinuousLinearMap.id ℝ H) u :=
      (hasFDerivAt_id u).sub_const (a • x + b)
    have hcomp : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - (a • x + b)‖ ^ 2 + 0)
        ((innerSL ℝ (u - (a • x + b))).comp (ContinuousLinearMap.id ℝ H)) u := by
      simpa only [Function.comp_def] using (hnorm.comp u hsub_aff).add_const (0 : ℝ)
    simp only [Optimization.leastSquaresObj_apply, ContinuousLinearMap.id_apply]
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [quadDecGrad_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply]
    congr 1; abel
  · have hsub : quadDecGrad a b x u - quadDecGrad a b x v = u - v := by
      simp only [quadDecGrad_apply]; abel
    rw [hsub, one_mul]

/-- Pointwise decision sensitivity `‖quadDecGrad a b x u - quadDecGrad a b y u‖ = a * ‖x - y‖` for
`0 ≤ a`. -/
theorem norm_quadDecGrad_sub_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (b x y u : H) :
    ‖quadDecGrad a b x u - quadDecGrad a b y u‖ = a * ‖x - y‖ := by
  have hsub : quadDecGrad a b x u - quadDecGrad a b y u = -(a • (x - y)) := by
    simp only [quadDecGrad_apply, smul_sub]; abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ha]

/-- On any nontrivial Hilbert space `H`, the decision-sensitivity ratio supremum of
`quadDecGrad a b` for `0 ≤ a` equals `a`. -/
theorem quadDec_sensitivity_sSup_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {a : ℝ} (ha : 0 ≤ a) (b : H) :
    sSup {r : ℝ | ∃ (u x y : H), x ≠ y ∧
      r = ‖quadDecGrad a b x u - quadDecGrad a b y u‖ / ‖x - y‖} = a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hset : {r : ℝ | ∃ (u x y : H), x ≠ y ∧
      r = ‖quadDecGrad a b x u - quadDecGrad a b y u‖ / ‖x - y‖} = {a} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, x, y, hxy, rfl⟩
      rw [norm_quadDecGrad_sub_eq ha b x y u, mul_div_cancel_right₀ a
        (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))]
    · rintro hr_eq
      rw [hr_eq]
      refine ⟨0, v, 0, hv, ?_⟩
      rw [norm_quadDecGrad_sub_eq ha b v 0 0, sub_zero, mul_div_cancel_right₀ a
        (norm_ne_zero_iff.2 hv)]
  rw [hset, csSup_singleton]

/-- Whenever `a • x + b ∈ C` for a nonempty closed convex set `C`, the decoupled best-response map
`eqMap (quadDecObj a b) (charIndicator C) x` equals `a • x + b`. -/
theorem eqMap_quadDecObj_charIndicator_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (a : ℝ) (b x : H) (hmem : a • x + b ∈ C) :
    eqMap (quadDecObj a b) (charIndicator C) x = a • x + b := by
  rw [eqMap_def]
  symm
  refine eq_compMinimizer_of_isMin (isSmoothStronglyConvex_quadDecObj a b x)
    (VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨hne, hcl, hconv⟩) fun z ↦ ?_
  have hval0 :
      TauCeti.erealCompositeObj (quadDecObj a b x) (charIndicator C) (a • x + b) = 0 := by
    rw [TauCeti.erealCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hmem,
      quadDecObj_apply, show a • x + b - a • x - b = 0 by abel, norm_zero]
    norm_num
  rw [hval0, TauCeti.erealCompositeObj_def]
  by_cases hz : z ∈ C
  · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero, EReal.coe_nonneg, quadDecObj_apply]
    positivity
  · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.coe_add_top]
    exact le_top

/-- With zero regularizer `r = 0`, `eqMap (quadDecObj a b) 0 x = a • x + b`. -/
theorem eqMap_quadDecObj_zero_reg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : ℝ) (b x : H) :
    eqMap (quadDecObj a b) 0 x = a • x + b := by
  rw [← VariationalAnalysis.charIndicator_univ]
  exact eqMap_quadDecObj_charIndicator_of_mem ⟨0, trivial⟩ isClosed_univ convex_univ a b x trivial

/-- Boundary failure at `γ = μ = 1`: for `a = 1`, `b ≠ 0`, and `r = 0`, no equilibrium point exists
(`∀ xBar, eqMap (quadDecObj 1 b) 0 xBar ≠ xBar`). -/
theorem quadDecObj_no_equilibrium_boundary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {b : H} (hb : b ≠ 0) (xBar : H) :
    eqMap (quadDecObj 1 b) 0 xBar ≠ xBar := by
  rw [eqMap_quadDecObj_zero_reg, one_smul]
  intro h
  exact hb (add_eq_left.1 h)

/-- Strict orthant shift: for `a ≥ 1`, `b > 0` coordinatewise, and `x ≥ 0` coordinatewise,
`eqMap (quadDecObj a b) (charIndicator (ProperCone.nonnegOrthant (Fin d))) x = a • x + b` and
every coordinate strictly increases. -/
theorem eqMap_quadDecObj_nonnegOrthant_of_nonneg {d : ℕ} {a : ℝ} (ha : 1 ≤ a)
    {b x : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 ≤ x j) :
    let rOrth := charIndicator (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))
    eqMap (quadDecObj a b) rOrth x = a • x + b ∧
      ∀ j : Fin d, x j < eqMap (quadDecObj a b) rOrth x j := by
  intro rOrth
  have hmem : a • x + b ∈ (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
    intro j
    have ha0 : 0 ≤ a := zero_le_one.trans ha
    change 0 ≤ a * x j + b j
    nlinarith [hx j, hb j]
  have heq : eqMap (quadDecObj a b) rOrth x = a • x + b :=
    eqMap_quadDecObj_charIndicator_of_mem ⟨0, (ProperCone.nonnegOrthant (Fin d)).zero_mem⟩
      (ProperCone.nonnegOrthant (Fin d)).isClosed (ProperCone.nonnegOrthant (Fin d)).convex
      a b x hmem
  refine ⟨heq, fun j ↦ ?_⟩
  rw [heq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [hx j, hb j]

/-- Supercritical failure across `[μ, ∞)`: for `0 < d`, every `a ≥ 1` (giving decision sensitivity
`γ = a ≥ 1 = μ`), and `b > 0` coordinatewise on `EuclideanSpace ℝ (Fin d)`, no equilibrium point
exists for `quadDecObj a b` with the nonnegative orthant indicator. -/
theorem quadDecObj_no_equilibrium_supercritical {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 1 ≤ a)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 < b j) (xBar : EuclideanSpace ℝ (Fin d)) :
    eqMap (quadDecObj a b)
      (charIndicator (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d)))) xBar ≠
      xBar := by
  intro hfix
  let K : Set (EuclideanSpace ℝ (Fin d)) := ProperCone.nonnegOrthant (Fin d)
  have hrK : InGamma0 (charIndicator K) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨0, (ProperCone.nonnegOrthant (Fin d)).zero_mem⟩,
        (ProperCone.nonnegOrthant (Fin d)).isClosed, (ProperCone.nonnegOrthant (Fin d)).convex⟩
  have hne_top : charIndicator K (eqMap (quadDecObj a b) (charIndicator K) xBar) ≠ ⊤ := by
    rw [eqMap_def]
    exact regularizer_compMinimizer_ne_top (isSmoothStronglyConvex_quadDecObj a b xBar) hrK
  rw [hfix, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hne_top
  have hxBar : ∀ j : Fin d, 0 ≤ xBar j := ProperCone.mem_nonnegOrthant_iff.1 hne_top
  have hlt := (eqMap_quadDecObj_nonnegOrthant_of_nonneg ha hb hxBar).2 ⟨0, hd⟩
  rw [hfix] at hlt
  exact lt_irrefl _ hlt

end RegimeOptimality

end Papers.arxiv_2108_07356
