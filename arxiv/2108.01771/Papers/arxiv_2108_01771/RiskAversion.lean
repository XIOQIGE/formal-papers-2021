module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v1, 2021), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.ConditionalProbability

/-!
# Quantification of Risk Aversion via Exponential Utility and Conditional Value-at-Risk

This module formalizes Section II ("Quantification of Risk Aversion") and the Accompanying
Supplementary Material ("Notes Regarding Exponential Utility") of Smith and Chapman
(arXiv:2108.01771):

1. **Section II-A Pedagogical Example** (`root.tex` lines 189–249):
   quadratic disturbance cost `Papers.arxiv_2108_01771.pedagogicalCost`
   (`\phi(u, w) = u^2 + (w + u)^2`), its expected value under a zero-mean disturbance `W`,
   risk-neutral optimality at `u = 0`, and the certainty equivalent
   `Papers.arxiv_2108_01771.certaintyEquivalent` (`\eqref{define_ce}`).
2. **Section II-C Exponential Utility & Supplementary Material** (`root.tex` lines 44, 310–341,
   1212; `supp_material.tex` lines 3–98):
   subjective utility mapping `Papers.arxiv_2108_01771.expUtilityMap`
   (`\varphi(y) = \exp((-\theta/2) y)`), Exponential Utility `Papers.arxiv_2108_01771.expUtility`
   and translated form `Papers.arxiv_2108_01771.expUtilityTranslated` (`\eqref{exputility}`),
   bridge to `ProbabilityTheory.entropicRisk`, translation invariance, Jensen lower bound,
   monotonicity, Supplementary Material Section 0.1 limit theorems (`\eqref{my55}`, `\eqref{my1}`,
   `\eqref{my22}`, `\eqref{my33}`, `\lim_{\theta \to 0} \rho_\theta(Z') = E(Z')`), and Section 0.2
   mean-variance series, Taylor derivative, and little-o remainder (`\eqref{expdef}`,
   `\eqref{phitheta}`, `\eqref{my4}`–`\eqref{my7}`, `\eqref{approx2}`,
   `\frac{\mathrm{d}}{\mathrm{d}\theta}\big|_{\theta=0} \rho_\theta(Y) =
   -\frac{1}{4}\mathrm{var}(Y)`).
3. **Section II-D Conditional Value-at-Risk** (`root.tex` lines 228, 343–373, 554, 635, 1060):
   Value-at-Risk `Papers.arxiv_2108_01771.paperVaR`, Rockafellar–Uryasev objective
   `Papers.arxiv_2108_01771.paperCVaRObj`, and Conditional Value-at-Risk
   `Papers.arxiv_2108_01771.paperCVaR` (`\eqref{cvardef}`), bridges to
   `ProbabilityTheory.rvValueAtRisk`, `ProbabilityTheory.rockafellarUryasevObj`,
   `ProbabilityTheory.rvExpectedShortfall`, the average-quantile integral, conditional expectation
   representation at continuous CDFs (`\mathrm{CVaR}_\alpha(Z) =
   E[Z \mid Z \ge \mathrm{VaR}_\alpha(Z)]`),
   attainment at `\mathrm{VaR}_\alpha(Z)` (`\eqref{howencoderiskcvar}`), `\mathrm{CVaR}_1(Z) =
   E(Z)`, cash-translation equivariance (Footnote 11), the nonnegative cost upper bound
   `\mathrm{CVaR}_\alpha(Z') \le \frac{1}{\alpha} E(Z')`, and the monotone trade-off between
   `\mathrm{VaR}_\alpha(Z)` and `E(\max\{Z - \mathrm{VaR}_\alpha(Z), 0\})`.

## Main declarations

* `Papers.arxiv_2108_01771.pedagogicalCost`,
  `Papers.arxiv_2108_01771.certaintyEquivalent`: Section II-A quadratic cost
  `\phi(u, w) = u^2 + (w + u)^2` and certainty equivalent `\mathrm{ce}_\gamma`.
* `Papers.arxiv_2108_01771.expUtilityMap`, `Papers.arxiv_2108_01771.expUtility`,
  `Papers.arxiv_2108_01771.expUtilityTranslated`, `Papers.arxiv_2108_01771.phiTheta`:
  Exponential Utility transformation, functional, translated form, and moment-series excess
  `\phi_\theta`.
* `Papers.arxiv_2108_01771.hasDerivAt_integral_exp_neg_half`,
  `Papers.arxiv_2108_01771.tendsto_integral_mul_exp_neg_half_zero`,
  `Papers.arxiv_2108_01771.tendsto_integral_exp_neg_half_zero`,
  `Papers.arxiv_2108_01771.tendsto_expUtility_zero`,
  `Papers.arxiv_2108_01771.phiTheta_bounds_of_moments_le`,
  `Papers.arxiv_2108_01771.hasDerivAt_expUtility_zero`,
  `Papers.arxiv_2108_01771.expUtility_sub_meanVarianceApprox_isLittleO`: Supplementary Material
  limit and mean-variance approximation theorems.
* `Papers.arxiv_2108_01771.paperVaR`, `Papers.arxiv_2108_01771.paperCVaRObj`,
  `Papers.arxiv_2108_01771.paperCVaR`, `Papers.arxiv_2108_01771.paperCVaR_eq_cond_integral`:
  Section II-D Value-at-Risk and Conditional Value-at-Risk in the paper's tail-fraction `\alpha`
  parametrization, together with representation, attainment, translation, upper-bound, and
  trade-off theorems.

## Source correspondence

* Section II-A (`root.tex` lines 189–249, `\eqref{define_ce}`, `\eqref{define_cvar_informal}`):
  `pedagogicalCost`, `integral_pedagogicalCost_of_integral_zero`,
  `integral_pedagogicalCost_zero_le`, `integral_pedagogicalCost_zero_lt_of_ne_zero`,
  `integral_pedagogicalCost_eq_zero_iff`, `certaintyEquivalent`.
* Section II-C (`root.tex` lines 44, 310–341, 1212, `\eqref{exputility}`, `\eqref{approx2}`) and
  Supplementary Material (`supp_material.tex` lines 3–98, `\eqref{my1}`–`\eqref{my7}`):
  `expUtilityMap`, `expUtility`, `expUtilityTranslated`, `expUtilityTranslated_eq_expUtility`,
  `abs_deriv_exp_neg_half_le`, `integrable_mul_exp_of_memLp_two`,
  `zero_mem_interior_integrableExpSet_of_memLp_Icc`, `hasDerivAt_integral_exp_neg_half`,
  `tendsto_integral_mul_exp_neg_half_zero`, `tendsto_integral_exp_neg_half_zero`,
  `tendsto_expUtility_zero`, `tendsto_expUtilityTranslated_zero`, `memLp_two_of_bdd`,
  `exp_neg_half_mul_eq_tsum`, `phiTheta`, `phiTheta_bounds_of_moments_le`,
  `exists_neg_theta_phiTheta_le_one`, `log_one_add_eq_tsum`, `secondOrder_cumulant_eq_variance`,
  `meanVarianceApprox_translated_eq`, `hasDerivAt_expUtility_zero`,
  `expUtility_sub_meanVarianceApprox_isLittleO`,
  `expUtilityTranslated_sub_meanVarianceApprox_isLittleO`.
* Section II-D, Section III-C, and Section V-B (`root.tex` lines 44, 343–373, 554, 635, 1060,
  `\eqref{cvardef}`, `\eqref{howencoderiskcvar}`):
  `paperVaR`, `paperCVaRObj`, `paperCVaR`, `paperVaR_eq_rvValueAtRisk`,
  `paperCVaRObj_eq_rockafellarUryasevObj`, `paperCVaR_eq_rvExpectedShortfall`,
  `paperCVaR_eq_average_quantile`, `probReal_ge_paperVaR_eq`, `paperCVaR_eq_cond_integral`,
  `isLeast_range_paperCVaRObj`, `paperCVaR_eq_paperVaR_add_exceedance`, `paperCVaR_one`,
  `paperCVaR_add_const`, `paperCVaR_le_inv_mul_integral_of_nonneg`, `paperVaR_antitoneOn`,
  `expectedExceedance_monotoneOn`, `paperCVaR_antitoneOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_01771

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Section II-A: Pedagogical example and certainty equivalent -/

section PedagogicalExample

/-- Quadratic cost function `\phi(u, w) := u^2 + (w + u)^2` from Section II-A (`root.tex` line
190), where `u` is the control input and `w` is a disturbance realization. -/
def pedagogicalCost (u w : ℝ) : ℝ := u ^ 2 + (w + u) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2108_01771.pedagogicalCost`. -/
lemma pedagogicalCost_def (u w : ℝ) : pedagogicalCost u w = u ^ 2 + (w + u) ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.pedagogicalCost`. -/
@[simp, grind =]
lemma pedagogicalCost_apply (u w : ℝ) : pedagogicalCost u w = u ^ 2 + (w + u) ^ 2 := rfl

/-- Expanded polynomial form `\phi(u, w) = 2 u^2 + 2 u w + w^2` of `pedagogicalCost`. -/
theorem pedagogicalCost_eq_quad (u w : ℝ) :
    pedagogicalCost u w = 2 * u ^ 2 + 2 * u * w + w ^ 2 := by
  rw [pedagogicalCost_apply]; ring

/-- `pedagogicalCost u w` is nonnegative for all `u, w : ℝ`. -/
theorem pedagogicalCost_nonneg (u w : ℝ) : 0 ≤ pedagogicalCost u w := by
  rw [pedagogicalCost_apply]; positivity

/-- At control input `u = 0`, `pedagogicalCost 0 w = w ^ 2`. -/
@[grind =]
theorem pedagogicalCost_zero_left (w : ℝ) : pedagogicalCost 0 w = w ^ 2 := by
  rw [pedagogicalCost_apply]; ring

/-- If `W` and `W^2` are integrable on a finite measure space, then `ω ↦ pedagogicalCost u (W ω)`
is integrable for every control input `u : ℝ`. -/
theorem integrable_pedagogicalCost {P : Measure Ω} [IsFiniteMeasure P] (u : ℝ)
    {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P) :
    Integrable (fun ω ↦ pedagogicalCost u (W ω)) P := by
  have heq : (fun ω ↦ pedagogicalCost u (W ω)) =
      fun ω ↦ (2 * u ^ 2 + 2 * u * W ω) + (W ω) ^ 2 :=
    funext fun ω ↦ pedagogicalCost_eq_quad u (W ω)
  have h1 : Integrable (fun ω ↦ 2 * u ^ 2 + 2 * u * W ω) P :=
    (integrable_const (2 * u ^ 2)).add (hW.const_mul (2 * u))
  exact heq ▸ h1.add hW2

/-- Expected value of the pedagogical quadratic cost under a zero-mean disturbance `W`
(`root.tex` lines 190–193): `E(\phi(u, W)) = 2 u^2 + E(W^2)`. -/
theorem integral_pedagogicalCost_of_integral_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ℝ) {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P)
    (hW0 : ∫ ω, W ω ∂P = 0) :
    ∫ ω, pedagogicalCost u (W ω) ∂P = 2 * u ^ 2 + ∫ ω, (W ω) ^ 2 ∂P := by
  have heq : (fun ω ↦ pedagogicalCost u (W ω)) =
      fun ω ↦ (2 * u ^ 2 + 2 * u * W ω) + (W ω) ^ 2 :=
    funext fun ω ↦ pedagogicalCost_eq_quad u (W ω)
  have h1 : Integrable (fun ω ↦ 2 * u ^ 2 + 2 * u * W ω) P :=
    (integrable_const (2 * u ^ 2)).add (hW.const_mul (2 * u))
  rw [heq, integral_add h1 hW2,
    integral_add (integrable_const (2 * u ^ 2)) (hW.const_mul (2 * u)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hW0, mul_zero, add_zero]

/-- Risk-neutral optimality of `u = 0` (`root.tex` lines 192–193, 234): under any zero-mean
disturbance `W`, `u = 0` minimizes `E(\phi(u, W))` over all `u : ℝ`. -/
theorem integral_pedagogicalCost_zero_le {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ℝ) {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P)
    (hW0 : ∫ ω, W ω ∂P = 0) :
    ∫ ω, pedagogicalCost 0 (W ω) ∂P ≤ ∫ ω, pedagogicalCost u (W ω) ∂P := by
  rw [integral_pedagogicalCost_of_integral_zero 0 hW hW2 hW0,
    integral_pedagogicalCost_of_integral_zero u hW hW2 hW0]
  have hnonneg : 0 ≤ 2 * u ^ 2 := by positivity
  linarith

/-- Strict risk-neutral optimality of `u = 0` (`root.tex` lines 192–193): for every `u ≠ 0`,
`E(\phi(0, W)) < E(\phi(u, W))` whenever `E(W) = 0`. -/
theorem integral_pedagogicalCost_zero_lt_of_ne_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ} (hu : u ≠ 0) {W : Ω → ℝ} (hW : Integrable W P)
    (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P) (hW0 : ∫ ω, W ω ∂P = 0) :
    ∫ ω, pedagogicalCost 0 (W ω) ∂P < ∫ ω, pedagogicalCost u (W ω) ∂P := by
  rw [integral_pedagogicalCost_of_integral_zero 0 hW hW2 hW0,
    integral_pedagogicalCost_of_integral_zero u hW hW2 hW0]
  have hpos : 0 < 2 * u ^ 2 := by positivity
  linarith

/-- Unique risk-neutral minimizer characterization (`root.tex` lines 192–193):
`E(\phi(u, W)) = E(\phi(0, W)) ↔ u = 0`. -/
theorem integral_pedagogicalCost_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ℝ) {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P)
    (hW0 : ∫ ω, W ω ∂P = 0) :
    ∫ ω, pedagogicalCost u (W ω) ∂P = ∫ ω, pedagogicalCost 0 (W ω) ∂P ↔ u = 0 := by
  refine ⟨fun heq ↦ ?_, fun hu ↦ by rw [hu]⟩
  by_contra hu
  exact (integral_pedagogicalCost_zero_lt_of_ne_zero hu hW hW2 hW0).ne' heq

/-- Mean-variance certainty equivalent objective (`\eqref{define_ce}`, `root.tex` line 208):
`\mathrm{ce}_\gamma(Y) := E(Y) + \gamma \cdot \mathrm{var}(Y)`. -/
noncomputable def certaintyEquivalent (P : Measure Ω) (γ : ℝ) (Y : Ω → ℝ) : ℝ :=
  (∫ ω, Y ω ∂P) + γ * ProbabilityTheory.variance Y P

/-- Definitional unfolding of `Papers.arxiv_2108_01771.certaintyEquivalent`. -/
lemma certaintyEquivalent_def (P : Measure Ω) (γ : ℝ) (Y : Ω → ℝ) :
    certaintyEquivalent P γ Y = (∫ ω, Y ω ∂P) + γ * ProbabilityTheory.variance Y P := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.certaintyEquivalent`. -/
@[simp, grind =]
lemma certaintyEquivalent_apply (P : Measure Ω) (γ : ℝ) (Y : Ω → ℝ) :
    certaintyEquivalent P γ Y = (∫ ω, Y ω ∂P) + γ * ProbabilityTheory.variance Y P := rfl

/-- At risk-aversion weight `\gamma = 0`, the certainty equivalent coincides with the risk-neutral
expectation `E(Y)` (`root.tex` line 211). -/
@[grind =]
theorem certaintyEquivalent_zero (P : Measure Ω) (Y : Ω → ℝ) :
    certaintyEquivalent P 0 Y = ∫ ω, Y ω ∂P := by simp [certaintyEquivalent_apply]

/-- Cash-translation equivariance of `certaintyEquivalent` on a probability space. -/
theorem certaintyEquivalent_add_const {P : Measure Ω} [IsProbabilityMeasure P] (γ : ℝ)
    {Y : Ω → ℝ} (hY : Integrable Y P) (c : ℝ) :
    certaintyEquivalent P γ (fun ω ↦ Y ω + c) = certaintyEquivalent P γ Y + c := by
  rw [certaintyEquivalent_apply, certaintyEquivalent_apply,
    integral_add hY (integrable_const c), integral_const, probReal_univ, one_smul,
    ProbabilityTheory.variance_add_const hY.aestronglyMeasurable c]
  ring

end PedagogicalExample

/-! ### Section II-C: Exponential Utility and Supplementary Material -/

section ExponentialUtility

/-- Subjective utility transformation `\varphi(y) = \nu_\theta(y) := \exp((-\theta / 2) y)`
(`root.tex` lines 44, 1212). -/
noncomputable def expUtilityMap (θ y : ℝ) : ℝ := Real.exp ((-θ / 2) * y)

/-- Definitional unfolding of `Papers.arxiv_2108_01771.expUtilityMap`. -/
lemma expUtilityMap_def (θ y : ℝ) : expUtilityMap θ y = Real.exp ((-θ / 2) * y) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.expUtilityMap`. -/
@[simp, grind =]
lemma expUtilityMap_apply (θ y : ℝ) : expUtilityMap θ y = Real.exp ((-θ / 2) * y) := rfl

/-- At `y = 0`, `expUtilityMap θ 0 = 1`. -/
@[grind =]
theorem expUtilityMap_zero (θ : ℝ) : expUtilityMap θ 0 = 1 := by simp [expUtilityMap_apply]

/-- For risk-averse parameters `\theta < 0`, the subjective utility transformation
`y ↦ expUtilityMap θ y` is strictly increasing (`root.tex` line 44). -/
theorem strictMono_expUtilityMap {θ : ℝ} (hθ : θ < 0) : StrictMono (expUtilityMap θ) := fun _ _ h ↦
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (by linarith))

/-- The subjective utility transformation `y ↦ expUtilityMap θ y` is convex on `Set.univ`
(`root.tex` line 44). -/
theorem convexOn_expUtilityMap (θ : ℝ) : ConvexOn ℝ Set.univ (expUtilityMap θ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expUtilityMap_apply, smul_eq_mul]
  rw [(by ring : (-θ / 2) * (a * x + b * y) = a * ((-θ / 2) * x) + b * ((-θ / 2) * y))]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Exponential Utility functional (`\eqref{exputility}`, `root.tex` line 315):
`\rho_\theta(Z) := (-2 / \theta) \log E(\exp((-\theta / 2) Z))`. -/
noncomputable def expUtility (P : Measure Ω) (θ : ℝ) (Z : Ω → ℝ) : ℝ :=
  (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z ω) ∂P)

/-- Definitional unfolding of `Papers.arxiv_2108_01771.expUtility`. -/
lemma expUtility_def (P : Measure Ω) (θ : ℝ) (Z : Ω → ℝ) :
    expUtility P θ Z = (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z ω) ∂P) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.expUtility`. -/
@[simp, grind =]
lemma expUtility_apply (P : Measure Ω) (θ : ℝ) (Z : Ω → ℝ) :
    expUtility P θ Z = (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z ω) ∂P) := rfl

/-- Lower-bound-translated Exponential Utility functional (`\eqref{exputility}`, `root.tex` line
315): `\underline{b} + (-2 / \theta) \log E(\exp((-\theta / 2) Z'))`. -/
noncomputable def expUtilityTranslated (P : Measure Ω) (θ b : ℝ) (Z' : Ω → ℝ) : ℝ :=
  b + (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P)

/-- Definitional unfolding of `Papers.arxiv_2108_01771.expUtilityTranslated`. -/
lemma expUtilityTranslated_def (P : Measure Ω) (θ b : ℝ) (Z' : Ω → ℝ) :
    expUtilityTranslated P θ b Z' =
      b + (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.expUtilityTranslated`. -/
@[simp, grind =]
lemma expUtilityTranslated_apply (P : Measure Ω) (θ b : ℝ) (Z' : Ω → ℝ) :
    expUtilityTranslated P θ b Z' =
      b + (-2 / θ) * Real.log (∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) := rfl

/-- `expUtilityTranslated P θ b Z'` is `b + expUtility P θ Z'`. -/
theorem expUtilityTranslated_eq_add_expUtility (P : Measure Ω) (θ b : ℝ) (Z' : Ω → ℝ) :
    expUtilityTranslated P θ b Z' = b + expUtility P θ Z' := rfl

/-- Bridge identifying `expUtility P θ Z` with `ProbabilityTheory.entropicRisk P (-θ / 2) Z`. -/
theorem expUtility_eq_entropicRisk (P : Measure Ω) (θ : ℝ) (Z : Ω → ℝ) :
    expUtility P θ Z = ProbabilityTheory.entropicRisk P (-θ / 2) Z := by
  rw [expUtility_apply, ProbabilityTheory.entropicRisk_apply]; congr 1; ring

/-- Cash-translation equivariance of `expUtility` when `\exp((-\theta / 2) Z')` is integrable and
`\theta \ne 0`. -/
theorem expUtility_add_const_of_integrable_exp {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : ℝ} (hθ : θ ≠ 0) {Z' : Ω → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) P) (b : ℝ) :
    expUtility P θ (fun ω ↦ Z' ω + b) = expUtility P θ Z' + b := by
  rw [expUtility_eq_entropicRisk, expUtility_eq_entropicRisk]
  exact ProbabilityTheory.entropicRisk_add_const_of_integrable_exp
    (div_ne_zero (neg_ne_zero.mpr hθ) two_ne_zero) hexp b

/-- Equation `\eqref{exputility}` (`root.tex` lines 315, 320): for `Z = \underline{b} + Z'`,
`\underline{b} + \frac{-2}{\theta}\log E(e^{\frac{-\theta}{2} Z'}) =
\frac{-2}{\theta}\log E(e^{\frac{-\theta}{2} Z})`. -/
theorem expUtilityTranslated_eq_expUtility {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : ℝ} (hθ : θ ≠ 0) (b : ℝ) {Z' Z : Ω → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) P) (hZ : Z = fun ω ↦ b + Z' ω) :
    expUtilityTranslated P θ b Z' = expUtility P θ Z := by
  subst hZ
  have hcomm : (fun ω ↦ b + Z' ω) = fun ω ↦ Z' ω + b := funext fun ω ↦ add_comm b (Z' ω)
  rw [expUtilityTranslated_eq_add_expUtility, hcomm,
    expUtility_add_const_of_integrable_exp hθ hexp b, add_comm]

/-- Exponential Utility of a deterministic constant `c` equals `c` for `\theta \ne 0`. -/
theorem expUtility_const (P : Measure Ω) [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ ≠ 0) (c : ℝ) :
    expUtility P θ (fun _ ↦ c) = c := by
  rw [expUtility_eq_entropicRisk]
  exact ProbabilityTheory.entropicRisk_const P (div_ne_zero (neg_ne_zero.mpr hθ) two_ne_zero) c

/-- Jensen lower bound for Exponential Utility when `\theta < 0`: `E(Z) \le \rho_\theta(Z)` for
bounded measurable `Z`. -/
theorem integral_le_expUtility {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ < 0)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω ∂P ≤ expUtility P θ Z := by
  rw [expUtility_eq_entropicRisk]
  exact ProbabilityTheory.integral_le_entropicRisk (by linarith) hZ_meas hZ_bdd

/-- Almost-everywhere monotonicity of Exponential Utility for `\theta < 0` on bounded measurable
costs. -/
theorem expUtility_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℝ} (hθ : θ < 0)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ᵐ[P] Y) :
    expUtility P θ X ≤ expUtility P θ Y := by
  rw [expUtility_eq_entropicRisk, expUtility_eq_entropicRisk]
  exact ProbabilityTheory.entropicRisk_mono_ae (by linarith) hX_meas hX_bdd hY_meas hY_bdd hXY

/-! ### Supplementary Material Section 0.1: Note Regarding Limit -/

/-- Derivative and integrand envelope bounds `\eqref{my55}` and `(5)` (`supp_material.tex` lines
21, 31): for `a < 0`, `\theta \in [a, b]`, and `0 \le z`,
`|(-1/2) z \exp((-\theta/2) z)| \le (1/2) z \exp((|a|/2) z)` and
`|z \exp((-\theta/2) z)| \le z \exp((|a|/2) z)`. -/
theorem abs_deriv_exp_neg_half_le {a b θ z : ℝ} (ha : a < 0) (hθ : θ ∈ Set.Icc a b)
    (hz : 0 ≤ z) :
    |(-1 / 2) * z * Real.exp ((-θ / 2) * z)| ≤ (1 / 2) * z * Real.exp ((|a| / 2) * z) ∧
      |z * Real.exp ((-θ / 2) * z)| ≤ z * Real.exp ((|a| / 2) * z) := by
  have hθa : -θ ≤ |a| := by rw [abs_of_neg ha]; linarith [hθ.1]
  have hexp : Real.exp ((-θ / 2) * z) ≤ Real.exp ((|a| / 2) * z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz)
  have h2 : |z * Real.exp ((-θ / 2) * z)| ≤ z * Real.exp ((|a| / 2) * z) := by
    rw [abs_of_nonneg (mul_nonneg hz (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left hexp hz
  refine ⟨?_, h2⟩
  rw [(by ring : (-1 / 2 : ℝ) * z * Real.exp ((-θ / 2) * z) =
    (-1 / 2) * (z * Real.exp ((-θ / 2) * z))), abs_mul,
    (by norm_num : |(-1 / 2 : ℝ)| = 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- Hölder `L^2` integrability of the dominating envelopes
`\tilde{g} = \frac{1}{2} Z' e^{\frac{|a|}{2} Z'}` and `\bar{g} = Z' e^{\frac{|a|}{2} Z'}`
(`supp_material.tex` lines 27, 33). -/
theorem integrable_mul_exp_of_memLp_two {P : Measure Ω} (a : ℝ) {Z' : Ω → ℝ}
    (hZ' : MemLp Z' 2 P) (hexp : MemLp (fun ω ↦ Real.exp ((|a| / 2) * Z' ω)) 2 P) :
    Integrable (fun ω ↦ (1 / 2 : ℝ) * Z' ω * Real.exp ((|a| / 2) * Z' ω)) P ∧
      Integrable (fun ω ↦ Z' ω * Real.exp ((|a| / 2) * Z' ω)) P := by
  have hprod : Integrable (fun ω ↦ Z' ω * Real.exp ((|a| / 2) * Z' ω)) P :=
    hZ'.integrable_mul hexp
  exact ⟨by simpa only [mul_assoc] using hprod.const_mul (1 / 2 : ℝ), hprod⟩

/-- Under the Supplementary Material hypothesis that `\exp((-\theta / 2) Z') \in L^2(P)` for all
`\theta \in [a, b]` with `a < 0 < b` on a finite measure space (`supp_material.tex` line 7),
`-\theta / 2 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Z'\ P)` for all `\theta \in (a, b)`,
and in particular `0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Z'\ P)`. -/
theorem zero_mem_interior_integrableExpSet_of_memLp_Icc {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ θ ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) 2 P) :
    (∀ θ ∈ Set.Ioo a b, -θ / 2 ∈ interior (ProbabilityTheory.integrableExpSet Z' P)) ∧
      0 ∈ interior (ProbabilityTheory.integrableExpSet Z' P) := by
  have hsub : Set.Ioo (-b / 2) (-a / 2) ⊆ ProbabilityTheory.integrableExpSet Z' P := fun t ht ↦ by
    simpa [ProbabilityTheory.integrableExpSet, (by ring : -(-2 * t) / 2 = t)] using
      (hLp (-2 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).integrable one_le_two
  have hint_sub : Set.Ioo (-b / 2) (-a / 2) ⊆ interior (ProbabilityTheory.integrableExpSet Z' P) :=
    interior_maximal hsub isOpen_Ioo
  have hIoo : ∀ θ ∈ Set.Ioo a b, -θ / 2 ∈ interior (ProbabilityTheory.integrableExpSet Z' P) :=
    fun θ hθ ↦ hint_sub ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  exact ⟨hIoo, by simpa using hIoo 0 ⟨ha, hb⟩⟩

/-- Differentiation under the expectation `\eqref{my1}` (`supp_material.tex` line 9):
`\frac{\mathrm{d}}{\mathrm{d}\theta} E(\exp((-\theta / 2) Z')) =
-\frac{1}{2} E(Z' \exp((-\theta / 2) Z'))` for `\theta \in (a, b)`. -/
theorem hasDerivAt_integral_exp_neg_half {P : Measure Ω} [IsFiniteMeasure P]
    {a b θ : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P)
    (hθ : θ ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ ∫ ω, Real.exp ((-t / 2) * Z' ω) ∂P)
      ((-1 / 2) * ∫ ω, Z' ω * Real.exp ((-θ / 2) * Z' ω) ∂P) θ := by
  have hmem := (zero_mem_interior_integrableExpSet_of_memLp_Icc ha hb hLp).1 θ hθ
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) θ := by
    simpa using (hasDerivAt_id θ).neg.div_const (2 : ℝ)
  have hcomp := (ProbabilityTheory.hasDerivAt_mgf hmem).comp θ hlin
  rwa [mul_comm] at hcomp

/-- Limit identity `\eqref{my22}` (`supp_material.tex` line 10):
`\lim_{\theta \to 0} E(Z' \exp((-\theta / 2) Z')) = E(Z')`. -/
theorem tendsto_integral_mul_exp_neg_half_zero {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ ∫ ω, Z' ω * Real.exp ((-θ / 2) * Z' ω) ∂P) (𝓝 0) (𝓝 (∫ ω, Z' ω ∂P)) := by
  have h0 := (zero_mem_interior_integrableExpSet_of_memLp_Icc ha hb hLp).2
  have hcont : ContinuousAt (fun u : ℝ ↦ ∫ ω, Z' ω * Real.exp (u * Z' ω) ∂P) 0 := by
    simpa only [pow_one] using
      (ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real h0 1).continuousAt
  have hlin : Tendsto (fun θ : ℝ ↦ -θ / 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.neg.div_const (2 : ℝ)).tendsto 0)
  simpa only [Function.comp_def, zero_mul, Real.exp_zero, mul_one] using hcont.tendsto.comp hlin

/-- Limit identity `\eqref{my33}` (`supp_material.tex` line 11):
`\lim_{\theta \to 0} E(\exp((-\theta / 2) Z')) = 1` on a probability space. -/
theorem tendsto_integral_exp_neg_half_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ ∫ ω, Real.exp ((-θ / 2) * Z' ω) ∂P) (𝓝 0) (𝓝 1) := by
  have h0 := (zero_mem_interior_integrableExpSet_of_memLp_Icc ha hb hLp).2
  have hcont : ContinuousAt (ProbabilityTheory.mgf Z' P) 0 :=
    (ProbabilityTheory.differentiableAt_mgf h0).continuousAt
  have hlin : Tendsto (fun θ : ℝ ↦ -θ / 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.neg.div_const (2 : ℝ)).tendsto 0)
  have hcomp := hcont.tendsto.comp hlin
  rwa [ProbabilityTheory.mgf_zero] at hcomp

/-- Two-sided punctured limit of Exponential Utility at `\theta = 0` (`supp_material.tex` lines 5,
41): `\lim_{\theta \to 0} \rho_\theta(Z') = E(Z')`. -/
theorem tendsto_expUtility_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ expUtility P θ Z') (𝓝[≠] 0) (𝓝 (∫ ω, Z' ω ∂P)) := by
  have h0 := (zero_mem_interior_integrableExpSet_of_memLp_Icc ha hb hLp).2
  have hcgf_deriv : HasDerivAt (ProbabilityTheory.cgf Z' P) (∫ ω, Z' ω ∂P) (-0 / 2) := by
    have hd := (ProbabilityTheory.analyticAt_cgf h0).differentiableAt.hasDerivAt
    rw [ProbabilityTheory.deriv_cgf_zero h0, probReal_univ, div_one] at hd
    simpa using hd
  have hlin : HasDerivAt (fun θ : ℝ ↦ -θ / 2) (-1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.div_const (2 : ℝ)
  have hcomp : HasDerivAt (fun θ : ℝ ↦ ProbabilityTheory.cgf Z' P (-θ / 2))
      ((∫ ω, Z' ω ∂P) * (-1 / 2)) 0 :=
    HasDerivAt.comp (h₂ := ProbabilityTheory.cgf Z' P) (h := fun θ : ℝ ↦ -θ / 2) 0
      hcgf_deriv hlin
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).const_mul (-2 : ℝ)
  have heq : (fun x : ℝ ↦ (-2 : ℝ) * (x⁻¹ • (ProbabilityTheory.cgf Z' P (-(0 + x) / 2) -
      ProbabilityTheory.cgf Z' P (-0 / 2)))) = fun θ ↦ expUtility P θ Z' := by
    ext θ
    simp only [zero_add, neg_zero, zero_div, ProbabilityTheory.cgf_zero, sub_zero, smul_eq_mul]
    simp only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, expUtility_apply]
    ring
  rw [heq] at hslope
  convert hslope using 2
  ring

/-- Right-hand limit `\lim_{\theta \to 0^+} \rho_\theta(Z') = E(Z')` (`supp_material.tex` line
41). -/
theorem tendsto_expUtility_nhdsGT_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ expUtility P θ Z') (𝓝[>] 0) (𝓝 (∫ ω, Z' ω ∂P)) :=
  (tendsto_expUtility_zero ha hb hLp).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Left-hand limit `\lim_{\theta \to 0^-} \rho_\theta(Z') = E(Z')` (`supp_material.tex` line
41). -/
theorem tendsto_expUtility_nhdsLT_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ expUtility P θ Z') (𝓝[<] 0) (𝓝 (∫ ω, Z' ω ∂P)) :=
  (tendsto_expUtility_zero ha hb hLp).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)

/-- Translated Exponential Utility limit (`root.tex` line 330, `supp_material.tex` line 5):
`\lim_{\theta \to 0} \rho_{\theta,x}^\pi(Z) = \underline{b} + E_x^\pi(Z')`. -/
theorem tendsto_expUtilityTranslated_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (c : ℝ) {Z' : Ω → ℝ}
    (hLp : ∀ t ∈ Set.Icc a b, MemLp (fun ω ↦ Real.exp ((-t / 2) * Z' ω)) 2 P) :
    Tendsto (fun θ ↦ expUtilityTranslated P θ c Z') (𝓝[≠] 0) (𝓝 (c + ∫ ω, Z' ω ∂P)) :=
  tendsto_const_nhds.add (tendsto_expUtility_zero ha hb hLp)

/-- Remark in Supplementary Material Section 0.1 (`supp_material.tex` line 43): if `Z'` is
measurable and bounded on a finite measure space, then `Z' \in L^2(P)` and
`\exp((-\theta / 2) Z') \in L^2(P)` for every `\theta \in \mathbb{R}`. -/
theorem memLp_two_of_bdd {P : Measure Ω} [IsFiniteMeasure P] {Z' : Ω → ℝ}
    (hZ'_meas : Measurable Z') (hZ'_bdd : ∃ M, ∀ ω, |Z' ω| ≤ M) :
    MemLp Z' 2 P ∧ ∀ θ : ℝ, MemLp (fun ω ↦ Real.exp ((-θ / 2) * Z' ω)) 2 P := by
  rcases hZ'_bdd with ⟨M, hM⟩
  refine ⟨MemLp.of_bound hZ'_meas.aestronglyMeasurable M (ae_of_all _ hM), fun θ ↦
    MemLp.of_bound (hZ'_meas.const_mul (-θ / 2)).exp.aestronglyMeasurable
      (Real.exp (|-θ / 2| * max M 0)) (ae_of_all _ fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul (-θ / 2) (Z' ω)).trans_le
    (mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left M 0)) (abs_nonneg _))))

/-! ### Supplementary Material Section 0.2: Note Regarding Mean-Variance Approximation -/

/-- Exponential power-series identity `\eqref{expdef}` (`supp_material.tex` line 52):
`\exp((-\theta / 2) y) = \sum_{n=0}^\infty \frac{((-\theta / 2) y)^n}{n!}`. -/
theorem exp_neg_half_mul_eq_tsum (θ y : ℝ) :
    Real.exp ((-θ / 2) * y) = ∑' n : ℕ, ((-θ / 2) * y) ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Excess moment-generating quantity `\phi_\theta := E(\exp((-\theta / 2) Y)) - 1`
(`\eqref{phitheta}` and `\eqref{my5}`, `supp_material.tex` lines 61, 69). -/
noncomputable def phiTheta (P : Measure Ω) (θ : ℝ) (Y : Ω → ℝ) : ℝ :=
  (∫ ω, Real.exp ((-θ / 2) * Y ω) ∂P) - 1

/-- Definitional unfolding of `Papers.arxiv_2108_01771.phiTheta`. -/
lemma phiTheta_def (P : Measure Ω) (θ : ℝ) (Y : Ω → ℝ) :
    phiTheta P θ Y = (∫ ω, Real.exp ((-θ / 2) * Y ω) ∂P) - 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.phiTheta`. -/
@[simp, grind =]
lemma phiTheta_apply (P : Measure Ω) (θ : ℝ) (Y : Ω → ℝ) :
    phiTheta P θ Y = (∫ ω, Real.exp ((-θ / 2) * Y ω) ∂P) - 1 := rfl

/-- Term-by-term moment expansion `\eqref{phitheta}` and moment bounds `\eqref{my5}`–`\eqref{my7}`
(`supp_material.tex` lines 61, 68–80): for a nonnegative random variable `Y` on a probability space
with uniformly bounded moments `E(Y^n) \le M` (`n \ge 1`) and `\theta \le 0`,
`\phi_\theta = \sum_{n=0}^\infty \frac{(-\theta/2)^{n+1}}{(n+1)!} E(Y^{n+1})` and
`0 \le \phi_\theta \le M (\exp(-\theta / 2) - 1)`. -/
theorem phiTheta_bounds_of_moments_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω) {θ M : ℝ} (hθ : θ ≤ 0)
    (hmom : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω ↦ (Y ω) ^ n) P ∧ ∫ ω, (Y ω) ^ n ∂P ≤ M) :
    phiTheta P θ Y =
        (∑' n : ℕ, ((-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ∫ ω, (Y ω) ^ (n + 1) ∂P) ∧
      0 ≤ phiTheta P θ Y ∧
      phiTheta P θ Y ≤ M * (Real.exp (-θ / 2) - 1) := by
  have hθ_nonneg : 0 ≤ -θ / 2 := by linarith
  let G : ℕ → Ω → ℝ := fun n ω ↦ ((-θ / 2) ^ n / (n.factorial : ℝ)) * (Y ω) ^ n
  let F : ℕ → Ω → ℝ := fun n ω ↦ G (n + 1) ω
  have hG_nonneg : ∀ n ω, 0 ≤ G n ω := fun n ω ↦
    mul_nonneg (div_nonneg (pow_nonneg hθ_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (hY_nonneg ω) _)
  have hG_int : ∀ n : ℕ, Integrable (G n) P := by
    rintro (_ | n)
    · simp only [G, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact integrable_const 1
    · exact (hmom (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).1.const_mul _
  have hF_integral : ∀ n : ℕ, ∫ ω, F n ω ∂P =
      ((-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ∫ ω, (Y ω) ^ (n + 1) ∂P :=
    fun n ↦ integral_const_mul _ _
  have hF_norm_eq : ∀ n : ℕ, (fun ω ↦ ‖F n ω‖) = F n :=
    fun n ↦ funext fun ω ↦ Real.norm_of_nonneg (hG_nonneg (n + 1) ω)
  have hF_norm_le : ∀ n : ℕ, ∫ ω, ‖F n ω‖ ∂P ≤
      M * ((-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun n ↦ by
    rw [hF_norm_eq n, hF_integral n, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hmom (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2
      (div_nonneg (pow_nonneg hθ_nonneg _) (Nat.cast_nonneg _))
  have hsum_exp : Summable (fun n : ℕ ↦ (-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (-θ / 2))
  have hsum_F_norm : Summable (fun n : ℕ ↦ ∫ ω, ‖F n ω‖ ∂P) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun ω ↦ norm_nonneg _)
      hF_norm_le (hsum_exp.mul_left M)
  have hsum_G_norm : Summable (fun n : ℕ ↦ ∫ ω, ‖G n ω‖ ∂P) :=
    (summable_nat_add_iff 1).mp hsum_F_norm
  have hpt : (fun ω ↦ Real.exp ((-θ / 2) * Y ω)) = fun ω ↦ ∑' n : ℕ, G n ω := by
    ext ω; rw [exp_neg_half_mul_eq_tsum]; congr 1; ext n; dsimp only [G]; ring
  have hsum_G_int : Summable (fun n : ℕ ↦ ∫ ω, G n ω ∂P) :=
    hsum_G_norm.congr fun n ↦ by rw [funext fun ω ↦ Real.norm_of_nonneg (hG_nonneg n ω)]
  have hG0 : ∫ ω, G 0 ω ∂P = 1 := by simp [G]
  have hphi_eq : phiTheta P θ Y =
      ∑' n : ℕ, ((-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ∫ ω, (Y ω) ^ (n + 1) ∂P := by
    rw [phiTheta_apply, hpt, ← integral_tsum_of_summable_integral_norm hG_int hsum_G_norm,
      hsum_G_int.tsum_eq_zero_add, hG0, add_sub_cancel_left]
    exact tsum_congr hF_integral
  have hphi_nonneg : 0 ≤ phiTheta P θ Y := by
    rw [hphi_eq]
    exact tsum_nonneg fun n ↦ by rw [← hF_integral n]; exact integral_nonneg (hG_nonneg (n + 1))
  have hexp1 : Real.exp (-θ / 2) - 1 =
      ∑' n : ℕ, (-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have h1 := exp_neg_half_mul_eq_tsum θ 1
    rw [mul_one, (Real.summable_pow_div_factorial (-θ / 2)).tsum_eq_zero_add] at h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1; linarith
  have hphi_le : phiTheta P θ Y ≤ M * (Real.exp (-θ / 2) - 1) := by
    rw [hphi_eq, hexp1, ← tsum_mul_left]
    have hsum_lhs : Summable (fun n : ℕ ↦
        ((-θ / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ∫ ω, (Y ω) ^ (n + 1) ∂P) :=
      hsum_F_norm.congr fun n ↦ by rw [hF_norm_eq n, hF_integral n]
    refine hsum_lhs.tsum_le_tsum (fun n ↦ ?_) (hsum_exp.mul_left M)
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hmom (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2
      (div_nonneg (pow_nonneg hθ_nonneg _) (Nat.cast_nonneg _))
  exact ⟨hphi_eq, hphi_nonneg, hphi_le⟩

/-- Small-`\theta` existence of `0 \le M (\exp(-\theta / 2) - 1) < 1` (`supp_material.tex` line
81): for any `0 \le M`, there exists `\delta > 0` such that for all `\theta \in (-\delta, 0)`,
`0 \le M (\exp(-\theta / 2) - 1) < 1`. -/
theorem exists_neg_theta_phiTheta_le_one {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ θ ∈ Set.Ioo (-δ) 0,
      0 ≤ M * (Real.exp (-θ / 2) - 1) ∧ M * (Real.exp (-θ / 2) - 1) < 1 := by
  have hcont : Continuous (fun θ : ℝ ↦ M * (Real.exp (-θ / 2) - 1)) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · refine mul_nonneg hM (sub_nonneg.mpr ?_)
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hθ.2])
  · have hdist : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hθ.2]; linarith [hθ.1]
    have hlt := hδ hdist
    simp only [neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero,
      Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt

/-- Logarithmic power-series expansion `\eqref{my4}` (`supp_material.tex` lines 65, 83):
for `|z| < 1`, `\log(1 + z) = \sum_{n=0}^\infty \frac{(-1)^n z^{n+1}}{n + 1}`. -/
theorem log_one_add_eq_tsum {z : ℝ} (hz : |z| < 1) :
    Real.log (1 + z) = ∑' n : ℕ, (-1 : ℝ) ^ n * z ^ (n + 1) / (n + 1 : ℝ) := by
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_neg] : |-z| < 1)).mul_left (-1)
  rw [sub_neg_eq_add, neg_one_mul, neg_neg] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℝ) n]; ring

/-- Second-order cumulant reduction to variance (`supp_material.tex` lines 91–96):
for `Y \in L^2(P)` on a probability space,
`(-\theta/2) E(Y) + \frac{(-\theta/2)^2}{2} E(Y^2) - \frac{((-\theta/2) E(Y))^2}{2} =
(-\theta/2) E(Y) + \frac{(-\theta/2)^2}{2} \mathrm{var}(Y)`, and multiplying by `-2/\theta` for
`\theta \ne 0` yields `E(Y) - \frac{\theta}{4} \mathrm{var}(Y)`. -/
theorem secondOrder_cumulant_eq_variance {P : Measure Ω} [IsProbabilityMeasure P]
    (θ : ℝ) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    (-θ / 2) * (∫ ω, Y ω ∂P) + ((-θ / 2) ^ 2 / 2) * (∫ ω, (Y ω) ^ 2 ∂P) -
        ((-θ / 2) * (∫ ω, Y ω ∂P)) ^ 2 / 2 =
      (-θ / 2) * (∫ ω, Y ω ∂P) + ((-θ / 2) ^ 2 / 2) * ProbabilityTheory.variance Y P ∧
    (θ ≠ 0 →
      (-2 / θ) * ((-θ / 2) * (∫ ω, Y ω ∂P) +
        ((-θ / 2) ^ 2 / 2) * ProbabilityTheory.variance Y P) =
      (∫ ω, Y ω ∂P) - (θ / 4) * ProbabilityTheory.variance Y P) := by
  refine ⟨?_, fun hθ ↦ by field_simp [hθ]; ring⟩
  rw [ProbabilityTheory.variance_eq_sub hY]; simp only [Pi.pow_apply]; ring

/-- Translation invariance of the mean-variance approximation `\eqref{approx2}` (`root.tex` lines
332–334): for `Z = \underline{b} + Z'` with `Z' \in L^2(P)`,
`\underline{b} + E(Z') - \frac{\theta}{4} \mathrm{var}(Z') =
E(Z) - \frac{\theta}{4} \mathrm{var}(Z)`. -/
theorem meanVarianceApprox_translated_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (θ b : ℝ) {Z' Z : Ω → ℝ} (hZ' : MemLp Z' 2 P) (hZ : Z = fun ω ↦ b + Z' ω) :
    b + (∫ ω, Z' ω ∂P) - (θ / 4) * ProbabilityTheory.variance Z' P =
      (∫ ω, Z ω ∂P) - (θ / 4) * ProbabilityTheory.variance Z P := by
  subst hZ
  rw [integral_add (integrable_const b) (hZ'.integrable one_le_two),
    integral_const, probReal_univ, one_smul,
    ProbabilityTheory.variance_const_add hZ'.aestronglyMeasurable b]

/-- Exact first-order Taylor derivative of Exponential Utility at `\theta = 0` (`\eqref{approx2}`,
`root.tex` lines 332–334, `supp_material.tex` line 96): when
`0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)`, the continuous extension
`\theta \mapsto \rho_\theta(Y)` (with value `E(Y)` at `\theta = 0`) is differentiable at
`\theta = 0` with derivative `-\frac{1}{4} \mathrm{var}(Y)`. -/
theorem hasDerivAt_expUtility_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (h0 : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) :
    HasDerivAt (fun θ ↦ if θ = 0 then ∫ ω, Y ω ∂P else expUtility P θ Y)
      (-(1 / 4) * ProbabilityTheory.variance Y P) 0 := by
  have hp := (ProbabilityTheory.analyticAt_cgf h0).hasFPowerSeriesAt
  have hdslope := hp.dslope_fslope.hasDerivAt
  have hY2 : MemLp Y 2 P :=
    ProbabilityTheory.memLp_of_mem_interior_integrableExpSet h0 2
  have hcgf2 : iteratedDeriv 2 (ProbabilityTheory.cgf Y P) 0 =
      ProbabilityTheory.variance Y P := by
    have h2 := ProbabilityTheory.iteratedDeriv_two_cgf h0
    rw [ProbabilityTheory.deriv_cgf_zero h0, probReal_univ, div_one,
      ProbabilityTheory.mgf_zero, div_one] at h2
    simp only [zero_mul, Real.exp_zero, mul_one] at h2
    have hvar := ProbabilityTheory.variance_eq_sub hY2
    simp only [Pi.pow_apply] at hvar; linarith
  change HasDerivAt (dslope (ProbabilityTheory.cgf Y P) 0)
    ((FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ iteratedDeriv n (ProbabilityTheory.cgf Y P) 0 / n.factorial).fslope.coeff 1) 0
    at hdslope
  rw [FormalMultilinearSeries.coeff_fslope,
    FormalMultilinearSeries.coeff_ofScalars, hcgf2] at hdslope
  have hdslope' : HasDerivAt (dslope (ProbabilityTheory.cgf Y P) 0)
      (ProbabilityTheory.variance Y P / (2 : ℕ).factorial) (-0 / 2) := by simpa using hdslope
  have hlin : HasDerivAt (fun θ : ℝ ↦ -θ / 2) (-1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.div_const (2 : ℝ)
  have hcomp := HasDerivAt.comp (h₂ := dslope (ProbabilityTheory.cgf Y P) 0)
    (h := fun θ : ℝ ↦ -θ / 2) 0 hdslope' hlin
  have hfun : (dslope (ProbabilityTheory.cgf Y P) 0 ∘ fun θ : ℝ ↦ -θ / 2) =
      fun θ ↦ if θ = 0 then ∫ ω, Y ω ∂P else expUtility P θ Y := by
    ext θ; simp only [Function.comp_apply]
    by_cases hθ : θ = 0
    · simp [hθ, dslope_same, ProbabilityTheory.deriv_cgf_zero h0]
    · have hθ' : -θ / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hθ) two_ne_zero
      simp only [hθ, ↓reduceIte, dslope_of_ne _ hθ', slope_def_field,
        ProbabilityTheory.cgf_zero, sub_zero]
      simp only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, expUtility_apply]; ring
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [(by norm_num : ((2 : ℕ).factorial : ℝ) = 2)]; ring

/-- Asymptotic mean-variance approximation remainder `\eqref{approx2}` (`root.tex` lines 331–334,
`supp_material.tex` lines 48, 96): when
`0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Y\ P)`,
`\rho_\theta(Y) = E(Y) - \frac{\theta}{4}\mathrm{var}(Y) + o(\theta)` as `\theta \to 0` along
`\theta \ne 0`. -/
theorem expUtility_sub_meanVarianceApprox_isLittleO {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (h0 : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)) :
    (fun θ : ℝ ↦ expUtility P θ Y -
      ((∫ ω, Y ω ∂P) - (θ / 4) * ProbabilityTheory.variance Y P)) =o[𝓝[≠] 0]
      (id : ℝ → ℝ) := by
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_expUtility_zero h0)
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro c hc
  filter_upwards [nhdsWithin_le_nhds (hlo hc), self_mem_nhdsWithin] with θ hθ hne
  have hθ_ne : θ ≠ 0 := hne
  simp only [zero_add, ite_true, ite_eq_right_iff.mpr (fun h ↦ absurd h hθ_ne),
    smul_eq_mul] at hθ
  convert hθ using 1
  · congr 1; ring
  · rfl

/-- Translated asymptotic mean-variance approximation `\eqref{approx2}` (`root.tex` lines
331–334): when `Z = b + Z'` and `0 \in \mathrm{interior}(\mathrm{integrableExpSet}\ Z'\ P)`,
`\rho_\theta(Z) = E(Z) - \frac{\theta}{4}\mathrm{var}(Z) + o(\theta)` as `\theta \to 0` along
`\theta \ne 0`. -/
theorem expUtilityTranslated_sub_meanVarianceApprox_isLittleO {P : Measure Ω}
    [IsProbabilityMeasure P] (b : ℝ) {Z' Z : Ω → ℝ}
    (h0 : 0 ∈ interior (ProbabilityTheory.integrableExpSet Z' P))
    (hZ : Z = fun ω ↦ b + Z' ω) :
    (fun θ : ℝ ↦ expUtilityTranslated P θ b Z' -
      ((∫ ω, Z ω ∂P) - (θ / 4) * ProbabilityTheory.variance Z P)) =o[𝓝[≠] 0]
      (id : ℝ → ℝ) := by
  have hZ'2 : MemLp Z' 2 P := ProbabilityTheory.memLp_of_mem_interior_integrableExpSet h0 2
  refine (expUtility_sub_meanVarianceApprox_isLittleO h0).congr' ?_ (EventuallyEq.refl _ _)
  refine Eventually.of_forall fun θ ↦ ?_
  dsimp only
  rw [expUtilityTranslated_eq_add_expUtility, ← meanVarianceApprox_translated_eq θ b hZ'2 hZ]
  ring

end ExponentialUtility

/-! ### Section II-D: Conditional Value-at-Risk (CVaR) -/

section ConditionalValueAtRisk

/-- Value-at-Risk at tail-fraction level `\alpha \in (0, 1)` (`root.tex` line 347):
`\mathrm{VaR}_\alpha(Z) := \inf\{z \in \mathbb{R} : P(Z \le z) \ge 1 - \alpha\}`. -/
noncomputable def paperVaR (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  sInf {z : ℝ | 1 - α ≤ (P.map Z).real (Set.Iic z)}

/-- Definitional unfolding of `Papers.arxiv_2108_01771.paperVaR`. -/
lemma paperVaR_def (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    paperVaR P α Z = sInf {z : ℝ | 1 - α ≤ (P.map Z).real (Set.Iic z)} := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.paperVaR`. -/
@[simp, grind =]
lemma paperVaR_apply (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    paperVaR P α Z = sInf {z : ℝ | 1 - α ≤ (P.map Z).real (Set.Iic z)} := rfl

/-- Bridge identifying `paperVaR P α Z` with `ProbabilityTheory.rvValueAtRisk P (1 - α) Z`. -/
theorem paperVaR_eq_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    paperVaR P α Z = ProbabilityTheory.rvValueAtRisk P (1 - α) Z := by
  let _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  rw [paperVaR_apply, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.valueAtRisk_apply, Measure.quantile_def]
  congr 1; ext z; simp only [Set.mem_ofPred_eq, ProbabilityTheory.cdf_eq_real]

/-- Rockafellar–Uryasev excess-cost objective in the paper's tail-fraction `\alpha`
parametrization (`\eqref{cvardef}`, `root.tex` line 366):
`s + \frac{1}{\alpha} E(\max\{Z - s, 0\})`. -/
noncomputable def paperCVaRObj (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) (s : ℝ) : ℝ :=
  s + α⁻¹ * ∫ ω, max (Z ω - s) 0 ∂P

/-- Definitional unfolding of `Papers.arxiv_2108_01771.paperCVaRObj`. -/
lemma paperCVaRObj_def (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) (s : ℝ) :
    paperCVaRObj P α Z s = s + α⁻¹ * ∫ ω, max (Z ω - s) 0 ∂P := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.paperCVaRObj`. -/
@[simp, grind =]
lemma paperCVaRObj_apply (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) (s : ℝ) :
    paperCVaRObj P α Z s = s + α⁻¹ * ∫ ω, max (Z ω - s) 0 ∂P := rfl

/-- Conditional Value-at-Risk at tail-fraction level `\alpha \in (0, 1]` (`\eqref{cvardef}`,
`root.tex` line 366):
`\mathrm{CVaR}_\alpha(Z) := \inf_{s \in \mathbb{R}} (s + \frac{1}{\alpha} E(\max\{Z - s, 0\}))`. -/
noncomputable def paperCVaR (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  sInf (Set.range (paperCVaRObj P α Z))

/-- Definitional unfolding of `Papers.arxiv_2108_01771.paperCVaR`. -/
lemma paperCVaR_def (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    paperCVaR P α Z = sInf (Set.range (paperCVaRObj P α Z)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_01771.paperCVaR`. -/
@[simp, grind =]
lemma paperCVaR_apply (P : Measure Ω) (α : ℝ) (Z : Ω → ℝ) :
    paperCVaR P α Z = sInf (Set.range (paperCVaRObj P α Z)) := rfl

/-- Bridge identifying `paperCVaRObj P α Z s` with
`ProbabilityTheory.rockafellarUryasevObj (P.map Z) (1 - α) s`. -/
theorem paperCVaRObj_eq_rockafellarUryasevObj {P : Measure Ω} (α : ℝ)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (s : ℝ) :
    paperCVaRObj P α Z s = ProbabilityTheory.rockafellarUryasevObj (P.map Z) (1 - α) s := by
  rw [paperCVaRObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

private lemma isLeast_range_paperCVaRObj_rvExpectedShortfall {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsLeast (Set.range (paperCVaRObj P α Z))
      (ProbabilityTheory.rvExpectedShortfall P (1 - α) Z) := by
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [funext (paperCVaRObj_eq_rockafellarUryasevObj α hZ),
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1α

/-- Bridge identifying `paperCVaR P α Z` with
`ProbabilityTheory.rvExpectedShortfall P (1 - α) Z` for `\alpha \in (0, 1)`. -/
theorem paperCVaR_eq_rvExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    paperCVaR P α Z = ProbabilityTheory.rvExpectedShortfall P (1 - α) Z :=
  (isLeast_range_paperCVaRObj_rvExpectedShortfall hα hZ).csInf_eq

/-- Average-quantile ("Average Value-at-Risk") representation of `paperCVaR`
(`\eqref{define_cvar_informal}` and `(3)`, `root.tex` lines 228, 353):
`\mathrm{CVaR}_\alpha(Z) = \frac{1}{\alpha} \int_{1-\alpha}^1 F_Z^{-1}(\ell)\,\mathrm{d}\ell`. -/
theorem paperCVaR_eq_average_quantile {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    paperCVaR P α Z = α⁻¹ * ∫ ℓ in Set.Ioo (1 - α) 1, (P.map Z).quantile ℓ := by
  rw [paperCVaR_eq_rvExpectedShortfall hα hZ, ProbabilityTheory.rvExpectedShortfall_apply,
    ProbabilityTheory.expectedShortfall_apply, sub_sub_cancel]

private lemma integrable_max_sub_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) (s : ℝ) :
    Integrable (fun ω ↦ max (Z ω - s) 0) P :=
  (hZ.sub (integrable_const s)).sup (integrable_zero Ω ℝ P)

private lemma integral_le_paperCVaRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (s : ℝ) :
    ∫ ω, Z ω ∂P ≤ paperCVaRObj P α Z s := by
  have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2
  have hsub : (∫ ω, Z ω ∂P) - s = ∫ ω, (Z ω - s) ∂P := by
    rw [integral_sub hZ (integrable_const s), integral_const, probReal_univ, one_smul]
  have hint_le : ∫ ω, (Z ω - s) ∂P ≤ ∫ ω, max (Z ω - s) 0 ∂P :=
    integral_mono (hZ.sub (integrable_const s)) (integrable_max_sub_zero hZ s)
      (fun ω ↦ le_max_left _ _)
  have hnonneg : 0 ≤ ∫ ω, max (Z ω - s) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
  have hmul : ∫ ω, max (Z ω - s) 0 ∂P ≤ α⁻¹ * ∫ ω, max (Z ω - s) 0 ∂P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1α hnonneg
  rw [paperCVaRObj_apply]; linarith

private lemma bddBelow_range_paperCVaRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    BddBelow (Set.range (paperCVaRObj P α Z)) :=
  ⟨∫ ω, Z ω ∂P, by rintro _ ⟨s, rfl⟩; exact integral_le_paperCVaRObj hα hZ s⟩

/-- Infimum lower bound for `paperCVaR`: for `\alpha \in (0, 1]` and `s \in \mathbb{R}`,
`\mathrm{CVaR}_\alpha(Z) \le s + \frac{1}{\alpha} E(\max\{Z - s, 0\})`. -/
theorem paperCVaR_le_paperCVaRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (s : ℝ) :
    paperCVaR P α Z ≤ paperCVaRObj P α Z s :=
  csInf_le (bddBelow_range_paperCVaRObj hα hZ) ⟨s, rfl⟩

/-- Expectation lower bound for `paperCVaR`: `E(Z) \le \mathrm{CVaR}_\alpha(Z)` for all
`\alpha \in (0, 1]`. -/
theorem integral_le_paperCVaR {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    ∫ ω, Z ω ∂P ≤ paperCVaR P α Z :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact integral_le_paperCVaRObj hα hZ s)

/-- `paperCVaR P α Z` is the least element of `Set.range (paperCVaRObj P α Z)` for
`\alpha \in (0, 1)` (`root.tex` line 369). -/
theorem isLeast_range_paperCVaRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsLeast (Set.range (paperCVaRObj P α Z)) (paperCVaR P α Z) :=
  paperCVaR_eq_rvExpectedShortfall hα hZ ▸ isLeast_range_paperCVaRObj_rvExpectedShortfall hα hZ

/-- Equation `\eqref{howencoderiskcvar}` (`root.tex` line 370): for `\alpha \in (0, 1)` and
`Z \in L^1(P)`, `\mathrm{VaR}_\alpha(Z)` minimizes `paperCVaRObj P α Z` and
`\mathrm{CVaR}_\alpha(Z) = \mathrm{VaR}_\alpha(Z) +
\frac{1}{\alpha} E(\max\{Z - \mathrm{VaR}_\alpha(Z), 0\})`. -/
theorem paperCVaR_eq_paperVaR_add_exceedance {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    paperCVaR P α Z =
      paperVaR P α Z + α⁻¹ * ∫ ω, max (Z ω - paperVaR P α Z) 0 ∂P := by
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  change paperCVaR P α Z = paperCVaRObj P α Z (paperVaR P α Z)
  rw [paperCVaRObj_eq_rockafellarUryasevObj α hZ, paperVaR_eq_rvValueAtRisk α hZ.aemeasurable,
    ProbabilityTheory.rvValueAtRisk_apply, paperCVaR_eq_rvExpectedShortfall hα hZ,
    ProbabilityTheory.rvExpectedShortfall_apply,
    ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid h1α]

/-- Tail-mass identity at Value-at-Risk when the CDF is continuous at `\mathrm{VaR}_\alpha(Z)`
(`root.tex` line 351): for `\alpha \in (0, 1)`,
`P(\{Z \ge \mathrm{VaR}_\alpha(Z)\}) = \alpha`. -/
theorem probReal_ge_paperVaR_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hcont : ContinuousAt (ProbabilityTheory.cdf (P.map Z)) (paperVaR P α Z)) :
    P.real {ω | paperVaR P α Z ≤ Z ω} = α := by
  let ν := P.map Z
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  set v := paperVaR P α Z
  have hsing : ν {v} = 0 := (Measure.continuousAt_cdf_iff ν v).mp hcont
  have hcdf_v : ProbabilityTheory.cdf ν v = 1 - α := by
    have hv_eq : v = ν.quantile (1 - α) := by
      rw [show v = paperVaR P α Z from rfl, paperVaR_eq_rvValueAtRisk α hZ,
        ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]
    rw [hv_eq]
    exact Measure.cdf_quantile' ν (by linarith [hα.2]) (by linarith [hα.1])
      (by simpa [hv_eq] using hsing)
  have hpre : {ω | v ≤ Z ω} = Z ⁻¹' Set.Ici v := rfl
  have hIio : ν.real (Set.Iio v) = 1 - α := by
    rw [← hcdf_v, ProbabilityTheory.cdf_eq_real,
      measureReal_congr (Iio_ae_eq_Iic' hsing)]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Ici,
    ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hIio]
  ring

/-- Conditional expectation representation of CVaR (`root.tex` line 351): if `\alpha \in (0, 1)`,
`Z \in L^1(P)`, and `F_Z` is continuous at `\mathrm{VaR}_\alpha(Z)`, then
`\mathrm{CVaR}_\alpha(Z) = E[Z \mid Z \ge \mathrm{VaR}_\alpha(Z)]`. -/
theorem paperCVaR_eq_cond_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hcont : ContinuousAt (ProbabilityTheory.cdf (P.map Z)) (paperVaR P α Z)) :
    paperCVaR P α Z = ∫ ω, Z ω ∂ProbabilityTheory.cond P {ω | paperVaR P α Z ≤ Z ω} := by
  set v := paperVaR P α Z
  set s : Set Ω := {ω | v ≤ Z ω}
  have hs_prob : P.real s = α := probReal_ge_paperVaR_eq hα hZ.aemeasurable hcont
  have hs_null : NullMeasurableSet s P := hZ.aemeasurable.nullMeasurable measurableSet_Ici
  have h_exceed : ∫ ω, max (Z ω - v) 0 ∂P = (∫ ω in s, Z ω ∂P) - α * v := by
    have hset : ∫ ω, max (Z ω - v) 0 ∂P = ∫ ω in s, max (Z ω - v) 0 ∂P := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ ?_).symm
      have hlt : Z ω < v := lt_of_not_ge (by simpa [s] using hω)
      exact max_eq_right (sub_nonpos.mpr hlt.le)
    have hcongr : ∫ ω in s, max (Z ω - v) 0 ∂P = ∫ ω in s, (Z ω - v) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ hs_null] with ω hω
      exact max_eq_left (sub_nonneg.mpr hω)
    have hsub : ∫ ω in s, (Z ω - v) ∂P = (∫ ω in s, Z ω ∂P) - ∫ ω in s, v ∂P :=
      integral_sub hZ.restrict (integrable_const v)
    have hconst : ∫ ω in s, v ∂P = α * v := by
      rw [setIntegral_const, hs_prob, smul_eq_mul]
    rw [hset, hcongr, hsub, hconst]
  have hcond_eq : α * ∫ ω, Z ω ∂ProbabilityTheory.cond P s = ∫ ω in s, Z ω ∂P := by
    have hnn := Measure.toNNReal_smul_integral_cond_eq_setIntegral P s Z (measure_ne_top P s)
    rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
      hs_prob] at hnn
    exact hnn
  have hα_ne : α ≠ 0 := hα.1.ne'
  rw [paperCVaR_eq_paperVaR_add_exceedance hα hZ, h_exceed, ← hcond_eq]
  field_simp [hα_ne]
  ring

/-- Risk-neutral specialization at `\alpha = 1` (`root.tex` lines 234, 368):
`\mathrm{CVaR}_1(Z) = E(Z)`. -/
theorem paperCVaR_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    paperCVaR P 1 Z = ∫ ω, Z ω ∂P := by
  refine le_antisymm ?_ (integral_le_paperCVaR ⟨zero_lt_one, le_rfl⟩ hZ)
  have hpt : ∀ (s : ℝ) (ω : Ω), s + max (Z ω - s) 0 = Z ω + max (s - Z ω) 0 := fun s ω ↦ by
    rcases le_total s (Z ω) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hobj1 : ∀ s : ℝ, paperCVaRObj P 1 Z s =
      (∫ ω, Z ω ∂P) + ∫ ω, max (s - Z ω) 0 ∂P := fun s ↦ by
    rw [paperCVaRObj_apply, inv_one, one_mul]
    have hint_s : s + ∫ ω, max (Z ω - s) 0 ∂P = ∫ ω, (s + max (Z ω - s) 0) ∂P := by
      rw [integral_add (integrable_const s) (integrable_max_sub_zero hZ s),
        integral_const, probReal_univ, one_smul]
    have hint_Z : (∫ ω, Z ω ∂P) + ∫ ω, max (s - Z ω) 0 ∂P =
        ∫ ω, (Z ω + max (s - Z ω) 0) ∂P :=
      (integral_add hZ (((integrable_const s).sub hZ).sup (integrable_zero Ω ℝ P))).symm
    rw [hint_s, hint_Z]; exact integral_congr_ae (ae_of_all _ (hpt s))
  have htendsto : Tendsto (fun s : ℝ ↦ ∫ ω, max (s - Z ω) 0 ∂P) atBot (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence (μ := P)
      (F := fun s ω ↦ max (s - Z ω) 0) (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ |Z ω|)
      (Eventually.of_forall fun s ↦
        (((integrable_const s).sub hZ).sup (integrable_zero Ω ℝ P)).aestronglyMeasurable)
      (eventually_le_atBot (0 : ℝ) |>.mono fun s hs ↦ ae_of_all _ fun ω ↦ ?_)
      hZ.norm (ae_of_all _ fun ω ↦ ?_)
    · simpa only [integral_const, smul_zero] using ht
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total (s - Z ω) 0 with hle | hge
      · rw [max_eq_right hle]; exact abs_nonneg _
      · rw [max_eq_left hge, abs_of_nonpos (by linarith)]; linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (Z ω)] with s hs
      exact (max_eq_right (sub_nonpos.mpr hs)).symm
  have htendsto_obj : Tendsto (paperCVaRObj P 1 Z) atBot (𝓝 (∫ ω, Z ω ∂P)) := by
    rw [funext hobj1]; simpa only [add_zero] using tendsto_const_nhds.add htendsto
  exact ge_of_tendsto htendsto_obj
    (Eventually.of_forall fun s ↦ paperCVaR_le_paperCVaRObj ⟨zero_lt_one, le_rfl⟩ hZ s)

/-- Cash-translation equivariance of `paperCVaR` (`\label{transeqvar}`, Footnote 11, `root.tex`
line 554): `\mathrm{CVaR}_\alpha(Z + a) = \mathrm{CVaR}_\alpha(Z) + a` for `\alpha \in (0, 1]`. -/
theorem paperCVaR_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (a : ℝ) :
    paperCVaR P α (fun ω ↦ Z ω + a) = paperCVaR P α Z + a := by
  have hZa : Integrable (fun ω ↦ Z ω + a) P := hZ.add (integrable_const a)
  have hobj_shift : ∀ s : ℝ, paperCVaRObj P α (fun ω ↦ Z ω + a) (s + a) =
      paperCVaRObj P α Z s + a := fun s ↦ by
    simp only [paperCVaRObj_apply, add_sub_add_right_eq_sub]; ring
  refine le_antisymm ?_ ?_
  · rw [← add_le_add_iff_right (-a), add_neg_cancel_right]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    have hle := paperCVaR_le_paperCVaRObj hα hZa (s + a)
    rw [hobj_shift s] at hle; linarith
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    have hle := paperCVaR_le_paperCVaRObj hα hZ (s - a)
    have hshift := hobj_shift (s - a)
    rw [sub_add_cancel] at hshift; linarith

/-- Nonnegative cost upper bound (`root.tex` line 635): for `Z' \ge 0` a.e. with `Z' \in L^1(P)`
and `\alpha \in (0, 1]`, `\mathrm{CVaR}_\alpha(Z') \le \frac{1}{\alpha} E(Z')`. -/
theorem paperCVaR_le_inv_mul_integral_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z' : Ω → ℝ} (hZ' : Integrable Z' P)
    (hZ'_nonneg : 0 ≤ᵐ[P] Z') :
    paperCVaR P α Z' ≤ α⁻¹ * ∫ ω, Z' ω ∂P := by
  refine (paperCVaR_le_paperCVaRObj hα hZ' 0).trans_eq ?_
  rw [paperCVaRObj_apply, zero_add]; congr 1
  refine integral_congr_ae (hZ'_nonneg.mono fun ω hω ↦ ?_)
  change 0 ≤ Z' ω at hω; dsimp only; rw [sub_zero, max_eq_left hω]

/-- Translated cost upper bound (`\eqref{my23}`, `root.tex` lines 636–646): if
`Z = \underline{b} + Z'` with `Z' \ge 0` a.e. and `Z' \in L^1(P)`, then
`\mathrm{CVaR}_\alpha(Z) \le \underline{b} + \frac{1}{\alpha} E(Z')` for all `\alpha \in (0, 1]`. -/
theorem paperCVaR_le_add_inv_mul_integral_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (b : ℝ) {Z' Z : Ω → ℝ} (hZ' : Integrable Z' P)
    (hZ'_nonneg : 0 ≤ᵐ[P] Z') (hZ : Z = fun ω ↦ b + Z' ω) :
    paperCVaR P α Z ≤ b + α⁻¹ * ∫ ω, Z' ω ∂P := by
  subst hZ
  have hcomm : (fun ω ↦ b + Z' ω) = fun ω ↦ Z' ω + b := funext fun ω ↦ add_comm b (Z' ω)
  rw [hcomm, paperCVaR_add_const hα hZ' b, add_comm]
  exact add_le_add_right (paperCVaR_le_inv_mul_integral_of_nonneg hα hZ' hZ'_nonneg) b

/-- Value-at-Risk `\alpha \mapsto \mathrm{VaR}_\alpha(Z)` is antitone on `(0, 1)` (`root.tex` line
1060): more risk-averse levels (smaller `\alpha`) yield larger Value-at-Risk thresholds. -/
theorem paperVaR_antitoneOn {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    AntitoneOn (fun α ↦ paperVaR P α Z) (Set.Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle; dsimp only
  rw [paperVaR_eq_rvValueAtRisk α₁ hZ, paperVaR_eq_rvValueAtRisk α₂ hZ,
    ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.valueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]
  exact Measure.monotoneOn_quantile (P.map Z)
    ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
    ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩ (by linarith)

/-- Expected exceedance above Value-at-Risk
`\alpha \mapsto E(\max\{Z - \mathrm{VaR}_\alpha(Z), 0\})` is monotone on `(0, 1)` (`root.tex` line
1060): as `\alpha` decreases toward `0`, `\mathrm{VaR}_\alpha(Z)` increases while
`E(\max\{Z - \mathrm{VaR}_\alpha(Z), 0\})` decreases. -/
theorem expectedExceedance_monotoneOn {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    MonotoneOn (fun α ↦ ∫ ω, max (Z ω - paperVaR P α Z) 0 ∂P) (Set.Ioo 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  have hvaR : paperVaR P α₂ Z ≤ paperVaR P α₁ Z :=
    paperVaR_antitoneOn hZ.aemeasurable hα₁ hα₂ hle
  exact integral_mono (integrable_max_sub_zero hZ _) (integrable_max_sub_zero hZ _)
    fun ω ↦ max_le_max_right 0 (sub_le_sub_left hvaR (Z ω))

/-- Conditional Value-at-Risk `\alpha \mapsto \mathrm{CVaR}_\alpha(Z)` is antitone on `(0, 1]`
(`root.tex` lines 393–395, 430): smaller `\alpha` (focusing on a smaller fraction of worst-case
outcomes) produces a larger CVaR value. -/
theorem paperCVaR_antitoneOn {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    AntitoneOn (fun α ↦ paperCVaR P α Z) (Set.Ioc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  refine (paperCVaR_le_paperCVaRObj hα₂ hZ s).trans ?_
  rw [paperCVaRObj_apply, paperCVaRObj_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (inv_anti₀ hα₁.1 hle)
    (integral_nonneg fun ω ↦ le_max_right _ _)) s

end ConditionalValueAtRisk

end Papers.arxiv_2108_01771
