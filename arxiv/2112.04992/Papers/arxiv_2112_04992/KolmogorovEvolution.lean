module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_04992.ConfigObservables
public import Papers.arxiv_2112_04992.KolmogorovOperator
public import Papers.arxiv_2112_04992.PotentialCharacteristics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kolmogorov Evolution Observables and Continuity Counterexample

Formalization of the evolved observables and continuity errata in Section 3.1 of Jasińska–Kozitsky
(`arXiv:2112.04992v1`, lines 987–1060):

- **Arrival exponent & evolved observables**:
  `arrivalRate`, `arrivalExponent`, `evolvedObsFun`, `evolvedObs`, `shiftedEvolvedObs`,
  `kolmogorovEvolvedOpBound`.
- **Erratum counterexample**: for `m ≡ 1` on `ℝ`,
  `not_continuous_evolvedTheta_compactAge_real`, `not_continuous_shiftedEvolvedObs_real`, and
  `not_continuous_evolvedObs_real` show $F_1^\theta, F^{\theta_1} \notin C_{\mathrm{b}}$.

(Action of $L$, pointwise ODE, and Propositions 3.1–3.2 live in `KolmogorovEvolutionAction.lean` and
`KolmogorovEvolutionRegularity.lean`.)

## Formalization Notes

Lines 997–998 and 1045–1046 of `arXiv:2112.04992v1` assert continuity of $\theta_t$ on
$X \times (\mathbb{R}_+, r)$ and $F_t^\theta, F^{\theta_s} \in C_{\mathrm{b}}(\widehat{\Gamma})$
under Assumption `\label{Jass}` alone. This fails for $m \equiv 1$ on $\mathbb{R}$ since
$\alpha \mapsto \theta(x, \alpha + 1)$ need not match its $\alpha \to \infty$ limit at $\alpha = 0$.
We bundle $F_t^\theta$ and $F_t^{\theta_s}$ in `BoundedBorelMap`.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

section PrivateHelpers

private lemma one_sub_exp_neg_le_self {b : ℝ} : 1 - Real.exp (-b) ≤ b := by
  linarith [Real.add_one_le_exp (-b)]

end PrivateHelpers

/-! ### Arrival rate, arrival exponent, and evolved observables -/

section EvolvedObservables

variable {X : Type*} [TopologicalSpace X]

/-- Compact spatial support of `evolvedPotential v σ m θ t` uniformly across all ages. -/
theorem exists_isCompact_support_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) (t : ℝ≥0) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ α, evolvedPotential v σ m θ t x α = 0 :=
  let ⟨K, hK, hs⟩ := exists_isCompact_support_evolvedTheta v σ m θ
  ⟨K, hK, fun x hx α ↦ by
    rw [evolvedPotential_def, hs x hx t α, add_zero, Real.log_one, neg_zero]⟩

/-- Joint continuity of `(t, x, α) ↦ evolvedPotential v σ m θ t x α` on `ℝ≥0 × X × ℝ≥0`. -/
theorem continuous_evolvedPotential (v : SpatialTestSeq X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (θ : TestPotentialIdx) :
    Continuous fun p : ℝ≥0 × X × ℝ≥0 ↦ evolvedPotential v σ m θ p.1 p.2.1 p.2.2 := by
  simp_rw [evolvedPotential_def]
  exact (Real.continuousOn_log.comp_continuous (continuous_const.add
    (continuous_evolvedTheta v σ hm θ)) fun p ↦
    (one_add_evolvedTheta_pos v σ hm θ p.1 p.2.1 p.2.2).ne').neg

private lemma abs_evolvedTheta_le_testPotentialG_zero (v : SpatialTestSeq X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (t : ℝ≥0) (x : X)
    (α : ℝ≥0) : |evolvedTheta v σ m θ t x α| ≤ testPotentialG v σ θ x 0 := by
  rw [abs_of_nonpos (evolvedTheta_nonpos v σ m θ t x α),
    show -evolvedTheta v σ m θ t x α = 1 - Real.exp (-evolvedPotential v σ m θ t x α) by
      linarith [exp_neg_evolvedPotential v σ hm θ t x α]]
  exact one_sub_exp_neg_le_self.trans (evolvedPotential_le_testPotentialG_zero v σ hm θ t x α)

section ArrivalDefs

variable [MeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  (m : X → ℝ≥0 → ℝ) (χ : Measure X) (θ : TestPotentialIdx)

/-- Arrival-rate integrand $\dot{\eta}(t) = \int_X \theta_t(x, 0)\, \chi(dx)$. -/
def arrivalRate (t : ℝ≥0) : ℝ := ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ t x 0 ∂χ

/-- Definitional unfolding of `arrivalRate`. -/
theorem arrivalRate_def (t : ℝ≥0) :
    arrivalRate V σ m χ θ t = ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ t x 0 ∂χ := by rfl

/-- Evaluation of `arrivalRate` in terms of `testPotentialTheta` and `cumHazard`. -/
theorem arrivalRate_eq_integral_testPotentialTheta (t : ℝ≥0) :
    arrivalRate V σ m χ θ t =
      ∫ x, testPotentialTheta V.toSpatialTestSeq σ θ x t * Real.exp (-cumHazard m x t) ∂χ :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    evolvedTheta_at_zero V.toSpatialTestSeq σ m θ t x)

/-- Evaluation of `arrivalRate` at `t = 0`. -/
@[simp, grind =] theorem arrivalRate_zero :
    arrivalRate V σ m χ θ 0 = ∫ x, testPotentialTheta V.toSpatialTestSeq σ θ x 0 ∂χ := by
  simp [arrivalRate_def]

/-- Nonpositivity of `arrivalRate`. -/
theorem arrivalRate_nonpos (t : ℝ≥0) : arrivalRate V σ m χ θ t ≤ 0 :=
  integral_nonpos fun x ↦ evolvedTheta_nonpos V.toSpatialTestSeq σ m θ t x 0

/-- Arrival exponent $\eta(t) = \int_0^t \int_X \theta_u(x, 0)\, \chi(dx)\, du$.
-/
def arrivalExponent (t : ℝ≥0) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), arrivalRate V σ m χ θ (Real.toNNReal u)

/-- Definitional unfolding of `arrivalExponent`. -/
theorem arrivalExponent_def (t : ℝ≥0) :
    arrivalExponent V σ m χ θ t =
      ∫ u in (0 : ℝ)..(t : ℝ), arrivalRate V σ m χ θ (Real.toNNReal u) := by rfl

/-- Evaluation of `arrivalExponent` at `t = 0`. -/
@[simp, grind =] theorem arrivalExponent_zero : arrivalExponent V σ m χ θ 0 = 0 := by
  simp [arrivalExponent_def]

/-- Nonpositivity of `arrivalExponent`. -/
theorem arrivalExponent_nonpos (t : ℝ≥0) : arrivalExponent V σ m χ θ t ≤ 0 := by
  rw [arrivalExponent_def, intervalIntegral.integral_of_le t.coe_nonneg]
  exact MeasureTheory.integral_nonpos fun u ↦ arrivalRate_nonpos V σ m χ θ _

/-- Pointwise evolved observable $F_t^\theta(\hat{\gamma})$. -/
def evolvedObsFun (t : ℝ≥0) (γ : MarkedConfig V σ) : ℝ :=
  Real.exp (arrivalExponent V σ m χ θ t) *
    Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t))

/-- Definitional unfolding of `evolvedObsFun`. -/
theorem evolvedObsFun_def (t : ℝ≥0) (γ : MarkedConfig V σ) :
    evolvedObsFun V σ m χ θ t γ = Real.exp (arrivalExponent V σ m χ θ t) *
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ t)) := by rfl

/-- Evaluation of `evolvedObsFun` at `t = 0`. -/
@[simp, grind =] theorem evolvedObsFun_zero (γ : MarkedConfig V σ) :
    evolvedObsFun V σ m χ θ 0 γ = configObs V σ θ γ := by
  rw [evolvedObsFun_def, arrivalExponent_zero, Real.exp_zero, one_mul, configObs_def,
    show evolvedPotential V.toSpatialTestSeq σ m θ 0 = testPotentialG V.toSpatialTestSeq σ θ by
      ext x α; simp]

/-- Strict positivity $0 < F_t^\theta(\hat{\gamma})$. -/
theorem evolvedObsFun_pos (t : ℝ≥0) (γ : MarkedConfig V σ) :
    0 < evolvedObsFun V σ m χ θ t γ := mul_pos (Real.exp_pos _) (Real.exp_pos _)

end ArrivalDefs

section ArrivalRegularity

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Uniform upper bound $|\dot{\eta}(t)| \le \int_X g(x, 0)\, \chi(dx)$. -/
theorem abs_arrivalRate_le (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ] (θ : TestPotentialIdx)
    (t : ℝ≥0) : |arrivalRate V σ m χ θ t| ≤ ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ := by
  rw [arrivalRate_def]
  have hn : |∫ x, evolvedTheta V.toSpatialTestSeq σ m θ t x 0 ∂χ| ≤
      ∫ x, |evolvedTheta V.toSpatialTestSeq σ m θ t x 0| ∂χ := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ evolvedTheta V.toSpatialTestSeq σ m θ t x 0)
  exact hn.trans (integral_mono (integrable_evolvedTheta χ V.toSpatialTestSeq σ hm θ t 0).norm
    (integrable_testPotentialG χ V.toSpatialTestSeq σ θ 0) fun x ↦
      abs_evolvedTheta_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ t x 0)

/-- Continuity of `arrivalRate V σ m χ θ : ℝ≥0 → ℝ`. -/
theorem continuous_arrivalRate (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ] (θ : TestPotentialIdx) :
    Continuous (arrivalRate V σ m χ θ) :=
  MeasureTheory.continuous_of_dominated
    (fun t ↦ ((continuous_evolvedTheta V.toSpatialTestSeq σ hm θ).comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).measurable.aestronglyMeasurable)
    (fun t ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_evolvedTheta_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ t x 0)
    (integrable_testPotentialG χ V.toSpatialTestSeq σ θ 0)
    (Filter.Eventually.of_forall fun x ↦ (continuous_evolvedTheta V.toSpatialTestSeq σ hm θ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)))

/-- Additive split of `arrivalExponent` at `t + s`. -/
theorem arrivalExponent_add (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ] (θ : TestPotentialIdx)
    (t s : ℝ≥0) :
    arrivalExponent V σ m χ θ (t + s) = arrivalExponent V σ m χ θ s +
      ∫ u in (0 : ℝ)..(t : ℝ), arrivalRate V σ m χ θ (s + Real.toNNReal u) := by
  have hc : Continuous fun u : ℝ ↦ arrivalRate V σ m χ θ (Real.toNNReal u) :=
    (continuous_arrivalRate V σ hm χ θ).comp continuous_real_toNNReal
  rw [arrivalExponent_def, arrivalExponent_def, NNReal.coe_add, add_comm (t : ℝ) (s : ℝ),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s : ℝ))
      (hc.intervalIntegrable (s : ℝ) ((s : ℝ) + (t : ℝ)))]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun u : ℝ ↦ arrivalRate V σ m χ θ (Real.toNNReal u)) (s : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))
  rw [add_zero] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu; congr 1
  exact NNReal.eq
    (by simp [NNReal.coe_add, Real.coe_toNNReal _ hu.1, add_nonneg s.coe_nonneg hu.1])

/-- Lipschitz increment bound on `arrivalExponent`. -/
theorem abs_arrivalExponent_sub_le (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ]
    (θ : TestPotentialIdx) (t s : ℝ≥0) :
    |arrivalExponent V σ m χ θ (t + s) - arrivalExponent V σ m χ θ s| ≤
      (t : ℝ) * ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ := by
  rw [arrivalExponent_add V σ hm χ θ t s, add_sub_cancel_left]
  have hc : Continuous fun u : ℝ ↦ |arrivalRate V σ m χ θ (s + Real.toNNReal u)| :=
    ((continuous_arrivalRate V σ hm χ θ).comp (continuous_const.add continuous_real_toNNReal)).abs
  exact (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans
    ((intervalIntegral.integral_mono_on t.coe_nonneg (hc.intervalIntegrable 0 (t : ℝ))
      intervalIntegrable_const fun u _ ↦ abs_arrivalRate_le V σ hm χ θ _).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))

/-- Right-differentiability of `arrivalExponent` on `[0, ∞)`. -/
theorem hasDerivWithinAt_arrivalExponent (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ]
    (θ : TestPotentialIdx) (t : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ arrivalExponent V σ m χ θ (Real.toNNReal u))
      (arrivalRate V σ m χ θ t) (Set.Ici 0) (t : ℝ) := by
  have hc : Continuous fun u : ℝ ↦ arrivalRate V σ m χ θ (Real.toNNReal u) :=
    (continuous_arrivalRate V σ hm χ θ).comp continuous_real_toNNReal
  have hftc := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (t : ℝ))
    (hc.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ))) hc.continuousAt
  rw [Real.toNNReal_coe] at hftc
  exact hftc.hasDerivWithinAt.congr
    (fun u (hu : 0 ≤ u) ↦ by simp [arrivalExponent_def, Real.coe_toNNReal u hu])
    (by simp [arrivalExponent_def])

/-- Continuity of `arrivalExponent V σ m χ θ : ℝ≥0 → ℝ`. -/
theorem continuous_arrivalExponent (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsLocallyFiniteMeasure χ]
    (θ : TestPotentialIdx) : Continuous (arrivalExponent V σ m χ θ) := by
  have hc : Continuous fun u : ℝ ↦ arrivalRate V σ m χ θ (Real.toNNReal u) :=
    (continuous_arrivalRate V σ hm χ θ).comp continuous_real_toNNReal
  exact (continuous_iff_continuousAt.mpr fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
      (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).continuousAt).comp
    NNReal.continuous_coe

end ArrivalRegularity

/-- Uniform upper bound $F_t^\theta(\hat{\gamma}) \le 1$. -/
theorem evolvedObsFun_le_one [MeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (θ : TestPotentialIdx)
    (t : ℝ≥0) (γ : MarkedConfig V σ) : evolvedObsFun V σ m χ θ t γ ≤ 1 := by
  rw [evolvedObsFun_def]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
    (arrivalExponent_nonpos V σ m χ θ t))).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (markedSum_nonneg γ (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ t))))

/-- Borel measurability of `evolvedObsFun V σ m χ θ t` on `MarkedConfig V σ`. -/
theorem measurable_evolvedObsFun [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (χ : Measure X) (θ : TestPotentialIdx) (t : ℝ≥0) :
    Measurable (evolvedObsFun V σ m χ θ t) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential V.toSpatialTestSeq σ m θ t
  have hg : Continuous fun p : X × ℝ≥0 ↦ evolvedPotential V.toSpatialTestSeq σ m θ t p.1 p.2 :=
    (continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
      (continuous_const.prodMk continuous_id)
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_markedSum V σ hg.measurable hK hsupp).neg)

section BundledEvolvedObs

variable [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
  (χ : Measure X) (θ : TestPotentialIdx)

/-- Repaired bundling of $F_t^\theta$ in `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def evolvedObs (t : ℝ≥0) : BoundedBorelMap (MarkedConfig V σ) ℝ :=
  BoundedBorelMap.ofFunction (evolvedObsFun V σ m χ θ t) (measurable_evolvedObsFun V σ hm χ θ t)
    ⟨1, zero_le_one, fun γ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (evolvedObsFun_pos V σ m χ θ t γ)]
      exact evolvedObsFun_le_one V σ hm χ θ t γ⟩

/-- Definitional unfolding of `evolvedObs`. -/
theorem evolvedObs_def (t : ℝ≥0) :
    evolvedObs V σ hm χ θ t = BoundedBorelMap.ofFunction (evolvedObsFun V σ m χ θ t)
      (measurable_evolvedObsFun V σ hm χ θ t) ⟨1, zero_le_one, fun γ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (evolvedObsFun_pos V σ m χ θ t γ)]
        exact evolvedObsFun_le_one V σ hm χ θ t γ⟩ := by rfl

/-- Evaluation of `evolvedObs`. -/
@[simp, grind =] theorem evolvedObs_apply (t : ℝ≥0) (γ : MarkedConfig V σ) :
    evolvedObs V σ hm χ θ t γ = evolvedObsFun V σ m χ θ t γ := by
  rw [evolvedObs_def, BoundedBorelMap.ofFunction_apply]

/-- At `t = 0`, `evolvedObs` equals `configObsBorel`. -/
@[simp, grind =] theorem evolvedObs_zero : evolvedObs V σ hm χ θ 0 = configObsBorel V σ θ := by
  ext γ; simp

/-- Strict positivity of `evolvedObs`. -/
theorem evolvedObs_pos (t : ℝ≥0) (γ : MarkedConfig V σ) : 0 < evolvedObs V σ hm χ θ t γ := by
  rw [evolvedObs_apply]; exact evolvedObsFun_pos V σ m χ θ t γ

/-- Uniform upper bound `evolvedObs V σ hm χ θ t γ ≤ 1`. -/
theorem evolvedObs_le_one (t : ℝ≥0) (γ : MarkedConfig V σ) : evolvedObs V σ hm χ θ t γ ≤ 1 := by
  rw [evolvedObs_apply]; exact evolvedObsFun_le_one V σ hm χ θ t γ

/-- Shifted observable $F_t^{\theta_s} = \exp(-\eta(s)) F_{t+s}^\theta$. -/
def shiftedEvolvedObs (s t : ℝ≥0) : BoundedBorelMap (MarkedConfig V σ) ℝ :=
  Real.exp (-arrivalExponent V σ m χ θ s) • evolvedObs V σ hm χ θ (t + s)

/-- Definitional unfolding of `shiftedEvolvedObs`. -/
theorem shiftedEvolvedObs_def (s t : ℝ≥0) :
    shiftedEvolvedObs V σ hm χ θ s t =
      Real.exp (-arrivalExponent V σ m χ θ s) • evolvedObs V σ hm χ θ (t + s) := by rfl

/-- Evaluation of `shiftedEvolvedObs`. -/
@[simp, grind =] theorem shiftedEvolvedObs_apply (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    shiftedEvolvedObs V σ hm χ θ s t γ =
      Real.exp (-arrivalExponent V σ m χ θ s) * evolvedObs V σ hm χ θ (t + s) γ := by rfl

/-- At `s = 0`, `shiftedEvolvedObs` agrees with `evolvedObs`. -/
@[simp, grind =] theorem shiftedEvolvedObs_zero (t : ℝ≥0) :
    shiftedEvolvedObs V σ hm χ θ 0 t = evolvedObs V σ hm χ θ t := by ext γ; simp

/-- At `t = 0`, `shiftedEvolvedObs` evaluates $F^{\theta_s}(\hat{\gamma})$. -/
theorem shiftedEvolvedObs_apply_zero (s : ℝ≥0) (γ : MarkedConfig V σ) :
    shiftedEvolvedObs V σ hm χ θ s 0 γ =
      Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)) := by
  rw [shiftedEvolvedObs_apply, zero_add, evolvedObs_apply, evolvedObsFun_def, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Explicit integral evaluation of $F_t^{\theta_s}(\hat{\gamma})$. -/
theorem shiftedEvolvedObs_eval [IsFiniteMeasureOnCompacts χ] (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    shiftedEvolvedObs V σ hm χ θ s t γ =
      Real.exp (∫ u in (0 : ℝ)..(t : ℝ), ∫ x,
          evolvedTheta V.toSpatialTestSeq σ m θ s x (Real.toNNReal u) *
            Real.exp (-cumHazard m x (Real.toNNReal u)) ∂χ) *
        Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) := by
  rw [shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObsFun_def, ← mul_assoc, ← Real.exp_add,
    arrivalExponent_add V σ hm χ θ t s, neg_add_cancel_left]
  congr 2; refine intervalIntegral.integral_congr fun u _ ↦ ?_; rw [arrivalRate_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hflow := evolvedTheta_flow V.toSpatialTestSeq σ m θ s (Real.toNNReal u) x 0
  rw [zero_add, survivalFactor_at_zero] at hflow; exact hflow.symm

/-- Strict positivity of `shiftedEvolvedObs`. -/
theorem shiftedEvolvedObs_pos (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    0 < shiftedEvolvedObs V σ hm χ θ s t γ :=
  mul_pos (Real.exp_pos _) (evolvedObs_pos V σ hm χ θ (t + s) γ)

/-- Uniform upper bound `shiftedEvolvedObs V σ hm χ θ s t γ ≤ 1`. -/
theorem shiftedEvolvedObs_le_one [IsFiniteMeasureOnCompacts χ] (s t : ℝ≥0) (γ : MarkedConfig V σ) :
    shiftedEvolvedObs V σ hm χ θ s t γ ≤ 1 := by
  rw [shiftedEvolvedObs_eval V σ hm χ θ s t γ]
  have h1 : Real.exp (∫ u in (0 : ℝ)..(t : ℝ), ∫ x,
      evolvedTheta V.toSpatialTestSeq σ m θ s x (Real.toNNReal u) *
        Real.exp (-cumHazard m x (Real.toNNReal u)) ∂χ) ≤ 1 := by
    rw [Real.exp_le_one_iff, intervalIntegral.integral_of_le t.coe_nonneg]
    exact MeasureTheory.integral_nonpos fun u ↦ MeasureTheory.integral_nonpos fun x ↦
      mul_nonpos_of_nonpos_of_nonneg (evolvedTheta_nonpos V.toSpatialTestSeq σ m θ s x _)
        (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (markedSum_nonneg γ (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ _))))

/-- Semiflow relation $F_{t+s}^\theta = \exp(\eta(s)) F_t^{\theta_s}$. -/
theorem evolvedObs_add_eq_smul_shiftedEvolvedObs (s t : ℝ≥0) :
    evolvedObs V σ hm χ θ (t + s) =
      Real.exp (arrivalExponent V σ m χ θ s) • shiftedEvolvedObs V σ hm χ θ s t := by
  ext γ; simp [shiftedEvolvedObs_apply, ← mul_assoc, ← Real.exp_add]

end BundledEvolvedObs

section OpBound

variable [MeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) (θ : TestPotentialIdx)

/-- Uniform bound $\ell_\theta$ for $|(L F_t^\theta)(\hat{\gamma})|$. -/
def kolmogorovEvolvedOpBound : ℝ :=
  (∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
    departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
    (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) * Real.exp (potentialTermCount θ)

/-- Definitional unfolding of `kolmogorovEvolvedOpBound`. -/
theorem kolmogorovEvolvedOpBound_def :
    kolmogorovEvolvedOpBound V σ hm χ θ =
      (∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
        departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
        (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) *
          Real.exp (potentialTermCount θ) := by rfl

/-- Strict positivity of `kolmogorovEvolvedOpBound`. -/
theorem kolmogorovEvolvedOpBound_pos : 0 < kolmogorovEvolvedOpBound V σ hm χ θ := by
  rw [kolmogorovEvolvedOpBound_def]
  have : 0 ≤ ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ :=
    integral_nonneg fun x ↦ testPotentialG_nonneg V.toSpatialTestSeq σ θ x 0
  have := departureUpperBound_pos hm; have := upper_pos σ; have := markTestUDerivConst_pos
  positivity

/-- Nonnegativity of `kolmogorovEvolvedOpBound`. -/
theorem kolmogorovEvolvedOpBound_nonneg : 0 ≤ kolmogorovEvolvedOpBound V σ hm χ θ :=
  (kolmogorovEvolvedOpBound_pos V σ hm χ θ).le

end OpBound

end EvolvedObservables

/-! ### Counterexample to `\label{Q8}` / `\label{Di7}` continuity on `ℝ` -/

section ContinuityCounterexample

/-- Constant departure rate `m ≡ 1` satisfies `IsDepartureRate`. -/
theorem isDepartureRate_const_one {X : Type*} [TopologicalSpace X] :
    IsDepartureRate (fun (_ : X) (_ : ℝ≥0) ↦ (1 : ℝ)) := by
  rw [isDepartureRate_iff]
  exact ⟨continuous_const, fun _ _ ↦ zero_le_one, ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩,
    ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds, fun _ _ _ _ ↦ by simp⟩⟩

private lemma tendsto_compactAge_natCast :
    Filter.Tendsto (fun n : ℕ ↦ CompactAge.ofNNReal (n : ℝ≥0))
      Filter.atTop (𝓝 (CompactAge.ofNNReal 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((Metric.tendsto_nhds.mp tendsto_ageOmega_atTop) ε hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ageOmega_nonneg _)] at hn
  simpa [compactAge_dist_def] using hn

private lemma not_continuous_evolvedTheta_counterexample :
    let m : ℝ → ℝ≥0 → ℝ := fun _ _ ↦ 1
    let V := canonicalSpatialTestFamily ℝ
    let σ := canonicalAgeExponentSeq
    ∃ θ : TestPotentialIdx,
      (¬ Continuous fun p : ℝ × CompactAge ↦
        evolvedTheta V.toSpatialTestSeq σ m θ 1 p.1 p.2.toNNReal) ∧
      (¬ Continuous
        (shiftedEvolvedObs V σ isDepartureRate_const_one (volume : Measure ℝ) θ 1 0)) := by
  intro m V σ
  obtain ⟨s, c, hc_pos, hge⟩ := V.exists_ge_on_compact (isCompact_singleton (x := (0 : ℝ)))
  have hVs_pos : 0 < V s 0 := lt_of_lt_of_le hc_pos (hge 0 rfl)
  let θ : TestPotentialIdx := TestPotentialIdx.single (s, 2, 1)
  have heval_θ : ∀ α : ℝ≥0, evolvedTheta V.toSpatialTestSeq σ m θ 1 0 α =
      (Real.exp (-(V s 0 * markTestW σ 2 1 (α + 1))) - 1) * Real.exp (-1) := fun α ↦ by
    rw [evolvedTheta_def, survivalFactor_def, cumHazard_def, cumHazard_def]
    simp [θ, m, NNReal.coe_add, testPotentialTheta_def, compoundTestG_def]
  have hw_lt : markTestW σ 2 1 1 < 1 := by
    have hσ2 : 0 < σ 2 := by simpa [seq_one' σ] using σ.strictMono (show (1 : ℕ+) < 2 by decide)
    rw [markTestW_def, Real.exp_lt_one_iff,
      show markTestU 1 1 = 1 / 2 by rw [markTestU_def]; norm_num]
    linarith [mul_pos hσ2 (by norm_num : (0 : ℝ) < 1 / 2)]
  have h_lim_θ : Filter.Tendsto
      (fun n : ℕ ↦ evolvedTheta V.toSpatialTestSeq σ m θ 1 0 (n : ℝ≥0))
      Filter.atTop (𝓝 ((Real.exp (-V s 0) - 1) * Real.exp (-1))) := by
    have h_u_lim : Filter.Tendsto (fun n : ℕ ↦ markTestU 1 ((n : ℝ≥0) + 1)) Filter.atTop (𝓝 0) := by
      have hc := ((isContAgeDiff_markTestU 1).continuous.tendsto (CompactAge.ofNNReal 0)).comp
        (tendsto_compactAge_natCast.comp (tendsto_add_atTop_nat 1))
      rw [CompactAge.toNNReal_ofNNReal, markTestU_zero] at hc; exact hc.congr fun n ↦ by simp
    have hw_lim : Filter.Tendsto (fun n : ℕ ↦ markTestW σ 2 1 ((n : ℝ≥0) + 1))
        Filter.atTop (𝓝 1) := by
      simp_rw [markTestW_def]
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp
        (by simpa using (tendsto_const_nhds (x := -σ 2)).mul h_u_lim)
    simp_rw [heval_θ]
    exact (((Real.continuous_exp.tendsto (-V s 0)).comp
      (by simpa using (tendsto_const_nhds.mul hw_lim).neg)).sub tendsto_const_nhds).mul
      tendsto_const_nhds
  have h_ne_θ : (Real.exp (-V s 0) - 1) * Real.exp (-1) ≠
      evolvedTheta V.toSpatialTestSeq σ m θ 1 0 0 := by
    rw [show evolvedTheta V.toSpatialTestSeq σ m θ 1 0 0 =
        (Real.exp (-(V s 0 * markTestW σ 2 1 1)) - 1) * Real.exp (-1) by simpa using heval_θ 0]
    exact ne_of_lt (mul_lt_mul_of_pos_right (by
      linarith [Real.exp_lt_exp.mpr (show -V s 0 < -(V s 0 * markTestW σ 2 1 1) by nlinarith)])
      (Real.exp_pos _))
  refine ⟨θ, fun hcont ↦ ?_, fun hcont ↦ ?_⟩
  · have h_tend := ((hcont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).tendsto
        (CompactAge.ofNNReal 0)).comp tendsto_compactAge_natCast
    exact h_ne_θ (tendsto_nhds_unique h_lim_θ
      (by simpa [Function.comp_def, CompactAge.toNNReal_ofNNReal] using h_tend))
  · have h_tend_sing : Filter.Tendsto (fun n : ℕ ↦ markedSingleton V σ (0 : ℝ) (n : ℝ≥0))
        Filter.atTop (𝓝 (markedSingleton V σ (0 : ℝ) 0)) :=
      ((continuous_markedSingleton_compactAge V σ).comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).tendsto
        (CompactAge.ofNNReal 0) |>.comp tendsto_compactAge_natCast
    have heval_s : ∀ α : ℝ≥0,
        shiftedEvolvedObs V σ isDepartureRate_const_one (volume : Measure ℝ) θ 1 0
          (markedSingleton V σ (0 : ℝ) α) =
          1 + evolvedTheta V.toSpatialTestSeq σ m θ 1 0 α := fun α ↦ by
      rw [shiftedEvolvedObs_apply_zero, markedSum_markedSingleton,
        exp_neg_evolvedPotential V.toSpatialTestSeq σ isDepartureRate_const_one θ 1 0 α]
    have h_lim_s : Filter.Tendsto (fun n : ℕ ↦
        shiftedEvolvedObs V σ isDepartureRate_const_one (volume : Measure ℝ) θ 1 0
          (markedSingleton V σ (0 : ℝ) (n : ℝ≥0)))
        Filter.atTop (𝓝 (1 + (Real.exp (-V s 0) - 1) * Real.exp (-1))) := by
      simp_rw [heval_s]; exact tendsto_const_nhds.add h_lim_θ
    have heq := tendsto_nhds_unique h_lim_s ((hcont.tendsto _).comp h_tend_sing)
    rw [heval_s 0] at heq; exact h_ne_θ (by linarith)

/-- Erratum counterexample to `\label{Q8}`: even for `m ≡ 1` on `ℝ`, `evolvedTheta` need not
descend to a continuous function on `ℝ × CompactAge`. -/
theorem not_continuous_evolvedTheta_compactAge_real :
    ∃ θ : TestPotentialIdx,
      ¬ Continuous fun p : ℝ × CompactAge ↦
        evolvedTheta (canonicalSpatialTestFamily ℝ).toSpatialTestSeq canonicalAgeExponentSeq
          (fun (_ : ℝ) (_ : ℝ≥0) ↦ (1 : ℝ)) θ 1 p.1 p.2.toNNReal :=
  let ⟨θ, h1, _⟩ := not_continuous_evolvedTheta_counterexample; ⟨θ, h1⟩

/-- Erratum counterexample to `F^{\theta_1} ∈ C_b(\widehat{\Gamma})`: even for `m ≡ 1` on `ℝ`,
`shiftedEvolvedObs ... 1 0` need not be continuous on `MarkedConfig`. -/
theorem not_continuous_shiftedEvolvedObs_real :
    ∃ θ : TestPotentialIdx,
      ¬ Continuous (shiftedEvolvedObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
        isDepartureRate_const_one (volume : Measure ℝ) θ 1 0) :=
  let ⟨θ, _, h2⟩ := not_continuous_evolvedTheta_counterexample; ⟨θ, h2⟩

/-- Erratum counterexample to `\label{Di7}`: even for `m ≡ 1` on `ℝ`, `evolvedObs ... 1` need
not be continuous on `MarkedConfig`. -/
theorem not_continuous_evolvedObs_real :
    ∃ θ : TestPotentialIdx,
      ¬ Continuous (evolvedObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
        isDepartureRate_const_one (volume : Measure ℝ) θ 1) := by
  obtain ⟨θ, _, h2⟩ := not_continuous_evolvedTheta_counterexample
  refine ⟨θ, fun hc ↦ h2 ?_⟩
  rw [show (shiftedEvolvedObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
        isDepartureRate_const_one (volume : Measure ℝ) θ 1 0 :
        MarkedConfig (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq → ℝ) =
      fun γ ↦ Real.exp (-arrivalExponent (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
          (fun _ _ ↦ 1) (volume : Measure ℝ) θ 1) *
        evolvedObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
          isDepartureRate_const_one (volume : Measure ℝ) θ 1 γ by ext γ; simp]
  exact continuous_const.mul hc

end ContinuityCounterexample

end

end Papers.arxiv_2112_04992
