module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anni Sapountzi, Sandjai Bhulai, Ilja
   Cornelisz, Chris van Klaveren, "Personalized Stopping Rules in Bayesian Adaptive Mastery
   Assessment", arXiv:2103.03766v1, https://arxiv.org/abs/2103.03766v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import PaperLib.Probability.Distributions.GammaExponential
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.BetaBinomial.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Support
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.StrongLaw

/-!
# Mastery Score, Conjugate Updating, and Posterior Consistency

This module formalizes the mastery score $Z = P \cdot (1 - T / d)^+$, the parametric
Bernoulli--Exponential student response model $(\theta, \lambda)$, its closed-form expectation,
second moment, variance, monotonicity, asymptotics, opposite-profile ambiguity, and non-linear
isocurves, together with the conjugate Beta--Gamma posterior updates, predictive distributions,
numerical evaluations, and almost-sure strong-law consistency.

## Main declarations

- `Papers.«arxiv-2103.03766».scoreZ`, `Papers.«arxiv-2103.03766».studentResponseLaw`,
  `Papers.«arxiv-2103.03766».studentNatResponseLaw`,
  `Papers.«arxiv-2103.03766».expectScoreParam`,
  `Papers.«arxiv-2103.03766».secondMomentScoreParam`,
  `Papers.«arxiv-2103.03766».varianceScoreParam`.
- `Papers.«arxiv-2103.03766».integral_scoreZ_studentResponseLaw`,
  `Papers.«arxiv-2103.03766».integral_sq_scoreZ_studentResponseLaw`,
  `Papers.«arxiv-2103.03766».variance_scoreZ_studentResponseLaw`,
  `Papers.«arxiv-2103.03766».strictMonoOn_expectScoreParam_lam`,
  `Papers.«arxiv-2103.03766».strictMono_expectScoreParam_theta`,
  `Papers.«arxiv-2103.03766».exists_opposite_profiles_eq_expectScoreParam`,
  `Papers.«arxiv-2103.03766».isocurve_expectScoreParam_nonlinear`.
- `Papers.«arxiv-2103.03766».priorMeasure`, `Papers.«arxiv-2103.03766».betaUpdate`,
  `Papers.«arxiv-2103.03766».betaSeqUpdate`, `Papers.«arxiv-2103.03766».stateUpdate`,
  `Papers.«arxiv-2103.03766».stateSeqUpdate`,
  `Papers.«arxiv-2103.03766».expectResponseDecay`,
  `Papers.«arxiv-2103.03766».expectScorePost`.
- `Papers.«arxiv-2103.03766».expectScorePost_eq_integral_priorMeasure`,
  `Papers.«arxiv-2103.03766».expectScorePost_eq_integral_Ioi`,
  `Papers.«arxiv-2103.03766».tendsto_posterior_betaMean_ae`,
  `Papers.«arxiv-2103.03766».tendsto_posterior_betaVariance_of_mem_Icc`,
  `Papers.«arxiv-2103.03766».tendsto_posterior_gammaMean_ae`,
  `Papers.«arxiv-2103.03766».tendsto_expectScorePost_ae`.

## Source correspondence

- `paper.tex`:
  - Section 3: `scoreZ`, `studentResponseLaw`, `priorMeasure`, `betaUpdate`, `betaSeqUpdate`,
    `stateUpdate`, `stateSeqUpdate`, `predictiveProb_betaMeasure_and_betaBinomial_one`,
    `predictiveResponseTime_eq_lomax`, `expectResponseDecay`, `expectScorePost`,
    `expectScorePost_eq_integral_priorMeasure`, `expectScorePost_eq_integral_Ioi`.
  - Section 4.1: `integral_scoreZ_studentResponseLaw`, `variance_scoreZ_studentResponseLaw`,
    `strictMonoOn_expectScoreParam_lam`, `strictMono_expectScoreParam_theta`,
    `tendsto_expectScoreParam_lam_nhdsGT_zero`, `tendsto_expectScoreParam_lam_atTop`,
    `exists_opposite_profiles_eq_expectScoreParam`, `isocurve_expectScoreParam_nonlinear`.
  - Section 4.2: `expectScorePost_prior_095` through `expectScoreParam_06_0067_bounds`,
    `tendsto_posterior_betaMean_ae` through `tendsto_expectScorePost_ae`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03766

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

/-! ### Mastery score Z and parametric (θ, λ) response model -/

section ScoreAndParametricLaw

/-- Mastery score $Z = P \cdot \max(1 - T / d, 0)$ relative to maximum permitted duration $d$. -/
noncomputable def scoreZ (d p t : ℝ) : ℝ := p * max (1 - t / d) 0

/-- Definitional equality for `scoreZ`. -/
theorem scoreZ_def (d p t : ℝ) : scoreZ d p t = p * max (1 - t / d) 0 := rfl

/-- Incorrect responses ($P = 0$) receive score $0$. -/
@[simp, grind =]
theorem scoreZ_zero (d t : ℝ) : scoreZ d 0 t = 0 := by simp [scoreZ_def]

/-- Correct responses ($P = 1$) receive the truncated speed factor $\max(1 - T / d, 0)$. -/
@[simp, grind =]
theorem scoreZ_one (d t : ℝ) : scoreZ d 1 t = max (1 - t / d) 0 := by simp [scoreZ_def]

/-- Responses taking at least $d$ time units ($d > 0$) receive score $0$. -/
theorem scoreZ_of_le {d p t : ℝ} (hd : 0 < d) (ht : d ≤ t) : scoreZ d p t = 0 := by
  rw [scoreZ_def, max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr ht)), mul_zero]

/-- Nonnegativity of `scoreZ` for $p \ge 0$. -/
theorem scoreZ_nonneg {d p t : ℝ} (hp : 0 ≤ p) : 0 ≤ scoreZ d p t :=
  mul_nonneg hp (le_max_right _ _)

/-- Upper bound `scoreZ ≤ 1` for $d > 0$, $p \le 1$, and $t \ge 0$. -/
theorem scoreZ_le_one {d p t : ℝ} (hd : 0 < d) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    scoreZ d p t ≤ 1 := by
  have hmax : max (1 - t / d) 0 ≤ 1 :=
    max_le (sub_le_self 1 (div_nonneg ht hd.le)) zero_le_one
  exact (mul_le_mul_of_nonneg_right hp1 (le_max_right _ _)).trans (by simpa using hmax)

/-- Continuity of `(p, t) ↦ scoreZ d p t`. -/
@[fun_prop]
theorem continuous_scoreZ (d : ℝ) : Continuous fun z : ℝ × ℝ ↦ scoreZ d z.1 z.2 := by
  unfold scoreZ; fun_prop

/-- Measurability of `(p, t) ↦ scoreZ d p t`. -/
@[fun_prop]
theorem measurable_scoreZ (d : ℝ) : Measurable fun z : ℝ × ℝ ↦ scoreZ d z.1 z.2 :=
  (continuous_scoreZ d).measurable

/-- Parametric single-item student response law on $\mathbb{R} \times \mathbb{R}$: independent
$\mathrm{Ber}(\theta)$ and $\mathrm{Exp}(\lambda)$. -/
noncomputable def studentResponseLaw (θ : unitInterval) (lam : ℝ) : Measure (ℝ × ℝ) :=
  (bernoulliMeasure (1 : ℝ) 0 θ).prod (expMeasure lam)

/-- Definitional equality for `studentResponseLaw`. -/
theorem studentResponseLaw_def (θ : unitInterval) (lam : ℝ) :
    studentResponseLaw θ lam = (bernoulliMeasure (1 : ℝ) 0 θ).prod (expMeasure lam) := rfl

/-- Native $\mathbb{N} \times \mathbb{R}$ parametric single-item response law. -/
noncomputable def studentNatResponseLaw (θ : unitInterval) (lam : ℝ) : Measure (ℕ × ℝ) :=
  (bernoulliMeasure (1 : ℕ) 0 θ).prod (expMeasure lam)

/-- Definitional equality for `studentNatResponseLaw`. -/
theorem studentNatResponseLaw_def (θ : unitInterval) (lam : ℝ) :
    studentNatResponseLaw θ lam = (bernoulliMeasure (1 : ℕ) 0 θ).prod (expMeasure lam) := rfl

/-- `studentResponseLaw θ lam` is a probability measure for $\lambda > 0$. -/
theorem isProbabilityMeasure_studentResponseLaw (θ : unitInterval) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (studentResponseLaw θ lam) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [studentResponseLaw_def]; infer_instance

/-- `studentNatResponseLaw θ lam` is a probability measure for $\lambda > 0$. -/
theorem isProbabilityMeasure_studentNatResponseLaw (θ : unitInterval) {lam : ℝ}
    (hlam : 0 < lam) : IsProbabilityMeasure (studentNatResponseLaw θ lam) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [studentNatResponseLaw_def]; infer_instance

/-- Casting the accuracy coordinate of `studentNatResponseLaw` yields `studentResponseLaw`. -/
theorem map_cast_studentNatResponseLaw (θ : unitInterval) {lam : ℝ} (hlam : 0 < lam) :
    (studentNatResponseLaw θ lam).map (Prod.map (Nat.cast : ℕ → ℝ) id) =
      studentResponseLaw θ lam := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [studentNatResponseLaw_def, studentResponseLaw_def,
    ← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  congr 1; simp [map_bernoulliMeasure]

/-- The native Bernoulli factor of `studentNatResponseLaw` equals `binomial 1 θ`. -/
theorem studentNatResponseLaw_eq_binomial_prod (θ : unitInterval) (lam : ℝ) :
    studentNatResponseLaw θ lam = (binomial 1 θ).prod (expMeasure lam) := by
  rw [studentNatResponseLaw_def, binomial_one_eq_bernoulliMeasure]

/-- Closed-form parametric expectation $\mathbb{E}_{\theta, \lambda}[Z]$. -/
noncomputable def expectScoreParam (d θ lam : ℝ) : ℝ :=
  θ * (1 - (1 - Real.exp (-lam * d)) / (lam * d))

/-- Definitional equality for `expectScoreParam`. -/
theorem expectScoreParam_def (d θ lam : ℝ) :
    expectScoreParam d θ lam = θ * (1 - (1 - Real.exp (-lam * d)) / (lam * d)) := rfl

/-- Closed-form parametric second moment $\mathbb{E}_{\theta, \lambda}[Z^2]$. -/
noncomputable def secondMomentScoreParam (d θ lam : ℝ) : ℝ :=
  θ * (1 - 2 / (lam * d) + 2 * (1 - Real.exp (-lam * d)) / (lam * d) ^ 2)

/-- Definitional equality for `secondMomentScoreParam`. -/
theorem secondMomentScoreParam_def (d θ lam : ℝ) :
    secondMomentScoreParam d θ lam =
      θ * (1 - 2 / (lam * d) + 2 * (1 - Real.exp (-lam * d)) / (lam * d) ^ 2) := rfl

/-- Closed-form parametric variance $\mathrm{Var}_{\theta, \lambda}(Z)$. -/
noncomputable def varianceScoreParam (d θ lam : ℝ) : ℝ :=
  secondMomentScoreParam d θ lam - (expectScoreParam d θ lam) ^ 2

/-- Definitional equality for `varianceScoreParam`. -/
theorem varianceScoreParam_def (d θ lam : ℝ) :
    varianceScoreParam d θ lam =
      secondMomentScoreParam d θ lam - (expectScoreParam d θ lam) ^ 2 := rfl

private noncomputable def decayFactor (x : ℝ) : ℝ := 1 - (1 - Real.exp (-x)) / x

private noncomputable def secondMomentFactor (x : ℝ) : ℝ :=
  1 - 2 / x + 2 * (1 - Real.exp (-x)) / x ^ 2

private lemma expectScoreParam_eq_mul_decayFactor (d θ lam : ℝ) :
    expectScoreParam d θ lam = θ * decayFactor (lam * d) := by
  rw [expectScoreParam_def, decayFactor, neg_mul]

private lemma secondMomentScoreParam_eq_mul (d θ lam : ℝ) :
    secondMomentScoreParam d θ lam = θ * secondMomentFactor (lam * d) := by
  rw [secondMomentScoreParam_def, secondMomentFactor, neg_mul]

private lemma setIntegral_Ioi_max_pow_eq_Ioc {d : ℝ} (hd : 0 < d) (m : ℕ) (hm : 0 < m)
    (w : ℝ → ℝ) :
    ∫ t in Ioi 0, (max (1 - t / d) 0) ^ m * w t = ∫ t in Ioc 0 d, (1 - t / d) ^ m * w t := by
  have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ (max (1 - t / d) 0) ^ m * w t) =
      (Ioc (0 : ℝ) d).indicator (fun t ↦ (1 - t / d) ^ m * w t) := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) d
    · rw [Set.indicator_of_mem ht.1, Set.indicator_of_mem ht,
        max_eq_left (sub_nonneg.mpr ((div_le_one hd).mpr ht.2))]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0]
        have hdt : d < t := by by_contra hle; exact ht ⟨ht0, not_lt.mp hle⟩
        rw [max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr hdt.le)), zero_pow hm.ne', zero_mul]
      · rw [Set.indicator_of_notMem ht0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc]

private lemma setIntegral_Ioi_max_one_sub_div_eq_Ioc {d : ℝ} (hd : 0 < d) (w : ℝ → ℝ) :
    ∫ t in Ioi 0, max (1 - t / d) 0 * w t = ∫ t in Ioc 0 d, (1 - t / d) * w t := by
  simpa only [pow_one] using setIntegral_Ioi_max_pow_eq_Ioc hd 1 one_pos w

private lemma integral_max_one_sub_div_expMeasure {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∫ t, max (1 - t / d) 0 ∂expMeasure lam = decayFactor (lam * d) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  simp_rw [smul_eq_mul, mul_comm (lam * Real.exp _)]
  rw [setIntegral_Ioi_max_one_sub_div_eq_Ioc hd, ← intervalIntegral.integral_of_le hd.le]
  let F : ℝ → ℝ := fun t ↦ (1 / (lam * d) - (1 - t / d)) * Real.exp (-(lam * t))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) d,
      HasDerivAt F ((1 - t / d) * (lam * Real.exp (-(lam * t)))) t := fun t _ ↦ by
    have hu : HasDerivAt (fun x ↦ 1 / (lam * d) - (1 - x / d)) (1 / d) t := by
      convert (((hasDerivAt_id' t).div_const d).const_sub 1).const_sub (1 / (lam * d)) using 1; ring
    have hv : HasDerivAt (fun x ↦ Real.exp (-(lam * x))) (-lam * Real.exp (-(lam * t))) t := by
      convert (((hasDerivAt_id' t).const_mul lam).neg).exp using 1; simp; ring
    convert hu.mul hv using 1; field_simp [hd.ne', hlam.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 d)]
  dsimp only [F, decayFactor]
  rw [mul_zero, neg_zero, Real.exp_zero, zero_div, sub_zero, div_self hd.ne']
  field_simp [hd.ne', hlam.ne']; ring

private lemma integral_sq_max_one_sub_div_expMeasure {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∫ t, (max (1 - t / d) 0) ^ 2 ∂expMeasure lam = secondMomentFactor (lam * d) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  simp_rw [smul_eq_mul, mul_comm (lam * Real.exp _)]
  rw [setIntegral_Ioi_max_pow_eq_Ioc hd 2 (by norm_num), ← intervalIntegral.integral_of_le hd.le]
  let G : ℝ → ℝ := fun t ↦
    (-(1 - t / d) ^ 2 + 2 / (lam * d) * (1 - t / d) - 2 / (lam * d) ^ 2) *
      Real.exp (-(lam * t))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) d,
      HasDerivAt G ((1 - t / d) ^ 2 * (lam * Real.exp (-(lam * t)))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x ↦ 1 - x / d) (-1 / d) t := by
      convert ((hasDerivAt_id' t).div_const d).const_sub 1 using 1; ring
    have hpoly : HasDerivAt (fun x ↦ -(1 - x / d) ^ 2 + 2 / (lam * d) * (1 - x / d) -
        2 / (lam * d) ^ 2) (-(2 * (1 - t / d) * (-1 / d)) + 2 / (lam * d) * (-1 / d)) t := by
      convert (((hlin.pow 2).neg).add (hlin.const_mul (2 / (lam * d)))).sub_const
        (2 / (lam * d) ^ 2) using 1; ring
    have hv : HasDerivAt (fun x ↦ Real.exp (-(lam * x))) (-lam * Real.exp (-(lam * t))) t := by
      convert (((hasDerivAt_id' t).const_mul lam).neg).exp using 1; simp; ring
    convert hpoly.mul hv using 1; field_simp [hd.ne', hlam.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 d)]
  dsimp only [G, secondMomentFactor]
  rw [mul_zero, neg_zero, Real.exp_zero, zero_div, sub_zero, div_self hd.ne']
  field_simp [hd.ne', hlam.ne']; ring

private lemma ae_mem_unit_bernoulli (θ : unitInterval) :
    ∀ᵐ p ∂bernoulliMeasure (1 : ℝ) 0 θ, p = 0 ∨ p = 1 := by
  have huniv : bernoulliMeasure (1 : ℝ) 0 θ ({0, 1} : Set ℝ) = 1 :=
    bernoulliMeasure_apply_of_mem_of_mem θ ((measurableSet_singleton (1 : ℝ)).insert 0)
      (Or.inr rfl) (Or.inl rfl)
  rw [ae_iff]
  have hcompl : {p : ℝ | ¬ (p = 0 ∨ p = 1)} = ({0, 1} : Set ℝ)ᶜ := by ext p; simp
  rw [hcompl, measure_compl ((measurableSet_singleton (1 : ℝ)).insert 0) (measure_ne_top _ _),
    huniv, measure_univ, tsub_self]

private lemma memLp_scoreZ_studentResponseLaw (θ : unitInterval) {d lam : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    MemLp (fun z : ℝ × ℝ ↦ scoreZ d z.1 z.2) 2 (studentResponseLaw θ lam) := by
  let _ := isProbabilityMeasure_studentResponseLaw θ hlam
  have hae1 : ∀ᵐ z ∂studentResponseLaw θ lam, z.1 = 0 ∨ z.1 = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_unit_bernoulli θ)
  have hae2 : ∀ᵐ z ∂studentResponseLaw θ lam, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure lam)
  refine memLp_of_bounded (a := 0) (b := 1) ?_ (measurable_scoreZ d).aestronglyMeasurable 2
  filter_upwards [hae1, hae2] with z hz1 hz2
  have hp0 : 0 ≤ z.1 := by rcases hz1 with h | h <;> linarith
  have hp1 : z.1 ≤ 1 := by rcases hz1 with h | h <;> linarith
  exact ⟨scoreZ_nonneg hp0, scoreZ_le_one hd hp1 hz2.le⟩

/-- Integrability of `scoreZ d` under `studentResponseLaw θ lam` for $d, \lambda > 0$. -/
theorem integrable_scoreZ_studentResponseLaw (θ : unitInterval) {d lam : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    Integrable (fun z : ℝ × ℝ ↦ scoreZ d z.1 z.2) (studentResponseLaw θ lam) := by
  let _ := isProbabilityMeasure_studentResponseLaw θ hlam
  exact (memLp_scoreZ_studentResponseLaw θ hd hlam).integrable one_le_two

/-- Expected mastery score under `studentResponseLaw θ lam` equals `expectScoreParam d θ lam`. -/
theorem integral_scoreZ_studentResponseLaw (θ : unitInterval) {d lam : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    ∫ z, scoreZ d z.1 z.2 ∂studentResponseLaw θ lam = expectScoreParam d θ lam := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [studentResponseLaw_def, expectScoreParam_eq_mul_decayFactor]
  change ∫ z, z.1 * max (1 - z.2 / d) 0 ∂(bernoulliMeasure (1 : ℝ) 0 θ).prod (expMeasure lam) = _
  rw [integral_prod_mul (fun p : ℝ ↦ p) (fun t : ℝ ↦ max (1 - t / d) 0),
    TauCeti.Probability.integral_id_bernoulliMeasure, integral_max_one_sub_div_expMeasure hd hlam]

/-- Second moment of `scoreZ d` under `studentResponseLaw θ lam` equals
`secondMomentScoreParam d θ lam`. -/
theorem integral_sq_scoreZ_studentResponseLaw (θ : unitInterval) {d lam : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    ∫ z, (scoreZ d z.1 z.2) ^ 2 ∂studentResponseLaw θ lam = secondMomentScoreParam d θ lam := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [studentResponseLaw_def, secondMomentScoreParam_eq_mul]
  have hsq : (fun z : ℝ × ℝ ↦ (scoreZ d z.1 z.2) ^ 2) =
      fun z ↦ z.1 ^ 2 * (max (1 - z.2 / d) 0) ^ 2 := by ext z; simp [scoreZ_def]; ring
  have hber2 : ∫ p : ℝ, p ^ 2 ∂bernoulliMeasure (1 : ℝ) 0 θ = (θ : ℝ) := by
    rw [integral_bernoulliMeasure]; simp
  rw [hsq, integral_prod_mul (fun p : ℝ ↦ p ^ 2) (fun t : ℝ ↦ (max (1 - t / d) 0) ^ 2),
    hber2, integral_sq_max_one_sub_div_expMeasure hd hlam]

/-- Variance of `scoreZ d` under `studentResponseLaw θ lam` equals `varianceScoreParam`. -/
theorem variance_scoreZ_studentResponseLaw (θ : unitInterval) {d lam : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) :
    Var[fun z : ℝ × ℝ ↦ scoreZ d z.1 z.2; studentResponseLaw θ lam] =
      varianceScoreParam d θ lam := by
  let _ := isProbabilityMeasure_studentResponseLaw θ hlam
  rw [variance_eq_sub (memLp_scoreZ_studentResponseLaw θ hd hlam)]
  simp only [Pi.pow_apply]
  rw [integral_sq_scoreZ_studentResponseLaw θ hd hlam,
    integral_scoreZ_studentResponseLaw θ hd hlam, varianceScoreParam_def]

private lemma decayFactor_pos {x : ℝ} (hx : 0 < x) : 0 < decayFactor x := by
  have hexp : 1 - x < Real.exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have hdiv : (1 - Real.exp (-x)) / x < 1 := (div_lt_one hx).mpr (by linarith)
  dsimp [decayFactor]; linarith

private lemma decayFactor_lt_one {x : ℝ} (hx : 0 < x) : decayFactor x < 1 := by
  have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hpos : 0 < (1 - Real.exp (-x)) / x := div_pos (sub_pos.mpr hexp) hx
  dsimp [decayFactor]; linarith

/-- Nonnegativity of `expectScoreParam` when $d > 0$, $\theta \ge 0$, and $\lambda > 0$. -/
theorem expectScoreParam_nonneg {d θ lam : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hlam : 0 < lam) :
    0 ≤ expectScoreParam d θ lam := by
  rw [expectScoreParam_eq_mul_decayFactor]
  exact mul_nonneg hθ (decayFactor_pos (mul_pos hlam hd)).le

/-- Strict positivity of `expectScoreParam` when $d, \theta, \lambda > 0$. -/
theorem expectScoreParam_pos {d θ lam : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hlam : 0 < lam) :
    0 < expectScoreParam d θ lam := by
  rw [expectScoreParam_eq_mul_decayFactor]
  exact mul_pos hθ (decayFactor_pos (mul_pos hlam hd))

/-- Strict upper bound `expectScoreParam d θ lam < θ` for $d, \theta, \lambda > 0$. -/
theorem expectScoreParam_lt_theta {d θ lam : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hlam : 0 < lam) :
    expectScoreParam d θ lam < θ := by
  rw [expectScoreParam_eq_mul_decayFactor]
  exact mul_lt_of_lt_one_right hθ (decayFactor_lt_one (mul_pos hlam hd))

/-- Upper bound `expectScoreParam d θ lam ≤ θ` for $d > 0$, $\theta \ge 0$, and $\lambda > 0$. -/
theorem expectScoreParam_le_theta {d θ lam : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hlam : 0 < lam) :
    expectScoreParam d θ lam ≤ θ := by
  rw [expectScoreParam_eq_mul_decayFactor]
  exact mul_le_of_le_one_right hθ (decayFactor_lt_one (mul_pos hlam hd)).le

private noncomputable def decayFactorDeriv (x : ℝ) : ℝ :=
  (1 - (1 + x) * Real.exp (-x)) / x ^ 2

private lemma hasDerivAt_decayFactor {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt decayFactor (decayFactorDeriv x) x := by
  have hu : HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x :=
    (((hasDerivAt_id' x).neg.exp).const_sub 1).congr_deriv (by simp)
  exact ((hu.div (hasDerivAt_id' x) hx).const_sub 1).congr_deriv
    (by simp only [decayFactorDeriv]; field_simp [hx]; ring)

private lemma decayFactorDeriv_pos {x : ℝ} (hx : 0 < x) : 0 < decayFactorDeriv x := by
  have h1 : 1 + x < Real.exp x := by linarith [Real.add_one_lt_exp hx.ne']
  have he := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  exact div_pos (sub_pos.mpr he) (sq_pos_of_pos hx)

private lemma hasDerivAt_decayFactorDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt decayFactorDeriv
      (((x ^ 2 + 2 * x + 2) * Real.exp (-x) - 2) / x ^ 3) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id' x).neg.exp).congr_deriv (by simp)
  have hp : HasDerivAt (fun t ↦ 1 - (1 + t) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    have hlin : HasDerivAt (fun t ↦ 1 + t) 1 x :=
      ((hasDerivAt_id' x).const_add 1).congr_deriv (by ring)
    exact ((hlin.mul hexp).const_sub 1).congr_deriv (by ring)
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    ((hasDerivAt_id' x).pow 2).congr_deriv (by simp)
  exact (hp.div hq (pow_ne_zero 2 hx)).congr_deriv (by field_simp [hx]; ring)

private lemma strictAntiOn_decayFactorDeriv : StrictAntiOn decayFactorDeriv (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun x ↦ ((x ^ 2 + 2 * x + 2) * Real.exp (-x) - 2) / x ^ 3)
    (fun x hx ↦ (hasDerivAt_decayFactorDeriv hx.out.ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx
      exact (hasDerivAt_decayFactorDeriv hx.out.ne').hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hs4 := Real.sum_le_exp_of_nonneg hx.out.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hs4
  have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac3] at hs4
  have hpow3 : 0 < x ^ 3 / 6 := div_pos (pow_pos hx.out 3) (by norm_num)
  have hle : x ^ 2 + 2 * x + 2 < 2 * Real.exp x := by linarith
  have hmul := mul_lt_mul_of_pos_right hle (Real.exp_pos (-x))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) (pow_pos hx.out 3)

private lemma strictMonoOn_decayFactor : StrictMonoOn decayFactor (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (f' := decayFactorDeriv)
    (fun x hx ↦ (hasDerivAt_decayFactor hx.out.ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx
      exact (hasDerivAt_decayFactor hx.out.ne').hasDerivWithinAt)
    fun x hx ↦ by rw [interior_Ioi] at hx; exact decayFactorDeriv_pos hx.out

/-- For $d, \theta > 0$, `expectScoreParam d θ` is strictly increasing in $\lambda > 0$. -/
theorem strictMonoOn_expectScoreParam_lam {d θ : ℝ} (hd : 0 < d) (hθ : 0 < θ) :
    StrictMonoOn (fun lam ↦ expectScoreParam d θ lam) (Ioi 0) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  simp only [expectScoreParam_eq_mul_decayFactor]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_decayFactor (mul_pos h₁.out hd) (mul_pos h₂.out hd)
      (mul_lt_mul_of_pos_right hlt hd)) hθ

/-- For $d, \lambda > 0$, `expectScoreParam d · lam` is strictly increasing in $\theta$. -/
theorem strictMono_expectScoreParam_theta {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    StrictMono (fun θ ↦ expectScoreParam d θ lam) := by
  intro θ₁ θ₂ hlt
  simp only [expectScoreParam_eq_mul_decayFactor]
  exact mul_lt_mul_of_pos_right hlt (decayFactor_pos (mul_pos hlam hd))

/-- As $\lambda \to 0^+$, the expected mastery score tends to $0$. -/
theorem tendsto_expectScoreParam_lam_nhdsGT_zero {d θ : ℝ} (hd : 0 < d) :
    Tendsto (fun lam ↦ expectScoreParam d θ lam) (𝓝[>] 0) (𝓝 0) := by
  have hdec : Tendsto decayFactor (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hε)] with x hx
    have hx1 : |-x| ≤ 1 := by rw [abs_neg, abs_of_pos hx.1]; exact hx.2.le.trans (min_le_left _ _)
    have hbd := Real.abs_exp_sub_one_sub_id_le hx1
    have heq : decayFactor x = (Real.exp (-x) - 1 - (-x)) / x := by
      dsimp [decayFactor]; field_simp [hx.1.ne']; ring
    rw [Real.dist_eq, sub_zero, heq, abs_div, abs_of_pos hx.1]
    have hsq : |Real.exp (-x) - 1 - -x| / x ≤ x := by
      rw [div_le_iff₀ hx.1]; linarith [show (-x) ^ 2 = x * x by ring]
    exact hsq.trans_lt (hx.2.trans_le (min_le_right _ _))
  have hmul0 : Tendsto (fun lam : ℝ ↦ lam * d) (𝓝 0) (𝓝 0) := by
    simpa [zero_mul] using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const d
  have hmul : Tendsto (fun lam : ℝ ↦ lam * d) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hmul0.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun _ h ↦ mul_pos h hd)
  simpa [expectScoreParam_eq_mul_decayFactor] using (hdec.comp hmul).const_mul θ

/-- As $\lambda \to \infty$, the expected mastery score tends to $\theta$. -/
theorem tendsto_expectScoreParam_lam_atTop {d θ : ℝ} (hd : 0 < d) :
    Tendsto (fun lam ↦ expectScoreParam d θ lam) atTop (𝓝 θ) := by
  have hxd : Tendsto (fun lam : ℝ ↦ lam * d) atTop atTop := Tendsto.atTop_mul_const hd tendsto_id
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * d))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hxd)
  have hdiv : Tendsto (fun lam : ℝ ↦ (1 - Real.exp (-(lam * d))) / (lam * d)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_atTop hxd
  simpa [expectScoreParam_eq_mul_decayFactor, decayFactor] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul θ

private lemma secondMomentFactor_lt_decayFactor {x : ℝ} (hx : 0 < x) :
    secondMomentFactor x < decayFactor x := by
  let k : ℝ → ℝ := fun t ↦ (2 + t) - (2 - t) * Real.exp t
  have hk_deriv : ∀ t, HasDerivAt k (1 + (t - 1) * Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 2
    convert h1.sub (h2.mul (Real.hasDerivAt_exp t)) using 1; ring
  have hk'_deriv : ∀ t, HasDerivAt (fun s ↦ 1 + (s - 1) * Real.exp s) (t * Real.exp t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const 1
      convert (h1.mul (Real.hasDerivAt_exp t)).const_add 1 using 1; ring
  have hk'_mono : StrictMonoOn (fun s ↦ 1 + (s - 1) * Real.exp s) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hk'_deriv t).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact mul_pos ht.out (Real.exp_pos t))
  have hk_mono : StrictMonoOn k (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hk_deriv t).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        have h0 : (1 + ((0 : ℝ) - 1) * Real.exp 0) = 0 := by simp
        rw [← h0]; exact hk'_mono (mem_Ici.mpr le_rfl) ht.out.le ht.out
  have hk_pos : 0 < k x := by
    have hk0 : k 0 = 0 := by simp [k]
    rw [← hk0]; exact hk_mono (mem_Ici.mpr le_rfl) hx.le hx
  have hneg := mul_lt_mul_of_pos_right (sub_pos.mp hk_pos) (Real.exp_pos (-x))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hneg
  have hdiff : decayFactor x - secondMomentFactor x =
      (x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x))) / x ^ 2 := by
    dsimp [decayFactor, secondMomentFactor]; field_simp [hx.ne']; ring
  linarith [div_pos (by linarith : 0 < x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x)))
    (sq_pos_of_pos hx)]

/-- For any $d > 0$ and $\mu \in (0, 1)$, there exist two opposite profiles $(\theta_1, \lambda_1)$
(lower accuracy, faster) and $(\theta_2, \lambda_2)$ (higher accuracy, slower) sharing expected
mastery $\mu$ with strictly smaller variance for the slower, higher-accuracy profile. -/
theorem exists_opposite_profiles_eq_expectScoreParam {d μ : ℝ}
    (hd : 0 < d) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ θ₁ θ₂ : unitInterval, ∃ lam₁ lam₂ : ℝ,
      0 < (θ₁ : ℝ) ∧ θ₁ < θ₂ ∧ (θ₂ : ℝ) < 1 ∧ 0 < lam₂ ∧ lam₂ < lam₁ ∧
      expectScoreParam d θ₁ lam₁ = μ ∧ expectScoreParam d θ₂ lam₂ = μ ∧
      varianceScoreParam d θ₂ lam₂ < varianceScoreParam d θ₁ lam₁ := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim_g : Tendsto (fun x ↦ decayFactor x) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_atTop tendsto_id
    simpa [decayFactor] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hlim_h : Tendsto (fun x ↦ secondMomentFactor x) atTop (𝓝 1) := by
    have h2x : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2x2 : Tendsto (fun x : ℝ ↦ 2 * (1 - Real.exp (-x)) / x ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul 2).div_atTop
        (tendsto_pow_atTop (by norm_num))
    simpa [secondMomentFactor] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h2x).add h2x2
  have hlim_ratio : Tendsto (fun x : ℝ ↦ secondMomentFactor x / decayFactor x) atTop (𝓝 1) := by
    simpa [Pi.div_def] using hlim_h.div hlim_g one_ne_zero
  obtain ⟨x₂, hx₂_gt0, hx₂_g⟩ : ∃ x₂ : ℝ, 0 < x₂ ∧ μ < decayFactor x₂ := by
    obtain ⟨N, hN⟩ := (hlim_g.eventually (lt_mem_nhds hμ1)).exists_forall_of_atTop
    exact ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), hN _ (le_max_left N 1)⟩
  have hratio₂_lt1 : secondMomentFactor x₂ / decayFactor x₂ < 1 :=
    (div_lt_one (decayFactor_pos hx₂_gt0)).mpr (secondMomentFactor_lt_decayFactor hx₂_gt0)
  have hev1 := (eventually_gt_atTop x₂).and
    ((hlim_g.eventually (lt_mem_nhds (decayFactor_lt_one hx₂_gt0))).and
      (hlim_ratio.eventually (lt_mem_nhds hratio₂_lt1)))
  obtain ⟨x₁, hx₂₁, hg₂₁, hratio₂₁⟩ := hev1.exists
  have hg₁_pos : 0 < decayFactor x₁ := decayFactor_pos (hx₂_gt0.trans hx₂₁)
  have hg₂_pos : 0 < decayFactor x₂ := decayFactor_pos hx₂_gt0
  let t₁ : ℝ := μ / decayFactor x₁
  let t₂ : ℝ := μ / decayFactor x₂
  have ht₁_pos : 0 < t₁ := div_pos hμ0 hg₁_pos
  have ht₂_lt1 : t₂ < 1 := (div_lt_one hg₂_pos).mpr hx₂_g
  have ht₁₂ : t₁ < t₂ := div_lt_div_of_pos_left hμ0 hg₂_pos hg₂₁
  refine ⟨⟨t₁, ht₁_pos.le, (ht₁₂.trans ht₂_lt1).le⟩,
    ⟨t₂, (ht₁_pos.trans ht₁₂).le, ht₂_lt1.le⟩, x₁ / d, x₂ / d,
    ht₁_pos, ht₁₂, ht₂_lt1, div_pos hx₂_gt0 hd, div_lt_div_of_pos_right hx₂₁ hd, ?_, ?_, ?_⟩
  · simp [expectScoreParam_eq_mul_decayFactor, t₁, div_mul_cancel₀ _ hd.ne', hg₁_pos.ne']
  · simp [expectScoreParam_eq_mul_decayFactor, t₂, div_mul_cancel₀ _ hd.ne', hg₂_pos.ne']
  · simp only [varianceScoreParam_def, secondMomentScoreParam_eq_mul,
      expectScoreParam_eq_mul_decayFactor, div_mul_cancel₀ _ hd.ne']
    have he₁ : t₁ * decayFactor x₁ = μ := div_mul_cancel₀ μ hg₁_pos.ne'
    have he₂ : t₂ * decayFactor x₂ = μ := div_mul_cancel₀ μ hg₂_pos.ne'
    rw [he₁, he₂]
    have hmul : μ * (secondMomentFactor x₂ / decayFactor x₂) <
        μ * (secondMomentFactor x₁ / decayFactor x₁) := mul_lt_mul_of_pos_left hratio₂₁ hμ0
    linarith [show t₂ * secondMomentFactor x₂ = μ * (secondMomentFactor x₂ / decayFactor x₂) by
      dsimp [t₂]; ring,
      show t₁ * secondMomentFactor x₁ = μ * (secondMomentFactor x₁ / decayFactor x₁) by
      dsimp [t₁]; ring]

/-- Specialization of `exists_opposite_profiles_eq_expectScoreParam` to $\mu = 0.42$ and
$d = 20$. -/
theorem exists_opposite_profiles_042_20 :
    ∃ θ₁ θ₂ : unitInterval, ∃ lam₁ lam₂ : ℝ,
      0 < (θ₁ : ℝ) ∧ θ₁ < θ₂ ∧ (θ₂ : ℝ) < 1 ∧ 0 < lam₂ ∧ lam₂ < lam₁ ∧
      expectScoreParam 20 θ₁ lam₁ = 42 / 100 ∧ expectScoreParam 20 θ₂ lam₂ = 42 / 100 ∧
      varianceScoreParam 20 θ₂ lam₂ < varianceScoreParam 20 θ₁ lam₁ :=
  exists_opposite_profiles_eq_expectScoreParam (by norm_num) (by norm_num) (by norm_num)

private lemma decayFactor_strictMidpointConcave {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hlt : x₁ < x₂) :
    (decayFactor x₁ + decayFactor x₂) / 2 < decayFactor ((x₁ + x₂) / 2) := by
  let m : ℝ := (x₁ + x₂) / 2
  have hm₁ : x₁ < m := by dsimp [m]; linarith
  have hm₂ : m < x₂ := by dsimp [m]; linarith
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope decayFactor decayFactorDeriv hm₁
    (fun x hx ↦
      (hasDerivAt_decayFactor (lt_of_lt_of_le hx₁ hx.1).ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_decayFactor (hx₁.trans hx.1).ne')
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope decayFactor decayFactorDeriv hm₂
    (fun x hx ↦ (hasDerivAt_decayFactor
      (lt_of_lt_of_le (hx₁.trans hm₁) hx.1).ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_decayFactor ((hx₁.trans hm₁).trans hx.1).ne')
  have hderiv_lt : decayFactorDeriv c₂ < decayFactorDeriv c₁ :=
    strictAntiOn_decayFactorDeriv (hx₁.trans hc₁.1) ((hx₁.trans hc₁.1).trans (hc₁.2.trans hc₂.1))
      (hc₁.2.trans hc₂.1)
  have hd₁ : decayFactor m - decayFactor x₁ = decayFactorDeriv c₁ * ((x₂ - x₁) / 2) := by
    rw [← show m - x₁ = (x₂ - x₁) / 2 by dsimp [m]; ring, hs₁,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hm₁.ne')]
  have hd₂ : decayFactor x₂ - decayFactor m = decayFactorDeriv c₂ * ((x₂ - x₁) / 2) := by
    rw [← show x₂ - m = (x₂ - x₁) / 2 by dsimp [m]; ring, hs₂,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hm₂.ne')]
  linarith [mul_lt_mul_of_pos_right hderiv_lt (show 0 < (x₂ - x₁) / 2 by linarith)]

/-- Non-linearity of $\mathbb{E}[Z]$ isocurves in $(\theta, \lambda)$: the Euclidean midpoint of
two distinct equal-mean profiles lies strictly above their $\mu$-isocurve. -/
theorem isocurve_expectScoreParam_nonlinear {d μ θ₁ θ₂ lam₁ lam₂ : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hne : θ₁ ≠ θ₂)
    (h₁ : expectScoreParam d θ₁ lam₁ = μ) (h₂ : expectScoreParam d θ₂ lam₂ = μ) :
    μ < expectScoreParam d ((θ₁ + θ₂) / 2) ((lam₁ + lam₂) / 2) := by
  rw [expectScoreParam_eq_mul_decayFactor] at h₁ h₂ ⊢
  have hlam_ne : lam₁ ≠ lam₂ := by
    intro heq; subst heq
    exact hne (mul_right_cancel₀ (decayFactor_pos (mul_pos hlam₁ hd)).ne' (h₁.trans h₂.symm))
  let x₁ : ℝ := lam₁ * d
  let x₂ : ℝ := lam₂ * d
  have hx₁ : 0 < x₁ := mul_pos hlam₁ hd
  have hx₂ : 0 < x₂ := mul_pos hlam₂ hd
  have hg₁ : 0 < decayFactor x₁ := decayFactor_pos hx₁
  have hg₂ : 0 < decayFactor x₂ := decayFactor_pos hx₂
  have hθ₁ : θ₁ = μ / decayFactor x₁ := eq_div_of_mul_eq hg₁.ne' h₁
  have hθ₂ : θ₂ = μ / decayFactor x₂ := eq_div_of_mul_eq hg₂.ne' h₂
  have hmid_conc : (decayFactor x₁ + decayFactor x₂) / 2 < decayFactor ((x₁ + x₂) / 2) := by
    rcases lt_or_gt_of_ne hlam_ne with hlt | hlt
    · exact decayFactor_strictMidpointConcave hx₁ (mul_lt_mul_of_pos_right hlt hd)
    · simpa [add_comm] using
        decayFactor_strictMidpointConcave hx₂ (mul_lt_mul_of_pos_right hlt hd)
  have hg_ne : decayFactor x₁ ≠ decayFactor x₂ := fun heq ↦ hne (by rw [hθ₁, hθ₂, heq])
  have ham_hm : 1 < ((1 / decayFactor x₁ + 1 / decayFactor x₂) / 2) *
      ((decayFactor x₁ + decayFactor x₂) / 2) := by
    have hdiff : ((1 / decayFactor x₁ + 1 / decayFactor x₂) / 2) *
        ((decayFactor x₁ + decayFactor x₂) / 2) - 1 =
        (decayFactor x₁ - decayFactor x₂) ^ 2 / (4 * decayFactor x₁ * decayFactor x₂) := by
      field_simp [hg₁.ne', hg₂.ne']; ring
    have hpos : 0 < (decayFactor x₁ - decayFactor x₂) ^ 2 / (4 * decayFactor x₁ * decayFactor x₂) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hg_ne)) (mul_pos (mul_pos (by norm_num) hg₁) hg₂)
    linarith [hdiff, hpos]
  have hprod2 : 1 < ((1 / decayFactor x₁ + 1 / decayFactor x₂) / 2) * decayFactor ((x₁ + x₂) / 2) :=
    ham_hm.trans (mul_lt_mul_of_pos_left hmid_conc
      (half_pos (add_pos (one_div_pos.mpr hg₁) (one_div_pos.mpr hg₂))))
  have hmid_eq : (θ₁ + θ₂) / 2 * decayFactor ((lam₁ + lam₂) / 2 * d) =
      μ * (((1 / decayFactor x₁ + 1 / decayFactor x₂) / 2) * decayFactor ((x₁ + x₂) / 2)) := by
    rw [hθ₁, hθ₂, show (lam₁ + lam₂) / 2 * d = (x₁ + x₂) / 2 by dsimp [x₁, x₂]; ring]
    ring
  rw [hmid_eq]
  exact lt_mul_of_one_lt_right hμ hprod2

end ScoreAndParametricLaw

/-! ### Conjugate Beta--Gamma updates and posterior predictive expectations -/

section ConjugateUpdatesAndPredictive

/-- Joint Beta--Gamma prior (or posterior) measure
$\mathrm{Beta}(a, b) \otimes \mathrm{Gamma}(n, g)$. -/
noncomputable def priorMeasure (a b n g : ℝ) : Measure (ℝ × ℝ) :=
  (betaMeasure a b).prod (gammaMeasure n g)

/-- Definitional equality for `priorMeasure`. -/
theorem priorMeasure_def (a b n g : ℝ) :
    priorMeasure a b n g = (betaMeasure a b).prod (gammaMeasure n g) := rfl

/-- `priorMeasure a b n g` is a probability measure whenever $a, b, n, g > 0$. -/
theorem isProbabilityMeasure_priorMeasure {a b n g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    IsProbabilityMeasure (priorMeasure a b n g) := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_gammaMeasure hn hg
  rw [priorMeasure_def]; infer_instance

/-- Single-observation conjugate Beta update $(a, b), c \mapsto (a + c, b + 1 - c)$. -/
def betaUpdate (p : ℝ × ℝ) (c : Bool) : ℝ × ℝ :=
  (p.1 + if c then 1 else 0, p.2 + if c then 0 else 1)

/-- Definitional equality for `betaUpdate`. -/
theorem betaUpdate_def (p : ℝ × ℝ) (c : Bool) :
    betaUpdate p c = (p.1 + if c then 1 else 0, p.2 + if c then 0 else 1) := rfl

/-- First coordinate of `betaUpdate`. -/
@[simp, grind =] theorem betaUpdate_fst (p : ℝ × ℝ) (c : Bool) :
    (betaUpdate p c).1 = p.1 + if c then 1 else 0 := rfl

/-- Second coordinate of `betaUpdate`. -/
@[simp, grind =] theorem betaUpdate_snd (p : ℝ × ℝ) (c : Bool) :
    (betaUpdate p c).2 = p.2 + if c then 0 else 1 := rfl

/-- Correct observation evaluation of `betaUpdate`. -/
@[simp, grind =] theorem betaUpdate_true (p : ℝ × ℝ) : betaUpdate p true = (p.1 + 1, p.2) := by
  simp [betaUpdate_def]

/-- Incorrect observation evaluation of `betaUpdate`. -/
@[simp, grind =] theorem betaUpdate_false (p : ℝ × ℝ) : betaUpdate p false = (p.1, p.2 + 1) := by
  simp [betaUpdate_def]

/-- Sequential Beta conjugate update along a list of Boolean correctness observations. -/
def betaSeqUpdate (p : ℝ × ℝ) (L : List Bool) : ℝ × ℝ := L.foldl betaUpdate p

/-- Definitional equality for `betaSeqUpdate`. -/
theorem betaSeqUpdate_def (p : ℝ × ℝ) (L : List Bool) :
    betaSeqUpdate p L = L.foldl betaUpdate p := rfl

/-- Empty observation list leaves Beta parameters unchanged. -/
@[simp, grind =] theorem betaSeqUpdate_nil (p : ℝ × ℝ) : betaSeqUpdate p [] = p := rfl

/-- Cons step for `betaSeqUpdate`. -/
@[simp, grind =] theorem betaSeqUpdate_cons (p : ℝ × ℝ) (c : Bool) (L : List Bool) :
    betaSeqUpdate p (c :: L) = betaSeqUpdate (betaUpdate p c) L := rfl

/-- Batch append law for `betaSeqUpdate`. -/
@[simp] theorem betaSeqUpdate_append (p : ℝ × ℝ) (L₁ L₂ : List Bool) :
    betaSeqUpdate p (L₁ ++ L₂) = betaSeqUpdate (betaSeqUpdate p L₁) L₂ := by
  simp only [betaSeqUpdate_def, List.foldl_append]

/-- Closed-form batch formula for `betaSeqUpdate`. -/
theorem betaSeqUpdate_eq (p : ℝ × ℝ) (L : List Bool) :
    betaSeqUpdate p L = (p.1 + (L.count true : ℝ), p.2 + (L.count false : ℝ)) := by
  induction L generalizing p with
  | nil => simp
  | cons c tl ih => rw [betaSeqUpdate_cons, ih]; cases c <;> simp <;> ring

/-- Permutation invariance of `betaSeqUpdate`. -/
theorem betaSeqUpdate_eq_of_perm {L₁ L₂ : List Bool} (h : L₁.Perm L₂) (p : ℝ × ℝ) :
    betaSeqUpdate p L₁ = betaSeqUpdate p L₂ := by
  rw [betaSeqUpdate_eq, betaSeqUpdate_eq, h.count_eq true, h.count_eq false]

/-- Single-step Beta update coincides with `betaBinomialPosteriorKernel 1`. -/
theorem betaMeasure_betaUpdate (a b : ℝ) (c : Bool) :
    betaMeasure (betaUpdate (a, b) c).1 (betaUpdate (a, b) c).2 =
      betaBinomialPosteriorKernel 1 a b c.toNat := by cases c <;> simp

/-- Sequential Beta posterior equals
$\mathrm{Beta}(a + \#\mathrm{correct}, b + \#\mathrm{incorrect})$. -/
theorem betaMeasure_betaSeqUpdate (a b : ℝ) (L : List Bool) :
    betaMeasure (betaSeqUpdate (a, b) L).1 (betaSeqUpdate (a, b) L).2 =
      betaMeasure (a + (L.count true : ℝ)) (b + (L.count false : ℝ)) := by rw [betaSeqUpdate_eq]

/-- Permutation invariance of the sequential Beta posterior law. -/
theorem betaMeasure_betaSeqUpdate_eq_of_perm {L₁ L₂ : List Bool} (h : L₁.Perm L₂) (p : ℝ × ℝ) :
    betaMeasure (betaSeqUpdate p L₁).1 (betaSeqUpdate p L₁).2 =
      betaMeasure (betaSeqUpdate p L₂).1 (betaSeqUpdate p L₂).2 := by
  rw [betaSeqUpdate_eq_of_perm h p]

/-- Joint information-state conjugate update. -/
def stateUpdate (s : (ℝ × ℝ) × (ℝ × ℝ)) (obs : Bool × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (betaUpdate s.1 obs.1, gammaExpUpdate s.2 obs.2)

/-- Definitional equality for `stateUpdate`. -/
theorem stateUpdate_def (s : (ℝ × ℝ) × (ℝ × ℝ)) (obs : Bool × ℝ) :
    stateUpdate s obs = (betaUpdate s.1 obs.1, gammaExpUpdate s.2 obs.2) := rfl

/-- First coordinate (Beta state) of `stateUpdate`. -/
@[simp, grind =] theorem stateUpdate_fst (s : (ℝ × ℝ) × (ℝ × ℝ)) (obs : Bool × ℝ) :
    (stateUpdate s obs).1 = betaUpdate s.1 obs.1 := rfl

/-- Second coordinate (Gamma state) of `stateUpdate`. -/
@[simp, grind =] theorem stateUpdate_snd (s : (ℝ × ℝ) × (ℝ × ℝ)) (obs : Bool × ℝ) :
    (stateUpdate s obs).2 = gammaExpUpdate s.2 obs.2 := rfl

/-- Explicit-coordinate evaluation of `stateUpdate`. -/
@[simp, grind =] theorem stateUpdate_mk (a b n g : ℝ) (c : Bool) (t : ℝ) :
    stateUpdate ((a, b), (n, g)) (c, t) =
      ((a + if c then 1 else 0, b + if c then 0 else 1), (n + 1, g + t)) := rfl

/-- Sequential joint conjugate update along correctness--time observations. -/
def stateSeqUpdate (s : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (Bool × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  L.foldl stateUpdate s

/-- Definitional equality for `stateSeqUpdate`. -/
theorem stateSeqUpdate_def (s : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (Bool × ℝ)) :
    stateSeqUpdate s L = L.foldl stateUpdate s := rfl

/-- Empty observation list leaves the joint state unchanged. -/
@[simp, grind =] theorem stateSeqUpdate_nil (s : (ℝ × ℝ) × (ℝ × ℝ)) :
    stateSeqUpdate s [] = s := rfl

/-- Cons step for `stateSeqUpdate`. -/
@[simp, grind =] theorem stateSeqUpdate_cons (s : (ℝ × ℝ) × (ℝ × ℝ)) (obs : Bool × ℝ)
    (L : List (Bool × ℝ)) :
    stateSeqUpdate s (obs :: L) = stateSeqUpdate (stateUpdate s obs) L := rfl

/-- Batch append law for `stateSeqUpdate`. -/
@[simp] theorem stateSeqUpdate_append (s : (ℝ × ℝ) × (ℝ × ℝ)) (L₁ L₂ : List (Bool × ℝ)) :
    stateSeqUpdate s (L₁ ++ L₂) = stateSeqUpdate (stateSeqUpdate s L₁) L₂ := by
  simp only [stateSeqUpdate_def, List.foldl_append]

/-- Decomposition of `stateSeqUpdate` into Beta and Gamma sequential updates. -/
theorem stateSeqUpdate_eq_prod (s : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (Bool × ℝ)) :
    stateSeqUpdate s L =
      (betaSeqUpdate s.1 (L.map Prod.fst), gammaExpSeqUpdate s.2 (L.map Prod.snd)) := by
  induction L generalizing s with
  | nil => simp
  | cons obs tl ih => rw [stateSeqUpdate_cons, ih]; simp [stateUpdate_def]

/-- Closed-form batch formula for `stateSeqUpdate`. -/
theorem stateSeqUpdate_eq (s : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (Bool × ℝ)) :
    stateSeqUpdate s L =
      ((s.1.1 + ((L.map Prod.fst).count true : ℝ),
          s.1.2 + ((L.map Prod.fst).count false : ℝ)),
        (s.2.1 + (L.length : ℝ), s.2.2 + (L.map Prod.snd).sum)) := by
  rw [stateSeqUpdate_eq_prod, betaSeqUpdate_eq, gammaExpSeqUpdate_eq, List.length_map]

/-- Permutation invariance of `stateSeqUpdate`. -/
theorem stateSeqUpdate_eq_of_perm {L₁ L₂ : List (Bool × ℝ)} (h : L₁.Perm L₂)
    (s : (ℝ × ℝ) × (ℝ × ℝ)) : stateSeqUpdate s L₁ = stateSeqUpdate s L₂ := by
  rw [stateSeqUpdate_eq_prod, stateSeqUpdate_eq_prod,
    betaSeqUpdate_eq_of_perm (h.map Prod.fst), gammaExpSeqUpdate_eq_of_perm (h.map Prod.snd)]

/-- Single nonnegative joint update yields the product of the conjugate posterior kernels. -/
theorem priorMeasure_stateUpdate (a b n g : ℝ) (c : Bool) {t : ℝ} (ht : 0 ≤ t) :
    let s' := stateUpdate ((a, b), (n, g)) (c, t)
    priorMeasure s'.1.1 s'.1.2 s'.2.1 s'.2.2 =
      (betaBinomialPosteriorKernel 1 a b c.toNat).prod (gammaExpPosteriorKernel n g t) := by
  dsimp only
  rw [priorMeasure_def, stateUpdate_fst, stateUpdate_snd, betaMeasure_betaUpdate,
    gammaMeasure_gammaExpUpdate n g ht]

/-- Sequential joint posterior law equals
$\mathrm{Beta}(a + \#\mathrm{correct}, b + \#\mathrm{incorrect}) \otimes
\mathrm{Gamma}(n + |L|, g + \sum t_i)$. -/
theorem priorMeasure_stateSeqUpdate (a b n g : ℝ) (L : List (Bool × ℝ)) :
    let s' := stateSeqUpdate ((a, b), (n, g)) L
    priorMeasure s'.1.1 s'.1.2 s'.2.1 s'.2.2 =
      (betaMeasure (a + ((L.map Prod.fst).count true : ℝ))
          (b + ((L.map Prod.fst).count false : ℝ))).prod
        (gammaMeasure (n + (L.length : ℝ)) (g + (L.map Prod.snd).sum)) := by
  dsimp only; rw [priorMeasure_def, stateSeqUpdate_eq]

/-- Permutation invariance of the sequential joint posterior measure. -/
theorem priorMeasure_stateSeqUpdate_eq_of_perm {L₁ L₂ : List (Bool × ℝ)} (h : L₁.Perm L₂)
    (s : (ℝ × ℝ) × (ℝ × ℝ)) :
    let s₁ := stateSeqUpdate s L₁
    let s₂ := stateSeqUpdate s L₂
    priorMeasure s₁.1.1 s₁.1.2 s₁.2.1 s₁.2.2 =
      priorMeasure s₂.1.1 s₂.1.2 s₂.2.1 s₂.2.2 := by
  dsimp only; rw [stateSeqUpdate_eq_of_perm h s]

/-- Predictive response probabilities under $\mathrm{Beta}(a, b)$ and $1$-trial Beta--Binomial
singleton masses at $\{1\}$ and $\{0\}$. -/
theorem predictiveProb_betaMeasure_and_betaBinomial_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ, θ ∂betaMeasure a b = a / (a + b) ∧
      ∫ θ, 1 - θ ∂betaMeasure a b = b / (a + b) ∧
      TauCeti.Probability.betaBinomialMeasure 1 a b {1} = ENNReal.ofReal (a / (a + b)) ∧
      TauCeti.Probability.betaBinomialMeasure 1 a b {0} = ENNReal.ofReal (b / (a + b)) := by
  let _ := isProbabilityMeasureBeta ha hb
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hint : Integrable (fun θ : ℝ ↦ θ) (betaMeasure a b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  have h1m : ∫ θ, 1 - θ ∂betaMeasure a b = b / (a + b) := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_betaMeasure ha hb]
    field_simp [hab]; ring
  have hm1 : TauCeti.Probability.betaBinomialMeasure 1 a b {1} = ENNReal.ofReal (a / (a + b)) := by
    rw [TauCeti.Probability.betaBinomialMeasure_singleton ha hb 1 1]
    norm_num
    rw [ProbabilityTheory.beta_add_one_left ha.ne' hab,
      mul_div_cancel_right₀ _ (beta_pos ha hb).ne']
  have hm0 : TauCeti.Probability.betaBinomialMeasure 1 a b {0} = ENNReal.ofReal (b / (a + b)) := by
    rw [TauCeti.Probability.betaBinomialMeasure_singleton ha hb 1 0]
    norm_num
    rw [ProbabilityTheory.beta_comm a (b + 1), ProbabilityTheory.beta_comm a b,
      ProbabilityTheory.beta_add_one_left hb.ne' (by linarith), add_comm b a,
      mul_div_cancel_right₀ _ (beta_pos hb ha).ne']
  exact ⟨TauCeti.Probability.integral_id_betaMeasure ha hb, h1m, hm1, hm0⟩

/-- Conditional Bayes update for the accuracy parameter under $\mathrm{Beta}(a, b) \otimes
\kappa_{\mathrm{Bin}, 1}$ recovers `betaUpdate`. -/
theorem condDistrib_bernoulli_apply_eq_betaUpdate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ϑ : Ω → ℝ} {Y : Ω → ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = betaMeasure a b ⊗ₘ clampedBinomialKernel 1)
    (c : Bool) :
    condDistrib ϑ Y P c.toNat =
      betaMeasure (betaUpdate (a, b) c).1 (betaUpdate (a, b) c).2 := by
  rw [condDistrib_apply_eq_betaMeasure_of_le ha hb hϑ hY hjoint (by cases c <;> decide),
    betaMeasure_betaUpdate, betaBinomialPosteriorKernel_apply_of_le a b (by cases c <;> decide)]

/-- Predictive response-time density under a $\mathrm{Gamma}(n, g)$ prior and exponential
likelihood coincides with the Lomax law $\mathrm{GPD}(g / n, 1 / n)$. -/
theorem predictiveResponseTime_eq_lomax {n g t : ℝ} (hn : 0 < n) (hg : 0 < g) (ht : 0 < t) :
    (gammaMeasure n g).bind clampedExpKernel =
        TauCeti.Probability.generalizedParetoMeasure (g / n) (1 / n) ∧
      TauCeti.Probability.generalizedParetoPDFReal (g / n) (1 / n) t =
        (n / (g + t)) * (g / (g + t)) ^ n ∧
      TauCeti.Probability.generalizedParetoPDFReal (g / n) (1 / n) t =
        ∫ lam in Ioi 0, lam * Real.exp (-(lam * t)) * gammaPDFReal n g lam :=
  ⟨bind_gammaMeasure_clampedExpKernel hn hg,
    generalizedParetoPDFReal_div_inv_eq hn hg ht,
    generalizedParetoPDFReal_div_inv_eq_integral hn hg ht⟩

/-- Posterior predictive truncated speed factor $\mathbb{E}[(1 - T / d)^+]$ under
$\mathrm{GPD}(g / n, 1 / n)$. -/
noncomputable def expectResponseDecay (d n g : ℝ) : ℝ :=
  ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (g / n) (1 / n)

/-- Definitional equality for `expectResponseDecay`. -/
theorem expectResponseDecay_def (d n g : ℝ) :
    expectResponseDecay d n g =
      ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (g / n) (1 / n) := rfl

/-- Posterior predictive mastery score expectation
$\mathbb{E}[Z] = \frac{a}{a + b} \mathbb{E}[(1 - T / d)^+]$. -/
noncomputable def expectScorePost (d a b n g : ℝ) : ℝ :=
  (a / (a + b)) * expectResponseDecay d n g

/-- Definitional equality for `expectScorePost`. -/
theorem expectScorePost_def (d a b n g : ℝ) :
    expectScorePost d a b n g = (a / (a + b)) * expectResponseDecay d n g := rfl

/-- Set-integral representation of `expectResponseDecay` over $(0, \infty)$. -/
theorem expectResponseDecay_eq_integral_Ioi {d n g : ℝ} (hn : 0 < n) (hg : 0 < g) :
    expectResponseDecay d n g =
      ∫ t in Ioi 0, max (1 - t / d) 0 * ((n / (g + t)) * (g / (g + t)) ^ n) :=
  integral_max_one_sub_div_generalizedParetoMeasure_eq_integral_Ioi hn hg

/-- Closed form of `expectResponseDecay` for $n \ne 1$ ($d, n, g > 0$). -/
theorem expectResponseDecay_eq_of_ne_one {d n g : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hn1 : n ≠ 1) (hg : 0 < g) :
    expectResponseDecay d n g = 1 - (g / (d * (n - 1))) * (1 - (g / (g + d)) ^ (n - 1)) :=
  integral_max_one_sub_div_generalizedParetoMeasure hn hn1 hg hd

/-- Closed form of `expectResponseDecay` at $n = 1$ ($d, g > 0$). -/
theorem expectResponseDecay_one {d g : ℝ} (hd : 0 < d) (hg : 0 < g) :
    expectResponseDecay d 1 g = 1 - (g / d) * Real.log (1 + d / g) := by
  simpa [expectResponseDecay_def] using integral_max_one_sub_div_generalizedParetoMeasure_one hg hd

/-- Closed form of `expectScorePost` for $n \ne 1$ ($d, n, g > 0$). -/
theorem expectScorePost_eq_of_ne_one {d a b n g : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hn1 : n ≠ 1) (hg : 0 < g) :
    expectScorePost d a b n g =
      (a / (a + b)) * (1 - (g / (d * (n - 1))) * (1 - (g / (g + d)) ^ (n - 1))) := by
  rw [expectScorePost_def, expectResponseDecay_eq_of_ne_one hd hn hn1 hg]

/-- Closed form of `expectScorePost` at $n = 1$ ($d, g > 0$). -/
theorem expectScorePost_one {d a b g : ℝ} (hd : 0 < d) (hg : 0 < g) :
    expectScorePost d a b 1 g = (a / (a + b)) * (1 - (g / d) * Real.log (1 + d / g)) := by
  rw [expectScorePost_def, expectResponseDecay_one hd hg]

/-- Strict positivity of `expectResponseDecay` for $d, n, g > 0$. -/
theorem expectResponseDecay_pos {d n g : ℝ} (hd : 0 < d) (hn : 0 < n) (hg : 0 < g) :
    0 < expectResponseDecay d n g :=
  integral_max_one_sub_div_generalizedParetoMeasure_pos hn hg hd

/-- Strict upper bound `expectResponseDecay d n g < 1` for $d, n, g > 0$. -/
theorem expectResponseDecay_lt_one {d n g : ℝ} (hd : 0 < d) (hn : 0 < n) (hg : 0 < g) :
    expectResponseDecay d n g < 1 :=
  integral_max_one_sub_div_generalizedParetoMeasure_lt_one hn hg hd

/-- Strict positivity of `expectScorePost` for $d, a, b, n, g > 0$. -/
theorem expectScorePost_pos {d a b n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    0 < expectScorePost d a b n g :=
  mul_pos (div_pos ha (add_pos ha hb)) (expectResponseDecay_pos hd hn hg)

/-- Strict upper bound `expectScorePost d a b n g < a / (a + b)`. -/
theorem expectScorePost_lt_prob {d a b n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    expectScorePost d a b n g < a / (a + b) := by
  rw [expectScorePost_def]
  exact mul_lt_of_lt_one_right (div_pos ha (add_pos ha hb)) (expectResponseDecay_lt_one hd hn hg)

/-- Strict upper bound `expectScorePost d a b n g < 1` for $d, a, b, n, g > 0$. -/
theorem expectScorePost_lt_one {d a b n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    expectScorePost d a b n g < 1 :=
  (expectScorePost_lt_prob hd ha hb hn hg).trans ((div_lt_one (add_pos ha hb)).mpr (by linarith))

/-- `expectScorePost` is strictly increasing in $a \in (0, \infty)$. -/
theorem strictMonoOn_expectScorePost_a {d b n g : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    StrictMonoOn (fun a ↦ expectScorePost d a b n g) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hfrac : a₁ / (a₁ + b) < a₂ / (a₂ + b) := by
    rw [div_lt_div_iff₀ (add_pos ha₁.out hb) (add_pos ha₂.out hb)]; nlinarith
  exact mul_lt_mul_of_pos_right hfrac (expectResponseDecay_pos hd hn hg)

/-- `expectScorePost` is strictly decreasing in $b \in (0, \infty)$. -/
theorem strictAntiOn_expectScorePost_b {d a n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hn : 0 < n) (hg : 0 < g) :
    StrictAntiOn (fun b ↦ expectScorePost d a b n g) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left ha (add_pos ha hb₁.out) (by linarith))
    (expectResponseDecay_pos hd hn hg)

private lemma expectResponseDecay_eq_integral_expOne {d n g : ℝ} (hn : 0 < n) (hg : 0 < g) :
    expectResponseDecay d n g =
      ∫ e, max (1 - g * (Real.exp (e / n) - 1) / d) 0 ∂expMeasure 1 := by
  rw [expectResponseDecay_def,
    TauCeti.Probability.generalizedParetoMeasure_of_pos (div_pos hg hn) (1 / n),
    integral_map (TauCeti.Probability.measurable_generalizedParetoMap _ _).aemeasurable
      (by fun_prop : Continuous fun t : ℝ ↦ max (1 - t / d) 0).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e _
  rw [TauCeti.Probability.generalizedParetoMap_of_shape_ne_zero (one_div_pos.mpr hn).ne']
  congr 3; field_simp [hn.ne']

/-- `expectResponseDecay` is strictly decreasing in $g \in (0, \infty)$. -/
theorem strictAntiOn_expectResponseDecay_g {d n : ℝ} (hd : 0 < d) (hn : 0 < n) :
    StrictAntiOn (fun g ↦ expectResponseDecay d n g) (Ioi 0) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  dsimp only
  rw [expectResponseDecay_eq_integral_expOne hn hg₁.out,
    expectResponseDecay_eq_integral_expOne hn hg₂.out]
  let f : ℝ → ℝ → ℝ := fun g e ↦ max (1 - g * (Real.exp (e / n) - 1) / d) 0
  have hint : ∀ (g : ℝ) (hg : 0 < g), Integrable (f g) (expMeasure 1) := fun g hg ↦ by
    let _ := isProbabilityMeasure_expMeasure one_pos
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    have hexp : 0 ≤ Real.exp (e / n) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_pos he hn).le)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self 1 (div_nonneg (mul_nonneg hg.le hexp) hd.le)) zero_le_one
  have hle : f g₂ ≤ᵐ[expMeasure 1] f g₁ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    have hexp : 0 ≤ Real.exp (e / n) - 1 := sub_nonneg.mpr (Real.one_le_exp (div_pos he hn).le)
    exact max_le_max_right 0 (sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hexp) hd.le) 1)
  have hdiff_pos : 0 < ∫ e, (f g₁ e - f g₂ e) ∂expMeasure 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
      ((hint g₁ hg₁.out).sub (hint g₂ hg₂.out))]
    let u : ℝ := n * Real.log (1 + d / g₁)
    have hu : 0 < u := mul_pos hn (Real.log_pos (by linarith [div_pos hd hg₁.out]))
    have hsub : Ioo 0 u ⊆ Function.support (fun e ↦ f g₁ e - f g₂ e) := fun e he ↦ by
      have hexp_pos : 0 < Real.exp (e / n) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he.1 hn))
      have hexp_lt : Real.exp (e / n) < 1 + d / g₁ :=
        (Real.lt_log_iff_exp_lt (by linarith [div_pos hd hg₁.out])).mp ((div_lt_iff₀' hn).mpr he.2)
      have hprod : g₁ * (Real.exp (e / n) - 1) < d := by
        calc
          g₁ * (Real.exp (e / n) - 1) < g₁ * (d / g₁) :=
            mul_lt_mul_of_pos_left (by linarith) hg₁.out
          _ = d := mul_div_cancel₀ d hg₁.out.ne'
      have hf₁_pos : 0 < f g₁ e := lt_max_of_lt_left (sub_pos.mpr ((div_lt_one hd).mpr hprod))
      dsimp only [f] at hf₁_pos ⊢
      exact ne_of_gt (sub_pos.mpr (max_lt
        ((sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hexp_pos) hd)
          1).trans_le (le_max_left _ _)) hf₁_pos))
    let _ := isProbabilityMeasure_expMeasure one_pos
    have hm : u / 2 ∈ (expMeasure 1).support := by
      rw [TauCeti.Probability.support_expMeasure one_pos]; exact (half_pos hu).le
    exact ((Measure.mem_support_iff_forall (u / 2)).mp hm (Ioo 0 u)
      (isOpen_Ioo.mem_nhds ⟨half_pos hu, half_lt_self hu⟩)).trans_le (measure_mono hsub)
  rw [integral_sub (hint g₁ hg₁.out) (hint g₂ hg₂.out)] at hdiff_pos
  linarith

/-- `expectScorePost` is strictly decreasing in $g \in (0, \infty)$. -/
theorem strictAntiOn_expectScorePost_g {d a b n : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    StrictAntiOn (fun g ↦ expectScorePost d a b n g) (Ioi 0) :=
  fun _ hg₁ _ hg₂ hlt ↦ mul_lt_mul_of_pos_left
    (strictAntiOn_expectResponseDecay_g hd hn hg₁ hg₂ hlt) (div_pos ha (add_pos ha hb))

/-- `expectScorePost` is nonincreasing in $g \in (0, \infty)$. -/
theorem antitoneOn_expectScorePost_g {d a b n : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    AntitoneOn (fun g ↦ expectScorePost d a b n g) (Ioi 0) :=
  (strictAntiOn_expectScorePost_g hd ha hb hn).antitoneOn

/-- Bayesian predictive identity: `expectScorePost d a b n g` equals the prior expectation
$\int \mathbb{E}_{\theta, \lambda}[Z] \, d(\mathrm{Beta}(a, b) \otimes \mathrm{Gamma}(n, g))$. -/
theorem expectScorePost_eq_integral_priorMeasure {d a b n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    expectScorePost d a b n g = ∫ z, expectScoreParam d z.1 z.2 ∂priorMeasure a b n g := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_gammaMeasure hn hg
  have hae : ∀ᵐ lam ∂gammaMeasure n g,
      decayFactor (lam * d) = ∫ t, max (1 - t / d) 0 ∂clampedExpKernel lam := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure n g] with lam hlam
    rw [clampedExpKernel_apply_of_pos hlam, integral_max_one_sub_div_expMeasure hd hlam]
  simp_rw [expectScoreParam_eq_mul_decayFactor]
  rw [priorMeasure_def, integral_prod_mul (fun θ : ℝ ↦ θ) (fun lam : ℝ ↦ decayFactor (lam * d)),
    TauCeti.Probability.integral_id_betaMeasure ha hb, integral_congr_ae hae,
    integral_gammaMeasure_integral_clampedExpKernel_max_one_sub_div hn hg hd]
  rfl

/-- Integral form of the one-step expected immediate reward matching the Bellman equation. -/
theorem expectScorePost_eq_integral_Ioi {d a b n g : ℝ} (hn : 0 < n) (hg : 0 < g) :
    expectScorePost d a b n g =
      ∫ t in Ioi 0, (a / (a + b)) * max (1 - t / d) 0 * ((n / (g + t)) * (g / (g + t)) ^ n) := by
  rw [expectScorePost_def, expectResponseDecay_eq_integral_Ioi hn hg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Doubly stochastic representation of `expectScorePost`. -/
theorem expectScorePost_eq_doublyStochastic_integral {d a b n g : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hg : 0 < g) :
    ∫ z, (∫ w, scoreZ d w.1 w.2
        ∂(bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one z.1)).prod
          (clampedExpKernel z.2)) ∂priorMeasure a b n g =
      expectScorePost d a b n g := by
  rw [expectScorePost_eq_integral_priorMeasure hd ha hb hn hg]
  refine integral_congr_ae ?_
  have hae1 : ∀ᵐ z ∂priorMeasure a b n g, z.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_mem_Ioo_betaMeasure a b)
  have hae2 : ∀ᵐ z ∂priorMeasure a b n g, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure n g)
  filter_upwards [hae1, hae2] with z hz1 hz2
  rw [Set.projIcc_of_mem zero_le_one ⟨hz1.1.le, hz1.2.le⟩, clampedExpKernel_apply_of_pos hz2]
  exact integral_scoreZ_studentResponseLaw ⟨z.1, hz1.1.le, hz1.2.le⟩ hd hz2

end ConjugateUpdatesAndPredictive

/-! ### Numerical evaluations and strong-law posterior consistency -/

section NumericalAndConsistency

/-- Exact evaluation of the baseline prior $(0.95, 0.05, 3, 30)$ with $d = 20$. -/
theorem expectScorePost_prior_095 :
    expectScorePost 20 (95 / 100) (5 / 100) 3 30 = 494 / 1000 := by
  rw [expectScorePost_eq_of_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Bounds for the optimistic prior $(0.75, 0.25, 1, 1)$ with $d = 20$. -/
theorem expectScorePost_optimistic_prior_bounds :
    635 / 1000 < expectScorePost 20 (75 / 100) (25 / 100) 1 1 ∧
      expectScorePost 20 (75 / 100) (25 / 100) 1 1 < 637 / 1000 := by
  rw [expectScorePost_one (by norm_num) (by norm_num)]
  have hlog21 : Real.log (1 + 20 / 1) = 2 * Real.log 2 + Real.log 5 + Real.log (21 / 20) := by
    rw [show (1 + 20 / 1 : ℝ) = 2 ^ 2 * 5 * (21 / 20) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hfrac_hi : Real.log (21 / 20) ≤ 1 / 20 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)]
  have hfrac_lo : 1 / 21 ≤ Real.log (21 / 20) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 21 by norm_num)
    rw [show (20 / 21 : ℝ) = (21 / 20)⁻¹ by norm_num, Real.log_inv] at h; linarith
  rw [hlog21]
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Bounds for the conservative uninformative prior $(1, 1, 1, 10)$ with $d = 20$. -/
theorem expectScorePost_conservative_prior_bounds :
    225 / 1000 < expectScorePost 20 1 1 1 10 ∧
      expectScorePost 20 1 1 1 10 < 226 / 1000 := by
  rw [expectScorePost_one (by norm_num) (by norm_num), show (1 + 20 / 10 : ℝ) = 3 by norm_num]
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- Tight rational bounds for student state $s_1 = (8, 2, 10, 12)$ with $d = 20$. -/
theorem expectScorePost_s1_bounds :
    746 / 1000 < expectScorePost 20 8 2 10 12 ∧
      expectScorePost 20 8 2 10 12 < 747 / 1000 := by
  rw [expectScorePost_eq_of_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Tight rational bounds for student state $s_2 = (6, 4, 10, 12)$ with $d = 20$. -/
theorem expectScorePost_s2_bounds :
    560 / 1000 < expectScorePost 20 6 4 10 12 ∧
      expectScorePost 20 6 4 10 12 < 561 / 1000 := by
  rw [expectScorePost_eq_of_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Tight rational bounds for uncertain student state $(0.55, 0.45, 2, 0.5)$ with $d = 20$. -/
theorem expectScorePost_uncertainty_bounds :
    536 / 1000 < expectScorePost 20 (55 / 100) (45 / 100) 2 (5 / 10) ∧
      expectScorePost 20 (55 / 100) (45 / 100) 2 (5 / 10) < 537 / 1000 := by
  rw [expectScorePost_eq_of_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Parametric evaluation bounds for $\theta = 0.5$, $\lambda = 0.048$, and $d = 20$. -/
theorem expectScoreParam_05_0048_bounds :
    17 / 100 < expectScoreParam 20 (5 / 10) (48 / 1000) ∧
      expectScoreParam 20 (5 / 10) (48 / 1000) < 18 / 100 := by
  rw [expectScoreParam_def, show -(48 / 1000 : ℝ) * 20 = -(24 / 25) by norm_num,
    show (48 / 1000 : ℝ) * 20 = 24 / 25 by norm_num]
  have hbd := Real.exp_bound (show |(-(24 / 25 : ℝ))| ≤ 1 by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hbd
  constructor <;> linarith

/-- Parametric evaluation bounds for $\theta = 0.6$, $\lambda = 0.067$, and $d = 20$. -/
theorem expectScoreParam_06_0067_bounds :
    26 / 100 < expectScoreParam 20 (6 / 10) (67 / 1000) ∧
      expectScoreParam 20 (6 / 10) (67 / 1000) < 27 / 100 := by
  rw [expectScoreParam_def, show -(67 / 1000 : ℝ) * 20 = -1 + (-34 / 100) by norm_num,
    show (67 / 1000 : ℝ) * 20 = 67 / 50 by norm_num, Real.exp_add]
  have hbd := Real.exp_bound (show |(-34 / 100 : ℝ)| ≤ 1 by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hbd
  have hexp_lo : (0.36787944116 : ℝ) * (1 - 34 / 100 + (-34 / 100) ^ 2 / 2 +
      (-34 / 100) ^ 3 / 6 - 34 ^ 4 / 100 ^ 4 * (5 / 96)) ≤ Real.exp (-1) * Real.exp (-34 / 100) :=
    mul_le_mul Real.exp_neg_one_gt_d9.le (by linarith) (by norm_num) (Real.exp_pos _).le
  have hexp_hi : Real.exp (-1) * Real.exp (-34 / 100) ≤
      (0.3678794412 : ℝ) * (1 - 34 / 100 + (-34 / 100) ^ 2 / 2 +
        (-34 / 100) ^ 3 / 6 + 34 ^ 4 / 100 ^ 4 * (5 / 96)) :=
    mul_le_mul Real.exp_neg_one_lt_d9.le (by linarith) (Real.exp_pos _).le (by norm_num)
  constructor <;> linarith

private lemma ae_nat_bernoulli_mem (θ : unitInterval) :
    ∀ᵐ p ∂bernoulliMeasure (1 : ℕ) 0 θ, p = 0 ∨ p = 1 := by
  have huniv : bernoulliMeasure (1 : ℕ) 0 θ ({0, 1} : Set ℕ) = 1 :=
    bernoulliMeasure_apply_of_mem_of_mem θ ((measurableSet_singleton (1 : ℕ)).insert 0)
      (Or.inr rfl) (Or.inl rfl)
  rw [ae_iff]
  have hcompl : {p : ℕ | ¬ (p = 0 ∨ p = 1)} = ({0, 1} : Set ℕ)ᶜ := by ext p; simp
  rw [hcompl, measure_compl ((measurableSet_singleton (1 : ℕ)).insert 0) (measure_ne_top _ _),
    huniv, measure_univ, tsub_self]

private lemma ae_slln_and_coords (θ : unitInterval) {lam : ℝ} (hlam : 0 < lam) :
    let Pinf := Measure.infinitePi fun _ : ℕ ↦ studentNatResponseLaw θ lam
    ∀ᵐ ω ∂Pinf,
      (∀ i : ℕ, (ω i).1 = 0 ∨ (ω i).1 = 1) ∧ (∀ i : ℕ, 0 < (ω i).2) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ((ω i).1 : ℝ)) atTop (𝓝 (θ : ℝ)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (ω i).2) atTop (𝓝 lam⁻¹) := by
  intro Pinf
  let _ := isProbabilityMeasure_studentNatResponseLaw θ hlam
  let _ := isProbabilityMeasure_expMeasure hlam
  have h1 : ∀ᵐ ω ∂Pinf, ∀ i : ℕ, (ω i).1 = 0 ∨ (ω i).1 = 1 := by
    rw [ae_all_iff]
    exact fun i ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ studentNatResponseLaw θ lam) i).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_nat_bernoulli_mem θ))
  have h2 : ∀ᵐ ω ∂Pinf, ∀ i : ℕ, 0 < (ω i).2 := by
    rw [ae_all_iff]
    exact fun i ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ studentNatResponseLaw θ lam) i).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure lam))
  have hint1 : Integrable (fun z : ℕ × ℝ ↦ (z.1 : ℝ)) (studentNatResponseLaw θ lam) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nat_bernoulli_mem θ)] with z hz
    rcases hz with h | h <;> simp [h]
  have hint_exp : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
  have hint2 : Integrable (fun z : ℕ × ℝ ↦ z.2) (studentNatResponseLaw θ lam) :=
    hint_exp.comp_snd (μ := bernoulliMeasure (1 : ℕ) 0 θ)
  have hs1 := TauCeti.Probability.strong_law_ae_infinitePi (studentNatResponseLaw θ lam) hint1
  have hs2 := TauCeti.Probability.strong_law_ae_infinitePi (studentNatResponseLaw θ lam) hint2
  have hi1 : ∫ z : ℕ × ℝ, (z.1 : ℝ) ∂studentNatResponseLaw θ lam = (θ : ℝ) := by
    rw [studentNatResponseLaw_def, integral_fun_fst (f := Nat.cast), probReal_univ, one_smul,
      integral_bernoulliMeasure]; simp
  have hi2 : ∫ z : ℕ × ℝ, z.2 ∂studentNatResponseLaw θ lam = lam⁻¹ := by
    rw [studentNatResponseLaw_def, integral_fun_snd (f := fun x : ℝ ↦ x), probReal_univ, one_smul,
      TauCeti.Probability.integral_id_expMeasure hlam]
  rw [hi1] at hs1; rw [hi2] at hs2
  filter_upwards [h1, h2, hs1, hs2] with ω hw1 hw2 havg1 havg2
  exact ⟨hw1, hw2, by simpa [smul_eq_mul] using havg1, by simpa [smul_eq_mul] using havg2⟩

private lemma tendsto_add_div_add_natCast {c d L : ℝ} {S : ℕ → ℝ}
    (hS : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * S k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (c + S k) / (d + k)) atTop (𝓝 L) := by
  have hnum := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := c)).add hS
  have hden := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := d)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  have hq := hnum.div hden (by norm_num)
  rw [zero_add, zero_add, div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  dsimp only [Pi.div_apply]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  field_simp [hk0]

/-- Strong-law consistency of the Beta posterior mean along i.i.d. student responses. -/
theorem tendsto_posterior_betaMean_ae (θ : unitInterval) {lam a b : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦ (a + ∑ i ∈ Finset.range k, ((ω i).1 : ℝ)) / (a + b + k))
        atTop (𝓝 (θ : ℝ)) := by
  filter_upwards [ae_slln_and_coords θ hlam] with ω hω
  exact tendsto_add_div_add_natCast hω.2.2.1

/-- Deterministic $O(1 / k)$ convergence to $0$ for the Beta posterior variance along any bounded
accuracy path $p_i \in [0, 1]$. -/
theorem tendsto_posterior_betaVariance_of_mem_Icc {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    (∀ k : ℕ, variance id (betaMeasure (a + ∑ i ∈ Finset.range k, p i)
        (b + ∑ i ∈ Finset.range k, (1 - p i))) ≤ 1 / (4 * (a + b + k + 1))) ∧
      Tendsto (fun k : ℕ ↦ variance id (betaMeasure (a + ∑ i ∈ Finset.range k, p i)
        (b + ∑ i ∈ Finset.range k, (1 - p i)))) atTop (𝓝 0) := by
  have hbd : ∀ k : ℕ, variance id (betaMeasure (a + ∑ i ∈ Finset.range k, p i)
      (b + ∑ i ∈ Finset.range k, (1 - p i))) ≤ 1 / (4 * (a + b + k + 1)) := fun k ↦ by
    let ak : ℝ := a + ∑ i ∈ Finset.range k, p i
    let bk : ℝ := b + ∑ i ∈ Finset.range k, (1 - p i)
    have hak : 0 < ak := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ ↦ (hp i).1)
    have hbk : 0 < bk :=
      add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hp i).2)
    have hsum : ak + bk = a + b + k := by
      dsimp [ak, bk]; rw [add_add_add_comm, ← Finset.sum_add_distrib]; simp
    rw [TauCeti.Probability.variance_id_betaMeasure hak hbk, hsum]
    have ham : 4 * (ak * bk) ≤ (a + b + k) ^ 2 := by rw [← hsum]; nlinarith [sq_nonneg (ak - bk)]
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by positivity)]
    nlinarith [show 0 < a + b + k + 1 by linarith]
  have hden_add : Tendsto (fun k : ℕ ↦ a + b + (k : ℝ) + 1) atTop atTop :=
    ((tendsto_const_nhds (x := a + b + 1)).add_atTop tendsto_natCast_atTop_atTop).congr
      fun k ↦ by ring
  have hden : Tendsto (fun k : ℕ ↦ 4 * (a + b + k + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hden_add
  exact ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hden) (fun k ↦ variance_nonneg _ _) hbd⟩

/-- Almost-sure convergence of the Beta posterior variance to $0$ along i.i.d. responses. -/
theorem tendsto_posterior_betaVariance_ae (θ : unitInterval) {lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦ variance id (betaMeasure (a + ∑ i ∈ Finset.range k, ((ω i).1 : ℝ))
        (b + ∑ i ∈ Finset.range k, (1 - ((ω i).1 : ℝ))))) atTop (𝓝 0) := by
  filter_upwards [ae_slln_and_coords θ hlam] with ω hω
  exact (tendsto_posterior_betaVariance_of_mem_Icc ha hb fun i ↦ by
    rcases hω.1 i with h | h <;> simp [h]).2

/-- Strong-law consistency of the Gamma posterior inverse mean $(\gamma + \sum T_i) / (n + k) \to
\lambda^{-1}$. -/
theorem tendsto_posterior_gammaInvMean_ae (θ : unitInterval) {lam n g : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦ (g + ∑ i ∈ Finset.range k, (ω i).2) / (n + k))
        atTop (𝓝 lam⁻¹) := by
  filter_upwards [ae_slln_and_coords θ hlam] with ω hω
  exact tendsto_add_div_add_natCast hω.2.2.2

/-- Strong-law consistency of the Gamma posterior mean
$(n + k) / (\gamma + \sum T_i) \to \lambda$. -/
theorem tendsto_posterior_gammaMean_ae (θ : unitInterval) {lam n g : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦ (n + k) / (g + ∑ i ∈ Finset.range k, (ω i).2)) atTop (𝓝 lam) := by
  filter_upwards [tendsto_posterior_gammaInvMean_ae θ (n := n) (g := g) hlam] with ω hω
  have hinv := hω.inv₀ (inv_ne_zero hlam.ne')
  rw [inv_inv] at hinv
  exact hinv.congr fun k ↦ inv_div _ _

/-- Almost-sure convergence of the Gamma posterior variance to $0$. -/
theorem tendsto_posterior_gammaVariance_ae (θ : unitInterval) {lam n g : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (hg : 0 < g) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦ (n + k) / (g + ∑ i ∈ Finset.range k, (ω i).2) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ variance id (gammaMeasure (n + k) (g + ∑ i ∈ Finset.range k, (ω i).2)))
        atTop (𝓝 0) := by
  filter_upwards [ae_slln_and_coords θ hlam,
    tendsto_posterior_gammaMean_ae θ (n := n) (g := g) hlam] with ω hω hmean
  have hvar : Tendsto (fun k : ℕ ↦
      ((n + k) / (g + ∑ i ∈ Finset.range k, (ω i).2)) ^ 2 / (n + k)) atTop (𝓝 0) := by
    simpa using (hmean.pow 2).div_atTop
      ((tendsto_const_nhds (x := n)).add_atTop tendsto_natCast_atTop_atTop)
  have hvar_eq : Tendsto (fun k : ℕ ↦ (n + k) / (g + ∑ i ∈ Finset.range k, (ω i).2) ^ 2)
      atTop (𝓝 0) :=
    hvar.congr fun k ↦ by
      have hnk0 : (n + k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg k)).ne'
      field_simp [hnk0]
  refine ⟨hvar_eq, hvar_eq.congr fun k ↦ ?_⟩
  rw [TauCeti.Probability.variance_id_gammaMeasure
    (add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg k))
    (add_pos_of_pos_of_nonneg hg (Finset.sum_nonneg fun i _ ↦ (hω.2.1 i).le))]

private lemma tendsto_expectResponseDecay_of_slln {d lam n g : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hn : 0 < n) (hg : 0 < g)
    {T : ℕ → ℝ} (hT_nonneg : ∀ k, 0 ≤ T k)
    (hT_lim : Tendsto (fun k : ℕ ↦ (g + T k) / (n + k)) atTop (𝓝 lam⁻¹)) :
    Tendsto (fun k : ℕ ↦ expectResponseDecay d (n + k) (g + T k)) atTop
      (𝓝 (decayFactor (lam * d))) := by
  let nk : ℕ → ℝ := fun k ↦ n + k
  let gk : ℕ → ℝ := fun k ↦ g + T k
  let rk : ℕ → ℝ := fun k ↦ nk k / gk k
  have hnk_pos : ∀ k, 0 < nk k := fun k ↦ add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg k)
  have hgk_pos : ∀ k, 0 < gk k := fun k ↦ add_pos_of_pos_of_nonneg hg (hT_nonneg k)
  have hrk_lim : Tendsto rk atTop (𝓝 lam) := by
    have hinv := hT_lim.inv₀ (inv_ne_zero hlam.ne')
    rw [inv_inv] at hinv; exact hinv.congr fun k ↦ inv_div (gk k) (nk k)
  have hgk_top : Tendsto gk atTop atTop :=
    ((tendsto_const_nhds (x := n)).add_atTop tendsto_natCast_atTop_atTop).atTop_mul_pos
      (inv_pos.mpr hlam) hT_lim |>.congr fun k ↦ mul_div_cancel₀ (gk k) (hnk_pos k).ne'
  obtain ⟨N, hN⟩ :=
    (hrk_lim.eventually (gt_mem_nhds (show lam < lam + 1 by linarith))).exists_forall_of_atTop
  let M : ℝ := max (lam + 1) ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one rk)
  have hM : ∀ k, rk k ≤ M := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' rk (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  let μ := volume.restrict (Ioc (0 : ℝ) d)
  let F : ℕ → ℝ → ℝ := fun k t ↦ (1 - t / d) * ((nk k / (gk k + t)) * (gk k / (gk k + t)) ^ nk k)
  let f : ℝ → ℝ := fun t ↦ (1 - t / d) * (lam * Real.exp (-(lam * t)))
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦ by
    have hm : Measurable (F k) :=
      (measurable_const.sub (measurable_id.div_const d)).mul
        ((measurable_const.div (measurable_const.add measurable_id)).mul
          ((measurable_const.div (measurable_const.add measurable_id)).pow_const (nk k)))
    exact hm.aestronglyMeasurable
  have hbd : ∀ k, ∀ᵐ t ∂μ, ‖F k t‖ ≤ M := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hgkt : 0 < gk k + t := add_pos (hgk_pos k) ht.1
    have h1 : 0 ≤ 1 - t / d := sub_nonneg.mpr ((div_le_one hd).mpr ht.2)
    have h2 : nk k / (gk k + t) ≤ rk k :=
      div_le_div_of_nonneg_left (hnk_pos k).le (hgk_pos k) (le_add_of_nonneg_right ht.1.le)
    have hfrac_nn : 0 ≤ nk k / (gk k + t) := div_nonneg (hnk_pos k).le hgkt.le
    have hrpow_nn : 0 ≤ (gk k / (gk k + t)) ^ nk k :=
      Real.rpow_nonneg (div_nonneg (hgk_pos k).le hgkt.le) _
    have h3 : (gk k / (gk k + t)) ^ nk k ≤ 1 :=
      Real.rpow_le_one (div_nonneg (hgk_pos k).le hgkt.le)
        ((div_le_one hgkt).mpr (le_add_of_nonneg_right ht.1.le)) (hnk_pos k).le
    have hnn : 0 ≤ F k t := mul_nonneg h1 (mul_nonneg hfrac_nn hrpow_nn)
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul (sub_le_self 1 (div_nonneg ht.1.le hd.le))
      (mul_le_mul h2 h3 hrpow_nn (div_nonneg (hnk_pos k).le (hgk_pos k).le))
      (mul_nonneg hfrac_nn hrpow_nn) zero_le_one).trans
      (by linarith [hM k])
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ F k t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have htgk : Tendsto (fun k ↦ t / gk k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hgk_top
    have hfac1 : Tendsto (fun k ↦ nk k / (gk k + t)) atTop (𝓝 lam) := by
      have hq := hrk_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).add htgk) (by norm_num)
      rw [add_zero, div_one] at hq
      exact hq.congr fun k ↦ by
        dsimp only [Pi.div_apply, rk]; have hgk0 := (hgk_pos k).ne'; field_simp [hgk0]
    have hfac2 : Tendsto (fun k ↦ (gk k / (gk k + t)) ^ nk k) atTop
        (𝓝 (Real.exp (-(lam * t)))) := by
      have hlog_lim : Tendsto (fun k ↦ nk k * Real.log (gk k / (gk k + t))) atTop
          (𝓝 (-(lam * t))) := by
        have hlo := (hrk_lim.mul_const t).neg
        have hhi : Tendsto (fun k ↦ -(rk k * t / (1 + t / gk k))) atTop (𝓝 (-(lam * t))) := by
          simpa using
            ((hrk_lim.mul_const t).div ((tendsto_const_nhds (x := (1 : ℝ))).add htgk)
              (by norm_num)).neg
        have hlog_eq : ∀ k, Real.log (gk k / (gk k + t)) = -Real.log (1 + t / gk k) := fun k ↦ by
          rw [← Real.log_inv]; congr 1
          have hgk0 := (hgk_pos k).ne'; have hgkt0 := (add_pos (hgk_pos k) ht0).ne'
          field_simp [hgk0, hgkt0]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k ↦ ?_) (fun k ↦ ?_)
        · have hpos : 0 < 1 + t / gk k := add_pos one_pos (div_pos ht0 (hgk_pos k))
          have hlog_le : Real.log (1 + t / gk k) ≤ t / gk k := by
            linarith [Real.log_le_sub_one_of_pos hpos]
          rw [hlog_eq k, mul_neg, neg_le_neg_iff]
          exact (mul_le_mul_of_nonneg_left hlog_le (hnk_pos k).le).trans_eq (by dsimp [rk]; ring)
        · have hpos : 0 < 1 + t / gk k := add_pos one_pos (div_pos ht0 (hgk_pos k))
          have hlog_ge : (t / gk k) / (1 + t / gk k) ≤ Real.log (1 + t / gk k) := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
            rw [Real.log_inv] at h
            have heq : 1 - (1 + t / gk k)⁻¹ = (t / gk k) / (1 + t / gk k) := by
              field_simp [hpos.ne']; ring
            linarith
          rw [hlog_eq k, mul_neg, neg_le_neg_iff]
          exact (by dsimp [rk]; ring : rk k * t / (1 + t / gk k) =
            nk k * ((t / gk k) / (1 + t / gk k))).symm ▸
            mul_le_mul_of_nonneg_left hlog_ge (hnk_pos k).le
      exact hlog_lim.rexp.congr fun k ↦ by
        rw [Real.rpow_def_of_pos (div_pos (hgk_pos k) (add_pos (hgk_pos k) ht0)), mul_comm]
    exact tendsto_const_nhds.mul (hfac1.mul hfac2)
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hF_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbd hlim
  have hgoal_eq : ∫ t, f t ∂μ = decayFactor (lam * d) := by
    rw [← integral_max_one_sub_div_expMeasure hd hlam,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
    simp_rw [smul_eq_mul, mul_comm (lam * Real.exp _)]
    exact (setIntegral_Ioi_max_one_sub_div_eq_Ioc hd _).symm
  rw [hgoal_eq] at hdct
  exact hdct.congr fun k ↦ by
    rw [expectResponseDecay_eq_integral_Ioi (hnk_pos k) (hgk_pos k)]
    exact (setIntegral_Ioi_max_one_sub_div_eq_Ioc hd _).symm

/-- Strong-law posterior consistency for the mastery score expectation: along i.i.d. student
responses from $(\theta, \lambda)$ with $\lambda > 0$ and positive prior $(a, b, n, g)$,
the posterior predictive score expectation converges almost surely to `expectScoreParam d θ lam`. -/
theorem tendsto_expectScorePost_ae (θ : unitInterval) {d lam a b n g : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hn : 0 < n) (hg : 0 < g) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ studentNatResponseLaw θ lam),
      Tendsto (fun k : ℕ ↦
        expectScorePost d
          (a + ∑ i ∈ Finset.range k, ((ω i).1 : ℝ))
          (b + ∑ i ∈ Finset.range k, (1 - ((ω i).1 : ℝ)))
          (n + k)
          (g + ∑ i ∈ Finset.range k, (ω i).2))
        atTop (𝓝 (expectScoreParam d θ lam)) := by
  filter_upwards [ae_slln_and_coords θ hlam,
    tendsto_posterior_betaMean_ae θ (a := a) (b := b) hlam,
    tendsto_posterior_gammaInvMean_ae θ (n := n) (g := g) hlam] with ω hω hbeta hgamma
  have hprob : Tendsto (fun k : ℕ ↦
      (a + ∑ i ∈ Finset.range k, ((ω i).1 : ℝ)) /
        ((a + ∑ i ∈ Finset.range k, ((ω i).1 : ℝ)) +
          (b + ∑ i ∈ Finset.range k, (1 - ((ω i).1 : ℝ))))) atTop (𝓝 (θ : ℝ)) := by
    refine hbeta.congr fun k ↦ ?_
    congr 1
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    simp
  have hdec := tendsto_expectResponseDecay_of_slln hd hlam hn hg
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ (hω.2.1 i).le) hgamma
  simpa only [expectScorePost_def, expectScoreParam_eq_mul_decayFactor] using hprob.mul hdec

end NumericalAndConsistency

end Papers.arxiv_2103_03766
