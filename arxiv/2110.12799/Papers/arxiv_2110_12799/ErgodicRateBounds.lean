module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ParallelGaussianWaterfilling
public import PaperLib.Probability.ExtremeValue.ExponentialMaxima
public import Papers.arxiv_2110_12799.PowerAndReflectionOpt
public import Papers.arxiv_2110_12799.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Uniform Random RIS Phases, Ergodic Achievable Rate, and Parseval–Jensen Bounds

This module formalizes the uniform random RIS phase-shift configuration on $(0, 2\pi]$, exact
finite-$M$ first and second moments of the composite channel taps and total channel energy, the
ergodic achievable spectral efficiency under candidate-slot water-filling and under equal-power
allocation, and the Parseval–Jensen upper-bound chain of Section IV-B (``, Eq. (9)
``) of `arXiv:2110.12799v1`.

## Main declarations

* **Uniform random RIS phases and finite-$M$ moments**:
  `phaseExp`, `phaseExp_def`, `phaseExp_apply`, `continuous_phaseExp`, `measurable_phaseExp`,
  `norm_phaseExp`, `phaseExp_mul_star`, `star_phaseExp_mul`, `isUnitModulus_phaseExp`,
  `integral_phaseExp_uniform`, `integral_star_phaseExp_uniform`, `integral_phaseExp_sq_uniform`,
  `integral_compositeChannel_randomPhase`, `integral_norm_sq_compositeChannel_randomPhase`,
  `integral_sum_norm_sq_compositeChannel_randomPhase`.
* **Ergodic achievable rate, equal-power multi-tap bounds, and Parseval–Jensen chain**:
  `ergodicAchievableRate`, `ergodicAchievableRate_def`, `ergodicAchievableRate_apply`,
  `ergodicAchievableRate_eq_integral_finFamilyMax`, `ergodicEqualPowerRate`,
  `ergodicEqualPowerRate_def`, `ergodicEqualPowerRate_apply`, `equalPowerApproxMaxRate`,
  `jensenUpperBoundRate`, `achievableRate_equalPower_le_log_norm_sq`,
  `achievableRate_slotWaterfill_eq_log_norm_sq_of_pureLos`,
  `subcarrierGain_const_of_singleTap`, `tendsto_slotWaterfillRate_sub_equalPower_atTop`,
  `ergodicEqualPowerRate_le_ergodicAchievableRate`,
  `ergodicEqualPowerRate_le_equalPowerApproxMaxRate`,
  `ergodicEqualPowerRate_le_jensenUpperBoundRate`,
  `equalPowerApproxMaxRate_le_jensenUpperBoundRate`,
  `ergodicAchievableRate_le_jensenUpperBoundRate_of_pureLos`,
  `integrable_finFamilyMax_norm_sq_compositeChannel_randomPhase`.

## Source correspondence

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`, Section IV-B
  ``, Eq. (9) ``):
  - Uniform random RIS phase shifts $\angle \phi_{q,m} \sim \mathcal{U}(0, 2\pi]$ and finite-$M$
    composite channel moments: `phaseExp`, `isUnitModulus_phaseExp`, `integral_phaseExp_uniform`,
    `integral_star_phaseExp_uniform`, `integral_phaseExp_sq_uniform`,
    `integral_compositeChannel_randomPhase`, `integral_norm_sq_compositeChannel_randomPhase`,
    `integral_sum_norm_sq_compositeChannel_randomPhase`.
  - Ergodic achievable rate $\mathbb{E}[R]$, general multi-tap equal-power Parseval–Jensen chain,
    high-SNR / single-tap water-filling vs. equal-power reduction, and Jensen concavity bound
    (Eq. (9) ``): `ergodicAchievableRate`, `ergodicEqualPowerRate`,
    `equalPowerApproxMaxRate`, `jensenUpperBoundRate`, `achievableRate_equalPower_le_log_norm_sq`,
    `achievableRate_slotWaterfill_eq_log_norm_sq_of_pureLos`, `subcarrierGain_const_of_singleTap`,
    `tendsto_slotWaterfillRate_sub_equalPower_atTop`,
    `ergodicEqualPowerRate_le_ergodicAchievableRate`,
    `ergodicEqualPowerRate_le_equalPowerApproxMaxRate`,
    `ergodicEqualPowerRate_le_jensenUpperBoundRate`,
    `equalPowerApproxMaxRate_le_jensenUpperBoundRate`,
    `ergodicAchievableRate_le_jensenUpperBoundRate_of_pureLos`,
    `integrable_finFamilyMax_norm_sq_compositeChannel_randomPhase`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2110_12799/README.md` and
`Papers/arxiv_2110_12799/WitnessesAndErrata.lean`:
* **Eq. (9) (`bare_jrnl_comsoc.tex:111-115`)**: on frequency-selective multi-tap channels at low
  SNR, water-filling `ergodicAchievableRate` can strictly exceed the Parseval–Jensen upper bound
  `jensenUpperBoundRate` (`erratum_eq9_multitap_waterfill_gt_jensen`). For general multi-tap
  channels without constant-gain hypotheses, the exact chain
  `ergodicEqualPowerRate ≤ equalPowerApproxMaxRate ≤ jensenUpperBoundRate` holds unconditionally
  for equal-power allocation (`ergodicEqualPowerRate_le_jensenUpperBoundRate`), while for
  water-filling the inequality `ergodicAchievableRate ≤ jensenUpperBoundRate` holds under constant
  subcarrier gains (`ergodicAchievableRate_le_jensenUpperBoundRate_of_pureLos`) and the slot-wise
  gap to equal power vanishes at high SNR (`tendsto_slotWaterfillRate_sub_equalPower_atTop`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_12799

/-! ### 1. Uniform Random RIS Phase Configuration and Exact Finite-$M$ Second Moments -/

section UniformRandomPhases

/-- Unit-modulus complex phase shift $\exp(i\theta)$ for $\theta \in \mathbb{R}$. -/
noncomputable def phaseExp (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

/-- Definitional formula for `phaseExp`. -/
theorem phaseExp_def (θ : ℝ) : phaseExp θ = Complex.exp (Complex.I * θ) := rfl

/-- Pointwise evaluation of `phaseExp`. -/
@[simp, grind =]
theorem phaseExp_apply (θ : ℝ) : phaseExp θ = Complex.exp (Complex.I * θ) := rfl

/-- Continuity of `phaseExp`. -/
@[fun_prop]
theorem continuous_phaseExp : Continuous phaseExp := by
  change Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)); fun_prop

/-- Measurability of `phaseExp`. -/
@[fun_prop]
theorem measurable_phaseExp : Measurable phaseExp := continuous_phaseExp.measurable

/-- Every `phaseExp θ` has unit complex modulus. -/
theorem norm_phaseExp (θ : ℝ) : ‖phaseExp θ‖ = 1 := by
  rw [phaseExp_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- Product of `phaseExp θ` with its complex conjugate equals `1`. -/
theorem phaseExp_mul_star (θ : ℝ) : phaseExp θ * star (phaseExp θ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseExp]; norm_num

/-- Product of `star (phaseExp θ)` with `phaseExp θ` equals `1`. -/
theorem star_phaseExp_mul (θ : ℝ) : star (phaseExp θ) * phaseExp θ = 1 := by
  rw [mul_comm, phaseExp_mul_star]

/-- Any real phase vector `θ : Fin M → ℝ` induces a unit-modulus RIS reflection vector. -/
theorem isUnitModulus_phaseExp {M : ℕ} (θ : Fin M → ℝ) :
    IsUnitModulus (fun m ↦ phaseExp (θ m)) := fun m ↦ norm_phaseExp (θ m)

private lemma integral_phaseExp_pow_uniform {n : ℕ} (hn : n ≠ 0) :
    ∫ θ, phaseExp θ ^ n ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) = 0 := by
  have hcf := TauCeti.Probability.charFun_uniformMeasure Real.two_pi_pos (Nat.cast_ne_zero.mpr hn)
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (n : ℝ)) = 1 := by
    have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((n : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (n : ℝ)) = 1 := by simp
  rw [h1, h0, sub_self, zero_div, MeasureTheory.charFun_apply] at hcf
  have heq : (fun θ : ℝ ↦ Complex.exp (Complex.ofReal (⟪θ, (n : ℝ)⟫) * Complex.I)) =
      fun θ : ℝ ↦ phaseExp θ ^ n := by
    ext θ; rw [phaseExp_apply, ← Complex.exp_nat_mul]; congr 1
    simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rwa [heq] at hcf

/-- First complex moment of a uniformly distributed RIS phase shift on $(0, 2\pi]$ vanishes. -/
theorem integral_phaseExp_uniform :
    ∫ θ, phaseExp θ ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) = 0 := by
  simpa using integral_phaseExp_pow_uniform one_ne_zero

/-- Conjugate first moment of a uniformly distributed RIS phase shift on $(0, 2\pi]$ vanishes. -/
theorem integral_star_phaseExp_uniform :
    ∫ θ, star (phaseExp θ) ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) = 0 := by
  simp_rw [Complex.star_def]; rw [integral_conj, integral_phaseExp_uniform, map_zero]

/-- Second complex pseudomoment of a uniformly distributed RIS phase shift on $(0, 2\pi]$ vanishes.
-/
theorem integral_phaseExp_sq_uniform :
    ∫ θ, phaseExp θ ^ 2 ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) = 0 := by
  simpa using integral_phaseExp_pow_uniform (by norm_num)

private lemma integrable_phaseExp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Ω → ℝ}
    (hθ : HasLaw θ (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P) :
    Integrable (fun ω ↦ phaseExp (θ ω)) P :=
  Integrable.of_bound (measurable_phaseExp.comp_aemeasurable hθ.aemeasurable).aestronglyMeasurable
    1 (.of_forall fun ω ↦ (norm_phaseExp (θ ω)).le)

private lemma integral_phaseExp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Ω → ℝ} (hθ : HasLaw θ (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P) :
    ∫ ω, phaseExp (θ ω) ∂P = 0 := by
  change ∫ ω, (phaseExp ∘ θ) ω ∂P = 0
  rw [hθ.integral_comp continuous_phaseExp.aestronglyMeasurable, integral_phaseExp_uniform]

private lemma integral_star_phaseExp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Ω → ℝ} (hθ : HasLaw θ (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P) :
    ∫ ω, star (phaseExp (θ ω)) ∂P = 0 := by
  simp_rw [Complex.star_def]; rw [integral_conj, integral_phaseExp_of_hasLaw hθ, map_zero]

/-- Exact expectation of the $k$-th tap of `compositeChannel d R` under uniform random RIS phase
shifts $\theta_m \sim \mathcal{U}(0, 2\pi]$: $\mathbb{E}[h_k] = d_k$. -/
theorem integral_compositeChannel_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) {θ : Fin M → Ω → ℝ}
    (hlaw : ∀ m, HasLaw (θ m) (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P)
    (k : Fin N) :
    ∫ ω, compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k ∂P = d k := by
  have hpt : (fun ω ↦ compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k) =
      fun ω ↦ d k + ∑ m : Fin M, R k m * phaseExp (θ m ω) := by
    ext ω; simp [compositeChannel_apply, Matrix.mulVec, dotProduct]
  have hint : ∀ m : Fin M, Integrable (fun ω ↦ R k m * phaseExp (θ m ω)) P := fun m ↦
    (integrable_phaseExp_of_hasLaw (hlaw m)).const_mul (R k m)
  rw [hpt, integral_add (integrable_const (d k))
    (integrable_finsetSum Finset.univ fun m _ ↦ hint m),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun m _ ↦ hint m,
    Finset.sum_eq_zero fun m _ ↦ by
      rw [integral_const_mul, integral_phaseExp_of_hasLaw (hlaw m), mul_zero], add_zero]

/-- Exact finite-$M$ second moment of the $k$-th composite channel tap under independent uniform
random RIS phase shifts: $\mathbb{E}[|h_k|^2] = |d_k|^2 + \sum_{m=0}^{M-1} |R_{k,m}|^2$. -/
theorem integral_norm_sq_compositeChannel_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) {θ : Fin M → Ω → ℝ} (hindep : iIndepFun θ P)
    (hlaw : ∀ m, HasLaw (θ m) (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P)
    (k : Fin N) :
    ∫ ω, ‖compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k‖ ^ 2 ∂P =
      ‖d k‖ ^ 2 + ∑ m : Fin M, ‖R k m‖ ^ 2 := by
  let φ : Fin M → Ω → ℂ := fun m ω ↦ phaseExp (θ m ω)
  have hint_φ : ∀ m : Fin M, Integrable (φ m) P := fun m ↦ integrable_phaseExp_of_hasLaw (hlaw m)
  have hint_star : ∀ m : Fin M, Integrable (fun ω ↦ star (φ m ω)) P :=
    fun m ↦ Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_φ m)
  have hcross_int : ∀ m m' : Fin M,
      Integrable (fun ω ↦ R k m * star (R k m') * (φ m ω * star (φ m' ω))) P := fun m m' ↦
    Integrable.of_bound
      (((hint_φ m).aestronglyMeasurable.mul (hint_star m').aestronglyMeasurable).const_mul _)
      ‖R k m * star (R k m')‖ (.of_forall fun ω ↦ by
        have h1 : ‖φ m ω * star (φ m' ω)‖ = 1 := by simp [φ]
        rw [norm_mul, h1, mul_one])
  have hcross_exp : ∀ m m' : Fin M,
      ∫ ω, R k m * star (R k m') * (φ m ω * star (φ m' ω)) ∂P =
        if m = m' then ((‖R k m‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro m m'; rw [integral_const_mul]
    by_cases hmm' : m = m'
    · subst hmm'; rw [ite_eq_left rfl]
      have hone : (fun ω ↦ φ m ω * star (φ m ω)) = fun _ ↦ (1 : ℂ) :=
        funext fun ω ↦ phaseExp_mul_star (θ m ω)
      rw [hone, integral_const, probReal_univ, one_smul, mul_one, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [ite_eq_right hmm']
      have hmul : ∫ ω, φ m ω * star (φ m' ω) ∂P =
          (∫ ω, φ m ω ∂P) * (∫ ω, star (φ m' ω) ∂P) := by
        simpa [φ] using (hindep.indepFun hmm').integral_fun_comp_mul_comp
          (hlaw m).aemeasurable (hlaw m').aemeasurable continuous_phaseExp.aestronglyMeasurable
          (continuous_star.comp continuous_phaseExp).aestronglyMeasurable
      rw [hmul, integral_phaseExp_of_hasLaw (hlaw m), zero_mul, mul_zero]
  let f0 : Ω → ℂ := fun _ ↦ ((‖d k‖ ^ 2 : ℝ) : ℂ)
  let f1 : Ω → ℂ := fun ω ↦ ∑ m : Fin M, d k * star (R k m) * star (φ m ω)
  let f2 : Ω → ℂ := fun ω ↦ ∑ m : Fin M, star (d k) * R k m * φ m ω
  let f3 : Ω → ℂ :=
    fun ω ↦ ∑ m : Fin M, ∑ m' : Fin M, R k m * star (R k m') * (φ m ω * star (φ m' ω))
  have hpt : (fun ω ↦ ((‖compositeChannel d R (fun m ↦ φ m ω) k‖ ^ 2 : ℝ) : ℂ)) =
      fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    have hch : compositeChannel d R (fun m ↦ φ m ω) k = d k + ∑ m : Fin M, R k m * φ m ω := by
      simp [compositeChannel_apply, Matrix.mulVec, dotProduct]
    rw [hch, star_add, star_sum]
    simp only [star_mul, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hd_sq : d k * star (d k) = ((‖d k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hs1 : (∑ m : Fin M, d k * (star (φ m ω) * star (R k m))) = f1 ω :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    have hs2 : (∑ m : Fin M, R k m * φ m ω * star (d k)) = f2 ω :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    have hs3 : (∑ m : Fin M, ∑ m' : Fin M, R k m * φ m ω * (star (φ m' ω) * star (R k m'))) =
        f3 ω := Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring
    dsimp only [f0]; rw [hd_sq, hs1, hs2, Finset.sum_comm, hs3]; ring
  have hint0 : Integrable f0 P := integrable_const _
  have hint1 : Integrable f1 P :=
    integrable_finsetSum Finset.univ fun m _ ↦ (hint_star m).const_mul _
  have hint2 : Integrable f2 P :=
    integrable_finsetSum Finset.univ fun m _ ↦ (hint_φ m).const_mul _
  have hint3 : Integrable f3 P := integrable_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ hcross_int m m'
  have hint01 : Integrable (fun ω ↦ f0 ω + f1 ω) P := hint0.add hint1
  have hint012 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω) P := hint01.add hint2
  have hc_int : (∫ ω, ((‖compositeChannel d R (fun m ↦ φ m ω) k‖ ^ 2 : ℝ) : ℂ) ∂P) =
      ((‖d k‖ ^ 2 + ∑ m : Fin M, ‖R k m‖ ^ 2 : ℝ) : ℂ) := by
    rw [hpt, integral_add hint012 hint3, integral_add hint01 hint2, integral_add hint0 hint1]
    have hi0 : ∫ ω, f0 ω ∂P = ((‖d k‖ ^ 2 : ℝ) : ℂ) := by simp [f0]
    have hi1 : ∫ ω, f1 ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun m _ ↦ (hint_star m).const_mul _]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [integral_const_mul, integral_star_phaseExp_of_hasLaw (hlaw m), mul_zero]
    have hi2 : ∫ ω, f2 ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun m _ ↦ (hint_φ m).const_mul _]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [integral_const_mul, integral_phaseExp_of_hasLaw (hlaw m), mul_zero]
    have hi3 : ∫ ω, f3 ω ∂P = ((∑ m : Fin M, ‖R k m‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun m' _ ↦ hcross_int m m']
      simp_rw [integral_finsetSum Finset.univ fun m' _ ↦ hcross_int _ m', hcross_exp]
      push_cast; exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hi0, hi1, hi2, hi3, add_zero, add_zero]; push_cast; rfl
  have hre := congrArg Complex.re hc_int
  dsimp only [φ] at hre
  rw [integral_complex_ofReal, Complex.ofReal_re] at hre; exact hre

/-- Exact finite-$M$ total composite channel energy expectation under independent uniform random
RIS phase shifts: $\mathbb{E}[\|\mathbf{h}\|^2] = \|\mathbf{d}\|^2 + \|\mathbf{R}\|_F^2$. -/
theorem integral_sum_norm_sq_compositeChannel_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) {θ : Fin M → Ω → ℝ} (hindep : iIndepFun θ P)
    (hlaw : ∀ m, HasLaw (θ m) (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P) :
    ∫ ω, (∑ k : Fin N, ‖compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k‖ ^ 2) ∂P =
      (∑ k : Fin N, ‖d k‖ ^ 2) + ∑ k : Fin N, ∑ m : Fin M, ‖R k m‖ ^ 2 := by
  have hint : ∀ k : Fin N,
      Integrable (fun ω ↦ ‖compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k‖ ^ 2) P := fun k ↦ by
    refine Integrable.of_bound ?_ ((‖d k‖ + ∑ m : Fin M, ‖R k m‖) ^ 2) (.of_forall fun ω ↦ ?_)
    · have haemeas :
          AEMeasurable (fun ω ↦ compositeChannel d R (fun m ↦ phaseExp (θ m ω)) k) P := by
        simp_rw [compositeChannel_apply, Matrix.mulVec, dotProduct]
        exact aemeasurable_const.add (Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦
          (measurable_phaseExp.comp_aemeasurable (hlaw m).aemeasurable).const_mul (R k m))
      exact (haemeas.norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [compositeChannel_apply, Matrix.mulVec, dotProduct]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_phaseExp, mul_one]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp_rw [integral_norm_sq_compositeChannel_randomPhase d R hindep hlaw, Finset.sum_add_distrib]

end UniformRandomPhases

/-! ### 2. Ergodic Achievable Rate and Eq. (9) Upper Bound Chain -/

section ErgodicRateAndJensenChain

/-- Ergodic achievable spectral efficiency (in bits/s/Hz) of the RIS-enhanced OFDM system. -/
noncomputable def ergodicAchievableRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) : ℝ :=
  ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
    (slotWaterfillPower N M σwSq P_DL (d ω) (R ω) (Φ q ω)) (Φ q ω)) ∂P

/-- Definitional formula for `ergodicAchievableRate`. -/
theorem ergodicAchievableRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    ergodicAchievableRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (slotWaterfillPower N M σwSq P_DL (d ω) (R ω) (Φ q ω)) (Φ q ω)) ∂P := rfl

/-- Evaluation lemma for `ergodicAchievableRate`. -/
@[simp, grind =]
theorem ergodicAchievableRate_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    ergodicAchievableRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (slotWaterfillPower N M σwSq P_DL (d ω) (R ω) (Φ q ω)) (Φ q ω)) ∂P := rfl

/-- Expresses `ergodicAchievableRate` via `ProbabilityTheory.finFamilyMax`. -/
theorem ergodicAchievableRate_eq_integral_finFamilyMax {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    ergodicAchievableRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ achievableRate N N_CP σwSq (d ω') (R ω')
        (slotWaterfillPower N M σwSq P_DL (d ω') (R ω') (Φ q ω')) (Φ q ω')) ω ∂P := rfl

/-- Ergodic achievable spectral efficiency (in bits/s/Hz) under uniform per-subcarrier power
allocation `fun _ ↦ P_DL / N` across `Q` candidate training slots. -/
noncomputable def ergodicEqualPowerRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) : ℝ :=
  ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
    (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω)) ∂P

/-- Definitional formula for `ergodicEqualPowerRate`. -/
theorem ergodicEqualPowerRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    ergodicEqualPowerRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω)) ∂P := rfl

/-- Evaluation lemma for `ergodicEqualPowerRate`. -/
@[simp, grind =]
theorem ergodicEqualPowerRate_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    ergodicEqualPowerRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω)) ∂P := rfl

/-- Equal-power Parseval–Jensen approximated maximum achievable rate across `Q` slots. -/
noncomputable def equalPowerApproxMaxRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) : ℝ :=
  ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) *
    Real.logb 2 (1 + P_DL * (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) /
      ((N : ℝ) * σwSq))) ∂P

/-- Definitional formula for `equalPowerApproxMaxRate`. -/
theorem equalPowerApproxMaxRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) *
        Real.logb 2 (1 + P_DL * (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) /
          ((N : ℝ) * σwSq))) ∂P := rfl

/-- Evaluation lemma for `equalPowerApproxMaxRate`. -/
@[simp, grind =]
theorem equalPowerApproxMaxRate_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) *
        Real.logb 2 (1 + P_DL * (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) /
          ((N : ℝ) * σwSq))) ∂P := rfl

/-- Jensen concavity upper bound moving expectation inside the base-$2$ logarithm. -/
noncomputable def jensenUpperBoundRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) : ℝ :=
  ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2 (1 + (P_DL / ((N : ℝ) * σwSq)) *
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) ∂P)

/-- Definitional formula for `jensenUpperBoundRate`. -/
theorem jensenUpperBoundRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    jensenUpperBoundRate P N N_CP σwSq P_DL d R Φ =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2 (1 + (P_DL / ((N : ℝ) * σwSq)) *
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦
          ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) ∂P) := rfl

/-- Evaluation lemma for `jensenUpperBoundRate`. -/
@[simp, grind =]
theorem jensenUpperBoundRate_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) (σwSq P_DL : ℝ) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ) :
    jensenUpperBoundRate P N N_CP σwSq P_DL d R Φ =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2 (1 + (P_DL / ((N : ℝ) * σwSq)) *
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦
          ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) ∂P) := rfl

/-- Parseval–Jensen bound for equal-power allocation across `N` subcarriers. -/
theorem achievableRate_equalPower_le_log_norm_sq {N M : ℕ} [NeZero N] (N_CP : ℕ)
    {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R (fun _ ↦ P_DL / (N : ℝ)) φ ≤
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + P_DL * (∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) / ((N : ℝ) * σwSq)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [achievableRate_eq_mul_parallelGaussianSumRate]
  have hj := InformationTheory.parallelGaussianSumRate_equalPower_le_jensen
    (ι := Fin N) hσ hP (subcarrierGain_nonneg d R φ)
  simp only [Fintype.card_fin, sum_subcarrierGain_eq] at hj
  have harg : P_DL * ((N : ℝ) * ∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) /
      ((N : ℝ) ^ 2 * σwSq) =
      P_DL * (∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) / ((N : ℝ) * σwSq) := by
    field_simp [hN_ne]
  rw [harg] at hj
  calc ((N + N_CP : ℕ) : ℝ)⁻¹ *
        InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq
          (fun _ ↦ P_DL / (N : ℝ))
      ≤ ((N + N_CP : ℕ) : ℝ)⁻¹ * ((N : ℝ) * Real.logb 2
          (1 + P_DL * (∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) / ((N : ℝ) * σwSq))) :=
        mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
          (1 + P_DL * (∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) / ((N : ℝ) * σwSq)) := by ring

/-- Exact equality between water-filling achievable rate and Parseval–Jensen bound when all `N`
subcarriers have identical channel gain. -/
theorem achievableRate_slotWaterfill_eq_log_norm_sq_of_pureLos {N M : ℕ} [NeZero N] (N_CP : ℕ)
    {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    (hconst : ∀ n₁ n₂ : Fin N, subcarrierGain d R φ n₁ = subcarrierGain d R φ n₂) :
    achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R φ) φ =
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + P_DL * (∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2) / ((N : ℝ) * σwSq)) := by
  let n₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let g₀ : ℝ := subcarrierGain d R φ n₀
  have hg_eq : subcarrierGain d R φ = fun _ : Fin N ↦ g₀ := funext fun n ↦ hconst n n₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsum_norm : ∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2 = g₀ := by
    have h := sum_subcarrierGain_eq d R φ
    rw [hg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact mul_left_cancel₀ hN_pos.ne' h.symm
  rw [hsum_norm]
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hwf0 : slotWaterfillPower N M σwSq 0 d R φ = 0 := by
      ext n
      rw [slotWaterfillPower_apply, slotWaterfillThreshold_def,
        InformationTheory.waterfillThreshold_eq_zero_of_nonpos (subcarrierGain d R φ) σwSq le_rfl,
        InformationTheory.waterfillAlloc_eq_zero_of_nonpos (subcarrierGain d R φ) hσ le_rfl]
      rfl
    rw [hwf0, achievableRate_zero_power]
    simp only [zero_mul, zero_div, add_zero, Real.logb_one, mul_zero]
  · rcases eq_or_lt_of_le (subcarrierGain_nonneg d R φ n₀) with hg0 | hg0_pos
    · have hg0' : g₀ = 0 := hg0.symm
      have hwf0 : slotWaterfillPower N M σwSq P_DL d R φ = 0 := by
        ext n; exact slotWaterfillPower_eq_zero_of_gain_zero ((hconst n n₀).trans hg0')
      rw [hwf0, achievableRate_zero_power, hg0']
      simp only [mul_zero, zero_div, add_zero, Real.logb_one]
    · have hact : ∀ n : Fin N, σwSq / (fun _ : Fin N ↦ g₀) n ≤
          (P_DL + ∑ _j : Fin N, σwSq / (fun _ : Fin N ↦ g₀) _j) /
            (Fintype.card (Fin N) : ℝ) := fun _ ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          add_div, mul_div_cancel_left₀ _ hN_pos.ne']
        exact le_add_of_nonneg_left (div_nonneg hP_pos.le hN_pos.le)
      have hwf_eq : slotWaterfillPower N M σwSq P_DL d R φ = fun _ ↦ P_DL / (N : ℝ) := by
        ext n
        rw [slotWaterfillPower_apply, slotWaterfillThreshold_def, hg_eq,
          InformationTheory.waterfillAlloc_waterfillThreshold_eq_of_le hσ hP_pos
            (fun _ ↦ hg0_pos) hact n,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          add_div, mul_div_cancel_left₀ _ hN_pos.ne', add_sub_cancel_right]
      have hcard : (fun _ : Fin N ↦ P_DL / (N : ℝ)) =
          fun _ ↦ P_DL / (Fintype.card (Fin N) : ℝ) := by simp
      rw [hwf_eq, achievableRate_eq_mul_parallelGaussianSumRate, hg_eq, hcard,
        InformationTheory.parallelGaussianSumRate_equalPower_of_const, Fintype.card_fin]
      ring

/-- Single-tap direct and reflected channels ($L_d = 1$, $L_u = 1$, $L_v = 1$) produce constant
subcarrier gains across all $N$ subcarriers. -/
theorem subcarrierGain_const_of_singleTap {N M : ℕ} (hLd : 1 ≤ N) (hLr : 1 + 1 - 1 ≤ N)
    (d_tilde : Fin 1 → ℂ) (u : Fin M → Fin 1 → ℂ) (v : Fin M → Fin 1 → ℂ)
    (φ : Fin M → ℂ) (n₁ n₂ : Fin N) :
    subcarrierGain (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ n₁ =
      subcarrierGain (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ n₂ := by
  have hval : ∀ n : Fin N,
      subcarrierGain (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ n =
        ‖compositeChannel (directChannel hLd d_tilde) (cascadedChannelMatrix hLr u v) φ
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hLd⟩‖ ^ 2 := by
    intro n; let k₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hLd⟩
    rw [subcarrierGain_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single k₀]
    · have hdft : dftMatrix N n k₀ = 1 := by simp [dftMatrix_apply, k₀]
      rw [hdft, one_mul]
    · intro k _ hk
      have hk_ge : 1 ≤ (k : ℕ) := by
        by_contra hlt; rw [Nat.not_le, Nat.lt_one_iff] at hlt; exact hk (Fin.ext hlt)
      rw [compositeChannel_eq_zero_of_le hLd hLr le_rfl d_tilde u v φ k hk_ge, mul_zero]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  rw [hval n₁, hval n₂]

/-- High-SNR convergence of slot water-filling achievable rate to equal-power achievable rate. -/
theorem tendsto_slotWaterfillRate_sub_equalPower_atTop {N M : ℕ} [NeZero N] (N_CP : ℕ)
    {σwSq : ℝ} (hσ : 0 < σwSq) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    (hg : ∀ n : Fin N, 0 < subcarrierGain d R φ n) :
    Tendsto (fun P_DL : ℝ ↦
      achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R φ) φ -
        achievableRate N N_CP σwSq d R (fun _ ↦ P_DL / (N : ℝ)) φ) atTop (𝓝 0) := by
  have hwf := InformationTheory.tendsto_parallelGaussianSumRate_waterfill_sub_equalPower_atTop hσ hg
  have hmul : Tendsto (fun P_DL : ℝ ↦ ((N + N_CP : ℕ) : ℝ)⁻¹ *
      (InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq
        (InformationTheory.waterfillAlloc (subcarrierGain d R φ) σwSq
          (InformationTheory.waterfillThreshold (subcarrierGain d R φ) σwSq P_DL)) -
       InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq
        (fun _ ↦ P_DL / (Fintype.card (Fin N) : ℝ))))
      atTop (𝓝 (((N + N_CP : ℕ) : ℝ)⁻¹ * 0)) := tendsto_const_nhds.mul hwf
  rw [mul_zero] at hmul
  refine hmul.congr fun P_DL ↦ ?_
  rw [achievableRate_eq_mul_parallelGaussianSumRate, achievableRate_eq_mul_parallelGaussianSumRate,
    slotWaterfillPower_def, slotWaterfillThreshold_def, Fintype.card_fin]
  ring

private lemma concaveOn_logb_one_add_mul {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb 2 (1 + a * x)) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) u v hu hv huv ↦ ?_⟩
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (show (0 : ℝ) < 1 + a * x by positivity) (show (0 : ℝ) < 1 + a * y by positivity) hu hv huv
  have hlin : u • (1 + a * x) + v • (1 + a * y) = 1 + a * (u • x + v • y) := by
    simp only [smul_eq_mul]; linear_combination huv
  rw [hlin] at hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb, smul_eq_mul]
  calc u * (Real.log (1 + a * x) / Real.log 2) + v * (Real.log (1 + a * y) / Real.log 2)
      = (u * Real.log (1 + a * x) + v * Real.log (1 + a * y)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + a * (u * x + v * y)) / Real.log 2 :=
        div_le_div_of_nonneg_right hj hlog2.le

private lemma continuousOn_logb_one_add_mul {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun x : ℝ ↦ Real.logb 2 (1 + a * x)) (Set.Ici (0 : ℝ)) :=
  (ContinuousOn.log (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    fun x (hx : 0 ≤ x) ↦ (show (0 : ℝ) < 1 + a * x by positivity).ne').div_const (Real.log 2)

private lemma integrable_equalPowerApproxMaxRate_integrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ) (R : Ω → Matrix (Fin N) (Fin M) ℂ)
    (Φ : Fin Q → Ω → Fin M → ℂ)
    (hint : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2 (1 + P_DL *
        (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2) / ((N : ℝ) * σwSq)))) P := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let a : ℝ := P_DL / ((N : ℝ) * σwSq)
    have ha : 0 ≤ a := by positivity
    let c : ℝ := (N : ℝ) / ((N + N_CP : ℕ) : ℝ)
    have hc : 0 ≤ c := by positivity
    let E : Fin Q → Ω → ℝ :=
      fun q ω ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2
    let X : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ E q ω)
    have hX_nonneg : ∀ ω : Ω, 0 ≤ X ω := fun ω ↦
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans
        (Finset.le_sup' (fun q ↦ E q ω) (Finset.mem_univ 0))
    let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + a * x)
    have hsup_eq : ∀ ω : Ω,
        Finset.univ.sup' Finset.univ_nonempty (fun q ↦ c * g (E q ω)) = c * g (X ω) := by
      intro ω; refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro q _
        refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
          (by have h0 : 0 ≤ E q ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; positivity)
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun q' ↦ E q' ω) (Finset.mem_univ q)) ha) 1)) hc
      · obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ E q ω)
        change X ω = E q₀ ω at hq₀; rw [hq₀]
        exact Finset.le_sup' (fun q ↦ c * g (E q ω)) (Finset.mem_univ q₀)
    have hrewrite : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
        c * Real.logb 2 (1 + P_DL * E q ω / ((N : ℝ) * σwSq)))) =
        fun ω ↦ c * (g ∘ X) ω := by
      ext ω
      have ha_eq : ∀ q : Fin Q, P_DL * E q ω / ((N : ℝ) * σwSq) = a * E q ω := fun q ↦ by
        dsimp [a]; ring
      simp_rw [ha_eq]; exact hsup_eq ω
    have hgX_int : Integrable (g ∘ X) P := by
      have hcont_max : Continuous (fun x : ℝ ↦ Real.logb 2 (1 + a * max x 0)) :=
        (Continuous.log (by fun_prop) fun x ↦ by
          have hm : 0 ≤ a * max x 0 := mul_nonneg ha (le_max_right x 0); linarith).div_const
          (Real.log 2)
      have hmeas : AEStronglyMeasurable (g ∘ X) P := by
        have heq : g ∘ X = (fun x : ℝ ↦ Real.logb 2 (1 + a * max x 0)) ∘ X := by
          ext ω; simp [g, max_eq_left (hX_nonneg ω)]
        rw [heq]; exact hcont_max.comp_aestronglyMeasurable hint.aestronglyMeasurable
      refine (hint.const_mul (a / Real.log 2)).mono' hmeas (.of_forall fun ω ↦ ?_)
      have h1 : 1 ≤ 1 + a * X ω := le_add_of_nonneg_right (mul_nonneg ha (hX_nonneg ω))
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hg_nn : 0 ≤ g (X ω) := div_nonneg (Real.log_nonneg h1) hlog2.le
      rw [Function.comp_apply, Real.norm_of_nonneg hg_nn]
      change g (X ω) ≤ (a / Real.log 2) * X ω
      have hle : Real.log (1 + a * X ω) ≤ a * X ω := by
        simpa using Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
      calc g (X ω) = Real.log (1 + a * X ω) / Real.log 2 := rfl
        _ ≤ (a * X ω) / Real.log 2 := div_le_div_of_nonneg_right hle hlog2.le
        _ = (a / Real.log 2) * X ω := by ring
    change Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
        c * Real.logb 2 (1 + P_DL * E q ω / ((N : ℝ) * σwSq)))) P
    rw [hrewrite]; exact hgX_int.const_mul c

/-- Jensen concavity upper bound moving expectation inside the base-$2$ logarithm:
`equalPowerApproxMaxRate ≤ jensenUpperBoundRate`. -/
theorem equalPowerApproxMaxRate_le_jensenUpperBoundRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q : ℕ} [NeZero Q] (N N_CP : ℕ)
    {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ)
    (hint : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P) :
    equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ ≤
      jensenUpperBoundRate P N N_CP σwSq P_DL d R Φ := by
  by_cases hN : N = 0
  · subst hN; simp [equalPowerApproxMaxRate, jensenUpperBoundRate]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let a : ℝ := P_DL / ((N : ℝ) * σwSq)
    have ha : 0 ≤ a := by positivity
    let c : ℝ := (N : ℝ) / ((N + N_CP : ℕ) : ℝ)
    have hc : 0 ≤ c := by positivity
    let E : Fin Q → Ω → ℝ :=
      fun q ω ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2
    let X : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ E q ω)
    have hX_nonneg : ∀ ω : Ω, 0 ≤ X ω := fun ω ↦
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans
        (Finset.le_sup' (fun q ↦ E q ω) (Finset.mem_univ 0))
    let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + a * x)
    have hsup_eq : ∀ ω : Ω,
        Finset.univ.sup' Finset.univ_nonempty (fun q ↦ c * g (E q ω)) = c * g (X ω) := by
      intro ω; refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro q _
        refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
          (by have h0 : 0 ≤ E q ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; positivity)
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun q' ↦ E q' ω) (Finset.mem_univ q)) ha) 1)) hc
      · obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ E q ω)
        change X ω = E q₀ ω at hq₀; rw [hq₀]
        exact Finset.le_sup' (fun q ↦ c * g (E q ω)) (Finset.mem_univ q₀)
    have hgX_int : Integrable (g ∘ X) P := by
      have hcont_max : Continuous (fun x : ℝ ↦ Real.logb 2 (1 + a * max x 0)) :=
        (Continuous.log (by fun_prop) fun x ↦ by
          have hm : 0 ≤ a * max x 0 := mul_nonneg ha (le_max_right x 0); linarith).div_const
          (Real.log 2)
      have hmeas : AEStronglyMeasurable (g ∘ X) P := by
        have heq : g ∘ X = (fun x : ℝ ↦ Real.logb 2 (1 + a * max x 0)) ∘ X := by
          ext ω; simp [g, max_eq_left (hX_nonneg ω)]
        rw [heq]; exact hcont_max.comp_aestronglyMeasurable hint.aestronglyMeasurable
      refine (hint.const_mul (a / Real.log 2)).mono' hmeas (.of_forall fun ω ↦ ?_)
      have h1 : 1 ≤ 1 + a * X ω := le_add_of_nonneg_right (mul_nonneg ha (hX_nonneg ω))
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hg_nn : 0 ≤ g (X ω) := div_nonneg (Real.log_nonneg h1) hlog2.le
      rw [Function.comp_apply, Real.norm_of_nonneg hg_nn]
      change g (X ω) ≤ (a / Real.log 2) * X ω
      have hle : Real.log (1 + a * X ω) ≤ a * X ω := by
        simpa using Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
      calc g (X ω) = Real.log (1 + a * X ω) / Real.log 2 := rfl
        _ ≤ (a * X ω) / Real.log 2 := div_le_div_of_nonneg_right hle hlog2.le
        _ = (a / Real.log 2) * X ω := by ring
    have hj := (concaveOn_logb_one_add_mul ha).le_map_integral
      (continuousOn_logb_one_add_mul ha) isClosed_Ici (.of_forall hX_nonneg) hint hgX_int
    rw [equalPowerApproxMaxRate_apply, jensenUpperBoundRate_apply]
    have hrewrite : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
        c * Real.logb 2 (1 + P_DL * E q ω / ((N : ℝ) * σwSq)))) =
        fun ω ↦ c * (g ∘ X) ω := by
      ext ω
      have ha_eq : ∀ q : Fin Q, P_DL * E q ω / ((N : ℝ) * σwSq) = a * E q ω := fun q ↦ by
        dsimp [a]; ring
      simp_rw [ha_eq]; exact hsup_eq ω
    change (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun q ↦
        c * Real.logb 2 (1 + P_DL * E q ω / ((N : ℝ) * σwSq))) ∂P) ≤
      c * Real.logb 2 (1 + a * ∫ ω, X ω ∂P)
    rw [hrewrite, integral_const_mul]; exact mul_le_mul_of_nonneg_left hj hc

/-- Water-filling ergodic achievable rate dominates the uniform-power ergodic achievable rate for
arbitrary multi-tap channels. -/
theorem ergodicEqualPowerRate_le_ergodicAchievableRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ) (R : Ω → Matrix (Fin N) (Fin M) ℂ)
    (Φ : Fin Q → Ω → Fin M → ℂ)
    (hint_eq : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω) (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω))) P)
    (hint_wf : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (slotWaterfillPower N M σwSq P_DL (d ω) (R ω) (Φ q ω)) (Φ q ω))) P) :
    ergodicEqualPowerRate P N N_CP σwSq P_DL d R Φ ≤
      ergodicAchievableRate P N N_CP σwSq P_DL d R Φ := by
  by_cases hN : N = 0
  · subst hN; simp [ergodicEqualPowerRate, ergodicAchievableRate]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hfeas : IsFeasiblePower P_DL (fun _ : Fin N ↦ P_DL / (N : ℝ)) := by
      refine ⟨fun _ ↦ div_nonneg hP hN_pos.le, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne']
    rw [ergodicEqualPowerRate_apply, ergodicAchievableRate_apply]
    refine integral_mono hint_eq hint_wf fun ω ↦ ?_
    rw [Finset.sup'_le_iff]; intro q _
    exact (achievableRate_le_slotWaterfill N_CP hσ hP (d ω) (R ω) (Φ q ω) hfeas).trans
      (Finset.le_sup' (fun q' ↦ achievableRate N N_CP σwSq (d ω) (R ω)
        (slotWaterfillPower N M σwSq P_DL (d ω) (R ω) (Φ q' ω)) (Φ q' ω)) (Finset.mem_univ q))

/-- Parseval–Jensen bound `ergodicEqualPowerRate ≤ equalPowerApproxMaxRate` for arbitrary
multi-tap channels without constant-gain hypotheses. -/
theorem ergodicEqualPowerRate_le_equalPowerApproxMaxRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : ℕ} [NeZero Q] (N N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ) (R : Ω → Matrix (Fin N) (Fin M) ℂ)
    (Φ : Fin Q → Ω → Fin M → ℂ)
    (hint_eq : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω) (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω))) P)
    (hint : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P) :
    ergodicEqualPowerRate P N N_CP σwSq P_DL d R Φ ≤
      equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ := by
  by_cases hN : N = 0
  · subst hN; simp [ergodicEqualPowerRate, equalPowerApproxMaxRate]
  · have _ : NeZero N := ⟨hN⟩
    have hint_approx := integrable_equalPowerApproxMaxRate_integrand N N_CP hσ hP d R Φ hint
    rw [ergodicEqualPowerRate_apply, equalPowerApproxMaxRate_apply]
    refine integral_mono hint_eq hint_approx fun ω ↦ ?_
    rw [Finset.sup'_le_iff]; intro q _
    exact (achievableRate_equalPower_le_log_norm_sq N_CP hσ hP (d ω) (R ω) (Φ q ω)).trans
      (Finset.le_sup' (fun q' ↦ ((N : ℝ) / ((N + N_CP : ℕ) : ℝ)) * Real.logb 2
        (1 + P_DL * (∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q' ω) k‖ ^ 2) /
          ((N : ℝ) * σwSq))) (Finset.mem_univ q))

/-- End-to-end Parseval–Jensen upper bound `ergodicEqualPowerRate ≤ jensenUpperBoundRate` for
arbitrary multi-tap frequency-selective channels without constant-gain hypotheses. -/
theorem ergodicEqualPowerRate_le_jensenUpperBoundRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q : ℕ} [NeZero Q] (N N_CP : ℕ)
    {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ)
    (hint_eq : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ achievableRate N N_CP σwSq (d ω) (R ω) (fun _ ↦ P_DL / (N : ℝ)) (Φ q ω))) P)
    (hint : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P) :
    ergodicEqualPowerRate P N N_CP σwSq P_DL d R Φ ≤
      jensenUpperBoundRate P N N_CP σwSq P_DL d R Φ :=
  (ergodicEqualPowerRate_le_equalPowerApproxMaxRate N N_CP hσ hP d R Φ hint_eq hint).trans
    (equalPowerApproxMaxRate_le_jensenUpperBoundRate N N_CP hσ hP d R Φ hint)

/-- End-to-end upper bound `ergodicAchievableRate ≤ jensenUpperBoundRate` on constant-gain
(e.g., single-tap pure-LoS) channels. -/
theorem ergodicAchievableRate_le_jensenUpperBoundRate_of_pureLos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q : ℕ} [NeZero Q] (N N_CP : ℕ)
    {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Ω → Fin N → ℂ)
    (R : Ω → Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q → Ω → Fin M → ℂ)
    (hpure : ∀ ω (q : Fin Q) (n₁ n₂ : Fin N),
      subcarrierGain (d ω) (R ω) (Φ q ω) n₁ = subcarrierGain (d ω) (R ω) (Φ q ω) n₂)
    (hint : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q ↦ ∑ k : Fin N, ‖compositeChannel (d ω) (R ω) (Φ q ω) k‖ ^ 2)) P) :
    ergodicAchievableRate P N N_CP σwSq P_DL d R Φ ≤
      jensenUpperBoundRate P N N_CP σwSq P_DL d R Φ := by
  by_cases hN : N = 0
  · subst hN; simp [ergodicAchievableRate, jensenUpperBoundRate]
  · have _ : NeZero N := ⟨hN⟩
    have heq : ergodicAchievableRate P N N_CP σwSq P_DL d R Φ =
        equalPowerApproxMaxRate P N N_CP σwSq P_DL d R Φ := by
      rw [ergodicAchievableRate_apply, equalPowerApproxMaxRate_apply]
      refine integral_congr_ae (.of_forall fun ω ↦
        congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun q ↦ ?_))
      exact achievableRate_slotWaterfill_eq_log_norm_sq_of_pureLos N_CP hσ hP
        (d ω) (R ω) (Φ q ω) (hpure ω q)
    rw [heq]; exact equalPowerApproxMaxRate_le_jensenUpperBoundRate N N_CP hσ hP d R Φ hint

/-- Integrability of the maximum composite channel energy across `Q` training slots under
measurable random RIS phases and deterministic channels `d`, `R`. -/
theorem integrable_finFamilyMax_norm_sq_compositeChannel_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {N M Q : ℕ} [NeZero Q] (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) {θ : Fin Q → Fin M → Ω → ℝ}
    (hθ : ∀ q m, AEMeasurable (θ q m) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      ∑ k : Fin N, ‖compositeChannel d R (fun m ↦ phaseExp (θ q m ω)) k‖ ^ 2)) P := by
  let B : ℝ := ∑ k : Fin N, (‖d k‖ + ∑ m : Fin M, ‖R k m‖) ^ 2
  have haemeas : AEMeasurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      ∑ k : Fin N, ‖compositeChannel d R (fun m ↦ phaseExp (θ q m ω)) k‖ ^ 2)) P := by
    refine aemeasurable_finFamilyMax fun q ↦ Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hch : AEMeasurable (fun ω ↦ compositeChannel d R (fun m ↦ phaseExp (θ q m ω)) k) P := by
      simp_rw [compositeChannel_apply, Matrix.mulVec, dotProduct]
      exact aemeasurable_const.add (Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦
        (measurable_phaseExp.comp_aemeasurable (hθ q m)).const_mul (R k m))
    exact hch.norm.pow_const 2
  refine Integrable.of_bound haemeas.aestronglyMeasurable B (.of_forall fun ω ↦ ?_)
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦
      ∑ k : Fin N, ‖compositeChannel d R (fun m ↦ phaseExp (θ q m ω)) k‖ ^ 2) :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.le_sup' (fun q ↦ ∑ k : Fin N,
        ‖compositeChannel d R (fun m ↦ phaseExp (θ q m ω)) k‖ ^ 2) (Finset.mem_univ 0))
  rw [Real.norm_of_nonneg hnonneg, Finset.sup'_le_iff]; intro q _
  refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [compositeChannel_apply, Matrix.mulVec, dotProduct]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_phaseExp, mul_one]

end ErgodicRateAndJensenChain

end Papers.arxiv_2110_12799
