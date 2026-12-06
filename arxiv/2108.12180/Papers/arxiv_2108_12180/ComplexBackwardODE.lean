module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Scaled Markov $Q$-Process Characteristic Function and Complex Backward ODE

This module develops the complex-analytic infrastructure for `scaledMQPMeasure P t` and its
characteristic function via `mbpQProcessCPGF P t`, the continuation of `infinitesimalCPGF a`
on the closed unit disk under `(1.12)` ($\delta = \Lambda$), the complex backward ODE on
`‖z‖ ≤ 1`, `z ≠ 1`, `‖1 - z‖ ≤ 1`, and the logarithmic remainder bound on
`complexSecondOrderDrift`, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2108_12180.scaledMQPMeasure`,
  `Papers.arxiv_2108_12180.isProbabilityMeasure_scaledMQPMeasure`,
  `Papers.arxiv_2108_12180.cdf_scaledMQPMeasure_eq`,
  `Papers.arxiv_2108_12180.charFun_scaledMQPMeasure_eq`: distribution of $q(t) W(t)$ and its
  characteristic function in terms of `mbpQProcessCPGF`.
- `Papers.arxiv_2108_12180.continuousOn_mbpQProcessCPGF`,
  `Papers.arxiv_2108_12180.mbpQProcessCPGF_mul_infinitesimalCPGF_eq`: continuity on the closed
  unit disk and forward Kolmogorov identity $Q_{\mathbb{C}}(t; z) f_{\mathbb{C}}(z) =
  z f_{\mathbb{C}}(F_{\mathbb{C}}(t; z))$.
- `Papers.arxiv_2108_12180.complexDenom`, `Papers.arxiv_2108_12180.complexLambda`,
  `Papers.arxiv_2108_12180.complexSecondOrderDrift`,
  `Papers.arxiv_2108_12180.one_sub_re_pos_of_norm_le_one`,
  `Papers.arxiv_2108_12180.complexDenom_re_ge`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.complexDenom_mul_infinitesimalCPGF_eq`:
  complex continuation of `infinitesimalCPGF` on the closed unit disk under `(1.12)`.
- `Papers.arxiv_2108_12180.IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le`,
  `Papers.arxiv_2108_12180.IsMarkovBranchingSemigroup.one_sub_mbpCPGF_re_pos`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.complexBackwardODE_eq_of_delta_eq`,
  and `HasRemainderRepresentation.norm_complexSecondOrderDrift_le_of_delta_eq`:
  contraction, strict right-half-plane survival, complex backward ODE, and logarithmic bound on
  the complex second-order drift.

## Source correspondence

- `main.tex`: `(1.12)`, `(2.1)`, and the complex
  generating-function and characteristic-function analysis leading to Theorem 4.

## Formalization notes

None in this module; see `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`) for
Theorems 1, 2, and 4.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Scaled Markov Q-process measure, characteristic function, and forward identity -/

/-- The distribution of the scaled Markov $Q$-process $q(t) W(t)$ started from one ancestor. -/
def scaledMQPMeasure (P : ℝ → ℕ → Measure ℕ) (t : ℝ) : Measure ℝ :=
  (mbpQProcessMeasure P t 1).map (fun j : ℕ ↦ mbpSurvivalProb P t * (j : ℝ))

/-- Definitional unfolding of `scaledMQPMeasure`. -/
theorem scaledMQPMeasure_def (P : ℝ → ℕ → Measure ℕ) (t : ℝ) :
    scaledMQPMeasure P t =
      (mbpQProcessMeasure P t 1).map (fun j : ℕ ↦ mbpSurvivalProb P t * (j : ℝ)) := by
  rw [scaledMQPMeasure]

/-- Evaluation of `scaledMQPMeasure` on measurable sets. -/
@[simp, grind =]
theorem scaledMQPMeasure_apply (P : ℝ → ℕ → Measure ℕ) (t : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    scaledMQPMeasure P t s =
      mbpQProcessMeasure P t 1 ((fun j : ℕ ↦ mbpSurvivalProb P t * (j : ℝ)) ⁻¹' s) :=
  Measure.map_apply (measurable_of_countable _) hs

/-- For `t ≥ 0` under critical finite mean, `scaledMQPMeasure P t` is a probability measure. -/
theorem isProbabilityMeasure_scaledMQPMeasure {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) : IsProbabilityMeasure (scaledMQPMeasure P t) := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  rw [scaledMQPMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- The CDF of `scaledMQPMeasure P t` equals `scaledMQPCdf P t`. -/
theorem cdf_scaledMQPMeasure_eq (P : ℝ → ℕ → Measure ℕ) (t x : ℝ) :
    cdf (scaledMQPMeasure P t) x = scaledMQPCdf P t x := by
  rw [scaledMQPMeasure_def, scaledMQPCdf_def]

/-- Exact formula for the characteristic function of `scaledMQPMeasure P t` via
`mbpQProcessCPGF`. -/
theorem charFun_scaledMQPMeasure_eq {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    charFun (scaledMQPMeasure P t) u =
      mbpQProcessCPGF P t (Complex.exp (((u * mbpSurvivalProb P t : ℝ) : ℂ) * Complex.I)) := by
  let _ := hP.isProbabilityMeasure_mbpQProcessMeasure hcrit ht le_rfl
  let z : ℂ := Complex.exp (((u * mbpSurvivalProb P t : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ ≤ 1 := by dsimp only [z]; rw [Complex.norm_exp_ofReal_mul_I]
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real, scaledMQPMeasure_def, integral_map
    (measurable_of_countable _).aemeasurable hcont.stronglyMeasurable.aestronglyMeasurable]
  have heq : (fun j : ℕ ↦ Complex.exp ((u : ℂ) * ((mbpSurvivalProb P t * (j : ℝ) : ℝ) : ℂ) *
      Complex.I)) = fun j : ℕ ↦ z ^ j := by
    ext j; dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]
  have hint : Integrable (fun j : ℕ ↦ z ^ j) (mbpQProcessMeasure P t 1) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun j ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hz)
  rw [integral_countable hint, mbpQProcessCPGF_def]
  exact tsum_congr fun j ↦ Complex.real_smul

private lemma summable_mbp_real {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun j : ℕ ↦ (P v 1).real {j}) := by
  let _ := hP.isProbabilityMeasure v hv 1
  simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P v 1) (1 : ℝ))

private lemma continuousOn_tsum_cpow_closedBall {c : ℕ → ℝ} (hnn : ∀ j : ℕ, 0 ≤ c j)
    (hsum : Summable c) :
    ContinuousOn (fun z : ℂ ↦ ∑' j : ℕ, (c j : ℂ) * z ^ j) (Metric.closedBall (0 : ℂ) 1) := by
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ j ∈ s, (c j : ℂ) * z ^ j)
      (fun z : ℂ ↦ ∑' j : ℕ, (c j : ℂ) * z ^ j) atTop (Metric.closedBall (0 : ℂ) 1) := by
    refine tendstoUniformlyOn_tsum hsum fun j z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn j), norm_pow]
    exact mul_le_of_le_one_right (hnn j) (pow_le_one₀ (norm_nonneg _) hz)
  exact hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun j _ ↦ continuousOn_const.mul (continuousOn_pow j)).frequently)

/-- Continuity of `mbpQProcessCPGF P t` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem continuousOn_mbpQProcessCPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (mbpQProcessCPGF P t) (Metric.closedBall (0 : ℂ) 1) := by
  have hsum_q : Summable (fun j : ℕ ↦ (mbpQProcessMeasure P t 1).real {j}) :=
    (hP.summable_nat_mul_mbp_one hcrit ht).congr fun j ↦ by
      rw [mbpQProcessMeasure_apply_singleton P t le_rfl j]; simp
  exact (continuousOn_tsum_cpow_closedBall (fun _ ↦ measureReal_nonneg) hsum_q).congr
    fun z _ ↦ (mbpQProcessCPGF_def P t z).symm

private lemma continuousOn_mbpCPGF_closedBall {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (mbpCPGF P t) (Metric.closedBall (0 : ℂ) 1) :=
  (continuousOn_tsum_cpow_closedBall (fun _ ↦ measureReal_nonneg)
    (summable_mbp_real hP ht)).congr fun z _ ↦ (mbpCPGF_def P t z).symm

private lemma tendsto_one_sub_inv_mul (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
  have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  rw [sub_zero] at hr
  simpa using ((Complex.continuous_ofReal.tendsto 1).comp hr).mul_const z

private lemma norm_one_sub_inv_mul_lt {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z‖ < 1 := by
  have hdiv : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)
  have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hdiv)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hdiv) hz).trans_lt (by linarith)

private lemma mbpQProcessCPGF_mul_infinitesimalCPGF_eq_of_norm_lt_one {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : ‖z‖ < 1) :
    mbpQProcessCPGF P t z * infinitesimalCPGF a z = z * infinitesimalCPGF a (mbpCPGF P t z) := by
  rw [hP.infinitesimalCPGF_mbpCPGF_eq_mul_deriv ht hz, (hP.hasDerivAt_mbpCPGF_space ht hz).deriv]
  have hQ_eq : mbpQProcessCPGF P t z =
      z * ∑' j : ℕ, (j : ℂ) * ((P t 1).real {j} : ℂ) * z ^ (j - 1) := by
    rw [mbpQProcessCPGF_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    cases j with
    | zero => rw [mbpQProcessMeasure_apply_singleton_zero]; simp
    | succ m =>
      rw [mbpQProcessMeasure_apply_singleton P t le_rfl (m + 1), pow_succ']
      simp only [Nat.cast_succ, Nat.succ_sub_one]; push_cast; ring
  rw [hQ_eq]; ring

/-- Forward Kolmogorov generating-function identity on the closed unit disk `‖z‖ ≤ 1`:
$Q_{\mathbb{C}}(t; z) f_{\mathbb{C}}(z) = z f_{\mathbb{C}}(F_{\mathbb{C}}(t; z))$. -/
theorem mbpQProcessCPGF_mul_infinitesimalCPGF_eq {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mbpQProcessCPGF P t z * infinitesimalCPGF a z = z * infinitesimalCPGF a (mbpCPGF P t z) := by
  let seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z
  have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := norm_one_sub_inv_mul_lt hz
  have hseq_within : Tendsto seq atTop (𝓝[Metric.closedBall (0 : ℂ) 1] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_sub_inv_mul z, Eventually.of_forall fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hseq_lt n).le⟩
  have hcont_lhs : ContinuousOn (fun w : ℂ ↦ mbpQProcessCPGF P t w * infinitesimalCPGF a w)
      (Metric.closedBall (0 : ℂ) 1) :=
    (continuousOn_mbpQProcessCPGF hP hcrit ht).mul hP.continuousOn_infinitesimalCPGF
  have hcont_rhs : ContinuousOn (fun w : ℂ ↦ w * infinitesimalCPGF a (mbpCPGF P t w))
      (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_id.mul (hP.continuousOn_infinitesimalCPGF.comp
      (continuousOn_mbpCPGF_closedBall hP ht) fun w hw ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    exact hP.norm_mbpCPGF_le_one ht hw
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 := by rwa [Metric.mem_closedBall, dist_zero_right]
  exact tendsto_nhds_unique ((hcont_lhs z hz_mem).tendsto.comp hseq_within)
    (((hcont_rhs z hz_mem).tendsto.comp hseq_within).congr fun n ↦
      (mbpQProcessCPGF_mul_infinitesimalCPGF_eq_of_norm_lt_one hP ht (hseq_lt n)).symm)

/-! ### 2. Complex continuation of `infinitesimalCPGF` under `(1.12)` -/

/-- Denominator factor $\nu + a_0 (1 - (1 - z)^\nu)$ in the closed-form complex continuation of
$f_{\mathbb{C}}(z)$ under `(1.12)`. -/
def complexDenom (a₀ ν : ℝ) (z : ℂ) : ℂ :=
  (ν : ℂ) + (a₀ : ℂ) * (1 - (1 - z) ^ (ν : ℂ))

/-- Definitional unfolding of `complexDenom`. -/
theorem complexDenom_def (a₀ ν : ℝ) (z : ℂ) :
    complexDenom a₀ ν z = (ν : ℂ) + (a₀ : ℂ) * (1 - (1 - z) ^ (ν : ℂ)) := by
  rw [complexDenom]

/-- Evaluation lemma for `complexDenom`. -/
@[simp, grind =]
theorem complexDenom_apply (a₀ ν : ℝ) (z : ℂ) :
    complexDenom a₀ ν z = (ν : ℂ) + (a₀ : ℂ) * (1 - (1 - z) ^ (ν : ℂ)) := by
  rw [complexDenom]

/-- Complexified auxiliary function
$\Lambda_{\mathbb{C}}(w) = \frac{\nu a_0 w^\nu}{\nu + a_0(1 - w^\nu)}$. -/
def complexLambda (a₀ ν : ℝ) (w : ℂ) : ℂ :=
  (ν * a₀ : ℂ) * w ^ (ν : ℂ) / ((ν : ℂ) + (a₀ : ℂ) * (1 - w ^ (ν : ℂ)))

/-- Definitional unfolding of `complexLambda`. -/
theorem complexLambda_def (a₀ ν : ℝ) (w : ℂ) :
    complexLambda a₀ ν w =
      (ν * a₀ : ℂ) * w ^ (ν : ℂ) / ((ν : ℂ) + (a₀ : ℂ) * (1 - w ^ (ν : ℂ))) := by
  rw [complexLambda]

/-- Evaluation lemma for `complexLambda`. -/
@[simp, grind =]
theorem complexLambda_apply (a₀ ν : ℝ) (w : ℂ) :
    complexLambda a₀ ν w =
      (ν : ℂ) * (a₀ : ℂ) * w ^ (ν : ℂ) / ((ν : ℂ) + (a₀ : ℂ) * (1 - w ^ (ν : ℂ))) := by
  simp [complexLambda]

/-- Complex second-order drift integral
$\mho_{\mathbb{C}}(t; z) = \int_0^t \Lambda_{\mathbb{C}}(1 - F_{\mathbb{C}}(v; z))\,dv$
under `(1.12)`. -/
def complexSecondOrderDrift (P : ℝ → ℕ → Measure ℕ) (a₀ ν t : ℝ) (z : ℂ) : ℂ :=
  ∫ v in (0 : ℝ)..t, complexLambda a₀ ν (1 - mbpCPGF P v z)

/-- Definitional unfolding of `complexSecondOrderDrift`. -/
theorem complexSecondOrderDrift_def (P : ℝ → ℕ → Measure ℕ) (a₀ ν t : ℝ) (z : ℂ) :
    complexSecondOrderDrift P a₀ ν t z =
      ∫ v in (0 : ℝ)..t, complexLambda a₀ ν (1 - mbpCPGF P v z) := by
  rw [complexSecondOrderDrift]

/-- Evaluation lemma for `complexSecondOrderDrift`. -/
@[simp, grind =]
theorem complexSecondOrderDrift_apply (P : ℝ → ℕ → Measure ℕ) (a₀ ν t : ℝ) (z : ℂ) :
    complexSecondOrderDrift P a₀ ν t z =
      ∫ v in (0 : ℝ)..t,
        (ν : ℂ) * (a₀ : ℂ) * (1 - mbpCPGF P v z) ^ (ν : ℂ) /
          ((ν : ℂ) + (a₀ : ℂ) * (1 - (1 - mbpCPGF P v z) ^ (ν : ℂ))) := by
  simp [complexSecondOrderDrift]

/-- If `‖z‖ ≤ 1` and `z ≠ 1`, then `(1 - z).re > 0`. -/
theorem one_sub_re_pos_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    0 < (1 - z).re := by
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra hle; push Not at hle
  have hn : Complex.normSq z = ‖z‖ ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply z, hn]; nlinarith [norm_nonneg z]
  have hre_sq : 1 ≤ z.re * z.re := by nlinarith
  have him0 : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
  have hre1 : z.re = 1 := by nlinarith
  exact hz1 (Complex.ext hre1 him0)

private lemma one_sub_mem_slitPlane_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_re_pos_of_norm_le_one hz hz1))

/-- Lower bound `ν ≤ (complexDenom a₀ ν w).re` when `0 < ν`, `0 ≤ a₀`, and `‖1 - w‖ ≤ 1`. -/
theorem complexDenom_re_ge {a₀ ν : ℝ} (hν : 0 < ν) (ha₀ : 0 ≤ a₀) {w : ℂ} (h1w : ‖1 - w‖ ≤ 1) :
    ν ≤ (complexDenom a₀ ν w).re := by
  have hre_le : ((1 - w) ^ (ν : ℂ)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg _) h1w hν.le
  rw [complexDenom_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, Complex.one_re]
  nlinarith

/-- Nonvanishing of `complexDenom a₀ ν w` when `0 < ν`, `0 ≤ a₀`, and `‖1 - w‖ ≤ 1`. -/
theorem complexDenom_ne_zero {a₀ ν : ℝ} (hν : 0 < ν) (ha₀ : 0 ≤ a₀) {w : ℂ} (h1w : ‖1 - w‖ ≤ 1) :
    complexDenom a₀ ν w ≠ 0 := by
  intro h0; have hre := complexDenom_re_ge hν ha₀ h1w; rw [h0, Complex.zero_re] at hre; linarith

/-- Norm lower bound `ν ≤ ‖complexDenom a₀ ν w‖` when `0 < ν`, `0 ≤ a₀`, and `‖1 - w‖ ≤ 1`. -/
theorem norm_complexDenom_ge {a₀ ν : ℝ} (hν : 0 < ν) (ha₀ : 0 ≤ a₀) {w : ℂ} (h1w : ‖1 - w‖ ≤ 1) :
    ν ≤ ‖complexDenom a₀ ν w‖ :=
  (complexDenom_re_ge hν ha₀ h1w).trans (Complex.re_le_norm _)

private lemma analyticOnNhd_infinitesimalCPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) :
    AnalyticOnNhd ℂ (infinitesimalCPGF a) (Metric.ball (0 : ℂ) 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun j : ℕ ↦ (a j : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    refine p.le_radius_of_summable_norm (hP.summable_norm_a.of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r.2 hr_lt.le)
  have hfps : HasFPowerSeriesOnBall (infinitesimalCPGF a) p 0 1 := by
    refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
    have hy_lt : ‖y‖ < 1 := by
      rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy; exact hy
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      infinitesimalCPGF_def] using (hP.summable_a_cpow hy_lt.le).hasSum
  intro z hz
  exact hfps.analyticOnNhd z (by simpa only [← ENNReal.ofReal_one, Metric.eball_ofReal] using hz)

/-- Exact algebraic-fractional identity on the entire closed unit disk `‖z‖ ≤ 1` under `(1.12)`:
$(\nu + a_0(1 - (1 - z)^\nu)) f_{\mathbb{C}}(z) = \nu a_0 (1 - z)^{1 + \nu}$. -/
theorem HasRemainderRepresentation.complexDenom_mul_infinitesimalCPGF_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    complexDenom (a 0) ν z * infinitesimalCPGF a z =
      ((ν * a 0 : ℝ) : ℂ) * (1 - z) ^ ((1 + ν : ℝ) : ℂ) := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  by_cases hz1 : z = 1
  · subst hz1
    have hpow0 : (1 - (1 : ℂ)) ^ ((1 + ν : ℝ) : ℂ) = 0 := by
      rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith))]
    rw [hP.infinitesimalCPGF_one, mul_zero, hpow0, mul_zero]
  let f₁ : ℂ → ℂ := fun w ↦ complexDenom (a 0) ν w * infinitesimalCPGF a w
  let f₂ : ℂ → ℂ := fun w ↦ ((ν * a 0 : ℝ) : ℂ) * (1 - w) ^ ((1 + ν : ℝ) : ℂ)
  have h_ball : ∀ {w : ℂ}, ‖w‖ < 1 → f₁ w = f₂ w := by
    have hslit_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ∈ Complex.slitPlane := by
      intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
      exact one_sub_mem_slitPlane_of_norm_le_one hw.le fun h1 ↦ by
        rw [h1, norm_one] at hw; exact lt_irrefl 1 hw
    have han_sub : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - w) ^ (ν : ℂ)) (Metric.ball (0 : ℂ) 1) :=
      (analyticOnNhd_const.sub analyticOnNhd_id).cpow analyticOnNhd_const hslit_ball
    have han_den : AnalyticOnNhd ℂ (complexDenom (a 0) ν) (Metric.ball (0 : ℂ) 1) := by
      rw [funext (complexDenom_def (a 0) ν)]
      exact analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_const.sub han_sub))
    have han_f₁ : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) :=
      han_den.mul (analyticOnNhd_infinitesimalCPGF hP)
    have han_f₂ : AnalyticOnNhd ℂ f₂ (Metric.ball (0 : ℂ) 1) :=
      analyticOnNhd_const.mul
        ((analyticOnNhd_const.sub analyticOnNhd_id).cpow analyticOnNhd_const hslit_ball)
    have hreal : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → f₁ (s : ℂ) = f₂ (s : ℂ) := by
      intro s hs
      have hy0 : 0 < 1 - s := sub_pos.mpr hs.2
      have hden_pos : 0 < ν + a 0 * (1 - (1 - s) ^ ν) := by
        have : (1 - s) ^ ν ≤ 1 := Real.rpow_le_one hy0.le (by linarith [hs.1]) hν0.le; nlinarith
      have hc1 : complexDenom (a 0) ν (s : ℂ) = ((ν + a 0 * (1 - (1 - s) ^ ν) : ℝ) : ℂ) := by
        rw [complexDenom_def, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow hy0.le ν]
        push_cast; rfl
      have hc3 : (1 - (s : ℂ)) ^ ((1 + ν : ℝ) : ℂ) = (((1 - s) ^ (1 + ν) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hy0.le (1 + ν)]
      dsimp only [f₁, f₂]
      rw [hc1, hP.infinitesimalCPGF_ofReal (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩), hc3,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [h.infinitesimalPGF_eq_one_sub_mul_lambdaFn hs.1.le hs.2,
        h.lambdaFn_eq_of_delta_eq hδ hy0 (by linarith [hs.1])]
      have hpow : (1 - s) * (1 - s) ^ ν = (1 - s) ^ (1 + ν) := by
        rw [Real.rpow_add hy0, Real.rpow_one]
      field_simp [hden_pos.ne']; linarith [hpow]
    have hfreq : ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), f₁ w = f₂ w := by
      let seq : ℕ → ℂ := fun n ↦ ((1 / 2 + 1 / ((n + 4 : ℕ) : ℝ) : ℝ) : ℂ)
      have hmem : ∀ n : ℕ, (1 / 2 + 1 / ((n + 4 : ℕ) : ℝ)) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
        have hle : (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ≤ 1 / 4 := by
          gcongr; exact_mod_cast (by omega : 4 ≤ n + 4)
        exact ⟨by linarith, by linarith⟩
      have hr : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n + 4 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)))
      have hseq_lim : Tendsto seq atTop (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by rw [add_zero] at hr; exact
          (Complex.continuous_ofReal.tendsto (1 / 2)).comp hr,
          Eventually.of_forall fun n heq ↦ by
            have hpos : (0 : ℝ) < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
            exact (by linarith : (1 / 2 : ℝ) < 1 / 2 + 1 / ((n + 4 : ℕ) : ℝ)).ne'
              (Complex.ofReal_injective heq)⟩
      exact hseq_lim.frequently (Eventually.of_forall fun n ↦ hreal (hmem n)).frequently
    have hz0 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]; norm_num
    intro w hw
    exact han_f₁.eqOn_of_preconnected_of_frequently_eq han_f₂
      (convex_ball (0 : ℂ) 1).isPreconnected hz0 hfreq (by simpa [Metric.mem_ball])
  let S : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ {1}
  let seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z
  have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := norm_one_sub_inv_mul_lt hz
  have hseq_lim : Tendsto seq atTop (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_sub_inv_mul z, Eventually.of_forall fun n ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hseq_lt n).le,
        fun h1 ↦ by have := hseq_lt n; rw [h1, norm_one] at this; exact lt_irrefl 1 this⟩⟩
  have hslit_S : ∀ w ∈ S, 1 - w ∈ Complex.slitPlane := fun w hw ↦
    one_sub_mem_slitPlane_of_norm_le_one (by simpa [Metric.mem_closedBall] using hw.1) hw.2
  have hcont_den : ContinuousOn (complexDenom (a 0) ν) S := by
    rw [funext (complexDenom_def (a 0) ν)]
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
      ((continuousOn_const.sub continuousOn_id).cpow_const hslit_S)))
  have hz_S : z ∈ S := ⟨by simpa [Metric.mem_closedBall], hz1⟩
  have hcont_f₁ := hcont_den.mul (hP.continuousOn_infinitesimalCPGF.mono Set.sdiff_subset)
  have hcont_f₂ : ContinuousOn f₂ S :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).cpow_const hslit_S)
  exact tendsto_nhds_unique ((hcont_f₁ z hz_S).tendsto.comp hseq_lim)
    (((hcont_f₂ z hz_S).tendsto.comp hseq_lim).congr fun n ↦ (h_ball (hseq_lt n)).symm)

/-! ### 3. Contraction, survival real-part positivity, complex backward ODE, and drift bound -/

private lemma one_sub_mbpCPGF_eq_tsum {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - mbpCPGF P v z = ∑' j : ℕ, ((P v 1).real {j} : ℂ) * (1 - z ^ j) := by
  have hsum1 : Summable (fun j : ℕ ↦ ((P v 1).real {j} : ℂ)) :=
    (Complex.ofRealCLM.hasSum (summable_mbp_real hP hv).hasSum).summable
  have htsum1 : (∑' j : ℕ, ((P v 1).real {j} : ℂ)) = 1 := by
    simpa [mbpCPGF_def] using hP.mbpCPGF_one hv
  have hsumz : Summable (fun j : ℕ ↦ ((P v 1).real {j} : ℂ) * z ^ j) := by
    refine Summable.of_norm ((hsum1.norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  nth_rw 1 [← htsum1]
  rw [mbpCPGF_def, ← hsum1.tsum_sub hsumz]
  exact tsum_congr fun j ↦ by ring

/-- Contraction bound `‖1 - mbpCPGF P v z‖ ≤ ‖1 - z‖` for `v ≥ 0` and `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - mbpCPGF P v z‖ ≤ ‖1 - z‖ := by
  have hbound : ∀ j : ℕ, ‖((P v 1).real {j} : ℂ) * (1 - z ^ j)‖ ≤
      ‖1 - z‖ * ((j : ℝ) * (P v 1).real {j}) := fun j ↦ by
    have hsum_norm : ‖∑ k ∈ Finset.range j, z ^ k‖ ≤ (j : ℝ) := by
      calc ‖∑ k ∈ Finset.range j, z ^ k‖
          ≤ ∑ k ∈ Finset.range j, ‖z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range j, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
        _ = (j : ℝ) := by simp
    rw [show 1 - z ^ j = (1 - z) * ∑ k ∈ Finset.range j, z ^ k by rw [mul_comm, geom_sum_mul_neg],
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    calc (P v 1).real {j} * (‖1 - z‖ * ‖∑ k ∈ Finset.range j, z ^ k‖)
        ≤ (P v 1).real {j} * (‖1 - z‖ * (j : ℝ)) := by gcongr
      _ = ‖1 - z‖ * ((j : ℝ) * (P v 1).real {j}) := by ring
  have hsum_rhs := (hP.summable_nat_mul_mbp_one hcrit hv).mul_left ‖1 - z‖
  have hsum_lhs : Summable (fun j : ℕ ↦ ‖((P v 1).real {j} : ℂ) * (1 - z ^ j)‖) :=
    hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  rw [one_sub_mbpCPGF_eq_tsum hP hv hz]
  calc ‖∑' j : ℕ, ((P v 1).real {j} : ℂ) * (1 - z ^ j)‖
      ≤ ∑' j : ℕ, ‖((P v 1).real {j} : ℂ) * (1 - z ^ j)‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' j : ℕ, ‖1 - z‖ * ((j : ℝ) * (P v 1).real {j}) :=
        Summable.tsum_le_tsum hbound hsum_lhs hsum_rhs
    _ = ‖1 - z‖ := by rw [tsum_mul_left, hP.tsum_nat_mul_mbp_one hcrit hv, mul_one]

/-- Strict positivity `0 < (1 - mbpCPGF P v z).re` for `v ≥ 0`, `‖z‖ ≤ 1`, and `z ≠ 1`. -/
theorem IsMarkovBranchingSemigroup.one_sub_mbpCPGF_re_pos {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    0 < (1 - mbpCPGF P v z).re := by
  have hsum_diff : Summable (fun j : ℕ ↦ ((P v 1).real {j} : ℂ) * (1 - z ^ j)) := by
    refine Summable.of_norm (((summable_mbp_real hP hv).mul_right 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) measureReal_nonneg
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg z) hz (n := j)]
  have hre_eq : (1 - mbpCPGF P v z).re = ∑' j : ℕ, (P v 1).real {j} * (1 - z ^ j).re := by
    rw [one_sub_mbpCPGF_eq_tsum hP hv hz]
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using Complex.reCLM.map_tsum hsum_diff
  have hre_sum : Summable (fun j : ℕ ↦ (P v 1).real {j} * (1 - z ^ j).re) := by
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using (Complex.reCLM.hasSum hsum_diff.hasSum).summable
  have hterm_nn : ∀ j : ℕ, 0 ≤ (P v 1).real {j} * (1 - z ^ j).re := fun j ↦
    mul_nonneg measureReal_nonneg (by
      rw [Complex.sub_re, Complex.one_re, sub_nonneg]
      exact (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))
  have hP11_pos : 0 < (P v 1).real {1} := by
    rw [hP.mbp_real_one_one_eq_div hcrit hv]
    exact div_pos (hP.infinitesimalPGF_pos hcrit ⟨sub_nonneg.mpr (hP.mbpSurvivalProb_le_one v),
      sub_lt_self 1 (hP.mbpSurvivalProb_pos hv)⟩) hP.a_zero_pos
  have h1_pos : 0 < (P v 1).real {1} * (1 - z ^ 1).re := by
    rw [pow_one]; exact mul_pos hP11_pos (one_sub_re_pos_of_norm_le_one hz hz1)
  linarith [hre_sum.le_tsum 1 fun j _ ↦ hterm_nn j]

private lemma continuousOn_one_sub_mbpCPGF_cpow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (c : ℂ) :
    ContinuousOn (fun v : ℝ ↦ (1 - mbpCPGF P v z) ^ c) (Icc 0 t) := by
  have hcont_F : ContinuousOn (fun v : ℝ ↦ mbpCPGF P v z) (Icc 0 t) := fun v hv ↦
    ((hP.hasDerivWithinAt_mbpCPGF_Ici hv.1 hz).continuousWithinAt).mono Icc_subset_Ici_self
  exact (continuousOn_const.sub hcont_F).cpow_const fun v hv ↦ Complex.mem_slitPlane_iff.mpr
    (Or.inl (IsMarkovBranchingSemigroup.one_sub_mbpCPGF_re_pos hP hcrit hv.1 hz hz1))

private lemma HasRemainderRepresentation.complexPow_hasDerivAt {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (h1z : ‖1 - z‖ ≤ 1) {v : ℝ} (hv : 0 < v) :
    HasDerivAt
      (fun u : ℝ ↦ (1 / a 0 + 1 / ν : ℂ) * (1 - mbpCPGF P u z) ^ (-(ν : ℂ)))
      ((ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P v z)) v := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  let w : ℂ := mbpCPGF P v z
  have hw : ‖w‖ ≤ 1 := hP.norm_mbpCPGF_le_one hv.le hz
  have h1w : ‖1 - w‖ ≤ 1 :=
    (IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le hP hcrit hv.le hz).trans h1z
  have hslit : 1 - w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (IsMarkovBranchingSemigroup.one_sub_mbpCPGF_re_pos hP hcrit hv.le hz hz1))
  have hc_pow : HasDerivAt (fun x : ℂ ↦ x ^ (-(ν : ℂ)))
      (-(ν : ℂ) * (1 - w) ^ (-(ν : ℂ) - 1) * 1) (1 - w) :=
    (hasDerivAt_id (1 - w)).cpow_const hslit
  have hv_sub : HasDerivAt (fun u : ℝ ↦ 1 - mbpCPGF P u z) (-infinitesimalCPGF a w) v :=
    (((hasDerivAt_const v (1 : ℂ)).sub (hP.hasDerivAt_mbpCPGF hv hz)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [zero_sub])
  have hd_comp : HasDerivAt (fun u : ℝ ↦ (1 - mbpCPGF P u z) ^ (-(ν : ℂ)))
      ((-(ν : ℂ) * (1 - w) ^ (-(ν : ℂ) - 1) * 1) * (-infinitesimalCPGF a w)) v :=
    (hc_pow.comp v hv_sub).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine (hd_comp.const_mul (1 / a 0 + 1 / ν : ℂ)).congr_deriv ?_
  have hcont := h.complexDenom_mul_infinitesimalCPGF_eq hP hδ hw
  have hden_ne : complexDenom (a 0) ν w ≠ 0 := complexDenom_ne_zero hν0 ha0.le h1w
  have hpow_ne : (1 - w) ^ ((1 + ν : ℝ) : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (Complex.ofReal_ne_zero.mpr (by linarith))).mpr (Complex.slitPlane_ne_zero hslit)
  have hpow_inv : (1 - w) ^ (-(ν : ℂ) - 1) = ((1 - w) ^ ((1 + ν : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; push_cast; ring
  have hinf : infinitesimalCPGF a w =
      ((ν * a 0 : ℝ) : ℂ) * (1 - w) ^ ((1 + ν : ℝ) : ℂ) / complexDenom (a 0) ν w :=
    (eq_div_iff_mul_eq hden_ne).mpr (by rw [mul_comm]; exact hcont)
  have ha0C : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  rw [hinf, hpow_inv, complexLambda_apply, show (ν : ℂ) + (a 0 : ℂ) * (1 - (1 - mbpCPGF P v z) ^
    (ν : ℂ)) = complexDenom (a 0) ν w from (complexDenom_def (a 0) ν w).symm]
  push_cast at hpow_ne ⊢
  field_simp [ha0C, hνC, hden_ne, hpow_ne]
  rw [complexDenom_def]; ring

private lemma HasRemainderRepresentation.continuousOn_complexIntegrand
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (h1z : ‖1 - z‖ ≤ 1) :
    ContinuousOn (fun v : ℝ ↦ complexLambda (a 0) ν (1 - mbpCPGF P v z)) (Icc 0 t) := by
  have hcont_pow := continuousOn_one_sub_mbpCPGF_cpow hP hcrit t hz hz1 (ν : ℂ)
  have hden_ne : ∀ v ∈ Icc (0 : ℝ) t,
      (ν : ℂ) + (a 0 : ℂ) * (1 - (1 - mbpCPGF P v z) ^ (ν : ℂ)) ≠ 0 := fun v hv ↦ by
    have h1w : ‖1 - mbpCPGF P v z‖ ≤ 1 :=
      (IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le hP hcrit hv.1 hz).trans h1z
    simpa only [← complexDenom_def] using complexDenom_ne_zero h.nu_pos h.a_zero_pos.le h1w
  rw [funext fun v ↦ complexLambda_apply (a 0) ν (1 - mbpCPGF P v z)]
  exact (continuousOn_const.mul hcont_pow).div
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hcont_pow))) hden_ne

/-- **Complex backward Kolmogorov ODE** under `(1.12)`: for `t ≥ 0`, `‖z‖ ≤ 1`, `z ≠ 1`,
`‖1 - z‖ ≤ 1`,
$(1/a_0 + 1/\nu)\bigl((1 - F_{\mathbb{C}}(t; z))^{-\nu} - (1 - z)^{-\nu}\bigr) =
\nu t + \mho_{\mathbb{C}}(t; z)$. -/
theorem HasRemainderRepresentation.complexBackwardODE_eq_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (h1z : ‖1 - z‖ ≤ 1) :
    (1 / a 0 + 1 / ν : ℂ) * ((1 - mbpCPGF P t z) ^ (-(ν : ℂ)) - (1 - z) ^ (-(ν : ℂ))) =
      (ν * t : ℂ) + complexSecondOrderDrift P (a 0) ν t z := by
  have hg_cont : ContinuousOn
      (fun v : ℝ ↦ (1 / a 0 + 1 / ν : ℂ) * (1 - mbpCPGF P v z) ^ (-(ν : ℂ))) (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_one_sub_mbpCPGF_cpow hP hcrit t hz hz1 (-(ν : ℂ)))
  have hg_deriv : ∀ v ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ (1 / a 0 + 1 / ν : ℂ) * (1 - mbpCPGF P u z) ^ (-(ν : ℂ)))
        ((ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P v z)) v :=
    fun v hv ↦ h.complexPow_hasDerivAt hP hcrit hδ hz hz1 h1z hv.1
  have hint_lam : IntervalIntegrable
      (fun v : ℝ ↦ complexLambda (a 0) ν (1 - mbpCPGF P v z)) volume 0 t :=
    ((h.continuousOn_complexIntegrand hP hcrit t hz hz1 h1z).mono
      (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable
  have hint : IntervalIntegrable
      (fun v : ℝ ↦ (ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P v z)) volume 0 t :=
    (intervalIntegrable_const (c := (ν : ℂ))).add hint_lam
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint
  rw [hP.mbpCPGF_zero_time z, ← mul_sub] at hftc
  rw [← hftc, intervalIntegral.integral_add intervalIntegrable_const hint_lam,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← complexSecondOrderDrift_def]
  ring

private lemma complexLambda_norm_le {a₀ ν : ℝ} (hν0 : 0 < ν) (ha0 : 0 ≤ a₀) {w : ℂ}
    (h1w : ‖1 - w‖ ≤ 1) : ‖complexLambda a₀ ν (1 - w)‖ ≤ a₀ * ‖1 - w‖ ^ ν := by
  have hden : ν ≤ ‖complexDenom a₀ ν w‖ := norm_complexDenom_ge hν0 ha0 h1w
  rw [complexLambda_apply, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hν0.le, Real.norm_of_nonneg ha0, Complex.norm_cpow_real,
    ← complexDenom_def]
  calc ν * a₀ * ‖1 - w‖ ^ ν / ‖complexDenom a₀ ν w‖
      ≤ ν * a₀ * ‖1 - w‖ ^ ν / ν :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hν0.le ha0) (Real.rpow_nonneg (norm_nonneg _) _)) hν0 hden
    _ = a₀ * ‖1 - w‖ ^ ν := by field_simp [hν0.ne']

private lemma complexPow_re_lower_bound {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ) (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (h1z : ‖1 - z‖ ≤ 1) :
    Real.cos (Real.pi * ν / 2) * ‖1 - z‖ ^ (-ν) +
        (ν ^ 2 * (ν + a 0) / (ν + 2 * a 0) ^ 2 / (1 / a 0 + 1 / ν)) * v ≤
      ((1 - mbpCPGF P v z) ^ (-(ν : ℂ))).re := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let c₀ : ℝ := 1 / a 0 + 1 / ν; let c₁ : ℝ := ν ^ 2 * (ν + a 0) / (ν + 2 * a 0) ^ 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let ψ : ℝ → ℝ := fun u ↦ c₀ * ((1 - mbpCPGF P u z) ^ (-(ν : ℂ))).re
  have hψ_eq : ∀ u : ℝ, ψ u = ((c₀ : ℂ) * (1 - mbpCPGF P u z) ^ (-(ν : ℂ))).re := fun u ↦ by
    simp [ψ]
  have hderiv_lb : ∀ u : ℝ, 0 < u →
      c₁ ≤ ((ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P u z)).re := fun u hu ↦ by
    let w : ℂ := mbpCPGF P u z; let d : ℂ := complexDenom (a 0) ν w
    have h1w : ‖1 - w‖ ≤ 1 :=
      (IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le hP hcrit hu.le hz).trans h1z
    have hd_re : ν ≤ d.re := complexDenom_re_ge hν0 ha0.le h1w
    have hd_ne : d ≠ 0 := complexDenom_ne_zero hν0 ha0.le h1w
    have hd_norm_le : ‖d‖ ≤ ν + 2 * a 0 := by
      have h1m : ‖1 - (1 - w) ^ (ν : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by
        rw [norm_one, Complex.norm_cpow_real]
        linarith [Real.rpow_le_one (norm_nonneg _) h1w hν0.le])
      rw [show d = (ν : ℂ) + (a 0 : ℂ) * (1 - (1 - w) ^ (ν : ℂ)) from complexDenom_def (a 0) ν w]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hν0.le,
        Real.norm_of_nonneg ha0.le]
      nlinarith
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hsum_eq : (ν : ℂ) + complexLambda (a 0) ν (1 - w) = ((ν * (ν + a 0) : ℝ) : ℂ) * d⁻¹ := by
      rw [complexLambda_apply, show (ν : ℂ) + (a 0 : ℂ) * (1 - (1 - w) ^ (ν : ℂ)) = d from
        (complexDenom_def (a 0) ν w).symm]
      push_cast; field_simp [hd_ne]; rw [show d = _ from complexDenom_def (a 0) ν w]; ring
    have hre_val : ((ν : ℂ) + complexLambda (a 0) ν (1 - w)).re =
        ν * (ν + a 0) * (d.re / ‖d‖ ^ 2) := by
      rw [hsum_eq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.inv_re]
      congr 2; rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg d)]
    rw [hre_val]
    have hfrac_ge : ν / (ν + 2 * a 0) ^ 2 ≤ d.re / ‖d‖ ^ 2 :=
      div_le_div₀ (hν0.le.trans hd_re) hd_re (sq_pos_of_pos hd_norm_pos)
        (pow_le_pow_left₀ hd_norm_pos.le hd_norm_le 2)
    calc c₁ = ν * (ν + a 0) * (ν / (ν + 2 * a 0) ^ 2) := by dsimp [c₁]; ring
      _ ≤ ν * (ν + a 0) * (d.re / ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hfrac_ge (by positivity)
  have hψ_diff : ψ v - ψ 0 ≥ c₁ * v := by
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp
    have hψ_cont : ContinuousOn ψ (Icc 0 v) :=
      (Complex.reCLM.continuous.comp_continuousOn (continuousOn_const.mul
        (continuousOn_one_sub_mbpCPGF_cpow hP hcrit v hz hz1 (-(ν : ℂ))))).congr fun u _ ↦ hψ_eq u
    have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) v,
        HasDerivAt ψ ((ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P u z)).re u := fun u hu ↦ by
      have hdR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
        (h.complexPow_hasDerivAt hP hcrit hδ hz hz1 h1z hu.1)
      exact hdR.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simpa only [Function.comp_def, Complex.reCLM_apply, c₀, Complex.ofReal_add,
          Complex.ofReal_div, Complex.ofReal_one] using hψ_eq τ)
    obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hv_pos hψ_cont hψ_deriv
    rw [sub_zero] at hslope
    rw [show ψ v - ψ 0 = ((ν : ℂ) + complexLambda (a 0) ν (1 - mbpCPGF P u z)).re * v from by
      have := (div_eq_iff hv_pos.ne').mp hslope.symm; linarith]
    exact mul_le_mul_of_nonneg_right (hderiv_lb u hu.1) hv
  have h0_lb : Real.cos (Real.pi * ν / 2) * ‖1 - z‖ ^ (-ν) ≤ ((1 - z) ^ (-(ν : ℂ))).re := by
    rw [← Complex.ofReal_neg, Complex.cpow_ofReal_re, mul_neg, Real.cos_neg,
      mul_comm (‖1 - z‖ ^ (-ν))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have harg_lt : |(1 - z).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos_of_norm_le_one hz hz1))
    have harg_le : |(1 - z).arg * ν| ≤ Real.pi * ν / 2 := by
      rw [abs_mul, abs_of_pos hν0]; nlinarith
    rw [← Real.cos_abs ((1 - z).arg * ν)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) harg_le
  rw [show ψ 0 = c₀ * ((1 - z) ^ (-(ν : ℂ))).re by simp [ψ, hP.mbpCPGF_zero_time z]] at hψ_diff
  have hmul : c₀ * (((1 - z) ^ (-(ν : ℂ))).re + (c₁ / c₀) * v) ≤
      c₀ * ((1 - mbpCPGF P v z) ^ (-(ν : ℂ))).re := by
    have : c₀ * (c₁ / c₀ * v) = c₁ * v := by field_simp [hc₀.ne']
    dsimp only [ψ] at hψ_diff; linarith
  linarith [le_of_mul_le_mul_left hmul hc₀]

/-- Logarithmic upper bound on `complexSecondOrderDrift` under `(1.12)`: there exist constants
`C₁ > 0`, `C₂ > 0` depending only on `ν` and `a 0` such that for all `t ≥ 0`, `‖z‖ ≤ 1`,
`z ≠ 1`, `‖1 - z‖ ≤ 1`,
$\|\mho_{\mathbb{C}}(t; z)\| \le C_1 \ln(1 + C_2 \|1 - z\|^\nu t)$. -/
theorem HasRemainderRepresentation.norm_complexSecondOrderDrift_le_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t ≥ (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖1 - z‖ ≤ 1 →
        ‖complexSecondOrderDrift P (a 0) ν t z‖ ≤ C₁ * Real.log (1 + C₂ * ‖1 - z‖ ^ ν * t) := by
  have hν0 : 0 < ν := h.nu_pos; have hν1 : ν < 1 := h.nu_lt_one
  have ha0 : 0 < a 0 := h.a_zero_pos
  let c₀ : ℝ := 1 / a 0 + 1 / ν; let c₁ : ℝ := ν ^ 2 * (ν + a 0) / (ν + 2 * a 0) ^ 2
  let κ : ℝ := Real.cos (Real.pi * ν / 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hκ : 0 < κ :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let B : ℝ := c₁ / c₀; have hB : 0 < B := div_pos hc₁ hc₀
  refine ⟨a 0 / B, B / κ, div_pos ha0 hB, div_pos hB hκ, fun t ht z hz hz1 h1z ↦ ?_⟩
  let A : ℝ := κ * ‖1 - z‖ ^ (-ν)
  have hA : 0 < A :=
    mul_pos hκ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)) _)
  have hint_norm : IntervalIntegrable
      (fun v : ℝ ↦ ‖complexLambda (a 0) ν (1 - mbpCPGF P v z)‖) volume 0 t :=
    (((h.continuousOn_complexIntegrand hP hcrit t hz hz1 h1z).norm).mono
      (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable
  have hcont_ub : ContinuousOn (fun v : ℝ ↦ a 0 / (A + B * v)) (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun v hv ↦ by have := hv.1; positivity
  have hint_ub : IntervalIntegrable (fun v : ℝ ↦ a 0 / (A + B * v)) volume 0 t :=
    (hcont_ub.mono (uIcc_of_le ht ▸ Subset.rfl)).intervalIntegrable
  have hmono : ∫ v in (0 : ℝ)..t, ‖complexLambda (a 0) ν (1 - mbpCPGF P v z)‖ ≤
      ∫ v in (0 : ℝ)..t, a 0 / (A + B * v) := by
    refine intervalIntegral.integral_mono_on ht hint_norm hint_ub fun v hv ↦ ?_
    have h1w : ‖1 - mbpCPGF P v z‖ ≤ 1 :=
      (IsMarkovBranchingSemigroup.norm_one_sub_mbpCPGF_le hP hcrit hv.1 hz).trans h1z
    have hden_pos : 0 < A + B * v := by have := hv.1; positivity
    have hpow_lb : A + B * v ≤ (‖1 - mbpCPGF P v z‖ ^ ν)⁻¹ := by
      calc A + B * v ≤ ((1 - mbpCPGF P v z) ^ (-(ν : ℂ))).re :=
            complexPow_re_lower_bound hP hcrit h hδ hv.1 hz hz1 h1z
        _ ≤ ‖(1 - mbpCPGF P v z) ^ (-(ν : ℂ))‖ := Complex.re_le_norm _
        _ = (‖1 - mbpCPGF P v z‖ ^ ν)⁻¹ := by
            rw [← Complex.ofReal_neg, Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
    calc ‖complexLambda (a 0) ν (1 - mbpCPGF P v z)‖
        ≤ a 0 * ‖1 - mbpCPGF P v z‖ ^ ν := complexLambda_norm_le hν0 ha0.le h1w
      _ ≤ a 0 * (A + B * v)⁻¹ := mul_le_mul_of_nonneg_left
          (by simpa only [inv_inv] using inv_anti₀ hden_pos hpow_lb) ha0.le
      _ = a 0 / (A + B * v) := by rw [div_eq_mul_inv]
  have hlog_eval : ∫ v in (0 : ℝ)..t, a 0 / (A + B * v) =
      (a 0 / B) * Real.log (1 + (B / κ) * ‖1 - z‖ ^ ν * t) := by
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ (a 0 / B) * Real.log (A + B * u)) (a 0 / (A + B * v)) v := by
      intro v hv; rw [uIcc_of_le ht] at hv
      have hv_pos : 0 < A + B * v := by have := hv.1; positivity
      refine (((hasDerivAt_id v |>.const_mul B).const_add A).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.log hv_pos.ne' |>.const_mul
        (a 0 / B)).congr_deriv ?_
      simp only [id_eq, mul_one]; field_simp [hB.ne', hv_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ub, mul_zero, add_zero,
      ← mul_sub, ← Real.log_div (by positivity) hA.ne']
    congr 2; dsimp only [A]; rw [add_div, div_self hA.ne', Real.rpow_neg (norm_nonneg _)]
    field_simp [hκ.ne']
  rw [complexSecondOrderDrift_def]
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans (hmono.trans_eq hlog_eval)

end Papers.arxiv_2108_12180

end

end
