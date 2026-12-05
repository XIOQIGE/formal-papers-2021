module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Lauber Bonomo, Arnab Pal, Shlomi
   Reuveni, "Mitigating long queues and waiting times with service resetting", arXiv:2111.02097
   (v1), https://arxiv.org/abs/2111.02097, DOI: https://doi.org/10.1093/pnasnexus/pgac070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02097.PoissonResetting
public import PaperLib.Probability.Queueing.LindleyRecursion

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp (Deterministic) Service Resetting and Kingman $G/G/1$ Comparison

This module formalizes Sections 5 and 7 and Appendix A.2 of Bonomo, Pal, and Reuveni
(`arXiv:2111.02097v1`):

1. **Sharp resetting moments and queue length**: `sharpRestartMean`, `sharpRestartSecondMoment`,
   `sharpRestartVar`, `sharpRestartCoeffVarSq`, and `sharpRestartMeanQueueLength` (Eqs.
   `\eqref{mean sharp restart}`, `\eqref{second moment sharp restart}`, `\eqref{PK-N-tau}`),
   together with the truncated expectation formulas for $\mathbb{E}[\min(S, \tau)]$ and
   $\mathbb{E}[\min(S, \tau)^2]$ (Eqs. `\eqref{mean min}`, `\eqref{squared min}`) and the
   Appendix A.2 renewal-ratio identities (`\eqref{T-sharp}`, (748)) bridged to `IsRestartRenewal`.
2. **Stationarity equation for $\tau^*$**: derivative of $\langle S_\tau \rangle$ and the
   first-order optimality condition $q_S(\tau^*) - q_S(\tau^*)^2 + q'_S(\tau^*)\int_0^{\tau^*}
   q_S(t)\,\mathrm{d}t = 0$ (Eqs. `\eqref{Sharp resetting opt}`, `\eqref{tau* equation}`).
3. **Universal inequality $CV_{\tau^*} \le 1$**: at any global minimizer $\tau^*$ of
   $\langle S_\tau \rangle$, the squared coefficient of variation satisfies $CV_{\tau^*}^2 \le 1$
   (Eq. `\eqref{CV-sharp-optimal}`).
4. **Dominance of optimal sharp resetting over Poissonian resetting**:
   $\langle N_{\tau^*} \rangle \le \frac{\rho_{\tau^*}}{1 - \rho_{\tau^*}} \le
   \langle N_{r^*} \rangle$ (Eqs. `\eqref{PK-N-tau-opt}`, `\eqref{PK-N-tau-opt-2}`),
   including the Laplace-transform Fubini dominance $\langle S_{\tau^*} \rangle \le
   \langle S_r \rangle$.
5. **Kingman's $G/G/1$ heavy-traffic comparison**: substituting optimal Poissonian and sharp
   resetting moments into `ProbabilityTheory.kingmanWaitingApprox` strictly reduces waiting times
   when $CV^2 > 1$ and shows optimal sharp resetting matches or outperforms optimal Poissonian
   resetting.

## Source correspondence

Corresponds to Section 5 (``, Eqs. `\eqref{mean sharp restart}`–
`\eqref{PK-N-tau-opt-2}`), Section 7 (``, line 561), and Appendix A.2
(``, Eqs. `\eqref{mean min}`–(748)) of
`arXivSubmission.tex` (`arXiv:2111.02097v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Interval

namespace Papers.arxiv_2111_02097

/-! ### 1. Sharp Resetting Moments, Queue Length, and Renewal Consistency -/

/-- Mean service time $\langle S_\tau \rangle = \frac{\int_0^\tau q_S(t)\,\mathrm{d}t}{1 -
q_S(\tau)}$ under sharp (deterministic) resetting at period $\tau$ (Eq.
`\eqref{mean sharp restart}`). -/
def sharpRestartMean (μS : Measure ℝ) (τ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ, survivalFun μS t) / (1 - survivalFun μS τ)

/-- Definitional unfolding of `sharpRestartMean`. -/
lemma sharpRestartMean_def (μS : Measure ℝ) (τ : ℝ) :
    sharpRestartMean μS τ = (∫ t in (0 : ℝ)..τ, survivalFun μS t) / (1 - survivalFun μS τ) := rfl

/-- Nonnegativity of `sharpRestartMean μS τ` for `0 ≤ τ`. -/
lemma sharpRestartMean_nonneg (μS : Measure ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ sharpRestartMean μS τ := by
  rw [sharpRestartMean_def, intervalIntegral.integral_of_le hτ]
  have hnum : 0 ≤ ∫ t in Set.Ioc 0 τ, survivalFun μS t :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦ survivalFun_nonneg μS t
  have hden : 0 ≤ 1 - survivalFun μS τ := sub_nonneg.mpr (survivalFun_le_one μS τ)
  exact div_nonneg hnum hden

/-- Second moment of service time under sharp resetting at period $\tau$:
$\langle S_\tau^2 \rangle = \frac{2(1 - q_S(\tau))\int_0^\tau t q_S(t)\,\mathrm{d}t +
2\tau q_S(\tau)\int_0^\tau q_S(t)\,\mathrm{d}t}{(1 - q_S(\tau))^2}$
(Eq. `\eqref{second moment sharp restart}`). -/
def sharpRestartSecondMoment (μS : Measure ℝ) (τ : ℝ) : ℝ :=
  (2 * (1 - survivalFun μS τ) * (∫ t in (0 : ℝ)..τ, t * survivalFun μS t) +
    2 * τ * survivalFun μS τ * (∫ t in (0 : ℝ)..τ, survivalFun μS t)) /
    (1 - survivalFun μS τ) ^ 2

/-- Definitional unfolding of `sharpRestartSecondMoment`. -/
lemma sharpRestartSecondMoment_def (μS : Measure ℝ) (τ : ℝ) :
    sharpRestartSecondMoment μS τ =
      (2 * (1 - survivalFun μS τ) * (∫ t in (0 : ℝ)..τ, t * survivalFun μS t) +
        2 * τ * survivalFun μS τ * (∫ t in (0 : ℝ)..τ, survivalFun μS t)) /
        (1 - survivalFun μS τ) ^ 2 := rfl

/-- Variance $\mathrm{Var}(S_\tau) = \langle S_\tau^2 \rangle - \langle S_\tau \rangle^2$ under
sharp resetting at period $\tau$. -/
def sharpRestartVar (μS : Measure ℝ) (τ : ℝ) : ℝ :=
  sharpRestartSecondMoment μS τ - (sharpRestartMean μS τ) ^ 2

/-- Definitional unfolding of `sharpRestartVar`. -/
lemma sharpRestartVar_def (μS : Measure ℝ) (τ : ℝ) :
    sharpRestartVar μS τ = sharpRestartSecondMoment μS τ - (sharpRestartMean μS τ) ^ 2 := rfl

/-- Squared coefficient of variation $CV_\tau^2 = \mathrm{Var}(S_\tau) / \langle S_\tau \rangle^2$
under sharp resetting at period $\tau$. -/
def sharpRestartCoeffVarSq (μS : Measure ℝ) (τ : ℝ) : ℝ :=
  sharpRestartVar μS τ / (sharpRestartMean μS τ) ^ 2

/-- Definitional unfolding of `sharpRestartCoeffVarSq`. -/
lemma sharpRestartCoeffVarSq_def (μS : Measure ℝ) (τ : ℝ) :
    sharpRestartCoeffVarSq μS τ = sharpRestartVar μS τ / (sharpRestartMean μS τ) ^ 2 := rfl

/-- When $\langle S_\tau \rangle \neq 0$, $CV_\tau^2 \le 1$ is equivalent to
$\langle S_\tau^2 \rangle \le 2 \langle S_\tau \rangle^2$. -/
lemma sharpRestartCoeffVarSq_le_one_iff {μS : Measure ℝ} {τ : ℝ}
    (hmean : sharpRestartMean μS τ ≠ 0) :
    sharpRestartCoeffVarSq μS τ ≤ 1 ↔
      sharpRestartSecondMoment μS τ ≤ 2 * (sharpRestartMean μS τ) ^ 2 := by
  rw [sharpRestartCoeffVarSq_def, sharpRestartVar_def, div_le_one (sq_pos_of_ne_zero hmean)]
  constructor <;> intro h <;> linarith

/-- Mean number of jobs $\langle N_\tau \rangle$ in an $M/G/1$ queue under sharp service resetting
at period $\tau$ (Eq. `\eqref{PK-N-tau}`). -/
def sharpRestartMeanQueueLength (lam : ℝ) (μS : Measure ℝ) (τ : ℝ) : ℝ :=
  pkQueueLengthFn (lam * sharpRestartMean μS τ) (sharpRestartCoeffVarSq μS τ)

/-- Definitional unfolding of `sharpRestartMeanQueueLength`. -/
lemma sharpRestartMeanQueueLength_def (lam : ℝ) (μS : Measure ℝ) (τ : ℝ) :
    sharpRestartMeanQueueLength lam μS τ =
      pkQueueLengthFn (lam * sharpRestartMean μS τ) (sharpRestartCoeffVarSq μS τ) := rfl

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
  exact hsupp

private lemma two_mul_integral_mul_indicator_Ioi_eq_sq_min {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    2 * ∫ t in (0 : ℝ)..τ, t * (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) s = (min s τ) ^ 2 := by
  rcases le_total s τ with hst | hts
  · rw [min_eq_left hst, intervalIntegral.integral_of_le hτ]
    have hcongr : ∫ t in Set.Ioc 0 τ, t * (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) s =
        ∫ t in Set.Ioc 0 τ, (Set.Iio s).indicator (fun x ↦ x) t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      by_cases hts : t < s <;> simp [Set.mem_Ioi, Set.mem_Iio, hts]
    rw [hcongr, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio s ∩ Set.Ioc 0 τ = Set.Ioo 0 s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hst⟩
    rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs,
      integral_id]
    ring
  · rw [min_eq_right hts, intervalIntegral.integral_of_le hτ,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hcongr : ∫ t in Set.Ioo 0 τ, t * (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) s =
        ∫ t in Set.Ioo 0 τ, t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hts' : t < s := lt_of_lt_of_le ht.2 hts
      simp [Set.mem_Ioi, hts']
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hτ,
      integral_id]
    ring

/-- **Truncated first-moment identity (Eq. `\eqref{mean min}`)**: for a nonnegative service law
$\mu_S$ and $\tau \ge 0$, $\mathbb{E}[\min(S, \tau)] = \int_0^\tau q_S(t)\,\mathrm{d}t$. -/
theorem integral_min_const_eq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ s, min s τ ∂μS = ∫ t in (0 : ℝ)..τ, survivalFun μS t := by
  rw [← rmst_eq_integral_min hsupp hτ, rmst_def, intervalIntegral.integral_of_le hτ]

/-- **Truncated second-moment identity (Eq. `\eqref{squared min}`)**: for a nonnegative service law
$\mu_S$ and $\tau \ge 0$, $\mathbb{E}[\min(S, \tau)^2] = 2\int_0^\tau t q_S(t)\,\mathrm{d}t$. -/
theorem integral_sq_min_const_eq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ s, (min s τ) ^ 2 ∂μS = 2 * ∫ t in (0 : ℝ)..τ, t * survivalFun μS t := by
  let S : Set (ℝ × ℝ) := (Set.Ioc 0 τ ×ˢ Set.univ) ∩ {p : ℝ × ℝ | p.1 < p.2}
  let ind : ℝ × ℝ → ℝ := S.indicator (fun p ↦ p.1)
  have hS : MeasurableSet S :=
    (measurableSet_Ioc.prod MeasurableSet.univ).inter
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hmeas : Measurable ind := measurable_fst.indicator hS
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hint_prod : Integrable ind (μI.prod μS) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable τ (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ S
    · simp only [ind, Set.indicator_of_mem hp, abs_of_nonneg hp.1.1.1.le]
      exact hp.1.1.2
    · simp [ind, hp, hτ]
  have hae : (fun s ↦ (min s τ) ^ 2) =ᵐ[μS] fun s ↦ 2 * ∫ t in Set.Ioc 0 τ, ind (t, s) := by
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
    have hcongr : ∫ t in Set.Ioc 0 τ, ind (t, s) =
        ∫ t in Set.Ioc 0 τ, t * (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      by_cases hts : t < s
      · have hmem : (t, s) ∈ S := ⟨⟨ht, trivial⟩, hts⟩
        simp [ind, hmem, Set.mem_Ioi, hts]
      · have hnmem : (t, s) ∉ S := fun h ↦ hts h.2
        simp [ind, hnmem, Set.mem_Ioi, hts]
    rw [hcongr, ← intervalIntegral.integral_of_le hτ,
      two_mul_integral_mul_indicator_Ioi_eq_sq_min hs hτ]
  rw [integral_congr_ae hae, integral_const_mul]
  change 2 * ∫ s, ∫ t, ind (t, s) ∂μI ∂μS = 2 * ∫ t in (0 : ℝ)..τ, t * survivalFun μS t
  rw [← integral_prod_symm ind hint_prod, integral_prod ind hint_prod,
    intervalIntegral.integral_of_le hτ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hpt : (fun s ↦ ind (t, s)) = (Set.Ioi t).indicator (fun _ ↦ t) := by
    ext s
    by_cases hts : t < s
    · have hmem : (t, s) ∈ S := ⟨⟨ht, trivial⟩, hts⟩
      simp [ind, hmem, Set.mem_Ioi, hts]
    · have hnmem : (t, s) ∉ S := fun h ↦ hts h.2
      simp [ind, hnmem, Set.mem_Ioi, hts]
  rw [hpt, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
    ← survivalFun_eq_measureReal_Ioi, mul_comm]

private lemma ae_snd_eq_dirac (μS : Measure ℝ) (τ : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(μS.prod (Measure.dirac τ)), p.2 = τ := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const)]
  exact ae_of_all _ fun _ ↦
    (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl

private lemma integrable_min_prod_dirac {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μS.prod (Measure.dirac τ)) := by
  refine Integrable.of_bound (by fun_prop) τ ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_nonneg_of_Iio_zero hsupp), ae_snd_eq_dirac μS τ] with p hp1 hp2
  rw [hp2, Real.norm_of_nonneg (le_min hp1 hτ)]
  exact min_le_right p.1 τ

private lemma integrable_sq_min_prod_dirac {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2) (μS.prod (Measure.dirac τ)) := by
  refine Integrable.of_bound (by fun_prop) (τ ^ 2) ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_nonneg_of_Iio_zero hsupp), ae_snd_eq_dirac μS τ] with p hp1 hp2
  rw [hp2, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [le_min hp1 hτ]) (min_le_right p.1 τ)

/-- **Completion probability before sharp restart (Eq. `\eqref{Sharp denominator}`)**:
when $\mu_S\{\tau\} = 0$ and $R \sim \delta_\tau$, $\Pr(S < R) = 1 - q_S(\tau)$. -/
theorem prod_prob_lt_dirac {μS : Measure ℝ} [IsProbabilityMeasure μS] {τ : ℝ}
    (hatom : μS {τ} = 0) :
    (μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2} = 1 - survivalFun μS τ := by
  rw [prod_prob_lt_eq_integral μS (Measure.dirac τ),
    integral_dirac (fun t ↦ μS.real (Set.Iio t)) τ, survivalFun_def, cdf_eq_real]
  have hIic : Set.Iic τ = Set.Iio τ ∪ {τ} := by
    ext x; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Iio τ) {τ} := Set.disjoint_singleton_right.mpr (lt_irrefl τ)
  rw [hIic, measureReal_union hdisj (measurableSet_singleton τ),
    measureReal_def (s := {τ}), hatom, ENNReal.toReal_zero, add_zero, sub_sub_cancel]

/-- **Consistency of $\langle S_\tau \rangle$ with the general renewal-under-restart mean
(Eqs. `\eqref{first-mom}` and `\eqref{T-sharp}`)**: when $\mu_S\{\tau\} = 0$ and $\tau \ge 0$,
$\frac{\langle \min(S, R) \rangle}{\Pr(S < R)} = \langle S_\tau \rangle$ for
$R \sim \delta_\tau$. -/
theorem sharpRestartMean_eq_renewal_ratio {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hatom : μS {τ} = 0) :
    (∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (Measure.dirac τ))) /
        (μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2} =
      sharpRestartMean μS τ := by
  rw [integral_prod _ (integrable_min_prod_dirac hsupp hτ)]
  have hdirac : ∀ s : ℝ, ∫ y, min s y ∂(Measure.dirac τ) = min s τ := fun s ↦
    integral_dirac (fun y ↦ min s y) τ
  simp_rw [hdirac]
  rw [integral_min_const_eq hsupp hτ, prod_prob_lt_dirac hatom, sharpRestartMean_def]

/-- **Renewal-equation evaluation for sharp resetting (mean)**: if $(S, R)$ has product law
$\mu_S \otimes \delta_\tau$ with $\mu_S\{\tau\} = 0$, $q_S(\tau) < 1$, and `S_R` solves
`IsRestartRenewal S R S_R S_R' P`, then $\mathbb{E}[S_R] = \langle S_\tau \rangle$. -/
theorem sharpRestartMean_eq_integral_of_isRestartRenewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hatom : μS {τ} = 0)
    (hq : survivalFun μS τ < 1) {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hlaw : HasLaw (fun ω ↦ (S ω, R ω)) (μS.prod (Measure.dirac τ)) P)
    (hint_SR : Integrable S_R P) :
    ∫ ω, S_R ω ∂P = sharpRestartMean μS τ := by
  have hprob : P.real {ω | S ω < R ω} =
      (μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2} :=
    hlaw.measureReal_eq (measurableSet_lt measurable_fst measurable_snd)
  have hpos : 0 < P.real {ω | S ω < R ω} := by
    rw [hprob, prod_prob_lt_dirac hatom]; exact sub_pos.mpr hq
  have hint_min : Integrable (fun ω ↦ min (S ω) (R ω)) P :=
    (hlaw.map_eq ▸ integrable_min_prod_dirac hsupp hτ).comp_aemeasurable hlaw.aemeasurable
  have hmin_eq : ∫ ω, min (S ω) (R ω) ∂P =
      ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (Measure.dirac τ)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [integral_restart_eq hren hS hR hSR hSR' hint_SR hint_min hpos, hmin_eq, hprob,
    sharpRestartMean_eq_renewal_ratio hsupp hτ hatom]

/-- **Consistency of $\langle S_\tau^2 \rangle$ with the general renewal-under-restart second moment
(Eqs. `\eqref{sec-mom}` and (748))**: when $\mu_S\{\tau\} = 0$, $\tau \ge 0$, and $q_S(\tau) < 1$,
$\frac{\langle \min(S, R)^2 \rangle}{\Pr(S < R)} +
\frac{2 \Pr(R \le S) \langle R_{\min} \rangle \langle \min(S, R) \rangle}{\Pr(S < R)^2} =
\langle S_\tau^2 \rangle$ for $R \sim \delta_\tau$. -/
theorem sharpRestartSecondMoment_eq_renewal_ratio {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hatom : μS {τ} = 0)
    (hq : survivalFun μS τ < 1) :
    (∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μS.prod (Measure.dirac τ))) /
        (μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2} +
      2 * (∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
          ∂(μS.prod (Measure.dirac τ))) *
        (∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (Measure.dirac τ))) /
        ((μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2}) ^ 2 =
      sharpRestartSecondMoment μS τ := by
  have hint3 : Integrable (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2))
      (μS.prod (Measure.dirac τ)) := by
    refine Integrable.of_bound
      (Measurable.indicator measurable_snd
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable τ ?_
    filter_upwards [ae_snd_eq_dirac μS τ] with p hp2
    by_cases hp : p.2 ≤ p.1
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, hp2, abs_of_nonneg hτ]
    · simp [hp, hτ]
  have h1_eq : ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (Measure.dirac τ)) =
      ∫ t in (0 : ℝ)..τ, survivalFun μS t := by
    rw [integral_prod _ (integrable_min_prod_dirac hsupp hτ)]
    have hdirac : ∀ s : ℝ, ∫ y, min s y ∂(Measure.dirac τ) = min s τ := fun s ↦
      integral_dirac (fun y ↦ min s y) τ
    simp_rw [hdirac]
    exact integral_min_const_eq hsupp hτ
  have h2_eq : ∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μS.prod (Measure.dirac τ)) =
      2 * ∫ t in (0 : ℝ)..τ, t * survivalFun μS t := by
    rw [integral_prod _ (integrable_sq_min_prod_dirac hsupp hτ)]
    have hdirac : ∀ s : ℝ, ∫ y, (min s y) ^ 2 ∂(Measure.dirac τ) = (min s τ) ^ 2 := fun s ↦
      integral_dirac (fun y ↦ (min s y) ^ 2) τ
    simp_rw [hdirac]
    exact integral_sq_min_const_eq hsupp hτ
  have h3_eq :
      ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
        ∂(μS.prod (Measure.dirac τ)) = τ * survivalFun μS τ := by
    rw [integral_prod _ hint3]
    have hdirac : ∀ s : ℝ,
        ∫ y, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) (s, y) ∂(Measure.dirac τ) =
          (Set.Ici τ).indicator (fun _ ↦ τ) s := by
      intro s
      rw [integral_dirac _ τ]
      by_cases hs : τ ≤ s <;> simp [Set.mem_Ici, hs]
    simp_rw [hdirac]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      survivalFun_eq_measureReal_Ioi]
    have hIci : Set.Ici τ = Set.Ioi τ ∪ {τ} := by ext x; simp [le_iff_lt_or_eq, or_comm]
    have hdisj : Disjoint (Set.Ioi τ) {τ} := Set.disjoint_singleton_right.mpr (lt_irrefl τ)
    have hreal : μS.real (Set.Ici τ) = μS.real (Set.Ioi τ) := by
      rw [hIci, measureReal_union hdisj (measurableSet_singleton τ),
        measureReal_def (s := {τ}), hatom, ENNReal.toReal_zero, add_zero]
    rw [hreal, mul_comm]
  rw [h1_eq, h2_eq, h3_eq, prod_prob_lt_dirac hatom, sharpRestartSecondMoment_def]
  have h1q : 1 - survivalFun μS τ ≠ 0 := (sub_pos.mpr hq).ne'
  field_simp [h1q]

/-- **Renewal-equation evaluation for sharp resetting (second moment)**: if $(S, R)$ has product
law $\mu_S \otimes \delta_\tau$ with $\mu_S\{\tau\} = 0$, $q_S(\tau) < 1$, and `S_R` solves
`IsRestartRenewal S R S_R S_R' P`, then $\mathbb{E}[S_R^2] = \langle S_\tau^2 \rangle$. -/
theorem sharpRestartSecondMoment_eq_integral_of_isRestartRenewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) (hatom : μS {τ} = 0)
    (hq : survivalFun μS τ < 1) {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hlaw : HasLaw (fun ω ↦ (S ω, R ω)) (μS.prod (Measure.dirac τ)) P)
    (hSR2 : MemLp S_R 2 P) :
    ∫ ω, S_R ω ^ 2 ∂P = sharpRestartSecondMoment μS τ := by
  have hprob : P.real {ω | S ω < R ω} =
      (μS.prod (Measure.dirac τ)).real {p : ℝ × ℝ | p.1 < p.2} :=
    hlaw.measureReal_eq (measurableSet_lt measurable_fst measurable_snd)
  have hpos : 0 < P.real {ω | S ω < R ω} := by
    rw [hprob, prod_prob_lt_dirac hatom]; exact sub_pos.mpr hq
  have hint_min : Integrable (fun ω ↦ min (S ω) (R ω)) P :=
    (hlaw.map_eq ▸ integrable_min_prod_dirac hsupp hτ).comp_aemeasurable hlaw.aemeasurable
  have hint_min_sq : Integrable (fun ω ↦ (min (S ω) (R ω)) ^ 2) P :=
    (hlaw.map_eq ▸ integrable_sq_min_prod_dirac hsupp hτ).comp_aemeasurable hlaw.aemeasurable
  have hmin2 : MemLp (fun ω ↦ min (S ω) (R ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hS.min hR).aestronglyMeasurable).mpr hint_min_sq
  have hmin_eq : ∫ ω, min (S ω) (R ω) ∂P =
      ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (Measure.dirac τ)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  have hmin_sq_eq : ∫ ω, min (S ω) (R ω) ^ 2 ∂P =
      ∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μS.prod (Measure.dirac τ)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  have hcond_eq :
      P.real {ω | R ω ≤ S ω} * ∫ ω, R ω ∂(P[| {ω | R ω ≤ S ω}]) =
        ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
          ∂(μS.prod (Measure.dirac τ)) := by
    have hE : MeasurableSet {ω : Ω | R ω ≤ S ω} := measurableSet_le hR hS
    by_cases hPE : P.real {ω | R ω ≤ S ω} = 0
    · have hP0 : P {ω | R ω ≤ S ω} = 0 := (measureReal_eq_zero_iff).mp hPE
      have hprod0 : (μS.prod (Measure.dirac τ)) {p : ℝ × ℝ | p.2 ≤ p.1} = 0 := by
        rw [← hlaw.measure_eq (measurableSet_le measurable_snd measurable_fst)]; exact hP0
      have hae0 : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (Measure.dirac τ)),
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p = 0 := by
        have hnot : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (Measure.dirac τ)), p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := by
          rw [ae_iff]; simpa using hprod0
        filter_upwards [hnot] with p hp
        simp [hp]
      rw [hPE, zero_mul, integral_eq_zero_of_ae hae0]
    · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hPE, one_mul,
        ← integral_indicator hE, ← hlaw.map_eq,
        integral_map hlaw.aemeasurable
          ((Measurable.indicator measurable_snd
            (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable)]
      rfl
  rw [integral_sq_restart_eq hren hS hR hSR hSR' hSR2 hmin2 hpos, hmin_sq_eq, hmin_eq, hprob,
    mul_assoc 2 (P.real {ω | R ω ≤ S ω}), hcond_eq,
    sharpRestartSecondMoment_eq_renewal_ratio hsupp hτ hatom hq]

/-! ### 2. Stationarity Equation for Optimal Sharp Resetting Period -/

/-- Derivative of $\tau \mapsto \langle S_\tau \rangle$ at a point $\tau$ where $q_S(\tau) < 1$
and $q_S$ is differentiable with derivative $q'$ (Eqs. `\eqref{Sharp resetting opt}`,
`\eqref{tau* equation}`). -/
theorem hasDerivAt_sharpRestartMean {μS : Measure ℝ}
    {τ q' : ℝ} (hq : survivalFun μS τ < 1) (hd : HasDerivAt (survivalFun μS) q' τ) :
    HasDerivAt (sharpRestartMean μS)
      ((survivalFun μS τ - survivalFun μS τ ^ 2 + q' * ∫ t in (0 : ℝ)..τ, survivalFun μS t) /
        (1 - survivalFun μS τ) ^ 2) τ := by
  have hint : IntervalIntegrable (survivalFun μS) volume 0 τ :=
    (antitone_survivalFun μS).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (survivalFun μS) (𝓝 τ) volume :=
    (antitone_survivalFun μS).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hInt : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, survivalFun μS u) (survivalFun μS τ) τ :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hd.continuousAt
  have hDen : HasDerivAt (fun t ↦ 1 - survivalFun μS t) (-q') τ := by
    convert (hasDerivAt_const τ (1 : ℝ)).sub hd using 1
    ring
  have hne : 1 - survivalFun μS τ ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hdiv := hInt.div hDen hne
  have hval :
      (survivalFun μS τ * (1 - survivalFun μS τ) -
          (∫ u in (0 : ℝ)..τ, survivalFun μS u) * (-q')) / (1 - survivalFun μS τ) ^ 2 =
        (survivalFun μS τ - survivalFun μS τ ^ 2 + q' * ∫ t in (0 : ℝ)..τ, survivalFun μS t) /
          (1 - survivalFun μS τ) ^ 2 := by
    ring
  rw [hval] at hdiv
  exact hdiv

/-- Exact value of `deriv (sharpRestartMean μS) τ` when $q_S(\tau) < 1$ and $q_S$ has derivative
$q'$ at $\tau$. -/
theorem deriv_sharpRestartMean_eq {μS : Measure ℝ}
    {τ q' : ℝ} (hq : survivalFun μS τ < 1) (hd : HasDerivAt (survivalFun μS) q' τ) :
    deriv (sharpRestartMean μS) τ =
      (survivalFun μS τ - survivalFun μS τ ^ 2 + q' * ∫ t in (0 : ℝ)..τ, survivalFun μS t) /
        (1 - survivalFun μS τ) ^ 2 :=
  (hasDerivAt_sharpRestartMean hq hd).deriv

/-- **First-order stationarity condition (Eq. `\eqref{tau* equation}`)**: when $q_S(\tau) < 1$ and
$q_S$ has derivative $q'$ at $\tau$, $\frac{\mathrm{d}\langle S_\tau \rangle}{\mathrm{d}\tau} = 0$
if and only if $q_S(\tau) - q_S(\tau)^2 + q' \int_0^\tau q_S(t)\,\mathrm{d}t = 0$. -/
theorem sharpRestart_stationary_iff {μS : Measure ℝ}
    {τ q' : ℝ} (hq : survivalFun μS τ < 1) (hd : HasDerivAt (survivalFun μS) q' τ) :
    deriv (sharpRestartMean μS) τ = 0 ↔
      survivalFun μS τ - survivalFun μS τ ^ 2 + q' * ∫ t in (0 : ℝ)..τ, survivalFun μS t = 0 := by
  have hne : (1 - survivalFun μS τ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq.ne')
  rw [deriv_sharpRestartMean_eq hq hd, div_eq_zero_iff, or_iff_left hne]

/-! ### 3. Universal Inequality $CV_{\tau^*} \le 1$ at Global Minimum $\tau^*$ -/

private lemma fubini_integral_survivalFun {μS : Measure ℝ}
    {τStar : ℝ} (hτ : 0 < τStar) :
    ∫ t in (0 : ℝ)..τStar, (∫ u in (0 : ℝ)..t, survivalFun μS u) =
      τStar * (∫ u in (0 : ℝ)..τStar, survivalFun μS u) -
        ∫ u in (0 : ℝ)..τStar, u * survivalFun μS u := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 τStar)
  let tri : Set (ℝ × ℝ) := (Set.Ioc 0 τStar ×ˢ Set.Ioc 0 τStar) ∩ {p : ℝ × ℝ | p.2 ≤ p.1}
  let f : ℝ × ℝ → ℝ := tri.indicator (fun p ↦ survivalFun μS p.2)
  have htri_meas : MeasurableSet tri :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hf_meas : Measurable f :=
    ((antitone_survivalFun μS).measurable.comp measurable_snd).indicator htri_meas
  have hint_prod : Integrable f (μI.prod μI) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ tri
    · simp only [f, Set.indicator_of_mem hp, abs_of_nonneg (survivalFun_nonneg μS p.2)]
      exact survivalFun_le_one μS p.2
    · simp [f, hp]
  have hLHS :
      ∫ p, f p ∂(μI.prod μI) = ∫ t in (0 : ℝ)..τStar, (∫ u in (0 : ℝ)..t, survivalFun μS u) := by
    rw [integral_prod f hint_prod, intervalIntegral.integral_of_le hτ.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hpt : (fun u ↦ f (t, u)) = (Set.Ioc 0 t).indicator (survivalFun μS) := by
      ext u
      by_cases hu : u ∈ Set.Ioc 0 t
      · have hmem : (t, u) ∈ tri := ⟨⟨ht, ⟨hu.1, hu.2.trans ht.2⟩⟩, hu.2⟩
        simp [f, hmem, hu]
      · have hnmem : (t, u) ∉ tri := by
          rintro ⟨⟨_, hu0, _⟩, hut⟩
          exact hu ⟨hu0, hut⟩
        simp [f, hnmem, hu]
    rw [hpt, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right ht.2),
      intervalIntegral.integral_of_le ht.1.le]
  have hRHS :
      ∫ p, f p ∂(μI.prod μI) =
        τStar * (∫ u in (0 : ℝ)..τStar, survivalFun μS u) -
          ∫ u in (0 : ℝ)..τStar, u * survivalFun μS u := by
    rw [integral_prod_symm f hint_prod]
    have hinner :
        ∫ u in Set.Ioc 0 τStar, (∫ t in Set.Ioc 0 τStar, f (t, u)) =
          ∫ u in Set.Ioc 0 τStar, (τStar * survivalFun μS u - u * survivalFun μS u) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hpt : (fun t ↦ f (t, u)) = (Set.Icc u τStar).indicator (fun _ ↦ survivalFun μS u) := by
        ext t
        by_cases ht : t ∈ Set.Icc u τStar
        · have hmem : (t, u) ∈ tri := ⟨⟨⟨hu.1.trans_le ht.1, ht.2⟩, hu⟩, ht.1⟩
          simp [f, hmem, ht]
        · have hnmem : (t, u) ∉ tri := by
            rintro ⟨⟨htτ, _⟩, hut⟩
            exact ht ⟨hut, htτ.2⟩
          simp [f, hnmem, ht]
      rw [hpt, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Ioc_left hu.1), setIntegral_const,
        Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hu.2), smul_eq_mul]
      ring
    have hint1 : IntegrableOn (fun u ↦ τStar * survivalFun μS u) (Set.Ioc 0 τStar) volume := by
      refine Integrable.of_bound
        ((measurable_const.mul (antitone_survivalFun μS).measurable).aestronglyMeasurable)
        τStar (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ.le (survivalFun_nonneg μS u))]
      exact mul_le_of_le_one_right hτ.le (survivalFun_le_one μS u)
    have hint2 : IntegrableOn (fun u ↦ u * survivalFun μS u) (Set.Ioc 0 τStar) volume := by
      refine Integrable.of_bound
        ((measurable_id.mul (antitone_survivalFun μS).measurable).aestronglyMeasurable)
        τStar ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1.le (survivalFun_nonneg μS u))]
      exact (mul_le_of_le_one_right hu.1.le (survivalFun_le_one μS u)).trans hu.2
    rw [hinner, integral_sub hint1 hint2, integral_const_mul,
      intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le]
  exact hLHS.symm.trans hRHS

/-- **Universal fluctuation bound at optimal sharp resetting (Eq. `\eqref{CV-sharp-optimal}`)**:
if $\tau^* > 0$ globally minimizes $\langle S_\tau \rangle$ on $(0, \tau^*]$ with $q_S(\tau^*) < 1$
and $\int_0^{\tau^*} q_S(t)\,\mathrm{d}t > 0$, then $CV_{\tau^*}^2 \le 1$. -/
theorem sharpRestart_coeffVarSq_le_one_of_isMinOn {μS : Measure ℝ}
    {τStar : ℝ} (hτ : 0 < τStar) (hq : survivalFun μS τStar < 1)
    (hint_pos : 0 < ∫ t in (0 : ℝ)..τStar, survivalFun μS t)
    (hmin : ∀ t ∈ Set.Ioc 0 τStar, survivalFun μS t < 1 →
      sharpRestartMean μS τStar ≤ sharpRestartMean μS t) :
    sharpRestartCoeffVarSq μS τStar ≤ 1 := by
  set q : ℝ := survivalFun μS τStar
  set m : ℝ := sharpRestartMean μS τStar
  set I₁ : ℝ := ∫ u in (0 : ℝ)..τStar, survivalFun μS u
  set I₂ : ℝ := ∫ u in (0 : ℝ)..τStar, u * survivalFun μS u
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hm_pos : 0 < m := div_pos hint_pos h1q
  have hI₁_eq : I₁ = m * (1 - q) := (div_mul_cancel₀ I₁ h1q.ne').symm
  have hpt : ∀ t ∈ Set.Ioc 0 τStar,
      m * (1 - survivalFun μS t) ≤ ∫ u in (0 : ℝ)..t, survivalFun μS u := by
    intro t ht
    rcases (survivalFun_le_one μS t).eq_or_lt with hq1 | hqlt
    · rw [hq1, sub_self, mul_zero, intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ survivalFun_nonneg μS u
    · exact (le_div_iff₀ (sub_pos.mpr hqlt)).mp (hmin t ht hqlt)
  have hint_lhs : IntegrableOn (fun t ↦ m * (1 - survivalFun μS t)) (Set.Ioc 0 τStar) volume := by
    refine Integrable.of_bound
      ((measurable_const.mul
        (measurable_const.sub (antitone_survivalFun μS).measurable)).aestronglyMeasurable)
      m (Filter.Eventually.of_forall fun t ↦ ?_)
    have h01 : 0 ≤ 1 - survivalFun μS t := sub_nonneg.mpr (survivalFun_le_one μS t)
    have hle1 : 1 - survivalFun μS t ≤ 1 := sub_le_self 1 (survivalFun_nonneg μS t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_pos.le h01)]
    exact mul_le_of_le_one_right hm_pos.le hle1
  have hcont_int : Continuous (fun t ↦ ∫ u in (0 : ℝ)..t, survivalFun μS u) :=
    intervalIntegral.continuous_primitive
      (fun _ _ ↦ (antitone_survivalFun μS).intervalIntegrable) 0
  have hint_rhs :
      IntegrableOn (fun t ↦ ∫ u in (0 : ℝ)..t, survivalFun μS u) (Set.Ioc 0 τStar) volume :=
    hcont_int.integrableOn_Ioc
  have hint_ineq := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
  have hlhs_eval :
      ∫ t in Set.Ioc 0 τStar, m * (1 - survivalFun μS t) = m * (τStar - I₁) := by
    have hI₁_ioc : ∫ a in Set.Ioc 0 τStar, survivalFun μS a = I₁ := by
      rw [show I₁ = ∫ u in (0 : ℝ)..τStar, survivalFun μS u from rfl,
        intervalIntegral.integral_of_le hτ.le]
    rw [integral_const_mul, integral_sub (integrableOn_const (by simp))
      (integrableOn_survivalFun_Ioc μS 0 τStar), setIntegral_const, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hτ.le), smul_eq_mul, mul_one, sub_zero, hI₁_ioc]
  rw [hlhs_eval, ← intervalIntegral.integral_of_le hτ.le,
    fubini_integral_survivalFun hτ] at hint_ineq
  change m * (τStar - I₁) ≤ τStar * I₁ - I₂ at hint_ineq
  rw [hI₁_eq] at hint_ineq
  have hkey : I₂ + m * τStar * q ≤ m ^ 2 * (1 - q) := by nlinarith
  have hsec : sharpRestartSecondMoment μS τStar ≤ 2 * m ^ 2 := by
    rw [sharpRestartSecondMoment_def]
    change (2 * (1 - q) * I₂ + 2 * τStar * q * I₁) / (1 - q) ^ 2 ≤ 2 * m ^ 2
    rw [hI₁_eq, div_le_iff₀ (sq_pos_of_pos h1q)]
    have hmul : (1 - q) * (2 * (I₂ + m * τStar * q)) ≤ (1 - q) * (2 * m ^ 2 * (1 - q)) :=
      mul_le_mul_of_nonneg_left (by linarith) h1q.le
    linarith
  exact (sharpRestartCoeffVarSq_le_one_iff hm_pos.ne').mpr hsec

/-! ### 4. Dominance of Optimal Sharp Resetting over Poissonian Resetting -/

/-- **Upper bound on optimal sharp-resetting queue length by the $M/M/1$ benchmark
(Eq. `\eqref{PK-N-tau-opt}`)**: when $CV_{\tau^*}^2 \le 1$ and $\rho_{\tau^*} < 1$,
$\langle N_{\tau^*} \rangle \le \frac{\rho_{\tau^*}}{1 - \rho_{\tau^*}}$. -/
theorem sharpRestartMeanQueueLength_le_mm1 {lam : ℝ} {μS : Measure ℝ} {τStar : ℝ}
    (hrho1 : lam * sharpRestartMean μS τStar < 1)
    (hcv : sharpRestartCoeffVarSq μS τStar ≤ 1) :
    sharpRestartMeanQueueLength lam μS τStar ≤
      (lam * sharpRestartMean μS τStar) / (1 - lam * sharpRestartMean μS τStar) := by
  rw [sharpRestartMeanQueueLength_def, pkQueueLengthFn_def]
  have h1 : 0 < 1 - lam * sharpRestartMean μS τStar := sub_pos.mpr hrho1
  have hcoeff : 0 ≤ (lam * sharpRestartMean μS τStar) ^ 2 /
      (2 * (1 - lam * sharpRestartMean μS τStar)) := by positivity
  have hnonpos : (lam * sharpRestartMean μS τStar) ^ 2 /
      (2 * (1 - lam * sharpRestartMean μS τStar)) * (sharpRestartCoeffVarSq μS τStar - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff (sub_nonpos.mpr hcv)
  linarith

/-- **End-to-end $M/M/1$ benchmark bound at a global minimizer $\tau^*$
(Eq. `\eqref{PK-N-tau-opt}`)**: if $\tau^* > 0$ minimizes $\langle S_\tau \rangle$ on $(0, \tau^*]$
with $q_S(\tau^*) < 1$, $\int_0^{\tau^*} q_S(t)\,\mathrm{d}t > 0$, and $\rho_{\tau^*} < 1$, then
$\langle N_{\tau^*} \rangle \le \frac{\rho_{\tau^*}}{1 - \rho_{\tau^*}}$. -/
theorem sharpRestartMeanQueueLength_le_mm1_of_isMinOn {lam : ℝ} {μS : Measure ℝ} {τStar : ℝ}
    (hτ : 0 < τStar) (hq : survivalFun μS τStar < 1)
    (hint_pos : 0 < ∫ t in (0 : ℝ)..τStar, survivalFun μS t)
    (hrho1 : lam * sharpRestartMean μS τStar < 1)
    (hmin : ∀ t ∈ Set.Ioc 0 τStar, survivalFun μS t < 1 →
      sharpRestartMean μS τStar ≤ sharpRestartMean μS t) :
    sharpRestartMeanQueueLength lam μS τStar ≤
      (lam * sharpRestartMean μS τStar) / (1 - lam * sharpRestartMean μS τStar) :=
  sharpRestartMeanQueueLength_le_mm1 hrho1
    (sharpRestart_coeffVarSq_le_one_of_isMinOn hτ hq hint_pos hmin)

private lemma hasDerivAt_neg_exp_neg_mul {r x : ℝ} :
    HasDerivAt (fun t ↦ -Real.exp (-(r * t))) (r * Real.exp (-(r * x))) x := by
  have h1 : HasDerivAt (fun t ↦ -(r * t)) (-r) x := by
    simpa [Pi.neg_def] using ((hasDerivAt_id x).const_mul r).neg
  have h2 : HasDerivAt (fun t ↦ -Real.exp (-(r * t))) (-(Real.exp (-(r * x)) * (-r))) x :=
    h1.exp.neg
  convert h2 using 1
  ring

private lemma tendsto_neg_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ -Real.exp (-(r * t))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t ↦ r * t) atTop atTop := tendsto_id.const_mul_atTop hr
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).neg

private lemma integrableOn_mul_exp_neg {r a : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x ↦ r * Real.exp (-(r * x))) (Set.Ioi a) volume :=
  integrableOn_Ioi_deriv_of_nonneg
    hasDerivAt_neg_exp_neg_mul.continuousAt.continuousWithinAt
    (fun _ _ ↦ hasDerivAt_neg_exp_neg_mul)
    (fun _ _ ↦ (mul_pos hr (Real.exp_pos _)).le)
    (tendsto_neg_exp_neg_mul hr)

private lemma integral_Ioi_mul_exp_neg {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ x in Set.Ioi a, r * Real.exp (-(r * x)) = Real.exp (-(r * a)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_exp_neg_mul (r := r) (x := a)).continuousAt.continuousWithinAt
    (fun _ _ ↦ hasDerivAt_neg_exp_neg_mul)
    (integrableOn_mul_exp_neg hr)
    (tendsto_neg_exp_neg_mul hr)
  simpa using h

private lemma integral_exp_mul_one_sub_survivalFun {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ τ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * τ)) * (1 - survivalFun μS τ) =
      serviceLaplace μS r := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℝ × ℝ → ℝ := fun p ↦
    r * Real.exp (-(r * p.1)) * (Set.Iic p.1).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hmeas : Measurable f :=
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg)).mul
      (measurable_const.indicator (measurableSet_le measurable_snd measurable_fst))
  have hint_g : Integrable (fun τ ↦ r * Real.exp (-(r * τ))) μ₀ := integrableOn_mul_exp_neg hr
  have hint_prod : Integrable f (μ₀.prod μS) := by
    refine (hint_g.comp_fst μS).mono hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hpos : 0 ≤ r * Real.exp (-(r * p.1)) := mul_nonneg hr.le (Real.exp_pos _).le
    by_cases hp : p.2 ≤ p.1 <;> simp [f, Set.mem_Iic, hp, abs_of_nonneg hpos, hpos]
  have hLHS :
      ∫ p, f p ∂(μ₀.prod μS) =
        ∫ τ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * τ)) * (1 - survivalFun μS τ) := by
    rw [integral_prod f hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [f, integral_const_mul, integral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one]
    congr 1
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, measureReal_def]
    have hcomp : (Set.Ioi τ)ᶜ = Set.Iic τ := Set.compl_Ioi
    rw [← hcomp, prob_compl_eq_one_sub measurableSet_Ioi,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hRHS : ∫ p, f p ∂(μ₀.prod μS) = serviceLaplace μS r := by
    rw [integral_prod_symm f hint_prod, serviceLaplace_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
    have hpt : (fun τ ↦ f (τ, s)) = (Set.Ici s).indicator (fun τ ↦ r * Real.exp (-(r * τ))) := by
      ext τ; by_cases hst : s ≤ τ <;> simp [f, Set.mem_Iic, Set.mem_Ici, hst]
    rw [hpt, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hae_set : (Set.Ici s ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi s := by
      rcases hs.eq_or_lt with rfl | hs0
      · have h0 : Set.Ici (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 := by ext x; simp
        rw [h0]
      · have hpos : Set.Ici s ∩ Set.Ioi (0 : ℝ) = Set.Ici s :=
          Set.inter_eq_left.mpr fun _ hτ ↦ hs0.trans_le hτ
        rw [hpos]
        exact Ioi_ae_eq_Ici.symm
    rw [setIntegral_congr_set hae_set, integral_Ioi_mul_exp_neg hr s]
  exact hLHS.symm.trans hRHS

private lemma integral_exp_mul_integral_survivalFun {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ τ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * τ)) * (∫ u in (0 : ℝ)..τ, survivalFun μS u) =
      (1 - serviceLaplace μS r) / r := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let h : ℝ × ℝ → ℝ :=
    {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ r * Real.exp (-(r * q.1)) * survivalFun μS q.2)
  have hmeas : Measurable h :=
    ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg)).mul
      ((antitone_survivalFun μS).measurable.comp measurable_snd)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hint_prod : Integrable h (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
    · refine Integrable.mono (integrableOn_mul_exp_neg (a := 0) hr)
        (hmeas.comp measurable_prodMk_right).aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hpos : 0 ≤ r * Real.exp (-(r * τ)) := mul_nonneg hr.le (Real.exp_pos _).le
      by_cases hlt : u < τ
      · have hmem : (τ, u) ∈ {q : ℝ × ℝ | q.2 < q.1} := hlt
        simp only [h, Set.indicator_of_mem hmem,
          abs_of_nonneg (mul_nonneg hpos (survivalFun_nonneg μS u)), abs_of_nonneg hpos]
        exact mul_le_of_le_one_right hpos (survivalFun_le_one μS u)
      · have hnmem : (τ, u) ∉ {q : ℝ × ℝ | q.2 < q.1} := hlt
        simp [h, hnmem, abs_of_nonneg hpos, hpos]
    · have hdom : Integrable (fun u ↦ Real.exp (-(r * u))) μ₀ :=
        ((integrableOn_mul_exp_neg (a := 0) hr).const_mul r⁻¹).congr
          (Filter.Eventually.of_forall fun u ↦ by field_simp [hr.ne'])
      have haesm : AEStronglyMeasurable (fun u ↦ ∫ τ, ‖h (τ, u)‖ ∂μ₀) μ₀ :=
        (hmeas.comp measurable_swap).norm.aestronglyMeasurable.integral_prod_right'
      refine hdom.mono haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hslice : ∀ τ : ℝ, ‖h (τ, u)‖ ≤
          (Set.Ioi u).indicator (fun τ ↦ r * Real.exp (-(r * τ))) τ := by
        intro τ
        have hpos : 0 ≤ r * Real.exp (-(r * τ)) := mul_nonneg hr.le (Real.exp_pos _).le
        by_cases hlt : u < τ
        · have hmem : (τ, u) ∈ {q : ℝ × ℝ | q.2 < q.1} := hlt
          simp only [h, Set.indicator_of_mem hmem, Set.mem_Ioi, hlt, Set.indicator_of_mem,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos (survivalFun_nonneg μS u))]
          exact mul_le_of_le_one_right hpos (survivalFun_le_one μS u)
        · have hnmem : (τ, u) ∉ {q : ℝ × ℝ | q.2 < q.1} := hlt
          simp [h, hnmem, Set.mem_Ioi, hlt]
      have hdom_slice :
          Integrable ((Set.Ioi u).indicator (fun τ ↦ r * Real.exp (-(r * τ)))) μ₀ :=
        (integrableOn_mul_exp_neg (a := 0) hr).indicator (measurableSet_Ioi (a := u))
      have hint_slice : Integrable (fun τ ↦ ‖h (τ, u)‖) μ₀ := by
        refine Integrable.mono hdom_slice
          (hmeas.comp measurable_prodMk_right).norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun τ ↦ ?_)
        rw [Real.norm_eq_abs, abs_norm]
        exact (hslice τ).trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      calc ∫ τ in Set.Ioi (0 : ℝ), ‖h (τ, u)‖
          ≤ ∫ τ in Set.Ioi (0 : ℝ),
              (Set.Ioi u).indicator (fun τ ↦ r * Real.exp (-(r * τ))) τ :=
            integral_mono hint_slice hdom_slice hslice
        _ = Real.exp (-(r * u)) := by
            rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hu.le), integral_Ioi_mul_exp_neg hr u]
  have hLHS :
      ∫ p, h p ∂(μ₀.prod μ₀) =
        ∫ τ in Set.Ioi (0 : ℝ),
          r * Real.exp (-(r * τ)) * (∫ u in (0 : ℝ)..τ, survivalFun μS u) := by
    rw [integral_prod h hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hpt : (fun u ↦ h (τ, u)) =
        (Set.Iio τ).indicator (fun u ↦ r * Real.exp (-(r * τ)) * survivalFun μS u) := by
      ext u; by_cases hlt : u < τ <;> simp [h, Set.mem_Iio, hlt]
    rw [hpt, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio τ ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 τ := by
      ext u; simp [Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo, and_comm]
    rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le (Set.mem_Ioi.mp hτ).le]
  have hRHS :
      ∫ p, h p ∂(μ₀.prod μ₀) = (1 - serviceLaplace μS r) / r := by
    rw [integral_prod_symm h hint_prod]
    have houter :
        ∫ u in Set.Ioi (0 : ℝ), (∫ τ in Set.Ioi (0 : ℝ), h (τ, u)) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r * u)) * survivalFun μS u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hpt : (fun τ ↦ h (τ, u)) =
          (Set.Ioi u).indicator (fun τ ↦ r * Real.exp (-(r * τ)) * survivalFun μS u) := by
        ext τ; by_cases hlt : u < τ <;> simp [h, Set.mem_Ioi, hlt]
      rw [hpt, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp hu).le), integral_mul_const,
        integral_Ioi_mul_exp_neg hr u]
    have hint_e : IntegrableOn (fun u ↦ Real.exp (-(r * u))) (Set.Ioi (0 : ℝ)) volume :=
      ((integrableOn_mul_exp_neg (a := 0) hr).const_mul r⁻¹).congr
        (Filter.Eventually.of_forall fun u ↦ by field_simp [hr.ne'])
    have hint_es :
        IntegrableOn (fun u ↦ Real.exp (-(r * u)) * survivalFun μS u) (Set.Ioi (0 : ℝ)) volume := by
      refine Integrable.mono hint_e
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
          (antitone_survivalFun μS).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (survivalFun_nonneg μS u)),
        abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (survivalFun_le_one μS u)
    have hdiff :
        ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(r * u)) - Real.exp (-(r * u)) * survivalFun μS u) =
          r⁻¹ * serviceLaplace μS r := by
      have h1 := integral_exp_mul_one_sub_survivalFun hsupp hr
      have hmul :
          ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(r * u)) - Real.exp (-(r * u)) * survivalFun μS u) =
            r⁻¹ * ∫ u in Set.Ioi (0 : ℝ), r * Real.exp (-(r * u)) * (1 - survivalFun μS u) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        field_simp [hr.ne']
      rw [hmul, h1]
    rw [houter]
    rw [integral_sub hint_e hint_es] at hdiff
    have he0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r * u)) = r⁻¹ := by
      have h0 := integral_Ioi_mul_exp_neg hr 0
      simp only [mul_zero, neg_zero, Real.exp_zero, integral_const_mul] at h0
      exact eq_inv_of_mul_eq_one_right h0
    rw [he0] at hdiff
    have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r * u)) * survivalFun μS u =
        r⁻¹ - r⁻¹ * serviceLaplace μS r := by linarith
    rw [hval]
    field_simp [hr.ne']
  exact hLHS.symm.trans hRHS

private lemma serviceLaplace_lt_one_of_pos_integral_survivalFun {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hsupp : μS (Set.Iio 0) = 0) {r τStar : ℝ} (hr : 0 < r)
    (hτ : 0 < τStar) (hint_pos : 0 < ∫ t in (0 : ℝ)..τStar, survivalFun μS t) :
    serviceLaplace μS r < 1 := by
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) μS := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  have hle_ae : (fun s : ℝ ↦ Real.exp (-(r * s))) ≤ᵐ[μS] 1 := by
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
    rw [Pi.one_apply, Real.exp_le_one_iff]
    nlinarith
  have hle_one : serviceLaplace μS r ≤ 1 := by
    rw [serviceLaplace_apply]
    calc ∫ s, Real.exp (-(r * s)) ∂μS ≤ ∫ _, (1 : ℝ) ∂μS :=
          integral_mono_ae hint_exp (integrable_const 1) hle_ae
      _ = 1 := by simp
  refine hle_one.lt_of_ne fun heq ↦ ?_
  have heq' : ∫ s, Real.exp (-(r * s)) ∂μS = ∫ _, (1 : ℝ) ∂μS := by
    rw [← serviceLaplace_apply, heq, integral_const, probReal_univ, one_smul]
  have hae1 : (fun s : ℝ ↦ Real.exp (-(r * s))) =ᵐ[μS] 1 :=
    (integral_eq_iff_of_ae_le hint_exp (integrable_const 1) hle_ae).mp heq'
  have hae0 : ∀ᵐ s : ℝ ∂μS, s = 0 := by
    filter_upwards [ae_nonneg_of_Iio_zero hsupp, hae1] with s _ hexp
    have hexp0 : -(r * s) = 0 := Real.exp_injective (by simpa using hexp)
    exact (mul_eq_zero.mp (neg_eq_zero.mp hexp0)).resolve_left hr.ne'
  have hIoi0 : μS (Set.Ioi 0) = 0 := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {s : ℝ | ¬ s = 0} := fun s hs h0 ↦ (ne_of_gt hs) h0
    exact measure_mono_null hsub (ae_iff.mp hae0)
  have hzero : ∫ t in (0 : ℝ)..τStar, survivalFun μS t = 0 := by
    rw [intervalIntegral.integral_of_le hτ.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      measure_mono_null (Set.Ioi_subset_Ioi ht.1.le) hIoi0, ENNReal.toReal_zero]
  linarith

/-- **Dominance of optimal sharp resetting over Poissonian resetting (Pal & Reuveni)**:
for any Poisson resetting rate $r > 0$ with $\tilde{S}(r) > 0$, if $\tau^*$ globally minimizes
$\langle S_\tau \rangle$ over all $\tau > 0$ (with $\langle S_{\tau^*} \rangle \ge 0$), then
$\langle S_{\tau^*} \rangle \le \frac{1 - \tilde{S}(r)}{r \tilde{S}(r)}$. -/
theorem sharpRestartMean_le_poisson_formula {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τStar r : ℝ} (hr : 0 < r)
    (hlap : 0 < serviceLaplace μS r) (hm_nonneg : 0 ≤ sharpRestartMean μS τStar)
    (hmin : ∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS τStar ≤ sharpRestartMean μS τ) :
    sharpRestartMean μS τStar ≤ (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) := by
  set m : ℝ := sharpRestartMean μS τStar
  have hpt : ∀ τ ∈ Set.Ioi (0 : ℝ),
      r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ)) ≤
        r * Real.exp (-(r * τ)) * (∫ u in (0 : ℝ)..τ, survivalFun μS u) := by
    intro τ hτ
    have hexp : 0 ≤ r * Real.exp (-(r * τ)) := mul_nonneg hr.le (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left ?_ hexp
    rcases (survivalFun_le_one μS τ).eq_or_lt with hq1 | hqlt
    · rw [hq1, sub_self, mul_zero, intervalIntegral.integral_of_le (Set.mem_Ioi.mp hτ).le]
      exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ survivalFun_nonneg μS u
    · exact (le_div_iff₀ (sub_pos.mpr hqlt)).mp (hmin τ hτ hqlt)
  have hint_l :
      IntegrableOn (fun τ ↦ r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ)))
        (Set.Ioi (0 : ℝ)) volume := by
    have hm_l : Measurable (fun τ ↦ r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ))) :=
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)).mul
        (measurable_const.mul (measurable_const.sub (antitone_survivalFun μS).measurable))
    refine Integrable.mono ((integrableOn_mul_exp_neg (a := 0) hr).const_mul m)
      hm_l.aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hexp : 0 ≤ r * Real.exp (-(r * τ)) := mul_nonneg hr.le (Real.exp_pos _).le
    have h01 : 0 ≤ 1 - survivalFun μS τ := sub_nonneg.mpr (survivalFun_le_one μS τ)
    have hle1 : 1 - survivalFun μS τ ≤ 1 := sub_le_self 1 (survivalFun_nonneg μS τ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp (mul_nonneg hm_nonneg h01)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nonneg hexp)]
    calc r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ))
        ≤ r * Real.exp (-(r * τ)) * (m * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hm_nonneg) hexp
      _ = m * (r * Real.exp (-(r * τ))) := by ring
  have hint_r :
      IntegrableOn (fun τ ↦ r * Real.exp (-(r * τ)) * (∫ u in (0 : ℝ)..τ, survivalFun μS u))
        (Set.Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun τ ↦ (r * τ) * Real.exp (-(r * τ))) (Set.Ioi (0 : ℝ)) volume := by
      have hanti : ∀ τ : ℝ,
          HasDerivAt (fun t ↦ -(t + r⁻¹) * Real.exp (-(r * t)))
            ((r * τ) * Real.exp (-(r * τ))) τ := by
        intro τ
        have h1 : HasDerivAt (fun t ↦ -(t + r⁻¹)) (-1) τ := by
          simpa [Pi.neg_def] using ((hasDerivAt_id τ).add_const r⁻¹).neg
        have h2 : HasDerivAt (fun t ↦ Real.exp (-(r * t))) (Real.exp (-(r * τ)) * (-r)) τ := by
          have h2' : HasDerivAt (fun t ↦ -(r * t)) (-r) τ := by
            simpa [Pi.neg_def] using ((hasDerivAt_id τ).const_mul r).neg
          simpa using h2'.exp
        convert h1.mul h2 using 1
        field_simp [hr.ne']
        ring
      have hlim : Tendsto (fun t ↦ -(t + r⁻¹) * Real.exp (-(r * t))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ -(t * Real.exp (-(r * t)))) atTop (𝓝 0) := by
          have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hcomp : Tendsto (fun t ↦ (r * t) ^ 1 * Real.exp (-(r * t))) atTop (𝓝 0) :=
            hpow.comp (tendsto_id.const_mul_atTop hr)
          have hmul : Tendsto (fun t ↦ -r⁻¹ * ((r * t) ^ 1 * Real.exp (-(r * t)))) atTop (𝓝 0) := by
            simpa using hcomp.const_mul (-r⁻¹)
          refine hmul.congr fun t ↦ ?_
          field_simp [hr.ne']
        have h2 : Tendsto (fun t ↦ -(r⁻¹ * Real.exp (-(r * t)))) atTop (𝓝 0) := by
          simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hr)).const_mul (-r⁻¹))
        simpa [add_mul, neg_mul, add_comm] using h1.add h2
      exact integrableOn_Ioi_deriv_of_nonneg
        (hanti 0).continuousAt.continuousWithinAt (fun τ _ ↦ hanti τ)
        (fun τ hτ ↦ mul_nonneg (mul_nonneg hr.le (Set.mem_Ioi.mp hτ).le) (Real.exp_pos _).le)
        hlim
    have hcont_int : Continuous (fun τ ↦ ∫ u in (0 : ℝ)..τ, survivalFun μS u) :=
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ (antitone_survivalFun μS).intervalIntegrable) 0
    refine Integrable.mono hdom ?_ ?_
    · exact ((measurable_const.mul
        (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg)).aestronglyMeasurable.mul
        hcont_int.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 ≤ τ := (Set.mem_Ioi.mp hτ).le
      have hexp : 0 ≤ r * Real.exp (-(r * τ)) := mul_nonneg hr.le (Real.exp_pos _).le
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..τ, survivalFun μS u := by
        rw [intervalIntegral.integral_of_le hτ0]
        exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ survivalFun_nonneg μS u
      have hint_le : ∫ u in (0 : ℝ)..τ, survivalFun μS u ≤ τ := by
        rw [intervalIntegral.integral_of_le hτ0]
        calc ∫ u in Set.Ioc 0 τ, survivalFun μS u
            ≤ ∫ _ in Set.Ioc 0 τ, (1 : ℝ) :=
              setIntegral_mono_on (integrableOn_survivalFun_Ioc μS 0 τ)
                (integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦ survivalFun_le_one μS u
          _ = τ := by simp [Real.volume_real_Ioc, max_eq_left hτ0]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp hint_nn),
        abs_of_nonneg (mul_nonneg (mul_nonneg hr.le hτ0) (Real.exp_pos _).le)]
      calc r * Real.exp (-(r * τ)) * (∫ u in (0 : ℝ)..τ, survivalFun μS u)
          ≤ r * Real.exp (-(r * τ)) * τ := mul_le_mul_of_nonneg_left hint_le hexp
        _ = (r * τ) * Real.exp (-(r * τ)) := by ring
  have hineq := setIntegral_mono_on hint_l hint_r measurableSet_Ioi hpt
  have hl_eq :
      ∫ τ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ)) =
        m * serviceLaplace μS r := by
    have hrew :
        (fun τ ↦ r * Real.exp (-(r * τ)) * (m * (1 - survivalFun μS τ))) =
          fun τ ↦ m * (r * Real.exp (-(r * τ)) * (1 - survivalFun μS τ)) := by
      ext τ; ring
    rw [hrew, integral_const_mul, integral_exp_mul_one_sub_survivalFun hsupp hr]
  rw [hl_eq, integral_exp_mul_integral_survivalFun hsupp hr] at hineq
  rw [le_div_iff₀ (mul_pos hr hlap)]
  have hmul : (m * serviceLaplace μS r) * r ≤ ((1 - serviceLaplace μS r) / r) * r :=
    mul_le_mul_of_nonneg_right hineq hr.le
  rw [div_mul_cancel₀ _ hr.ne'] at hmul
  linarith

/-- **Mean service-time dominance of optimal sharp resetting over Poissonian resetting
(Pal & Reuveni)**: for any $r > 0$ with $\tilde{S}(r) > 0$, if $\tau^* > 0$ globally minimizes
$\langle S_\tau \rangle$ over all $\tau > 0$, then
$\langle S_{\tau^*} \rangle \le \langle S_r \rangle$. -/
theorem sharpRestartMean_le_poissonRestartMean {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {τStar r : ℝ} (hτ : 0 < τStar) (hr : 0 < r)
    (hlap : 0 < serviceLaplace μS r)
    (hmin : ∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS τStar ≤ sharpRestartMean μS τ) :
    sharpRestartMean μS τStar ≤ poissonRestartMean μS r := by
  rw [poissonRestartMean_def]
  exact sharpRestartMean_le_poisson_formula hsupp hr hlap (sharpRestartMean_nonneg μS hτ.le) hmin

/-- **Queue-length dominance of optimal sharp resetting over optimal Poissonian resetting
(Eq. `\eqref{PK-N-tau-opt-2}`)**: when $\tau^* > 0$ globally minimizes $\langle S_\tau \rangle$
over $\tau > 0$ and $r^* > 0$ is a stationary rate of $\langle S_r \rangle$ with $\rho_{r^*} < 1$,
$\langle N_{\tau^*} \rangle \le \frac{\rho_{\tau^*}}{1 - \rho_{\tau^*}} \le
\frac{\rho_{r^*}}{1 - \rho_{r^*}} = \langle N_{r^*} \rangle$. -/
theorem sharpRestartMeanQueueLength_le_poisson {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam τStar rStar : ℝ} (hlam : 0 ≤ lam)
    (hτ : 0 < τStar) (hr : 0 < rStar) (hq : survivalFun μS τStar < 1)
    (hint_pos : 0 < ∫ t in (0 : ℝ)..τStar, survivalFun μS t)
    (hstat : deriv (poissonRestartMean μS) rStar = 0)
    (hrho1 : lam * poissonRestartMean μS rStar < 1)
    (hmin : ∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS τStar ≤ sharpRestartMean μS τ) :
    sharpRestartMeanQueueLength lam μS τStar ≤ poissonRestartMeanQueueLength lam μS rStar := by
  have hL0 : 0 < serviceLaplace μS rStar := serviceLaplace_pos hsupp hr.le
  have hL1 : serviceLaplace μS rStar < 1 :=
    serviceLaplace_lt_one_of_pos_integral_survivalFun hsupp hr hτ hint_pos
  have hstat_eq : serviceLaplace μS rStar ^ 2 - serviceLaplace μS rStar -
      rStar * deriv (serviceLaplace μS) rStar = 0 :=
    (poissonRestart_stationary_iff hsupp hr hL0.ne').mp hstat
  have hN_poiss : poissonRestartMeanQueueLength lam μS rStar =
      (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) :=
    poissonRestartMeanQueueLength_eq_mm1_of_stationary lam hr hL0 hL1 hstat_eq
  have hcv : sharpRestartCoeffVarSq μS τStar ≤ 1 :=
    sharpRestart_coeffVarSq_le_one_of_isMinOn hτ hq hint_pos (fun t ht hqt ↦ hmin t ht.1 hqt)
  have hm_nonneg : 0 ≤ sharpRestartMean μS τStar := sharpRestartMean_nonneg μS hτ.le
  have hm_le : sharpRestartMean μS τStar ≤ poissonRestartMean μS rStar :=
    sharpRestartMean_le_poissonRestartMean hsupp hτ hr hL0 hmin
  have hrho_tau_le : lam * sharpRestartMean μS τStar ≤ lam * poissonRestartMean μS rStar :=
    mul_le_mul_of_nonneg_left hm_le hlam
  have hrho_tau1 : lam * sharpRestartMean μS τStar < 1 := hrho_tau_le.trans_lt hrho1
  calc sharpRestartMeanQueueLength lam μS τStar
      ≤ (lam * sharpRestartMean μS τStar) / (1 - lam * sharpRestartMean μS τStar) :=
        sharpRestartMeanQueueLength_le_mm1 hrho_tau1 hcv
    _ ≤ (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) := by
        have h1 : 0 < 1 - lam * sharpRestartMean μS τStar := sub_pos.mpr hrho_tau1
        have h2 : 0 < 1 - lam * poissonRestartMean μS rStar := sub_pos.mpr hrho1
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    _ = poissonRestartMeanQueueLength lam μS rStar := hN_poiss.symm

/-! ### 5. Kingman's $G/G/1$ Heavy-Traffic Approximation under Service Resetting -/

/-- Variance under sharp resetting is nonnegative for any `μS` and `0 ≤ τ`. -/
lemma sharpRestartVar_nonneg (μS : Measure ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ sharpRestartVar μS τ := by
  by_cases hq1 : survivalFun μS τ = 1
  · rw [sharpRestartVar_def, sharpRestartSecondMoment_def, sharpRestartMean_def, hq1]
    simp
  have h1q : 0 < 1 - survivalFun μS τ := sub_pos.mpr ((survivalFun_le_one μS τ).lt_of_ne hq1)
  set q : ℝ := survivalFun μS τ
  set I₁ : ℝ := ∫ t in (0 : ℝ)..τ, survivalFun μS t
  set I₂ : ℝ := ∫ t in (0 : ℝ)..τ, t * survivalFun μS t
  have hI₁0 : 0 ≤ I₁ := by
    rw [show I₁ = ∫ t in (0 : ℝ)..τ, survivalFun μS t from rfl, intervalIntegral.integral_of_le hτ]
    exact setIntegral_nonneg measurableSet_Ioc fun t _ ↦ survivalFun_nonneg μS t
  have hI₁τ : I₁ ≤ τ := by
    rw [show I₁ = ∫ t in (0 : ℝ)..τ, survivalFun μS t from rfl, intervalIntegral.integral_of_le hτ]
    calc ∫ t in Set.Ioc 0 τ, survivalFun μS t
        ≤ ∫ _ in Set.Ioc 0 τ, (1 : ℝ) :=
          setIntegral_mono_on (integrableOn_survivalFun_Ioc μS 0 τ)
            (integrableOn_const (by simp)) measurableSet_Ioc fun t _ ↦ survivalFun_le_one μS t
      _ = τ := by simp [Real.volume_real_Ioc, max_eq_left hτ]
  have h2I₂ : I₁ ^ 2 ≤ 2 * I₂ := by
    let ind : ℝ → ℝ := (Set.Ioc 0 I₁).indicator (fun _ ↦ (1 : ℝ))
    have hpt : ∀ t ∈ Set.Ioc 0 τ, 0 ≤ (t - I₁) * (survivalFun μS t - ind t) := by
      intro t ht
      by_cases htI : t ≤ I₁
      · have hmem : t ∈ Set.Ioc 0 I₁ := ⟨ht.1, htI⟩
        simp only [ind, Set.indicator_of_mem hmem]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htI)
          (sub_nonpos.mpr (survivalFun_le_one μS t))
      · have hnmem : t ∉ Set.Ioc 0 I₁ := fun h ↦ htI h.2
        simp only [ind, Set.indicator_of_notMem hnmem, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge htI)) (survivalFun_nonneg μS t)
    have hint_t : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioc 0 τ) volume :=
      continuous_id.integrableOn_Ioc
    have hint_q : IntegrableOn (survivalFun μS) (Set.Ioc 0 τ) volume :=
      integrableOn_survivalFun_Ioc μS 0 τ
    have hint_tq : IntegrableOn (fun t ↦ t * survivalFun μS t) (Set.Ioc 0 τ) volume := by
      refine Integrable.of_bound
        ((measurable_id.mul (antitone_survivalFun μS).measurable).aestronglyMeasurable) τ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (survivalFun_nonneg μS t))]
      exact (mul_le_of_le_one_right ht.1.le (survivalFun_le_one μS t)).trans ht.2
    have hint_ind : IntegrableOn ind (Set.Ioc 0 τ) volume :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioc
    have hint_tind : IntegrableOn (fun t ↦ t * ind t) (Set.Ioc 0 τ) volume := by
      refine (hint_t.indicator (measurableSet_Ioc (a := 0) (b := I₁))).congr_fun
        ?_ measurableSet_Ioc
      intro t _
      by_cases ht : t ∈ Set.Ioc 0 I₁ <;> simp [ind, ht]
    have hnonneg : 0 ≤ ∫ t in Set.Ioc 0 τ,
        ((t * survivalFun μS t - t * ind t) - (I₁ * survivalFun μS t - I₁ * ind t)) := by
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have h := hpt t ht
      linarith [show (t - I₁) * (survivalFun μS t - ind t) =
        (t * survivalFun μS t - t * ind t) - (I₁ * survivalFun μS t - I₁ * ind t) by ring]
    have hsub1 := integral_sub (hint_tq.sub hint_tind)
      ((hint_q.const_mul I₁).sub (hint_ind.const_mul I₁))
    have hsub2 := integral_sub hint_tq hint_tind
    have hsub3 := integral_sub (hint_q.const_mul I₁) (hint_ind.const_mul I₁)
    have hmul1 : ∫ t in Set.Ioc 0 τ, I₁ * survivalFun μS t =
        I₁ * ∫ t in Set.Ioc 0 τ, survivalFun μS t := integral_const_mul I₁ _
    have hmul2 : ∫ t in Set.Ioc 0 τ, I₁ * ind t =
        I₁ * ∫ t in Set.Ioc 0 τ, ind t := integral_const_mul I₁ _
    have hnonneg' :
        0 ≤ (∫ t in Set.Ioc 0 τ, t * survivalFun μS t) - (∫ t in Set.Ioc 0 τ, t * ind t) -
          (I₁ * (∫ t in Set.Ioc 0 τ, survivalFun μS t) - I₁ * ∫ t in Set.Ioc 0 τ, ind t) := by
      change 0 ≤ ∫ t in Set.Ioc 0 τ,
        (((fun x ↦ x * survivalFun μS x) - fun x ↦ x * ind x) -
          ((fun x ↦ I₁ * survivalFun μS x) - fun x ↦ I₁ * ind x)) t at hnonneg
      simp only [Pi.sub_apply] at hsub1 hnonneg
      linarith
    have hind_int : ∫ t in Set.Ioc 0 τ, ind t = I₁ := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hI₁τ), setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hI₁0), smul_eq_mul, mul_one, sub_zero]
    have htind_int : ∫ t in Set.Ioc 0 τ, t * ind t = I₁ ^ 2 / 2 := by
      have hpt' : (fun t ↦ t * ind t) = (Set.Ioc 0 I₁).indicator (fun t ↦ t) := by
        ext t; by_cases ht : t ∈ Set.Ioc 0 I₁ <;> simp [ind, ht]
      rw [hpt', integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hI₁τ),
        ← intervalIntegral.integral_of_le hI₁0, integral_id]
      ring
    rw [hind_int, htind_int, ← intervalIntegral.integral_of_le hτ,
      ← intervalIntegral.integral_of_le hτ] at hnonneg'
    change 0 ≤ (I₂ - I₁ ^ 2 / 2) - (I₁ * I₁ - I₁ * I₁) at hnonneg'
    linarith
  have hq0 : 0 ≤ q := survivalFun_nonneg μS τ
  have hnum : I₁ ^ 2 ≤ 2 * (1 - q) * I₂ + 2 * τ * q * I₁ := by
    have h1 : (1 - q) * I₁ ^ 2 ≤ (1 - q) * (2 * I₂) := mul_le_mul_of_nonneg_left h2I₂ h1q.le
    have hI_sq : I₁ ^ 2 ≤ (2 * τ) * I₁ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hI₁0
    have h2 : q * I₁ ^ 2 ≤ 2 * τ * q * I₁ := by
      calc q * I₁ ^ 2 ≤ q * ((2 * τ) * I₁) := mul_le_mul_of_nonneg_left hI_sq hq0
        _ = 2 * τ * q * I₁ := by ring
    linarith
  rw [sharpRestartVar_def, sharpRestartSecondMoment_def, sharpRestartMean_def, div_pow,
    sub_nonneg, div_le_div_iff_of_pos_right (sq_pos_of_pos h1q)]
  exact hnum

/-- Squared coefficient of variation under sharp resetting is nonnegative for any `μS` and
`0 ≤ τ`. -/
lemma sharpRestartCoeffVarSq_nonneg (μS : Measure ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 ≤ sharpRestartCoeffVarSq μS τ :=
  div_nonneg (sharpRestartVar_nonneg μS hτ) (sq_nonneg _)

/-- **Kingman's $G/G/1$ waiting-time reduction under optimal Poissonian resetting (Section 7)**:
for a $G/G/1$ queue with arrival rate $\lambda > 0$, arrival squared coefficient of variation
$c_a^2 \ge 0$, high service variability $CV^2 > 1$, and subcritical traffic
$\lambda \langle S \rangle < 1$, optimal Poissonian resetting at $r^* > 0$ strictly reduces
Kingman's waiting-time approximation `ProbabilityTheory.kingmanWaitingApprox`. -/
theorem kingmanWaitingApprox_lt_of_poisson_resetting {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam caSq rStar : ℝ} (hlam : 0 < lam) (hca : 0 ≤ caSq)
    (hr : 0 < rStar) (hmin : IsMinOn (poissonRestartMean μS) (Set.Ioi 0) rStar)
    (hL1 : serviceLaplace μS rStar < 1) (hS2 : MemLp id 2 μS)
    (hmean : 0 < ∫ s, s ∂μS) (hrho1 : lam * ∫ s, s ∂μS < 1) (hcv : 1 < coeffVarSq μS) :
    kingmanWaitingApprox (lam * poissonRestartMean μS rStar) caSq
      (poissonRestartCoeffVarSq μS rStar) (poissonRestartMean μS rStar) <
      kingmanWaitingApprox (lam * ∫ s, s ∂μS) caSq (coeffVarSq μS) (∫ s, s ∂μS) := by
  have hL0 : 0 < serviceLaplace μS rStar := serviceLaplace_pos hsupp hr.le
  have hloc : IsLocalMin (poissonRestartMean μS) rStar := hmin.isLocalMin (Ioi_mem_nhds hr)
  have hstat : serviceLaplace μS rStar ^ 2 - serviceLaplace μS rStar -
      rStar * deriv (serviceLaplace μS) rStar = 0 :=
    (poissonRestart_stationary_iff hsupp hr hL0.ne').mp hloc.deriv_eq_zero
  have hcv_r : poissonRestartCoeffVarSq μS rStar = 1 :=
    poissonRestart_coeffVarSq_eq_one_of_stationary hr hL0 hL1 hstat
  have hm0 : 0 ≤ poissonRestartMean μS rStar := by
    rw [poissonRestartMean_def]; exact (div_pos (sub_pos.mpr hL1) (mul_pos hr hL0)).le
  have hmL : poissonRestartMean μS rStar < ∫ s, s ∂μS := by
    rcases exists_poissonRestartMean_lt_of_one_lt_coeffVarSq hsupp hS2 hmean hcv with
      ⟨r₀, hr₀, hlt⟩
    let r₁ : ℝ := min (r₀ / 2) (rStar / 2)
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hr)
    have hr₁_lt : poissonRestartMean μS r₁ < ∫ s, s ∂μS :=
      hlt r₁ ⟨hr₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)⟩
    exact (hmin hr₁_pos).trans_lt hr₁_lt
  rw [hcv_r, kingmanWaitingApprox_def, kingmanWaitingApprox_def]
  have hrhoP0 : 0 ≤ lam * poissonRestartMean μS rStar := mul_nonneg hlam.le hm0
  have hrhoP_lt : lam * poissonRestartMean μS rStar < lam * ∫ s, s ∂μS :=
    mul_lt_mul_of_pos_left hmL hlam
  have hrhoP1 : lam * poissonRestartMean μS rStar < 1 := hrhoP_lt.trans hrho1
  have h1P : 0 < 1 - lam * poissonRestartMean μS rStar := sub_pos.mpr hrhoP1
  have h1L : 0 < 1 - lam * ∫ s, s ∂μS := sub_pos.mpr hrho1
  have hfrac_lt :
      (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) <
        (lam * ∫ s, s ∂μS) / (1 - lam * ∫ s, s ∂μS) := by
    rw [div_lt_div_iff₀ h1P h1L]
    nlinarith
  have hvar_pos : 0 < (caSq + 1) / 2 := by linarith
  have hvar_lt : (caSq + 1) / 2 < (caSq + coeffVarSq μS) / 2 := by linarith
  have hfirst_lt :
      (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) *
          ((caSq + 1) / 2) <
        (lam * ∫ s, s ∂μS) / (1 - lam * ∫ s, s ∂μS) * ((caSq + coeffVarSq μS) / 2) :=
    mul_lt_mul'' hfrac_lt hvar_lt (div_nonneg hrhoP0 h1P.le) hvar_pos.le
  exact mul_lt_mul'' hfirst_lt hmL (mul_nonneg (div_nonneg hrhoP0 h1P.le) hvar_pos.le) hm0

/-- **Kingman's $G/G/1$ waiting-time comparison between optimal sharp and Poissonian resetting
(Section 7)**: replacing optimal Poissonian resetting at $r^*$ by optimal sharp resetting at
$\tau^*$ further reduces or matches Kingman's waiting-time approximation. -/
theorem kingmanWaitingApprox_le_of_sharp_resetting {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam caSq τStar rStar : ℝ} (hlam : 0 ≤ lam)
    (hca : 0 ≤ caSq) (hτ : 0 < τStar) (hr : 0 < rStar) (hq : survivalFun μS τStar < 1)
    (hint_pos : 0 < ∫ t in (0 : ℝ)..τStar, survivalFun μS t)
    (hstat : deriv (poissonRestartMean μS) rStar = 0)
    (hrho1 : lam * poissonRestartMean μS rStar < 1)
    (hmin : ∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS τStar ≤ sharpRestartMean μS τ) :
    kingmanWaitingApprox (lam * sharpRestartMean μS τStar) caSq
      (sharpRestartCoeffVarSq μS τStar) (sharpRestartMean μS τStar) ≤
      kingmanWaitingApprox (lam * poissonRestartMean μS rStar) caSq
        (poissonRestartCoeffVarSq μS rStar) (poissonRestartMean μS rStar) := by
  have hL0 : 0 < serviceLaplace μS rStar := serviceLaplace_pos hsupp hr.le
  have hL1 : serviceLaplace μS rStar < 1 :=
    serviceLaplace_lt_one_of_pos_integral_survivalFun hsupp hr hτ hint_pos
  have hstat_eq : serviceLaplace μS rStar ^ 2 - serviceLaplace μS rStar -
      rStar * deriv (serviceLaplace μS) rStar = 0 :=
    (poissonRestart_stationary_iff hsupp hr hL0.ne').mp hstat
  have hcv_r : poissonRestartCoeffVarSq μS rStar = 1 :=
    poissonRestart_coeffVarSq_eq_one_of_stationary hr hL0 hL1 hstat_eq
  have hm0 : 0 ≤ sharpRestartMean μS τStar := sharpRestartMean_nonneg μS hτ.le
  have hcv0 : 0 ≤ sharpRestartCoeffVarSq μS τStar := sharpRestartCoeffVarSq_nonneg μS hτ.le
  have hcv1 : sharpRestartCoeffVarSq μS τStar ≤ 1 :=
    sharpRestart_coeffVarSq_le_one_of_isMinOn hτ hq hint_pos (fun t ht hqt ↦ hmin t ht.1 hqt)
  have hm_le : sharpRestartMean μS τStar ≤ poissonRestartMean μS rStar :=
    sharpRestartMean_le_poissonRestartMean hsupp hτ hr hL0 hmin
  rw [hcv_r, kingmanWaitingApprox_def, kingmanWaitingApprox_def]
  have hrhoS0 : 0 ≤ lam * sharpRestartMean μS τStar := mul_nonneg hlam hm0
  have hrhoS_le : lam * sharpRestartMean μS τStar ≤ lam * poissonRestartMean μS rStar :=
    mul_le_mul_of_nonneg_left hm_le hlam
  have hrhoS1 : lam * sharpRestartMean μS τStar < 1 := hrhoS_le.trans_lt hrho1
  have h1S : 0 < 1 - lam * sharpRestartMean μS τStar := sub_pos.mpr hrhoS1
  have h1P : 0 < 1 - lam * poissonRestartMean μS rStar := sub_pos.mpr hrho1
  have hfrac_le :
      (lam * sharpRestartMean μS τStar) / (1 - lam * sharpRestartMean μS τStar) ≤
        (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) := by
    rw [div_le_div_iff₀ h1S h1P]
    nlinarith
  have hvar_nn : 0 ≤ (caSq + sharpRestartCoeffVarSq μS τStar) / 2 := by linarith
  have hvar_le : (caSq + sharpRestartCoeffVarSq μS τStar) / 2 ≤ (caSq + 1) / 2 := by linarith
  have hfirst_le :
      (lam * sharpRestartMean μS τStar) / (1 - lam * sharpRestartMean μS τStar) *
          ((caSq + sharpRestartCoeffVarSq μS τStar) / 2) ≤
        (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) *
          ((caSq + 1) / 2) :=
    mul_le_mul hfrac_le hvar_le hvar_nn
      (div_nonneg (mul_nonneg hlam (hm0.trans hm_le)) h1P.le)
  exact mul_le_mul hfirst_le hm_le hm0
    (mul_nonneg (div_nonneg (mul_nonneg hlam (hm0.trans hm_le)) h1P.le) (by linarith))

end Papers.arxiv_2111_02097
