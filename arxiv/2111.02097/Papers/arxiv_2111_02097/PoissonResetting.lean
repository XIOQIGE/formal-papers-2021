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

public import Papers.arxiv_2111_02097.GeneralRestart

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# $M/G/1$ Queues with Poissonian Service Resetting

Formalizes Section 4 (``) and Appendix A.1 (``) of
Bonomo, Pal, and Reuveni (`arXiv:2111.02097v1`), covering:

1. **Exponential resetting product-measure identities**: $\Pr(S < R) = \tilde{S}(r)$,
   $\langle \min(S, R) \rangle$, $\tilde{S}'(r)$, $\langle \min(S, R)^2 \rangle$, and
   $\mathbb{E}[R \mathbf{1}_{\{R \le S\}}]$.
2. **Moments and queue length under Poissonian resetting**:
   $\langle S_r \rangle = \frac{1 - \tilde{S}(r)}{r \tilde{S}(r)}$,
   $\langle S_r^2 \rangle = \frac{2(r \tilde{S}'(r) - \tilde{S}(r) + 1)}{r^2 \tilde{S}(r)^2}$,
   and $\langle N_r \rangle$, bridged directly to `IsRestartRenewal`.
3. **Small-rate asymptotic expansion**:
   $\lim_{r \to 0^+} \frac{\langle S_r \rangle - \langle S \rangle}{r} =
   -\frac{\langle S \rangle^2}{2}(CV^2 - 1)$ and mean service-time reduction iff $CV^2 > 1$
   (with strict increase when $CV^2 < 1$).
4. **Universal optimality relation $CV_{r^*} = 1$ and queue-length reduction**: stationarity
   condition $\tilde{S}(r)^2 - \tilde{S}(r) - r \tilde{S}'(r) = 0$, $CV_r^2 = 1$, collapse of
   $\langle N_r \rangle$ to the $M/M/1$ queue length, and end-to-end
   $\langle N_{r^*} \rangle < \langle N \rangle$ from global minimality of $r^*$.

## Source correspondence

Corresponds to Section 4 (``, Eqs. `\eqref{mean under restart}`–
`\eqref{Nr* optimality}`) and Appendix A.1 (``, Eqs. `\eqref{Poissonian density}`–
`\eqref{Rmin Poiss}`) of `arXivSubmission.tex`
(`arXiv:2111.02097v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2111_02097

/-! ### 1. Exponential Resetting Product-Measure Identities -/

private lemma ae_nonneg_of_Iio_null {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
  exact hsupp

private lemma integrable_exp_neg_mul {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun s : ℝ ↦ Real.exp (-(r * s))) μS := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

private lemma mul_exp_neg_mul_le_inv {r s : ℝ} (hr : 0 < r) :
    s * Real.exp (-(r * s)) ≤ r⁻¹ := by
  have hadd : r * s ≤ Real.exp (r * s) := by linarith [Real.add_one_le_exp (r * s)]
  have hmul : (r * s) * Real.exp (-(r * s)) ≤ 1 := by
    rw [Real.exp_neg]
    calc (r * s) * (Real.exp (r * s))⁻¹ ≤ Real.exp (r * s) * (Real.exp (r * s))⁻¹ :=
          mul_le_mul_of_nonneg_right hadd (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  calc s * Real.exp (-(r * s)) = r⁻¹ * ((r * s) * Real.exp (-(r * s))) := by field_simp [hr.ne']
    _ ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr.le)
    _ = r⁻¹ := mul_one _

private lemma integrable_mul_exp_neg_mul {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s : ℝ ↦ s * Real.exp (-(r * s))) μS := by
  refine Integrable.of_bound (by fun_prop) r⁻¹ ?_
  filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
  exact mul_exp_neg_mul_le_inv hr

private lemma integrable_id_expMeasure' {r : ℝ} (hr : 0 < r) :
    Integrable id (expMeasure r) :=
  (by simpa using integrable_pow_expMeasure hr 1 : Integrable (fun x : ℝ ↦ x) (expMeasure r))

private lemma hasDerivAt_exp_neg_const_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t))) (Real.exp (-(r * x)) * (-r)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) x := by
    simpa using ((hasDerivAt_id x).const_mul r).fun_neg
  exact hd.exp

private lemma hasDerivAt_exp_neg_mul_const (s x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * s))) (Real.exp (-(x * s)) * (-s)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ -(t * s)) (-s) x := by
    simpa using ((hasDerivAt_id x).mul_const s).fun_neg
  exact hd.exp

private lemma setIntegral_Ioi_exp_density {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y in Set.Ioi s, r * Real.exp (-(r * y)) = Real.exp (-(r * s)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  calc ∫ y in Set.Ioi s, r * Real.exp (-(r * y))
      = ∫ y in Set.Ioi (0 : ℝ) ∩ Set.Ioi s, r * Real.exp (-(r * y)) := by
        rw [Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi hs)]
    _ = ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi s).indicator (fun y ↦ r * Real.exp (-(r * y))) y :=
        (setIntegral_indicator measurableSet_Ioi).symm
    _ = ∫ y in Set.Ioi (0 : ℝ),
          (r * Real.exp (-(r * y))) • (Set.Ioi s).indicator (1 : ℝ → ℝ) y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        by_cases hy : y ∈ Set.Ioi s <;> simp [hy, smul_eq_mul]
    _ = ∫ y, (Set.Ioi s).indicator (1 : ℝ → ℝ) y ∂(expMeasure r) :=
        (integral_expMeasure_eq_integral_Ioi hr _).symm
    _ = Real.exp (-(r * s)) := by
        rw [integral_indicator_one measurableSet_Ioi, measureReal_Ioi_expMeasure hr s,
          ite_eq_left_iff.mpr fun h ↦ absurd hs h]

private lemma setIntegral_Ioc_mul_exp_density {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y in Set.Ioc (0 : ℝ) s, r * y * Real.exp (-(r * y)) =
      1 / r - (s + 1 / r) * Real.exp (-(r * s)) := by
  rw [← intervalIntegral.integral_of_le hs]
  have hderiv : ∀ y ∈ Set.uIcc 0 s,
      HasDerivAt (fun t ↦ -(t + 1 / r) * Real.exp (-(r * t)))
        (r * y * Real.exp (-(r * y))) y := fun y _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t + 1 / r)) (-1) y :=
      ((hasDerivAt_id y).add_const (1 / r)).fun_neg
    refine (hd1.mul (hasDerivAt_exp_neg_const_mul r y)).congr_deriv ?_
    field_simp [hr.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  simp only [zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]; ring

private lemma integrable_prod_of_le_snd_pow {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {r : ℝ} (hr : 0 < r) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (μS.prod (expMeasure r)))
    (hf_bound : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 < p.2 → ‖f p‖ ≤ p.2 ^ n) :
    Integrable f (μS.prod (expMeasure r)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine ((integrable_pow_expMeasure hr n).comp_snd (μ := μS)).mono' hf_meas ?_
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (expMeasure r)), 0 < p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_pos_expMeasure r)
  filter_upwards [hae2, hf_bound] with p hp2 hb
  exact hb hp2

/-- Positivity of the service-time Laplace transform $\tilde{S}(r) > 0$. -/
theorem serviceLaplace_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 ≤ r) :
    0 < serviceLaplace μS r := by
  rw [serviceLaplace_apply, integral_pos_iff_support_of_nonneg (fun s ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul hsupp hr)]
  have hsup : Function.support (fun s : ℝ ↦ Real.exp (-(r * s))) = Set.univ := by
    ext s; simp [ne_of_gt (Real.exp_pos _)]
  rw [hsup, measure_univ]
  exact zero_lt_one

/-- Upper bound $\tilde{S}(r) \le 1$ for any nonnegative service-time law and $r \ge 0$. -/
theorem serviceLaplace_le_one {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 ≤ r) :
    serviceLaplace μS r ≤ 1 := by
  rw [serviceLaplace_apply]
  have hle : (fun s : ℝ ↦ Real.exp (-(r * s))) ≤ᵐ[μS] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    rw [Real.exp_le_one_iff]; nlinarith
  calc ∫ s, Real.exp (-(r * s)) ∂μS ≤ ∫ _ : ℝ, (1 : ℝ) ∂μS :=
        integral_mono_ae (integrable_exp_neg_mul hsupp hr) (integrable_const 1) hle
    _ = 1 := by simp

private lemma integral_min_expMeasure_slice {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y, min s y ∂(expMeasure r) = (1 - Real.exp (-(r * s))) / r := by
  rw [integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * y))) • min s y =
      (∫ y in Set.Ioc (0 : ℝ) s, r * y * Real.exp (-(r * y))) +
        ∫ y in Set.Ioi s, s * (r * Real.exp (-(r * y))) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s :=
      (Set.Ioc_union_Ioi_eq_Ioi hs).symm
    have hint_all : IntegrableOn (fun y ↦ (r * Real.exp (-(r * y))) • min s y) (Set.Ioi 0) := by
      rw [← integrable_expMeasure_iff_integrableOn_Ioi hr]
      refine (integrable_id_expMeasure' hr).mono' (by fun_prop) ?_
      filter_upwards [ae_pos_expMeasure r] with y hy
      rw [Real.norm_of_nonneg (le_min hs hy.le)]
      exact min_le_right s y
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi hs))]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [smul_eq_mul, min_eq_right hy.2]; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [smul_eq_mul, min_eq_left (Set.mem_Ioi.mp hy).le]; ring
  have hIoi : ∫ y in Set.Ioi s, s * (r * Real.exp (-(r * y))) = s * Real.exp (-(r * s)) := by
    rw [integral_const_mul, setIntegral_Ioi_exp_density hr hs]
  rw [hcongr, setIntegral_Ioc_mul_exp_density hr hs, hIoi]; field_simp [hr.ne']; ring

/-- **Completion probability before Poissonian restart (Eq. `\eqref{Prob SR Poiss}`)**:
$\Pr(S < R) = \tilde{S}(r)$. -/
theorem prod_prob_lt_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2} = serviceLaplace μS r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_fst measurable_snd
  have hint : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) (μS.prod (expMeasure r)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ E <;> simp [hp]
  rw [← integral_indicator_one hE, MeasureTheory.integral_prod _ hint, serviceLaplace_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
  have hslice : (fun y : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ) (s, y)) =
      (Set.Ioi s).indicator (1 : ℝ → ℝ) := by
    ext y; by_cases hy : s < y <;> simp [E, hy]
  rw [hslice, integral_indicator_one measurableSet_Ioi, measureReal_Ioi_expMeasure hr s,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- **Mean truncated service time under Poissonian restart (Eq. `\eqref{mean min Poiss}`)**:
$\langle \min(S, R) \rangle = \frac{1 - \tilde{S}(r)}{r}$. -/
theorem integral_min_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (expMeasure r)) = (1 - serviceLaplace μS r) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μS.prod (expMeasure r)) := by
    refine integrable_prod_of_le_snd_pow hr 1 (by fun_prop) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_nonneg_of_Iio_null hsupp)] with p hp1 hp2
    rw [Real.norm_of_nonneg (le_min hp1 hp2.le), pow_one]
    exact min_le_right p.1 p.2
  rw [MeasureTheory.integral_prod _ hint]
  have hcongr : ∫ s, (∫ y, min s y ∂(expMeasure r)) ∂μS =
      ∫ s, (1 - Real.exp (-(r * s))) / r ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    exact integral_min_expMeasure_slice hr hs
  rw [hcongr, integral_div, integral_sub (integrable_const 1)
    (integrable_exp_neg_mul hsupp hr.le), serviceLaplace_apply]
  simp

/-- **Derivative of the service-time Laplace transform** for $r > 0$. -/
theorem hasDerivAt_serviceLaplace {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (serviceLaplace μS) (- ∫ s, s * Real.exp (-(r * s)) ∂μS) r := by
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hr₀_eq : r₀ = r / 2 := rfl
  have hball : Metric.ball r r₀ ∈ 𝓝 r := Metric.ball_mem_nhds r hr₀
  let F : ℝ → ℝ → ℝ := fun θ s ↦ Real.exp (-(θ * s))
  let F' : ℝ → ℝ → ℝ := fun θ s ↦ -(s * Real.exp (-(θ * s)))
  have h_bound : ∀ᵐ s ∂μS, ∀ θ ∈ Metric.ball r r₀, ‖F' θ s‖ ≤ r₀⁻¹ := by
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs θ hθ
    have hθ_gt : r₀ < θ := by
      have hdist : |θ - r| < r₀ := by simpa [Real.dist_eq] using hθ
      linarith [(abs_lt.mp hdist).1, hr₀_eq]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
    calc s * Real.exp (-(θ * s)) ≤ s * Real.exp (-(r₀ * s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hs
      _ ≤ r₀⁻¹ := mul_exp_neg_mul_le_inv hr₀
  have h_diff : ∀ᵐ s ∂μS, ∀ θ ∈ Metric.ball r r₀, HasDerivAt (fun x ↦ F x s) (F' θ s) θ :=
    ae_of_all _ fun s θ _ ↦
      (hasDerivAt_exp_neg_mul_const s θ).congr_deriv (by dsimp only [F']; ring)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall fun _ ↦ by fun_prop) (integrable_exp_neg_mul hsupp hr.le)
    (by fun_prop : AEStronglyMeasurable (F' r) μS) h_bound (integrable_const r₀⁻¹) h_diff
  rw [serviceLaplace_def]
  simpa only [F, F', integral_neg] using hmain.2

private lemma integral_laplace_linear_comb {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    ∫ s, (a * (s * Real.exp (-(r * s))) - b * Real.exp (-(r * s)) + c) ∂μS =
      -a * deriv (serviceLaplace μS) r - b * serviceLaplace μS r + c := by
  have hd : - ∫ s, s * Real.exp (-(r * s)) ∂μS = deriv (serviceLaplace μS) r :=
    (hasDerivAt_serviceLaplace hsupp hr).deriv.symm
  have hint1 : Integrable (fun s : ℝ ↦ a * (s * Real.exp (-(r * s)))) μS :=
    (integrable_mul_exp_neg_mul hsupp hr).const_mul a
  have hint2 : Integrable (fun s : ℝ ↦ b * Real.exp (-(r * s))) μS :=
    (integrable_exp_neg_mul hsupp hr.le).const_mul b
  have h1 := integral_add (hint1.sub hint2) (integrable_const c)
  dsimp only [Pi.sub_apply] at h1
  have h2 := integral_sub hint1 hint2
  rw [h1, h2, integral_const_mul, integral_const_mul, ← serviceLaplace_apply]
  have hneg : a * (∫ s, s * Real.exp (-(r * s)) ∂μS) =
      -a * (- ∫ s, s * Real.exp (-(r * s)) ∂μS) := by ring
  rw [hneg, hd]
  simp

private lemma integral_sq_min_expMeasure_slice {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y, (min s y) ^ 2 ∂(expMeasure r) =
      (-2 * r * (s * Real.exp (-(r * s))) - 2 * Real.exp (-(r * s)) + 2) / r ^ 2 := by
  rw [integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * y))) • (min s y) ^ 2 =
      (∫ y in Set.Ioc (0 : ℝ) s, r * y ^ 2 * Real.exp (-(r * y))) +
        ∫ y in Set.Ioi s, s ^ 2 * (r * Real.exp (-(r * y))) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s :=
      (Set.Ioc_union_Ioi_eq_Ioi hs).symm
    have hint_all :
        IntegrableOn (fun y ↦ (r * Real.exp (-(r * y))) • (min s y) ^ 2) (Set.Ioi 0) := by
      rw [← integrable_expMeasure_iff_integrableOn_Ioi hr]
      refine (integrable_pow_expMeasure hr 2).mono' (by fun_prop) ?_
      filter_upwards [ae_pos_expMeasure r] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [le_min hs hy.le]) (min_le_right s y)
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi hs))]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [smul_eq_mul, min_eq_right hy.2]; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [smul_eq_mul, min_eq_left (Set.mem_Ioi.mp hy).le]; ring
  have hIoc : ∫ y in Set.Ioc (0 : ℝ) s, r * y ^ 2 * Real.exp (-(r * y)) =
      2 / r ^ 2 - (s ^ 2 + 2 * s / r + 2 / r ^ 2) * Real.exp (-(r * s)) := by
    rw [← intervalIntegral.integral_of_le hs]
    have hderiv : ∀ y ∈ Set.uIcc 0 s,
        HasDerivAt (fun t ↦ -(t ^ 2 + 2 * t / r + 2 / r ^ 2) * Real.exp (-(r * t)))
          (r * y ^ 2 * Real.exp (-(r * y))) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * t / r + 2 / r ^ 2))
          (-(2 * y + 2 / r)) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / r) (2 / r) y := by
          simpa using ((hasDerivAt_id y).const_mul 2).div_const r
        exact ((h1.add h2).add_const (2 / r ^ 2)).fun_neg
      refine (hd1.mul (hasDerivAt_exp_neg_const_mul r y)).congr_deriv ?_
      field_simp [hr.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_add, neg_zero,
      Real.exp_zero, mul_one]; ring
  have hIoi : ∫ y in Set.Ioi s, s ^ 2 * (r * Real.exp (-(r * y))) =
      s ^ 2 * Real.exp (-(r * s)) := by
    rw [integral_const_mul, setIntegral_Ioi_exp_density hr hs]
  rw [hcongr, hIoc, hIoi]; field_simp [hr.ne']; ring

/-- **Second moment of $\min(S, R)$ under Poissonian restart
(Eq. `\eqref{second mom min SR Poiss}`)**:
$\langle \min(S, R)^2 \rangle = \frac{2 r \tilde{S}'(r) - 2 \tilde{S}(r) + 2}{r^2}$. -/
theorem integral_sq_min_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μS.prod (expMeasure r)) =
      (2 * r * deriv (serviceLaplace μS) r - 2 * serviceLaplace μS r + 2) / r ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2) (μS.prod (expMeasure r)) := by
    refine integrable_prod_of_le_snd_pow hr 2 (by fun_prop) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_nonneg_of_Iio_null hsupp)] with p hp1 hp2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [le_min hp1 hp2.le]) (min_le_right p.1 p.2)
  rw [MeasureTheory.integral_prod _ hint]
  have hcongr : ∫ s, (∫ y, (min s y) ^ 2 ∂(expMeasure r)) ∂μS =
      ∫ s, (-2 * r * (s * Real.exp (-(r * s))) - 2 * Real.exp (-(r * s)) + 2) / r ^ 2 ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    exact integral_sq_min_expMeasure_slice hr hs
  rw [hcongr, integral_div, integral_laplace_linear_comb hsupp hr (-2 * r) 2 2]
  ring

/-- **Truncated resetting expectation under Poissonian restart (Eq. `\eqref{Rmin Poiss}`)**:
$\mathbb{E}[R \mathbf{1}_{\{R \le S\}}] = \frac{r \tilde{S}'(r) - \tilde{S}(r) + 1}{r}$. -/
theorem integral_snd_indicator_le_expMeasure {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
      ∂(μS.prod (expMeasure r)) =
      (r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hE : MeasurableSet E := measurableSet_le measurable_snd measurable_fst
  have hint : Integrable (E.indicator (fun p : ℝ × ℝ ↦ p.2)) (μS.prod (expMeasure r)) := by
    refine integrable_prod_of_le_snd_pow hr 1 (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p hp2 ↦ ?_)
    by_cases hp : p ∈ E <;> simp [hp, abs_of_pos hp2, hp2.le]
  rw [MeasureTheory.integral_prod _ hint]
  have hcongr : ∫ s, (∫ y, E.indicator (fun p : ℝ × ℝ ↦ p.2) (s, y) ∂(expMeasure r)) ∂μS =
      ∫ s, (-r * (s * Real.exp (-(r * s))) - 1 * Real.exp (-(r * s)) + 1) / r ∂μS := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    have hslice : (fun y : ℝ ↦ E.indicator (fun p : ℝ × ℝ ↦ p.2) (s, y)) =
        (Set.Iic s).indicator (fun y : ℝ ↦ y) := by
      ext y; by_cases hy : y ≤ s <;> simp [E, hy]
    rw [hslice, integral_expMeasure_eq_integral_Ioi hr]
    have hcongr2 : ∫ y in Set.Ioi (0 : ℝ),
        (r * Real.exp (-(r * y))) • (Set.Iic s).indicator (fun y : ℝ ↦ y) y =
        ∫ y in Set.Ioc (0 : ℝ) s, r * y * Real.exp (-(r * y)) := by
      calc ∫ y in Set.Ioi (0 : ℝ),
            (r * Real.exp (-(r * y))) • (Set.Iic s).indicator (fun y : ℝ ↦ y) y
          = ∫ y in Set.Ioi (0 : ℝ),
              (Set.Ioc (0 : ℝ) s).indicator (fun y ↦ r * y * Real.exp (-(r * y))) y := by
            refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
            have hy0 : 0 < y := Set.mem_Ioi.mp hy
            by_cases hys : y ≤ s
            · rw [Set.indicator_of_mem (show y ∈ Set.Iic s from hys),
                Set.indicator_of_mem (show y ∈ Set.Ioc 0 s from ⟨hy0, hys⟩), smul_eq_mul]; ring
            · rw [Set.indicator_of_notMem (show y ∉ Set.Iic s from hys),
                Set.indicator_of_notMem (fun h : y ∈ Set.Ioc 0 s ↦ hys h.2), smul_zero]
        _ = ∫ y in Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) s, r * y * Real.exp (-(r * y)) :=
            setIntegral_indicator measurableSet_Ioc
        _ = ∫ y in Set.Ioc (0 : ℝ) s, r * y * Real.exp (-(r * y)) := by
            rw [Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]
    rw [hcongr2, setIntegral_Ioc_mul_exp_density hr hs]
    field_simp [hr.ne']; ring
  rw [hcongr, integral_div, integral_laplace_linear_comb hsupp hr (-r) 1 1]
  ring

/-! ### 2. Moments and Queue Length under Poissonian Resetting -/

/-- Mean service time $\langle S_r \rangle = \frac{1 - \tilde{S}(r)}{r \tilde{S}(r)}$ under
Poissonian resetting at rate $r$ (Eq. `\eqref{mean under restart}`). -/
def poissonRestartMean (μS : Measure ℝ) (r : ℝ) : ℝ :=
  (1 - serviceLaplace μS r) / (r * serviceLaplace μS r)

/-- Definitional unfolding of `poissonRestartMean`. -/
lemma poissonRestartMean_def (μS : Measure ℝ) (r : ℝ) :
    poissonRestartMean μS r = (1 - serviceLaplace μS r) / (r * serviceLaplace μS r) := rfl

/-- Second moment
$\langle S_r^2 \rangle = \frac{2(r \tilde{S}'(r) - \tilde{S}(r) + 1)}{r^2 \tilde{S}(r)^2}$
under Poissonian resetting at rate $r$ (Eq. `\eqref{secmom under restart}`). -/
def poissonRestartSecondMoment (μS : Measure ℝ) (r : ℝ) : ℝ :=
  2 * (r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) /
    (r ^ 2 * serviceLaplace μS r ^ 2)

/-- Definitional unfolding of `poissonRestartSecondMoment`. -/
lemma poissonRestartSecondMoment_def (μS : Measure ℝ) (r : ℝ) :
    poissonRestartSecondMoment μS r =
      2 * (r * deriv (serviceLaplace μS) r - serviceLaplace μS r + 1) /
        (r ^ 2 * serviceLaplace μS r ^ 2) := rfl

/-- Variance $\mathrm{Var}(S_r) = \langle S_r^2 \rangle - \langle S_r \rangle^2$ under
Poissonian resetting at rate $r$. -/
def poissonRestartVar (μS : Measure ℝ) (r : ℝ) : ℝ :=
  poissonRestartSecondMoment μS r - (poissonRestartMean μS r) ^ 2

/-- Definitional unfolding of `poissonRestartVar`. -/
lemma poissonRestartVar_def (μS : Measure ℝ) (r : ℝ) :
    poissonRestartVar μS r = poissonRestartSecondMoment μS r - (poissonRestartMean μS r) ^ 2 := rfl

/-- Squared coefficient of variation $CV_r^2 = \mathrm{Var}(S_r) / \langle S_r \rangle^2$ under
Poissonian resetting at rate $r$. -/
def poissonRestartCoeffVarSq (μS : Measure ℝ) (r : ℝ) : ℝ :=
  poissonRestartVar μS r / (poissonRestartMean μS r) ^ 2

/-- Definitional unfolding of `poissonRestartCoeffVarSq`. -/
lemma poissonRestartCoeffVarSq_def (μS : Measure ℝ) (r : ℝ) :
    poissonRestartCoeffVarSq μS r = poissonRestartVar μS r / (poissonRestartMean μS r) ^ 2 := rfl

/-- Stationary mean queue length $\langle N_r \rangle$ in an $M/G/1$ queue with arrival rate
`lam` under Poissonian resetting at rate $r$ (Eq. `\eqref{PK-1-r}`). -/
def poissonRestartMeanQueueLength (lam : ℝ) (μS : Measure ℝ) (r : ℝ) : ℝ :=
  pkQueueLengthFn (lam * poissonRestartMean μS r) (poissonRestartCoeffVarSq μS r)

/-- Definitional unfolding of `poissonRestartMeanQueueLength`. -/
lemma poissonRestartMeanQueueLength_def (lam : ℝ) (μS : Measure ℝ) (r : ℝ) :
    poissonRestartMeanQueueLength lam μS r =
      pkQueueLengthFn (lam * poissonRestartMean μS r) (poissonRestartCoeffVarSq μS r) := rfl

/-- **Consistency of $\langle S_r \rangle$ with the general renewal-under-restart mean
(Eqs. `\eqref{first-mom}` and `\eqref{Mean Poiss}`)**:
$\frac{\langle \min(S, R) \rangle}{\Pr(S < R)} = \langle S_r \rangle$. -/
theorem poissonRestartMean_eq_renewal_ratio {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    (∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (expMeasure r))) /
        (μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2} =
      poissonRestartMean μS r := by
  rw [integral_min_expMeasure hsupp hr, prod_prob_lt_expMeasure hsupp hr,
    poissonRestartMean_def, div_div]

/-- **Renewal-equation evaluation for Poissonian resetting (mean)**: if $(S, R)$ has product law
$\mu_S \otimes \mathrm{Exp}(r)$ and `S_R` solves `IsRestartRenewal S R S_R S_R' P`, then
$\mathbb{E}[S_R] = \langle S_r \rangle$. -/
theorem poissonRestartMean_eq_integral_of_isRestartRenewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) {S R S_R S_R' : Ω → ℝ}
    (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hlaw : HasLaw (fun ω ↦ (S ω, R ω)) (μS.prod (expMeasure r)) P)
    (hint_SR : Integrable S_R P) :
    ∫ ω, S_R ω ∂P = poissonRestartMean μS r := by
  have hprob : P.real {ω | S ω < R ω} =
      (μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2} :=
    hlaw.measureReal_eq (measurableSet_lt measurable_fst measurable_snd)
  have hpos : 0 < P.real {ω | S ω < R ω} := by
    rw [hprob, prod_prob_lt_expMeasure hsupp hr]
    exact serviceLaplace_pos hsupp hr.le
  have hmin_map : (fun ω ↦ min (S ω) (R ω)) = (fun p : ℝ × ℝ ↦ min p.1 p.2) ∘
      (fun ω ↦ (S ω, R ω)) := rfl
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μS.prod (expMeasure r)) := by
    refine integrable_prod_of_le_snd_pow hr 1 (by fun_prop) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_nonneg_of_Iio_null hsupp)] with p hp1 hp2
    rw [Real.norm_of_nonneg (le_min hp1 hp2.le), pow_one]
    exact min_le_right p.1 p.2
  have hint_min : Integrable (fun ω ↦ min (S ω) (R ω)) P :=
    (hlaw.map_eq ▸ hint_prod).comp_aemeasurable hlaw.aemeasurable
  have hmin_eq : ∫ ω, min (S ω) (R ω) ∂P =
      ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (expMeasure r)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [integral_restart_eq hren hS hR hSR hSR' hint_SR hint_min hpos, hmin_eq, hprob,
    poissonRestartMean_eq_renewal_ratio hsupp hr]

/-- **Consistency of $\langle S_r^2 \rangle$ with the general renewal-under-restart second moment
(Eqs. `\eqref{sec-mom}` and `\eqref{secmom under restart}`)**:
$\frac{\langle \min(S, R)^2 \rangle}{\Pr(S < R)} +
\frac{2 \Pr(R \le S) \langle R_{\min} \rangle \langle \min(S, R) \rangle}{\Pr(S < R)^2} =
\langle S_r^2 \rangle$. -/
theorem poissonRestartSecondMoment_eq_renewal_ratio {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) (hL : serviceLaplace μS r ≠ 0) :
    (∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μS.prod (expMeasure r))) /
        (μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2} +
      2 * (∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
          ∂(μS.prod (expMeasure r))) *
        (∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (expMeasure r))) /
        ((μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2}) ^ 2 =
      poissonRestartSecondMoment μS r := by
  rw [integral_sq_min_expMeasure hsupp hr, prod_prob_lt_expMeasure hsupp hr,
    integral_snd_indicator_le_expMeasure hsupp hr, integral_min_expMeasure hsupp hr,
    poissonRestartSecondMoment_def]
  field_simp [hr.ne', hL]; ring

/-- **Renewal-equation evaluation for Poissonian resetting (second moment)**: if $(S, R)$ has
product law $\mu_S \otimes \mathrm{Exp}(r)$ and `S_R` solves `IsRestartRenewal S R S_R S_R' P`,
then $\mathbb{E}[S_R^2] = \langle S_r^2 \rangle$. -/
theorem poissonRestartSecondMoment_eq_integral_of_isRestartRenewal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r)
    {S R S_R S_R' : Ω → ℝ} (hren : IsRestartRenewal S R S_R S_R' P)
    (hS : Measurable S) (hR : Measurable R) (hSR : Measurable S_R) (hSR' : Measurable S_R')
    (hlaw : HasLaw (fun ω ↦ (S ω, R ω)) (μS.prod (expMeasure r)) P)
    (hSR2 : MemLp S_R 2 P) :
    ∫ ω, S_R ω ^ 2 ∂P = poissonRestartSecondMoment μS r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hprob : P.real {ω | S ω < R ω} =
      (μS.prod (expMeasure r)).real {p : ℝ × ℝ | p.1 < p.2} :=
    hlaw.measureReal_eq (measurableSet_lt measurable_fst measurable_snd)
  have hpos : 0 < P.real {ω | S ω < R ω} := by
    rw [hprob, prod_prob_lt_expMeasure hsupp hr]
    exact serviceLaplace_pos hsupp hr.le
  have hLne : serviceLaplace μS r ≠ 0 := (serviceLaplace_pos hsupp hr.le).ne'
  have hint_prod_sq :
      Integrable (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2) (μS.prod (expMeasure r)) := by
    refine integrable_prod_of_le_snd_pow hr 2 (by fun_prop) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_nonneg_of_Iio_null hsupp)] with p hp1 hp2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [le_min hp1 hp2.le]) (min_le_right p.1 p.2)
  have hmin2 : MemLp (fun ω ↦ min (S ω) (R ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact (hlaw.map_eq ▸ hint_prod_sq).comp_aemeasurable hlaw.aemeasurable
  have hmin_eq : ∫ ω, min (S ω) (R ω) ∂P =
      ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μS.prod (expMeasure r)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  have hmin_sq_eq : ∫ ω, min (S ω) (R ω) ^ 2 ∂P =
      ∫ p : ℝ × ℝ, min p.1 p.2 ^ 2 ∂(μS.prod (expMeasure r)) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  have hcond_eq :
      P.real {ω | R ω ≤ S ω} * ∫ ω, R ω ∂(P[| {ω | R ω ≤ S ω}]) =
        ∫ p : ℝ × ℝ, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p
          ∂(μS.prod (expMeasure r)) := by
    have hE : MeasurableSet {ω : Ω | R ω ≤ S ω} := measurableSet_le hR hS
    by_cases hPE : P.real {ω | R ω ≤ S ω} = 0
    · have hP0 : P {ω | R ω ≤ S ω} = 0 := (measureReal_eq_zero_iff).mp hPE
      have hprod0 : (μS.prod (expMeasure r)) {p : ℝ × ℝ | p.2 ≤ p.1} = 0 := by
        rw [← hlaw.measure_eq (measurableSet_le measurable_snd measurable_fst)]; exact hP0
      have hae0 : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (expMeasure r)),
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ p.2) p = 0 := by
        have hnot : ∀ᵐ p : ℝ × ℝ ∂(μS.prod (expMeasure r)), p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := by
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
    poissonRestartSecondMoment_eq_renewal_ratio hsupp hr hLne]

/-! ### 3. Small-Rate Asymptotic Expansion -/

private lemma one_sub_exp_neg_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u :=
  ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)],
    by linarith [Real.add_one_le_exp (-u)]⟩

private lemma one_sub_exp_neg_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    -(u ^ 2 / 2) ≤ 1 - Real.exp (-u) - u ∧ 1 - Real.exp (-u) - u ≤ 0 := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-u)]⟩
  have hderiv : ∀ t ∈ Set.uIcc 0 u,
      HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x) - x + x ^ 2 / 2)
        (Real.exp (-t) - 1 + t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).fun_neg.exp
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t / 2) t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
    refine (((hd1.const_sub 1).sub (hasDerivAt_id t)).add hd2).congr_deriv ?_; ring
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  simp only [neg_zero, Real.exp_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero] at heval
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..u, (Real.exp (-t) - 1 + t) :=
    intervalIntegral.integral_nonneg hu fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]
  linarith

private lemma tendsto_exp_taylor2_pointwise {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun r : ℝ ↦ (1 - Real.exp (-(r * s)) - r * s) / r ^ 2)
      (𝓝[>] 0) (𝓝 (-(s ^ 2 / 2))) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hupper : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 - Real.exp (-(r * s)) - r * s) / r ^ 2 + s ^ 2 / 2 ≤ s ^ 3 / 6 * r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hderiv : ∀ t ∈ Set.uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(x * s)) - x * s + (s ^ 2 / 2) * x ^ 2)
          (s * (Real.exp (-(t * s)) - 1 + t * s)) t := fun t _ ↦ by
      have hd2 : HasDerivAt (fun x : ℝ ↦ (s ^ 2 / 2) * x ^ 2) ((s ^ 2 / 2) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (s ^ 2 / 2)
      refine ((((hasDerivAt_exp_neg_mul_const s t).const_sub 1).sub
        ((hasDerivAt_id t).mul_const s)).add hd2).congr_deriv ?_; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 r)
    simp only [zero_mul, neg_zero, Real.exp_zero, sub_self,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at heval
    have hle_int : ∫ t in (0 : ℝ)..r, s * (Real.exp (-(t * s)) - 1 + t * s) ≤
        ∫ t in (0 : ℝ)..r, s * ((t * s) ^ 2 / 2) := by
      refine intervalIntegral.integral_mono_on hr0.le
        (Continuous.intervalIntegrable (by fun_prop) 0 r)
        (Continuous.intervalIntegrable (by fun_prop) 0 r) fun t ht ↦ ?_
      have hb := one_sub_exp_neg_sub_bounds (mul_nonneg ht.1 hs)
      exact mul_le_mul_of_nonneg_left (by linarith [hb.1]) hs
    have hderiv2 : ∀ t ∈ Set.uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ (s ^ 3 / 6) * x ^ 3) (s * ((t * s) ^ 2 / 2)) t := fun t _ ↦ by
      refine ((hasDerivAt_pow 3 t).const_mul (s ^ 3 / 6)).congr_deriv ?_; norm_num; ring
    have heval2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2
      (Continuous.intervalIntegrable (by fun_prop) 0 r)
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at heval2
    have hnum : 1 - Real.exp (-(r * s)) - r * s + (s ^ 2 / 2) * r ^ 2 ≤ (s ^ 3 / 6) * r ^ 3 := by
      linarith
    rw [div_add' _ _ _ (sq_pos_of_pos hr0).ne', div_le_iff₀ (sq_pos_of_pos hr0)]
    linarith [show s ^ 3 / 6 * r * r ^ 2 = (s ^ 3 / 6) * r ^ 3 by ring]
  have hlower : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (0 : ℝ) ≤ (1 - Real.exp (-(r * s)) - r * s) / r ^ 2 + s ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hb := one_sub_exp_neg_sub_bounds (mul_nonneg hr0.le hs)
    rw [div_add' _ _ _ (sq_pos_of_pos hr0).ne']
    refine div_nonneg ?_ (sq_nonneg r)
    have h1 : -((r * s) ^ 2 / 2) ≤ 1 - Real.exp (-(r * s)) - r * s := hb.1
    linarith [show (r * s) ^ 2 / 2 = s ^ 2 / 2 * r ^ 2 by ring]
  have hlim_rhs : Tendsto (fun r : ℝ ↦ s ^ 3 / 6 * r) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ s ^ 3 / 6 * r) := by fun_prop
    have ht : Tendsto (fun r : ℝ ↦ s ^ 3 / 6 * r) (𝓝[>] 0) (𝓝 (s ^ 3 / 6 * 0)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [mul_zero] at ht
  have hzero : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-(r * s)) - r * s) / r ^ 2 + s ^ 2 / 2)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlower hupper
  simpa using (hzero.sub_const (s ^ 2 / 2)).congr fun r ↦ add_sub_cancel_right _ _

private lemma tendsto_serviceLaplace_nhdsGT_zero {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) :
    Tendsto (serviceLaplace μS) (𝓝[>] 0) (𝓝 1) := by
  rw [serviceLaplace_def, show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂μS by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (integrable_const 1) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [Set.mem_Ioi.mp hr]
  · refine ae_of_all _ fun s ↦ ?_
    have hc : Continuous (fun r : ℝ ↦ Real.exp (-(r * s))) := by fun_prop
    have h0 : Real.exp (-((0 : ℝ) * s)) = 1 := by simp
    rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_serviceLaplace_div {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hint : Integrable id μS) :
    Tendsto (fun r : ℝ ↦ (1 - serviceLaplace μS r) / r) (𝓝[>] 0) (𝓝 (∫ s, s ∂μS)) := by
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 - serviceLaplace μS r) / r = ∫ s, (1 - Real.exp (-(r * s))) / r ∂μS := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [integral_div, integral_sub (integrable_const 1)
      (integrable_exp_neg_mul hsupp (Set.mem_Ioi.mp hr).le),
      integral_const, serviceLaplace_apply]
    simp
  rw [tendsto_congr' heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ s)
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    have hb := one_sub_exp_neg_bounds (mul_nonneg hr0.le hs)
    rw [Real.norm_of_nonneg (div_nonneg hb.1 hr0.le)]
    exact (div_le_iff₀ hr0).mpr (by linarith)
  · refine ae_of_all _ fun s ↦ ?_
    have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-(r * s))) s 0 := by
      simpa using (hasDerivAt_exp_neg_mul_const s 0).const_sub 1
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field, div_eq_inv_mul] using
      hd.tendsto_slope_zero.mono_left hle

private lemma tendsto_one_sub_serviceLaplace_sub_div_sq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) :
    Tendsto (fun r : ℝ ↦ (1 - serviceLaplace μS r - (∫ s, s ∂μS) * r) / r ^ 2)
      (𝓝[>] 0) (𝓝 (-((∫ s, s ^ 2 ∂μS) / 2))) := by
  have hint1 : Integrable id μS := hS2.integrable one_le_two
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 - serviceLaplace μS r - (∫ s, s ∂μS) * r) / r ^ 2 =
        ∫ s, (1 - Real.exp (-(r * s)) - r * s) / r ^ 2 ∂μS := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 ≤ r := (Set.mem_Ioi.mp hr).le
    have h1 := integral_sub ((integrable_const (1 : ℝ)).sub (integrable_exp_neg_mul hsupp hr0))
      (hint1.const_mul r)
    dsimp only [Pi.sub_apply, id_eq] at h1
    have h2 := integral_sub (integrable_const (1 : ℝ)) (integrable_exp_neg_mul hsupp hr0)
    rw [integral_div, h1, h2, integral_const, integral_const_mul, serviceLaplace_apply]
    simp [mul_comm]
  rw [tendsto_congr' heq, show -((∫ s, s ^ 2 ∂μS) / 2) = ∫ s, -(s ^ 2 / 2) ∂μS by
    rw [integral_neg, integral_div]]
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ s ^ 2 / 2)
    (Eventually.of_forall fun _ ↦ by fun_prop) ?_ (hS2.integrable_sq.div_const 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    have hb := one_sub_exp_neg_sub_bounds (mul_nonneg hr0.le hs)
    have hnonpos : (1 - Real.exp (-(r * s)) - r * s) / r ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hb.2 (sq_nonneg r)
    rw [Real.norm_of_nonpos hnonpos, ← neg_div]
    refine (div_le_iff₀ (sq_pos_of_pos hr0)).mpr ?_
    have hmul : -((r * s) ^ 2 / 2) ≤ 1 - Real.exp (-(r * s)) - r * s := hb.1
    linarith [show (r * s) ^ 2 / 2 = s ^ 2 / 2 * r ^ 2 by ring]
  · filter_upwards [ae_nonneg_of_Iio_null hsupp] with s hs
    exact tendsto_exp_taylor2_pointwise hs

/-- **Small-rate asymptotic expansion of the mean service time under Poissonian resetting
(Eq. `\eqref{mean service time expansion}`)**:
$\lim_{r \to 0^+} \frac{\langle S_r \rangle - \langle S \rangle}{r} =
-\frac{\langle S \rangle^2}{2}(CV^2 - 1)$. -/
theorem tendsto_poissonRestartMean_sub_div {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) (hmean : 0 < ∫ s, s ∂μS) :
    Tendsto (fun r ↦ (poissonRestartMean μS r - ∫ s, s ∂μS) / r) (𝓝[>] 0)
      (𝓝 (-((∫ s, s ∂μS) ^ 2 / 2) * (coeffVarSq μS - 1))) := by
  let m₁ : ℝ := ∫ s, s ∂μS
  let m₂ : ℝ := ∫ s, s ^ 2 ∂μS
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (poissonRestartMean μS r - m₁) / r =
        ((1 - serviceLaplace μS r - m₁ * r) / r ^ 2 +
          m₁ * ((1 - serviceLaplace μS r) / r)) / serviceLaplace μS r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    have hL0 : serviceLaplace μS r ≠ 0 := (serviceLaplace_pos hsupp (Set.mem_Ioi.mp hr).le).ne'
    rw [poissonRestartMean_def]; field_simp [hr0, hL0]; ring
  have hnum : Tendsto (fun r : ℝ ↦ (1 - serviceLaplace μS r - m₁ * r) / r ^ 2 +
      m₁ * ((1 - serviceLaplace μS r) / r)) (𝓝[>] 0) (𝓝 (-(m₂ / 2) + m₁ * m₁)) :=
    (tendsto_one_sub_serviceLaplace_sub_div_sq hsupp hS2).add
      ((tendsto_one_sub_serviceLaplace_div hsupp (hS2.integrable one_le_two)).const_mul m₁)
  have hquot := hnum.div (tendsto_serviceLaplace_nhdsGT_zero hsupp) one_ne_zero
  have hlim : (-(m₂ / 2) + m₁ * m₁) / 1 = -(m₁ ^ 2 / 2) * (coeffVarSq μS - 1) := by
    dsimp only [m₂]
    rw [integral_sq_eq_sq_mul_coeffVarSq_add_one hS2 hmean.ne']; ring
  rw [tendsto_congr' heq, ← hlim]
  exact hquot

/-- **Advantage of slow Poissonian resetting for high-variability service times**:
whenever $CV^2 > 1$, there exists $r_0 > 0$ such that $\langle S_r \rangle < \langle S \rangle$
for all $r \in (0, r_0)$. -/
theorem exists_poissonRestartMean_lt_of_one_lt_coeffVarSq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS) (hmean : 0 < ∫ s, s ∂μS)
    (hcv : 1 < coeffVarSq μS) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, poissonRestartMean μS r < ∫ s, s ∂μS := by
  have hlim_neg : -((∫ s, s ∂μS) ^ 2 / 2) * (coeffVarSq μS - 1) < 0 := by
    have h1 : 0 < (∫ s, s ∂μS) ^ 2 / 2 := by positivity
    have h2 : 0 < coeffVarSq μS - 1 := sub_pos.mpr hcv
    nlinarith
  have hev := (tendsto_poissonRestartMean_sub_div hsupp hS2 hmean).eventually
    (Iio_mem_nhds hlim_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r₀, hr₀, hball⟩
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hmem : dist r 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
  have hneg : (poissonRestartMean μS r - ∫ s, s ∂μS) / r < 0 := hball hmem hr.1
  have hmul : poissonRestartMean μS r - ∫ s, s ∂μS < 0 := by
    have h1 : ((poissonRestartMean μS r - ∫ s, s ∂μS) / r) * r < 0 :=
      mul_neg_of_neg_of_pos hneg hr.1
    rwa [div_mul_cancel₀ _ hr.1.ne'] at h1
  linarith

/-- **Converse for low-variability service times (Section 4, "and vice versa")**:
whenever $CV^2 < 1$, slow Poissonian resetting strictly increases the mean service time:
there exists $r_0 > 0$ such that $\langle S \rangle < \langle S_r \rangle$ for all
$r \in (0, r_0)$. -/
theorem exists_lt_poissonRestartMean_of_coeffVarSq_lt_one {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hsupp : μS (Set.Iio 0) = 0) (hS2 : MemLp id 2 μS)
    (hmean : 0 < ∫ s, s ∂μS) (hcv : coeffVarSq μS < 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∫ s, s ∂μS < poissonRestartMean μS r := by
  have hlim_pos : 0 < -((∫ s, s ∂μS) ^ 2 / 2) * (coeffVarSq μS - 1) := by
    have h1 : 0 < (∫ s, s ∂μS) ^ 2 / 2 := by positivity
    have h2 : coeffVarSq μS - 1 < 0 := sub_neg.mpr hcv
    nlinarith
  have hev := (tendsto_poissonRestartMean_sub_div hsupp hS2 hmean).eventually
    (Ioi_mem_nhds hlim_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r₀, hr₀, hball⟩
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hmem : dist r 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
  have hpos : 0 < (poissonRestartMean μS r - ∫ s, s ∂μS) / r := hball hmem hr.1
  have hmul : 0 < poissonRestartMean μS r - ∫ s, s ∂μS := by
    have h1 : 0 < ((poissonRestartMean μS r - ∫ s, s ∂μS) / r) * r :=
      mul_pos hpos hr.1
    rwa [div_mul_cancel₀ _ hr.1.ne'] at h1
  linarith

/-! ### 4. Universal Optimality Relation $CV_{r^*} = 1$ and Queue-Length Reduction -/

/-- **Derivative of $\langle S_r \rangle$ with respect to the resetting rate $r > 0$**. -/
theorem deriv_poissonRestartMean_eq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) (hL : serviceLaplace μS r ≠ 0) :
    deriv (poissonRestartMean μS) r =
      (serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r) /
        (r * serviceLaplace μS r) ^ 2 := by
  have hdL : HasDerivAt (serviceLaplace μS) (deriv (serviceLaplace μS) r) r :=
    (hasDerivAt_serviceLaplace hsupp hr).differentiableAt.hasDerivAt
  have hden : r * serviceLaplace μS r ≠ 0 := mul_ne_zero hr.ne' hL
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - serviceLaplace μS x) / (x * serviceLaplace μS x))
      ((serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r) /
        (r * serviceLaplace μS r) ^ 2) r := by
    refine ((hdL.const_sub 1).div ((hasDerivAt_id r).mul hdL) hden).congr_deriv ?_
    dsimp only [Pi.mul_apply, id_eq]
    field_simp [hden]; ring
  exact hd.deriv

/-- **Stationarity equation for optimal Poissonian resetting (Eqs. `\eqref{Exp resetting opt}` and
`\eqref{r* equation}`)**:
$\frac{\mathrm{d}\langle S_r \rangle}{\mathrm{d}r} = 0 \iff
\tilde{S}(r)^2 - \tilde{S}(r) - r \tilde{S}'(r) = 0$. -/
theorem poissonRestart_stationary_iff {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) (hL : serviceLaplace μS r ≠ 0) :
    deriv (poissonRestartMean μS) r = 0 ↔
      serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r = 0 := by
  rw [deriv_poissonRestartMean_eq hsupp hr hL, div_eq_zero_iff]
  have hden : (r * serviceLaplace μS r) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr.ne' hL)
  simp only [hden, or_false]

/-- **Universal optimality relation $CV_{r^*} = 1$ (Eq. `\eqref{Universal relation CV}`)**:
at any positive stationary rate $r$ with $0 < \tilde{S}(r) < 1$, $CV_r^2 = 1$. -/
theorem poissonRestart_coeffVarSq_eq_one_of_stationary {μS : Measure ℝ} {r : ℝ}
    (hr : 0 < r) (hL0 : 0 < serviceLaplace μS r) (hL1 : serviceLaplace μS r < 1)
    (hstat : serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r = 0) :
    poissonRestartCoeffVarSq μS r = 1 := by
  have hmean_ne : poissonRestartMean μS r ≠ 0 := by
    rw [poissonRestartMean_def]; exact (div_pos (sub_pos.mpr hL1) (mul_pos hr hL0)).ne'
  rw [poissonRestartCoeffVarSq_def, poissonRestartVar_def, poissonRestartSecondMoment_def,
    poissonRestartMean_def]
  have hrd : r * deriv (serviceLaplace μS) r = serviceLaplace μS r ^ 2 - serviceLaplace μS r := by
    linarith
  rw [hrd]
  have hmean_sq : ((1 - serviceLaplace μS r) / (r * serviceLaplace μS r)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hmean_ne
  field_simp [hr.ne', hL0.ne', hmean_sq]; ring

/-- **$M/M/1$ queue-length formula at optimal Poissonian resetting (Eq. `\eqref{PK-1-r*}`)**:
$\langle N_{r^*} \rangle = \frac{\rho_{r^*}}{1 - \rho_{r^*}}$. -/
theorem poissonRestartMeanQueueLength_eq_mm1_of_stationary {μS : Measure ℝ} {r : ℝ}
    (lam : ℝ) (hr : 0 < r) (hL0 : 0 < serviceLaplace μS r) (hL1 : serviceLaplace μS r < 1)
    (hstat : serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r = 0) :
    poissonRestartMeanQueueLength lam μS r =
      (lam * poissonRestartMean μS r) / (1 - lam * poissonRestartMean μS r) := by
  rw [poissonRestartMeanQueueLength_def, pkQueueLengthFn_def,
    poissonRestart_coeffVarSq_eq_one_of_stationary hr hL0 hL1 hstat]
  ring

/-- **Mean queue-length reduction under optimal Poissonian resetting
(Eq. `\eqref{Nr* optimality}`)**: when $r^* > 0$ globally minimizes $\langle S_r \rangle$ over
$r > 0$ (with $\tilde{S}(r^*) < 1$), $CV^2 > 1$, and $\rho < 1$, we automatically obtain
$CV_{r^*}^2 = 1$, $\langle S_{r^*} \rangle < \langle S \rangle$, and
$\langle N_{r^*} \rangle < \langle N \rangle$. -/
theorem poissonRestartMeanQueueLength_lt_unrestarted {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam rStar : ℝ} (hlam : 0 < lam) (hr : 0 < rStar)
    (hmin : IsMinOn (poissonRestartMean μS) (Set.Ioi 0) rStar)
    (hL1 : serviceLaplace μS rStar < 1)
    (hS2 : MemLp id 2 μS) (hmean : 0 < ∫ s, s ∂μS)
    (hrho : mg1TrafficIntensity lam μS < 1) (hcv : 1 < coeffVarSq μS) :
    poissonRestartMeanQueueLength lam μS rStar < mg1MeanQueueLength lam μS := by
  have hL0 : 0 < serviceLaplace μS rStar := serviceLaplace_pos hsupp hr.le
  have hloc : IsLocalMin (poissonRestartMean μS) rStar :=
    hmin.isLocalMin (Ioi_mem_nhds hr)
  have hstat : serviceLaplace μS rStar ^ 2 - serviceLaplace μS rStar -
      rStar * deriv (serviceLaplace μS) rStar = 0 :=
    (poissonRestart_stationary_iff hsupp hr hL0.ne').mp hloc.deriv_eq_zero
  have hcv_r : poissonRestartCoeffVarSq μS rStar = 1 :=
    poissonRestart_coeffVarSq_eq_one_of_stationary hr hL0 hL1 hstat
  have hmean_r_pos : 0 < poissonRestartMean μS rStar := by
    rw [poissonRestartMean_def]; exact div_pos (sub_pos.mpr hL1) (mul_pos hr hL0)
  have hmean_r_lt : poissonRestartMean μS rStar < ∫ s, s ∂μS := by
    rcases exists_poissonRestartMean_lt_of_one_lt_coeffVarSq hsupp hS2 hmean hcv with
      ⟨r₀, hr₀, hlt⟩
    let r₁ : ℝ := min (r₀ / 2) (rStar / 2)
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hr)
    have hr₁_lt : r₁ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    exact (hmin hr₁_pos).trans_lt (hlt r₁ ⟨hr₁_pos, hr₁_lt⟩)
  have hrho0 : 0 < mg1TrafficIntensity lam μS := by
    rw [mg1TrafficIntensity_def]; exact mul_pos hlam hmean
  have hrho_r_pos : 0 < lam * poissonRestartMean μS rStar := mul_pos hlam hmean_r_pos
  have hrho_r_lt : lam * poissonRestartMean μS rStar < mg1TrafficIntensity lam μS := by
    rw [mg1TrafficIntensity_def]; exact mul_lt_mul_of_pos_left hmean_r_lt hlam
  have h1_r : 0 < 1 - lam * poissonRestartMean μS rStar := by linarith
  have h1 : 0 < 1 - mg1TrafficIntensity lam μS := sub_pos.mpr hrho
  have hNr : poissonRestartMeanQueueLength lam μS rStar =
      (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) := by
    rw [poissonRestartMeanQueueLength_def, pkQueueLengthFn_def, hcv_r]; ring
  have hmm1_lt : (lam * poissonRestartMean μS rStar) / (1 - lam * poissonRestartMean μS rStar) <
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) := by
    rw [div_lt_div_iff₀ h1_r h1]; nlinarith
  have hpk_gt := mm1_lt_mg1MeanQueueLength_of_one_lt_coeffVarSq hS2 hmean.ne' hrho0 hrho hcv
  linarith

end Papers.arxiv_2111_02097
