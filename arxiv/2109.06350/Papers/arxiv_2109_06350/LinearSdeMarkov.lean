module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2109_06350.Model

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normalized Linear-SDE Ornstein–Uhlenbeck Process, Reflection Law, and Tail Bounds

Formalization of the linear-SDE distributional, reflection-principle, symmetry, and exponential
tail-approximation results from Section 3 (``, ``, and
``) of `arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles
Fefferman, Clarence W. Rowley, Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded
Multiplicative Regret"*):

1. **Normalized linear-SDE process and OU variance**: `ouNormalizedState` representing
   $X_t^{(b)} = e^{-bt} \tilde{q}(t) - y_0$, independence of $y_0$, continuity, measurability,
   and exact variance `ouVariance b t` $= (1 - e^{-2bt})/(2b)$ ($t$ for $b = 0$).
2. **Gaussian law and second moment (`` Part 1)**: `ouNormalizedState_hasLaw`,
   `hasLaw_exp_neg_mul_linSol_sub`, `memLp_linSol`, and `integral_sq_linSol_eq`.
3. **Running-maximum reflection identity and symmetry (`` Part 2 and
   ``)**: Dubins–Schwarz time-change to a pre-Brownian motion yielding
   `measure_lt_processRunningMax_ouNormalizedState`,
   `measure_lt_processRunningMax_abs_ouNormalizedState_le`, and `ouNormalizedState_neg_eq`.
4. **Exponential and Gaussian tail bounds (``)**: small- and large-argument
   bounds on $1 - e^{-x}$ and `ouVariance`, factorial-power exponential decay
   `exp_neg_le_factorial_div_pow`, and Gaussian upper-tail inequalities via `gaussianQ`.

## Main declarations

* `Papers.arxiv_2109_06350.ouNormalizedState`, `Papers.arxiv_2109_06350.ouVariance`
* `Papers.arxiv_2109_06350.ouNormalizedState_hasLaw`,
  `Papers.arxiv_2109_06350.hasLaw_exp_neg_mul_linSol_sub`,
  `Papers.arxiv_2109_06350.memLp_linSol`,
  `Papers.arxiv_2109_06350.integral_sq_linSol_eq`
* `Papers.arxiv_2109_06350.measure_lt_processRunningMax_ouNormalizedState`,
  `Papers.arxiv_2109_06350.measure_lt_processRunningMax_abs_ouNormalizedState_le`,
  `Papers.arxiv_2109_06350.ouNormalizedState_neg_eq`
* `Papers.arxiv_2109_06350.exp_neg_le_factorial_div_pow`,
  `Papers.arxiv_2109_06350.measure_lt_gaussianReal`,
  `Papers.arxiv_2109_06350.measure_lt_abs_gaussianReal`,
  `Papers.arxiv_2109_06350.measure_le_abs_gaussianReal`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3 (``, Part 1): `ouNormalizedState`, `ouVariance`,
    `ouNormalizedState_hasLaw`, `hasLaw_exp_neg_mul_linSol_sub`.
  * Section 3 (``, Part 2): `measure_lt_processRunningMax_ouNormalizedState`,
    `measure_lt_processRunningMax_abs_ouNormalizedState_le`.
  * Section 3 (``): `ouNormalizedState_neg_eq`.
  * Section 3 (``): small/large exponential bounds,
    `exp_neg_le_factorial_div_pow`, `measure_lt_gaussianReal`, `measure_lt_abs_gaussianReal`,
    `measure_le_abs_gaussianReal`.
  * Section 3 (`` second-moment identity): `memLp_linSol`,
    `integral_sq_linSol_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2109_06350

/-! ### 1. Normalized Linear-SDE Process and Ornstein–Uhlenbeck Variance -/

section NormalizedProcessAndVariance

/-- Normalized linear-SDE Ornstein–Uhlenbeck process
$X_t^{(b)}(\omega) = e^{-bt}\,\mathrm{linSol}(b, y_0, W_\cdot(\omega) - W_0(\omega), t) - y_0$. -/
def ouNormalizedState {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-b * (t : ℝ)) * linSol b y₀ (fun r ↦ W r ω - W 0 ω) t - y₀

/-- Definitional unfolding of `ouNormalizedState`. -/
theorem ouNormalizedState_def {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouNormalizedState b y₀ W t ω =
      Real.exp (-b * (t : ℝ)) * linSol b y₀ (fun r ↦ W r ω - W 0 ω) t - y₀ := rfl

/-- Initial value `ouNormalizedState b y₀ W 0 ω = 0`. -/
@[simp, grind =]
theorem ouNormalizedState_zero {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ouNormalizedState b y₀ W 0 ω = 0 := by
  have h0 : (fun r : ℝ≥0 ↦ W r ω - W 0 ω) 0 = 0 := sub_self _
  rw [ouNormalizedState_def, linSol_zero h0]; simp

/-- Integral representation of `ouNormalizedState` showing independence from `y₀`. -/
theorem ouNormalizedState_eq {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouNormalizedState b y₀ W t ω =
      Real.exp (-b * (t : ℝ)) * (W t ω - W 0 ω) +
        b * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-b * u) * (W u.toNNReal ω - W 0 ω) := by
  rw [ouNormalizedState_def]
  exact exp_neg_mul_linSol_sub b y₀ (fun r ↦ W r ω - W 0 ω) t

/-- Independence of `ouNormalizedState` from the initial value `y₀`. -/
theorem ouNormalizedState_eq_zero_init {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ouNormalizedState b y₀ W t ω = ouNormalizedState b 0 W t ω := by
  rw [ouNormalizedState_eq, ouNormalizedState_eq]

/-- Identification of `linSol` with Doob's pathwise Langevin process
`ornsteinUhlenbeckPathwise (-b) 0 1 y₀ W`. -/
theorem linSol_eq_ornsteinUhlenbeckPathwise {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    linSol b y₀ (fun r ↦ W r ω - W 0 ω) t = ornsteinUhlenbeckPathwise (-b) 0 1 y₀ W t ω := by
  rw [linSol_def, ornsteinUhlenbeckPathwise_apply]
  simp only [neg_neg, zero_add, sub_zero, one_mul, mul_one, neg_mul]; ring_nf

/-- Sample-path continuity of `t ↦ ouNormalizedState b y₀ W t ω` whenever `t ↦ W t ω` is
continuous. -/
theorem continuous_ouNormalizedState {Ω : Type*} (b y₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (W · ω)) : Continuous (fun t : ℝ≥0 ↦ ouNormalizedState b y₀ W t ω) := by
  have heq : (fun t : ℝ≥0 ↦ ouNormalizedState b y₀ W t ω) = fun t : ℝ≥0 ↦
      Real.exp (-b * (t : ℝ)) * linSol b y₀ (fun r ↦ W r ω - W 0 ω) t - y₀ := rfl
  rw [heq]
  exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    (continuous_linSol b y₀ (hW.sub continuous_const))).sub continuous_const

/-- Measurability of `ouNormalizedState b y₀ W t` when `W` has measurable coordinates and
everywhere continuous paths. -/
theorem measurable_ouNormalizedState {Ω : Type*} [mΩ : MeasurableSpace Ω] (b y₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    (t : ℝ≥0) : Measurable (ouNormalizedState b y₀ W t) := by
  let ℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have hW_sa : StronglyAdapted ℱ W := fun s ↦ (hmeas s).stronglyMeasurable
  have hOU := (stronglyAdapted_ornsteinUhlenbeckPathwise (-b) 0 1 y₀ hW_sa hcont t).measurable
  have heq : ouNormalizedState b y₀ W t = fun ω ↦
      Real.exp (-b * (t : ℝ)) * ornsteinUhlenbeckPathwise (-b) 0 1 y₀ W t ω - y₀ := by
    ext ω; rw [ouNormalizedState_def, linSol_eq_ornsteinUhlenbeckPathwise]
  rw [heq]; exact (measurable_const.mul hOU).sub measurable_const

/-- Nonnegative-real variance `(1 - exp (-2 * b * t)) / (2 * b)` (and `t` when `b = 0`)
of the normalized linear-SDE OU state at time `t`. -/
def ouVariance (b : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  if b = 0 then t else ((1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b)).toNNReal

/-- Definitional unfolding of `ouVariance`. -/
theorem ouVariance_def (b : ℝ) (t : ℝ≥0) :
    ouVariance b t = if b = 0 then t else ((1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b)).toNNReal :=
  rfl

/-- Nonnegativity of `(1 - Real.exp (-2 * b * t)) / (2 * b)` for all `b : ℝ` and `t : ℝ≥0`. -/
theorem ouVariance_nonneg_real (b : ℝ) (t : ℝ≥0) :
    0 ≤ (1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hexp : 1 ≤ Real.exp (-2 * b * (t : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith) t.coe_nonneg)
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · simp
  · have hexp : Real.exp (-2 * b * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) t.coe_nonneg)
    exact div_nonneg (by linarith) (by linarith)

/-- Real-coercion formula for `ouVariance b t` when `b ≠ 0`. -/
theorem coe_ouVariance_of_ne_zero {b : ℝ} (hb : b ≠ 0) (t : ℝ≥0) :
    (ouVariance b t : ℝ) = (1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b) := by
  rw [ouVariance_def, ite_eq_right hb, Real.coe_toNNReal _ (ouVariance_nonneg_real b t)]

/-- Zero-time value `ouVariance b 0 = 0`. -/
@[simp, grind =]
theorem ouVariance_zero (b : ℝ) : ouVariance b 0 = 0 := by
  rw [ouVariance_def]; split_ifs <;> simp

/-- Strict positivity `0 < ouVariance b t` whenever `0 < t`. -/
theorem ouVariance_pos_of_pos (b : ℝ) {t : ℝ≥0} (ht : 0 < t) : 0 < ouVariance b t := by
  by_cases hb : b = 0
  · rw [ouVariance_def, ite_eq_left hb]; exact ht
  · rw [← NNReal.coe_pos, coe_ouVariance_of_ne_zero hb]
    have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hexp : 1 < Real.exp (-2 * b * (t : ℝ)) := Real.one_lt_exp_iff.mpr (by nlinarith)
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hexp : Real.exp (-2 * b * (t : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact div_pos (by linarith) (by linarith)

/-- Monotonicity of `ouVariance b` in time `t : ℝ≥0`. -/
theorem ouVariance_mono (b : ℝ) : Monotone (ouVariance b) := by
  intro s t hst
  by_cases hb : b = 0
  · simpa [ouVariance_def, hb] using hst
  · rw [← NNReal.coe_le_coe, coe_ouVariance_of_ne_zero hb, coe_ouVariance_of_ne_zero hb]
    have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hexp : Real.exp (-2 * b * (s : ℝ)) ≤ Real.exp (-2 * b * (t : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (1 - Real.exp (-2 * b * (s : ℝ))) / (2 * b)
          = (Real.exp (-2 * b * (s : ℝ)) - 1) / (-2 * b) := by ring
        _ ≤ (Real.exp (-2 * b * (t : ℝ)) - 1) / (-2 * b) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ = (1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b) := by ring
    · have hexp : Real.exp (-2 * b * (t : ℝ)) ≤ Real.exp (-2 * b * (s : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end NormalizedProcessAndVariance

/-! ### 2. Wiener Representation, Gaussian Law, and Second Moment (`lem: q dist` Part 1) -/

section GaussianLawAndSecondMoment

private lemma memLp_expNegKernel (b : ℝ) (t T : ℝ≥0) :
    MemLp ((Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-b * (s : ℝ))) 2 (timeMeasure T) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure T
    (g := fun s : ℝ≥0 ↦ Real.exp (-b * (s : ℝ))) (by fun_prop)).indicator
    measurableSet_Ioc.nullMeasurableSet

private noncomputable def expNegKernelLp (b : ℝ) (t T : ℝ≥0) : Lp ℝ 2 (timeMeasure T) :=
  (memLp_expNegKernel b t T).toLp ((Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-b * (s : ℝ)))

private lemma expNegKernelLp_coeFn (b : ℝ) (t T : ℝ≥0) :
    ⇑(expNegKernelLp b t T) =ᵐ[timeMeasure T]
      (Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-b * (s : ℝ)) :=
  (memLp_expNegKernel b t T).coeFn_toLp

private lemma expNegKernelLp_coeFn_self (b : ℝ) (t : ℝ≥0) :
    ⇑(expNegKernelLp b t t) =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-b * (s : ℝ)) := by
  have hae : ∀ᵐ s ∂timeMeasure t, s ∈ Ioc 0 t := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [expNegKernelLp_coeFn b t t, hae] with s hs hmem
  exact hs.trans (Set.indicator_of_mem hmem _)

private lemma integral_timeMeasure_eq_interval {T : ℝ≥0} (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), f u := by
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ mem_Ici.mpr hu.1.le]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot, integral_undef hint]

private lemma inner_expNegKernelLp {b : ℝ} (hb : b ≠ 0) {s t T : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) :
    ⟪expNegKernelLp b s T, expNegKernelLp b t T⟫_ℝ = (ouVariance b s : ℝ) := by
  have hae : (fun r ↦ ⟪expNegKernelLp b s T r, expNegKernelLp b t T r⟫_ℝ) =ᵐ[timeMeasure T]
      (Ioc 0 s).indicator (fun r : ℝ≥0 ↦ Real.exp (-2 * b * (r : ℝ))) := by
    filter_upwards [expNegKernelLp_coeFn b s T, expNegKernelLp_coeFn b t T] with r hrs hrt
    rw [RCLike.inner_apply, conj_trivial, hrs, hrt]
    by_cases hrs_mem : r ∈ Ioc 0 s
    · have hrt_mem : r ∈ Ioc 0 t := ⟨hrs_mem.1, hrs_mem.2.trans hst⟩
      simp only [Set.indicator_of_mem hrs_mem, Set.indicator_of_mem hrt_mem, ← Real.exp_add]
      congr 1; ring
    · simp [hrs_mem]
  have hdef : ⟪expNegKernelLp b s T, expNegKernelLp b t T⟫_ℝ =
      ∫ r, ⟪expNegKernelLp b s T r, expNegKernelLp b t T r⟫_ℝ ∂timeMeasure T := rfl
  rw [hdef, integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    timeMeasure_restrict, min_eq_left (hst.trans htT),
    integral_timeMeasure_eq_interval (fun u : ℝ ↦ Real.exp (-2 * b * u))]
  have h2b : -2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * b * x) / (-2 * b)) (Real.exp (-2 * b * u)) u :=
    fun u _ ↦ ((by simpa using (hasDerivAt_id u).const_mul (-2 * b) :
      HasDerivAt (fun x : ℝ ↦ -2 * b * x) (-2 * b) u).exp.div_const (-2 * b)).congr_deriv
      (by field_simp [h2b])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero,
    coe_ouVariance_of_ne_zero hb]
  ring

private lemma nnnorm_sq_expNegKernelLp {b : ℝ} (hb : b ≠ 0) {t T : ℝ≥0} (htT : t ≤ T) :
    ‖expNegKernelLp b t T‖₊ ^ 2 = ouVariance b t := by
  ext
  rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq]
  exact inner_expNegKernelLp hb le_rfl htT

private lemma ouNormalizedState_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (b y₀ : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ouNormalizedState b y₀ W t =ᵐ[P] hW.wienerIntegralL2 T (expNegKernelLp b t T) := by
  have hB : IsBrownianReal W P := ⟨hW, hcont⟩
  let kLp : Lp ℝ 2 (timeMeasure t) := Real.exp (b * (t : ℝ)) • expNegKernelLp b t t
  have h3 : (⇑kLp : ℝ≥0 → ℝ) =ᵐ[timeMeasure t]
      fun s ↦ Real.exp (b * (t : ℝ)) * Real.exp (-b * (s : ℝ)) := by
    filter_upwards [Lp.coeFn_smul (Real.exp (b * (t : ℝ))) (expNegKernelLp b t t),
      expNegKernelLp_coeFn_self b t] with s hsmul hker
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hker]
  have hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-(-b) * ((t : ℝ) - s)) := by
    filter_upwards [h3] with s hs; rw [hs, ← Real.exp_add]; congr 1; ring
  have hOU := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 (-b) 0 1 y₀ t hkLp
  have hres : ⇑(Real.exp (b * (t : ℝ)) • expNegKernelLp b t T) =ᵐ[timeMeasure T]
      (Ioc 0 t).indicator ⇑kLp := by
    have hres_t : (⇑kLp : ℝ≥0 → ℝ) =ᵐ[(timeMeasure T).restrict (Ioc 0 t)]
        fun s ↦ Real.exp (b * (t : ℝ)) * Real.exp (-b * (s : ℝ)) := by
      rwa [timeMeasure_restrict, min_eq_left htT]
    filter_upwards [Lp.coeFn_smul (Real.exp (b * (t : ℝ))) (expNegKernelLp b t T),
      expNegKernelLp_coeFn b t T, (ae_restrict_iff' measurableSet_Ioc).mp hres_t]
      with s hs1 hs2 hs3
    rw [hs1, Pi.smul_apply, smul_eq_mul, hs2]
    by_cases hmem : s ∈ Ioc 0 t
    · simp only [Set.indicator_of_mem hmem]; exact (hs3 hmem).symm
    · simp [hmem]
  have hwiener_res := hW.wienerIntegralL2_restriction_eq htT kLp hres
  have hsmul_coe :
      ⇑(hW.wienerIntegralL2 T (Real.exp (b * (t : ℝ)) • expNegKernelLp b t T)) =ᵐ[P]
        fun ω ↦ Real.exp (b * (t : ℝ)) * (hW.wienerIntegralL2 T (expNegKernelLp b t T) ω) := by
    rw [map_smul]
    exact Lp.coeFn_smul (Real.exp (b * (t : ℝ))) (hW.wienerIntegralL2 T (expNegKernelLp b t T))
  filter_upwards [hOU, hsmul_coe] with ω hω_ou hω_smul
  rw [ouNormalizedState_def, linSol_eq_ornsteinUhlenbeckPathwise, hω_ou,
    ornsteinUhlenbeckMean_apply, ← hwiener_res, hω_smul]
  have hexp_cancel : Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [neg_neg, zero_add, sub_zero, one_mul, neg_mul]
  calc Real.exp (-(b * (t : ℝ))) * (Real.exp (b * (t : ℝ)) * y₀ +
        Real.exp (b * (t : ℝ)) * hW.wienerIntegralL2 T (expNegKernelLp b t T) ω) - y₀
      = (Real.exp (-b * (t : ℝ)) * Real.exp (b * (t : ℝ))) *
          (y₀ + hW.wienerIntegralL2 T (expNegKernelLp b t T) ω) - y₀ := by rw [neg_mul]; ring
    _ = hW.wienerIntegralL2 T (expNegKernelLp b t T) ω := by rw [hexp_cancel, one_mul]; ring

/-- For any pre-Brownian motion `W` with a.s. continuous paths, `b ≠ 0`, `y₀ : ℝ`, and `t : ℝ≥0`,
`ouNormalizedState b y₀ W t` has centered Gaussian distribution
`gaussianReal 0 (ouVariance b t)`. -/
theorem ouNormalizedState_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) :
    HasLaw (ouNormalizedState b y₀ W t) (gaussianReal 0 (ouVariance b t)) P := by
  have hlaw := hW.hasLaw_wienerIntegralL2 t (expNegKernelLp b t t)
  rw [nnnorm_sq_expNegKernelLp hb le_rfl] at hlaw
  exact hlaw.congr (ouNormalizedState_ae_eq_wienerIntegralL2 hW hcont b y₀ (t := t) (T := t) le_rfl)

/-- Law of `Real.exp (-b * t) * linSol b y₀ W t - y₀` when `∀ ω, W 0 ω = 0`. -/
theorem hasLaw_exp_neg_mul_linSol_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hW0 : ∀ ω, W 0 ω = 0) {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ Real.exp (-b * (t : ℝ)) * linSol b y₀ (fun r ↦ W r ω) t - y₀)
      (gaussianReal 0 (ouVariance b t)) P := by
  have heq : (fun ω ↦ Real.exp (-b * (t : ℝ)) * linSol b y₀ (fun r ↦ W r ω) t - y₀) =
      ouNormalizedState b y₀ W t := by ext ω; simp [ouNormalizedState_def, hW0 ω]
  rw [heq]; exact ouNormalizedState_hasLaw hW hcont hb y₀ t

/-- `L²(P)` membership of `linSol b y₀ (fun r ↦ W r · - W 0 ·) t` for any pre-Brownian motion
with a.s. continuous paths and any `b, y₀ : ℝ`, `t : ℝ≥0`. -/
theorem memLp_linSol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (b y₀ : ℝ) (t : ℝ≥0) :
    MemLp (fun ω ↦ linSol b y₀ (fun r ↦ W r ω - W 0 ω) t) 2 P := by
  have hB : IsBrownianReal W P := ⟨hW, hcont⟩
  have heq : (fun ω ↦ linSol b y₀ (fun r ↦ W r ω - W 0 ω) t) =
      ornsteinUhlenbeckPathwise (-b) 0 1 y₀ W t :=
    funext fun ω ↦ linSol_eq_ornsteinUhlenbeckPathwise b y₀ W t ω
  rw [heq]; exact hB.memLp_ornsteinUhlenbeckPathwise (-b) 0 1 y₀ t

/-- Exact second moment of `linSol b y₀ (fun r ↦ W r · - W 0 ·) t` for `b ≠ 0`:
$\mathbb{E}[\tilde{q}(t)^2] = y_0^2 e^{2bt} + \frac{e^{2bt} - 1}{2b}$. -/
theorem integral_sq_linSol_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, (linSol b y₀ (fun r ↦ W r ω - W 0 ω) t) ^ 2 ∂P =
      y₀ ^ 2 * Real.exp (2 * b * (t : ℝ)) + (Real.exp (2 * b * (t : ℝ)) - 1) / (2 * b) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let X := ouNormalizedState b y₀ W t
  have hlaw := ouNormalizedState_hasLaw hW hcont hb y₀ t
  have hX_lp : MemLp X 2 P := hlaw.hasGaussianLaw.memLp_two
  have hX_int : Integrable X P := hlaw.hasGaussianLaw.integrable
  have hmean : ∫ ω, X ω ∂P = 0 := by rw [hlaw.integral_eq, integral_id_gaussianReal]
  have hvar : ∫ ω, X ω ^ 2 ∂P = (ouVariance b t : ℝ) := by
    have hv : Var[X; P] = (ouVariance b t : ℝ) := by
      rw [hlaw.variance_eq, variance_id_gaussianReal]
    rw [variance_eq_integral hX_lp.aemeasurable, hmean] at hv; simpa using hv
  have hsq_eq (ω : Ω) :
      (linSol b y₀ (fun r ↦ W r ω - W 0 ω) t) ^ 2 =
        Real.exp (2 * b * (t : ℝ)) * (y₀ ^ 2 + (2 * y₀ * X ω + X ω ^ 2)) := by
    have hexp : Real.exp (b * (t : ℝ)) * Real.exp (-b * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hlin : linSol b y₀ (fun r ↦ W r ω - W 0 ω) t = Real.exp (b * (t : ℝ)) * (y₀ + X ω) := by
      dsimp only [X]; rw [ouNormalizedState_def]
      linear_combination -(linSol b y₀ (fun r ↦ W r ω - W 0 ω) t) * hexp
    rw [hlin, mul_pow, ← Real.exp_nat_mul]; congr 1 <;> [congr 1; skip] <;> ring
  have hint_lin : ∫ ω, (y₀ ^ 2 + (2 * y₀ * X ω + X ω ^ 2)) ∂P =
      y₀ ^ 2 + (ouVariance b t : ℝ) := by
    rw [integral_add (f := fun _ ↦ y₀ ^ 2) (g := fun ω ↦ 2 * y₀ * X ω + X ω ^ 2)
        (integrable_const _) ((hX_int.const_mul _).add hX_lp.integrable_sq),
      integral_add (f := fun ω ↦ 2 * y₀ * X ω) (g := fun ω ↦ X ω ^ 2)
        (hX_int.const_mul _) hX_lp.integrable_sq,
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, zero_add, hvar]
  simp_rw [hsq_eq]
  rw [integral_const_mul, hint_lin, coe_ouVariance_of_ne_zero hb]
  have hexp_mul : Real.exp (2 * b * (t : ℝ)) * Real.exp (-2 * b * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination ((1 : ℝ) / (2 * b)) * (-hexp_mul)

end GaussianLawAndSecondMoment

/-! ### 3. Running-Maximum Reflection Identity and Symmetry (`lem: q dist` Part 2, `rmk: sym`) -/

section ReflectionAndSymmetry

private lemma one_sub_two_mul_pos {b : ℝ} (hb : b ≠ 0) {t u : ℝ≥0}
    (hu : u ≤ ouVariance b t) : 0 < 1 - 2 * b * (u : ℝ) := by
  have hu_le := NNReal.coe_le_coe.mpr hu
  rw [coe_ouVariance_of_ne_zero hb] at hu_le
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have : 0 ≤ -2 * b * (u : ℝ) := mul_nonneg (by linarith) u.coe_nonneg
    linarith
  · have hmul : (u : ℝ) * (2 * b) ≤ 1 - Real.exp (-2 * b * (t : ℝ)) :=
      (le_div_iff₀ (by linarith)).mp hu_le
    nlinarith [Real.exp_pos (-2 * b * (t : ℝ))]

private noncomputable def timeChangeOU (b : ℝ) (t u : ℝ≥0) : ℝ≥0 :=
  (-Real.log (1 - 2 * b * min (u : ℝ) (ouVariance b t : ℝ)) / (2 * b)).toNNReal

private lemma coe_timeChangeOU {b : ℝ} (hb : b ≠ 0) (t u : ℝ≥0) :
    (timeChangeOU b t u : ℝ) =
      -Real.log (1 - 2 * b * min (u : ℝ) (ouVariance b t : ℝ)) / (2 * b) := by
  set m : ℝ := min (u : ℝ) (ouVariance b t : ℝ)
  have hpos : 0 < 1 - 2 * b * m := by
    simpa [m, NNReal.coe_min] using one_sub_two_mul_pos hb (min_le_right u (ouVariance b t))
  have hm_nn : 0 ≤ m := le_min u.coe_nonneg (ouVariance b t).coe_nonneg
  rw [timeChangeOU, Real.coe_toNNReal]
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hlog : 0 ≤ Real.log (1 - 2 * b * m) := Real.log_nonneg (by nlinarith)
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have hlog : Real.log (1 - 2 * b * m) ≤ 0 := Real.log_nonpos hpos.le (by nlinarith)
    exact div_nonneg (by linarith) (by linarith)

private lemma timeChangeOU_zero {b : ℝ} (hb : b ≠ 0) (t : ℝ≥0) :
    timeChangeOU b t 0 = 0 := by ext; rw [coe_timeChangeOU hb]; simp

private lemma timeChangeOU_ouVariance {b : ℝ} (hb : b ≠ 0) (t : ℝ≥0) :
    timeChangeOU b t (ouVariance b t) = t := by
  ext; rw [coe_timeChangeOU hb, min_self, coe_ouVariance_of_ne_zero hb]
  have h1 : 1 - 2 * b * ((1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b)) =
      Real.exp (-2 * b * (t : ℝ)) := by field_simp [hb]; ring
  rw [h1, Real.log_exp]; field_simp [hb]

private lemma timeChangeOU_mono {b : ℝ} (hb : b ≠ 0) (t : ℝ≥0) :
    Monotone (timeChangeOU b t) := by
  intro u v huv
  rw [← NNReal.coe_le_coe, coe_timeChangeOU hb, coe_timeChangeOU hb]
  set mu : ℝ := min (u : ℝ) (ouVariance b t : ℝ)
  set mv : ℝ := min (v : ℝ) (ouVariance b t : ℝ)
  have hmuv : mu ≤ mv := min_le_min_right _ (NNReal.coe_le_coe.mpr huv)
  have hpos_u : 0 < 1 - 2 * b * mu := by
    simpa [mu, NNReal.coe_min] using one_sub_two_mul_pos hb (min_le_right u (ouVariance b t))
  have hpos_v : 0 < 1 - 2 * b * mv := by
    simpa [mv, NNReal.coe_min] using one_sub_two_mul_pos hb (min_le_right v (ouVariance b t))
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hlog := Real.log_le_log hpos_u (by nlinarith : 1 - 2 * b * mu ≤ 1 - 2 * b * mv)
    calc -Real.log (1 - 2 * b * mu) / (2 * b) = Real.log (1 - 2 * b * mu) / (-2 * b) := by ring
      _ ≤ Real.log (1 - 2 * b * mv) / (-2 * b) := div_le_div_of_nonneg_right hlog (by linarith)
      _ = -Real.log (1 - 2 * b * mv) / (2 * b) := by ring
  · have hlog := Real.log_le_log hpos_v (by nlinarith : 1 - 2 * b * mv ≤ 1 - 2 * b * mu)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma timeChangeOU_le {b : ℝ} (hb : b ≠ 0) (t u : ℝ≥0) :
    timeChangeOU b t u ≤ t := by
  rcases le_or_gt u (ouVariance b t) with hu | hu
  · exact (timeChangeOU_mono hb t hu).trans_eq (timeChangeOU_ouVariance hb t)
  · have heq : timeChangeOU b t u = timeChangeOU b t (ouVariance b t) := by
      simp only [timeChangeOU, min_eq_right (NNReal.coe_le_coe.mpr hu.le), min_self]
    rw [heq, timeChangeOU_ouVariance hb t]

private lemma continuous_timeChangeOU {b : ℝ} (hb : b ≠ 0) (t : ℝ≥0) :
    Continuous (timeChangeOU b t) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  have hpos : 0 < 1 - 2 * b * min (u : ℝ) (ouVariance b t : ℝ) := by
    simpa [NNReal.coe_min] using one_sub_two_mul_pos hb (min_le_right u (ouVariance b t))
  have hc_arg : Continuous fun x : ℝ≥0 ↦ 1 - 2 * b * min (x : ℝ) (ouVariance b t : ℝ) :=
    continuous_const.sub (continuous_const.mul (NNReal.continuous_coe.min continuous_const))
  exact continuous_real_toNNReal.continuousAt.comp
    (((hc_arg.continuousAt.log hpos.ne').neg).div_const (2 * b))

private lemma ouVariance_timeChangeOU {b : ℝ} (hb : b ≠ 0) (t u : ℝ≥0) :
    ouVariance b (timeChangeOU b t u) = min u (ouVariance b t) := by
  ext
  set m : ℝ := min (u : ℝ) (ouVariance b t : ℝ)
  have hpos : 0 < 1 - 2 * b * m := by
    simpa [m, NNReal.coe_min] using one_sub_two_mul_pos hb (min_le_right u (ouVariance b t))
  rw [coe_ouVariance_of_ne_zero hb, coe_timeChangeOU hb]
  have hmul : -2 * b * (-Real.log (1 - 2 * b * m) / (2 * b)) = Real.log (1 - 2 * b * m) := by
    field_simp [hb]
  rw [hmul, Real.exp_log hpos, NNReal.coe_min]
  change (1 - (1 - 2 * b * m)) / (2 * b) = m
  field_simp [hb]; ring

private lemma timeChangeOU_ouVariance_eq_of_le {b : ℝ} (hb : b ≠ 0) {s t : ℝ≥0} (hst : s ≤ t) :
    timeChangeOU b t (ouVariance b s) = s := by
  ext; rw [coe_timeChangeOU hb, min_eq_left (NNReal.coe_le_coe.mpr (ouVariance_mono b hst)),
    coe_ouVariance_of_ne_zero hb]
  have h1 : 1 - 2 * b * ((1 - Real.exp (-2 * b * (s : ℝ))) / (2 * b)) =
      Real.exp (-2 * b * (s : ℝ)) := by field_simp [hb]; ring
  rw [h1, Real.log_exp]; field_simp [hb]

private noncomputable def timeChangedOUProcess {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t u : ℝ≥0) (ω : Ω) : ℝ :=
  ouNormalizedState b y₀ W (timeChangeOU b t u) ω + (W (t + (u - ouVariance b t)) ω - W t ω)

private lemma continuous_timeChangedOUProcess {Ω : Type*} (b y₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hb : b ≠ 0) (t : ℝ≥0) {ω : Ω} (hW : Continuous (W · ω)) :
    Continuous (fun u ↦ timeChangedOUProcess b y₀ W t u ω) :=
  ((continuous_ouNormalizedState b y₀ hW).comp (continuous_timeChangeOU hb t)).add
    ((hW.comp (continuous_const.add (continuous_id.sub continuous_const))).sub continuous_const)

private noncomputable def timeChangedKernelLp (b : ℝ) (t u T : ℝ≥0) : Lp ℝ 2 (timeMeasure T) :=
  expNegKernelLp b (timeChangeOU b t u) T +
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (u - ouVariance b t)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)

private lemma timeChangedOUProcess_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ)
    {t u T : ℝ≥0} (htT : t + (u - ouVariance b t) ≤ T) :
    timeChangedOUProcess b y₀ W t u =ᵐ[P] hW.wienerIntegralL2 T (timeChangedKernelLp b t u T) := by
  have h1 := ouNormalizedState_ae_eq_wienerIntegralL2 hW hcont b y₀
    ((timeChangeOU_le hb t u).trans (le_self_add.trans htT))
  have hinc : hW.wienerIntegralL2 T (indicatorConstLp (μ := timeMeasure T) 2
      (s := Ioc t (t + (u - ouVariance b t))) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      hW.toL2 (t + (u - ouVariance b t)) - hW.toL2 t := by
    rw [hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le T
        (le_self_add : t ≤ t + (u - ouVariance b t)) (1 : ℝ),
      one_smul, min_eq_left htT, min_eq_left (le_self_add.trans htT)]
  have h2 : (fun ω ↦ W (t + (u - ouVariance b t)) ω - W t ω) =ᵐ[P]
      ⇑(hW.wienerIntegralL2 T (indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc t (t + (u - ouVariance b t))) measurableSet_Ioc
        (measure_ne_top _ _) (1 : ℝ))) := by
    rw [hinc]
    filter_upwards [Lp.coeFn_sub (hW.toL2 (t + (u - ouVariance b t))) (hW.toL2 t),
      hW.coeFn_toL2 (t + (u - ouVariance b t)), hW.coeFn_toL2 t] with ω hsub ha hb'
    rw [hsub, Pi.sub_apply, ha, hb']
  have hadd_lp : ⇑(hW.wienerIntegralL2 T (timeChangedKernelLp b t u T)) =ᵐ[P]
      ⇑(hW.wienerIntegralL2 T (expNegKernelLp b (timeChangeOU b t u) T)) +
        ⇑(hW.wienerIntegralL2 T (indicatorConstLp (μ := timeMeasure T) 2
          (s := Ioc t (t + (u - ouVariance b t))) measurableSet_Ioc
          (measure_ne_top _ _) (1 : ℝ))) := by
    rw [timeChangedKernelLp, map_add]; exact Lp.coeFn_add _ _
  filter_upwards [h1, h2, hadd_lp] with ω hω1 hω2 hω_add
  rw [timeChangedOUProcess, hω1, hω2, hω_add, Pi.add_apply]

private lemma inner_expNegKernelLp_indicatorConstLp {b : ℝ} (hb : b ≠ 0) {t u v T : ℝ≥0} :
    ⟪expNegKernelLp b (timeChangeOU b t u) T,
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (v - ouVariance b t)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)⟫_ℝ = 0 := by
  have hae : (fun r ↦ ⟪expNegKernelLp b (timeChangeOU b t u) T r,
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (v - ouVariance b t)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) r⟫_ℝ) =ᵐ[timeMeasure T] fun _ ↦ 0 := by
    filter_upwards [expNegKernelLp_coeFn b (timeChangeOU b t u) T,
      indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2)
        (s := Ioc t (t + (v - ouVariance b t))) (hs := measurableSet_Ioc)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with r h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]
    by_cases hr1 : r ∈ Ioc 0 (timeChangeOU b t u)
    · have hr2 : r ∉ Ioc t (t + (v - ouVariance b t)) :=
        fun h ↦ h.1.not_ge (hr1.2.trans (timeChangeOU_le hb t u))
      simp [hr2]
    · simp [hr1]
  rw [L2.inner_def, integral_congr_ae hae, integral_zero]

private lemma inner_timeChangedKernelLp {b : ℝ} (hb : b ≠ 0) {t u v T : ℝ≥0}
    (huv : u ≤ v) (hvT : t + (v - ouVariance b t) ≤ T) :
    ⟪timeChangedKernelLp b t u T, timeChangedKernelLp b t v T⟫_ℝ = (u : ℝ) := by
  have huT : t + (u - ouVariance b t) ≤ T := le_trans (by gcongr) hvT
  have hcross1 : ⟪expNegKernelLp b (timeChangeOU b t u) T,
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (v - ouVariance b t)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)⟫_ℝ = 0 :=
    inner_expNegKernelLp_indicatorConstLp hb
  have hcross2 : ⟪indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (u - ouVariance b t)))
      measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ),
      expNegKernelLp b (timeChangeOU b t v) T⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_expNegKernelLp_indicatorConstLp hb
  have hind : ⟪indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (u - ouVariance b t)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ),
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc t (t + (v - ouVariance b t)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)⟫_ℝ =
      ((u - ouVariance b t : ℝ≥0) : ℝ) := by
    have hinter : Ioc t (t + (u - ouVariance b t)) ∩ Ioc t (t + (v - ouVariance b t)) =
        Ioc t (t + (u - ouVariance b t)) :=
      inter_eq_left.mpr (Ioc_subset_Ioc_right (by gcongr))
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc,
      hinter, measureReal_def, timeMeasure_Ioc, min_eq_left huT]
    simp only [NNReal.coe_add, add_sub_cancel_left]
    rw [ENNReal.toReal_ofReal (u - ouVariance b t).coe_nonneg]
  simp only [timeChangedKernelLp, inner_add_left, inner_add_right]
  rw [inner_expNegKernelLp hb (timeChangeOU_mono hb t huv)
      ((timeChangeOU_le hb t v).trans (le_self_add.trans hvT)),
    hcross1, hcross2, hind, zero_add, add_zero, ouVariance_timeChangeOU hb t u]
  rcases le_or_gt u (ouVariance b t) with hu | hu
  · simp [min_eq_left hu, tsub_eq_zero_of_le hu]
  · simp only [min_eq_right hu.le, NNReal.coe_sub hu.le]; ring

private lemma lp_coeFn_finsetSum_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma isPreBrownianReal_timeChangedOUProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) :
    IsPreBrownianReal (timeChangedOUProcess b y₀ W t) P := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hG : IsGaussianProcess (timeChangedOUProcess b y₀ W t) P := ⟨fun I ↦ by
    let uMax : ℝ≥0 := I.sup id
    let T : ℝ≥0 := t + (uMax - ouVariance b t)
    have hcoord (i : I) : timeChangedOUProcess b y₀ W t i.1 =ᵐ[P]
        hW.wienerIntegralL2 T (timeChangedKernelLp b t i.1 T) :=
      timeChangedOUProcess_ae_eq_wienerIntegralL2 hW hcont hb y₀ (by
        have hle : i.1 ≤ uMax := Finset.le_sup (f := id) i.2
        dsimp only [T]; gcongr)
    have haemeas : AEMeasurable
        (fun ω ↦ I.restrict (timeChangedOUProcess b y₀ W t · ω)) P :=
      AEMeasurable.of_eval fun i ↦
        (Lp.stronglyMeasurable _).aemeasurable.congr (hcoord i).symm
    refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let g : Lp ℝ 2 (timeMeasure T) := ∑ i : I, c i • timeChangedKernelLp b t i.1 T
    have hae_g : ⇑(hW.wienerIntegralL2 T g) =ᵐ[P] fun ω ↦
        ∑ i : I, c i * hW.wienerIntegralL2 T (timeChangedKernelLp b t i.1 T) ω := by
      rw [show hW.wienerIntegralL2 T g =
          ∑ i : I, c i • hW.wienerIntegralL2 T (timeChangedKernelLp b t i.1 T) by
        simp [g, map_sum, map_smul]]
      exact lp_coeFn_finsetSum_smul Finset.univ c
        (fun i ↦ hW.wienerIntegralL2 T (timeChangedKernelLp b t i.1 T))
    have hae_L : L ∘ (fun ω ↦ I.restrict (timeChangedOUProcess b y₀ W t · ω)) =ᵐ[P]
        hW.wienerIntegralL2 T g := by
      filter_upwards [ae_all_iff.mpr hcoord, hae_g] with ω hω_c hω_g
      simp only [Function.comp_apply, Finset.restrict_def, hL_eq, hω_c, hω_g]
    refine ⟨0, ‖g‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas,
      Measure.map_congr hae_L, (hW.hasLaw_wienerIntegralL2 T g).map_eq]⟩
  refine hG.isPreBrownianReal_of_covariance (fun u ↦ ?_) (fun u v huv ↦ ?_)
  · rw [integral_congr_ae (timeChangedOUProcess_ae_eq_wienerIntegralL2 hW hcont hb y₀ le_rfl),
      hW.integral_wienerIntegralL2_eq_zero]
  · let T := t + (v - ouVariance b t)
    have hae_u := timeChangedOUProcess_ae_eq_wienerIntegralL2 hW hcont hb y₀
      (show t + (u - ouVariance b t) ≤ T by dsimp [T]; gcongr)
    have hae_v := timeChangedOUProcess_ae_eq_wienerIntegralL2 hW hcont hb y₀ (T := T) le_rfl
    have hcov : cov[timeChangedOUProcess b y₀ W t u, timeChangedOUProcess b y₀ W t v; P] =
        cov[hW.wienerIntegralL2 T (timeChangedKernelLp b t u T),
          hW.wienerIntegralL2 T (timeChangedKernelLp b t v T); P] := by
      simp only [covariance, integral_congr_ae hae_u, integral_congr_ae hae_v]
      refine integral_congr_ae ?_; filter_upwards [hae_u, hae_v] with ω h1 h2; rw [h1, h2]
    rw [hcov, hW.covariance_wienerIntegralL2, inner_timeChangedKernelLp hb huv le_rfl]

private lemma processRunningMax_timeChangedOUProcess_eq {Ω : Type*} {b : ℝ} (hb : b ≠ 0)
    (y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    processRunningMax (timeChangedOUProcess b y₀ W t) (ouVariance b t) ω =
      processRunningMax (ouNormalizedState b y₀ W) t ω := by
  rw [processRunningMax_def, processRunningMax_def]
  congr 1; ext x
  simp only [mem_image, mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨timeChangeOU b t u, timeChangeOU_le hb t u, ?_⟩
    simp [timeChangedOUProcess, tsub_eq_zero_of_le hu]
  · rintro ⟨s, hs, rfl⟩
    have hvar : ouVariance b s ≤ ouVariance b t := ouVariance_mono b hs
    refine ⟨ouVariance b s, hvar, ?_⟩
    simp [timeChangedOUProcess, timeChangeOU_ouVariance_eq_of_le hb hs, tsub_eq_zero_of_le hvar]

/-- **Lemma `lem: q dist`, Part 2 (reflection identity)**: for `b ≠ 0`, `y₀ : ℝ`, `t : ℝ≥0`,
and `0 < η`,
$$P\bigl(\sup_{0 \le s \le t} X_s^{(b)} > \eta\bigr) = 2\,P\bigl(X_t^{(b)} > \eta\bigr).$$ -/
theorem measure_lt_processRunningMax_ouNormalizedState {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    P {ω | η < processRunningMax (ouNormalizedState b y₀ W) t ω} =
      2 * P {ω | η < ouNormalizedState b y₀ W t ω} := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have h1 : {ω | η < processRunningMax (ouNormalizedState b y₀ W) 0 ω} = ∅ := by
      ext ω; simp [processRunningMax_zero, hη.not_gt]
    have h2 : {ω | η < ouNormalizedState b y₀ W 0 ω} = ∅ := by ext ω; simp [hη.not_gt]
    rw [h1, h2, measure_empty, mul_zero]
  · let u₀ := ouVariance b t
    have hu₀ : 0 < u₀ := ouVariance_pos_of_pos b (pos_iff_ne_zero.mpr ht0)
    let B_hat := timeChangedOUProcess b y₀ W t
    have hB_hat := isPreBrownianReal_timeChangedOUProcess hW (ae_of_all P hcont) hb y₀ t
    have hB_sm : ∀ u, StronglyMeasurable (B_hat u) := fun u ↦
      ((measurable_ouNormalizedState b y₀ hmeas hcont (timeChangeOU b t u)).add
        ((hmeas (t + (u - u₀))).sub (hmeas t))).stronglyMeasurable
    have hfilt := hB_hat.isFilteredPreBrownianReal_natural hB_sm
    have hrefl (n : ℕ) :
        P {ω | η + 1 / ((n : ℝ) + 1) ≤ processRunningMax (ouNormalizedState b y₀ W) t ω} =
          2 * P {ω | η + 1 / ((n : ℝ) + 1) ≤ ouNormalizedState b y₀ W t ω} := by
      have hB_refl := hfilt.measure_le_processRunningMax_eq_two_mul
        (fun ω ↦ continuous_timeChangedOUProcess b y₀ hb t (hcont ω))
        (fun ω ↦ by simp [timeChangedOUProcess, timeChangeOU_zero hb t])
        hu₀ (by positivity : 0 ≤ η + 1 / ((n : ℝ) + 1))
      have hlhs : {ω | η + 1 / ((n : ℝ) + 1) ≤ processRunningMax B_hat u₀ ω} =
          {ω | η + 1 / ((n : ℝ) + 1) ≤ processRunningMax (ouNormalizedState b y₀ W) t ω} := by
        ext ω; simp only [mem_ofPred_eq, B_hat]; rw [processRunningMax_timeChangedOUProcess_eq hb]
      have hrhs : {ω | η + 1 / ((n : ℝ) + 1) ≤ B_hat u₀ ω} =
          {ω | η + 1 / ((n : ℝ) + 1) ≤ ouNormalizedState b y₀ W t ω} := by
        ext ω; simp [B_hat, timeChangedOUProcess, timeChangeOU_ouVariance hb, u₀]
      rwa [hlhs, hrhs] at hB_refl
    have hset_lt (f : Ω → ℝ) : {ω | η < f ω} = ⋃ n : ℕ, {ω | η + 1 / ((n : ℝ) + 1) ≤ f ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    have hmono (f : Ω → ℝ) : Monotone (fun n : ℕ ↦ {ω | η + 1 / ((n : ℝ) + 1) ≤ f ω}) :=
      fun m n hmn ω hω ↦ by
        simp only [mem_ofPred_eq] at hω ⊢
        linarith [show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) by gcongr]
    rw [hset_lt, hset_lt, (hmono _).measure_iUnion, (hmono _).measure_iUnion, ENNReal.mul_iSup]
    congr 1; ext n; exact hrefl n

/-- Negation symmetry of `ouNormalizedState`:
`ouNormalizedState b y₀ (-W) t ω = -ouNormalizedState b y₀ W t ω`. -/
theorem ouNormalizedState_neg {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ouNormalizedState b y₀ (-W) t ω = -ouNormalizedState b y₀ W t ω := by
  rw [ouNormalizedState_eq, ouNormalizedState_eq]
  have hint : ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-b * u) * ((-W) u.toNNReal ω - (-W) 0 ω) =
      -∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-b * u) * (W u.toNNReal ω - W 0 ω) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hint]; simp only [Pi.neg_apply]; ring

/-- **Remark `rmk: sym` (sign-flip symmetry)**: negating `y₀` and flipping the sign of `linSol`
reverses the sign of the driving Brownian motion in `ouNormalizedState`. -/
theorem ouNormalizedState_neg_eq {Ω : Type*} (b y₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    -(Real.exp (-b * (t : ℝ)) * linSol b (-y₀) (fun r ↦ W r ω - W 0 ω) t + y₀) =
      ouNormalizedState b y₀ (-W) t ω := by
  rw [show Real.exp (-b * (t : ℝ)) * linSol b (-y₀) (fun r ↦ W r ω - W 0 ω) t + y₀ =
      ouNormalizedState b (-y₀) W t ω by rw [ouNormalizedState_def]; ring,
    ouNormalizedState_eq_zero_init b (-y₀) W t ω,
    ← ouNormalizedState_eq_zero_init b y₀ W t ω, ← ouNormalizedState_neg]

/-- Law of the sign-flipped normalized process `Real.exp (-b * t) * linSol b (-y₀) ... + y₀`. -/
theorem hasLaw_exp_neg_mul_linSol_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ Real.exp (-b * (t : ℝ)) * linSol b (-y₀) (fun r ↦ W r ω - W 0 ω) t + y₀)
      (gaussianReal 0 (ouVariance b t)) P := by
  have heq : (fun ω ↦ Real.exp (-b * (t : ℝ)) * linSol b (-y₀) (fun r ↦ W r ω - W 0 ω) t + y₀) =
      fun ω ↦ -(ouNormalizedState b y₀ (-W) t ω) := by
    ext ω; rw [← ouNormalizedState_neg_eq, neg_neg]
  rw [heq]
  have hlaw := ouNormalizedState_hasLaw hW.neg
    (hcont.mono fun ω h ↦ show Continuous (fun x ↦ (-W) x ω) from h.neg) hb y₀ t
  change HasLaw (-ouNormalizedState b y₀ (-W) t) (gaussianReal 0 (ouVariance b t)) P
  simpa only [neg_zero] using gaussianReal_neg hlaw

/-- Absolute-value running-maximum tail bound:
$$P\bigl(\sup_{0 \le s \le t} |X_s^{(b)}| > \eta\bigr) \le 4\,P\bigl(X_t^{(b)} > \eta\bigr).$$ -/
theorem measure_lt_processRunningMax_abs_ouNormalizedState_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) (t : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    P {ω | η < processRunningMax (fun s ω' ↦ |ouNormalizedState b y₀ W s ω'|) t ω} ≤
      4 * P {ω | η < ouNormalizedState b y₀ W t ω} := by
  let hcont_neg (ω : Ω) : Continuous (fun x ↦ (-W) x ω) := (hcont ω).neg
  have hsub : {ω | η < processRunningMax (fun s ω' ↦ |ouNormalizedState b y₀ W s ω'|) t ω} ⊆
      {ω | η < processRunningMax (ouNormalizedState b y₀ W) t ω} ∪
        {ω | η < processRunningMax (ouNormalizedState b y₀ (-W)) t ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    obtain ⟨s, hs, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax
      (X := fun s ω' ↦ |ouNormalizedState b y₀ W s ω'|)
      ((continuous_ouNormalizedState b y₀ (hcont ω)).abs) t
    rw [← hs_eq] at hω
    rcases lt_abs.mp hω with hpos | hneg
    · exact Or.inl (hpos.trans_le (le_processRunningMax_of_mem_Icc
        (continuous_ouNormalizedState b y₀ (hcont ω)) hs))
    · refine Or.inr ?_; rw [← ouNormalizedState_neg b y₀ W s ω] at hneg
      exact hneg.trans_le (le_processRunningMax_of_mem_Icc
        (X := ouNormalizedState b y₀ (-W)) (continuous_ouNormalizedState b y₀ (hcont_neg ω)) hs)
  have h1 := measure_lt_processRunningMax_ouNormalizedState hW hmeas hcont hb y₀ t hη
  have h2 := measure_lt_processRunningMax_ouNormalizedState hW.neg
    (fun s ↦ (hmeas s).neg) hcont_neg hb y₀ t hη
  have hlaw_eq : P {ω | η < ouNormalizedState b y₀ (-W) t ω} =
      P {ω | η < ouNormalizedState b y₀ W t ω} := by
    have hlaw1 := ouNormalizedState_hasLaw hW (ae_of_all P hcont) hb y₀ t
    have hlaw2 := ouNormalizedState_hasLaw hW.neg (ae_of_all P hcont_neg) hb y₀ t
    rw [hlaw1.measure_eq measurableSet_Ioi, hlaw2.measure_eq measurableSet_Ioi]
  calc P {ω | η < processRunningMax (fun s ω' ↦ |ouNormalizedState b y₀ W s ω'|) t ω}
      ≤ P ({ω | η < processRunningMax (ouNormalizedState b y₀ W) t ω} ∪
          {ω | η < processRunningMax (ouNormalizedState b y₀ (-W)) t ω}) := measure_mono hsub
    _ ≤ P {ω | η < processRunningMax (ouNormalizedState b y₀ W) t ω} +
          P {ω | η < processRunningMax (ouNormalizedState b y₀ (-W)) t ω} := measure_union_le _ _
    _ = 4 * P {ω | η < ouNormalizedState b y₀ W t ω} := by rw [h1, h2, hlaw_eq]; ring

end ReflectionAndSymmetry

/-! ### 4. Exponential Approximations and Gaussian Tail Inequalities (`rmk: e approx`) -/

section ExponentialAndGaussianBounds

/-- Small-argument two-sided bound on $1 - e^{-x}$ for $x \in [0, 1/10]$:
$\frac{10}{11} x \le 1 - e^{-x} \le x$. -/
theorem one_sub_exp_neg_bounds_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    (10 / 11 : ℝ) * x ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hsub : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
  have hfrac : (10 / 11 : ℝ) * x ≤ x / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- Symmetric small-argument bounds on `ouVariance b t` when `|b * t| ≤ 1 / 10`:
$(5 / 6) t \le \mathrm{ouVariance}(b, t) \le (5 / 4) t$. -/
theorem ouVariance_bounds_of_abs_mul_le {b : ℝ} (hb : b ≠ 0) {t : ℝ≥0}
    (hbt : |b * (t : ℝ)| ≤ 1 / 10) :
    (5 / 6 : ℝ) * (t : ℝ) ≤ (ouVariance b t : ℝ) ∧
      (ouVariance b t : ℝ) ≤ (5 / 4 : ℝ) * (t : ℝ) := by
  rw [coe_ouVariance_of_ne_zero hb]
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · rw [← ht0]; simp
  have habs_2 : |2 * b * (t : ℝ)| ≤ 1 / 5 := by
    rw [show 2 * b * (t : ℝ) = 2 * (b * (t : ℝ)) by ring, abs_mul, abs_two]; linarith
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · let y : ℝ := -2 * b * (t : ℝ)
    have hy0 : 0 < y := by dsimp only [y]; nlinarith
    have hy1 : y ≤ 1 / 5 :=
      (show y = -(2 * b * (t : ℝ)) by dsimp [y]; ring) ▸ (neg_le_abs _).trans habs_2
    have hexp_ub : Real.exp y ≤ 1 / (1 - y) := by
      have he : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      rw [le_div_iff₀ (by linarith)]; nlinarith [Real.exp_pos y, Real.add_one_le_exp (-y)]
    have hnum_ub : Real.exp y - 1 ≤ y / (1 - y) := by
      have hsub : 1 / (1 - y) - 1 = y / (1 - y) := by field_simp [show 1 - y ≠ 0 by linarith]; ring
      linarith
    rw [show (1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b) = (t : ℝ) * ((Real.exp y - 1) / y) by
      dsimp only [y]; field_simp [hb, ht_pos.ne']; ring]
    have hratio_lb : (5 / 6 : ℝ) ≤ (Real.exp y - 1) / y := by
      have h1 : (1 : ℝ) ≤ (Real.exp y - 1) / y :=
        (le_div_iff₀ hy0).mpr (by linarith [Real.add_one_le_exp y])
      linarith
    have hratio_ub : (Real.exp y - 1) / y ≤ 5 / 4 := by
      have h1 : (Real.exp y - 1) / y ≤ 1 / (1 - y) := by
        rw [div_le_div_iff₀ hy0 (by linarith)]
        calc (Real.exp y - 1) * (1 - y) ≤ (y / (1 - y)) * (1 - y) :=
              mul_le_mul_of_nonneg_right hnum_ub (by linarith)
          _ = 1 * y := by field_simp [show 1 - y ≠ 0 by linarith]
      exact h1.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · let x : ℝ := 2 * b * (t : ℝ)
    have hx0 : 0 < x := by dsimp only [x]; nlinarith
    have hx1 : x ≤ 1 / 5 := (le_abs_self _).trans habs_2
    have hexp_neg_ub : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
    have hnum_lb : x / (1 + x) ≤ 1 - Real.exp (-x) := by
      have hsub : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
      linarith
    rw [show (1 - Real.exp (-2 * b * (t : ℝ))) / (2 * b) = (t : ℝ) * ((1 - Real.exp (-x)) / x) by
      dsimp only [x]; field_simp [hb, ht_pos.ne']]
    have hratio_lb : (5 / 6 : ℝ) ≤ (1 - Real.exp (-x)) / x := by
      have h1 : 1 / (1 + x) ≤ (1 - Real.exp (-x)) / x := by
        rw [div_le_div_iff₀ (by linarith) hx0]
        calc 1 * x = (x / (1 + x)) * (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]
          _ ≤ (1 - Real.exp (-x)) * (1 + x) := mul_le_mul_of_nonneg_right hnum_lb (by linarith)
      exact (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith :
        (5 / 6 : ℝ) ≤ 1 / (1 + x)).trans h1
    have hratio_ub : (1 - Real.exp (-x)) / x ≤ 5 / 4 := by
      have h1 : (1 - Real.exp (-x)) / x ≤ 1 :=
        (div_le_one hx0).mpr (by linarith [Real.add_one_le_exp (-x)])
      linarith
    exact ⟨by nlinarith, by nlinarith⟩

/-- Large-argument bound for $1 - e^{-x}$: for $1 / 10 \le x$, $1 / 11 \le 1 - e^{-x} < 1$. -/
theorem one_sub_exp_neg_bounds_large {x : ℝ} (hx : 1 / 10 ≤ x) :
    (1 / 11 : ℝ) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) < 1 := by
  have hexp_lb : (11 / 10 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_le : Real.exp (-x) ≤ 10 / 11 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hexp_lb).trans (by norm_num)
  exact ⟨by linarith, by linarith [Real.exp_pos (-x)]⟩

/-- Large-argument bound on `ouVariance b t` for positive drift `0 < b` and `1 / 10 ≤ b * t`:
$(1 / 12) / b \le \mathrm{ouVariance}(b, t) < 1 / (2b)$. -/
theorem ouVariance_bounds_of_pos_large {b : ℝ} (hb : 0 < b) {t : ℝ≥0}
    (hbt : 1 / 10 ≤ b * (t : ℝ)) :
    (1 / 12 : ℝ) / b ≤ (ouVariance b t : ℝ) ∧ (ouVariance b t : ℝ) < 1 / (2 * b) := by
  rw [coe_ouVariance_of_ne_zero hb.ne']
  have hexp_lb : (6 / 5 : ℝ) ≤ Real.exp (2 * b * (t : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * b * (t : ℝ))]
  have hexp_le : Real.exp (-2 * b * (t : ℝ)) ≤ 5 / 6 := by
    rw [show -2 * b * (t : ℝ) = -(2 * b * (t : ℝ)) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp_lb).trans (by norm_num)
  exact ⟨by rw [div_le_div_iff₀ hb (by linarith)]; nlinarith,
    by rw [div_lt_div_iff_of_pos_right (by linarith)]; linarith [Real.exp_pos (-2 * b * (t : ℝ))]⟩

/-- Factorial-power exponential decay: for every `N : ℕ` and `0 < x`,
$\exp(-x) \le N! \, x^{-N}$. -/
theorem exp_neg_le_factorial_div_pow (N : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (N.factorial : ℝ) * x ^ (-(N : ℤ)) := by
  have hpow : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx.le N
  have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
    div_pos (pow_pos hx N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hinv := inv_anti₀ hpos hpow
  rwa [← Real.exp_neg, inv_div, div_eq_mul_inv, ← zpow_natCast x N, ← zpow_neg] at hinv

/-- Gaussian upper tail bound for `HasLaw X (gaussianReal 0 v) P`:
for `0 < v` and `0 ≤ a`,
$P(\{X > a\}) \le \mathrm{ENNReal.ofReal}(\frac{1}{2} e^{-a^2 / (2v)})$. -/
theorem measure_lt_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasLaw X (gaussianReal 0 v) P)
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a < X ω} ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-a ^ 2 / (2 * (v : ℝ)))) := by
  have hmeas : P {ω | a < X ω} = gaussianReal 0 v (Ioi a) := hX.measure_eq measurableSet_Ioi
  rw [hmeas]
  have hreal : (gaussianReal 0 v).real (Ioi a) = gaussianQ (a / √(v : ℝ)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' a, zero_sub,
      neg_div, ← gaussianQ_eq_cdf_neg]
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg ha (Real.sqrt_nonneg (v : ℝ)))
  have hsq : -(a / √(v : ℝ)) ^ 2 / 2 = -a ^ 2 / (2 * (v : ℝ)) := by
    rw [div_pow, Real.sq_sqrt v.coe_nonneg]; field_simp [hv.ne']
  rw [hsq, ← hreal] at hq
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 v) (Ioi a)), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hq

/-- Two-sided strict Gaussian tail bound for `HasLaw X (gaussianReal 0 v) P`:
for `0 < v` and `0 ≤ a`,
$P(\{|X| > a\}) \le \mathrm{ENNReal.ofReal}(e^{-a^2 / (2v)})$. -/
theorem measure_lt_abs_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasLaw X (gaussianReal 0 v) P)
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a < |X ω|} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * (v : ℝ)))) := by
  have hsub : {ω | a < |X ω|} ⊆ {ω | a < X ω} ∪ {ω | a < -X ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢; exact lt_abs.mp hω
  have hneg : HasLaw (fun ω ↦ -X ω) (gaussianReal 0 v) P := by
    simpa only [Pi.neg_def, neg_zero] using gaussianReal_neg hX
  calc P {ω | a < |X ω|}
      ≤ P ({ω | a < X ω} ∪ {ω | a < -X ω}) := measure_mono hsub
    _ ≤ P {ω | a < X ω} + P {ω | a < -X ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-a ^ 2 / (2 * (v : ℝ)))) +
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-a ^ 2 / (2 * (v : ℝ)))) :=
        add_le_add (measure_lt_gaussianReal hv hX ha) (measure_lt_gaussianReal hv hneg ha)
    _ = ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * (v : ℝ)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Two-sided non-strict Gaussian tail bound for `HasLaw X (gaussianReal 0 v) P`:
for `0 < v` and `0 ≤ a`,
$P(\{|X| \ge a\}) \le \mathrm{ENNReal.ofReal}(e^{-a^2 / (2v)})$. -/
theorem measure_le_abs_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hX : HasLaw X (gaussianReal 0 v) P)
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ |X ω|} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * (v : ℝ)))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have := hX.isProbabilityMeasure
    simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  · have := nullSingletonClass_gaussianReal (μ := 0) hv.ne'
    have hmeas_eq : P {ω | |X ω| = a} = 0 := by
      have hsub : {ω | |X ω| = a} ⊆ {ω | X ω = a} ∪ {ω | X ω = -a} := fun ω hω ↦ by
        simp only [mem_ofPred_eq, mem_union] at hω ⊢; exact eq_or_eq_neg_of_abs_eq hω
      have hp : P {ω | X ω = a} = 0 :=
        (hX.measure_eq (measurableSet_singleton a)).trans (measure_singleton a)
      have hn : P {ω | X ω = -a} = 0 :=
        (hX.measure_eq (measurableSet_singleton (-a))).trans (measure_singleton (-a))
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (by rw [hp, hn]; simp)))
    have hae : ({ω | a ≤ |X ω|} : Set Ω) =ᵐ[P] {ω | a < |X ω|} := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun ω ⟨hle, hnot⟩ ↦ ?_) hmeas_eq,
        measure_mono_null (fun ω ⟨hlt, hnot⟩ ↦ ?_) measure_empty⟩
      · simp only [mem_ofPred_eq, not_lt] at hle hnot; exact le_antisymm hnot hle
      · simp only [mem_ofPred_eq, not_le] at hlt hnot; linarith
    rw [measure_congr hae]
    exact measure_lt_abs_gaussianReal hv hX ha

end ExponentialAndGaussianBounds

end Papers.arxiv_2109_06350

end
