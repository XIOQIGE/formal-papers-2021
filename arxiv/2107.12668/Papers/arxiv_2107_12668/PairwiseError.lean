module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2107_12668.SystemModel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Pairwise Error Probability Analysis for PS-NOMA

This module formalizes the maximum-likelihood (ML) pairwise error probability (PEP) analysis of
Section III-B.1 (Equations (26)–(29)), the PEP portion of Section III-B.2 (Equations (32)–(34) and
Craig's integral in Equation (38)), and Appendix A ("Proof of (c)", Equations (A.1)–(A.3)) of
X. Pei, Y. Chen, M. Wen, H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access
Based on NOMA with Power Level Modulation"*, `arXiv:2107.12668v1`, under standard Lean axioms.

Building on `ProbabilityTheory.gaussianQ` and `InformationTheory.complexGaussian1D 0 N0`, we derive
Craig's integral representation of $Q(x)$ on $(0, \pi/2)$, establish the Gaussian pushforward
law, mean, and variance of the pairwise decision variable $\mathcal{D}$, prove the unconditional
signed ML PEP identity, prove that $\Pr(s_B \to \hat{s}_B \mid h) =
Q(\sqrt{|h|^2 / (2 N_0^{\mathrm{equal}})})$ holds unconditionally for all distinct joint symbols
at $N = 2$ with $2$-PAM whenever $0 \le p_A(l) < 1/2$, exhibit $4$-PAM counterexamples where
inter-user interference reverses or annihilates $|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}$,
and evaluate the closed-form Rayleigh-fading PEP integral.

## Main declarations

* `Papers.arxiv_2107_12668.measureReal_Ioi_gaussianReal_eq_gaussianQ`,
  `Papers.arxiv_2107_12668.craigIntegralQ`,
  `Papers.arxiv_2107_12668.gaussianQ_eq_craigIntegralQ`,
  `Papers.arxiv_2107_12668.gaussianQ_eq_craig_integral`.
* `Papers.arxiv_2107_12668.jointSymbolDiffB`, `Papers.arxiv_2107_12668.nearUserComponent`,
  `Papers.arxiv_2107_12668.interferencePlusNoise`, `Papers.arxiv_2107_12668.pepDecisionVar`,
  `Papers.arxiv_2107_12668.pepDecisionMean`, `Papers.arxiv_2107_12668.pepDecisionVariance`,
  `Papers.arxiv_2107_12668.map_pepDecisionVar_complexGaussian1D`,
  `Papers.arxiv_2107_12668.integral_pepDecisionVar_complexGaussian1D`,
  `Papers.arxiv_2107_12668.variance_pepDecisionVar_complexGaussian1D`,
  `Papers.arxiv_2107_12668.variance_re_star_mul_ne_pepDecisionVariance`.
* `Papers.arxiv_2107_12668.measureReal_pepDecisionVar_gt_zero_eq_gaussianQ`,
  `Papers.arxiv_2107_12668.measureReal_mlJointDistSq_lt_eq_gaussianQ`,
  `Papers.arxiv_2107_12668.equivalentNoiseVar`, `Papers.arxiv_2107_12668.conditionalPep`,
  `Papers.arxiv_2107_12668.measureReal_mlJointDistSq_lt_eq_conditionalPep`,
  `Papers.arxiv_2107_12668.measureReal_mlJointDistSq_lt_eq_conditionalPep_two_two`,
  `Papers.arxiv_2107_12668.measureReal_mlJointDistSq_lt_ne_conditionalPep_four_pam`,
  `Papers.arxiv_2107_12668.fourPam_interferenceAdjustedDist_zero`,
  `Papers.arxiv_2107_12668.measureReal_mlJointDistSq_lt_eq_half_four_pam_zero`.
* `Papers.arxiv_2107_12668.integral_gaussianQ_sqrt_mul_exp`,
  `Papers.arxiv_2107_12668.rayleighPep`, `Papers.arxiv_2107_12668.strictMonoOn_rayleighPep`,
  `Papers.arxiv_2107_12668.tendsto_rayleighPep_atTop`,
  `Papers.arxiv_2107_12668.integral_gaussianQ_rayleighChannelSqPDF`,
  `Papers.arxiv_2107_12668.integral_conditionalPep_rayleighChannelSqPDF`,
  `Papers.arxiv_2107_12668.integral_conditionalPep_complexGaussian1D`,
  `Papers.arxiv_2107_12668.rayleighPepLiteralUA`,
  `Papers.arxiv_2107_12668.integral_gaussianQ_rayleighChannelSqPDF_ne_rayleighPepLiteralUA`,
  `Papers.arxiv_2107_12668.benchmark_equivalentNoiseVar_eq`,
  `Papers.arxiv_2107_12668.benchmark_integral_conditionalPep_ne_rayleighPepLiteralUA`.

## Source correspondence

* Section III-B.2, Equation (38) (`xypei_noma_sm_jsac.tex`, lines 485–487):
  `craigIntegralQ`, `gaussianQ_eq_craigIntegralQ`, `gaussianQ_eq_craig_integral`.
* Section III-B.1, Equations (26)–(27), Section III-B.2, Equation (32), and Appendix A,
  Equations (A.1)–(A.3) (`xypei_noma_sm_jsac.tex`, lines 383–394, 455–460, 796–811):
  `jointSymbolDiffB`, `nearUserComponent`, `interferencePlusNoise`, `mlJointDistSq_sub_eq_step_a`,
  `mlJointDistSq_sub_eq_step_b`, `pepDecisionVar`, `pepDecisionMean`, `pepDecisionVariance`,
  `map_pepDecisionVar_complexGaussian1D`,
  `integral_pepDecisionVar_complexGaussian1D`,
  `variance_pepDecisionVar_complexGaussian1D`,
  `measureReal_mlJointDistSq_lt_eq_gaussianQ`, `equivalentNoiseVar`, `conditionalPep`,
  `measureReal_mlJointDistSq_lt_eq_conditionalPep`,
  `measureReal_mlJointDistSq_lt_eq_conditionalPep_two_two`.
* Section III-B.1, Equations (28)–(29) and Section III-B.2, Equations (33)–(34)
  (`xypei_noma_sm_jsac.tex`, lines 395–405, 462–470):
  `integral_gaussianQ_sqrt_mul_exp`, `rayleighPep`, `strictMonoOn_rayleighPep`,
  `tendsto_rayleighPep_atTop`, `integral_gaussianQ_rayleighChannelSqPDF`,
  `integral_conditionalPep_rayleighChannelSqPDF`, `integral_conditionalPep_complexGaussian1D`,
  `rayleighPepLiteralUA`, `benchmark_equivalentNoiseVar_eq`,
  `benchmark_integral_conditionalPep_ne_rayleighPepLiteralUA`.

## Formalization notes

* In Section III-B.1, Equation (26) step `(c)` (line 388) and Section III-B.2, Equation (32)
  (line 458, `arXiv:2107.12668v1`), simplifying Appendix A's signed expression
  $Q(-\mathbb{E}\{\mathcal{D}\} / \sqrt{\mathrm{Var}\{\mathcal{D}\}})$ to `conditionalPep`
  replaces $u$ by $\sqrt{u^2} = |u|$ and requires
  $0 \le |\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}$ (and $0 < u$ for $N_0^{\mathrm{equal}}$
  in Equations (27) and (29) to be finite). This holds unconditionally at $N = 2$,
  $M_A = M_B = 2$ on $0 \le p_A(l) < 1/2$
  (`measureReal_mlJointDistSq_lt_eq_conditionalPep_two_two`), whereas at $M_B = 4$ with
  $p_A = [9/20, 9/20]$ the sign reverses
  (`measureReal_mlJointDistSq_lt_ne_conditionalPep_four_pam`), and at $M_B = 4$ with
  $p_A = [1/6, 1/6]$ the interference-adjusted distance $u$ vanishes while
  $\|\Delta x_B\|^2 = 2/3 > 0$ (`fourPam_interferenceAdjustedDist_zero`), making Eq. (27)'s
  denominator vanish while the exact conditional PEP and Rayleigh-averaged PEP equal $1/2$
  (`measureReal_mlJointDistSq_lt_eq_half_four_pam_zero`), matching the continuous
  $N_0^{\mathrm{equal}} \to +\infty$ limit of `rayleighPep` (`tendsto_rayleighPep_atTop`).
* In Section III-B.2, Equation (34) (`\label{PEP_of_xB_ua}`, line 468, `arXiv:2107.12668v1`),
  integrating $Q(\sqrt{|h_A|^2 / (2 N_0^{\mathrm{equal}})})$ against $p_{|h_A|^2}$ is printed
  with bare $N_0$ instead of $N_0^{\mathrm{equal}}$
  (`benchmark_integral_conditionalPep_ne_rayleighPepLiteralUA`).
* In Appendix A, Equation (A.3) (line 809, `arXiv:2107.12668v1`), the middle expression writes
  $\mathrm{Var}\{n_B^* h_B \Delta x_B\}$ instead of
  $\mathrm{Var}\{-2\mathcal{R}\{n_B^* h_B \Delta x_B\}\}$ while stating the true variance
  $2 N_0 |h_B \Delta x_B|^2$ of $\mathcal{D}$ (`variance_re_star_mul_ne_pepDecisionVariance`).
-/

public section
noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Filter Set Complex TauCeti InformationTheory
open scoped BigOperators ComplexOrder Topology NNReal ENNReal

/-! ### Gaussian Tail Helpers and Craig's Integral Representation -/

/-- Upper bound $Q(x) \le 1$ on $\mathbb{R}$. -/
theorem gaussianQ_le_one (x : ℝ) : gaussianQ x ≤ 1 := (gaussianQ_lt_one x).le

/-- Injectivity of `ProbabilityTheory.gaussianQ` on $\mathbb{R}$. -/
theorem gaussianQ_injective : Function.Injective gaussianQ := strictAnti_gaussianQ.injective

/-- For $x > 0$, the standard Gaussian tail satisfies $Q(x) < 1 / 2$. -/
theorem gaussianQ_lt_half_of_pos {x : ℝ} (hx : 0 < x) : gaussianQ x < 1 / 2 := by
  rw [← gaussianQ_zero]; exact strictAnti_gaussianQ hx

/-- Upper tail $(\mathcal{N}(m, v))((x, \infty)) = Q((x - m) / \sqrt{v})$ for $v \ne 0$. -/
theorem measureReal_Ioi_gaussianReal_eq_gaussianQ (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Set.Ioi x) = gaussianQ ((x - m) / Real.sqrt (v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv x, gaussianQ_eq_cdf_neg]
  congr 1; ring

/-- Craig's definite integral $\frac{1}{\pi}\int_0^{\pi/2}\exp(-x^2 / (2\sin^2\psi))\,d\psi$. -/
def craigIntegralQ (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ ψ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2))

/-- Unfolding formula for `craigIntegralQ`. -/
theorem craigIntegralQ_def (x : ℝ) : craigIntegralQ x =
    Real.pi⁻¹ * ∫ ψ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)) := (rfl)

/-- Interval-integral form of `craigIntegralQ` over $(0, \pi/2)$. -/
theorem craigIntegralQ_eq_intervalIntegral (x : ℝ) : craigIntegralQ x =
    Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)) := by
  rw [craigIntegralQ_def, intervalIntegral.integral_of_le (by positivity),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- At the origin, Craig's integral evaluates to $1/2$. -/
@[simp] theorem craigIntegralQ_zero : craigIntegralQ 0 = 1 / 2 := by
  rw [craigIntegralQ_eq_intervalIntegral]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp [Real.pi_ne_zero]

private lemma continuous_craigIntegralQ : Continuous craigIntegralQ := by
  rw [show craigIntegralQ = fun x ↦
      Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)) from
    funext craigIntegralQ_eq_intervalIntegral]
  refine continuous_const.mul
    (intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ intervalIntegrable_const
      (Filter.Eventually.of_forall fun _ _ ↦ by fun_prop))
  intro x; refine Filter.Eventually.of_forall fun ψ _ ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

private lemma hasDerivAt_craigIntegrand (x ψ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * Real.sin ψ ^ 2)))
      (-(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)))) x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * Real.sin ψ ^ 2))
      (-(2 * x) / (2 * Real.sin ψ ^ 2)) x := by
    simpa [pow_one] using ((hasDerivAt_pow 2 x).neg).div_const (2 * Real.sin ψ ^ 2)
  refine hquad.exp.congr_deriv ?_
  by_cases hsin : Real.sin ψ = 0
  · simp [hsin]
  · field_simp [pow_ne_zero 2 hsin]

private lemma norm_craigIntegrandDeriv_le {x : ℝ} (hx : 0 < x) (ψ : ℝ) :
    ‖-(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)))‖ ≤ 2 / x := by
  by_cases hsin : Real.sin ψ = 0
  · rw [hsin, zero_pow two_ne_zero, div_zero, zero_mul, neg_zero, norm_zero]; positivity
  · have hsin2 : 0 < Real.sin ψ ^ 2 := sq_pos_of_ne_zero hsin
    let u : ℝ := x ^ 2 / (2 * Real.sin ψ ^ 2)
    have hu_le : u * Real.exp (-u) ≤ 1 := by
      have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [norm_neg, Real.norm_of_nonneg (by positivity), le_div_iff₀ hx]
    have hprod : (x / 2) * (x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2))) =
        u * Real.exp (-u) := by
      have hneg : -x ^ 2 / (2 * Real.sin ψ ^ 2) = -u := by dsimp [u]; ring
      rw [hneg]; dsimp [u]; field_simp [hsin2.ne']
    nlinarith

private lemma integral_craigIntegrandDeriv {x : ℝ} (hx : 0 < x)
    (hint : IntegrableOn
      (fun ψ : ℝ ↦ -(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2))))
      (Set.Ioo 0 (Real.pi / 2))) :
    (∫ ψ in Set.Ioo 0 (Real.pi / 2),
      -(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)))) =
      -Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) := by
  let g : ℝ → ℝ := fun ψ ↦ Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2) *
      Real.erf (x * Real.cos ψ / (Real.sqrt 2 * Real.sin ψ))
  have hg_deriv : ∀ ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt g (-(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)))) ψ := by
    intro ψ hψ
    have hsin_ne : Real.sin ψ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])).ne'
    have hcot : HasDerivAt (fun t ↦ Real.cos t / Real.sin t) (-1 / Real.sin ψ ^ 2) ψ := by
      refine ((Real.hasDerivAt_cos ψ).div (Real.hasDerivAt_sin ψ) hsin_ne).congr_deriv ?_
      have hnum : -Real.sin ψ * Real.sin ψ - Real.cos ψ * Real.cos ψ = -1 := by
        linear_combination -(Real.sin_sq_add_cos_sq ψ)
      rw [hnum]
    have hu_deriv : HasDerivAt (fun t ↦ x * Real.cos t / (Real.sqrt 2 * Real.sin t))
        ((x / Real.sqrt 2) * (-1 / Real.sin ψ ^ 2)) ψ := by
      rw [show (fun t ↦ x * Real.cos t / (Real.sqrt 2 * Real.sin t)) =
        fun t ↦ (x / Real.sqrt 2) * (Real.cos t / Real.sin t) from funext fun _ ↦ by ring]
      exact hcot.const_mul (x / Real.sqrt 2)
    refine (((TauCeti.Real.hasDerivAt_erf _).comp ψ hu_deriv).const_mul
      (Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2))).congr_deriv ?_
    have hexp :
        Real.exp (-x ^ 2 / 2) * Real.exp (-(x * Real.cos ψ / (Real.sqrt 2 * Real.sin ψ)) ^ 2) =
          Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)) := by
      rw [← Real.exp_add]; congr 1
      have hcos2 : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hcos2]; field_simp [hsin_ne]; ring
    have hconst : Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) * (x / Real.sqrt 2) = x := by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [Real.sqrt_div Real.pi_pos.le]; field_simp [hpi, h2]; rw [Real.sq_sqrt zero_le_two]
    linear_combination
      -(1 / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2))) * hconst -
        (Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) * (x / Real.sqrt 2) /
          Real.sin ψ ^ 2) * hexp
  have hint_ivl : IntervalIntegrable
      (fun ψ : ℝ ↦ -(x / Real.sin ψ ^ 2 * Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2))))
      volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mpr hint
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 (Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2))) := by
    have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ψ hψ
      exact Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hcos_gt : Tendsto (fun ψ : ℝ ↦ x * Real.cos ψ / Real.sqrt 2) (𝓝[>] 0)
        (𝓝 (x / Real.sqrt 2)) := by
      have hc : Continuous (fun ψ : ℝ ↦ x * Real.cos ψ / Real.sqrt 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hu_top : Tendsto (fun ψ : ℝ ↦ x * Real.cos ψ / (Real.sqrt 2 * Real.sin ψ))
        (𝓝[>] 0) atTop := by
      refine (Filter.Tendsto.pos_mul_atTop (div_pos hx (Real.sqrt_pos.mpr zero_lt_two))
        hcos_gt hsin_gt.inv_tendsto_nhdsGT_zero).congr fun ψ ↦ ?_
      simp only [Pi.inv_apply]; ring
    simpa [g] using (TauCeti.Real.tendsto_erf_atTop.comp hu_top).const_mul
      (Real.sqrt (Real.pi / 2) * Real.exp (-x ^ 2 / 2))
  have hg_pi : Tendsto g (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hden_ne : Real.sqrt 2 * Real.sin (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two, mul_one]; exact (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hcont : ContinuousAt g (Real.pi / 2) :=
      continuousAt_const.mul <| TauCeti.Real.continuous_erf.continuousAt.comp <|
        (continuousAt_const.mul Real.continuous_cos.continuousAt).div
          (continuousAt_const.mul Real.continuous_sin.continuousAt) hden_ne
    have hval : g (Real.pi / 2) = 0 := by simp [g, Real.cos_pi_div_two, TauCeti.Real.erf_zero]
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (half_pos Real.pi_pos)
      hg_deriv hint_ivl hg_zero hg_pi, zero_sub, neg_mul]

private lemma hasDerivAt_craigIntegralQ {x : ℝ} (hx : 0 < x) :
    HasDerivAt craigIntegralQ (-gaussianPDFReal 0 1 x) x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))
  have hμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun t ψ ↦ Real.exp (-t ^ 2 / (2 * Real.sin ψ ^ 2))
  let F' : ℝ → ℝ → ℝ := fun t ψ ↦
    -(t / Real.sin ψ ^ 2 * Real.exp (-t ^ 2 / (2 * Real.sin ψ ^ 2)))
  have hs : Set.Ioo (x / 2) (2 * x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_int : Integrable (F x) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun ψ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  have h_bound : ∀ᵐ ψ ∂μ, ∀ t ∈ Set.Ioo (x / 2) (2 * x), ‖F' t ψ‖ ≤ 4 / x := by
    refine Filter.Eventually.of_forall fun ψ t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (norm_craigIntegrandDeriv_le ht_pos ψ).trans
      ((div_le_div_iff₀ ht_pos hx).mpr (by linarith [ht.1]))
  obtain ⟨hF'_int, hderiv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      hF_int (Measurable.aestronglyMeasurable (by fun_prop)) h_bound (integrable_const (4 / x))
      (Filter.Eventually.of_forall fun ψ t _ ↦ hasDerivAt_craigIntegrand t ψ)
  refine (hderiv.const_mul Real.pi⁻¹).congr_deriv ?_
  rw [integral_craigIntegrandDeriv hx hF'_int, gaussianPDFReal_def]; dsimp only
  rw [sub_zero, NNReal.coe_one, mul_one, mul_one]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi_inv : Real.pi⁻¹ = (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ := by
    rw [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hpi_inv, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]; field_simp [hpi, h2]

/-- Craig's identity `ProbabilityTheory.gaussianQ x = craigIntegralQ x` for $x \ge 0$. -/
theorem gaussianQ_eq_craigIntegralQ {x : ℝ} (hx : 0 ≤ x) : gaussianQ x = craigIntegralQ x := by
  have hcont : ContinuousOn (fun t ↦ gaussianQ t - craigIntegralQ t) (Set.Icc 0 x) :=
    (continuous_gaussianQ.sub continuous_craigIntegralQ).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt (fun u ↦ gaussianQ u - craigIntegralQ u) 0 t :=
    fun t ht ↦ ((hasDerivAt_gaussianQ t).sub (hasDerivAt_craigIntegralQ ht.1)).congr_deriv
      (sub_self _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, gaussianQ_zero, craigIntegralQ_zero, sub_self,
    sub_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Craig's definite integral representation of `ProbabilityTheory.gaussianQ` on $[0, \infty)$. -/
theorem gaussianQ_eq_craig_integral {x : ℝ} (hx : 0 ≤ x) : gaussianQ x =
    Real.pi⁻¹ * ∫ ψ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin ψ ^ 2)) :=
  gaussianQ_eq_craigIntegralQ hx

/-! ### Pairwise Error Decision Variable and Gaussian Pushforward Law -/

/-- Pairwise joint-constellation difference $\Delta x_B = x_B - \hat{x}_B$. -/
def jointSymbolDiffB {N M_B : ℕ} (pA : Fin N → ℝ) (l₁ : Fin N) (k₁ : Fin M_B)
    (l₂ : Fin N) (k₂ : Fin M_B) : ℂ := jointSymbolB pA l₁ k₁ - jointSymbolB pA l₂ k₂

/-- Unfolding formula for `jointSymbolDiffB`. -/
theorem jointSymbolDiffB_def {N M_B : ℕ} (pA : Fin N → ℝ) (l₁ : Fin N) (k₁ : Fin M_B)
    (l₂ : Fin N) (k₂ : Fin M_B) :
    jointSymbolDiffB pA l₁ k₁ l₂ k₂ = jointSymbolB pA l₁ k₁ - jointSymbolB pA l₂ k₂ := (rfl)

@[simp] theorem jointSymbolDiffB_self {N M_B : ℕ} (pA : Fin N → ℝ) (l : Fin N) (kB : Fin M_B) :
    jointSymbolDiffB pA l kB l kB = 0 := sub_self _

/-- Antisymmetry of `jointSymbolDiffB` under swapping the transmitted and candidate pairs. -/
theorem jointSymbolDiffB_swap {N M_B : ℕ} (pA : Fin N → ℝ) (l₁ : Fin N) (k₁ : Fin M_B)
    (l₂ : Fin N) (k₂ : Fin M_B) :
    jointSymbolDiffB pA l₂ k₂ l₁ k₁ = -jointSymbolDiffB pA l₁ k₁ l₂ k₂ := by
  rw [jointSymbolDiffB_def, jointSymbolDiffB_def, neg_sub]

/-- For even $M_B \ge 2$ and $p_A < 1$, distinct pairs yield nonzero `jointSymbolDiffB`. -/
theorem jointSymbolDiffB_ne_zero_of_even {N M_B : ℕ} {pA : Fin N → ℝ}
    {l lHat : Fin N} {kB kBHat : Fin M_B}
    (hMB : 2 ≤ M_B) (heven : Even M_B) (hp : ∀ l, pA l < 1) (hne : (lHat, kBHat) ≠ (l, kB)) :
    jointSymbolDiffB pA l kB lHat kBHat ≠ 0 := by
  rw [jointSymbolDiffB_def, sub_ne_zero]; intro heq
  have huncurry : Function.uncurry (jointSymbolB pA) (l, kB) =
      Function.uncurry (jointSymbolB pA) (lHat, kBHat) := heq
  exact hne (jointSymbolB_injective hMB heven hp huncurry).symm

/-- Near-user transmitted signal component $x_A = \alpha_A(l)\mathcal{S}_A(k_A)$. -/
def nearUserComponent {N M_A : ℕ} (pA : Fin N → ℝ) (kA : Fin M_A) (l : Fin N) : ℂ :=
  alphaA pA l * (pamPoint M_A kA : ℂ)

/-- Unfolding formula for `nearUserComponent`. -/
theorem nearUserComponent_def {N M_A : ℕ} (pA : Fin N → ℝ) (kA : Fin M_A) (l : Fin N) :
    nearUserComponent pA kA l = alphaA pA l * (pamPoint M_A kA : ℂ) := (rfl)

/-- Decomposition $s_C = x_A + x_B$ of `superimposedSymbol`. -/
theorem superimposedSymbol_eq_nearUserComponent_add_jointSymbolB {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    superimposedSymbol pA kA kB l = nearUserComponent pA kA l + jointSymbolB pA l kB := by
  rw [superimposedSymbol_def, nearUserComponent_def, jointSymbolB_def]

/-- Effective interference-plus-noise term $w = h x_A + n$ when decoding $x_B$. -/
def interferencePlusNoise (h xA n : ℂ) : ℂ := h * xA + n

@[simp, grind =] theorem interferencePlusNoise_apply (h xA n : ℂ) :
    interferencePlusNoise h xA n = h * xA + n := (rfl)

/-- Subtracting $h x_B$ from $y = h s_C + n$ yields $w = h x_A + n$. -/
theorem receivedSignal_sub_mul_jointSymbolB {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (h n : ℂ) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    receivedSignal h (superimposedSymbol pA kA kB l) n - h * jointSymbolB pA l kB =
      interferencePlusNoise h (nearUserComponent pA kA l) n := by
  rw [receivedSignal_apply, superimposedSymbol_eq_nearUserComponent_add_jointSymbolB,
    interferencePlusNoise_apply]; ring

/-- Expansion of the ML squared-distance difference as
$|h x_B|^2 - |h \hat{x}_B|^2 - 2\mathcal{R}\{y^* h(x_B - \hat{x}_B)\}$. -/
theorem mlJointDistSq_sub_eq_step_a {N M_B : ℕ} (pA : Fin N → ℝ) (y h : ℂ)
    (l lHat : Fin N) (kB kBHat : Fin M_B) :
    mlJointDistSq pA y h l kB - mlJointDistSq pA y h lHat kBHat =
      ‖h * jointSymbolB pA l kB‖ ^ 2 - ‖h * jointSymbolB pA lHat kBHat‖ ^ 2 -
        2 * (star y * (h * (jointSymbolB pA l kB - jointSymbolB pA lHat kBHat))).re := by
  rw [mlJointDistSq_def, mlJointDistSq_def]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- For $y = h s_C + n$, the ML squared-distance difference simplifies to
$-|h \Delta x_B|^2 - 2\mathcal{R}\{w^* h \Delta x_B\}$ with $w = h x_A + n$. -/
theorem mlJointDistSq_sub_eq_step_b {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h n : ℂ)
    (kA : Fin M_A) (kB kBHat : Fin M_B) (l lHat : Fin N) :
    mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB -
        mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat =
      -‖h * jointSymbolDiffB pA l kB lHat kBHat‖ ^ 2 -
        2 * (star (interferencePlusNoise h (nearUserComponent pA kA l) n) *
          (h * jointSymbolDiffB pA l kB lHat kBHat)).re := by
  rw [mlJointDistSq_def, mlJointDistSq_def, receivedSignal_apply,
    superimposedSymbol_eq_nearUserComponent_add_jointSymbolB, jointSymbolDiffB_def,
    interferencePlusNoise_apply]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- Decision variable $\mathcal{D} = -|h \Delta x_B|^2 - 2\mathcal{R}\{(h x_A + n)^* h \Delta
x_B\}$. -/
def pepDecisionVar (h xA ΔxB n : ℂ) : ℝ :=
  -‖h * ΔxB‖ ^ 2 - 2 * (star (h * xA + n) * (h * ΔxB)).re

/-- Unfolding formula for `pepDecisionVar`. -/
theorem pepDecisionVar_def (h xA ΔxB n : ℂ) :
    pepDecisionVar h xA ΔxB n = -‖h * ΔxB‖ ^ 2 - 2 * (star (h * xA + n) * (h * ΔxB)).re := (rfl)

private lemma measurable_pepDecisionVar (h xA ΔxB : ℂ) :
    Measurable (pepDecisionVar h xA ΔxB) := by
  rw [funext (pepDecisionVar_def h xA ΔxB)]; fun_prop

/-- The ML squared-distance difference for $y = h s_C + n$ equals `pepDecisionVar`. -/
theorem mlJointDistSq_sub_eq_pepDecisionVar {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h n : ℂ)
    (kA : Fin M_A) (kB kBHat : Fin M_B) (l lHat : Fin N) :
    mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB -
        mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat =
      pepDecisionVar h (nearUserComponent pA kA l) (jointSymbolDiffB pA l kB lHat kBHat) n := by
  rw [mlJointDistSq_sub_eq_step_b, pepDecisionVar_def, interferencePlusNoise_apply]

/-- Decomposition of $\mathcal{D}$ into its mean plus $-2\mathcal{R}\{n^* h \Delta x_B\}$. -/
theorem pepDecisionVar_eq (h xA ΔxB n : ℂ) : pepDecisionVar h xA ΔxB n =
    -‖h * ΔxB‖ ^ 2 - 2 * ‖h‖ ^ 2 * (star xA * ΔxB).re - 2 * (star n * (h * ΔxB)).re := by
  rw [pepDecisionVar_def]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Conditional mean $\mathbb{E}\{\mathcal{D}\} = -|h \Delta x_B|^2 -
2|h|^2 \mathcal{R}\{x_A^* \Delta x_B\}$. -/
def pepDecisionMean (h xA ΔxB : ℂ) : ℝ := -‖h * ΔxB‖ ^ 2 - 2 * ‖h‖ ^ 2 * (star xA * ΔxB).re

/-- Unfolding formula for `pepDecisionMean`. -/
theorem pepDecisionMean_def (h xA ΔxB : ℂ) :
    pepDecisionMean h xA ΔxB = -‖h * ΔxB‖ ^ 2 - 2 * ‖h‖ ^ 2 * (star xA * ΔxB).re := (rfl)

/-- Factorization $-\mathbb{E}\{\mathcal{D}\} =
|h|^2 (|\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\})$. -/
theorem neg_pepDecisionMean_eq (h xA ΔxB : ℂ) :
    -pepDecisionMean h xA ΔxB = ‖h‖ ^ 2 * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) := by
  rw [pepDecisionMean_def, norm_mul, mul_pow]; ring

/-- Decomposition of `pepDecisionVar` into `pepDecisionMean` minus $2\mathcal{R}\{n^* h\Delta
x_B\}$. -/
theorem pepDecisionVar_eq_pepDecisionMean_sub (h xA ΔxB n : ℂ) :
    pepDecisionVar h xA ΔxB n = pepDecisionMean h xA ΔxB - 2 * (star n * (h * ΔxB)).re := by
  rw [pepDecisionVar_eq, pepDecisionMean_def]

/-- Conditional variance $\mathrm{Var}\{\mathcal{D}\} = 2 N_0 |h \Delta x_B|^2$. -/
def pepDecisionVariance (N0 : ℝ) (h ΔxB : ℂ) : ℝ := 2 * N0 * ‖h * ΔxB‖ ^ 2

/-- Unfolding formula for `pepDecisionVariance`. -/
theorem pepDecisionVariance_def (N0 : ℝ) (h ΔxB : ℂ) :
    pepDecisionVariance N0 h ΔxB = 2 * N0 * ‖h * ΔxB‖ ^ 2 := (rfl)

/-- Multiplicative expansion $\mathrm{Var}\{\mathcal{D}\} = 2 N_0 |h|^2 |\Delta x_B|^2$. -/
theorem pepDecisionVariance_eq (N0 : ℝ) (h ΔxB : ℂ) :
    pepDecisionVariance N0 h ΔxB = 2 * N0 * ‖h‖ ^ 2 * ‖ΔxB‖ ^ 2 := by
  rw [pepDecisionVariance_def, norm_mul, mul_pow]; ring

/-- For $N_0 \ge 0$, `pepDecisionVariance` is nonnegative. -/
theorem pepDecisionVariance_nonneg {N0 : ℝ} (hN0 : 0 ≤ N0) (h ΔxB : ℂ) :
    0 ≤ pepDecisionVariance N0 h ΔxB := by rw [pepDecisionVariance_def]; positivity

/-- For $N_0 > 0$, $h \ne 0$, and $\Delta x_B \ne 0$, `pepDecisionVariance` is positive. -/
theorem pepDecisionVariance_pos {N0 : ℝ} {h ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0) : 0 < pepDecisionVariance N0 h ΔxB := by
  rw [pepDecisionVariance_def]; have := norm_pos_iff.mpr (mul_ne_zero hh hΔ); positivity

/-- Under $z \sim \mathcal{N}_c(0, \beta)$ with $\beta > 0$, $z \ne 0$ almost surely. -/
theorem ae_ne_zero_complexGaussian1D {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ h : ℂ ∂complexGaussian1D 0 β, h ≠ 0 := by
  rw [ae_iff]
  have hset : {h : ℂ | ¬h ≠ 0} = {(0 : ℂ)} := by ext h; simp
  rw [hset, complexGaussian1D_eq_withDensity 0 hβ,
    withDensity_apply _ (measurableSet_singleton 0),
    setLIntegral_measure_zero _ _ (measure_singleton (0 : ℂ))]

/-- Under $n \sim \mathcal{N}_c(0, N_0)$ with $N_0 \ge 0$, $n \mapsto \mathcal{R}\{n^* z\}$ has
law $\mathcal{N}(0, N_0 |z|^2 / 2)$. -/
theorem map_re_star_mul_complexGaussian1D_zero {N0 : ℝ} (hN0 : 0 ≤ N0) (z : ℂ) :
    (complexGaussian1D 0 N0).map (fun n : ℂ ↦ (star n * z).re) =
      gaussianReal 0 (N0 * ‖z‖ ^ 2 / 2).toNNReal := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (N0 : ℂ)).PosSemidef := by
    rw [show (Matrix.of fun _ _ : Unit ↦ (N0 : ℂ)) =
        Matrix.diagonal (fun _ : Unit ↦ (N0 : ℂ)) by ext i j; cases i; cases j; rfl]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by simpa using hN0
  have hproj : Measurable (fun w : Unit → ℂ ↦ w ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hproj]
  have hcomp : ((fun n : ℂ ↦ (star n * z).re) ∘ fun w : Unit → ℂ ↦ w ()) =
      fun w : Unit → ℂ ↦ (star (fun _ : Unit ↦ z) ⬝ᵥ w).re := by
    funext w; simp only [Function.comp_apply, dotProduct, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Pi.star_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hcomp, TauCeti.Probability.map_re_dotProduct_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (fun _ : Unit ↦ z) hC]
  congr 1
  · simp [dotProduct]
  · congr 1; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Pi.star_apply, Complex.star_def]
    have hmul : (starRingEnd ℂ) z * ((N0 : ℂ) * z) = ((N0 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm ((starRingEnd ℂ) z) (N0 : ℂ), mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]

/-- Pushforward law of `pepDecisionVar h xA ΔxB` under $n \sim \mathcal{N}_c(0, N_0)$ ($N_0 \ge
0$). -/
theorem map_pepDecisionVar_complexGaussian1D {N0 : ℝ} (hN0 : 0 ≤ N0) (h xA ΔxB : ℂ) :
    (complexGaussian1D 0 N0).map (pepDecisionVar h xA ΔxB) =
      gaussianReal (pepDecisionMean h xA ΔxB) (pepDecisionVariance N0 h ΔxB).toNNReal := by
  have hcomp : pepDecisionVar h xA ΔxB =
      (fun t : ℝ ↦ pepDecisionMean h xA ΔxB + (-2) * t) ∘
        (fun n : ℂ ↦ (star n * (h * ΔxB)).re) := by
    funext n; simp only [Function.comp_apply, pepDecisionVar_eq_pepDecisionMean_sub]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_re_star_mul_complexGaussian1D_zero hN0 (h * ΔxB),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (pepDecisionVariance_nonneg hN0 h ΔxB), pepDecisionVariance_def]; ring

/-- Expectation of `pepDecisionVar h xA ΔxB` under $n \sim \mathcal{N}_c(0, N_0)$. -/
theorem integral_pepDecisionVar_complexGaussian1D (N0 : ℝ) (h xA ΔxB : ℂ) :
    (∫ n, pepDecisionVar h xA ΔxB n ∂complexGaussian1D 0 N0) =
      pepDecisionMean h xA ΔxB := by
  let L : ℂ →L[ℝ] ℝ :=
    (2 * (h * ΔxB).re) • Complex.reCLM + (2 * (h * ΔxB).im) • Complex.imCLM
  have hL (n : ℂ) : 2 * (star n * (h * ΔxB)).re = L n := by
    simp only [L, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, smul_eq_mul]; ring
  have hfun : (fun n ↦ pepDecisionVar h xA ΔxB n) = fun n ↦ pepDecisionMean h xA ΔxB - L n :=
    funext fun n ↦ by rw [pepDecisionVar_eq_pepDecisionMean_sub, hL]
  have hint_id : Integrable (fun n : ℂ ↦ n) (complexGaussian1D 0 N0) :=
    IsGaussian.integrable_id
  rw [hfun, integral_sub (integrable_const _) (L.integrable_comp hint_id), integral_const,
    probReal_univ, one_smul, L.integral_comp_comm hint_id,
    integral_id_complexGaussian1D, map_zero, sub_zero]

/-- Variance $\frac{1}{2} N_0 |h \Delta x_B|^2$ of $\mathcal{R}\{n^* h \Delta x_B\}$ ($N_0 \ge
0$). -/
theorem variance_re_star_mul_complexGaussian1D {N0 : ℝ} (hN0 : 0 ≤ N0) (h ΔxB : ℂ) :
    Var[fun n : ℂ ↦ (star n * (h * ΔxB)).re; complexGaussian1D 0 N0] =
      N0 * ‖h * ΔxB‖ ^ 2 / 2 := by
  rw [← variance_id_map (by fun_prop),
    map_re_star_mul_complexGaussian1D_zero hN0 (h * ΔxB),
    variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]

/-- Variance of $\mathcal{D}$ under $n \sim \mathcal{N}_c(0, N_0)$ ($N_0 \ge 0$). -/
theorem variance_pepDecisionVar_complexGaussian1D {N0 : ℝ} (hN0 : 0 ≤ N0)
    (h xA ΔxB : ℂ) :
    Var[pepDecisionVar h xA ΔxB; complexGaussian1D 0 N0] =
      pepDecisionVariance N0 h ΔxB := by
  rw [← variance_id_map (measurable_pepDecisionVar h xA ΔxB).aemeasurable,
    map_pepDecisionVar_complexGaussian1D hN0 h xA ΔxB,
    variance_id_gaussianReal, Real.coe_toNNReal _ (pepDecisionVariance_nonneg hN0 h ΔxB)]

/-- When $N_0 > 0$, $h \ne 0$, and $\Delta x_B \ne 0$, $\mathrm{Var}\{\mathcal{R}\{n^* h\Delta
x_B\}\} \ne \mathrm{Var}\{\mathcal{D}\}$. -/
theorem variance_re_star_mul_ne_pepDecisionVariance {N0 : ℝ} {h ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0) :
    Var[fun n : ℂ ↦ (star n * (h * ΔxB)).re; complexGaussian1D 0 N0] ≠
      pepDecisionVariance N0 h ΔxB := by
  rw [variance_re_star_mul_complexGaussian1D hN0.le h ΔxB, pepDecisionVariance_def]
  have hnorm : 0 < ‖h * ΔxB‖ := norm_pos_iff.mpr (mul_ne_zero hh hΔ)
  have hpos : 0 < N0 * ‖h * ΔxB‖ ^ 2 := by positivity
  linarith

/-! ### Unconditional Signed ML PEP, Conditional PEP, and 2-PAM / 4-PAM Regimes -/

/-- For $\mathcal{N}(\mathbb{E}\{\mathcal{D}\}, \mathrm{Var}\{\mathcal{D}\})$ with $N_0 > 0$,
$h \ne 0$, and $\Delta x_B \ne 0$, the upper-tail probability of $(0, \infty)$ equals
$Q(|h|(|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}) / (\sqrt{2 N_0}|\Delta x_B|))$. -/
theorem measureReal_Ioi_pepDecision_eq_gaussianQ {N0 : ℝ} {h xA ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0) :
    (gaussianReal (pepDecisionMean h xA ΔxB) (pepDecisionVariance N0 h ΔxB).toNNReal).real
        (Set.Ioi 0) =
      gaussianQ (‖h‖ * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) / (Real.sqrt (2 * N0) * ‖ΔxB‖)) := by
  have hvar_pos : 0 < pepDecisionVariance N0 h ΔxB := pepDecisionVariance_pos hN0 hh hΔ
  have hv_ne : (pepDecisionVariance N0 h ΔxB).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hvar_pos
  rw [measureReal_Ioi_gaussianReal_eq_gaussianQ _ hv_ne 0, zero_sub,
    Real.coe_toNNReal _ hvar_pos.le]; congr 1
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hΔ_pos : 0 < ‖ΔxB‖ := norm_pos_iff.mpr hΔ
  have hsqrt_var :
      Real.sqrt (pepDecisionVariance N0 h ΔxB) = Real.sqrt (2 * N0) * ‖h‖ * ‖ΔxB‖ := by
    rw [pepDecisionVariance_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hh_pos.le, Real.sqrt_sq hΔ_pos.le]
  rw [neg_pepDecisionMean_eq, hsqrt_var]
  have hsqrt_ne : Real.sqrt (2 * N0) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hh_pos.ne', hΔ_pos.ne', hsqrt_ne]

/-- Under $n \sim \mathcal{N}_c(0, N_0)$ with $N_0 > 0$, $h \ne 0$, and $\Delta x_B \ne 0$, the
probability of $\{\mathcal{D}(n) > 0\}$ equals
$Q(|h|(|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}) / (\sqrt{2 N_0}|\Delta x_B|))$
without any sign restriction on $|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}$. -/
theorem measureReal_pepDecisionVar_gt_zero_eq_gaussianQ {N0 : ℝ} {h xA ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0) :
    (complexGaussian1D 0 N0).real {n : ℂ | 0 < pepDecisionVar h xA ΔxB n} =
      gaussianQ (‖h‖ * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) / (Real.sqrt (2 * N0) * ‖ΔxB‖)) := by
  have hmap :
      (complexGaussian1D 0 N0).real {n : ℂ | 0 < pepDecisionVar h xA ΔxB n} =
        ((complexGaussian1D 0 N0).map (pepDecisionVar h xA ΔxB)).real (Set.Ioi 0) := by
    simp only [measureReal_def,
      Measure.map_apply (measurable_pepDecisionVar h xA ΔxB) measurableSet_Ioi]; rfl
  rw [hmap, map_pepDecisionVar_complexGaussian1D hN0.le h xA ΔxB,
    measureReal_Ioi_pepDecision_eq_gaussianQ hN0 hh hΔ]

/-- Unconditional ML PEP identity: for $N_0 > 0$, $h \ne 0$, and $\Delta x_B \ne 0$, the exact
probability that `mlJointDistSq` favors $(\hat{l}, \hat{k}_B)$ over $(l, k_B)$ equals
$Q(|h|(|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\}) / (\sqrt{2 N_0}|\Delta x_B|))$. -/
theorem measureReal_mlJointDistSq_lt_eq_gaussianQ {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) {N0 : ℝ} {h : ℂ} (kA : Fin M_A) {kB kBHat : Fin M_B} {l lHat : Fin N}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : jointSymbolDiffB pA l kB lHat kBHat ≠ 0) :
    (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat <
            mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB} =
      gaussianQ (‖h‖ * (‖jointSymbolDiffB pA l kB lHat kBHat‖ ^ 2 +
          2 * (star (nearUserComponent pA kA l) * jointSymbolDiffB pA l kB lHat kBHat).re) /
        (Real.sqrt (2 * N0) * ‖jointSymbolDiffB pA l kB lHat kBHat‖)) := by
  have hset :
      {n : ℂ |
          mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat <
            mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB} =
        {n : ℂ | 0 < pepDecisionVar h (nearUserComponent pA kA l)
          (jointSymbolDiffB pA l kB lHat kBHat) n} := by
    ext n; change mlJointDistSq pA _ h lHat kBHat < mlJointDistSq pA _ h l kB ↔
      0 < pepDecisionVar h _ _ n
    rw [← sub_pos, mlJointDistSq_sub_eq_pepDecisionVar]
  rw [hset]; exact measureReal_pepDecisionVar_gt_zero_eq_gaussianQ hN0 hh hΔ

/-- Equivalent noise variance $N_0^{\mathrm{equal}}$ incorporating interference from $x_A$. -/
def equivalentNoiseVar (N0 : ℝ) (xA ΔxB : ℂ) : ℝ :=
  N0 * ‖ΔxB‖ ^ 2 / (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) ^ 2

/-- Unfolding formula for `equivalentNoiseVar`. -/
theorem equivalentNoiseVar_def (N0 : ℝ) (xA ΔxB : ℂ) : equivalentNoiseVar N0 xA ΔxB =
    N0 * ‖ΔxB‖ ^ 2 / (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) ^ 2 := (rfl)

/-- For $N_0 \ge 0$, the equivalent noise variance $N_0^{\mathrm{equal}}$ is nonnegative. -/
theorem equivalentNoiseVar_nonneg {N0 : ℝ} (hN0 : 0 ≤ N0) (xA ΔxB : ℂ) :
    0 ≤ equivalentNoiseVar N0 xA ΔxB := by rw [equivalentNoiseVar_def]; positivity

/-- Positivity of $N_0^{\mathrm{equal}}$ when $N_0 > 0$, $\Delta x_B \ne 0$, and
$|\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\} \ne 0$. -/
theorem equivalentNoiseVar_pos {N0 : ℝ} {xA ΔxB : ℂ} (hN0 : 0 < N0) (hΔ : ΔxB ≠ 0)
    (hden : ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re ≠ 0) : 0 < equivalentNoiseVar N0 xA ΔxB := by
  rw [equivalentNoiseVar_def]
  have := norm_pos_iff.mpr hΔ; have := sq_pos_of_ne_zero hden; positivity

/-- Conditional pairwise error probability
$Q(\sqrt{|h|^2(|\Delta x_B|^2 + 2\mathcal{R}\{x_A^*\Delta x_B\})^2 / (2 N_0 |\Delta x_B|^2)})$. -/
def conditionalPep (hSq N0 : ℝ) (xA ΔxB : ℂ) : ℝ :=
  gaussianQ (Real.sqrt (hSq * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) ^ 2 / (2 * N0 * ‖ΔxB‖ ^ 2)))

/-- Unfolding formula for `conditionalPep`. -/
theorem conditionalPep_def (hSq N0 : ℝ) (xA ΔxB : ℂ) : conditionalPep hSq N0 xA ΔxB =
    gaussianQ
      (Real.sqrt (hSq * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) ^ 2 / (2 * N0 * ‖ΔxB‖ ^ 2))) :=
  (rfl)

/-- `conditionalPep` in terms of $N_0^{\mathrm{equal}}$:
$Q(\sqrt{|h|^2 / (2 N_0^{\mathrm{equal}})})$. -/
theorem conditionalPep_eq_of_equivalentNoiseVar (hSq N0 : ℝ) (xA ΔxB : ℂ) :
    conditionalPep hSq N0 xA ΔxB =
      gaussianQ (Real.sqrt (hSq / (2 * equivalentNoiseVar N0 xA ΔxB))) := by
  rw [conditionalPep_def, equivalentNoiseVar_def]; congr 2
  rw [← mul_div_assoc, div_div_eq_mul_div, ← mul_assoc]

/-- When $N_0 > 0$, $h \ne 0$, $\Delta x_B \ne 0$, and
$0 \le |\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\}$, the Gaussian decision tail probability
of $(0, \infty)$ equals `conditionalPep (‖h‖ ^ 2) N0 xA ΔxB`. -/
theorem measureReal_Ioi_pepDecision_eq_conditionalPep {N0 : ℝ} {h xA ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0)
    (hinterf : 0 ≤ ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) :
    (gaussianReal (pepDecisionMean h xA ΔxB) (pepDecisionVariance N0 h ΔxB).toNNReal).real
        (Set.Ioi 0) = conditionalPep (‖h‖ ^ 2) N0 xA ΔxB := by
  rw [measureReal_Ioi_pepDecision_eq_gaussianQ hN0 hh hΔ, conditionalPep_def]; congr 1
  have hratio_nonneg :
      0 ≤ ‖h‖ * (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) / (Real.sqrt (2 * N0) * ‖ΔxB‖) :=
    div_nonneg (mul_nonneg (norm_nonneg h) hinterf)
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr hΔ)).le
  conv_lhs => rw [← Real.sqrt_sq hratio_nonneg]
  congr 1; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- Under $n \sim \mathcal{N}_c(0, N_0)$ with $N_0 > 0$, $h \ne 0$, $\Delta x_B \ne 0$, and
$0 \le |\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\}$, the event $\{\mathcal{D} > 0\}$ has
probability `conditionalPep (‖h‖ ^ 2) N0 xA ΔxB`. -/
theorem measureReal_pepDecisionVar_gt_zero_eq_conditionalPep {N0 : ℝ} {h xA ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0)
    (hinterf : 0 ≤ ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) :
    (complexGaussian1D 0 N0).real {n : ℂ | 0 < pepDecisionVar h xA ΔxB n} =
      conditionalPep (‖h‖ ^ 2) N0 xA ΔxB := by
  rw [measureReal_pepDecisionVar_gt_zero_eq_gaussianQ hN0 hh hΔ,
    ← measureReal_Ioi_pepDecision_eq_gaussianQ hN0 hh hΔ,
    measureReal_Ioi_pepDecision_eq_conditionalPep hN0 hh hΔ hinterf]

/-- Conditional PEP identity: when $N_0 > 0$, $h \ne 0$, $\Delta x_B \ne 0$, and
$0 \le |\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\}$, the ML PEP equals `conditionalPep`. -/
theorem measureReal_mlJointDistSq_lt_eq_conditionalPep {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) {N0 : ℝ} {h : ℂ} (kA : Fin M_A) {kB kBHat : Fin M_B} {l lHat : Fin N}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : jointSymbolDiffB pA l kB lHat kBHat ≠ 0)
    (hinterf : 0 ≤ ‖jointSymbolDiffB pA l kB lHat kBHat‖ ^ 2 +
      2 * (star (nearUserComponent pA kA l) * jointSymbolDiffB pA l kB lHat kBHat).re) :
    (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat <
            mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB} =
      conditionalPep (‖h‖ ^ 2) N0 (nearUserComponent pA kA l)
        (jointSymbolDiffB pA l kB lHat kBHat) := by
  rw [measureReal_mlJointDistSq_lt_eq_gaussianQ pA kA hN0 hh hΔ,
    ← measureReal_pepDecisionVar_gt_zero_eq_gaussianQ hN0 hh hΔ,
    measureReal_pepDecisionVar_gt_zero_eq_conditionalPep hN0 hh hΔ hinterf]

/-- For $N = 2$ and $2$-PAM ($M_A = M_B = 2$) with $0 \le p_A(l) < 1/2$, every
$(\hat{l}, \hat{k}_B) \ne (l, k_B)$ satisfies $\Delta x_B \ne 0$ and
$0 < |\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\}$. -/
theorem jointSymbolDiffB_and_interference_pos_two_two {pA : Fin 2 → ℝ}
    (hp0 : ∀ l, 0 ≤ pA l) (hp_half : ∀ l, pA l < 1 / 2)
    (kA : Fin 2) {kB kBHat l lHat : Fin 2} (hne : (lHat, kBHat) ≠ (l, kB)) :
    jointSymbolDiffB pA l kB lHat kBHat ≠ 0 ∧
      0 < ‖jointSymbolDiffB pA l kB lHat kBHat‖ ^ 2 +
        2 * (star (nearUserComponent pA kA l) * jointSymbolDiffB pA l kB lHat kBHat).re := by
  refine ⟨jointSymbolDiffB_ne_zero_of_even (by decide) (by decide)
    (fun i ↦ by linarith [hp_half i]) hne, ?_⟩
  have hlt := mlJointDistSq_two_noiseless_lt_of_ne (h := (1 : ℂ)) one_ne_zero
    hp0 hp_half kA kB kBHat l lHat hne
  dsimp only at hlt
  have hsub := mlJointDistSq_sub_eq_pepDecisionVar pA (1 : ℂ) (0 : ℂ) kA kB kBHat l lHat
  rw [pepDecisionVar_eq_pepDecisionMean_sub, star_zero, zero_mul, Complex.zero_re, mul_zero,
    sub_zero] at hsub
  have hmean := neg_pepDecisionMean_eq (1 : ℂ) (nearUserComponent pA kA l)
    (jointSymbolDiffB pA l kB lHat kBHat)
  rw [norm_one, one_pow, one_mul] at hmean; linarith

/-- Unconditional $N = 2$, $2$-PAM conditional PEP identity: for $0 \le p_A(l) < 1/2$,
$(\hat{l}, \hat{k}_B) \ne (l, k_B)$, $N_0 > 0$, and $h \ne 0$, the exact ML PEP equals
`conditionalPep` without auxiliary distance or interference binders. -/
theorem measureReal_mlJointDistSq_lt_eq_conditionalPep_two_two {pA : Fin 2 → ℝ}
    {N0 : ℝ} {h : ℂ} (kA : Fin 2) {kB kBHat l lHat : Fin 2}
    (hp0 : ∀ l, 0 ≤ pA l) (hp_half : ∀ l, pA l < 1 / 2)
    (hN0 : 0 < N0) (hh : h ≠ 0) (hne : (lHat, kBHat) ≠ (l, kB)) :
    (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h lHat kBHat <
            mlJointDistSq pA (receivedSignal h (superimposedSymbol pA kA kB l) n) h l kB} =
      conditionalPep (‖h‖ ^ 2) N0 (nearUserComponent pA kA l)
        (jointSymbolDiffB pA l kB lHat kBHat) := by
  obtain ⟨hΔ, hinterf⟩ := jointSymbolDiffB_and_interference_pos_two_two hp0 hp_half kA hne
  exact measureReal_mlJointDistSq_lt_eq_conditionalPep pA kA hN0 hh hΔ hinterf.le

/-- When $N_0 > 0$, $h \ne 0$, $\Delta x_B \ne 0$, and
$|\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\} < 0$, `conditionalPep` is below $1/2$ whereas
the true Gaussian decision tail probability exceeds $1/2$. -/
theorem conditionalPep_lt_half_and_half_lt_pepDecisionVar_of_neg {N0 : ℝ} {h xA ΔxB : ℂ}
    (hN0 : 0 < N0) (hh : h ≠ 0) (hΔ : ΔxB ≠ 0)
    (hneg : ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re < 0) :
    conditionalPep (‖h‖ ^ 2) N0 xA ΔxB < 1 / 2 ∧
      1 / 2 < (complexGaussian1D 0 N0).real
        {n : ℂ | 0 < pepDecisionVar h xA ΔxB n} := by
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hΔ_pos : 0 < ‖ΔxB‖ := norm_pos_iff.mpr hΔ
  have hsq : 0 < (‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re) ^ 2 := sq_pos_of_ne_zero hneg.ne
  refine ⟨?_, ?_⟩
  · rw [conditionalPep_def]; exact gaussianQ_lt_half_of_pos (Real.sqrt_pos.mpr (by positivity))
  · rw [measureReal_pepDecisionVar_gt_zero_eq_gaussianQ hN0 hh hΔ]
    exact half_lt_gaussianQ_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh_pos hneg)
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) hΔ_pos))

/-- On $N = 2$, $M_A = 2$, $M_B = 4$ with $p_A = [9/20, 9/20]$ at $l = \hat{l} = 0$, $k_B = 0$,
$\hat{k}_B = 1$, and $k_A = 1$, $|\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\} < 0$. -/
theorem fourPam_interferenceAdjustedDist_neg :
    ‖jointSymbolDiffB ![(9 / 20 : ℝ), 9 / 20]
        (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4)‖ ^ 2 +
      2 * (star (nearUserComponent ![(9 / 20 : ℝ), 9 / 20] (1 : Fin 2) (0 : Fin 2)) *
        jointSymbolDiffB ![(9 / 20 : ℝ), 9 / 20]
          (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4)).re < 0 := by
  let pA : Fin 2 → ℝ := ![(9 / 20 : ℝ), 9 / 20]
  have hd4 : pamSpacing 4 = Real.sqrt (1 / 5) := by rw [pamSpacing_def]; norm_num
  have hxA : nearUserComponent pA (1 : Fin 2) (0 : Fin 2) = (Real.sqrt (9 / 20) : ℂ) := by
    rw [nearUserComponent_def, alphaA_eq, phaseRotationFactor_zero, pamPoint_two_one]; simp [pA]
  have hΔ : jointSymbolDiffB pA (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4) =
      ((-2 * Real.sqrt (11 / 20) * Real.sqrt (1 / 5) : ℝ) : ℂ) := by
    rw [jointSymbolDiffB_def, jointSymbolB_def, jointSymbolB_def, alphaB_eq,
      phaseRotationFactor_zero, one_mul, ← mul_sub, ← Complex.ofReal_sub, pamPoint_sub, hd4]
    simp only [pA, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one]; norm_num; ring
  have hnormΔ :
      ‖((-2 * Real.sqrt (11 / 20) * Real.sqrt (1 / 5) : ℝ) : ℂ)‖ ^ 2 = (11 / 25 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hre :
      (star (Real.sqrt (9 / 20) : ℂ) *
        ((-2 * Real.sqrt (11 / 20) * Real.sqrt (1 / 5) : ℝ) : ℂ)).re =
        -2 * Real.sqrt (99 / 2000) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hprod : Real.sqrt (9 / 20) * (-2 * Real.sqrt (11 / 20) * Real.sqrt (1 / 5)) =
        -2 * (Real.sqrt (9 / 20) * Real.sqrt (11 / 20) * Real.sqrt (1 / 5)) := by ring
    rw [hprod, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt_gt : (1 / 5 : ℝ) < Real.sqrt (99 / 2000) := by
    rw [show (1 / 5 : ℝ) = Real.sqrt ((1 / 5 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  change ‖jointSymbolDiffB pA (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4)‖ ^ 2 +
    2 * (star (nearUserComponent pA (1 : Fin 2) (0 : Fin 2)) *
      jointSymbolDiffB pA (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4)).re < 0
  rw [hxA, hΔ, hnormΔ, hre]; linarith

/-- Counterexample to the unsigned square-root conditional PEP formula on $N = 2$, $M_A = 2$,
$M_B = 4$, $p_A = [9/20, 9/20]$: for $h \ne 0$ and $N_0 > 0$, `conditionalPep` is below $1/2$
while the true ML PEP exceeds $1/2$. -/
theorem measureReal_mlJointDistSq_lt_ne_conditionalPep_four_pam {h : ℂ} {N0 : ℝ}
    (hh : h ≠ 0) (hN0 : 0 < N0) :
    let pA : Fin 2 → ℝ := ![(9 / 20 : ℝ), 9 / 20]
    let xA : ℂ := nearUserComponent pA (1 : Fin 2) (0 : Fin 2)
    let ΔxB : ℂ := jointSymbolDiffB pA (0 : Fin 2) (0 : Fin 4) (0 : Fin 2) (1 : Fin 4)
    let y : ℂ → ℂ := receivedSignal h (superimposedSymbol pA (1 : Fin 2) (0 : Fin 4) (0 : Fin 2))
    (∀ l : Fin 2, 0 < pA l ∧ pA l < 1 / 2) ∧ conditionalPep (‖h‖ ^ 2) N0 xA ΔxB < 1 / 2 ∧
      1 / 2 < (complexGaussian1D 0 N0).real
        {n : ℂ | mlJointDistSq pA (y n) h (0 : Fin 2) (1 : Fin 4) <
          mlJointDistSq pA (y n) h (0 : Fin 2) (0 : Fin 4)} ∧
      (complexGaussian1D 0 N0).real
        {n : ℂ | mlJointDistSq pA (y n) h (0 : Fin 2) (1 : Fin 4) <
          mlJointDistSq pA (y n) h (0 : Fin 2) (0 : Fin 4)} ≠
        conditionalPep (‖h‖ ^ 2) N0 xA ΔxB := by
  intro pA xA ΔxB y
  have hp : ∀ l : Fin 2, 0 < pA l ∧ pA l < 1 / 2 := fun l ↦ by
    fin_cases l <;> simp [pA] <;> norm_num
  have hΔ : ΔxB ≠ 0 := jointSymbolDiffB_ne_zero_of_even (by decide) (by decide)
    (fun l ↦ by linarith [(hp l).2]) (by decide)
  obtain ⟨hcond_lt, hhalf_lt⟩ := conditionalPep_lt_half_and_half_lt_pepDecisionVar_of_neg
    hN0 hh hΔ fourPam_interferenceAdjustedDist_neg
  have hset : (complexGaussian1D 0 N0).real
      {n : ℂ | mlJointDistSq pA (y n) h (0 : Fin 2) (1 : Fin 4) <
        mlJointDistSq pA (y n) h (0 : Fin 2) (0 : Fin 4)} =
      (complexGaussian1D 0 N0).real {n : ℂ | 0 < pepDecisionVar h xA ΔxB n} := by
    rw [measureReal_mlJointDistSq_lt_eq_gaussianQ pA (1 : Fin 2) hN0 hh hΔ,
      measureReal_pepDecisionVar_gt_zero_eq_gaussianQ hN0 hh hΔ]
  rw [hset]; exact ⟨hp, hcond_lt, hhalf_lt, (hcond_lt.trans hhalf_lt).ne'⟩

/-! ### Closed-Form Rayleigh Fading PEP Integral and Bare-Noise Disproof -/

private def rayleighGaussianQAntideriv (a β x : ℝ) : ℝ :=
  -gaussianQ (Real.sqrt (a * x)) * Real.exp (-x / β) +
    Real.sqrt (a * β / (a * β + 2)) * gaussianQ (Real.sqrt ((a + 2 / β) * x))

private lemma hasDerivAt_gaussianQ_sqrt_mul {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun t ↦ gaussianQ (Real.sqrt (c * t)))
      (-(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c * x) / 2) *
        (Real.sqrt c / (2 * Real.sqrt x))) x := by
  have hcx : 0 < c * x := mul_pos hc hx
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (c * t)) (c / (2 * Real.sqrt (c * x))) x :=
    ((hasDerivAt_id x).const_mul c |>.congr_deriv (mul_one c)).sqrt hcx.ne'
  refine ((hasDerivAt_gaussianQ (Real.sqrt (c * x))).comp x hsqrt).congr_deriv ?_
  rw [gaussianPDFReal_def]; dsimp only
  rw [sub_zero, NNReal.coe_one, mul_one, mul_one, Real.sq_sqrt hcx.le, Real.sqrt_mul hc.le]
  have h1 : c / (2 * (Real.sqrt c * Real.sqrt x)) = Real.sqrt c / (2 * Real.sqrt x) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * Real.sqrt x * (Real.mul_self_sqrt hc.le).symm
  rw [h1, ← neg_mul, ← neg_mul]

private lemma hasDerivAt_rayleighGaussianQAntideriv {a β x : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (rayleighGaussianQAntideriv a β)
      (gaussianQ (Real.sqrt (a * x)) * (β⁻¹ * Real.exp (-x / β))) x := by
  have hc : 0 < a + 2 / β := by positivity
  have hexp : HasDerivAt (fun t ↦ Real.exp (-t / β)) (-β⁻¹ * Real.exp (-x / β)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / β) (-β⁻¹) x := by
      simpa [neg_div, div_eq_inv_mul] using (hasDerivAt_id x).neg.div_const β
    simpa [mul_comm] using h1.exp
  refine (((hasDerivAt_gaussianQ_sqrt_mul ha hx).neg.mul hexp).add
    ((hasDerivAt_gaussianQ_sqrt_mul hc hx).const_mul
      (Real.sqrt (a * β / (a * β + 2))))).congr_deriv ?_
  have hratio : a * β / (a * β + 2) = a / (a + 2 / β) := by
    have hden : a * β + 2 ≠ 0 := by positivity
    field_simp [hβ.ne', hden, hc.ne']
  have hsqrt_cancel :
      Real.sqrt (a * β / (a * β + 2)) * (Real.sqrt (a + 2 / β) / (2 * Real.sqrt x)) =
        Real.sqrt a / (2 * Real.sqrt x) := by
    rw [hratio, Real.sqrt_div ha.le]
    have hsc : Real.sqrt (a + 2 / β) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hsc]
  have hexp_split :
      Real.exp (-((a + 2 / β) * x) / 2) = Real.exp (-(a * x) / 2) * Real.exp (-x / β) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Pi.neg_apply, hexp_split]
  linear_combination
    -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a * x) / 2) * Real.exp (-x / β) * hsqrt_cancel

private lemma tendsto_gaussianQ_sqrt_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ gaussianQ (Real.sqrt (c * x))) atTop (𝓝 0) :=
  tendsto_gaussianQ_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hc tendsto_id))

private lemma tendsto_rayleighGaussianQAntideriv_atTop {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (rayleighGaussianQAntideriv a β) atTop (𝓝 0) := by
  have hc : 0 < a + 2 / β := by positivity
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x / β)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ -(x / β)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const hβ tendsto_id)
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp hdiv
  have h0 : -(0 : ℝ) * 0 + Real.sqrt (a * β / (a * β + 2)) * 0 = 0 := by ring
  rw [show rayleighGaussianQAntideriv a β = fun x ↦
      -gaussianQ (Real.sqrt (a * x)) * Real.exp (-x / β) +
        Real.sqrt (a * β / (a * β + 2)) * gaussianQ (Real.sqrt ((a + 2 / β) * x)) from rfl, ← h0]
  exact (((tendsto_gaussianQ_sqrt_mul_atTop ha).neg.mul hexp).add
    ((tendsto_gaussianQ_sqrt_mul_atTop hc).const_mul (Real.sqrt (a * β / (a * β + 2)))))

/-- Laplace-transform integral $\int_0^\infty Q(\sqrt{a x})\,\beta^{-1}e^{-x/\beta}\,dx =
\frac{1}{2}(1 - \sqrt{a\beta / (a\beta + 2)})$ for $a, \beta > 0$. -/
theorem integral_gaussianQ_sqrt_mul_exp {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), gaussianQ (Real.sqrt (a * x)) * (β⁻¹ * Real.exp (-x / β))) =
      (1 - Real.sqrt (a * β / (a * β + 2))) / 2 := by
  have hcont : Continuous (rayleighGaussianQAntideriv a β) := by
    rw [show rayleighGaussianQAntideriv a β = fun x ↦
      -gaussianQ (Real.sqrt (a * x)) * Real.exp (-x / β) +
        Real.sqrt (a * β / (a * β + 2)) * gaussianQ (Real.sqrt ((a + 2 / β) * x)) from rfl]
    fun_prop
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
      (fun _ hx ↦ hasDerivAt_rayleighGaussianQAntideriv ha hβ hx)
      (fun _ _ ↦ mul_nonneg (gaussianQ_nonneg _) (by positivity))
      (tendsto_rayleighGaussianQAntideriv_atTop ha hβ)]
  simp only [rayleighGaussianQAntideriv, mul_zero, Real.sqrt_zero, gaussianQ_zero, neg_zero,
    zero_div, Real.exp_zero, mul_one]; ring

/-- Closed-form Rayleigh-fading PEP $\frac{1}{2}(1 - \sqrt{\beta / (4 N_0^{\mathrm{equal}} +
\beta)})$. -/
def rayleighPep (β N0eq : ℝ) : ℝ := (1 - Real.sqrt (β / (4 * N0eq + β))) / 2

/-- Unfolding formula for `rayleighPep`. -/
theorem rayleighPep_def (β N0eq : ℝ) :
    rayleighPep β N0eq = (1 - Real.sqrt (β / (4 * N0eq + β))) / 2 := (rfl)

/-- At $N_0^{\mathrm{equal}} = 0$ with $\beta > 0$, `rayleighPep β 0 = 0`. -/
theorem rayleighPep_zero {β : ℝ} (hβ : 0 < β) : rayleighPep β 0 = 0 := by
  rw [rayleighPep_def, mul_zero, zero_add, div_self hβ.ne', Real.sqrt_one]; norm_num

/-- For $\beta > 0$ and $N_0^{\mathrm{equal}} \ge 0$, `rayleighPep β N0eq` is nonnegative. -/
theorem rayleighPep_nonneg {β N0eq : ℝ} (hβ : 0 < β) (hN : 0 ≤ N0eq) :
    0 ≤ rayleighPep β N0eq := by
  rw [rayleighPep_def]
  have hle : β / (4 * N0eq + β) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith [Real.sqrt_le_one.mpr hle]

/-- For $\beta > 0$, `rayleighPep β` is strictly increasing in $N_0^{\mathrm{equal}}$ on
$[0, \infty)$. -/
theorem strictMonoOn_rayleighPep {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (rayleighPep β) (Set.Ici 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  simp only [Set.mem_Ici] at hN₁ hN₂; rw [rayleighPep_def, rayleighPep_def]
  have hdiv : β / (4 * N₂ + β) < β / (4 * N₁ + β) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith [Real.sqrt_lt_sqrt (by positivity) hdiv]

/-- As $N_0^{\mathrm{equal}} \to +\infty$, `rayleighPep β N0eq` converges to $1 / 2$. -/
theorem tendsto_rayleighPep_atTop (β : ℝ) :
    Tendsto (rayleighPep β) atTop (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun N0eq : ℝ ↦ 4 * N0eq + β) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id).atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun N0eq : ℝ ↦ β / (4 * N0eq + β)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := β)).mul (tendsto_inv_atTop_zero.comp hden)
  have hsqrt : Tendsto (fun N0eq : ℝ ↦ Real.sqrt (β / (4 * N0eq + β))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  have hsub : Tendsto (fun N0eq : ℝ ↦ (1 - Real.sqrt (β / (4 * N0eq + β))) / 2) atTop
      (𝓝 ((1 - 0) / 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt).div_const 2
  rw [show rayleighPep β = fun N0eq ↦ (1 - Real.sqrt (β / (4 * N0eq + β))) / 2 from
    funext (rayleighPep_def β)]
  simpa only [sub_zero] using hsub

/-- For $\beta, N_0 > 0$ and $x_A = 0$, $|\Delta_1| < |\Delta_2|$ yields strictly smaller
Rayleigh PEP. -/
theorem rayleighPep_equivalentNoiseVar_zero_lt_of_norm_lt {β N0 : ℝ} {Δ₁ Δ₂ : ℂ}
    (hβ : 0 < β) (hN0 : 0 < N0) (hΔ₁ : Δ₁ ≠ 0) (hnorm : ‖Δ₁‖ < ‖Δ₂‖) :
    rayleighPep β (equivalentNoiseVar N0 0 Δ₂) < rayleighPep β (equivalentNoiseVar N0 0 Δ₁) := by
  have hn₁ : 0 < ‖Δ₁‖ := norm_pos_iff.mpr hΔ₁
  have hn₂ : 0 < ‖Δ₂‖ := hn₁.trans hnorm
  have heq (Δ : ℂ) (hn : 0 < ‖Δ‖) : equivalentNoiseVar N0 0 Δ = N0 / ‖Δ‖ ^ 2 := by
    rw [equivalentNoiseVar_def, star_zero, zero_mul, Complex.zero_re, mul_zero, add_zero]
    have hsq : ‖Δ‖ ^ 2 ≠ 0 := by positivity
    field_simp [hsq]
  rw [heq Δ₁ hn₁, heq Δ₂ hn₂]
  refine strictMonoOn_rayleighPep hβ (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity)) ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  have hsq_lt : ‖Δ₁‖ ^ 2 < ‖Δ₂‖ ^ 2 := sq_lt_sq' (by linarith) hnorm
  nlinarith

/-- For $\beta > 0$ and $N_0^{\mathrm{equal}} > 0$, integrating
$Q(\sqrt{x / (2 N_0^{\mathrm{equal}})})$ against `rayleighChannelSqPDF β` yields `rayleighPep`. -/
theorem integral_gaussianQ_rayleighChannelSqPDF {β N0eq : ℝ} (hβ : 0 < β) (hN0eq : 0 < N0eq) :
    (∫ x in Set.Ioi (0 : ℝ),
      gaussianQ (Real.sqrt (x / (2 * N0eq))) * rayleighChannelSqPDF β x) =
      rayleighPep β N0eq := by
  have ha : 0 < (2 * N0eq)⁻¹ := by positivity
  have hcongr :
      EqOn (fun x : ℝ ↦ gaussianQ (Real.sqrt (x / (2 * N0eq))) * rayleighChannelSqPDF β x)
        (fun x : ℝ ↦ gaussianQ (Real.sqrt ((2 * N0eq)⁻¹ * x)) * (β⁻¹ * Real.exp (-x / β)))
        (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only; rw [rayleighChannelSqPDF_of_nonneg hx.le, div_eq_inv_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_gaussianQ_sqrt_mul_exp ha hβ, rayleighPep_def]; congr 3
  have hN0eq' : 2 * N0eq ≠ 0 := by positivity
  have hden : 4 * N0eq + β ≠ 0 := by positivity
  field_simp [hN0eq', hden]; ring

/-- Averaging `conditionalPep x N0 xA ΔxB` against `rayleighChannelSqPDF β x` over $(0, \infty)$
yields `rayleighPep β (equivalentNoiseVar N0 xA ΔxB)`. -/
theorem integral_conditionalPep_rayleighChannelSqPDF {β N0 : ℝ} {xA ΔxB : ℂ}
    (hβ : 0 < β) (hN0eq : 0 < equivalentNoiseVar N0 xA ΔxB) :
    (∫ x in Set.Ioi (0 : ℝ), conditionalPep x N0 xA ΔxB * rayleighChannelSqPDF β x) =
      rayleighPep β (equivalentNoiseVar N0 xA ΔxB) := by
  simp_rw [conditionalPep_eq_of_equivalentNoiseVar]
  exact integral_gaussianQ_rayleighChannelSqPDF hβ hN0eq

/-- Integrating `conditionalPep (‖h‖ ^ 2) N0 xA ΔxB` against $h \sim \mathcal{N}_c(0, \beta)$
yields `rayleighPep β (equivalentNoiseVar N0 xA ΔxB)`. -/
theorem integral_conditionalPep_complexGaussian1D {β N0 : ℝ} {xA ΔxB : ℂ}
    (hβ : 0 < β) (hN0eq : 0 < equivalentNoiseVar N0 xA ΔxB) :
    (∫ h : ℂ, conditionalPep (‖h‖ ^ 2) N0 xA ΔxB ∂complexGaussian1D 0 β) =
      rayleighPep β (equivalentNoiseVar N0 xA ΔxB) := by
  have hg_cont : Continuous (fun x : ℝ ↦ conditionalPep x N0 xA ΔxB) := by
    rw [funext fun x ↦ conditionalPep_def x N0 xA ΔxB]; fun_prop
  have hnorm_meas : AEMeasurable (fun h : ℂ ↦ ‖h‖ ^ 2) (complexGaussian1D 0 β) := by
    fun_prop
  rw [← MeasureTheory.integral_map hnorm_meas hg_cont.aestronglyMeasurable,
    map_norm_sq_complexGaussian1D_eq_expMeasure hβ,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr hβ)]
  have hcongr :
      EqOn (fun x : ℝ ↦ (β⁻¹ * Real.exp (-(β⁻¹ * x))) • conditionalPep x N0 xA ΔxB)
        (fun x : ℝ ↦ conditionalPep x N0 xA ΔxB * rayleighChannelSqPDF β x)
        (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, rayleighChannelSqPDF_of_nonneg hx.le]; ring_nf
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_conditionalPep_rayleighChannelSqPDF hβ hN0eq]

/-- Boundary $u = 0$ example on $N = 2$, $M_A = 2$, $M_B = 4$ with $p_A = [1/6, 1/6]$ at
$l = \hat{l} = 0$, $k_B = 1$, $\hat{k}_B = 2$, and $k_A = 1$: $0 < p_A(l) < 1/2$ and
$\|\Delta x_B\|^2 = 2/3 > 0$, while the interference-adjusted distance
$|\Delta x_B|^2 + 2\mathcal{R}\{x_A^* \Delta x_B\}$ vanishes identically (so the denominator of
Equation (27)'s $N_0^{\mathrm{equal}}$ vanishes while its numerator is nonzero for $N_0 > 0$). -/
theorem fourPam_interferenceAdjustedDist_zero :
    let pA : Fin 2 → ℝ := ![(1 / 6 : ℝ), 1 / 6]
    let xA : ℂ := nearUserComponent pA (1 : Fin 2) (0 : Fin 2)
    let ΔxB : ℂ := jointSymbolDiffB pA (0 : Fin 2) (1 : Fin 4) (0 : Fin 2) (2 : Fin 4)
    (∀ l : Fin 2, 0 < pA l ∧ pA l < 1 / 2) ∧
      ‖ΔxB‖ ^ 2 = 2 / 3 ∧
      ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re = 0 := by
  intro pA xA ΔxB
  have hp : ∀ l : Fin 2, 0 < pA l ∧ pA l < 1 / 2 := fun l ↦ by
    fin_cases l <;> simp [pA] <;> norm_num
  have hd4 : pamSpacing 4 = Real.sqrt (1 / 5) := by rw [pamSpacing_def]; norm_num
  have hxA : xA = (Real.sqrt (1 / 6) : ℂ) := by
    dsimp [xA]
    rw [nearUserComponent_def, alphaA_eq, phaseRotationFactor_zero, pamPoint_two_one]; simp [pA]
  have hΔ : ΔxB = ((-2 * Real.sqrt (1 / 6) : ℝ) : ℂ) := by
    dsimp [ΔxB]
    rw [jointSymbolDiffB_def, jointSymbolB_def, jointSymbolB_def, alphaB_eq,
      phaseRotationFactor_zero, one_mul, ← mul_sub, ← Complex.ofReal_sub, pamPoint_sub, hd4]
    simp only [pA, Matrix.cons_val_zero, Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat]
    have hprod : Real.sqrt (1 - 1 / 6) * (2 * ((1 : ℝ) - 2) * Real.sqrt (1 / 5)) =
        -2 * (Real.sqrt (5 / 6) * Real.sqrt (1 / 5)) := by norm_num; ring
    have hsq : Real.sqrt (5 / 6) * Real.sqrt (1 / 5) = Real.sqrt (1 / 6) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [← Complex.ofReal_mul, hprod, hsq]
  have hnormΔ : ‖ΔxB‖ ^ 2 = (2 / 3 : ℝ) := by
    rw [hΔ, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hre : (star xA * ΔxB).re = (-1 / 3 : ℝ) := by
    rw [hxA, hΔ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq : Real.sqrt (1 / 6) * (-2 * Real.sqrt (1 / 6)) = -2 * Real.sqrt (1 / 6) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by norm_num)]; norm_num
  have hu : ‖ΔxB‖ ^ 2 + 2 * (star xA * ΔxB).re = 0 := by rw [hnormΔ, hre]; norm_num
  exact ⟨hp, hnormΔ, hu⟩

/-- Boundary $u = 0$ Rayleigh PEP evaluation on $N = 2$, $M_A = 2$, $M_B = 4$, $p_A = [1/6, 1/6]$:
for every $h \ne 0$ and $N_0 > 0$, both the exact conditional ML PEP and `conditionalPep` equal
$1/2$, so the Rayleigh expectation over $h \sim \mathcal{N}_c(0, \beta)$ ($\beta > 0$) equals
$1/2$ (matching the continuous limit $\lim_{N_0^{\mathrm{equal}} \to +\infty}
\mathrm{rayleighPep}(\beta, N_0^{\mathrm{equal}}) = 1/2$ in `tendsto_rayleighPep_atTop`). -/
theorem measureReal_mlJointDistSq_lt_eq_half_four_pam_zero {β N0 : ℝ}
    (hβ : 0 < β) (hN0 : 0 < N0) :
    let pA : Fin 2 → ℝ := ![(1 / 6 : ℝ), 1 / 6]
    let xA : ℂ := nearUserComponent pA (1 : Fin 2) (0 : Fin 2)
    let ΔxB : ℂ := jointSymbolDiffB pA (0 : Fin 2) (1 : Fin 4) (0 : Fin 2) (2 : Fin 4)
    let sC : ℂ := superimposedSymbol pA (1 : Fin 2) (1 : Fin 4) (0 : Fin 2)
    (∀ h : ℂ, h ≠ 0 →
      (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (2 : Fin 4) <
            mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (1 : Fin 4)} = 1 / 2) ∧
      (∀ h : ℂ, conditionalPep (‖h‖ ^ 2) N0 xA ΔxB = 1 / 2) ∧
      (∫ h : ℂ, (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (2 : Fin 4) <
            mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (1 : Fin 4)}
        ∂complexGaussian1D 0 β) = 1 / 2 := by
  intro pA xA ΔxB sC
  obtain ⟨hp, _, hu⟩ := fourPam_interferenceAdjustedDist_zero
  have hΔ : ΔxB ≠ 0 := jointSymbolDiffB_ne_zero_of_even (by decide) (by decide)
    (fun l ↦ by linarith [(hp l).2]) (by decide)
  have hpt : ∀ h : ℂ, h ≠ 0 →
      (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (2 : Fin 4) <
            mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (1 : Fin 4)} = 1 / 2 :=
    fun h hh ↦ by
      rw [measureReal_mlJointDistSq_lt_eq_gaussianQ pA (1 : Fin 2) hN0 hh hΔ, hu, mul_zero,
        zero_div, gaussianQ_zero]
  have hcond : ∀ h : ℂ, conditionalPep (‖h‖ ^ 2) N0 xA ΔxB = 1 / 2 := fun h ↦ by
    rw [conditionalPep_def, hu, zero_pow two_ne_zero, mul_zero, zero_div, Real.sqrt_zero,
      gaussianQ_zero]
  have hint :
      (∫ h : ℂ, (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (2 : Fin 4) <
            mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (1 : Fin 4)}
        ∂complexGaussian1D 0 β) = 1 / 2 := by
    have hae : (fun h : ℂ ↦ (complexGaussian1D 0 N0).real
        {n : ℂ |
          mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (2 : Fin 4) <
            mlJointDistSq pA (receivedSignal h sC n) h (0 : Fin 2) (1 : Fin 4)}) =ᵐ[
        complexGaussian1D 0 β] fun _ ↦ (1 / 2 : ℝ) := by
      filter_upwards [ae_ne_zero_complexGaussian1D hβ] with h hh
      exact hpt h hh
    rw [MeasureTheory.integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  exact ⟨hpt, hcond, hint⟩

/-- Interference-free Rayleigh PEP expression $\frac{1}{2}(1 - \sqrt{\beta_A / (4 N_0 +
\beta_A)})$ with bare $N_0$. -/
def rayleighPepLiteralUA (βA N0 : ℝ) : ℝ := (1 - Real.sqrt (βA / (4 * N0 + βA))) / 2

/-- Unfolding formula for `rayleighPepLiteralUA`. -/
theorem rayleighPepLiteralUA_def (βA N0 : ℝ) :
    rayleighPepLiteralUA βA N0 = (1 - Real.sqrt (βA / (4 * N0 + βA))) / 2 := (rfl)

/-- For $\beta > 0$, `rayleighPep β` is injective on $(0, \infty)$. -/
theorem rayleighPep_eq_iff_of_pos {β N₁ N₂ : ℝ} (hβ : 0 < β) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    rayleighPep β N₁ = rayleighPep β N₂ ↔ N₁ = N₂ :=
  (strictMonoOn_rayleighPep hβ).injOn.eq_iff hN₁.le hN₂.le

/-- When $\beta_A, N_0, N_0^{\mathrm{equal}} > 0$ and $N_0^{\mathrm{equal}} \ne N_0$, the Rayleigh
fading PEP integral differs from `rayleighPepLiteralUA βA N0`. -/
theorem integral_gaussianQ_rayleighChannelSqPDF_ne_rayleighPepLiteralUA
    {βA N0 N0eq : ℝ} (hβA : 0 < βA) (hN0 : 0 < N0) (hN0eq : 0 < N0eq) (hne : N0eq ≠ N0) :
    (∫ x in Set.Ioi (0 : ℝ),
      gaussianQ (Real.sqrt (x / (2 * N0eq))) * rayleighChannelSqPDF βA x) ≠
      rayleighPepLiteralUA βA N0 := by
  rw [integral_gaussianQ_rayleighChannelSqPDF hβA hN0eq, rayleighPepLiteralUA_def,
    ← rayleighPep_def]
  exact mt (rayleighPep_eq_iff_of_pos hβA hN0eq hN0).mp hne

/-- At $N = 2$, $M_A = M_B = 2$, $p_A = [1/5, 1/5]$, $N_0 = 1$, $l = \hat{l} = 0$, $k_B = 0$,
$\hat{k}_B = 1$, and $k_A = 0$, $N_0^{\mathrm{equal}} = 5 / 36 \ne 1$. -/
theorem benchmark_equivalentNoiseVar_eq :
    equivalentNoiseVar 1
      (nearUserComponent ![(1 / 5 : ℝ), 1 / 5] (0 : Fin 2) (0 : Fin 2))
      (jointSymbolDiffB ![(1 / 5 : ℝ), 1 / 5] (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)) =
      5 / 36 := by
  have hxA : nearUserComponent ![(1 / 5 : ℝ), 1 / 5] (0 : Fin 2) (0 : Fin 2) =
      -(Real.sqrt (1 / 5) : ℂ) := by
    rw [nearUserComponent_def, alphaA_eq, phaseRotationFactor_zero, pamPoint_two_zero]; simp
  have hΔ :
      jointSymbolDiffB ![(1 / 5 : ℝ), 1 / 5] (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) =
        -((2 * Real.sqrt (4 / 5) : ℝ) : ℂ) := by
    rw [jointSymbolDiffB_def, jointSymbolB_two_zero_zero, jointSymbolB_two_zero_one]
    simp only [Matrix.cons_val_zero]; norm_num; ring
  have hnormΔ : ‖-((2 * Real.sqrt (4 / 5) : ℝ) : ℂ)‖ ^ 2 = (16 / 5 : ℝ) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hmul : Real.sqrt (1 / 5) * (2 * Real.sqrt (4 / 5)) = 4 / 5 := by
    rw [show Real.sqrt (1 / 5) * (2 * Real.sqrt (4 / 5)) =
      2 * (Real.sqrt (1 / 5) * Real.sqrt (4 / 5)) by ring, ← Real.sqrt_mul (by norm_num),
      show ((1 / 5 : ℝ) * (4 / 5)) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hre :
      (star (-(Real.sqrt (1 / 5) : ℂ)) * -((2 * Real.sqrt (4 / 5) : ℝ) : ℂ)).re = 4 / 5 := by
    rw [star_neg, neg_mul_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, hmul]
  rw [equivalentNoiseVar_def, hxA, hΔ, hnormΔ, hre]; norm_num

/-- Counterexample to the bare-noise Rayleigh PEP formula on $\beta_A = 10$, $N = 2$,
$M_A = M_B = 2$, $p_A = [1/5, 1/5]$, $N_0 = 1$, $l = \hat{l} = 0$, $k_B = 0$, $\hat{k}_B = 1$,
and $k_A = 0$: $0 < p_A(l) < 1/2$, yet the Rayleigh PEP integral differs from
`rayleighPepLiteralUA 10 1`. -/
theorem benchmark_integral_conditionalPep_ne_rayleighPepLiteralUA :
    (∀ l : Fin 2, 0 < (![(1 / 5 : ℝ), 1 / 5] : Fin 2 → ℝ) l ∧
        (![(1 / 5 : ℝ), 1 / 5] : Fin 2 → ℝ) l < 1 / 2) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        conditionalPep x 1
          (nearUserComponent ![(1 / 5 : ℝ), 1 / 5] (0 : Fin 2) (0 : Fin 2))
          (jointSymbolDiffB ![(1 / 5 : ℝ), 1 / 5]
            (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)) *
          rayleighChannelSqPDF 10 x) ≠ rayleighPepLiteralUA 10 1 := by
  refine ⟨fun l ↦ by fin_cases l <;> simp <;> norm_num, ?_⟩
  simp_rw [conditionalPep_eq_of_equivalentNoiseVar, benchmark_equivalentNoiseVar_eq]
  exact integral_gaussianQ_rayleighChannelSqPDF_ne_rayleighPepLiteralUA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2107_12668
