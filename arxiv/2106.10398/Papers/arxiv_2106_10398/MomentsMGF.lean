module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2106_10398.Basic
public import TauCeti.Probability.Distributions.Gumbel.Transforms

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Moment-Generating Function, Characteristic Function, and Moments of the BG Distribution

This module formalizes Subsections 3.6 and 3.7 of `arXiv:2106.10398v1` ("On the bimodal Gumbel
model with application to environmental data" by Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom,
and Marcelo Bourguignon), establishing parametric derivatives of Euler's Gamma integral, the closed
form of exponential-power moments and the moment-generating function on the full finiteness
half-line $t < 1/\sigma$, the characteristic function by analytic continuation, exact evaluations of
$I(k; 0, +\infty)$ for $0 \le k \le 6$, the general raw moments, the first three moments, positivity
of the variance, and standardized moments.

## Main declarations

* `Papers.arxiv_2106_10398.gammaLogMoment`: logarithmic Gamma moments
  $\int_0^\infty \ln^k(z) z^{\alpha - 1} e^{-z}\,dz$.
* `Papers.arxiv_2106_10398.gammaLogMoment_eq_iteratedDeriv_Gamma`,
  `Papers.arxiv_2106_10398.incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma`: identification
  of logarithmic Gamma moments with iterated derivatives $\Gamma^{(k)}(\alpha)$.
* `Papers.arxiv_2106_10398.integral_pow_mul_exp_gumbelMeasure`,
  `Papers.arxiv_2106_10398.integral_pow_mul_exp_bgMeasure`: exponential-power moments on the full
  domain $t < 1/\sigma$.
* `Papers.arxiv_2106_10398.mgf_id_bgMeasure`, `Papers.arxiv_2106_10398.charFun_bgMeasure`:
  closed-form MGF on $(-\infty, 1/\sigma)$ and characteristic function on $\mathbb{R}$.
* `Papers.arxiv_2106_10398.integral_pow_bgMeasure_eq`,
  `Papers.arxiv_2106_10398.incompleteLogExpMoment_one_top_eq` through
  `Papers.arxiv_2106_10398.incompleteLogExpMoment_six_top_eq`: general raw moment formula and
  exact evaluations of $I(k; 0, +\infty)$ for $k = 0, \dots, 6$.
* `Papers.arxiv_2106_10398.integral_id_bgMeasure`,
  `Papers.arxiv_2106_10398.integral_sq_bgMeasure`,
  `Papers.arxiv_2106_10398.integral_cube_bgMeasure`,
  `Papers.arxiv_2106_10398.variance_id_bgMeasure`,
  `Papers.arxiv_2106_10398.variance_id_bgMeasure_pos`: explicit first three moments and positivity
  of the variance.
* `Papers.arxiv_2106_10398.standardized_moment_bgMeasure_eq`,
  `Papers.arxiv_2106_10398.standardized_moment_bgMeasure_expBin`: binomial expansions for
  standardized moments.

## Source correspondence

* Subsection 3.6 (`\eqref{claim-1}`, `\eqref{form-mom-trunc-1}`): `gammaLogMoment`,
  `integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi`, `hasDerivAt_gammaLogMoment`,
  `gammaLogMoment_eq_iteratedDeriv_Gamma`, `incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma`.
* Subsection 3.6 (`Theorem \ref{mgf-1}`, generalized from $t < \min\{0, -m/\sigma\}$ to
  $t < 1/\sigma$): `integrable_pow_mul_exp_gumbelMeasure`, `integral_pow_mul_exp_gumbelMeasure`,
  `integrable_pow_mul_exp_bgMeasure`, `integral_pow_mul_exp_bgMeasure`.
* Subsection 3.6 (`Corollary \ref{mgf}` and Remarks, generalized from $t < 0$ to $t < 1/\sigma$):
  `integrable_exp_mul_id_bgMeasure_iff`, `integrableExpSet_id_bgMeasure`, `mgf_id_bgMeasure`,
  `mgf_id_bgMeasure_delta_zero`, `complexMGF_id_bgMeasure`, `charFun_bgMeasure`.
* Subsection 3.7 (`Theorem \ref{car-moments}`, `\eqref{improper-int}`, `Corollary`,
  `\eqref{variance}`, `Remark (Standardized moments)`, `\eqref{exp-bin}`):
  `integral_pow_gumbelMeasure`, `integrable_pow_bgMeasure`, `integral_pow_bgMeasure_eq`,
  `iteratedDeriv_succ_Gamma_of_pos`, `incompleteLogExpMoment_succ_zero_top`,
  `polygamma_of_pos_one`, `incompleteLogExpMoment_one_top_eq`–`incompleteLogExpMoment_six_top_eq`,
  `integral_id_bgMeasure`, `integral_sq_bgMeasure`, `integral_cube_bgMeasure`,
  `variance_id_bgMeasure`, `variance_id_bgMeasure_pos`,
  `standardized_moment_bgMeasure_eq`, `standardized_moment_bgMeasure_expBin`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology Nat

namespace Papers.arxiv_2106_10398

/-! ### Parametric Gamma derivatives -/

/-- Logarithmic Gamma moment $\int_0^\infty (\log z)^k z^{\alpha - 1} e^{-z}\,dz$. -/
@[expose] def gammaLogMoment (k : ℕ) (α : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), (Real.log z) ^ k * z ^ (α - 1) * Real.exp (-z)

/-- Unfolding lemma for `gammaLogMoment`. -/
theorem gammaLogMoment_def (k : ℕ) (α : ℝ) :
    gammaLogMoment k α =
      ∫ z in Set.Ioi (0 : ℝ), (Real.log z) ^ k * z ^ (α - 1) * Real.exp (-z) := rfl

/-- For every `k : ℕ` and `0 < α`, `z ↦ (log z) ^ k * z ^ (α - 1) * exp (-z)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi (k : ℕ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun z : ℝ ↦ (Real.log z) ^ k * z ^ (α - 1) * Real.exp (-z)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun z ↦ (Real.log z) ^ k * Real.exp (-z)
  have hfc : LocallyIntegrableOn f (Set.Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine ((continuousOn_of_forall_continuousAt fun z (hz : 0 < z) ↦
      Real.continuousAt_log hz.ne').pow k).mul (by fun_prop)
  have hf_top : f =O[atTop] (· ^ (-(α + 1))) := by
    have hl : (fun z : ℝ ↦ (Real.log z) ^ k) =O[atTop] fun z : ℝ ↦ z ^ (k : ℝ) := by
      have h1 := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).isBigO.pow k
      refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z _
      simp [Real.rpow_one, Real.rpow_natCast]
    have he : (fun z : ℝ ↦ Real.exp (-z)) =O[atTop] fun z : ℝ ↦ z ^ (-(α + 1 + (k : ℝ))) := by
      have h := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) zero_lt_one
        (-(α + 1 + (k : ℝ)))).isBigO
      exact h.congr' (Eventually.of_forall fun z ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)
    refine (hl.mul he).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [← Real.rpow_add hz]
    congr 1
    ring
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-(α / 2))) := by
    have ho : (fun z : ℝ ↦ |Real.log z| ^ (k : ℝ)) =O[𝓝[>] 0] fun z : ℝ ↦ z ^ (-(α / 2)) :=
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ) (by linarith : -(α / 2) < 0)).isBigO
    have hf_le : f =O[𝓝[>] 0] fun z : ℝ ↦ |Real.log z| ^ (k : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      have hexp : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz.1])
      simp only [f, one_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.rpow_natCast, abs_abs]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) k) hexp
    exact hf_le.trans ho
  have hm := mellin_convergent_of_isBigO_scalar hfc hf_top (by linarith : α < α + 1)
    hf_bot (by linarith : α / 2 < α)
  refine hm.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
  dsimp only [f]
  ring

/-- Parametric differentiation of `gammaLogMoment`: for every `k : ℕ` and `0 < α`, the derivative
of `gammaLogMoment k` at `α` is `gammaLogMoment (k + 1) α`. -/
theorem hasDerivAt_gammaLogMoment (k : ℕ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (gammaLogMoment k) (gammaLogMoment (k + 1) α) α := by
  let α₀ : ℝ := α / 2
  let α₁ : ℝ := α + 1
  have hα₀ : 0 < α₀ := half_pos hα
  have hα₁ : 0 < α₁ := by linarith
  let s : Set ℝ := Set.Ioo α₀ α₁
  have hs : s ∈ 𝓝 α := Ioo_mem_nhds (half_lt_self hα) (lt_add_one α)
  let F : ℝ → ℝ → ℝ := fun a z ↦ (Real.log z) ^ k * z ^ (a - 1) * Real.exp (-z)
  let F' : ℝ → ℝ → ℝ := fun a z ↦ (Real.log z) ^ (k + 1) * z ^ (a - 1) * Real.exp (-z)
  let bound : ℝ → ℝ := fun z ↦ ‖F' α₀ z‖ + ‖F' α₁ z‖
  have hF_meas : ∀ᶠ a in 𝓝 α, AEStronglyMeasurable (F a) (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall fun a ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (((continuousOn_of_forall_continuousAt fun z (hz : 0 < z) ↦
      Real.continuousAt_log hz.ne').pow k).mul
      (continuousOn_id.rpow_const fun z hz ↦ Or.inl (ne_of_gt hz))).mul (by fun_prop)
  have hF_int : Integrable (F α) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi k hα
  have hF'_meas : AEStronglyMeasurable (F' α) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi (k + 1) hα).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ∀ a ∈ s, ‖F' a z‖ ≤ bound z := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) a ha ↦ ?_
    have hnorm (b : ℝ) : ‖F' b z‖ = |Real.log z| ^ (k + 1) * z ^ (b - 1) * Real.exp (-z) := by
      simp only [F', norm_mul, norm_pow, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hz _), abs_of_pos (Real.exp_pos _)]
    rw [hnorm a]
    rcases le_or_gt 1 z with hz1 | hz1
    · have hrpow : z ^ (a - 1) ≤ z ^ (α₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hz1 (by linarith [ha.2])
      have hle : |Real.log z| ^ (k + 1) * z ^ (a - 1) * Real.exp (-z) ≤ ‖F' α₁ z‖ := by
        rw [hnorm α₁]
        gcongr
      exact hle.trans (le_add_of_nonneg_left (norm_nonneg _))
    · have hrpow : z ^ (a - 1) ≤ z ^ (α₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hz hz1.le (by linarith [ha.1])
      have hle : |Real.log z| ^ (k + 1) * z ^ (a - 1) * Real.exp (-z) ≤ ‖F' α₀ z‖ := by
        rw [hnorm α₀]
        gcongr
      exact hle.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi (k + 1) hα₀).norm.add
      (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi (k + 1) hα₁).norm
  have h_diff : ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ∀ a ∈ s,
      HasDerivAt (F · z) (F' a z) a := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) a _ ↦ ?_
    have hrpow : HasDerivAt (fun x : ℝ ↦ z ^ (x - 1)) (z ^ (a - 1) * Real.log z) a := by
      simpa only [Function.comp_def, mul_one] using!
        (Real.hasStrictDerivAt_const_rpow hz (a - 1)).hasDerivAt.comp a
          ((hasDerivAt_id' a).sub_const 1)
    have hmul := (hrpow.const_mul ((Real.log z) ^ k)).mul_const (Real.exp (-z))
    refine hmul.congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2

/-- Identification of `gammaLogMoment k α` with the `k`-th derivative of `Real.Gamma` for
every `k : ℕ` and `0 < α`. -/
theorem gammaLogMoment_eq_iteratedDeriv_Gamma (k : ℕ) {α : ℝ} (hα : 0 < α) :
    gammaLogMoment k α = iteratedDeriv k Real.Gamma α := by
  induction k generalizing α with
  | zero =>
    simp only [gammaLogMoment_def, pow_zero, one_mul, iteratedDeriv_zero]
    rw [Real.Gamma_eq_integral hα]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ mul_comm _ _
  | succ k ih =>
    have hev : iteratedDeriv k Real.Gamma =ᶠ[𝓝 α] gammaLogMoment k := by
      filter_upwards [isOpen_Ioi.mem_nhds hα] with y hy
      exact (ih hy).symm
    have hd := (hasDerivAt_gammaLogMoment k hα).congr_of_eventuallyEq hev
    rw [iteratedDeriv_succ, hd.deriv]

/-- Evaluation of the complete logarithmic-exponential moment $I(k; 0, +\infty)$ in terms of
$\Gamma^{(k)}(1)$. -/
theorem incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma (k : ℕ) :
    incompleteLogExpMoment k 0 ⊤ = (-1 : ℝ) ^ k * iteratedDeriv k Real.Gamma 1 := by
  rw [incompleteLogExpMoment_top_of_nonneg k le_rfl,
    ← gammaLogMoment_eq_iteratedDeriv_Gamma k zero_lt_one, gammaLogMoment_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  simp

private lemma analyticOnNhd_Gamma_re_pos :
    AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  refine (Complex.differentiableAt_Gamma z fun k hk ↦ ?_).differentiableWithinAt
  have hre : 0 < z.re := hz
  rw [hk] at hre
  have hn : (0 : ℝ) < -(k : ℝ) := by simpa using hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma analyticOnNhd_iteratedDeriv_complexGamma (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n Complex.Gamma) {z : ℂ | 0 < z.re} := by
  induction n with
  | zero =>
    simpa only [iteratedDeriv_zero] using analyticOnNhd_Gamma_re_pos
  | succ n ih =>
    simpa only [iteratedDeriv_succ] using ih.deriv

private lemma ofReal_iteratedDeriv_Gamma_and_contDiffAt (n : ℕ) :
    (∀ x : ℝ, 0 < x →
        ((iteratedDeriv n Real.Gamma x : ℝ) : ℂ) = iteratedDeriv n Complex.Gamma (x : ℂ)) ∧
      ∀ x : ℝ, 0 < x → ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv n Real.Gamma) x := by
  induction n with
  | zero =>
    refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · simp [Complex.Gamma_ofReal]
    · have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re) x :=
        (analyticOnNhd_Gamma_re_pos (x : ℂ) (by simpa using hx)).contDiffAt.real_of_complex
      simpa only [iteratedDeriv_zero] using
        hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Complex.Gamma_ofReal, Complex.ofReal_re])
  | succ n ih =>
    have hbridge (x : ℝ) (hx : 0 < x) :
        ((iteratedDeriv (n + 1) Real.Gamma x : ℝ) : ℂ) =
          iteratedDeriv (n + 1) Complex.Gamma (x : ℂ) := by
      have hc := (analyticOnNhd_iteratedDeriv_complexGamma n (x : ℂ)
        (by simpa using hx)).differentiableAt.hasDerivAt.comp_ofReal
      have hr := ((ih.2 x hx).differentiableAt (by simp)).hasDerivAt.ofReal_comp
      have hev : (fun y : ℝ ↦ ((iteratedDeriv n Real.Gamma y : ℝ) : ℂ)) =ᶠ[𝓝 x]
          fun y : ℝ ↦ iteratedDeriv n Complex.Gamma (y : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact ih.1 y hy
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact (hr.congr_of_eventuallyEq hev.symm).unique hc
    refine ⟨hbridge, fun x hx ↦ ?_⟩
    have hc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : ℝ ↦ (iteratedDeriv (n + 1) Complex.Gamma (y : ℂ)).re) x :=
      (analyticOnNhd_iteratedDeriv_complexGamma (n + 1) (x : ℂ)
        (by simpa using hx)).contDiffAt.real_of_complex
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [← hbridge y hy, Complex.ofReal_re]

private lemma ofReal_iteratedDeriv_Gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ((iteratedDeriv n Real.Gamma x : ℝ) : ℂ) = iteratedDeriv n Complex.Gamma (x : ℂ) :=
  (ofReal_iteratedDeriv_Gamma_and_contDiffAt n).1 x hx

private lemma contDiffAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (⊤ : ℕ∞) Real.Gamma x := by
  simpa only [iteratedDeriv_zero] using (ofReal_iteratedDeriv_Gamma_and_contDiffAt 0).2 x hx

/-! ### Exponential moments, moment-generating function, and characteristic function -/

private lemma gumbel_exp_integrand_eq {μ σ t : ℝ} (k : ℕ) {e : ℝ} (he : 0 < e) :
    ((1 : ℝ) * Real.exp (-(1 * e))) •
        ((μ - σ * Real.log e) ^ k * Real.exp (t * (μ - σ * Real.log e))) =
      ∑ i ∈ Finset.range (k + 1),
        (Real.exp (t * μ) * (k.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (k - i) * σ ^ i) *
          ((Real.log e) ^ i * e ^ ((1 - σ * t) - 1) * Real.exp (-e)) := by
  have hexp : Real.exp (t * (μ - σ * Real.log e)) = Real.exp (t * μ) * e ^ (-σ * t) := by
    rw [Real.rpow_def_of_pos he, ← Real.exp_add]
    congr 1
    ring
  have hpow : (μ - σ * Real.log e) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (k - i) * σ ^ i * (Real.log e) ^ i := by
    have h := add_pow (-σ * Real.log e) μ k
    rw [show -σ * Real.log e + μ = μ - σ * Real.log e by ring] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, show (-σ) ^ i = σ ^ i * (-1 : ℝ) ^ i by
      rw [← mul_pow]; congr 1; ring]
    ring
  rw [smul_eq_mul, one_mul, one_mul, hexp, hpow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (1 - σ * t) - 1 = -σ * t by ring]
  ring

private lemma integrableOn_gumbel_exp_integrand {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ)
    {t : ℝ} (ht : t < 1 / σ) :
    IntegrableOn
      (fun e : ℝ ↦ ((1 : ℝ) * Real.exp (-(1 * e))) •
        ((μ - σ * Real.log e) ^ k * Real.exp (t * (μ - σ * Real.log e))))
      (Set.Ioi 0) := by
  have hshape : 0 < 1 - σ * t := by
    rw [lt_div_iff₀ hσ] at ht
    nlinarith
  have hsum : IntegrableOn
      (fun e : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        (Real.exp (t * μ) * (k.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (k - i) * σ ^ i) *
          ((Real.log e) ^ i * e ^ ((1 - σ * t) - 1) * Real.exp (-e)))
      (Set.Ioi 0) :=
    integrable_finsetSum _ fun i _ ↦
      (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi i hshape).const_mul _
  exact hsum.congr_fun (fun e (he : 0 < e) ↦ (gumbel_exp_integrand_eq k he).symm)
    measurableSet_Ioi

/-- For `0 < σ`, `k : ℕ`, and `t < 1 / σ`, `y ↦ y ^ k * exp (t * y)` is integrable under
`gumbelMeasure μ σ`. -/
theorem integrable_pow_mul_exp_gumbelMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ)
    {t : ℝ} (ht : t < 1 / σ) :
    Integrable (fun y : ℝ ↦ y ^ k * Real.exp (t * y)) (TauCeti.Probability.gumbelMeasure μ σ) := by
  rw [TauCeti.Probability.gumbelMeasure_of_pos hσ μ,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos _).2
    (integrableOn_gumbel_exp_integrand hσ μ k ht)

/-- Exponential-power moments of `gumbelMeasure μ σ` for `0 < σ`, `k : ℕ`, and `t < 1 / σ`. -/
theorem integral_pow_mul_exp_gumbelMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ)
    {t : ℝ} (ht : t < 1 / σ) :
    ∫ y : ℝ, y ^ k * Real.exp (t * y) ∂TauCeti.Probability.gumbelMeasure μ σ =
      Real.exp (t * μ) * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (k - i) * σ ^ i *
          iteratedDeriv i Real.Gamma (1 - σ * t) := by
  have hshape : 0 < 1 - σ * t := by
    rw [lt_div_iff₀ hσ] at ht
    nlinarith
  rw [TauCeti.Probability.gumbelMeasure_of_pos hσ μ,
    integral_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  rw [setIntegral_congr_fun measurableSet_Ioi fun e (he : 0 < e) ↦
    gumbel_exp_integrand_eq k he]
  rw [integral_finsetSum _ fun i _ ↦
    (integrableOn_log_pow_mul_rpow_mul_exp_neg_Ioi i hshape).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← gammaLogMoment_def, gammaLogMoment_eq_iteratedDeriv_Gamma i hshape]
  ring

/-- For `0 < σ`, `m : ℕ`, and `t < 1 / σ`, `x ↦ x ^ m * exp (t * x)` is integrable under
`bgMeasure μ σ δ`. -/
theorem integrable_pow_mul_exp_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (m : ℕ)
    {t : ℝ} (ht : t < 1 / σ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (t * x)) (bgMeasure μ σ δ) := by
  rw [integrable_bgMeasure_iff]
  have h0 := integrable_pow_mul_exp_gumbelMeasure hσ μ m ht
  have h1 := integrable_pow_mul_exp_gumbelMeasure hσ μ (m + 1) ht
  have h2 := integrable_pow_mul_exp_gumbelMeasure hσ μ (m + 2) ht
  refine ⟨h0, (h1.const_mul δ).congr (ae_of_all _ fun y ↦ ?_),
    (h2.const_mul (δ ^ 2)).congr (ae_of_all _ fun y ↦ ?_)⟩
  · simp only [smul_eq_mul, pow_succ]
    ring
  · simp only [smul_eq_mul, pow_add]
    ring

private lemma bg_mgf_sum_alg (m : ℕ) (μ σ δ : ℝ) (g : ℕ → ℝ) :
    2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m - i) * σ ^ i * g i) -
      2 * δ * (∑ i ∈ Finset.range (m + 2),
        ((m + 1).choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m + 1 - i) * σ ^ i * g i) +
      δ ^ 2 * (∑ i ∈ Finset.range (m + 3),
        ((m + 2).choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m + 2 - i) * σ ^ i * g i) =
    (-1 : ℝ) ^ (m + 2) *
        (δ ^ 2 * σ ^ (m + 2) * g (m + 2) +
          δ * σ ^ (m + 1) * (2 - δ * μ * (m + 2 : ℝ)) * g (m + 1)) +
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * σ ^ i * μ ^ (m - i) *
          (2 * (m.choose i : ℝ) - 2 * δ * μ * ((m + 1).choose i : ℝ) +
            δ ^ 2 * μ ^ 2 * ((m + 2).choose i : ℝ)) *
          g i := by
  rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 2),
    Finset.sum_range_succ (n := m + 1)]
  simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, one_mul, mul_one,
    show m + 2 - (m + 1) = 1 by omega, pow_one]
  have hch : ((m + 2).choose (m + 1) : ℝ) = (m : ℝ) + 2 := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.choose_succ_self_right]
    push_cast
    ring
  have hsign : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ (m + 2) := by
    rw [pow_succ (-1 : ℝ) (m + 1)]
    ring
  have htail :
      2 * (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m - i) * σ ^ i * g i) -
      2 * δ * (∑ i ∈ Finset.range (m + 1),
        ((m + 1).choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m + 1 - i) * σ ^ i * g i) +
      δ ^ 2 * (∑ i ∈ Finset.range (m + 1),
        ((m + 2).choose i : ℝ) * (-1 : ℝ) ^ i * μ ^ (m + 2 - i) * σ ^ i * g i) =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * σ ^ i * μ ^ (m - i) *
          (2 * (m.choose i : ℝ) - 2 * δ * μ * ((m + 1).choose i : ℝ) +
            δ ^ 2 * μ ^ 2 * ((m + 2).choose i : ℝ)) *
          g i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp1 : μ ^ (m + 1 - i) = μ * μ ^ (m - i) := by
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ']
    have hp2 : μ ^ (m + 2 - i) = μ ^ 2 * μ ^ (m - i) := by
      rw [show m + 2 - i = (m - i) + 2 by omega, pow_add]
      ring
    rw [hp1, hp2]
    ring
  rw [hch, hsign]
  linear_combination htail

/-- Closed-form exponential-power moment $\mathbb{E}[X^m \exp(t X)]$ for the bimodal Gumbel
distribution, valid on the full finiteness domain $t < 1 / \sigma$. -/
theorem integral_pow_mul_exp_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (m : ℕ)
    {t : ℝ} (ht : t < 1 / σ) :
    ∫ x : ℝ, x ^ m * Real.exp (t * x) ∂bgMeasure μ σ δ =
      ((-1 : ℝ) ^ (m + 2) * Real.exp (t * μ) *
        (δ ^ 2 * σ ^ (m + 2) * iteratedDeriv (m + 2) Real.Gamma (1 - σ * t) +
          δ * σ ^ (m + 1) * (2 - δ * μ * (m + 2 : ℝ)) *
            iteratedDeriv (m + 1) Real.Gamma (1 - σ * t))) / partitionZ μ σ δ +
      (Real.exp (t * μ) * ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * σ ^ i * μ ^ (m - i) *
          (2 * (m.choose i : ℝ) - 2 * δ * μ * ((m + 1).choose i : ℝ) +
            δ ^ 2 * μ ^ 2 * ((m + 2).choose i : ℝ)) *
          iteratedDeriv i Real.Gamma (1 - σ * t)) / partitionZ μ σ δ := by
  have hint := integrable_pow_mul_exp_bgMeasure hσ μ δ m ht
  rw [integral_bgMeasure_eq_gumbel_poly μ σ δ hint]
  have h0 := integral_pow_mul_exp_gumbelMeasure hσ μ m ht
  have h1 : ∫ y : ℝ, y • (y ^ m * Real.exp (t * y)) ∂TauCeti.Probability.gumbelMeasure μ σ =
      ∫ y : ℝ, y ^ (m + 1) * Real.exp (t * y) ∂TauCeti.Probability.gumbelMeasure μ σ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, pow_succ]
    ring
  have h2 : ∫ y : ℝ, y ^ 2 • (y ^ m * Real.exp (t * y)) ∂TauCeti.Probability.gumbelMeasure μ σ =
      ∫ y : ℝ, y ^ (m + 2) * Real.exp (t * y) ∂TauCeti.Probability.gumbelMeasure μ σ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, pow_add]
    ring
  rw [h1, h2, h0, integral_pow_mul_exp_gumbelMeasure hσ μ (m + 1) ht,
    integral_pow_mul_exp_gumbelMeasure hσ μ (m + 2) ht]
  simp only [smul_eq_mul]
  have halg := bg_mgf_sum_alg m μ σ δ fun i ↦ iteratedDeriv i Real.Gamma (1 - σ * t)
  rw [← add_div, div_eq_inv_mul]
  congr 1
  linear_combination Real.exp (t * μ) * halg

/-- The exponential integrand `x ↦ exp (t * x)` is integrable under `bgMeasure μ σ δ` (for
`0 < σ`) if and only if `t < 1 / σ`. -/
@[simp]
theorem integrable_exp_mul_id_bgMeasure_iff {σ : ℝ} (hσ : 0 < σ) (μ δ t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (bgMeasure μ σ δ) ↔ t < 1 / σ := by
  constructor
  · intro h
    have hg := ((integrable_bgMeasure_iff μ σ δ).1 h).1
    exact (TauCeti.Probability.integrable_exp_mul_id_gumbelMeasure_iff hσ).1 hg
  · intro ht
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_bgMeasure hσ μ δ 0 ht

/-- The exact exponential-integrability domain of `bgMeasure μ σ δ` for `0 < σ` is
`(-∞, 1 / σ)`. -/
@[simp]
theorem integrableExpSet_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    integrableExpSet id (bgMeasure μ σ δ) = Set.Iio (1 / σ) := by
  ext t
  rw [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio]
  simpa only [id_eq] using integrable_exp_mul_id_bgMeasure_iff hσ μ δ t

/-- Closed-form moment-generating function of `bgMeasure μ σ δ` on its exact finiteness domain
`t < 1 / σ`. -/
theorem mgf_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) {t : ℝ} (ht : t < 1 / σ) :
    mgf id (bgMeasure μ σ δ) t =
      (Real.exp (μ * t) * Real.Gamma (1 - σ * t) *
        (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
          2 * σ * δ * (1 - μ * δ) * Real.digamma (1 - σ * t) +
          σ ^ 2 * δ ^ 2 / Real.Gamma (1 - σ * t) *
            iteratedDeriv 2 Real.Gamma (1 - σ * t))) /
        partitionZ μ σ δ := by
  have hshape : 0 < 1 - σ * t := by
    rw [lt_div_iff₀ hσ] at ht
    nlinarith
  have hΓ_ne : Real.Gamma (1 - σ * t) ≠ 0 := (Real.Gamma_pos_of_pos hshape).ne'
  have hdig : Real.Gamma (1 - σ * t) * Real.digamma (1 - σ * t) =
      deriv Real.Gamma (1 - σ * t) := by
    rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hΓ_ne]
  have hm := integral_pow_mul_exp_bgMeasure hσ μ δ 0 ht
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one, mul_one, iteratedDeriv_zero,
    iteratedDeriv_one] at hm
  change ∫ x : ℝ, Real.exp (t * x) ∂bgMeasure μ σ δ = _ at hm
  rw [mgf, show (fun x : ℝ ↦ Real.exp (t * id x)) = fun x ↦ Real.exp (t * x) from rfl, hm,
    ← add_div]
  congr 1
  have hdiv : Real.Gamma (1 - σ * t) *
      (σ ^ 2 * δ ^ 2 / Real.Gamma (1 - σ * t) * iteratedDeriv 2 Real.Gamma (1 - σ * t)) =
      σ ^ 2 * δ ^ 2 * iteratedDeriv 2 Real.Gamma (1 - σ * t) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hΓ_ne]
  rw [show Real.exp (μ * t) = Real.exp (t * μ) by rw [mul_comm], mul_assoc (Real.exp (t * μ)),
    mul_add (Real.Gamma (1 - σ * t)), mul_add (Real.Gamma (1 - σ * t)), hdiv,
    show Real.Gamma (1 - σ * t) * (2 * σ * δ * (1 - μ * δ) * Real.digamma (1 - σ * t)) =
      2 * σ * δ * (1 - μ * δ) * (Real.Gamma (1 - σ * t) * Real.digamma (1 - σ * t)) by ring,
    hdig]
  ring

/-- At `δ = 0`, the moment-generating function of `bgMeasure μ σ 0` reduces to the standard
Gumbel MGF `exp (μ * t) * Gamma (1 - σ * t)` on `t < 1 / σ`. -/
theorem mgf_id_bgMeasure_delta_zero {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {t : ℝ} (ht : t < 1 / σ) :
    mgf id (bgMeasure μ σ 0) t = Real.exp (μ * t) * Real.Gamma (1 - σ * t) := by
  rw [mgf_id_bgMeasure hσ μ 0 ht, partitionZ_delta_zero]
  ring

/-- The real restriction of `complexMGF id (bgMeasure μ σ δ)` equals `mgf id (bgMeasure μ σ δ)`.
-/
theorem complexMGF_id_bgMeasure_ofReal (μ σ δ t : ℝ) :
    complexMGF id (bgMeasure μ σ δ) (t : ℂ) = (mgf id (bgMeasure μ σ δ) t : ℂ) :=
  complexMGF_ofReal t

/-- The characteristic function of `bgMeasure μ σ δ` at `t` equals its `complexMGF` at
`Complex.I * t`. -/
theorem complexMGF_id_bgMeasure_I_mul (μ σ δ t : ℝ) :
    complexMGF id (bgMeasure μ σ δ) (Complex.I * t) = charFun (bgMeasure μ σ δ) t := by
  rw [mul_comm, complexMGF_id_mul_I]

private def bgComplexMGF (μ σ δ : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp (μ * z) * Complex.Gamma (1 - σ * z) *
    (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
      2 * σ * δ * (1 - μ * δ) * Complex.digamma (1 - σ * z) +
      σ ^ 2 * δ ^ 2 / Complex.Gamma (1 - σ * z) *
        iteratedDeriv 2 Complex.Gamma (1 - σ * z))) /
    (partitionZ μ σ δ : ℂ)

private lemma analyticOnNhd_bgComplexMGF {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    AnalyticOnNhd ℂ (bgComplexMGF μ σ δ) {z : ℂ | z.re < 1 / σ} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
    (isOpen_lt Complex.continuous_re continuous_const)
  simp only [Set.mem_ofPred_eq] at hz
  have hshape : 0 < (1 - (σ : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [lt_div_iff₀ hσ] at hz
    nlinarith
  have hnonpole : ∀ k : ℕ, (1 - (σ : ℂ) * z) + k ≠ 0 := fun k hk ↦ by
    have hre : 0 < ((1 - (σ : ℂ) * z) + k).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hk, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hneg_nat : ∀ k : ℕ, 1 - (σ : ℂ) * z ≠ -(k : ℂ) := fun k hk ↦
    hnonpole k (by linear_combination hk)
  have hΓ : DifferentiableAt ℂ Complex.Gamma (1 - (σ : ℂ) * z) :=
    Complex.differentiableAt_Gamma _ hneg_nat
  have hΓ_ne : Complex.Gamma (1 - (σ : ℂ) * z) ≠ 0 := Complex.Gamma_ne_zero hneg_nat
  have hdig : DifferentiableAt ℂ Complex.digamma (1 - (σ : ℂ) * z) := by
    simpa only [funext Complex.polygamma_zero] using Complex.differentiableAt_polygamma 0 hnonpole
  have hΓ2 : DifferentiableAt ℂ (iteratedDeriv 2 Complex.Gamma) (1 - (σ : ℂ) * z) :=
    (analyticOnNhd_iteratedDeriv_complexGamma 2 (1 - (σ : ℂ) * z) hshape).differentiableAt
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (σ : ℂ) * w) z := by fun_prop
  have hcΓ : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - (σ : ℂ) * w)) z := hΓ.comp z hlin
  have hcdig : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.digamma (1 - (σ : ℂ) * w)) z :=
    hdig.comp z hlin
  have hcΓ2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ iteratedDeriv 2 Complex.Gamma (1 - (σ : ℂ) * w)) z := by
    simpa only [Function.comp_def] using hΓ2.comp z hlin
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp ((μ : ℂ) * w)) z := by fun_prop
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦
        (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
          2 * σ * δ * (1 - μ * δ) * Complex.digamma (1 - σ * w) +
          σ ^ 2 * δ ^ 2 / Complex.Gamma (1 - σ * w) *
            iteratedDeriv 2 Complex.Gamma (1 - σ * w))) z := by
    refine ((DifferentiableAt.add (differentiableAt_const _)
      (hcdig.const_mul _))).add ?_
    exact ((differentiableAt_const _).div hcΓ hΓ_ne).mul hcΓ2
  unfold bgComplexMGF
  exact ((hexp.mul hcΓ).mul hnum).div_const (partitionZ μ σ δ : ℂ) |>.differentiableWithinAt

private lemma bgComplexMGF_ofReal {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) {t : ℝ} (ht : t < 1 / σ) :
    bgComplexMGF μ σ δ t = mgf id (bgMeasure μ σ δ) t := by
  have hshape : 0 < 1 - σ * t := by
    rw [lt_div_iff₀ hσ] at ht
    nlinarith
  rw [mgf_id_bgMeasure hσ μ δ ht, bgComplexMGF]
  have hexp : Complex.exp ((μ : ℂ) * t) = (Real.exp (μ * t) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  have hΓ : Complex.Gamma (1 - (σ : ℂ) * t) = (Real.Gamma (1 - σ * t) : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul] using
      Complex.Gamma_ofReal (1 - σ * t)
  have hdig : Complex.digamma (1 - (σ : ℂ) * t) = (Real.digamma (1 - σ * t) : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul] using
      Complex.digamma_ofReal (x := 1 - σ * t)
  have hΓ2 : iteratedDeriv 2 Complex.Gamma (1 - (σ : ℂ) * (t : ℂ)) =
      ((iteratedDeriv 2 Real.Gamma (1 - σ * t) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul] using
      (ofReal_iteratedDeriv_Gamma 2 hshape).symm
  rw [hexp, hΓ, hdig, hΓ2]
  push_cast
  rfl

/-- Complex moment-generating function of `bgMeasure μ σ δ` on the half-plane `z.re < 1 / σ`. -/
theorem complexMGF_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) {z : ℂ} (hz : z.re < 1 / σ) :
    complexMGF id (bgMeasure μ σ δ) z =
      (Complex.exp (μ * z) * Complex.Gamma (1 - σ * z) *
        (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
          2 * σ * δ * (1 - μ * δ) * Complex.digamma (1 - σ * z) +
          σ ^ 2 * δ ^ 2 / Complex.Gamma (1 - σ * z) *
            iteratedDeriv 2 Complex.Gamma (1 - σ * z))) /
        (partitionZ μ σ δ : ℂ) := by
  have hsub : Set.Iio (1 / σ) ⊆ integrableExpSet id (bgMeasure μ σ δ) := by
    rw [integrableExpSet_id_bgMeasure hσ]
  have hEq := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Iio (convex_Iio _) hsub
    (analyticOnNhd_bgComplexMGF hσ μ δ) (fun _ ht ↦ bgComplexMGF_ofReal hσ μ δ ht)
  exact hEq hz

/-- Closed-form characteristic function of `bgMeasure μ σ δ` for all `0 < σ` and `t : ℝ`. -/
theorem charFun_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ t : ℝ) :
    charFun (bgMeasure μ σ δ) t =
      (Complex.exp (Complex.I * μ * t) * Complex.Gamma (1 - Complex.I * σ * t) *
        (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
          2 * σ * δ * (1 - μ * δ) * Complex.digamma (1 - Complex.I * σ * t) +
          σ ^ 2 * δ ^ 2 / Complex.Gamma (1 - Complex.I * σ * t) *
            iteratedDeriv 2 Complex.Gamma (1 - Complex.I * σ * t))) /
        (partitionZ μ σ δ : ℂ) := by
  have hre : (Complex.I * (t : ℂ)).re < 1 / σ := by
    simpa using one_div_pos.mpr hσ
  rw [← complexMGF_id_bgMeasure_I_mul, complexMGF_id_bgMeasure hσ μ δ hre]
  congr 2 <;> ring_nf

/-- At `δ = 0`, the characteristic function of `bgMeasure` reduces to `charFun` of `gumbelMeasure`.
-/
theorem charFun_bgMeasure_delta_zero (μ σ t : ℝ) :
    charFun (bgMeasure μ σ 0) t = charFun (TauCeti.Probability.gumbelMeasure μ σ) t := by
  rw [bgMeasure_delta_zero]

/-! ### Exact raw moments, incomplete log-exp values, variance, and standardized moments -/

/-- Raw `k`-th moment of `gumbelMeasure μ σ` (`0 < σ`) in terms of `I(i; 0, +∞)`. -/
theorem integral_pow_gumbelMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ) :
    ∫ y : ℝ, y ^ k ∂TauCeti.Probability.gumbelMeasure μ σ =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * incompleteLogExpMoment i 0 ⊤ := by
  have hm := integral_pow_mul_exp_gumbelMeasure hσ μ k (one_div_pos.mpr hσ)
  simp only [zero_mul, Real.exp_zero, one_mul, mul_one, mul_zero, sub_zero] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma i]
  ring

/-- Every integer power `x ^ k` is integrable under `bgMeasure μ σ δ` when `0 < σ`. -/
theorem integrable_pow_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (bgMeasure μ σ δ) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    integrable_pow_mul_exp_bgMeasure hσ μ δ k (one_div_pos.mpr hσ)

/-- General raw moment formula for `bgMeasure μ σ δ` (`0 < σ`) in terms of the complete
logarithmic-exponential moments `I(i; 0, +∞)`. -/
theorem integral_pow_bgMeasure_eq {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ =
      (δ ^ 2 * σ ^ (k + 2) * incompleteLogExpMoment (k + 2) 0 ⊤ -
        δ * σ ^ (k + 1) * (2 - δ * μ * (k + 2 : ℝ)) * incompleteLogExpMoment (k + 1) 0 ⊤) /
        partitionZ μ σ δ +
      (∑ i ∈ Finset.range (k + 1),
        σ ^ i * μ ^ (k - i) *
          (2 * (k.choose i : ℝ) - 2 * δ * μ * ((k + 1).choose i : ℝ) +
            δ ^ 2 * μ ^ 2 * ((k + 2).choose i : ℝ)) *
          incompleteLogExpMoment i 0 ⊤) /
        partitionZ μ σ δ := by
  have hm := integral_pow_mul_exp_bgMeasure hσ μ δ k (one_div_pos.mpr hσ)
  simp only [zero_mul, Real.exp_zero, one_mul, mul_one, mul_zero, sub_zero] at hm
  rw [hm]
  congr 1
  · congr 1
    rw [incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma (k + 2),
      incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma (k + 1),
      pow_succ (-1 : ℝ) (k + 1)]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma i]
    ring

/-- General Leibniz recurrence for the iterated derivatives of `Real.Gamma` on `(0, ∞)` in terms of
`Real.polygamma`. -/
theorem iteratedDeriv_succ_Gamma_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) Real.Gamma x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv (n - j) Real.Gamma x * Real.polygamma j x := by
  have hderiv : deriv Real.Gamma =ᶠ[𝓝 x] fun y ↦ Real.digamma y * Real.Gamma y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [Real.digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hy).ne']
  have hcd_dig : ContDiffAt ℝ n Real.digamma x := by
    have hc := (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (isOpen_Ioi.mem_nhds hx)
    rw [show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero] at hc
    exact hc.of_le (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hcd_Γ : ContDiffAt ℝ n Real.Gamma x :=
    (contDiffAt_Gamma_of_pos hx).of_le (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq n, iteratedDeriv_fun_mul hcd_dig hcd_Γ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.polygamma_def]
  ring

/-- Recurrence for the complete logarithmic-exponential moments $I(n + 1; 0, +\infty)$ via
polygamma values at `1`. -/
theorem incompleteLogExpMoment_succ_zero_top (n : ℕ) :
    incompleteLogExpMoment (n + 1) 0 ⊤ =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((-1 : ℝ) ^ (j + 1) * Real.polygamma j 1) *
          incompleteLogExpMoment (n - j) 0 ⊤ := by
  rw [incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma (n + 1),
    iteratedDeriv_succ_Gamma_of_pos n zero_lt_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsign : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (n - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [incompleteLogExpMoment_zero_top_eq_iteratedDeriv_Gamma (n - j), hsign]
  ring

/-- Exact evaluation of `Real.polygamma 0 1 = -γ`. -/
theorem polygamma_zero_one : Real.polygamma 0 1 = -Real.eulerMascheroniConstant := by
  rw [Real.polygamma_zero, Real.digamma_one]

/-- Exact zeta-value evaluation of `Real.polygamma m 1` for every `m ≥ 1`. -/
theorem polygamma_of_pos_one {m : ℕ} (hm : 1 ≤ m) :
    Real.polygamma m 1 =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * (riemannZeta ((m : ℂ) + 1)).re := by
  have hs := (Real.hasSum_polygamma_of_pos hm zero_lt_one).tsum_eq.symm
  have hm_lt : (1 : ℝ) < ((m : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hm_lt
  have hterm (k : ℕ) : (1 : ℂ) / ((k : ℂ) + 1) ^ ((m : ℂ) + 1) =
      (((1 : ℝ) / (1 + (k : ℝ)) ^ (m + 1) : ℝ) : ℂ) := by
    have hm1 : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hm1, Complex.cpow_natCast]
    push_cast
    ring
  simp_rw [hterm] at hz
  have hre : (riemannZeta ((m : ℂ) + 1)).re = ∑' k : ℕ, (1 : ℝ) / (1 + (k : ℝ)) ^ (m + 1) := by
    rw [hz, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hre, ← tsum_mul_left]
  rw [hs]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Exact evaluation `Real.polygamma 2 1 = -2 * (riemannZeta 3).re`. -/
theorem polygamma_two_one : Real.polygamma 2 1 = -2 * (riemannZeta 3).re := by
  have h := polygamma_of_pos_one (m := 2) (by decide)
  norm_num [Nat.factorial] at h
  linarith

/-- Exact evaluation `Real.polygamma 3 1 = π ^ 4 / 15`. -/
theorem polygamma_three_one : Real.polygamma 3 1 = Real.pi ^ 4 / 15 := by
  have h := polygamma_of_pos_one (m := 3) (by decide)
  norm_num [Nat.factorial] at h
  rw [h, riemannZeta_four]
  have hre : ((Real.pi : ℂ) ^ 4 / 90).re = Real.pi ^ 4 / 90 := by
    rw [show ((Real.pi : ℂ) ^ 4 / 90) = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hre]
  ring

/-- Exact evaluation `Real.polygamma 4 1 = -24 * (riemannZeta 5).re`. -/
theorem polygamma_four_one : Real.polygamma 4 1 = -24 * (riemannZeta 5).re := by
  have h := polygamma_of_pos_one (m := 4) (by decide)
  norm_num [Nat.factorial] at h
  linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1)]
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)
  have hch1 : Nat.choose 6 0 = 1 := by decide
  have hch2 : Nat.choose 6 1 = 6 := by decide
  have hch3 : Nat.choose 6 2 = 15 := by decide
  have hch4 : Nat.choose 6 3 = 20 := by decide
  have hch5 : Nat.choose 6 4 = 15 := by decide
  have hch6 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hch1, hch2, hch3, hch4,
    hch5, hch6, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    hb5]
  norm_num

/-- Exact evaluation `Real.polygamma 5 1 = 8 * π ^ 6 / 63`. -/
theorem polygamma_five_one : Real.polygamma 5 1 = 8 * Real.pi ^ 6 / 63 := by
  have h := polygamma_of_pos_one (m := 5) (by decide)
  have hz6 := riemannZeta_two_mul_nat (k := 3) (by decide)
  rw [show 2 * (3 : ℕ) = 6 by decide, bernoulli_six_eq] at hz6
  norm_num [Nat.factorial] at h hz6
  rw [h, hz6]
  have hre : ((32 * (Real.pi : ℂ) ^ 6 * ((1 : ℂ) / 42)) / 720).re =
      Real.pi ^ 6 / 945 := by
    have heq : (32 * (Real.pi : ℂ) ^ 6 * ((1 : ℂ) / 42)) / 720 =
        ((Real.pi ^ 6 / 945 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.ofReal_re]
  rw [hre]
  ring

/-- Exact evaluation `I(1; 0, +∞) = γ`. -/
theorem incompleteLogExpMoment_one_top_eq :
    incompleteLogExpMoment 1 0 ⊤ = Real.eulerMascheroniConstant := by
  have h := incompleteLogExpMoment_succ_zero_top 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    tsub_zero, pow_one, polygamma_zero_one, incompleteLogExpMoment_zero_top le_rfl,
    neg_zero, Real.exp_zero] at h
  linarith

/-- Exact evaluation `I(2; 0, +∞) = γ² + π² / 6`. -/
theorem incompleteLogExpMoment_two_top_eq :
    incompleteLogExpMoment 2 0 ⊤ = Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  have h := incompleteLogExpMoment_succ_zero_top 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, tsub_zero, tsub_self, pow_one,
    pow_add, polygamma_zero_one, Real.polygamma_one_one, incompleteLogExpMoment_one_top_eq,
    incompleteLogExpMoment_zero_top le_rfl, neg_zero, Real.exp_zero] at h
  linarith

/-- Exact evaluation `I(3; 0, +∞) = 2ζ(3) + γ³ + γπ² / 2`. -/
theorem incompleteLogExpMoment_three_top_eq :
    incompleteLogExpMoment 3 0 ⊤ =
      2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
        Real.eulerMascheroniConstant * Real.pi ^ 2 / 2 := by
  have h := incompleteLogExpMoment_succ_zero_top 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [Real.digamma_one, polygamma_two_one, incompleteLogExpMoment_one_top_eq,
    incompleteLogExpMoment_two_top_eq] at h
  linarith

/-- Exact evaluation `I(4; 0, +∞) = 8γζ(3) + γ⁴ + γ²π² + 3π⁴ / 20`. -/
theorem incompleteLogExpMoment_four_top_eq :
    incompleteLogExpMoment 4 0 ⊤ =
      8 * Real.eulerMascheroniConstant * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 4 +
        Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 + 3 * Real.pi ^ 4 / 20 := by
  have h := incompleteLogExpMoment_succ_zero_top 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [Real.digamma_one, polygamma_two_one, polygamma_three_one, incompleteLogExpMoment_one_top_eq,
    incompleteLogExpMoment_two_top_eq, incompleteLogExpMoment_three_top_eq] at h
  linarith

/-- Exact evaluation
`I(5; 0, +∞) = 20γ²ζ(3) + 10π²ζ(3)/3 + 24ζ(5) + γ⁵ + 5γ³π²/3 + 3γπ⁴/4`. -/
theorem incompleteLogExpMoment_five_top_eq :
    incompleteLogExpMoment 5 0 ⊤ =
      20 * Real.eulerMascheroniConstant ^ 2 * (riemannZeta 3).re +
        10 * Real.pi ^ 2 * (riemannZeta 3).re / 3 + 24 * (riemannZeta 5).re +
        Real.eulerMascheroniConstant ^ 5 + 5 * Real.eulerMascheroniConstant ^ 3 * Real.pi ^ 2 / 3 +
        3 * Real.eulerMascheroniConstant * Real.pi ^ 4 / 4 := by
  have h := incompleteLogExpMoment_succ_zero_top 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [Real.digamma_one, polygamma_two_one, polygamma_three_one, polygamma_four_one,
    incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    incompleteLogExpMoment_three_top_eq, incompleteLogExpMoment_four_top_eq] at h
  linarith

/-- Exact evaluation
`I(6; 0, +∞) = 20γ(2γ² + π²)ζ(3) + 40ζ(3)² + 144γζ(5) + γ⁶ + 5γ⁴π²/2 + 9γ²π⁴/4 + 61π⁶/168`. -/
theorem incompleteLogExpMoment_six_top_eq :
    incompleteLogExpMoment 6 0 ⊤ =
      20 * Real.eulerMascheroniConstant * (2 * Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2) *
          (riemannZeta 3).re +
        40 * (riemannZeta 3).re ^ 2 + 144 * Real.eulerMascheroniConstant * (riemannZeta 5).re +
        Real.eulerMascheroniConstant ^ 6 + 5 * Real.eulerMascheroniConstant ^ 4 * Real.pi ^ 2 / 2 +
        9 * Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 4 / 4 + 61 * Real.pi ^ 6 / 168 := by
  have h := incompleteLogExpMoment_succ_zero_top 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [Real.digamma_one, polygamma_two_one, polygamma_three_one, polygamma_four_one,
    polygamma_five_one, incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    incompleteLogExpMoment_three_top_eq, incompleteLogExpMoment_four_top_eq,
    incompleteLogExpMoment_five_top_eq] at h
  linarith

/-- Closed-form mean $\mathbb{E}(X)$ of `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x : ℝ, x ∂bgMeasure μ σ δ =
      (δ ^ 2 * σ ^ 3 *
          (2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
            Real.eulerMascheroniConstant * Real.pi ^ 2 / 2) -
        δ * σ ^ 2 * (2 - 3 * δ * μ) * (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6) +
        μ * (2 - δ * μ * (2 - δ * μ)) +
        σ * (2 - δ * μ * (4 - 3 * δ * μ)) * Real.eulerMascheroniConstant) /
        partitionZ μ σ δ := by
  have hm := integral_pow_bgMeasure_eq hσ μ δ 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hm
  norm_num [Nat.choose] at hm
  rw [incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    incompleteLogExpMoment_three_top_eq] at hm
  rw [hm, ← add_div]
  congr 1
  ring

/-- Closed-form second moment $\mathbb{E}(X^2)$ of `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_sq_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x : ℝ, x ^ 2 ∂bgMeasure μ σ δ =
      (δ ^ 2 * σ ^ 4 *
          (8 * Real.eulerMascheroniConstant * (riemannZeta 3).re +
            Real.eulerMascheroniConstant ^ 4 +
            Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 + 3 * Real.pi ^ 4 / 20) -
        2 * δ * σ ^ 3 * (1 - 2 * δ * μ) *
          (2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
            Real.eulerMascheroniConstant * Real.pi ^ 2 / 2) +
        μ ^ 2 * (2 - δ * μ * (2 - δ * μ))) / partitionZ μ σ δ +
      (2 * σ * μ * (2 - δ * μ * (3 - 2 * δ * μ)) * Real.eulerMascheroniConstant +
        2 * σ ^ 2 * (1 - 3 * δ * μ * (1 - δ * μ)) *
          (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6)) / partitionZ μ σ δ := by
  have hm := integral_pow_bgMeasure_eq hσ μ δ 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm
  norm_num [Nat.choose] at hm
  rw [incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    incompleteLogExpMoment_three_top_eq, incompleteLogExpMoment_four_top_eq] at hm
  rw [hm, ← add_div, ← add_div]
  congr 1
  ring

/-- Closed-form third moment $\mathbb{E}(X^3)$ of `bgMeasure μ σ δ` for `0 < σ`. -/
theorem integral_cube_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ x : ℝ, x ^ 3 ∂bgMeasure μ σ δ =
      (δ ^ 2 * σ ^ 5 *
        (20 * Real.eulerMascheroniConstant ^ 2 * (riemannZeta 3).re +
          10 * Real.pi ^ 2 * (riemannZeta 3).re / 3 + 24 * (riemannZeta 5).re +
          Real.eulerMascheroniConstant ^ 5 +
          5 * Real.eulerMascheroniConstant ^ 3 * Real.pi ^ 2 / 3 +
          3 * Real.eulerMascheroniConstant * Real.pi ^ 4 / 4)) / partitionZ μ σ δ +
      (μ ^ 3 * (2 - δ * μ * (2 - δ * μ)) +
        σ * μ ^ 2 * (6 - δ * μ * (8 - 5 * δ * μ)) * Real.eulerMascheroniConstant +
        2 * σ ^ 2 * μ * (3 - δ * μ * (6 - 5 * δ * μ)) *
          (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6)) / partitionZ μ σ δ +
      (2 * σ ^ 3 * (1 - δ * μ * (4 - 5 * δ * μ)) *
          (2 * (riemannZeta 3).re + Real.eulerMascheroniConstant ^ 3 +
            Real.eulerMascheroniConstant * Real.pi ^ 2 / 2) -
        δ * σ ^ 4 * (2 - 5 * δ * μ) *
          (8 * Real.eulerMascheroniConstant * (riemannZeta 3).re +
            Real.eulerMascheroniConstant ^ 4 +
            Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 +
            3 * Real.pi ^ 4 / 20)) / partitionZ μ σ δ := by
  have hm := integral_pow_bgMeasure_eq hσ μ δ 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hm
  norm_num [Nat.choose] at hm
  rw [incompleteLogExpMoment_one_top_eq, incompleteLogExpMoment_two_top_eq,
    incompleteLogExpMoment_three_top_eq, incompleteLogExpMoment_four_top_eq,
    incompleteLogExpMoment_five_top_eq] at hm
  rw [hm, ← add_div, ← add_div, ← add_div]
  congr 1
  ring

/-- The identity random variable belongs to `Lᵖ(bgMeasure μ σ δ)` for every finite `p : ℝ≥0`
whenever `0 < σ`. -/
theorem memLp_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (p : ℝ≥0) :
    MemLp (id : ℝ → ℝ) p (bgMeasure μ σ δ) := by
  refine memLp_of_mem_interior_integrableExpSet (p := p) ?_
  rw [integrableExpSet_id_bgMeasure hσ, interior_Iio]
  exact Set.mem_Iio.mpr (one_div_pos.mpr hσ)

/-- The variance of `bgMeasure μ σ δ` equals $\mathbb{E}(X^2) - [\mathbb{E}(X)]^2$. -/
theorem variance_id_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    variance id (bgMeasure μ σ δ) =
      (∫ x : ℝ, x ^ 2 ∂bgMeasure μ σ δ) - (∫ x : ℝ, x ∂bgMeasure μ σ δ) ^ 2 := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  simpa only [Pi.pow_apply, id_eq] using variance_eq_sub (memLp_id_bgMeasure hσ μ δ 2)

/-- For every `0 < σ` and all `μ, δ : ℝ`, the BG distribution has strictly positive variance. -/
theorem variance_id_bgMeasure_pos {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    0 < variance id (bgMeasure μ σ δ) := by
  refine lt_of_le_of_ne (variance_nonneg id (bgMeasure μ σ δ)) (fun h0 ↦ ?_)
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_id_bgMeasure hσ μ δ 2) h0.symm
  let c : ℝ := ∫ x : ℝ, x ∂bgMeasure μ σ δ
  have hcompl : bgMeasure μ σ δ {c}ᶜ = 0 := ae_iff.mp hae
  have hsing : bgMeasure μ σ δ {c} = 0 := measure_singleton c
  have huniv : bgMeasure μ σ δ Set.univ = 0 := by
    rw [← Set.union_compl_self {c}]
    exact measure_union_null hsing hcompl
  simp at huniv

/-- Every standardized power `((x - E[X]) / √(Var X)) ^ n` is integrable under `bgMeasure μ σ δ`
for `0 < σ`. -/
theorem integrable_standardized_pow_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (n : ℕ) :
    Integrable
      (fun x : ℝ ↦
        ((x - ∫ y : ℝ, y ∂bgMeasure μ σ δ) / Real.sqrt (variance id (bgMeasure μ σ δ))) ^ n)
      (bgMeasure μ σ δ) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  let mX : ℝ := ∫ y : ℝ, y ∂bgMeasure μ σ δ
  let sX : ℝ := Real.sqrt (variance id (bgMeasure μ σ δ))
  have hexp : (fun x : ℝ ↦ ((x - mX) / sX) ^ n) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-mX) ^ (n - k) / sX ^ n) * x ^ k := by
    ext x
    rw [div_pow, sub_eq_add_neg, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_bgMeasure hσ μ δ k).const_mul _

/-- General binomial expansion for the standardized moments of `bgMeasure μ σ δ` (valid without
assuming a nonzero mean). -/
theorem standardized_moment_bgMeasure_eq {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (n : ℕ) :
    ∫ x : ℝ,
        ((x - ∫ y : ℝ, y ∂bgMeasure μ σ δ) / Real.sqrt (variance id (bgMeasure μ σ δ))) ^ n
        ∂bgMeasure μ σ δ =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (n - k) *
          ∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ) /
        (variance id (bgMeasure μ σ δ)) ^ ((n : ℝ) / 2) := by
  let mX : ℝ := ∫ y : ℝ, y ∂bgMeasure μ σ δ
  let vX : ℝ := variance id (bgMeasure μ σ δ)
  have hvX : 0 < vX := variance_id_bgMeasure_pos hσ μ δ
  have hsqrt : (Real.sqrt vX) ^ n = vX ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hvX.le]
    congr 1
    ring
  have hexp : (fun x : ℝ ↦ ((x - mX) / Real.sqrt vX) ^ n) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * mX ^ (n - k) / vX ^ ((n : ℝ) / 2)) * x ^ k := by
    ext x
    rw [div_pow, hsqrt, sub_eq_add_neg, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-mX) ^ (n - k) = (-1 : ℝ) ^ (n - k) * mX ^ (n - k) by
      rw [← mul_pow]; congr 1; ring]
    ring
  rw [hexp, integral_finsetSum _ fun k _ ↦ (integrable_pow_bgMeasure hσ μ δ k).const_mul _,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  dsimp only [mX, vX]
  ring

/-- Factored binomial expansion for the standardized moments of `bgMeasure μ σ δ` under the
nonzero-mean guard `∫ x, x ∂bgMeasure μ σ δ ≠ 0`. -/
theorem standardized_moment_bgMeasure_expBin {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) (n : ℕ)
    (hm : (∫ x : ℝ, x ∂bgMeasure μ σ δ) ≠ 0) :
    ∫ x : ℝ,
        ((x - ∫ y : ℝ, y ∂bgMeasure μ σ δ) / Real.sqrt (variance id (bgMeasure μ σ δ))) ^ n
        ∂bgMeasure μ σ δ =
      ((-1 : ℝ) ^ n * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ n /
          (variance id (bgMeasure μ σ δ)) ^ ((n : ℝ) / 2)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (-(k : ℤ)) *
            (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (-(k : ℤ)) *
            ∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ := by
  rw [standardized_moment_bgMeasure_eq hσ μ δ n, Finset.mul_sum, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (-(k : ℤ)) = (-1 : ℝ) ^ (n - k) := by
    rw [← zpow_natCast (-1 : ℝ) n, ← zpow_natCast (-1 : ℝ) (n - k),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 1
    omega
  have h2 : (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ n * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (-(k : ℤ)) =
      (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (n - k) := by
    rw [← zpow_natCast _ n, ← zpow_natCast _ (n - k), ← zpow_add₀ hm]
    congr 1
    omega
  calc
    (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (n - k) *
          (∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ) *
        ((variance id (bgMeasure μ σ δ)) ^ ((n : ℝ) / 2))⁻¹
      = (n.choose k : ℝ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (-(k : ℤ))) *
          ((∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ n * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (-(k : ℤ))) *
          (∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ) *
        ((variance id (bgMeasure μ σ δ)) ^ ((n : ℝ) / 2))⁻¹ := by rw [h1, h2]
    _ = ((-1 : ℝ) ^ n * (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ n /
          (variance id (bgMeasure μ σ δ)) ^ ((n : ℝ) / 2)) *
        ((n.choose k : ℝ) * (-1 : ℝ) ^ (-(k : ℤ)) *
          (∫ y : ℝ, y ∂bgMeasure μ σ δ) ^ (-(k : ℤ)) *
          ∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ) := by ring

/-! ### Random-variable bridges via `HasLaw` -/

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Moment-generating function of a random variable with bimodal Gumbel law on `t < 1 / σ`. -/
theorem mgf_hasLaw_bgMeasure {μ σ δ : ℝ} (hσ : 0 < σ) (hX : HasLaw X (bgMeasure μ σ δ) P)
    {t : ℝ} (ht : t < 1 / σ) :
    mgf X P t =
      (Real.exp (μ * t) * Real.Gamma (1 - σ * t) *
        (2 - 2 * μ * δ + μ ^ 2 * δ ^ 2 +
          2 * σ * δ * (1 - μ * δ) * Real.digamma (1 - σ * t) +
          σ ^ 2 * δ ^ 2 / Real.Gamma (1 - σ * t) *
            iteratedDeriv 2 Real.Gamma (1 - σ * t))) /
        partitionZ μ σ δ := by
  have hm : mgf X P t = mgf id (bgMeasure μ σ δ) t := by
    rw [← hX.map_eq, mgf_id_map hX.aemeasurable]
  rw [hm, mgf_id_bgMeasure hσ μ δ ht]

/-- `k`-th raw moment of a random variable with bimodal Gumbel law. -/
theorem integral_pow_hasLaw_bgMeasure {μ σ δ : ℝ}
    (hX : HasLaw X (bgMeasure μ σ δ) P) (k : ℕ) :
    ∫ ω, X ω ^ k ∂P = ∫ x : ℝ, x ^ k ∂bgMeasure μ σ δ := by
  rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]

/-- Variance of a random variable with bimodal Gumbel law (`0 < σ`) is strictly positive and
equals the variance of `bgMeasure μ σ δ`. -/
theorem variance_hasLaw_bgMeasure {μ σ δ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (bgMeasure μ σ δ) P) :
    variance X P = variance id (bgMeasure μ σ δ) ∧ 0 < variance X P := by
  have hv : variance X P = variance id (bgMeasure μ σ δ) := by
    rw [← hX.map_eq, variance_id_map hX.aemeasurable]
  exact ⟨hv, hv ▸ variance_id_bgMeasure_pos hσ μ δ⟩

end HasLaw

end Papers.arxiv_2106_10398
end
