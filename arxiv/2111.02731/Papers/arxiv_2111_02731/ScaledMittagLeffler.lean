module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Dolera and Stefano Favaro, "A compound Poisson perspective of Ewens-Pitman sampling
model", arXiv:2111.02731, https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Positive $\alpha$-Stable Law, Scaled Mittag-Leffler Distribution, and Scale-Mixture Latent Law

This module constructs the canonical positive $\alpha$-stable density $f_\alpha$, the scaled
Mittag-Leffler distribution $S_{\alpha,\theta}$, and the randomized scale-mixture law
$\bar{X}_{\alpha,\theta,n} \stackrel{d}{=} G_{\theta+n,1}^\alpha S_{\alpha,\theta}$ needed for
the compound Poisson representation of the Ewens-Pitman sampling model and Pitman's
$\alpha$-diversity limit.

## Main declarations

- `ProbabilityTheory.posStableDensity`, `ProbabilityTheory.posStableMeasure`:
  positive $\alpha$-stable density $f_\alpha$ and law with Laplace transform
  $\mathbb{E}[e^{-u X_\alpha}] = e^{-u^\alpha}$, negative and fractional moments
  $\mathbb{E}[X_\alpha^{-\theta}] = \Gamma(\theta / \alpha + 1) / \Gamma(\theta + 1)$
  for $\theta > -\alpha$, and iterated Laplace-transform derivatives.
- `ProbabilityTheory.scaledMittagLefflerPDFReal`, `ProbabilityTheory.scaledMittagLefflerMeasure`:
  scaled Mittag-Leffler distribution $S_{\alpha,\theta}$ with density, normalization, positivity,
  exact moments, and Carleman moment determinacy (`isMomentDeterminate_scaledMittagLefflerMeasure`).
- `ProbabilityTheory.barXMeasure`, `ProbabilityTheory.barXPDFReal`:
  randomized scale-mixture law $\bar{X}_{\alpha,\theta,n} \stackrel{d}{=}
  G_{\theta+n,1}^\alpha S_{\alpha,\theta}$ and its closed-form density.

## Source correspondence

- `main.tex`, Section 2 (lines 352--359, Eqs. (354), (358)):
  `posStableDensity`, `posStableMeasure`, `scaledMittagLefflerPDFReal`,
  `scaledMittagLefflerMeasure`, `barXMeasure`, `barXPDFReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_02731

/-! ### Section 1: Positive $\alpha$-Stable Density, Moments, and Laplace Derivatives -/

section PositiveAlphaStable

/-- Density $f_\alpha$ of a positive $\alpha$-stable random variable $X_\alpha$ normalized by
$\mathbb{E}[e^{-u X_\alpha}] = e^{-u^\alpha}$ for $u \ge 0$ and $\alpha \in (0, 1)$, realized via
`ProbabilityTheory.stableSubDensity (2 * α) 1`. -/
@[expose, nolint defsWithUnderscore] def posStableDensity (α y : ℝ) : ℝ :=
  stableSubDensity (2 * α) 1 y

/-- Borel probability law of a positive $\alpha$-stable random variable $X_\alpha$ for
$\alpha \in (0, 1)$. -/
@[expose, nolint defsWithUnderscore] def posStableMeasure (α : ℝ) : Measure ℝ :=
  stableSubMeasure (2 * α) 1

/-- Definitional unfolding of `posStableDensity`. -/
lemma posStableDensity_def (α y : ℝ) :
    posStableDensity α y = stableSubDensity (2 * α) 1 y := rfl

/-- Definitional unfolding of `posStableMeasure`. -/
lemma posStableMeasure_def (α : ℝ) :
    posStableMeasure α = stableSubMeasure (2 * α) 1 := rfl

/-- The positive $\alpha$-stable density is nonnegative everywhere. -/
lemma posStableDensity_nonneg (α y : ℝ) : 0 ≤ posStableDensity α y :=
  stableSubDensity_nonneg (2 * α) 1 y

/-- Positivity characterization of `posStableDensity α y` for $\alpha \in (0, 1)$. -/
lemma posStableDensity_pos_iff {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < posStableDensity α y ↔ 0 < y :=
  stableSubDensity_pos_iff (by linarith) (by linarith) one_pos

/-- Vanishing of `posStableDensity α y` for $y \le 0$ when $\alpha \in (0, 1)$. -/
@[simp]
lemma posStableDensity_of_nonpos {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hy : y ≤ 0) :
    posStableDensity α y = 0 :=
  stableSubDensity_of_nonpos_right (by linarith) (by linarith) 1 hy

/-- Continuity of `posStableDensity α` on $\mathbb{R}$. -/
theorem continuous_posStableDensity (α : ℝ) : Continuous (posStableDensity α) :=
  continuous_stableSubDensity (2 * α) 1

/-- Measurability of `posStableDensity α` on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_posStableDensity (α : ℝ) : Measurable (posStableDensity α) :=
  measurable_stableSubDensity (2 * α) 1

/-- Global Lebesgue integrability of `posStableDensity α`. -/
theorem integrable_posStableDensity (α : ℝ) : Integrable (posStableDensity α) :=
  integrable_stableSubDensity (2 * α) 1

/-- Unit total integral of `posStableDensity α` over $(0, \infty)$ for $\alpha \in (0, 1)$. -/
theorem setIntegral_posStableDensity_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ y in Set.Ioi (0 : ℝ), posStableDensity α y = 1 :=
  setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) one_pos

/-- For $\alpha \in (0, 1)$, `posStableMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_posStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (posStableMeasure α) :=
  isProbabilityMeasure_stableSubMeasure (by linarith) (by linarith) 1

/-- Exact Laplace transform of `posStableDensity α`:
$\int_0^\infty e^{-u y} f_\alpha(y)\,dy = e^{-u^\alpha}$ for $\alpha \in (0, 1)$ and $u \ge 0$. -/
theorem laplace_posStableDensity {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 ≤ u) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(u * y)) * posStableDensity α y = Real.exp (-(u ^ α)) := by
  simpa [posStableDensity, show 2 * α / 2 = α by ring] using
    laplace_stableSubDensity (α := 2 * α) (t := 1) (u := u) (by linarith) (by linarith) one_pos hu

private lemma integrableOn_exp_neg_mul_posStableDensity {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 ≤ u) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(u * y)) * posStableDensity α y) (Set.Ioi 0) volume := by
  refine (integrable_posStableDensity α).integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hnn : 0 ≤ Real.exp (-(u * y)) * posStableDensity α y :=
    mul_nonneg (Real.exp_pos _).le (posStableDensity_nonneg α y)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_left (posStableDensity_nonneg α y)
    (Real.exp_le_one_iff.mpr (by nlinarith [hu, (mem_Ioi.mp hy).le]))

private lemma integrableOn_rpow_neg_mul_posStableDensity_of_pos {α θ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : 0 < θ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-θ) * posStableDensity α y) (Set.Ioi 0) volume := by
  simpa [posStableDensity] using
    integrableOn_rpow_neg_mul_stableSubDensity (α := 2 * α) (t := 1) (r := θ)
      (by linarith) (by linarith) one_pos hθ

private lemma integral_rpow_neg_mul_posStableDensity_of_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y =
      Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1) := by
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ y ^ (-θ) * posStableDensity α y) (Set.Ioi 0) volume :=
    integrableOn_rpow_neg_mul_posStableDensity_of_pos hα0 hα1 hθ
  have hprod : Integrable
      (Function.uncurry fun y u : ℝ ↦ u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun y u : ℝ ↦ u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        p.2 ^ (θ - 1) * Real.exp (-(p.2 * p.1)) * posStableDensity α p.1).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h_u : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) * Real.exp (-(y * u))) (Set.Ioi 0) volume :=
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hθ hy
      exact IntegrableOn.congr_fun (h_u.mul_const (posStableDensity α y))
        (fun u _ ↦ by dsimp only [Function.uncurry]; rw [mul_comm u y]) measurableSet_Ioi
    · refine (hint_lhs.const_mul (Real.Gamma θ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have heq_in : ∫ u in Set.Ioi (0 : ℝ), ‖u ^ (θ - 1) * Real.exp (-(u * y)) *
          posStableDensity α y‖ =
          posStableDensity α y * ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) * Real.exp (-(y * u)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
          (Real.exp_pos _).le) (posStableDensity_nonneg α y)), mul_comm u y]
        ring
      change Real.Gamma θ * (y ^ (-θ) * posStableDensity α y) =
        ∫ u in Set.Ioi (0 : ℝ), ‖u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y‖
      rw [heq_in, Real.integral_rpow_mul_exp_neg_mul_Ioi hθ hy, one_div, Real.inv_rpow hy.le,
        ← Real.rpow_neg hy.le]
      ring
  have hswap := integral_integral_swap hprod
  have hlhs_eq : ∫ y in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
      u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y =
      Real.Gamma θ * ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    calc ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y
      _ = (∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) * Real.exp (-(y * u))) * posStableDensity α y := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm u y]
      _ = (y ^ (-θ) * Real.Gamma θ) * posStableDensity α y := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hθ hy, one_div, Real.inv_rpow hy.le,
            ← Real.rpow_neg hy.le]
      _ = Real.Gamma θ * (y ^ (-θ) * posStableDensity α y) := by ring
  have hrhs_eq : ∫ u in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
      u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y =
      (1 / α) * Real.Gamma (θ / α) := by
    calc ∫ u in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
          u ^ (θ - 1) * Real.exp (-(u * y)) * posStableDensity α y
      _ = ∫ u in Set.Ioi (0 : ℝ),
            u ^ (θ - 1) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(u * y)) * posStableDensity α y := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      _ = ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) * Real.exp (-(u ^ α)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          rw [laplace_posStableDensity hα0 hα1 hu.le]
      _ = (1 / α) * Real.Gamma ((θ - 1 + 1) / α) :=
          integral_rpow_mul_exp_neg_rpow hα0 (by linarith)
      _ = (1 / α) * Real.Gamma (θ / α) := by congr 2; ring
  have hΓθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have hmain : Real.Gamma θ * ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y =
      (1 / α) * Real.Gamma (θ / α) := by
    rw [← hlhs_eq, hswap, hrhs_eq]
  rw [Real.Gamma_add_one hθ.ne', Real.Gamma_add_one (div_pos hθ hα0).ne']
  have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y =
      Real.Gamma (θ / α) / (α * Real.Gamma θ) := by
    apply (eq_div_iff (mul_ne_zero hα0.ne' hΓθ)).mpr
    calc (∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y) * (α * Real.Gamma θ)
      _ = α * (Real.Gamma θ * ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y) := by ring
      _ = α * ((1 / α) * Real.Gamma (θ / α)) := by rw [hmain]
      _ = Real.Gamma (θ / α) := by field_simp [hα0.ne']
  rw [h1]
  field_simp [hα0.ne', hθ.ne', hΓθ]

private lemma integrableOn_rpow_mul_posStableDensity_of_lt {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hpα : p < α) :
    IntegrableOn (fun y : ℝ ↦ y ^ p * posStableDensity α y) (Set.Ioi 0) volume := by
  have hmeas_y : Measurable (fun y : ℝ ↦ y ^ p * posStableDensity α y) :=
    (measurable_id.pow_const p).mul (measurable_posStableDensity α)
  refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas2 : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (q.2 ^ (-(p + 1)) * (1 - Real.exp (-(q.1 * q.2))) * posStableDensity α q.1)) :=
    ((measurable_snd.pow_const (-(p + 1))).mul
      (measurable_const.sub (Real.measurable_exp.comp
        (measurable_fst.mul measurable_snd).neg))).mul
      ((measurable_posStableDensity α).comp measurable_fst) |>.ennreal_ofReal
  have hconst_pos : 0 < p / Real.Gamma (1 - p) :=
    div_pos hp0 (Real.Gamma_pos_of_pos (by linarith))
  have hnorm : ∫⁻ y in Set.Ioi (0 : ℝ), ‖y ^ p * posStableDensity α y‖ₑ =
      ENNReal.ofReal (p / Real.Gamma (1 - p)) *
        ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y) := by
    have hmeas_in : Measurable (fun y : ℝ ↦ ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y)) :=
      hmeas2.lintegral_prod_right' (ν := volume.restrict (Set.Ioi 0))
    rw [← lintegral_const_mul _ hmeas_in]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hnn : 0 ≤ y ^ p * posStableDensity α y :=
      mul_nonneg (Real.rpow_nonneg hy.le _) (posStableDensity_nonneg α y)
    rw [Real.eNorm_eq_ofReal hnn]
    have hcomp := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (p := (1 : ℝ)) (q := p) (s := y) hy hp0 (hpα.trans hα1)
    simp only [Real.rpow_one, div_one] at hcomp
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))))
        (Set.Ioi 0) volume := by
      have h0 := TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := 1) hp0 (hpα.trans hα1)
      simp only [Real.rpow_one] at h0
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_left' hy.ne'
      have h1' : IntegrableOn (fun u : ℝ ↦ (y * u) ^ (-(p + 1)) * (1 - Real.exp (-(y * u))))
          (Set.Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine h1.congr (ae_of_all _ fun u ↦ ?_)
        by_cases hu : 0 < u
        · simp [hu, mul_pos hy hu]
        · have hyu : ¬ 0 < y * u := fun h ↦ hu ((mul_pos_iff_of_pos_left hy).mp h)
          simp [hu, hyu]
      refine IntegrableOn.congr_fun (h1'.const_mul (y ^ (p + 1)))
        (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hpow : y ^ (p + 1) * (y * u) ^ (-(p + 1)) = u ^ (-(p + 1)) := by
        rw [Real.mul_rpow hy.le hu.le, ← mul_assoc, ← Real.rpow_add hy, add_neg_cancel,
          Real.rpow_zero, one_mul]
      calc y ^ (p + 1) * ((y * u) ^ (-(p + 1)) * (1 - Real.exp (-(y * u))))
        _ = (y ^ (p + 1) * (y * u) ^ (-(p + 1))) * (1 - Real.exp (-(y * u))) := by ring
        _ = u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) := by rw [hpow]
    have hmul_int := hint_u.mul_const (posStableDensity α y)
    have hval : y ^ p * posStableDensity α y = (p / Real.Gamma (1 - p)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) *
          posStableDensity α y := by
      rw [integral_mul_const, hcomp]
      have hΓ1p : Real.Gamma (1 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hΓ1p, hp0.ne']
    rw [hval, ENNReal.ofReal_mul hconst_pos.le,
      ofReal_integral_eq_lintegral_ofReal hmul_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hy hu).le))))
            (posStableDensity_nonneg α y))]
  rw [hnorm]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  have heval : (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y)) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(p + 1)) * (1 - Real.exp (-(u ^ α)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hm_y : Measurable (fun y : ℝ ↦
        (1 - Real.exp (-(y * u))) * posStableDensity α y) :=
      (measurable_const.sub (Real.measurable_exp.comp
        (measurable_id.mul measurable_const).neg)).mul (measurable_posStableDensity α)
    have hint_y : IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-(y * u))) * posStableDensity α y)
        (Set.Ioi 0) volume := by
      refine (integrable_posStableDensity α).integrableOn.mono' hm_y.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h01 : 0 ≤ 1 - Real.exp (-(y * u)) ∧ 1 - Real.exp (-(y * u)) ≤ 1 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hy hu).le)),
          by linarith [Real.exp_pos (-(y * u))]⟩
      rw [Real.norm_of_nonneg (mul_nonneg h01.1 (posStableDensity_nonneg α y))]
      exact mul_le_of_le_one_left (posStableDensity_nonneg α y) h01.2
    have hfactor : ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y) =
        ENNReal.ofReal (u ^ (-(p + 1))) * ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.exp (-(y * u))) * posStableDensity α y) := by
      rw [← lintegral_const_mul _ hm_y.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    have hint_sub : ∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-(y * u))) * posStableDensity α y =
        1 - Real.exp (-(u ^ α)) := by
      have h1 := (integrable_posStableDensity α).integrableOn (s := Set.Ioi 0)
      have h2 := integrableOn_exp_neg_mul_posStableDensity hα0 hα1 hu.le
      have hsub : (fun y : ℝ ↦ (1 - Real.exp (-(y * u))) * posStableDensity α y) =
          fun y : ℝ ↦ posStableDensity α y - Real.exp (-(u * y)) * posStableDensity α y := by
        ext y; rw [mul_comm y u]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ congrFun hsub y,
        integral_sub h1 h2, setIntegral_posStableDensity_Ioi hα0 hα1,
        laplace_posStableDensity hα0 hα1 hu.le]
    rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal hint_y
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_pos hy hu).le))) (posStableDensity_nonneg α y)),
      hint_sub, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  rw [heval]
  have houter : IntegrableOn (fun u : ℝ ↦ u ^ (-(p + 1)) * (1 - Real.exp (-(u ^ α))))
      (Set.Ioi 0) volume :=
    TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow hp0 hpα
  have hfin := houter.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine lt_of_le_of_lt (lintegral_mono_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)) hfin
  rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hu.le _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hu.le _)))))]

private lemma integral_rpow_mul_posStableDensity_of_lt {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hpα : p < α) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ p * posStableDensity α y =
      Real.Gamma (-p / α + 1) / Real.Gamma (-p + 1) := by
  have hint_lhs := integrableOn_rpow_mul_posStableDensity_of_lt hα0 hα1 hp0 hpα
  have hprod : Integrable
      (Function.uncurry fun y u : ℝ ↦
        u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun y u : ℝ ↦
          u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      (by fun_prop : Measurable fun p_1 : ℝ × ℝ ↦
        p_1.2 ^ (-(p + 1)) * (1 - Real.exp (-(p_1.1 * p_1.2))) *
          posStableDensity α p_1.1).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have h0 := TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := 1) hp0 (hpα.trans hα1)
      simp only [Real.rpow_one] at h0
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_left' hy.ne'
      have h1' : IntegrableOn (fun u : ℝ ↦ (y * u) ^ (-(p + 1)) * (1 - Real.exp (-(y * u))))
          (Set.Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine h1.congr (ae_of_all _ fun u ↦ ?_)
        by_cases hu : 0 < u
        · simp [hu, mul_pos hy hu]
        · have hyu : ¬ 0 < y * u := fun h ↦ hu ((mul_pos_iff_of_pos_left hy).mp h)
          simp [hu, hyu]
      refine IntegrableOn.congr_fun
        ((h1'.const_mul (y ^ (p + 1))).mul_const (posStableDensity α y))
        (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry]
      have hpow : y ^ (p + 1) * (y * u) ^ (-(p + 1)) = u ^ (-(p + 1)) := by
        rw [Real.mul_rpow hy.le hu.le, ← mul_assoc, ← Real.rpow_add hy, add_neg_cancel,
          Real.rpow_zero, one_mul]
      calc y ^ (p + 1) * ((y * u) ^ (-(p + 1)) * (1 - Real.exp (-(y * u)))) * posStableDensity α y
        _ = (y ^ (p + 1) * (y * u) ^ (-(p + 1))) * (1 - Real.exp (-(y * u))) *
              posStableDensity α y := by ring
        _ = u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y := by rw [hpow]
    · refine (hint_lhs.const_mul (Real.Gamma (1 - p) / p)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      have heq_in : ∫ u in Set.Ioi (0 : ℝ),
          ‖u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y‖ =
          posStableDensity α y *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hy hu).le))))
          (posStableDensity_nonneg α y))]
        ring
      have hcomp := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
        (p := (1 : ℝ)) (q := p) (s := y) hy hp0 (hpα.trans hα1)
      simp only [Real.rpow_one, div_one] at hcomp
      change Real.Gamma (1 - p) / p * (y ^ p * posStableDensity α y) =
        ∫ u in Set.Ioi (0 : ℝ),
          ‖u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y‖
      rw [heq_in, hcomp]
      ring
  have hswap := integral_integral_swap hprod
  have hlhs_eq : ∫ y in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
      u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y =
      (Real.Gamma (1 - p) / p) * ∫ y in Set.Ioi (0 : ℝ), y ^ p * posStableDensity α y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hcomp := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
      (p := (1 : ℝ)) (q := p) (s := y) hy hp0 (hpα.trans hα1)
    simp only [Real.rpow_one, div_one] at hcomp
    rw [integral_mul_const, hcomp]
    ring
  have hrhs_eq : ∫ u in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
      u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y =
      Real.Gamma (1 - p / α) / p := by
    calc ∫ u in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
          u ^ (-(p + 1)) * (1 - Real.exp (-(y * u))) * posStableDensity α y
      _ = ∫ u in Set.Ioi (0 : ℝ), u ^ (-(p + 1)) *
            ∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-(y * u))) * posStableDensity α y := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [mul_comm y u]; ring
      _ = ∫ u in Set.Ioi (0 : ℝ), u ^ (-(p + 1)) * (1 - Real.exp (-(u ^ α))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have h1 := (integrable_posStableDensity α).integrableOn (s := Set.Ioi 0)
          have h2 := integrableOn_exp_neg_mul_posStableDensity hα0 hα1 hu.le
          have hsub : (fun y : ℝ ↦ (1 - Real.exp (-(y * u))) * posStableDensity α y) =
              fun y : ℝ ↦ posStableDensity α y - Real.exp (-(u * y)) * posStableDensity α y := by
            ext y; rw [mul_comm y u]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ congrFun hsub y,
            integral_sub h1 h2, setIntegral_posStableDensity_Ioi hα0 hα1,
            laplace_posStableDensity hα0 hα1 hu.le]
      _ = Real.Gamma (1 - p / α) / p :=
          TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_rpow hp0 hpα
  have hmain : (Real.Gamma (1 - p) / p) * ∫ y in Set.Ioi (0 : ℝ), y ^ p * posStableDensity α y =
      Real.Gamma (1 - p / α) / p := by
    rw [← hlhs_eq, hswap, hrhs_eq]
  have hΓ1p : Real.Gamma (1 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show -p / α + 1 = 1 - p / α by ring, show -p + 1 = 1 - p by ring]
  field_simp [hp0.ne', hΓ1p] at hmain ⊢
  linarith [hmain]

/-- Integrability of $y \mapsto y^{-\theta} f_\alpha(y)$ on $(0, \infty)$ for
$\theta > -\alpha$ when $\alpha \in (0, 1)$. -/
theorem integrableOn_rpow_neg_mul_posStableDensity {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-θ) * posStableDensity α y) (Set.Ioi 0) volume := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · simpa only [neg_neg] using
      integrableOn_rpow_mul_posStableDensity_of_lt hα0 hα1 (p := -θ) (by linarith) (by linarith)
  · simpa using (integrable_posStableDensity α).integrableOn
  · exact integrableOn_rpow_neg_mul_posStableDensity_of_pos hα0 hα1 hgt

/-- Exact negative/fractional moment identity $\mathbb{E}[X_\alpha^{-\theta}] =
\Gamma(\theta / \alpha + 1) / \Gamma(\theta + 1)$ for all $\theta > -\alpha$ and
$\alpha \in (0, 1)$. -/
theorem integral_rpow_neg_mul_posStableDensity {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-θ) * posStableDensity α y =
      Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1) := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · simpa using
      integral_rpow_mul_posStableDensity_of_lt hα0 hα1 (p := -θ) (by linarith) (by linarith)
  · simp [setIntegral_posStableDensity_Ioi hα0 hα1]
  · exact integral_rpow_neg_mul_posStableDensity_of_pos hα0 hα1 hgt

/-- Integrability of $y \mapsto y^n e^{-u y} f_\alpha(y)$ on $(0, \infty)$ for $n \in \mathbb{N}$
and $u > 0$ when $\alpha \in (0, 1)$. -/
theorem integrableOn_pow_mul_exp_neg_mul_posStableDensity {α u : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (hu : 0 < u) (n : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(u * y)) * posStableDensity α y)
      (Set.Ioi 0) volume := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) u hu).eventually
      (eventually_le_nhds zero_lt_one))
  set B : ℝ := max 1 (R ^ n)
  have hB : ∀ y : ℝ, 0 < y → y ^ n * Real.exp (-(u * y)) ≤ B := fun y hy ↦ by
    rcases le_or_gt y R with hyR | hyR
    · exact (mul_le_of_le_one_right (pow_nonneg hy.le n)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hu hy).le))).trans
        ((pow_le_pow_left₀ hy.le hyR n).trans (le_max_right 1 (R ^ n)))
    · refine le_trans ?_ (le_max_left 1 (R ^ n))
      simpa [Real.rpow_natCast, neg_mul] using hR y hyR.le
  refine (integrable_posStableDensity α).integrableOn.const_mul B |>.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have hnn : 0 ≤ y ^ n * Real.exp (-(u * y)) * posStableDensity α y :=
    mul_nonneg (mul_nonneg (pow_nonneg hy.le n) (Real.exp_pos _).le) (posStableDensity_nonneg α y)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (hB y hy) (posStableDensity_nonneg α y)

private lemma hasDerivAt_integral_pow_mul_exp_neg_mul_posStableDensity {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) (n : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(t * y)) * posStableDensity α y)
      (-(∫ y in Set.Ioi (0 : ℝ), y ^ (n + 1) * Real.exp (-(u * y)) * posStableDensity α y)) u := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ n * Real.exp (-(t * y)) * posStableDensity α y
  let F' : ℝ → ℝ → ℝ := fun t y ↦ -(y ^ (n + 1) * Real.exp (-(t * y)) * posStableDensity α y)
  let bound : ℝ → ℝ := fun y ↦ y ^ (n + 1) * Real.exp (-(u / 2 * y)) * posStableDensity α y
  have hs : Metric.ball u (u / 2) ∈ 𝓝 u := Metric.ball_mem_nhds u (half_pos hu)
  have hF_meas : ∀ᶠ t in 𝓝 u, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable
  have hF_int : Integrable (F u) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_posStableDensity hα0 hα1 hu n
  have hF'_meas : AEStronglyMeasurable (F' u) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable (F' u)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ Metric.ball u (u / 2), ‖F' t y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_lo : u / 2 < t := by linarith
    have hexp : Real.exp (-(t * y)) ≤ Real.exp (-(u / 2 * y)) :=
      Real.exp_le_exp.mpr (by nlinarith [hy])
    have hnn : 0 ≤ y ^ (n + 1) * Real.exp (-(t * y)) * posStableDensity α y :=
      mul_nonneg (mul_nonneg (pow_nonneg hy.le _) (Real.exp_pos _).le)
        (posStableDensity_nonneg α y)
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (pow_nonneg hy.le _)) (posStableDensity_nonneg α y)
  have h_bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_posStableDensity hα0 hα1 (half_pos hu) (n + 1)
  have h_diff : ∀ᵐ y ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ Metric.ball u (u / 2), HasDerivAt (F · y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ t _
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x * y)) (-y) t := by
      simpa using ((hasDerivAt_id t).mul_const y).fun_neg
    have h1 := (hlin.exp.const_mul (y ^ n)).mul_const (posStableDensity α y)
    refine h1.congr_deriv ?_
    simp only [F', pow_succ]
    ring
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound h_bound_int h_diff).2
  simpa only [F', integral_neg] using hder

/-- Iterated Laplace-transform derivative identity for `posStableDensity`:
for $\alpha \in (0, 1)$, $u > 0$, and $n \in \mathbb{N}$,
$\frac{d^n}{du^n} e^{-u^\alpha} = (-1)^n \int_0^\infty y^n e^{-u y} f_\alpha(y)\,dy$. -/
theorem iteratedDeriv_exp_neg_rpow_eq_integral_posStableDensity {α u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ α))) u =
      (-1 : ℝ) ^ n *
        ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(u * y)) * posStableDensity α y := by
  have heq : ∀ n : ℕ, ∀ u : ℝ, 0 < u →
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ α))) u =
        (-1 : ℝ) ^ n *
          ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(u * y)) * posStableDensity α y := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simp only [iteratedDeriv_zero, pow_zero, one_mul, pow_zero, one_mul]
      exact (laplace_posStableDensity hα0 hα1 hu.le).symm
    | succ n ih =>
      intro u hu
      have hev : iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ α))) =ᶠ[𝓝 u]
          fun t : ℝ ↦ (-1 : ℝ) ^ n *
            ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(t * y)) * posStableDensity α y := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with t (ht : 0 < t)
        exact ih t ht
      have hderiv := ((hasDerivAt_integral_pow_mul_exp_neg_mul_posStableDensity
        hα0 hα1 hu n).const_mul ((-1 : ℝ) ^ n)).congr_of_eventuallyEq hev
      rw [iteratedDeriv_succ, hderiv.deriv, pow_succ]
      ring
  exact heq n u hu

end PositiveAlphaStable

/-! ### Section 2: Scaled Mittag-Leffler Distribution $S_{\alpha,\theta}$ -/

section ScaledMittagLeffler

/-- Real-valued probability density of the scaled Mittag-Leffler distribution $S_{\alpha,\theta}$
for $\alpha \in (0, 1)$ and $\theta > -\alpha$ on $(0, \infty)$, extended by $0$ on $(-\infty, 0]$:
$$f_{S_{\alpha,\theta}}(s) = \frac{\Gamma(\theta + 1)}{\alpha \Gamma(\theta / \alpha + 1)}
  s^{(\theta - 1)/\alpha - 1} f_\alpha(s^{-1/\alpha}).$$ -/
@[expose, nolint defsWithUnderscore]
def scaledMittagLefflerPDFReal (α θ s : ℝ) : ℝ :=
  if 0 < s then
    (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) *
      s ^ ((θ - 1) / α - 1) * posStableDensity α (s ^ (-(1 / α)))
  else 0

/-- Borel probability measure of the scaled Mittag-Leffler distribution $S_{\alpha,\theta}$. -/
@[expose, nolint defsWithUnderscore]
def scaledMittagLefflerMeasure (α θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun s ↦ ENNReal.ofReal (scaledMittagLefflerPDFReal α θ s))

/-- Definitional unfolding of `scaledMittagLefflerPDFReal`. -/
lemma scaledMittagLefflerPDFReal_def (α θ s : ℝ) :
    scaledMittagLefflerPDFReal α θ s =
      if 0 < s then
        (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) *
          s ^ ((θ - 1) / α - 1) * posStableDensity α (s ^ (-(1 / α)))
      else 0 := rfl

/-- Definitional unfolding of `scaledMittagLefflerMeasure`. -/
lemma scaledMittagLefflerMeasure_def (α θ : ℝ) :
    scaledMittagLefflerMeasure α θ =
      volume.withDensity (fun s ↦ ENNReal.ofReal (scaledMittagLefflerPDFReal α θ s)) := rfl

/-- Pointwise evaluation of `scaledMittagLefflerPDFReal α θ s` for $s > 0$. -/
@[simp]
lemma scaledMittagLefflerPDFReal_of_pos (α θ : ℝ) {s : ℝ} (hs : 0 < s) :
    scaledMittagLefflerPDFReal α θ s =
      (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) *
        s ^ ((θ - 1) / α - 1) * posStableDensity α (s ^ (-(1 / α))) :=
  ite_eq_left hs

/-- Vanishing of `scaledMittagLefflerPDFReal α θ s` for $s \le 0$. -/
@[simp]
lemma scaledMittagLefflerPDFReal_of_nonpos (α θ : ℝ) {s : ℝ} (hs : s ≤ 0) :
    scaledMittagLefflerPDFReal α θ s = 0 :=
  ite_eq_right (not_lt.mpr hs)

/-- Nonnegativity of `scaledMittagLefflerPDFReal α θ s` for $\alpha \in (0, 1)$ and
$\theta > -\alpha$. -/
lemma scaledMittagLefflerPDFReal_nonneg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (s : ℝ) :
    0 ≤ scaledMittagLefflerPDFReal α θ s := by
  by_cases hs : 0 < s
  · rw [scaledMittagLefflerPDFReal_of_pos α θ hs]
    have hθ1 : 0 < θ + 1 := by linarith
    have hθα1 : 0 < θ / α + 1 := by
      have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
      linarith
    have hΓ1 : 0 < Real.Gamma (θ + 1) := Real.Gamma_pos_of_pos hθ1
    have hΓ2 : 0 < Real.Gamma (θ / α + 1) := Real.Gamma_pos_of_pos hθα1
    exact mul_nonneg (mul_nonneg (div_nonneg hΓ1.le (mul_nonneg hα0.le hΓ2.le))
      (Real.rpow_nonneg hs.le _)) (posStableDensity_nonneg α _)
  · rw [scaledMittagLefflerPDFReal_of_nonpos α θ (not_lt.mp hs)]

/-- Measurability of `scaledMittagLefflerPDFReal α θ`. -/
@[fun_prop]
theorem measurable_scaledMittagLefflerPDFReal (α θ : ℝ) :
    Measurable (scaledMittagLefflerPDFReal α θ) := by
  unfold scaledMittagLefflerPDFReal
  refine Measurable.ite (measurableSet_Ioi)
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_posStableDensity α).comp (measurable_id.pow_const _)))
    measurable_const

/-- Continuity of `scaledMittagLefflerPDFReal α θ` on $(0, \infty)$. -/
theorem continuousOn_scaledMittagLefflerPDFReal (α θ : ℝ) :
    ContinuousOn (scaledMittagLefflerPDFReal α θ) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun s hs ↦ scaledMittagLefflerPDFReal_of_pos α θ (mem_Ioi.mp hs))
  refine (continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')).mul ?_
  exact (continuous_posStableDensity α).comp_continuousOn
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')

private lemma rpow_mul_scaledMittagLefflerPDFReal_subst {α θ : ℝ} (hα0 : 0 < α)
    (q : ℝ) {y : ℝ} (hy : 0 < y) :
    (|-α| * y ^ (-α - 1)) • ((y ^ (-α)) ^ q * scaledMittagLefflerPDFReal α θ (y ^ (-α))) =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        (y ^ (-(θ + q * α)) * posStableDensity α y) := by
  have hy_neg : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy _
  have hinv_pow : (y ^ (-α)) ^ (-(1 / α)) = y := by
    rw [← Real.rpow_mul hy.le, neg_mul_neg, mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hpow : y ^ (-α - 1) * ((y ^ (-α)) ^ q * (y ^ (-α)) ^ ((θ - 1) / α - 1)) =
      y ^ (-(θ + q * α)) := by
    rw [← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le, ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1
    field_simp [hα0.ne']
    ring
  rw [smul_eq_mul, abs_neg, abs_of_pos hα0, scaledMittagLefflerPDFReal_of_pos α θ hy_neg,
    hinv_pow]
  calc α * y ^ (-α - 1) * ((y ^ (-α)) ^ q *
        ((Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) *
          (y ^ (-α)) ^ ((θ - 1) / α - 1) * posStableDensity α y))
    _ = α * (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1))) *
          (y ^ (-α - 1) * ((y ^ (-α)) ^ q * (y ^ (-α)) ^ ((θ - 1) / α - 1))) *
          posStableDensity α y := by ring
    _ = (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
          (y ^ (-(θ + q * α)) * posStableDensity α y) := by
        rw [hpow]
        field_simp [hα0.ne']

/-- Integrability of $s \mapsto s^q f_{S_{\alpha,\theta}}(s)$ on $(0, \infty)$ for
$q > -(\theta / \alpha + 1)$ when $\alpha \in (0, 1)$ and $\theta > -\alpha$. -/
theorem integrableOn_rpow_mul_scaledMittagLefflerPDFReal {α θ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : -(θ / α + 1) < q) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * scaledMittagLefflerPDFReal α θ s) (Set.Ioi 0) volume := by
  have hθq : -α < θ + q * α := by
    have h := mul_lt_mul_of_pos_right hq hα0
    have hlhs : -(θ / α + 1) * α = -(θ + α) := by field_simp [hα0.ne']
    linarith
  have hy_int : IntegrableOn (fun y : ℝ ↦ (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
      (y ^ (-(θ + q * α)) * posStableDensity α y)) (Set.Ioi 0) volume :=
    (integrableOn_rpow_neg_mul_posStableDensity hα0 hα1 hθq).const_mul _
  rw [← integrableOn_Ioi_comp_rpow_iff
    (fun s : ℝ ↦ s ^ q * scaledMittagLefflerPDFReal α θ s) (p := -α) (neg_ne_zero.mpr hα0.ne')]
  exact hy_int.congr_fun
    (fun y hy ↦ (rpow_mul_scaledMittagLefflerPDFReal_subst hα0 q hy).symm) measurableSet_Ioi

/-- Exact real-power moment identity on $(0, \infty)$ for `scaledMittagLefflerPDFReal`. -/
theorem integral_rpow_mul_scaledMittagLefflerPDFReal {α θ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : -(θ / α + 1) < q) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ q * scaledMittagLefflerPDFReal α θ s =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        (Real.Gamma (θ / α + q + 1) / Real.Gamma (θ + q * α + 1)) := by
  have hθq : -α < θ + q * α := by
    have h := mul_lt_mul_of_pos_right hq hα0
    have hlhs : -(θ / α + 1) * α = -(θ + α) := by field_simp [hα0.ne']
    linarith
  rw [← integral_comp_rpow_Ioi
      (fun s : ℝ ↦ s ^ q * scaledMittagLefflerPDFReal α θ s) (p := -α) (neg_ne_zero.mpr hα0.ne'),
    setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦ rpow_mul_scaledMittagLefflerPDFReal_subst hα0 q hy),
    integral_const_mul,
    integral_rpow_neg_mul_posStableDensity hα0 hα1 hθq]
  congr 2
  field_simp [hα0.ne']

/-- Integrability of `scaledMittagLefflerPDFReal α θ` on $(0, \infty)$ for $\alpha \in (0, 1)$ and
$\theta > -\alpha$. -/
theorem integrableOn_scaledMittagLefflerPDFReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IntegrableOn (scaledMittagLefflerPDFReal α θ) (Set.Ioi 0) volume := by
  have hq : -(θ / α + 1) < 0 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  simpa only [Real.rpow_zero, one_mul] using
    integrableOn_rpow_mul_scaledMittagLefflerPDFReal hα0 hα1 hq

private lemma indicator_Ioi_scaledMittagLefflerPDFReal (α θ : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (scaledMittagLefflerPDFReal α θ) =
      scaledMittagLefflerPDFReal α θ := by
  ext s; by_cases hs : 0 < s
  · simp [hs]
  · rw [indicator_of_notMem hs, scaledMittagLefflerPDFReal_of_nonpos α θ (not_lt.mp hs)]

/-- Global Lebesgue integrability of `scaledMittagLefflerPDFReal α θ` on $\mathbb{R}$. -/
theorem integrable_scaledMittagLefflerPDFReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Integrable (scaledMittagLefflerPDFReal α θ) volume := by
  rw [← indicator_Ioi_scaledMittagLefflerPDFReal α θ, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_scaledMittagLefflerPDFReal hα0 hα1 hθ

/-- Unit total integral of `scaledMittagLefflerPDFReal α θ` over $(0, \infty)$. -/
theorem integral_scaledMittagLefflerPDFReal_Ioi {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    ∫ s in Set.Ioi (0 : ℝ), scaledMittagLefflerPDFReal α θ s = 1 := by
  have hq : -(θ / α + 1) < 0 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have h := integral_rpow_mul_scaledMittagLefflerPDFReal hα0 hα1 hq
  simp only [Real.rpow_zero, one_mul, add_zero, zero_mul] at h
  have hθ1 : 0 < θ + 1 := by linarith
  have hθα1 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  rw [h]
  exact (div_mul_div_cancel₀ (Real.Gamma_pos_of_pos hθα1).ne').trans
    (div_self (Real.Gamma_pos_of_pos hθ1).ne')

/-- Global unit integral of `scaledMittagLefflerPDFReal α θ` over $\mathbb{R}$. -/
theorem integral_scaledMittagLefflerPDFReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    ∫ s : ℝ, scaledMittagLefflerPDFReal α θ s = 1 := by
  rw [← integral_scaledMittagLefflerPDFReal_Ioi hα0 hα1 hθ,
    ← integral_indicator measurableSet_Ioi, indicator_Ioi_scaledMittagLefflerPDFReal]

/-- For $\alpha \in (0, 1)$ and $\theta > -\alpha$, `scaledMittagLefflerMeasure α θ` is a
probability measure. -/
theorem isProbabilityMeasure_scaledMittagLefflerMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IsProbabilityMeasure (scaledMittagLefflerMeasure α θ) where
  measure_univ := by
    rw [scaledMittagLefflerMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMittagLefflerPDFReal hα0 hα1 hθ)
        (ae_of_all _ (scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ)),
      integral_scaledMittagLefflerPDFReal hα0 hα1 hθ, ENNReal.ofReal_one]

/-- `scaledMittagLefflerMeasure α θ` assigns zero mass to singletons. -/
instance nullSingletonClass_scaledMittagLefflerMeasure (α θ : ℝ) :
    NullSingletonClass (scaledMittagLefflerMeasure α θ) := by
  rw [scaledMittagLefflerMeasure_def]
  infer_instance

/-- `scaledMittagLefflerMeasure α θ` assigns zero mass to $(-\infty, 0]$. -/
@[simp]
theorem scaledMittagLefflerMeasure_Iic_zero (α θ : ℝ) :
    scaledMittagLefflerMeasure α θ (Set.Iic 0) = 0 := by
  rw [scaledMittagLefflerMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (fun s hs ↦ by
      rw [scaledMittagLefflerPDFReal_of_nonpos α θ hs, ENNReal.ofReal_zero]),
    lintegral_zero]

/-- Samples from `scaledMittagLefflerMeasure α θ` are almost surely strictly positive. -/
theorem ae_pos_scaledMittagLefflerMeasure (α θ : ℝ) :
    ∀ᵐ s ∂scaledMittagLefflerMeasure α θ, 0 < s := by
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using scaledMittagLefflerMeasure_Iic_zero α θ

/-- Bochner integral against `scaledMittagLefflerMeasure α θ` reduces to a set integral over
$(0, \infty)$. -/
theorem integral_scaledMittagLefflerMeasure_eq_setIntegral {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (f : ℝ → ℝ) :
    ∫ s, f s ∂scaledMittagLefflerMeasure α θ =
      ∫ s in Set.Ioi (0 : ℝ), f s * scaledMittagLefflerPDFReal α θ s := by
  rw [scaledMittagLefflerMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_scaledMittagLefflerPDFReal α θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.mpr hs),
      ENNReal.toReal_ofReal (scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ s), smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem hs,
      scaledMittagLefflerPDFReal_of_nonpos α θ (not_lt.mp hs), ENNReal.ofReal_zero,
      ENNReal.toReal_zero, zero_smul]

/-- Every natural power $s \mapsto s^k$ is integrable against `scaledMittagLefflerMeasure α θ` for
$\alpha \in (0, 1)$ and $\theta > -\alpha$. -/
theorem integrable_pow_scaledMittagLefflerMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (k : ℕ) :
    Integrable (fun s : ℝ ↦ s ^ k) (scaledMittagLefflerMeasure α θ) := by
  have hk : -(θ / α + 1) < (k : ℝ) := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint_pos := integrableOn_rpow_mul_scaledMittagLefflerPDFReal hα0 hα1 hk
  rw [scaledMittagLefflerMeasure_def,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_scaledMittagLefflerPDFReal α θ).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    rw [scaledMittagLefflerPDFReal_of_nonpos α θ hs, ENNReal.ofReal_zero, ENNReal.toReal_zero,
      zero_smul]
  · refine hint_pos.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ s), smul_eq_mul,
      Real.rpow_natCast s k, mul_comm]

/-- Exact $k$-th moment of the scaled Mittag-Leffler distribution $S_{\alpha,\theta}$:
$$\mathbb{E}[S_{\alpha,\theta}^k] =
  \frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)}
  \frac{\Gamma(\theta / \alpha + k + 1)}{\Gamma(\theta + k \alpha + 1)}.$$ -/
theorem integral_pow_scaledMittagLefflerMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (k : ℕ) :
    ∫ s, s ^ k ∂(scaledMittagLefflerMeasure α θ) =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        (Real.Gamma (θ / α + k + 1) / Real.Gamma (θ + k * α + 1)) := by
  have hk : -(θ / α + 1) < (k : ℝ) := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_scaledMittagLefflerMeasure_eq_setIntegral hα0 hα1 hθ]
  have heq : ∫ s in Set.Ioi (0 : ℝ), s ^ k * scaledMittagLefflerPDFReal α θ s =
      ∫ s in Set.Ioi (0 : ℝ), s ^ (k : ℝ) * scaledMittagLefflerPDFReal α θ s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [Real.rpow_natCast]
  rw [heq, integral_rpow_mul_scaledMittagLefflerPDFReal hα0 hα1 hk]

private lemma Gamma_add_nat_div_Gamma_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) / Real.Gamma a ≤ (a + k) ^ k := by
  rw [Real.Gamma_add_nat_div_Gamma_eq a (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
  have heval : (ascPochhammer ℝ k).eval a = ∏ i ∈ Finset.range k, (a + i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  rw [heval]
  clear heval
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine mul_le_mul (ih.trans (pow_le_pow_left₀ (by positivity)
      (by simp only [Nat.cast_succ]; linarith) k))
      (by simp only [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity) (by positivity)

/-- Carleman moment determinacy of the scaled Mittag-Leffler distribution $S_{\alpha,\theta}$
for $\alpha \in (0, 1)$ and $\theta > -\alpha$. -/
theorem isMomentDeterminate_scaledMittagLefflerMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IsMomentDeterminate
      (⟨scaledMittagLefflerMeasure α θ,
        isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩ : ProbabilityMeasure ℝ) := by
  let μ : ProbabilityMeasure ℝ :=
    ⟨scaledMittagLefflerMeasure α θ, isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) :=
    fun k ↦ integrable_pow_scaledMittagLefflerMeasure hα0 hα1 hθ k
  refine isMomentDeterminate_of_carleman hint ?_
  have hθ1 : 0 < θ + 1 := by linarith
  have hθα1 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  obtain ⟨C, hC⟩ := Real.exists_abs_inv_Gamma_le (θ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (abs_pos.mpr (inv_ne_zero (Real.Gamma_pos_of_pos hθ1).ne'))
    (hC (θ + 1) le_rfl)
  set A : ℝ := max (C * Real.Gamma (θ + 1)) 1 * (θ / α + 3)
  have hA_pos : 0 < A := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by linarith)
  refine satisfiesCarlemanSeries_of_le_pow (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ))
    hA_pos fun n hn ↦ ?_
  have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ) :=
    integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
  refine ⟨hnn, ?_⟩
  change ∫ s : ℝ, s ^ (2 * n) ∂(scaledMittagLefflerMeasure α θ) ≤ (A * n) ^ (2 * n)
  rw [integral_pow_scaledMittagLefflerMeasure hα0 hα1 hθ (2 * n)]
  have hΓ_inv_le : (Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1))⁻¹ ≤ C := by
    have hle : θ + 1 ≤ θ + ((2 * n : ℕ) : ℝ) * α + 1 := by
      have : 0 ≤ ((2 * n : ℕ) : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα0.le
      linarith
    have hpos_arg : 0 < θ + ((2 * n : ℕ) : ℝ) * α + 1 := by linarith
    have hpos_Γ : 0 < Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1) :=
      Real.Gamma_pos_of_pos hpos_arg
    simpa only [abs_of_pos (inv_pos.mpr hpos_Γ)] using hC _ hle
  have hnum_le : Real.Gamma (θ / α + (2 * n : ℕ) + 1) / Real.Gamma (θ / α + 1) ≤
      (θ / α + 1 + (2 * n : ℕ)) ^ (2 * n) := by
    rw [show θ / α + (2 * n : ℕ) + 1 = (θ / α + 1) + (2 * n : ℕ) by ring]
    exact Gamma_add_nat_div_Gamma_le hθα1 (2 * n)
  have hpref_le : Real.Gamma (θ + 1) / Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1) ≤
      max (C * Real.Gamma (θ + 1)) 1 := by
    rw [div_eq_mul_inv, mul_comm]
    exact (mul_le_mul_of_nonneg_right hΓ_inv_le (Real.Gamma_pos_of_pos hθ1).le).trans
      (le_max_left _ _)
  have hfac_le : (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
      (Real.Gamma (θ / α + (2 * n : ℕ) + 1) / Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1)) =
      (Real.Gamma (θ + 1) / Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1)) *
        (Real.Gamma (θ / α + (2 * n : ℕ) + 1) / Real.Gamma (θ / α + 1)) := by ring
  rw [hfac_le]
  have hM_le : max (C * Real.Gamma (θ + 1)) 1 ≤ (max (C * Real.Gamma (θ + 1)) 1) ^ (2 * n) := by
    refine le_self_pow₀ (le_max_right _ _) (by omega)
  have hlin_le : θ / α + 1 + ((2 * n : ℕ) : ℝ) ≤ (θ / α + 3) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [hθα1]
  have hnum_nn : 0 ≤ Real.Gamma (θ / α + (2 * n : ℕ) + 1) / Real.Gamma (θ / α + 1) :=
    div_nonneg
      (Real.Gamma_pos_of_pos (by linarith [hθα1, Nat.cast_nonneg (α := ℝ) (2 * n)])).le
      (Real.Gamma_pos_of_pos hθα1).le
  have hlin_nn : 0 ≤ θ / α + 1 + ((2 * n : ℕ) : ℝ) := by
    linarith [hθα1, Nat.cast_nonneg (α := ℝ) (2 * n)]
  calc (Real.Gamma (θ + 1) / Real.Gamma (θ + ((2 * n : ℕ) : ℝ) * α + 1)) *
        (Real.Gamma (θ / α + (2 * n : ℕ) + 1) / Real.Gamma (θ / α + 1))
    _ ≤ max (C * Real.Gamma (θ + 1)) 1 * (θ / α + 1 + ((2 * n : ℕ) : ℝ)) ^ (2 * n) :=
        mul_le_mul hpref_le hnum_le hnum_nn (by positivity)
    _ ≤ (max (C * Real.Gamma (θ + 1)) 1) ^ (2 * n) * ((θ / α + 3) * (n : ℝ)) ^ (2 * n) :=
        mul_le_mul hM_le (pow_le_pow_left₀ hlin_nn hlin_le _) (pow_nonneg hlin_nn _)
          (by positivity)
    _ = (A * n) ^ (2 * n) := by
        rw [← mul_pow, ← mul_assoc]

end ScaledMittagLeffler

/-! ### Section 3: Randomized Scale-Mixture Law $\bar{X}_{\alpha,\theta,n}$ -/

section RandomizedScaleMixture

/-- Probability law of $\bar{X}_{\alpha,\theta,n} \stackrel{d}{=}
G_{\theta+n, 1}^\alpha S_{\alpha,\theta}$ where $G_{\theta+n,1}$ and $S_{\alpha,\theta}$ are
independent. -/
@[expose, nolint defsWithUnderscore] def barXMeasure (α θ : ℝ) (n : ℕ) : Measure ℝ :=
  ((gammaMeasure (θ + (n : ℝ)) 1).prod (scaledMittagLefflerMeasure α θ)).map
    (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2)

/-- Explicit Lebesgue probability density of $\bar{X}_{\alpha,\theta,n}$ on $(0, \infty)$
(extended by $0$ on $(-\infty, 0]$):
$$f_{\bar{X}_{\alpha,\theta,n}}(z) = \frac{\Gamma(\theta + 1)}{\alpha \Gamma(\theta + n)
  \Gamma(\theta / \alpha + 1)} z^{(\theta + n)/\alpha - 1}
  \int_0^\infty y^n e^{-y z^{1/\alpha}} f_\alpha(y)\,dy.$$ -/
@[expose, nolint defsWithUnderscore] def barXPDFReal (α θ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if 0 < z then
    (Real.Gamma (θ + 1) / (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
      z ^ ((θ + (n : ℝ)) / α - 1) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y
  else 0

/-- Definitional unfolding of `barXMeasure`. -/
lemma barXMeasure_def (α θ : ℝ) (n : ℕ) :
    barXMeasure α θ n =
      ((gammaMeasure (θ + (n : ℝ)) 1).prod (scaledMittagLefflerMeasure α θ)).map
        (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) := rfl

/-- Definitional unfolding of `barXPDFReal`. -/
lemma barXPDFReal_def (α θ : ℝ) (n : ℕ) (z : ℝ) :
    barXPDFReal α θ n z =
      if 0 < z then
        (Real.Gamma (θ + 1) / (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
          z ^ ((θ + (n : ℝ)) / α - 1) *
            ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y
      else 0 := rfl

/-- Pointwise evaluation of `barXPDFReal α θ n z` for $z > 0$. -/
@[simp]
lemma barXPDFReal_of_pos (α θ : ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z) :
    barXPDFReal α θ n z =
      (Real.Gamma (θ + 1) / (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
        z ^ ((θ + (n : ℝ)) / α - 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y :=
  ite_eq_left hz

/-- Vanishing of `barXPDFReal α θ n z` for $z \le 0$. -/
@[simp]
lemma barXPDFReal_of_nonpos (α θ : ℝ) (n : ℕ) {z : ℝ} (hz : z ≤ 0) :
    barXPDFReal α θ n z = 0 :=
  ite_eq_right (not_lt.mpr hz)

/-- Nonnegativity of `barXPDFReal α θ n z` for $\alpha \in (0, 1)$, $\theta > -\alpha$, and
$n \ge 1$. -/
lemma barXPDFReal_nonneg {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    0 ≤ barXPDFReal α θ n z := by
  by_cases hz : 0 < z
  · rw [barXPDFReal_of_pos α θ n hz]
    have hθ1 : 0 < θ + 1 := by linarith
    have hθn : 0 < θ + (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hθα1 : 0 < θ / α + 1 := by
      have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
      linarith
    have hint : 0 ≤ ∫ y in Set.Ioi (0 : ℝ),
        y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        mul_nonneg (mul_nonneg (pow_nonneg (mem_Ioi.mp hy).le n) (Real.exp_pos _).le)
          (posStableDensity_nonneg α y)
    have hΓ1 : 0 < Real.Gamma (θ + 1) := Real.Gamma_pos_of_pos hθ1
    have hΓ2 : 0 < Real.Gamma (θ + (n : ℝ)) := Real.Gamma_pos_of_pos hθn
    have hΓ3 : 0 < Real.Gamma (θ / α + 1) := Real.Gamma_pos_of_pos hθα1
    exact mul_nonneg (mul_nonneg (div_nonneg hΓ1.le (mul_nonneg (mul_nonneg hα0.le hΓ2.le) hΓ3.le))
      (Real.rpow_nonneg hz.le _)) hint
  · rw [barXPDFReal_of_nonpos α θ n (not_lt.mp hz)]

/-- Measurability of `barXPDFReal α θ n`. -/
@[fun_prop]
theorem measurable_barXPDFReal (α θ : ℝ) (n : ℕ) :
    Measurable (barXPDFReal α θ n) := by
  unfold barXPDFReal
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine (measurable_const.mul (measurable_id.pow_const _)).mul ?_
  have hjoint : StronglyMeasurable
      (Function.uncurry fun z y : ℝ ↦
        y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.2 ^ n * Real.exp (-(p.2 * p.1 ^ (1 / α))) * posStableDensity α p.2).stronglyMeasurable
  exact hjoint.integral_prod_right.measurable

/-- For $\alpha \in (0, 1)$, $\theta > -\alpha$, and $n \ge 1$, `barXMeasure α θ n` is a
probability measure. -/
theorem isProbabilityMeasure_barXMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (barXMeasure α θ n) := by
  have hθn : 0 < θ + (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have _ := isProbabilityMeasure_gammaMeasure hθn one_pos
  have _ := isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  rw [barXMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma gamma_prod_scaledMittagLeffler_apply_preimage {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) {s : Set ℝ} (hs : MeasurableSet s) :
    ((gammaMeasure (θ + (n : ℝ)) 1).prod (scaledMittagLefflerMeasure α θ))
        ((fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) ⁻¹' s) =
      ∫⁻ z in s, ENNReal.ofReal (barXPDFReal α θ n z) := by
  have hθn : 0 < θ + (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hθ1 : 0 < θ + 1 := by linarith
  have hθα1 : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have hΓ1_pos : 0 < Real.Gamma (θ + 1) := Real.Gamma_pos_of_pos hθ1
  have hΓn_pos : 0 < Real.Gamma (θ + (n : ℝ)) := Real.Gamma_pos_of_pos hθn
  have hΓα_pos : 0 < Real.Gamma (θ / α + 1) := Real.Gamma_pos_of_pos hθα1
  have _ := isProbabilityMeasure_gammaMeasure hθn one_pos
  have _ := isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) ⁻¹' s) :=
    hs.preimage (by fun_prop)
  have hmeas_sec :
      Measurable (fun u : ℝ ↦ (gammaMeasure (θ + (n : ℝ)) 1)
        ((fun x : ℝ ↦ (x, u)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) ⁻¹' s))) :=
    measurable_measure_prodMk_right hmeas_pre
  have hstep1 :
      ((gammaMeasure (θ + (n : ℝ)) 1).prod (scaledMittagLefflerMeasure α θ))
          ((fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) ⁻¹' s) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (scaledMittagLefflerPDFReal α θ u) *
            (gammaMeasure (θ + (n : ℝ)) 1) {g : ℝ | g ^ α * u ∈ s} := by
    rw [Measure.prod_apply_symm hmeas_pre, scaledMittagLefflerMeasure_def,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_scaledMittagLefflerPDFReal α θ).ennreal_ofReal hmeas_sec,
      ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
    have hcompl :
        ∫⁻ u in (Set.Ioi (0 : ℝ))ᶜ,
          ((fun u ↦ ENNReal.ofReal (scaledMittagLefflerPDFReal α θ u)) *
            fun u ↦ (gammaMeasure (θ + (n : ℝ)) 1) ((fun x ↦ (x, u)) ⁻¹'
              ((fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) ⁻¹' s))) u = 0 := by
      rw [Set.compl_Ioi]
      refine (setLIntegral_congr_fun measurableSet_Iic (fun u hu ↦ ?_)).trans lintegral_zero
      dsimp only [Pi.mul_apply]
      rw [scaledMittagLefflerPDFReal_of_nonpos α θ hu, ENNReal.ofReal_zero, zero_mul]
    rw [hcompl, add_zero]
    rfl
  let f₁ : ℝ → ℝ := fun y ↦ y ^ (-α)
  let f₁' : ℝ → ℝ := fun y ↦ (-α) * y ^ (-α - 1)
  have hf₁_img : f₁ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi, f₁]; constructor
    · rintro ⟨y, hy, rfl⟩; exact Real.rpow_pos_of_pos hy _
    · intro hu
      refine ⟨u ^ (-(1 / α)), Real.rpow_pos_of_pos hu _, ?_⟩
      rw [← Real.rpow_mul hu.le, neg_mul_neg, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hf₁_inj : InjOn f₁ (Set.Ioi 0) := by
    intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) heq
    have h1 := congrArg (fun x : ℝ ↦ x ^ (-(1 / α))) heq
    dsimp only [f₁] at h1
    rwa [← Real.rpow_mul hy₁.le, ← Real.rpow_mul hy₂.le, neg_mul_neg,
      mul_one_div_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h1
  have hf₁_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f₁ (f₁' y) (Set.Ioi 0) y := by
    intro y (hy : 0 < y)
    exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).hasDerivWithinAt
  have hstep2 :
      (∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (scaledMittagLefflerPDFReal α θ u) *
          (gammaMeasure (θ + (n : ℝ)) 1) {g : ℝ | g ^ α * u ∈ s}) =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
          (y ^ (-θ) * posStableDensity α y)) *
          (gammaMeasure (θ + (n : ℝ)) 1) {g : ℝ | g ^ α * y ^ (-α) ∈ s} := by
    have h_img1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf₁_deriv hf₁_inj
      (fun u : ℝ ↦ ENNReal.ofReal (scaledMittagLefflerPDFReal α θ u) *
        (gammaMeasure (θ + (n : ℝ)) 1) {g : ℝ | g ^ α * u ∈ s})
    rw [hf₁_img] at h_img1
    rw [h_img1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have habs1 : |f₁' y| = |-α| * y ^ (-α - 1) := by
      dsimp only [f₁']
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)]
    have hsubst := rpow_mul_scaledMittagLefflerPDFReal_subst (θ := θ) hα0 0 hy
    simp only [Real.rpow_zero, one_mul, zero_mul, add_zero, smul_eq_mul] at hsubst
    rw [← mul_assoc, habs1, ← ENNReal.ofReal_mul (by positivity), hsubst]
  have hinner : ∀ y ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        (y ^ (-θ) * posStableDensity α y)) *
        (gammaMeasure (θ + (n : ℝ)) 1) {g : ℝ | g ^ α * y ^ (-α) ∈ s} =
      ∫⁻ z in s ∩ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (θ + 1) /
          (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
          z ^ ((θ + (n : ℝ)) / α - 1) *
          (y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y)) := by
    intro y (hy : 0 < y)
    let S_y : Set ℝ := {g : ℝ | g ^ α * y ^ (-α) ∈ s}
    have hS_y : MeasurableSet S_y := hs.preimage ((measurable_id.pow_const α).mul_const _)
    have hgamma_apply :
        (gammaMeasure (θ + (n : ℝ)) 1) S_y =
          ∫⁻ g in Set.Ioi (0 : ℝ), S_y.indicator (gammaPDF (θ + (n : ℝ)) 1) g := by
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
        withDensity_apply _ hS_y, lintegral_indicator hS_y]
    let f₂ : ℝ → ℝ := fun z ↦ y * z ^ (1 / α)
    let f₂' : ℝ → ℝ := fun z ↦ y * ((1 / α) * z ^ (1 / α - 1))
    have hf₂_img : f₂ '' Set.Ioi 0 = Set.Ioi 0 := by
      ext g; simp only [mem_image, mem_Ioi, f₂]; constructor
      · rintro ⟨z, hz, rfl⟩; exact mul_pos hy (Real.rpow_pos_of_pos hz _)
      · intro hg
        refine ⟨(g / y) ^ α, Real.rpow_pos_of_pos (div_pos hg hy) _, ?_⟩
        rw [← Real.rpow_mul (div_pos hg hy).le, mul_one_div_cancel hα0.ne', Real.rpow_one,
          mul_div_cancel₀ _ hy.ne']
    have hf₂_inj : InjOn f₂ (Set.Ioi 0) := by
      intro z₁ (hz₁ : 0 < z₁) z₂ (hz₂ : 0 < z₂) heq
      have h1 : z₁ ^ (1 / α) = z₂ ^ (1 / α) := mul_left_cancel₀ hy.ne' heq
      have h2 := congrArg (fun x : ℝ ↦ x ^ α) h1
      rwa [← Real.rpow_mul hz₁.le, ← Real.rpow_mul hz₂.le, one_div_mul_cancel hα0.ne',
        Real.rpow_one, Real.rpow_one] at h2
    have hf₂_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f₂ (f₂' z) (Set.Ioi 0) z := by
      intro z (hz : 0 < z)
      exact ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul y).hasDerivWithinAt
    have hf₂_meas : Measurable f₂ := measurable_const.mul (measurable_id.pow_const _)
    have hf₂'_meas : Measurable f₂' :=
      measurable_const.mul (measurable_const.mul (measurable_id.pow_const _))
    have hmeas_gpdf : Measurable (gammaPDF (θ + (n : ℝ)) 1) := by
      have hfn : gammaPDF (θ + (n : ℝ)) 1 = fun x : ℝ ↦
          ENNReal.ofReal (if 0 ≤ x then
            1 ^ (θ + (n : ℝ)) / Real.Gamma (θ + (n : ℝ)) * x ^ (θ + (n : ℝ) - 1) *
              Real.exp (-(1 * x)) else 0) := by
        ext x; exact gammaPDF_eq (θ + (n : ℝ)) 1 x
      rw [hfn]
      exact Measurable.ennreal_ofReal
        (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
    have h_img2 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf₂_deriv hf₂_inj
      (S_y.indicator (gammaPDF (θ + (n : ℝ)) 1))
    rw [hf₂_img] at h_img2
    have h_mul2 :
        ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
          (y ^ (-θ) * posStableDensity α y)) *
          ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal |f₂' z| *
            S_y.indicator (gammaPDF (θ + (n : ℝ)) 1) (f₂ z) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
            (y ^ (-θ) * posStableDensity α y)) *
            (ENNReal.ofReal |f₂' z| * S_y.indicator (gammaPDF (θ + (n : ℝ)) 1) (f₂ z)) :=
      (lintegral_const_mul _ ((hf₂'_meas.norm.ennreal_ofReal).mul
        ((hmeas_gpdf.comp hf₂_meas).indicator (hS_y.preimage hf₂_meas)))).symm
    rw [hgamma_apply, h_img2, h_mul2]
    have h_ind_eq :
        (∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
            (y ^ (-θ) * posStableDensity α y)) *
            (ENNReal.ofReal (|f₂' z|) * S_y.indicator (gammaPDF (θ + (n : ℝ)) 1) (f₂ z))) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          s.indicator (fun z ↦ ENNReal.ofReal ((Real.Gamma (θ + 1) /
            (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
            z ^ ((θ + (n : ℝ)) / α - 1) *
            (y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y))) z := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hmem_iff : f₂ z ∈ S_y ↔ z ∈ s := by
        simp only [S_y, mem_ofPred_eq, f₂]
        have hpow_z : (y * z ^ (1 / α)) ^ α * y ^ (-α) = z := by
          rw [Real.mul_rpow hy.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
            one_div_mul_cancel hα0.ne', Real.rpow_one]
          calc y ^ α * z * y ^ (-α) = (y ^ α * y ^ (-α)) * z := by ring
            _ = y ^ (α + -α) * z := by rw [← Real.rpow_add hy]
            _ = z := by simp
        rw [hpow_z]
      by_cases hzs : z ∈ s
      · have hfz_mem : f₂ z ∈ S_y := hmem_iff.mpr hzs
        have hfz_pos : 0 < f₂ z := mul_pos hy (Real.rpow_pos_of_pos hz _)
        rw [indicator_of_mem hfz_mem, indicator_of_mem hzs, gammaPDF_eq,
          ite_eq_left hfz_pos.le, Real.one_rpow, one_div, one_mul]
        have habs2 : |f₂' z| = y * ((1 / α) * z ^ (1 / α - 1)) :=
          abs_of_pos (mul_pos hy (mul_pos (one_div_pos.mpr hα0) (Real.rpow_pos_of_pos hz _)))
        have hc1 : 0 ≤ (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
            (y ^ (-θ) * posStableDensity α y) :=
          mul_nonneg (div_nonneg hΓ1_pos.le hΓα_pos.le)
            (mul_nonneg (Real.rpow_nonneg hy.le _) (posStableDensity_nonneg α y))
        have hc2 : 0 ≤ y * ((1 / α) * z ^ (1 / α - 1)) :=
          mul_nonneg hy.le (mul_nonneg (one_div_nonneg.mpr hα0.le) (Real.rpow_nonneg hz.le _))
        rw [habs2, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc1]
        congr 1
        have hpow_prod :
            y ^ (-θ) * (y * ((1 / α) * z ^ (1 / α - 1)) *
              ((Real.Gamma (θ + (n : ℝ)))⁻¹ * (y * z ^ (1 / α)) ^ (θ + (n : ℝ) - 1))) =
            (1 / (α * Real.Gamma (θ + (n : ℝ)))) * y ^ n * z ^ ((θ + (n : ℝ)) / α - 1) := by
          rw [Real.mul_rpow hy.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le]
          have hy_pow : y ^ (-θ) * (y * (y ^ (θ + (n : ℝ) - 1))) = (y : ℝ) ^ n := by
            calc y ^ (-θ) * (y * y ^ (θ + (n : ℝ) - 1))
              _ = y ^ (-θ) * (y ^ (1 : ℝ) * y ^ (θ + (n : ℝ) - 1)) := by rw [Real.rpow_one]
              _ = y ^ (-θ + (1 + (θ + (n : ℝ) - 1))) := by
                  rw [← Real.rpow_add hy, ← Real.rpow_add hy]
              _ = y ^ (n : ℝ) := by congr 1; ring
              _ = (y : ℝ) ^ n := Real.rpow_natCast y n
          have hz_pow : z ^ (1 / α - 1) * z ^ (1 / α * (θ + (n : ℝ) - 1)) =
              z ^ ((θ + (n : ℝ)) / α - 1) := by
            rw [← Real.rpow_add hz]
            congr 1
            field_simp [hα0.ne']
            ring
          calc y ^ (-θ) * (y * ((1 / α) * z ^ (1 / α - 1)) *
                ((Real.Gamma (θ + (n : ℝ)))⁻¹ * (y ^ (θ + (n : ℝ) - 1) *
                  z ^ (1 / α * (θ + (n : ℝ) - 1)))))
            _ = (1 / (α * Real.Gamma (θ + (n : ℝ)))) *
                  (y ^ (-θ) * (y * y ^ (θ + (n : ℝ) - 1))) *
                  (z ^ (1 / α - 1) * z ^ (1 / α * (θ + (n : ℝ) - 1))) := by
                field_simp [hα0.ne', hΓn_pos.ne']
            _ = (1 / (α * Real.Gamma (θ + (n : ℝ)))) * y ^ n * z ^ ((θ + (n : ℝ)) / α - 1) := by
                rw [hy_pow, hz_pow]
        calc (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * (y ^ (-θ) * posStableDensity α y) *
              (y * ((1 / α) * z ^ (1 / α - 1)) *
                ((Real.Gamma (θ + (n : ℝ)))⁻¹ * (f₂ z) ^ (θ + (n : ℝ) - 1) *
                  Real.exp (-f₂ z)))
          _ = (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
                (y ^ (-θ) * (y * ((1 / α) * z ^ (1 / α - 1)) *
                  ((Real.Gamma (θ + (n : ℝ)))⁻¹ * (y * z ^ (1 / α)) ^ (θ + (n : ℝ) - 1)))) *
                (Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) := by
              dsimp only [f₂]; ring
          _ = (Real.Gamma (θ + 1) /
                (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
                z ^ ((θ + (n : ℝ)) / α - 1) *
                (y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) := by
              rw [hpow_prod]; ring
      · have hfz_nmem : f₂ z ∉ S_y := fun h ↦ hzs (hmem_iff.mp h)
        rw [indicator_of_notMem hfz_nmem, indicator_of_notMem hzs, mul_zero, mul_zero]
    rw [h_ind_eq, lintegral_indicator hs, Measure.restrict_restrict hs]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((Real.Gamma (θ + 1) /
      (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
      p.2 ^ ((θ + (n : ℝ)) / α - 1) *
      (p.1 ^ n * Real.exp (-(p.1 * p.2 ^ (1 / α))) * posStableDensity α p.1))
  have hG_meas : Measurable G := by
    dsimp only [G]
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  rw [hstep1, hstep2, setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap hG_meas.aemeasurable]
  have houter_eval :
      (∫⁻ z in s ∩ Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), G (y, z)) =
        ∫⁻ z in s ∩ Set.Ioi (0 : ℝ), ENNReal.ofReal (barXPDFReal α θ n z) := by
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun z hz ↦ ?_
    have hz_pos : 0 < z := hz.2
    let c : ℝ := (Real.Gamma (θ + 1) /
      (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
      z ^ ((θ + (n : ℝ)) / α - 1)
    have hc_nn : 0 ≤ c := mul_nonneg
      (div_nonneg hΓ1_pos.le (mul_nonneg (mul_nonneg hα0.le hΓn_pos.le) hΓα_pos.le))
      (Real.rpow_nonneg hz_pos.le _)
    have hsplit : (fun y : ℝ ↦ G (y, z)) =
        fun y : ℝ ↦ ENNReal.ofReal c *
          ENNReal.ofReal (y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) := by
      ext y; dsimp only [G, c]; rw [ENNReal.ofReal_mul hc_nn]
    have hint_y : IntegrableOn
        (fun y : ℝ ↦ y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y)
        (Set.Ioi 0) volume := by
      refine (integrableOn_pow_mul_exp_neg_mul_posStableDensity (u := z ^ (1 / α)) hα0 hα1
        (Real.rpow_pos_of_pos hz_pos _) n).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      rw [mul_comm y (z ^ (1 / α))]
    rw [hsplit, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal hint_y
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦
          mul_nonneg (mul_nonneg (pow_nonneg hy.le n) (Real.exp_pos _).le)
            (posStableDensity_nonneg α y)),
      ← ENNReal.ofReal_mul hc_nn, barXPDFReal_of_pos α θ n hz_pos]
  rw [houter_eval, ← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s
  · by_cases hz0 : 0 < z
    · simp [hzs, hz0]
    · have hz_le : z ≤ 0 := not_lt.mp hz0
      rw [indicator_of_notMem (fun (h : z ∈ s ∩ Set.Ioi 0) ↦ hz0 h.2), indicator_of_mem hzs,
        barXPDFReal_of_nonpos α θ n hz_le, ENNReal.ofReal_zero]
  · simp [hzs]

theorem barXMeasure_eq_withDensity_barXPDFReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) :
    barXMeasure α θ n = volume.withDensity (fun z ↦ ENNReal.ofReal (barXPDFReal α θ n z)) := by
  ext s hs
  rw [barXMeasure_def, Measure.map_apply (by fun_prop) hs,
    withDensity_apply _ hs]
  exact gamma_prod_scaledMittagLeffler_apply_preimage hα0 hα1 hθ hn hs

end RandomizedScaleMixture

end Papers.arxiv_2111_02731
