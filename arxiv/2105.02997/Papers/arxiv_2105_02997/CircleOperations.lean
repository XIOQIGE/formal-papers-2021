module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Distribution.SphereSingleLayer
public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_2105_02997.CircleFourier
public import Papers.arxiv_2105_02997.CircleImpulse
public import TauCeti.Analysis.Distribution.SmulLeft

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Fourier.HankelTransform

/-!
# Multiplication and Convolution of Functions with Circle Impulses

This module formalizes Section IV ("Additional Formulas") of Brad Osgood, *A Note on the
Convolution of Circle Impulses* (`arXiv:2105.02997v1`).

For the circle $C = \{x \in \mathbb{R}^2 : \|x\| = R\}$ and a function $f$ on $\mathbb{R}^2$:

1. **Multiplication** (``): defining $f_C(x) = f(R x / \|x\|)$ for
   $x \neq 0$ (`circleRadialEval`), we prove $f \delta_C = f_C \delta_C$ both in the smooth
   multiplier formulation `Distribution.smulLeftCLM` (via a smooth radial annulus cutoff around
   $C$) and directly as `Distribution.ofFun` against `circleMeasure 0 R`, together with the radial
   specialization $f \delta_C = \tilde{f}(R) \delta_C$.
2. **Convolution** (``): defining $(f * \delta_C)(x) = \int_C f(x - y)\,ds(y)$
   (`convCircleImpulseFun`), we prove the coordinate integral formula
   $(f * \delta_C)(x_1, x_2) = \int_0^{2\pi} f(x_1 + R\cos\theta, x_2 + R\sin\theta)\,R\,d\theta$,
   the circle-average and local-dependence ("locally radializing") characterizations on
   `Metric.sphere x₀ R`, continuity and radial preservation, the distributional Fubini pairing
   formula against test functions, and an explicit quadratic mean-value witness on `f(x) = ‖x‖^2`.

## Main declarations

* `Papers.arxiv_2105_02997.circleRadialEval`,
  `Papers.arxiv_2105_02997.circleRadialEval_eq_div_norm`,
  `Papers.arxiv_2105_02997.smul_radialProj_mem_sphere`,
  `Papers.arxiv_2105_02997.circleRadialEvalCutoff`,
  `Papers.arxiv_2105_02997.smulLeftCLM_circleImpulse_zero_eq_circleRadialEvalCutoff`,
  `Papers.arxiv_2105_02997.ofFun_circleMeasure_eq_circleRadialEval`,
  `Papers.arxiv_2105_02997.ofFun_circleMeasure_zero_of_isRadialFun`,
  `Papers.arxiv_2105_02997.smulLeftCLM_circleImpulse_zero_of_isRadialFun`:
  multiplication identities $f \delta_C = f_C \delta_C$ (``) and radial
  specialization $f \delta_C = \tilde{f}(R) \delta_C$.
* `Papers.arxiv_2105_02997.convCircleImpulseFun`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_eq_intervalIntegral`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_eq_intervalIntegral`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_eq_coord`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_eq_integral_circleMeasure`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_congrOn_sphere`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_circleAverage`,
  `Papers.arxiv_2105_02997.continuous_convCircleImpulseFun`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_zero_isRadialFun`,
  `Papers.arxiv_2105_02997.integral_testFun_mul_convCircleImpulseFun`,
  `Papers.arxiv_2105_02997.ofFun_convCircleImpulseFun_apply`,
  `Papers.arxiv_2105_02997.convCircleImpulseFun_norm_sq`:
  convolution formula (``), circle-average and local sphere dependence, Fubini
  distributional pairing, and quadratic mean-value witness.

## Source correspondence

* `circle_convolution.tex` Section IV (``):
  `circleRadialEval`, `circleRadialEvalCutoff`, `ofFun_circleMeasure_eq_circleRadialEval`,
  `smulLeftCLM_circleImpulse_zero_eq_circleRadialEvalCutoff`,
  `smulLeftCLM_circleImpulse_zero_of_isRadialFun`.
* `circle_convolution.tex` Section IV (``):
  `convCircleImpulseFun`, `convCircleImpulseFun_zero_eq_intervalIntegral`,
  `convCircleImpulseFun_zero_eq_coord`, `convCircleImpulseFun_zero_eq_integral_circleMeasure`,
  `convCircleImpulseFun_zero_congrOn_sphere`, `convCircleImpulseFun_zero_circleAverage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Real Topology

private lemma two_pi_pos_ops : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero_ops : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos_ops.ne'

/-! ### Multiplication with a circle impulse (``) -/

/-- Radial sphere projection extension $f_C(x) = f(R x / \|x\|)$ (equal to `f 0` at `x = 0` and to
`f ((R / ‖x‖) • x)` for `x ≠ 0`). -/
def circleRadialEval {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : F :=
  f (R • radialProj x)

/-- Unfolding identity for `circleRadialEval`. -/
theorem circleRadialEval_def {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    circleRadialEval f R x = f (R • radialProj x) := by
  rw [circleRadialEval]

/-- Pointwise formula `circleRadialEval f R x = f ((R / ‖x‖) • x)`. -/
theorem circleRadialEval_eq_div_norm {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    circleRadialEval f R x = f ((R / ‖x‖) • x) := by
  have hrad : radialProj x = ‖x‖⁻¹ • x := rfl
  rw [circleRadialEval_def, hrad, smul_smul, div_eq_mul_inv]

/-- For `x ≠ 0` and `0 ≤ R`, the radial projection `R • radialProj x` lies on
`Metric.sphere 0 R`. -/
theorem smul_radialProj_mem_sphere {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    R • radialProj x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  have h1 : ‖radialProj x‖ = 1 := by
    simpa [Metric.mem_sphere] using radialProj_mem_sphere hx
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR, h1, mul_one]

/-- On the circle `‖x‖ = R` (`R > 0`), `circleRadialEval f R` agrees pointwise with `f`. -/
theorem circleRadialEval_of_mem_sphere {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) :
    circleRadialEval f R x = f x := by
  have hnorm : ‖x‖ = R := by simpa [Metric.mem_sphere] using hx
  rw [circleRadialEval_eq_div_norm f R x, hnorm, div_self hR.ne', one_smul]

/-- Smoothly cut-off version of `circleRadialEval f R` matching $f_C$ on the annulus
$3R/4 \le \|x\| \le 5R/4$ (hence on `Metric.sphere 0 R`) and vanishing inside $\|x\| \le R/2$
so that it remains $C^\infty$ across the origin. -/
def circleRadialEvalCutoff (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sphereCutoff (EuclideanSpace ℝ (Fin 2)) (R⁻¹ • x) * circleRadialEval f R x

/-- Unfolding identity for `circleRadialEvalCutoff`. -/
theorem circleRadialEvalCutoff_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    circleRadialEvalCutoff f R x =
      sphereCutoff (EuclideanSpace ℝ (Fin 2)) (R⁻¹ • x) * circleRadialEval f R x := by
  rw [circleRadialEvalCutoff]

/-- For `R > 0` and smooth `f`, `circleRadialEvalCutoff f R` is `C^∞` on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_circleRadialEvalCutoff {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (circleRadialEvalCutoff f R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hfun : circleRadialEvalCutoff f R =
      fun y ↦ sphereCutoff (EuclideanSpace ℝ (Fin 2)) (R⁻¹ • y) * circleRadialEval f R y :=
    funext (circleRadialEvalCutoff_def f R)
  rw [hfun]
  rcases lt_or_ge ‖x‖ (R / 2) with hlt | hge
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
    have hnorm_sc : ‖R⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
      linarith [show y ∈ {z : EuclideanSpace ℝ (Fin 2) | ‖z‖ < R / 2} from hy]
    rw [sphereCutoff_eq_zero_of_norm_le hnorm_sc, zero_mul]
  · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hsc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹ • y) x :=
      (contDiffAt_const (c := R⁻¹)).smul contDiffAt_id
    have hcut : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ sphereCutoff (EuclideanSpace ℝ (Fin 2)) (R⁻¹ • y)) x :=
      (contDiff_sphereCutoff (E := EuclideanSpace ℝ (Fin 2))).contDiffAt.comp x hsc
    have hrad : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ R • radialProj y) x :=
      (contDiffAt_const (c := R)).smul (contDiffOn_radialProj.contDiffAt
        (isOpen_compl_singleton.mem_nhds hx_ne))
    exact hcut.mul (hf.contDiffAt.comp x hrad)

/-- On the circle `‖x‖ = R` (`R > 0`), `circleRadialEvalCutoff f R` equals both
`circleRadialEval f R x` and `f x`. -/
theorem circleRadialEvalCutoff_of_mem_sphere (f : EuclideanSpace ℝ (Fin 2) → ℝ) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) :
    circleRadialEvalCutoff f R x = circleRadialEval f R x := by
  have hnorm : ‖x‖ = R := by simpa [Metric.mem_sphere] using hx
  have hnorm_sc : ‖R⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hnorm, inv_mul_cancel₀ hR.ne']
  rw [circleRadialEvalCutoff_def, sphereCutoff_eq_one_of_norm_eq_one hnorm_sc, one_mul]

/-- Two smooth multipliers agreeing pointwise on the circle `Metric.sphere b R` give the same
product distribution with `circleImpulse b R`. -/
theorem smulLeftCLM_circleImpulse_eq_of_eqOn {b : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hfg : Set.EqOn f g (Metric.sphere b R)) :
    Distribution.smulLeftCLM hf (circleImpulse b R) =
      Distribution.smulLeftCLM hg (circleImpulse b R) := by
  ext φ
  simp only [Distribution.smulLeftCLM_apply, circleImpulse_apply]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
  rw [TestFunction.smulLeftCLM_apply, TestFunction.smulLeftCLM_apply, hfg hx]

/-- Multiplication identity (``) in the smooth multiplier calculus
`Distribution.smulLeftCLM`: for `R > 0` and smooth `f`,
`f • δ_C = (circleRadialEvalCutoff f R) • δ_C`. -/
theorem smulLeftCLM_circleImpulse_zero_eq_circleRadialEvalCutoff
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 < R) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Distribution.smulLeftCLM hf (circleImpulse 0 R) =
      Distribution.smulLeftCLM (contDiff_circleRadialEvalCutoff hR hf) (circleImpulse 0 R) :=
  smulLeftCLM_circleImpulse_eq_of_eqOn hf (contDiff_circleRadialEvalCutoff hR hf) fun x hx ↦ by
    rw [circleRadialEvalCutoff_of_mem_sphere f hR hx, circleRadialEval_of_mem_sphere f hR hx]

/-- Smooth multiplier `Distribution.smulLeftCLM hf (circleImpulse b R)` coincides with the density
distribution `Distribution.ofFun ⊤ f (circleMeasure b R) ⊤`. -/
theorem smulLeftCLM_circleImpulse_eq_ofFun (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Distribution.smulLeftCLM hf (circleImpulse b R) =
      Distribution.ofFun ⊤ f (circleMeasure b R) ⊤ := by
  have hfin := isFiniteMeasure_circleMeasure b R
  have hloc : LocallyIntegrableOn f ⊤ (circleMeasure b R) :=
    hf.continuous.locallyIntegrable.locallyIntegrableOn _
  ext φ
  rw [Distribution.smulLeftCLM_apply, circleImpulse_apply, ← circleMeasure_def,
    Distribution.ofFun_apply hloc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TestFunction.smulLeftCLM_apply, smul_eq_mul, smul_eq_mul, mul_comm (f x) (φ x)]

/-- Direct measure-density form of `` ($f \delta_C = f_C \delta_C$):
for `R > 0`, `Distribution.ofFun ⊤ f (circleMeasure 0 R) ⊤` equals
`Distribution.ofFun ⊤ (circleRadialEval f R) (circleMeasure 0 R) ⊤` without smoothness hypotheses
on `f`. -/
theorem ofFun_circleMeasure_eq_circleRadialEval (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    {R : ℝ} (hR : 0 < R) :
    Distribution.ofFun ⊤ f (circleMeasure 0 R) ⊤ =
      Distribution.ofFun ⊤ (circleRadialEval f R) (circleMeasure 0 R) ⊤ := by
  refine Distribution.ofFun_congr_ae ?_
  rw [Opens.coe_top, Measure.restrict_univ, circleMeasure_def]
  exact ae_restrict_of_forall_mem Metric.isClosed_sphere.measurableSet fun x hx ↦
    (circleRadialEval_of_mem_sphere f hR hx).symm

/-- Radial specialization of ``: if `f` is radial (`IsRadialFun f`), then for
`0 ≤ R`, $f \delta_C = \tilde{f}(R) \delta_C$ without smoothness or continuity hypotheses on `f`. -/
theorem ofFun_circleMeasure_zero_of_isRadialFun {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_rad : IsRadialFun f) {R : ℝ} (hR : 0 ≤ R) :
    Distribution.ofFun ⊤ f (circleMeasure 0 R) ⊤ =
      polarPullback f R 0 • circleImpulse 0 R := by
  refine (Distribution.ofFun_congr_ae
    (f' := polarPullback f R 0 • (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ?_).trans ?_
  · rw [Opens.coe_top, Measure.restrict_univ, circleMeasure_def]
    refine ae_restrict_of_forall_mem Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
    have hnorm : ‖x‖ = R := by simpa [Metric.mem_sphere] using hx
    have hnorm_p : ‖polarVec2D R 0‖ = R := norm_polarVec2D_of_nonneg hR 0
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, polarPullback_apply]
    exact isRadialFun_iff_norm_eq.1 hf_rad x (polarVec2D R 0) (hnorm.trans hnorm_p.symm)
  · rw [Distribution.ofFun_smul, ← circleImpulse_def]

/-- Smooth radial specialization of ``: if `f` is `C^∞` and radial, then
`Distribution.smulLeftCLM hf (circleImpulse 0 R) = polarPullback f R 0 • circleImpulse 0 R`. -/
theorem smulLeftCLM_circleImpulse_zero_of_isRadialFun {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_rad : IsRadialFun f) {R : ℝ} (hR : 0 ≤ R) :
    Distribution.smulLeftCLM hf (circleImpulse 0 R) =
      polarPullback f R 0 • circleImpulse 0 R := by
  rw [smulLeftCLM_circleImpulse_eq_ofFun 0 R hf,
    ofFun_circleMeasure_zero_of_isRadialFun hf_rad hR]

/-! ### Convolution of a function with a circle impulse (``) -/

/-- Pointwise convolution $(f * \delta_C)(x) = \int_C f(x - y)\,ds(y)$ of a function `f` with the
circle impulse on $C = \{y : \|y - b\| = R\}$. -/
def convCircleImpulseFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : F :=
  ∫ y, f (x - y) ∂(circleMeasure b R)

/-- Unfolding identity for `convCircleImpulseFun`. -/
theorem convCircleImpulseFun_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    convCircleImpulseFun f b R x = ∫ y, f (x - y) ∂(circleMeasure b R) := by
  rw [convCircleImpulseFun]

/-- Polar-angle formula for convolution with a general circle impulse on `‖y - b‖ = R`
(`R > 0`, `Continuous f`):
$(f * \delta_C)(x) = R \cdot \int_0^{2\pi} f((x - b) + (R\cos\theta, R\sin\theta))\,d\theta$. -/
theorem convCircleImpulseFun_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} (hf : Continuous f)
    (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    convCircleImpulseFun f b R x =
      R • ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((x - b) + polarVec2D R θ) := by
  have hfin := isFiniteMeasure_circleMeasure 0 R
  rw [convCircleImpulseFun_def, ← circleMeasure_map_add b R,
    integral_map (f := fun y ↦ f (x - y)) (by fun_prop)
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  have hsub : (∫ y, f (x - (y + b)) ∂(circleMeasure 0 R)) =
      ∫ y, f ((x - b) + y) ∂(circleMeasure 0 R) := by
    conv_lhs =>
      rw [← circleMeasure_map_neg R,
        integral_map (f := fun y ↦ f (x - (y + b))) continuous_neg.measurable.aemeasurable
          (hf.comp (continuous_const.sub
            (continuous_id.add continuous_const))).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 1
    abel
  rw [hsub]
  have heq := integral_circleMeasure 0 hR (f := fun y ↦ f ((x - b) + y))
    (hf.comp (continuous_const.add continuous_id))
  simpa only [zero_add] using heq

/-- Polar-angle formula (``) for an origin-centered circle `‖y‖ = R` (`R > 0`):
$(f * \delta_C)(x) = R \cdot \int_0^{2\pi} f(x + (R\cos\theta, R\sin\theta))\,d\theta$. -/
theorem convCircleImpulseFun_zero_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} (hf : Continuous f)
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    convCircleImpulseFun f 0 R x =
      R • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x + polarVec2D R θ) := by
  simpa only [sub_zero] using convCircleImpulseFun_eq_intervalIntegral hf 0 hR x

/-- Explicit Cartesian coordinate form of ``:
$(f * \delta_C)(x_1, x_2) = \int_0^{2\pi} f(x_1 + R\cos\theta, x_2 + R\sin\theta)\,R\,d\theta$. -/
theorem convCircleImpulseFun_zero_eq_coord {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    {R : ℝ} (hR : 0 < R) (x₁ x₂ : ℝ) :
    convCircleImpulseFun f 0 R (WithLp.toLp 2 ![x₁, x₂]) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (WithLp.toLp 2 ![x₁ + R * Real.cos θ, x₂ + R * Real.sin θ]) * R := by
  rw [convCircleImpulseFun_zero_eq_intervalIntegral hf hR, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hvec : WithLp.toLp 2 ![x₁, x₂] + polarVec2D R θ =
      WithLp.toLp 2 ![x₁ + R * Real.cos θ, x₂ + R * Real.sin θ] := by
    ext i; fin_cases i <;> simp [polarVec2D_apply_zero, polarVec2D_apply_one]
  rw [hvec, mul_comm R]

/-- Circle-integral identity: for an origin-centered circle `‖y‖ = R`, `(f * \delta_C)(x₀)`
equals the arclength integral of `f` over the translated circle `Metric.sphere x₀ R`. -/
theorem convCircleImpulseFun_zero_eq_integral_circleMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 2) → F) (R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    convCircleImpulseFun f 0 R x₀ = ∫ z, f z ∂(circleMeasure x₀ R) := by
  have hadd : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + x₀) = ⇑(Homeomorph.addRight x₀) := rfl
  have hneg : (Neg.neg : EuclideanSpace ℝ (Fin 2) → _) =
      ⇑(Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) := rfl
  rw [convCircleImpulseFun_def, ← circleMeasure_map_add x₀ R, hadd,
    (Homeomorph.addRight x₀).measurableEmbedding.integral_map f]
  conv_lhs =>
    rw [← circleMeasure_map_neg R, hneg,
      (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding.integral_map
        (fun y ↦ f (x₀ - y))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change f (x₀ - (-y)) = f (y + x₀)
  congr 1
  abel

/-- Local dependence ("locally radializing"): `(f * \delta_C)(x₀)` depends only on the values of
`f` on the circle `Metric.sphere x₀ R`. -/
theorem convCircleImpulseFun_zero_congrOn_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : EuclideanSpace ℝ (Fin 2) → F}
    (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (hfg : Set.EqOn f g (Metric.sphere x₀ R)) :
    convCircleImpulseFun f 0 R x₀ = convCircleImpulseFun g 0 R x₀ := by
  rw [convCircleImpulseFun_zero_eq_integral_circleMeasure f R x₀,
    convCircleImpulseFun_zero_eq_integral_circleMeasure g R x₀,
    circleMeasure_def]
  exact setIntegral_congr_fun Metric.isClosed_sphere.measurableSet hfg

/-- Normalized circle average: for `R > 0`, dividing `(f * \delta_C)(x₀)` by the circle
circumference `2π R` gives the arclength average of `f` on `Metric.sphere x₀ R`. -/
theorem convCircleImpulseFun_zero_circleAverage {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin 2) → F)
    {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.pi * R)⁻¹ • convCircleImpulseFun f 0 R x₀ =
      ⨍ z, f z ∂(circleMeasure x₀ R) := by
  rw [convCircleImpulseFun_zero_eq_integral_circleMeasure f R x₀, MeasureTheory.average_eq,
    circleMeasure_real_univ x₀ hR.le]

/-- Convolution with an origin-centered circle impulse preserves radial symmetry. -/
theorem convCircleImpulseFun_zero_isRadialFun {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} (hf_rad : IsRadialFun f) (R : ℝ) :
    IsRadialFun (convCircleImpulseFun f 0 R) := by
  rw [isRadialFun_def]
  intro A x
  rw [convCircleImpulseFun_def, convCircleImpulseFun_def]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    A.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e (circleMeasure 0 R) (circleMeasure 0 R) :=
    ⟨A.continuous.measurable, circleMeasure_map_linearIsometryEquiv A R⟩
  rw [← he_mp.integral_comp' (fun y ↦ f (A x - y))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change f (A x - A y) = f (x - y)
  rw [← map_sub A x y, (isRadialFun_def f).1 hf_rad A (x - y)]

/-- For continuous `f`, `(f * δ_C)` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_convCircleImpulseFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : Continuous f)
    (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Continuous (convCircleImpulseFun f b R) := by
  rcases le_or_gt R 0 with hR | hR
  · have hmeas0 : circleMeasure b R = 0 := by
      rcases eq_or_lt_of_le hR with rfl | hRneg
      · exact Measure.measure_univ_eq_zero.mp (by rw [circleMeasure_univ b le_rfl]; simp)
      · rw [circleMeasure_def, Metric.sphere_eq_empty_of_neg hRneg, Measure.restrict_empty]
    have hfun : convCircleImpulseFun f b R = 0 := by
      ext x
      rw [convCircleImpulseFun_def, hmeas0]
      simp
    rw [hfun]
    exact continuous_zero
  · have hfun : convCircleImpulseFun f b R =
        fun x ↦ R • ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((x - b) + polarVec2D R θ) :=
      funext (convCircleImpulseFun_eq_intervalIntegral hf b hR)
    rw [hfun]
    refine continuous_const.smul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x θ ↦ f ((x - b) + polarVec2D R θ)) ?_ 0 (2 * Real.pi)
    exact hf.comp ((continuous_fst.sub continuous_const).add
      ((continuous_polarVec2D_right R).comp continuous_snd))

private lemma circleMeasure_map_neg_shift (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (circleMeasure b R).map Neg.neg = circleMeasure (-b) R := by
  rw [← circleMeasure_map_add b R, Measure.map_map continuous_neg.measurable (by fun_prop)]
  have hcomp : Neg.neg ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + b) =
      (· + (-b)) ∘ Neg.neg := by
    ext x
    simp [add_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) continuous_neg.measurable, circleMeasure_map_neg R,
    circleMeasure_map_add (-b) R]

private lemma integrable_prod_circleMeasure_of_compact (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ) (hg_cont : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hsupp : ∀ x y, y ∈ Metric.sphere b R → x ∉ K → g (x, y) = 0) :
    Integrable g (volume.prod (circleMeasure b R)) := by
  have hfin := isFiniteMeasure_circleMeasure b R
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere b R
  have hS : IsCompact S := isCompact_sphere b R
  have hKS_compact : IsCompact (K ×ˢ S) := hK.prod hS
  have hint_on : IntegrableOn g (K ×ˢ S) (volume.prod (circleMeasure b R)) :=
    hg_cont.continuousOn.integrableOn_compact hKS_compact
  have hint_ind : Integrable ((K ×ˢ S).indicator g) (volume.prod (circleMeasure b R)) :=
    (integrable_indicator_iff hKS_compact.measurableSet).2 hint_on
  refine hint_ind.congr ?_
  have hnull : (volume.prod (circleMeasure b R))
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Sᶜ) = 0 := by
    rw [Measure.prod_prod]
    have hc : circleMeasure b R Sᶜ = 0 := by
      rw [circleMeasure_def, Measure.restrict_apply Metric.isClosed_sphere.measurableSet.compl]
      simp
    rw [hc, mul_zero]
  refine ae_iff.2 (measure_mono_null (fun p hp ↦ ?_) hnull)
  simp only [Set.mem_ofPred_eq] at hp
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, true_and]
  intro hpS
  by_cases hpK : p.1 ∈ K
  · simp [Set.mem_prod, hpK, hpS] at hp
  · have hg0 : g p = 0 := hsupp p.1 p.2 hpS hpK
    simp [Set.mem_prod, hpK, hg0] at hp

/-- Distributional Fubini pairing identity for convolution with a circle impulse: for continuous
`f` and test function `φ`,
`∫ x, φ x * (f * δ_{C_{b, R}})(x) = ∫ x, f x * (φ * δ_{C_{-b, R}})(x)`. -/
theorem integral_testFun_mul_convCircleImpulseFun {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫ x, φ x * convCircleImpulseFun f b R x =
      ∫ x, f x * convCircleImpulseFun φ (-b) R x := by
  have hfin := isFiniteMeasure_circleMeasure b R
  let K : Set (EuclideanSpace ℝ (Fin 2)) := tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere b R
  have hS : IsCompact S := isCompact_sphere b R
  have hg1 : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 2) ↦ φ x * f (x - y))
      (volume.prod (circleMeasure b R)) := by
    refine integrable_prod_circleMeasure_of_compact b R _ ?_ hK fun x y _ hxK ↦ ?_
    · exact (φ.continuous.comp continuous_fst).mul
        (hf.comp (continuous_fst.sub continuous_snd))
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := (fun p : _ × _ ↦ p.1 - p.2) '' (K ×ˢ S)
  have hK₂ : IsCompact K₂ := (hK.prod hS).image (continuous_fst.sub continuous_snd)
  have hg2 : Integrable (Function.uncurry fun z y : EuclideanSpace ℝ (Fin 2) ↦ f z * φ (z + y))
      (volume.prod (circleMeasure b R)) := by
    refine integrable_prod_circleMeasure_of_compact b R _ ?_ hK₂ fun z y hyS hzK₂ ↦ ?_
    · exact (hf.comp continuous_fst).mul
        (φ.continuous.comp (continuous_fst.add continuous_snd))
    · have hnot : z + y ∉ K := fun hmem ↦ hzK₂ ⟨(z + y, y), ⟨hmem, hyS⟩, by simp⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
  calc
    ∫ x, φ x * convCircleImpulseFun f b R x
      = ∫ x, ∫ y, φ x * f (x - y) ∂(circleMeasure b R) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [convCircleImpulseFun_def, ← integral_const_mul]
    _ = ∫ y, ∫ x, φ x * f (x - y) ∂volume ∂(circleMeasure b R) := integral_integral_swap hg1
    _ = ∫ y, ∫ z, f z * φ (z + y) ∂volume ∂(circleMeasure b R) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [← integral_add_right_eq_self (fun z ↦ f z * φ (z + y)) (-y)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp [sub_eq_add_neg, mul_comm]
    _ = ∫ z, ∫ y, f z * φ (z + y) ∂(circleMeasure b R) :=
          (integral_integral_swap hg2).symm
    _ = ∫ z, f z * convCircleImpulseFun φ (-b) R z := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [integral_const_mul]
          congr 1
          conv_rhs =>
            rw [convCircleImpulseFun_def, ← circleMeasure_map_neg_shift b R,
              integral_map (f := fun y ↦ φ (z - y)) continuous_neg.measurable.aemeasurable
                (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp [sub_neg_eq_add]

/-- Distributional pairing formula for `convCircleImpulseFun f b R`: for continuous `f`, pairing
`Distribution.ofFun ⊤ (convCircleImpulseFun f b R) volume ⊤` with a test function `φ` transfers
the convolution onto `φ`. -/
theorem ofFun_convCircleImpulseFun_apply {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Distribution.ofFun ⊤ (convCircleImpulseFun f b R) volume ⊤ φ =
      ∫ x, f x * convCircleImpulseFun φ (-b) R x := by
  have hloc : LocallyIntegrableOn (convCircleImpulseFun f b R) ⊤ volume :=
    (continuous_convCircleImpulseFun hf b R).locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.ofFun_apply hloc]
  simpa only [smul_eq_mul] using integral_testFun_mul_convCircleImpulseFun hf b R φ

/-- Explicit mean-value evaluation on $f(x) = \|x\|^2$:
$((\|\cdot\|^2) * \delta_{C_{0, R}})(x) = 2\pi R (\|x\|^2 + R^2)$ for $0 \le R$. -/
theorem convCircleImpulseFun_norm_sq {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 2)) :
    convCircleImpulseFun (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 R x =
      (2 * Real.pi * R) * (‖x‖ ^ 2 + R ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hmeas0 : circleMeasure 0 0 = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [circleMeasure_univ 0 le_rfl]; simp)
    simp [convCircleImpulseFun_def, hmeas0]
  · rw [convCircleImpulseFun_zero_eq_intervalIntegral (by fun_prop) hR_pos, smul_eq_mul]
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖x + polarVec2D R θ‖ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((‖x‖ ^ 2 + R ^ 2) + (2 * R * x 0) * Real.cos θ + (2 * R * x 1) * Real.sin θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [norm_add_sq_real, norm_polarVec2D_of_nonneg hR_pos.le, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [polarVec2D_apply_zero, polarVec2D_apply_one]
      ring
    have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ (2 * R * x 0) * Real.cos θ)
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ (2 * R * x 1) * Real.sin θ)
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ‖x‖ ^ 2 + R ^ 2)
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    rw [hcongr, intervalIntegral.integral_add (hint_const.add hint_cos) hint_sin,
      intervalIntegral.integral_add hint_const hint_cos,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    simp only [Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero, add_zero,
      Real.cos_two_pi, Real.cos_zero, sub_zero, smul_eq_mul]
    ring

end

end Papers.arxiv_2105_02997
