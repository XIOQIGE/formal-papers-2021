module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Group.Convolution
public import Papers.arxiv_2105_02997.CircleChord
public import Papers.arxiv_2105_02997.CircleFourier
public import Papers.arxiv_2105_02997.CircleImpulse
public import Papers.arxiv_2105_02997.NeumannBessel

import PaperLib.Analysis.Distribution.OneDimDistribution
import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Convolution of Circle Impulses via Fourier–Hankel Analysis and Neumann's Formula

This module formalizes the main theorem (``), the Fourier–Hankel–Neumann–closure
derivation (``, ``), and the Section III.B
explicit example of Brad Osgood, *A Note on the Convolution of Circle Impulses*
(`arXiv:2105.02997v1`).

## Main declarations

* `Papers.arxiv_2105_02997.circleConvMeasure`,
  `Papers.arxiv_2105_02997.circleConvImpulse`,
  `Papers.arxiv_2105_02997.circleConvTempered`,
  `Papers.arxiv_2105_02997.shiftPullback_circleConvImpulse`:
  measure, real-distribution, and tempered-distribution convolutions $\delta_{C_1} * \delta_{C_2}$
  with commutativity and shift reduction to concentric circles (``).
* `Papers.arxiv_2105_02997.circleFourierProduct`,
  `Papers.arxiv_2105_02997.fourier_circleConvTempered_zero`,
  `Papers.arxiv_2105_02997.fourier_circleConvTempered_polarVec2D`:
  product of Fourier/Hankel symbols (``).
* `Papers.arxiv_2105_02997.radialDivTestFunction2D`,
  `Papers.arxiv_2105_02997.circleConvImpulse_radialDivTestFunction2D`,
  `Papers.arxiv_2105_02997.circleConvImpulse_radialDivTestFunction2D_eq_pullbackDiracZero1D`:
  rigorous Section III Fourier–Hankel–Neumann–closure pairing derivation of
  ``.
* `Papers.arxiv_2105_02997.circleConvKernel`,
  `Papers.arxiv_2105_02997.pullbackDiracZero1D_circleChordZeroFun_eval_eq_circleConvKernel`,
  `Papers.arxiv_2105_02997.integrable_circleConvKernel_norm`,
  `Papers.arxiv_2105_02997.integral_circleConvKernel_norm`,
  `Papers.arxiv_2105_02997.circleConvMeasure_zero_eq_withDensity`,
  `Papers.arxiv_2105_02997.circleConvMeasure_eq_withDensity`,
  `Papers.arxiv_2105_02997.circleConvImpulse_eq_ofFun`,
  `Papers.arxiv_2105_02997.circleConvImpulse_apply_eq_zero_of_tsupport_disjoint`,
  `Papers.arxiv_2105_02997.circleConvKernel_two_three`:
  explicit convolution kernel formula (``), global $L^1$ integrability, shifted
  general-center representation, annulus support/vanishing, radiality around $b_1 + b_2$, and
  Section III.B explicit $R_1 = 2, R_2 = 3$ evaluation witness.

## Source correspondence

* `circle_convolution.tex` Section I (``):
  `circleConvKernel`, `circleConvMeasure_eq_withDensity`, `circleConvImpulse_eq_ofFun`,
  `circleConvImpulse_apply_eq_integral`, `circleConvImpulse_apply_eq_zero_of_tsupport_disjoint`,
  `isRadialFun_circleConvKernel`, `circleConvKernel_comm`, `circleConvImpulse_comm`.
* `circle_convolution.tex` Section III (``, ``):
  `circleFourierProduct`, `fourier_circleConvTempered_zero`,
  `fourier_circleConvTempered_polarVec2D`, `radialDivTestFunction2D`,
  `circleConvImpulse_radialDivTestFunction2D`,
  `circleConvImpulse_radialDivTestFunction2D_eq_pullbackDiracZero1D`,
  `pullbackDiracZero1D_circleChordZeroFun_eval_eq_circleConvKernel`.
* `circle_convolution.tex` Section III.B ($R_1 = 2, R_2 = 3$):
  `circleConvKernel_two_three`, `integral_circleConvKernel_two_three`.

## Formalization Notes

See `Papers/arxiv_2105_02997/CircleChord.lean` regarding equal-radii endpoint corners at
$\theta = 0, 2\pi$ in ``.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace NNReal Real
  SchwartzMap Topology

private lemma two_pi_pos_conv : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero_conv : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos_conv.ne'

private lemma two_pi_ne_zero_complex_conv : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-! ### Convolution measure and distributions $\delta_{C_1} * \delta_{C_2}$ -/

/-- Measure convolution `circleMeasure b₁ R₁ ∗ circleMeasure b₂ R₂` of two circle arclength
measures in `EuclideanSpace ℝ (Fin 2)`. -/
def circleConvMeasure (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  circleMeasure b₁ R₁ ∗ circleMeasure b₂ R₂

/-- Unfolding identity for `circleConvMeasure`. -/
theorem circleConvMeasure_def (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvMeasure b₁ R₁ b₂ R₂ = circleMeasure b₁ R₁ ∗ circleMeasure b₂ R₂ := by
  rw [circleConvMeasure]

/-- `circleConvMeasure` is always a finite measure. -/
theorem isFiniteMeasure_circleConvMeasure (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    IsFiniteMeasure (circleConvMeasure b₁ R₁ b₂ R₂) := by
  have h1 := isFiniteMeasure_circleMeasure b₁ R₁
  have h2 := isFiniteMeasure_circleMeasure b₂ R₂
  rw [circleConvMeasure_def]
  exact Measure.finite_of_finite_conv (circleMeasure b₁ R₁) (circleMeasure b₂ R₂)

scoped instance instIsFiniteMeasureCircleConvMeasure (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    IsFiniteMeasure (circleConvMeasure b₁ R₁ b₂ R₂) :=
  isFiniteMeasure_circleConvMeasure b₁ R₁ b₂ R₂

/-- Symmetry of `circleConvMeasure` under exchanging `(b₁, R₁)` and `(b₂, R₂)`. -/
theorem circleConvMeasure_comm (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvMeasure b₁ R₁ b₂ R₂ = circleConvMeasure b₂ R₂ b₁ R₁ := by
  have h1 := isFiniteMeasure_circleMeasure b₁ R₁
  have h2 := isFiniteMeasure_circleMeasure b₂ R₂
  rw [circleConvMeasure_def, circleConvMeasure_def, Measure.conv_comm]

/-- Shifted-convolution reduction for `circleConvMeasure`:
`shiftMeasure (b₁ + b₂) (circleConvMeasure 0 R₁ 0 R₂) = circleConvMeasure b₁ R₁ b₂ R₂`. -/
theorem circleConvMeasure_eq_shift (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    shiftMeasure (b₁ + b₂) (circleConvMeasure 0 R₁ 0 R₂) = circleConvMeasure b₁ R₁ b₂ R₂ := by
  rw [circleConvMeasure_def, circleConvMeasure_def]
  exact shiftMeasure_conv_circleMeasure b₁ b₂ R₁ R₂

/-- Total mass `(circleConvMeasure b₁ R₁ b₂ R₂) Set.univ = ENNReal.ofReal ((2π R₁)(2π R₂))`
for nonnegative radii. -/
@[simp]
theorem circleConvMeasure_univ (b₁ : EuclideanSpace ℝ (Fin 2)) {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 ≤ R₂) :
    circleConvMeasure b₁ R₁ b₂ R₂ Set.univ =
      ENNReal.ofReal ((2 * Real.pi * R₁) * (2 * Real.pi * R₂)) := by
  have h1 := isFiniteMeasure_circleMeasure b₁ R₁
  have h2 := isFiniteMeasure_circleMeasure b₂ R₂
  rw [circleConvMeasure_def, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    circleMeasure_univ b₁ hR₁, circleMeasure_univ b₂ hR₂, ← ENNReal.ofReal_mul (by positivity)]

/-- Real distribution $\delta_{C_1} * \delta_{C_2} \in \mathcal{D}'(\mathbb{R}^2, \mathbb{R})$
induced by `circleConvMeasure b₁ R₁ b₂ R₂`. -/
def circleConvImpulse (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  Distribution.ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (circleConvMeasure b₁ R₁ b₂ R₂) ⊤

/-- Unfolding identity for `circleConvImpulse`. -/
theorem circleConvImpulse_def (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvImpulse b₁ R₁ b₂ R₂ =
      Distribution.ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (circleConvMeasure b₁ R₁ b₂ R₂) ⊤ := by
  rw [circleConvImpulse]

/-- Pairing of `circleConvImpulse` with a real test function `φ`. -/
theorem circleConvImpulse_apply (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    circleConvImpulse b₁ R₁ b₂ R₂ φ = ∫ x, φ x ∂(circleConvMeasure b₁ R₁ b₂ R₂) := by
  have hfin := isFiniteMeasure_circleConvMeasure b₁ R₁ b₂ R₂
  have hloc : LocallyIntegrableOn (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (circleConvMeasure b₁ R₁ b₂ R₂) :=
    (integrableOn_const (hs := measure_ne_top
      (circleConvMeasure b₁ R₁ b₂ R₂) _)).locallyIntegrableOn
  rw [circleConvImpulse_def, Distribution.ofFun_apply hloc]
  simp [smul_eq_mul]

/-- Double-integral pairing of `circleConvImpulse`:
`⟨δ_{C₁} * δ_{C₂}, φ⟩ = ∫_{C₁} ∫_{C₂} φ(x + y) ds(y) ds(x)`. -/
theorem circleConvImpulse_apply_eq_double_integral (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    circleConvImpulse b₁ R₁ b₂ R₂ φ =
      ∫ x, ∫ y, φ (x + y) ∂(circleMeasure b₂ R₂) ∂(circleMeasure b₁ R₁) := by
  have hfin := isFiniteMeasure_circleConvMeasure b₁ R₁ b₂ R₂
  have hint : Integrable (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (circleConvMeasure b₁ R₁ b₂ R₂) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [circleConvImpulse_apply, circleConvMeasure_def]
  exact integral_conv (circleConvMeasure_def b₁ R₁ b₂ R₂ ▸ hint)

/-- Symmetry of `circleConvImpulse` in `C₁` and `C₂`. -/
theorem circleConvImpulse_comm (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvImpulse b₁ R₁ b₂ R₂ = circleConvImpulse b₂ R₂ b₁ R₁ := by
  rw [circleConvImpulse_def, circleConvImpulse_def, circleConvMeasure_comm]

/-- Shifted-convolution reduction (``) on `circleConvImpulse`:
`τ_{b₁ + b₂}^< (δ_{C₀, R₁} * δ_{C₀, R₂}) = δ_{C_{b₁, R₁}} * δ_{C_{b₂, R₂}}`. -/
theorem shiftPullback_circleConvImpulse (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    shiftPullback (b₁ + b₂) (circleConvImpulse 0 R₁ 0 R₂) =
      circleConvImpulse b₁ R₁ b₂ R₂ := by
  ext φ
  have hfin := isFiniteMeasure_circleConvMeasure 0 R₁ 0 R₂
  rw [shiftPullback_apply, circleConvImpulse_apply, circleConvImpulse_apply,
    ← circleConvMeasure_eq_shift b₁ R₁ b₂ R₂, shiftMeasure_def,
    integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [shiftTestFunCLM_apply]

/-- Tempered distribution $\delta_{C_1} * \delta_{C_2} \in \mathcal{S}'(\mathbb{R}^2, \mathbb{C})$
induced by `circleConvMeasure b₁ R₁ b₂ R₂`. -/
def circleConvTempered (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  (circleConvMeasure b₁ R₁ b₂ R₂).toTemperedDistribution

/-- Unfolding identity for `circleConvTempered`. -/
theorem circleConvTempered_def (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvTempered b₁ R₁ b₂ R₂ = (circleConvMeasure b₁ R₁ b₂ R₂).toTemperedDistribution := by
  rw [circleConvTempered]

/-- Evaluation of `circleConvTempered` on a Schwartz test function `ψ`. -/
theorem circleConvTempered_apply (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    circleConvTempered b₁ R₁ b₂ R₂ ψ = ∫ x, ψ x ∂(circleConvMeasure b₁ R₁ b₂ R₂) := by
  rw [circleConvTempered_def,
    Measure.toTemperedDistribution_apply (μ := circleConvMeasure b₁ R₁ b₂ R₂)]

/-- Bridge between `circleConvTempered` and `circleConvImpulse` via
`TemperedDistribution.toDistributionLM`. -/
theorem toDistributionLM_circleConvTempered (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    TemperedDistribution.toDistributionLM (circleConvTempered b₁ R₁ b₂ R₂) =
      Distribution.mapCLM Complex.ofRealCLM (circleConvImpulse b₁ R₁ b₂ R₂) := by
  ext φ
  have hfin := isFiniteMeasure_circleConvMeasure b₁ R₁ b₂ R₂
  rw [TemperedDistribution.toDistributionLM_apply, circleConvTempered_apply,
    Distribution.mapCLM_apply, circleConvImpulse_apply, Complex.ofRealCLM_apply]
  have hcoe : (fun x : EuclideanSpace ℝ (Fin 2) ↦ TestFunction.toSchwartzCLM φ x) =
      fun x ↦ (φ x : ℂ) := by
    ext x
    rw [TestFunction.toSchwartzCLM_apply]
  rw [hcoe, integral_complex_ofReal]

/-- Symmetry of `circleConvTempered` in `C₁` and `C₂`. -/
theorem circleConvTempered_comm (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    circleConvTempered b₁ R₁ b₂ R₂ = circleConvTempered b₂ R₂ b₁ R₁ := by
  ext ψ
  rw [circleConvTempered_apply, circleConvTempered_apply, circleConvMeasure_comm]

/-- Shifted-convolution reduction for `circleConvTempered`. -/
theorem shiftPullbackTempered_circleConvTempered (b₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : ℝ)
    (b₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : ℝ) :
    shiftPullbackTempered (b₁ + b₂) (circleConvTempered 0 R₁ 0 R₂) =
      circleConvTempered b₁ R₁ b₂ R₂ := by
  ext ψ
  have hfin := isFiniteMeasure_circleConvMeasure 0 R₁ 0 R₂
  rw [shiftPullbackTempered_apply, circleConvTempered_apply, circleConvTempered_apply,
    ← circleConvMeasure_eq_shift b₁ R₁ b₂ R₂, shiftMeasure_def,
    integral_map (by fun_prop) ψ.continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

/-! ### Section III: Fourier–Hankel product (``) -/

/-- Product Fourier symbol
`(F δ_{C₁})(ξ) (F δ_{C₂})(ξ) = (2π)^2 R₁ R₂ J_0(2π R₁ ‖ξ‖) J_0(2π R₂ ‖ξ‖)`
(`circleFourierProduct R₁ R₂`). -/
def circleFourierProduct (R₁ R₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  circleFourierSymbol R₁ ξ * circleFourierSymbol R₂ ξ

/-- Unfolding identity for `circleFourierProduct`. -/
theorem circleFourierProduct_def (R₁ R₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleFourierProduct R₁ R₂ ξ = circleFourierSymbol R₁ ξ * circleFourierSymbol R₂ ξ := by
  rw [circleFourierProduct]

/-- Expanded Bessel product formula for `circleFourierProduct`. -/
theorem circleFourierProduct_eq (R₁ R₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleFourierProduct R₁ R₂ ξ =
      (2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₁ * ‖ξ‖) : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₂ * ‖ξ‖) : ℂ) := by
  rw [circleFourierProduct_def, circleFourierSymbol_def, circleFourierSymbol_def]
  ring

/-- `circleFourierProduct R₁ R₂` is radial on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRadialFun_circleFourierProduct (R₁ R₂ : ℝ) :
    IsRadialFun (circleFourierProduct R₁ R₂) := by
  rw [isRadialFun_iff_norm_eq]
  intro ξ η hξ
  simp [circleFourierProduct_def, circleFourierSymbol_def, hξ]

/-- Polar-coordinate evaluation of `circleFourierProduct` (`0 ≤ r`). -/
theorem polarPullback_circleFourierProduct (R₁ R₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPullback (circleFourierProduct R₁ R₂) r θ =
      (2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₁ * r) : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₂ * r) : ℂ) := by
  rw [polarPullback_apply, circleFourierProduct_eq, norm_polarVec2D_of_nonneg hr]

/-- `circleFourierProduct R₁ R₂` has temperate growth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasTemperateGrowth_circleFourierProduct (R₁ R₂ : ℝ) :
    (circleFourierProduct R₁ R₂).HasTemperateGrowth :=
  (hasTemperateGrowth_circleFourierSymbol R₁).mul (hasTemperateGrowth_circleFourierSymbol R₂)

/-- Characteristic function of the concentric circle convolution measure (`0 ≤ R₁`, `0 ≤ R₂`). -/
theorem charFun_circleConvMeasure_zero {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (circleConvMeasure 0 R₁ 0 R₂) ξ =
      (2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
        (Real.besselJ 0 (R₁ * ‖ξ‖) : ℂ) * (Real.besselJ 0 (R₂ * ‖ξ‖) : ℂ) := by
  have h1 := isFiniteMeasure_circleMeasure 0 R₁
  have h2 := isFiniteMeasure_circleMeasure 0 R₂
  rw [circleConvMeasure_def, charFun_conv, charFun_circleMeasure_zero hR₁,
    charFun_circleMeasure_zero hR₂]
  ring

/-- Tempered Fourier transform identity (``) for concentric circles:
`𝓕 (δ_{C_{0, R₁}} * δ_{C_{0, R₂}}) = circleFourierProduct R₁ R₂`. -/
theorem fourier_circleConvTempered_zero {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    𝓕 (circleConvTempered 0 R₁ 0 R₂) =
      (hasTemperateGrowth_circleFourierProduct R₁ R₂).toTemperedDistribution := by
  have hfin := isFiniteMeasure_circleConvMeasure 0 R₁ 0 R₂
  rw [circleConvTempered_def]
  refine fourier_toTemperedDistribution_of_charFun (hasTemperateGrowth_circleFourierProduct R₁ R₂)
    fun ξ ↦ ?_
  rw [charFun_circleConvMeasure_zero hR₁ hR₂, norm_smul, norm_neg,
    Real.norm_of_nonneg two_pi_pos_conv.le, circleFourierProduct_eq,
    show R₁ * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * R₁ * ‖ξ‖ by ring,
    show R₂ * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * R₂ * ‖ξ‖ by ring]

/-- Polar-coordinate Hankel product formula (``): for `0 ≤ r`,
`polarPullback (circleFourierProduct R₁ R₂) r θ =
(2π)^2 R₁ R₂ J_0(2π R₁ r) J_0(2π R₂ r)`. -/
theorem fourier_circleConvTempered_polarVec2D (R₁ R₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPullback (circleFourierProduct R₁ R₂) r θ =
      (2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₁ * r) : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * R₂ * r) : ℂ) :=
  polarPullback_circleFourierProduct R₁ R₂ hr θ

/-! ### Section III: Fourier–Hankel–Neumann–closure pairing (``) -/

/-- Radial test function `x ↦ χ ‖x‖ / (2π ‖x‖)` on `EuclideanSpace ℝ (Fin 2)` induced by a
smooth compactly supported test function `χ` on `(0, ∞)`. -/
def radialDivTestFunction2D
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) where
  toFun x := χ ‖x‖ / (2 * Real.pi * ‖x‖)
  contDiff' := by
    have h0_notMem : (0 : ℝ) ∉ tsupport (χ : ℝ → ℝ) := fun h0 ↦
      lt_irrefl (0 : ℝ) (χ.tsupport_subset h0)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl 0 h0_notMem
    have hχ_zero_of_lt : ∀ {t : ℝ}, t < δ → χ t = 0 := fun {t} ht ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have ht_pos : 0 < t := χ.tsupport_subset hmem
      have hball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht
      exact hδ_ball hball hmem
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have hnhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ∈ 𝓝 0 :=
        Metric.ball_mem_nhds 0 hδ_pos
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy
      have hy_lt : ‖y‖ < δ := by simpa [Metric.mem_ball] using hy
      rw [hχ_zero_of_lt hy_lt, zero_div]
    · have hnorm_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
        contDiffAt_norm ℝ hx
      have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ χ ‖y‖) x :=
        χ.contDiff.contDiffAt.comp x hnorm_smooth
      have hden : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * ‖y‖) x :=
        contDiffAt_const.mul hnorm_smooth
      exact hnum.div hden (mul_ne_zero two_pi_ne_zero_conv (norm_ne_zero_iff.mpr hx))
  hasCompactSupport' := by
    obtain ⟨R, hR⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R' : ℝ := max 0 R
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun x hx ↦ ?_
    have hχ_ne : χ ‖x‖ ≠ 0 := fun h0 ↦ hx (by dsimp only; rw [h0, zero_div])
    have hmem_R : ‖x‖ ∈ Metric.closedBall (0 : ℝ) R :=
      hR (subset_tsupport _ (Function.mem_support.mpr hχ_ne))
    have hle : ‖x‖ ≤ R' := by
      have habs : |‖x‖| ≤ R := by simpa [Metric.mem_closedBall] using hmem_R
      exact (le_abs_self _).trans (habs.trans (le_max_right 0 R))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hle
  tsupport_subset' := Set.subset_univ _

/-- Pointwise evaluation of `radialDivTestFunction2D`. -/
@[simp]
theorem radialDivTestFunction2D_apply
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDivTestFunction2D χ x = χ ‖x‖ / (2 * Real.pi * ‖x‖) := by
  rw [radialDivTestFunction2D]
  rfl

private lemma hankelTransform2Pi_radialDiv2D
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) (r : ℝ) :
    hankelTransform2Pi
        (fun s ↦ TestFunction.toSchwartzCLM (radialDivTestFunction2D χ) (polarVec2D s 0)) r =
      ((∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r) : ℝ) : ℂ) := by
  rw [hankelTransform2Pi_def]
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ),
        TestFunction.toSchwartzCLM (radialDivTestFunction2D χ) (polarVec2D s 0) *
          (Real.besselJ 0 (2 * Real.pi * r * s) : ℂ) * (s : ℂ)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          ((χ s * Real.besselJ 0 (2 * Real.pi * s * r) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    rw [TestFunction.toSchwartzCLM_apply, radialDivTestFunction2D_apply,
      norm_polarVec2D_of_nonneg hs.le,
      show 2 * Real.pi * r * s = 2 * Real.pi * s * r by ring]
    push_cast
    field_simp [two_pi_ne_zero_complex_conv, hs_ne]
  rw [hcongr, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_complex_conv, one_mul,
    integral_complex_ofReal]

private lemma integrable_chordDiv
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ))
    (R₁ R₂ : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ χ (circleChordDist R₁ R₂ θ) / circleChordDist R₁ R₂ θ)
      volume 0 (2 * Real.pi) := by
  have h0_notMem : (0 : ℝ) ∉ tsupport (χ : ℝ → ℝ) := fun h0 ↦
    lt_irrefl (0 : ℝ) (χ.tsupport_subset h0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl 0 h0_notMem
  have hχ_zero_of_lt : ∀ {t : ℝ}, 0 ≤ t → t < δ → χ t = 0 := fun {t} ht0 htδ ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact htδ
    exact hδ_ball hball hmem
  have hcont : Continuous
      (fun θ : ℝ ↦ χ (circleChordDist R₁ R₂ θ) / circleChordDist R₁ R₂ θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    rcases lt_or_ge (circleChordDist R₁ R₂ θ) δ with hlt | hge
    · have hopen : IsOpen {t : ℝ | circleChordDist R₁ R₂ t < δ} :=
        isOpen_lt (continuous_circleChordDist R₁ R₂) continuous_const
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with t ht
      rw [hχ_zero_of_lt (circleChordDist_nonneg R₁ R₂ t) ht, zero_div]
    · have hne : circleChordDist R₁ R₂ θ ≠ 0 := (hδ_pos.trans_le hge).ne'
      exact (χ.continuous.comp (continuous_circleChordDist R₁ R₂)).continuousAt.div
        (continuous_circleChordDist R₁ R₂).continuousAt hne
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

/-- Rigorous Section III Fourier–Hankel–Neumann–closure pairing formula for
``: for `0 < R₁`, `0 < R₂`, and any radial profile
`χ ∈ 𝓓((0, ∞), ℝ)`,
`⟨δ_{C₁} * δ_{C₂}, χ(‖·‖) / (2π ‖·‖)⟩ = R₁ R₂ ∫_0^{2π} χ(Ψ(θ)) / Ψ(θ) dθ`. -/
theorem circleConvImpulse_radialDivTestFunction2D {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    circleConvImpulse 0 R₁ 0 R₂ (radialDivTestFunction2D χ) =
      R₁ * R₂ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        χ (circleChordDist R₁ R₂ θ) / circleChordDist R₁ R₂ θ := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    TestFunction.toSchwartzCLM (radialDivTestFunction2D χ)
  have hrad_ψ : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → ψ x = ψ y := fun x y hxy ↦ by
    simp only [ψ, TestFunction.toSchwartzCLM_apply, radialDivTestFunction2D_apply, hxy]
  have hinv_schwartz : 𝓕 (𝓕⁻ ψ) = ψ := by
    ext ξ
    have hF_int : Integrable (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 ψ).integrable
    have hfn := congrFun (ψ.continuous.fourier_fourierInv_eq ψ.integrable hF_int) ξ
    simpa only [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] using hfn
  have hpair :
      ((circleConvImpulse 0 R₁ 0 R₂ (radialDivTestFunction2D χ) : ℝ) : ℂ) =
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ * circleFourierProduct R₁ R₂ ξ := by
    have h1 :
        ((circleConvImpulse 0 R₁ 0 R₂ (radialDivTestFunction2D χ) : ℝ) : ℂ) =
          circleConvTempered 0 R₁ 0 R₂ ψ := by
      have hc := congrArg (fun T : 𝓓'(_, ℂ) ↦ T (radialDivTestFunction2D χ))
        (toDistributionLM_circleConvTempered 0 R₁ 0 R₂)
      rw [TemperedDistribution.toDistributionLM_apply, Distribution.mapCLM_apply,
        Complex.ofRealCLM_apply] at hc
      exact hc.symm
    rw [h1]
    conv_lhs => rw [← hinv_schwartz]
    rw [← TemperedDistribution.fourier_apply, fourier_circleConvTempered_zero hR₁.le hR₂.le,
      Function.HasTemperateGrowth.toTemperedDistribution_apply (μ := volume)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, SchwartzMap.fourierInv_coe, fourierInv_eq_fourier_of_radial hrad_ψ]
  let J : ℝ → ℝ := fun r ↦ ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)
  have hF_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ = (J ‖ξ‖ : ℂ) := fun ξ ↦ by
    rw [fourier_eq_hankelTransform2Pi ψ.integrable hrad_ψ ξ]
    exact hankelTransform2Pi_radialDiv2D χ ‖ξ‖
  have hint_prod_int : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ * circleFourierProduct R₁ R₂ ξ) volume := by
    refine Integrable.mono'
      ((𝓕 ψ).integrable.norm.const_mul ((2 * Real.pi) ^ 2 * |R₁| * |R₂|))
      (((𝓕 ψ).continuous.mul
        (hasTemperateGrowth_circleFourierProduct R₁ R₂).1.continuous).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    have hF_coe : ‖(𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ‖ = ‖(𝓕 ψ) ξ‖ := by
      rw [← SchwartzMap.fourier_coe]
    have hbound : ‖circleFourierProduct R₁ R₂ ξ‖ ≤ (2 * Real.pi) ^ 2 * |R₁| * |R₂| := by
      rw [circleFourierProduct_eq]
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos Real.pi_pos]
      have hb1 : |Real.besselJ 0 (2 * Real.pi * R₁ * ‖ξ‖)| ≤ 1 := by
        simpa only [Int.cast_zero] using Real.abs_besselJ_int_le_one 0 (2 * Real.pi * R₁ * ‖ξ‖)
      have hb2 : |Real.besselJ 0 (2 * Real.pi * R₂ * ‖ξ‖)| ≤ 1 := by
        simpa only [Int.cast_zero] using Real.abs_besselJ_int_le_one 0 (2 * Real.pi * R₂ * ‖ξ‖)
      calc
        (2 * Real.pi) ^ 2 * |R₁| * |R₂| *
            |Real.besselJ 0 (2 * Real.pi * R₁ * ‖ξ‖)| *
            |Real.besselJ 0 (2 * Real.pi * R₂ * ‖ξ‖)|
          ≤ (2 * Real.pi) ^ 2 * |R₁| * |R₂| * 1 * 1 := by gcongr
        _ = (2 * Real.pi) ^ 2 * |R₁| * |R₂| := by ring
    calc
      ‖(𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ * circleFourierProduct R₁ R₂ ξ‖
        = ‖circleFourierProduct R₁ R₂ ξ‖ * ‖(𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ‖ := by
            rw [norm_mul, mul_comm]
      _ ≤ (2 * Real.pi) ^ 2 * |R₁| * |R₂| * ‖(𝓕 ψ) ξ‖ := by
            rw [hF_coe]
            exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have hpolar :
      (∫ ξ : EuclideanSpace ℝ (Fin 2),
        (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) ξ * circleFourierProduct R₁ R₂ ξ) =
      (((2 * Real.pi) ^ 2 * R₁ * R₂ *
        ∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r)) : ℝ) : ℂ) := by
    rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint_prod_int]
    have hcongr_r :
        (∫ r in Set.Ioi (0 : ℝ),
          r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ) *
              circleFourierProduct R₁ R₂ (polarVec2D r θ)) =
        ∫ r in Set.Ioi (0 : ℝ),
          (((2 * Real.pi) ^ 2 * R₁ * R₂ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (J r * r) *
                Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_nonneg : 0 ≤ r := (Set.mem_Ioi.1 hr).le
      have hconst_θ :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ) *
              circleFourierProduct R₁ R₂ (polarVec2D r θ)) =
          (2 * (Real.pi : ℂ)) *
            ((J r : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
              ((Real.besselJ 0 (2 * Real.pi * R₁ * r) *
                Real.besselJ 0 (2 * Real.pi * R₂ * r) : ℝ) : ℂ))) := by
        have hconst :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (𝓕 (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)) (polarVec2D r θ) *
                circleFourierProduct R₁ R₂ (polarVec2D r θ)) =
            ∫ _ in (0 : ℝ)..(2 * Real.pi),
              ((J r : ℂ) * ((2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
                ((Real.besselJ 0 (2 * Real.pi * R₁ * r) *
                  Real.besselJ 0 (2 * Real.pi * R₂ * r) : ℝ) : ℂ))) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [hF_eq (polarVec2D r θ), norm_polarVec2D_of_nonneg hr_nonneg,
            circleFourierProduct_eq, norm_polarVec2D_of_nonneg hr_nonneg]
          push_cast
          ring
        rw [hconst, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast
        rfl
      rw [hconst_θ, Complex.real_smul]
      norm_cast
      rw [besselJ_zero_two_pi_mul_eq_integral R₁ R₂ r]
      have hint_eq :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.besselJ 0
              (Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) * (2 * Real.pi * r))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r)) :=
        intervalIntegral.integral_congr fun θ _ ↦ by rw [circleChordDist_def]
      rw [hint_eq, intervalIntegral.integral_const_mul]
      field_simp [two_pi_ne_zero_conv]
    rw [hcongr_r, integral_complex_ofReal, integral_const_mul]
  let F : ℝ × ℝ → ℝ := fun p ↦
    (J p.1 * p.1) * Real.besselJ 0 (circleChordDist R₁ R₂ p.2 * (2 * Real.pi * p.1))
  have hF_int : Integrable F
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    have hJr : Integrable (fun r : ℝ ↦ J r * r) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_mul_integral_besselJ_zero_two_pi_closure χ
    have hIoc_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
      ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
    have hb0 : Continuous (Real.besselJ 0) := by
      simpa only [Int.cast_zero] using (Real.contDiff_besselJ_int 0).continuous
    have hmeas_b : Continuous (fun p : ℝ × ℝ ↦
        Real.besselJ 0 (circleChordDist R₁ R₂ p.2 * (2 * Real.pi * p.1))) :=
      hb0.comp (((continuous_circleChordDist R₁ R₂).comp continuous_snd).mul
        (continuous_const.mul continuous_fst))
    refine Integrable.mono' (hJr.norm.comp_fst (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))))
      (hJr.aestronglyMeasurable.comp_fst.mul hmeas_b.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hb_le : |Real.besselJ 0 (circleChordDist R₁ R₂ p.2 * (2 * Real.pi * p.1))| ≤ 1 := by
      simpa only [Int.cast_zero] using
        Real.abs_besselJ_int_le_one 0 (circleChordDist R₁ R₂ p.2 * (2 * Real.pi * p.1))
    exact mul_le_of_le_one_right (abs_nonneg _) hb_le
  have hfub :
      (∫ r in Set.Ioi (0 : ℝ),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in Set.Ioi (0 : ℝ),
          (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r)) := by
    have hrew1 :
        (∫ r in Set.Ioi (0 : ℝ),
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r))) =
        ∫ r, ∫ θ, F (r, θ) ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
          ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      exact intervalIntegral.integral_of_le two_pi_pos_conv.le
    have hrew2 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ r in Set.Ioi (0 : ℝ),
            (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r))) =
        ∫ θ, ∫ r, F (r, θ) ∂(volume.restrict (Set.Ioi (0 : ℝ)))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      rw [intervalIntegral.integral_of_le two_pi_pos_conv.le]
    rw [hrew1, hrew2, integral_integral_swap hF_int]
  have hclosure :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in Set.Ioi (0 : ℝ),
          (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        χ (circleChordDist R₁ R₂ θ) / ((2 * Real.pi) ^ 2 * circleChordDist R₁ R₂ θ) := by
    have hae_two_pi : Set.Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume] Set.Ioc (0 : ℝ) (2 * Real.pi) :=
      Ioo_ae_eq_Ioc
    rw [intervalIntegral.integral_of_le two_pi_pos_conv.le,
      intervalIntegral.integral_of_le two_pi_pos_conv.le,
      ← setIntegral_congr_set hae_two_pi, ← setIntegral_congr_set hae_two_pi]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hΨ_pos : 0 < circleChordDist R₁ R₂ θ := by
      rw [circleChordDist_def, Real.sqrt_pos]
      have h1 : 0 < 1 - Real.cos θ := TauCeti.one_sub_cos_pos hθ.1 hθ.2
      have hmul : 0 < 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
      linarith [sq_nonneg (R₁ - R₂),
        show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
          (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]
    have heq_r :
        (∫ r in Set.Ioi (0 : ℝ),
          (J r * r) * Real.besselJ 0 (circleChordDist R₁ R₂ θ * (2 * Real.pi * r))) =
        ∫ r in Set.Ioi (0 : ℝ),
          (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)) *
            Real.besselJ 0 (2 * Real.pi * circleChordDist R₁ R₂ θ * r) * r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [J]
      rw [show circleChordDist R₁ R₂ θ * (2 * Real.pi * r) =
        2 * Real.pi * circleChordDist R₁ R₂ θ * r by ring]
      ring
    rw [heq_r, integral_besselJ_zero_two_pi_closure χ hΨ_pos]
  rw [hpolar, hfub, hclosure] at hpair
  have hreal := Complex.ofReal_injective hpair
  rw [hreal]
  have hdiv :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        χ (circleChordDist R₁ R₂ θ) / ((2 * Real.pi) ^ 2 * circleChordDist R₁ R₂ θ)) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          χ (circleChordDist R₁ R₂ θ) / circleChordDist R₁ R₂ θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    field_simp [two_pi_ne_zero_conv]
  rw [hdiv]
  have hpi2 : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 two_pi_ne_zero_conv
  field_simp [hpi2]

/-! ### Explicit convolution kernel (``) and measure identity -/

/-- Exact convolution density kernel of two circle impulses (``):
$$\frac{4 R_1 R_2}{\sqrt{(\rho^2 - (R_1 - R_2)^2)((R_1 + R_2)^2 - \rho^2)}}$$
on $|R_1 - R_2| < \rho < R_1 + R_2$, and `0` elsewhere. -/
def circleConvKernel (R₁ R₂ ρ : ℝ) : ℝ :=
  if |R₁ - R₂| < ρ ∧ ρ < R₁ + R₂ then
    4 * R₁ * R₂ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))
  else 0

/-- Unfolding identity for `circleConvKernel`. -/
theorem circleConvKernel_def (R₁ R₂ ρ : ℝ) :
    circleConvKernel R₁ R₂ ρ =
      if |R₁ - R₂| < ρ ∧ ρ < R₁ + R₂ then
        4 * R₁ * R₂ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))
      else 0 := by
  rw [circleConvKernel]

/-- Inside the open annulus `|R₁ - R₂| < ρ < R₁ + R₂`, `circleConvKernel` equals the explicit
algebraic radical formula (``). -/
theorem circleConvKernel_of_mem_Ioo {R₁ R₂ ρ : ℝ} (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    circleConvKernel R₁ R₂ ρ =
      4 * R₁ * R₂ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) := by
  rw [circleConvKernel_def, ite_eq_left ⟨hρ₁, hρ₂⟩]

/-- Outside the open annulus `(|R₁ - R₂|, R₁ + R₂)`, `circleConvKernel` vanishes. -/
theorem circleConvKernel_eq_zero_of_not_mem_Ioo {R₁ R₂ ρ : ℝ}
    (hρ : ¬ (|R₁ - R₂| < ρ ∧ ρ < R₁ + R₂)) :
    circleConvKernel R₁ R₂ ρ = 0 := by
  rw [circleConvKernel_def, ite_eq_right hρ]

/-- Inside the inner disk `ρ < |R₁ - R₂|`, `circleConvKernel` vanishes. -/
theorem circleConvKernel_eq_zero_of_lt_abs_sub {R₁ R₂ ρ : ℝ} (hρ : ρ < |R₁ - R₂|) :
    circleConvKernel R₁ R₂ ρ = 0 :=
  circleConvKernel_eq_zero_of_not_mem_Ioo fun h ↦ not_lt_of_gt hρ h.1

/-- Outside the outer disk `R₁ + R₂ < ρ`, `circleConvKernel` vanishes. -/
theorem circleConvKernel_eq_zero_of_add_lt {R₁ R₂ ρ : ℝ} (hρ : R₁ + R₂ < ρ) :
    circleConvKernel R₁ R₂ ρ = 0 :=
  circleConvKernel_eq_zero_of_not_mem_Ioo fun h ↦ not_lt_of_gt hρ h.2

/-- Symmetry of `circleConvKernel` in `R₁` and `R₂`. -/
theorem circleConvKernel_comm (R₁ R₂ ρ : ℝ) :
    circleConvKernel R₁ R₂ ρ = circleConvKernel R₂ R₁ ρ := by
  rw [circleConvKernel_def, circleConvKernel_def, abs_sub_comm R₁ R₂, add_comm R₁ R₂,
    show (R₁ - R₂) ^ 2 = (R₂ - R₁) ^ 2 by ring, show 4 * R₁ * R₂ = 4 * R₂ * R₁ by ring]

/-- Nonnegativity of `circleConvKernel` for nonnegative radii. -/
theorem circleConvKernel_nonneg {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (ρ : ℝ) :
    0 ≤ circleConvKernel R₁ R₂ ρ := by
  rw [circleConvKernel_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Strict positivity of `circleConvKernel` on the open annulus `|R₁ - R₂| < ρ < R₁ + R₂` for
`R₁, R₂ > 0`. -/
theorem circleConvKernel_pos_of_mem_Ioo {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    0 < circleConvKernel R₁ R₂ ρ := by
  rw [circleConvKernel_of_mem_Ioo hρ₁ hρ₂]
  have hρ_pos : 0 < ρ := (abs_nonneg _).trans_lt hρ₁
  have hsq₁ : (R₁ - R₂) ^ 2 < ρ ^ 2 := by
    rw [← sq_abs (R₁ - R₂)]
    exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hρ_pos])
  have hsq₂ : ρ ^ 2 < (R₁ + R₂) ^ 2 :=
    sq_lt_sq.2 (by rw [abs_of_pos hρ_pos, abs_of_pos (add_pos hR₁ hR₂)]; exact hρ₂)
  have hrad : 0 < (ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2) :=
    mul_pos (sub_pos.2 hsq₁) (sub_pos.2 hsq₂)
  have hsqrt : 0 < Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) :=
    Real.sqrt_pos.2 hrad
  positivity

/-- Measurability of `circleConvKernel R₁ R₂`. -/
theorem measurable_circleConvKernel (R₁ R₂ : ℝ) : Measurable (circleConvKernel R₁ R₂) := by
  have heq : circleConvKernel R₁ R₂ =
      (Set.Ioo |R₁ - R₂| (R₁ + R₂)).indicator
        (fun ρ ↦ 4 * R₁ * R₂ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))) := by
    ext ρ
    simp [Set.indicator_apply, Set.mem_Ioo, circleConvKernel_def]
  rw [heq]
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

/-- Direct evaluation of `(R₁ * R₂ / ρ) * ⟨δ(ρ - Ψ(θ)), φ⟩` on `(0, 2π)` (`` from
``): inside the open annulus `|R₁ - R₂| < ρ < R₁ + R₂`, for any test
function `φ ∈ 𝓓((0, 2π), ℝ)` equal to `1` at the two intersection angles `θ₁, θ₂`,
`(R₁ * R₂ / ρ) * ⟨δ(ρ - Ψ(θ)), φ⟩ = circleConvKernel R₁ R₂ ρ`. -/
theorem pullbackDiracZero1D_circleChordZeroFun_eval_eq_circleConvKernel {R₁ R₂ ρ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂)
    (φ : 𝓓((⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ), ℝ))
    (hφ₁ : φ (circleZeroAngle₁ R₁ R₂ ρ) = 1) (hφ₂ : φ (circleZeroAngle₂ R₁ R₂ ρ) = 1) :
    (R₁ * R₂ / ρ) *
        pullbackDiracZero1D ⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩
          (circleChordZeroFun R₁ R₂ ρ) φ =
      circleConvKernel R₁ R₂ ρ := by
  have hρ_pos : 0 < ρ := (abs_nonneg _).trans_lt hρ₁
  rw [pullbackDiracZero1D_circleChordZeroFun_annulus hR₁ hR₂ hρ₁ hρ₂, circleConvKernel_of_mem_Ioo
    hρ₁ hρ₂]
  simp only [smul_apply, add_apply, Distribution.delta_apply, smul_eq_mul,
    hφ₁, hφ₂]
  field_simp [hρ_pos.ne']
  ring

/-- Inside the open annulus `|R₁ - R₂| < ρ < R₁ + R₂`, there exists a smooth compactly supported
cutoff `φ ∈ 𝓓((0, 2π), ℝ)` equal to `1` at both intersection angles `θ₁` and `θ₂`. -/
theorem exists_testFunction_Ioo_eq_one_at_circleZeroAngles {R₁ R₂ ρ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    ∃ φ : 𝓓((⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ), ℝ),
      φ (circleZeroAngle₁ R₁ R₂ ρ) = 1 ∧ φ (circleZeroAngle₂ R₁ R₂ ρ) = 1 := by
  have hθ₁ := circleZeroAngle₁_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  let θ₁ := circleZeroAngle₁ R₁ R₂ ρ
  let b : ContDiffBump Real.pi :=
    ⟨Real.pi - θ₁ / 2, Real.pi - θ₁ / 4, by linarith [hθ₁.1, hθ₁.2], by linarith [hθ₁.1]⟩
  have hsub : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    rw [b.tsupport_eq]
    intro x hx
    have habs : |x - Real.pi| ≤ Real.pi - θ₁ / 4 := by
      simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
    exact ⟨by linarith [(abs_le.mp habs).1, hθ₁.1], by linarith [(abs_le.mp habs).2, hθ₁.1]⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, hsub⟩, ?_, ?_⟩
  · refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [b, θ₁]
    exact ⟨by linarith [hθ₁.1], by linarith [hθ₁.1, hθ₁.2]⟩
  · refine b.one_of_mem_closedBall ?_
    rw [circleZeroAngle₂_def, Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [b, θ₁]
    exact ⟨by linarith [hθ₁.1, hθ₁.2], by linarith [hθ₁.1]⟩

/-- `circleConvKernel R₁ R₂ ‖·‖` is radial on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRadialFun_circleConvKernel (R₁ R₂ : ℝ) :
    IsRadialFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x‖) := by
  rw [isRadialFun_iff_norm_eq]
  intro x y hxy
  rw [hxy]

private lemma abs_sub_le_add_of_pos {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    |R₁ - R₂| ≤ R₁ + R₂ :=
  abs_le.2 ⟨by linarith, by linarith⟩

/-- Distributional link between `` (evaluated with `pullbackDiracZero1D`)
and the convolution kernel `circleConvKernel`: for `0 < R₁, R₂` and `χ ∈ 𝓓((0, ∞), ℝ)`,
`⟨δ_{C₀, R₁} * δ_{C₀, R₂}, χ(‖·‖) / (2π ‖·‖)⟩ = ∫_0^∞ χ(ρ) circleConvKernel R₁ R₂ ρ dρ`,
where inside `|R₁ - R₂| < ρ < R₁ + R₂` the integrand matches `(R₁ R₂ / ρ) ⟨δ(ρ - Ψ), 1⟩`. -/
theorem circleConvImpulse_radialDivTestFunction2D_eq_pullbackDiracZero1D {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    circleConvImpulse 0 R₁ 0 R₂ (radialDivTestFunction2D χ) =
      ∫ ρ in (|R₁ - R₂|)..(R₁ + R₂), χ ρ * circleConvKernel R₁ R₂ ρ := by
  have h0_notMem : (0 : ℝ) ∉ tsupport (χ : ℝ → ℝ) := fun h0 ↦
    lt_irrefl (0 : ℝ) (χ.tsupport_subset h0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl 0 h0_notMem
  have hχ_zero_of_lt : ∀ {t : ℝ}, 0 ≤ t → t < δ → χ t = 0 := fun {t} ht0 htδ ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact htδ
    exact hδ_ball hball hmem
  let h : ℝ → ℝ := fun t ↦ if 0 < t then χ t / t else 0
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_or_ge t δ with hlt | hge
    · have hopen : IsOpen (Set.Iio δ) := isOpen_Iio
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with s hs
      dsimp only [h]
      split_ifs with hs0
      · rw [hχ_zero_of_lt hs0.le hs, zero_div]
      · rfl
    · have ht_pos : 0 < t := hδ_pos.trans_le hge
      have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
      refine ((χ.continuous.continuousAt.div continuousAt_id ht_pos.ne')).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ht_pos] with s hs
      have hs_pos : 0 < s := hs
      dsimp only [h, Pi.div_apply, id_eq]
      exact ite_eq_left hs_pos
  have hsub := integral_circleChordDist_zero_two_pi hR₁ hR₂ hh_cont
  have hleft :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleChordDist R₁ R₂ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          χ (circleChordDist R₁ R₂ θ) / circleChordDist R₁ R₂ θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]
    split_ifs with hpos
    · rfl
    · have hnonpos : circleChordDist R₁ R₂ θ ≤ 0 := le_of_not_gt hpos
      have h0 : circleChordDist R₁ R₂ θ = 0 :=
        le_antisymm hnonpos (circleChordDist_nonneg R₁ R₂ θ)
      rw [h0, hχ_zero_of_lt le_rfl hδ_pos, zero_div]
  rw [circleConvImpulse_radialDivTestFunction2D hR₁ hR₂ χ, ← hleft, hsub]
  have hae_ann : Set.Ioo |R₁ - R₂| (R₁ + R₂) =ᵐ[volume] Set.Ioc |R₁ - R₂| (R₁ + R₂) :=
    Ioo_ae_eq_Ioc
  rw [intervalIntegral.integral_of_le (abs_sub_le_add_of_pos hR₁ hR₂),
    intervalIntegral.integral_of_le (abs_sub_le_add_of_pos hR₁ hR₂),
    ← setIntegral_congr_set hae_ann, ← setIntegral_congr_set hae_ann]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := (abs_nonneg _).trans_lt hρ.1
  dsimp only [h]
  rw [ite_eq_left hρ_pos, circleConvKernel_of_mem_Ioo hρ.1 hρ.2]
  field_simp [hρ_pos.ne']

/-- Radial `L^1` integrability of `ρ ↦ ρ * circleConvKernel R₁ R₂ ρ` on `(0, ∞)` for
`R₁, R₂ > 0`. -/
theorem integrableOn_mul_circleConvKernel {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    IntegrableOn (fun ρ : ℝ ↦ ρ * circleConvKernel R₁ R₂ ρ) (Set.Ioi (0 : ℝ)) volume := by
  let f : ℝ → ℝ := circleChordDist R₁ R₂
  let f' : ℝ → ℝ := fun θ ↦ R₁ * R₂ * Real.sin θ / f θ
  let g : ℝ → ℝ := fun ρ ↦
    4 * R₁ * R₂ * ρ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))
  have hf_cont : Continuous f := continuous_circleChordDist R₁ R₂
  have hderiv_f : ∀ x ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi),
      HasDerivAt f (f' x) x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    intro θ hθ
    have hθ2 : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have h0 := (hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ 0 hθ2).neg
    have heq_fn : -circleChordZeroFun R₁ R₂ 0 = f := by
      ext t; simp [f, circleChordZeroFun_def]
    rw [heq_fn] at h0
    exact h0.congr_deriv (by simp [f, f', circleChordDist_def]; ring)
  have hf'_nonneg : ∀ x ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi), 0 ≤ f' x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hf0 : 0 ≤ f θ := circleChordDist_nonneg R₁ R₂ θ
    dsimp [f']
    positivity
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ 2 * R₁ * R₂) volume 0 Real.pi :=
    intervalIntegrable_const
  have hae_comp : (fun _ : ℝ ↦ 2 * R₁ * R₂) =ᵐ[volume.restrict (uIoc 0 Real.pi)]
      fun θ ↦ (g ∘ f) θ * f' θ := by
    have hneq : ∀ᵐ θ ∂volume.restrict (uIoc 0 Real.pi), θ ≠ Real.pi :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_uIoc, hneq] with θ hθ_mem hθ_ne
    rw [uIoc_of_le Real.pi_pos.le] at hθ_mem
    have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
    have hθ_2pi : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ_Ioo.1, by linarith [hθ_Ioo.2, Real.pi_pos]⟩
    let ρ := f θ
    have hρ_pos : 0 < ρ := by
      change 0 < circleChordDist R₁ R₂ θ
      rw [circleChordDist_def, Real.sqrt_pos]
      have h1 : 0 < 1 - Real.cos θ := TauCeti.one_sub_cos_pos hθ_2pi.1 hθ_2pi.2
      have hmul : 0 < 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
      linarith [sq_nonneg (R₁ - R₂),
        show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
          (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]
    have hzero : circleChordZeroFun R₁ R₂ ρ θ = 0 := by simp [ρ, f, circleChordZeroFun_def]
    have habs_d := abs_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ_2pi hzero
    have hd_eq : deriv (circleChordZeroFun R₁ R₂ ρ) θ = -f' θ := by
      rw [(hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ ρ hθ_2pi).deriv]
      simp [f, f', circleChordDist_def]; ring
    have hf'_pos : 0 < f' θ := by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
      change 0 < R₁ * R₂ * Real.sin θ / ρ
      positivity
    have hf'_val : f' θ =
        Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) / (2 * ρ) := by
      rwa [hd_eq, abs_neg, abs_of_pos hf'_pos] at habs_d
    have hsqrt_ne : Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hf'_val
      linarith
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    dsimp only [Function.comp_apply]
    change 2 * R₁ * R₂ = g ρ * f' θ
    dsimp only [g]
    rw [hf'_val]
    field_simp [hsqrt_ne, hρ_ne]
    ring
  have hcomp_int : IntervalIntegrable (fun θ ↦ (g ∘ f) θ * f' θ) volume 0 Real.pi :=
    hconst_int.congr_ae hae_comp
  have hg_int : IntervalIntegrable g volume (f 0) (f Real.pi) :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hf_cont.continuousOn
      hderiv_f hf'_nonneg).1 hcomp_int
  have hf0_eq : f 0 = |R₁ - R₂| := circleChordDist_zero R₁ R₂
  have hfpi_eq : f Real.pi = R₁ + R₂ := by
    dsimp only [f]
    rw [circleChordDist_pi, abs_of_pos (add_pos hR₁ hR₂)]
  rw [hf0_eq, hfpi_eq] at hg_int
  have hg_Ioo : IntegrableOn g (Set.Ioo |R₁ - R₂| (R₁ + R₂)) volume :=
    hg_int.1.mono_set Ioo_subset_Ioc_self
  have hind : Integrable ((Set.Ioo |R₁ - R₂| (R₁ + R₂)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hg_Ioo
  refine hind.integrableOn.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioi
  simp only [Set.indicator_apply, Set.mem_Ioo]
  split_ifs with hρ
  · rw [circleConvKernel_of_mem_Ioo hρ.1 hρ.2]
    dsimp only [g]
    ring
  · rw [circleConvKernel_eq_zero_of_not_mem_Ioo hρ, mul_zero]

/-- Global `L^1` integrability of `x ↦ circleConvKernel R₁ R₂ ‖x‖` on `EuclideanSpace ℝ (Fin 2)`
for `0 < R₁` and `0 < R₂`. -/
theorem integrable_circleConvKernel_norm {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x‖) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  have hr : Integrable (fun r : ℝ ↦ r * circleConvKernel R₁ R₂ r)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_mul_circleConvKernel hR₁ hR₂
  have hθ : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (p.1 * circleConvKernel R₁ R₂ p.1) * (1 : ℝ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
    hr.mul_prod hθ
  rw [Measure.prod_restrict] at hprod
  refine hprod.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  change (p.1 * circleConvKernel R₁ R₂ p.1) * 1 =
    p.1 • circleConvKernel R₁ R₂ ‖polarVec2D p.1 p.2‖
  rw [mul_one, smul_eq_mul, norm_polarVec2D_of_nonneg hp.1.le]

/-- Total integral of `circleConvKernel R₁ R₂ ‖·‖` on `EuclideanSpace ℝ (Fin 2)` equals the
product of the two circumferences `(2π R₁)(2π R₂)`. -/
theorem integral_circleConvKernel_norm {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    ∫ x : EuclideanSpace ℝ (Fin 2), circleConvKernel R₁ R₂ ‖x‖ =
      (2 * Real.pi * R₁) * (2 * Real.pi * R₂) := by
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi (integrable_circleConvKernel_norm hR₁ hR₂)]
  have hrad :
      (∫ r in Set.Ioi (0 : ℝ),
        r • ∫ θ in (0 : ℝ)..(2 * Real.pi), circleConvKernel R₁ R₂ ‖polarVec2D r θ‖) =
      (2 * Real.pi) *
        ∫ ρ in (|R₁ - R₂|)..(R₁ + R₂),
          4 * R₁ * R₂ * ρ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) := by
    have hcongr :
        (∫ r in Set.Ioi (0 : ℝ),
          r • ∫ θ in (0 : ℝ)..(2 * Real.pi), circleConvKernel R₁ R₂ ‖polarVec2D r θ‖) =
        (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * circleConvKernel R₁ R₂ r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (Set.mem_Ioi.1 hr).le
      have hc : (∫ θ in (0 : ℝ)..(2 * Real.pi), circleConvKernel R₁ R₂ ‖polarVec2D r θ‖) =
          ∫ _ in (0 : ℝ)..(2 * Real.pi), circleConvKernel R₁ R₂ r := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [norm_polarVec2D_of_nonneg hr0]
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]
      ring
    rw [hcongr]
    congr 1
    have hsplit :
        (∫ r in Set.Ioi (0 : ℝ), r * circleConvKernel R₁ R₂ r) =
          ∫ r in Set.Ioo |R₁ - R₂| (R₁ + R₂), r * circleConvKernel R₁ R₂ r := by
      have hsub : Set.Ioo |R₁ - R₂| (R₁ + R₂) ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ ↦
        (abs_nonneg _).trans_lt hρ.1
      have h1 : (∫ r in Set.Ioi (0 : ℝ), r * circleConvKernel R₁ R₂ r) =
          ∫ r, r * circleConvKernel R₁ R₂ r :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ by
          have hnot : ¬ (|R₁ - R₂| < ρ ∧ ρ < R₁ + R₂) := fun h ↦ hρ (hsub ⟨h.1, h.2⟩)
          rw [circleConvKernel_eq_zero_of_not_mem_Ioo hnot, mul_zero]
      have h2 : (∫ r in Set.Ioo |R₁ - R₂| (R₁ + R₂), r * circleConvKernel R₁ R₂ r) =
          ∫ r, r * circleConvKernel R₁ R₂ r :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ by
          have hnot : ¬ (|R₁ - R₂| < ρ ∧ ρ < R₁ + R₂) := fun h ↦ hρ ⟨h.1, h.2⟩
          rw [circleConvKernel_eq_zero_of_not_mem_Ioo hnot, mul_zero]
      exact h1.trans h2.symm
    have hae_ann : Set.Ioo |R₁ - R₂| (R₁ + R₂) =ᵐ[volume] Set.Ioc |R₁ - R₂| (R₁ + R₂) :=
      Ioo_ae_eq_Ioc
    rw [hsplit, intervalIntegral.integral_of_le (abs_sub_le_add_of_pos hR₁ hR₂),
      ← setIntegral_congr_set hae_ann]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [circleConvKernel_of_mem_Ioo hρ.1 hρ.2]
    ring
  rw [hrad]
  have hsub := integral_circleChordDist_zero_two_pi hR₁ hR₂ (h := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub
  rw [← hsub]
  ring

private lemma charFun_withDensity_circleConvKernel {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun
        (volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖))
        ξ =
      (2 * (Real.pi : ℂ)) ^ 2 * (R₁ : ℂ) * (R₂ : ℂ) *
        (Real.besselJ 0 (R₁ * ‖ξ‖) : ℂ) * (Real.besselJ 0 (R₂ * ‖ξ‖) : ℂ) := by
  let fNN : EuclideanSpace ℝ (Fin 2) → ℝ≥0 := fun x ↦ (circleConvKernel R₁ R₂ ‖x‖).toNNReal
  have hfNN_meas : Measurable fNN :=
    ((measurable_circleConvKernel R₁ R₂).comp continuous_norm.measurable).real_toNNReal
  have hwith :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖)) =
        fun x ↦ (fNN x : ℝ≥0∞) := by
    ext x
    simp only [fNN, ENNReal.ofReal]
  rw [charFun_apply, hwith, integral_withDensity_eq_integral_smul hfNN_meas]
  have hfNN_coe : ∀ x : EuclideanSpace ℝ (Fin 2), (fNN x : ℝ) = circleConvKernel R₁ R₂ ‖x‖ :=
    fun x ↦ Real.coe_toNNReal _ (circleConvKernel_nonneg hR₁.le hR₂.le ‖x‖)
  have hrew_smul :
      (∫ x : EuclideanSpace ℝ (Fin 2), fNN x • Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          (fNN x : ℝ) • Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
  rw [hrew_smul]
  have hint_c : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (fNN x : ℝ) • Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) volume := by
    refine Integrable.mono' (integrable_circleConvKernel_norm hR₁ hR₂)
      ((hfNN_meas.coe_nnreal_real.aestronglyMeasurable).smul (by fun_prop))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, hfNN_coe x,
      abs_of_nonneg (circleConvKernel_nonneg hR₁.le hR₂.le ‖x‖)]
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hint_c]
  have hpolar :
      (∫ r in Set.Ioi (0 : ℝ),
        r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (fNN (polarVec2D r θ) : ℝ) •
            Complex.exp ((⟪polarVec2D r θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) *
        ((∫ ρ in (|R₁ - R₂|)..(R₁ + R₂),
          Real.besselJ 0 (ρ * ‖ξ‖) *
            (4 * R₁ * R₂ * ρ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))) :
          ℝ) : ℂ) := by
    have hcongr_r :
        (∫ r in Set.Ioi (0 : ℝ),
          r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (fNN (polarVec2D r θ) : ℝ) •
              Complex.exp ((⟪polarVec2D r θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) *
          ∫ r in Set.Ioi (0 : ℝ),
            ((r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (Set.mem_Ioi.1 hr).le
      have hθ :
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (fNN (polarVec2D r θ) : ℝ) •
              Complex.exp ((⟪polarVec2D r θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
          (circleConvKernel R₁ R₂ r : ℂ) *
            (2 * (Real.pi : ℂ) * (Real.besselJ 0 (r * ‖ξ‖) : ℂ)) := by
        have hrew :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (fNN (polarVec2D r θ) : ℝ) •
                Complex.exp ((⟪polarVec2D r θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
            (circleConvKernel R₁ R₂ r : ℂ) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (-Complex.I *
                  (((-r * ξ 0) * Real.cos θ + (-r * ξ 1) * Real.sin θ : ℝ) : ℂ)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [hfNN_coe, norm_polarVec2D_of_nonneg hr0, Complex.real_smul]
          congr 1
          have hinner : ⟪polarVec2D r θ, ξ⟫_ℝ =
              (r * ξ 0) * Real.cos θ + (r * ξ 1) * Real.sin θ := by
            rw [PiLp.inner_apply, Fin.sum_univ_two]
            simp [polarVec2D_apply_zero, polarVec2D_apply_one]
            ring
          rw [hinner]
          congr 1
          push_cast
          ring
        rw [hrew, integral_zero_two_pi_exp_cos_sin]
        have hsqrt : Real.sqrt ((-r * ξ 0) ^ 2 + (-r * ξ 1) ^ 2) = r * ‖ξ‖ := by
          rw [show (-r * ξ 0) ^ 2 + (-r * ξ 1) ^ 2 = r ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0, EuclideanSpace.norm_eq,
            Fin.sum_univ_two]
          simp [sq]
        rw [hsqrt]
      rw [hθ, Complex.real_smul]
      push_cast
      ring
    rw [hcongr_r, integral_complex_ofReal]
    congr 2
    have hsplit :
        (∫ r in Set.Ioi (0 : ℝ),
           r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖)) =
        ∫ r in Set.Ioo |R₁ - R₂| (R₁ + R₂),
          r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖) := by
      have hsub : Set.Ioo |R₁ - R₂| (R₁ + R₂) ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ ↦
        (abs_nonneg _).trans_lt hρ.1
      have h1 : (∫ r in Set.Ioi (0 : ℝ),
            r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖)) =
          ∫ r, r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ by
          have hnot : ¬ (|R₁ - R₂| < ρ ∧ ρ < R₁ + R₂) := fun h ↦ hρ (hsub ⟨h.1, h.2⟩)
          rw [circleConvKernel_eq_zero_of_not_mem_Ioo hnot, mul_zero, zero_mul]
      have h2 : (∫ r in Set.Ioo |R₁ - R₂| (R₁ + R₂),
            r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖)) =
          ∫ r, r * circleConvKernel R₁ R₂ r * Real.besselJ 0 (r * ‖ξ‖) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ ↦ by
          have hnot : ¬ (|R₁ - R₂| < ρ ∧ ρ < R₁ + R₂) := fun h ↦ hρ ⟨h.1, h.2⟩
          rw [circleConvKernel_eq_zero_of_not_mem_Ioo hnot, mul_zero, zero_mul]
      exact h1.trans h2.symm
    have hae_ann : Set.Ioo |R₁ - R₂| (R₁ + R₂) =ᵐ[volume] Set.Ioc |R₁ - R₂| (R₁ + R₂) :=
      Ioo_ae_eq_Ioc
    rw [hsplit, intervalIntegral.integral_of_le (abs_sub_le_add_of_pos hR₁ hR₂),
      ← setIntegral_congr_set hae_ann]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    rw [circleConvKernel_of_mem_Ioo hρ.1 hρ.2]
    ring
  rw [hpolar]
  have hb0 : Continuous (Real.besselJ 0) := by
    simpa only [Int.cast_zero] using (Real.contDiff_besselJ_int 0).continuous
  have hJ_cont : Continuous (fun ρ : ℝ ↦ Real.besselJ 0 (ρ * ‖ξ‖)) :=
    hb0.comp (continuous_id.mul continuous_const)
  rw [← integral_circleChordDist_zero_two_pi hR₁ hR₂ hJ_cont]
  have hneu := besselJ_zero_mul_besselJ_zero (R₁ * ‖ξ‖) (R₂ * ‖ξ‖)
  have hθ_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (circleChordDist R₁ R₂ θ * ‖ξ‖)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 0
          (Real.sqrt ((R₁ * ‖ξ‖) ^ 2 + (R₂ * ‖ξ‖) ^ 2 -
            2 * (R₁ * ‖ξ‖) * (R₂ * ‖ξ‖) * Real.cos θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsq :
        (R₁ * ‖ξ‖) ^ 2 + (R₂ * ‖ξ‖) ^ 2 - 2 * (R₁ * ‖ξ‖) * (R₂ * ‖ξ‖) * Real.cos θ =
          (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) * ‖ξ‖ ^ 2 := by ring
    have hnonneg : 0 ≤ R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ := by
      have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
      have hmul : 0 ≤ 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
      linarith [sq_nonneg (R₁ - R₂),
        show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
          (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]
    rw [hsq, Real.sqrt_mul hnonneg, Real.sqrt_sq (norm_nonneg _), circleChordDist_def]
  have hθ_val :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (circleChordDist R₁ R₂ θ * ‖ξ‖)) =
      2 * Real.pi * (Real.besselJ 0 (R₁ * ‖ξ‖) * Real.besselJ 0 (R₂ * ‖ξ‖)) := by
    rw [hθ_eq, hneu]
    field_simp [two_pi_ne_zero_conv]
  rw [hθ_val]
  push_cast
  ring

/-- Main density theorem (``) for concentric circles (`R₁, R₂ > 0`):
`circleConvMeasure 0 R₁ 0 R₂ =
volume.withDensity (fun x ↦ ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖))`. -/
theorem circleConvMeasure_zero_eq_withDensity {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    circleConvMeasure 0 R₁ 0 R₂ =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖)) := by
  let μK := volume.withDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖))
  have hfin_K : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    change (volume.withDensity fun x ↦ ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖)) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := (integrable_circleConvKernel_norm hR₁ hR₂).hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (circleConvKernel_nonneg hR₁.le hR₂.le ‖x‖)]
  have hfin_conv := isFiniteMeasure_circleConvMeasure 0 R₁ 0 R₂
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_circleConvMeasure_zero hR₁.le hR₂.le, charFun_withDensity_circleConvKernel hR₁ hR₂]

private lemma map_add_withDensity_volume (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (hf : Measurable f) (c : EuclideanSpace ℝ (Fin 2)) :
    (volume.withDensity f).map (· + c) = volume.withDensity (fun x ↦ f (x - c)) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hg_shift : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x + c)) := hg.comp (by fun_prop)
  have hf_shift : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x - c)) := hf.comp (by fun_prop)
  rw [lintegral_map hg (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hf hg_shift,
    lintegral_withDensity_eq_lintegral_mul _ hf_shift hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_right_eq_self (fun x ↦ f (x - c) * g x) c]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp

/-- Main density theorem (``) for arbitrary circle centers `b₁, b₂` (`R₁, R₂ > 0`):
`circleConvMeasure b₁ R₁ b₂ R₂ =
volume.withDensity (fun x ↦ ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖))`. -/
theorem circleConvMeasure_eq_withDensity (b₁ : EuclideanSpace ℝ (Fin 2)) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 < R₂) :
    circleConvMeasure b₁ R₁ b₂ R₂ =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖)) := by
  rw [← circleConvMeasure_eq_shift, shiftMeasure_def, circleConvMeasure_zero_eq_withDensity hR₁ hR₂]
  have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x‖)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_circleConvKernel R₁ R₂).comp continuous_norm.measurable)
  exact map_add_withDensity_volume _ hf_meas (b₁ + b₂)

/-- Main distributional theorem (``): for `R₁, R₂ > 0` and arbitrary centers
`b₁, b₂`, `circleConvImpulse b₁ R₁ b₂ R₂` is represented by the locally integrable (indeed `L^1`)
radial kernel `x ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖` against 2D Lebesgue measure. -/
theorem circleConvImpulse_eq_ofFun (b₁ : EuclideanSpace ℝ (Fin 2)) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 < R₂) :
    circleConvImpulse b₁ R₁ b₂ R₂ =
      Distribution.ofFun ⊤
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖) volume ⊤ := by
  have hint_shift : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖) volume := by
    simpa [sub_eq_add_neg] using
      (integrable_circleConvKernel_norm hR₁ hR₂).comp_add_right (-(b₁ + b₂))
  have hloc : LocallyIntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖) ⊤ volume :=
    hint_shift.locallyIntegrable.locallyIntegrableOn _
  ext φ
  rw [circleConvImpulse_apply, Distribution.ofFun_apply hloc,
    circleConvMeasure_eq_withDensity b₁ hR₁ b₂ hR₂]
  let fNN : EuclideanSpace ℝ (Fin 2) → ℝ≥0 :=
    fun x ↦ (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖).toNNReal
  have hfNN_meas : Measurable fNN :=
    ((measurable_circleConvKernel R₁ R₂).comp
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).real_toNNReal
  have hwith :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖)) =
        fun x ↦ (fNN x : ℝ≥0∞) := by
    ext x
    simp only [fNN, ENNReal.ofReal]
  rw [hwith, integral_withDensity_eq_integral_smul hfNN_meas]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [fNN]
  rw [NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Real.coe_toNNReal _ (circleConvKernel_nonneg hR₁.le hR₂.le _), mul_comm]

/-- Pairing of `circleConvImpulse` against any test function `φ` (`R₁, R₂ > 0`):
`⟨δ_{C₁} * δ_{C₂}, φ⟩ = ∫ x, φ x * circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖`. -/
theorem circleConvImpulse_apply_eq_integral (b₁ : EuclideanSpace ℝ (Fin 2))
    {R₁ : ℝ} (hR₁ : 0 < R₁) (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    circleConvImpulse b₁ R₁ b₂ R₂ φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖ := by
  have hint_shift : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖) volume := by
    simpa [sub_eq_add_neg] using
      (integrable_circleConvKernel_norm hR₁ hR₂).comp_add_right (-(b₁ + b₂))
  have hloc : LocallyIntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖) ⊤ volume :=
    hint_shift.locallyIntegrable.locallyIntegrableOn _
  rw [circleConvImpulse_eq_ofFun b₁ hR₁ b₂ hR₂, Distribution.ofFun_apply hloc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]

/-- Annulus vanishing of `circleConvImpulse` (``): if `φ` is supported inside
`‖x - (b₁ + b₂)‖ < |R₁ - R₂|` or outside `R₁ + R₂ < ‖x - (b₁ + b₂)‖`, then
`⟨δ_{C₁} * δ_{C₂}, φ⟩ = 0`. -/
theorem circleConvImpulse_apply_eq_zero_of_tsupport_disjoint (b₁ : EuclideanSpace ℝ (Fin 2))
    {R₁ : ℝ} (hR₁ : 0 < R₁) (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 < R₂)
    {φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)}
    (hdisj : ∀ x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ‖x - (b₁ + b₂)‖ < |R₁ - R₂| ∨ R₁ + R₂ < ‖x - (b₁ + b₂)‖) :
    circleConvImpulse b₁ R₁ b₂ R₂ φ = 0 := by
  rw [circleConvImpulse_apply_eq_integral b₁ hR₁ b₂ hR₂ φ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
  · rcases hdisj x hx with hlt | hgt
    · rw [circleConvKernel_eq_zero_of_lt_abs_sub hlt, mul_zero]
    · rw [circleConvKernel_eq_zero_of_add_lt hgt, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- Tempered pairing of `circleConvTempered` against any Schwartz function `ψ` (`R₁, R₂ > 0`). -/
theorem circleConvTempered_apply_eq_integral (b₁ : EuclideanSpace ℝ (Fin 2))
    {R₁ : ℝ} (hR₁ : 0 < R₁) (b₂ : EuclideanSpace ℝ (Fin 2)) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    circleConvTempered b₁ R₁ b₂ R₂ ψ =
      ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖ : ℂ) := by
  rw [circleConvTempered_apply, circleConvMeasure_eq_withDensity b₁ hR₁ b₂ hR₂]
  let fNN : EuclideanSpace ℝ (Fin 2) → ℝ≥0 :=
    fun x ↦ (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖).toNNReal
  have hfNN_meas : Measurable fNN :=
    ((measurable_circleConvKernel R₁ R₂).comp
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).real_toNNReal
  have hwith :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (circleConvKernel R₁ R₂ ‖x - (b₁ + b₂)‖)) =
        fun x ↦ (fNN x : ℝ≥0∞) := by
    ext x
    simp only [fNN, ENNReal.ofReal]
  rw [hwith, integral_withDensity_eq_integral_smul hfNN_meas]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [fNN]
  rw [NNReal.smul_def, Complex.real_smul,
    Real.coe_toNNReal _ (circleConvKernel_nonneg hR₁.le hR₂.le _), mul_comm]

/-! ### Section III.B: Sample example (`R₁ = 2`, `R₂ = 3`) -/

/-- Section III.B sample profile (`R₁ = 2`, `R₂ = 3`): for `1 < ρ < 5`,
`(δ_{C₁} * δ_{C₂})(ρ) = 24 / √((ρ^2 - 1)(25 - ρ^2)) > 0`, and `0` for `ρ < 1` or `ρ > 5`. -/
theorem circleConvKernel_two_three {ρ : ℝ} (hρ₁ : 1 < ρ) (hρ₂ : ρ < 5) :
    circleConvKernel 2 3 ρ = 24 / Real.sqrt ((ρ ^ 2 - 1) * (25 - ρ ^ 2)) ∧
      0 < circleConvKernel 2 3 ρ := by
  have h1 : |(2 : ℝ) - 3| < ρ := by norm_num; exact hρ₁
  have h2 : ρ < (2 : ℝ) + 3 := by norm_num; exact hρ₂
  refine ⟨?_, circleConvKernel_pos_of_mem_Ioo (by norm_num) (by norm_num) h1 h2⟩
  rw [circleConvKernel_of_mem_Ioo h1 h2]
  norm_num

/-- Total mass witness for Section III.B (`R₁ = 2`, `R₂ = 3`):
`∫ x, circleConvKernel 2 3 ‖x‖ = 24 * π^2`. -/
theorem integral_circleConvKernel_two_three :
    ∫ x : EuclideanSpace ℝ (Fin 2), circleConvKernel 2 3 ‖x‖ = 24 * Real.pi ^ 2 := by
  rw [integral_circleConvKernel_norm (by norm_num) (by norm_num)]
  ring

end

end Papers.arxiv_2105_02997
