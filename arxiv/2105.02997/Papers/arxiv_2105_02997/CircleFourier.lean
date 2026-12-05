module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.SphereFourier.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2105_02997.CircleImpulse
public import Papers.arxiv_2105_02997.NeumannBessel

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Geometry.Riemannian.ParallelTransport
import TauCeti.Analysis.Distribution.LinearEquiv

/-!
# Polar Coordinates, Radial Distributions, and Fourier Transforms of Circle Impulses

This module formalizes Section II.B ("Radial Functions") of Brad Osgood, *A Note on the
Convolution of Circle Impulses* (`arXiv:2105.02997v1`).

We define the polar-coordinate pullback `polarPullback f r θ = f (polarVec2D r θ)`, the orthogonal
invariance predicate `IsRadialFun` (and its equivalence with norm-only dependence), the orthogonal
pullback operators `orthogonalPullback` on $\mathcal{D}'(\mathbb{R}^2, \mathbb{R})$ and
`orthogonalPullbackTempered` on $\mathcal{S}'(\mathbb{R}^2, \mathbb{C})$, radial invariance of
convolutions and Fourier transforms, and the exact Fourier transform and characteristic function of
`circleMeasure` and `circleImpulseTempered` in terms of `J_0`:
$(\mathcal{F}\delta_C)^\sim(r) = 2\pi R J_0(2\pi r R)$.

## Main declarations

* `Papers.arxiv_2105_02997.polarPullback`, `Papers.arxiv_2105_02997.polarPullback_def`,
  `Papers.arxiv_2105_02997.IsRadialFun`, `Papers.arxiv_2105_02997.isRadialFun_iff_norm_eq`:
  polar-coordinate representation $\tilde{f}(r,\theta) = (P^\pullback f)(r,\theta)$ and orthogonal
  invariance characterization of radial functions on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2105_02997.fourier_isRadialFun`,
  `Papers.arxiv_2105_02997.fourier_polarPullback_eq_hankelTransform2Pi`,
  `Papers.arxiv_2105_02997.convolution_isRadialFun`:
  radiality and Hankel representation of the 2D Fourier transform and radial preservation under
  function convolution.
* `Papers.arxiv_2105_02997.orthogonalPullback`,
  `Papers.arxiv_2105_02997.orthogonalPullback_circleImpulse_zero`,
  `Papers.arxiv_2105_02997.orthogonalPullbackTempered`,
  `Papers.arxiv_2105_02997.orthogonalPullbackTempered_circleImpulseTempered`,
  `Papers.arxiv_2105_02997.orthogonalPullbackTempered_fourier`:
  orthogonal pullbacks $A^\pullback$ on $\mathcal{D}'(\mathbb{R}^2,\mathbb{R})$ and
  $\mathcal{S}'(\mathbb{R}^2,\mathbb{C})$, radiality of origin-centered $\delta_C$, and Fourier
  equivariance of $A^\pullback$.
* `Papers.arxiv_2105_02997.conv_map_linearIsometryEquiv`,
  `Papers.arxiv_2105_02997.circleMeasure_conv_map_linearIsometryEquiv`:
  orthogonal invariance of convolutions of radial measures and concentric circle measures.
* `Papers.arxiv_2105_02997.charFun_circleMeasure_zero`,
  `Papers.arxiv_2105_02997.charFun_circleMeasure`,
  `Papers.arxiv_2105_02997.circleFourierSymbol`,
  `Papers.arxiv_2105_02997.hasTemperateGrowth_circleFourierSymbol`,
  `Papers.arxiv_2105_02997.circleFourierSymbolShifted`,
  `Papers.arxiv_2105_02997.hasTemperateGrowth_circleFourierSymbolShifted`,
  `Papers.arxiv_2105_02997.fourier_toTemperedDistribution_of_charFun`,
  `Papers.arxiv_2105_02997.fourier_circleImpulseTempered_zero`,
  `Papers.arxiv_2105_02997.fourier_circleImpulseTempered`,
  `Papers.arxiv_2105_02997.fourier_circleImpulseTempered_polarVec2D`:
  characteristic functions and exact Fourier transforms $(\mathcal{F}\delta_C)^\sim(r) =
  2\pi R J_0(2\pi r R)$ (with phase factor for shifted centers).

## Source correspondence

* `circle_convolution.tex` Section II.B (polar coordinates $\tilde f = P^\pullback f$, radiality
  $A^\pullback f = f$, $(\mathcal{F} f)^\sim = \mathcal{H} \tilde f$):
  `polarPullback`, `IsRadialFun`, `orthogonalPullback`, `orthogonalPullbackTempered`,
  `fourier_polarPullback_eq_hankelTransform2Pi`, `convolution_isRadialFun`,
  `conv_map_linearIsometryEquiv`.
* `circle_convolution.tex` Section II.B (`(\mathcal{F} \delta_C)^\sim(r) = 2\pi R J_0(2\pi r R)`):
  `circleFourierSymbol`, `fourier_circleImpulseTempered_zero`, `fourier_circleImpulseTempered`,
  `fourier_circleImpulseTempered_polarVec2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions FourierTransform InnerProductSpace Real
  SchwartzMap Topology

private lemma two_pi_pos_fourier : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero_fourier : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos_fourier.ne'

/-! ### Polar pullback and orthogonal-invariance radiality (`P^\pullback f`, `A^\pullback f`) -/

/-- Polar-coordinate pullback $\tilde{f}(r, \theta) = (P^\pullback f)(r, \theta) =
f(r\cos\theta, r\sin\theta)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def polarPullback {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (r θ : ℝ) : F :=
  f (polarVec2D r θ)

/-- Unfolding identity for `polarPullback`. -/
theorem polarPullback_def {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (r θ : ℝ) :
    polarPullback f r θ = f (polarVec2D r θ) := by
  rw [polarPullback]

/-- Simplification lemma for `polarPullback`. -/
@[simp]
theorem polarPullback_apply {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) (r θ : ℝ) :
    polarPullback f r θ = f (polarVec2D r θ) := by
  rw [polarPullback]

/-- A function on `EuclideanSpace ℝ (Fin 2)` is radial if it is invariant under all orthogonal
transformations `A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def IsRadialFun {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) : Prop :=
  ∀ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, f (A x) = f x

/-- Unfolding equivalence for `IsRadialFun`. -/
theorem isRadialFun_def {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsRadialFun f ↔
      ∀ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, f (A x) = f x := by
  rw [IsRadialFun]

/-- Simplification equivalence for `IsRadialFun`. -/
@[simp]
theorem isRadialFun_iff {F : Type*} (f : EuclideanSpace ℝ (Fin 2) → F) :
    IsRadialFun f ↔
      ∀ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, f (A x) = f x := by
  rw [IsRadialFun]

/-- Orthogonal invariance on `EuclideanSpace ℝ (Fin 2)` is equivalent to depending only on the
Euclidean norm `‖x‖`. -/
theorem isRadialFun_iff_norm_eq {F : Type*} {f : EuclideanSpace ℝ (Fin 2) → F} :
    IsRadialFun f ↔ ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → f x = f y := by
  constructor
  · intro hf x y hxy
    let U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Submodule.reflection (ℝ ∙ (x - y))ᗮ
    have hU : U x = y := Submodule.reflection_sub hxy
    rw [← hU, hf U x]
  · intro hnorm A x
    exact hnorm (A x) x (A.norm_map x)

/-- For a radial function, the polar pullback `polarPullback f r θ` is independent of the angle
`θ`. -/
theorem isRadialFun_polarPullback_const {F : Type*} {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : IsRadialFun f) (r θ : ℝ) :
    polarPullback f r θ = polarPullback f r 0 := by
  rw [polarPullback_apply, polarPullback_apply]
  exact isRadialFun_iff_norm_eq.1 hf _ _ (by simp)

/-- The 2D Fourier transform of a radial function is radial. -/
theorem fourier_isRadialFun {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : IsRadialFun f) :
    IsRadialFun (𝓕 f) := fun A ξ ↦
  fourier_radial_invariance A (hf A) ξ

/-- The polar pullback of the 2D Fourier transform of an integrable radial function equals the
`2π`-normalized Hankel transform of its radial profile. -/
theorem fourier_polarPullback_eq_hankelTransform2Pi {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_int : Integrable f volume) (hf : IsRadialFun f) (r θ : ℝ) :
    polarPullback (𝓕 f) r θ = hankelTransform2Pi (fun ρ ↦ polarPullback f ρ 0) r := by
  rw [polarPullback_apply]
  simpa [polarPullback_apply] using
    fourier_polarVec2D_eq_hankelTransform2Pi hf_int (isRadialFun_iff_norm_eq.1 hf) r θ

/-- Pointwise Hankel representation of the 2D Fourier transform of an integrable radial function. -/
theorem fourier_eq_hankelTransform2Pi_norm {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_int : Integrable f volume) (hf : IsRadialFun f) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 f ξ = hankelTransform2Pi (fun ρ ↦ polarPullback f ρ 0) ‖ξ‖ := by
  simpa [polarPullback_apply] using
    fourier_eq_hankelTransform2Pi hf_int (isRadialFun_iff_norm_eq.1 hf) ξ

/-- The convolution of two radial functions on `EuclideanSpace ℝ (Fin 2)` is radial. -/
theorem convolution_isRadialFun {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₁] [NormedSpace ℝ F₂] [NormedSpace ℝ F₃]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : EuclideanSpace ℝ (Fin 2) → F₁}
    {g : EuclideanSpace ℝ (Fin 2) → F₂} (hf : IsRadialFun f) (hg : IsRadialFun g) :
    IsRadialFun (f ⋆[L] g) := by
  intro A x
  simp only [MeasureTheory.convolution_def]
  have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ L (f t) (g (A x - t))) =
      fun t ↦ L (f (A.symm t)) (g (A.symm (A x - t))) := by
    ext t
    rw [hf A.symm t, hg A.symm (A x - t)]
  rw [heq]
  calc
    ∫ t, L (f (A.symm t)) (g (A.symm (A x - t)))
      = ∫ t, L (f (A.symm t)) (g (x - A.symm t)) := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          simp [map_sub]
    _ = ∫ s, L (f s) (g (x - s)) :=
          A.symm.measurePreserving.integral_comp A.symm.toHomeomorph.measurableEmbedding
            (fun s ↦ L (f s) (g (x - s)))

/-! ### Orthogonal pullbacks on distributions and radiality of origin-centered `δ_C` -/

/-- Orthogonal pullback $A^\pullback$ on real distributions on `EuclideanSpace ℝ (Fin 2)`. -/
def orthogonalPullback (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) →L[ℝ]
      𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  Distribution.compCLMOfContinuousLinearEquiv A.toContinuousLinearEquiv (Set.mapsTo_univ _ _)

/-- Evaluation of `orthogonalPullback` on a test function via transported test functions. -/
@[simp]
theorem orthogonalPullback_apply (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    orthogonalPullback A T φ =
      T (A.toContinuousLinearEquiv.transportTestFunction (Set.mapsTo_univ _ _) φ) := by
  rw [orthogonalPullback, Distribution.compCLMOfContinuousLinearEquiv_apply]
  change |LinearMap.det A.toLinearMap|⁻¹ • T _ = T _
  rw [A.abs_det_eq_one, inv_one, one_smul]

/-- For a locally integrable function `f`, `orthogonalPullback A` acts by precomposition `f ∘ A`. -/
theorem orthogonalPullback_ofFun (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : LocallyIntegrableOn f ⊤ volume) :
    orthogonalPullback A (Distribution.ofFun ⊤ f volume ⊤) =
      Distribution.ofFun ⊤ (f ∘ A) volume ⊤ := by
  rw [orthogonalPullback,
    Distribution.compCLMOfContinuousLinearEquiv_ofFun A.toContinuousLinearEquiv
      (Set.mapsTo_univ _ _) volume hf]
  rfl

/-- An origin-centered circle impulse `circleImpulse 0 R` is radial: it is invariant under
every orthogonal pullback `orthogonalPullback A`. -/
theorem orthogonalPullback_circleImpulse_zero
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    orthogonalPullback A (circleImpulse 0 R) = circleImpulse 0 R := by
  ext φ
  have hfin := isFiniteMeasure_circleMeasure 0 R
  rw [orthogonalPullback_apply, circleImpulse_apply, ← circleMeasure_def, circleImpulse_apply,
    ← circleMeasure_def]
  have h1 :
      ∫ x, A.toContinuousLinearEquiv.transportTestFunction
        (Ω := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))))
        (Set.mapsTo_univ _ _) φ x ∂(circleMeasure 0 R) =
      ∫ x, φ (A.symm x) ∂(circleMeasure 0 R) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [ContinuousLinearEquiv.transportTestFunction_apply]
    rfl
  rw [h1]
  conv_rhs => rw [← circleMeasure_map_linearIsometryEquiv A.symm R]
  rw [integral_map A.symm.continuous.measurable.aemeasurable φ.continuous.aestronglyMeasurable]

/-- Orthogonal pullback $A^\pullback$ on complex tempered distributions on
`EuclideanSpace ℝ (Fin 2)`, defined by `(orthogonalPullbackTempered A u) ψ = u (ψ ∘ A⁻¹)`. -/
def orthogonalPullbackTempered (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv)

/-- Evaluation of `orthogonalPullbackTempered` on a Schwartz test function. -/
@[simp]
theorem orthogonalPullbackTempered_apply
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    orthogonalPullbackTempered A u ψ =
      u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv ψ) := by
  rw [orthogonalPullbackTempered]
  rfl

/-- Origin-centered `circleImpulseTempered 0 R` is radial under orthogonal pullbacks. -/
theorem orthogonalPullbackTempered_circleImpulseTempered
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    orthogonalPullbackTempered A (circleImpulseTempered 0 R) = circleImpulseTempered 0 R := by
  ext ψ
  have hfin := isFiniteMeasure_circleMeasure 0 R
  rw [orthogonalPullbackTempered_apply, circleImpulseTempered_apply, ← circleMeasure_def,
    circleImpulseTempered_apply, ← circleMeasure_def]
  have h1 :
      ∫ x, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv ψ x
        ∂(circleMeasure 0 R) =
      ∫ x, ψ (A.symm x) ∂(circleMeasure 0 R) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  rw [h1]
  conv_rhs => rw [← circleMeasure_map_linearIsometryEquiv A.symm R]
  rw [integral_map A.symm.continuous.measurable.aemeasurable ψ.continuous.aestronglyMeasurable]

/-- Orthogonal pullbacks commute with the Fourier transform on tempered distributions. -/
theorem orthogonalPullbackTempered_fourier
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) :
    orthogonalPullbackTempered A (𝓕 u) = 𝓕 (orthogonalPullbackTempered A u) := by
  ext ψ
  simp only [orthogonalPullbackTempered_apply, TemperedDistribution.fourier_apply]
  congr 1
  ext ξ
  have hcomp :
      (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm.toContinuousLinearEquiv ψ) :
        EuclideanSpace ℝ (Fin 2) → ℂ) =
      (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ A.symm := by
    ext x
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  rw [SchwartzMap.fourier_coe, hcomp, Real.fourier_comp_linearIsometry A.symm]
  conv_rhs => rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourier_coe]
  rfl

/-- The Fourier transform of an origin-centered circle impulse `circleImpulseTempered 0 R` is
orthogonally invariant (radial). -/
theorem isRadial_fourier_circleImpulseTempered
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    orthogonalPullbackTempered A (𝓕 (circleImpulseTempered 0 R)) =
      𝓕 (circleImpulseTempered 0 R) := by
  rw [orthogonalPullbackTempered_fourier, orthogonalPullbackTempered_circleImpulseTempered]

/-- The convolution of two orthogonally invariant finite measures is orthogonally invariant. -/
theorem conv_map_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite ν]
    (hμ : μ.map A = μ) (hν : ν.map A = ν) :
    (μ ∗ ν).map A = μ ∗ ν := by
  change (μ ∗ ν).map A.toContinuousLinearEquiv.toContinuousLinearMap = μ ∗ ν
  rw [Measure.map_conv_continuousLinearMap A.toContinuousLinearEquiv.toContinuousLinearMap]
  change (μ.map A) ∗ (ν.map A) = μ ∗ ν
  rw [hμ, hν]

/-- Convolution of two origin-centered circle measures is orthogonally invariant (radial). -/
theorem circleMeasure_conv_map_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    (circleMeasure 0 R₁ ∗ circleMeasure 0 R₂).map A = circleMeasure 0 R₁ ∗ circleMeasure 0 R₂ :=
  conv_map_linearIsometryEquiv A (circleMeasure 0 R₁) (circleMeasure 0 R₂)
    (circleMeasure_map_linearIsometryEquiv A R₁) (circleMeasure_map_linearIsometryEquiv A R₂)

/-! ### Characteristic function and Fourier transform of $\delta_C$ -/

/-- Characteristic function of the origin-centered circle measure `circleMeasure 0 R` for
`0 ≤ R`: `charFun (circleMeasure 0 R) ξ = 2π R J_0(R ‖ξ‖)`. -/
theorem charFun_circleMeasure_zero {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (circleMeasure 0 R) ξ =
      2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (R * ‖ξ‖) : ℂ) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hmeas0 : circleMeasure 0 0 = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [circleMeasure_univ 0 le_rfl]; simp)
    simp [hmeas0]
  · rw [charFun_apply, integral_circleMeasure 0 hR_pos (by fun_prop), Complex.real_smul]
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((⟪0 + polarVec2D R θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I *
            (((-R * ξ 0) * Real.cos θ + (-R * ξ 1) * Real.sin θ : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hinner : ⟪0 + polarVec2D R θ, ξ⟫_ℝ =
          (R * ξ 0) * Real.cos θ + (R * ξ 1) * Real.sin θ := by
        rw [zero_add, PiLp.inner_apply, Fin.sum_univ_two]
        simp [polarVec2D_apply_zero, polarVec2D_apply_one]
        ring
      rw [hinner]
      congr 1
      push_cast
      ring
    rw [hcongr, integral_zero_two_pi_exp_cos_sin]
    have hsqrt : Real.sqrt ((-R * ξ 0) ^ 2 + (-R * ξ 1) ^ 2) = R * ‖ξ‖ := by
      rw [show (-R * ξ 0) ^ 2 + (-R * ξ 1) ^ 2 = R ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le, EuclideanSpace.norm_eq,
        Fin.sum_univ_two]
      simp [sq]
    rw [hsqrt]
    ring

/-- Characteristic function of the general circle measure `circleMeasure b R` for `0 ≤ R`:
`charFun (circleMeasure b R) ξ = 2π R J_0(R ‖ξ‖) exp(i ⟪b, ξ⟫)`. -/
theorem charFun_circleMeasure (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (circleMeasure b R) ξ =
      2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (R * ‖ξ‖) : ℂ) *
        Complex.exp ((⟪b, ξ⟫_ℝ : ℂ) * Complex.I) := by
  rw [← circleMeasure_map_add b R, charFun_map_add_const, charFun_circleMeasure_zero hR]

/-- Radial Fourier symbol $2\pi R J_0(2\pi R \|\xi\|)$ of an origin-centered circle impulse. -/
def circleFourierSymbol (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (2 * Real.pi * R * ‖ξ‖) : ℂ)

/-- Unfolding identity for `circleFourierSymbol`. -/
theorem circleFourierSymbol_def (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleFourierSymbol R ξ =
      2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (2 * Real.pi * R * ‖ξ‖) : ℂ) := by
  rw [circleFourierSymbol]

/-- `circleFourierSymbol R` is radial on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRadialFun_circleFourierSymbol (R : ℝ) : IsRadialFun (circleFourierSymbol R) := by
  rw [isRadialFun_iff_norm_eq]
  intro ξ η hξ
  simp [circleFourierSymbol_def, hξ]

/-- Polar-coordinate pullback of `circleFourierSymbol R`: for `0 ≤ r`,
`(circleFourierSymbol R)~ (r, θ) = 2π R J_0(2π r R)`. -/
theorem polarPullback_circleFourierSymbol (R : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPullback (circleFourierSymbol R) r θ =
      2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (2 * Real.pi * r * R) : ℂ) := by
  rw [polarPullback_apply, circleFourierSymbol_def, norm_polarVec2D_of_nonneg hr,
    show 2 * Real.pi * R * r = 2 * Real.pi * r * R by ring]

private lemma hasTemperateGrowth_sphereMeasureFourier_two :
    Function.HasTemperateGrowth (sphereMeasureFourier 2) :=
  ⟨contDiff_sphereMeasureFourier 2, fun n ↦ ⟨0, (2 * Real.pi) ^ n, fun ξ ↦ by
    simpa only [pow_zero, mul_one] using norm_iteratedFDeriv_sphereMeasureFourier_le 2 n ξ⟩⟩

private lemma besselJ_zero_two_pi_eq_sphereMeasureFourier (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    (Real.besselJ 0 (2 * Real.pi * R * ‖ξ‖) : ℂ) = sphereMeasureFourier 2 (R • ξ) := by
  rw [sphereMeasureFourier_two, norm_smul, Real.norm_eq_abs]
  rcases le_total 0 R with hR | hR
  · rw [abs_of_nonneg hR, mul_assoc]
  · rw [abs_of_nonpos hR, show 2 * Real.pi * (-R * ‖ξ‖) = -(2 * Real.pi * R * ‖ξ‖) by ring,
      Real.even_besselJ_zero]

/-- `circleFourierSymbol R` has temperate growth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasTemperateGrowth_circleFourierSymbol (R : ℝ) :
    (circleFourierSymbol R).HasTemperateGrowth := by
  have heq : circleFourierSymbol R =
      fun ξ ↦ (2 * (Real.pi : ℂ) * (R : ℂ)) * sphereMeasureFourier 2 (R • ξ) := by
    ext ξ
    rw [circleFourierSymbol_def, besselJ_zero_two_pi_eq_sphereMeasureFourier]
  rw [heq]
  have hsmul : Function.HasTemperateGrowth
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ sphereMeasureFourier 2 (R • ξ)) :=
    hasTemperateGrowth_sphereMeasureFourier_two.comp
      ((R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasTemperateGrowth)
  exact (Function.HasTemperateGrowth.const (2 * (Real.pi : ℂ) * (R : ℂ))).mul hsmul

/-- Shifted Fourier symbol `2π R J_0(2π R ‖ξ‖) exp(-2π i ⟪b, ξ⟫)` of the circle impulse on
`‖x - b‖ = R`. -/
def circleFourierSymbolShifted (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  circleFourierSymbol R ξ * Complex.exp (-2 * Real.pi * Complex.I * (⟪b, ξ⟫_ℝ : ℂ))

/-- Unfolding identity for `circleFourierSymbolShifted`. -/
theorem circleFourierSymbolShifted_def (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    circleFourierSymbolShifted b R ξ =
      circleFourierSymbol R ξ * Complex.exp (-2 * Real.pi * Complex.I * (⟪b, ξ⟫_ℝ : ℂ)) := by
  rw [circleFourierSymbolShifted]

/-- `circleFourierSymbolShifted b R` has temperate growth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasTemperateGrowth_circleFourierSymbolShifted (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (circleFourierSymbolShifted b R).HasTemperateGrowth := by
  have heq : circleFourierSymbolShifted b R =
      fun ξ ↦ circleFourierSymbol R ξ *
        Complex.exp (((((-2 * Real.pi) • (innerSL ℝ b : _)) ξ : ℝ) : ℂ) * Complex.I) := by
    ext ξ
    rw [circleFourierSymbolShifted_def]
    congr 2
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    push_cast
    ring
  rw [heq]
  have hlin : Function.HasTemperateGrowth
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (((((-2 * Real.pi) • (innerSL ℝ b : _)) ξ : ℝ) : ℂ) * Complex.I)) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp
      (((-2 * Real.pi) • (innerSL ℝ b :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasTemperateGrowth)
  exact (hasTemperateGrowth_circleFourierSymbol R).mul hlin

/-- General Fubini criterion identifying the tempered Fourier transform `𝓕 μ` of a finite
measure `μ` on `EuclideanSpace ℝ (Fin 2)` with the temperate-growth function
`ξ ↦ charFun μ (-(2π) • ξ)`. -/
theorem fourier_toTemperedDistribution_of_charFun {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure μ] {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : f.HasTemperateGrowth)
    (hchar : ∀ ξ, charFun μ (-(2 * Real.pi) • ξ) = f ξ) :
    𝓕 μ.toTemperedDistribution = hf.toTemperedDistribution := by
  ext g
  rw [TemperedDistribution.fourier_apply, Measure.toTemperedDistribution_apply (μ := μ),
    Function.HasTemperateGrowth.toTemperedDistribution_apply (μ := volume) hf]
  have hprod :
      Integrable (Function.uncurry fun (x ξ : EuclideanSpace ℝ (Fin 2)) ↦
        Real.fourierChar (-⟪ξ, x⟫_ℝ) • g ξ) (μ.prod volume) := by
    refine Integrable.mono' (g.integrable.norm.comp_snd μ) ?_ ?_
    · exact ((Real.continuous_fourierChar.comp (continuous_inner.neg.comp
        (continuous_snd.prodMk continuous_fst))).smul
        (g.continuous.comp continuous_snd)).aestronglyMeasurable
    · refine ae_of_all _ fun ⟨x, ξ⟩ ↦ ?_
      change ‖Real.fourierChar (-⟪ξ, x⟫_ℝ) • g ξ‖ ≤ ‖g ξ‖
      rw [Circle.norm_smul]
  have hf_eq :
      (∫ x, (𝓕 g) x ∂μ) =
        ∫ x, ∫ ξ, Real.fourierChar (-⟪ξ, x⟫_ℝ) • g ξ ∂volume ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [hf_eq, integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hchar' :
      (∫ x, Real.fourierChar (-⟪ξ, x⟫_ℝ) • g ξ ∂μ) = g ξ • f ξ := by
    calc
      ∫ x, Real.fourierChar (-⟪ξ, x⟫_ℝ) • g ξ ∂μ
        = ∫ x, Complex.exp ((⟪x, -(2 * Real.pi) • ξ⟫_ℝ : ℂ) * Complex.I) * g ξ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right,
              real_inner_comm]
            congr 2
            push_cast
            ring
      _ = (∫ x, Complex.exp ((⟪x, -(2 * Real.pi) • ξ⟫_ℝ : ℂ) * Complex.I) ∂μ) * g ξ :=
            integral_mul_const (g ξ) _
      _ = charFun μ (-(2 * Real.pi) • ξ) * g ξ := by rw [← charFun_apply]
      _ = g ξ • f ξ := by rw [hchar ξ, smul_eq_mul, mul_comm]
  exact hchar'

/-- Fourier transform of the origin-centered circle impulse (`0 ≤ R`):
$\mathcal{F} \delta_C(\xi) = 2\pi R J_0(2\pi R \|\xi\|)$. -/
theorem fourier_circleImpulseTempered_zero {R : ℝ} (hR : 0 ≤ R) :
    𝓕 (circleImpulseTempered 0 R) =
      (hasTemperateGrowth_circleFourierSymbol R).toTemperedDistribution := by
  rw [circleImpulseTempered_def]
  refine fourier_toTemperedDistribution_of_charFun (hasTemperateGrowth_circleFourierSymbol R)
    fun ξ ↦ ?_
  rw [charFun_circleMeasure_zero hR, norm_smul, norm_neg, Real.norm_of_nonneg two_pi_pos_fourier.le,
    circleFourierSymbol_def, show R * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * R * ‖ξ‖ by ring]

/-- Fourier transform of a general circle impulse on `‖x - b‖ = R` (`0 ≤ R`):
$\mathcal{F} \delta_C(\xi) = 2\pi R J_0(2\pi R \|\xi\|) e^{-2\pi i \langle b, \xi \rangle}$. -/
theorem fourier_circleImpulseTempered (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    𝓕 (circleImpulseTempered b R) =
      (hasTemperateGrowth_circleFourierSymbolShifted b R).toTemperedDistribution := by
  rw [circleImpulseTempered_def]
  refine fourier_toTemperedDistribution_of_charFun
    (hasTemperateGrowth_circleFourierSymbolShifted b R) fun ξ ↦ ?_
  rw [charFun_circleMeasure b hR, norm_smul, norm_neg, Real.norm_of_nonneg two_pi_pos_fourier.le,
    circleFourierSymbolShifted_def, circleFourierSymbol_def,
    show R * (2 * Real.pi * ‖ξ‖) = 2 * Real.pi * R * ‖ξ‖ by ring, inner_smul_right]
  congr 2
  push_cast
  ring

/-- Polar-coordinate identity for the Fourier symbol of an origin-centered circle impulse
(`0 ≤ r`): $(\mathcal{F}\delta_C)^\sim(r) = 2\pi R J_0(2\pi r R)$. -/
theorem fourier_circleImpulseTempered_polarVec2D (R : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPullback (circleFourierSymbol R) r θ =
      2 * (Real.pi : ℂ) * (R : ℂ) * (Real.besselJ 0 (2 * Real.pi * r * R) : ℂ) :=
  polarPullback_circleFourierSymbol R hr θ

end

end Papers.arxiv_2105_02997
