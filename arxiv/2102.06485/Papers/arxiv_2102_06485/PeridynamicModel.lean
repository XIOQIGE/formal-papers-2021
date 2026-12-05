module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Continuum, Periodic Spectral, and Discrete Collocation Formulations of a 2D Peridynamic Lamina

This module formalizes the continuum bond-based peridynamic initial-value problem on a
two-dimensional spatial region, its periodic reformulation on a square lamina $[a, b]^2$ via
convolutions and two-dimensional Fourier series, the equidistant discrete Fourier collocation
semi-discretization on $(\mathbb{Z}/M\mathbb{Z})^2$, and the squared relative discrete $\ell^2$
validation error from Luciano Lopez and Sabrina Francesca Pellegrino, *"A space-time
discretization of a nonlinear peridynamic model on a 2D lamina"* (`arXiv:2102.06485v1`).

## Main declarations

* **Continuum 2D peridynamic model**: `Papers.«arxiv-2102.06485».pairwisePeridynamicOp`,
  `Papers.«arxiv-2102.06485».IsPeridynamicCauchySolution`,
  `Papers.«arxiv-2102.06485».IsAntisymmetricForce`, `Papers.«arxiv-2102.06485».HasHorizonCutoff`,
  `Papers.«arxiv-2102.06485».integral_pairwisePeridynamicOp_eq_zero`,
  `Papers.«arxiv-2102.06485».pairwisePeridynamicOp_eq_setIntegral_inter_closedBall`,
  `Papers.«arxiv-2102.06485».separableForce`, `Papers.«arxiv-2102.06485».IsMicromodulus`,
  `Papers.«arxiv-2102.06485».oddPowerResponse`, `Papers.«arxiv-2102.06485».nonlinearPeridynamicOp`,
  `Papers.«arxiv-2102.06485».isAntisymmetricForce_separableForce_oddPowerResponse`,
  `Papers.«arxiv-2102.06485».hasHorizonCutoff_separableForce`.
* **Periodic 2D lamina, binomial convolution expansion, and Fourier multiplier representation**:
  `Papers.«arxiv-2102.06485».laminaSquare`, `Papers.«arxiv-2102.06485».laminaTorusChart`,
  `Papers.«arxiv-2102.06485».measure_map_laminaTorusChart`,
  `Papers.«arxiv-2102.06485».setIntegral_laminaSquare_eq_periodicBoxMeasure`,
  `Papers.«arxiv-2102.06485».setIntegral_laminaSquare_of_continuous`,
  `Papers.«arxiv-2102.06485».periodicBoxConv`, `Papers.«arxiv-2102.06485».micromodulusMass`,
  `Papers.«arxiv-2102.06485».periodicPeridynamicOp`,
  `Papers.«arxiv-2102.06485».periodicPeridynamicOp_eq_binomial_conv`,
  `Papers.«arxiv-2102.06485».periodicPeridynamicOp_one_eq`,
  `Papers.«arxiv-2102.06485».periodicPeridynamicOp_three_eq`,
  `Papers.«arxiv-2102.06485».periodicBoxFourier`,
  `Papers.«arxiv-2102.06485».periodicBoxFourier_periodicBoxConv`,
  `Papers.«arxiv-2102.06485».hasSum_periodicBoxFourier_pow_mul_conv`,
  `Papers.«arxiv-2102.06485».periodicBoxFourier_periodicPeridynamicOp`,
  `Papers.«arxiv-2102.06485».torusCosCoeff_periodicPeridynamicOp_one`,
  `Papers.«arxiv-2102.06485».torusSinCoeff_periodicPeridynamicOp_one`,
  `Papers.«arxiv-2102.06485».integral_micromodulus_mFourier_re_sub_one_nonpos`.
* **Equidistant 2D collocation grid, discrete DFT operator, and relative $\ell^2$ error**:
  `Papers.«arxiv-2102.06485».collocationPoint`, `Papers.«arxiv-2102.06485».discreteCircConv2D`,
  `Papers.«arxiv-2102.06485».piIDFT_piDFT_mul_eq_discreteCircConv2D`,
  `Papers.«arxiv-2102.06485».discreteFreqConv2D`,
  `Papers.«arxiv-2102.06485».discreteCollocPeridynamicOp`,
  `Papers.«arxiv-2102.06485».discreteCollocPeridynamicOp_eq_binomial_conv`,
  `Papers.«arxiv-2102.06485».discreteCollocPeridynamicOp_eq_sum`,
  `Papers.«arxiv-2102.06485».IsCollocSemiDiscreteSolution`,
  `Papers.«arxiv-2102.06485».peridynamicRelL2ErrorSq`,
  `Papers.«arxiv-2102.06485».peridynamicRelL2ErrorSq_eq_sq_relativeL2Error`.

## Source correspondence

* Section 1 (`\label{sec:statement}`):
  * `\eqref{eq:perid}`, `\eqref{eq:initcond}`: `pairwisePeridynamicOp`,
    `IsPeridynamicCauchySolution`.
  * `\eqref{eq:property}` and horizon cutoff: `IsAntisymmetricForce`, `HasHorizonCutoff`,
    `integral_pairwisePeridynamicOp_eq_zero`,
    `pairwisePeridynamicOp_eq_setIntegral_inter_closedBall`.
  * `\eqref{eq:f}`, `\eqref{eq:w}`, `\eqref{eq:L}`, `\eqref{eq:nonlinperid}`: `separableForce`,
    `IsMicromodulus`, `oddPowerResponse`, `nonlinearPeridynamicOp`,
    `isAntisymmetricForce_separableForce_oddPowerResponse`, `hasHorizonCutoff_separableForce`,
    `oddPowerResponse_one`.
* Section 2 (`\label{sec:spectral}`, lines 267–459):
  * Periodic square $V = [a, b]^2$: `laminaSquare`, `laminaTorusChart`,
    `setIntegral_laminaSquare_eq_periodicBoxMeasure`, `setIntegral_laminaSquare_of_continuous`.
  * `\eqref{eq:peri-convolution}`, `\eqref{eq:Lnew}`: `periodicBoxConv`, `micromodulusMass`,
    `periodicPeridynamicOp`, `periodicPeridynamicOp_eq_binomial_conv`,
    `periodicPeridynamicOp_one_eq`, `periodicPeridynamicOp_three_eq`.
  * `\eqref{eq:coeff2d}`, `\eqref{eq:convth}`, `\eqref{eq:Invth}`, `\eqref{eq:Lnew1}`:
    `periodicBoxFourier`, `periodicBoxFourier_periodicBoxConv`,
    `hasSum_periodicBoxFourier_pow_mul_conv`, `periodicBoxFourier_periodicPeridynamicOp`,
    `torusCosCoeff_periodicPeridynamicOp_one`, `torusSinCoeff_periodicPeridynamicOp_one`,
    `integral_micromodulus_mFourier_re_sub_one_nonpos`.
  * `\eqref{eq:L-discret}`, `\eqref{eq:compact1}`: `collocationPoint`, `discreteCircConv2D`,
    `piIDFT_piDFT_mul_eq_discreteCircConv2D`, `discreteCollocPeridynamicOp`,
    `discreteCollocPeridynamicOp_eq_binomial_conv`, `discreteCollocPeridynamicOp_eq_sum`,
    `IsCollocSemiDiscreteSolution`.
* Section 4.1 (`\label{sec:validation}`, line 992):
  * Relative $L^2$ error $E^{t_s}_{L^2}$: `peridynamicRelL2ErrorSq`,
    `peridynamicRelL2ErrorSq_eq_sq_relativeL2Error`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory NumericalAnalysis Set UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal

namespace Papers.arxiv_2102_06485

/-! ### 1. Continuum 2D Bond-Based Peridynamic Model -/

section ContinuumModel

/-- Nonlocal bond-based pairwise peridynamic integral operator on `V ⊆ ℝ²`:
`(pairwisePeridynamicOp V f u) x = ∫ x' in V, f (x' - x) (u x' - u x)`. -/
noncomputable def pairwisePeridynamicOp (V : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x' in V, f (x' - x) (u x' - u x)

/-- Function-level definitional expansion of `pairwisePeridynamicOp`. -/
theorem pairwisePeridynamicOp_def (V : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pairwisePeridynamicOp V f u = fun x ↦ ∫ x' in V, f (x' - x) (u x' - u x) := by rfl

/-- Pointwise evaluation formula for `pairwisePeridynamicOp`. -/
@[simp, grind =]
theorem pairwisePeridynamicOp_apply (V : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pairwisePeridynamicOp V f u x = ∫ x' in V, f (x' - x) (u x' - u x) := by rfl

/-- On an empty spatial domain, the pairwise peridynamic operator vanishes identically. -/
@[simp]
theorem pairwisePeridynamicOp_empty (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : pairwisePeridynamicOp ∅ f u = 0 := by
  ext x; simp [pairwisePeridynamicOp_apply]

/-- For the identically zero pairwise force function, the peridynamic operator vanishes. -/
@[simp]
theorem pairwisePeridynamicOp_zero_force (V : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : pairwisePeridynamicOp V 0 u = 0 := by
  ext x; simp [pairwisePeridynamicOp_apply]

/-- If `∀ ξ, f ξ 0 = 0`, any spatially constant displacement induces zero peridynamic force. -/
theorem pairwisePeridynamicOp_const_of_map_zero (V : Set (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hf : ∀ ξ, f ξ 0 = 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pairwisePeridynamicOp V f (fun _ ↦ c) x = 0 := by simp [pairwisePeridynamicOp_apply, hf]

/-- If `∀ ξ, f ξ 0 = 0`, the zero displacement field induces zero internal peridynamic force. -/
theorem pairwisePeridynamicOp_zero_of_map_zero (V : Set (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hf : ∀ ξ, f ξ 0 = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : pairwisePeridynamicOp V f 0 x = 0 :=
  pairwisePeridynamicOp_const_of_map_zero V hf 0 x

/-- Classical solution predicate for the continuum 2D bond-based peridynamic Cauchy problem
`ρ(x) ∂²_t u(x, t) = ∫_{x' ∈ V} f(x' - x, u(x', t) - u(x, t)) dx' + b(x, t)` on `V × [0, T]`
with initial displacement `u₀` and initial velocity `v₀`. -/
def IsPeridynamicCauchySolution (T : ℝ) (V : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (f b : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < T ∧ (∀ x ∈ V, 0 < ρ x) ∧ (∀ x ∈ V, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
    (∀ x ∈ V, u 0 x = u₀ x) ∧ (∀ x ∈ V, derivWithin (fun t ↦ u t x) (Set.Icc 0 T) 0 = v₀ x) ∧
    (∀ x ∈ V, ∀ t ∈ Set.Icc 0 T,
      ρ x * iteratedDerivWithin 2 (fun t' ↦ u t' x) (Set.Icc 0 T) t =
        pairwisePeridynamicOp V f (u t) x + b x t)

/-- Definitional expansion of `IsPeridynamicCauchySolution`. -/
theorem isPeridynamicCauchySolution_def (T : ℝ) (V : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (f b : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPeridynamicCauchySolution T V ρ f b u₀ v₀ u ↔
      0 < T ∧ (∀ x ∈ V, 0 < ρ x) ∧ (∀ x ∈ V, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
        (∀ x ∈ V, u 0 x = u₀ x) ∧ (∀ x ∈ V, derivWithin (fun t ↦ u t x) (Set.Icc 0 T) 0 = v₀ x) ∧
        (∀ x ∈ V, ∀ t ∈ Set.Icc 0 T,
          ρ x * iteratedDerivWithin 2 (fun t' ↦ u t' x) (Set.Icc 0 T) t =
            pairwisePeridynamicOp V f (u t) x + b x t) := by rfl

/-- Equivalence characterization of `IsPeridynamicCauchySolution`. -/
@[simp, grind =]
theorem isPeridynamicCauchySolution_iff (T : ℝ) (V : Set (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) (f b : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPeridynamicCauchySolution T V ρ f b u₀ v₀ u ↔
      0 < T ∧ (∀ x ∈ V, 0 < ρ x) ∧ (∀ x ∈ V, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
        (∀ x ∈ V, u 0 x = u₀ x) ∧ (∀ x ∈ V, derivWithin (fun t ↦ u t x) (Set.Icc 0 T) 0 = v₀ x) ∧
        (∀ x ∈ V, ∀ t ∈ Set.Icc 0 T,
          ρ x * iteratedDerivWithin 2 (fun t' ↦ u t' x) (Set.Icc 0 T) t =
            pairwisePeridynamicOp V f (u t) x + b x t) := by rfl

/-- Newton's third-law antisymmetry condition `f (-ξ) (-η) = -f ξ η`. -/
def IsAntisymmetricForce (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ ξ η, f (-ξ) (-η) = -f ξ η

/-- Definitional expansion of `IsAntisymmetricForce`. -/
theorem isAntisymmetricForce_def (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsAntisymmetricForce f ↔ ∀ ξ η, f (-ξ) (-η) = -f ξ η := by rfl

/-- Equivalence characterization of `IsAntisymmetricForce`. -/
@[simp, grind =]
theorem isAntisymmetricForce_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsAntisymmetricForce f ↔ ∀ ξ η, f (-ξ) (-η) = -f ξ η := by rfl

/-- Finite-range horizon cutoff property: `f ξ η = 0` whenever `δ < ‖ξ‖`. -/
def HasHorizonCutoff (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ∀ ξ η, δ < ‖ξ‖ → f ξ η = 0

/-- Definitional expansion of `HasHorizonCutoff`. -/
theorem hasHorizonCutoff_def (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    HasHorizonCutoff δ f ↔ ∀ ξ η, δ < ‖ξ‖ → f ξ η = 0 := by rfl

/-- Equivalence characterization of `HasHorizonCutoff`. -/
@[simp, grind =]
theorem hasHorizonCutoff_iff (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    HasHorizonCutoff δ f ↔ ∀ ξ η, δ < ‖ξ‖ → f ξ η = 0 := by rfl

/-- **Global linear momentum balance**: if `f` is antisymmetric and the pairwise bond force is
integrable on `V × V`, then `∫ x in V, pairwisePeridynamicOp V f u x = 0`. -/
theorem integral_pairwisePeridynamicOp_eq_zero {V : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsAntisymmetricForce f)
    (hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        f (p.2 - p.1) (u p.2 - u p.1))
      ((MeasureTheory.volume.restrict V).prod (MeasureTheory.volume.restrict V))) :
    ∫ x in V, pairwisePeridynamicOp V f u x = 0 := by
  let μ := MeasureTheory.volume.restrict V
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ f (p.2 - p.1) (u p.2 - u p.1)
  have hswap : ∫ x, (∫ x', F (x, x') ∂μ) ∂μ = ∫ x', (∫ x, F (x, x') ∂μ) ∂μ :=
    MeasureTheory.integral_integral_swap hint
  have hanti (x' x : EuclideanSpace ℝ (Fin 2)) : F (x, x') = -F (x', x) := by
    have h := hf (x - x') (u x - u x'); simp only [F, neg_sub] at h ⊢; linarith
  have hneg : ∫ x', (∫ x, F (x, x') ∂μ) ∂μ = -∫ x', (∫ x, F (x', x) ∂μ) ∂μ :=
    (integral_congr_ae (.of_forall fun x' ↦
      integral_congr_ae (.of_forall fun x ↦ hanti x' x))).trans (by simp_rw [integral_neg])
  change ∫ x, (∫ x', F (x, x') ∂μ) ∂μ = 0
  linarith

/-- **Finite-horizon ball reduction**: for measurable `V` and `HasHorizonCutoff δ f`, the nonlocal
integral over `V` reduces to `V ∩ Metric.closedBall x δ`. -/
theorem pairwisePeridynamicOp_eq_setIntegral_inter_closedBall
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : MeasurableSet V) {δ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hf : HasHorizonCutoff δ f)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pairwisePeridynamicOp V f u x =
      ∫ x' in V ∩ Metric.closedBall x δ, f (x' - x) (u x' - u x) := by
  rw [pairwisePeridynamicOp_apply, ← integral_indicator hV,
    ← integral_indicator (hV.inter measurableSet_closedBall)]
  congr 1; ext x'
  by_cases hxV : x' ∈ V
  · by_cases hxB : x' ∈ Metric.closedBall x δ
    · have hxVB : x' ∈ V ∩ Metric.closedBall x δ := ⟨hxV, hxB⟩
      rw [Set.indicator_of_mem hxV, Set.indicator_of_mem hxVB]
    · have hxVB : x' ∉ V ∩ Metric.closedBall x δ := fun h ↦ hxB h.2
      have hlt : δ < ‖x' - x‖ := by rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hxB
      rw [Set.indicator_of_mem hxV, Set.indicator_of_notMem hxVB, hf _ _ hlt]
  · have hxVB : x' ∉ V ∩ Metric.closedBall x δ := fun h ↦ hxV h.1
    rw [Set.indicator_of_notMem hxV, Set.indicator_of_notMem hxVB]

/-- Separable convolution-type pairwise force `f(ξ, η) = C(ξ) w(η)`. -/
def separableForce (C : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℝ := C ξ * w η

/-- Definitional expansion of `separableForce`. -/
theorem separableForce_def (C : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ℝ → ℝ) :
    separableForce C w = fun ξ η ↦ C ξ * w η := by rfl

/-- Pointwise evaluation formula for `separableForce`. -/
@[simp, grind =]
theorem separableForce_apply (C : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : separableForce C w ξ η = C ξ * w η := by rfl

/-- Admissibility predicate for a peridynamic micromodulus kernel `C` with horizon `δ`:
nonnegative, even (`C(-ξ) = C(ξ)`), and vanishing outside the closed ball of radius `δ`. -/
def IsMicromodulus (δ : ℝ) (C : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ ξ, 0 ≤ C ξ) ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, δ < ‖ξ‖ → C ξ = 0)

/-- Definitional expansion of `IsMicromodulus`. -/
theorem isMicromodulus_def (δ : ℝ) (C : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMicromodulus δ C ↔
      (∀ ξ, 0 ≤ C ξ) ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, δ < ‖ξ‖ → C ξ = 0) := by rfl

/-- Equivalence characterization of `IsMicromodulus`. -/
@[simp, grind =]
theorem isMicromodulus_iff (δ : ℝ) (C : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMicromodulus δ C ↔
      (∀ ξ, 0 ≤ C ξ) ∧ (∀ ξ, C (-ξ) = C ξ) ∧ (∀ ξ, δ < ‖ξ‖ → C ξ = 0) := by rfl

/-- Power-type scalar bond response `w(η) = η ^ r`. -/
def oddPowerResponse (r : ℕ) (η : ℝ) : ℝ := η ^ r

/-- Definitional expansion of `oddPowerResponse`. -/
theorem oddPowerResponse_def (r : ℕ) : oddPowerResponse r = fun η : ℝ ↦ η ^ r := by rfl

/-- Pointwise evaluation formula for `oddPowerResponse`. -/
@[simp, grind =]
theorem oddPowerResponse_apply (r : ℕ) (η : ℝ) : oddPowerResponse r η = η ^ r := by rfl

/-- Linear constitutive specialization: `oddPowerResponse 1 η = η`. -/
theorem oddPowerResponse_one (η : ℝ) : oddPowerResponse 1 η = η := by
  rw [oddPowerResponse_apply, pow_one]

/-- Nonlinear power-type peridynamic integral operator on `V ⊆ ℝ²` built from micromodulus `C`
and power exponent `r`. -/
noncomputable def nonlinearPeridynamicOp (V : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pairwisePeridynamicOp V (separableForce C (oddPowerResponse r)) u x

/-- Definitional expansion of `nonlinearPeridynamicOp`. -/
theorem nonlinearPeridynamicOp_def (V : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    nonlinearPeridynamicOp V C r u =
      pairwisePeridynamicOp V (separableForce C (oddPowerResponse r)) u := by rfl

/-- Pointwise integral evaluation of `nonlinearPeridynamicOp`. -/
@[simp, grind =]
theorem nonlinearPeridynamicOp_apply (V : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearPeridynamicOp V C r u x = ∫ x' in V, C (x' - x) * (u x' - u x) ^ r := by
  simp [nonlinearPeridynamicOp]

/-- Zero-displacement simplification for `nonlinearPeridynamicOp` at positive exponent `r + 1`. -/
@[simp]
theorem nonlinearPeridynamicOp_zero_disp (V : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℕ) :
    nonlinearPeridynamicOp V C (r + 1) 0 = 0 := by ext x; simp [nonlinearPeridynamicOp_apply]

/-- When `C` is even and `r` is odd, `separableForce C (oddPowerResponse r)` is antisymmetric. -/
theorem isAntisymmetricForce_separableForce_oddPowerResponse
    {C : EuclideanSpace ℝ (Fin 2) → ℝ} (hC : ∀ ξ, C (-ξ) = C ξ) {r : ℕ} (hr : Odd r) :
    IsAntisymmetricForce (separableForce C (oddPowerResponse r)) := by
  intro ξ η; simp only [separableForce_apply, oddPowerResponse_apply, hC ξ, hr.neg_pow, mul_neg]

/-- Any separable force built from `IsMicromodulus δ C` inherits `HasHorizonCutoff δ`. -/
theorem hasHorizonCutoff_separableForce {δ : ℝ} {C : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hC : IsMicromodulus δ C) (w : ℝ → ℝ) : HasHorizonCutoff δ (separableForce C w) := by
  intro ξ η hδ; simp only [separableForce_apply, hC.2.2 ξ hδ, zero_mul]

end ContinuumModel

/-! ### 2. Periodic 2D Lamina `[a, b]²`, Convolution Expansion, and Fourier Multiplier Form -/

section PeriodicLamina

private instance instIsNegInvariantVolumeTorus2 :
    (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact Measure.pi.isNegInvariant _

/-- The closed square lamina `[a, b] × [a, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
def laminaSquare (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc a b}

/-- Definitional expansion of `laminaSquare`. -/
theorem laminaSquare_def (a b : ℝ) :
    laminaSquare a b = {x | ∀ i : Fin 2, x i ∈ Set.Icc a b} := by rfl

/-- Membership characterization for `laminaSquare`. -/
@[simp, grind =]
theorem mem_laminaSquare {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ laminaSquare a b ↔ ∀ i : Fin 2, x i ∈ Set.Icc a b := by rfl

/-- Coordinate chart mapping `x ∈ ℝ²` onto `UnitAddTorus (Fin 2)` by normalizing `[a, b]²` to
`[0, 1]²` modulo `ℤ²`: `i ↦ ((x i - a) / (b - a) : UnitAddCircle)`. -/
noncomputable def laminaTorusChart (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    UnitAddTorus (Fin 2) := fun i ↦ (((x i - a) / (b - a) : ℝ) : UnitAddCircle)

/-- Definitional expansion of `laminaTorusChart`. -/
theorem laminaTorusChart_def (a b : ℝ) :
    laminaTorusChart a b = fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
      (((x i - a) / (b - a) : ℝ) : UnitAddCircle) := by rfl

/-- Coordinatewise evaluation of `laminaTorusChart`. -/
@[simp, grind =]
theorem laminaTorusChart_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    laminaTorusChart a b x i = (((x i - a) / (b - a) : ℝ) : UnitAddCircle) := by rfl

/-- `laminaTorusChart a b` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_laminaTorusChart (a b : ℝ) : Continuous (laminaTorusChart a b) := by
  refine continuous_pi fun i ↦ continuous_quotient_mk'.comp ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).sub continuous_const).div_const (b - a)

private theorem laminaIoc_ae_eq_laminaSquare {a b : ℝ} :
    ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc a b} :
        Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[MeasureTheory.volume] laminaSquare a b := by
  let Qoc : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Ioc a b}
  have hQoc_meas : MeasurableSet Qoc := by
    simp only [Qoc, Set.ofPred_forall]
    exact .iInter fun i ↦
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hvol_oc : MeasureTheory.volume Qoc = ENNReal.ofReal (b - a) ^ 2 := by
    have hpre : Qoc = (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioc a b) := by
      ext x; simp only [Qoc, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Ioc, sq]
  have hvol_cc : MeasureTheory.volume (laminaSquare a b) = ENNReal.ofReal (b - a) ^ 2 := by
    have hpre : laminaSquare a b = (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc a b) := by
      ext x; simp only [laminaSquare_def, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc, sq]
  exact MeasureTheory.ae_eq_of_subset_of_measure_ge
    (fun _ hx i ↦ Set.Ioc_subset_Icc_self (hx i)) (by rw [hvol_oc, hvol_cc])
    hQoc_meas.nullMeasurableSet (by rw [hvol_cc]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem setLIntegral_laminaSquare_eq_periodicBoxMeasure {a b : ℝ} (hab : a < b)
    (f : UnitAddTorus (Fin 2) → ℝ≥0∞) :
    ∫⁻ x in laminaSquare a b, f (laminaTorusChart a b x) =
      ∫⁻ z : UnitAddTorus (Fin 2), f z ∂(UnitAddTorus.periodicBoxMeasure 2 (b - a)) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let Qpi : Set (Fin 2 → ℝ) := {y | ∀ i : Fin 2, y i ∈ Set.Ioc a b}
  rw [← MeasureTheory.setLIntegral_congr laminaIoc_ae_eq_laminaSquare]
  have hstep1 : ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioc a b},
        f (laminaTorusChart a b x) =
      ∫⁻ y in Qpi, f (fun i ↦ (((y i - a) / L : ℝ) : UnitAddCircle)) := by
    simpa [Qpi, L, laminaTorusChart_def] using
      (PiLp.volume_preserving_ofLp (Fin 2)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
        (fun y : Fin 2 → ℝ ↦ f (fun i ↦ (((y i - a) / L : ℝ) : UnitAddCircle))) Qpi
  rw [hstep1]
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ((Homeomorph.addRight (fun _ : Fin 2 ↦ -a)).trans
      (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne')))).toMeasurableEquiv
  have he_apply (y : Fin 2 → ℝ) (i : Fin 2) : e y i = L⁻¹ * (y i - a) := by
    change (L⁻¹ • (y + fun _ : Fin 2 ↦ -a)) i = L⁻¹ * (y i - a); simp [sub_eq_add_neg]
  have he_map : Measure.map e (MeasureTheory.volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal (L ^ 2) • (MeasureTheory.volume : Measure (Fin 2 → ℝ)) := by
    have htr : Measure.map (Homeomorph.addRight (fun _ : Fin 2 ↦ -a))
        (MeasureTheory.volume : Measure (Fin 2 → ℝ)) = MeasureTheory.volume :=
      (MeasureTheory.measurePreserving_add_right
        (MeasureTheory.volume : Measure (Fin 2 → ℝ)) (fun _ : Fin 2 ↦ -a)).map_eq
    have hcomp : Measure.map e (MeasureTheory.volume : Measure (Fin 2 → ℝ)) =
        Measure.map (fun z : Fin 2 → ℝ ↦ L⁻¹ • z)
          (Measure.map (Homeomorph.addRight (fun _ : Fin 2 ↦ -a)) MeasureTheory.volume) :=
      (Measure.map_map (continuous_const_smul L⁻¹).measurable
        (Homeomorph.addRight _).continuous.measurable).symm
    rw [hcomp, htr, Measure.map_addHaar_smul MeasureTheory.volume (inv_ne_zero hL.ne'),
      Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL 2)]
  let Q1 : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | ∀ i : Fin 2, z i ∈ Set.Ioc (0 : ℝ) ((0 : ℝ) + 1)}
  have hpre : e ⁻¹' Q1 = Qpi := by
    ext y; simp only [Q1, Qpi, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, zero_add]
    refine forall_congr' fun i ↦ ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩ <;> rw [he_apply] at *
    · have hpos : 0 < y i - a := (mul_pos_iff_of_pos_left (inv_pos.mpr hL)).mp h0
      have hle := mul_le_mul_of_nonneg_left h1 hL.le
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, mul_one] at hle
      exact ⟨sub_pos.mp hpos, by linarith⟩
    · refine ⟨mul_pos (inv_pos.mpr hL) (sub_pos.mpr ha), ?_⟩
      exact (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hL).le).trans_eq
        (inv_mul_cancel₀ hL.ne')
  have hfn (y : Fin 2 → ℝ) : f (fun i ↦ (((y i - a) / L : ℝ) : UnitAddCircle)) =
      f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) := by congr 1; ext i; rw [he_apply, div_eq_inv_mul]
  simp_rw [hfn]
  have hmap_eq : ∫⁻ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
      ∫⁻ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle))
        ∂(Measure.map e MeasureTheory.volume) := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map
      (fun z : Fin 2 → ℝ ↦ f (fun i ↦ ((z i : ℝ) : UnitAddCircle)))]
  rw [← hpre, hmap_eq, he_map, Measure.restrict_smul, lintegral_smul_measure,
    UnitAddTorus.periodicBoxMeasure_def, lintegral_smul_measure]
  congr 1; rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.lintegral_preimage f (fun _ ↦ 0)).symm

/-- Pushing forward Lebesgue measure restricted to `laminaSquare a b` (`a < b`) along
`laminaTorusChart a b` yields `UnitAddTorus.periodicBoxMeasure 2 (b - a)`. -/
theorem measure_map_laminaTorusChart {a b : ℝ} (hab : a < b) :
    Measure.map (laminaTorusChart a b) (MeasureTheory.volume.restrict (laminaSquare a b)) =
      UnitAddTorus.periodicBoxMeasure 2 (b - a) := by
  ext s hs
  rw [Measure.map_apply (continuous_laminaTorusChart a b).measurable hs]
  have h1 := setLIntegral_laminaSquare_eq_periodicBoxMeasure hab (s.indicator 1)
  have hcomp :
      (fun x ↦ (s.indicator (1 : UnitAddTorus (Fin 2) → ℝ≥0∞)) (laminaTorusChart a b x)) =
        (laminaTorusChart a b ⁻¹' s).indicator 1 := rfl
  rw [hcomp, lintegral_indicator ((continuous_laminaTorusChart a b).measurable hs),
    lintegral_indicator hs] at h1
  simpa using h1

/-- **Euclidean-to-torus integral identity** (integrable form): for `a < b` and `g` integrable on
`UnitAddTorus.periodicBoxMeasure 2 (b - a)`, integrating `g ∘ laminaTorusChart a b` over `[a, b]²`
equals integrating `g` against `UnitAddTorus.periodicBoxMeasure 2 (b - a)`. -/
theorem setIntegral_laminaSquare_eq_periodicBoxMeasure {a b : ℝ} (hab : a < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : UnitAddTorus (Fin 2) → E}
    (hg : Integrable g (UnitAddTorus.periodicBoxMeasure 2 (b - a))) :
    ∫ x in laminaSquare a b, g (laminaTorusChart a b x) =
      ∫ z, g z ∂(UnitAddTorus.periodicBoxMeasure 2 (b - a)) := by
  have hmap := measure_map_laminaTorusChart hab
  rw [← hmap]
  exact (MeasureTheory.integral_map (continuous_laminaTorusChart a b).measurable.aemeasurable
    (hmap.symm ▸ hg.aestronglyMeasurable)).symm

/-- **Euclidean-to-torus integral identity** (continuous form): for `a < b` and continuous `g` on
`UnitAddTorus (Fin 2)`, integrating `g ∘ laminaTorusChart a b` over `[a, b]²` equals integrating `g`
against `UnitAddTorus.periodicBoxMeasure 2 (b - a)`. -/
theorem setIntegral_laminaSquare_of_continuous {a b : ℝ} (hab : a < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : UnitAddTorus (Fin 2) → E} (hg : Continuous g) :
    ∫ x in laminaSquare a b, g (laminaTorusChart a b x) =
      ∫ z, g z ∂(UnitAddTorus.periodicBoxMeasure 2 (b - a)) :=
  setIntegral_laminaSquare_eq_periodicBoxMeasure hab
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Scaled 2D periodic convolution on `UnitAddTorus (Fin 2)` with respect to
`UnitAddTorus.periodicBoxMeasure 2 L`. -/
noncomputable def periodicBoxConv (L : ℝ) (C g : UnitAddTorus (Fin 2) → ℝ)
    (x : UnitAddTorus (Fin 2)) : ℝ :=
  ∫ y, C (x - y) * g y ∂(UnitAddTorus.periodicBoxMeasure 2 L)

/-- Function-level definitional expansion of `periodicBoxConv`. -/
theorem periodicBoxConv_def (L : ℝ) (C g : UnitAddTorus (Fin 2) → ℝ) :
    periodicBoxConv L C g =
      fun x ↦ ∫ y, C (x - y) * g y ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- Pointwise evaluation formula for `periodicBoxConv`. -/
@[simp, grind =]
theorem periodicBoxConv_apply (L : ℝ) (C g : UnitAddTorus (Fin 2) → ℝ)
    (x : UnitAddTorus (Fin 2)) :
    periodicBoxConv L C g x =
      ∫ y, C (x - y) * g y ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- Total periodic micromodulus mass `γ = ∫ y, C y ∂(periodicBoxMeasure 2 L)`. -/
noncomputable def micromodulusMass (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) : ℝ :=
  ∫ y, C y ∂(UnitAddTorus.periodicBoxMeasure 2 L)

/-- Definitional expansion of `micromodulusMass`. -/
theorem micromodulusMass_def (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) :
    micromodulusMass L C = ∫ y, C y ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- The micromodulus mass of the zero kernel is zero. -/
@[simp, grind =]
theorem micromodulusMass_zero (L : ℝ) : micromodulusMass L 0 = 0 := by simp [micromodulusMass_def]

/-- Periodic nonlinear power-type peridynamic operator on `UnitAddTorus (Fin 2)` with period `L`:
`(periodicPeridynamicOp L C r u) x = ∫ y, C (y - x) * (u y - u x) ^ r ∂(periodicBoxMeasure 2 L)`. -/
noncomputable def periodicPeridynamicOp (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (u : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) : ℝ :=
  ∫ y, C (y - x) * (u y - u x) ^ r ∂(UnitAddTorus.periodicBoxMeasure 2 L)

/-- Function-level definitional expansion of `periodicPeridynamicOp`. -/
theorem periodicPeridynamicOp_def (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (u : UnitAddTorus (Fin 2) → ℝ) :
    periodicPeridynamicOp L C r u =
      fun x ↦ ∫ y, C (y - x) * (u y - u x) ^ r ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- Pointwise evaluation formula for `periodicPeridynamicOp`. -/
@[simp, grind =]
theorem periodicPeridynamicOp_apply (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (u : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) :
    periodicPeridynamicOp L C r u x =
      ∫ y, C (y - x) * (u y - u x) ^ r ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

private lemma integrable_vol_of_periodicBoxMeasure {L : ℝ} (hL : 0 < L)
    {E : Type*} [NormedAddCommGroup E] {f : UnitAddTorus (Fin 2) → E}
    (hf : Integrable f (UnitAddTorus.periodicBoxMeasure 2 L)) :
    Integrable f (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))) := by
  have hne : ENNReal.ofReal (L ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (pow_pos hL 2)
  rwa [UnitAddTorus.periodicBoxMeasure_def, integrable_smul_measure hne ENNReal.ofReal_ne_top] at hf

private lemma integrable_periodicBoxMeasure_of_vol {L : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin 2) → E} (hf : Integrable f MeasureTheory.volume) :
    Integrable f (UnitAddTorus.periodicBoxMeasure 2 L) := by
  rw [UnitAddTorus.periodicBoxMeasure_def]; exact hf.smul_measure ENNReal.ofReal_ne_top

private lemma integrable_shift_mul_continuous {L : ℝ} (hL : 0 < L)
    {C g : UnitAddTorus (Fin 2) → ℝ}
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L)) (hg : Continuous g)
    (x : UnitAddTorus (Fin 2)) :
    Integrable (fun y ↦ C (x - y) * g y) (UnitAddTorus.periodicBoxMeasure 2 L) := by
  have hC_shift :=
    ((MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))).measurePreserving_sub_left
      x).integrable_comp_of_integrable (integrable_vol_of_periodicBoxMeasure hL hC)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact integrable_periodicBoxMeasure_of_vol
    ((hC_shift.bdd_mul hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hM y (Set.mem_univ y))).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))

private lemma finset_range_split_odd {α : Type*} [AddCommMonoid α] {r : ℕ} (hr : 1 ≤ r)
    (F : ℕ → α) :
    ∑ ℓ ∈ Finset.range (r + 1), F ℓ = F 0 + (∑ ℓ ∈ Finset.Icc 1 (r - 1), F ℓ) + F r := by
  have h0_not : 0 ∉ Finset.Icc 1 (r - 1) := by simp
  have hr_not : r ∉ insert 0 (Finset.Icc 1 (r - 1)) := by simp; omega
  have heq : Finset.range (r + 1) = insert r (insert 0 (Finset.Icc 1 (r - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [heq, Finset.sum_insert hr_not, Finset.sum_insert h0_not]; abel

/-- **Exact binomial-convolution expansion** of `periodicPeridynamicOp` for `0 < L`, odd `r`, even
integrable `C`, and continuous `u`. -/
theorem periodicPeridynamicOp_eq_binomial_conv {L : ℝ} (hL : 0 < L) {r : ℕ} (hr : Odd r)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (x : UnitAddTorus (Fin 2)) :
    periodicPeridynamicOp L C r u x =
      periodicBoxConv L C (fun y ↦ u y ^ r) x +
        (∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * u x ^ ℓ *
            periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x) -
        micromodulusMass L C * u x ^ r := by
  have hpt (y : UnitAddTorus (Fin 2)) : C (y - x) * (u y - u x) ^ r =
      ∑ ℓ ∈ Finset.range (r + 1),
        (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * u x ^ ℓ * (C (x - y) * u y ^ (r - ℓ)) := by
    have hCe : C (y - x) = C (x - y) := by simpa only [neg_sub] using hC_even (x - y)
    have hbin : (u y - u x) ^ r =
        ∑ ℓ ∈ Finset.range (r + 1), (-u x) ^ ℓ * u y ^ (r - ℓ) * (r.choose ℓ : ℝ) := by
      rw [sub_eq_neg_add, add_pow]
    rw [hCe, hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show -u x = (-1 : ℝ) * u x by ring, mul_pow]; ring
  rw [periodicPeridynamicOp_apply]; simp_rw [hpt]
  rw [integral_finsetSum _ fun ℓ _ ↦
    (integrable_shift_mul_continuous hL hC (by fun_prop : Continuous fun y ↦ u y ^ (r - ℓ))
      x).const_mul _]
  have hsum : (∑ ℓ ∈ Finset.range (r + 1),
        ∫ y, (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * u x ^ ℓ * (C (x - y) * u y ^ (r - ℓ))
          ∂(UnitAddTorus.periodicBoxMeasure 2 L)) =
      ∑ ℓ ∈ Finset.range (r + 1), (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * u x ^ ℓ *
        periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [integral_const_mul, periodicBoxConv_apply]
  have hmass : periodicBoxConv L C (fun _ ↦ (1 : ℝ)) x = micromodulusMass L C := by
    rw [periodicBoxConv_apply, micromodulusMass_def,
      UnitAddTorus.integral_periodicBoxMeasure_real hL.le,
      UnitAddTorus.integral_periodicBoxMeasure_real hL.le]
    simp only [mul_one]; rw [integral_sub_left_eq_self C MeasureTheory.volume x]
  rw [hsum, finset_range_split_odd hr.pos]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
    Nat.choose_self, hr.neg_one_pow, Nat.sub_self, hmass]
  ring

/-- Linear (`r = 1`) specialization of `periodicPeridynamicOp_eq_binomial_conv`. -/
theorem periodicPeridynamicOp_one_eq {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (x : UnitAddTorus (Fin 2)) :
    periodicPeridynamicOp L C 1 u x =
      periodicBoxConv L C u x - micromodulusMass L C * u x := by
  rw [periodicPeridynamicOp_eq_binomial_conv hL odd_one hC_even hC hu x]; simp

/-- Cubic (`r = 3`) specialization of `periodicPeridynamicOp_eq_binomial_conv`. -/
theorem periodicPeridynamicOp_three_eq {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (x : UnitAddTorus (Fin 2)) :
    periodicPeridynamicOp L C 3 u x =
      periodicBoxConv L C (fun y ↦ u y ^ 3) x -
        3 * u x * periodicBoxConv L C (fun y ↦ u y ^ 2) x +
        3 * u x ^ 2 * periodicBoxConv L C u x - micromodulusMass L C * u x ^ 3 := by
  rw [periodicPeridynamicOp_eq_binomial_conv hL ⟨1, by ring⟩ hC_even hC hu x]
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num; ring

/-! ### 3. Scaled 2D Fourier Transform, Convolution, and Real Multiplier Bridge -/

/-- Scaled 2D Fourier transform on the periodic box of side length `L`:
`periodicBoxFourier L g k = ∫ x, mFourier (-k) x * g x ∂(periodicBoxMeasure 2 L)`. -/
noncomputable def periodicBoxFourier (L : ℝ) (g : UnitAddTorus (Fin 2) → ℂ)
    (k : Fin 2 → ℤ) : ℂ :=
  ∫ x, mFourier (-k) x * g x ∂(UnitAddTorus.periodicBoxMeasure 2 L)

/-- Function-level definitional expansion of `periodicBoxFourier`. -/
theorem periodicBoxFourier_def (L : ℝ) (g : UnitAddTorus (Fin 2) → ℂ) :
    periodicBoxFourier L g =
      fun k ↦ ∫ x, mFourier (-k) x * g x ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- Pointwise evaluation formula for `periodicBoxFourier`. -/
@[simp, grind =]
theorem periodicBoxFourier_apply (L : ℝ) (g : UnitAddTorus (Fin 2) → ℂ) (k : Fin 2 → ℤ) :
    periodicBoxFourier L g k =
      ∫ x, mFourier (-k) x * g x ∂(UnitAddTorus.periodicBoxMeasure 2 L) := by rfl

/-- Scaling relation `periodicBoxFourier L g k = (L ^ 2 : ℂ) * mFourierCoeff g k` for `0 ≤ L`. -/
theorem periodicBoxFourier_eq_mul_mFourierCoeff {L : ℝ} (hL : 0 ≤ L)
    (g : UnitAddTorus (Fin 2) → ℂ) (k : Fin 2 → ℤ) :
    periodicBoxFourier L g k = (L ^ 2 : ℂ) * mFourierCoeff g k := by
  rw [periodicBoxFourier_apply, UnitAddTorus.integral_periodicBoxMeasure hL,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Complex.real_smul, Complex.ofReal_pow]
  simp only [smul_eq_mul]

private lemma coe_periodicBoxConv_eq_mul_torusConv {L : ℝ} (hL : 0 ≤ L)
    (C g : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) :
    (periodicBoxConv L C g x : ℂ) =
      (L ^ 2 : ℂ) * UnitAddTorus.torusConv (fun y ↦ (C y : ℂ)) (fun y ↦ (g y : ℂ)) x := by
  rw [periodicBoxConv_apply, UnitAddTorus.integral_periodicBoxMeasure_real hL,
    Complex.ofReal_mul, Complex.ofReal_pow, UnitAddTorus.torusConv_apply]
  congr 1
  exact (Complex.ofRealLI.integral_comp_comm fun y ↦ C (x - y) * g y).symm.trans
    (by simp only [Complex.ofRealLI_apply, Complex.ofReal_mul])

/-- **2D Periodic Convolution Theorem**: for `0 ≤ L` and `C, g` integrable on
`UnitAddTorus.periodicBoxMeasure 2 L`, `periodicBoxFourier` turns `periodicBoxConv` into
pointwise multiplication. -/
theorem periodicBoxFourier_periodicBoxConv {L : ℝ} (hL : 0 ≤ L)
    {C g : UnitAddTorus (Fin 2) → ℝ}
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    (hg : Integrable g (UnitAddTorus.periodicBoxMeasure 2 L)) (k : Fin 2 → ℤ) :
    periodicBoxFourier L (fun x ↦ (periodicBoxConv L C g x : ℂ)) k =
      periodicBoxFourier L (fun x ↦ (C x : ℂ)) k *
        periodicBoxFourier L (fun x ↦ (g x : ℂ)) k := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [periodicBoxFourier_eq_mul_mFourierCoeff le_rfl,
      periodicBoxFourier_eq_mul_mFourierCoeff le_rfl,
      periodicBoxFourier_eq_mul_mFourierCoeff le_rfl]; norm_num
  · have hC_vol : Integrable (fun x ↦ (C x : ℂ)) MeasureTheory.volume :=
      Complex.ofRealCLM.integrable_comp (integrable_vol_of_periodicBoxMeasure hL_pos hC)
    have hg_vol : Integrable (fun x ↦ (g x : ℂ)) MeasureTheory.volume :=
      Complex.ofRealCLM.integrable_comp (integrable_vol_of_periodicBoxMeasure hL_pos hg)
    rw [periodicBoxFourier_eq_mul_mFourierCoeff hL, periodicBoxFourier_eq_mul_mFourierCoeff hL,
      periodicBoxFourier_eq_mul_mFourierCoeff hL]
    have hfun := funext (coe_periodicBoxConv_eq_mul_torusConv hL C g)
    have hsmul : mFourierCoeff
        (fun x ↦ (L ^ 2 : ℂ) *
          UnitAddTorus.torusConv (fun y ↦ (C y : ℂ)) (fun y ↦ (g y : ℂ)) x) k =
        (L ^ 2 : ℂ) *
          mFourierCoeff (UnitAddTorus.torusConv (fun y ↦ (C y : ℂ)) (fun y ↦ (g y : ℂ))) k := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [smul_eq_mul, mul_left_comm _ (L ^ 2 : ℂ), integral_const_mul]
    rw [hfun, hsmul, UnitAddTorus.mFourierCoeff_torusConv hC_vol hg_vol k]; ring

private lemma hasSum_mFourierCoeff_mul_of_memLp {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 MeasureTheory.volume) (hg : MemLp g 2 MeasureTheory.volume) (k : Fin 2 → ℤ) :
    HasSum (fun m : Fin 2 → ℤ ↦ mFourierCoeff f (k - m) * mFourierCoeff g m)
      (mFourierCoeff (fun x ↦ f x * g x) k) := by
  let μpi : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hvol : (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))) = μpi :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hf_pi : MemLp f 2 μpi := hvol ▸ hf
  have hg_pi : MemLp g 2 μpi := hvol ▸ hg
  have hF_pi : MemLp (fun x ↦ conj (mFourier (-k) x * f x)) 2 μpi :=
    hf_pi.of_le_mul (Complex.continuous_conj.comp_aestronglyMeasurable
        ((mFourier (-k)).continuous.aestronglyMeasurable.mul hf_pi.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ by rw [Complex.norm_conj, norm_mul, norm_mFourier_apply])
  let F : Lp ℂ 2 μpi := hF_pi.toLp _
  let G : Lp ℂ 2 μpi := hg_pi.toLp _
  have hG_coeff (m : Fin 2 → ℤ) : mFourierCoeff G m = mFourierCoeff g m := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hvol]
    exact integral_congr_ae (hg_pi.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; change mFourier (-m) x • (hg_pi.toLp g) x = _; rw [hx])
  have hF_coeff (m : Fin 2 → ℤ) : conj (mFourierCoeff F m) = mFourierCoeff f (k - m) := by
    have h1 : mFourierCoeff F m = ∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x) ∂μpi := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hvol]
      exact integral_congr_ae (hF_pi.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; change mFourier (-m) x • (hF_pi.toLp _) x = _; rw [smul_eq_mul, hx])
    rw [h1, show conj (∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x) ∂μpi) =
        Complex.conjLIE.toLinearIsometry
          (∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x) ∂μpi) from rfl,
      ← Complex.conjLIE.toLinearIsometry.integral_comp_comm,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hvol]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change conj (mFourier (-m) x * conj (mFourier (-k) x * f x)) = mFourier (-(k - m)) x • f x
    rw [map_mul, conj_conj, ← mFourier_neg, neg_neg, ← mul_assoc, ← mFourier_add,
      show m + -k = -(k - m) by abel, smul_eq_mul]
  have hRHS : (∫ x, conj (F x) * G x ∂μpi) = mFourierCoeff (fun x ↦ f x * g x) k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hvol]
    refine integral_congr_ae ?_
    filter_upwards [hF_pi.coeFn_toLp, hg_pi.coeFn_toLp] with x hFx hGx
    change conj ((hF_pi.toLp _) x) * (hg_pi.toLp g) x = mFourier (-k) x • (f x * g x)
    rw [hFx, hGx, conj_conj, smul_eq_mul, mul_assoc]
  have hLHS : (fun m : Fin 2 → ℤ ↦ conj (mFourierCoeff F m) * mFourierCoeff G m) =
      fun m ↦ mFourierCoeff f (k - m) * mFourierCoeff g m :=
    funext fun m ↦ by rw [hF_coeff m, hG_coeff m]
  exact hLHS ▸ hRHS ▸ UnitAddTorus.hasSum_prod_mFourierCoeff F G

private lemma hasSum_periodicBoxFourier_mul {L : ℝ} (hL : 0 < L) {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 MeasureTheory.volume) (hg : MemLp g 2 MeasureTheory.volume) (k : Fin 2 → ℤ) :
    HasSum (fun m : Fin 2 → ℤ ↦
        (L ^ 2 : ℂ)⁻¹ * periodicBoxFourier L f (k - m) * periodicBoxFourier L g m)
      (periodicBoxFourier L (fun x ↦ f x * g x) k) := by
  have hne : (L ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
  rw [periodicBoxFourier_eq_mul_mFourierCoeff hL.le]
  refine ((hasSum_mFourierCoeff_mul_of_memLp hf hg k).mul_left (L ^ 2 : ℂ)).congr_fun fun m ↦ ?_
  rw [periodicBoxFourier_eq_mul_mFourierCoeff hL.le, periodicBoxFourier_eq_mul_mFourierCoeff hL.le]
  field_simp [hne]

private lemma memLp_periodicBoxConv_of_continuous (L : ℝ)
    {C h : UnitAddTorus (Fin 2) → ℝ} (hC : Continuous C) (hh : Continuous h) :
    MemLp (fun x ↦ (periodicBoxConv L C h x : ℂ)) 2 MeasureTheory.volume := by
  have hprod_cont : Continuous (fun p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) ↦
      C (p.1 - p.2) * h p.2) :=
    (hC.comp (continuous_fst.sub continuous_snd)).mul (hh.comp continuous_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hprod_cont.continuousOn
  have haesm : AEStronglyMeasurable (periodicBoxConv L C h) MeasureTheory.volume := by
    rw [periodicBoxConv_def]
    exact hprod_cont.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  exact MemLp.of_bound (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable haesm)
    (B * (UnitAddTorus.periodicBoxMeasure 2 L).real Set.univ)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, periodicBoxConv_apply]
      exact norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun y ↦ hB (x, y) (Set.mem_univ _)))

/-- **Product-to-frequency-convolution identity** for `u^ℓ (C *_V u^{r - ℓ})` on `[0, L]²`
(`0 < L`) with continuous `C` and `u`. -/
theorem hasSum_periodicBoxFourier_pow_mul_conv {L : ℝ} (hL : 0 < L)
    {C u : UnitAddTorus (Fin 2) → ℝ} (hC : Continuous C) (hu : Continuous u)
    (r ℓ : ℕ) (k : Fin 2 → ℤ) :
    HasSum (fun m : Fin 2 → ℤ ↦
        (L ^ 2 : ℂ)⁻¹ * periodicBoxFourier L (fun x ↦ (u x ^ ℓ : ℂ)) (k - m) *
          (periodicBoxFourier L (fun x ↦ (C x : ℂ)) m *
            periodicBoxFourier L (fun x ↦ (u x ^ (r - ℓ) : ℂ)) m))
      (periodicBoxFourier L
        (fun x ↦ (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ)) k) := by
  have hcont : Continuous (fun x ↦ (u x ^ ℓ : ℂ)) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hf : MemLp (fun x ↦ (u x ^ ℓ : ℂ)) 2 MeasureTheory.volume :=
    MemLp.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall fun x ↦ hB x trivial)
  have hg : MemLp (fun x ↦ (periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ)) 2
      MeasureTheory.volume :=
    memLp_periodicBoxConv_of_continuous L hC (by fun_prop)
  have hC_int : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L) :=
    hC.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu_int : Integrable (fun y ↦ u y ^ (r - ℓ)) (UnitAddTorus.periodicBoxMeasure 2 L) :=
    (by fun_prop : Continuous fun y ↦ u y ^ (r - ℓ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpow : (fun x : UnitAddTorus (Fin 2) ↦ (u x ^ (r - ℓ) : ℂ)) =
      fun x ↦ ((u x ^ (r - ℓ) : ℝ) : ℂ) := funext fun x ↦ (Complex.ofReal_pow (u x) _).symm
  refine (hasSum_periodicBoxFourier_mul hL hf hg k).congr_fun fun m ↦ ?_
  rw [periodicBoxFourier_periodicBoxConv hL.le hC_int hu_int m, hpow]

private lemma integrable_mFourier_mul {L : ℝ} {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : Integrable g (UnitAddTorus.periodicBoxMeasure 2 L)) (k : Fin 2 → ℤ) :
    Integrable (fun x ↦ mFourier (-k) x * g x) (UnitAddTorus.periodicBoxMeasure 2 L) :=
  hg.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)

/-- **Fourier-space representation of `periodicPeridynamicOp`** (`0 < L`, odd `r`, even continuous
`C`, continuous `u`). -/
theorem periodicBoxFourier_periodicPeridynamicOp {L : ℝ} (hL : 0 < L) {r : ℕ} (hr : Odd r)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z) (hC : Continuous C)
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (k : Fin 2 → ℤ) :
    periodicBoxFourier L (fun x ↦ (periodicPeridynamicOp L C r u x : ℂ)) k =
      periodicBoxFourier L (fun x ↦ (C x : ℂ)) k *
        periodicBoxFourier L (fun x ↦ (u x ^ r : ℂ)) k +
      (∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
          ∑' m : Fin 2 → ℤ,
            (L ^ 2 : ℂ)⁻¹ * periodicBoxFourier L (fun x ↦ (u x ^ ℓ : ℂ)) (k - m) *
              (periodicBoxFourier L (fun x ↦ (C x : ℂ)) m *
                periodicBoxFourier L (fun x ↦ (u x ^ (r - ℓ) : ℂ)) m)) -
      (micromodulusMass L C : ℂ) * periodicBoxFourier L (fun x ↦ (u x ^ r : ℂ)) k := by
  let μ := UnitAddTorus.periodicBoxMeasure 2 L
  have hC_int : Integrable C μ := hC.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hur_int : Integrable (fun y ↦ u y ^ r) μ :=
    (by fun_prop : Continuous fun y ↦ u y ^ r).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpow : (fun x : UnitAddTorus (Fin 2) ↦ ((u x ^ r : ℝ) : ℂ)) = fun x ↦ (u x ^ r : ℂ) :=
    funext fun x ↦ Complex.ofReal_pow (u x) r
  have hint_conv (m : ℕ) : Integrable (fun x ↦ (periodicBoxConv L C (fun y ↦ u y ^ m) x : ℂ)) μ :=
    integrable_periodicBoxMeasure_of_vol
      ((memLp_periodicBoxConv_of_continuous L hC (by fun_prop)).integrable one_le_two)
  have hint_term (ℓ : ℕ) : Integrable (fun x ↦ (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
      (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ)) μ := by
    have hcont : Continuous (fun x ↦ (u x ^ ℓ : ℂ)) := by fun_prop
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ((hint_conv (r - ℓ)).bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hB x trivial)).const_mul _
  have hint_sum := integrable_finsetSum (Finset.Icc 1 (r - 1)) fun ℓ _ ↦ hint_term ℓ
  have hint_mass : Integrable (fun x ↦ (micromodulusMass L C : ℂ) * (u x ^ r : ℂ)) μ :=
    ((Complex.ofRealCLM.integrable_comp hur_int).congr
      (Filter.Eventually.of_forall fun x ↦ Complex.ofReal_pow (u x) r)).const_mul _
  have h1 := integrable_mFourier_mul (hint_conv r) k
  have h2 := integrable_mFourier_mul hint_sum k
  have h3 := integrable_mFourier_mul hint_mass k
  have hpt : (fun x ↦ mFourier (-k) x * (periodicPeridynamicOp L C r u x : ℂ)) =
      fun x ↦ ((mFourier (-k) x * (periodicBoxConv L C (fun y ↦ u y ^ r) x : ℂ) +
        mFourier (-k) x * (∑ ℓ ∈ Finset.Icc 1 (r - 1), (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
          (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ))) -
        mFourier (-k) x * ((micromodulusMass L C : ℂ) * (u x ^ r : ℂ))) := by
    ext x
    rw [periodicPeridynamicOp_eq_binomial_conv hL hr hC_even hC_int hu x,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sum]
    have hs : (∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * u x ^ ℓ *
          periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℝ) : ℂ)) =
        ∑ ℓ ∈ Finset.Icc 1 (r - 1), (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
          (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hs]; ring
  rw [periodicBoxFourier_apply, hpt, integral_sub (f := fun x ↦ _ + _) (h1.add h2) h3,
    integral_add h1 h2, ← periodicBoxFourier_apply,
    periodicBoxFourier_periodicBoxConv hL.le hC_int hur_int k, hpow]
  have hmid : (∫ x, mFourier (-k) x * (∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
          (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ)) ∂μ) =
      ∑ ℓ ∈ Finset.Icc 1 (r - 1), (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
        ∑' m : Fin 2 → ℤ,
          (L ^ 2 : ℂ)⁻¹ * periodicBoxFourier L (fun x ↦ (u x ^ ℓ : ℂ)) (k - m) *
            (periodicBoxFourier L (fun x ↦ (C x : ℂ)) m *
              periodicBoxFourier L (fun x ↦ (u x ^ (r - ℓ) : ℂ)) m) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun ℓ _ ↦ integrable_mFourier_mul (hint_term ℓ) k]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hc : (fun x ↦ mFourier (-k) x * ((r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
        (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ))) =
        fun x ↦ ((r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ) * (mFourier (-k) x *
          (u x ^ ℓ * periodicBoxConv L C (fun y ↦ u y ^ (r - ℓ)) x : ℂ)) := funext fun _ ↦ by ring
    rw [hc, integral_const_mul, ← periodicBoxFourier_apply,
      ← (hasSum_periodicBoxFourier_pow_mul_conv hL hC hu r ℓ k).tsum_eq]
  have htail : (∫ x, mFourier (-k) x * ((micromodulusMass L C : ℂ) * (u x ^ r : ℂ)) ∂μ) =
      (micromodulusMass L C : ℂ) * periodicBoxFourier L (fun x ↦ (u x ^ r : ℂ)) k := by
    have hc : (fun x ↦ mFourier (-k) x * ((micromodulusMass L C : ℂ) * (u x ^ r : ℂ))) =
        fun x ↦ (micromodulusMass L C : ℂ) * (mFourier (-k) x * (u x ^ r : ℂ)) :=
      funext fun _ ↦ by ring
    rw [hc, integral_const_mul, ← periodicBoxFourier_apply]
  rw [hmid, htail]

private lemma mFourier_apply_neg (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    mFourier k (-z) = conj (mFourier k z) := by
  have hne : mFourier k z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_mFourier_apply]; exact one_ne_zero)
  apply mul_right_cancel₀ hne
  have h1 : mFourier k (-z) * mFourier k z = 1 := by
    rw [← mFourier_apply_add, neg_add_cancel]
    change (∏ i : Fin 2, fourier (k i) (0 : UnitAddCircle)) = 1; simp
  exact h1.trans (by rw [Complex.conj_mul', norm_mFourier_apply, Complex.ofReal_one, one_pow])

private lemma mFourierCoeff_ofReal_eq_cos_add_sin_I {f : UnitAddTorus (Fin 2) → ℝ}
    (hf : Integrable f MeasureTheory.volume) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x ↦ (f x : ℂ)) k =
      ((UnitAddTorus.torusCosCoeff f k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff f k : ℝ) : ℂ) * Complex.I := by
  have hint : Integrable (fun x : UnitAddTorus (Fin 2) ↦ mFourier (-k) x * (f x : ℂ))
      MeasureTheory.volume :=
    (Complex.ofRealCLM.integrable_comp hf).bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
  have hmul : mFourierCoeff (fun x ↦ (f x : ℂ)) k = ∫ z, mFourier (-k) z * (f z : ℂ) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp only [smul_eq_mul]
  apply Complex.ext
  · rw [hmul, show (∫ z, mFourier (-k) z * (f z : ℂ)).re =
        Complex.reCLM (∫ z, mFourier (-k) z * (f z : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint, UnitAddTorus.torusCosCoeff_def]
    simp [Complex.mul_re, smul_eq_mul]
  · rw [hmul, show (∫ z, mFourier (-k) z * (f z : ℂ)).im =
        Complex.imCLM (∫ z, mFourier (-k) z * (f z : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint, UnitAddTorus.torusSinCoeff_def]
    simp [Complex.mul_im, smul_eq_mul]

private lemma periodicBoxFourier_even_real_sub_mass {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L)) (k : Fin 2 → ℤ) :
    periodicBoxFourier L (fun z ↦ (C z : ℂ)) k - (micromodulusMass L C : ℂ) =
      ((∫ z, C z * ((mFourier k z).re - 1) ∂(UnitAddTorus.periodicBoxMeasure 2 L) : ℝ) : ℂ) := by
  let μ := UnitAddTorus.periodicBoxMeasure 2 L
  have hint_c : Integrable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z * (C z : ℂ)) μ :=
    integrable_mFourier_mul (Complex.ofRealCLM.integrable_comp hC) k
  have him_zero : (periodicBoxFourier L (fun z ↦ (C z : ℂ)) k).im = 0 := by
    rw [periodicBoxFourier_apply,
      show (∫ z, mFourier (-k) z * (C z : ℂ) ∂μ).im =
        Complex.imCLM (∫ z, mFourier (-k) z * (C z : ℂ) ∂μ) from rfl,
      ← Complex.imCLM.integral_comp_comm hint_c,
      UnitAddTorus.integral_periodicBoxMeasure_real hL.le]
    let g : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (mFourier (-k) z).im * C z
    have hg_eq : (∫ z : UnitAddTorus (Fin 2), Complex.imCLM (mFourier (-k) z * (C z : ℂ))) =
        ∫ z, g z :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [g, Complex.mul_im])
    have hneg := integral_neg_eq_self g (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2)))
    have hodd : (∫ z, g (-z)) = -∫ z, g z :=
      (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [g]; rw [mFourier_apply_neg (-k) z, conj_im, hC_even z, neg_mul])).trans
        (integral_neg g)
    have hJ : ∫ z, g z = 0 := by linarith
    rw [hg_eq, hJ, mul_zero]
  have hre : (periodicBoxFourier L (fun z ↦ (C z : ℂ)) k).re =
      ∫ z, C z * (mFourier k z).re ∂μ := by
    rw [periodicBoxFourier_apply,
      show (∫ z, mFourier (-k) z * (C z : ℂ) ∂μ).re =
        Complex.reCLM (∫ z, mFourier (-k) z * (C z : ℂ) ∂μ) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [Complex.mul_re, mFourier_neg, mul_comm])
  have hCre : Integrable (fun z ↦ C z * (mFourier k z).re) μ :=
    (hC.bdd_mul (Complex.continuous_re.comp (mFourier k).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦
        (Complex.abs_re_le_norm (mFourier k z)).trans (norm_mFourier_apply k z).le)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  apply Complex.ext
  · rw [sub_re, hre, ofReal_re, ofReal_re, micromodulusMass_def, ← integral_sub hCre hC]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  · rw [sub_im, him_zero, ofReal_im, ofReal_im, sub_zero]

private lemma mFourierCoeff_periodicPeridynamicOp_one {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x ↦ (periodicPeridynamicOp L C 1 u x : ℂ)) k =
      ((∫ z, C z * ((mFourier k z).re - 1) ∂(UnitAddTorus.periodicBoxMeasure 2 L) : ℝ) : ℂ) *
        mFourierCoeff (fun x ↦ (u x : ℂ)) k ∧
      Integrable (periodicPeridynamicOp L C 1 u) MeasureTheory.volume := by
  have hC_vol := integrable_vol_of_periodicBoxMeasure hL hC
  have hu_vol : Integrable u MeasureTheory.volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hC_c : Integrable (fun z ↦ (C z : ℂ)) MeasureTheory.volume :=
    Complex.ofRealCLM.integrable_comp hC_vol
  have hu_c : Integrable (fun z ↦ (u z : ℂ)) MeasureTheory.volume :=
    Complex.ofRealCLM.integrable_comp hu_vol
  have hconv_c : Integrable (fun x ↦ (periodicBoxConv L C u x : ℂ)) MeasureTheory.volume := by
    rw [funext (coe_periodicBoxConv_eq_mul_torusConv hL.le C u)]
    exact (UnitAddTorus.integrable_torusConv hC_c hu_c).const_mul _
  have hconv_r : Integrable (periodicBoxConv L C u) MeasureTheory.volume := by
    simpa only [Complex.reCLM_apply, ofReal_re] using Complex.reCLM.integrable_comp hconv_c
  have hop_eq := funext (periodicPeridynamicOp_one_eq hL hC_even hC hu)
  have hop_vol : Integrable (periodicPeridynamicOp L C 1 u) MeasureTheory.volume := by
    rw [hop_eq]; exact hconv_r.sub (hu_vol.const_mul _)
  refine ⟨?_, hop_vol⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [← periodicBoxFourier_eq_mul_mFourierCoeff hL.le, ← mul_assoc,
    mul_comm (L ^ 2 : ℂ), mul_assoc, ← periodicBoxFourier_eq_mul_mFourierCoeff hL.le,
    ← periodicBoxFourier_even_real_sub_mass hL hC_even hC k, hop_eq, periodicBoxFourier_apply]
  have h1 := integrable_mFourier_mul (integrable_periodicBoxMeasure_of_vol (L := L) hconv_c) k
  have h2 := (integrable_mFourier_mul (integrable_periodicBoxMeasure_of_vol (L := L) hu_c)
    k).const_mul (micromodulusMass L C : ℂ)
  have hsplit : (fun x ↦ mFourier (-k) x *
      ((periodicBoxConv L C u x - micromodulusMass L C * u x : ℝ) : ℂ)) =
      fun x ↦ mFourier (-k) x * (periodicBoxConv L C u x : ℂ) -
        (micromodulusMass L C : ℂ) * (mFourier (-k) x * (u x : ℂ)) :=
    funext fun _ ↦ by push_cast; ring
  rw [hsplit, integral_sub h1 h2, integral_const_mul, ← periodicBoxFourier_apply,
    ← periodicBoxFourier_apply,
    periodicBoxFourier_periodicBoxConv hL.le hC
      (integrable_periodicBoxMeasure_of_vol (L := L) hu_vol) k, sub_mul]

/-- **Real cosine Fourier multiplier bridge** for `periodicPeridynamicOp L C 1 u`. -/
theorem torusCosCoeff_periodicPeridynamicOp_one {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff (periodicPeridynamicOp L C 1 u) k =
      (∫ z, C z * ((mFourier k z).re - 1) ∂(UnitAddTorus.periodicBoxMeasure 2 L)) *
        UnitAddTorus.torusCosCoeff u k := by
  obtain ⟨hm, hop_vol⟩ := mFourierCoeff_periodicPeridynamicOp_one hL hC_even hC hu k
  have hu_vol : Integrable u MeasureTheory.volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mFourierCoeff_ofReal_eq_cos_add_sin_I hop_vol k,
    mFourierCoeff_ofReal_eq_cos_add_sin_I hu_vol k] at hm
  simpa only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, mul_add, ← mul_assoc,
    ← ofReal_mul] using congrArg Complex.re hm

/-- **Real sine Fourier multiplier bridge** for `periodicPeridynamicOp L C 1 u`. -/
theorem torusSinCoeff_periodicPeridynamicOp_one {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hC : Integrable C (UnitAddTorus.periodicBoxMeasure 2 L))
    {u : UnitAddTorus (Fin 2) → ℝ} (hu : Continuous u) (k : Fin 2 → ℤ) :
    UnitAddTorus.torusSinCoeff (periodicPeridynamicOp L C 1 u) k =
      (∫ z, C z * ((mFourier k z).re - 1) ∂(UnitAddTorus.periodicBoxMeasure 2 L)) *
        UnitAddTorus.torusSinCoeff u k := by
  obtain ⟨hm, hop_vol⟩ := mFourierCoeff_periodicPeridynamicOp_one hL hC_even hC hu k
  have hu_vol : Integrable u MeasureTheory.volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mFourierCoeff_ofReal_eq_cos_add_sin_I hop_vol k,
    mFourierCoeff_ofReal_eq_cos_add_sin_I hu_vol k] at hm
  simpa only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, mul_add, ← mul_assoc,
    ← ofReal_mul] using congrArg Complex.im hm

/-- Nonpositivity of the linear peridynamic Fourier symbol when `∀ z, 0 ≤ C z`:
`∫ z, C z * ((mFourier k z).re - 1) ∂(periodicBoxMeasure 2 L) ≤ 0`. -/
theorem integral_micromodulus_mFourier_re_sub_one_nonpos (L : ℝ)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_nonneg : ∀ z, 0 ≤ C z) (k : Fin 2 → ℤ) :
    ∫ z, C z * ((mFourier k z).re - 1) ∂(UnitAddTorus.periodicBoxMeasure 2 L) ≤ 0 := by
  refine integral_nonpos fun z ↦ mul_nonpos_of_nonneg_of_nonpos (hC_nonneg z) ?_
  have hle := (le_abs_self (mFourier k z).re).trans
    ((Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k z))
  linarith

end PeriodicLamina

/-! ### 4. Equidistant 2D Collocation Grid, Discrete DFT Operator, and Relative `L²` Error -/

section CollocationAndDFT

/-- Equidistant 2D spatial collocation node `x_n = (a + n₀ Δx, a + n₁ Δx)`. -/
noncomputable def collocationPoint (a dx : ℝ) (n : Fin 2 → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ a + (n i : ℝ) * dx

/-- Definitional expansion of `collocationPoint`. -/
theorem collocationPoint_def (a dx : ℝ) (n : Fin 2 → ℕ) :
    collocationPoint a dx n = WithLp.toLp 2 (fun i ↦ a + (n i : ℝ) * dx) := by rfl

/-- Coordinatewise evaluation of `collocationPoint`. -/
@[simp, grind =]
theorem collocationPoint_apply (a dx : ℝ) (n : Fin 2 → ℕ) (i : Fin 2) :
    collocationPoint a dx n i = a + (n i : ℝ) * dx := by rfl

/-- Discrete 2D circular convolution `(discreteCircConv2D K U) n = ∑ m, K (n - m) * U m`. -/
def discreteCircConv2D {M : ℕ} [NeZero M] (K U : (Fin 2 → ZMod M) → ℝ)
    (n : Fin 2 → ZMod M) : ℝ := ∑ m : Fin 2 → ZMod M, K (n - m) * U m

/-- Function-level definitional expansion of `discreteCircConv2D`. -/
theorem discreteCircConv2D_def {M : ℕ} [NeZero M] (K U : (Fin 2 → ZMod M) → ℝ) :
    discreteCircConv2D K U = fun n ↦ ∑ m : Fin 2 → ZMod M, K (n - m) * U m := by rfl

/-- Pointwise evaluation formula for `discreteCircConv2D`. -/
@[simp, grind =]
theorem discreteCircConv2D_apply {M : ℕ} [NeZero M] (K U : (Fin 2 → ZMod M) → ℝ)
    (n : Fin 2 → ZMod M) :
    discreteCircConv2D K U n = ∑ m : Fin 2 → ZMod M, K (n - m) * U m := by rfl

private lemma piDFT_discreteCircConv2D {M : ℕ} [NeZero M] (K U : (Fin 2 → ZMod M) → ℝ)
    (k : Fin 2 → ZMod M) :
    ZMod.piDFT (fun n ↦ (discreteCircConv2D K U n : ℂ)) k =
      ZMod.piDFT (fun n ↦ (K n : ℂ)) k * ZMod.piDFT (fun n ↦ (U n : ℂ)) k := by
  rw [ZMod.piDFT_apply, ZMod.piDFT_apply, ZMod.piDFT_apply]
  have hcast :
      (∑ s : Fin 2 → ZMod M, star (ZMod.piAddChar M k s) * (discreteCircConv2D K U s : ℂ)) =
        ∑ m : Fin 2 → ZMod M, ∑ s : Fin 2 → ZMod M,
          star (ZMod.piAddChar M k s) * ((K (s - m) : ℂ) * (U m : ℂ)) := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [discreteCircConv2D_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.ofReal_mul]
  rw [hcast, mul_comm (∑ s : Fin 2 → ZMod M, star (ZMod.piAddChar M k s) * (K s : ℂ)),
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Fintype.sum_equiv (Equiv.subRight m) _ _ fun s ↦ ?_
  have hadd : ZMod.piAddChar M k s = ZMod.piAddChar M k (s - m) * ZMod.piAddChar M k m := by
    conv_lhs => rw [show s = (s - m) + m by abel]
    exact (ZMod.piAddChar M k).map_add_eq_mul (s - m) m
  simp only [Equiv.subRight_apply]; rw [hadd, star_mul']; ring

/-- **Discrete 2D DFT Convolution Identity**: `ZMod.piIDFT` of the pointwise product of
`ZMod.piDFT K` and `ZMod.piDFT U` equals `discreteCircConv2D K U`. -/
theorem piIDFT_piDFT_mul_eq_discreteCircConv2D {M : ℕ} [NeZero M]
    (K U : (Fin 2 → ZMod M) → ℝ) (n : Fin 2 → ZMod M) :
    ZMod.piIDFT
        (fun k ↦ ZMod.piDFT (fun m ↦ (K m : ℂ)) k * ZMod.piDFT (fun m ↦ (U m : ℂ)) k) n =
      (discreteCircConv2D K U n : ℂ) := by
  have hfun : (fun k ↦ ZMod.piDFT (fun m ↦ (K m : ℂ)) k * ZMod.piDFT (fun m ↦ (U m : ℂ)) k) =
      ZMod.piDFT (fun m ↦ (discreteCircConv2D K U m : ℂ)) :=
    funext fun k ↦ (piDFT_discreteCircConv2D K U k).symm
  rw [hfun, ZMod.piIDFT_piDFT]

/-- Normalized discrete 2D frequency-domain circular convolution scaled by `(M ^ 2)⁻¹`. -/
noncomputable def discreteFreqConv2D {M : ℕ} [NeZero M]
    (F G : (Fin 2 → ZMod M) → ℂ) (k : Fin 2 → ZMod M) : ℂ :=
  ((M : ℂ) ^ 2)⁻¹ * ∑ j : Fin 2 → ZMod M, F (k - j) * G j

/-- Function-level definitional expansion of `discreteFreqConv2D`. -/
theorem discreteFreqConv2D_def {M : ℕ} [NeZero M] (F G : (Fin 2 → ZMod M) → ℂ) :
    discreteFreqConv2D F G =
      fun k ↦ ((M : ℂ) ^ 2)⁻¹ * ∑ j : Fin 2 → ZMod M, F (k - j) * G j := by rfl

/-- Pointwise evaluation formula for `discreteFreqConv2D`. -/
@[simp, grind =]
theorem discreteFreqConv2D_apply {M : ℕ} [NeZero M] (F G : (Fin 2 → ZMod M) → ℂ)
    (k : Fin 2 → ZMod M) :
    discreteFreqConv2D F G k =
      ((M : ℂ) ^ 2)⁻¹ * ∑ j : Fin 2 → ZMod M, F (k - j) * G j := by rfl

private lemma piIDFT_discreteFreqConv2D {M : ℕ} [NeZero M]
    (F G : (Fin 2 → ZMod M) → ℂ) (n : Fin 2 → ZMod M) :
    ZMod.piIDFT (discreteFreqConv2D F G) n = ZMod.piIDFT F n * ZMod.piIDFT G n := by
  rw [ZMod.piIDFT_apply_sum, ZMod.piIDFT_apply_sum, ZMod.piIDFT_apply_sum, Fintype.card_fin]
  have hsum : (∑ k : Fin 2 → ZMod M, discreteFreqConv2D F G k * ZMod.piAddChar M n k) =
      ((M : ℂ) ^ 2)⁻¹ * ((∑ q : Fin 2 → ZMod M, F q * ZMod.piAddChar M n q) *
        (∑ j : Fin 2 → ZMod M, G j * ZMod.piAddChar M n j)) := by
    simp_rw [discreteFreqConv2D_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hlhs : (∑ k : Fin 2 → ZMod M, (∑ j : Fin 2 → ZMod M, F (k - j) * G j) *
        ZMod.piAddChar M n k) =
        ∑ k : Fin 2 → ZMod M, ∑ j : Fin 2 → ZMod M, F (k - j) * G j * ZMod.piAddChar M n k :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    rw [hlhs, Finset.sum_comm, mul_comm (∑ q : Fin 2 → ZMod M, F q * ZMod.piAddChar M n q),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv (Equiv.subRight j) _ _ fun k ↦ ?_
    have hadd : ZMod.piAddChar M n k = ZMod.piAddChar M n (k - j) * ZMod.piAddChar M n j := by
      conv_lhs => rw [show k = (k - j) + j by abel]
      exact (ZMod.piAddChar M n).map_add_eq_mul (k - j) j
    simp only [Equiv.subRight_apply]; rw [hadd]; ring
  rw [hsum]; ring

/-- Spectral Fourier collocation peridynamic operator `ℒ_N(U)_n` on `Fin 2 → ZMod M`, defined via
`ZMod.piDFT` and `ZMod.piIDFT` with spatial quadrature weight `dx ^ 2` and mass parameter `γ`. -/
noncomputable def discreteCollocPeridynamicOp {M : ℕ} [NeZero M] (dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) (r : ℕ) (U : (Fin 2 → ZMod M) → ℝ) (n : Fin 2 → ZMod M) : ℝ :=
  (ZMod.piIDFT
      (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
        ZMod.piDFT (fun m ↦ ((U m ^ r : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ)) n +
    ∑ ℓ ∈ Finset.Icc 1 (r - 1),
      (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
        ZMod.piIDFT
          (discreteFreqConv2D (ZMod.piDFT (fun m ↦ ((U m ^ ℓ : ℝ) : ℂ)))
            (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
              ZMod.piDFT (fun m ↦ ((U m ^ (r - ℓ) : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ))) n).re -
    γ * U n ^ r

/-- Definitional expansion of `discreteCollocPeridynamicOp`. -/
theorem discreteCollocPeridynamicOp_def {M : ℕ} [NeZero M] (dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) (r : ℕ) (U : (Fin 2 → ZMod M) → ℝ) (n : Fin 2 → ZMod M) :
    discreteCollocPeridynamicOp dx γ C r U n =
      (ZMod.piIDFT
          (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
            ZMod.piDFT (fun m ↦ ((U m ^ r : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ)) n +
        ∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
            ZMod.piIDFT
              (discreteFreqConv2D (ZMod.piDFT (fun m ↦ ((U m ^ ℓ : ℝ) : ℂ)))
                (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
                  ZMod.piDFT (fun m ↦ ((U m ^ (r - ℓ) : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ))) n).re -
        γ * U n ^ r := by rfl

private lemma piIDFT_scaled_conv {M : ℕ} [NeZero M] (dx : ℝ)
    (C U : (Fin 2 → ZMod M) → ℝ) (q : ℕ) (n : Fin 2 → ZMod M) :
    ZMod.piIDFT
        (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
          ZMod.piDFT (fun m ↦ ((U m ^ q : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ)) n =
      (((dx ^ 2) * discreteCircConv2D C (fun m ↦ U m ^ q) n : ℝ) : ℂ) := by
  have hsmul :
      (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
        ZMod.piDFT (fun m ↦ ((U m ^ q : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ)) =
      ((dx ^ 2 : ℝ) : ℂ) • fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
        ZMod.piDFT (fun m ↦ ((U m ^ q : ℝ) : ℂ)) k := by
    ext k; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsmul, ZMod.piIDFT_smul, Pi.smul_apply, smul_eq_mul,
    piIDFT_piDFT_mul_eq_discreteCircConv2D C (fun m ↦ U m ^ q) n, Complex.ofReal_mul]

/-- **Discrete binomial-convolution identity** for `discreteCollocPeridynamicOp` (`Odd r`). -/
theorem discreteCollocPeridynamicOp_eq_binomial_conv {M : ℕ} [NeZero M] (dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) {r : ℕ} (_hr : Odd r) (U : (Fin 2 → ZMod M) → ℝ)
    (n : Fin 2 → ZMod M) :
    discreteCollocPeridynamicOp dx γ C r U n =
      (dx ^ 2) * discreteCircConv2D C (fun m ↦ U m ^ r) n +
        (∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * U n ^ ℓ *
            ((dx ^ 2) * discreteCircConv2D C (fun m ↦ U m ^ (r - ℓ)) n)) -
        γ * U n ^ r := by
  rw [discreteCollocPeridynamicOp_def, piIDFT_scaled_conv dx C U r n]
  have hsum :
      (∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (r.choose ℓ : ℂ) * (-1 : ℂ) ^ ℓ *
          ZMod.piIDFT
            (discreteFreqConv2D (ZMod.piDFT (fun m ↦ ((U m ^ ℓ : ℝ) : ℂ)))
              (fun k ↦ ZMod.piDFT (fun m ↦ (C m : ℂ)) k *
                ZMod.piDFT (fun m ↦ ((U m ^ (r - ℓ) : ℝ) : ℂ)) k * ((dx ^ 2 : ℝ) : ℂ))) n) =
      (((∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * U n ^ ℓ *
            ((dx ^ 2) * discreteCircConv2D C (fun m ↦ U m ^ (r - ℓ)) n)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [piIDFT_discreteFreqConv2D, ZMod.piIDFT_piDFT, piIDFT_scaled_conv dx C U (r - ℓ) n]
    push_cast; ring
  rw [hsum, ← Complex.ofReal_add, Complex.ofReal_re]

/-- **Spatial quadrature sum representation** of `discreteCollocPeridynamicOp`: when `Odd r`,
`∀ z, C (-z) = C z`, and `γ = dx ^ 2 * ∑ m, C m`, `discreteCollocPeridynamicOp` equals
`dx ^ 2 * ∑ m, C (m - n) * (U m - U n) ^ r`. -/
theorem discreteCollocPeridynamicOp_eq_sum {M : ℕ} [NeZero M] (dx : ℝ)
    {γ : ℝ} {C : (Fin 2 → ZMod M) → ℝ} (hγ : γ = dx ^ 2 * ∑ m : Fin 2 → ZMod M, C m)
    (hC_even : ∀ z : Fin 2 → ZMod M, C (-z) = C z) {r : ℕ} (hr : Odd r)
    (U : (Fin 2 → ZMod M) → ℝ) (n : Fin 2 → ZMod M) :
    discreteCollocPeridynamicOp dx γ C r U n =
      dx ^ 2 * ∑ m : Fin 2 → ZMod M, C (m - n) * (U m - U n) ^ r := by
  rw [discreteCollocPeridynamicOp_eq_binomial_conv dx γ C hr U n]
  have hpt (m : Fin 2 → ZMod M) : C (m - n) * (U m - U n) ^ r =
      ∑ ℓ ∈ Finset.range (r + 1),
        (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * U n ^ ℓ * (C (n - m) * U m ^ (r - ℓ)) := by
    have hCe : C (m - n) = C (n - m) := by simpa only [neg_sub] using hC_even (n - m)
    have hbin : (U m - U n) ^ r =
        ∑ ℓ ∈ Finset.range (r + 1), (-U n) ^ ℓ * U m ^ (r - ℓ) * (r.choose ℓ : ℝ) := by
      rw [sub_eq_neg_add, add_pow]
    rw [hCe, hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show -U n = (-1 : ℝ) * U n by ring, mul_pow]; ring
  simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
  have hconv_sum : (∑ ℓ ∈ Finset.range (r + 1), dx ^ 2 * ∑ m : Fin 2 → ZMod M,
        (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * U n ^ ℓ * (C (n - m) * U m ^ (r - ℓ))) =
      ∑ ℓ ∈ Finset.range (r + 1), (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * U n ^ ℓ *
        ((dx ^ 2) * discreteCircConv2D C (fun m ↦ U m ^ (r - ℓ)) n) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.mul_sum, discreteCircConv2D_apply]; ring
  have hmass : discreteCircConv2D C (fun _ ↦ (1 : ℝ)) n = ∑ m : Fin 2 → ZMod M, C m := by
    rw [discreteCircConv2D_apply]; simp only [mul_one]
    exact Fintype.sum_equiv (Equiv.subLeft n) _ _ fun _ ↦ rfl
  rw [hconv_sum, finset_range_split_odd hr.pos]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul,
    Nat.choose_self, hr.neg_one_pow, Nat.sub_self, hmass, hγ]
  ring

/-- Solution predicate for the spectral collocation semi-discrete ODE system on `Fin 2 → ZMod M`:
`d²/dt² U_n(t) = discreteCollocPeridynamicOp dx γ C r (U t) n + b_n(t)` on `[0, T]` with initial
displacement `U₀` and initial velocity `V₀`. -/
def IsCollocSemiDiscreteSolution {M : ℕ} [NeZero M] (T dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) (r : ℕ) (b : (Fin 2 → ZMod M) → ℝ → ℝ)
    (U₀ V₀ : (Fin 2 → ZMod M) → ℝ) (U : ℝ → (Fin 2 → ZMod M) → ℝ) : Prop :=
  0 < T ∧ 0 < dx ∧ (∀ n : Fin 2 → ZMod M, ContDiffOn ℝ 2 (fun t ↦ U t n) (Set.Icc 0 T)) ∧
    (∀ n : Fin 2 → ZMod M, U 0 n = U₀ n) ∧
    (∀ n : Fin 2 → ZMod M, derivWithin (fun t ↦ U t n) (Set.Icc 0 T) 0 = V₀ n) ∧
    (∀ n : Fin 2 → ZMod M, ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 (fun t' ↦ U t' n) (Set.Icc 0 T) t =
        discreteCollocPeridynamicOp dx γ C r (U t) n + b n t)

/-- Definitional expansion of `IsCollocSemiDiscreteSolution`. -/
theorem isCollocSemiDiscreteSolution_def {M : ℕ} [NeZero M] (T dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) (r : ℕ) (b : (Fin 2 → ZMod M) → ℝ → ℝ)
    (U₀ V₀ : (Fin 2 → ZMod M) → ℝ) (U : ℝ → (Fin 2 → ZMod M) → ℝ) :
    IsCollocSemiDiscreteSolution T dx γ C r b U₀ V₀ U ↔
      0 < T ∧ 0 < dx ∧ (∀ n : Fin 2 → ZMod M, ContDiffOn ℝ 2 (fun t ↦ U t n) (Set.Icc 0 T)) ∧
        (∀ n : Fin 2 → ZMod M, U 0 n = U₀ n) ∧
        (∀ n : Fin 2 → ZMod M, derivWithin (fun t ↦ U t n) (Set.Icc 0 T) 0 = V₀ n) ∧
        (∀ n : Fin 2 → ZMod M, ∀ t ∈ Set.Icc 0 T,
          iteratedDerivWithin 2 (fun t' ↦ U t' n) (Set.Icc 0 T) t =
            discreteCollocPeridynamicOp dx γ C r (U t) n + b n t) := by rfl

/-- Equivalence characterization of `IsCollocSemiDiscreteSolution`. -/
@[simp, grind =]
theorem isCollocSemiDiscreteSolution_iff {M : ℕ} [NeZero M] (T dx γ : ℝ)
    (C : (Fin 2 → ZMod M) → ℝ) (r : ℕ) (b : (Fin 2 → ZMod M) → ℝ → ℝ)
    (U₀ V₀ : (Fin 2 → ZMod M) → ℝ) (U : ℝ → (Fin 2 → ZMod M) → ℝ) :
    IsCollocSemiDiscreteSolution T dx γ C r b U₀ V₀ U ↔
      0 < T ∧ 0 < dx ∧ (∀ n : Fin 2 → ZMod M, ContDiffOn ℝ 2 (fun t ↦ U t n) (Set.Icc 0 T)) ∧
        (∀ n : Fin 2 → ZMod M, U 0 n = U₀ n) ∧
        (∀ n : Fin 2 → ZMod M, derivWithin (fun t ↦ U t n) (Set.Icc 0 T) 0 = V₀ n) ∧
        (∀ n : Fin 2 → ZMod M, ∀ t ∈ Set.Icc 0 T,
          iteratedDerivWithin 2 (fun t' ↦ U t' n) (Set.Icc 0 T) t =
            discreteCollocPeridynamicOp dx γ C r (U t) n + b n t) := by rfl

/-- Squared relative discrete $\ell^2$ validation error
`peridynamicRelL2ErrorSq uNum uRef = (∑ n, (uNum n - uRef n) ^ 2) / (∑ n, (uNum n) ^ 2)`. -/
noncomputable def peridynamicRelL2ErrorSq {ι : Type*} [Fintype ι] (uNum uRef : ι → ℝ) : ℝ :=
  (∑ n : ι, (uNum n - uRef n) ^ 2) / (∑ n : ι, (uNum n) ^ 2)

/-- Definitional expansion of `peridynamicRelL2ErrorSq`. -/
theorem peridynamicRelL2ErrorSq_def {ι : Type*} [Fintype ι] (uNum uRef : ι → ℝ) :
    peridynamicRelL2ErrorSq uNum uRef =
      (∑ n : ι, (uNum n - uRef n) ^ 2) / (∑ n : ι, (uNum n) ^ 2) := by rfl

/-- Exact bridge identifying `peridynamicRelL2ErrorSq` with the square of
`NumericalAnalysis.relativeL2Error`. -/
theorem peridynamicRelL2ErrorSq_eq_sq_relativeL2Error {ι : Type*} [Fintype ι]
    (uNum uRef : ι → ℝ) :
    peridynamicRelL2ErrorSq uNum uRef = (NumericalAnalysis.relativeL2Error uNum uRef) ^ 2 := by
  rw [peridynamicRelL2ErrorSq_def, NumericalAnalysis.relativeL2Error_def, div_pow,
    NumericalAnalysis.l2GridNorm_sq, NumericalAnalysis.l2GridNorm_sq]
  rfl

/-- Reflexivity: `peridynamicRelL2ErrorSq uNum uNum = 0`. -/
@[simp, grind =]
theorem peridynamicRelL2ErrorSq_self {ι : Type*} [Fintype ι] (uNum : ι → ℝ) :
    peridynamicRelL2ErrorSq uNum uNum = 0 := by
  rw [peridynamicRelL2ErrorSq_eq_sq_relativeL2Error, NumericalAnalysis.relativeL2Error_self,
    zero_pow two_ne_zero]

end CollocationAndDFT

end Papers.arxiv_2102_06485
