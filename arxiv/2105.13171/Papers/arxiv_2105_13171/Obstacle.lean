module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2105_13171.BMO
public import Papers.arxiv_2105_13171.Kernels
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Phase Obstacle Energy, BV Relaxation, and Lemma 4.1

This module formalizes Section 4.1 (through Lemma 4.1) of Siddharth Gavhale and Karel Svadlenka,
*Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`) under standard Lean axioms:

- **Isotropic Gaussian kernel (`isotropicGaussian`)**: `G(x) = (4π)^(-d/2) exp(-‖x‖² / 4)`
  with positivity, evenness, unit integral, strict Fourier positivity, and admissibility.
- **Three-phase BV spaces and energy (`bvIndicatorSet`, `bvRelaxedSet`, `obstacleEnergy`)**:
  `ℬ` and `𝒦` built on `TauCeti.MemBV volume Ω_up`, the approximate obstacle energy
  `E_{δt}(u)` (`\eqref{eq:aproxener}`), and its equivalence `obstacleEnergySet_eq_obstacleEnergy`
  with the full-domain three-phase particle-vapor-substrate energy.
- **Relaxation equivalence (`lemma_4_1_relaxation_eq`, `lemma_4_1_of_fourier_pos`)**:
  when `1 ≤ d`, `α > 0`, and `K` is strictly integrally positive definite on bounded `Ω_up`
  (in particular for every even `L¹` kernel with `0 < (fourierKernel K ξ).re`), every minimizer
  in `𝒦` belongs to `ℬ`, proved via the coarea formula and hyperplane slicing in `MemBV`.
- **Counterexamples for `α = 0` and non-strict positive semidefiniteness**:
  `lemma_4_1_alpha_zero_counterexample` and `lemma_4_1_psd_counterexample` on the 2D benchmark
  domain `rectUp2D = (-5, 5) × (0, 5)`, documenting the Section 4.1 erratum
  (`README.md#formalization-notes`).

## Main declarations

- `Papers.«arxiv-2105.13171».isotropicGaussian`, `Papers.«arxiv-2105.13171».bvIndicatorSet`,
  `Papers.«arxiv-2105.13171».bvRelaxedSet`, `Papers.«arxiv-2105.13171».obstacleEnergy`,
  `Papers.«arxiv-2105.13171».obstacleEnergySet`,
  `Papers.«arxiv-2105.13171».obstacleEnergySet_eq_obstacleEnergy`,
  `Papers.«arxiv-2105.13171».IsStrictlyIntegrallyPosDefOn`,
  `Papers.«arxiv-2105.13171».isStrictlyIntegrallyPosDefOn_of_fourier_pos`,
  `Papers.«arxiv-2105.13171».lemma_4_1_relaxation_eq`,
  `Papers.«arxiv-2105.13171».lemma_4_1_of_fourier_pos`,
  `Papers.«arxiv-2105.13171».lemma_4_1_alpha_zero_counterexample`,
  `Papers.«arxiv-2105.13171».lemma_4_1_psd_counterexample`.

## Source correspondence

- Section 4.1 (`\label{eq:aproxener}`, `\label{lemma_1}`) of `arXiv:2105.13171`.

## Formalization notes

- Section 4.1 (`\label{lemma_1}`): the `α = 0` boundary argument and non-strict positive
  semidefinite hypothesis admit non-binary minimizers (`lemma_4_1_alpha_zero_counterexample`,
  `lemma_4_1_psd_counterexample`, documented in `README.md#formalization-notes`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Real
open scoped BigOperators Convolution ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Isotropic Gaussian Kernel and Three-Phase Obstacle Energy -/

/-- Standard isotropic Gaussian kernel `G(x) = (4π)^(-d/2) exp(-‖x‖² / 4)` on `ℝ^d`, whose
rescaling `kernelRescale d (isotropicGaussian d) δt` is `G_{δt}` in Section 4.1. -/
noncomputable def isotropicGaussian (d : ℕ) (x : Euc[d]) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4)

/-- Definitional unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def (d : ℕ) (x : Euc[d]) :
    isotropicGaussian d x = (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) := rfl

/-- Strict positivity of `isotropicGaussian` everywhere. -/
theorem isotropicGaussian_pos (d : ℕ) (x : Euc[d]) : 0 < isotropicGaussian d x := by
  rw [isotropicGaussian_def]
  positivity

/-- Evenness of `isotropicGaussian`: `G(-x) = G(x)`. -/
theorem isotropicGaussian_neg (d : ℕ) (x : Euc[d]) :
    isotropicGaussian d (-x) = isotropicGaussian d x := by
  simp [isotropicGaussian_def]

/-- Exact Fourier transform of `isotropicGaussian d`: `fourierKernel (isotropicGaussian d) ξ`
equals the real positive BBC symbol `exp(-4 π² ‖ξ‖²)`. -/
theorem fourierKernel_isotropicGaussian (d : ℕ) (ξ : Euc[d]) :
    fourierKernel (isotropicGaussian d) ξ = (bbcFourierSymbol norm ξ : ℂ) := by
  rw [fourierKernel_def]
  simpa [isotropicGaussian] using fourier_isotropicGaussian_eq_bbcFourierSymbol ξ

/-- Strict Fourier positivity of `isotropicGaussian d` everywhere. -/
theorem fourierKernel_isotropicGaussian_pos (d : ℕ) (ξ : Euc[d]) :
    0 < (fourierKernel (isotropicGaussian d) ξ).re := by
  rw [fourierKernel_isotropicGaussian, Complex.ofReal_re]
  exact bbcFourierSymbol_pos norm ξ

/-- `L¹` integrability of `isotropicGaussian d`. -/
theorem integrable_isotropicGaussian (d : ℕ) : Integrable (isotropicGaussian d) volume := by
  have h : Integrable (fun x : Euc[d] ↦
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (E := Euc[d]) (by positivity)).const_mul _
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [isotropicGaussian_def]
  ring_nf

/-- Unit integral `∫ G = 1` of `isotropicGaussian d` on `ℝ^d`. -/
theorem integral_isotropicGaussian_eq_one (d : ℕ) :
    ∫ x : Euc[d], isotropicGaussian d x = 1 := by
  have h0 := fourierKernel_isotropicGaussian d 0
  rw [fourierKernel_def, Real.fourier_eq] at h0
  have hfn : (fun x : Euc[d] ↦ Real.fourierChar (-inner ℝ x (0 : Euc[d])) •
      ((isotropicGaussian d x : ℝ) : ℂ)) = fun x ↦ (isotropicGaussian d x : ℂ) := by
    ext x; simp
  have hc : (∫ x : Euc[d], (isotropicGaussian d x : ℂ)) =
      ((∫ x : Euc[d], isotropicGaussian d x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrable_isotropicGaussian d)
  rw [hfn, hc, bbcFourierSymbol_zero norm_zero] at h0
  exact Complex.ofReal_inj.mp h0

/-- `IsAdmissibleKernel d (isotropicGaussian d)` for every dimension `d`. -/
theorem isAdmissibleKernel_isotropicGaussian (d : ℕ) :
    IsAdmissibleKernel d (isotropicGaussian d) := by
  refine ⟨integrable_isotropicGaussian d, ?_, isotropicGaussian_neg d,
    integral_isotropicGaussian_eq_one d⟩
  have h := (integrable_norm_mul_exp_neg_div (E := Euc[d]) (a := 4) (by norm_num)).const_mul
    ((4 * Real.pi) ^ (-(d : ℝ) / 2))
  refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [isotropicGaussian_def, abs_of_pos (by positivity :
    0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4))]
  ring_nf

/-- Non-convex binary BV constraint set `ℬ` from Section 4.1 (`\label{lemma_1}`):
functions `u ∈ BV(Ω_up)` taking values in `{0, 1}` a.e. on `Ω_up` with integral `A`. -/
def bvIndicatorSet {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d])) (A : ℝ) :
    Set (Euc[d] → ℝ) :=
  {u | TauCeti.MemBV volume Ω_up u ∧
    (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x = 0 ∨ u x = 1) ∧
    (∫ x in (Ω_up : Set (Euc[d])), u x = A)}

/-- Membership characterization for `bvIndicatorSet`. -/
@[simp, grind =]
theorem mem_bvIndicatorSet {d : ℕ} {Ω_up : TopologicalSpace.Opens (Euc[d])} {A : ℝ}
    {u : Euc[d] → ℝ} :
    u ∈ bvIndicatorSet Ω_up A ↔ TauCeti.MemBV volume Ω_up u ∧
      (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x = 0 ∨ u x = 1) ∧
      (∫ x in (Ω_up : Set (Euc[d])), u x = A) := Iff.rfl

/-- Convex relaxed BV constraint set `𝒦` from Section 4.1 (`\label{lemma_1}`):
functions `u ∈ BV(Ω_up)` taking values in `[0, 1]` a.e. on `Ω_up` with integral `A`. -/
def bvRelaxedSet {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d])) (A : ℝ) :
    Set (Euc[d] → ℝ) :=
  {u | TauCeti.MemBV volume Ω_up u ∧
    (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∫ x in (Ω_up : Set (Euc[d])), u x = A)}

/-- Membership characterization for `bvRelaxedSet`. -/
@[simp, grind =]
theorem mem_bvRelaxedSet {d : ℕ} {Ω_up : TopologicalSpace.Opens (Euc[d])} {A : ℝ}
    {u : Euc[d] → ℝ} :
    u ∈ bvRelaxedSet Ω_up A ↔ TauCeti.MemBV volume Ω_up u ∧
      (∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ x in (Ω_up : Set (Euc[d])), u x = A) := Iff.rfl

/-- Every binary BV function in `ℬ` lies in the relaxed set `𝒦`. -/
theorem bvIndicatorSet_subset_bvRelaxedSet {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (A : ℝ) : bvIndicatorSet Ω_up A ⊆ bvRelaxedSet Ω_up A := by
  intro u ⟨hbv, hbin, hint⟩
  refine ⟨hbv, hbin.mono fun x hx ↦ ?_, hint⟩
  rcases hx with hx0 | hx1
  · simp [hx0]
  · simp [hx1]

/-- The relaxed BV constraint set `𝒦` is convex. -/
theorem convex_bvRelaxedSet {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d])) (A : ℝ) :
    Convex ℝ (bvRelaxedSet Ω_up A) := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨hubv, hu01, huint⟩
  rcases hv with ⟨hvbv, hv01, hvint⟩
  refine ⟨(hubv.smul a).add (hvbv.smul b), ?_, ?_⟩
  · filter_upwards [hu01, hv01] with x hxu hxv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hxu.1, hxv.1], by nlinarith [hxu.2, hxv.2]⟩
  · have hlin : ∫ x in (Ω_up : Set (Euc[d])), (a • u + b • v) x =
        a * (∫ x in (Ω_up : Set (Euc[d])), u x) +
        b * (∫ x in (Ω_up : Set (Euc[d])), v x) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hubv.integrableOn.const_mul a) (hvbv.integrableOn.const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hlin, huint, hvint, ← add_mul, hab, one_mul]

/-- Three-phase approximate obstacle energy `E_{δt}(u)` on the upper domain `Ω_up`
with substrate `S`, anisotropy kernel `K`, and constant substrate tensions `γSP, γSV`
(`\eqref{eq:aproxener}`, rewritten in the `u = 1_P`, `1_V = 1_{Ω_up} - u` form). -/
noncomputable def obstacleEnergy {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt : ℝ) (u : Euc[d] → ℝ) : ℝ :=
  (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
    u x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      ((Ω_up : Set (Euc[d])).indicator (1 - u))) x +
    γSP * u x * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      S.indicator 1) x +
    γSV * (1 - u x) * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
      S.indicator 1) x

/-- Definitional unfolding of `obstacleEnergy`. -/
theorem obstacleEnergy_def {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (S : Set (Euc[d])) (K : Euc[d] → ℝ) (γSP γSV δt : ℝ) (u : Euc[d] → ℝ) :
    obstacleEnergy Ω_up S K γSP γSV δt u =
      (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
        u x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ((Ω_up : Set (Euc[d])).indicator (1 - u))) x +
        γSP * u x * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x +
        γSV * (1 - u x) * (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x := rfl

/-- Full-domain three-phase set form of `\eqref{eq:aproxener}` integrated over `Ω`:
`E_{δt}(P) = (√δt)⁻¹ ∫_Ω (1_P K_{δt}*1_V + γSP 1_P G_{δt}*1_S + γSV 1_S G_{δt}*1_V) dx`. -/
noncomputable def obstacleEnergySet {d : ℕ} (Ω S P : Set (Euc[d])) (K : Euc[d] → ℝ)
    (γSP γSV δt : ℝ) : ℝ :=
  let V : Set (Euc[d]) := Ω \ (S ∪ P)
  (Real.sqrt δt)⁻¹ * ∫ x in Ω,
    P.indicator (1 : Euc[d] → ℝ) x *
      (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] V.indicator 1) x +
    γSP * P.indicator (1 : Euc[d] → ℝ) x *
      (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] S.indicator 1) x +
    γSV * S.indicator (1 : Euc[d] → ℝ) x *
      (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] V.indicator 1) x

/-- Integrability of the indicator function `P.indicator 1` on `ℝ^d` for finite-volume `P`. -/
theorem integrable_indicator_one_euc {d : ℕ} {P : Set (Euc[d])} (hPm : MeasurableSet P)
    (hPfin : volume P < ∞) : Integrable (P.indicator (1 : Euc[d] → ℝ)) volume := by
  rw [integrable_indicator_iff hPm]
  exact integrableOn_const (hs := hPfin.ne)

/-- Membership in `L²(ℝ^d)` of the indicator function `P.indicator 1` for finite-volume `P`. -/
theorem memLp_two_indicator_one_euc {d : ℕ} {P : Set (Euc[d])} (hPm : MeasurableSet P)
    (hPfin : volume P < ∞) : MemLp (P.indicator (1 : Euc[d] → ℝ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator hPm)).2 ?_
  refine (integrable_indicator_one_euc hPm hPfin).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ P
  · change P.indicator (1 : Euc[d] → ℝ) x = (P.indicator (1 : Euc[d] → ℝ) x) ^ 2
    simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Membership in `L²(ℝ^d)` for an `a.e.` bounded measurable function restricted to a finite-volume
measurable set `Ω`. -/
theorem indicator_ae_memLp_two {d : ℕ} {Ω : Set (Euc[d])} (hΩm : MeasurableSet Ω)
    (hΩf : volume Ω < ∞) {u : Euc[d] → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    (hu_bd : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ 1) :
    MemLp (Ω.indicator u) 2 volume := by
  have hind : AEStronglyMeasurable (Ω.indicator u) volume :=
    (aestronglyMeasurable_indicator_iff hΩm).mpr hu_meas
  have hmem : MemLp (Ω.indicator (1 : Euc[d] → ℝ)) 2 volume :=
    memLp_two_indicator_one_euc hΩm hΩf
  refine hmem.mono hind ?_
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → |u x| ≤ 1 := (ae_restrict_iff' hΩm).mp hu_bd
  filter_upwards [hae] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ, Real.norm_eq_abs, hx hxΩ]
  · simp [hxΩ]

/-- Integrability on `ℝ^d` of `Ω.indicator u` for an `a.e.` bounded measurable function on a
finite-volume measurable set `Ω`. -/
theorem integrable_bounded_on {d : ℕ} {Ω : Set (Euc[d])} (hΩm : MeasurableSet Ω)
    (hΩf : volume Ω < ∞) {u : Euc[d] → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    (hu_bd : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ 1) :
    Integrable (Ω.indicator u) volume := by
  have h2 := indicator_ae_memLp_two hΩm hΩf hu_meas hu_bd
  have h1 := integrable_indicator_one_euc hΩm hΩf
  refine h1.mono h2.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → |u x| ≤ 1 := (ae_restrict_iff' hΩm).mp hu_bd
  filter_upwards [hae] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ, Real.norm_eq_abs, hx hxΩ]
  · simp [hxΩ]

/-- Integrability of `u * (K ⋆ (Ω.indicator v))` on a finite-volume measurable set `Ω`. -/
theorem integrable_mul_conv_on {d : ℕ} {Ω : Set (Euc[d])} (hΩm : MeasurableSet Ω)
    (hΩf : volume Ω < ∞) {K : Euc[d] → ℝ} (hK : Integrable K volume)
    {u v : Euc[d] → ℝ} (hu_m : AEStronglyMeasurable u (volume.restrict Ω))
    (hu_b : ∀ᵐ x ∂(volume.restrict Ω), |u x| ≤ 1)
    (hv_m : AEStronglyMeasurable v (volume.restrict Ω))
    (hv_b : ∀ᵐ x ∂(volume.restrict Ω), |v x| ≤ 1) :
    IntegrableOn (fun x ↦ u x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (Ω.indicator v)) x) Ω volume := by
  have hu2 := indicator_ae_memLp_two hΩm hΩf hu_m hu_b
  have hv2 := indicator_ae_memLp_two hΩm hΩf hv_m hv_b
  have hKv2 : MemLp (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (Ω.indicator v)) 2 volume := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hK.aestronglyMeasurable hv2.aestronglyMeasurable (p := 2) (by norm_num)
    exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
      (memLp_one_iff_integrable.2 hK).eLpNorm_lt_top) hv2.eLpNorm_lt_top)
  have hprod : Integrable (fun x ↦ Ω.indicator u x *
      (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (Ω.indicator v)) x) volume :=
    hu2.integrable_mul hKv2
  refine hprod.integrableOn.congr_fun (fun x hx ↦ by simp [Set.indicator_of_mem hx]) hΩm

/-- Exact equivalence between the full-domain particle-vapor-substrate energy `obstacleEnergySet`
(`\eqref{eq:aproxener}`) and `obstacleEnergy` in the characteristic-function variable `u = 1_P`
when `Ω = Ω_up ∪ S`, `Ω_up ∩ S = ∅`, and `P ⊆ Ω_up`. -/
theorem obstacleEnergySet_eq_obstacleEnergy {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} {S P : Set (Euc[d])}
    (hSm : MeasurableSet S) (hPm : MeasurableSet P)
    (hP_sub : P ⊆ (Ω_up : Set (Euc[d]))) (hdisj : Disjoint (Ω_up : Set (Euc[d])) S)
    (hΩ_fin : volume ((Ω_up : Set (Euc[d])) ∪ S) < ∞)
    {K : Euc[d] → ℝ} (hK : Integrable K volume) (γSP γSV : ℝ) {δt : ℝ} (hδt : 0 < δt) :
    obstacleEnergySet ((Ω_up : Set (Euc[d])) ∪ S) S P K γSP γSV δt =
      obstacleEnergy Ω_up S K γSP γSV δt (P.indicator 1) := by
  let Ω : Set (Euc[d]) := (Ω_up : Set (Euc[d])) ∪ S
  let V : Set (Euc[d]) := Ω \ (S ∪ P)
  have hΩ_up_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hΩ_up_fin : volume (Ω_up : Set (Euc[d])) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.subset_union_left) hΩ_fin
  have hS_fin : volume S < ∞ :=
    lt_of_le_of_lt (measure_mono Set.subset_union_right) hΩ_fin
  have hV_eq : V = (Ω_up : Set (Euc[d])) \ P := by
    ext x
    simp only [V, Ω, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hxU | hxS, hnot⟩
      · exact ⟨hxU, fun h ↦ hnot (Or.inr h)⟩
      · exact False.elim (hnot (Or.inl hxS))
    · rintro ⟨hxU, hxP⟩
      exact ⟨Or.inl hxU, fun h ↦ by
        rcases h with hxS | hxP'
        · exact (Set.disjoint_left.mp hdisj hxU) hxS
        · exact hxP hxP'⟩
  have hV_ind : V.indicator (1 : Euc[d] → ℝ) =
      (Ω_up : Set (Euc[d])).indicator (1 - P.indicator 1) := by
    ext x
    rw [hV_eq]
    by_cases hxU : x ∈ (Ω_up : Set (Euc[d]))
    · by_cases hxP : x ∈ P <;> simp [hxU, hxP]
    · have hxP : x ∉ P := fun h ↦ hxU (hP_sub h)
      simp [hxU, hxP]
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hGδ_even : ∀ x, kernelRescale d (isotropicGaussian d) δt (-x) =
      kernelRescale d (isotropicGaussian d) δt x :=
    kernelRescale_neg (isotropicGaussian_neg d) δt
  have hV_int : Integrable (V.indicator (1 : Euc[d] → ℝ)) volume :=
    integrable_indicator_one_euc (hV_eq ▸ hΩ_up_m.diff hPm)
      (lt_of_le_of_lt (measure_mono (hV_eq ▸ Set.sdiff_subset)) hΩ_up_fin)
  have hV_2 : MemLp (V.indicator (1 : Euc[d] → ℝ)) 2 volume :=
    memLp_two_indicator_one_euc (hV_eq ▸ hΩ_up_m.diff hPm)
      (lt_of_le_of_lt (measure_mono (hV_eq ▸ Set.sdiff_subset)) hΩ_up_fin)
  have hS_int : Integrable (S.indicator (1 : Euc[d] → ℝ)) volume :=
    integrable_indicator_one_euc hSm hS_fin
  have hS_2 : MemLp (S.indicator (1 : Euc[d] → ℝ)) 2 volume :=
    memLp_two_indicator_one_euc hSm hS_fin
  have hcomm_SV : ∫ x : Euc[d], S.indicator (1 : Euc[d] → ℝ) x *
      (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        V.indicator 1) x =
      ∫ x : Euc[d], V.indicator (1 : Euc[d] → ℝ) x *
        (kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
          S.indicator 1) x :=
    integral_mul_convolution_comm hGδ hGδ_even hS_int hS_2 hV_int hV_2
  let KV := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] V.indicator 1
  let GS := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] S.indicator 1
  let GV := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ] V.indicator 1
  have hKV_2 : MemLp KV 2 volume := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hKδ.aestronglyMeasurable hV_int.aestronglyMeasurable (p := 2) (by norm_num)
    exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
      (memLp_one_iff_integrable.2 hKδ).eLpNorm_lt_top) hV_2.eLpNorm_lt_top)
  have hGS_2 : MemLp GS 2 volume := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hGδ.aestronglyMeasurable hS_int.aestronglyMeasurable (p := 2) (by norm_num)
    exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
      (memLp_one_iff_integrable.2 hGδ).eLpNorm_lt_top) hS_2.eLpNorm_lt_top)
  have hGV_2 : MemLp GV 2 volume := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hGδ.aestronglyMeasurable hV_int.aestronglyMeasurable (p := 2) (by norm_num)
    exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
      (memLp_one_iff_integrable.2 hGδ).eLpNorm_lt_top) hV_2.eLpNorm_lt_top)
  have hP_2 : MemLp (P.indicator (1 : Euc[d] → ℝ)) 2 volume :=
    memLp_two_indicator_one_euc hPm (lt_of_le_of_lt (measure_mono hP_sub) hΩ_up_fin)
  have i1 : Integrable (fun x ↦ P.indicator (1 : Euc[d] → ℝ) x * KV x) volume :=
    hP_2.integrable_mul hKV_2
  have i2 : Integrable (fun x ↦ γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x) volume := by
    simpa [mul_assoc] using (hP_2.integrable_mul hGS_2).const_mul γSP
  have i3 : Integrable (fun x ↦ γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x) volume := by
    simpa [mul_assoc] using (hS_2.integrable_mul hGV_2).const_mul γSV
  have i3' : Integrable (fun x ↦ γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x)
      (volume.restrict (Ω_up : Set (Euc[d]))) := by
    have hV_m : AEStronglyMeasurable (1 - P.indicator (1 : Euc[d] → ℝ))
        (volume.restrict (Ω_up : Set (Euc[d]))) :=
      aestronglyMeasurable_const.sub (aestronglyMeasurable_const.indicator hPm)
    have hV_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))),
        |(1 - P.indicator (1 : Euc[d] → ℝ)) x| ≤ 1 :=
      Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ P <;> simp [hx]
    have h2' := indicator_ae_memLp_two hΩ_up_m hΩ_up_fin hV_m hV_b
    have hi := (h2'.integrable_mul hGS_2).const_mul γSV
    refine hi.integrableOn.congr_fun (fun x hx ↦ ?_) hΩ_up_m
    dsimp only
    rw [Pi.mul_apply, Set.indicator_of_mem hx, Pi.sub_apply, Pi.one_apply]
    ring
  have hL : ∫ x in Ω, P.indicator (1 : Euc[d] → ℝ) x * KV x +
        γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
        γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x =
      (∫ x, P.indicator (1 : Euc[d] → ℝ) x * KV x) +
        (∫ x, γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x) +
        (∫ x, γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x) := by
    have hfull : (∫ x in Ω, P.indicator (1 : Euc[d] → ℝ) x * KV x +
          γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
          γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x) =
        ∫ x, P.indicator (1 : Euc[d] → ℝ) x * KV x +
          γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
          γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x := by
      rw [← integral_indicator (hΩ_up_m.union hSm)]
      congr 1 with x
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
      · have hxP : x ∉ P := fun h ↦ hx (Set.subset_union_left (hP_sub h))
        have hxS : x ∉ S := fun h ↦ hx (Set.subset_union_right h)
        simp [hxP, hxS]
    exact hfull.trans ((integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2)))
  have hR : ∫ x in (Ω_up : Set (Euc[d])),
        P.indicator (1 : Euc[d] → ℝ) x * KV x +
        γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
        γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x =
      (∫ x, P.indicator (1 : Euc[d] → ℝ) x * KV x) +
        (∫ x, γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x) +
        (∫ x in (Ω_up : Set (Euc[d])),
          γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x) := by
    have h1 : ∫ x in (Ω_up : Set (Euc[d])), P.indicator (1 : Euc[d] → ℝ) x * KV x =
        ∫ x, P.indicator (1 : Euc[d] → ℝ) x * KV x := by
      rw [← integral_indicator hΩ_up_m]
      congr 1 with x
      by_cases hxU : x ∈ (Ω_up : Set (Euc[d]))
      · simp [hxU]
      · have hxP : x ∉ P := fun h ↦ hxU (hP_sub h)
        simp [hxU, hxP]
    have h2 : ∫ x in (Ω_up : Set (Euc[d])), γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x =
        ∫ x, γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x := by
      rw [← integral_indicator hΩ_up_m]
      congr 1 with x
      by_cases hxU : x ∈ (Ω_up : Set (Euc[d]))
      · simp [hxU]
      · have hxP : x ∉ P := fun h ↦ hxU (hP_sub h)
        simp [hxU, hxP]
    rw [← h1, ← h2]
    exact (integral_add (i1.integrableOn.add i2.integrableOn) i3').trans
      (congrArg (· + _) (integral_add i1.integrableOn i2.integrableOn))
  have hSV_eq : (∫ x, γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x) =
      ∫ x in (Ω_up : Set (Euc[d])), γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x := by
    have hA : (∫ x, γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x) =
        γSV * ∫ x, S.indicator (1 : Euc[d] → ℝ) x * GV x := by
      rw [← integral_const_mul]; congr 1 with x; ring
    have hB : (∫ x in (Ω_up : Set (Euc[d])),
          γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x) =
        γSV * ∫ x, V.indicator (1 : Euc[d] → ℝ) x * GS x := by
      rw [← integral_const_mul, ← integral_indicator hΩ_up_m]
      congr 1 with x
      have hxV := congrFun hV_ind x
      by_cases hxU : x ∈ (Ω_up : Set (Euc[d]))
      · simp only [Set.indicator_of_mem hxU, Pi.sub_apply, Pi.one_apply] at hxV ⊢
        rw [hxV]; ring
      · have hxV_not : x ∉ V := by rw [hV_eq]; exact fun h ↦ hxU h.1
        simp [hxU, hxV_not]
    rw [hA, hB, hcomm_SV]
  simp only [obstacleEnergySet, obstacleEnergy_def]
  rw [← hV_ind]
  change (Real.sqrt δt)⁻¹ * ∫ x in Ω, P.indicator (1 : Euc[d] → ℝ) x * KV x +
      γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
      γSV * S.indicator (1 : Euc[d] → ℝ) x * GV x =
    (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
      P.indicator (1 : Euc[d] → ℝ) x * KV x +
      γSP * P.indicator (1 : Euc[d] → ℝ) x * GS x +
      γSV * (1 - P.indicator (1 : Euc[d] → ℝ) x) * GS x
  rw [hL, hR, hSV_eq]

/-! ### 2. Coarea + Hyperplane Slicing and Lemma 4.1 (Relaxation Equivalence) -/

/-- Strict integral positive definiteness of a kernel `K` on an open domain `Ω_up`:
for every pair of disjoint measurable subsets `Z₁, Z₂ ⊆ Ω_up` of equal positive measure and
every `δt > 0`, `0 < ∫_{Ω_up} (1_{Z₁} - 1_{Z₂}) * (K_{δt} ⋆ (1_{Z₁} - 1_{Z₂}))`. -/
def IsStrictlyIntegrallyPosDefOn {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (K : Euc[d] → ℝ) : Prop :=
  ∀ (Z₁ Z₂ : Set (Euc[d])), MeasurableSet Z₁ → MeasurableSet Z₂ →
    Z₁ ⊆ (Ω_up : Set (Euc[d])) → Z₂ ⊆ (Ω_up : Set (Euc[d])) → Disjoint Z₁ Z₂ →
    0 < volume.real Z₁ → volume.real Z₁ = volume.real Z₂ → ∀ {δt : ℝ}, 0 < δt →
      0 < ∫ x in (Ω_up : Set (Euc[d])),
        (Z₁.indicator 1 x - Z₂.indicator 1 x) *
          (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
            (Z₁.indicator 1 - Z₂.indicator 1)) x

/-- Every even `L¹` kernel `K` with everywhere-positive Fourier transform
`0 < (fourierKernel K ξ).re` is strictly integrally positive definite on every bounded open
domain `Ω_up`. -/
theorem isStrictlyIntegrallyPosDefOn_of_fourier_pos {d : ℕ}
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_bd : Bornology.IsBounded (Ω_up : Set (Euc[d])))
    {K : Euc[d] → ℝ} (hKi : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_pos : ∀ ξ : Euc[d], 0 < (fourierKernel K ξ).re) :
    IsStrictlyIntegrallyPosDefOn Ω_up K := by
  intro Z₁ Z₂ hZ₁m hZ₂m hZ₁_sub hZ₂_sub hdisj hvol_pos hvol_eq δt hδt
  let w : Euc[d] → ℝ := Z₁.indicator 1 - Z₂.indicator 1
  have hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞ := hΩ_bd.measure_lt_top
  have hZ₁_fin : volume Z₁ < ∞ := lt_of_le_of_lt (measure_mono hZ₁_sub) hΩ_fin
  have hZ₂_fin : volume Z₂ < ∞ := lt_of_le_of_lt (measure_mono hZ₂_sub) hΩ_fin
  have hw_int : Integrable w volume :=
    (integrable_indicator_one_euc hZ₁m hZ₁_fin).sub (integrable_indicator_one_euc hZ₂m hZ₂_fin)
  have hw_2 : MemLp w 2 volume :=
    (memLp_two_indicator_one_euc hZ₁m hZ₁_fin).sub (memLp_two_indicator_one_euc hZ₂m hZ₂_fin)
  have hKδ_int : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hKi hδt
  have hKδ_even : ∀ x, kernelRescale d K δt (-x) = kernelRescale d K δt x :=
    kernelRescale_neg heven δt
  have hKδ_pos : ∀ ξ, 0 < (fourierKernel (kernelRescale d K δt) ξ).re := fun ξ ↦ by
    rw [fourierKernel_kernelRescale K hδt ξ]
    exact hK_pos (Real.sqrt δt • ξ)
  have hw_sq_eq : (fun x : Euc[d] ↦ w x ^ 2) = (Z₁ ∪ Z₂).indicator (1 : Euc[d] → ℝ) := by
    ext x
    by_cases h1 : x ∈ Z₁
    · have h2 : x ∉ Z₂ := Set.disjoint_left.mp hdisj h1
      simp [w, h1, h2]
    · by_cases h2 : x ∈ Z₂ <;> simp [w, h1, h2]
  have hw_nz : 0 < ∫ x : Euc[d], w x ^ 2 := by
    rw [hw_sq_eq, integral_indicator_one (hZ₁m.union hZ₂m), measureReal_def,
      measure_union hdisj hZ₂m, ENNReal.toReal_add hZ₁_fin.ne hZ₂_fin.ne]
    change 0 < volume.real Z₁ + volume.real Z₂
    linarith
  have hpos_full : 0 < ∫ x : Euc[d], w x *
      (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x :=
    integral_mul_convolution_pos_of_fourier_pos hKδ_int hKδ_even hKδ_pos hw_int hw_2 hw_nz
  have hrestrict_eq : ∫ x in (Ω_up : Set (Euc[d])), w x *
        (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x =
      ∫ x : Euc[d], w x * (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x := by
    rw [← integral_indicator Ω_up.isOpen.measurableSet]
    congr 1 with x
    by_cases hx : x ∈ (Ω_up : Set (Euc[d]))
    · simp [hx]
    · have h1 : x ∉ Z₁ := fun h ↦ hx (hZ₁_sub h)
      have h2 : x ∉ Z₂ := fun h ↦ hx (hZ₂_sub h)
      simp [w, hx, h1, h2]
  dsimp [w] at hrestrict_eq hpos_full
  rw [hrestrict_eq]
  exact hpos_full

private lemma memBV_of_perimeter_lt_top {d : ℕ} {Ω_up : TopologicalSpace.Opens (Euc[d])}
    (hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞) {E : Set (Euc[d])} (hEm : MeasurableSet E)
    (hE_sub : E ⊆ (Ω_up : Set (Euc[d]))) (hper : TauCeti.perimeter volume Ω_up E < ∞) :
    TauCeti.MemBV volume Ω_up (E.indicator 1) := by
  have hE_fin : volume E < ∞ := lt_of_le_of_lt (measure_mono hE_sub) hΩ_fin
  refine TauCeti.memBV_iff.mpr ⟨(integrable_indicator_one_euc hEm hE_fin).integrableOn, ?_⟩
  rwa [← TauCeti.perimeter_def]

private lemma exists_disjoint_memBV_subsets_of_not_ae_zero_or_one {d : ℕ} (hd : 1 ≤ d)
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_bd : Bornology.IsBounded (Ω_up : Set (Euc[d])))
    {u : Euc[d] → ℝ} (hu_bv : TauCeti.MemBV volume Ω_up u)
    (hu01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x ∈ Set.Icc (0 : ℝ) 1)
    (hu_not : ¬ ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x = 0 ∨ u x = 1) :
    ∃ (c : ℝ) (Z₁ Z₂ : Set (Euc[d])), 0 < c ∧ c < 1 / 2 ∧
      MeasurableSet Z₁ ∧ MeasurableSet Z₂ ∧
      Z₁ ⊆ (Ω_up : Set (Euc[d])) ∧ Z₂ ⊆ (Ω_up : Set (Euc[d])) ∧ Disjoint Z₁ Z₂ ∧
      TauCeti.MemBV volume Ω_up (Z₁.indicator 1) ∧
      TauCeti.MemBV volume Ω_up (Z₂.indicator 1) ∧
      0 < volume.real Z₁ ∧ volume.real Z₁ = volume.real Z₂ ∧
      ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), x ∈ Z₁ ∪ Z₂ → c < u x ∧ u x ≤ 1 - c := by
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞ := hΩ_bd.measure_lt_top
  have hum : AEMeasurable u (volume.restrict (Ω_up : Set (Euc[d]))) :=
    hu_bv.integrableOn.aestronglyMeasurable.aemeasurable
  let v : Euc[d] → ℝ := hum.mk u
  have hv_ae : u =ᵐ[volume.restrict (Ω_up : Set (Euc[d]))] v := hum.ae_eq_mk
  have hv_m : Measurable v := hum.measurable_mk
  have hv_bv : TauCeti.MemBV volume Ω_up v := (TauCeti.memBV_congr_ae hv_ae).mp hu_bv
  have hv01 : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hu01, hv_ae] with x hx hxy
    rwa [← hxy]
  have hv_not : ¬ ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), v x = 0 ∨ v x = 1 := by
    intro h
    apply hu_not
    filter_upwards [h, hv_ae] with x hx hxy
    rwa [hxy]
  let S₀ : Set (Euc[d]) := (Ω_up : Set (Euc[d])) ∩ {x | 0 < v x ∧ v x < 1}
  have hS₀_pos : 0 < volume S₀ := by
    rw [pos_iff_ne_zero]
    intro hzero
    apply hv_not
    have hae : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), ¬ (0 < v x ∧ v x < 1) := by
      have hm : MeasurableSet {x : Euc[d] | ¬ ¬ (0 < v x ∧ v x < 1)} :=
        ((measurableSet_lt measurable_const hv_m).inter
          (measurableSet_lt hv_m measurable_const)).compl.compl
      rw [ae_iff, Measure.restrict_apply hm]
      dsimp [S₀] at hzero
      refine measure_mono_null (fun x hx ↦ ?_) hzero
      exact ⟨hx.2, not_not.mp hx.1⟩
    filter_upwards [hv01, hae] with x hx01 hnot
    rcases hx01 with ⟨hge0, hle1⟩
    by_contra hne
    push Not at hne
    exact hnot ⟨lt_of_le_of_ne hge0 (Ne.symm hne.1), lt_of_le_of_ne hle1 hne.2⟩
  let S_n : ℕ → Set (Euc[d]) := fun n ↦
    (Ω_up : Set (Euc[d])) ∩ {x | (1 / (n + 3 : ℝ)) ≤ v x ∧ v x ≤ 1 - 1 / (n + 3 : ℝ)}
  have hS_union : S₀ = ⋃ n : ℕ, S_n n := by
    ext x
    simp only [S₀, S_n, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hxΩ, hpos, hlt1⟩
      refine ⟨Nat.ceil (max (1 / v x) (1 / (1 - v x))), hxΩ, ?_, ?_⟩
      · have hle : 1 / v x ≤ ((Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) : ℝ) + 3 :=
          (le_max_left _ _).trans ((Nat.le_ceil _).trans (by linarith))
        have hpos_den : (0 : ℝ) < (Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) + 3 := by
          positivity
        rw [one_div, inv_le_iff_one_le_mul₀ hpos_den]
        calc (1 : ℝ) = v x * (1 / v x) := by field_simp [hpos.ne']
          _ ≤ v x * ((Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) + 3) :=
              mul_le_mul_of_nonneg_left hle hpos.le
      · have h1mv : 0 < 1 - v x := sub_pos.mpr hlt1
        have hle : 1 / (1 - v x) ≤ ((Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) : ℝ) + 3 :=
          (le_max_right _ _).trans ((Nat.le_ceil _).trans (by linarith))
        have hpos_den : (0 : ℝ) < (Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) + 3 := by
          positivity
        rw [le_sub_comm, one_div, inv_le_iff_one_le_mul₀ hpos_den]
        calc (1 : ℝ) = (1 - v x) * (1 / (1 - v x)) := by field_simp [h1mv.ne']
          _ ≤ (1 - v x) * ((Nat.ceil (max (1 / v x) (1 / (1 - v x))) : ℕ) + 3) :=
              mul_le_mul_of_nonneg_left hle h1mv.le
    · rintro ⟨n, hxΩ, h1, h2⟩
      have hn : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
      exact ⟨hxΩ, lt_of_lt_of_le hn h1, by linarith⟩
  have hS_ex : ∃ N : ℕ, 0 < volume (S_n N) := by
    by_contra hnone
    push Not at hnone
    have hzero : volume S₀ = 0 := by
      rw [hS_union]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
    exact hS₀_pos.ne' hzero
  obtain ⟨N, hSN_pos⟩ := hS_ex
  let a : ℝ := 1 / (N + 3 : ℝ)
  have ha0 : 0 < a := by positivity
  have ha_half : a < 1 / 2 := by
    dsimp [a]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hper_ae : ∀ᵐ t : ℝ, TauCeti.perimeter volume Ω_up {x | t < v x} < ∞ :=
    TauCeti.ae_perimeter_setOf_lt_lt_top hv_bv.integrableOn.locallyIntegrableOn
      hv_bv.totalVariationOn_lt_top.ne
  have hex_t1 : ∃ t₁ ∈ Set.Ioo (a / 2) a, TauCeti.perimeter volume Ω_up {x | t₁ < v x} < ∞ := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo (a / 2) a ⊆ {t : ℝ | ¬ TauCeti.perimeter volume Ω_up {x | t < v x} < ∞} :=
      fun t ht ↦ not_lt.mpr (hnone t ht)
    have hzero : volume (Set.Ioo (a / 2) a) = 0 := measure_mono_null hsub (ae_iff.mp hper_ae)
    rw [Real.volume_Ioo] at hzero
    have hpos : 0 < a - a / 2 := by linarith
    have h0 : a - a / 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hzero
    linarith
  obtain ⟨t₁, ⟨ht1_lo, ht1_hi⟩, ht1_per⟩ := hex_t1
  have hex_t2 : ∃ t₂ ∈ Set.Ioo (1 - a) (1 - a / 2),
      TauCeti.perimeter volume Ω_up {x | t₂ < v x} < ∞ := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo (1 - a) (1 - a / 2) ⊆
        {t : ℝ | ¬ TauCeti.perimeter volume Ω_up {x | t < v x} < ∞} :=
      fun t ht ↦ not_lt.mpr (hnone t ht)
    have hzero : volume (Set.Ioo (1 - a) (1 - a / 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hper_ae)
    rw [Real.volume_Ioo] at hzero
    have hpos : 0 < (1 - a / 2) - (1 - a) := by linarith
    have h0 : (1 - a / 2) - (1 - a) ≤ 0 := ENNReal.ofReal_eq_zero.mp hzero
    linarith
  obtain ⟨t₂, ⟨ht2_lo, ht2_hi⟩, ht2_per⟩ := hex_t2
  let Z : Set (Euc[d]) := (Ω_up : Set (Euc[d])) ∩ ({x | t₁ < v x} \ {x | t₂ < v x})
  have hZ_m : MeasurableSet Z := hΩ_m.inter
    ((measurableSet_lt measurable_const hv_m).diff (measurableSet_lt measurable_const hv_m))
  have hZ_sub : Z ⊆ (Ω_up : Set (Euc[d])) := Set.inter_subset_left
  have hZ_fin : volume Z < ∞ := lt_of_le_of_lt (measure_mono hZ_sub) hΩ_fin
  have hSN_sub_Z : S_n N ⊆ Z := by
    intro x ⟨hxΩ, hx1, hx2⟩
    refine ⟨hxΩ, ⟨lt_of_lt_of_le ht1_hi hx1, fun hlt ↦ ?_⟩⟩
    exact absurd (lt_trans ht2_lo hlt) (not_lt.mpr hx2)
  have hZ_pos : 0 < volume.real Z := by
    have h0 : 0 < volume Z := lt_of_lt_of_le hSN_pos (measure_mono hSN_sub_Z)
    exact ENNReal.toReal_pos h0.ne' hZ_fin.ne
  have hZ_per : TauCeti.perimeter volume Ω_up Z < ∞ := by
    have heq : Z ∩ (Ω_up : Set (Euc[d])) =
        ({x | t₁ < v x} \ {x | t₂ < v x}) ∩ (Ω_up : Set (Euc[d])) := by
      ext x; simp [Z]; tauto
    rw [TauCeti.perimeter_congr_of_inter_eq heq]
    have hdiff := TauCeti.perimeter_diff_le (μ := volume) (Ω := Ω_up)
      (s := {x | t₁ < v x}) (t := {x | t₂ < v x})
      (measurableSet_lt measurable_const hv_m).nullMeasurableSet
      (measurableSet_lt measurable_const hv_m).nullMeasurableSet
    exact hdiff.trans_lt (ENNReal.add_lt_top.mpr ⟨ht1_per, ht2_per⟩)
  obtain ⟨R₀, hR₀⟩ := hΩ_bd.subset_closedBall (0 : Euc[d])
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hΩ_ball : (Ω_up : Set (Euc[d])) ⊆ Metric.closedBall (0 : Euc[d]) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let i₀ : Fin d := ⟨0, hd⟩
  let Z₁s : ℝ → Set (Euc[d]) := fun s ↦ Z ∩ {x : Euc[d] | x i₀ ≤ s}
  let Z₂s : ℝ → Set (Euc[d]) := fun s ↦ Z \ {x : Euc[d] | x i₀ ≤ s}
  have hZ₁_m : ∀ s : ℝ, MeasurableSet (Z₁s s) := fun s ↦ hZ_m.inter
    (measurableSet_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).measurable measurable_const)
  have hZ₂_m : ∀ s : ℝ, MeasurableSet (Z₂s s) := fun s ↦ hZ_m.diff
    (measurableSet_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).measurable measurable_const)
  have hH_per : ∀ s : ℝ,
      TauCeti.perimeter volume Ω_up ({x : Euc[d] | x i₀ ≤ s} ∩ Metric.closedBall 0 R) < ∞ := by
    intro s
    let H : Set (Euc[d]) := {x : Euc[d] | x i₀ ≤ s} ∩ Metric.closedBall 0 R
    have hH_conv : Convex ℝ H := by
      have hhalf : Convex ℝ {x : Euc[d] | x i₀ ≤ s} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        calc a * x i₀ + b * y i₀ ≤ a * s + b * s :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = (a + b) * s := by ring
          _ = s := by rw [hab, one_mul]
      exact hhalf.inter (convex_closedBall 0 R)
    have hH_bd : Bornology.IsBounded H := isBounded_closedBall.subset Set.inter_subset_right
    exact (TauCeti.perimeter_mono le_top).trans_lt (hH_conv.perimeter_lt_top hH_bd)
  have hZ₁_bv : ∀ s : ℝ, TauCeti.MemBV volume Ω_up ((Z₁s s).indicator 1) := by
    intro s
    have hper : TauCeti.perimeter volume Ω_up (Z₁s s) < ∞ := by
      let H : Set (Euc[d]) := {x : Euc[d] | x i₀ ≤ s} ∩ Metric.closedBall 0 R
      have heq : Z₁s s ∩ (Ω_up : Set (Euc[d])) = (Z ∩ H) ∩ (Ω_up : Set (Euc[d])) := by
        ext x; constructor
        · rintro ⟨⟨hxZ, hxs⟩, hxΩ⟩; exact ⟨⟨hxZ, ⟨hxs, hΩ_ball hxΩ⟩⟩, hxΩ⟩
        · rintro ⟨⟨hxZ, ⟨hxs, _⟩⟩, hxΩ⟩; exact ⟨⟨hxZ, hxs⟩, hxΩ⟩
      rw [TauCeti.perimeter_congr_of_inter_eq heq]
      have hHm : MeasurableSet H :=
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).measurable
          measurable_const).inter measurableSet_closedBall
      exact (TauCeti.perimeter_inter_le hZ_m.nullMeasurableSet hHm.nullMeasurableSet).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hZ_per, hH_per s⟩)
    exact memBV_of_perimeter_lt_top hΩ_fin (hZ₁_m s) (Set.inter_subset_left.trans hZ_sub) hper
  have hZ₂_bv : ∀ s : ℝ, TauCeti.MemBV volume Ω_up ((Z₂s s).indicator 1) := by
    intro s
    have hper : TauCeti.perimeter volume Ω_up (Z₂s s) < ∞ := by
      let H : Set (Euc[d]) := {x : Euc[d] | x i₀ ≤ s} ∩ Metric.closedBall 0 R
      have heq : Z₂s s ∩ (Ω_up : Set (Euc[d])) = (Z \ H) ∩ (Ω_up : Set (Euc[d])) := by
        ext x; constructor
        · rintro ⟨⟨hxZ, hxs⟩, hxΩ⟩; exact ⟨⟨hxZ, fun h ↦ hxs h.1⟩, hxΩ⟩
        · rintro ⟨⟨hxZ, hnot⟩, hxΩ⟩; exact ⟨⟨hxZ, fun hxs ↦ hnot ⟨hxs, hΩ_ball hxΩ⟩⟩, hxΩ⟩
      rw [TauCeti.perimeter_congr_of_inter_eq heq]
      have hHm : MeasurableSet H :=
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i₀).measurable
          measurable_const).inter measurableSet_closedBall
      exact (TauCeti.perimeter_diff_le hZ_m.nullMeasurableSet hHm.nullMeasurableSet).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hZ_per, hH_per s⟩)
    exact memBV_of_perimeter_lt_top hΩ_fin (hZ₂_m s) (Set.sdiff_subset.trans hZ_sub) hper
  let g : ℝ → ℝ := fun s ↦ volume.real (Z₁s s)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hg_eq : g = fun s ↦ ∫ x : Euc[d], (Z₁s s).indicator (1 : Euc[d] → ℝ) x := by
      ext s; simp [g, integral_indicator_one (hZ₁_m s)]
    rw [ContinuousAt, hg_eq]
    let e0 : Euc[d] := EuclideanSpace.single i₀ (1 : ℝ)
    have he0 : e0 ≠ 0 := by
      intro h
      have h0 := congrArg (fun z : Euc[d] ↦ z i₀) h
      simp [e0] at h0
    have hplane_null : volume {x : Euc[d] | x i₀ = s₀} = 0 := by
      have heq : {x : Euc[d] | x i₀ = s₀} = {x : Euc[d] | inner ℝ x e0 = s₀} := by
        ext x
        simp [e0, EuclideanSpace.inner_single_right]
      rw [heq]
      exact Measure.addHaar_setOf_inner_eq volume he0 s₀
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (Z.indicator (1 : Euc[d] → ℝ)) ?_ ?_
      (integrable_indicator_one_euc hZ_m hZ_fin) ?_
    · exact Filter.Eventually.of_forall fun s ↦ aestronglyMeasurable_const.indicator (hZ₁_m s)
    · refine Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Z₁s s
      · have hxZ : x ∈ Z := hx.1
        simp [hx, hxZ]
      · by_cases hxZ : x ∈ Z <;> simp [hx, hxZ]
    · have hae : ∀ᵐ x : Euc[d], x ∉ {y : Euc[d] | y i₀ = s₀} := by
        rw [ae_iff]; simpa using hplane_null
      filter_upwards [hae] with x hx
      change x i₀ ≠ s₀ at hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_nhds hlt] with s hs
        by_cases hxZ : x ∈ Z
        · simp [Z₁s, hxZ, hs.le, hlt.le]
        · simp [Z₁s, hxZ]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_nhds hgt] with s hs
        by_cases hxZ : x ∈ Z
        · simp [Z₁s, hxZ, not_le.mpr hs, not_le.mpr hgt]
        · simp [Z₁s, hxZ]
  have hg_lo : g (-R - 1) = 0 := by
    have hempty : Z₁s (-R - 1) = ∅ := by
      ext x
      simp only [Z₁s, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hxZ
      have hxb : x ∈ Metric.closedBall (0 : Euc[d]) R := hΩ_ball (hZ_sub hxZ)
      have hnorm : |x i₀| ≤ R := (PiLp.norm_apply_le x i₀).trans (by simpa [Metric.mem_closedBall,
        dist_zero_right] using hxb)
      linarith [(abs_le.mp hnorm).1]
    simp [g, hempty]
  have hg_hi : g (R + 1) = volume.real Z := by
    have hfull : Z₁s (R + 1) = Z := by
      ext x
      simp only [Z₁s, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.1, fun hxZ ↦ ⟨hxZ, ?_⟩⟩
      have hxb : x ∈ Metric.closedBall (0 : Euc[d]) R := hΩ_ball (hZ_sub hxZ)
      have hnorm : |x i₀| ≤ R := (PiLp.norm_apply_le x i₀).trans (by simpa [Metric.mem_closedBall,
        dist_zero_right] using hxb)
      linarith [(abs_le.mp hnorm).2]
    simp [g, hfull]
  have hmid : volume.real Z / 2 ∈ Set.Icc (g (-R - 1)) (g (R + 1)) := by
    rw [hg_lo, hg_hi]
    exact ⟨by linarith [hZ_pos], by linarith [hZ_pos]⟩
  obtain ⟨s_star, _, hs_eq⟩ := intermediate_value_Icc (by linarith : -R - 1 ≤ R + 1)
    hg_cont.continuousOn hmid
  let Z₁ : Set (Euc[d]) := Z₁s s_star
  let Z₂ : Set (Euc[d]) := Z₂s s_star
  have hZ₁2_disj : Disjoint Z₁ Z₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hZ₁2_union : Z₁ ∪ Z₂ = Z := by
    ext x; simp only [Z₁, Z₂, Z₁s, Z₂s, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]
    tauto
  have hZ₁_fin : volume Z₁ < ∞ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hZ_fin
  have hZ₂_fin : volume Z₂ < ∞ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hZ_fin
  have hvol1 : volume.real Z₁ = volume.real Z / 2 := hs_eq
  have hvol2 : volume.real Z₂ = volume.real Z / 2 := by
    have hun : volume.real (Z₁ ∪ Z₂) = volume.real Z₁ + volume.real Z₂ := by
      rw [measureReal_def, measure_union hZ₁2_disj (hZ₂_m s_star),
        ENNReal.toReal_add hZ₁_fin.ne hZ₂_fin.ne]
      rfl
    rw [hZ₁2_union] at hun
    linarith
  let c : ℝ := min t₁ (1 - t₂) / 2
  have hc0 : 0 < c := by
    have h1 : 0 < t₁ := by linarith [ht1_lo]
    have h2 : 0 < 1 - t₂ := by linarith [ht2_hi]
    dsimp [c]; positivity
  have hc_half : c < 1 / 2 := by
    have hc_le : c ≤ t₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [ht1_hi, ha_half]
  refine ⟨c, Z₁, Z₂, hc0, hc_half, hZ₁_m s_star, hZ₂_m s_star,
    Set.inter_subset_left.trans hZ_sub, Set.sdiff_subset.trans hZ_sub, hZ₁2_disj,
    hZ₁_bv s_star, hZ₂_bv s_star, by linarith, by linarith, ?_⟩
  filter_upwards [hv_ae] with x hxv hx12
  rw [hZ₁2_union] at hx12
  have hv1 : t₁ < v x := hx12.2.1
  have hv2 : v x ≤ t₂ := not_lt.mp hx12.2.2
  have hct1 : c < t₁ := by
    have hle : c ≤ t₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [show 0 < t₁ by linarith]
  have hct2 : c ≤ 1 - t₂ := by
    have hle : c ≤ (1 - t₂) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [show 0 < 1 - t₂ by linarith]
  rw [hxv]
  exact ⟨lt_trans hct1 hv1, le_trans hv2 (by linarith)⟩

/-- **Relaxation Equivalence (`Lemma 4.1`, sharp repaired form for `α > 0`)**:
If `1 ≤ d`, `Ω_up` is a bounded open domain, `K` is an `L¹` kernel that is strictly
integrally positive definite on `Ω_up`, `δt > 0`, `α > 0`, `β : ℝ` (in particular `β ≥ 0`), and
`L` is an `ℝ`-linear functional, then any minimizer `u ∈ 𝒦` (`bvRelaxedSet Ω_up A`) of
`α * obstacleEnergy Ω_up S K γSP γSV δt v + β * L v` belongs to `ℬ` (`bvIndicatorSet Ω_up A`). -/
theorem lemma_4_1_relaxation_eq {d : ℕ} (hd : 1 ≤ d)
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_bd : Bornology.IsBounded (Ω_up : Set (Euc[d])))
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK_int : Integrable K volume)
    (hK_posdef : IsStrictlyIntegrallyPosDefOn Ω_up K) (γSP γSV A : ℝ)
    {δt α : ℝ} (β : ℝ) (hδt : 0 < δt) (hα : 0 < α) (L : (Euc[d] → ℝ) →ₗ[ℝ] ℝ)
    {u : Euc[d] → ℝ} (hu_K : u ∈ bvRelaxedSet Ω_up A)
    (hmin : ∀ v ∈ bvRelaxedSet Ω_up A,
      α * obstacleEnergy Ω_up S K γSP γSV δt u + β * L u ≤
        α * obstacleEnergy Ω_up S K γSP γSV δt v + β * L v) :
    u ∈ bvIndicatorSet Ω_up A := by
  by_contra hu_not
  rcases hu_K with ⟨hu_bv, hu01, hu_int⟩
  have hu_not_ae : ¬ ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), u x = 0 ∨ u x = 1 :=
    fun h ↦ hu_not ⟨hu_bv, h, hu_int⟩
  obtain ⟨c, Z₁, Z₂, hc0, hc_half, hZ₁m, hZ₂m, hZ₁_sub, hZ₂_sub, hdisj,
    hZ₁_bv, hZ₂_bv, hZ₁_pos, hZ_eq, hZ_bounds⟩ :=
    exists_disjoint_memBV_subsets_of_not_ae_zero_or_one hd hΩ_bd hu_bv hu01 hu_not_ae
  let w : Euc[d] → ℝ := Z₁.indicator 1 - Z₂.indicator 1
  have hw_bv : TauCeti.MemBV volume Ω_up w := hZ₁_bv.sub hZ₂_bv
  have hw_int : ∫ x in (Ω_up : Set (Euc[d])), w x = 0 := by
    have hZ₁_fin : volume Z₁ < ∞ := lt_of_le_of_lt (measure_mono hZ₁_sub) hΩ_bd.measure_lt_top
    have hZ₂_fin : volume Z₂ < ∞ := lt_of_le_of_lt (measure_mono hZ₂_sub) hΩ_bd.measure_lt_top
    have hi1 : IntegrableOn (Z₁.indicator (1 : Euc[d] → ℝ)) (Ω_up : Set (Euc[d])) volume :=
      (integrable_indicator_one_euc hZ₁m hZ₁_fin).integrableOn
    have hi2 : IntegrableOn (Z₂.indicator (1 : Euc[d] → ℝ)) (Ω_up : Set (Euc[d])) volume :=
      (integrable_indicator_one_euc hZ₂m hZ₂_fin).integrableOn
    simp only [w, Pi.sub_apply]
    rw [integral_sub hi1 hi2, setIntegral_indicator hZ₁m,
      setIntegral_indicator hZ₂m, Set.inter_eq_right.mpr hZ₁_sub,
      Set.inter_eq_right.mpr hZ₂_sub]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, hZ_eq, sub_self]
  let t : ℝ := c / 2
  have ht0 : 0 < t := by positivity
  have htc : t < c := half_lt_self hc0
  have hu_mem : ∀ s : ℝ, |s| ≤ t → u + s • w ∈ bvRelaxedSet Ω_up A := fun s hs ↦ by
    refine ⟨hu_bv.add (hw_bv.smul s), ?_, ?_⟩
    · filter_upwards [hu01, hZ_bounds] with x hx01 hxZ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : x ∈ Z₁
      · have h2 : x ∉ Z₂ := Set.disjoint_left.mp hdisj h1
        have hxb := hxZ (Or.inl h1)
        have hwx : w x = 1 := by simp [w, h1, h2]
        rw [hwx, mul_one]
        rcases abs_le.mp hs with ⟨hsl, hsu⟩
        exact ⟨by linarith [hxb.1], by linarith [hxb.2, hc_half]⟩
      · by_cases h2 : x ∈ Z₂
        · have hxb := hxZ (Or.inr h2)
          have hwx : w x = -1 := by simp [w, h1, h2]
          rw [hwx, mul_neg_one]
          rcases abs_le.mp hs with ⟨hsl, hsu⟩
          exact ⟨by linarith [hxb.1], by linarith [hxb.2, hc_half]⟩
        · have hwx : w x = 0 := by simp [w, h1, h2]
          rw [hwx, mul_zero, add_zero]
          exact hx01
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add hu_bv.integrableOn (hw_bv.integrableOn.const_mul s),
        integral_const_mul, hw_int, mul_zero, add_zero, hu_int]
  have hpos_m : u + t • w ∈ bvRelaxedSet Ω_up A := hu_mem t (le_of_eq (abs_of_pos ht0))
  have hneg_m : u + (-t) • w ∈ bvRelaxedSet Ω_up A := hu_mem (-t) (by simp [abs_of_pos ht0])
  have hQ_pos : 0 < ∫ x in (Ω_up : Set (Euc[d])), w x *
      (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x :=
    hK_posdef Z₁ Z₂ hZ₁m hZ₂m hZ₁_sub hZ₂_sub hdisj hZ₁_pos hZ_eq hδt
  have hΩ_m : MeasurableSet (Ω_up : Set (Euc[d])) := Ω_up.isOpen.measurableSet
  have hΩ_fin : volume (Ω_up : Set (Euc[d])) < ∞ := hΩ_bd.measure_lt_top
  have hKδ : Integrable (kernelRescale d K δt) volume := integrable_kernelRescale hK_int hδt
  have hGδ : Integrable (kernelRescale d (isotropicGaussian d) δt) volume :=
    integrable_kernelRescale (integrable_isotropicGaussian d) hδt
  have hw_m : AEStronglyMeasurable w (volume.restrict (Ω_up : Set (Euc[d]))) :=
    hw_bv.integrableOn.aestronglyMeasurable
  have hw_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |w x| ≤ 1 :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases h1 : x ∈ Z₁
      · have h2 : x ∉ Z₂ := Set.disjoint_left.mp hdisj h1
        simp [w, h1, h2]
      · by_cases h2 : x ∈ Z₂ <;> simp [w, h1, h2]
  have hu_m : AEStronglyMeasurable u (volume.restrict (Ω_up : Set (Euc[d]))) :=
    hu_bv.integrableOn.aestronglyMeasurable
  have hu_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |u x| ≤ 1 :=
    hu01.mono fun x hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have h1_m : AEStronglyMeasurable (1 - u) (volume.restrict (Ω_up : Set (Euc[d]))) :=
    aestronglyMeasurable_const.sub hu_m
  have h1_b : ∀ᵐ x ∂(volume.restrict (Ω_up : Set (Euc[d]))), |(1 - u) x| ≤ 1 :=
    hu01.mono fun x hx ↦ by
      simp only [Pi.sub_apply, Pi.one_apply]
      exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hw_ext : (Ω_up : Set (Euc[d])).indicator w = w := by
    ext x
    by_cases hx : x ∈ (Ω_up : Set (Euc[d]))
    · simp [hx]
    · have h1 : x ∉ Z₁ := fun h ↦ hx (hZ₁_sub h)
      have h2 : x ∉ Z₂ := fun h ↦ hx (hZ₂_sub h)
      simp [w, hx, h1, h2]
  let Kw : Euc[d] → ℝ := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] w
  let K1u : Euc[d] → ℝ := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
    ((Ω_up : Set (Euc[d])).indicator (1 - u))
  let GS : Euc[d] → ℝ := kernelRescale d (isotropicGaussian d) δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
    S.indicator 1
  have hS_int : Integrable (S.indicator (1 : Euc[d] → ℝ)) volume :=
    integrable_indicator_one_euc hSm hS_fin
  have hS_2 : MemLp (S.indicator (1 : Euc[d] → ℝ)) 2 volume :=
    memLp_two_indicator_one_euc hSm hS_fin
  have hGS_2 : MemLp GS 2 volume := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hGδ.aestronglyMeasurable hS_int.aestronglyMeasurable (p := 2) (by norm_num)
    exact hy.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
      (memLp_one_iff_integrable.2 hGδ).eLpNorm_lt_top) hS_2.eLpNorm_lt_top)
  have hconv_lin : ∀ s : ℝ,
      (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ((Ω_up : Set (Euc[d])).indicator (1 - (u + s • w)))) =ᵐ[volume]
      fun x ↦ K1u x - s * Kw x := by
    intro s
    have hi1 : Integrable ((Ω_up : Set (Euc[d])).indicator (1 - u)) volume :=
      integrable_bounded_on hΩ_m hΩ_fin h1_m h1_b
    have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hi1
    have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_bounded_on hΩ_m hΩ_fin hw_m hw_b)
    filter_upwards [hae1, hae2] with x h1 h2
    have hind : (Ω_up : Set (Euc[d])).indicator (1 - (u + s • w)) =
        (Ω_up : Set (Euc[d])).indicator (1 - u) - s • ((Ω_up : Set (Euc[d])).indicator w) := by
      ext y
      by_cases hy : y ∈ (Ω_up : Set (Euc[d])) <;> simp [hy]; ring
    change ∫ y, kernelRescale d K δt y *
        ((Ω_up : Set (Euc[d])).indicator (1 - (u + s • w))) (x - y) =
      (∫ y, kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - u)) (x - y)) -
        s * (∫ y, kernelRescale d K δt y * w (x - y))
    have hsplit : ∀ y, kernelRescale d K δt y *
          ((Ω_up : Set (Euc[d])).indicator (1 - (u + s • w))) (x - y) =
        kernelRescale d K δt y * ((Ω_up : Set (Euc[d])).indicator (1 - u)) (x - y) -
          s * (kernelRescale d K δt y * w (x - y)) := fun y ↦ by
      have hy := congrFun hind (x - y)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw_ext] at hy
      rw [hy]; ring
    simp_rw [hsplit]
    have h1' : Integrable (fun y ↦ kernelRescale d K δt y *
        ((Ω_up : Set (Euc[d])).indicator (1 - u)) (x - y)) := by
      simpa [ContinuousLinearMap.mul_apply'] using h1.integrable
    have h2' : Integrable (fun y ↦ kernelRescale d K δt y * w (x - y)) := by
      simpa [hw_ext, ContinuousLinearMap.mul_apply'] using h2.integrable
    rw [integral_sub h1' (h2'.const_mul s), integral_const_mul, ← hw_ext]
  have hE_quad : ∀ s : ℝ,
      obstacleEnergy Ω_up S K γSP γSV δt (u + s • w) +
        obstacleEnergy Ω_up S K γSP γSV δt (u + (-s) • w) =
      2 * obstacleEnergy Ω_up S K γSP γSV δt u -
        2 * s ^ 2 * (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])), w x * Kw x := by
    intro s
    have hstep (r : ℝ) :
        obstacleEnergy Ω_up S K γSP γSV δt (u + r • w) =
          obstacleEnergy Ω_up S K γSP γSV δt u +
          r * (Real.sqrt δt)⁻¹ * (∫ x in (Ω_up : Set (Euc[d])),
            w x * K1u x - u x * Kw x + (γSP - γSV) * w x * GS x) -
          r ^ 2 * (Real.sqrt δt)⁻¹ * (∫ x in (Ω_up : Set (Euc[d])), w x * Kw x) := by
      have hae : (fun x ↦ (u + r • w) x *
            (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ]
              ((Ω_up : Set (Euc[d])).indicator (1 - (u + r • w)))) x +
            γSP * (u + r • w) x * GS x + γSV * (1 - (u + r • w) x) * GS x) =ᵐ[
          volume.restrict (Ω_up : Set (Euc[d]))]
          fun x ↦ (u x * K1u x + γSP * u x * GS x + γSV * (1 - u x) * GS x) +
            r * (w x * K1u x - u x * Kw x + (γSP - γSV) * w x * GS x) -
            r ^ 2 * (w x * Kw x) := by
        filter_upwards [ae_mono Measure.restrict_le_self (hconv_lin r)] with x hx
        rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hi_uK1u := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hu_m hu_b h1_m h1_b
      have hi_wK1u := integrable_mul_conv_on hΩ_m hΩ_fin hKδ hw_m hw_b h1_m h1_b
      have hi_uKw : IntegrableOn (fun x ↦ u x * Kw x) (Ω_up : Set (Euc[d])) volume := by
        simpa [Kw, hw_ext] using integrable_mul_conv_on hΩ_m hΩ_fin hKδ hu_m hu_b hw_m hw_b
      have hi_wKw : IntegrableOn (fun x ↦ w x * Kw x) (Ω_up : Set (Euc[d])) volume := by
        simpa [Kw, hw_ext] using integrable_mul_conv_on hΩ_m hΩ_fin hKδ hw_m hw_b hw_m hw_b
      have hi_GS_u : IntegrableOn (fun x ↦ γSP * u x * GS x) (Ω_up : Set (Euc[d])) volume :=
        ((indicator_ae_memLp_two hΩ_m hΩ_fin hu_m hu_b).integrable_mul hGS_2).const_mul γSP
          |>.integrableOn.congr_fun (fun x hx ↦ by
            dsimp only; rw [Pi.mul_apply, Set.indicator_of_mem hx]; ring) hΩ_m
      have hi_GS_1u : IntegrableOn (fun x ↦ γSV * (1 - u x) * GS x)
          (Ω_up : Set (Euc[d])) volume :=
        ((indicator_ae_memLp_two hΩ_m hΩ_fin h1_m h1_b).integrable_mul hGS_2).const_mul γSV
          |>.integrableOn.congr_fun (fun x hx ↦ by
            dsimp only
            rw [Pi.mul_apply, Set.indicator_of_mem hx, Pi.sub_apply, Pi.one_apply]
            ring) hΩ_m
      have hi_GS_w : IntegrableOn (fun x ↦ (γSP - γSV) * w x * GS x)
          (Ω_up : Set (Euc[d])) volume :=
        ((indicator_ae_memLp_two hΩ_m hΩ_fin hw_m hw_b).integrable_mul hGS_2).const_mul
          (γSP - γSV) |>.integrableOn.congr_fun (fun x hx ↦ by
            dsimp only; rw [Pi.mul_apply, Set.indicator_of_mem hx]; ring) hΩ_m
      have h0 : IntegrableOn (fun x ↦ u x * K1u x + γSP * u x * GS x + γSV * (1 - u x) * GS x)
          (Ω_up : Set (Euc[d])) volume := (hi_uK1u.add hi_GS_u).add hi_GS_1u
      have hlin : IntegrableOn (fun x ↦ r * (w x * K1u x - u x * Kw x +
            (γSP - γSV) * w x * GS x)) (Ω_up : Set (Euc[d])) volume :=
        ((hi_wK1u.sub hi_uKw).add hi_GS_w).const_mul r
      have h0lin : IntegrableOn (fun x ↦
            (u x * K1u x + γSP * u x * GS x + γSV * (1 - u x) * GS x) +
            r * (w x * K1u x - u x * Kw x + (γSP - γSV) * w x * GS x))
          (Ω_up : Set (Euc[d])) volume := h0.add hlin
      have hqd : IntegrableOn (fun x ↦ r ^ 2 * (w x * Kw x)) (Ω_up : Set (Euc[d])) volume :=
        hi_wKw.const_mul (r ^ 2)
      rw [obstacleEnergy_def, setIntegral_congr_ae hΩ_m ((ae_restrict_iff' hΩ_m).mp hae)]
      rw [integral_sub h0lin hqd, integral_add h0 hlin,
        integral_const_mul, integral_const_mul, obstacleEnergy_def]
      ring
    rw [hstep s, hstep (-s)]; ring
  have h1 := hmin (u + t • w) hpos_m
  have h2 := hmin (u + (-t) • w) hneg_m
  have hL_sum : L (u + t • w) + L (u + (-t) • w) = 2 * L u := by
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have hβL : β * L (u + t • w) + β * L (u + (-t) • w) = 2 * (β * L u) := by
    linear_combination β * hL_sum
  have hE_lt : α * (obstacleEnergy Ω_up S K γSP γSV δt (u + t • w) +
      obstacleEnergy Ω_up S K γSP γSV δt (u + (-t) • w)) =
      2 * (α * obstacleEnergy Ω_up S K γSP γSV δt u) -
        2 * t ^ 2 * α * (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])), w x * Kw x := by
    rw [hE_quad t]; ring
  have hsqrt_pos : 0 < (Real.sqrt δt)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hδt)
  have hpen_pos : 0 < 2 * t ^ 2 * α * (Real.sqrt δt)⁻¹ *
      ∫ x in (Ω_up : Set (Euc[d])), w x * Kw x := by positivity
  linarith [h1, h2, hβL, hE_lt, hpen_pos]

/-- **Corollary of Lemma 4.1 for Fourier-positive kernels**: every even integrable kernel `K`
with `0 < (fourierKernel K ξ).re` everywhere yields equivalence of minimizers between `ℬ` and
`𝒦` for `α > 0`. -/
theorem lemma_4_1_of_fourier_pos {d : ℕ} (hd : 1 ≤ d)
    {Ω_up : TopologicalSpace.Opens (Euc[d])} (hΩ_bd : Bornology.IsBounded (Ω_up : Set (Euc[d])))
    {S : Set (Euc[d])} (hSm : MeasurableSet S) (hS_fin : volume S < ∞)
    {K : Euc[d] → ℝ} (hK_int : Integrable K volume) (heven : ∀ x, K (-x) = K x)
    (hK_pos : ∀ ξ : Euc[d], 0 < (fourierKernel K ξ).re) (γSP γSV A : ℝ)
    {δt α : ℝ} (β : ℝ) (hδt : 0 < δt) (hα : 0 < α) (L : (Euc[d] → ℝ) →ₗ[ℝ] ℝ)
    {u : Euc[d] → ℝ} (hu_K : u ∈ bvRelaxedSet Ω_up A)
    (hmin : ∀ v ∈ bvRelaxedSet Ω_up A,
      α * obstacleEnergy Ω_up S K γSP γSV δt u + β * L u ≤
        α * obstacleEnergy Ω_up S K γSP γSV δt v + β * L v) :
    u ∈ bvIndicatorSet Ω_up A :=
  lemma_4_1_relaxation_eq hd hΩ_bd hSm hS_fin hK_int
    (isStrictlyIntegrallyPosDefOn_of_fourier_pos hΩ_bd hK_int heven hK_pos)
    γSP γSV A β hδt hα L hu_K hmin

/-! ### 3. 2D Benchmark Domain and Lemma 4.1 Counterexamples (`README.md#formalization-notes`) -/

/-- Measure-preserving equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
private noncomputable def euc2EquivProd : Euc[2] ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euc2EquivProd :
    MeasurePreserving euc2EquivProd volume (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Exact Lebesgue volume of an open axis-aligned rectangle `(a, b) × (c, d)` in `ℝ^2`. -/
private lemma volume_openRect2D {a b c d : ℝ} (hab : a ≤ b) :
    volume {x : Euc[2] | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  have heq : {x : Euc[2] | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d} =
      euc2EquivProd ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) := by
    ext x
    simp [euc2EquivProd, Set.mem_prod, Set.mem_Ioo, and_assoc]
  rw [heq, measurePreserving_euc2EquivProd.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

/-- Bounded upper computational domain `Ω_up = (-5, 5) × (0, 5)` from Section 4.2.1. -/
def rectUp2D : TopologicalSpace.Opens (Euc[2]) :=
  ⟨{x : Euc[2] | -5 < x 0 ∧ x 0 < 5 ∧ 0 < x 1 ∧ x 1 < 5}, by
    simp only [Set.ofPred_and]
    refine IsOpen.inter (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)) ?_
    refine IsOpen.inter (isOpen_lt
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const) ?_
    exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const)⟩

/-- Carrier-set unfolding of `rectUp2D`. -/
theorem rectUp2D_def :
    (rectUp2D : Set (Euc[2])) = {x : Euc[2] | -5 < x 0 ∧ x 0 < 5 ∧ 0 < x 1 ∧ x 1 < 5} := rfl

/-- Membership characterization for `rectUp2D`. -/
@[simp, grind =]
theorem mem_rectUp2D {x : Euc[2]} :
    x ∈ rectUp2D ↔ -5 < x 0 ∧ x 0 < 5 ∧ 0 < x 1 ∧ x 1 < 5 := Iff.rfl

/-- Flat substrate region `S = (-5, 5) × (-5, 0]` from Section 4.2.1. -/
def rectSubstrate2D : Set (Euc[2]) :=
  {x : Euc[2] | -5 < x 0 ∧ x 0 < 5 ∧ -5 < x 1 ∧ x 1 ≤ 0}

/-- Definitional unfolding of `rectSubstrate2D`. -/
theorem rectSubstrate2D_def :
    rectSubstrate2D = {x : Euc[2] | -5 < x 0 ∧ x 0 < 5 ∧ -5 < x 1 ∧ x 1 ≤ 0} := rfl

/-- Membership characterization for `rectSubstrate2D`. -/
@[simp, grind =]
theorem mem_rectSubstrate2D {x : Euc[2]} :
    x ∈ rectSubstrate2D ↔ -5 < x 0 ∧ x 0 < 5 ∧ -5 < x 1 ∧ x 1 ≤ 0 := Iff.rfl

/-- Initial square particle `P^0 = (-1.25, 1.25) × (0, 2.5)` from Section 4.2.1 (`A = 25/4`). -/
def squareParticle0 : Set (Euc[2]) :=
  {x : Euc[2] | -(5 / 4 : ℝ) < x 0 ∧ x 0 < 5 / 4 ∧ 0 < x 1 ∧ x 1 < 5 / 2}

/-- Definitional unfolding of `squareParticle0`. -/
theorem squareParticle0_def :
    squareParticle0 =
      {x : Euc[2] | -(5 / 4 : ℝ) < x 0 ∧ x 0 < 5 / 4 ∧ 0 < x 1 ∧ x 1 < 5 / 2} := rfl

/-- Membership characterization for `squareParticle0`. -/
@[simp, grind =]
theorem mem_squareParticle0 {x : Euc[2]} :
    x ∈ squareParticle0 ↔
      -(5 / 4 : ℝ) < x 0 ∧ x 0 < 5 / 4 ∧ 0 < x 1 ∧ x 1 < 5 / 2 := Iff.rfl

/-- `rectUp2D = (-5, 5) × (0, 5)` is bounded. -/
theorem isBounded_rectUp2D : Bornology.IsBounded (rectUp2D : Set (Euc[2])) := by
  have hb : Bornology.IsBounded (Metric.closedBall (0 : Euc[2]) 8) := isBounded_closedBall
  refine hb.subset fun x hx ↦ ?_
  simp only [SetLike.mem_coe, mem_rectUp2D] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : x 0 ^ 2 < 25 := by nlinarith
  have h1 : x 1 ^ 2 < 25 := by nlinarith
  calc √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = √(x 0 ^ 2 + x 1 ^ 2) := by simp
    _ ≤ √(8 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 8 := Real.sqrt_sq (by positivity)

/-- `rectUp2D` has exact Lebesgue area `50`. -/
theorem volume_real_rectUp2D : volume.real (rectUp2D : Set (Euc[2])) = 50 := by
  have hv := volume_openRect2D (a := -5) (b := 5) (c := 0) (d := 5) (by norm_num)
  have hvol : volume (rectUp2D : Set (Euc[2])) = ENNReal.ofReal 50 := by
    rw [rectUp2D_def]
    exact hv.trans (by norm_num)
  simp [Measure.real, hvol]

/-- `rectSubstrate2D` is measurable and has finite volume. -/
theorem measurableSet_rectSubstrate2D : MeasurableSet rectSubstrate2D := by
  have hc0 : Measurable (fun x : Euc[2] ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hc1 : Measurable (fun x : Euc[2] ↦ x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  exact (measurableSet_lt measurable_const hc0).inter ((measurableSet_lt hc0 measurable_const).inter
    ((measurableSet_lt measurable_const hc1).inter (measurableSet_le hc1 measurable_const)))

/-- `rectSubstrate2D` has finite Lebesgue measure. -/
theorem volume_rectSubstrate2D_lt_top : volume rectSubstrate2D < ∞ := by
  have hb : Bornology.IsBounded (Metric.closedBall (0 : Euc[2]) 8) := isBounded_closedBall
  refine lt_of_le_of_lt (measure_mono (fun x hx ↦ ?_)) hb.measure_lt_top
  rw [mem_rectSubstrate2D] at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : x 0 ^ 2 < 25 := by nlinarith
  have h1 : x 1 ^ 2 < 25 := by nlinarith
  calc √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) = √(x 0 ^ 2 + x 1 ^ 2) := by simp
    _ ≤ √(8 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 8 := Real.sqrt_sq (by positivity)

/-- `squareParticle0` is measurable. -/
theorem measurableSet_squareParticle0 : MeasurableSet squareParticle0 :=
  ((measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable).inter
    ((measurableSet_lt (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable measurable_const).inter
    ((measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable).inter
    (measurableSet_lt (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable measurable_const))))

/-- Exact area `25 / 4` of the initial square particle `squareParticle0` (`2.5 × 2.5`). -/
theorem volume_real_squareParticle0 : volume.real squareParticle0 = 25 / 4 := by
  have hv := volume_openRect2D (a := -(5 / 4)) (b := 5 / 4) (c := 0) (d := 5 / 2) (by norm_num)
  have hvol : volume squareParticle0 = ENNReal.ofReal (25 / 4) := by
    rw [squareParticle0_def]
    exact hv.trans (by norm_num)
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num)]

/-- Genuine `α = 0` counterexample to the Section 4.1 (`\label{lemma_1}`) proof claim on the
2D benchmark domain `rectUp2D = (-5, 5) × (0, 5)` with `A = 25/4`, standard Gaussian `K`, `α = 0`,
`β = 1`, and a nonzero `ℝ`-linear functional `L` extending `v ↦ ∫_{rectUp2D} v`:
the constant function `u ≡ 1/8` lies in `𝒦` and minimizes `0 * E + 1 * L` over `𝒦`, yet
`u ∉ ℬ` (and `L u = 25/4 ≠ 0`). -/
theorem lemma_4_1_alpha_zero_counterexample :
    ∃ (u : Euc[2] → ℝ) (L : (Euc[2] → ℝ) →ₗ[ℝ] ℝ),
      L u ≠ 0 ∧ u ∈ bvRelaxedSet rectUp2D (25 / 4) ∧
      (∀ v ∈ bvRelaxedSet rectUp2D (25 / 4),
        (0 : ℝ) * obstacleEnergy rectUp2D rectSubstrate2D (isotropicGaussian 2) (3 / 2) 1 1 u +
          (1 : ℝ) * L u ≤
        (0 : ℝ) * obstacleEnergy rectUp2D rectSubstrate2D (isotropicGaussian 2) (3 / 2) 1 1 v +
          (1 : ℝ) * L v) ∧
      u ∉ bvIndicatorSet rectUp2D (25 / 4) := by
  let W : Submodule ℝ (Euc[2] → ℝ) :=
    { carrier := {f | IntegrableOn f (rectUp2D : Set (Euc[2])) volume}
      zero_mem' := integrableOn_zero
      add_mem' := fun hf hg ↦ hf.add hg
      smul_mem' := fun c _ hf ↦ hf.smul c }
  let I : W →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x in (rectUp2D : Set (Euc[2])), f.1 x
      map_add' := fun f g ↦ integral_add f.2 g.2
      map_smul' := fun c f ↦ by simpa using integral_const_mul c f.1 }
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let L : (Euc[2] → ℝ) →ₗ[ℝ] ℝ := I.comp (Submodule.projectionOnto W W' hcompl)
  have hL_eq : ∀ f : Euc[2] → ℝ, IntegrableOn f (rectUp2D : Set (Euc[2])) volume →
      L f = ∫ x in (rectUp2D : Set (Euc[2])), f x := by
    intro f hf
    change I (Submodule.projectionOnto W W' hcompl ((⟨f, hf⟩ : W) : Euc[2] → ℝ)) = _
    rw [Submodule.projectionOnto_apply_left hcompl ⟨f, hf⟩]
    rfl
  let u : Euc[2] → ℝ := fun _ ↦ (1 / 8 : ℝ)
  have hu_intOn : IntegrableOn u (rectUp2D : Set (Euc[2])) volume :=
    integrableOn_const (hs := isBounded_rectUp2D.measure_lt_top.ne)
  have hu_bv : TauCeti.MemBV volume rectUp2D u := by
    refine TauCeti.memBV_iff.mpr ⟨hu_intOn, ?_⟩
    change TauCeti.totalVariationOn volume rectUp2D (fun _ ↦ (1 / 8 : ℝ)) < ∞
    rw [TauCeti.totalVariationOn_const]
    exact ENNReal.zero_lt_top
  have hu_int : ∫ x in (rectUp2D : Set (Euc[2])), u x = 25 / 4 := by
    rw [setIntegral_const, smul_eq_mul, volume_real_rectUp2D]
    norm_num
  have hu_K : u ∈ bvRelaxedSet rectUp2D (25 / 4) :=
    ⟨hu_bv, Filter.Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩, hu_int⟩
  refine ⟨u, L, ?_, hu_K, ?_, ?_⟩
  · rw [hL_eq u hu_intOn, hu_int]; norm_num
  · intro v ⟨hv_bv, _, hv_int⟩
    rw [zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul,
      hL_eq u hu_intOn, hL_eq v hv_bv.integrableOn, hu_int, hv_int]
  · intro ⟨_, hbin, _⟩
    have hpt : (∀ᵐ x ∂(volume.restrict (rectUp2D : Set (Euc[2]))), False) :=
      hbin.mono fun _ hx ↦ by rcases hx with h | h <;> norm_num [u] at h
    have hzero : volume (rectUp2D : Set (Euc[2])) = 0 := by
      rw [ae_iff] at hpt
      simpa using hpt
    have hpos : volume.real (rectUp2D : Set (Euc[2])) = 0 := by
      simp [Measure.real, hzero]
    linarith [volume_real_rectUp2D]

/-- Symmetric two-argument kernel obstacle energy matching the integral quadratic form
`∫ K(x, y) u(x) u(y) dx dy ≥ 0` in Section 4.1 (`main.tex` line 556). -/
noncomputable def twoArgObstacleEnergy {d : ℕ} (Ω_up : TopologicalSpace.Opens (Euc[d]))
    (K2 : Euc[d] → Euc[d] → ℝ) (δt : ℝ) (u : Euc[d] → ℝ) : ℝ :=
  (Real.sqrt δt)⁻¹ * ∫ x in (Ω_up : Set (Euc[d])),
    u x * ∫ y in (Ω_up : Set (Euc[d])), K2 x y * (1 - u y)

/-- Genuine counterexample for non-strict positive semidefiniteness (`≥ 0` as stated in
Section 4.1, `main.tex` line 556): for the smooth, symmetric kernel `K2(x, y) = 1`, which
satisfies `∫∫ K2(x, y) u(x) u(y) dx dy = (∫ u)² ≥ 0` for every `u ∈ L¹(Ω_up)`, `α = 1`, `β = 0`,
and `L = 0`, the constant function `u ≡ 1/8` lies in `𝒦` and minimizes `twoArgObstacleEnergy`,
yet `u ∉ ℬ` (`README.md#formalization-notes`). -/
theorem lemma_4_1_psd_counterexample :
    let K2 : Euc[2] → Euc[2] → ℝ := fun _ _ ↦ 1
    (∀ x y, K2 x y = K2 y x) ∧
    (∀ f : Euc[2] → ℝ, IntegrableOn f (rectUp2D : Set (Euc[2])) volume →
      0 ≤ ∫ x in (rectUp2D : Set (Euc[2])), f x *
        ∫ y in (rectUp2D : Set (Euc[2])), K2 x y * f y) ∧
    ∃ u : Euc[2] → ℝ, u ∈ bvRelaxedSet rectUp2D (25 / 4) ∧
      (∀ v ∈ bvRelaxedSet rectUp2D (25 / 4),
        twoArgObstacleEnergy rectUp2D K2 1 u ≤ twoArgObstacleEnergy rectUp2D K2 1 v) ∧
      u ∉ bvIndicatorSet rectUp2D (25 / 4) := by
  dsimp only
  refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
  · intro f hf
    have heq : (fun x : Euc[2] ↦ f x * ∫ y in (rectUp2D : Set (Euc[2])), (1 : ℝ) * f y) =
        fun x ↦ f x * ∫ y in (rectUp2D : Set (Euc[2])), f y := by
      ext x; simp
    rw [heq, integral_mul_const]
    exact mul_self_nonneg _
  · let u : Euc[2] → ℝ := fun _ ↦ (1 / 8 : ℝ)
    have hu_intOn : IntegrableOn u (rectUp2D : Set (Euc[2])) volume :=
      integrableOn_const (hs := isBounded_rectUp2D.measure_lt_top.ne)
    have hu_bv : TauCeti.MemBV volume rectUp2D u := by
      refine TauCeti.memBV_iff.mpr ⟨hu_intOn, ?_⟩
      change TauCeti.totalVariationOn volume rectUp2D (fun _ ↦ (1 / 8 : ℝ)) < ∞
      rw [TauCeti.totalVariationOn_const]
      exact ENNReal.zero_lt_top
    have hu_int : ∫ x in (rectUp2D : Set (Euc[2])), u x = 25 / 4 := by
      rw [setIntegral_const, smul_eq_mul, volume_real_rectUp2D]; norm_num
    have hu_K : u ∈ bvRelaxedSet rectUp2D (25 / 4) :=
      ⟨hu_bv, Filter.Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩, hu_int⟩
    have hconst : ∀ v ∈ bvRelaxedSet rectUp2D (25 / 4),
        twoArgObstacleEnergy rectUp2D (fun _ _ ↦ 1) 1 v = (25 / 4 : ℝ) * (50 - 25 / 4) := by
      intro v ⟨hv_bv, _, hv_int⟩
      have h1 : ∫ y in (rectUp2D : Set (Euc[2])), (1 - v y) = 50 - 25 / 4 := by
        have h1_int : IntegrableOn (fun _ : Euc[2] ↦ (1 : ℝ)) (rectUp2D : Set (Euc[2])) volume :=
          integrableOn_const (hs := isBounded_rectUp2D.measure_lt_top.ne)
        rw [integral_sub h1_int hv_bv.integrableOn, setIntegral_const, smul_eq_mul,
          volume_real_rectUp2D, mul_one, hv_int]
      simp only [twoArgObstacleEnergy, Real.sqrt_one, inv_one, one_mul, h1, integral_mul_const,
        hv_int]
    refine ⟨u, hu_K, fun v hv ↦ by rw [hconst u hu_K, hconst v hv], ?_⟩
    intro ⟨_, hbin, _⟩
    have hpt : (∀ᵐ x ∂(volume.restrict (rectUp2D : Set (Euc[2]))), False) :=
      hbin.mono fun _ hx ↦ by rcases hx with h | h <;> norm_num [u] at h
    have hzero : volume (rectUp2D : Set (Euc[2])) = 0 := by
      rw [ae_iff] at hpt; simpa using hpt
    have hpos : volume.real (rectUp2D : Set (Euc[2])) = 0 := by simp [Measure.real, hzero]
    linarith [volume_real_rectUp2D]

end Papers.arxiv_2105_13171
