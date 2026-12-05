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

public import PaperLib.Geometry.Convex.Zonoid.CosineTransform
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Two-Phase Anisotropic Thresholding, Esedoglu–Otto Stability, and Kernel Surface Tension

This module formalizes Section 3.1 of Siddharth Gavhale and Karel Svadlenka,
*Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`):

- **Rescaled kernels & BMO**: `kernelRescale` (`K_{δt}`), `integral_kernelRescale`, `bmoDiffuse`,
  `bmoThreshold`, `bmoStep`, `measurableSet_bmoStep`, `volume_bmoStep_lt_top`.
- **Kernel admissibility and discrete energy**:
  `IsAdmissibleKernel` (`K ∈ L¹`, `‖·‖ |K| ∈ L¹`, `K(-x) = K(x)`, `∫ K = 1`),
  `approxEnergy δt P K = (√δt)⁻¹ ∫_{ℝ^d \ P} (K_{δt} ⋆ 1_P) dx`, symmetry, and nonnegativity.
- **Unconditional energy dissipation (`bmoStep_approxEnergy_le`)**:
  If `K` satisfies `IsAdmissibleKernel` and `0 ≤ (fourierKernel K ξ).re` (so `0 ≤ 𝓕 K ξ` for `K`
  even), then for every `δt > 0` and every measurable finite-volume set `P ⊆ ℝ^d`, the BMO update
  `P' = bmoStep d K δt P` automatically has finite volume and satisfies
  `approxEnergy d δt P' K ≤ approxEnergy d δt P K` (and monotonically over all iterations).
- **Kernel-induced surface tension, half-space consistency, and mobility**:
  `kernelSurfaceTension K n = (1/2) ∫ |⟪n, y⟫| K y dy` and
  `halfSpaceSliceEnergy_eq_kernelSurfaceTension`,
  `kernelMobility K n = (∫_{n^⊥} K dμHE[d - 1])⁻¹`, `kernelMobility_eq_inv_integral_orthogonal`,
  and **Zonoid representation** (`exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension`).
- **Elsey–Esedoglu barrier theorem (`theorem_3_2_zonoid_barrier`)**:
  Every nonnegative admissible kernel generates a zonoid Wulff body, and non-zonoids (such as the
  3D regular octahedron) have a positive Hausdorff neighborhood inaccessible to nonnegative kernels.

## Main declarations

- `Papers.«arxiv-2105.13171».kernelRescale`, `integral_kernelRescale`,
  `bmoDiffuse`, `bmoThreshold`, `bmoStep`, `measurableSet_bmoStep`, `volume_bmoStep_lt_top`.
- `Papers.«arxiv-2105.13171».IsAdmissibleKernel`, `approxEnergy`, `approxEnergy_nonneg`,
  `bmoStep_approxEnergy_le`, `bmoStep_approxEnergy_le_iterate`.
- `Papers.«arxiv-2105.13171».kernelSurfaceTension`, `halfSpaceSliceEnergy_eq_kernelSurfaceTension`,
  `kernelMobility`, `kernelMobility_eq_inv_integral_orthogonal`,
  `exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension`, `theorem_3_2_zonoid_barrier`,
  `theorem_3_2_octahedron_barrier`.

## Source correspondence

- Section 3.1 (Two-phase anisotropic BMO algorithm, unconditional energy stability, kernel
  surface tension and mobility, and the zonoid barrier theorem) of `arXiv:2105.13171`.

## Formalization notes

- None (`README.md#formalization-notes`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Real
open scoped BigOperators ComplexOrder Convolution FourierTransform Pointwise RealInnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Kernel Rescaling and Algorithm 1 (Two-Phase Anisotropic BMO) -/

/-- Rescaled convolution kernel `K_{δt}(x) = δt^{-d/2} K(x / √δt)` for time step `δt > 0`
(Algorithm 1, `arXiv:2105.13171`). -/
noncomputable def kernelRescale (d : ℕ) (K : Euc[d] → ℝ) (δt : ℝ) (x : Euc[d]) : ℝ :=
  δt ^ (-(d : ℝ) / 2) * K ((Real.sqrt δt)⁻¹ • x)

/-- Definitional unfolding of `kernelRescale`. -/
theorem kernelRescale_def (d : ℕ) (K : Euc[d] → ℝ) (δt : ℝ) (x : Euc[d]) :
    kernelRescale d K δt x = δt ^ (-(d : ℝ) / 2) * K ((Real.sqrt δt)⁻¹ • x) := rfl

/-- Nonnegativity is preserved under rescaling when `0 < δt`. -/
theorem kernelRescale_nonneg {d : ℕ} {K : Euc[d] → ℝ} (hK : ∀ x, 0 ≤ K x) {δt : ℝ}
    (hδt : 0 < δt) (x : Euc[d]) : 0 ≤ kernelRescale d K δt x :=
  mul_nonneg (Real.rpow_nonneg hδt.le _) (hK _)

/-- Evenness `K(-x) = K(x)` is preserved under `kernelRescale`. -/
theorem kernelRescale_neg {d : ℕ} {K : Euc[d] → ℝ} (heven : ∀ x, K (-x) = K x) (δt : ℝ)
    (x : Euc[d]) : kernelRescale d K δt (-x) = kernelRescale d K δt x := by
  simp only [kernelRescale_def, smul_neg, heven]

/-- Change of variables for the Lebesgue integral of `kernelRescale` when `δt > 0`:
`∫ K_{δt} = ∫ K`. -/
theorem integral_kernelRescale {d : ℕ} (K : Euc[d] → ℝ) {δt : ℝ} (hδt : 0 < δt) :
    ∫ x : Euc[d], kernelRescale d K δt x = ∫ x : Euc[d], K x := by
  let c : ℝ := (Real.sqrt δt)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hδt)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hjac : |c| ^ (Module.finrank ℝ (Euc[d])) = δt ^ (-(d : ℝ) / 2) := by
    rw [finrank_euclideanSpace_fin, abs_of_pos hc_pos, inv_pow, ← Real.rpow_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hδt.le, ← Real.rpow_neg hδt.le]
    congr 1
    ring
  rw [show (fun x ↦ kernelRescale d K δt x) =
      fun x ↦ |c| ^ (Module.finrank ℝ (Euc[d])) * K (c • x) by
    ext x
    rw [kernelRescale_def, hjac]]
  rw [MeasureTheory.integral_const_mul, Measure.integral_comp_smul volume K c, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hc_pos _)), abs_of_pos hc_pos, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hc_ne), one_mul]

/-- Integrability of `kernelRescale d K δt` for `δt > 0` whenever `K` is integrable. -/
theorem integrable_kernelRescale {d : ℕ} {K : Euc[d] → ℝ} (hK : Integrable K) {δt : ℝ}
    (hδt : 0 < δt) : Integrable (kernelRescale d K δt) := by
  let c : ℝ := (Real.sqrt δt)⁻¹
  have hc_ne : c ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hδt)).ne'
  exact ((integrable_comp_smul_iff volume K hc_ne).mpr hK).const_mul _

/-- Convolution step: `U(x) = (K_{δt} ⋆ 1_P)(x)`. -/
noncomputable def bmoDiffuse (d : ℕ) (K : Euc[d] → ℝ) (δt : ℝ) (P : Set (Euc[d])) :
    Euc[d] → ℝ :=
  kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] P.indicator (1 : Euc[d] → ℝ)

/-- Definitional unfolding of `bmoDiffuse`. -/
theorem bmoDiffuse_def (d : ℕ) (K : Euc[d] → ℝ) (δt : ℝ) (P : Set (Euc[d])) (x : Euc[d]) :
    bmoDiffuse d K δt P x =
      ∫ y : Euc[d], kernelRescale d K δt y * P.indicator (1 : Euc[d] → ℝ) (x - y) := rfl

/-- Thresholding step: `P^{k+1} = {x | U(x) ≥ (1 / 2) ∫ K}`. -/
def bmoThreshold (d : ℕ) (K : Euc[d] → ℝ) (U : Euc[d] → ℝ) : Set (Euc[d]) :=
  {x : Euc[d] | (1 / 2 : ℝ) * (∫ y : Euc[d], K y) ≤ U x}

/-- Full time step of the two-phase BMO scheme: `P^{k+1} = bmoStep d K δt P^k`. -/
noncomputable def bmoStep (d : ℕ) (K : Euc[d] → ℝ) (δt : ℝ) (P : Set (Euc[d])) :
    Set (Euc[d]) :=
  bmoThreshold d K (bmoDiffuse d K δt P)

/-- Membership in `bmoStep d K δt P`. -/
@[simp, grind =]
theorem mem_bmoStep {d : ℕ} {K : Euc[d] → ℝ} {δt : ℝ} {P : Set (Euc[d])} {x : Euc[d]} :
    x ∈ bmoStep d K δt P ↔ (1 / 2 : ℝ) * (∫ y : Euc[d], K y) ≤ bmoDiffuse d K δt P x :=
  Iff.rfl

/-! ### 2. Kernel Assumptions, Approximate Energy, and Esedoglu–Otto Stability -/

/-- Kernel admissibility assumptions:
`K ∈ L¹`, `x ↦ ‖x‖ * |K x|` integrable (covering `x K(x) ∈ L¹`), `K(-x) = K(x)`, and `∫ K = 1`. -/
structure IsAdmissibleKernel (d : ℕ) (K : Euc[d] → ℝ) : Prop where
  /-- `K ∈ L¹(ℝ^d)`. -/
  integrable : Integrable K
  /-- First moment `‖x‖ * K(x)` is integrable (`x K(x) ∈ L¹(ℝ^d)`). -/
  integrable_moment : Integrable (fun x : Euc[d] ↦ ‖x‖ * |K x|)
  /-- Kernel is even: `K(-x) = K(x)`. -/
  even : ∀ x : Euc[d], K (-x) = K x
  /-- Unit total mass: `∫ K = 1`. -/
  integral_eq_one : ∫ x : Euc[d], K x = 1

/-- Under `IsAdmissibleKernel`, `bmoStep` thresholds `bmoDiffuse d K δt P` against `1 / 2`. -/
theorem mem_bmoStep_of_admissible {d : ℕ} {K : Euc[d] → ℝ} (hK : IsAdmissibleKernel d K)
    {δt : ℝ} {P : Set (Euc[d])} {x : Euc[d]} :
    x ∈ bmoStep d K δt P ↔ (1 / 2 : ℝ) ≤ bmoDiffuse d K δt P x := by
  rw [mem_bmoStep, hK.integral_eq_one, mul_one]

/-- Esedoglu–Otto approximate interfacial energy:
`E_{δt}(P, K) = (√δt)⁻¹ ∫_{ℝ^d \ P} (K_{δt} ⋆ 1_P)(x) dx`. -/
noncomputable def approxEnergy (d : ℕ) (δt : ℝ) (P : Set (Euc[d])) (K : Euc[d] → ℝ) : ℝ :=
  (Real.sqrt δt)⁻¹ * ∫ x in Pᶜ, bmoDiffuse d K δt P x

/-- Definitional unfolding of `approxEnergy`. -/
theorem approxEnergy_def (d : ℕ) (δt : ℝ) (P : Set (Euc[d])) (K : Euc[d] → ℝ) :
    approxEnergy d δt P K = (Real.sqrt δt)⁻¹ * ∫ x in Pᶜ, bmoDiffuse d K δt P x := rfl

private lemma integrable_indicator_one {d : ℕ} {P : Set (Euc[d])} (hPm : MeasurableSet P)
    (hPfin : volume P < ∞) : Integrable (P.indicator (1 : Euc[d] → ℝ)) := by
  rw [integrable_indicator_iff hPm]
  exact integrableOn_const (hs := hPfin.ne)

private lemma memLp_two_indicator_one {d : ℕ} {P : Set (Euc[d])} (hPm : MeasurableSet P)
    (hPfin : volume P < ∞) : MemLp (P.indicator (1 : Euc[d] → ℝ)) 2 := by
  refine (memLp_two_iff_integrable_sq
    (aestronglyMeasurable_const.indicator hPm)).2 ?_
  refine (integrable_indicator_one hPm hPfin).congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ P
  · change P.indicator (1 : Euc[d] → ℝ) x = (P.indicator (1 : Euc[d] → ℝ) x) ^ 2
    simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Fourier transform of a real-valued kernel viewed as a complex function `x ↦ (K x : ℂ)`. -/
noncomputable def fourierKernel {d : ℕ} (K : Euc[d] → ℝ) (ξ : Euc[d]) : ℂ :=
  𝓕 (fun x : Euc[d] ↦ (K x : ℂ)) ξ

/-- Definitional unfolding of `fourierKernel`. -/
theorem fourierKernel_def {d : ℕ} (K : Euc[d] → ℝ) (ξ : Euc[d]) :
    fourierKernel K ξ = 𝓕 (fun x : Euc[d] ↦ (K x : ℂ)) ξ := rfl

/-- Complex Fourier transform of a scaled real function `K_{δt}` relates to `fourierKernel K`
by `𝓕 (K_{δt})(ξ) = 𝓕 K (√δt • ξ)`. -/
theorem fourierKernel_kernelRescale {d : ℕ} (K : Euc[d] → ℝ) {δt : ℝ} (hδt : 0 < δt)
    (ξ : Euc[d]) :
    fourierKernel (kernelRescale d K δt) ξ = fourierKernel K (Real.sqrt δt • ξ) := by
  let c : ℝ := (Real.sqrt δt)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hδt)
  have hjac : |c| ^ (Module.finrank ℝ (Euc[d])) = δt ^ (-(d : ℝ) / 2) := by
    rw [finrank_euclideanSpace_fin, abs_of_pos hc_pos, inv_pow, ← Real.rpow_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hδt.le, ← Real.rpow_neg hδt.le]
    congr 1
    ring
  simp only [fourierKernel, Real.fourier_eq]
  have hfn : (fun x : Euc[d] ↦ 𝐞 (-inner ℝ x ξ) • ((kernelRescale d K δt x : ℝ) : ℂ)) =
      fun x ↦ ((|c| ^ Module.finrank ℝ (Euc[d]) : ℝ) : ℂ) •
        (𝐞 (-inner ℝ (c • x) (Real.sqrt δt • ξ)) • ((K (c • x) : ℝ) : ℂ)) := by
    ext x
    have hinner : inner ℝ (c • x) (Real.sqrt δt • ξ) = inner ℝ x ξ := by
      rw [real_inner_smul_left, real_inner_smul_right, mul_left_comm]
      have hc1 : Real.sqrt δt * c = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδt).ne'
      rw [← mul_assoc, hc1, one_mul]
    rw [hinner, kernelRescale_def, ← hjac, Complex.ofReal_mul]
    simp [Circle.smul_def, smul_eq_mul, mul_comm, mul_assoc, c]
  rw [hfn, MeasureTheory.integral_smul]
  have hcomp := Measure.integral_comp_smul volume
    (fun y : Euc[d] ↦ 𝐞 (-inner ℝ y (Real.sqrt δt • ξ)) • ((K y : ℝ) : ℂ)) c
  rw [hcomp]
  have hinv : |((c ^ Module.finrank ℝ (Euc[d]))⁻¹ : ℝ)| =
      (c ^ Module.finrank ℝ (Euc[d]))⁻¹ :=
    abs_of_pos (inv_pos.mpr (pow_pos hc_pos _))
  rw [hinv, Complex.real_smul, Complex.ofReal_inv, abs_of_pos hc_pos, smul_eq_mul, ← mul_assoc]
  have hne : ((c ^ Module.finrank ℝ (Euc[d]) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hc_pos.ne')
  rw [mul_inv_cancel₀ hne, one_mul]

/-- When `K` is even, `fourierKernel K ξ` is real-valued for all `ξ`. -/
theorem fourierKernel_eq_re {d : ℕ} {K : Euc[d] → ℝ} (heven : ∀ x, K (-x) = K x)
    (ξ : Euc[d]) : fourierKernel K ξ = ((fourierKernel K ξ).re : ℂ) := by
  refine TauCeti.fourier_eq_re_of_map_neg_eq_conj (fun x ↦ (K x : ℂ)) (fun x ↦ ?_) ξ
  simp [heven x]

/-- Plancherel identity for convolution quadratic forms: for an even integrable kernel `K` and
real `f ∈ L¹ ∩ L²`, `∫ x, f x * (K ⋆ f) x = ∫ ξ, (fourierKernel K ξ).re * ‖𝓕 f ξ‖²`. -/
theorem integral_mul_convolution_eq_integral_fourier {d : ℕ} {K f : Euc[d] → ℝ}
    (hKi : Integrable K) (heven : ∀ x, K (-x) = K x)
    (hfi : Integrable f) (hf2 : MemLp f 2) :
    ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x =
      ∫ ξ : Euc[d], (fourierKernel K ξ).re * ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖ ^ 2 := by
  let fC : Euc[d] → ℂ := fun x ↦ (f x : ℂ)
  let KC : Euc[d] → ℂ := fun x ↦ (K x : ℂ)
  have hfC_int : Integrable fC := hfi.ofReal
  have hKC_int : Integrable KC := hKi.ofReal
  have hfC_2 : MemLp fC 2 := hf2.ofReal
  let g : Euc[d] → ℝ := K ⋆[ContinuousLinearMap.mul ℝ ℝ] f
  let gC : Euc[d] → ℂ := KC ⋆[ContinuousLinearMap.mul ℂ ℂ] fC
  have hg_2 : MemLp g 2 := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hKi.aestronglyMeasurable hfi.aestronglyMeasurable (p := 2) (by norm_num)
    have hK1 : eLpNorm K 1 volume < ⊤ := (memLp_one_iff_integrable.2 hKi).eLpNorm_lt_top
    have hf2' : eLpNorm f 2 volume < ⊤ := hf2.eLpNorm_lt_top
    calc eLpNorm g 2 volume ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K 1 volume *
          eLpNorm f 2 volume := hy
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top) hK1) hf2'
  have hgC_int : Integrable gC := hKC_int.integrable_convolution _ hfC_int
  have hconv_ae : ∀ᵐ x : Euc[d], Integrable (fun y ↦ K y * f (x - y)) :=
    hKi.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hfi
  have hgC_ae : gC =ᵐ[volume] fun x ↦ (g x : ℂ) := by
    filter_upwards [hconv_ae] with x hx
    simp only [gC, g, convolution_def, ContinuousLinearMap.mul_apply']
    have hc := Complex.ofRealCLM.integral_comp_comm hx
    calc ∫ t : Euc[d], KC t * fC (x - t)
        = ∫ t : Euc[d], Complex.ofRealCLM (K t * f (x - t)) := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          simp [KC, fC, Complex.ofRealCLM_apply]
      _ = ((∫ t : Euc[d], K t * f (x - t) : ℝ) : ℂ) := hc
  have hgC_2 : MemLp gC 2 := hg_2.ofReal.ae_eq hgC_ae.symm
  have hinner_eq : (∫ x : Euc[d], f x * g x) = (inner ℂ (hfC_2.toLp fC) (hgC_2.toLp gC)).re := by
    rw [MeasureTheory.L2.inner_def]
    have hint_ae : (fun x : Euc[d] ↦ inner ℂ (hfC_2.toLp fC x) (hgC_2.toLp gC x)) =ᵐ[volume]
        fun x ↦ ((f x * g x : ℝ) : ℂ) := by
      filter_upwards [hfC_2.coeFn_toLp, hgC_2.coeFn_toLp, hgC_ae] with x h1 h2 h3
      rw [h1, h2, h3]
      simp [fC, mul_comm]
    have hre_int : (∫ a : Euc[d], ((f a * g a : ℝ) : ℂ)) = ((∫ a : Euc[d], f a * g a : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hf2.integrable_mul hg_2)
    rw [integral_congr_ae hint_ae, hre_int]
    simp
  rw [hinner_eq, ← MeasureTheory.Lp.inner_fourier_eq, MeasureTheory.L2.inner_def]
  have hF_ae : (fun ξ : Euc[d] ↦ inner ℂ
        ((𝓕 (hfC_2.toLp fC) : Lp ℂ 2 (volume : Measure (Euc[d]))) ξ)
        ((𝓕 (hgC_2.toLp gC) : Lp ℂ 2 (volume : Measure (Euc[d]))) ξ)) =ᵐ[volume]
      fun ξ : Euc[d] ↦ (((fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hfC_int.coeFn_fourier_toLp hfC_2, hgC_int.coeFn_fourier_toLp hgC_2]
      with ξ h1 h2
    rw [h1, h2, show 𝓕 gC ξ = fourierKernel K ξ * 𝓕 fC ξ from
      Real.fourier_mul_convolution_eq hKC_int hfC_int ξ, fourierKernel_eq_re heven ξ]
    simp only [RCLike.inner_apply, starRingEnd_apply]
    have hnorm : 𝓕 fC ξ * (starRingEnd ℂ) (𝓕 fC ξ) = ((‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    change (((fourierKernel K ξ).re : ℂ) * 𝓕 fC ξ) * (starRingEnd ℂ) (𝓕 fC ξ) =
      (((fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ)
    rw [mul_assoc, hnorm]
    simp only [Complex.ofReal_mul]
  rw [integral_congr_ae hF_ae]
  have hint_pos : Integrable (fun ξ : Euc[d] ↦ (fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2) := by
    have hf_fourier_2 : MemLp (𝓕 fC) 2 := hfC_int.memLp_fourier_two hfC_2
    have hsq_int : Integrable (fun ξ : Euc[d] ↦ ‖𝓕 fC ξ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hf_fourier_2.aestronglyMeasurable).1 hf_fourier_2
    refine Integrable.mono' (hsq_int.const_mul (∫ x : Euc[d], ‖K x‖)) ?_ ?_
    · exact ((Complex.continuous_re.comp hKC_int.continuous_fourier).mul
        ((hfC_int.continuous_fourier.norm).pow 2)).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul]
      have hsq : |‖𝓕 fC ξ‖ ^ 2| = ‖𝓕 fC ξ‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [hsq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc |(fourierKernel K ξ).re| ≤ ‖fourierKernel K ξ‖ := Complex.abs_re_le_norm _
        _ ≤ ∫ x : Euc[d], ‖(K x : ℂ)‖ := VectorFourier.norm_fourierIntegral_le_integral_norm ..
        _ = ∫ x : Euc[d], ‖K x‖ := by simp
  have hc : (∫ ξ : Euc[d], (((fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ ξ : Euc[d], (fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_pos
  rw [hc, Complex.ofReal_re]

/-- For an even integrable function `K` whose Fourier transform satisfies
`0 ≤ (fourierKernel K ξ).re` everywhere, the quadratic form `∫ x, f x * (K ⋆ f) x ≥ 0`
for every real `f ∈ L¹ ∩ L²`. -/
theorem integral_mul_convolution_nonneg_of_fourier_nonneg {d : ℕ} {K f : Euc[d] → ℝ}
    (hKi : Integrable K) (heven : ∀ x, K (-x) = K x)
    (hK_re : ∀ ξ, 0 ≤ (fourierKernel K ξ).re)
    (hfi : Integrable f) (hf2 : MemLp f 2) :
    0 ≤ ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  rw [integral_mul_convolution_eq_integral_fourier hKi heven hfi hf2]
  exact integral_nonneg fun ξ ↦ mul_nonneg (hK_re ξ) (sq_nonneg _)

/-- Strict integral positive definiteness under everywhere-positive Fourier transform:
if `K` is even and integrable with `0 < (fourierKernel K ξ).re` for all `ξ`, and
`f ∈ L¹ ∩ L²` has `0 < ∫ x, f x ^ 2` (equivalently `f` is not `a.e.` zero), then
`0 < ∫ x, f x * (K ⋆ f) x`. -/
theorem integral_mul_convolution_pos_of_fourier_pos {d : ℕ} {K f : Euc[d] → ℝ}
    (hKi : Integrable K) (heven : ∀ x, K (-x) = K x)
    (hK_pos : ∀ ξ, 0 < (fourierKernel K ξ).re)
    (hfi : Integrable f) (hf2 : MemLp f 2) (hf_nz : 0 < ∫ x : Euc[d], f x ^ 2) :
    0 < ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  have hnonneg : 0 ≤ ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x :=
    integral_mul_convolution_nonneg_of_fourier_nonneg hKi heven (fun ξ ↦ (hK_pos ξ).le) hfi hf2
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  let fC : Euc[d] → ℂ := fun x ↦ (f x : ℂ)
  have hfC_int : Integrable fC := hfi.ofReal
  have hfC_2 : MemLp fC 2 := hf2.ofReal
  have hKC_int : Integrable (fun x : Euc[d] ↦ (K x : ℂ)) := hKi.ofReal
  have hf_fourier_2 : MemLp (𝓕 fC) 2 := hfC_int.memLp_fourier_two hfC_2
  have hsq_int : Integrable (fun ξ : Euc[d] ↦ ‖𝓕 fC ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf_fourier_2.aestronglyMeasurable).1 hf_fourier_2
  have hint_pos : Integrable (fun ξ : Euc[d] ↦ (fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2) := by
    refine Integrable.mono' (hsq_int.const_mul (∫ x : Euc[d], ‖K x‖)) ?_ ?_
    · exact ((Complex.continuous_re.comp hKC_int.continuous_fourier).mul
        ((hfC_int.continuous_fourier.norm).pow 2)).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_pos ξ).le, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc (fourierKernel K ξ).re ≤ |(fourierKernel K ξ).re| := le_abs_self _
        _ ≤ ‖fourierKernel K ξ‖ := Complex.abs_re_le_norm _
        _ ≤ ∫ x : Euc[d], ‖(K x : ℂ)‖ := VectorFourier.norm_fourierIntegral_le_integral_norm ..
        _ = ∫ x : Euc[d], ‖K x‖ := by simp
  have hzero_int : ∫ ξ : Euc[d], (fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2 = 0 := by
    rw [← integral_mul_convolution_eq_integral_fourier hKi heven hfi hf2]
    exact heq.symm
  have hae_zero : (fun ξ : Euc[d] ↦ (fourierKernel K ξ).re * ‖𝓕 fC ξ‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (hK_pos ξ).le (sq_nonneg _)) hint_pos).1
      hzero_int
  have hF_sq_ae : (fun ξ : Euc[d] ↦ ‖𝓕 fC ξ‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hae_zero] with ξ hξ
    rcases mul_eq_zero.mp hξ with hk | hf
    · exact False.elim ((hK_pos ξ).ne' hk)
    · exact hf
  have hF_norm_int : ∫ ξ : Euc[d], ‖𝓕 fC ξ‖ ^ 2 = 0 := by
    simp [integral_congr_ae hF_sq_ae]
  have hplanch : ∫ x : Euc[d], f x ^ 2 = ∫ ξ : Euc[d], ‖𝓕 fC ξ‖ ^ 2 := by
    have hL : (inner ℂ (hfC_2.toLp fC) (hfC_2.toLp fC)).re = ∫ x : Euc[d], f x ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun x : Euc[d] ↦ inner ℂ (hfC_2.toLp fC x) (hfC_2.toLp fC x)) =ᵐ[volume]
          fun x ↦ ((f x ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hfC_2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, starRingEnd_apply]
        simp [fC, sq, Complex.ofReal_mul]
      have hre : (∫ a : Euc[d], ((f a ^ 2 : ℝ) : ℂ)) = ((∫ a : Euc[d], f a ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          ((memLp_two_iff_integrable_sq hfi.aestronglyMeasurable).1 hf2)
      rw [integral_congr_ae hae, hre]
      simp
    have hR : (inner ℂ (𝓕 (hfC_2.toLp fC) : Lp ℂ 2 (volume : Measure (Euc[d])))
        (𝓕 (hfC_2.toLp fC) : Lp ℂ 2 (volume : Measure (Euc[d])))).re =
        ∫ ξ : Euc[d], ‖𝓕 fC ξ‖ ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun ξ : Euc[d] ↦
            inner ℂ ((𝓕 (hfC_2.toLp fC) : Lp ℂ 2 (volume : Measure (Euc[d]))) ξ)
              ((𝓕 (hfC_2.toLp fC) : Lp ℂ 2 (volume : Measure (Euc[d]))) ξ)) =ᵐ[volume]
          fun ξ ↦ ((‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hfC_int.coeFn_fourier_toLp hfC_2] with ξ hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hre : (∫ ξ : Euc[d], ((‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ ξ : Euc[d], ‖𝓕 fC ξ‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hsq_int
      rw [integral_congr_ae hae, hre]
      simp
    rw [← hL, ← hR, MeasureTheory.Lp.inner_fourier_eq]
  linarith

/-- Symmetry of the convolution pairing for an even integrable kernel `K`:
`∫ f * (K ⋆ g) = ∫ g * (K ⋆ f)` for real `f, g ∈ L¹ ∩ L²`. -/
theorem integral_mul_convolution_comm {d : ℕ} {K f g : Euc[d] → ℝ}
    (hKi : Integrable K) (heven : ∀ x, K (-x) = K x)
    (hfi : Integrable f) (hf2 : MemLp f 2) (hgi : Integrable g) (hg2 : MemLp g 2) :
    ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
      ∫ x : Euc[d], g x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
  have hI1 : Integrable (fun p : Euc[d] × Euc[d] ↦ f p.1 * (K p.2 * g (p.1 - p.2)))
      (volume.prod volume) := by
    have hmaj : Integrable (fun p : Euc[d] × Euc[d] ↦
        |K p.2| * ((1 / 2 : ℝ) * (f p.1 ^ 2 + g (p.1 - p.2) ^ 2))) (volume.prod volume) := by
      have hf_sq : Integrable (fun x : Euc[d] ↦ f x ^ 2) :=
        (memLp_two_iff_integrable_sq hfi.aestronglyMeasurable).1 hf2
      have hg_sq : Integrable (fun x : Euc[d] ↦ g x ^ 2) :=
        (memLp_two_iff_integrable_sq hgi.aestronglyMeasurable).1 hg2
      have h1 : Integrable (fun p : Euc[d] × Euc[d] ↦ |K p.2| * f p.1 ^ 2) (volume.prod volume) :=
        (hf_sq.mul_prod hKi.abs).congr (Filter.Eventually.of_forall fun p ↦ by simp [mul_comm])
      have h2 : Integrable (fun p : Euc[d] × Euc[d] ↦ |K p.2| * g (p.1 - p.2) ^ 2)
          (volume.prod volume) := by
        simpa [ContinuousLinearMap.mul_apply'] using
          (hKi.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg_sq)
      simpa [mul_add, mul_left_comm, mul_assoc] using (h1.add h2).const_mul (1 / 2 : ℝ)
    refine hmaj.mono ?_ ?_
    · exact hfi.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst |>.mul
        ((hKi.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
          (hgi.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_of_right_invariant volume volume)))
    · filter_upwards with ⟨x, y⟩
      simp only [Real.norm_eq_abs, abs_mul]
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by positivity
      have hsum : 0 ≤ f x ^ 2 + g (x - y) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [abs_of_nonneg hhalf, abs_of_nonneg hsum, abs_abs]
      have hineq : |f x| * |g (x - y)| ≤ (1 / 2 : ℝ) * (f x ^ 2 + g (x - y) ^ 2) := by
        nlinarith [sq_nonneg (|f x| - |g (x - y)|), sq_abs (f x), sq_abs (g (x - y))]
      calc |f x| * (|K y| * |g (x - y)|) = |K y| * (|f x| * |g (x - y)|) := by ring
        _ ≤ |K y| * ((1 / 2 : ℝ) * (f x ^ 2 + g (x - y) ^ 2)) :=
            mul_le_mul_of_nonneg_left hineq (abs_nonneg _)
  let Φ : Euc[d] × Euc[d] ≃ᵐ Euc[d] × Euc[d] :=
    { toFun := fun p ↦ (p.1 - p.2, -p.2)
      invFun := fun q ↦ (q.1 - q.2, -q.2)
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨u, v⟩ ↦ by ext <;> simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg }
  have hΦ : MeasurePreserving Φ (volume.prod volume) (volume.prod volume) := by
    have h1 : MeasurePreserving (fun p : Euc[d] × Euc[d] ↦ (p.1, -p.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have h2 : MeasurePreserving (fun p : Euc[d] × Euc[d] ↦ (p.1 + p.2, p.2))
        (volume.prod volume) (volume.prod volume) :=
      measurePreserving_add_prod (G := Euc[d]) volume volume
    convert h2.comp h1 using 1
    ext ⟨x, y⟩ <;> simp [Φ, sub_eq_add_neg]
  have hI2 : Integrable (fun q : Euc[d] × Euc[d] ↦ g q.1 * (K q.2 * f (q.1 - q.2)))
      (volume.prod volume) := by
    have heq : (fun q : Euc[d] × Euc[d] ↦ g q.1 * (K q.2 * f (q.1 - q.2))) =
        (fun p : Euc[d] × Euc[d] ↦ f p.1 * (K p.2 * g (p.1 - p.2))) ∘ Φ.symm := by
      ext ⟨u, v⟩
      simp [Φ, heven v]
      ring
    rw [heq]
    exact hΦ.symm.integrable_comp_emb Φ.symm.measurableEmbedding |>.2 hI1
  have hL : ∫ x : Euc[d], f x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
      ∫ p : Euc[d] × Euc[d], f p.1 * (K p.2 * g (p.1 - p.2)) ∂(volume.prod volume) := by
    rw [integral_prod _ hI1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [convolution_def, integral_const_mul]
  have hR : ∫ x : Euc[d], g x * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x =
      ∫ q : Euc[d] × Euc[d], g q.1 * (K q.2 * f (q.1 - q.2)) ∂(volume.prod volume) := by
    rw [integral_prod _ hI2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [convolution_def, integral_const_mul]
  rw [hL, hR, ← hΦ.integral_comp' (fun q : Euc[d] × Euc[d] ↦ g q.1 * (K q.2 * f (q.1 - q.2)))]
  congr 1 with ⟨x, y⟩
  simp [Φ, heven y]
  ring

/-- **Energy identity for `approxEnergy`**:
for an integrable kernel `K` with `∫ K = 1`, `δt > 0`, and any measurable finite-volume set `P`,
`approxEnergy d δt P K = (√δt)⁻¹ * (∫ 1_P - ∫ 1_P * (K_{δt} ⋆ 1_P))`. -/
theorem approxEnergy_eq_sub {d : ℕ} {K : Euc[d] → ℝ} (hKi : Integrable K)
    (hK1 : ∫ x : Euc[d], K x = 1) {δt : ℝ} (hδt : 0 < δt)
    {P : Set (Euc[d])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    approxEnergy d δt P K =
      (Real.sqrt δt)⁻¹ *
        ((∫ x : Euc[d], P.indicator (1 : Euc[d] → ℝ) x) -
          ∫ x : Euc[d], P.indicator (1 : Euc[d] → ℝ) x * bmoDiffuse d K δt P x) := by
  have hKδ : Integrable (kernelRescale d K δt) := integrable_kernelRescale hKi hδt
  have hP1 : Integrable (P.indicator (1 : Euc[d] → ℝ)) := integrable_indicator_one hPm hPfin
  have hconv_int : Integrable (bmoDiffuse d K δt P) :=
    hKδ.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hP1
  have hsplit : (∫ x in Pᶜ, bmoDiffuse d K δt P x) + (∫ x in P, bmoDiffuse d K δt P x) =
      ∫ x : Euc[d], bmoDiffuse d K δt P x := by
    rw [add_comm]
    exact integral_add_compl hPm hconv_int
  have htot : ∫ x : Euc[d], bmoDiffuse d K δt P x =
      (∫ x : Euc[d], P.indicator (1 : Euc[d] → ℝ) x) := by
    rw [bmoDiffuse, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hKδ hP1]
    simp [integral_kernelRescale K hδt, hK1]
  have hP_int : ∫ x in P, bmoDiffuse d K δt P x =
      ∫ x : Euc[d], P.indicator (1 : Euc[d] → ℝ) x * bmoDiffuse d K δt P x := by
    rw [← integral_indicator hPm]
    congr 1 with x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [approxEnergy_def]
  congr 1
  linarith [hsplit, htot, hP_int]

private lemma continuous_convolution_indicator {d : ℕ} {K : Euc[d] → ℝ} (hK : Integrable K)
    {P : Set (Euc[d])} (hPm : MeasurableSet P) :
    Continuous (K ⋆[ContinuousLinearMap.mul ℝ ℝ] P.indicator (1 : Euc[d] → ℝ)) := by
  have heq : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] P.indicator (1 : Euc[d] → ℝ)) =
      fun x ↦ ∫ z : Euc[d], K (x - z) * P.indicator (1 : Euc[d] → ℝ) z := by
    ext x
    rw [convolution_eq_swap]
    simp [ContinuousLinearMap.mul_apply']
  rw [heq, continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsub (x : Euc[d]) :
      ‖(∫ z : Euc[d], K (x - z) * P.indicator (1 : Euc[d] → ℝ) z) -
          (∫ z : Euc[d], K (x₀ - z) * P.indicator (1 : Euc[d] → ℝ) z)‖ ≤
        ∫ z : Euc[d], ‖K (x - z) - K (x₀ - z)‖ := by
    have hbound : ∀ᵐ z : Euc[d], ‖P.indicator (1 : Euc[d] → ℝ) z‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun z ↦ by by_cases hz : z ∈ P <;> simp [hz]
    have hix : Integrable (fun z : Euc[d] ↦ K (x - z) * P.indicator (1 : Euc[d] → ℝ) z) := by
      have h1 : Integrable (fun z : Euc[d] ↦ P.indicator (1 : Euc[d] → ℝ) z * K (x - z)) :=
        (hK.comp_sub_left x).bdd_mul (aestronglyMeasurable_const.indicator hPm) hbound
      simpa [mul_comm] using h1
    have hix₀ : Integrable (fun z : Euc[d] ↦ K (x₀ - z) * P.indicator (1 : Euc[d] → ℝ) z) := by
      have h1 : Integrable (fun z : Euc[d] ↦ P.indicator (1 : Euc[d] → ℝ) z * K (x₀ - z)) :=
        (hK.comp_sub_left x₀).bdd_mul (aestronglyMeasurable_const.indicator hPm) hbound
      simpa [mul_comm] using h1
    rw [← integral_sub hix hix₀]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hix.sub hix₀).norm
      ((hK.comp_sub_left x).sub (hK.comp_sub_left x₀)).norm fun z ↦ ?_)
    rw [Real.norm_eq_abs, ← sub_mul, Real.norm_eq_abs, abs_mul]
    have hind : |P.indicator (1 : Euc[d] → ℝ) z| ≤ 1 := by
      by_cases hz : z ∈ P <;> simp [hz]
    exact mul_le_of_le_one_right (abs_nonneg _) hind
  have hneg_eq (x : Euc[d]) :
      ∫ z : Euc[d], ‖K (x - z) - K (x₀ - z)‖ = ∫ z : Euc[d], ‖K (z - (-x)) - K (z - (-x₀))‖ := by
    rw [← integral_neg_eq_self (fun z ↦ ‖K (x - z) - K (x₀ - z)‖)]
    congr 1 with z
    simp [sub_eq_add_neg, add_comm]
  simp_rw [hneg_eq] at hsub
  have hlim := hK.tendsto_integral_norm_translate_sub (continuous_neg.tendsto x₀)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hsub hlim

/-- The BMO update `bmoStep d K δt P` is always measurable when `K ∈ L¹`, `δt > 0`, and `P` is
measurable. -/
theorem measurableSet_bmoStep {d : ℕ} {K : Euc[d] → ℝ} (hK : Integrable K) {δt : ℝ}
    (hδt : 0 < δt) {P : Set (Euc[d])} (hPm : MeasurableSet P) :
    MeasurableSet (bmoStep d K δt P) :=
  (isClosed_le continuous_const
    (continuous_convolution_indicator (integrable_kernelRescale hK hδt) hPm)).measurableSet

/-- The BMO update `bmoStep d K δt P` automatically has finite Lebesgue volume when
`IsAdmissibleKernel d K`, `δt > 0`, and `P` is measurable with finite volume. -/
theorem volume_bmoStep_lt_top {d : ℕ} {K : Euc[d] → ℝ} (hK : IsAdmissibleKernel d K)
    {δt : ℝ} (hδt : 0 < δt) {P : Set (Euc[d])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    volume (bmoStep d K δt P) < ∞ := by
  have hdiff_int : Integrable (bmoDiffuse d K δt P) :=
    (integrable_kernelRescale hK.integrable hδt).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_indicator_one hPm hPfin)
  have heq : bmoStep d K δt P = {x : Euc[d] | (1 / 2 : ℝ) ≤ bmoDiffuse d K δt P x} := by
    ext x
    exact mem_bmoStep_of_admissible hK
  rw [heq]
  exact hdiff_int.measure_ge_lt_top (by norm_num : (0 : ℝ) < 1 / 2)

/-- Nonnegativity of `approxEnergy` when the kernel `K` is nonnegative and `δt > 0`. -/
theorem approxEnergy_nonneg {d : ℕ} {K : Euc[d] → ℝ} (hK_nonneg : ∀ x, 0 ≤ K x) {δt : ℝ}
    (hδt : 0 < δt) (P : Set (Euc[d])) : 0 ≤ approxEnergy d δt P K := by
  rw [approxEnergy_def]
  have hpt : ∀ x : Euc[d], 0 ≤ bmoDiffuse d K δt P x := fun x ↦ by
    rw [bmoDiffuse_def]
    refine integral_nonneg fun y ↦ ?_
    refine mul_nonneg (kernelRescale_nonneg hK_nonneg hδt y) ?_
    by_cases h : x - y ∈ P <;> simp [h]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg δt)) (integral_nonneg hpt)

/-- **Unconditional Gradient Stability of Two-Phase BMO** (`Proposition 3.1`):
Let `K` satisfy `IsAdmissibleKernel d K`. If `0 ≤ (fourierKernel K ξ).re`
(i.e. `K̂ ≥ 0` since `K` is even so `K̂` is real-valued), then for any time step `δt > 0` and any
measurable finite-volume set `P`, the BMO update `P' = bmoStep d K δt P` decreases the approximate
energy: `E_{δt}(P', K) ≤ E_{δt}(P, K)`. -/
theorem bmoStep_approxEnergy_le {d : ℕ} {K : Euc[d] → ℝ} (hK : IsAdmissibleKernel d K)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) {δt : ℝ} (hδt : 0 < δt)
    {P : Set (Euc[d])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    approxEnergy d δt (bmoStep d K δt P) K ≤ approxEnergy d δt P K := by
  let P' : Set (Euc[d]) := bmoStep d K δt P
  let u : Euc[d] → ℝ := P.indicator (1 : Euc[d] → ℝ)
  let u' : Euc[d] → ℝ := P'.indicator (1 : Euc[d] → ℝ)
  have hKδ : Integrable (kernelRescale d K δt) := integrable_kernelRescale hK.integrable hδt
  have hKδ_even : ∀ x, kernelRescale d K δt (-x) = kernelRescale d K δt x :=
    kernelRescale_neg hK.even δt
  have hKδ_hat : ∀ ξ, 0 ≤ (fourierKernel (kernelRescale d K δt) ξ).re := fun ξ ↦ by
    rw [fourierKernel_kernelRescale K hδt ξ]
    exact hK_hat (Real.sqrt δt • ξ)
  have hu_int : Integrable u := integrable_indicator_one hPm hPfin
  have hu_2 : MemLp u 2 := memLp_two_indicator_one hPm hPfin
  have hP'm : MeasurableSet P' := measurableSet_bmoStep hK.integrable hδt hPm
  have hP'fin : volume P' < ∞ := volume_bmoStep_lt_top hK hδt hPm hPfin
  have hu'_int : Integrable u' := integrable_indicator_one hP'm hP'fin
  have hu'_2 : MemLp u' 2 := memLp_two_indicator_one hP'm hP'fin
  let Ku : Euc[d] → ℝ := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] u
  let Ku' : Euc[d] → ℝ := kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] u'
  have hKu_2 : MemLp Ku 2 := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hKδ.aestronglyMeasurable hu_int.aestronglyMeasurable (p := 2) (by norm_num)
    calc eLpNorm Ku 2 volume ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
          eLpNorm (kernelRescale d K δt) 1 volume * eLpNorm u 2 volume := hy
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
            (memLp_one_iff_integrable.2 hKδ).eLpNorm_lt_top) hu_2.eLpNorm_lt_top
  have hKu'_2 : MemLp Ku' 2 := by
    refine memLp_iff.2 ?_
    have hy := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
      hKδ.aestronglyMeasurable hu'_int.aestronglyMeasurable (p := 2) (by norm_num)
    calc eLpNorm Ku' 2 volume ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
          eLpNorm (kernelRescale d K δt) 1 volume * eLpNorm u' 2 volume := hy
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top)
            (memLp_one_iff_integrable.2 hKδ).eLpNorm_lt_top) hu'_2.eLpNorm_lt_top
  have hquad : 0 ≤ ∫ x : Euc[d], (u' x - u x) *
      ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] (u' - u)) x) :=
    integral_mul_convolution_nonneg_of_fourier_nonneg hKδ hKδ_even hKδ_hat
      (hu'_int.sub hu_int) (hu'_2.sub hu_2)
  have hconv_sub : (kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] (u' - u)) =ᵐ[volume]
      fun x ↦ Ku' x - Ku x := by
    have hae1 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hu'_int
    have hae2 := hKδ.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hu_int
    filter_upwards [hae1, hae2] with x h1 h2
    change ∫ t, kernelRescale d K δt t * (u' (x - t) - u (x - t)) =
      (∫ t, kernelRescale d K δt t * u' (x - t)) - (∫ t, kernelRescale d K δt t * u (x - t))
    simp_rw [mul_sub]
    exact integral_sub h1.integrable h2.integrable
  have hquad_exp : 0 ≤ (∫ x, u' x * Ku' x) - 2 * (∫ x, u' x * Ku x) + (∫ x, u x * Ku x) := by
    have hcomm : ∫ x, u x * Ku' x = ∫ x, u' x * Ku x :=
      integral_mul_convolution_comm hKδ hKδ_even hu_int hu_2 hu'_int hu'_2
    have hsplit_fn : (fun x ↦ (u' x - u x) *
          ((kernelRescale d K δt ⋆[ContinuousLinearMap.mul ℝ ℝ] (u' - u)) x)) =ᵐ[volume]
        fun x ↦ (u' x * Ku' x - u' x * Ku x) - (u x * Ku' x - u x * Ku x) := by
      filter_upwards [hconv_sub] with x hx
      rw [hx]
      ring
    have i1 := hu'_2.integrable_mul hKu'_2
    have i2 := hu'_2.integrable_mul hKu_2
    have i3 := hu_2.integrable_mul hKu'_2
    have i4 := hu_2.integrable_mul hKu_2
    have hquad' : 0 ≤ ∫ x, (u' x * Ku' x - u' x * Ku x) - (u x * Ku' x - u x * Ku x) :=
      (integral_congr_ae hsplit_fn).symm ▸ hquad
    have hsub_int := integral_sub (i1.sub i2) (i3.sub i4)
    have hsub1 : ∫ x, (u' * Ku' - u' * Ku) x = (∫ x, u' x * Ku' x) - ∫ x, u' x * Ku x :=
      integral_sub i1 i2
    have hsub2 : ∫ x, (u * Ku' - u * Ku) x = (∫ x, u x * Ku' x) - ∫ x, u x * Ku x :=
      integral_sub i3 i4
    change 0 ≤ ∫ x, ((u' * Ku' - u' * Ku) x - (u * Ku' - u * Ku) x) at hquad'
    rw [hsub_int, hsub1, hsub2] at hquad'
    linarith [hquad', hcomm]
  have hthresh : ∀ x : Euc[d], (u' x - u x) * (1 / 2 - Ku x) ≤ 0 := fun x ↦ by
    by_cases hx' : x ∈ P'
    · have hge : 1 / 2 ≤ Ku x := (mem_bmoStep_of_admissible hK).mp hx'
      by_cases hx : x ∈ P
      · simp [u', u, hx', hx]
      · simp only [u', u, indicator_of_mem hx', indicator_of_notMem hx, Pi.one_apply, sub_zero,
          one_mul]
        linarith
    · have hlt : Ku x < 1 / 2 := lt_of_not_ge ((mem_bmoStep_of_admissible hK).not.mp hx')
      by_cases hx : x ∈ P
      · simp only [u', u, indicator_of_notMem hx', indicator_of_mem hx, Pi.one_apply, zero_sub]
        nlinarith
      · simp [u', u, hx', hx]
  have hthresh_int : ∫ x : Euc[d], (u' x - u x) * (1 / 2 - Ku x) ≤ 0 :=
    integral_nonpos hthresh
  have hthresh_exp :
      (1 / 2 : ℝ) * (∫ x, u' x) - (∫ x, u' x * Ku x) -
        ((1 / 2 : ℝ) * (∫ x, u x) - (∫ x, u x * Ku x)) ≤ 0 := by
    have hint1 : Integrable (fun x ↦ (u' x - u x) * (1 / 2 : ℝ)) :=
      (hu'_int.sub hu_int).mul_const _
    have i2 := hu'_2.integrable_mul hKu_2
    have i4 := hu_2.integrable_mul hKu_2
    have hsplit : (fun x ↦ (u' x - u x) * (1 / 2 - Ku x)) =
        fun x ↦ (u' x - u x) * (1 / 2 : ℝ) - (u' * Ku - u * Ku) x := by
      ext x
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have h2 : ∫ x, (u' * Ku - u * Ku) x = (∫ x, u' x * Ku x) - ∫ x, u x * Ku x :=
      integral_sub i2 i4
    rw [hsplit, integral_sub hint1 (i2.sub i4), integral_mul_const,
      integral_sub hu'_int hu_int, h2] at hthresh_int
    linarith [hthresh_int]
  have hcore : (∫ x, u' x) - (∫ x, u' x * Ku' x) ≤ (∫ x, u x) - (∫ x, u x * Ku x) := by
    linarith [hquad_exp, hthresh_exp]
  rw [approxEnergy_eq_sub hK.integrable hK.integral_eq_one hδt hP'm hP'fin,
    approxEnergy_eq_sub hK.integrable hK.integral_eq_one hδt hPm hPfin]
  exact mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr (Real.sqrt_nonneg δt))

/-- Iterated energy monotonicity of Algorithm 1: for any `k : ℕ`, the `k`-th iterate
`P_k = (bmoStep d K δt)^[k] P` is measurable, has finite volume, and has nonincreasing
approximate energy. -/
theorem bmoStep_approxEnergy_le_iterate {d : ℕ} {K : Euc[d] → ℝ} (hK : IsAdmissibleKernel d K)
    (hK_hat : ∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) {δt : ℝ} (hδt : 0 < δt)
    {P : Set (Euc[d])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    ∀ k : ℕ, MeasurableSet ((bmoStep d K δt)^[k] P) ∧
      volume ((bmoStep d K δt)^[k] P) < ∞ ∧
      approxEnergy d δt ((bmoStep d K δt)^[k + 1] P) K ≤
        approxEnergy d δt ((bmoStep d K δt)^[k] P) K := by
  intro k
  induction k with
  | zero =>
    exact ⟨hPm, hPfin, bmoStep_approxEnergy_le hK hK_hat hδt hPm hPfin⟩
  | succ k ih =>
    rcases ih with ⟨hkm, hkfin, _⟩
    have h1m := measurableSet_bmoStep hK.integrable hδt hkm
    have h1fin := volume_bmoStep_lt_top hK hδt hkm hkfin
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.iterate_succ_apply'] using h1m
    · simpa [Function.iterate_succ_apply'] using h1fin
    · simpa [Function.iterate_succ_apply'] using
        bmoStep_approxEnergy_le hK hK_hat hδt h1m h1fin

/-! ### 3. Kernel Surface Tension, Mobility, and Elsey–Esedoglu Zonoid Barrier -/

/-- Kernel-induced anisotropic surface tension:
`γ_K(n) = (1 / 2) ∫ |⟪n, y⟫| K(y) dy`. -/
noncomputable def kernelSurfaceTension {d : ℕ} (K : Euc[d] → ℝ) (n : Euc[d]) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : Euc[d], |inner ℝ n y| * K y

/-- Definitional unfolding of `kernelSurfaceTension`. -/
theorem kernelSurfaceTension_def {d : ℕ} (K : Euc[d] → ℝ) (n : Euc[d]) :
    kernelSurfaceTension K n = (1 / 2 : ℝ) * ∫ y : Euc[d], |inner ℝ n y| * K y := rfl

/-- Exact half-space cross-sectional energy identity for `kernelSurfaceTension`:
across the hyperplane `n^⊥`, the nonlocal interaction energy per unit `(d - 1)`-area equals
`(√δt)⁻¹ ∫₀^∞ ∫_{t < ⟪n, z⟫} K_{δt}(z) dz dt = kernelSurfaceTension K n` for every `δt > 0`. -/
theorem halfSpaceSliceEnergy_eq_kernelSurfaceTension {d : ℕ} {K : Euc[d] → ℝ}
    (heven : ∀ y, K (-y) = K y) (hK_meas : AEStronglyMeasurable K volume)
    (hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * K y)) {δt : ℝ} (hδt : 0 < δt)
    (n : Euc[d]) :
    (Real.sqrt δt)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), ∫ z in {z : Euc[d] | t < inner ℝ n z}, kernelRescale d K δt z =
      kernelSurfaceTension K n := by
  have hsqrt_pos : 0 < Real.sqrt δt := Real.sqrt_pos.mpr hδt
  have hscale_inner (t : ℝ) :
      ∫ z in {z : Euc[d] | t < inner ℝ n z}, kernelRescale d K δt z =
        ∫ w in {w : Euc[d] | t / Real.sqrt δt < inner ℝ n w}, K w := by
    let c : ℝ := (Real.sqrt δt)⁻¹
    have hcomp := Measure.integral_comp_smul volume
      (fun w : Euc[d] ↦ ({w : Euc[d] | t / Real.sqrt δt < inner ℝ n w}.indicator K) w) c
    have hjac : |c ^ Module.finrank ℝ (Euc[d])|⁻¹ = (Real.sqrt δt) ^ d := by
      rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos (inv_pos.mpr hsqrt_pos) _),
        inv_pow, inv_inv]
    have hsmul_r : c ^ d = δt ^ (-(d : ℝ) / 2) := by
      dsimp [c]
      rw [inv_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hδt.le,
        ← Real.rpow_neg hδt.le]
      congr 1; ring
    have heq_ind : (fun z : Euc[d] ↦ ({z : Euc[d] | t < inner ℝ n z}.indicator
        (kernelRescale d K δt)) z) =
        fun z ↦ δt ^ (-(d : ℝ) / 2) *
          ({w : Euc[d] | t / Real.sqrt δt < inner ℝ n w}.indicator K) (c • z) := by
      ext z
      have hmem : t < inner ℝ n z ↔ t / Real.sqrt δt < inner ℝ n (c • z) := by
        rw [real_inner_smul_right]
        dsimp [c]
        rw [mul_comm (Real.sqrt δt)⁻¹, ← div_eq_mul_inv, div_lt_div_iff_of_pos_right hsqrt_pos]
      by_cases hz : t < inner ℝ n z
      · have hz' := hmem.mp hz
        simp [hz, hz', kernelRescale_def, c]
      · have hz' : ¬ t / Real.sqrt δt < inner ℝ n (c • z) := fun h ↦ hz (hmem.mpr h)
        simp [hz, hz']
    have hms : MeasurableSet {w : Euc[d] | t / Real.sqrt δt < inner ℝ n w} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    have hmz : MeasurableSet {z : Euc[d] | t < inner ℝ n z} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    rw [← integral_indicator hmz, heq_ind, integral_const_mul, hcomp, smul_eq_mul,
      abs_inv, abs_of_pos (pow_pos (inv_pos.mpr hsqrt_pos) _), finrank_euclideanSpace_fin,
      hsmul_r, integral_indicator hms, ← mul_assoc]
    have hpow : δt ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hδt _).ne'
    rw [mul_inv_cancel₀ hpow, one_mul]
  have houter : (Real.sqrt δt)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), ∫ z in {z : Euc[d] | t < inner ℝ n z}, kernelRescale d K δt z =
      ∫ s in Set.Ioi (0 : ℝ), ∫ w in {w : Euc[d] | s < inner ℝ n w}, K w := by
    simp_rw [hscale_inner, div_eq_mul_inv]
    have hsc := MeasureTheory.integral_comp_mul_right_Ioi
      (fun s : ℝ ↦ ∫ w in {w : Euc[d] | s < inner ℝ n w}, K w) 0 (inv_pos.mpr hsqrt_pos)
    rw [zero_mul, inv_inv, smul_eq_mul] at hsc
    rw [hsc, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  rw [houter]
  let G : ℝ × Euc[d] → ℝ := fun p ↦ if p.1 < inner ℝ n p.2 then K p.2 else 0
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have hset : NullMeasurableSet {p : ℝ × Euc[d] | p.1 < inner ℝ n p.2}
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      (measurableSet_lt measurable_fst
        (continuous_const.inner continuous_snd).measurable).nullMeasurableSet
    exact (hK_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator₀
      hset |>.congr (Filter.Eventually.of_forall fun p ↦ by simp [G, indicator_apply])
  have hG_int : Integrable G ((volume.restrict (Set.Ioi 0)).prod volume) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
    · by_cases hw : 0 < inner ℝ n w
      · have hslice : (fun s : ℝ ↦ G (s, w)) = (Set.Iio (inner ℝ n w)).indicator (fun _ ↦ K w) := by
          ext s; by_cases hs : s < inner ℝ n w <;> simp [G, hs]
        rw [hslice, integrable_indicator_iff measurableSet_Iio]
        refine integrableOn_const (hs := ?_)
        rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi]
        exact (Real.volume_Ioo.symm ▸ ENNReal.ofReal_lt_top).ne
      · push Not at hw
        have hzero : (fun s : ℝ ↦ G (s, w)) =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs' : ¬ s < inner ℝ n w := fun h ↦ by linarith [Set.mem_Ioi.mp hs]
          simp [G, hs']
        exact (integrable_zero _ _ _).congr hzero.symm
    · have hslice_norm (w : Euc[d]) :
          ∫ s in Set.Ioi (0 : ℝ), ‖G (s, w)‖ = max 0 (inner ℝ n w) * ‖K w‖ := by
        by_cases hw : 0 < inner ℝ n w
        · have hcongr : Set.EqOn (fun s : ℝ ↦ ‖G (s, w)‖) (fun _ ↦ ‖K w‖)
              (Set.Ioo 0 (inner ℝ n w)) := fun s hs ↦ by simp [G, hs.2]
          have hdisj : Disjoint (Set.Ioo 0 (inner ℝ n w)) (Set.Ici (inner ℝ n w)) :=
            Set.disjoint_left.2 fun _ h1 h2 ↦ h2.not_gt h1.2
          rw [← Set.Ioo_union_Ici_eq_Ioi hw, setIntegral_union hdisj
            measurableSet_Ici, setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
            Real.volume_real_Ioo_of_le hw.le, sub_zero, max_eq_right hw.le, smul_eq_mul]
          · have h0 : ∫ s in Set.Ici (inner ℝ n w), ‖G (s, w)‖ = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
                simp [G, not_lt.mpr (Set.mem_Ici.mp hs)]
            rw [h0, add_zero]
          · refine IntegrableOn.congr_fun (integrableOn_const (C := ‖K w‖) (hs := by simp))
              hcongr.symm measurableSet_Ioo
          · refine IntegrableOn.congr_fun integrableOn_zero (fun s hs ↦ ?_) measurableSet_Ici
            simp [G, not_lt.mpr (Set.mem_Ici.mp hs)]
        · push Not at hw
          have h0 : ∫ s in Set.Ioi (0 : ℝ), ‖G (s, w)‖ = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              have hs' : ¬ s < inner ℝ n w := fun h ↦ by linarith [Set.mem_Ioi.mp hs]
              simp [G, hs']
          rw [h0, max_eq_left hw, zero_mul]
      simp_rw [hslice_norm]
      have hdom : Integrable (fun w : Euc[d] ↦ ‖n‖ * ‖‖w‖ * K w‖) :=
        hK_mom.norm.const_mul ‖n‖
      have hm_max : AEStronglyMeasurable (fun w : Euc[d] ↦ max 0 (inner ℝ n w)) volume :=
        (measurable_const.max
          (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      refine hdom.mono' (hm_max.mul hK_meas.norm) (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg _)), norm_mul,
        Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs]
      have hmax : max 0 (inner ℝ n w) ≤ ‖n‖ * ‖w‖ :=
        max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          ((abs_real_inner_le_norm n w).trans' (le_abs_self _))
      calc max 0 (inner ℝ n w) * |K w| ≤ (‖n‖ * ‖w‖) * |K w| :=
            mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
        _ = ‖n‖ * (‖w‖ * |K w|) := by ring
  have hswap := integral_integral_swap (f := fun s w ↦ G (s, w)) hG_int
  have hleft : (∫ s in Set.Ioi (0 : ℝ), ∫ w in {w : Euc[d] | s < inner ℝ n w}, K w) =
      ∫ s in Set.Ioi (0 : ℝ), ∫ w : Euc[d], G (s, w) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hms : MeasurableSet {w : Euc[d] | s < inner ℝ n w} :=
      measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
    rw [← integral_indicator hms]
    rfl
  have hright (w : Euc[d]) :
      (∫ s in Set.Ioi (0 : ℝ), G (s, w)) = max 0 (inner ℝ n w) * K w := by
    by_cases hw : 0 < inner ℝ n w
    · have hcongr : Set.EqOn (fun s : ℝ ↦ G (s, w)) (fun _ ↦ K w)
          (Set.Ioo 0 (inner ℝ n w)) := fun s hs ↦ by simp [G, hs.2]
      have hdisj : Disjoint (Set.Ioo 0 (inner ℝ n w)) (Set.Ici (inner ℝ n w)) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h2.not_gt h1.2
      rw [← Set.Ioo_union_Ici_eq_Ioi hw, setIntegral_union hdisj
        measurableSet_Ici, setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
        Real.volume_real_Ioo_of_le hw.le, sub_zero, max_eq_right hw.le, smul_eq_mul]
      · have h0 : ∫ s in Set.Ici (inner ℝ n w), G (s, w) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            simp [G, not_lt.mpr (Set.mem_Ici.mp hs)]
        rw [h0, add_zero]
      · refine IntegrableOn.congr_fun (integrableOn_const (C := K w) (hs := by simp))
          hcongr.symm measurableSet_Ioo
      · refine IntegrableOn.congr_fun integrableOn_zero (fun s hs ↦ ?_) measurableSet_Ici
        simp [G, not_lt.mpr (Set.mem_Ici.mp hs)]
    · push Not at hw
      have h0 : ∫ s in Set.Ioi (0 : ℝ), G (s, w) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hs' : ¬ s < inner ℝ n w := fun h ↦ by linarith [Set.mem_Ioi.mp hs]
          simp [G, hs']
      rw [h0, max_eq_left hw, zero_mul]
  rw [hleft, hswap]
  simp_rw [hright]
  have hneg : ∫ w : Euc[d], max 0 (inner ℝ n w) * K w =
      ∫ w : Euc[d], max 0 (-inner ℝ n w) * K w := by
    rw [← integral_neg_eq_self (fun w : Euc[d] ↦ max 0 (inner ℝ n w) * K w)]
    congr 1 with w
    rw [inner_neg_right, heven w]
  have hint_pos : Integrable (fun w : Euc[d] ↦ max 0 (inner ℝ n w) * K w) := by
    have hdom : Integrable (fun w : Euc[d] ↦ ‖n‖ * ‖‖w‖ * K w‖) := hK_mom.norm.const_mul ‖n‖
    have hm_max : AEStronglyMeasurable (fun w : Euc[d] ↦ max 0 (inner ℝ n w)) volume :=
      (measurable_const.max (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
    refine hdom.mono' (hm_max.mul hK_meas) (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (le_max_left _ _), norm_mul,
      Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs]
    have hmax : max 0 (inner ℝ n w) ≤ ‖n‖ * ‖w‖ :=
      max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((abs_real_inner_le_norm n w).trans' (le_abs_self _))
    calc max 0 (inner ℝ n w) * |K w| ≤ (‖n‖ * ‖w‖) * |K w| :=
          mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
      _ = ‖n‖ * (‖w‖ * |K w|) := by ring
  have hint_neg : Integrable (fun w : Euc[d] ↦ max 0 (-inner ℝ n w) * K w) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure (Euc[d]))).integrable_comp_emb
      (Homeomorph.neg (Euc[d])).measurableEmbedding |>.2 hint_pos
    refine hcomp.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [inner_neg_right, heven w]
  have hsum : (∫ w : Euc[d], max 0 (inner ℝ n w) * K w) +
      (∫ w : Euc[d], max 0 (-inner ℝ n w) * K w) =
      ∫ w : Euc[d], |inner ℝ n w| * K w := by
    rw [← integral_add hint_pos hint_neg]
    congr 1 with w
    rw [← add_mul]
    rcases le_total 0 (inner ℝ n w) with hw | hw
    · rw [max_eq_right hw, max_eq_left (neg_nonpos.mpr hw), add_zero, abs_of_nonneg hw]
    · rw [max_eq_left hw, max_eq_right (neg_nonneg.mpr hw), zero_add, abs_of_nonpos hw]
  rw [kernelSurfaceTension_def]
  linarith [hneg, hsum]

/-- Kernel-induced mobility using the normalized `(d - 1)`-dimensional Euclidean Hausdorff measure:
`μ_K(n) = (∫_{n^⊥} K(x) dμHE[d - 1](x))⁻¹`. -/
noncomputable def kernelMobility {d : ℕ} (K : Euc[d] → ℝ) (n : Euc[d]) : ℝ :=
  (∫ x in (Submodule.span ℝ ({n} : Set (Euc[d])))ᗮ, K x
    ∂(Measure.euclideanHausdorffMeasure (d - 1)))⁻¹

/-- Definitional unfolding of `kernelMobility`. -/
theorem kernelMobility_def {d : ℕ} (K : Euc[d] → ℝ) (n : Euc[d]) :
    kernelMobility K n =
      (∫ x in (Submodule.span ℝ ({n} : Set (Euc[d])))ᗮ, K x
        ∂(Measure.euclideanHausdorffMeasure (d - 1)))⁻¹ := rfl

/-- Identification of `kernelMobility` with the Lebesgue hyperplane integral over `(ℝ ∙ n)ᗮ` for
any unit vector `n` in `ℝ^d` (`1 ≤ d`). -/
theorem kernelMobility_eq_inv_integral_orthogonal {d : ℕ} (K : Euc[d] → ℝ)
    {n : Euc[d]} (hn : ‖n‖ = 1) :
    kernelMobility K n = (∫ y : (ℝ ∙ n)ᗮ, K (y : Euc[d]))⁻¹ := by
  rw [kernelMobility_def]
  have hset : ((Submodule.span ℝ ({n} : Set (Euc[d])))ᗮ : Set (Euc[d])) =
      {x : Euc[d] | inner ℝ x n = 0} := by
    ext x
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rfl
  rw [hset]
  have hfin : Module.finrank ℝ (Euc[d]) - 1 = d - 1 := by rw [finrank_euclideanSpace_fin]
  have hint := TauCeti.setIntegral_setOf_inner_eq hn 0 K
  rw [hfin, zero_smul] at hint
  simp_rw [zero_add] at hint
  rw [hint]

/-- When `K ≥ 0`, `kernelSurfaceTension K n ≥ 0` for all `n`. -/
theorem kernelSurfaceTension_nonneg {d : ℕ} {K : Euc[d] → ℝ} (hK : ∀ y, 0 ≤ K y) (n : Euc[d]) :
    0 ≤ kernelSurfaceTension K n :=
  mul_nonneg (by positivity) (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hK y))

/-- Evenness of `kernelSurfaceTension K`: `γ_K(-n) = γ_K(n)`. -/
@[simp]
theorem kernelSurfaceTension_neg {d : ℕ} (K : Euc[d] → ℝ) (n : Euc[d]) :
    kernelSurfaceTension K (-n) = kernelSurfaceTension K n := by
  simp [kernelSurfaceTension_def, inner_neg_left]

/-- Positive `1`-homogeneity (in fact absolute homogeneity) of `kernelSurfaceTension K`:
`γ_K(c • n) = |c| * γ_K(n)`. -/
theorem kernelSurfaceTension_smul {d : ℕ} (K : Euc[d] → ℝ) (c : ℝ) (n : Euc[d]) :
    kernelSurfaceTension K (c • n) = |c| * kernelSurfaceTension K n := by
  rw [kernelSurfaceTension_def, kernelSurfaceTension_def]
  have hfn : (fun y : Euc[d] ↦ |inner ℝ (c • n) y| * K y) =
      fun y ↦ |c| * (|inner ℝ n y| * K y) := by
    ext y
    rw [real_inner_smul_left, abs_mul, mul_assoc]
  rw [hfn, MeasureTheory.integral_const_mul]
  ring

/-- **Zonoid Representation of Positive Convolution Kernels**:
For any nonnegative kernel `K : ℝ^d → ℝ` with finite first moment `‖y‖ K(y) ∈ L¹(ℝ^d)`,
the surface tension `γ_K(u) = (1/2) ∫ |⟪u, y⟫| K(y) dy` equals the support function of a unique
zonoid `Z_K : ConvexBody (Euc[d])` (`ConvexBody.IsZonoid Z_K`). -/
theorem exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension {d : ℕ}
    {K : Euc[d] → ℝ} (hK_nonneg : ∀ y, 0 ≤ K y) (hK_meas : AEStronglyMeasurable K volume)
    (hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * K y)) :
    ∃ Z : ConvexBody (Euc[d]), Z.IsZonoid ∧
      ∀ u : Euc[d], Z.innerSupportFun u = kernelSurfaceTension K u := by
  let K' : Euc[d] → ℝ := hK_meas.mk K
  have hK'_meas : Measurable K' := hK_meas.stronglyMeasurable_mk.measurable
  have hK'_ae : K =ᵐ[volume] K' := hK_meas.ae_eq_mk
  let w : Euc[d] → ℝ≥0 := fun y ↦ (1 / 2 : ℝ≥0) * (K' y).toNNReal
  have hw_meas : Measurable w :=
    (measurable_const : Measurable (fun _ : Euc[d] ↦ (1 / 2 : ℝ≥0))).mul hK'_meas.real_toNNReal
  let P : Measure (Euc[d]) := volume.withDensity (fun y ↦ (w y : ℝ≥0∞))
  have hw_eq_ae : (fun y : Euc[d] ↦ (w y : ℝ)) =ᵐ[volume] fun y ↦ (1 / 2 : ℝ) * K' y := by
    filter_upwards [hK'_ae] with y hy
    have hK'y : 0 ≤ K' y := hy ▸ hK_nonneg y
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    change ((1 / 2 : ℝ≥0) : ℝ) * ((K' y).toNNReal : ℝ) = (1 / 2 : ℝ) * K' y
    rw [hcoe, Real.coe_toNNReal _ hK'y]
  have hV_int : Integrable (fun y : Euc[d] ↦ y) P := by
    rw [integrable_withDensity_iff_integrable_coe_smul hw_meas]
    have hnorm_int : Integrable (fun y : Euc[d] ↦ ‖y‖ * ((1 / 2 : ℝ) * K' y)) := by
      have h1 : Integrable (fun y : Euc[d] ↦ (1 / 2 : ℝ) * (‖y‖ * K y)) :=
        hK_mom.const_mul (1 / 2 : ℝ)
      refine h1.congr ?_
      filter_upwards [hK'_ae] with y hy
      rw [← hy]
      ring
    refine hnorm_int.mono ?_ ?_
    · exact (hw_meas.coe_nnreal_real.aestronglyMeasurable).smul
        measurable_id.aestronglyMeasurable
    · filter_upwards [hK'_ae, hw_eq_ae] with y hy hw_eq
      have hK'y : 0 ≤ K' y := hy ▸ hK_nonneg y
      have hwnn : 0 ≤ (1 / 2 : ℝ) * K' y := mul_nonneg (by positivity) hK'y
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _), hw_eq,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hwnn), mul_comm]
  obtain ⟨Z, ⟨hZ_zon, hZ_supp⟩, -⟩ :=
    ConvexBody.existsUnique_isZonoid_innerSupportFun_eq_integral (fun y : Euc[d] ↦ y) hV_int
  refine ⟨Z, hZ_zon, fun u ↦ ?_⟩
  rw [hZ_supp u, kernelSurfaceTension_def]
  have hint_P : ∫ y : Euc[d], |inner ℝ y u| ∂P =
      ∫ y : Euc[d], (w y : ℝ) • |inner ℝ y u| :=
    integral_withDensity_eq_integral_smul hw_meas (fun y ↦ |inner ℝ y u|)
  rw [hint_P, ← MeasureTheory.integral_const_mul (1 / 2 : ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [hK'_ae, hw_eq_ae] with y hy hw_eq
  rw [smul_eq_mul, hw_eq, ← hy, real_inner_comm]
  ring

/-- **Zonoid Barrier for Positive Thresholding Kernels**:
1. Every positive admissible kernel `K` satisfying `IsAdmissibleKernel d K` generates a surface
   tension `kernelSurfaceTension K` whose Wulff body is a zonoid (`ConvexBody.IsZonoid`).
2. Conversely, if a convex body `W : ConvexBody (Euc[d])` is **not** a zonoid, then there exists
   `ε > 0` such that no body `Z` in the open Hausdorff ball `Metric.ball W ε` is the Wulff body
   generated by any nonnegative admissible kernel `K` (since `{Z | Z.IsZonoid}` is Hausdorff-closed
   by `ConvexBody.isClosed_setOf_isZonoid`). -/
theorem theorem_3_2_zonoid_barrier {d : ℕ} {W : ConvexBody (Euc[d])}
    (hW : ¬ W.IsZonoid) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Euc[d] → ℝ),
      IsAdmissibleKernel d K → (∀ y, 0 ≤ K y) →
        ∀ (Z : ConvexBody (Euc[d])),
          (∀ u : Euc[d], Z.innerSupportFun u = kernelSurfaceTension K u) →
          Z ∉ Metric.ball W ε := by
  have hclosed : IsClosed {Z : ConvexBody (Euc[d]) | Z.IsZonoid} :=
    ConvexBody.isClosed_setOf_isZonoid
  have hopen : IsOpen {Z : ConvexBody (Euc[d]) | ¬ Z.IsZonoid} := hclosed.isOpen_compl
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen W hW
  refine ⟨ε, hε_pos, fun K hK hK_nonneg Z hZ_supp hZ_ball ↦ ?_⟩
  have hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * K y) := by
    refine hK.integrable_moment.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (hK_nonneg y)]
  obtain ⟨Z', hZ'_zon, hZ'_supp⟩ := exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension
    hK_nonneg hK.integrable.aestronglyMeasurable hK_mom
  have hZ_eq : Z = Z' := by
    refine ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)
    have h1 := (Z.innerSupportFun_eq_supportFun_toDual
      ((InnerProductSpace.toDual ℝ (Euc[d])).symm f)).symm
    have h2 := (Z'.innerSupportFun_eq_supportFun_toDual
      ((InnerProductSpace.toDual ℝ (Euc[d])).symm f)).symm
    simp only [LinearIsometryEquiv.apply_symm_apply] at h1 h2
    rw [h1, h2, hZ_supp, hZ'_supp]
  rw [hZ_eq] at hZ_ball
  exact hball hZ_ball hZ'_zon

/-- **3D Octahedron Barrier Corollary**:
Since the 3-dimensional regular octahedron `ConvexBody.euclideanCrossPolytope 3` is not a zonoid
(`ConvexBody.not_isZonoid_euclideanCrossPolytope_fin_three`), there exists a positive Hausdorff
radius `ε > 0` around `ConvexBody.euclideanCrossPolytope 3` within which no convex body is the
Wulff shape of any nonnegative admissible convolution kernel `K`. -/
theorem theorem_3_2_octahedron_barrier :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Euc[3] → ℝ),
      IsAdmissibleKernel 3 K → (∀ y, 0 ≤ K y) →
        ∀ (Z : ConvexBody (Euc[3])),
          (∀ u : Euc[3], Z.innerSupportFun u = kernelSurfaceTension K u) →
          Z ∉ Metric.ball (ConvexBody.euclideanCrossPolytope 3) ε :=
  theorem_3_2_zonoid_barrier ConvexBody.not_isZonoid_euclideanCrossPolytope_fin_three

end Papers.arxiv_2105_13171
