module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Geometry.Manifold.Complex.ClosedUpperHalfPlane

/-!
# Core Definitions for Cauchy Quasi-Arithmetic Means, MLE, and One-Step Estimators

This module defines the shared mathematical objects and basic algebraic API for the
formalization of `arXiv:2104.06112v2` under standard Lean axioms:

* Upper-half-plane Cauchy laws `cauchyUHP θ` (`P_θ`) over `ProbabilityTheory.cauchyMeasure`.
* The Cayley kernel `cayleyKernel z t` (`h(z, t) = (z - t) / (z - conj t)`), its real and
  imaginary parts, unit-modulus identity on `ℝ`, and difference/Lipschitz estimates.
* Bahadur slope `bahadurSlope ε θ` (`b(ε, θ)`), Arcones rate `arconesRate θ γ` (`I_θ(γ)`),
  the Cauchy log-likelihood score `cauchyScore`, Fisher matrix `cauchyFisherMatrix`, and
  complex variance `complexVariance`.
* Quasi-arithmetic generators `IsQuasiArithmeticGenerator`, holomorphic upper-half-plane
  logarithm `uhpLog`, quasi-arithmetic estimator `quasiArithEstimator` (`Y_n`), and one-step
  estimator `oneStepEstimator` (`Z_n`).
* Cauchy log-likelihood `cauchyLogLikelihood`, multiplicity condition `HasSubhalfMultiplicity`,
  maximum likelihood estimator `cauchyMLE` (`θ̂_n`), and median-adjusted estimators.
* Circular Cauchy distribution `circularCauchyMeasure` (`P_w^cc`), Möbius charts `mobiusToDisc`
  and `mobiusFromDisc`, circular one-step estimators `circularOneStepEstimator` (`W_n`) and
  `clampedCircularOneStep` (`Ŵ_n`), and circular Bahadur slope `circularBahadurSlope`.

## Main declarations

* `Papers.«arxiv-2104.06112».cauchyUHP`
* `Papers.«arxiv-2104.06112».cayleyKernel`
* `Papers.«arxiv-2104.06112».bahadurSlope`
* `Papers.«arxiv-2104.06112».IsQuasiArithmeticGenerator`
* `Papers.«arxiv-2104.06112».quasiArithEstimator`
* `Papers.«arxiv-2104.06112».oneStepEstimator`
* `Papers.«arxiv-2104.06112».cauchyMLE`
* `Papers.«arxiv-2104.06112».circularCauchyMeasure`

## Source correspondence

* Section 1.1 (`2-LDP-GM-revision.tex`, lines 105–150): `cauchyUHP`, `closedUHP`,
  `IsQuasiArithmeticGenerator`, `HasExpMoment`, `uhpLog`.
* Section 3 (`2-LDP-GM-revision.tex`, lines 195–310): `cayleyKernel`, `cauchyMLE`,
  `bahadurSlope`, `arconesRate`.
* Section 4 (`2-LDP-GM-revision.tex`, lines 311–398): `quasiArithEstimator`, `cauchyScore`,
  `printedCauchyScoreFormula`, `cauchyFisherMatrix`, `oneStepEstimator`, `complexVariance`.
* Section 5 (`2-LDP-GM-revision.tex`, lines 401–462): `circularCauchyMeasure`, `mobiusToDisc`,
  `mobiusFromDisc`, `circularOneStepEstimator`, `clampedCircularOneStep`,
  `circularBahadurSlope`.
* Appendix A (`2-LDP-GM-revision.tex`, lines 1108–1205): `medianAdjustedQuasiArith`,
  `medianAdjustedOneStep` (via `ProbabilityTheory.centralSampleMedian`).

## Formalization notes

* Distinguishes the true Cauchy score `cauchyScore` from `printedCauchyScoreFormula` (line 338)
  and provides both raw `circularOneStepEstimator` and UHP-clamped `clampedCircularOneStep`
  for Section 5; see `README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology
open scoped ENNReal NNReal Real

/-! ### Upper-half-plane Cauchy distribution -/

/-- Nonnegative scale parameter `Im(θ)` associated with `θ ∈ ℍ`. -/
noncomputable def cauchyScale (θ : ℍ) : ℝ≥0 :=
  ⟨θ.im, θ.im_pos.le⟩

theorem cauchyScale_def (θ : ℍ) : cauchyScale θ = ⟨θ.im, θ.im_pos.le⟩ := by rfl

@[simp]
theorem coe_cauchyScale (θ : ℍ) : (cauchyScale θ : ℝ) = θ.im := by rfl

@[simp]
theorem cauchyScale_pos (θ : ℍ) : 0 < cauchyScale θ := by
  exact θ.im_pos

@[simp]
theorem cauchyScale_ne_zero (θ : ℍ) : cauchyScale θ ≠ 0 :=
  (cauchyScale_pos θ).ne'

/-- Cauchy probability distribution `P_θ` on `ℝ` with location `Re(θ)` and scale `Im(θ)`. -/
noncomputable def cauchyUHP (θ : ℍ) : Measure ℝ :=
  ProbabilityTheory.cauchyMeasure θ.re (cauchyScale θ)

theorem cauchyUHP_def (θ : ℍ) :
    cauchyUHP θ = ProbabilityTheory.cauchyMeasure θ.re (cauchyScale θ) := by rfl

/-- Real-valued Lebesgue density `p(x; θ)` of `cauchyUHP θ`. -/
noncomputable def cauchyUHPPDFReal (θ : ℍ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x

theorem cauchyUHPPDFReal_def (θ : ℍ) :
    cauchyUHPPDFReal θ = ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) := by rfl

/-- `ℝ≥0∞`-valued Lebesgue density of `cauchyUHP θ`. -/
noncomputable def cauchyUHPPDF (θ : ℍ) (x : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.cauchyPDF θ.re (cauchyScale θ) x

theorem cauchyUHPPDF_def (θ : ℍ) :
    cauchyUHPPDF θ = ProbabilityTheory.cauchyPDF θ.re (cauchyScale θ) := by rfl

/-- Every `cauchyUHP θ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCauchyUHP (θ : ℍ) : IsProbabilityMeasure (cauchyUHP θ) := by
  rw [cauchyUHP_def]
  infer_instance

@[simp]
theorem cauchyUHPPDF_apply (θ : ℍ) (x : ℝ) :
    cauchyUHPPDF θ x = ENNReal.ofReal (cauchyUHPPDFReal θ x) := by
  exact ProbabilityTheory.cauchyPDF_def θ.re (cauchyScale θ) x

theorem cauchyUHPPDFReal_apply (θ : ℍ) (x : ℝ) :
    cauchyUHPPDFReal θ x = Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ := by
  exact ProbabilityTheory.cauchyPDFReal_def θ.re (cauchyScale θ) x

private theorem normSq_ofReal_sub_coe (x : ℝ) (t : ℍ) :
    Complex.normSq ((x : ℂ) - (t : ℂ)) = (x - t.re) ^ 2 + t.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp [sq]

private theorem norm_ofReal_sub_coe_sq (x : ℝ) (t : ℍ) :
    ‖(x : ℂ) - (t : ℂ)‖ ^ 2 = (x - t.re) ^ 2 + t.im ^ 2 := by
  rw [Complex.sq_norm, normSq_ofReal_sub_coe]

theorem cauchyUHPPDFReal_eq_div_norm_sq (θ : ℍ) (x : ℝ) :
    cauchyUHPPDFReal θ x = θ.im / (Real.pi * ‖(x : ℂ) - (θ : ℂ)‖ ^ 2) := by
  rw [cauchyUHPPDFReal_apply, norm_ofReal_sub_coe_sq, div_eq_mul_inv, mul_inv]
  ring

/-- The Cauchy density `p(x; θ)` is strictly positive everywhere on `ℝ`. -/
theorem cauchyUHPPDFReal_pos (θ : ℍ) (x : ℝ) : 0 < cauchyUHPPDFReal θ x := by
  exact ProbabilityTheory.cauchyPDF_pos θ.re (cauchyScale_ne_zero θ) x

theorem cauchyUHPPDFReal_nonneg (θ : ℍ) (x : ℝ) : 0 ≤ cauchyUHPPDFReal θ x :=
  (cauchyUHPPDFReal_pos θ x).le

theorem cauchyUHP_eq_withDensity (θ : ℍ) :
    cauchyUHP θ = volume.withDensity (cauchyUHPPDF θ) := by
  exact ProbabilityTheory.cauchyMeasure_of_scale_ne_zero θ.re (cauchyScale_ne_zero θ)

/-! ### Isometric identification `ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)` and complex variance -/

/-- Canonical ℝ-linear isometric equivalence identifying `z ∈ ℂ` with `(Re z, Im z) ∈ ℝ²`. -/
noncomputable def complexEquivEuclidean : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.equivRealProdCLM.toLinearEquiv.trans
    ( (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm )).toContinuousLinearEquiv

@[simp]
theorem complexEquivEuclidean_apply_zero (z : ℂ) : complexEquivEuclidean z 0 = z.re := by rfl

@[simp]
theorem complexEquivEuclidean_apply_one (z : ℂ) : complexEquivEuclidean z 1 = z.im := by rfl

@[simp]
theorem complexEquivEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexEquivEuclidean.symm v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [complexEquivEuclidean]

@[simp]
theorem norm_complexEquivEuclidean (z : ℂ) : ‖complexEquivEuclidean z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Complex.norm_def, Complex.normSq_apply, sq]

/-- Total real variance `Var(Re Z) + Var(Im Z) = E[‖Z - E[Z]‖²]` of a complex random variable. -/
noncomputable def complexVariance {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ)
    (P : Measure Ω) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (Z ω).re) P +
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) P

theorem complexVariance_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    complexVariance Z P =
      ProbabilityTheory.variance (fun ω ↦ (Z ω).re) P +
        ProbabilityTheory.variance (fun ω ↦ (Z ω).im) P := by rfl

@[simp]
theorem complexVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    0 ≤ complexVariance Z P := by
  rw [complexVariance_def]
  exact add_nonneg (ProbabilityTheory.variance_nonneg _ P) (ProbabilityTheory.variance_nonneg _ P)

/-! ### Cayley kernel `h(z, t)` and uniform Lipschitz estimates -/

/-- The Cayley kernel `h(z, t) = (z - t) / (z - conj t)` for `z ∈ ℂ` and `t ∈ ℍ`. -/
noncomputable def cayleyKernel (z : ℂ) (t : ℍ) : ℂ :=
  (z - (t : ℂ)) / (z - starRingEnd ℂ (t : ℂ))

theorem cayleyKernel_def (z : ℂ) :
    cayleyKernel z = fun t : ℍ ↦ (z - (t : ℂ)) / (z - starRingEnd ℂ (t : ℂ)) := by rfl

theorem cayleyKernel_apply (z : ℂ) (t : ℍ) :
    cayleyKernel z t = (z - (t : ℂ)) / (z - starRingEnd ℂ (t : ℂ)) := by rfl

/-- Real part `h₁(x, t) = Re(h(x, t))` for `x ∈ ℝ` and `t ∈ ℍ`. -/
noncomputable def cayleyKernelRe (x : ℝ) (t : ℍ) : ℝ :=
  (cayleyKernel (x : ℂ) t).re

theorem cayleyKernelRe_def (x : ℝ) :
    cayleyKernelRe x = fun t : ℍ ↦ (cayleyKernel (x : ℂ) t).re := by rfl

@[simp]
theorem cayleyKernelRe_apply (x : ℝ) (t : ℍ) :
    cayleyKernelRe x t = (cayleyKernel (x : ℂ) t).re := by rfl

/-- Imaginary part `h₂(x, t) = Im(h(x, t))` for `x ∈ ℝ` and `t ∈ ℍ`. -/
noncomputable def cayleyKernelIm (x : ℝ) (t : ℍ) : ℝ :=
  (cayleyKernel (x : ℂ) t).im

theorem cayleyKernelIm_def (x : ℝ) :
    cayleyKernelIm x = fun t : ℍ ↦ (cayleyKernel (x : ℂ) t).im := by rfl

@[simp]
theorem cayleyKernelIm_apply (x : ℝ) (t : ℍ) :
    cayleyKernelIm x t = (cayleyKernel (x : ℂ) t).im := by rfl

@[simp]
theorem cayleyKernel_self (t : ℍ) : cayleyKernel (t : ℂ) t = 0 := by
  simp [cayleyKernel]

/-- For `z` in the closed upper half-plane (`0 ≤ Im(z)`) and `t ∈ ℍ`, `z - conj t ≠ 0`. -/
theorem sub_conj_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) (t : ℍ) :
    z - starRingEnd ℂ (t : ℂ) ≠ 0 := by
  intro h
  have him : (z - starRingEnd ℂ (t : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add] at him
  linarith [t.im_pos]

theorem im_le_norm_sub_conj_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) (t : ℍ) :
    t.im ≤ ‖z - starRingEnd ℂ (t : ℂ)‖ := by
  have h1 : t.im ≤ |(z - starRingEnd ℂ (t : ℂ)).im| := by
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add]
    exact le_trans (by linarith) (le_abs_self _)
  exact h1.trans (Complex.abs_im_le_norm _)

theorem ofReal_sub_conj_ne_zero (x : ℝ) (t : ℍ) :
    (x : ℂ) - starRingEnd ℂ (t : ℂ) ≠ 0 :=
  sub_conj_ne_zero_of_im_nonneg (by simp) t

theorem norm_ofReal_sub_conj (x : ℝ) (t : ℍ) :
    ‖(x : ℂ) - starRingEnd ℂ (t : ℂ)‖ = ‖(x : ℂ) - (t : ℂ)‖ := by
  have h : starRingEnd ℂ ((x : ℂ) - (t : ℂ)) = (x : ℂ) - starRingEnd ℂ (t : ℂ) := by simp
  rw [← h, Complex.norm_conj]

/-- On `ℝ`, `h(x, t)` has unit modulus `‖h(x, t)‖ = 1`. -/
@[simp]
theorem norm_cayleyKernel_ofReal (x : ℝ) (t : ℍ) :
    ‖cayleyKernel (x : ℂ) t‖ = 1 := by
  rw [cayleyKernel_apply, norm_div, norm_ofReal_sub_conj]
  have hne : ‖(x : ℂ) - (t : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (t.ne_ofReal x).symm)
  exact div_self hne

theorem abs_cayleyKernelRe_le_one (x : ℝ) (t : ℍ) : |cayleyKernelRe x t| ≤ 1 := by
  rw [cayleyKernelRe_apply]
  exact (Complex.abs_re_le_norm _).trans_eq (norm_cayleyKernel_ofReal x t)

theorem abs_cayleyKernelIm_le_one (x : ℝ) (t : ℍ) : |cayleyKernelIm x t| ≤ 1 := by
  rw [cayleyKernelIm_apply]
  exact (Complex.abs_im_le_norm _).trans_eq (norm_cayleyKernel_ofReal x t)

/-- Algebraic difference identity Eq. (6.1) (`\label{h-difference}`) for `cayleyKernel`. -/
theorem cayleyKernel_sub_cayleyKernel {z : ℂ} (hz : 0 ≤ z.im) (s t : ℍ) :
    cayleyKernel z s - cayleyKernel z t =
      (z - (s : ℂ)) / ((z - starRingEnd ℂ (s : ℂ)) * (z - starRingEnd ℂ (t : ℂ))) *
        (starRingEnd ℂ (s : ℂ) - starRingEnd ℂ (t : ℂ)) +
      ((t : ℂ) - (s : ℂ)) / (z - starRingEnd ℂ (t : ℂ)) := by
  have hs : z - starRingEnd ℂ (s : ℂ) ≠ 0 := sub_conj_ne_zero_of_im_nonneg hz s
  have ht : z - starRingEnd ℂ (t : ℂ) ≠ 0 := sub_conj_ne_zero_of_im_nonneg hz t
  simp only [cayleyKernel_apply]
  field_simp [hs, ht]
  ring

/-- Uniform Lipschitz bound Eq. (6.2) (`\label{after-h-difference}`):
`‖h(x, s) - h(x, t)‖ ≤ 2 ‖s - t‖ / Im(t)` for all `x ∈ ℝ` and `s, t ∈ ℍ`. -/
theorem norm_cayleyKernel_sub_le (x : ℝ) (s t : ℍ) :
    ‖cayleyKernel (x : ℂ) s - cayleyKernel (x : ℂ) t‖ ≤
      2 * ‖(s : ℂ) - (t : ℂ)‖ / t.im := by
  rw [cayleyKernel_sub_cayleyKernel (by simp) s t]
  have ht_pos : 0 < t.im := t.im_pos
  have ht_le : t.im ≤ ‖(x : ℂ) - starRingEnd ℂ (t : ℂ)‖ :=
    im_le_norm_sub_conj_of_im_nonneg (by simp) t
  have h1 :
      ‖((x : ℂ) - (s : ℂ)) / (((x : ℂ) - starRingEnd ℂ (s : ℂ)) *
          ((x : ℂ) - starRingEnd ℂ (t : ℂ))) *
        (starRingEnd ℂ (s : ℂ) - starRingEnd ℂ (t : ℂ))‖ ≤
      ‖(s : ℂ) - (t : ℂ)‖ / t.im := by
    have hrew :
        ((x : ℂ) - (s : ℂ)) / (((x : ℂ) - starRingEnd ℂ (s : ℂ)) *
          ((x : ℂ) - starRingEnd ℂ (t : ℂ))) *
          (starRingEnd ℂ (s : ℂ) - starRingEnd ℂ (t : ℂ)) =
        cayleyKernel (x : ℂ) s *
          ((starRingEnd ℂ ((s : ℂ) - (t : ℂ))) / ((x : ℂ) - starRingEnd ℂ (t : ℂ))) := by
      simp only [cayleyKernel_apply, map_sub]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
    rw [hrew, norm_mul, norm_cayleyKernel_ofReal, one_mul, norm_div, Complex.norm_conj]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ht_pos ht_le
  have h2 :
      ‖((t : ℂ) - (s : ℂ)) / ((x : ℂ) - starRingEnd ℂ (t : ℂ))‖ ≤
      ‖(s : ℂ) - (t : ℂ)‖ / t.im := by
    rw [norm_div, norm_sub_rev]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ht_pos ht_le
  calc
    ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ ‖(s : ℂ) - (t : ℂ)‖ / t.im + ‖(s : ℂ) - (t : ℂ)‖ / t.im := add_le_add h1 h2
    _ = 2 * ‖(s : ℂ) - (t : ℂ)‖ / t.im := by ring

/-! ### Bahadur slope, Arcones rate, score vector, and Fisher information -/

/-- Exact Bahadur KL infimum `b(ε, θ) = inf { K(P_{θ'} | P_θ) : θ' ∈ ℍ, ‖θ' - θ‖ > ε }`. -/
noncomputable def bahadurSlope (ε : ℝ) (θ : ℍ) : ℝ≥0∞ :=
  ⨅ (θ' : ℍ) (_ : ε < ‖(θ' : ℂ) - (θ : ℂ)‖),
    InformationTheory.klDiv (cauchyUHP θ') (cauchyUHP θ)

theorem bahadurSlope_def (ε : ℝ) (θ : ℍ) :
    bahadurSlope ε θ =
      ⨅ (θ' : ℍ) (_ : ε < ‖(θ' : ℂ) - (θ : ℂ)‖),
        InformationTheory.klDiv (cauchyUHP θ') (cauchyUHP θ) := by rfl

/-- Real-valued Bahadur slope `(b(ε, θ)).toReal`. -/
noncomputable def bahadurSlopeReal (ε : ℝ) (θ : ℍ) : ℝ :=
  (bahadurSlope ε θ).toReal

theorem bahadurSlopeReal_def (ε : ℝ) (θ : ℍ) :
    bahadurSlopeReal ε θ = (bahadurSlope ε θ).toReal := by rfl

/-- Arcones MGF rate `I_θ(γ) = -inf_{λ₁, λ₂ ∈ ℝ} log E^θ[exp(λ₁ Re h(X, γ) + λ₂ Im h(X, γ))]`
(Section 3, line 283). -/
noncomputable def arconesRate (θ γ : ℍ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ),
    ENNReal.ofReal
      (-Real.log (∫ x : ℝ, Real.exp (a * cayleyKernelRe x γ + b * cayleyKernelIm x γ)
        ∂cauchyUHP θ))

theorem arconesRate_def (θ γ : ℍ) :
    arconesRate θ γ =
      ⨆ (a : ℝ) (b : ℝ),
        ENNReal.ofReal
          (-Real.log (∫ x : ℝ, Real.exp (a * cayleyKernelRe x γ + b * cayleyKernelIm x γ)
            ∂cauchyUHP θ)) := by rfl

/-- True Cauchy log-likelihood score vector `Ψ(x; θ) = (∂_μ log p, ∂_σ log p)` (line 330). -/
noncomputable def cauchyScore (x : ℝ) (θ : ℍ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![deriv (fun μ : ℝ ↦ Real.log (ProbabilityTheory.cauchyPDFReal μ (cauchyScale θ) x)) θ.re,
      deriv (fun σ : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x - θ.re) ^ 2 + σ ^ 2)⁻¹)) θ.im]

theorem cauchyScore_apply (x : ℝ) (θ : ℍ) :
    cauchyScore x θ =
      WithLp.toLp 2
        ![deriv (fun μ : ℝ ↦ Real.log (ProbabilityTheory.cauchyPDFReal μ (cauchyScale θ) x)) θ.re,
          deriv (fun σ : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x - θ.re) ^ 2 + σ ^ 2)⁻¹)) θ.im] := by
  rfl

/-- Intermediate display formula printed on line 338 of `2-LDP-GM-revision.tex`
(`(Im h(x, θ), Re h(x, θ)) / Im(θ)`), which flips the sign of the location component. -/
noncomputable def printedCauchyScoreFormula (x : ℝ) (θ : ℍ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cayleyKernelIm x θ / θ.im, cayleyKernelRe x θ / θ.im]

theorem printedCauchyScoreFormula_apply (x : ℝ) (θ : ℍ) :
    printedCauchyScoreFormula x θ =
      WithLp.toLp 2 ![cayleyKernelIm x θ / θ.im, cayleyKernelRe x θ / θ.im] := by rfl

/-- Fisher information matrix `I_n(θ) = (n / (2 Im(θ)²)) I₂` for sample size `n` (line 331). -/
noncomputable def cauchyFisherMatrix (n : ℕ) (θ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((n : ℝ) / (2 * θ.im ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem cauchyFisherMatrix_def (n : ℕ) (θ : ℍ) :
    cauchyFisherMatrix n θ = ((n : ℝ) / (2 * θ.im ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-! ### Closed upper half-plane, quasi-arithmetic generators, `Y_n`, and `Z_n` -/

/-- The closed upper half-plane `ℍ̄ = {z ∈ ℂ | 0 ≤ Im(z)}`. -/
def closedUHP : Set ℂ :=
  {z : ℂ | 0 ≤ z.im}

theorem closedUHP_def : closedUHP = {z : ℂ | 0 ≤ z.im} := by rfl

@[simp]
theorem mem_closedUHP_iff {z : ℂ} : z ∈ closedUHP ↔ 0 ≤ z.im := by rfl

/-- Bridge identifying `closedUHP` with the range of `TauCeti.closedUpperHalfPlaneModel`. -/
theorem closedUHP_eq_range_closedUpperHalfPlaneModel :
    closedUHP = Set.range TauCeti.closedUpperHalfPlaneModel := by
  exact TauCeti.range_closedUpperHalfPlaneModel.symm

/-- Punctured closed upper half-plane `ℍ̄ \ {α}`. -/
def closedUHPSlit (α : ℂ) : Set ℂ :=
  closedUHP \ {α}

theorem closedUHPSlit_def (α : ℂ) : closedUHPSlit α = closedUHP \ {α} := by rfl

@[simp]
theorem mem_closedUHPSlit_iff {α z : ℂ} :
    z ∈ closedUHPSlit α ↔ 0 ≤ z.im ∧ z ≠ α := by rfl

theorem coe_mem_closedUHPSlit_of_im_nonpos {α : ℂ} (hα : α.im ≤ 0) (θ : ℍ) :
    (θ : ℂ) ∈ closedUHPSlit α := by
  rw [mem_closedUHPSlit_iff]
  refine ⟨θ.im_pos.le, fun h ↦ ?_⟩
  have him : θ.im = α.im := by simpa using congrArg Complex.im h
  linarith [θ.im_pos]

/-- Slit plane `ℂ \ {-i t : t ≥ 0}` omitting the downward vertical ray from `0`. -/
def uhpLogDomain : Set ℂ :=
  {w : ℂ | -Complex.I * w ∈ Complex.slitPlane}

@[simp]
theorem mem_uhpLogDomain_iff {w : ℂ} :
    w ∈ uhpLogDomain ↔ -Complex.I * w ∈ Complex.slitPlane := by rfl

/-- Holomorphic logarithm branch on `ℂ \ {-i t : t ≥ 0}` agreeing with `log` on `(0, ∞)` and
taking imaginary part in `[0, π]` on `ℍ̄ \ {0}`. -/
noncomputable def uhpLog (w : ℂ) : ℂ :=
  Complex.log (-Complex.I * w) + Complex.I * (Real.pi / 2 : ℝ)

theorem uhpLog_def :
    uhpLog = fun w : ℂ ↦ Complex.log (-Complex.I * w) + Complex.I * (Real.pi / 2 : ℝ) := by rfl

@[simp]
theorem uhpLog_apply (w : ℂ) :
    uhpLog w = Complex.log (-Complex.I * w) + Complex.I * (Real.pi / 2 : ℝ) := by rfl

/-- Quasi-arithmetic mean generator conditions of Section 1.1 (`2-LDP-GM-revision.tex`,
lines 118–121): `α` lies in the closed lower half-plane `Im(α) ≤ 0`, `U` is a connected open
domain containing `ℍ̄ \ {α}`, `f : ℂ → ℂ` is holomorphic and injective on `U` with convex image
`f(ℍ̄ \ {α})`, `(z - α) f(z) → 0` as `z → α` in `ℍ̄ \ {α}`, and `f(z) / ‖z‖ → 0` as `‖z‖ → ∞`
in `ℍ̄ \ {α}`. -/
structure IsQuasiArithmeticGenerator (α : ℂ) (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  /-- The excluded point `α` satisfies `Im(α) ≤ 0`. -/
  im_nonpos : α.im ≤ 0
  /-- `U` is an open subset of `ℂ`. -/
  isOpen_domain : IsOpen U
  /-- `U` is connected (a domain in `ℂ`). -/
  isPreconnected_domain : IsPreconnected U
  /-- `U` contains `ℍ̄ \ {α}`. -/
  subset_domain : closedUHPSlit α ⊆ U
  /-- `f` is complex-differentiable on `U`. -/
  differentiableOn : DifferentiableOn ℂ f U
  /-- `f` is injective on `U`. -/
  injOn : Set.InjOn f U
  /-- The image `f(ℍ̄ \ {α})` is convex in `ℂ`. -/
  convex_image : Convex ℝ (f '' closedUHPSlit α)
  /-- Sub-pole growth `(z - α) f(z) → 0` near `α` along `ℍ̄ \ {α}`. -/
  tendsto_sub_mul_zero : Tendsto (fun z : ℂ ↦ (z - α) * f z) (𝓝[closedUHPSlit α] α) (𝓝 0)
  /-- Sublinear growth `f(z) / ‖z‖ → 0` at infinity along `ℍ̄ \ {α}`. -/
  tendsto_div_norm_atTop :
    Tendsto (fun z : ℂ ↦ f z / (‖z‖ : ℂ)) (Filter.cocompact ℂ ⊓ 𝓟 (closedUHPSlit α)) (𝓝 0)

/-- Exponential moment hypothesis Eq. (1.2) (`\label{exp-moment}`): there exists `λ > 0` such
that `E^θ[exp(λ ‖f(X₁)‖)] < ∞`. -/
def HasExpMoment (θ : ℍ) (f : ℂ → ℂ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ Integrable (fun x : ℝ ↦ Real.exp (lam * ‖f (x : ℂ)‖)) (cauchyUHP θ)

theorem hasExpMoment_iff {θ : ℍ} {f : ℂ → ℂ} :
    HasExpMoment θ f ↔
      ∃ lam : ℝ, 0 < lam ∧
        Integrable (fun x : ℝ ↦ Real.exp (lam * ‖f (x : ℂ)‖)) (cauchyUHP θ) := by rfl

/-- Canonical partial inverse `f⁻¹` on `f(U)` returning `0` outside `f(U)`. When `f` is
injective on `U`, `genInv U f (f z) = z` holds unconditionally for every `z ∈ U`. -/
noncomputable def genInv (U : Set ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ z ∈ U, f z = w then h.choose else 0

theorem genInv_apply_image {U : Set ℂ} {f : ℂ → ℂ} (hinj : Set.InjOn f U) {z : ℂ} (hz : z ∈ U) :
    genInv U f (f z) = z := by
  classical
  have hex : ∃ ζ ∈ U, f ζ = f z := ⟨z, hz, rfl⟩
  change (if h : ∃ ζ ∈ U, f ζ = f z then h.choose else 0) = z
  split_ifs
  exact hinj hex.choose_spec.1 hz hex.choose_spec.2

theorem genInv_mem_of_mem_image {U : Set ℂ} {f : ℂ → ℂ} {w : ℂ} (hw : w ∈ f '' U) :
    genInv U f w ∈ U ∧ f (genInv U f w) = w := by
  classical
  rcases hw with ⟨z, hz, rfl⟩
  have hex : ∃ ζ ∈ U, f ζ = f z := ⟨z, hz, rfl⟩
  change (if h : ∃ ζ ∈ U, f ζ = f z then h.choose else 0) ∈ U ∧
    f (if h : ∃ ζ ∈ U, f ζ = f z then h.choose else 0) = f z
  split_ifs
  exact hex.choose_spec

theorem genInv_of_not_mem_image {U : Set ℂ} {f : ℂ → ℂ} {w : ℂ} (hw : w ∉ f '' U) :
    genInv U f w = 0 := by
  classical
  have hne : ¬ ∃ ζ ∈ U, f ζ = w := hw
  change (if h : ∃ ζ ∈ U, f ζ = w then h.choose else 0) = 0
  split_ifs
  rfl

/-- Sample average `n⁻¹ ∑_{j < n} f(x_j)` of `f` on a finite tuple `x : Fin n → ℝ`. -/
noncomputable def sampleGenMean {n : ℕ} (f : ℂ → ℂ) (x : Fin n → ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j : Fin n, f (x j : ℂ)

@[simp]
theorem sampleGenMean_apply {n : ℕ} (f : ℂ → ℂ) (x : Fin n → ℝ) :
    sampleGenMean f x = (n : ℂ)⁻¹ * ∑ j : Fin n, f (x j : ℂ) := by rfl

/-- Deterministic quasi-arithmetic mean `f⁻¹(n⁻¹ ∑_{j < n} f(x_j))` on `Fin n → ℝ`. -/
noncomputable def quasiArithTuple {n : ℕ} (U : Set ℂ) (f : ℂ → ℂ) (x : Fin n → ℝ) : ℂ :=
  genInv U f (sampleGenMean f x)

@[simp]
theorem quasiArithTuple_apply {n : ℕ} (U : Set ℂ) (f : ℂ → ℂ) (x : Fin n → ℝ) :
    quasiArithTuple U f x = genInv U f (sampleGenMean f x) := by rfl

/-- Random quasi-arithmetic mean estimator `Y_n = f⁻¹(n⁻¹ ∑_{j=0}^{n-1} f(X_j))`
(Eq. (4.1) `\label{def-Yn}`). -/
noncomputable def quasiArithEstimator {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  quasiArithTuple U f (fun j : Fin n ↦ X j ω)

theorem quasiArithEstimator_def {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    quasiArithEstimator U f X n =
      fun ω ↦ genInv U f ((n : ℂ)⁻¹ * ∑ j : Fin n, f (X j ω : ℂ)) := by rfl

@[simp]
theorem quasiArithEstimator_apply {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    quasiArithEstimator U f X n ω =
      genInv U f ((n : ℂ)⁻¹ * ∑ j : Fin n, f (X j ω : ℂ)) := by rfl

/-- Complex Cayley step `(x - y) / (x - conj y)` for arbitrary `y ∈ ℂ` (used in `Z_n` Eq. (4.2),
where `Y_n` may occasionally lie on `ℝ` for boundary generators such as `log x`). -/
noncomputable def rawCayley (x : ℝ) (y : ℂ) : ℂ :=
  ((x : ℂ) - y) / ((x : ℂ) - starRingEnd ℂ y)

theorem rawCayley_apply (x : ℝ) (y : ℂ) :
    rawCayley x y = ((x : ℂ) - y) / ((x : ℂ) - starRingEnd ℂ y) := by rfl

@[simp]
theorem rawCayley_coe (x : ℝ) (t : ℍ) : rawCayley x (t : ℂ) = cayleyKernel (x : ℂ) t := by rfl

/-- Deterministic one-step estimator map
`y + (2 Im(y) i / n) ∑_{j < n} (x_j - y) / (x_j - conj y)` from initial estimate `y`
(Eq. (4.2) `\label{def-Zn}`). -/
noncomputable def oneStepFrom {n : ℕ} (x : Fin n → ℝ) (y : ℂ) : ℂ :=
  y + (2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y

@[simp]
theorem oneStepFrom_apply {n : ℕ} (x : Fin n → ℝ) (y : ℂ) :
    oneStepFrom x y =
      y + (2 * (y.im : ℂ) * Complex.I / (n : ℂ)) * ∑ j : Fin n, rawCayley (x j) y := by rfl

/-- Random one-step estimator `Z_n` built from `Y_n = quasiArithEstimator U f X n`
(Eq. (4.2) `\label{def-Zn}`). -/
noncomputable def oneStepEstimator {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω)

theorem oneStepEstimator_def {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    oneStepEstimator U f X n =
      fun ω ↦ oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) := by rfl

@[simp]
theorem oneStepEstimator_apply {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    oneStepEstimator U f X n ω =
      oneStepFrom (fun j : Fin n ↦ X j ω) (quasiArithEstimator U f X n ω) := by rfl

/-! ### Cauchy log-likelihood, MLE `θ̂_n`, and median-adjusted estimators -/

/-- Sample Cauchy log-likelihood `ℓ_n(θ) = ∑_{j < n} log p(x_j; θ)` on `ℍ`. -/
noncomputable def cauchyLogLikelihood {n : ℕ} (x : Fin n → ℝ) (θ : ℍ) : ℝ :=
  ∑ j : Fin n, Real.log (cauchyUHPPDFReal θ (x j))

theorem cauchyLogLikelihood_def {n : ℕ} (x : Fin n → ℝ) :
    cauchyLogLikelihood x = fun θ : ℍ ↦ ∑ j : Fin n, Real.log (cauchyUHPPDFReal θ (x j)) := by
  rfl

@[simp]
theorem cauchyLogLikelihood_apply {n : ℕ} (x : Fin n → ℝ) (θ : ℍ) :
    cauchyLogLikelihood x θ = ∑ j : Fin n, Real.log (cauchyUHPPDFReal θ (x j)) := by rfl

/-- Sample non-degeneracy condition `2 * #{j | x_j = a} < n` for every `a ∈ ℝ` (holding for all
pairwise distinct samples of size `n ≥ 3`, and ensuring existence and uniqueness of the Cauchy
MLE in `ℍ` by Copas 1975 / Gabrielsen 1982). -/
def HasSubhalfMultiplicity {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ a : ℝ, 2 * (Finset.univ.filter (fun j : Fin n ↦ x j = a)).card < n

theorem hasSubhalfMultiplicity_iff {n : ℕ} {x : Fin n → ℝ} :
    HasSubhalfMultiplicity x ↔
      ∀ a : ℝ, 2 * (Finset.univ.filter (fun j : Fin n ↦ x j = a)).card < n := by rfl

/-- Cauchy maximum likelihood estimator `θ̂_n(x) ∈ ℍ` on `Fin n → ℝ`, selecting the unique root
of the complex likelihood equation `∑_{j < n} h(x_j, α) = 0` when `HasSubhalfMultiplicity x`
holds and defaulting to `UpperHalfPlane.I` on the degenerate complement. -/
noncomputable def cauchyMLETuple (n : ℕ) (x : Fin n → ℝ) : ℍ := by
  classical
  exact if HasSubhalfMultiplicity x then
    if h : ∃ α : ℍ, ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 then h.choose
    else UpperHalfPlane.I
  else UpperHalfPlane.I

theorem cauchyMLETuple_spec {n : ℕ} {x : Fin n → ℝ} (hmult : HasSubhalfMultiplicity x)
    (hex : ∃ α : ℍ, ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0) :
    ∑ j : Fin n, cayleyKernel (x j : ℂ) (cauchyMLETuple n x) = 0 := by
  classical
  change ∑ j : Fin n, cayleyKernel (x j : ℂ)
    (if HasSubhalfMultiplicity x then
      if h : ∃ α : ℍ, ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 then h.choose
      else UpperHalfPlane.I
    else UpperHalfPlane.I) = 0
  split_ifs
  exact hex.choose_spec

theorem cauchyMLETuple_of_not_hasSubhalfMultiplicity {n : ℕ} {x : Fin n → ℝ}
    (hmult : ¬ HasSubhalfMultiplicity x) :
    cauchyMLETuple n x = UpperHalfPlane.I := by
  classical
  change (if HasSubhalfMultiplicity x then
    if h : ∃ α : ℍ, ∑ j : Fin n, cayleyKernel (x j : ℂ) α = 0 then h.choose
    else UpperHalfPlane.I
  else UpperHalfPlane.I) = UpperHalfPlane.I
  split_ifs
  rfl

/-- Random Cauchy MLE `θ̂_n = cauchyMLETuple n (X_0, …, X_{n-1})` on a sample sequence `X`. -/
noncomputable def cauchyMLE {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℍ :=
  cauchyMLETuple n (fun j : Fin n ↦ X j ω)

theorem cauchyMLE_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    cauchyMLE X n = fun ω ↦ cauchyMLETuple n (fun j : Fin n ↦ X j ω) := by rfl

@[simp]
theorem cauchyMLE_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cauchyMLE X n ω = cauchyMLETuple n (fun j : Fin n ↦ X j ω) := by rfl

/-- Median-adjusted quasi-arithmetic mean `Ỹ_n = M_n + f⁻¹(n⁻¹ ∑ f(X_j - M_n))`
(Appendix A, line 1110), using `ProbabilityTheory.centralSampleMedian` for `M_n`. -/
noncomputable def medianAdjustedQuasiArith {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) : ℂ :=
  let m := centralSampleMedian (fun j : Fin n ↦ X j ω)
  (m : ℂ) + quasiArithTuple U f (fun j : Fin n ↦ X j ω - m)

@[simp]
theorem medianAdjustedQuasiArith_apply {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) :
    medianAdjustedQuasiArith U f X n ω =
      (centralSampleMedian (fun j : Fin n ↦ X j ω) : ℂ) +
        quasiArithTuple U f
          (fun j : Fin n ↦ X j ω - centralSampleMedian (fun k : Fin n ↦ X k ω)) := by
  rfl

/-- Median-adjusted one-step estimator `Z̃_n` built from `Ỹ_n` (Appendix A, line 1112). -/
noncomputable def medianAdjustedOneStep {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) : ℂ :=
  oneStepFrom (fun j : Fin n ↦ X j ω) (medianAdjustedQuasiArith U f X n ω)

@[simp]
theorem medianAdjustedOneStep_apply {Ω : Type*} (U : Set ℂ) (f : ℂ → ℂ)
    (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) :
    medianAdjustedOneStep U f X n ω =
      oneStepFrom (fun j : Fin n ↦ X j ω) (medianAdjustedQuasiArith U f X n ω) := by rfl

/-! ### Circular Cauchy distribution and Möbius estimators (Section 5) -/

/-- The open unit disc `𝔻 = {w ∈ ℂ | ‖w‖ < 1}` (line 413). -/
noncomputable def openUnitDisc : Set ℂ :=
  Metric.ball (0 : ℂ) 1

theorem openUnitDisc_def : openUnitDisc = Metric.ball (0 : ℂ) 1 := by rfl

@[simp]
theorem mem_openUnitDisc_iff {w : ℂ} : w ∈ openUnitDisc ↔ ‖w‖ < 1 := by
  simp [openUnitDisc]

/-- Circular Cauchy density `p^cc(x; w) = (1 - ‖w‖²) / (2π ‖exp(i x) - w‖²)` on `[0, 2π)`
(line 416). -/
noncomputable def circularCauchyPDFReal (w : ℂ) (x : ℝ) : ℝ :=
  (1 - ‖w‖ ^ 2) / (2 * Real.pi * ‖Complex.exp (Complex.I * (x : ℂ)) - w‖ ^ 2)

theorem circularCauchyPDFReal_def (w : ℂ) :
    circularCauchyPDFReal w =
      fun x : ℝ ↦
        (1 - ‖w‖ ^ 2) / (2 * Real.pi * ‖Complex.exp (Complex.I * (x : ℂ)) - w‖ ^ 2) := by rfl

@[simp]
theorem circularCauchyPDFReal_apply (w : ℂ) (x : ℝ) :
    circularCauchyPDFReal w x =
      (1 - ‖w‖ ^ 2) / (2 * Real.pi * ‖Complex.exp (Complex.I * (x : ℂ)) - w‖ ^ 2) := by rfl

/-- `ℝ≥0∞`-valued circular Cauchy density on `ℝ`. -/
noncomputable def circularCauchyPDF (w : ℂ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (circularCauchyPDFReal w x)

@[simp]
theorem circularCauchyPDF_apply (w : ℂ) (x : ℝ) :
    circularCauchyPDF w x = ENNReal.ofReal (circularCauchyPDFReal w x) := by rfl

/-- Circular Cauchy measure `P_w^cc` on `[0, 2π)` (`volume.restrict (Ico 0 (2 * π))` weighted by
`circularCauchyPDF w`, line 414). -/
noncomputable def circularCauchyMeasure (w : ℂ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity (circularCauchyPDF w)

theorem circularCauchyMeasure_def (w : ℂ) :
    circularCauchyMeasure w =
      (volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity (circularCauchyPDF w) := by rfl

/-- Möbius map `φ_α(z) = (z - α) / (z - conj α)` sending `ℍ` onto `𝔻` (line 421). -/
noncomputable def mobiusToDisc (α : ℍ) (z : ℂ) : ℂ :=
  (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ))

theorem mobiusToDisc_apply (α : ℍ) (z : ℂ) :
    mobiusToDisc α z = (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) := by rfl

@[simp]
theorem mobiusToDisc_eq_cayleyKernel (α : ℍ) (z : ℂ) :
    mobiusToDisc α z = cayleyKernel z α := by rfl

/-- Inverse Möbius map `φ_α⁻¹(w) = (α - conj(α) w) / (1 - w)` sending `𝔻` onto `ℍ` (line 423). -/
noncomputable def mobiusFromDisc (α : ℍ) (w : ℂ) : ℂ :=
  ((α : ℂ) - starRingEnd ℂ (α : ℂ) * w) / (1 - w)

@[simp]
theorem mobiusFromDisc_apply (α : ℍ) (w : ℂ) :
    mobiusFromDisc α w = ((α : ℂ) - starRingEnd ℂ (α : ℂ) * w) / (1 - w) := by rfl

theorem im_mobiusFromDisc (α : ℍ) {w : ℂ} (hw1 : w ≠ 1) :
    (mobiusFromDisc α w).im = α.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have hsub : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hns : Complex.normSq (1 - w) ≠ 0 := (Complex.normSq_pos.mpr hsub).ne'
  rw [mobiusFromDisc_apply, Complex.div_im, Complex.sq_norm w, Complex.sq_norm (1 - w)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    Complex.one_re, Complex.one_im]
  rw [div_sub_div_same, div_eq_div_iff hns hns]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- Lifted inverse Möbius bijection `φ_α⁻¹ : 𝔻 → ℍ` when `‖w‖ < 1`. -/
noncomputable def mobiusFromDiscUHP (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) : ℍ :=
  ⟨mobiusFromDisc α w, by
    have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
    have hw1 : w ≠ 1 := by
      intro h
      rw [h, norm_one] at hw_lt
      exact lt_irrefl _ hw_lt
    rw [im_mobiusFromDisc α hw1]
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm))
    exact div_pos (mul_pos α.im_pos h1) h2⟩

@[simp]
theorem coe_mobiusFromDiscUHP (α : ℍ) {w : ℂ} (hw : w ∈ openUnitDisc) :
    (mobiusFromDiscUHP α hw : ℂ) = mobiusFromDisc α w := by rfl

/-- Transformed real Cauchy observation `X_n = Re(φ_α⁻¹(exp(i X̃_n)))` from an angular observation
`X̃_n ∈ [0, 2π)` (line 427; note `φ_α⁻¹(exp(i x)) ∈ ℝ` for `exp(i x) ≠ 1`). -/
noncomputable def circularToRealObs (α : ℍ) (x : ℝ) : ℝ :=
  (mobiusFromDisc α (Complex.exp (Complex.I * (x : ℂ)))).re

@[simp]
theorem circularToRealObs_apply (α : ℍ) (x : ℝ) :
    circularToRealObs α x = (mobiusFromDisc α (Complex.exp (Complex.I * (x : ℂ)))).re := by rfl

/-- Raw circular one-step estimator `W_n = φ_α(Z_n)` (line 432). -/
noncomputable def circularOneStepEstimator {Ω : Type*} (α : ℍ) (U : Set ℂ) (f : ℂ → ℂ)
    (Xtilde : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  mobiusToDisc α (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω)

@[simp]
theorem circularOneStepEstimator_apply {Ω : Type*} (α : ℍ) (U : Set ℂ) (f : ℂ → ℂ)
    (Xtilde : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    circularOneStepEstimator α U f Xtilde n ω =
      mobiusToDisc α (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω) := by
  rfl

/-- UHP-clamped circular one-step estimator `Ŵ_n = φ_α(clamped Z_n)` applying
`TauCeti.closedUpperHalfPlaneModel.symm` (`z ↦ Re z + max(Im z, 0) i`) before `φ_α` so `Ŵ_n`
stays in `𝔻̄` and avoids the lower-half-plane pole `conj α` of `φ_α`. -/
noncomputable def clampedCircularOneStep {Ω : Type*} (α : ℍ) (U : Set ℂ) (f : ℂ → ℂ)
    (Xtilde : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  mobiusToDisc α
    (TauCeti.closedUpperHalfPlaneModel.symm
      (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω) : ℂ)

@[simp]
theorem clampedCircularOneStep_apply {Ω : Type*} (α : ℍ) (U : Set ℂ) (f : ℂ → ℂ)
    (Xtilde : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    clampedCircularOneStep α U f Xtilde n ω =
      mobiusToDisc α
        (TauCeti.closedUpperHalfPlaneModel.symm
          (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω) : ℂ) := by
  rfl

/-- Circular Bahadur KL infimum
`b̃(ε, w) = inf { K(P_w^cc | P_{w'}^cc) : w' ∈ 𝔻, ‖w - w'‖ > ε }` (line 448). -/
noncomputable def circularBahadurSlope (ε : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ⨅ (w' : ℂ) (_ : w' ∈ openUnitDisc) (_ : ε < ‖w - w'‖),
    InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w')

theorem circularBahadurSlope_def (ε : ℝ) (w : ℂ) :
    circularBahadurSlope ε w =
      ⨅ (w' : ℂ) (_ : w' ∈ openUnitDisc) (_ : ε < ‖w - w'‖),
        InformationTheory.klDiv (circularCauchyMeasure w) (circularCauchyMeasure w') := by rfl

end Papers.arxiv_2104_06112
