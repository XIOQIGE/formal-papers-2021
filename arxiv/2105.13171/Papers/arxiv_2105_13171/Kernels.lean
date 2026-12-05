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

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# BBC Kernels and Directional Gaussian Foundations for Elsey--Esedoglu Kernels

This module formalizes the Bonnetier--Bretin--Chambolle (BBC) kernels and the directional
Gaussian building blocks of the Elsey--Esedoglu (EE) kernel from Section 3.2 and Section 3.3.1
of Gavhale and Svadlenka (`arXiv:2105.13171`) under standard Lean axioms:

1. **Bonnetier--Bretin--Chambolle (BBC) kernel**: the Fourier-space Gaussian symbol
   `exp (-4 π² γ(ξ)²)`, its positivity, `[0, 1]`-boundedness, evenness, and `L¹` integrability
   for anisotropic norms, together with the exact 2D elliptic Gaussian kernel benchmark.
2. **Directional Gaussian `eeDirGaussian` (`g_{ν,ε}`)**: positivity, evenness, uniform radial
   Gaussian domination, exact unit integral over `ℝ^d`, uniform first-moment bound, and the exact
   first directional moment limit `(1 / 2) ∫ |⟪n, x⟫| g_{ν,ε}(x) dx → (√π)⁻¹ |⟪n, ν⟫|` as
   `ε → 0⁺`.

## Main declarations

* `Papers.«arxiv-2105.13171».bbcFourierSymbol`,
  `Papers.«arxiv-2105.13171».integrable_bbcFourierSymbol_of_isAnisotropicNorm`,
  `Papers.«arxiv-2105.13171».fourier_isotropicGaussian_eq_bbcFourierSymbol`,
  `Papers.«arxiv-2105.13171».bbcEllipticKernel`,
  `Papers.«arxiv-2105.13171».integral_bbcEllipticKernel_eq_one`,
  `Papers.«arxiv-2105.13171».fourier_bbcEllipticKernel_eq_bbcFourierSymbol`.
* `Papers.«arxiv-2105.13171».eeDirGaussian`,
  `Papers.«arxiv-2105.13171».eeDirGaussian_le_radial_gaussian`,
  `Papers.«arxiv-2105.13171».integrable_eeDirGaussian`,
  `Papers.«arxiv-2105.13171».integral_eeDirGaussian_eq_one`,
  `Papers.«arxiv-2105.13171».tendsto_firstMoment_eeDirGaussian`.

## Source correspondence

* Section 3.2 (Bonnetier--Bretin--Chambolle kernel and Elsey--Esedoglu directional Gaussian
  building block) and Section 3.3.1 (2D elliptic BBC kernel) of `arXiv:2105.13171`.

## Formalization notes

* None in this module (see `EEKernels.lean`, `EJZKernels.lean`, and
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13171

open MeasureTheory Set Filter Function
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Bonnetier--Bretin--Chambolle (BBC) kernel and 2D elliptic benchmark -/

section BBC

/-- The Fourier-domain Bonnetier--Bretin--Chambolle kernel symbol `exp (-4 π² γ(ξ)²)` associated
with an anisotropic surface tension `γ` on `ℝ^d`. -/
noncomputable def bbcFourierSymbol {d : ℕ} (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-4 * Real.pi ^ 2 * γ ξ ^ 2)

/-- Defining formula for `bbcFourierSymbol`. -/
theorem bbcFourierSymbol_def {d : ℕ} (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    bbcFourierSymbol γ ξ = Real.exp (-4 * Real.pi ^ 2 * γ ξ ^ 2) := rfl

/-- The BBC Fourier symbol is strictly positive everywhere. -/
theorem bbcFourierSymbol_pos {d : ℕ} (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 < bbcFourierSymbol γ ξ :=
  Real.exp_pos _

/-- The BBC Fourier symbol takes values at most `1`. -/
theorem bbcFourierSymbol_le_one {d : ℕ} (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : bbcFourierSymbol γ ξ ≤ 1 := by
  rw [bbcFourierSymbol_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg Real.pi, sq_nonneg (γ ξ)]

/-- The BBC Fourier symbol takes the value `1` at the origin whenever `γ 0 = 0`. -/
theorem bbcFourierSymbol_zero {d : ℕ} {γ : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : γ 0 = 0) :
    bbcFourierSymbol γ 0 = 1 := by
  simp [bbcFourierSymbol_def, h0]

/-- Evenness of `γ` implies evenness of the BBC Fourier symbol. -/
theorem bbcFourierSymbol_neg {d : ℕ} {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ : ∀ ξ, γ (-ξ) = γ ξ) (ξ : EuclideanSpace ℝ (Fin d)) :
    bbcFourierSymbol γ (-ξ) = bbcFourierSymbol γ ξ := by
  simp [bbcFourierSymbol_def, hγ ξ]

/-- Integrability of the isotropic quadratic Gaussian `exp (-b ‖x‖²)` on a finite-dimensional
real inner product space (`0 < b`). -/
theorem integrable_exp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : Integrable
      (fun x : E ↦ Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : E), x⟫_ℝ)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0 0
  have hre := Complex.reCLM.integrable_comp hc
  refine hre.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The BBC Fourier symbol is `L¹`-integrable whenever `γ` is measurable and bounded below by a
positive multiple of the Euclidean norm. -/
theorem integrable_bbcFourierSymbol_of_bound {d : ℕ} {γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγm : AEMeasurable γ volume) {c : ℝ} (hc : 0 < c) (hbound : ∀ ξ, c * ‖ξ‖ ≤ γ ξ) :
    Integrable (bbcFourierSymbol γ) volume := by
  have hdom : Integrable (fun ξ : Euc d ↦ Real.exp (-(4 * Real.pi ^ 2 * c ^ 2) * ‖ξ‖ ^ 2))
      volume :=
    integrable_exp_neg_mul_norm_sq (by positivity)
  have hmeas : AEStronglyMeasurable (bbcFourierSymbol γ) volume :=
    ((hγm.pow_const 2).const_mul (-4 * Real.pi ^ 2)).exp.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (bbcFourierSymbol_pos γ ξ).le, bbcFourierSymbol_def, Real.exp_le_exp]
  have hsq : (c * ‖ξ‖) ^ 2 ≤ γ ξ ^ 2 := by
    have hnonneg : 0 ≤ c * ‖ξ‖ := mul_nonneg hc.le (norm_nonneg ξ)
    nlinarith [hbound ξ]
  nlinarith [sq_nonneg Real.pi]

/-- Every finite-dimensional anisotropic norm `γ` yields an `L¹`-integrable BBC Fourier symbol. -/
theorem integrable_bbcFourierSymbol_of_isAnisotropicNorm {d : ℕ}
    {γ : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : HypersurfaceRigidity.IsAnisotropicNorm γ) :
    Integrable (bbcFourierSymbol γ) volume := by
  obtain ⟨c, _, hc, _, hbounds⟩ := hγ.exists_bounds
  exact integrable_bbcFourierSymbol_of_bound hγ.continuous.aemeasurable hc fun ξ ↦ (hbounds ξ).1

/-- The Fourier transform of the isotropic standard Gaussian `(4 π)^(-d/2) exp (-‖x‖² / 4)` is
the isotropic BBC Fourier symbol `bbcFourierSymbol norm`. -/
theorem fourier_isotropicGaussian_eq_bbcFourierSymbol {d : ℕ}
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (((4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) : ℝ) : ℂ)) ξ =
      (bbcFourierSymbol norm ξ : ℂ) := by
  have hfn : ∀ x : Euc d,
      (((4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4) : ℝ) : ℂ) =
        (((4 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-(1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2) := fun x ↦ by
    rw [Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hfg := fourier_gaussian_innerProductSpace (V := Euc d) (b := (1 / 4 : ℂ)) (by norm_num) ξ
  rw [Real.fourier_eq] at hfg ⊢
  simp_rw [hfn, Circle.smul_def, smul_eq_mul,
    mul_left_comm _ (((4 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ), integral_const_mul]
  simp_rw [Circle.smul_def, smul_eq_mul] at hfg
  rw [hfg, finrank_euclideanSpace_fin, bbcFourierSymbol_def, Complex.ofReal_exp]
  have hbase : ((Real.pi : ℂ) / (1 / 4 : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by
    push_cast; field_simp
  have hc1 : (((4 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-(d : ℂ) / 2) := by
    rw [Complex.ofReal_cpow (by positivity)]
    congr 1; push_cast; ring
  have hc2 : ((4 * Real.pi : ℝ) : ℂ) ^ ((d : ℂ) / 2) =
      ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ ((d : ℂ) / 2) := by rw [hbase]
  rw [hc1, ← hc2, ← mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
    show (-(d : ℂ) / 2) + (d : ℂ) / 2 = 0 by ring, Complex.cpow_zero, one_mul]
  congr 1; push_cast; field_simp

/-- The explicit 2D elliptic BBC kernel with semi-axes `a, b > 0`:
`(4 π a b)⁻¹ exp (-x₀² / (4 a²) - x₁² / (4 b²))`. -/
noncomputable def bbcEllipticKernel (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * Real.pi * a * b)⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2))

/-- Defining formula for `bbcEllipticKernel`. -/
theorem bbcEllipticKernel_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bbcEllipticKernel a b x =
      (4 * Real.pi * a * b)⁻¹ *
        Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2)) := rfl

/-- Positivity of the 2D elliptic BBC kernel when `a > 0` and `b > 0`. -/
theorem bbcEllipticKernel_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < bbcEllipticKernel a b x := by
  rw [bbcEllipticKernel_def]
  positivity

private noncomputable def euc2MeasEquivProd : Euc 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euc2MeasEquivProd :
    MeasurePreserving euc2MeasEquivProd volume (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

private lemma integral_euc2_eq_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → ℝ → F) :
    (∫ x : Euc 2, f (x 0) (x 1)) = ∫ p : ℝ × ℝ, f p.1 p.2 ∂(volume.prod volume) := by
  have heq : (fun x : Euc 2 ↦ f (x 0) (x 1)) =
      (fun p : ℝ × ℝ ↦ f p.1 p.2) ∘ euc2MeasEquivProd := by
    ext x; simp [euc2MeasEquivProd]
  rw [heq]
  exact measurePreserving_euc2MeasEquivProd.integral_comp' (fun p : ℝ × ℝ ↦ f p.1 p.2)

/-- Integrability of the 2D elliptic BBC kernel for `a > 0` and `b > 0`. -/
theorem integrable_bbcEllipticKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (bbcEllipticKernel a b) volume := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (4 * Real.pi * a * b)⁻¹ *
        (Real.exp (-(4 * a ^ 2)⁻¹ * p.1 ^ 2) * Real.exp (-(4 * b ^ 2)⁻¹ * p.2 ^ 2)))
      (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))).const_mul _
  have hcomp := (measurePreserving_euc2MeasEquivProd.integrable_comp_emb
    euc2MeasEquivProd.measurableEmbedding).mpr hprod
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, euc2MeasEquivProd, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply,
    bbcEllipticKernel_def, ← Real.exp_add]
  change (4 * Real.pi * a * b)⁻¹ *
      Real.exp (-(4 * a ^ 2)⁻¹ * (x 0) ^ 2 + -(4 * b ^ 2)⁻¹ * (x 1) ^ 2) =
    (4 * Real.pi * a * b)⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2))
  congr 2; ring

/-- The 2D elliptic BBC kernel has unit total mass for `a > 0` and `b > 0`. -/
theorem integral_bbcEllipticKernel_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin 2), bbcEllipticKernel a b x = 1 := by
  have hfn : ∀ x : Euc 2, bbcEllipticKernel a b x = (4 * Real.pi * a * b)⁻¹ *
      (Real.exp (-(4 * a ^ 2)⁻¹ * (x 0) ^ 2) * Real.exp (-(4 * b ^ 2)⁻¹ * (x 1) ^ 2)) := by
    intro x; simp only [bbcEllipticKernel_def, ← Real.exp_add]; congr 2; ring
  simp_rw [hfn, integral_const_mul]
  rw [integral_euc2_eq_prod (fun s t ↦ Real.exp (-(4 * a ^ 2)⁻¹ * s ^ 2) *
      Real.exp (-(4 * b ^ 2)⁻¹ * t ^ 2)),
    integral_prod_mul (f := fun s ↦ Real.exp (-(4 * a ^ 2)⁻¹ * s ^ 2))
      (g := fun t ↦ Real.exp (-(4 * b ^ 2)⁻¹ * t ^ 2)),
    integral_gaussian, integral_gaussian]
  have hs1 : √(Real.pi / (4 * a ^ 2)⁻¹) = 2 * √Real.pi * a := by
    rw [div_inv_eq_mul, mul_comm Real.pi, Real.sqrt_mul (by positivity),
      show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hs2 : √(Real.pi / (4 * b ^ 2)⁻¹) = 2 * √Real.pi * b := by
    rw [div_inv_eq_mul, mul_comm Real.pi, Real.sqrt_mul (by positivity),
      show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [hs1, hs2]
  have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc (4 * Real.pi * a * b)⁻¹ * (2 * √Real.pi * a * (2 * √Real.pi * b))
      = (4 * Real.pi * a * b)⁻¹ * (4 * (√Real.pi * √Real.pi) * a * b) := by ring
    _ = (4 * Real.pi * a * b)⁻¹ * (4 * Real.pi * a * b) := by rw [hpi]
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Exact Fourier transform of the 2D elliptic BBC kernel: it equals the BBC Fourier symbol for the
elliptic norm `γ(ξ) = √((a ξ₀)² + (b ξ₁)²)`. -/
theorem fourier_bbcEllipticKernel_eq_bbcFourierSymbol {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (bbcEllipticKernel a b x : ℂ)) ξ =
      (bbcFourierSymbol (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt ((a * v 0) ^ 2 + (b * v 1) ^ 2)) ξ : ℂ) := by
  have hinner (x : Euc 2) : ⟪x, ξ⟫_ℝ = x 0 * ξ 0 + x 1 * ξ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hint_prod (x : Euc 2) :
      Real.fourierChar (-⟪x, ξ⟫_ℝ) • (bbcEllipticKernel a b x : ℂ) =
        ((4 * Real.pi * a * b : ℝ)⁻¹ : ℂ) *
          ((Complex.exp (Complex.I * (-2 * Real.pi * ξ 0 : ℂ) * (x 0 : ℂ)) *
              Complex.exp (-((4 * a ^ 2)⁻¹ : ℂ) * (x 0 : ℂ) ^ 2)) *
            (Complex.exp (Complex.I * (-2 * Real.pi * ξ 1 : ℂ) * (x 1 : ℂ)) *
              Complex.exp (-((4 * b ^ 2)⁻¹ : ℂ) * (x 1 : ℂ) ^ 2))) := by
    rw [Circle.smul_def, Real.fourierChar_apply, hinner, bbcEllipticKernel_def, smul_eq_mul,
      Complex.ofReal_mul (4 * Real.pi * a * b)⁻¹, Complex.ofReal_inv, Complex.ofReal_exp,
      ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    congr 2; push_cast; field_simp [ha_c, hb_c]; ring
  rw [Real.fourier_eq]
  simp_rw [hint_prod, integral_const_mul]
  have ha_re : 0 < (((4 * a ^ 2)⁻¹ : ℂ)).re := by
    have heq : (((4 * a ^ 2)⁻¹ : ℂ)) = (((4 * a ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_re]; positivity
  have hb_re : 0 < (((4 * b ^ 2)⁻¹ : ℂ)).re := by
    have heq : (((4 * b ^ 2)⁻¹ : ℂ)) = (((4 * b ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_re]; positivity
  rw [integral_euc2_eq_prod (fun s t : ℝ ↦
      (Complex.exp (Complex.I * (-2 * Real.pi * ξ 0 : ℂ) * (s : ℂ)) *
          Complex.exp (-((4 * a ^ 2)⁻¹ : ℂ) * (s : ℂ) ^ 2)) *
        (Complex.exp (Complex.I * (-2 * Real.pi * ξ 1 : ℂ) * (t : ℂ)) *
          Complex.exp (-((4 * b ^ 2)⁻¹ : ℂ) * (t : ℂ) ^ 2))),
    integral_prod_mul
      (f := fun s : ℝ ↦ Complex.exp (Complex.I * (-2 * Real.pi * ξ 0 : ℂ) * (s : ℂ)) *
        Complex.exp (-((4 * a ^ 2)⁻¹ : ℂ) * (s : ℂ) ^ 2))
      (g := fun t : ℝ ↦ Complex.exp (Complex.I * (-2 * Real.pi * ξ 1 : ℂ) * (t : ℂ)) *
        Complex.exp (-((4 * b ^ 2)⁻¹ : ℂ) * (t : ℂ) ^ 2)),
    fourierIntegral_gaussian ha_re, fourierIntegral_gaussian hb_re]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc1 : ((Real.pi : ℂ) / ((4 * a ^ 2)⁻¹ : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * √Real.pi * a : ℝ) : ℂ) := by
    have ha_eq : ((Real.pi : ℂ) / ((4 * a ^ 2)⁻¹ : ℂ)) = ((Real.pi / (4 * a ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [ha_eq, hhalf, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_inj,
      ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm Real.pi, Real.sqrt_mul (by positivity),
      show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hc2 : ((Real.pi : ℂ) / ((4 * b ^ 2)⁻¹ : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * √Real.pi * b : ℝ) : ℂ) := by
    have hb_eq : ((Real.pi : ℂ) / ((4 * b ^ 2)⁻¹ : ℂ)) = ((Real.pi / (4 * b ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hb_eq, hhalf, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_inj,
      ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm Real.pi, Real.sqrt_mul (by positivity),
      show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [hc1, hc2, bbcFourierSymbol_def, Real.sq_sqrt (by positivity), Complex.ofReal_exp]
  have hpi : (√Real.pi : ℂ) * √Real.pi = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  calc ((4 * Real.pi * a * b : ℝ)⁻¹ : ℂ) *
        (((2 * √Real.pi * a : ℝ) : ℂ) *
            Complex.exp (-(-2 * Real.pi * ξ 0) ^ 2 / (4 * ((4 * a ^ 2)⁻¹ : ℂ))) *
          (((2 * √Real.pi * b : ℝ) : ℂ) *
            Complex.exp (-(-2 * Real.pi * ξ 1) ^ 2 / (4 * ((4 * b ^ 2)⁻¹ : ℂ)))))
      = (((4 * Real.pi * a * b : ℝ)⁻¹ : ℂ) * (4 * ((√Real.pi : ℂ) * √Real.pi) * a * b)) *
          (Complex.exp (-(-2 * Real.pi * ξ 0) ^ 2 / (4 * ((4 * a ^ 2)⁻¹ : ℂ))) *
            Complex.exp (-(-2 * Real.pi * ξ 1) ^ 2 / (4 * ((4 * b ^ 2)⁻¹ : ℂ)))) := by
        push_cast; ring
    _ = 1 * Complex.exp (((-4 * Real.pi ^ 2 * ((a * ξ 0) ^ 2 + (b * ξ 1) ^ 2) : ℝ) : ℂ)) := by
        have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        rw [hpi, ← Complex.exp_add]
        congr 1
        · push_cast; field_simp [ha_c, hb_c, hpi_c]
        · congr 1; push_cast; field_simp [ha_c, hb_c]; ring
    _ = Complex.exp (((-4 * Real.pi ^ 2 * ((a * ξ 0) ^ 2 + (b * ξ 1) ^ 2) : ℝ) : ℂ)) :=
        one_mul _

end BBC

/-! ### Section 2: Elsey--Esedoglu (EE) kernel, 2D inverse cosine transform, and mobility -/

section EE

/-- The anisotropic directional Gaussian `g_{ν,ε}` smoothed along normal direction `ν` with
width parameter `ε`. -/
noncomputable def eeDirGaussian {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-⟪x, ν⟫_ℝ ^ 2 / 4) *
    ε ^ (-((d : ℝ) - 1)) * Real.exp ((⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2))

/-- Defining formula for `eeDirGaussian`. -/
theorem eeDirGaussian_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eeDirGaussian ν ε x =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-⟪x, ν⟫_ℝ ^ 2 / 4) *
        ε ^ (-((d : ℝ) - 1)) * Real.exp ((⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2)) := rfl

/-- Positivity of `eeDirGaussian` for `ε > 0`. -/
theorem eeDirGaussian_pos {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < eeDirGaussian ν ε x := by
  rw [eeDirGaussian_def]
  positivity

/-- Evenness of `eeDirGaussian` in the spatial argument `x`. -/
theorem eeDirGaussian_neg {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eeDirGaussian ν ε (-x) = eeDirGaussian ν ε x := by
  simp [eeDirGaussian_def]

/-- Evenness of `eeDirGaussian` in the normal direction `ν`. -/
theorem eeDirGaussian_neg_dir {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eeDirGaussian (-ν) ε x = eeDirGaussian ν ε x := by
  simp [eeDirGaussian_def]

/-- Uniform radial Gaussian domination for `eeDirGaussian ν ε x` over all unit directions `ν`. -/
theorem eeDirGaussian_le_radial_gaussian {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    eeDirGaussian ν ε x ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
        Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2))) := by
  rw [eeDirGaussian_def]
  have hcs : ⟪x, ν⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ⟪x, ν⟫_ℝ ^ 2 ≤ (‖x‖ * ‖ν‖) ^ 2 :=
          sq_le_sq.mpr (by
            simpa [Real.norm_eq_abs, abs_mul, abs_norm] using abs_real_inner_le_norm x ν)
      _ = ‖x‖ ^ 2 := by rw [hν, mul_one]
  have hexp : -⟪x, ν⟫_ℝ ^ 2 / 4 + (⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2) ≤
      -‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)) := by
    rcases le_or_gt ε 1 with hε1 | hε1
    · have hm : max 1 (ε ^ 2) = 1 := max_eq_left (by nlinarith)
      have hnonpos : ⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2 ≤ 0 := sub_nonpos.mpr hcs
      have hdiv : (⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2) ≤ (⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 4 * ε ^ 2 ≤ 4 := by nlinarith
        nlinarith
      rw [hm, mul_one]; linarith
    · have hm : max 1 (ε ^ 2) = ε ^ 2 := max_eq_right (by nlinarith)
      have hdiv : -⟪x, ν⟫_ℝ ^ 2 / 4 ≤ -⟪x, ν⟫_ℝ ^ 2 / (4 * ε ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 4 ≤ 4 * ε ^ 2 := by nlinarith
        nlinarith [sq_nonneg ⟪x, ν⟫_ℝ]
      have hcomb : -⟪x, ν⟫_ℝ ^ 2 / (4 * ε ^ 2) + (⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2) =
          -‖x‖ ^ 2 / (4 * ε ^ 2) := by ring
      rw [hm]; linarith [hdiv, hcomb]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-⟪x, ν⟫_ℝ ^ 2 / 4) *
        ε ^ (-((d : ℝ) - 1)) * Real.exp ((⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2))
      = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-⟪x, ν⟫_ℝ ^ 2 / 4 + (⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2)) := by
        rw [Real.exp_add]; ring
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2))) := by
        gcongr

private lemma one_le_of_norm_eq_one {d : ℕ} {ν : Euc d} (hν : ‖ν‖ = 1) : 1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  have hzero : ν = 0 := Subsingleton.elim ν 0
  simp [hzero] at hν

private lemma eeDirGaussian_slice_factor {d : ℕ} {ν : Euc d} (hν : ‖ν‖ = 1) (ε : ℝ)
    (y : (ℝ ∙ ν)ᗮ) (t : ℝ) :
    eeDirGaussian ν ε ((y : Euc d) + t • ν) =
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)) *
        ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2))) := by
  have hd1 : 1 ≤ d := one_le_of_norm_eq_one hν
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd1, Nat.cast_one]; ring
  have hpow : (4 * Real.pi) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; linarith
  have hinner : ⟪(y : Euc d) + t • ν, ν⟫_ℝ = t := by
    rw [real_inner_comm, TauCeti.inner_add_smul ν hν y t]
  have hnorm : ‖(y : Euc d) + t • ν‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 :=
    TauCeti.norm_add_smul_sq ν hν y t
  rw [eeDirGaussian_def, hinner, hnorm, hpow]
  have hsub : t ^ 2 - (‖y‖ ^ 2 + t ^ 2) = -‖y‖ ^ 2 := by ring
  rw [hsub]
  ring

/-- Dimension of the orthogonal complement `(ℝ ∙ ν)ᗮ` of a unit vector `ν ∈ ℝ^d`. -/
theorem finrank_orth_unit {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    Module.finrank ℝ (ℝ ∙ ν)ᗮ = d - 1 := by
  have hν0 : ν ≠ 0 := by intro h0; simp [h0] at hν
  have h := (ℝ ∙ ν).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hν0, finrank_euclideanSpace_fin] at h
  omega

/-- Integrability of `eeDirGaussian ν ε` on `ℝ^d` for `‖ν‖ = 1` and `ε > 0`. -/
theorem integrable_eeDirGaussian {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (eeDirGaussian ν ε) volume := by
  have hdom : Integrable (fun x : Euc d ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
      Real.exp (-((4 * max 1 (ε ^ 2))⁻¹) * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (by positivity)).const_mul _
  have hcont : Continuous (eeDirGaussian ν ε) := by
    rw [show eeDirGaussian ν ε = fun x ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-⟪x, ν⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
        Real.exp ((⟪x, ν⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2)) from rfl]
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (eeDirGaussian_pos ν hε x).le]
  refine (eeDirGaussian_le_radial_gaussian hν hε x).trans_eq ?_
  congr 1; congr 1; ring

/-- The directional Gaussian `eeDirGaussian ν ε` has unit integral over `ℝ^d` when `‖ν‖ = 1` and
`ε > 0`. -/
theorem integral_eeDirGaussian_eq_one {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin d), eeDirGaussian ν ε x = 1 := by
  have hd1 : 1 ≤ d := one_le_of_norm_eq_one hν
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv ν hν
  rw [← hmp.integral_comp (TauCeti.orthogonalLineEquiv ν hν).toHomeomorph.measurableEmbedding
    (eeDirGaussian ν ε)]
  have hcomp_eq : ∀ p : (ℝ ∙ ν)ᗮ × ℝ,
      eeDirGaussian ν ε (TauCeti.orthogonalLineEquiv ν hν p) =
        ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2))) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)) := fun p ↦ by
    rw [← Prod.eta (p := p), TauCeti.orthogonalLineEquiv_apply, eeDirGaussian_slice_factor hν ε]
    ring
  simp_rw [hcomp_eq]
  rw [integral_prod_mul (f := fun y : (ℝ ∙ ν)ᗮ ↦ (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
      ε ^ (-((d : ℝ) - 1)) * Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)))
    (g := fun t : ℝ ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4))]
  have htrans : ∫ y : (ℝ ∙ ν)ᗮ, (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
      ε ^ (-((d : ℝ) - 1)) * Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)) = 1 := by
    rw [integral_const_mul]
    have hexp : ∫ y : (ℝ ∙ ν)ᗮ, Real.exp (-(4 * ε ^ 2)⁻¹ * ‖y‖ ^ 2) =
        (4 * Real.pi * ε ^ 2) ^ ((Module.finrank ℝ (ℝ ∙ ν)ᗮ : ℝ) / 2) := by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
      congr 1; field_simp
    have heq : (fun y : (ℝ ∙ ν)ᗮ ↦ Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2))) =
        fun y ↦ Real.exp (-(4 * ε ^ 2)⁻¹ * ‖y‖ ^ 2) := by
      ext y; congr 1; ring
    rw [heq, hexp, finrank_orth_unit hν]
    have hmul : (4 * Real.pi * ε ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) =
        (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) * ε ^ ((d : ℝ) - 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε 2,
        ← Real.rpow_mul hε.le, hcast]
      congr 1; ring_nf
    rw [hmul]
    calc (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
          ((4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) * ε ^ ((d : ℝ) - 1))
        = ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
              (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2)) *
            (ε ^ (-((d : ℝ) - 1)) * ε ^ ((d : ℝ) - 1)) := by ring
      _ = 1 * 1 := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add hε, neg_add_cancel,
            neg_add_cancel, Real.rpow_zero, Real.rpow_zero]
      _ = 1 := mul_one 1
  have hlong : ∫ t : ℝ, (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4) = 1 := by
    rw [integral_const_mul]
    have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) = fun t ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      ext t; congr 1; ring
    rw [heq, integral_gaussian]
    have h4pi : √(Real.pi / (1 / 4 : ℝ)) = (4 * Real.pi) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; ring
    rw [h4pi, ← Real.rpow_add (by positivity)]
    norm_num
  rw [htrans, hlong, mul_one]

private lemma integrable_exp_neg_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : E ↦ Real.exp (-‖w‖ ^ 2 / a)) volume := by
  have heq : (fun w : E ↦ Real.exp (-‖w‖ ^ 2 / a)) =
      fun w ↦ Real.exp (-a⁻¹ * ‖w‖ ^ 2) := by ext w; congr 1; ring
  rw [heq]; exact integrable_exp_neg_mul_norm_sq (inv_pos.mpr ha)

private lemma norm_mul_exp_neg_quarter_le {E : Type*} [NormedAddCommGroup E] (w : E) :
    ‖w‖ * Real.exp (-‖w‖ ^ 2 / 4) ≤
      (16 * Real.exp (1 / 8 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) := by
  have hb := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (a := (1 / 8 : ℝ)) (r := ‖w‖) (by norm_num) 1
  norm_num at hb
  have hb' : (1 + ‖w‖) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) ≤ 16 * Real.exp (1 / 8 : ℝ) := by
    simpa only [neg_mul] using hb
  have hsplit : Real.exp (-‖w‖ ^ 2 / 4) =
      Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : ‖w‖ ≤ (1 + ‖w‖) := by linarith
  calc ‖w‖ * Real.exp (-‖w‖ ^ 2 / 4)
      ≤ (1 + ‖w‖) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) *
          Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) := by rw [hsplit, ← mul_assoc]; gcongr
    _ ≤ (16 * Real.exp (1 / 8 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) := by gcongr

private lemma integrable_norm_mul_exp_neg_quarter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (fun w : E ↦ ‖w‖ * Real.exp (-‖w‖ ^ 2 / 4)) volume := by
  have hdom : Integrable (fun w : E ↦ (16 * Real.exp (1 / 8 : ℝ)) *
      Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (by norm_num)).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (Real.exp_pos _).le)]
  exact norm_mul_exp_neg_quarter_le w

/-- Integrability of `‖w‖ exp (-‖w‖² / a)` on a finite-dimensional real inner product space
(`0 < a`). -/
theorem integrable_norm_mul_exp_neg_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : E ↦ ‖w‖ * Real.exp (-‖w‖ ^ 2 / a)) volume := by
  let s : ℝ := Real.sqrt (a / 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = a / 4 := Real.sq_sqrt (by positivity)
  have hcomp := (integrable_norm_mul_exp_neg_quarter (E := E)).comp_smul (inv_ne_zero hs_pos.ne')
  refine (hcomp.const_mul s).congr (Eventually.of_forall fun w ↦ ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow, ← mul_assoc,
    mul_inv_cancel₀ hs_pos.ne', one_mul]
  congr 2; rw [inv_pow, hs_sq]; field_simp

private lemma integral_abs_mul_exp_neg_quarter :
    ∫ t : ℝ, |t| * Real.exp (-t ^ 2 / 4) = 4 := by
  have hint : Integrable (fun t : ℝ ↦ |t| * Real.exp (-t ^ 2 / 4)) volume := by
    simpa [Real.norm_eq_abs] using (integrable_norm_mul_exp_neg_quarter (E := ℝ))
  have hsplit := integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hint
  have heven : ∫ t in (Set.Ioi (0 : ℝ))ᶜ, |t| * Real.exp (-t ^ 2 / 4) =
      ∫ t in Set.Ioi (0 : ℝ), |t| * Real.exp (-t ^ 2 / 4) := by
    rw [compl_Ioi, show Set.Iic (0 : ℝ) = Set.Iic (-0) from by simp,
      ← integral_comp_neg_Ioi (0 : ℝ) (fun t ↦ |t| * Real.exp (-t ^ 2 / 4))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  have hpos : ∫ t in Set.Ioi (0 : ℝ), |t| * Real.exp (-t ^ 2 / 4) = 2 := by
    have heq : Set.EqOn (fun t : ℝ ↦ |t| * Real.exp (-t ^ 2 / 4))
        (fun t : ℝ ↦ t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hc := integral_mul_cexp_neg_mul_sq (b := (1 / 4 : ℂ)) (by norm_num)
    have hre := congrArg Complex.re hc
    have hleft : (∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * Complex.exp (-(1 / 4 : ℂ) * (r : ℂ) ^ 2)).re =
        ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        ((integrable_mul_cexp_neg_mul_sq (b := (1 / 4 : ℂ)) (by norm_num)).integrableOn)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [show -(1 / 4 : ℂ) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) from by push_cast; rfl,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [hleft] at hre
    norm_num at hre
    simpa only [neg_mul] using hre
  linarith

private lemma integrable_eeSliceProd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : V × ℝ ↦ (‖p.1‖ + |p.2|) *
      (Real.exp (-‖p.1‖ ^ 2 / a) * Real.exp (-p.2 ^ 2 / 4))) (volume.prod volume) := by
  have h1 : Integrable (fun w : V ↦ ‖w‖ * Real.exp (-‖w‖ ^ 2 / a)) volume :=
    integrable_norm_mul_exp_neg_div ha
  have h2 : Integrable (fun w : V ↦ Real.exp (-‖w‖ ^ 2 / a)) volume :=
    integrable_exp_neg_div ha
  have h3 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) volume := by
    simpa [Real.norm_eq_abs] using integrable_exp_neg_div (E := ℝ) (by norm_num)
  have h4 : Integrable (fun t : ℝ ↦ |t| * Real.exp (-t ^ 2 / 4)) volume := by
    simpa [Real.norm_eq_abs] using integrable_norm_mul_exp_neg_quarter (E := ℝ)
  refine ((h1.mul_prod h3).add (h2.mul_prod h4)).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma abs_inner_add_smul_le {d : ℕ} {ν : Euc d} (hν : ‖ν‖ = 1) (n : Euc d)
    {ε : ℝ} (hε : 0 < ε) (w : (ℝ ∙ ν)ᗮ) (t : ℝ) :
    |ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ| ≤ max ε 1 * ‖n‖ * (‖w‖ + |t|) := by
  have hw_norm : ‖(w : Euc d)‖ = ‖w‖ := rfl
  calc |ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ|
      ≤ |ε * ⟪n, (w : Euc d)⟫_ℝ| + |t * ⟪n, ν⟫_ℝ| := abs_add_le _ _
    _ ≤ ε * (‖n‖ * ‖(w : Euc d)‖) + |t| * (‖n‖ * ‖ν‖) := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm n (w : Euc d)) hε.le)
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm n ν) (abs_nonneg _))
    _ ≤ max ε 1 * ‖n‖ * ‖w‖ + max ε 1 * ‖n‖ * |t| := by
        rw [hν, mul_one, hw_norm]
        refine add_le_add ?_ ?_
        · calc ε * (‖n‖ * ‖w‖) = ε * ‖n‖ * ‖w‖ := by ring
            _ ≤ max ε 1 * ‖n‖ * ‖w‖ := by gcongr; exact le_max_left ε 1
        · have h1 : (1 : ℝ) ≤ max ε 1 := le_max_right _ _
          calc |t| * ‖n‖ = 1 * ‖n‖ * |t| := by ring
            _ ≤ max ε 1 * ‖n‖ * |t| := by gcongr
    _ = max ε 1 * ‖n‖ * (‖w‖ + |t|) := by ring

private lemma firstMoment_eeDirGaussian_eq_rescaled {d : ℕ} {ν : Euc d} (hν : ‖ν‖ = 1)
    (n : Euc d) {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) * ∫ x : Euc d, |⟪n, x⟫_ℝ| * eeDirGaussian ν ε x =
      (1 / 2 : ℝ) * ∫ p : (ℝ ∙ ν)ᗮ × ℝ, |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4))) := by
  have hd1 : 1 ≤ d := one_le_of_norm_eq_one hν
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv ν hν
  rw [← hmp.integral_comp (TauCeti.orthogonalLineEquiv ν hν).toHomeomorph.measurableEmbedding
    (fun x : Euc d ↦ |⟪n, x⟫_ℝ| * eeDirGaussian ν ε x)]
  have hcomp_eq : ∀ p : (ℝ ∙ ν)ᗮ × ℝ,
      (fun x : Euc d ↦ |⟪n, x⟫_ℝ| * eeDirGaussian ν ε x) (TauCeti.orthogonalLineEquiv ν hν p) =
        |⟪n, (p.1 : Euc d) + p.2 • ν⟫_ℝ| *
          (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)) *
            ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2)))) := fun p ↦ by
    dsimp only
    rw [← Prod.eta (p := p), TauCeti.orthogonalLineEquiv_apply, eeDirGaussian_slice_factor hν ε]
  simp_rw [hcomp_eq]
  have hpow : (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), hcast]; congr 1; ring
  have hprod_int : Integrable (fun p : (ℝ ∙ ν)ᗮ × ℝ ↦
      |⟪n, (p.1 : Euc d) + p.2 • ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2))))) (volume.prod volume) := by
    have hdom := (integrable_eeSliceProd (V := (ℝ ∙ ν)ᗮ) (a := 4 * ε ^ 2) (by positivity)).const_mul
      (‖n‖ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)))
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : |⟪n, (p.1 : Euc d) + p.2 • ν⟫_ℝ| ≤ ‖n‖ * (‖p.1‖ + |p.2|) := by
      have h1 := abs_inner_add_smul_le hν n one_pos p.1 p.2
      rw [max_self, one_mul, one_mul] at h1
      rwa [inner_add_right, real_inner_smul_right]
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
    calc ‖n‖ * (‖p.1‖ + |p.2|) *
          (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)) *
            ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2))))
        = ‖n‖ * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2))) *
            ε ^ (-((d : ℝ) - 1)) *
            ((‖p.1‖ + |p.2|) * (Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2)) * Real.exp (-p.2 ^ 2 / 4))) :=
          by ring
      _ = _ := by rw [hpow]
  congr 1
  rw [integral_prod_symm _ hprod_int]
  have houter : ∀ t : ℝ,
      ∫ y : (ℝ ∙ ν)ᗮ, |⟪n, (y : Euc d) + t • ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)))) =
      ∫ w : (ℝ ∙ ν)ᗮ, |ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖w‖ ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4))) := by
    intro t
    have hsc := Measure.integral_comp_smul (μ := (volume : Measure (ℝ ∙ ν)ᗮ))
      (fun y : (ℝ ∙ ν)ᗮ ↦ |⟪n, (y : Euc d) + t • ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2))))) ε
    rw [finrank_orth_unit hν, smul_eq_mul, abs_inv, abs_of_pos (pow_pos hε _)] at hsc
    have hleft := congrArg (fun z : ℝ ↦ ε ^ (d - 1) * z) hsc
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul] at hleft
    rw [← hleft, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have hnorm_w : -‖ε • w‖ ^ 2 / (4 * ε ^ 2) = -‖w‖ ^ 2 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow]; field_simp [hε.ne']
    have hinner_w : ⟪n, ((ε • w : (ℝ ∙ ν)ᗮ) : Euc d) + t • ν⟫_ℝ =
        ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ := by
      simp [inner_add_right, real_inner_smul_right]
    have hepsp : ε ^ (d - 1 : ℕ) * ε ^ (-((d : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_natCast, ← hcast, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    dsimp only
    rw [hinner_w, hnorm_w]
    calc ε ^ (d - 1) * (|ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ| *
          (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)) *
            ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp (-‖w‖ ^ 2 / 4))))
        = (ε ^ (d - 1) * ε ^ (-((d : ℝ) - 1))) *
            (|ε * ⟪n, (w : Euc d)⟫_ℝ + t * ⟪n, ν⟫_ℝ| *
              (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖w‖ ^ 2 / 4)) *
                ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)))) := by ring
      _ = _ := by rw [hepsp, one_mul]
  simp_rw [houter]
  have hprod_lim : Integrable (fun p : (ℝ ∙ ν)ᗮ × ℝ ↦
      |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ| *
        (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4))))
      (volume.prod volume) := by
    have hdom := (integrable_eeSliceProd (V := (ℝ ∙ ν)ᗮ) (a := 4) (by norm_num)).const_mul
      (max ε 1 * ‖n‖ * (4 * Real.pi) ^ (-(d : ℝ) / 2))
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (abs_inner_add_smul_le hν n hε p.1 p.2)
      (by positivity)).trans_eq ?_
    calc max ε 1 * ‖n‖ * (‖p.1‖ + |p.2|) *
          (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
            ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)))
        = max ε 1 * ‖n‖ * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2))) *
            ((‖p.1‖ + |p.2|) * (Real.exp (-‖p.1‖ ^ 2 / 4) * Real.exp (-p.2 ^ 2 / 4))) := by ring
      _ = _ := by rw [hpow]
  rw [← integral_prod_symm _ hprod_lim]
  rfl

/-- Uniform-in-`ε` (`0 < ε ≤ 1`) bound on the first directional moment of `eeDirGaussian`. -/
theorem exists_bound_firstMoment_eeDirGaussian (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν n : EuclideanSpace ℝ (Fin d)}, ‖ν‖ = 1 →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        |(1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |⟪n, x⟫_ℝ| * eeDirGaussian ν ε x| ≤
          C * ‖n‖ := by
  let Cw : ℝ := 16 * Real.exp (1 / 8 : ℝ) * (8 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2)
  let C : ℝ := (1 / 2 : ℝ) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (Cw * 2 * √Real.pi +
      (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) * 4))
  refine ⟨C, by positivity, fun {ν n} hν {ε} hε hε1 ↦ ?_⟩
  have hd1 : 1 ≤ d := one_le_of_norm_eq_one hν
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  rw [firstMoment_eeDirGaussian_eq_rescaled hν n hε]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∫ p : (ℝ ∙ ν)ᗮ × ℝ, |ε * ⟪n, (p.1 : Euc d)⟫_ℝ +
      p.2 * ⟪n, ν⟫_ℝ| * (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        Real.exp (-‖p.1‖ ^ 2 / 4)) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4))) :=
    mul_nonneg (by norm_num) (integral_nonneg fun p ↦ by positivity)
  rw [abs_of_nonneg hnonneg]
  have hpow : (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), hcast]; congr 1; ring
  let g₁ : (ℝ ∙ ν)ᗮ → ℝ := fun w ↦
    (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * (‖w‖ * Real.exp (-‖w‖ ^ 2 / 4))
  let g₂ : ℝ → ℝ := fun t ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4)
  let h₁ : (ℝ ∙ ν)ᗮ → ℝ := fun w ↦
    (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖w‖ ^ 2 / 4)
  let h₂ : ℝ → ℝ := fun t ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (|t| * Real.exp (-t ^ 2 / 4))
  have hg₁ : Integrable g₁ volume := (integrable_norm_mul_exp_neg_quarter).const_mul _
  have hg₂ : Integrable g₂ volume := by
    simpa [Real.norm_eq_abs] using (integrable_exp_neg_div (E := ℝ) (by norm_num)).const_mul _
  have hh₁ : Integrable h₁ volume :=
    (integrable_exp_neg_div (E := (ℝ ∙ ν)ᗮ) (by norm_num)).const_mul _
  have hh₂ : Integrable h₂ volume := by
    simpa [Real.norm_eq_abs] using (integrable_norm_mul_exp_neg_quarter (E := ℝ)).const_mul _
  have hdom : Integrable (fun p : (ℝ ∙ ν)ᗮ × ℝ ↦ ‖n‖ * (g₁ p.1 * g₂ p.2 + h₁ p.1 * h₂ p.2))
      (volume.prod volume) :=
    ((hg₁.mul_prod hg₂).add (hh₁.mul_prod hh₂)).const_mul _
  have hle_pt : ∀ p : (ℝ ∙ ν)ᗮ × ℝ, |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ| *
      (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4))) ≤
      ‖n‖ * (g₁ p.1 * g₂ p.2 + h₁ p.1 * h₂ p.2) := fun p ↦ by
    have hle := abs_inner_add_smul_le hν n hε p.1 p.2
    rw [max_eq_right hε1] at hle
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
    dsimp [g₁, g₂, h₁, h₂]; ring
  have hint_lhs : Integrable (fun p : (ℝ ∙ ν)ᗮ × ℝ ↦ |ε * ⟪n, (p.1 : Euc d)⟫_ℝ +
      p.2 * ⟪n, ν⟫_ℝ| * (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        Real.exp (-‖p.1‖ ^ 2 / 4)) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4))))
      (volume.prod volume) :=
    hdom.mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle_pt p)
  have hmono := integral_mono hint_lhs hdom hle_pt
  have hCw_bd : ∫ w : (ℝ ∙ ν)ᗮ, ‖w‖ * Real.exp (-‖w‖ ^ 2 / 4) ≤ Cw := by
    have hdom_w : Integrable (fun w : (ℝ ∙ ν)ᗮ ↦
        (16 * Real.exp (1 / 8 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sq (by norm_num)).const_mul _
    refine (integral_mono integrable_norm_mul_exp_neg_quarter hdom_w
      norm_mul_exp_neg_quarter_le).trans_eq ?_
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
      finrank_orth_unit hν]
    congr 2; ring
  have hdom_eval : ∫ p : (ℝ ∙ ν)ᗮ × ℝ, ‖n‖ * (g₁ p.1 * g₂ p.2 + h₁ p.1 * h₂ p.2)
      ∂(volume.prod volume) ≤ (2 * C) * ‖n‖ := by
    rw [integral_const_mul, integral_add (hg₁.mul_prod hg₂) (hh₁.mul_prod hh₂),
      integral_prod_mul, integral_prod_mul]
    have ig₁ : ∫ w : (ℝ ∙ ν)ᗮ, g₁ w ≤ (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Cw := by
      dsimp [g₁]; rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      change ∫ w : (ℝ ∙ ν)ᗮ, ‖w‖ * Real.exp (-‖w‖ ^ 2 / 4) ≤ Cw
      exact hCw_bd
    have ig₂ : ∫ t : ℝ, g₂ t = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * √Real.pi) := by
      dsimp [g₂]; rw [integral_const_mul]
      have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) =
          fun t ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ext t; congr 1; ring
      rw [heq, integral_gaussian, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ih₁ : ∫ w : (ℝ ∙ ν)ᗮ, h₁ w = (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) := by
      dsimp [h₁]; rw [integral_const_mul]
      change (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
          ∫ w : (ℝ ∙ ν)ᗮ, Real.exp (-‖w‖ ^ 2 / 4) = _
      have heq : (fun w : (ℝ ∙ ν)ᗮ ↦ Real.exp (-‖w‖ ^ 2 / 4)) =
          fun w ↦ Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by ext w; congr 1; ring
      rw [heq, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num), finrank_orth_unit hν,
        show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
    have ih₂ : ∫ t : ℝ, h₂ t = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 4 := by
      dsimp [h₂]; rw [integral_const_mul, integral_abs_mul_exp_neg_quarter]
    have ig₂_nn : 0 ≤ ∫ t : ℝ, g₂ t := by rw [ig₂]; positivity
    have hmul₁ : (∫ w, g₁ w) * (∫ t, g₂ t) ≤
        ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Cw) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * √Real.pi)) := by
      rw [← ig₂]; exact mul_le_mul_of_nonneg_right ig₁ ig₂_nn
    calc ‖n‖ * ((∫ w, g₁ w) * (∫ t, g₂ t) + (∫ w, h₁ w) * (∫ t, h₂ t))
        ≤ ‖n‖ * ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Cw *
              ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * √Real.pi)) +
            (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
              (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) *
              ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * 4)) := by
          rw [← ih₁, ← ih₂]
          exact mul_le_mul_of_nonneg_left (add_le_add hmul₁ le_rfl) (norm_nonneg n)
      _ = ‖n‖ * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
            (Cw * 2 * √Real.pi + (4 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) * 4)) := by
          rw [← hpow]; ring
      _ = (2 * C) * ‖n‖ := by dsimp [C]; ring
  exact (mul_le_mul_of_nonneg_left (hmono.trans hdom_eval) (by norm_num)).trans_eq (by ring)

/-- Exact first directional moment limit of `eeDirGaussian` as `ε → 0⁺`:
`(1 / 2) ∫ |⟪n, x⟫| g_{ν,ε}(x) dx → (√π)⁻¹ |⟪n, ν⟫|`. -/
theorem tendsto_firstMoment_eeDirGaussian {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (n : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun ε ↦ (1 / 2 : ℝ) * ∫ x, |⟪n, x⟫_ℝ| * eeDirGaussian ν ε x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt Real.pi)⁻¹ * |⟪n, ν⟫_ℝ|)) := by
  have hd1 : 1 ≤ d := one_le_of_norm_eq_one hν
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  let F : ℝ → (ℝ ∙ ν)ᗮ × ℝ → ℝ := fun ε p ↦ |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ| *
    (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)))
  let F₀ : (ℝ ∙ ν)ᗮ × ℝ → ℝ := fun p ↦ |p.2 * ⟪n, ν⟫_ℝ| *
    (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4)))
  let bound : (ℝ ∙ ν)ᗮ × ℝ → ℝ := fun p ↦
    (‖n‖ * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
      ((‖p.1‖ + |p.2|) * (Real.exp (-‖p.1‖ ^ 2 / 4) * Real.exp (-p.2 ^ 2 / 4)))
  have hbound_int : Integrable bound (volume.prod volume) :=
    (integrable_eeSliceProd (V := (ℝ ∙ ν)ᗮ) (a := 4) (by norm_num)).const_mul _
  have hpow : (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * (4 * Real.pi) ^ (-(1 : ℝ) / 2) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), hcast]; congr 1; ring
  have hF_tendsto : Tendsto (fun ε ↦ ∫ p, F ε p ∂(volume.prod volume))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ p, F₀ p ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun ε ↦ (by fun_prop : Continuous (F ε)).aestronglyMeasurable)
      ?_ hbound_int ?_
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
        self_mem_nhdsWithin] with ε hε
      filter_upwards with p
      have hle := abs_inner_add_smul_le hν n hε.2 p.1 p.2
      rw [max_eq_right hε.1.le] at hle
      dsimp [F, bound]
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
      refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
      have hnp : ‖(p.1 : Euc d)‖ = ‖p.1‖ := rfl
      rw [← hpow, hnp]
      ring
    · filter_upwards with p
      dsimp [F, F₀]
      have hcont : Continuous (fun ε : ℝ ↦ |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ|) := by
        fun_prop
      have hlim : Tendsto (fun ε : ℝ ↦ |ε * ⟪n, (p.1 : Euc d)⟫_ℝ + p.2 * ⟪n, ν⟫_ℝ|)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 |p.2 * ⟪n, ν⟫_ℝ|) := by
        simpa only [zero_mul, zero_add] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hlim.mul_const _
  have hlim_val : (1 / 2 : ℝ) * ∫ p, F₀ p ∂(volume.prod volume) =
      (Real.sqrt Real.pi)⁻¹ * |⟪n, ν⟫_ℝ| := by
    have hF₀_eq : ∀ p : (ℝ ∙ ν)ᗮ × ℝ, F₀ p =
        ((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * Real.exp (-‖p.1‖ ^ 2 / 4)) *
          (|⟪n, ν⟫_ℝ| * (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (|p.2| * Real.exp (-p.2 ^ 2 / 4))) := by
      intro p; dsimp [F₀]; rw [abs_mul, mul_comm |p.2|]; ring
    simp_rw [hF₀_eq, integral_prod_mul
      (f := fun w : (ℝ ∙ ν)ᗮ ↦ (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        Real.exp (-‖w‖ ^ 2 / 4))
      (g := fun t : ℝ ↦ |⟪n, ν⟫_ℝ| * (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (|t| * Real.exp (-t ^ 2 / 4)))]
    have htrans : ∫ w : (ℝ ∙ ν)ᗮ, (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
        Real.exp (-‖w‖ ^ 2 / 4) = 1 := by
      rw [integral_const_mul]
      have heq : (fun w : (ℝ ∙ ν)ᗮ ↦ Real.exp (-‖w‖ ^ 2 / 4)) =
          fun w ↦ Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by ext w; congr 1; ring
      rw [heq, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num), finrank_orth_unit hν,
        show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, ← Real.rpow_add (by positivity),
        neg_add_cancel, Real.rpow_zero]
    have hlong : ∫ t : ℝ, |⟪n, ν⟫_ℝ| * (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (|t| * Real.exp (-t ^ 2 / 4)) =
        |⟪n, ν⟫_ℝ| * (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 4 := by
      rw [integral_const_mul, integral_abs_mul_exp_neg_quarter]
    have h4pi : (4 * Real.pi) ^ (-(1 : ℝ) / 2) = (2 * Real.sqrt Real.pi)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -((1 / 2 : ℝ)) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [htrans, one_mul, hlong, h4pi]
    ring
  rw [← hlim_val]
  refine (tendsto_const_nhds.mul hF_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (firstMoment_eeDirGaussian_eq_rescaled hν n hε).symm

end EE

end Papers.arxiv_2105_13171
