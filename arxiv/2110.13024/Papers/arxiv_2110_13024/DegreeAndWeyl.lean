/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Microlocal.MoyalPolynomial
public import PaperLib.Geometry.Manifold.MappingDegree
public import Papers.arxiv_2110_13024.Defs
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Brouwer degree, Ezawa model, Moyal–McCoy quantization, and normalized sphere forms

This module formalizes the topological degree formula for `h · Ŝ` models, the Cauchy–Riemann
and Brouwer degree computation for the Ezawa Hamiltonian map, the Appendix A Weyl–Moyal
correspondence and McCoy's theorem, and the Appendix B normalized volume forms on `S¹` and `S²`
from Pierre Delplace, *Berry-Chern monopoles and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0).

## Source correspondence

* Section 3.1.2 (`eq:degree`, `eq:S2-S2`, `eq:chern_berry_mon`, `eq:chern_berry_mon_gen`),
  Section 3.2–3.3.1 (`eq:gen_symbol_model`, `eq:det`, `eq:det_pos`, `eq:chern_model`),
  Appendix A (`eq:star_product`, `eq:moyal`, `eq:induction`), Appendix B (`eq:wedge`, `eq:brouwer`)
  of `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`).
-/

public section

noncomputable section

open Complex MeasureTheory Metric MvPolynomial SchwartzMap Set
open scoped Manifold ContDiff EuclideanSpace RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2110_13024

/-! ### Section 3.1.2: General Brouwer degree–Chern formula for `h · Ŝ` models -/

/-- The standard outward-normal orientation on the unit two-sphere `S² ⊂ ℝ³`. -/
def stdSphereOrientation :
    TauCeti.Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

theorem stdSphereOrientation_def :
    stdSphereOrientation =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation := (rfl)

/-- The spin-`m_S` target-sphere Berry curvature 2-form `F_{m_S} = -m_S σ_{S²}` on `S²`.
Since `TauCeti.sphereAreaForm` integrates to `4π` over `S²`, its normalized Chern integral
`(1 / (2π)) ∫_{S²} F_{m_S}` equals `-2 m_S`. -/
def spinTargetBerryCurv (mS : ℝ) :
    TauCeti.SmoothTwoForm (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (-mS) • TauCeti.sphereAreaForm

theorem spinTargetBerryCurv_def (mS : ℝ) :
    spinTargetBerryCurv mS = (-mS) • TauCeti.sphereAreaForm := (rfl)

@[simp]
theorem spinTargetBerryCurv_toRoughForm (mS : ℝ) :
    (spinTargetBerryCurv mS).1 = (-mS) • TauCeti.sphereAreaForm.1 := by
  rw [spinTargetBerryCurv_def, TauCeti.SmoothForm.smul_toRoughForm]

/-- The first Chern number `C = (1 / (2π)) ∫_{S²} F` of a smooth 2-form `F` on `S²`. -/
def sphereChernNumber (F : TauCeti.SmoothTwoForm (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ℝ :=
  (1 / (2 * Real.pi)) * TauCeti.integralTopForm stdSphereOrientation F.1

theorem sphereChernNumber_def
    (F : TauCeti.SmoothTwoForm (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    sphereChernNumber F = (1 / (2 * Real.pi)) * TauCeti.integralTopForm stdSphereOrientation F.1 :=
  (rfl)

/-- The normalized Hamiltonian sphere map `p ↦ h(p) / ‖h(p)‖ : S² → S²` associated with a
nonvanishing vector field `h : ℝ³ → ℝ³` on `S²`. -/
def normalizedSphereMap {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (WithLp.ofLp p.1) ≠ 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨NormedSpace.normalize (WithLp.toLp 2 (h (WithLp.ofLp p.1))),
    mem_sphere_zero_iff_norm.2 <| NormedSpace.norm_normalize_eq_one_iff.2 fun h0 ↦
      hh p (by simpa using congrArg WithLp.ofLp h0)⟩

theorem normalizedSphereMap_def {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (WithLp.ofLp p.1) ≠ 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    normalizedSphereMap hh p =
      ⟨NormedSpace.normalize (WithLp.toLp 2 (h (WithLp.ofLp p.1))),
        mem_sphere_zero_iff_norm.2 <| NormedSpace.norm_normalize_eq_one_iff.2 fun h0 ↦
          hh p (by simpa using congrArg WithLp.ofLp h0)⟩ := (rfl)

@[simp]
theorem coe_normalizedSphereMap {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (WithLp.ofLp p.1) ≠ 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (normalizedSphereMap hh p : EuclideanSpace ℝ (Fin 3)) =
      NormedSpace.normalize (WithLp.toLp 2 (h (WithLp.ofLp p.1))) := (rfl)

/-- Smoothness of `normalizedSphereMap hh` when `h : ℝ³ → ℝ³` is smooth. -/
theorem contMDiff_normalizedSphereMap {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (WithLp.ofLp p.1) ≠ 0)
    (hs : ContDiff ℝ ∞ h) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (normalizedSphereMap hh) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → U :=
    fun p ↦ ⟨e.symm (h (e (p : EuclideanSpace ℝ (Fin 3)))), fun h0 ↦
      hh p (congrArg WithLp.ofLp h0)⟩
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U g]
    exact ((e.symm.contDiff.comp hs).comp e.contDiff).contMDiff.comp
      (contMDiff_coe_sphere (n := 2) (m := ∞))
  have hnorm := (TauCeti.contMDiff_normalize_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (m := ∞)).comp hg
  refine hnorm.congr fun p ↦ ?_
  rfl

/-- For the linear `h(λ) = λ` Berry monopole, the Chern number of the spin-`m_S` target curvature
equals `C_{m_S} = -2 m_S` (`eq:chern_berry_mon`). -/
theorem spinTarget_chernNumber_eq (mS : ℝ) :
    sphereChernNumber (spinTargetBerryCurv mS) = -2 * mS := by
  rw [sphereChernNumber_def, spinTargetBerryCurv_toRoughForm, TauCeti.integralTopForm_smul,
    stdSphereOrientation_def, Geometry.Manifold.integralTopForm_sphereAreaForm]
  field_simp [Real.pi_ne_zero]
  ring

/-- Regular-value independence of the Brouwer degree for smooth self-maps `S² → S²`. -/
theorem degreeAtRegularValue_sphere_eq_of_isRegularValue
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    {y₁ y₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy₁ : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) f y₁)
    (hy₂ : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) f y₂) :
    TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation f y₁ =
      TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation f y₂ := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide : 1 < 3)
  exact TauCeti.Manifold.Orientation.degreeAtRegularValue_eq_of_isRegularValue
    stdSphereOrientation stdSphereOrientation hf hy₁ hy₂

/-- **General Brouwer degree–Chern formula** (`eq:chern_berry_mon_gen`): for any smooth map
`f : S² → S²` and regular value `y : S²`, pulling back the spin-`m_S` target curvature gives
`C_{m_S}(f) = -2 m_S deg(f)`. -/
theorem chernNumber_mpullback_eq_neg_two_mul_degree (mS : ℝ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) f y) :
    sphereChernNumber (TauCeti.SmoothForm.mpullback f hf (spinTargetBerryCurv mS)) =
      -2 * mS *
        (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation f y : ℝ) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide : 1 < 3)
  have hmem : spinTargetBerryCurv mS ∈
      TauCeti.compactlySupportedForms (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 := by
    rw [TauCeti.compactlySupportedForms_eq_top]
    trivial
  have hdeg := TauCeti.Manifold.Orientation.integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    stdSphereOrientation stdSphereOrientation hf hy (spinTargetBerryCurv mS) hmem
  rw [sphereChernNumber_def, hdeg, spinTargetBerryCurv_toRoughForm, TauCeti.integralTopForm_smul,
    stdSphereOrientation_def, Geometry.Manifold.integralTopForm_sphereAreaForm]
  field_simp [Real.pi_ne_zero]
  ring

/-- Brouwer degree–Chern formula specialized to the normalized Hamiltonian sphere map
`normalizedSphereMap hh` (`eq:S2-S2`, `eq:chern_berry_mon_gen`). -/
theorem chernNumber_normalizedSphereMap_eq_neg_two_mul_degree (mS : ℝ)
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (WithLp.ofLp p.1) ≠ 0)
    (hs : ContDiff ℝ ∞ h) {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) (normalizedSphereMap hh) y) :
    sphereChernNumber
        (TauCeti.SmoothForm.mpullback (normalizedSphereMap hh)
          (contMDiff_normalizedSphereMap hh hs) (spinTargetBerryCurv mS)) =
      -2 * mS *
        (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
          (normalizedSphereMap hh) y : ℝ) :=
  chernNumber_mpullback_eq_neg_two_mul_degree mS (contMDiff_normalizedSphereMap hh hs) hy

/-- For spin `S = 1/2` (`m_S = ±1/2`), a degree-`1` Hamiltonian map yields `C_{±1/2} = ∓1`. -/
theorem chernNumber_spinHalf_of_degree_one
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) f y)
    (hdeg : TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation f y = 1) :
    sphereChernNumber (TauCeti.SmoothForm.mpullback f hf (spinTargetBerryCurv (1 / 2))) = -1 ∧
      sphereChernNumber
        (TauCeti.SmoothForm.mpullback f hf (spinTargetBerryCurv (-(1 / 2)))) = 1 := by
  constructor
  · rw [chernNumber_mpullback_eq_neg_two_mul_degree (1 / 2) hf hy, hdeg]
    norm_num
  · rw [chernNumber_mpullback_eq_neg_two_mul_degree (-(1 / 2)) hf hy, hdeg]
    norm_num

/-! ### Section 3.2 & 3.3.1: Ezawa Hamiltonian map, Cauchy–Riemann PDEs, and degree `d` -/

private theorem ezawaMap_conj_pow (d : ℕ) (x : Fin 3 → ℝ) :
    ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ d =
      star (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d) := by
  rw [star_pow]
  congr 1
  apply Complex.ext <;> simp

theorem ezawaMap_zero_eq_re (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 0 = 2 * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ d).re := by
  rw [ezawaMap_zero, ezawaMap_conj_pow, Complex.star_def, Complex.conj_re]

theorem ezawaMap_one_eq_im (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 1 = 2 * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ d).im := by
  rw [ezawaMap_one, ezawaMap_conj_pow, Complex.star_def, Complex.conj_im]
  ring

theorem ezawaMap_complex_eq (d : ℕ) (x : Fin 3 → ℝ) :
    (ezawaMap d x 0 : ℂ) + Complex.I * (ezawaMap d x 1 : ℂ) =
      2 * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ d := by
  rw [ezawaMap_zero_eq_re, ezawaMap_one_eq_im]
  apply Complex.ext <;> simp

theorem ezawaMap_sq_add_sq (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 0 ^ 2 + ezawaMap d x 1 ^ 2 = 4 * (x 0 ^ 2 + x 1 ^ 2) ^ d := by
  have hnorm : ‖(ezawaMap d x 0 : ℂ) + Complex.I * (ezawaMap d x 1 : ℂ)‖ ^ 2 =
      ezawaMap d x 0 ^ 2 + ezawaMap d x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hrhs : ‖(2 : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ d‖ ^ 2 =
      4 * (x 0 ^ 2 + x 1 ^ 2) ^ d := by
    have h2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
    have hz : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [norm_mul, norm_pow, mul_pow, h2, ← pow_mul, mul_comm d 2, pow_mul, hz]
  rw [← hnorm, ezawaMap_complex_eq, hrhs]

private theorem complex_I_mul_ofReal_pow_even (y : ℝ) (k : ℕ) :
    (Complex.I * (y : ℂ)) ^ (2 * k) = (((-1 : ℝ) ^ k * y ^ (2 * k) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, Complex.I_sq]
  push_cast
  ring

private theorem complex_I_mul_ofReal_pow_odd (y : ℝ) (k : ℕ) :
    (Complex.I * (y : ℂ)) ^ (2 * k + 1) =
      Complex.I * (((-1 : ℝ) ^ k * y ^ (2 * k + 1) : ℝ) : ℂ) := by
  rw [pow_succ, complex_I_mul_ofReal_pow_even]
  push_cast
  ring

private theorem complex_add_I_pow_split (a b : ℝ) (d : ℕ) :
    ((a : ℂ) + Complex.I * (b : ℂ)) ^ d =
      ((∑ k ∈ Finset.range (d / 2 + 1),
          (-1 : ℝ) ^ k * (Nat.choose d (2 * k) : ℝ) * a ^ (d - 2 * k) * b ^ (2 * k) : ℝ) : ℂ) +
        Complex.I * ((∑ k ∈ Finset.range ((d + 1) / 2),
          (-1 : ℝ) ^ k * (Nat.choose d (2 * k + 1) : ℝ) *
            a ^ (d - (2 * k + 1)) * b ^ (2 * k + 1) : ℝ) : ℂ) := by
  rw [add_comm (a : ℂ), add_pow,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun α ↦ α % 2 = 0)]
  congr 1
  · push_cast
    refine Finset.sum_bij (fun α _ ↦ α / 2)
      (fun α hα ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hα ⊢; omega)
      (fun α₁ hα₁ α₂ hα₂ h ↦ by simp only [Finset.mem_filter] at hα₁ hα₂; omega)
      (fun k hk ↦ ⟨2 * k, by simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢; omega,
        by omega⟩)
      (fun α hα ↦ ?_)
    simp only [Finset.mem_filter] at hα
    conv_lhs => rw [show α = 2 * (α / 2) by omega, complex_I_mul_ofReal_pow_even]
    push_cast; ring
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun α _ ↦ α / 2)
      (fun α hα ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hα ⊢; omega)
      (fun α₁ hα₁ α₂ hα₂ h ↦ by simp only [Finset.mem_filter] at hα₁ hα₂; omega)
      (fun k hk ↦ ⟨2 * k + 1, by simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢; omega,
        by omega⟩)
      (fun α hα ↦ ?_)
    simp only [Finset.mem_filter] at hα
    conv_lhs => rw [show α = 2 * (α / 2) + 1 by omega, complex_I_mul_ofReal_pow_odd]
    push_cast; ring

/-- Binomial expansion of the `x`-component of `ezawaMap d` (Section 3.3.1). -/
theorem ezawaMap_zero_binomial (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 0 = 2 * ∑ k ∈ Finset.range (d / 2 + 1),
      (-1 : ℝ) ^ k * (Nat.choose d (2 * k) : ℝ) * x 0 ^ (d - 2 * k) * x 1 ^ (2 * k) := by
  rw [ezawaMap_zero_eq_re, complex_add_I_pow_split]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- Binomial expansion of the `y`-component of `ezawaMap d` (Section 3.3.1). -/
theorem ezawaMap_one_binomial (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 1 = 2 * ∑ k ∈ Finset.range ((d + 1) / 2),
      (-1 : ℝ) ^ k * (Nat.choose d (2 * k + 1) : ℝ) *
        x 0 ^ (d - (2 * k + 1)) * x 1 ^ (2 * k + 1) := by
  rw [ezawaMap_one_eq_im, complex_add_I_pow_split]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, one_mul, mul_zero, zero_add]

private noncomputable def ezawaZCLM : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (0 : Fin 3)) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (1 : Fin 3)))

@[simp]
private theorem ezawaZCLM_apply (v : Fin 3 → ℝ) :
    ezawaZCLM v = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
  simp [ezawaZCLM, smul_eq_mul]

private noncomputable def ezawaJacobianCLM (d : ℕ) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let Lc : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1))).comp ezawaZCLM
  ContinuousLinearMap.pi
    ![Complex.reCLM.comp Lc, Complex.imCLM.comp Lc, ContinuousLinearMap.proj (2 : Fin 3)]

private theorem ezawaMap_zero_fn_eq (d : ℕ) :
    (fun y : Fin 3 → ℝ ↦ ezawaMap d y 0) = fun y ↦ (2 * (ezawaZCLM y) ^ d).re :=
  funext fun y ↦ by rw [ezawaMap_zero_eq_re]; simp [ezawaZCLM_apply, Complex.mul_re]

private theorem ezawaMap_one_fn_eq (d : ℕ) :
    (fun y : Fin 3 → ℝ ↦ ezawaMap d y 1) = fun y ↦ (2 * (ezawaZCLM y) ^ d).im :=
  funext fun y ↦ by rw [ezawaMap_one_eq_im]; simp [ezawaZCLM_apply, Complex.mul_im]

private theorem hasFDerivAt_ezawaComplexPow (d : ℕ) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ 2 * (ezawaZCLM y) ^ d)
      ((ContinuousLinearMap.mul ℝ ℂ (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1))).comp ezawaZCLM)
      x := by
  have hpow : HasDerivAt (fun z : ℂ ↦ 2 * z ^ d)
      (2 * ((d : ℂ) * (ezawaZCLM x) ^ (d - 1))) (ezawaZCLM x) :=
    (hasDerivAt_pow d (ezawaZCLM x)).const_mul 2
  have hpow_r : HasFDerivAt (fun z : ℂ ↦ 2 * z ^ d)
      (ContinuousLinearMap.mul ℝ ℂ (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1))) (ezawaZCLM x) := by
    convert hpow.hasFDerivAt.restrictScalars ℝ using 1
    ext v; simp [smul_eq_mul]; ring
  simpa [Function.comp_def] using hpow_r.comp x ezawaZCLM.hasFDerivAt

private theorem hasFDerivAt_ezawaMap (d : ℕ) (x : Fin 3 → ℝ) :
    HasFDerivAt (ezawaMap d) (ezawaJacobianCLM d x) x := by
  have hz := hasFDerivAt_ezawaComplexPow d x
  dsimp only [ezawaJacobianCLM]
  change HasFDerivAt (fun y i ↦ ezawaMap d y i) _ x
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · change HasFDerivAt (fun y ↦ ezawaMap d y 0) (Complex.reCLM.comp _) x
    rw [ezawaMap_zero_fn_eq]; exact Complex.reCLM.hasFDerivAt.comp x hz
  · change HasFDerivAt (fun y ↦ ezawaMap d y 1) (Complex.imCLM.comp _) x
    rw [ezawaMap_one_fn_eq]; exact Complex.imCLM.hasFDerivAt.comp x hz
  · change HasFDerivAt (fun y ↦ ezawaMap d y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) x
    rw [show (fun y : Fin 3 → ℝ ↦ ezawaMap d y 2) = fun y ↦ y 2 from funext (ezawaMap_two d)]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt

/-- Smoothness of `ezawaMap d : ℝ³ → ℝ³`. -/
theorem contDiff_ezawaMap (d : ℕ) : ContDiff ℝ ∞ (ezawaMap d) := by
  have hz : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦ 2 * (ezawaZCLM y) ^ d) :=
    contDiff_const.mul (ezawaZCLM.contDiff.pow d)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun y ↦ ezawaMap d y 0
    rw [ezawaMap_zero_fn_eq]; exact Complex.reCLM.contDiff.comp hz
  · change ContDiff ℝ ∞ fun y ↦ ezawaMap d y 1
    rw [ezawaMap_one_fn_eq]; exact Complex.imCLM.contDiff.comp hz
  · change ContDiff ℝ ∞ fun y ↦ ezawaMap d y 2
    rw [show (fun y : Fin 3 → ℝ ↦ ezawaMap d y 2) = fun y ↦ y 2 from funext (ezawaMap_two d)]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff

private theorem fderiv_ezawaMap_apply (d : ℕ) (x v : Fin 3 → ℝ) :
    fderiv ℝ (ezawaMap d) x v =
      ![((2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)) * ezawaZCLM v).re,
        ((2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)) * ezawaZCLM v).im, v 2] := by
  rw [(hasFDerivAt_ezawaMap d x).fderiv]
  ext i; fin_cases i <;> simp [ezawaJacobianCLM]

private theorem fderiv_ezawaMap_coord (d : ℕ) (j : Fin 3) (x v : Fin 3 → ℝ) :
    fderiv ℝ (fun y ↦ ezawaMap d y j) x v = fderiv ℝ (ezawaMap d) x v j := by
  have hcomp : HasFDerivAt ((ContinuousLinearMap.proj (R := ℝ) j) ∘ ezawaMap d)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp (ezawaJacobianCLM d x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x (hasFDerivAt_ezawaMap d x)
  change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) j) ∘ ezawaMap d) x v = _
  rw [hcomp.fderiv, (hasFDerivAt_ezawaMap d x).fderiv]; rfl

/-- First Cauchy–Riemann identity for `ezawaMap d`: `∂_0 h_x = ∂_1 h_y` (`eq:1302`). -/
theorem ezawaMap_cauchyRiemann_one (d : ℕ) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y ↦ ezawaMap d y 0) x (Pi.single 0 1) =
      fderiv ℝ (fun y ↦ ezawaMap d y 1) x (Pi.single 1 1) := by
  simp only [fderiv_ezawaMap_coord, fderiv_ezawaMap_apply]
  have hz0 : ezawaZCLM (Pi.single 0 1) = 1 := by simp
  have hz1 : ezawaZCLM (Pi.single 1 1) = Complex.I := by simp
  simp [hz0, hz1]

/-- Second Cauchy–Riemann identity for `ezawaMap d`: `∂_0 h_y = -∂_1 h_x` (`eq:1298`). -/
theorem ezawaMap_cauchyRiemann_two (d : ℕ) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y ↦ ezawaMap d y 1) x (Pi.single 0 1) =
      -fderiv ℝ (fun y ↦ ezawaMap d y 0) x (Pi.single 1 1) := by
  simp only [fderiv_ezawaMap_coord, fderiv_ezawaMap_apply]
  have hz0 : ezawaZCLM (Pi.single 0 1) = 1 := by simp
  have hz1 : ezawaZCLM (Pi.single 1 1) = Complex.I := by simp
  simp [hz0, hz1]

/-- Exact Jacobian determinant of `ezawaMap d` (`eq:det`, `eq:det_pos`). -/
theorem ezawaMap_jacobianDet_eq (d : ℕ) (x : Fin 3 → ℝ) :
    (Matrix.of fun i j : Fin 3 ↦ fderiv ℝ (fun y ↦ ezawaMap d y j) x (Pi.single i 1)).det =
        fderiv ℝ (fun y ↦ ezawaMap d y 0) x (Pi.single 0 1) ^ 2 +
          fderiv ℝ (fun y ↦ ezawaMap d y 1) x (Pi.single 0 1) ^ 2 ∧
      (Matrix.of fun i j : Fin 3 ↦ fderiv ℝ (fun y ↦ ezawaMap d y j) x (Pi.single i 1)).det =
        4 * (d : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ^ (d - 1) := by
  have hcr1 := ezawaMap_cauchyRiemann_one d x
  have hcr2 := ezawaMap_cauchyRiemann_two d x
  have hrow2 : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ ezawaMap d y j) x (Pi.single 2 1) = if j = 2 then 1 else 0 := by
    intro j; rw [fderiv_ezawaMap_coord, fderiv_ezawaMap_apply]
    have hz2 : ezawaZCLM (Pi.single 2 1) = 0 := by simp
    fin_cases j <;> simp [hz2]
  have hcol2 : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ ezawaMap d y 2) x (Pi.single i 1) = if i = 2 then 1 else 0 := by
    intro i; rw [fderiv_ezawaMap_coord, fderiv_ezawaMap_apply]; fin_cases i <;> simp
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hrow2, hcol2, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, zero_mul, add_zero, sub_zero, hcr1,
    show fderiv ℝ (fun y ↦ ezawaMap d y 0) x (Pi.single 1 1) =
      -fderiv ℝ (fun y ↦ ezawaMap d y 1) x (Pi.single 0 1) by linarith [hcr2]]
  have hsq : fderiv ℝ (fun y ↦ ezawaMap d y 0) x (Pi.single 0 1) ^ 2 +
      fderiv ℝ (fun y ↦ ezawaMap d y 1) x (Pi.single 0 1) ^ 2 =
      4 * (d : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ^ (d - 1) := by
    simp only [fderiv_ezawaMap_coord, fderiv_ezawaMap_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show ezawaZCLM (Pi.single 0 1) = 1 by simp, mul_one]
    have hnorm : ‖2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)‖ ^ 2 =
        (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)).re ^ 2 +
          (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hz : ‖ezawaZCLM x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [← hnorm, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow,
      show ‖(2 : ℂ)‖ ^ 2 = 4 by norm_num, Complex.norm_natCast, ← pow_mul, mul_comm (d - 1) 2,
      pow_mul, hz]
  refine ⟨by rw [← hcr1]; ring, ?_⟩
  rw [← hcr1]; linear_combination hsq

/-- Positivity of the Jacobian determinant of `ezawaMap d` away from the `z`-axis for `d ≥ 1`
(`eq:det_pos`). -/
theorem ezawaMap_jacobianDet_pos {d : ℕ} (hd : 1 ≤ d) {x : Fin 3 → ℝ}
    (hx : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    0 < (Matrix.of fun i j : Fin 3 ↦ fderiv ℝ (fun y ↦ ezawaMap d y j) x (Pi.single i 1)).det := by
  rw [(ezawaMap_jacobianDet_eq d x).2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by rcases hx with h0 | h1 <;> positivity
  positivity

private theorem sphere_equator_sq {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp2 : WithLp.ofLp p.1 2 = 0) :
    WithLp.ofLp p.1 0 ^ 2 + WithLp.ofLp p.1 1 ^ 2 = 1 := by
  have hp := congrArg (· ^ 2) (norm_eq_of_mem_sphere p)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hp
  simpa [hp2] using hp

/-- The Ezawa map `ezawaMap d` never vanishes on the unit sphere `S²`. -/
theorem ezawaMap_ne_zero (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ezawaMap d (WithLp.ofLp p.1) ≠ 0 := by
  intro h0
  have h2 : WithLp.ofLp p.1 2 = 0 := by
    simpa using congrArg (fun v : Fin 3 → ℝ ↦ v 2) h0
  have h01 : ezawaMap d (WithLp.ofLp p.1) 0 ^ 2 + ezawaMap d (WithLp.ofLp p.1) 1 ^ 2 = 0 := by
    rw [h0]; simp
  rw [ezawaMap_sq_add_sq, sphere_equator_sq h2, one_pow, mul_one] at h01
  norm_num at h01

/-- The normalized Ezawa sphere map `S² → S²`. -/
def ezawaSphereMap (d : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  normalizedSphereMap (ezawaMap_ne_zero d)

theorem ezawaSphereMap_def (d : ℕ) :
    ezawaSphereMap d = normalizedSphereMap (ezawaMap_ne_zero d) := (rfl)

theorem contMDiff_ezawaSphereMap (d : ℕ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (ezawaSphereMap d) :=
  contMDiff_normalizedSphereMap (ezawaMap_ne_zero d) (contDiff_ezawaMap d)

/-- The unit vector `(1, 0, 0) ∈ S²`. -/
def eXSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num⟩

/-- The unit vector `(0, 1, 0) ∈ S²`. -/
def eYSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 1, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num⟩

private theorem normalize_eq_inv_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : NormedSpace.normalize v = ‖v‖⁻¹ • v := (rfl)

private theorem norm_ezawaVec_pos (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp p.1))‖ :=
  norm_pos_iff.mpr fun h0 ↦ ezawaMap_ne_zero d p (congrArg WithLp.ofLp h0)

private theorem ezawaSphereMap_coord_eq (d : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 3) :
    WithLp.ofLp (ezawaSphereMap d p : EuclideanSpace ℝ (Fin 3)) i =
      ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp p.1))‖⁻¹ * ezawaMap d (WithLp.ofLp p.1) i := by
  rw [ezawaSphereMap_def, coe_normalizedSphereMap, normalize_eq_inv_smul]; rfl

private theorem ezawaSphereMap_two_eq_zero_of {d : ℕ}
    {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : ezawaSphereMap d p = q)
    (hq2 : WithLp.ofLp q.1 2 = 0) : WithLp.ofLp p.1 2 = 0 := by
  have h2 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 2) hp
  rw [ezawaSphereMap_coord_eq, ezawaMap_two, hq2] at h2
  exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (norm_ezawaVec_pos d p).ne')

private theorem hasFDerivAt_normalize_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) :
    HasFDerivAt (NormedSpace.normalize : E → E)
      (‖w‖⁻¹ • ContinuousLinearMap.id ℝ E -
        (‖w‖ ^ 3)⁻¹ • (innerSL ℝ w).smulRight w) w := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w :=
    TauCeti.hasFDerivAt_norm_of_ne hw
  have hinv_norm : HasFDerivAt (fun y : E ↦ ‖y‖⁻¹)
      (-(‖w‖ ^ 2)⁻¹ • (‖w‖⁻¹ • innerSL ℝ w)) w := by
    have hinv : HasDerivAt Inv.inv (-(‖w‖ ^ 2)⁻¹) ‖w‖ :=
      hasDerivAt_inv (norm_ne_zero_iff.mpr hw)
    simpa [Function.comp_def] using hinv.comp_hasFDerivAt w hnorm
  have hsmul := hinv_norm.smul (hasFDerivAt_id w)
  have heq : ((fun y : E ↦ ‖y‖⁻¹) • (id : E → E)) = (NormedSpace.normalize : E → E) :=
    funext fun _ ↦ rfl
  rw [heq] at hsmul
  convert hsmul using 1
  ext u
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul, smul_smul]; congr 2; ring

private theorem inner_euclidean_three_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v =
      WithLp.ofLp u 0 * WithLp.ofLp v 0 + WithLp.ofLp u 1 * WithLp.ofLp v 1 +
        WithLp.ofLp u 2 * WithLp.ofLp v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

open scoped Bundle in
private theorem linearIndependent_and_orientation_of_cross_pos
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (w₀ w₁ : TangentSpace (𝓡 2) q)
    (hpos : 0 < WithLp.ofLp q.1 ⬝ᵥ
      (WithLp.ofLp
          (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) q w₀) ⨯₃
        WithLp.ofLp
          (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) q w₁))) :
    ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) q),
      b 0 = w₀ ∧ b 1 = w₁ ∧ b.orientation = stdSphereOrientation.orientationAt q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  let v₀ := mvfderiv (𝓡 2) ι q w₀
  let v₁ := mvfderiv (𝓡 2) ι q w₁
  have hli : LinearIndependent ℝ ![w₀, w₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmap := congrArg (mvfderiv (𝓡 2) ι q) hc
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, map_zero] at hmap
    have hj (j : Fin 3) : c 0 * WithLp.ofLp v₀ j + c 1 * WithLp.ofLp v₁ j = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp v j) hmap
    have hdp_eq : WithLp.ofLp q.1 ⬝ᵥ (WithLp.ofLp v₀ ⨯₃ WithLp.ofLp v₁) =
        WithLp.ofLp q.1 0 * (WithLp.ofLp v₀ 1 * WithLp.ofLp v₁ 2 -
          WithLp.ofLp v₀ 2 * WithLp.ofLp v₁ 1) +
        WithLp.ofLp q.1 1 * (WithLp.ofLp v₀ 2 * WithLp.ofLp v₁ 0 -
          WithLp.ofLp v₀ 0 * WithLp.ofLp v₁ 2) +
        WithLp.ofLp q.1 2 * (WithLp.ofLp v₀ 0 * WithLp.ofLp v₁ 1 -
          WithLp.ofLp v₀ 1 * WithLp.ofLp v₁ 0) := by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
    have h0' : c 0 * (WithLp.ofLp q.1 ⬝ᵥ (WithLp.ofLp v₀ ⨯₃ WithLp.ofLp v₁)) = 0 := by
      rw [hdp_eq]
      linear_combination
        (WithLp.ofLp q.1 0 * WithLp.ofLp v₁ 2 - WithLp.ofLp q.1 2 * WithLp.ofLp v₁ 0) * hj 1 +
        (WithLp.ofLp q.1 1 * WithLp.ofLp v₁ 0 - WithLp.ofLp q.1 0 * WithLp.ofLp v₁ 1) * hj 2 +
        (WithLp.ofLp q.1 2 * WithLp.ofLp v₁ 1 - WithLp.ofLp q.1 1 * WithLp.ofLp v₁ 2) * hj 0
    have h1' : c 1 * (WithLp.ofLp q.1 ⬝ᵥ (WithLp.ofLp v₀ ⨯₃ WithLp.ofLp v₁)) = 0 := by
      rw [hdp_eq]
      linear_combination
        (WithLp.ofLp q.1 2 * WithLp.ofLp v₀ 0 - WithLp.ofLp q.1 0 * WithLp.ofLp v₀ 2) * hj 1 +
        (WithLp.ofLp q.1 0 * WithLp.ofLp v₀ 1 - WithLp.ofLp q.1 1 * WithLp.ofLp v₀ 0) * hj 2 +
        (WithLp.ofLp q.1 1 * WithLp.ofLp v₀ 2 - WithLp.ofLp q.1 2 * WithLp.ofLp v₀ 1) * hj 0
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0').resolve_right hpos.ne'
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1').resolve_right hpos.ne'
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) q) :=
    Module.Basis.mk hli (by rw [hli.span_eq_top_of_card_eq_finrank]; simp)
  have hb0 : b 0 = w₀ := by simp [b]
  have hb1 : b 1 = w₁ := by simp [b]
  refine ⟨b, hb0, hb1, ?_⟩
  rw [stdSphereOrientation_def, Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
  have hcons : (Fin.cons (q : EuclideanSpace ℝ (Fin 3)) fun i ↦ mvfderiv (𝓡 2) ι q (b i)) =
      ![q.1, v₀, v₁] := by
    funext i; fin_cases i
    · rfl
    · change mvfderiv (𝓡 2) ι q (b 0) = v₀; rw [hb0]
    · change mvfderiv (𝓡 2) ι q (b 1) = v₁; rw [hb1]
  rwa [hcons, EuclideanSpace.volumeForm_basisFun_orientation_three]

open scoped Bundle in
private theorem ezawaSphereMap_equator_regular_and_sign {d : ℕ} (hd : 1 ≤ d)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp2 : WithLp.ofLp p.1 2 = 0) :
    TauCeti.IsRegularPoint (𝓡 2) (𝓡 2) (ezawaSphereMap d) p ∧
      TauCeti.Manifold.Orientation.orientationSign
        stdSphereOrientation stdSphereOrientation (ezawaSphereMap d) p = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let x : Fin 3 → ℝ := WithLp.ofLp p.1
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := sphere_equator_sq hp2
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ezawaSphereMap d p
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v ↦ e.symm (ezawaMap d (e v))
  have hGp_ne : G p.1 ≠ 0 := fun h0 ↦ ezawaMap_ne_zero d p (congrArg WithLp.ofLp h0)
  have hG2 : WithLp.ofLp (G p.1) 2 = 0 := by change ezawaMap d x 2 = 0; simp [x, hp2]
  have hGp_sq : ‖G p.1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change ezawaMap d x 0 ^ 2 + ezawaMap d x 1 ^ 2 + WithLp.ofLp (G p.1) 2 ^ 2 = 4
    rw [hG2, zero_pow two_ne_zero, add_zero, ezawaMap_sq_add_sq, hx_sq, one_pow, mul_one]
  have hGp_norm : ‖G p.1‖ = 2 := by nlinarith [norm_nonneg (G p.1), hGp_sq]
  have hq_coe : (q : EuclideanSpace ℝ (Fin 3)) = (2 : ℝ)⁻¹ • G p.1 := by
    change NormedSpace.normalize (G p.1) = _; rw [normalize_eq_inv_smul, hGp_norm]
  have hq2 : WithLp.ofLp q.1 2 = 0 := by rw [hq_coe]; simp [hG2]
  let y : Fin 3 → ℝ := WithLp.ofLp q.1
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := sphere_equator_sq hq2
  let eφVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-x 1, x 0, 0]
  let ezVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have heφ_ortho : eφVec ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_euclidean_three_eq]
    simp [x, eφVec, hp2]; ring
  have hez_ortho : ezVec ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_euclidean_three_eq]
    simp [ezVec, hp2]
  let u₀ : TangentSpace (𝓡 2) p := (TauCeti.sphereTangentEquiv p).symm ⟨eφVec, heφ_ortho⟩
  let u₁ : TangentSpace (𝓡 2) p := (TauCeti.sphereTangentEquiv p).symm ⟨ezVec, hez_ortho⟩
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  have hu₀_img : mvfderiv (𝓡 2) ι p u₀ = eφVec := by
    simpa [u₀] using (TauCeti.coe_sphereTangentEquiv_apply p u₀).symm
  have hu₁_img : mvfderiv (𝓡 2) ι p u₁ = ezVec := by
    simpa [u₁] using (TauCeti.coe_sphereTangentEquiv_apply p u₁).symm
  have hpos_p : 0 < WithLp.ofLp p.1 ⬝ᵥ
      (WithLp.ofLp (mvfderiv (𝓡 2) ι p u₀) ⨯₃ WithLp.ofLp (mvfderiv (𝓡 2) ι p u₁)) := by
    rw [hu₀_img, hu₁_img, cross_apply, dotProduct, Fin.sum_univ_three]
    have hdp : x 0 * (x 0 * 1 - 0 * 0) + x 1 * (0 * 0 - (-x 1) * 1) +
        WithLp.ofLp p.1 2 * ((-x 1) * 0 - x 0 * 0) = 1 := by
      rw [hp2]; linear_combination hx_sq
    change 0 < _
    have hdp' : WithLp.ofLp p.1 0 * ![eφVec.ofLp 1 * ezVec.ofLp 2 - eφVec.ofLp 2 * ezVec.ofLp 1,
        eφVec.ofLp 2 * ezVec.ofLp 0 - eφVec.ofLp 0 * ezVec.ofLp 2,
        eφVec.ofLp 0 * ezVec.ofLp 1 - eφVec.ofLp 1 * ezVec.ofLp 0] 0 +
      WithLp.ofLp p.1 1 * ![eφVec.ofLp 1 * ezVec.ofLp 2 - eφVec.ofLp 2 * ezVec.ofLp 1,
        eφVec.ofLp 2 * ezVec.ofLp 0 - eφVec.ofLp 0 * ezVec.ofLp 2,
        eφVec.ofLp 0 * ezVec.ofLp 1 - eφVec.ofLp 1 * ezVec.ofLp 0] 1 +
      WithLp.ofLp p.1 2 * ![eφVec.ofLp 1 * ezVec.ofLp 2 - eφVec.ofLp 2 * ezVec.ofLp 1,
        eφVec.ofLp 2 * ezVec.ofLp 0 - eφVec.ofLp 0 * ezVec.ofLp 2,
        eφVec.ofLp 0 * ezVec.ofLp 1 - eφVec.ofLp 1 * ezVec.ofLp 0] 2 = 1 := by
      simpa [eφVec, ezVec, x] using hdp
    rw [hdp']; norm_num
  obtain ⟨b, hb0, hb1, hb_ori⟩ := linearIndependent_and_orientation_of_cross_pos u₀ u₁ hpos_p
  let L : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) q :=
    mfderiv (𝓡 2) (𝓡 2) (ezawaSphereMap d) p
  have hG_diff : DifferentiableAt ℝ G p.1 :=
    e.symm.differentiableAt.comp _
      (((contDiff_ezawaMap d).differentiable (by simp) _).comp _ e.differentiableAt)
  have hL_comp (v : TangentSpace (𝓡 2) p) :
      mvfderiv (𝓡 2) ι q (L v) =
        fderiv ℝ (NormedSpace.normalize ∘ G) p.1 (mvfderiv (𝓡 2) ι p v) := by
    have hι_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι q :=
      (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt (𝓡 2) (𝓡 2) (ezawaSphereMap d) p :=
      (contMDiff_ezawaSphereMap d).mdifferentiableAt (by simp)
    have hιp_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p :=
      (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp)
    have hnorm_diff : DifferentiableAt ℝ (NormedSpace.normalize : EuclideanSpace ℝ (Fin 3) → _)
        (G p.1) := (hasFDerivAt_normalize_of_ne hGp_ne).differentiableAt
    calc mvfderiv (𝓡 2) ι q (L v)
        = mvfderiv (𝓡 2) (ι ∘ ezawaSphereMap d) p v := (mvfderiv_comp_apply p hι_md hf_md v).symm
      _ = fderiv ℝ (NormedSpace.normalize ∘ G) p.1 (mvfderiv (𝓡 2) ι p v) :=
          TauCeti.mvfderiv_comp_apply_of_differentiableAt (hnorm_diff.comp p.1 hG_diff) hιp_md v
  have hG_deriv (w : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ G p.1 w = WithLp.toLp 2 (fderiv ℝ (ezawaMap d) x (WithLp.ofLp w)) := by
    have h1 : HasFDerivAt (ezawaMap d ∘ e)
        ((fderiv ℝ (ezawaMap d) x).comp e.toContinuousLinearMap) p.1 :=
      (hasFDerivAt_ezawaMap d x).differentiableAt.hasFDerivAt.comp p.1 e.hasFDerivAt
    have h2 : HasFDerivAt G
        (e.symm.toContinuousLinearMap.comp ((fderiv ℝ (ezawaMap d) x).comp e.toContinuousLinearMap))
        p.1 := e.symm.hasFDerivAt.comp p.1 h1
    rw [h2.fderiv]; rfl
  have hnorm_G_deriv (w : EuclideanSpace ℝ (Fin 3))
      (horth : inner ℝ (G p.1) (fderiv ℝ G p.1 w) = 0) :
      fderiv ℝ (NormedSpace.normalize ∘ G) p.1 w = (2 : ℝ)⁻¹ • fderiv ℝ G p.1 w := by
    rw [((hasFDerivAt_normalize_of_ne hGp_ne).comp p.1 hG_diff.hasFDerivAt).fderiv]
    simp [horth, hGp_norm]
  have hLu₀ : mvfderiv (𝓡 2) ι q (L u₀) = (d : ℝ) • WithLp.toLp 2 ![-y 1, y 0, 0] := by
    have hGeφ : fderiv ℝ G p.1 eφVec =
        (d : ℝ) • WithLp.toLp 2 ![-(ezawaMap d x 1), ezawaMap d x 0, 0] := by
      rw [hG_deriv]
      have hez : ezawaZCLM (WithLp.ofLp eφVec) = Complex.I * ezawaZCLM x := by
        simp only [ezawaZCLM_apply, eφVec, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; linear_combination -(x 1 : ℂ) * Complex.I_sq
      have hprod : (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)) * ezawaZCLM (WithLp.ofLp eφVec) =
          (d : ℂ) * Complex.I * (2 * (ezawaZCLM x) ^ d) := by
        rw [hez]
        have hd1 : (ezawaZCLM x) ^ (d - 1) * ezawaZCLM x = (ezawaZCLM x) ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        calc (2 * (d : ℂ) * (ezawaZCLM x) ^ (d - 1)) * (Complex.I * ezawaZCLM x)
            = (d : ℂ) * Complex.I * (2 * ((ezawaZCLM x) ^ (d - 1) * ezawaZCLM x)) := by ring
          _ = (d : ℂ) * Complex.I * (2 * (ezawaZCLM x) ^ d) := by rw [hd1]
      rw [fderiv_ezawaMap_apply, hprod]
      simp only [ezawaZCLM_apply]; rw [← ezawaMap_complex_eq]
      ext i; fin_cases i <;> simp [eφVec, Complex.mul_re, Complex.mul_im]
    have horth : inner ℝ (G p.1) (fderiv ℝ G p.1 eφVec) = 0 := by
      rw [hGeφ, inner_smul_right, inner_euclidean_three_eq]
      change (d : ℝ) *
        (ezawaMap d x 0 * -(ezawaMap d x 1) + ezawaMap d x 1 * ezawaMap d x 0 +
          WithLp.ofLp (G p.1) 2 * 0) = 0
      ring
    rw [hL_comp, hu₀_img, hnorm_G_deriv eφVec horth, hGeφ, smul_comm]
    congr 1; ext i
    have hyi (j : Fin 3) : y j = (2 : ℝ)⁻¹ * ezawaMap d x j := by
      change WithLp.ofLp q.1 j = _; rw [hq_coe]; rfl
    fin_cases i
    · change (2 : ℝ)⁻¹ * -(ezawaMap d x 1) = -y 1; rw [hyi 1]; ring
    · change (2 : ℝ)⁻¹ * ezawaMap d x 0 = y 0; rw [hyi 0]
    · change (2 : ℝ)⁻¹ * 0 = 0; ring
  have hLu₁ : mvfderiv (𝓡 2) ι q (L u₁) = (2 : ℝ)⁻¹ • WithLp.toLp 2 ![0, 0, 1] := by
    have hGez : fderiv ℝ G p.1 ezVec = ezVec := by
      rw [hG_deriv, fderiv_ezawaMap_apply]
      have hz2 : ezawaZCLM (WithLp.ofLp ezVec) = 0 := by simp [ezVec]
      ext i; fin_cases i <;> simp [hz2, ezVec]
    have horth : inner ℝ (G p.1) (fderiv ℝ G p.1 ezVec) = 0 := by
      rw [hGez, inner_euclidean_three_eq]; simp [ezVec, hG2]
    rw [hL_comp, hu₁_img, hnorm_G_deriv ezVec horth, hGez]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_q : 0 < WithLp.ofLp q.1 ⬝ᵥ
      (WithLp.ofLp (mvfderiv (𝓡 2) ι q (L u₀)) ⨯₃ WithLp.ofLp (mvfderiv (𝓡 2) ι q (L u₁))) := by
    rw [hLu₀, hLu₁]
    have hdp' : WithLp.ofLp q.1 ⬝ᵥ
        (WithLp.ofLp ((d : ℝ) • WithLp.toLp 2 ![-y 1, y 0, 0]) ⨯₃
          WithLp.ofLp ((2 : ℝ)⁻¹ • WithLp.toLp 2 ![0, 0, 1])) =
        (d : ℝ) * (2 : ℝ)⁻¹ := by
      rw [cross_apply, dotProduct, Fin.sum_univ_three]
      change y 0 * (((d : ℝ) * y 0) * ((2 : ℝ)⁻¹ * 1) - ((d : ℝ) * 0) * ((2 : ℝ)⁻¹ * 0)) +
          y 1 * (((d : ℝ) * 0) * ((2 : ℝ)⁻¹ * 0) - ((d : ℝ) * (-y 1)) * ((2 : ℝ)⁻¹ * 1)) +
          WithLp.ofLp q.1 2 *
            (((d : ℝ) * (-y 1)) * ((2 : ℝ)⁻¹ * 0) - ((d : ℝ) * y 0) * ((2 : ℝ)⁻¹ * 0)) = _
      rw [hq2]; linear_combination ((d : ℝ) * (2 : ℝ)⁻¹) * hy_sq
    rw [hdp']; positivity
  obtain ⟨b', hb'0, hb'1, hb'_ori⟩ :=
    linearIndependent_and_orientation_of_cross_pos (L u₀) (L u₁) hpos_q
  have hbb' : ∀ i, L (b i) = b' i := fun i ↦ by fin_cases i <;> simp [hb0, hb1, hb'0, hb'1]
  let φ : TangentSpace (𝓡 2) p ≃ₗ[ℝ] TangentSpace (𝓡 2) q := b.equiv b' (Equiv.refl (Fin 2))
  have hL_lin : L.toLinearMap = φ.toLinearMap :=
    b.ext fun i ↦ by
      change L (b i) = φ (b i)
      rw [hbb' i]
      simp [φ]
  have hL_eq : (L : TangentSpace (𝓡 2) p → TangentSpace (𝓡 2) q) = φ :=
    funext fun v ↦ LinearMap.congr_fun hL_lin v
  have hL_bij : Function.Bijective L := by rw [hL_eq]; exact φ.bijective
  refine ⟨TauCeti.isRegularPoint_iff.2 hL_bij.2, ?_⟩
  rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff,
    TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b b' hbb',
    hb_ori, hb'_ori]
  exact iff_of_true rfl rfl

/-- Any point on the equator `q₂ = 0` of `S²` is a regular value of `ezawaSphereMap d` for
`d ≥ 1`. -/
theorem ezawaSphereMap_isRegularValue_of_equator {d : ℕ} (hd : 1 ≤ d)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hq2 : WithLp.ofLp q.1 2 = 0) :
    TauCeti.IsRegularValue (𝓡 2) (𝓡 2) (ezawaSphereMap d) q := by
  rw [TauCeti.isRegularValue_iff]
  intro p hp
  exact (ezawaSphereMap_equator_regular_and_sign hd (ezawaSphereMap_two_eq_zero_of hp hq2)).1

private theorem unit_complex_pow_eq_one_iff {d : ℕ} (hd : 1 ≤ d) {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ d = 1 ↔ ∃ p : Fin d,
      z = Complex.exp ((2 * Real.pi * (p : ℝ) / (d : ℝ)) * Complex.I) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hzd
    let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hθ2π : θ < 2 * Real.pi := by
      dsimp [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · linarith
    have hz_eq : z = Complex.exp (θ * Complex.I) := by
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at harg
      dsimp [θ]; split_ifs
      · exact harg.symm
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact harg.symm
    have hexp : Complex.exp (((d : ℝ) * θ) * Complex.I) = 1 := by
      rw [show ((d : ℝ) : ℂ) * (θ : ℂ) * Complex.I = (d : ℕ) * ((θ : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_nat_mul, ← hz_eq, hzd]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
    have hk_real : (d : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have hk_nn : 0 ≤ k := by
      have hle : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := by
        rw [← hk_real]; exact mul_nonneg (Nat.cast_nonneg d) hθ0
      exact_mod_cast nonneg_of_mul_nonneg_left hle (by positivity)
    have hk_lt : k < (d : ℤ) := by
      have hlt : (k : ℝ) * (2 * Real.pi) < (d : ℝ) * (2 * Real.pi) := by
        rw [← hk_real]; exact mul_lt_mul_of_pos_left hθ2π (Nat.cast_pos.mpr (by omega))
      exact_mod_cast lt_of_mul_lt_mul_right hlt (by positivity)
    let p : Fin d := ⟨k.toNat, by omega⟩
    have hθ_eq : θ = 2 * Real.pi * (p : ℝ) / (d : ℝ) := by
      have hkn : (p : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
      field_simp [hd_ne]; rw [mul_comm θ (d : ℝ), hk_real, ← hkn]; ring
    refine ⟨p, ?_⟩
    rw [hz_eq, hθ_eq]; push_cast; rfl
  · rintro ⟨p, rfl⟩
    rw [← Complex.exp_nat_mul,
      show (d : ℂ) * ((2 * Real.pi * (p : ℝ) / (d : ℝ)) * Complex.I) =
        (p : ℕ) * (2 * Real.pi * Complex.I) by
        calc (d : ℂ) * ((2 * (Real.pi : ℂ) * (p : ℂ) / (d : ℂ)) * Complex.I)
            = ((d : ℂ) / (d : ℂ)) * ((p : ℂ) * (2 * Real.pi * Complex.I)) := by ring
          _ = (p : ℕ) * (2 * Real.pi * Complex.I) := by
            rw [div_self (by exact_mod_cast hd_ne), one_mul],
      Complex.exp_nat_mul_two_pi_mul_I]

/-- The `p`-th equatorial preimage `(cos(2π p / d), sin(2π p / d), 0)` of `n₀ = (1, 0, 0)` under
`ezawaSphereMap d`. -/
def ezawaPreimageX (d : ℕ) (p : Fin d) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let θ : ℝ := 2 * Real.pi * (p : ℝ) / (d : ℝ)
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.cos_sq_add_sin_sq]⟩

theorem ezawaPreimageX_def (d : ℕ) (p : Fin d) :
    ezawaPreimageX d p =
      ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * (p : ℝ) / (d : ℝ)),
          Real.sin (2 * Real.pi * (p : ℝ) / (d : ℝ)), 0], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.cos_sq_add_sin_sq]⟩ := (rfl)

@[simp]
theorem ezawaPreimageX_two (d : ℕ) (p : Fin d) :
    WithLp.ofLp (ezawaPreimageX d p : EuclideanSpace ℝ (Fin 3)) 2 = 0 := (rfl)

private theorem ezawaPreimageX_inj (d : ℕ) : Function.Injective (ezawaPreimageX d) := by
  intro p q hpq
  let θp : ℝ := 2 * Real.pi * (p : ℝ) / (d : ℝ)
  let θq : ℝ := 2 * Real.pi * (q : ℝ) / (d : ℝ)
  have hc : Real.cos θp = Real.cos θq :=
    congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 0) hpq
  have hs : Real.sin θp = Real.sin θq :=
    congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 1) hpq
  have hexp : Complex.exp (θp * Complex.I) = Complex.exp (θq * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him : θp = θq + (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Fin.pos p)
  have hdiff : |(p : ℝ) - (q : ℝ)| < (d : ℝ) := by
    have hp_lt : (p : ℝ) < (d : ℝ) := Nat.cast_lt.mpr p.isLt
    have hq_lt : (q : ℝ) < (d : ℝ) := Nat.cast_lt.mpr q.isLt
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg (p : ℕ)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg (q : ℕ)
    rw [abs_lt]; constructor <;> linarith
  have hkd : ((p : ℝ) - (q : ℝ)) = (k : ℝ) * (d : ℝ) := by
    have hmul : 2 * Real.pi * ((p : ℝ) - (q : ℝ) - (k : ℝ) * (d : ℝ)) = 0 := by
      have : (d : ℝ) * (θp - θq - (k : ℝ) * (2 * Real.pi)) = 0 := by rw [him]; ring
      dsimp [θp, θq] at this; field_simp [hd_pos.ne'] at this; linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left (by positivity)]
  have hk0 : k = 0 := by
    by_contra hne
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs : (d : ℝ) ≤ |(k : ℝ) * (d : ℝ)| := by rw [abs_mul, abs_of_pos hd_pos]; nlinarith
    rw [← hkd] at habs; linarith
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hkd
  exact Fin.ext (by exact_mod_cast show (p : ℝ) = (q : ℝ) by linarith)

private theorem ezawaSphereMap_eq_of_equator_iff {d : ℕ}
    {x q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hq2 : WithLp.ofLp q.1 2 = 0) :
    ezawaSphereMap d x = q ↔
      WithLp.ofLp x.1 2 = 0 ∧
        ((WithLp.ofLp x.1 0 : ℂ) + Complex.I * (WithLp.ofLp x.1 1 : ℂ)) ^ d =
          (WithLp.ofLp q.1 0 : ℂ) + Complex.I * (WithLp.ofLp q.1 1 : ℂ) := by
  have hnorm_of : ∀ hx2 : WithLp.ofLp x.1 2 = 0,
      ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp x.1))‖ = 2 := by
    intro hx2
    have hsq : ‖WithLp.toLp 2 (ezawaMap d (WithLp.ofLp x.1))‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [ezawaMap_two, hx2, zero_pow two_ne_zero, add_zero, ezawaMap_sq_add_sq,
        sphere_equator_sq hx2, one_pow, mul_one]
    nlinarith [norm_nonneg (WithLp.toLp 2 (ezawaMap d (WithLp.ofLp x.1)))]
  constructor
  · intro hx
    have hx2 := ezawaSphereMap_two_eq_zero_of hx hq2
    refine ⟨hx2, ?_⟩
    have hn := hnorm_of hx2
    have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 0) hx
    have h1 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 1) hx
    rw [ezawaSphereMap_coord_eq, hn, ezawaMap_zero_eq_re] at h0
    rw [ezawaSphereMap_coord_eq, hn, ezawaMap_one_eq_im] at h1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]; linarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, one_mul, mul_zero, zero_add]; linarith
  · rintro ⟨hx2, hpow⟩
    have hn := hnorm_of hx2
    have hez0 : ezawaMap d (WithLp.ofLp x.1) 0 = 2 * WithLp.ofLp q.1 0 := by
      rw [ezawaMap_zero_eq_re, hpow]; simp
    have hez1 : ezawaMap d (WithLp.ofLp x.1) 1 = 2 * WithLp.ofLp q.1 1 := by
      rw [ezawaMap_one_eq_im, hpow]; simp
    apply Subtype.ext; ext i
    rw [ezawaSphereMap_coord_eq, hn]
    fin_cases i
    · dsimp; rw [hez0]; ring
    · dsimp; rw [hez1]; ring
    · simp [hx2, hq2]

/-- Exact characterization of the `d` preimages of `n₀ = (1, 0, 0)` under `ezawaSphereMap d`
for `d ≥ 1`, at angles `θ_p = 2π p / d` along the equator. -/
theorem ezawaSphereMap_preimage_eXSphere_iff {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ezawaSphereMap d x = eXSphere ↔ ∃ p : Fin d, x = ezawaPreimageX d p := by
  rw [ezawaSphereMap_eq_of_equator_iff (by simp [eXSphere])]
  have heX : (WithLp.ofLp eXSphere.1 0 : ℂ) + Complex.I * (WithLp.ofLp eXSphere.1 1 : ℂ) = 1 := by
    simp [eXSphere]
  rw [heX]
  constructor
  · rintro ⟨hx2, hpow⟩
    have hw : ‖(WithLp.ofLp x.1 0 : ℂ) + Complex.I * (WithLp.ofLp x.1 1 : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simpa [sq] using sphere_equator_sq hx2
    obtain ⟨p, hp⟩ := (unit_complex_pow_eq_one_iff hd hw).1 hpow
    have hp' : (WithLp.ofLp x.1 0 : ℂ) + Complex.I * (WithLp.ofLp x.1 1 : ℂ) =
        Complex.exp (((2 * Real.pi * (p : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hp]; push_cast; rfl
    refine ⟨p, Subtype.ext ?_⟩
    ext i; fin_cases i
    · simpa [ezawaPreimageX_def] using
        (congrArg Complex.re hp').trans (Complex.exp_ofReal_mul_I_re _)
    · simpa [ezawaPreimageX_def] using
        (congrArg Complex.im hp').trans (Complex.exp_ofReal_mul_I_im _)
    · simp [hx2, ezawaPreimageX_def]
  · rintro ⟨p, rfl⟩
    refine ⟨ezawaPreimageX_two d p, ?_⟩
    let θ : ℝ := 2 * Real.pi * (p : ℝ) / (d : ℝ)
    have hw_eq : (WithLp.ofLp (ezawaPreimageX d p).1 0 : ℂ) +
        Complex.I * (WithLp.ofLp (ezawaPreimageX d p).1 1 : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [ezawaPreimageX_def, Complex.exp_mul_I]
      change (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) = _
      rw [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    exact (unit_complex_pow_eq_one_iff hd (by rw [hw_eq, Complex.norm_exp_ofReal_mul_I])).2
      ⟨p, by simpa [θ] using hw_eq⟩

/-- Exact Brouwer degree of the Ezawa sphere map at `n₀ = (1, 0, 0)`: `deg(h_d) = d` for `d ≥ 1`. -/
theorem ezawaSphereMap_degree_eXSphere {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
      (ezawaSphereMap d) eXSphere = (d : ℤ) := by
  let s : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Finset.univ.image (ezawaPreimageX d)
  have hs : ∀ x, x ∈ s ↔ ezawaSphereMap d x = eXSphere := by
    intro x; rw [ezawaSphereMap_preimage_eXSphere_iff hd, Finset.mem_image]
    exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_univ p, hp.symm⟩⟩
  rw [TauCeti.degreeAtRegularValue_eq_sum hs,
    Finset.sum_image (fun _ _ _ _ h ↦ ezawaPreimageX_inj d h),
    Finset.sum_congr rfl fun p _ ↦
      (ezawaSphereMap_equator_regular_and_sign hd (ezawaPreimageX_two d p)).2]
  simp

/-- Exact Brouwer degree of the Ezawa sphere map at `n₀ = (0, 1, 0)`: `deg(h_d) = d` for `d ≥ 1`. -/
theorem ezawaSphereMap_degree_eYSphere {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
      (ezawaSphereMap d) eYSphere = (d : ℤ) := by
  have hx := ezawaSphereMap_isRegularValue_of_equator hd (by rfl : WithLp.ofLp eXSphere.1 2 = 0)
  have hy := ezawaSphereMap_isRegularValue_of_equator hd (by rfl : WithLp.ofLp eYSphere.1 2 = 0)
  rw [degreeAtRegularValue_sphere_eq_of_isRegularValue (contMDiff_ezawaSphereMap d) hy hx,
    ezawaSphereMap_degree_eXSphere hd]

/-- Characterization of the `d` preimages of `n₀ = (0, 1, 0)` under `ezawaSphereMap d` for `d ≥ 1`:
in polar coordinates `λ₁ - i λ₂ = exp(i θ)` (`eq:1328` sign-corrected), the preimage angles are
`θ_p = -π / (2d) + 2π p / d`. -/
theorem ezawaSphereMap_preimage_eYSphere_iff {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ezawaSphereMap d x = eYSphere ↔
      WithLp.ofLp x.1 2 = 0 ∧ ∃ p : Fin d,
        (WithLp.ofLp x.1 0 : ℂ) - Complex.I * (WithLp.ofLp x.1 1 : ℂ) =
          Complex.exp
            ((-Real.pi / (2 * (d : ℝ)) + 2 * Real.pi * (p : ℝ) / (d : ℝ)) * Complex.I) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 : ℂ := Complex.exp (((Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hc0_pow : c0 ^ d = Complex.I := by
    have hex : (d : ℂ) * (((Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      calc (d : ℂ) * (((Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) * Complex.I)
          = ((d : ℂ) / (d : ℂ)) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          rw [div_self (by exact_mod_cast hd_ne), one_mul]
    rw [← Complex.exp_nat_mul, hex, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [ezawaSphereMap_eq_of_equator_iff (by simp [eYSphere])]
  have heY : (WithLp.ofLp eYSphere.1 0 : ℂ) + Complex.I * (WithLp.ofLp eYSphere.1 1 : ℂ) =
      Complex.I := by simp [eYSphere]
  rw [heY]
  refine and_congr_right fun hx2 ↦ ?_
  let z : ℂ := (WithLp.ofLp x.1 0 : ℂ) - Complex.I * (WithLp.ofLp x.1 1 : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [z, sq] using sphere_equator_sq hx2
  have hconj : ((WithLp.ofLp x.1 0 : ℂ) + Complex.I * (WithLp.ofLp x.1 1 : ℂ)) ^ d = Complex.I ↔
      z ^ d = -Complex.I := by
    have hs : ((WithLp.ofLp x.1 0 : ℂ) + Complex.I * (WithLp.ofLp x.1 1 : ℂ)) ^ d =
        star (z ^ d) := by
      rw [star_pow]; congr 1; apply Complex.ext <;> simp [z]
    rw [hs]; constructor <;> intro h <;> simpa using congrArg star h
  rw [hconj]
  constructor
  · intro hz_pow
    have hzc0_norm : ‖z * c0‖ = 1 := by
      rw [norm_mul, hz_norm, one_mul]
      exact Complex.norm_exp_ofReal_mul_I (Real.pi / (2 * (d : ℝ)))
    have hzc0_pow : (z * c0) ^ d = 1 := by
      rw [mul_pow, hz_pow, hc0_pow, neg_mul, Complex.I_mul_I, neg_neg]
    obtain ⟨p, hp⟩ := (unit_complex_pow_eq_one_iff hd hzc0_norm).1 hzc0_pow
    refine ⟨p, ?_⟩
    have hzc : z = (z * c0) * Complex.exp (-(Real.pi / (2 * (d : ℝ))) * Complex.I) := by
      dsimp [c0]; rw [mul_assoc, ← Complex.exp_add]; push_cast
      rw [neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
    change z = _
    rw [hzc, hp, ← Complex.exp_add]; congr 1; push_cast; ring
  · rintro ⟨p, hp⟩
    dsimp only [z]
    rw [hp, ← Complex.exp_nat_mul]
    have hex : (d : ℂ) * ((-Real.pi / (2 * (d : ℝ)) +
        2 * Real.pi * (p : ℝ) / (d : ℝ)) * Complex.I) =
        (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I + (p : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [(by exact_mod_cast hd_ne : (d : ℂ) ≠ 0)]
    rw [hex, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- **Chern numbers of the Ezawa `h · Ŝ` model** (`eq:chern_model`):
for `d ≥ 1` and regular value `n₀ = (1, 0, 0)` (or `(0, 1, 0)`), `C_{m_S}(h_d) = -2 m_S d`. -/
theorem ezawa_chernNumber_eq (mS : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    sphereChernNumber
        (TauCeti.SmoothForm.mpullback (ezawaSphereMap d) (contMDiff_ezawaSphereMap d)
          (spinTargetBerryCurv mS)) = -2 * mS * (d : ℝ) := by
  have hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) (ezawaSphereMap d) eXSphere :=
    ezawaSphereMap_isRegularValue_of_equator hd (by simp [eXSphere])
  rw [chernNumber_mpullback_eq_neg_two_mul_degree mS (contMDiff_ezawaSphereMap d) hy,
    ezawaSphereMap_degree_eXSphere hd]
  norm_cast

/-! ### Appendix A: Moyal quantization, Poisson brackets, and McCoy's theorem -/

private theorem moyalStar_X_zero_mul_left (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    Analysis.Microlocal.moyalStar ε (X 0 * a) b =
      X 0 * Analysis.Microlocal.moyalStar ε a b +
        (Complex.I * ε / 2) • Analysis.Microlocal.moyalStar ε a (pderiv 1 b) := by
  have hx : X 0 * a =
      Analysis.Microlocal.moyalStar ε (X 0) a - (Complex.I * ε / 2) • pderiv 1 a := by
    rw [Analysis.Microlocal.moyalStar_X_zero_left]; abel
  rw [hx, sub_eq_add_neg, Analysis.Microlocal.moyalStar_add_left, ← neg_smul,
    Analysis.Microlocal.moyalStar_smul_left, Analysis.Microlocal.moyalStar_assoc,
    Analysis.Microlocal.moyalStar_X_zero_left, Analysis.Microlocal.pderiv_moyalStar, smul_add]
  module

private theorem moyalStar_X_one_mul_left (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    Analysis.Microlocal.moyalStar ε (X 1 * a) b =
      X 1 * Analysis.Microlocal.moyalStar ε a b -
        (Complex.I * ε / 2) • Analysis.Microlocal.moyalStar ε a (pderiv 0 b) := by
  have hx : X 1 * a =
      Analysis.Microlocal.moyalStar ε (X 1) a + (Complex.I * ε / 2) • pderiv 0 a := by
    rw [Analysis.Microlocal.moyalStar_X_one_left]; abel
  rw [hx, Analysis.Microlocal.moyalStar_add_left, Analysis.Microlocal.moyalStar_smul_left,
    Analysis.Microlocal.moyalStar_assoc, Analysis.Microlocal.moyalStar_X_one_left,
    Analysis.Microlocal.pderiv_moyalStar, smul_add]
  module

/-- The canonical phase-space Poisson bracket `{a, b} = ∂_x a ∂_ξ b - ∂_ξ a ∂_x b` on
`MvPolynomial (Fin 2) ℂ`. -/
def poissonBracket (a b : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b

theorem poissonBracket_def (a b : MvPolynomial (Fin 2) ℂ) :
    poissonBracket a b = pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b := (rfl)

theorem poissonBracket_anticomm (a b : MvPolynomial (Fin 2) ℂ) :
    poissonBracket a b = -poissonBracket b a := by
  simp only [poissonBracket_def]; ring

private theorem poissonBracket_mul_X_zero_left (a b : MvPolynomial (Fin 2) ℂ) :
    poissonBracket (a * X 0) b = X 0 * poissonBracket a b + a * pderiv 1 b := by
  simp only [poissonBracket_def, pderiv_mul, pderiv_X, Pi.single_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, mul_one, mul_zero, add_zero]
  ring

private theorem poissonBracket_mul_X_one_left (a b : MvPolynomial (Fin 2) ℂ) :
    poissonBracket (a * X 1) b = X 1 * poissonBracket a b - a * pderiv 0 b := by
  simp only [poissonBracket_def, pderiv_mul, pderiv_X, Pi.single_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, mul_one, mul_zero]
  ring

private theorem sum_range_ite_eq {M : Type*} [AddCommMonoid M]
    (N L : ℕ) (hNL : N ≤ L) (f : ℕ → M) :
    (∑ k ∈ Finset.range L, if k < N then f k else 0) = ∑ k ∈ Finset.range N, f k := by
  symm
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).symm.trans
    (Finset.sum_subset (Finset.range_mono hNL) fun k _ hk ↦ ?_)
  · simp [Finset.mem_range.1 hk]
  · simp only [Finset.mem_range, not_lt] at hk
    simp [hk]

private theorem moyalStar_mul_X_combine (x_i a b pb₀ ab₁ pb₁ : MvPolynomial (Fin 2) ℂ)
    (N₁ N₂ : ℕ) (c₁ c₂ : ℕ → MvPolynomial (Fin 2) ℂ) (s : ℂ) :
    ∃ N : ℕ, ∃ c : ℕ → MvPolynomial (Fin 2) ℂ, ∀ ε : ℂ,
      x_i * (a * b + (Complex.I * ε / 2) • pb₀ + ε ^ 2 • ∑ k ∈ Finset.range N₁, ε ^ k • c₁ k) +
        (s * (Complex.I * ε / 2)) •
          (ab₁ + (Complex.I * ε / 2) • pb₁ + ε ^ 2 • ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k) =
        a * x_i * b + (Complex.I * ε / 2) • (x_i * pb₀ + s • ab₁) +
          ε ^ 2 • ∑ k ∈ Finset.range N, ε ^ k • c k := by
  let M := max N₁ N₂
  let c : ℕ → MvPolynomial (Fin 2) ℂ := fun k ↦
    (if k < N₁ then x_i * c₁ k else 0) +
      (if k = 0 then (-(s * (4 : ℂ)⁻¹)) • pb₁ else 0) +
      (match k with | 0 => 0 | j + 1 => if j < N₂ then (s * (Complex.I / 2)) • c₂ j else 0)
  refine ⟨M + 1, c, fun ε ↦ ?_⟩
  have hs₁ : (∑ k ∈ Finset.range (M + 1), ε ^ k • if k < N₁ then x_i * c₁ k else 0) =
      x_i * ∑ k ∈ Finset.range N₁, ε ^ k • c₁ k := by
    simp_rw [smul_ite, smul_zero, ← mul_smul_comm]
    rw [sum_range_ite_eq N₁ (M + 1) (Nat.le_succ_of_le (le_max_left N₁ N₂)), Finset.mul_sum]
  have hs₀ : (∑ k ∈ Finset.range (M + 1),
        ε ^ k • if k = 0 then (-(s * (4 : ℂ)⁻¹)) • pb₁ else 0) =
      (-(s * (4 : ℂ)⁻¹)) • pb₁ := by
    simp_rw [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hs₂ : (∑ k ∈ Finset.range (M + 1), ε ^ k •
        match k with | 0 => 0 | j + 1 => if j < N₂ then (s * (Complex.I / 2)) • c₂ j else 0) =
      (s * (Complex.I * ε / 2)) • ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k := by
    rw [Finset.sum_range_succ']
    simp only [smul_zero, add_zero, pow_succ', smul_ite]
    rw [sum_range_ite_eq N₂ M (le_max_right N₁ N₂), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  have hsum : (∑ k ∈ Finset.range (M + 1), ε ^ k • c k) =
      x_i * (∑ k ∈ Finset.range N₁, ε ^ k • c₁ k) + (-(s * (4 : ℂ)⁻¹)) • pb₁ +
        (s * (Complex.I * ε / 2)) • (∑ k ∈ Finset.range N₂, ε ^ k • c₂ k) := by
    simp only [c, smul_add, Finset.sum_add_distrib, hs₁, hs₀, hs₂]
  have hI2 : (s * (Complex.I * ε / 2)) • ((Complex.I * ε / 2) • pb₁) =
      ε ^ 2 • ((-(s * (4 : ℂ)⁻¹)) • pb₁) := by
    rw [smul_smul, smul_smul]; congr 1
    linear_combination (s * ε ^ 2 / 4) * Complex.I_sq
  have hrem : (s * (Complex.I * ε / 2)) • (ε ^ 2 • ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k) =
      ε ^ 2 • ((s * (Complex.I * ε / 2)) • ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hlin : (s * (Complex.I * ε / 2)) • ab₁ = (Complex.I * ε / 2) • (s • ab₁) := by
    rw [mul_comm s (Complex.I * ε / 2), smul_smul]
  rw [hsum, mul_add, mul_add, smul_add, smul_add, hI2, hrem, hlin,
    mul_smul_comm (ε ^ 2) x_i, mul_smul_comm (Complex.I * ε / 2) x_i,
    smul_add, smul_add, ← mul_assoc x_i a b, mul_comm x_i a]
  module

/-- Semiclassical `ε`-expansion of the Moyal star product through order `O(ε)` with `ε`-independent
polynomial remainder (`sec:operator-symbol`). -/
theorem moyalStar_first_order_expansion (a b : MvPolynomial (Fin 2) ℂ) :
    ∃ N : ℕ, ∃ c : ℕ → MvPolynomial (Fin 2) ℂ, ∀ ε : ℂ,
      Analysis.Microlocal.moyalStar ε a b =
        a * b + (Complex.I * ε / 2) • poissonBracket a b +
          ε ^ 2 • ∑ k ∈ Finset.range N, ε ^ k • c k := by
  induction a using MvPolynomial.induction_on generalizing b with
  | C r =>
    refine ⟨0, 0, fun ε ↦ ?_⟩
    rw [← mul_one (C r), ← smul_eq_C_mul, Analysis.Microlocal.moyalStar_smul_left,
      Analysis.Microlocal.moyalStar_one_left]
    simp [poissonBracket_def]
  | add a₁ a₂ ih₁ ih₂ =>
    obtain ⟨N₁, c₁, h₁⟩ := ih₁ b
    obtain ⟨N₂, c₂, h₂⟩ := ih₂ b
    refine ⟨max N₁ N₂, fun k ↦ (if k < N₁ then c₁ k else 0) + (if k < N₂ then c₂ k else 0),
      fun ε ↦ ?_⟩
    rw [Analysis.Microlocal.moyalStar_add_left, h₁, h₂]
    have hpb : poissonBracket (a₁ + a₂) b = poissonBracket a₁ b + poissonBracket a₂ b := by
      simp only [poissonBracket_def, map_add]; ring
    have hsum : (∑ k ∈ Finset.range (max N₁ N₂),
          ε ^ k • ((if k < N₁ then c₁ k else 0) + (if k < N₂ then c₂ k else 0))) =
        (∑ k ∈ Finset.range N₁, ε ^ k • c₁ k) + ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k := by
      simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
      rw [sum_range_ite_eq N₁ (max N₁ N₂) (le_max_left N₁ N₂),
        sum_range_ite_eq N₂ (max N₁ N₂) (le_max_right N₁ N₂)]
    rw [hpb, hsum, add_mul, smul_add, smul_add]
    module
  | mul_X a i ih =>
    obtain ⟨N₁, c₁, h₁⟩ := ih b
    fin_cases i
    · obtain ⟨N₂, c₂, h₂⟩ := ih (pderiv 1 b)
      obtain ⟨N, c, hc⟩ := moyalStar_mul_X_combine (X 0) a b (poissonBracket a b)
        (a * pderiv 1 b) (poissonBracket a (pderiv 1 b)) N₁ N₂ c₁ c₂ 1
      refine ⟨N, c, fun ε ↦ ?_⟩
      change Analysis.Microlocal.moyalStar ε (a * X 0) b =
        a * X 0 * b + (Complex.I * ε / 2) • poissonBracket (a * X 0) b +
          ε ^ 2 • ∑ k ∈ Finset.range N, ε ^ k • c k
      rw [poissonBracket_mul_X_zero_left]
      conv_lhs => rw [mul_comm a (X 0), moyalStar_X_zero_mul_left, h₁, h₂]
      simpa only [one_mul, one_smul] using hc ε
    · obtain ⟨N₂, c₂, h₂⟩ := ih (pderiv 0 b)
      obtain ⟨N, c, hc⟩ := moyalStar_mul_X_combine (X 1) a b (poissonBracket a b)
        (a * pderiv 0 b) (poissonBracket a (pderiv 0 b)) N₁ N₂ c₁ c₂ (-1)
      refine ⟨N, c, fun ε ↦ ?_⟩
      change Analysis.Microlocal.moyalStar ε (a * X 1) b =
        a * X 1 * b + (Complex.I * ε / 2) • poissonBracket (a * X 1) b +
          ε ^ 2 • ∑ k ∈ Finset.range N, ε ^ k • c k
      rw [poissonBracket_mul_X_one_left]
      conv_lhs =>
        rw [mul_comm a (X 1), moyalStar_X_one_mul_left, h₁, h₂,
          sub_eq_add_neg (X 1 * _), ← neg_smul,
          show -(Complex.I * ε / 2) = (-1 : ℂ) * (Complex.I * ε / 2) by ring]
      simpa only [neg_one_smul, ← sub_eq_add_neg] using hc ε

/-- First-order commutator identity `[a, b]_⋆ = i ε {a, b} + O(ε²)` for the Moyal star
bracket (`sec:operator-symbol`, L1873). -/
theorem moyalStar_comm_first_order (a b : MvPolynomial (Fin 2) ℂ) :
    ∃ N : ℕ, ∃ c : ℕ → MvPolynomial (Fin 2) ℂ, ∀ ε : ℂ,
      Analysis.Microlocal.moyalStar ε a b - Analysis.Microlocal.moyalStar ε b a =
        (Complex.I * ε) • poissonBracket a b + ε ^ 2 • ∑ k ∈ Finset.range N, ε ^ k • c k := by
  obtain ⟨N₁, c₁, h₁⟩ := moyalStar_first_order_expansion a b
  obtain ⟨N₂, c₂, h₂⟩ := moyalStar_first_order_expansion b a
  refine ⟨max N₁ N₂, fun k ↦ (if k < N₁ then c₁ k else 0) - (if k < N₂ then c₂ k else 0),
    fun ε ↦ ?_⟩
  have hsum : (∑ k ∈ Finset.range (max N₁ N₂),
        ε ^ k • ((if k < N₁ then c₁ k else 0) - (if k < N₂ then c₂ k else 0))) =
      (∑ k ∈ Finset.range N₁, ε ^ k • c₁ k) - ∑ k ∈ Finset.range N₂, ε ^ k • c₂ k := by
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
    rw [sum_range_ite_eq N₁ (max N₁ N₂) (le_max_left N₁ N₂),
      sum_range_ite_eq N₂ (max N₁ N₂) (le_max_right N₁ N₂)]
  rw [h₁, h₂, hsum, poissonBracket_anticomm b a, mul_comm b a, smul_neg, smul_sub]
  have hhalf : (Complex.I * ε / 2) • poissonBracket a b -
      (-((Complex.I * ε / 2) • poissonBracket a b)) = (Complex.I * ε) • poissonBracket a b := by
    rw [sub_neg_eq_add, ← add_smul, add_halves]
  rw [← hhalf]; module

/-- Classical limit `ε = 0` of the Moyal star product (`sec:operator-symbol`). -/
theorem moyalStar_classical_limit (a b : MvPolynomial (Fin 2) ℂ) :
    Analysis.Microlocal.moyalStar 0 a b = a * b :=
  Analysis.Microlocal.moyalStar_zero a b

/-- Operator commutator in terms of the Moyal star bracket at `ε = 1` (`eq:moyal`). -/
theorem weylPolyOp_comm_eq (a b : MvPolynomial (Fin 2) ℂ) :
    Analysis.Microlocal.weylPolyOp a ∘L Analysis.Microlocal.weylPolyOp b -
        Analysis.Microlocal.weylPolyOp b ∘L Analysis.Microlocal.weylPolyOp a =
      Analysis.Microlocal.weylPolyOp
        (Analysis.Microlocal.moyalStar 1 a b - Analysis.Microlocal.moyalStar 1 b a) := by
  rw [map_sub, Analysis.Microlocal.weylPolyOp_moyalStar, Analysis.Microlocal.weylPolyOp_moyalStar]

/-- Weyl quantization of `x + i p` gives `√2 a` (`eq:Weyl_transform`, L1876). -/
theorem weylPolyOp_annihil_symbol :
    Analysis.Microlocal.weylPolyOp (X 0 + Complex.I • X 1) = (Real.sqrt 2 : ℂ) • annihilOp := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [map_add, map_smul, Analysis.Microlocal.weylPolyOp_X_zero,
    Analysis.Microlocal.weylPolyOp_X_one, annihilOp_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Weyl quantization of `x - i p` gives `√2 a†` (`eq:Weyl_transform`, L1877). -/
theorem weylPolyOp_create_symbol :
    Analysis.Microlocal.weylPolyOp (X 0 - Complex.I • X 1) = (Real.sqrt 2 : ℂ) • createOp := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [map_sub, map_smul, Analysis.Microlocal.weylPolyOp_X_zero,
    Analysis.Microlocal.weylPolyOp_X_one, createOp_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Normalized Weyl symbol correspondence `(x + i p) / √2 ↔ a`. -/
theorem weylPolyOp_normAnnihil_symbol :
    Analysis.Microlocal.weylPolyOp (((Real.sqrt 2 : ℂ)⁻¹) • (X 0 + Complex.I • X 1)) =
      annihilOp := by
  rw [map_smul, weylPolyOp_annihil_symbol, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))), one_smul]

/-- Normalized Weyl symbol correspondence `(x - i p) / √2 ↔ a†`. -/
theorem weylPolyOp_normCreate_symbol :
    Analysis.Microlocal.weylPolyOp (((Real.sqrt 2 : ℂ)⁻¹) • (X 0 - Complex.I • X 1)) =
      createOp := by
  rw [map_smul, weylPolyOp_create_symbol, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))), one_smul]

/-- Repaired inductive step of McCoy's theorem (`eq:induction`, L1908–1910): the two `O(ε)`
cross-derivative contributions `(± iε/2) k α β (α x + β p)^{k - 1}` cancel identically. -/
theorem moyalStar_linear_pow_right_step (ε α β : ℂ) (k : ℕ) :
    Analysis.Microlocal.moyalStar ε ((α • X 0 + β • X 1) ^ k) (α • X 0 + β • X 1) =
        (α • X 0 + β • X 1) ^ k * (α • X 0 + β • X 1) +
          ((Complex.I * ε / 2) * (k : ℂ) * α * β) • (α • X 0 + β • X 1) ^ (k - 1) -
          ((Complex.I * ε / 2) * (k : ℂ) * α * β) • (α • X 0 + β • X 1) ^ (k - 1) ∧
      Analysis.Microlocal.moyalStar ε ((α • X 0 + β • X 1) ^ k) (α • X 0 + β • X 1) =
        (α • X 0 + β • X 1) ^ (k + 1) := by
  let L : MvPolynomial (Fin 2) ℂ := α • X 0 + β • X 1
  have hstep : Analysis.Microlocal.moyalStar ε (L ^ k) L =
      L ^ k * L + ((Complex.I * ε / 2) * (k : ℂ) * α * β) • L ^ (k - 1) -
        ((Complex.I * ε / 2) * (k : ℂ) * α * β) • L ^ (k - 1) := by
    rw [Analysis.Microlocal.moyalStar_add_right, Analysis.Microlocal.moyalStar_smul_right,
      Analysis.Microlocal.moyalStar_smul_right, Analysis.Microlocal.moyalStar_X_zero_right,
      Analysis.Microlocal.moyalStar_X_one_right]
    cases k with
    | zero => simp [L]
    | succ m =>
      have hpL0 : pderiv 0 L = C α := by simp [L, pderiv_X, smul_eq_C_mul]
      have hpL1 : pderiv 1 L = C β := by simp [L, pderiv_X, smul_eq_C_mul]
      have hp0 : pderiv 0 (L ^ (m + 1)) = ((m + 1 : ℕ) : ℂ) • (α • L ^ m) := by
        rw [pderiv_pow, hpL0]
        simp only [Nat.add_sub_cancel, smul_eq_C_mul, map_natCast]
        ring
      have hp1 : pderiv 1 (L ^ (m + 1)) = ((m + 1 : ℕ) : ℂ) • (β • L ^ m) := by
        rw [pderiv_pow, hpL1]
        simp only [Nat.add_sub_cancel, smul_eq_C_mul, map_natCast]
        ring
      rw [hp0, hp1, Nat.succ_sub_one, smul_sub, smul_add, mul_add]
      simp only [smul_eq_C_mul, map_mul, map_natCast]
      ring
  refine ⟨hstep, ?_⟩
  rw [hstep, add_sub_cancel_right, ← pow_succ]

/-- **McCoy's theorem** (`eq:induction`, L1914): polynomial Weyl quantization maps commutative
powers of linear symbols to operator powers. -/
theorem weylPolyOp_mccoy (α β : ℂ) (d : ℕ) :
    Analysis.Microlocal.weylPolyOp ((α • X 0 + β • X 1) ^ d) =
      (α • Analysis.Microlocal.posOp + β • Analysis.Microlocal.momOp) ^ d :=
  Analysis.Microlocal.weylPolyOp_linear_pow α β d

/-- Symbol-operator correspondence for powers of the annihilation operator (`eq:symbol_ad1`):
`Op[((x + i p) / √2)^d] = a^d`. -/
theorem weylPolyOp_annihil_pow (d : ℕ) :
    Analysis.Microlocal.weylPolyOp
        ((((Real.sqrt 2 : ℂ)⁻¹) • (X 0 + Complex.I • X 1)) ^ d) = annihilOp ^ d := by
  have hlin : ((Real.sqrt 2 : ℂ)⁻¹) • ((X 0 : MvPolynomial (Fin 2) ℂ) + Complex.I • X 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • X 0 + ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • X 1 := by
    rw [smul_add, smul_smul]
  rw [hlin, weylPolyOp_mccoy, annihilOp_def, smul_add, smul_smul]

/-- Symbol-operator correspondence for powers of the creation operator (`eq:symbol_ad2`):
`Op[((x - i p) / √2)^d] = (a†)^d`. -/
theorem weylPolyOp_create_pow (d : ℕ) :
    Analysis.Microlocal.weylPolyOp
        ((((Real.sqrt 2 : ℂ)⁻¹) • (X 0 - Complex.I • X 1)) ^ d) = createOp ^ d := by
  have hlin : ((Real.sqrt 2 : ℂ)⁻¹) • ((X 0 : MvPolynomial (Fin 2) ℂ) - Complex.I • X 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • X 0 + (-(Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • X 1 := by
    rw [smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul]
    congr 2; ring
  rw [hlin, weylPolyOp_mccoy, createOp_def, smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul]
  congr 3; ring

/-- Integral Weyl quantization representation of `(a^d u)(x)` via `TauCeti.weylQuantizeValue`
(`eq:Weyl_transform`, `eq:symbol_ad1`). -/
theorem annihilOp_pow_eq_weylQuantizeValue (d : ℕ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (annihilOp ^ d) u x =
      TauCeti.weylQuantizeValue
        (fun q : ℝ × ℝ ↦
          (((Real.sqrt 2 : ℂ)⁻¹ * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) ^ d) •
            ContinuousLinearMap.id ℂ ℂ) u x := by
  rw [← weylPolyOp_annihil_pow d, Analysis.Microlocal.weylPolyOp_eq_weylQuantizeValue]
  congr 1; funext q
  simp
  congr 2
  ring

end Papers.arxiv_2110_13024

end
