module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, Aamir Hamid Dar,
   "Uncertainty Principles for Quaternion Linear Canonical S Transform", arXiv:2110.02170 (v1),
   https://arxiv.org/abs/2110.02170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# One-Dimensional LCT and LCST Preliminaries

This module formalizes Sections 2.1–2.2 of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
covering the 1D linear canonical transform (LCT) with inversion and the 1D linear canonical
S-transform (LCST) with repaired inversion (`lcst1DFreq`), Fourier specializations, and a smooth
Gaussian counterexample (`lcst1D_inv_literal_ne_example`) for the literal variable clash in
equations (2.4)–(2.5).

## Main declarations

* `Papers.arxiv_2110_02170.lct1D`, `Papers.arxiv_2110_02170.lct1DInv`,
  `Papers.arxiv_2110_02170.lcst1D`, `Papers.arxiv_2110_02170.lcst1DFreq`,
  `Papers.arxiv_2110_02170.lct1D_def`, `Papers.arxiv_2110_02170.lct1DInv_def`,
  `Papers.arxiv_2110_02170.lcst1D_def`, `Papers.arxiv_2110_02170.lcst1DFreq_def`,
  `Papers.arxiv_2110_02170.lcst1D_eq_lct1D`,
  `Papers.arxiv_2110_02170.lcst1D_eq_lct1D_of_real`,
  `Papers.arxiv_2110_02170.lcst1DFreq_eq_lct1D`,
  `Papers.arxiv_2110_02170.lctKernel_fourierMatrix`,
  `Papers.arxiv_2110_02170.lct1D_fourierMatrix_eq`,
  `Papers.arxiv_2110_02170.lct1DInv_fourierMatrix_eq`,
  `Papers.arxiv_2110_02170.lcst1D_fourierMatrix_eq`: 1D LCT, inverse 1D LCT, 1D LCST, and
  Fourier specializations.
* `Papers.arxiv_2110_02170.lct1DInv_lct1D_ae`,
  `Papers.arxiv_2110_02170.lct1DInv_lct1D_of_continuous`,
  `Papers.arxiv_2110_02170.integrable_mul_star_sub_real_of_memLp`,
  `Papers.arxiv_2110_02170.lct1DInv_lcst1D_ae`,
  `Papers.arxiv_2110_02170.lct1DInv_lcst1D_of_continuous`,
  `Papers.arxiv_2110_02170.lcst1D_inv_literal_ne_example`: 1D LCT and repaired 1D LCST inversion
  theorems for arbitrary pure imaginary unit quaternions, together with a Gaussian counterexample
  for the literal variable clash in eqs. (2.4)–(2.5).

## Source correspondence

Corresponds to `main.tex`, Sections 2.1–2.2:
* Section 2.1, eqs. (2.1)–(2.3): `lct1D`, `lct1DInv`, `lct1DInv_lct1D_ae`,
  `lct1DInv_lct1D_of_continuous`, `Quaternion.lctKernel`.
* Section 2.2, eqs. (2.4)–(2.5) and Stockwell specialization: `lcst1D`, `lcst1DFreq`,
  `lcst1D_eq_lct1D`, `lcst1D_eq_lct1D_of_real`, `lcst1DFreq_eq_lct1D`, `lct1D_fourierMatrix_eq`,
  `lct1DInv_fourierMatrix_eq`, `lcst1D_fourierMatrix_eq`, `lct1DInv_lcst1D_ae`,
  `lct1DInv_lcst1D_of_continuous`, `lcst1D_inv_literal_ne_example`.

## Formalization Notes

* Literal 1D LCST variable clash and inversion in eqs. (2.4)–(2.5):
  `main.tex` (Section 2.2, lines 118–127) evaluates
  `\overline{\psi(u - x, w)}` and `K_M^{\mu_1}(x, u)` at the same variable `u`, while integrating
  over `dw` against `K_M^{-\mu_1}(x, u)` in eq. (2.5). The frequency-separated transform
  `lcst1DFreq` (`w`-independent window `ψ : ℝ → ℍ` and frequency kernel `K_M^u(x, w)`) admits
  exact `lct1DInv` inversion (`lct1DInv_lcst1D_ae`, `lct1DInv_lcst1D_of_continuous`), whereas
  `lcst1D_inv_literal_ne_example` exhibits a smooth unit Gaussian for which the literal
  `dw`-integrand is not integrable and integrating over `v` also fails to recover the product.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open Quaternion MeasureTheory Filter
open scoped Quaternion Topology FourierTransform SchwartzMap

/-! ### 1. One-dimensional LCT and LCST preliminaries and inversion (Sections 2.1–2.2) -/

/-- The one-dimensional linear canonical transform of `f : ℝ → ℍ` with parameter matrix
`M : Matrix.SpecialLinearGroup (Fin 2) ℝ` (`M 0 1 ≠ 0`) and imaginary quaternion unit `u`. -/
def lct1D (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ)
    (f : ℝ → ℍ) (w : ℝ) : ℍ :=
  ∫ x : ℝ, f x * lctKernel M hB u x w

/-- The inverse one-dimensional linear canonical transform of `g : ℝ → ℍ` with parameter matrix
`M : Matrix.SpecialLinearGroup (Fin 2) ℝ` (`M 0 1 ≠ 0`) and imaginary quaternion unit `u`. -/
def lct1DInv (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ)
    (g : ℝ → ℍ) (x : ℝ) : ℍ :=
  ∫ w : ℝ, g w * lctKernel M hB (-u) x w

/-- The one-dimensional linear canonical S-transform of `f : ℝ → ℍ` with respect to a
two-argument window `ψ : ℝ → ℝ → ℍ`, parameter matrix `M : Matrix.SpecialLinearGroup (Fin 2) ℝ`
(`M 0 1 ≠ 0`), and imaginary quaternion unit `u`. -/
def lcst1D (ψ : ℝ → ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) : ℍ :=
  ∫ x : ℝ, f x * star (ψ (v - x) w) * lctKernel M hB u x v

/-- Frequency-separated one-dimensional linear canonical S-transform with a single-variable window
`ψ : ℝ → ℍ`, evaluating the LCT kernel at the frequency argument `w`. -/
def lcst1DFreq (ψ : ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) : ℍ :=
  ∫ x : ℝ, f x * star (ψ (v - x)) * lctKernel M hB u x w

/-- Definitional expansion of `lct1D`. -/
theorem lct1D_def (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ)
    (f : ℝ → ℍ) (w : ℝ) :
    lct1D M hB u f w = ∫ x : ℝ, f x * lctKernel M hB u x w := (rfl)

/-- Definitional expansion of `lct1DInv`. -/
theorem lct1DInv_def (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ)
    (g : ℝ → ℍ) (x : ℝ) :
    lct1DInv M hB u g x = ∫ w : ℝ, g w * lctKernel M hB (-u) x w := (rfl)

/-- Definitional expansion of `lcst1D`. -/
theorem lcst1D_def (ψ : ℝ → ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) :
    lcst1D ψ M hB u f v w = ∫ x : ℝ, f x * star (ψ (v - x) w) * lctKernel M hB u x v := (rfl)

/-- Definitional expansion of `lcst1DFreq`. -/
theorem lcst1DFreq_def (ψ : ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) :
    lcst1DFreq ψ M hB u f v w = ∫ x : ℝ, f x * star (ψ (v - x)) * lctKernel M hB u x w := (rfl)

/-- Identification of `lcst1D` with `lct1D` evaluated on the windowed signal
`x ↦ f x * star (ψ (v - x) w)`. -/
theorem lcst1D_eq_lct1D (ψ : ℝ → ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) :
    lcst1D ψ M hB u f v w = lct1D M hB u (fun x ↦ f x * star (ψ (v - x) w)) v := by
  rw [lcst1D_def, lct1D_def]

/-- For real-valued signals and windows, `lcst1D` simplifies to `lct1D` of the real product. -/
theorem lcst1D_eq_lct1D_of_real (ψ : ℝ → ℝ → ℝ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (u : ℍ) (f : ℝ → ℝ) (v w : ℝ) :
    lcst1D (fun t s ↦ (ψ t s : ℍ)) M hB u (fun x ↦ (f x : ℍ)) v w =
      lct1D M hB u (fun x ↦ ((f x * ψ (v - x) w : ℝ) : ℍ)) v := by
  rw [lcst1D_eq_lct1D]
  simp only [star_coe, coe_mul]

/-- Factorization of `lcst1DFreq` as the 1D LCT of the windowed signal
`x ↦ f x * star (ψ (v - x))`. -/
theorem lcst1DFreq_eq_lct1D (ψ : ℝ → ℍ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) :
    lcst1DFreq ψ M hB u f v w = lct1D M hB u (fun x ↦ f x * star (ψ (v - x))) w := by
  rw [lcst1DFreq_def, lct1D_def]

private lemma exp_smul_add (α β : ℝ) (u : ℍ) :
    NormedSpace.exp ((α + β) • u) = NormedSpace.exp (α • u) * NormedSpace.exp (β • u) := by
  have hcomm : Commute (α • u) (β • u) := ((Commute.refl u).smul_left α).smul_right β
  have hrad := (NormedSpace.expSeries_radius_eq_top ℝ ℍ).symm
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (hrad ▸ edist_lt_top _ _) (hrad ▸ edist_lt_top _ _)

private def rightMulExpCLE (c : ℝ) (hc : c ≠ 0) (α : ℝ) (u : ℍ) : ℍ ≃L[ℝ] ℍ where
  toFun q := q * (c • NormedSpace.exp (α • u))
  invFun q := q * (c⁻¹ • NormedSpace.exp ((-α) • u))
  map_add' p q := add_mul p q _
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  left_inv q := by
    dsimp only
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [inv_mul_cancel₀ hc, one_smul, mul_assoc, ← exp_smul_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  right_inv q := by
    dsimp only
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_inv_cancel₀ hc, one_smul, mul_assoc, ← exp_smul_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma rightMulExpCLE_apply (c : ℝ) (hc : c ≠ 0) (α : ℝ) (u q : ℍ) :
    rightMulExpCLE c hc α u q = q * (c • NormedSpace.exp (α • u)) := rfl

/-- Specialization of `lctKernel` at `Matrix.SpecialLinearGroup.fourierMatrix`. -/
theorem lctKernel_fourierMatrix (u : ℍ) (x w : ℝ) :
    lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) u x w =
      (1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((-(x * w + Real.pi / 4)) • u) := by
  rw [lctKernel_def]
  simp only [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one,
    abs_one, mul_one, zero_div, zero_mul, div_one, zero_sub]
  congr 3
  ring

/-- Fourier specialization of `lct1D` at `M = Matrix.SpecialLinearGroup.fourierMatrix`. -/
theorem lct1D_fourierMatrix_eq (u : ℍ) (f : ℝ → ℍ) (w : ℝ) :
    lct1D Matrix.SpecialLinearGroup.fourierMatrix (by simp) u f w =
      (∫ x : ℝ, f x * NormedSpace.exp (-(x * w) • u)) *
        ((1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((-(Real.pi / 4)) • u)) := by
  have hc : 1 / Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  let R := rightMulExpCLE (1 / Real.sqrt (2 * Real.pi)) hc (-(Real.pi / 4)) u
  rw [lct1D_def]
  change _ = R (∫ x : ℝ, f x * NormedSpace.exp (-(x * w) • u))
  rw [← R.integral_comp_comm (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [R]
  rw [rightMulExpCLE_apply, lctKernel_fourierMatrix, mul_smul_comm, mul_smul_comm, mul_assoc,
    ← exp_smul_add]
  congr 4
  ring

/-- Fourier specialization of `lct1DInv` at `M = Matrix.SpecialLinearGroup.fourierMatrix`. -/
theorem lct1DInv_fourierMatrix_eq (u : ℍ) (g : ℝ → ℍ) (x : ℝ) :
    lct1DInv Matrix.SpecialLinearGroup.fourierMatrix (by simp) u g x =
      (∫ w : ℝ, g w * NormedSpace.exp ((x * w) • u)) *
        ((1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((Real.pi / 4) • u)) := by
  have hc : 1 / Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  let R := rightMulExpCLE (1 / Real.sqrt (2 * Real.pi)) hc (Real.pi / 4) u
  rw [lct1DInv_def]
  change _ = R (∫ w : ℝ, g w * NormedSpace.exp ((x * w) • u))
  rw [← R.integral_comp_comm (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [R]
  rw [rightMulExpCLE_apply, lctKernel_fourierMatrix, smul_neg, ← neg_smul, neg_neg,
    mul_smul_comm, mul_smul_comm, mul_assoc, ← exp_smul_add, add_comm]

/-- Stockwell-transform specialization of `lcst1D` at `M = Matrix.SpecialLinearGroup.fourierMatrix`.
-/
theorem lcst1D_fourierMatrix_eq (ψ : ℝ → ℝ → ℍ) (u : ℍ) (f : ℝ → ℍ) (v w : ℝ) :
    lcst1D ψ Matrix.SpecialLinearGroup.fourierMatrix (by simp) u f v w =
      (∫ x : ℝ, f x * star (ψ (v - x) w) * NormedSpace.exp (-(x * v) • u)) *
        ((1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((-(Real.pi / 4)) • u)) := by
  have hc : 1 / Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  let R := rightMulExpCLE (1 / Real.sqrt (2 * Real.pi)) hc (-(Real.pi / 4)) u
  rw [lcst1D_def]
  change _ = R (∫ x : ℝ, f x * star (ψ (v - x) w) * NormedSpace.exp (-(x * v) • u))
  rw [← R.integral_comp_comm (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [R]
  rw [rightMulExpCLE_apply, lctKernel_fourierMatrix, mul_smul_comm, mul_smul_comm,
    mul_assoc (f x * star (ψ (v - x) w)), ← exp_smul_add]
  congr 4
  ring

private lemma exp_smul_pureUnit {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) (θ : ℝ) :
    NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u := by
  rw [exp_of_re_eq_zero (θ • u) (by simp [hre]), norm_smul, Real.norm_eq_abs, hnorm, mul_one,
    Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sin_neg]; field_simp [hlt.ne]
  · simp
  · rw [abs_of_pos hgt]; field_simp [hgt.ne']

private def conjQuatCLE (r : ℍ) (hr : r ≠ 0) : ℍ ≃L[ℝ] ℍ where
  toFun q := r * q * r⁻¹
  invFun q := r⁻¹ * q * r
  map_add' p q := by simp [mul_add, add_mul]
  map_smul' a q := by simp [RingHom.id_apply]
  left_inv q := by
    dsimp only
    simp only [mul_assoc]
    rw [← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr, one_mul, mul_one]
  right_inv q := by
    dsimp only
    simp only [mul_assoc]
    rw [← mul_assoc r r⁻¹, mul_inv_cancel₀ hr, one_mul, mul_one]
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private lemma conjQuatCLE_apply (r : ℍ) (hr : r ≠ 0) (q : ℍ) :
    conjQuatCLE r hr q = r * q * r⁻¹ := rfl

private lemma conjQuatCLE_mul (r : ℍ) (hr : r ≠ 0) (p q : ℍ) :
    conjQuatCLE r hr (p * q) = conjQuatCLE r hr p * conjQuatCLE r hr q := by
  simp only [conjQuatCLE_apply, mul_assoc]
  rw [← mul_assoc r⁻¹ r (q * r⁻¹), inv_mul_cancel₀ hr, one_mul]

private lemma conjQuatCLE_coe (r : ℍ) (hr : r ≠ 0) (a : ℝ) :
    conjQuatCLE r hr (a : ℍ) = (a : ℍ) := by
  have ha : (a : ℍ) = a • (1 : ℍ) := (mul_one _).symm.trans (coe_mul_eq_smul a 1)
  rw [conjQuatCLE_apply, ha, mul_smul_comm, smul_mul_assoc, mul_one, mul_inv_cancel₀ hr]

private lemma exists_conj_quatJ {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) :
    ∃ r : ℍ, r ≠ 0 ∧ r * quatJ * r⁻¹ = u := by
  have hu2 : u * u = -1 := by
    rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hre, normSq_eq_norm_mul_self, hnorm, mul_one,
      coe_one]
  by_cases h : u = -quatJ
  · have hi : quatI ≠ 0 := fun h0 ↦ by have := congrArg QuaternionAlgebra.imI h0; norm_num at this
    refine ⟨quatI, hi, ?_⟩
    calc quatI * quatJ * quatI⁻¹ = quatK * quatI⁻¹ := by rw [quatI_mul_quatJ]
      _ = (-quatJ * quatI) * quatI⁻¹ := by rw [neg_mul, quatJ_mul_quatI, neg_neg]
      _ = u := by rw [h, mul_assoc, mul_inv_cancel₀ hi, mul_one]
  · have hr : u + quatJ ≠ 0 := fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0)
    refine ⟨u + quatJ, hr, ?_⟩
    have hid : (u + quatJ) * quatJ = u * (u + quatJ) := by
      rw [add_mul, mul_add, quatJ_mul_quatJ, hu2, add_comm]
    rw [hid, mul_assoc, mul_inv_cancel₀ hr, mul_one]

private lemma conjQuatCLE_lctKernel {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {r u : ℍ} (hr : r ≠ 0) (hru : r * quatJ * r⁻¹ = u) (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (x w : ℝ) : conjQuatCLE r hr (lctKernel M hB quatJ x w) = lctKernel M hB u x w := by
  rw [lctKernel_def, lctKernel_def, (conjQuatCLE r hr).map_smul]
  congr 1
  rw [exp_smul_pureUnit re_quatJ norm_quatJ, exp_smul_pureUnit hre hnorm,
    (conjQuatCLE r hr).map_add, conjQuatCLE_coe, (conjQuatCLE r hr).map_smul,
    conjQuatCLE_apply, hru]

private lemma conjQuatCLE_lctKernel_neg {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {r u : ℍ} (hr : r ≠ 0) (hru : r * quatJ * r⁻¹ = u) (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (x w : ℝ) : conjQuatCLE r hr (lctKernel M hB (-quatJ) x w) = lctKernel M hB (-u) x w := by
  rw [lctKernel_def, lctKernel_def, (conjQuatCLE r hr).map_smul]
  congr 1
  rw [smul_neg, ← neg_smul, smul_neg, ← neg_smul,
    exp_smul_pureUnit re_quatJ norm_quatJ, exp_smul_pureUnit hre hnorm,
    (conjQuatCLE r hr).map_add, conjQuatCLE_coe, (conjQuatCLE r hr).map_smul,
    conjQuatCLE_apply, hru]

private lemma integrable_lct1D_integrand (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    Integrable (fun x : ℝ ↦ f x * lctKernel M hB u x w) volume := by
  refine (hf.norm.const_mul (1 / Real.sqrt (2 * Real.pi * |M 0 1|))).mono'
    (hf.aestronglyMeasurable.mul (continuous_lctKernel_left M hB u w).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_lctKernel hre hnorm hB, mul_comm]

private lemma integrable_lct1DInv_integrand (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    {g : ℝ → ℍ} (hg : Integrable g volume) (x : ℝ) :
    Integrable (fun w : ℝ ↦ g w * lctKernel M hB (-u) x w) volume := by
  refine (hg.norm.const_mul (1 / Real.sqrt (2 * Real.pi * |M 0 1|))).mono'
    (hg.aestronglyMeasurable.mul (continuous_lctKernel_right M hB (-u) x).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul, norm_lctKernel (by simp [hre]) (by simp [hnorm]) hB, mul_comm]

private def lctPhase (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (x w : ℝ) : ℝ :=
  M 0 0 / (2 * M 0 1) * x ^ 2 - x * w / M 0 1 + M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4

private def innerChirpCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (s : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (((s * (M 0 0 / (2 * M 0 1) * x ^ 2) : ℝ) : ℂ) * Complex.I) * h x

private def innerChirpInvCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (s : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (((-(s * (M 0 0 / (2 * M 0 1) * x ^ 2)) : ℝ) : ℂ) * Complex.I) * h x

private def outerChirpCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (s : ℝ) (h : ℝ → ℂ) (w : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
    Complex.exp (((s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
    h w

private def outerChirpInvCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (s : ℝ) (g : ℝ → ℂ) (w : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
    Complex.exp (((-(s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4)) : ℝ) : ℂ) * Complex.I) *
    g w

private def lct1DCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (s : ℝ)
    (h : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
    (Complex.exp (((s * lctPhase M hB x w : ℝ) : ℂ) * Complex.I) * h x)

private def lct1DInvCpx (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (s : ℝ)
    (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ w : ℝ, ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
    (Complex.exp (((-(s * lctPhase M hB x w) : ℝ) : ℂ) * Complex.I) * g w)

private lemma splitPlusCLM_lct1D_quatJ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    splitPlusCLM (lct1D M hB quatJ f w) = lct1DCpx M hB (-1) (splitPlusCLM ∘ f) w := by
  rw [lct1D_def, ← splitPlusCLM.integral_comp_comm
    (integrable_lct1D_integrand M hB re_quatJ norm_quatJ hf w), lct1DCpx]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [lctKernel_def, mul_smul_comm, splitPlusCLM.map_smul, Complex.real_smul]
  have hsp := splitPlusCLM_exp_mul_exp 0 (lctPhase M hB x w) (f x)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, zero_sub] at hsp
  change ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      splitPlusCLM (f x * NormedSpace.exp (lctPhase M hB x w • quatJ)) = _
  rw [hsp]
  simp only [neg_one_mul]

private lemma splitMinusCLM_lct1D_quatJ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    splitMinusCLM (lct1D M hB quatJ f w) = lct1DCpx M hB 1 (splitMinusCLM ∘ f) w := by
  rw [lct1D_def, ← splitMinusCLM.integral_comp_comm
    (integrable_lct1D_integrand M hB re_quatJ norm_quatJ hf w), lct1DCpx]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [lctKernel_def, mul_smul_comm, splitMinusCLM.map_smul, Complex.real_smul]
  have hsm := splitMinusCLM_exp_mul_exp 0 (lctPhase M hB x w) (f x)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, zero_add] at hsm
  change ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      splitMinusCLM (f x * NormedSpace.exp (lctPhase M hB x w • quatJ)) = _
  rw [hsm]
  simp only [one_mul]

private lemma splitPlusCLM_lct1DInv_quatJ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) {g : ℝ → ℍ} (hg : Integrable g volume) (x : ℝ) :
    splitPlusCLM (lct1DInv M hB quatJ g x) = lct1DInvCpx M hB (-1) (splitPlusCLM ∘ g) x := by
  rw [lct1DInv_def,
    ← splitPlusCLM.integral_comp_comm
      (integrable_lct1DInv_integrand M hB re_quatJ norm_quatJ hg x),
    lct1DInvCpx]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [lctKernel_def, mul_smul_comm, splitPlusCLM.map_smul, Complex.real_smul, smul_neg, ← neg_smul]
  have hsp := splitPlusCLM_exp_mul_exp 0 (-lctPhase M hB x w) (g w)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, zero_sub, neg_neg] at hsp
  change ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      splitPlusCLM (g w * NormedSpace.exp ((-lctPhase M hB x w) • quatJ)) = _
  rw [hsp]
  simp only [neg_one_mul, neg_neg]

private lemma splitMinusCLM_lct1DInv_quatJ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) {g : ℝ → ℍ} (hg : Integrable g volume) (x : ℝ) :
    splitMinusCLM (lct1DInv M hB quatJ g x) = lct1DInvCpx M hB 1 (splitMinusCLM ∘ g) x := by
  rw [lct1DInv_def,
    ← splitMinusCLM.integral_comp_comm
      (integrable_lct1DInv_integrand M hB re_quatJ norm_quatJ hg x),
    lct1DInvCpx]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [lctKernel_def, mul_smul_comm, splitMinusCLM.map_smul, Complex.real_smul, smul_neg,
    ← neg_smul]
  have hsm := splitMinusCLM_exp_mul_exp 0 (-lctPhase M hB x w) (g w)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, zero_add] at hsm
  change ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      splitMinusCLM (g w * NormedSpace.exp ((-lctPhase M hB x w) • quatJ)) = _
  rw [hsm]
  simp only [one_mul]

private lemma lct1DCpx_eq_outerChirp_fourier {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (h : ℝ → ℂ) (w : ℝ) :
    lct1DCpx M hB s h w =
      outerChirpCpx M hB s
        (fun w' ↦ 𝓕 (innerChirpCpx M hB s h) (s / (2 * Real.pi * M 0 1) * w')) w := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [lct1DCpx, outerChirpCpx, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [innerChirpCpx]
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp : s * lctPhase M hB x w =
      s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4) +
        (-2 * Real.pi * (s / (2 * Real.pi * M 0 1) * w * x)) +
        s * (M 0 0 / (2 * M 0 1) * x ^ 2) := by
    rw [lctPhase]
    field_simp [hB, hpi]
    ring
  have hcexp :
      Complex.exp (((s * lctPhase M hB x w : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * (s / (2 * Real.pi * M 0 1) * w * x) : ℝ) : ℂ) *
            Complex.I) *
          Complex.exp (((s * (M 0 0 / (2 * M 0 1) * x ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_add, hexp]
  rw [hcexp]; ring

private lemma lct1DInvCpx_eq_innerChirpInv_fourierInv {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) (g : ℝ → ℂ) (x : ℝ) :
    lct1DInvCpx M hB s g x =
      innerChirpInvCpx M hB s
        (𝓕⁻ (fun ξ ↦ outerChirpInvCpx M hB s g ((s / (2 * Real.pi * M 0 1))⁻¹ * ξ))) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let α : ℝ := s / (2 * Real.pi * M 0 1)
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hα : α ≠ 0 := div_ne_zero hs0 (by positivity)
  have habs_s : |s| = 1 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  let F₀ : ℝ → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) * outerChirpInvCpx M hB s g (α⁻¹ * ξ)
  have hcov_raw := Measure.integral_comp_mul_left F₀ α
  have hcov : ∫ w : ℝ, Complex.exp (↑(2 * Real.pi * (α * w * x)) * Complex.I) *
      outerChirpInvCpx M hB s g w =
      |α⁻¹| • ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) *
        outerChirpInvCpx M hB s g (α⁻¹ * ξ) := by
    rw [← hcov_raw]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [F₀]
    rw [inv_mul_cancel_left₀ hα]
  have habs_inv : |α⁻¹| = 2 * Real.pi * |M 0 1| := by
    rw [abs_inv, show α = s / (2 * Real.pi * M 0 1) from rfl, abs_div, habs_s, one_div, inv_inv,
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hB)
  have hc_eq : ((2 * Real.pi * |M 0 1|)⁻¹ : ℝ) * Real.sqrt (2 * Real.pi * |M 0 1|) =
      1 / Real.sqrt (2 * Real.pi * |M 0 1|) := by
    have hsq : Real.sqrt (2 * Real.pi * |M 0 1|) ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
    calc ((2 * Real.pi * |M 0 1|)⁻¹ : ℝ) * Real.sqrt (2 * Real.pi * |M 0 1|)
        = (Real.sqrt (2 * Real.pi * |M 0 1|) ^ 2)⁻¹ * Real.sqrt (2 * Real.pi * |M 0 1|) := by
          rw [Real.sq_sqrt hc_pos.le]
      _ = 1 / Real.sqrt (2 * Real.pi * |M 0 1|) := by
          rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hsq, mul_one, one_div]
  have hcov' : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (x * ξ)) * Complex.I) *
      outerChirpInvCpx M hB s g (α⁻¹ * ξ) =
      ((2 * Real.pi * |M 0 1|)⁻¹ : ℝ) •
        ∫ w : ℝ, Complex.exp (↑(2 * Real.pi * (α * w * x)) * Complex.I) *
          outerChirpInvCpx M hB s g w := by
    have hcomm_arg :
        (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (x * ξ)) * Complex.I) *
          outerChirpInvCpx M hB s g (α⁻¹ * ξ)) =
          ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * x)) * Complex.I) *
            outerChirpInvCpx M hB s g (α⁻¹ * ξ) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [mul_comm x ξ]
    rw [hcomm_arg, hcov, smul_smul, habs_inv, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [innerChirpInvCpx, Real.fourierInv_eq']
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [show (s / (2 * Real.pi * M 0 1))⁻¹ = α⁻¹ from rfl, hcov', Complex.real_smul, ← mul_assoc,
    mul_comm (Complex.exp _), mul_assoc, ← integral_const_mul, ← integral_const_mul, lct1DInvCpx]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [outerChirpInvCpx]
  have hexp : -(s * lctPhase M hB x w) =
      -(s * (M 0 0 / (2 * M 0 1) * x ^ 2)) + 2 * Real.pi * (α * w * x) +
        -(s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4)) := by
    rw [lctPhase]
    dsimp only [α]
    field_simp [hB, hpi]
    ring
  have hcexp :
      Complex.exp (((-(s * lctPhase M hB x w) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(s * (M 0 0 / (2 * M 0 1) * x ^ 2)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (α * w * x) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4)) : ℝ) : ℂ) *
            Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_add, hexp]
  have hcc : (((2 * Real.pi * |M 0 1|)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) =
      ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hc_eq]
  rw [hcexp, ← hcc]
  ring

private lemma integrable_innerChirpCpx_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (s : ℝ) (h : ℝ → ℂ) :
    Integrable (innerChirpCpx M hB s h) volume ↔ Integrable h volume := by
  have hcont : Continuous fun x : ℝ ↦
      Complex.exp (((s * (M 0 0 / (2 * M 0 1) * x ^ 2) : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hcont_inv : Continuous fun x : ℝ ↦
      Complex.exp (((-(s * (M 0 0 / (2 * M 0 1) * x ^ 2)) : ℝ) : ℂ) * Complex.I) := by fun_prop
  constructor
  · intro hh
    have heq : h = fun x : ℝ ↦
        Complex.exp (((-(s * (M 0 0 / (2 * M 0 1) * x ^ 2)) : ℝ) : ℂ) * Complex.I) *
          innerChirpCpx M hB s h x := by
      funext x; dsimp only [innerChirpCpx]; rw [← mul_assoc, ← Complex.exp_add]; simp
    refine hh.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · rw [heq]; exact hcont_inv.aestronglyMeasurable.mul hh.aestronglyMeasurable
    · dsimp only [innerChirpCpx]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · intro hh
    refine hh.norm.mono' (hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [innerChirpCpx]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_outerChirpInvCpx_comp {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) {g : ℝ → ℂ} (hg : Integrable g volume) :
    Integrable (fun ξ : ℝ ↦ outerChirpInvCpx M hB s g ((s / (2 * Real.pi * M 0 1))⁻¹ * ξ))
      volume := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hinv_ne : (s / (2 * Real.pi * M 0 1))⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero hs0 (by positivity))
  have hcont : Continuous fun w : ℝ ↦
      Complex.exp (((-(s * (M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4)) : ℝ) : ℂ) *
        Complex.I) := by fun_prop
  have hg_out : Integrable (outerChirpInvCpx M hB s g) volume := by
    refine (hg.norm.const_mul (Real.sqrt (2 * Real.pi * |M 0 1|))).mono'
      (((continuous_const.mul hcont).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [outerChirpInvCpx]
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (integrable_comp_mul_left_iff (outerChirpInvCpx M hB s g) hinv_ne).mpr hg_out

private lemma fourier_innerChirpCpx_eq {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) (h : ℝ → ℂ) :
    𝓕 (innerChirpCpx M hB s h) = fun ξ : ℝ ↦
      outerChirpInvCpx M hB s (lct1DCpx M hB s h) ((s / (2 * Real.pi * M 0 1))⁻¹ * ξ) := by
  funext ξ
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hα : s / (2 * Real.pi * M 0 1) ≠ 0 := div_ne_zero hs0 (by positivity)
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hB)
  have hc_ne : Real.sqrt (2 * Real.pi * |M 0 1|) ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
  rw [outerChirpInvCpx, lct1DCpx_eq_outerChirp_fourier hB, outerChirpCpx, mul_inv_cancel_left₀ hα]
  have hc_one : ((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, mul_inv_cancel₀ hc_ne, Complex.ofReal_one]
  let θ : ℝ := s * (M 1 1 / (2 * M 0 1) * ((s / (2 * Real.pi * M 0 1))⁻¹ * ξ) ^ 2 - Real.pi / 4)
  have hexp_one : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  have hring :
      ((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          (((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I) * 𝓕 (innerChirpCpx M hB s h) ξ) =
        (((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
            ((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ)) *
          (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) *
          𝓕 (innerChirpCpx M hB s h) ξ := by ring
  change _ = ((Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      (((1 / Real.sqrt (2 * Real.pi * |M 0 1|) : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) * 𝓕 (innerChirpCpx M hB s h) ξ)
  rw [hring, hc_one, hexp_one, one_mul, one_mul]

private lemma fourierInv_fourier_ae_real {h : ℝ → ℂ} (hh : Integrable h volume)
    (hH : Integrable (𝓕 h) volume) : 𝓕⁻ (𝓕 h) =ᵐ[volume] h := by
  let u : Lp ℂ 1 (volume : Measure ℝ) := hh.toL1 h
  let v : Lp ℂ 1 (volume : Measure ℝ) := hH.toL1 (𝓕 h)
  have hdist : 𝓕 (u : 𝓢'(ℝ, ℂ)) = v := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hh hh.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hH.coeFn_toL1.mono fun _ hx ↦ by dsimp only; rw [hx])
  filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hh.coeFn_toL1] with x hx hu
  rw [← Real.fourierInv_congr_ae hH.coeFn_toL1 x, ← hx, hu]

private lemma lct1DInvCpx_lct1DCpx_ae {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) {h : ℝ → ℂ}
    (hh : Integrable h volume) (hH : Integrable (lct1DCpx M hB s h) volume) :
    lct1DInvCpx M hB s (lct1DCpx M hB s h) =ᵐ[volume] h := by
  have h1 : Integrable (innerChirpCpx M hB s h) volume :=
    (integrable_innerChirpCpx_iff M hB s h).mpr hh
  have h2 : Integrable (𝓕 (innerChirpCpx M hB s h)) volume := by
    rw [fourier_innerChirpCpx_eq hB hs h]
    exact integrable_outerChirpInvCpx_comp hB hs hH
  filter_upwards [fourierInv_fourier_ae_real h1 h2] with x hx
  rw [lct1DInvCpx_eq_innerChirpInv_fourierInv hB hs, ← fourier_innerChirpCpx_eq hB hs h]
  dsimp only [innerChirpInvCpx]
  rw [hx, innerChirpCpx, ← mul_assoc, ← Complex.exp_add]
  simp

private lemma lct1DInvCpx_lct1DCpx_of_continuous {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) {h : ℝ → ℂ} (hc : Continuous h)
    (hh : Integrable h volume) (hH : Integrable (lct1DCpx M hB s h) volume) (x : ℝ) :
    lct1DInvCpx M hB s (lct1DCpx M hB s h) x = h x := by
  have hcont : Continuous (innerChirpCpx M hB s h) := by
    have he : Continuous fun y : ℝ ↦
        Complex.exp (((s * (M 0 0 / (2 * M 0 1) * y ^ 2) : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact he.mul hc
  have h1 : Integrable (innerChirpCpx M hB s h) volume :=
    (integrable_innerChirpCpx_iff M hB s h).mpr hh
  have h2 : Integrable (𝓕 (innerChirpCpx M hB s h)) volume := by
    rw [fourier_innerChirpCpx_eq hB hs h]
    exact integrable_outerChirpInvCpx_comp hB hs hH
  rw [lct1DInvCpx_eq_innerChirpInv_fourierInv hB hs, ← fourier_innerChirpCpx_eq hB hs h,
    hcont.fourierInv_fourier_eq h1 h2]
  dsimp only [innerChirpInvCpx, innerChirpCpx]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

private lemma lct1DInv_lct1D_quatJ_ae {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {f : ℝ → ℍ} (hf : Integrable f volume)
    (hF : Integrable (lct1D M hB quatJ f) volume) :
    lct1DInv M hB quatJ (lct1D M hB quatJ f) =ᵐ[volume] f := by
  have hP_eq : splitPlusCLM ∘ lct1D M hB quatJ f = lct1DCpx M hB (-1) (splitPlusCLM ∘ f) :=
    funext (splitPlusCLM_lct1D_quatJ M hB hf)
  have hM_eq : splitMinusCLM ∘ lct1D M hB quatJ f = lct1DCpx M hB 1 (splitMinusCLM ∘ f) :=
    funext (splitMinusCLM_lct1D_quatJ M hB hf)
  have hP_ae := lct1DInvCpx_lct1DCpx_ae hB (s := -1) (by norm_num)
    (splitPlusCLM.integrable_comp hf) (hP_eq ▸ splitPlusCLM.integrable_comp hF)
  have hM_ae := lct1DInvCpx_lct1DCpx_ae hB (s := 1) (by norm_num)
    (splitMinusCLM.integrable_comp hf) (hM_eq ▸ splitMinusCLM.integrable_comp hF)
  filter_upwards [hP_ae, hM_ae] with x hxP hxM
  refine splitEquiv.injective (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · rw [splitEquiv_apply, splitEquiv_apply]
    dsimp only
    rw [splitPlusCLM_lct1DInv_quatJ M hB hF x, hP_eq]
    exact hxP
  · rw [splitEquiv_apply, splitEquiv_apply]
    dsimp only
    rw [splitMinusCLM_lct1DInv_quatJ M hB hF x, hM_eq]
    exact hxM

private lemma lct1DInv_lct1D_quatJ_of_continuous {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {f : ℝ → ℍ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (lct1D M hB quatJ f) volume) (x : ℝ) :
    lct1DInv M hB quatJ (lct1D M hB quatJ f) x = f x := by
  have hP_eq : splitPlusCLM ∘ lct1D M hB quatJ f = lct1DCpx M hB (-1) (splitPlusCLM ∘ f) :=
    funext (splitPlusCLM_lct1D_quatJ M hB hf)
  have hM_eq : splitMinusCLM ∘ lct1D M hB quatJ f = lct1DCpx M hB 1 (splitMinusCLM ∘ f) :=
    funext (splitMinusCLM_lct1D_quatJ M hB hf)
  refine splitEquiv.injective (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · rw [splitEquiv_apply, splitEquiv_apply]
    dsimp only
    rw [splitPlusCLM_lct1DInv_quatJ M hB hF x, hP_eq]
    exact lct1DInvCpx_lct1DCpx_of_continuous hB (by norm_num)
      (splitPlusCLM.continuous.comp hcont) (splitPlusCLM.integrable_comp hf)
      (hP_eq ▸ splitPlusCLM.integrable_comp hF) x
  · rw [splitEquiv_apply, splitEquiv_apply]
    dsimp only
    rw [splitMinusCLM_lct1DInv_quatJ M hB hF x, hM_eq]
    exact lct1DInvCpx_lct1DCpx_of_continuous hB (by norm_num)
      (splitMinusCLM.continuous.comp hcont) (splitMinusCLM.integrable_comp hf)
      (hM_eq ▸ splitMinusCLM.integrable_comp hF) x

/-- **Almost-everywhere 1D LCT inversion**: for any unimodular matrix `M` with `M 0 1 ≠ 0` and
any pure imaginary unit quaternion `u` (`u.re = 0`, `‖u‖ = 1`), `lct1DInv M hB u (lct1D M hB u f)`
recovers `f` almost everywhere when both `f` and `lct1D M hB u f` are integrable. -/
theorem lct1DInv_lct1D_ae {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) {f : ℝ → ℍ}
    (hf : Integrable f volume) (hF : Integrable (lct1D M hB u f) volume) :
    lct1DInv M hB u (lct1D M hB u f) =ᵐ[volume] f := by
  obtain ⟨r, hr, hru⟩ := exists_conj_quatJ hre hnorm
  let Φ := conjQuatCLE r hr
  have hlct : lct1D M hB quatJ (fun y ↦ Φ.symm (f y)) = fun w ↦ Φ.symm (lct1D M hB u f w) := by
    funext w
    apply Φ.injective
    rw [Φ.apply_symm_apply, lct1D_def, lct1D_def, ← Φ.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [conjQuatCLE_mul, Φ.apply_symm_apply, conjQuatCLE_lctKernel hB hr hru hre hnorm]
  have hinv (x : ℝ) :
      lct1DInv M hB u (lct1D M hB u f) x =
        Φ (lct1DInv M hB quatJ (lct1D M hB quatJ (fun y ↦ Φ.symm (f y))) x) := by
    rw [hlct, lct1DInv_def, lct1DInv_def, ← Φ.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [conjQuatCLE_mul, Φ.apply_symm_apply, conjQuatCLE_lctKernel_neg hB hr hru hre hnorm]
  have hf' : Integrable (fun y ↦ Φ.symm (f y)) volume :=
    Φ.symm.toContinuousLinearMap.integrable_comp hf
  have hF' : Integrable (lct1D M hB quatJ (fun y ↦ Φ.symm (f y))) volume := by
    rw [hlct]; exact Φ.symm.toContinuousLinearMap.integrable_comp hF
  have h_ae := lct1DInv_lct1D_quatJ_ae hB hf' hF'
  filter_upwards [h_ae] with x hx
  rw [hinv x, hx, Φ.apply_symm_apply]

/-- **Pointwise 1D LCT inversion**: for any unimodular matrix `M` with `M 0 1 ≠ 0`, any pure
imaginary unit quaternion `u`, and any continuous integrable `f` with integrable `lct1D M hB u f`,
`lct1DInv M hB u (lct1D M hB u f) x = f x` holds pointwise for all `x : ℝ`. -/
theorem lct1DInv_lct1D_of_continuous {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) {f : ℝ → ℍ} (hcont : Continuous f)
    (hf : Integrable f volume) (hF : Integrable (lct1D M hB u f) volume) (x : ℝ) :
    lct1DInv M hB u (lct1D M hB u f) x = f x := by
  obtain ⟨r, hr, hru⟩ := exists_conj_quatJ hre hnorm
  let Φ := conjQuatCLE r hr
  have hlct : lct1D M hB quatJ (fun y ↦ Φ.symm (f y)) = fun w ↦ Φ.symm (lct1D M hB u f w) := by
    funext w
    apply Φ.injective
    rw [Φ.apply_symm_apply, lct1D_def, lct1D_def, ← Φ.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [conjQuatCLE_mul, Φ.apply_symm_apply, conjQuatCLE_lctKernel hB hr hru hre hnorm]
  have hinv :
      lct1DInv M hB u (lct1D M hB u f) x =
        Φ (lct1DInv M hB quatJ (lct1D M hB quatJ (fun y ↦ Φ.symm (f y))) x) := by
    rw [hlct, lct1DInv_def, lct1DInv_def, ← Φ.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [conjQuatCLE_mul, Φ.apply_symm_apply, conjQuatCLE_lctKernel_neg hB hr hru hre hnorm]
  have hc' : Continuous (fun y ↦ Φ.symm (f y)) := Φ.symm.continuous.comp hcont
  have hf' : Integrable (fun y ↦ Φ.symm (f y)) volume :=
    Φ.symm.toContinuousLinearMap.integrable_comp hf
  have hF' : Integrable (lct1D M hB quatJ (fun y ↦ Φ.symm (f y))) volume := by
    rw [hlct]; exact Φ.symm.toContinuousLinearMap.integrable_comp hF
  rw [hinv, lct1DInv_lct1D_quatJ_of_continuous hB hc' hf' hF' x, Φ.apply_symm_apply]

/-- Integrability of the 1D windowed product `x ↦ f x * star (ψ (v - x))` for `f, ψ ∈ L²(ℝ, ℍ)`. -/
theorem integrable_mul_star_sub_real_of_memLp {f ψ : ℝ → ℍ} (hf : MemLp f 2 volume)
    (hψ : MemLp ψ 2 volume) (v : ℝ) :
    Integrable (fun x : ℝ ↦ f x * star (ψ (v - x))) volume := by
  have hψ_sub : MemLp (fun x : ℝ ↦ ψ (v - x)) 2 volume :=
    hψ.comp_measurePreserving (Measure.measurePreserving_sub_left volume v)
  refine ((hf.integrable_norm_pow two_ne_zero).add
    (hψ_sub.integrable_norm_pow two_ne_zero)).mono'
    (hf.aestronglyMeasurable.mul hψ_sub.aestronglyMeasurable.star)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Quaternion.norm_star]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖ψ (v - x)‖), sq_nonneg ‖f x‖, sq_nonneg ‖ψ (v - x)‖]

/-- **Almost-everywhere inversion** of the frequency-separated 1D LCST `lcst1DFreq` for `L²`
signals and single-variable `L²` windows. -/
theorem lct1DInv_lcst1D_ae {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) {f ψ : ℝ → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (v : ℝ)
    (hInt : Integrable (fun w ↦ lcst1DFreq ψ M hB u f v w) volume) :
    lct1DInv M hB u (lcst1DFreq ψ M hB u f v) =ᵐ[volume] fun x ↦ f x * star (ψ (v - x)) := by
  have hq : lcst1DFreq ψ M hB u f v = lct1D M hB u (fun x ↦ f x * star (ψ (v - x))) :=
    funext fun w ↦ lcst1DFreq_eq_lct1D ψ M hB u f v w
  rw [hq] at hInt ⊢
  exact lct1DInv_lct1D_ae hB hre hnorm (integrable_mul_star_sub_real_of_memLp hf hψ v) hInt

/-- **Pointwise inversion** of the frequency-separated 1D LCST `lcst1DFreq` for continuous `L²`
signals and continuous single-variable `L²` windows. -/
theorem lct1DInv_lcst1D_of_continuous {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0)
    {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) {f ψ : ℝ → ℍ}
    (hf_cont : Continuous f) (hψ_cont : Continuous ψ)
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) (v : ℝ)
    (hInt : Integrable (fun w ↦ lcst1DFreq ψ M hB u f v w) volume) (x : ℝ) :
    lct1DInv M hB u (lcst1DFreq ψ M hB u f v) x = f x * star (ψ (v - x)) := by
  have hq : lcst1DFreq ψ M hB u f v = lct1D M hB u (fun y ↦ f y * star (ψ (v - y))) :=
    funext fun w ↦ lcst1DFreq_eq_lct1D ψ M hB u f v w
  have hcont : Continuous (fun y : ℝ ↦ f y * star (ψ (v - y))) :=
    hf_cont.mul (hψ_cont.comp (continuous_const.sub continuous_id)).star
  rw [hq] at hInt ⊢
  exact lct1DInv_lct1D_of_continuous hB hre hnorm hcont
    (integrable_mul_star_sub_real_of_memLp hf hψ v) hInt x

/-- Counterexample for the literal variable clash in the 1D LCST inversion formula: for the
normalized Gaussian `f = ψ = (x ↦ exp (-π x²))`, `M = Matrix.SpecialLinearGroup.fourierMatrix`,
`u = quatI`, and `v₀ = x₀ = 0`, the literal `dw`-integrand is constant and not integrable on `ℝ`,
and integrating over `v` (where the integrand is integrable) still fails to recover
`f x₀ * star (ψ (v₀ - x₀))`. -/
theorem lcst1D_inv_literal_ne_example :
    ∃ (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ)
      (f ψ : ℝ → ℍ) (v₀ x₀ : ℝ),
      u.re = 0 ∧ ‖u‖ = 1 ∧
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧ ¬ (ψ =ᵐ[volume] 0) ∧
      (∫ t : ℝ, ψ t) = 1 ∧
      ¬ Integrable (fun w : ℝ ↦
        lcst1D (fun t _ ↦ ψ t) M hB u f v₀ w * lctKernel M hB (-u) x₀ v₀) volume ∧
      Integrable (fun v : ℝ ↦
        lcst1D (fun t _ ↦ ψ t) M hB u f v 0 * lctKernel M hB (-u) x₀ v) volume ∧
      (∫ v : ℝ, lcst1D (fun t _ ↦ ψ t) M hB u f v 0 * lctKernel M hB (-u) x₀ v) ≠
        f x₀ * star (ψ (v₀ - x₀)) := by
  let f : ℝ → ℍ := fun x ↦ (Real.exp (-Real.pi * x ^ 2) : ℍ)
  let coeCLM : ℝ →L[ℝ] ℍ :=
    LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
      simp [Algebra.linearMap_apply]
  let reCLM : ℍ →L[ℝ] ℝ :=
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
        normSq_def']
      simp only [QuaternionAlgebra.reₗ_apply]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
  have hf_cont : Continuous f :=
    Quaternion.continuous_coe.comp (Real.continuous_exp.comp (by fun_prop))
  have hreal_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq Real.pi_pos
  have hf_int : Integrable f volume := coeCLM.integrable_comp hreal_int
  have hreal2_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) ^ 2) volume :=
    (integrable_exp_neg_mul_sq (mul_pos two_pos Real.pi_pos)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hf_mem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
    simpa [f, Real.norm_of_nonneg (Real.exp_pos _).le] using hreal2_int
  have hf_int_one : (∫ t : ℝ, f t) = 1 := by
    change ∫ t : ℝ, coeCLM (Real.exp (-Real.pi * t ^ 2)) = 1
    rw [coeCLM.integral_comp_comm hreal_int, integral_gaussian Real.pi,
      div_self Real.pi_ne_zero, Real.sqrt_one]
    simp [coeCLM]
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hzero : (∫ t : ℝ, f t) = 0 := integral_eq_zero_of_ae h0
    rw [hf_int_one] at hzero
    exact one_ne_zero hzero
  have hconst_factor :
      ((1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((-(Real.pi / 4)) • quatI)) *
        ((1 / Real.sqrt (2 * Real.pi)) • NormedSpace.exp ((Real.pi / 4) • quatI)) =
        ((1 / (2 * Real.pi) : ℝ) : ℍ) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← exp_smul_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, one_div, ← mul_inv, Real.mul_self_sqrt (by positivity), ← one_div]
    exact (coe_mul_eq_smul (1 / (2 * Real.pi)) 1).symm.trans (mul_one _)
  have hnot_int : ¬ Integrable (fun w : ℝ ↦
      lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatI f 0 w *
        lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 0) volume := by
    have hval (w : ℝ) :
        lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatI f 0 w *
            lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 0 =
          ((1 / (2 * Real.pi) * ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) ^ 2 : ℝ) : ℍ) := by
      rw [lcst1D_fourierMatrix_eq, lctKernel_fourierMatrix]
      simp only [zero_add, smul_neg, ← neg_smul, neg_neg, mul_zero, neg_zero, zero_smul,
        NormedSpace.exp_zero, mul_one, mul_assoc, hconst_factor]
      have hprod : (∫ x : ℝ, f x * star (f (0 - x))) =
          ((∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) ^ 2 : ℝ) : ℍ) := by
        have hfn : (fun x : ℝ ↦ f x * star (f (0 - x))) =
            fun x ↦ coeCLM (Real.exp (-Real.pi * x ^ 2) ^ 2) := by
          funext x; dsimp only [f, coeCLM]
          simp [zero_sub, sq, star_coe, ← coe_mul]
        rw [hfn, coeCLM.integral_comp_comm hreal2_int]; rfl
      rw [hprod, ← coe_mul]
      congr 1; ring
    simp only [hval, integrable_const_iff]
    rintro (hc0 | hfin)
    · have hpos : 0 < ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) ^ 2 := by
        rw [show (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) ^ 2) =
            fun x ↦ Real.exp (-(2 * Real.pi) * x ^ 2) from funext fun x ↦ by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        rw [integral_gaussian (2 * Real.pi)]
        exact Real.sqrt_pos.mpr (by positivity)
      have hne0 : (1 / (2 * Real.pi) * ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) ^ 2 : ℝ) ≠ 0 := by
        positivity
      exact hne0 (congrArg QuaternionAlgebra.re hc0)
    · exact (not_isFiniteMeasure_iff.mpr Real.volume_univ) hfin
  let H : ℝ → ℝ → ℝ := fun v x ↦ Real.exp (-Real.pi * x ^ 2) * Real.exp (-Real.pi * (v - x) ^ 2)
  let F : ℝ → ℝ → ℍ := fun v x ↦ H v x • NormedSpace.exp (-(x * v) • quatI)
  have hH_cont : Continuous (Function.uncurry H) := by fun_prop
  have hexp_cont : Continuous (NormedSpace.exp : ℍ → ℍ) :=
    continuous_iff_continuousAt.mpr fun q ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) q).continuousAt
  have hF_cont : Continuous (Function.uncurry F) :=
    hH_cont.smul (hexp_cont.comp ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      -(p.2 * p.1)).smul continuous_const))
  have hH_x (x : ℝ) : Integrable (fun v : ℝ ↦ H v x) volume :=
    (hreal_int.comp_sub_right x).const_mul (Real.exp (-Real.pi * x ^ 2))
  have hH_x_int (x : ℝ) : ∫ v : ℝ, H v x = Real.exp (-Real.pi * x ^ 2) := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ Real.exp (-Real.pi * t ^ 2)) x,
      integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one, mul_one]
  have hH_prod : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hH_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hH_x, ?_⟩
    refine hreal_int.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hnorm : (∫ v : ℝ, ‖Function.uncurry H (v, x)‖) = ∫ v : ℝ, H v x :=
      integral_congr_ae (Eventually.of_forall fun v ↦ by
        dsimp only [Function.uncurry_apply_pair, H]
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    rw [hnorm, hH_x_int x]
  have hF_prod : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine hH_prod.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    change ‖H p.1 p.2 • NormedSpace.exp (-(p.2 * p.1) • quatI)‖ ≤ H p.1 p.2
    rw [norm_smul, norm_exp_smul_quatI, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  have hF_int : Integrable (fun v : ℝ ↦ ∫ x : ℝ, F v x) volume := hF_prod.integral_prod_left
  have hg_eq (v : ℝ) :
      lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatI f v 0 *
          lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 v =
        (1 / (2 * Real.pi)) • ∫ x : ℝ, F v x := by
    rw [lcst1D_fourierMatrix_eq, lctKernel_fourierMatrix, zero_mul, zero_add, smul_neg, ← neg_smul,
      neg_neg, mul_assoc, hconst_factor]
    have hprod : (∫ x : ℝ, f x * star (f (v - x)) * NormedSpace.exp (-(x * v) • quatI)) =
        ∫ x : ℝ, F v x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f, F, H]
      rw [star_coe, ← coe_mul, coe_mul_eq_smul]
    rw [hprod, mul_coe_eq_smul]
  have hg_int : Integrable (fun v : ℝ ↦
      lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatI f v 0 *
        lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 v) volume :=
    (hF_int.smul (1 / (2 * Real.pi))).congr (Eventually.of_forall fun v ↦ (hg_eq v).symm)
  have hre_le : (∫ v : ℝ, lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp)
      quatI f v 0 *
      lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 v).re ≤
      1 / (2 * Real.pi) := by
    change reCLM (∫ v : ℝ, _) ≤ _
    rw [← reCLM.integral_comp_comm hg_int]
    have hF_v (v : ℝ) : Integrable (fun x : ℝ ↦ F v x) volume := by
      refine hreal_int.mono'
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F, H]
      rw [norm_smul, norm_exp_smul_quatI, mul_one,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v - x), Real.pi_pos]))
    have hH_v (v : ℝ) : Integrable (fun x : ℝ ↦ H v x) volume := by
      refine hreal_int.mono'
        (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [H]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (v - x), Real.pi_pos]))
    have hpt_le (v : ℝ) : reCLM (∫ x : ℝ, F v x) ≤ ∫ x : ℝ, H v x := by
      rw [← reCLM.integral_comp_comm (hF_v v)]
      refine integral_mono (reCLM.integrable_comp (hF_v v)) (hH_v v) fun x ↦ ?_
      dsimp only [F]
      rw [exp_smul_pureUnit re_quatI norm_quatI]
      have hre_pt :
          reCLM (H v x • (↑(Real.cos (-(x * v))) + Real.sin (-(x * v)) • quatI)) =
            H v x * Real.cos (-(x * v)) := by
        dsimp only [reCLM]
        simp [quatI_def]
      rw [hre_pt]
      exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.cos_le_one _)
    have hF_re_int : Integrable (fun v : ℝ ↦ reCLM (∫ x : ℝ, F v x)) volume :=
      reCLM.integrable_comp hF_int
    have h_int_le : (∫ v : ℝ, reCLM (∫ x : ℝ, F v x)) ≤ 1 := by
      calc (∫ v : ℝ, reCLM (∫ x : ℝ, F v x))
          ≤ ∫ v : ℝ, ∫ x : ℝ, H v x := integral_mono hF_re_int hH_prod.integral_prod_left hpt_le
        _ = ∫ x : ℝ, ∫ v : ℝ, H v x := integral_integral_swap hH_prod
        _ = ∫ x : ℝ, Real.exp (-Real.pi * x ^ 2) :=
            integral_congr_ae (Eventually.of_forall hH_x_int)
        _ = 1 := by rw [integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]
    calc ∫ v : ℝ, reCLM (lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp)
          quatI f v 0 *
          lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 v)
        = (1 / (2 * Real.pi)) * ∫ v : ℝ, reCLM (∫ x : ℝ, F v x) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [hg_eq v, reCLM.map_smul, smul_eq_mul]
      _ ≤ (1 / (2 * Real.pi)) * 1 := mul_le_mul_of_nonneg_left h_int_le (by positivity)
      _ = 1 / (2 * Real.pi) := mul_one _
  have hpi_le : 1 / (2 * Real.pi) < 1 := by
    have h2 : 2 ≤ Real.pi := Real.two_le_pi
    rw [div_lt_one (by positivity)]
    linarith
  have hne_b : (∫ v : ℝ, lcst1D (fun t _ ↦ f t) Matrix.SpecialLinearGroup.fourierMatrix (by simp)
      quatI f v 0 *
      lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) (-quatI) 0 v) ≠
      f 0 * star (f (0 - 0)) := by
    intro heq
    have hre_eq := congrArg QuaternionAlgebra.re heq
    simp only [f, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, coe_one, star_one, mul_one, re_one] at hre_eq
    linarith
  exact ⟨Matrix.SpecialLinearGroup.fourierMatrix, by simp, quatI, f, f, 0, 0, re_quatI, norm_quatI,
    hf_cont, hf_int, hf_mem, hf_ne, hf_cont, hf_int, hf_mem, hf_ne, hf_int_one,
    hnot_int, hg_int, hne_b⟩

end Papers.arxiv_2110_02170
