module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Radial Two-Dimensional and Beta–Gamma Integrals

This module evaluates the two-dimensional Euclidean integrals arising in the Laplace functional
and Campbell mean calculations of Baccelli and Kalamkar (`arXiv:2108.11472v1`), reducing radial
integrals over `ℂ` to one-dimensional Mellin–Beta integrals via polar coordinates and Euler's
Beta–Gamma identity.

## Main declarations

- `Papers.arxiv_2108_11472.integral_radial_complex`: polar-coordinate reduction
  $\int_{z : \mathbb{C}} g(\|z\|)\,dz = 2\pi \int_{r \in (0, \infty)} r \cdot g(r)\,dr$.
- `Papers.arxiv_2108_11472.integral_Ioi_r_div_const_add_rpow`:
  $\int_0^\infty \frac{r}{A + r^\alpha}\,dr = \frac{1}{\alpha} A^{2/\alpha - 1}
  \Gamma(2/\alpha)\Gamma(1 - 2/\alpha)$ for $\alpha > 2$ and $A > 0$.
- `Papers.arxiv_2108_11472.integral_complex_boundedPathLoss_kernel`: exact 2D integral for the
  bounded path-loss model $(c_0 + \|x\|^\alpha)^{-1}$ in Section IV-A.
- `Papers.arxiv_2108_11472.integral_complex_powerLaw_kernel`: exact 2D integral for the
  power-law path-loss model $\|x\|^{-\alpha}$ in Theorem 1.
- `Papers.arxiv_2108_11472.integral_complex_inv_const_add_rpow`: exact 2D integral for the
  mean interference power in Section V-A.

## Source correspondence

- `Bandwidth_part_infocom_2020_Camera_Ready6.tex`:
  - Section IV-A, Bounded path loss (`\label{thm:suc_ki}`, p. 4):
    `integral_complex_boundedPathLoss_kernel`.
  - Section IV-A & Appendix B:
    `integral_complex_powerLaw_kernel`.
  - Section V-A:
    `integral_complex_inv_const_add_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_11472

open MeasureTheory Set
open scoped Real ENNReal

/-! ### Polar-Coordinate Reduction and Radial Integrability on `ℂ` -/

/-- Polar-coordinate integral identity for a radial integrable function `z ↦ g ‖z‖` on `ℂ`. -/
theorem integral_radial_complex {g : ℝ → ℝ}
    (hg : Integrable (fun z : ℂ ↦ g ‖z‖) volume) :
    (∫ z : ℂ, g ‖z‖) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * g r := by
  rw [hg.integral_eq_integral_circleMap 0]
  have hcongr : EqOn (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi, g ‖circleMap 0 r θ‖)
      (fun r : ℝ ↦ 2 * Real.pi * (r * g r)) (Ioi (0 : ℝ)) := by
    intro r hr
    rw [mem_Ioi] at hr
    have hnorm : ∀ θ : ℝ, g ‖circleMap 0 r θ‖ = g r := by
      intro θ
      rw [norm_circleMap_zero, abs_of_pos hr]
    simp_rw [hnorm, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- A measurable radial function `z ↦ g ‖z‖` is integrable on `ℂ` whenever `r ↦ r * g r` is
integrable on `(0, ∞)`. -/
theorem integrable_radial_complex {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi (0 : ℝ))) :
    Integrable (fun z : ℂ ↦ g ‖z‖) volume := by
  refine ⟨(hg_meas.comp measurable_norm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [← ofReal_norm]
  have hpolar := Complex.lintegral_comp_polarCoord_symm
    (fun z : ℂ ↦ ENNReal.ofReal ‖g ‖z‖‖)
  rw [← hpolar, polarCoord_target]
  have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal ‖g ‖Complex.polarCoord.symm p‖‖ =
        ENNReal.ofReal ‖p.1 * g p.1‖ := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    rw [mem_Ioi] at hr
    rw [Complex.polarCoord_symm_apply]
    have hnorm : ‖(r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hunit : ‖(Real.cos θ + Real.sin θ * Complex.I : ℂ)‖ = 1 := by
        have hexp : (Real.cos θ + Real.sin θ * Complex.I : ℂ) = Complex.exp (θ * Complex.I) := by
          push_cast
          rw [Complex.exp_mul_I]
        rw [hexp, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, mul_one]
    rw [hnorm, smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖p.1 * g p.1‖)
      (ENNReal.measurable_ofReal.comp
        (measurable_norm.comp (measurable_fst.mul (hg_meas.comp measurable_fst)))).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul]
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖r * g r‖) < ∞ := by
    simpa [HasFiniteIntegral, ← ofReal_norm] using hg_int.2
  exact ENNReal.mul_lt_top hfin ENNReal.coe_lt_top

/-! ### Mellin–Beta Radial Integrals for `α > 2` -/

/-- Exact 1D radial integral
`∫ r in Ioi 0, r / (A + r ^ α) = α⁻¹ * A ^ (2 / α - 1) * Γ(2 / α) * Γ(1 - 2 / α)`
for `α > 2` and `A > 0`. -/
theorem integral_Ioi_r_div_const_add_rpow {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    ∫ r in Ioi (0 : ℝ), r / (A + r ^ α) =
      α⁻¹ * A ^ (2 / α - 1) * Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < 2 / α := div_pos two_pos hα0
  have hs1 : 2 / α < 1 := (div_lt_one hα0).mpr hα
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (2 / α - 1) / (u + A)) hα0.ne'
  rw [TauCeti.integral_rpow_div_add (2 / α) A hs0 hs1 hA,
    ← Real.Gamma_mul_Gamma_one_sub (2 / α)] at hsub
  have hcongr : EqOn (fun r : ℝ ↦ (|α| * r ^ (α - 1)) • ((r ^ α) ^ (2 / α - 1) / (r ^ α + A)))
      (fun r : ℝ ↦ α * (r / (A + r ^ α))) (Ioi (0 : ℝ)) := by
    intro r hr
    rw [mem_Ioi] at hr
    dsimp only
    rw [abs_of_pos hα0, smul_eq_mul, ← Real.rpow_mul hr.le]
    have hexp : α - 1 + α * (2 / α - 1) = 1 := by
      field_simp [hα0.ne']
      ring
    calc α * r ^ (α - 1) * ((r ^ (α * (2 / α - 1))) / (r ^ α + A))
        = α * ((r ^ (α - 1) * r ^ (α * (2 / α - 1))) / (r ^ α + A)) := by ring
      _ = α * (r ^ (α - 1 + α * (2 / α - 1)) / (r ^ α + A)) := by
          rw [← Real.rpow_add hr]
      _ = α * (r / (A + r ^ α)) := by
          rw [hexp, Real.rpow_one, add_comm A (r ^ α)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hsub
  calc ∫ r in Ioi (0 : ℝ), r / (A + r ^ α)
      = α⁻¹ * (α * ∫ r in Ioi (0 : ℝ), r / (A + r ^ α)) := by
        rw [inv_mul_cancel_left₀ hα0.ne']
    _ = α⁻¹ * (A ^ (2 / α - 1) * (Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α))) := by
        rw [hsub]
    _ = α⁻¹ * A ^ (2 / α - 1) * Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α) := by ring

/-- Integrability of `r ↦ r / (A + r ^ α)` on `(0, ∞)` for `α > 2` and `A > 0`. -/
theorem integrableOn_Ioi_r_div_const_add_rpow {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    IntegrableOn (fun r : ℝ ↦ r / (A + r ^ α)) (Ioi (0 : ℝ)) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < 2 / α := div_pos two_pos hα0
  have hs1 : 2 / α < 1 := (div_lt_one hα0).mpr hα
  apply Integrable.of_integral_ne_zero
  rw [integral_Ioi_r_div_const_add_rpow hα hA]
  have hg1 : 0 < Real.Gamma (2 / α) := Real.Gamma_pos_of_pos hs0
  have hg2 : 0 < Real.Gamma (1 - 2 / α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- 2D integrability of `x ↦ (A + ‖x‖ ^ α)⁻¹` on `ℂ` for `α > 2` and `A > 0`. -/
theorem integrable_complex_inv_const_add_rpow {α A : ℝ} (hα : 2 < α) (hA : 0 < A) :
    Integrable (fun x : ℂ ↦ (A + ‖x‖ ^ α)⁻¹) volume := by
  refine integrable_radial_complex (g := fun r : ℝ ↦ (A + r ^ α)⁻¹) ?_ ?_
  · exact (measurable_const.add (measurable_id.pow_const α)).inv
  · simpa [div_eq_mul_inv] using integrableOn_Ioi_r_div_const_add_rpow hα hA

/-- Exact 2D integral `∫ x : ℂ, (c₀ + ‖x‖ ^ α)⁻¹ = π * δ * c₀ ^ (δ - 1) * Γ(δ) * Γ(1 - δ)`
for `c₀ > 0`, `α > 2`, and `δ = 2 / α` (Section V-A). -/
theorem integral_complex_inv_const_add_rpow {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 2 < α) :
    (∫ x : ℂ, (c₀ + ‖x‖ ^ α)⁻¹) =
      Real.pi * (2 / α) * c₀ ^ (2 / α - 1) * Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α) := by
  rw [integral_radial_complex (g := fun r : ℝ ↦ (c₀ + r ^ α)⁻¹)
    (integrable_complex_inv_const_add_rpow hα hc₀)]
  have h1d : (∫ r in Ioi (0 : ℝ), r * (c₀ + r ^ α)⁻¹) =
      α⁻¹ * c₀ ^ (2 / α - 1) * Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α) := by
    simpa [div_eq_mul_inv] using integral_Ioi_r_div_const_add_rpow hα hc₀
  rw [h1d]
  ring

/-- 2D integrability of the bounded path-loss Laplace kernel
`x ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹` on `ℂ` for `c₀ > 0`, `α > 2`, and `0 ≤ A`. -/
theorem integrable_complex_boundedPathLoss_kernel {c₀ α A : ℝ} (hc₀ : 0 < c₀)
    (hα : 2 < α) (hA : 0 ≤ A) :
    Integrable (fun x : ℂ ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹) volume := by
  have hcongr : (fun x : ℂ ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹) =
      fun x : ℂ ↦ A * ((c₀ + A) + ‖x‖ ^ α)⁻¹ := by
    ext x
    have h1 : 0 < c₀ + ‖x‖ ^ α := by positivity
    have h2 : 0 < c₀ + A + ‖x‖ ^ α := by positivity
    field_simp [h1.ne', h2.ne']
    ring
  rw [hcongr]
  exact (integrable_complex_inv_const_add_rpow hα (by linarith)).const_mul A

/-- Exact 2D Laplace integral for the bounded path-loss model (Section IV-A, p. 4):
`∫ x : ℂ, (1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹) = π * A * (c₀ + A) ^ (δ - 1) * Γ(1 + δ) * Γ(1 - δ)`
for `c₀ > 0`, `α > 2`, `δ = 2 / α`, and `0 ≤ A`. -/
theorem integral_complex_boundedPathLoss_kernel {c₀ α A : ℝ} (hc₀ : 0 < c₀)
    (hα : 2 < α) (hA : 0 ≤ A) :
    (∫ x : ℂ, (1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹)) =
      Real.pi * A * (c₀ + A) ^ (2 / α - 1) *
        Real.Gamma (1 + 2 / α) * Real.Gamma (1 - 2 / α) := by
  have hcongr : (fun x : ℂ ↦ 1 - (1 + A / (c₀ + ‖x‖ ^ α))⁻¹) =
      fun x : ℂ ↦ A * ((c₀ + A) + ‖x‖ ^ α)⁻¹ := by
    ext x
    have h1 : 0 < c₀ + ‖x‖ ^ α := by positivity
    have h2 : 0 < c₀ + A + ‖x‖ ^ α := by positivity
    field_simp [h1.ne', h2.ne']
    ring
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < 2 / α := div_pos two_pos hα0
  have hgamma : Real.Gamma (1 + 2 / α) = (2 / α) * Real.Gamma (2 / α) := by
    rw [add_comm, Real.Gamma_add_one hs0.ne']
  rw [hcongr, integral_const_mul, integral_complex_inv_const_add_rpow (by linarith) hα, hgamma]
  ring

/-- 2D integrability of the power-law path-loss Laplace kernel
`x ↦ 1 - (1 + a * ‖x‖ ^ (-α))⁻¹` on `ℂ` for `α > 2` and `0 ≤ a`. -/
theorem integrable_complex_powerLaw_kernel {α a : ℝ} (hα : 2 < α) (ha : 0 ≤ a) :
    Integrable (fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-α))⁻¹) volume := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hae : (fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-α))⁻¹) =ᵐ[volume]
        fun x : ℂ ↦ a * (a + ‖x‖ ^ α)⁻¹ := by
      have hne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 :=
        ae_iff.mpr (by simp)
      filter_upwards [hne] with x hx
      have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hrpow : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hnorm α
      have hden : 0 < a + ‖x‖ ^ α := by linarith
      rw [Real.rpow_neg hnorm.le]
      field_simp [hrpow.ne', hden.ne']
      ring
    exact ((integrable_complex_inv_const_add_rpow hα ha_pos).const_mul a).congr hae.symm

/-- Exact 2D Laplace integral for the power-law path-loss model (Theorem 1):
`∫ x : ℂ, (1 - (1 + a * ‖x‖ ^ (-α))⁻¹) = π * a ^ (2 / α) * Γ(1 + 2 / α) * Γ(1 - 2 / α)`
for `α > 2` and `0 ≤ a`. -/
theorem integral_complex_powerLaw_kernel {α a : ℝ} (hα : 2 < α) (ha : 0 ≤ a) :
    (∫ x : ℂ, (1 - (1 + a * ‖x‖ ^ (-α))⁻¹)) =
      Real.pi * a ^ (2 / α) * Real.Gamma (1 + 2 / α) * Real.Gamma (1 - 2 / α) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < 2 / α := div_pos two_pos hα0
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hs0.ne']
  · have hae : (fun x : ℂ ↦ 1 - (1 + a * ‖x‖ ^ (-α))⁻¹) =ᵐ[volume]
        fun x : ℂ ↦ a * (a + ‖x‖ ^ α)⁻¹ := by
      have hne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 :=
        ae_iff.mpr (by simp)
      filter_upwards [hne] with x hx
      have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hrpow : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hnorm α
      have hden : 0 < a + ‖x‖ ^ α := by linarith
      rw [Real.rpow_neg hnorm.le]
      field_simp [hrpow.ne', hden.ne']
      ring
    have hgamma : Real.Gamma (1 + 2 / α) = (2 / α) * Real.Gamma (2 / α) := by
      rw [add_comm, Real.Gamma_add_one hs0.ne']
    have hpow : a * a ^ (2 / α - 1) = a ^ (2 / α) := by
      rw [← Real.rpow_one_add' ha_pos.le (by linarith : (1 : ℝ) + (2 / α - 1) ≠ 0)]
      ring_nf
    rw [integral_congr_ae hae, integral_const_mul,
      integral_complex_inv_const_add_rpow ha_pos hα]
    calc a * (Real.pi * (2 / α) * a ^ (2 / α - 1) *
          Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α))
        = Real.pi * (a * a ^ (2 / α - 1)) *
            ((2 / α) * Real.Gamma (2 / α)) * Real.Gamma (1 - 2 / α) := by ring
      _ = Real.pi * a ^ (2 / α) * Real.Gamma (1 + 2 / α) * Real.Gamma (1 - 2 / α) := by
          rw [hpow, ← hgamma]

end Papers.arxiv_2108_11472
