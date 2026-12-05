module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.SalemGroupActionBound

import PaperLib.MeasureTheory.Geometric.RieszEnergy
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian–Fourier Identity and Fourier Riesz Energy Bounds

Analytic prerequisites for the proof of Theorem 1.5 in Section 3.2 of Guo-Dong Hong and
Chun-Yen Shen, *The Group Action Method and Radial Projection* (`arXiv:2111.12327`,
lines 725–842):

1. **Gaussian–Fourier identity on $\mathbb{R}^2$
   (`integral_norm_fourierMeasure_sq_mul_gaussian_eq`)**:
   for any finite Borel measure $\mu$ on $\mathbb{R}^2$ and $t > 0$,
   $\int |\widehat{\mu}(\xi)|^2 e^{-\pi t |\xi|^2} \, d\xi
     = t^{-1} \iint e^{-\pi |x - y|^2 / t} \, d\mu(y) \, d\mu(x)$.
2. **Fourier Riesz energy bound for Frostman measures
   (`integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman`,
   `integral_norm_fourier_mollified_sq_mul_rpow_le`)**: for $0 < s < s' < 2$ and a finite
   $s'$-Frostman measure $\mu$ on $\mathbb{R}^2$ (whose Riesz $s$-energy is finite via
   `MeasureTheory.IsFrostmanMeasure.rieszEnergy_lt_top`),
   $\int |\widehat{\mu}(\xi)|^2 |\xi|^{s-2} \, d\xi < \infty$, and mollification does not
   increase this energy.

## Main declarations

- `Papers.arxiv_2111_12327.integral_norm_fourierMeasure_sq_mul_gaussian_eq`: Gaussian–Fourier
  identity for finite Borel measures on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2111_12327.integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman`: finiteness
  of the Fourier `s`-energy for finite `s'`-Frostman measures (`0 < s < s' < 2`).
- `Papers.arxiv_2111_12327.integral_norm_fourier_mollified_sq_mul_rpow_le`: uniform domination
  of mollified Fourier `s`-energy.

## Source correspondence

- `main.tex` (Section 3.2, lines 726–776, 832–841):
  `integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman`,
  `integral_norm_fourier_mollified_sq_mul_rpow_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2111_12327

/-! ### 1. Gaussian–Fourier Identity on `ℝ²` -/

section GaussianFourier

private lemma fourier_gaussian_1d (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℝ, (𝐞 (a * ξ) : ℂ) * ((Real.exp (-Real.pi * t * ξ ^ 2) : ℝ) : ℂ) =
      (((Real.sqrt t)⁻¹ * Real.exp (-Real.pi * a ^ 2 / t) : ℝ) : ℂ) := by
  have hb_re : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hg := fourierIntegral_gaussian hb_re ((2 * Real.pi * a : ℝ) : ℂ)
  have hlint :
      (∫ ξ : ℝ, (𝐞 (a * ξ) : ℂ) * ((Real.exp (-Real.pi * t * ξ ^ 2) : ℝ) : ℂ)) =
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) * (ξ : ℂ)) *
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    congr 1 with ξ
    rw [Real.fourierChar_apply, Complex.ofReal_exp]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hlint, hg]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpref : (((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) =
      (((Real.sqrt t)⁻¹ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp [hpi, ht_c]
    rw [hdiv, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le)]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.inv_rpow ht.le]
  have hexp :
      Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) ^ 2 / (4 * ((Real.pi * t : ℝ) : ℂ))) =
        ((Real.exp (-Real.pi * a ^ 2 / t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hpi, ht_c]
    ring
  rw [hpref, hexp, Complex.ofReal_mul]

private lemma fourier_gaussian_2d (z : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      (𝐞 (⟪z, ξ⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ((t⁻¹ * Real.exp (-Real.pi * ‖z‖ ^ 2 / t) : ℝ) : ℂ) := by
  let e₁ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let e₂ := MeasureTheory.volume_preserving_finTwoArrow ℝ
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume (volume.prod volume) := e₂.comp e₁
  have hcomp :
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (𝐞 (⟪z, ξ⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ,
        ((𝐞 (z 0 * p.1) : ℂ) * ((Real.exp (-Real.pi * t * p.1 ^ 2) : ℝ) : ℂ)) *
        ((𝐞 (z 1 * p.2) : ℂ) * ((Real.exp (-Real.pi * t * p.2 ^ 2) : ℝ) : ℂ))
        ∂(volume.prod volume) := by
    rw [← he_mp.integral_comp e.measurableEmbedding]
    congr 1 with ξ
    have hinner : ⟪z, ξ⟫ = z 0 * ξ 0 + z 1 * ξ 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq ξ
      rw [Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have he_val : e ξ = (ξ 0, ξ 1) := rfl
    rw [he_val, hinner, hnorm, Real.fourierChar.map_add_eq_mul, Circle.coe_mul,
      show -Real.pi * t * (ξ 0 ^ 2 + ξ 1 ^ 2) =
        (-Real.pi * t * ξ 0 ^ 2) + (-Real.pi * t * ξ 1 ^ 2) by ring,
      Real.exp_add, Complex.ofReal_mul]
    ring
  let F₁ : ℝ → ℂ := fun p1 ↦ (𝐞 (z 0 * p1) : ℂ) * ((Real.exp (-Real.pi * t * p1 ^ 2) : ℝ) : ℂ)
  let F₂ : ℝ → ℂ := fun p2 ↦ (𝐞 (z 1 * p2) : ℂ) * ((Real.exp (-Real.pi * t * p2 ^ 2) : ℝ) : ℂ)
  have hprod_mul : (∫ p : ℝ × ℝ, F₁ p.1 * F₂ p.2 ∂(volume.prod volume)) =
      (∫ p1 : ℝ, F₁ p1) * (∫ p2 : ℝ, F₂ p2) :=
    MeasureTheory.integral_prod_mul F₁ F₂
  change (∫ ξ : EuclideanSpace ℝ (Fin 2),
      (𝐞 (⟪z, ξ⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
    (∫ p : ℝ × ℝ, F₁ p.1 * F₂ p.2 ∂(volume.prod volume)) at hcomp
  rw [hcomp, hprod_mul]
  dsimp only [F₁, F₂]
  rw [fourier_gaussian_1d (z 0) ht, fourier_gaussian_1d (z 1) ht]
  rw [← Complex.ofReal_mul]
  congr 1
  have hnormz : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq z
    rw [Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hsqt : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt ht.le]
  calc
    (Real.sqrt t)⁻¹ * Real.exp (-Real.pi * z 0 ^ 2 / t) *
        ((Real.sqrt t)⁻¹ * Real.exp (-Real.pi * z 1 ^ 2 / t))
        = ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) *
            (Real.exp (-Real.pi * z 0 ^ 2 / t) * Real.exp (-Real.pi * z 1 ^ 2 / t)) := by ring
    _ = t⁻¹ * Real.exp (-Real.pi * (z 0 ^ 2 + z 1 ^ 2) / t) := by
          rw [hsqt, ← Real.exp_add]
          congr 2
          ring
    _ = t⁻¹ * Real.exp (-Real.pi * ‖z‖ ^ 2 / t) := by rw [hnormz]

private lemma integrable_gaussian_2d {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
  let e₁ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let e₂ := MeasureTheory.volume_preserving_finTwoArrow ℝ
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume (volume.prod volume) := e₂.comp e₁
  have h1d : Integrable (fun x : ℝ ↦ Real.exp (-(Real.pi * t) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(Real.pi * t) * p.1 ^ 2) * Real.exp (-(Real.pi * t) * p.2 ^ 2))
      (volume.prod volume) := h1d.mul_prod h1d
  have hback := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hprod
  refine hback.congr (ae_of_all _ fun ξ ↦ ?_)
  have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq ξ
    rw [Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  change Real.exp (-(Real.pi * t) * (ξ 0) ^ 2) * Real.exp (-(Real.pi * t) * (ξ 1) ^ 2) =
    Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)
  rw [← Real.exp_add, hnorm]
  congr 1
  ring

/-- **Gaussian–Fourier identity on `ℝ²`**: for any finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin 2)` and `t > 0`,
`∫ ξ, ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-π * t * ‖ξ‖ ^ 2) =
  t⁻¹ * ∫ x, ∫ y, Real.exp (-π * ‖x - y‖ ^ 2 / t) ∂μ ∂μ`. -/
theorem integral_norm_fourierMeasure_sq_mul_gaussian_eq
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) =
    t⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 2),
      ∫ y : EuclideanSpace ℝ (Fin 2),
        Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ∂μ := by
  let E := EuclideanSpace ℝ (Fin 2)
  apply Complex.ofReal_injective
  have hprod_int : Integrable
      (fun q : E × (E × E) ↦
        (𝐞 (⟪q.2.2 - q.2.1, q.1⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖q.1‖ ^ 2) : ℝ) : ℂ))
      (volume.prod (μ.prod μ)) := by
    have hdom : Integrable
        (fun q : E × (E × E) ↦ Real.exp (-Real.pi * t * ‖q.1‖ ^ 2) * (1 : ℝ))
        (volume.prod (μ.prod μ)) :=
      (integrable_gaussian_2d ht).mul_prod (integrable_const (1 : ℝ))
    have hcont : Continuous (fun q : E × (E × E) ↦
        (𝐞 (⟪q.2.2 - q.2.1, q.1⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖q.1‖ ^ 2) : ℝ) : ℂ)) := by
      fun_prop
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
    exact le_rfl
  have hlhs_expand : ∀ ξ : E,
      ((‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ p : E × E,
        (𝐞 (⟪p.2 - p.1, ξ⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) ∂(μ.prod μ) := by
    intro ξ
    have hsq : ((‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) =
        MeasureTheory.fourierMeasure μ ξ * star (MeasureTheory.fourierMeasure μ ξ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj : star (MeasureTheory.fourierMeasure μ ξ) = ∫ y : E, (𝐞 (⟪y, ξ⟫) : ℂ) ∂μ := by
      rw [MeasureTheory.fourierMeasure_def]
      simp_rw [expChar_eq_fourierChar]
      rw [Complex.star_def, ← integral_conj]
      congr 1 with y
      rw [← Circle.coe_inv_eq_conj, Real.fourierChar.map_neg_eq_inv, inv_inv]
    let A : E → ℂ := fun x ↦ (𝐞 (-⟪x, ξ⟫) : ℂ)
    let B : E → ℂ := fun y ↦ (𝐞 (⟪y, ξ⟫) : ℂ)
    have hpm : (∫ x : E, A x ∂μ) * (∫ y : E, B y ∂μ) =
        ∫ p : E × E, A p.1 * B p.2 ∂(μ.prod μ) :=
      (MeasureTheory.integral_prod_mul A B).symm
    have hfourier_eq : MeasureTheory.fourierMeasure μ ξ = ∫ x : E, A x ∂μ := by
      rw [MeasureTheory.fourierMeasure_def]
      simp_rw [expChar_eq_fourierChar]
      rfl
    rw [Complex.ofReal_mul, hsq, hconj, hfourier_eq, hpm, ← integral_mul_const]
    congr 1 with p
    dsimp only [A, B]
    rw [inner_sub_left, sub_eq_add_neg, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hlhs_ofReal :
      ((∫ ξ : E, ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
        Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : E,
        ((‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) :=
    (integral_ofReal
      (f := fun ξ : E ↦
        ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))).symm
  rw [hlhs_ofReal, funext hlhs_expand, integral_integral_swap hprod_int]
  have hinner : ∀ p : E × E,
      (∫ ξ : E, (𝐞 (⟪p.2 - p.1, ξ⟫) : ℂ) * ((Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
      ((t⁻¹ * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) : ℝ) : ℂ) := by
    intro p
    rw [fourier_gaussian_2d (p.2 - p.1) ht, norm_sub_rev]
  have hrhs_int : Integrable (fun p : E × E ↦
      t⁻¹ * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)) (μ.prod μ) := by
    have hcont : Continuous (fun p : E × E ↦ t⁻¹ * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)) := by
      fun_prop
    refine (integrable_const (t⁻¹ : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (Real.exp_pos _).le)]
    have hexp : Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [Real.pi_pos, sq_nonneg ‖p.1 - p.2‖]) ht.le
    exact (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr ht.le)).trans_eq (mul_one _)
  have hof_prod :
      (∫ p : E × E, ((t⁻¹ * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) : ℝ) : ℂ) ∂(μ.prod μ)) =
      ((∫ p : E × E, t⁻¹ * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) ∂(μ.prod μ) : ℝ) : ℂ) := by
    dsimp only [E]
    exact integral_ofReal
  rw [funext hinner, hof_prod]
  congr 1
  dsimp only [E] at hrhs_int ⊢
  rw [integral_prod _ hrhs_int]
  simp_rw [integral_const_mul]

end GaussianFourier

/-! ### 2. Fourier Riesz Energy Bound for Frostman Measures on `ℝ²` -/

section FrostmanRieszEnergy

private lemma lintegral_Ioi_rpow_mul_exp_neg_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-c * t)) =
      ENNReal.ofReal (Real.Gamma a * c ^ (-a)) := by
  have himg : (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc ht
    · intro hu; exact ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun t : ℝ ↦ c * t)
        (ContinuousLinearMap.toSpanSingleton ℝ c) (Ioi 0) t :=
    fun t _ ↦ by
      simpa using ((hasDerivAt_id t).const_mul c).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hc.ne' h
  have hgam_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hgam_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) = Real.Gamma a :=
    (Real.Gamma_eq_integral ha).symm
  have hchg : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) =
      ∫ t in Ioi (0 : ℝ), c • (Real.exp (-(c * t)) * (c * t) ^ (a - 1)) := by
    calc
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1)
          = ∫ u in (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) := by
            rw [himg]
      _ = ∫ t in Ioi (0 : ℝ), |(ContinuousLinearMap.toSpanSingleton ℝ c).det| •
            (Real.exp (-(c * t)) * (c * t) ^ (a - 1)) :=
          MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
            volume measurableSet_Ioi hderiv hinj _
      _ = ∫ t in Ioi (0 : ℝ), c • (Real.exp (-(c * t)) * (c * t) ^ (a - 1)) := by
          simp [abs_of_pos hc]
  have hint_chg : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-c * t)) (Ioi 0) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1))).mp (by rwa [himg])
    have h2 : IntegrableOn (fun t : ℝ ↦ c ^ a * (t ^ (a - 1) * Real.exp (-c * t))) (Ioi 0) := by
      refine h1.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      simp only [ContinuousLinearMap.det_toSpanSingleton, abs_of_pos hc, smul_eq_mul,
        Real.mul_rpow hc.le ht.le]
      have hca : c * c ^ (a - 1) = c ^ a := by
        conv_lhs => arg 1; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc]
        ring_nf
      rw [show -(c * t) = -c * t by ring]
      calc
        c * (Real.exp (-c * t) * (c ^ (a - 1) * t ^ (a - 1)))
            = (c * c ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-c * t)) := by ring
        _ = c ^ a * (t ^ (a - 1) * Real.exp (-c * t)) := by rw [hca]
    have h3 : IntegrableOn (fun t : ℝ ↦ c ^ (-a) * (c ^ a * (t ^ (a - 1) * Real.exp (-c * t))))
        (Ioi 0) := h2.const_mul (c ^ (-a))
    refine h3.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  have hval : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-c * t) = Real.Gamma a * c ^ (-a) := by
    have h4 : Real.Gamma a = c ^ a * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-c * t) := by
      rw [← hgam_eq, hchg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [smul_eq_mul, Real.mul_rpow hc.le ht.le]
      have hca : c * c ^ (a - 1) = c ^ a := by
        conv_lhs => arg 1; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc]
        ring_nf
      rw [show -(c * t) = -c * t by ring]
      calc
        c * (Real.exp (-c * t) * (c ^ (a - 1) * t ^ (a - 1)))
            = (c * c ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-c * t)) := by ring
        _ = c ^ a * (t ^ (a - 1) * Real.exp (-c * t)) := by rw [hca]
    rw [h4, mul_comm (c ^ a), mul_assoc, ← Real.rpow_add hc, add_neg_cancel,
      Real.rpow_zero, mul_one]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_chg]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.out.le _) (Real.exp_pos _).le

private lemma lintegral_Ioi_rpow_mul_exp_neg_div {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-c / t)) =
      ENNReal.ofReal (Real.Gamma a * c ^ (-a)) := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact inv_pos.mpr hu
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun u : ℝ ↦ u⁻¹)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(u ^ 2)⁻¹)) (Ioi 0) u :=
    fun u (hu : 0 < u) ↦ by
      simpa using (hasDerivAt_inv hu.ne').hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  have hlint_eq := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-c / t)))
  rw [himg] at hlint_eq
  rw [hlint_eq, ← lintegral_Ioi_rpow_mul_exp_neg_mul ha hc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  simp only [ContinuousLinearMap.det_toSpanSingleton, abs_neg,
    abs_of_pos (inv_pos.mpr (pow_pos hu 2))]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u))]
  congr 1
  have hu2 : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]
  have huinv : (u⁻¹) ^ (-a - 1) = u ^ (a + 1) := by
    rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    congr 1
    ring
  rw [hu2, huinv, div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add hu]
  congr 2
  ring

/-- **Fourier Riesz energy bound for Frostman measures on `ℝ²` (`arXiv:2111.12327`, Section 3.2)**:
if `0 < s < s' < 2` and `μ` is a finite `s'`-Frostman measure on `ℝ²`, then
`ξ ↦ ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman
    {s s' : ℝ} (hs : 0 < s) (hss' : s < s') (hs' : s' < 2)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    {C : ℝ≥0∞} (hF : IsFrostmanMeasure μ s' C ⊤) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hs2 : s < 2 := lt_trans hss' hs'
  have hE_lt : MeasureTheory.rieszEnergy s μ < ⊤ := hF.rieszEnergy_lt_top hs.le hss'
  have hnull : NullSingletonClass μ :=
    MeasureTheory.nullSingletonClass_of_rieszEnergy_lt_top hs hE_lt
  have hF_cont : Continuous (MeasureTheory.fourierMeasure μ) :=
    MeasureTheory.continuous_fourierMeasure μ
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦
      ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) volume :=
    ((hF_cont.norm.pow 2).measurable.mul
      (continuous_norm.measurable.pow_const (s - 2))).aestronglyMeasurable
  have h_id_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ ξ : E,
        ENNReal.ofReal (t ^ (-s / 2) * (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))) =
      ∫⁻ p : E × E,
        ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t))
        ∂(μ.prod μ) := by
    intro t (ht : 0 < t)
    have hgauss := integral_norm_fourierMeasure_sq_mul_gaussian_eq μ ht
    have hlhs_int : Integrable (fun ξ : E ↦
        t ^ (-s / 2) *
          (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))) := by
      refine ((integrable_gaussian_2d ht).const_mul (t ^ (-s / 2) * (μ.real univ) ^ 2)).mono'
        (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))]
      have hb : ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 ≤ (μ.real univ) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg measureReal_nonneg]
          exact MeasureTheory.norm_fourierMeasure_le μ ξ)
      calc
        t ^ (-s / 2) *
            (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))
            ≤ t ^ (-s / 2) * ((μ.real univ) ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
              gcongr
        _ = t ^ (-s / 2) * (μ.real univ) ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) := by ring
    have hrhs_int : Integrable (fun p : E × E ↦
        t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)) (μ.prod μ) := by
      refine (integrable_const (t ^ (-s / 2 - 1))).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
      have hexp : Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [Real.pi_pos, sq_nonneg ‖p.1 - p.2‖]) ht.le
      exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le _)).trans_eq (mul_one _)
    rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
          (ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
            (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)),
        ← ofReal_integral_eq_lintegral_ofReal hrhs_int
          (ae_of_all _ fun p ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    congr 1
    rw [integral_const_mul, hgauss, integral_prod _ hrhs_int]
    have htpow : t ^ (-s / 2) * t⁻¹ = t ^ (-s / 2 - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
      ring_nf
    simp_rw [integral_const_mul, ← mul_assoc, htpow]
    rfl
  have htonelli :
      (∫⁻ ξ : E,
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2) * (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
            Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))))) =
      ∫⁻ p : E × E,
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)))
        ∂(μ.prod μ) := by
    have hmeas_lhs : Measurable (Function.uncurry fun (t : ℝ) (ξ : E) ↦
        ENNReal.ofReal (t ^ (-s / 2) * (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul
        (((hF_cont.norm.pow 2).measurable.comp measurable_snd).mul
          (Real.measurable_exp.comp (((measurable_const.mul measurable_fst).mul
            ((continuous_norm.pow 2).measurable.comp measurable_snd))))))
    have hmeas_rhs : Measurable (Function.uncurry fun (t : ℝ) (p : E × E) ↦
        ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t))) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul
        (Real.measurable_exp.comp ((measurable_const.mul
          ((continuous_norm.pow 2).measurable.comp
            ((measurable_fst.sub measurable_snd).comp measurable_snd))).div
          measurable_fst)))
    have hlhs_swap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
      hmeas_lhs.aemeasurable
    have hrhs_swap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := μ.prod μ) hmeas_rhs.aemeasurable
    rw [← hlhs_swap, ← hrhs_swap]
    exact setLIntegral_congr_fun measurableSet_Ioi h_id_t
  have hlhs_eval :
      (∫⁻ ξ : E, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-s / 2) * (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
          Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)))) =
      ENNReal.ofReal (Real.Gamma (1 - s / 2) * Real.pi ^ (s / 2 - 1)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    have hne0 : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne0] with ξ hξ
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hc : 0 < Real.pi * ‖ξ‖ ^ 2 := by positivity
    have ha : 0 < 1 - s / 2 := by linarith
    have hinner_ξ :
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2) * (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 *
            Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)))) =
        ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ ((1 - s / 2) - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have hexp1 : -s / 2 = (1 - s / 2) - 1 := by ring
      have hexp2 : -Real.pi * t * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t := by ring
      rw [hexp1, hexp2]
      ring
    rw [hinner_ξ, lintegral_Ioi_rpow_mul_exp_neg_mul ha hc,
      ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos ha).le
        (Real.rpow_nonneg Real.pi_pos.le _))]
    congr 1
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖),
      show -(1 - s / 2) = s / 2 - 1 by ring,
      show ‖ξ‖ ^ 2 = ‖ξ‖ ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hξn.le,
      show (2 : ℝ) * (s / 2 - 1) = s - 2 by ring]
    ring
  have hrhs_eval :
      (∫⁻ p : E × E, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)))
        ∂(μ.prod μ)) =
      ENNReal.ofReal (Real.Gamma (s / 2) * Real.pi ^ (-s / 2)) *
        MeasureTheory.rieszEnergy s μ := by
    rw [MeasureTheory.rieszEnergy_eq_lintegral_prod s μ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    have hdiag : (μ.prod μ) {p : E × E | p.1 = p.2} = 0 := by
      have hmeas_diag : MeasurableSet {p : E × E | p.1 = p.2} :=
        isClosed_eq continuous_fst continuous_snd |>.measurableSet
      rw [Measure.prod_apply hmeas_diag]
      have hsec : ∀ x : E, μ (Prod.mk x ⁻¹' {p : E × E | p.1 = p.2}) = 0 := fun x ↦ by
        have : Prod.mk x ⁻¹' {p : E × E | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
        rw [this, measure_singleton]
      simp_rw [hsec]
      simp
    have hae_ne : ∀ᵐ p : E × E ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa using hdiag
    filter_upwards [hae_ne] with p hp
    have hpn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hc : 0 < Real.pi * ‖p.1 - p.2‖ ^ 2 := by positivity
    have ha : 0 < s / 2 := by linarith
    have hrew : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t))) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-(s / 2) - 1) * Real.exp (-(Real.pi * ‖p.1 - p.2‖ ^ 2) / t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 2
      · congr 1; ring
      · congr 1; ring
    rw [hrew, lintegral_Ioi_rpow_mul_exp_neg_div ha hc, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_pos hpn,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos ha).le
        (Real.rpow_nonneg Real.pi_pos.le _))]
    congr 1
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
      show ‖p.1 - p.2‖ ^ 2 = ‖p.1 - p.2‖ ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hpn.le,
      show (2 : ℝ) * -(s / 2) = -s by ring,
      show -(s / 2) = -s / 2 by ring]
    ring
  have hfin :
      ∫⁻ ξ : E, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) < ⊤ := by
    have hprod_lt :
        ENNReal.ofReal (Real.Gamma (1 - s / 2) * Real.pi ^ (s / 2 - 1)) *
          ∫⁻ ξ : E, ENNReal.ofReal
            (‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) < ⊤ := by
      rw [← hlhs_eval, htonelli, hrhs_eval]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_lt
    have hpos_const : 0 < ENNReal.ofReal (Real.Gamma (1 - s / 2) * Real.pi ^ (s / 2 - 1)) := by
      rw [ENNReal.ofReal_pos]
      exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos Real.pi_pos _)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos_const.ne'] at hprod_lt
    exact lt_irrefl ⊤ hprod_lt
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ξ ↦ ?_) hfin
  rw [Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]

/-- Mollifying a Frostman measure with a nonnegative unit-integral Schwartz mollifier does not
increase its Fourier `s`-energy. -/
theorem integral_norm_fourier_mollified_sq_mul_rpow_le
    {s s' : ℝ} (hs : 0 < s) (hss' : s < s') (hs' : s' < 2)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    {C : ℝ≥0∞} (hF : IsFrostmanMeasure μ s' C ⊤)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∫ x, ψ x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2) ≤
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hint_μ := integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman hs hss' hs' hF
  have hle : ∀ ξ : E,
      ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2) ≤
        ‖MeasureTheory.fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2) := fun ξ ↦ by
    gcongr
    exact norm_fourier_mollifiedMeasureDensity_le μ ψ hψ₀ hψ₁ hε ξ
  have hmeas_moll : AEStronglyMeasurable (fun ξ : E ↦
      ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) volume := by
    have hm : Integrable (mollifiedMeasureDensity μ ψ ε) := by
      have hprod : Integrable (fun p : E × E ↦
          ε ^ (-(2 : ℝ)) * ψ (ε⁻¹ • (p.1 - p.2))) (volume.prod μ) := by
        rw [← Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
        · simp only [Function.comp_apply, Prod.swap_prod_mk]
          constructor
          · refine ae_of_all _ fun y ↦ ?_
            have h1 : Integrable (fun x : E ↦ ψ (ε⁻¹ • (x - y))) volume :=
              (ψ.integrable.comp_smul (μ := volume) (inv_ne_zero hε.ne')).comp_sub_right y
            exact h1.const_mul _
          · have hconst : ∀ y : E,
                ∫ x : E, ‖ε ^ (-(2 : ℝ)) * ψ (ε⁻¹ • (x - y))‖ = ∫ w : E, |ψ w| := fun y ↦ by
              simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _)]
              rw [integral_const_mul,
                integral_sub_right_eq_self (fun x : E ↦ |ψ (ε⁻¹ • x)|) y,
                volume.integral_comp_smul (fun w : E ↦ |ψ w|) ε⁻¹]
              have hdim : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
              have hdet : |(ε⁻¹ ^ 2)⁻¹| = ε ^ 2 := by
                rw [abs_of_pos (by positivity), inv_pow, inv_inv]
              rw [hdim, Real.rpow_neg hε.le, Real.rpow_ofNat, smul_eq_mul, hdet, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
            rw [funext hconst]
            exact integrable_const _
        · exact (by fun_prop : Continuous fun p : E × E ↦
            ε ^ (-(2 : ℝ)) * ψ (ε⁻¹ • (p.2 - p.1))).aestronglyMeasurable
      have hleft := hprod.integral_prod_left
      simp_rw [integral_const_mul] at hleft
      exact hleft
    have hFc : Continuous (𝓕 (fun x : E ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hm.ofReal
    exact ((hFc.norm.pow 2).measurable.mul
      (continuous_norm.measurable.pow_const (s - 2))).aestronglyMeasurable
  have hint_moll : Integrable (fun ξ : E ↦
      ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 2)) := by
    refine hint_μ.mono' hmeas_moll (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hle ξ
  exact ⟨hint_moll, integral_mono hint_moll hint_μ hle⟩

end FrostmanRieszEnergy

end Papers.arxiv_2111_12327
