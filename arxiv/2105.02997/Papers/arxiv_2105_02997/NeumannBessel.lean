module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.HankelTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction

import PaperLib.Analysis.Distribution.OneDimDistribution

/-!
# The `2π`-Normalized Hankel Transform, Hankel Closure, and Neumann's Addition Formula for `J_0`

This module formalizes the radial Fourier–Hankel analysis and Bessel-function identities underlying
Sections II.B and III of Brad Osgood's note on the convolution of circle impulses
(`arXiv:2105.02997v1`):

1. **Osgood's `2π`-normalized zeroth-order Hankel transform and radial 2D Fourier transform**:
   `hankelTransform2Pi`, its bridge to `MeasureTheory.hankelTransform 0`, linearity, parity,
   continuity, orthogonal invariance of the 2D Fourier transform on radial functions, and the
   exact reduction of `𝓕` and `𝓕⁻` on radial functions on `EuclideanSpace ℝ (Fin 2)` to
   `hankelTransform2Pi`.
2. **Hankel self-inversion and the distributional Hankel closure equation**:
   pointwise self-inversion of `hankelTransform2Pi` on radial Schwartz functions and on continuous
   integrable radial functions with integrable Fourier transform, together with the distributional
   closure identities on `(0, ∞)` in both unit and `2π`-scaled frequency normalizations.
3. **Planar Bessel integrals and Neumann's product-to-integral formula for `J_0`**:
   evaluation of `∫_0^{2π} exp(-i (w₁ cos α + w₂ sin α)) dα` and its cosine counterpart in terms
   of `J_0(√(w₁² + w₂²))`, Neumann's product formula for `J_0(a) J_0(b)`, and its `2π`-scaled form.

## Main declarations

* `Papers.arxiv_2105_02997.hankelTransform2Pi`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_def`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_eq_hankelTransform`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_zero`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_congr_ae`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_smul`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_neg`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_add`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_neg_arg`,
  `Papers.arxiv_2105_02997.continuous_hankelTransform2Pi`:
  Osgood's `2π`-normalized zeroth-order Hankel transform and its algebraic/analytic properties.
* `Papers.arxiv_2105_02997.fourier_radial_invariance`,
  `Papers.arxiv_2105_02997.fourierInv_eq_fourier_of_radial`,
  `Papers.arxiv_2105_02997.fourier_polarVec2D_eq_hankelTransform2Pi`,
  `Papers.arxiv_2105_02997.fourier_eq_hankelTransform2Pi`,
  `Papers.arxiv_2105_02997.fourierInv_polarVec2D_eq_hankelTransform2Pi`,
  `Papers.arxiv_2105_02997.fourierInv_eq_hankelTransform2Pi`:
  orthogonal equivariance and Hankel representation of the 2D Fourier and inverse Fourier
  transforms of radial functions.
* `Papers.arxiv_2105_02997.hankelTransform2Pi_involutive_of_integrable`,
  `Papers.arxiv_2105_02997.hankelTransform2Pi_involutive_schwartz`,
  `Papers.arxiv_2105_02997.integrableOn_mul_integral_besselJ_zero_closure`,
  `Papers.arxiv_2105_02997.integral_besselJ_zero_closure`,
  `Papers.arxiv_2105_02997.integrableOn_mul_integral_besselJ_zero_two_pi_closure`,
  `Papers.arxiv_2105_02997.integral_besselJ_zero_two_pi_closure`,
  `Papers.arxiv_2105_02997.exists_testFunction_Ioi_besselJ_zero_closure_eq_one`:
  Hankel self-inversion and distributional closure equations on `(0, ∞)`.
* `Papers.arxiv_2105_02997.integral_zero_two_pi_exp_cos_sin`,
  `Papers.arxiv_2105_02997.integral_zero_two_pi_cos_cos_sin`,
  `Papers.arxiv_2105_02997.besselJ_zero_mul_besselJ_zero`,
  `Papers.arxiv_2105_02997.besselJ_zero_two_pi_mul_eq_integral`:
  planar Bessel integrals and Neumann's addition/product formula for `J_0`.

## Source correspondence

* `circle_convolution.tex` Section II.B (Radial Functions, unnumbered display for
  `(\mathcal{F} f)^\sim = \mathcal{H} \tilde f`):
  `hankelTransform2Pi`, `hankelTransform2Pi_eq_hankelTransform`, `fourier_radial_invariance`,
  `fourier_eq_hankelTransform2Pi`, `fourierInv_eq_hankelTransform2Pi`.
* `circle_convolution.tex` Section III (Hankel self-inversion and closure equation):
  `hankelTransform2Pi_involutive_schwartz`, `hankelTransform2Pi_involutive_of_integrable`,
  `integral_besselJ_zero_closure`, `integral_besselJ_zero_two_pi_closure`.
* `circle_convolution.tex` Section III (``):
  `integral_zero_two_pi_exp_cos_sin`, `integral_zero_two_pi_cos_cos_sin`,
  `besselJ_zero_mul_besselJ_zero`, `besselJ_zero_two_pi_mul_eq_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform Real SchwartzMap Topology

/-! ### Section 1: Osgood's `2π`-normalized Hankel transform and radial 2D Fourier transform -/

private lemma two_pi_pos_real : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero_real : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos_real.ne'

private lemma two_pi_ne_zero_complex : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma exists_polarVec2D_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, polarVec2D ‖x‖ θ = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hre : z.re = x 0 := by simp [z]
  have him : z.im = x 1 := by simp [z]
  have hnorm : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  refine ⟨z.arg, ?_⟩
  ext i; fin_cases i
  · change polarVec2D ‖x‖ z.arg 0 = x 0
    rw [polarVec2D_apply_zero, ← hnorm, Complex.norm_mul_cos_arg, hre]
  · change polarVec2D ‖x‖ z.arg 1 = x 1
    rw [polarVec2D_apply_one, ← hnorm, Complex.norm_mul_sin_arg, him]

/-- Osgood's `2π`-normalized zeroth-order Hankel transform
`hankelTransform2Pi g r = 2π ∫ ρ in Ioi 0, g ρ * J_0(2π r ρ) * ρ`. -/
def hankelTransform2Pi (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) *
    ∫ ρ in Set.Ioi (0 : ℝ), g ρ * (Real.besselJ 0 (2 * Real.pi * r * ρ) : ℂ) * (ρ : ℂ)

/-- Unfolding identity for `hankelTransform2Pi`. -/
theorem hankelTransform2Pi_def (g : ℝ → ℂ) (r : ℝ) :
    hankelTransform2Pi g r =
      2 * (Real.pi : ℂ) *
        ∫ ρ in Set.Ioi (0 : ℝ), g ρ * (Real.besselJ 0 (2 * Real.pi * r * ρ) : ℂ) * (ρ : ℂ) := by
  rw [hankelTransform2Pi]

/-- Expresses `hankelTransform2Pi` in terms of `hankelTransform 0` evaluated at `2π r`. -/
theorem hankelTransform2Pi_eq_hankelTransform (g : ℝ → ℂ) (r : ℝ) :
    hankelTransform2Pi g r = 2 * (Real.pi : ℂ) * hankelTransform 0 g (2 * Real.pi * r) := by
  rw [hankelTransform2Pi_def, hankelTransform_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  rw [Int.cast_zero, show 2 * Real.pi * r * ρ = ρ * (2 * Real.pi * r) by ring]

@[simp]
theorem hankelTransform2Pi_zero (r : ℝ) : hankelTransform2Pi 0 r = 0 := by
  rw [hankelTransform2Pi_eq_hankelTransform, hankelTransform_zero, mul_zero]

/-- Congruence of `hankelTransform2Pi` for radial profiles agreeing almost everywhere on
`(0, ∞)`. -/
theorem hankelTransform2Pi_congr_ae {g₁ g₂ : ℝ → ℂ}
    (hg : g₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) (r : ℝ) :
    hankelTransform2Pi g₁ r = hankelTransform2Pi g₂ r := by
  rw [hankelTransform2Pi_eq_hankelTransform, hankelTransform2Pi_eq_hankelTransform,
    hankelTransform_congr_ae hg]

/-- Complex scalar homogeneity of `hankelTransform2Pi`. -/
theorem hankelTransform2Pi_smul (c : ℂ) (g : ℝ → ℂ) (r : ℝ) :
    hankelTransform2Pi (c • g) r = c * hankelTransform2Pi g r := by
  rw [hankelTransform2Pi_eq_hankelTransform, hankelTransform_smul,
    hankelTransform2Pi_eq_hankelTransform]
  ring

/-- Negation commutes with `hankelTransform2Pi`. -/
theorem hankelTransform2Pi_neg (g : ℝ → ℂ) (r : ℝ) :
    hankelTransform2Pi (-g) r = -hankelTransform2Pi g r := by
  rw [hankelTransform2Pi_eq_hankelTransform, hankelTransform_neg,
    hankelTransform2Pi_eq_hankelTransform]
  ring

/-- Additivity of `hankelTransform2Pi` for radially weighted integrable profiles on `(0, ∞)`. -/
theorem hankelTransform2Pi_add {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn (fun ρ : ℝ ↦ g₁ ρ * (ρ : ℂ)) (Set.Ioi (0 : ℝ)) volume)
    (hg₂ : IntegrableOn (fun ρ : ℝ ↦ g₂ ρ * (ρ : ℂ)) (Set.Ioi (0 : ℝ)) volume) (r : ℝ) :
    hankelTransform2Pi (g₁ + g₂) r = hankelTransform2Pi g₁ r + hankelTransform2Pi g₂ r := by
  rw [hankelTransform2Pi_eq_hankelTransform, hankelTransform_add hg₁ hg₂,
    hankelTransform2Pi_eq_hankelTransform, hankelTransform2Pi_eq_hankelTransform, mul_add]

/-- Evenness of `hankelTransform2Pi` in the radial frequency argument. -/
@[simp]
theorem hankelTransform2Pi_neg_arg (g : ℝ → ℂ) (r : ℝ) :
    hankelTransform2Pi g (-r) = hankelTransform2Pi g r := by
  rw [hankelTransform2Pi_eq_hankelTransform, mul_neg, hankelTransform_neg_arg, zpow_zero, one_mul,
    ← hankelTransform2Pi_eq_hankelTransform]

/-- Global continuity of `hankelTransform2Pi g` when `ρ ↦ g ρ * ρ` is integrable on `(0, ∞)`. -/
theorem continuous_hankelTransform2Pi {g : ℝ → ℂ}
    (hg : IntegrableOn (fun ρ : ℝ ↦ g ρ * (ρ : ℂ)) (Set.Ioi (0 : ℝ)) volume) :
    Continuous (hankelTransform2Pi g) := by
  have heq : hankelTransform2Pi g =
      fun r : ℝ ↦ 2 * (Real.pi : ℂ) * hankelTransform 0 g (2 * Real.pi * r) :=
    funext (hankelTransform2Pi_eq_hankelTransform g)
  rw [heq]
  exact continuous_const.mul
    ((continuous_hankelTransform hg).comp (continuous_const.mul continuous_id))

/-- If `f : EuclideanSpace ℝ (Fin 2) → ℂ` is invariant under an orthogonal transformation `A`,
then so is its 2D Fourier transform `𝓕 f`. -/
theorem fourier_radial_invariance
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ∀ x, f (A x) = f x)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 f (A ξ) = 𝓕 f ξ := by
  rw [← Real.fourier_comp_linearIsometry A f ξ, show f ∘ A = f from funext hf]

/-- For a norm-radial function on `EuclideanSpace ℝ (Fin 2)`, the inverse Fourier transform `𝓕⁻`
coincides with the forward Fourier transform `𝓕`. -/
theorem fourierInv_eq_fourier_of_radial {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → H x = H y)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ H ξ = 𝓕 H ξ := by
  have heven : (fun x ↦ H (-x)) = H := funext fun x ↦ hrad (-x) x (norm_neg x)
  rw [Real.fourierInv_eq_fourier_comp_neg, heven]

/-- Polar-coordinate evaluation of the 2D Fourier transform of an integrable radial function via
`hankelTransform2Pi`. -/
theorem fourier_polarVec2D_eq_hankelTransform2Pi {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume)
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → f x = f y)
    (r θ : ℝ) :
    𝓕 f (polarVec2D r θ) = hankelTransform2Pi (fun ρ ↦ f (polarVec2D ρ 0)) r := by
  have hmode : ∀ ρ > 0, ∀ φ,
      f (polarVec2D ρ φ) =
        f (polarVec2D ρ 0) * Complex.exp (Complex.I * (0 : ℤ) * φ) := fun ρ _ φ ↦ by
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact hrad _ _ (by simp)
  rw [fourier_angularMode hmode hf r θ, hankelTransform2Pi_eq_hankelTransform]
  simp

/-- The 2D Fourier transform of an integrable norm-radial function `f` on
`EuclideanSpace ℝ (Fin 2)` equals `hankelTransform2Pi (fun ρ ↦ f (polarVec2D ρ 0)) ‖ξ‖`. -/
theorem fourier_eq_hankelTransform2Pi {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f volume)
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → f x = f y)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 f ξ = hankelTransform2Pi (fun ρ ↦ f (polarVec2D ρ 0)) ‖ξ‖ := by
  obtain ⟨θ, hθ⟩ := exists_polarVec2D_norm ξ
  conv_lhs => rw [← hθ]
  exact fourier_polarVec2D_eq_hankelTransform2Pi hf hrad ‖ξ‖ θ

/-- Polar-coordinate evaluation of the 2D inverse Fourier transform of an integrable radial
function via `hankelTransform2Pi`. -/
theorem fourierInv_polarVec2D_eq_hankelTransform2Pi {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH : Integrable H volume)
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → H x = H y)
    (r θ : ℝ) :
    𝓕⁻ H (polarVec2D r θ) = hankelTransform2Pi (fun ρ ↦ H (polarVec2D ρ 0)) r := by
  rw [fourierInv_eq_fourier_of_radial hrad, fourier_polarVec2D_eq_hankelTransform2Pi hH hrad]

/-- The 2D inverse Fourier transform of an integrable norm-radial function `H` on
`EuclideanSpace ℝ (Fin 2)` equals `hankelTransform2Pi (fun ρ ↦ H (polarVec2D ρ 0)) ‖ξ‖`. -/
theorem fourierInv_eq_hankelTransform2Pi {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH : Integrable H volume)
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → H x = H y)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ H ξ = hankelTransform2Pi (fun ρ ↦ H (polarVec2D ρ 0)) ‖ξ‖ := by
  rw [fourierInv_eq_fourier_of_radial hrad, fourier_eq_hankelTransform2Pi hH hrad]

/-! ### Section 2: Hankel self-inversion and the distributional Hankel closure equation -/

/-- **Hankel self-inversion** for a continuous integrable radial function on
`EuclideanSpace ℝ (Fin 2)` with integrable Fourier transform. -/
theorem hankelTransform2Pi_involutive_of_integrable {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume) (hF_int : Integrable (𝓕 f) volume)
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → f x = f y) (ρ : ℝ) :
    hankelTransform2Pi (hankelTransform2Pi (fun r ↦ f (polarVec2D r 0))) ρ =
      f (polarVec2D ρ 0) := by
  have hF_rad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → 𝓕 f x = 𝓕 f y := fun x y hxy ↦ by
    rw [fourier_eq_hankelTransform2Pi hf_int hrad x,
      fourier_eq_hankelTransform2Pi hf_int hrad y, hxy]
  have hprof : (fun r ↦ 𝓕 f (polarVec2D r 0)) =
      hankelTransform2Pi (fun r ↦ f (polarVec2D r 0)) :=
    funext fun r ↦ fourier_polarVec2D_eq_hankelTransform2Pi hf_int hrad r 0
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) (polarVec2D ρ 0)
  rw [fourierInv_polarVec2D_eq_hankelTransform2Pi hF_int hF_rad ρ 0, hprof] at hinv
  exact hinv

/-- **Hankel self-inversion** for radial Schwartz functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hankelTransform2Pi_involutive_schwartz (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → φ x = φ y) (ρ : ℝ) :
    hankelTransform2Pi (hankelTransform2Pi (fun r ↦ φ (polarVec2D r 0))) ρ =
      φ (polarVec2D ρ 0) :=
  hankelTransform2Pi_involutive_of_integrable φ.continuous φ.integrable
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable) hrad ρ

private def radialDivTestFunction
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) where
  toFun x := χ (2 * Real.pi * ‖x‖) / (2 * Real.pi * ‖x‖)
  contDiff' := by
    have h0_notMem : (0 : ℝ) ∉ tsupport (χ : ℝ → ℝ) := fun h0 ↦
      lt_irrefl (0 : ℝ) (χ.tsupport_subset h0)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp (isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl 0 h0_notMem
    have hχ_zero_of_lt : ∀ {t : ℝ}, t < δ → χ t = 0 := fun {t} ht ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have ht_pos : 0 < t := χ.tsupport_subset hmem
      have hball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht
      exact hδ_ball hball hmem
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have hnhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (δ / (2 * Real.pi)) ∈ 𝓝 0 :=
        Metric.ball_mem_nhds 0 (div_pos hδ_pos two_pi_pos_real)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy
      have hy_lt : 2 * Real.pi * ‖y‖ < δ := by
        have hnorm : ‖y‖ < δ / (2 * Real.pi) := by simpa [Metric.mem_ball] using hy
        exact (lt_div_iff₀' two_pi_pos_real).mp hnorm
      rw [hχ_zero_of_lt hy_lt, zero_div]
    · have hrad_smooth : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * ‖y‖) x :=
        contDiffAt_const.mul (contDiffAt_norm ℝ hx)
      have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ χ (2 * Real.pi * ‖y‖)) x :=
        χ.contDiff.contDiffAt.comp x hrad_smooth
      exact hnum.div hrad_smooth (mul_ne_zero two_pi_ne_zero_real (norm_ne_zero_iff.mpr hx))
  hasCompactSupport' := by
    obtain ⟨R, hR⟩ := χ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R' : ℝ := max 0 R / (2 * Real.pi)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun x hx ↦ ?_
    have hχ_ne : χ (2 * Real.pi * ‖x‖) ≠ 0 := fun h0 ↦ hx (by dsimp only; rw [h0, zero_div])
    have hmem_R : 2 * Real.pi * ‖x‖ ∈ Metric.closedBall (0 : ℝ) R :=
      hR (subset_tsupport _ (Function.mem_support.mpr hχ_ne))
    have hle : 2 * Real.pi * ‖x‖ ≤ max 0 R := by
      have habs : |2 * Real.pi * ‖x‖| ≤ R := by simpa [Metric.mem_closedBall] using hmem_R
      exact (le_abs_self _).trans (habs.trans (le_max_right 0 R))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' two_pi_pos_real).mpr hle
  tsupport_subset' := Set.subset_univ _

private lemma radialDivTestFunction_apply
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDivTestFunction χ x = χ (2 * Real.pi * ‖x‖) / (2 * Real.pi * ‖x‖) := rfl

private lemma hankelTransform2Pi_radialDivSchwartz
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) (r : ℝ) :
    hankelTransform2Pi
        (fun s ↦ TestFunction.toSchwartzCLM (radialDivTestFunction χ) (polarVec2D s 0)) r =
      (2 * (Real.pi : ℂ))⁻¹ *
        ((∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r) : ℝ) : ℂ) := by
  rw [hankelTransform2Pi_def]
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ),
        TestFunction.toSchwartzCLM (radialDivTestFunction χ) (polarVec2D s 0) *
          (Real.besselJ 0 (2 * Real.pi * r * s) : ℂ) * (s : ℂ)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          ((χ (2 * Real.pi * s) * Real.besselJ 0 ((2 * Real.pi * s) * r) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    rw [TestFunction.toSchwartzCLM_apply, radialDivTestFunction_apply,
      norm_polarVec2D_of_nonneg hs.le,
      show 2 * Real.pi * r * s = (2 * Real.pi * s) * r by ring]
    push_cast
    field_simp [two_pi_ne_zero_complex, hs_ne]
  rw [hcongr, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_complex, one_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun k : ℝ ↦ ((χ k * Real.besselJ 0 (k * r) : ℝ) : ℂ)) 0 two_pi_pos_real
  rw [mul_zero] at hsub
  rw [hsub, Complex.real_smul, integral_complex_ofReal]
  push_cast
  rfl

/-- Radial weighted integrability on `(0, ∞)` of the Bessel transform of a compactly supported
test function on `(0, ∞)`, guaranteeing that the outer integral in the Hankel closure formula is
genuinely Lebesgue integrable. -/
theorem integrableOn_mul_integral_besselJ_zero_closure
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    IntegrableOn
      (fun r : ℝ ↦ (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)) * r)
      (Set.Ioi (0 : ℝ)) volume := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := TestFunction.toSchwartzCLM (radialDivTestFunction χ)
  have hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → φ x = φ y := fun x y hxy ↦ by
    simp only [φ, TestFunction.toSchwartzCLM_apply, radialDivTestFunction_apply, hxy]
  have hF_int : Integrable (𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ).integrable
  have hmode : ∀ r > 0, ∀ θ,
      𝓕 (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (polarVec2D r θ) =
        hankelTransform2Pi (fun s ↦ φ (polarVec2D s 0)) r *
          Complex.exp (Complex.I * (0 : ℤ) * θ) := fun r _ θ ↦ by
    simp [fourier_polarVec2D_eq_hankelTransform2Pi φ.integrable hrad r θ]
  have hrad_int := (integrable_angularMode_iff hmode).mp hF_int
  have hmul := hrad_int.const_mul (2 * (Real.pi : ℂ))
  have hre : IntegrableOn
      (fun r : ℝ ↦ Complex.re ((2 * (Real.pi : ℂ)) *
        (hankelTransform2Pi (fun s ↦ φ (polarVec2D s 0)) r * (r : ℂ))))
      (Set.Ioi (0 : ℝ)) volume := Complex.reCLM.integrable_comp hmul
  refine hre.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only [φ]
  rw [hankelTransform2Pi_radialDivSchwartz χ r]
  set I := ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)
  have hcancel : (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ))⁻¹ * (I : ℂ) * (r : ℂ)) =
      ((I * r : ℝ) : ℂ) := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_complex, one_mul]
    push_cast
    rfl
  rw [hcancel, Complex.ofReal_re]

/-- **Distributional Hankel closure equation** on `(0, ∞)`: for every smooth compactly supported
test function `χ` on `(0, ∞)` and every `k' > 0`,
`∫ r in Ioi 0, (∫ k in Ioi 0, χ k * J_0(k * r)) * J_0(k' * r) * r = χ k' / k'`. -/
theorem integral_besselJ_zero_closure
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ))
    {k' : ℝ} (hk' : 0 < k') :
    ∫ r in Set.Ioi (0 : ℝ),
      (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)) *
        Real.besselJ 0 (k' * r) * r =
      χ k' / k' := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := TestFunction.toSchwartzCLM (radialDivTestFunction χ)
  have hrad : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → φ x = φ y := fun x y hxy ↦ by
    simp only [φ, TestFunction.toSchwartzCLM_apply, radialDivTestFunction_apply, hxy]
  let ρ : ℝ := k' / (2 * Real.pi)
  have hρ_pos : 0 < ρ := div_pos hk' two_pi_pos_real
  have h2pi_ρ : 2 * Real.pi * ρ = k' := mul_div_cancel₀ k' two_pi_ne_zero_real
  have hinv := hankelTransform2Pi_involutive_schwartz φ hrad ρ
  have hrhs : φ (polarVec2D ρ 0) = ((χ k' / k' : ℝ) : ℂ) := by
    simp only [φ, TestFunction.toSchwartzCLM_apply, radialDivTestFunction_apply,
      norm_polarVec2D_of_nonneg hρ_pos.le, h2pi_ρ]
  have hlhs :
      hankelTransform2Pi (hankelTransform2Pi (fun s ↦ φ (polarVec2D s 0))) ρ =
        ((∫ r in Set.Ioi (0 : ℝ),
          (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)) *
            Real.besselJ 0 (k' * r) * r : ℝ) : ℂ) := by
    rw [hankelTransform2Pi_def]
    have hcongr :
        (∫ r in Set.Ioi (0 : ℝ),
          hankelTransform2Pi (fun s ↦ φ (polarVec2D s 0)) r *
            (Real.besselJ 0 (2 * Real.pi * ρ * r) : ℂ) * (r : ℂ)) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ r in Set.Ioi (0 : ℝ),
            (((∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)) *
              Real.besselJ 0 (k' * r) * r : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [φ]
      rw [hankelTransform2Pi_radialDivSchwartz χ r, h2pi_ρ]
      push_cast
      ring
    rw [hcongr, ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_complex, one_mul,
      integral_complex_ofReal]
  rw [hlhs, hrhs] at hinv
  exact Complex.ofReal_injective hinv

/-- Radial weighted integrability on `(0, ∞)` of the `2π`-scaled Bessel transform of a compactly
supported test function on `(0, ∞)`. -/
theorem integrableOn_mul_integral_besselJ_zero_two_pi_closure
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ)) :
    IntegrableOn
      (fun r : ℝ ↦ (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)) * r)
      (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun u ↦
    (2 * Real.pi)⁻¹ * ((∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * u)) * u)
  have hg : IntegrableOn g (Set.Ioi (2 * Real.pi * 0)) volume := by
    rw [mul_zero]
    exact (integrableOn_mul_integral_besselJ_zero_closure χ).const_mul (2 * Real.pi)⁻¹
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff g 0 two_pi_pos_real).mpr hg
  refine hcomp.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only [g]
  have hinner : (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * (2 * Real.pi * r))) =
      ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [show k * (2 * Real.pi * r) = 2 * Real.pi * k * r by ring]
  rw [hinner]
  set J := ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)
  calc (2 * Real.pi)⁻¹ * (J * (2 * Real.pi * r))
      = J * ((2 * Real.pi)⁻¹ * (2 * Real.pi) * r) := by ring
    _ = J * r := by rw [inv_mul_cancel₀ two_pi_ne_zero_real, one_mul]

/-- **`2π`-scaled distributional Hankel closure equation** on `(0, ∞)`: for every smooth compactly
supported test function `χ` on `(0, ∞)` and every `ρ > 0`,
`∫ r in Ioi 0, (∫ k in Ioi 0, χ k * J_0(2π k r)) * J_0(2π ρ r) * r = χ ρ / ((2π)^2 * ρ)`. -/
theorem integral_besselJ_zero_two_pi_closure
    (χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Set.Ioi (0 : ℝ),
      (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)) *
        Real.besselJ 0 (2 * Real.pi * ρ * r) * r =
      χ ρ / ((2 * Real.pi) ^ 2 * ρ) := by
  let G : ℝ → ℝ := fun u ↦
    (2 * Real.pi)⁻¹ *
      ((∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * u)) * Real.besselJ 0 (ρ * u) * u)
  have hcongr :
      (∫ r in Set.Ioi (0 : ℝ),
        (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)) *
          Real.besselJ 0 (2 * Real.pi * ρ * r) * r) =
      ∫ r in Set.Ioi (0 : ℝ), G (2 * Real.pi * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [G]
    have hinner :
        (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (2 * Real.pi * k * r)) =
          ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * (2 * Real.pi * r)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      rw [show 2 * Real.pi * k * r = k * (2 * Real.pi * r) by ring]
    rw [hinner, show 2 * Real.pi * ρ * r = ρ * (2 * Real.pi * r) by ring]
    set J := ∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * (2 * Real.pi * r))
    calc J * Real.besselJ 0 (ρ * (2 * Real.pi * r)) * r
        = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
            (J * Real.besselJ 0 (ρ * (2 * Real.pi * r)) * r) := by
          rw [inv_mul_cancel₀ two_pi_ne_zero_real, one_mul]
      _ = (2 * Real.pi)⁻¹ * (J * Real.besselJ 0 (ρ * (2 * Real.pi * r)) * (2 * Real.pi * r)) := by
          ring
  rw [hcongr, integral_comp_mul_left_Ioi G 0 two_pi_pos_real, mul_zero, smul_eq_mul]
  dsimp only [G]
  rw [integral_const_mul, integral_besselJ_zero_closure χ hρ]
  field_simp [two_pi_ne_zero_real, hρ.ne']

/-- Non-vacuity witness: there exists a smooth compactly supported test function `χ` on `(0, ∞)`
whose Hankel closure integral at `k' = 1` evaluates to `1`. -/
theorem exists_testFunction_Ioi_besselJ_zero_closure_eq_one :
    ∃ χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ),
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ k in Set.Ioi (0 : ℝ), χ k * Real.besselJ 0 (k * r)) * Real.besselJ 0 r * r = 1 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsub : tsupport (b : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    rw [b.tsupport_eq]
    intro x hx
    have habs : |x - 1| ≤ 1 / 2 := by
      simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
    rw [Set.mem_Ioi]
    linarith [(abs_le.mp habs).1]
  let χ : 𝓓((⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, hsub⟩
  refine ⟨χ, ?_⟩
  have hclosure := integral_besselJ_zero_closure χ zero_lt_one
  have hb1 : χ 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  rw [hb1, div_one] at hclosure
  simpa only [one_mul] using hclosure

/-! ### Section 3: Planar Bessel integrals and Neumann's addition formula for `J_0` -/

/-- Planar Bessel integral on `[0, 2π]`:
`∫ α in 0..(2π), exp(-i (w₁ cos α + w₂ sin α)) = 2π J_0(√(w₁² + w₂²))`. -/
theorem integral_zero_two_pi_exp_cos_sin (w₁ w₂ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((w₁ * Real.cos α + w₂ * Real.sin α : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) : ℂ) := by
  let z : ℂ := (w₁ : ℂ) + (w₂ : ℂ) * Complex.I
  let ρ : ℝ := Real.sqrt (w₁ ^ 2 + w₂ ^ 2)
  have hre : z.re = w₁ := by simp [z]
  have him : z.im = w₂ := by simp [z]
  have hnorm : ‖z‖ = ρ := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    simp [ρ, sq]
  have hw₁ : w₁ = ρ * Real.cos z.arg := by
    rw [← hre, ← Complex.norm_mul_cos_arg, hnorm]
  have hw₂ : w₂ = ρ * Real.sin z.arg := by
    rw [← him, ← Complex.norm_mul_sin_arg, hnorm]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((w₁ * Real.cos α + w₂ * Real.sin α : ℝ) : ℂ))) =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((0 : ℤ) * (α : ℂ) - (ρ : ℂ) * Real.cos (α - z.arg))) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have htrig : w₁ * Real.cos α + w₂ * Real.sin α = ρ * Real.cos (α - z.arg) := by
      rw [hw₁, hw₂, Real.cos_sub]
      ring
    rw [htrig]
    congr 1
    push_cast
    ring
  rw [hcongr, Complex.integral_exp_angular_sub_besselJ_zero_two_pi 0 z.arg (ρ : ℂ),
    ← Real.ofReal_besselJ_intCast 0 ρ]
  simp [ρ]

/-- Real planar cosine Bessel integral on `[0, 2π]`:
`∫ α in 0..(2π), cos(w₁ cos α + w₂ sin α) = 2π J_0(√(w₁² + w₂²))`. -/
theorem integral_zero_two_pi_cos_cos_sin (w₁ w₂ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (w₁ * Real.cos α + w₂ * Real.sin α) =
      2 * Real.pi * Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) := by
  have hc := congrArg Complex.re (integral_zero_two_pi_exp_cos_sin w₁ w₂)
  have hint : IntervalIntegrable
      (fun α : ℝ ↦ Complex.exp (-Complex.I * ((w₁ * Real.cos α + w₂ * Real.sin α : ℝ) : ℂ)))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hlhs :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((w₁ * Real.cos α + w₂ * Real.sin α : ℝ) : ℂ))).re =
      ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (w₁ * Real.cos α + w₂ * Real.sin α) := by
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hint]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have harg : -Complex.I * ((w₁ * Real.cos α + w₂ * Real.sin α : ℝ) : ℂ) =
        ((-(w₁ * Real.cos α + w₂ * Real.sin α) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [RCLike.re_to_complex, harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hrhs :
      (2 * (Real.pi : ℂ) * (Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) : ℂ)).re =
      2 * Real.pi * Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) := by
    rw [show 2 * (Real.pi : ℂ) * (Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) : ℂ) =
      ((2 * Real.pi * Real.besselJ 0 (Real.sqrt (w₁ ^ 2 + w₂ ^ 2)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rwa [hlhs, hrhs] at hc

private lemma intervalIntegral_zero_two_pi_sub_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Function.Periodic g (2 * Real.pi)) (α : ℝ) :
    (∫ β in (0 : ℝ)..(2 * Real.pi), g β) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (α - θ) := by
  have hF : Function.Periodic (fun t : ℝ ↦ g (α + t)) (2 * Real.pi) := fun t ↦ by
    dsimp only
    rw [← add_assoc, hg]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (α - θ)) =
      ∫ t in (-2 * Real.pi)..(0 : ℝ), g (α + t) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun t : ℝ ↦ g (α + t))
    simpa only [sub_eq_add_neg, neg_zero, neg_mul] using hc
  have h2 : (∫ t in (-2 * Real.pi)..(0 : ℝ), g (α + t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g (α + t) := by
    have hp := hF.intervalIntegral_add_eq (-2 * Real.pi) 0
    rwa [show -2 * Real.pi + 2 * Real.pi = (0 : ℝ) by ring, zero_add] at hp
  have h3 : (∫ t in (0 : ℝ)..(2 * Real.pi), g (α + t)) =
      ∫ β in α..(α + 2 * Real.pi), g β := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 2 * Real.pi) g α
  have h4 : (∫ β in α..(α + 2 * Real.pi), g β) = ∫ β in (0 : ℝ)..(2 * Real.pi), g β := by
    simpa only [zero_add] using hg.intervalIntegral_add_eq α 0
  exact (h1.trans (h2.trans (h3.trans h4))).symm

/-- **Neumann's product-to-integral formula** for `J_0`:
`J_0(a) J_0(b) = (2π)⁻¹ ∫ θ in 0..(2π), J_0(√(a² + b² - 2 a b cos θ))`. -/
theorem besselJ_zero_mul_besselJ_zero (a b : ℝ) :
    Real.besselJ 0 a * Real.besselJ 0 b =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ 0 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ)) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha : (∫ α in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (a : ℂ) * Real.cos α)) =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 a : ℂ) := by
    have h := Complex.integral_exp_angular_besselJ_zero_two_pi 0 (a : ℂ)
    rw [← Real.ofReal_besselJ_intCast 0 a] at h
    simp only [Int.cast_zero, zero_mul, zero_sub, zpow_zero, mul_one] at h
    refine (intervalIntegral.integral_congr fun α _ ↦ ?_).trans h
    congr 1; ring
  have hb : (∫ β in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (b : ℂ) * Real.cos β)) =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 b : ℂ) := by
    have h := Complex.integral_exp_angular_besselJ_zero_two_pi 0 ((-b : ℝ) : ℂ)
    rw [← Real.ofReal_besselJ_intCast 0 (-b)] at h
    simp only [Int.cast_zero, zero_mul, zero_sub, zpow_zero, mul_one] at h
    rw [Real.even_besselJ_zero b] at h
    refine (intervalIntegral.integral_congr fun β _ ↦ ?_).trans h
    congr 1; push_cast; ring
  have hprod :
      (2 * (Real.pi : ℂ) * (Real.besselJ 0 a : ℂ)) *
        (2 * (Real.pi : ℂ) * (Real.besselJ 0 b : ℂ)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((a * Real.cos α - b * Real.cos (α - θ) : ℝ) : ℂ)) := by
    rw [← ha, ← hb, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have hper : Function.Periodic
        (fun β : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * Real.cos β)) (2 * Real.pi) := fun β ↦ by
      dsimp only
      rw [Real.cos_add_two_pi]
    rw [intervalIntegral_zero_two_pi_sub_of_periodic hper α, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfub :
      (∫ α in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((a * Real.cos α - b * Real.cos (α - θ) : ℝ) : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((a * Real.cos α - b * Real.cos (α - θ) : ℝ) : ℂ)) := by
    refine intervalIntegral_intervalIntegral_swap ?_
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * ((a * Real.cos p.1 - b * Real.cos (p.1 - p.2) : ℝ) : ℂ))) := by
      fun_prop
    refine (hcont.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
        (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)))).mono_set ?_
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have hinner : ∀ θ : ℝ,
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((a * Real.cos α - b * Real.cos (α - θ) : ℝ) : ℂ))) =
      2 * (Real.pi : ℂ) *
        (Real.besselJ 0 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ)) : ℂ) := fun θ ↦ by
    have hrew :
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((a * Real.cos α - b * Real.cos (α - θ) : ℝ) : ℂ))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I *
            (((a - b * Real.cos θ) * Real.cos α + (-b * Real.sin θ) * Real.sin α : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      rw [Real.cos_sub]
      congr 2
      push_cast
      ring
    have hsq : (a - b * Real.cos θ) ^ 2 + (-b * Real.sin θ) ^ 2 =
        a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
      calc (a - b * Real.cos θ) ^ 2 + (-b * Real.sin θ) ^ 2
          = a ^ 2 - 2 * a * b * Real.cos θ + b ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by rw [Real.cos_sq_add_sin_sq]; ring
    rw [hrew, integral_zero_two_pi_exp_cos_sin, hsq]
  rw [hfub] at hprod
  simp_rw [hinner] at hprod
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hprod
  apply Complex.ofReal_injective
  push_cast
  field_simp [hpi] at hprod ⊢
  linear_combination hprod

/-- **`2π`-scaled Neumann addition formula** (``):
`J_0(2π R₁ r) J_0(2π R₂ r) = (2π)⁻¹ ∫ θ in 0..(2π), J_0(√(R₁² + R₂² - 2 R₁ R₂ cos θ) * (2π r))`. -/
theorem besselJ_zero_two_pi_mul_eq_integral (R₁ R₂ r : ℝ) :
    Real.besselJ 0 (2 * Real.pi * R₁ * r) * Real.besselJ 0 (2 * Real.pi * R₂ * r) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ 0
            (Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) * (2 * Real.pi * r)) := by
  rw [besselJ_zero_mul_besselJ_zero]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hnonneg : 0 ≤ R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ := by
    have hsq : R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
        (R₁ - R₂ * Real.cos θ) ^ 2 + (R₂ * Real.sin θ) ^ 2 := by
      calc R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ
          = R₁ ^ 2 - 2 * R₁ * R₂ * Real.cos θ +
              R₂ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
              rw [Real.cos_sq_add_sin_sq]; ring
        _ = (R₁ - R₂ * Real.cos θ) ^ 2 + (R₂ * Real.sin θ) ^ 2 := by ring
    rw [hsq]
    positivity
  have hrad :
      (2 * Real.pi * R₁ * r) ^ 2 + (2 * Real.pi * R₂ * r) ^ 2 -
        2 * (2 * Real.pi * R₁ * r) * (2 * Real.pi * R₂ * r) * Real.cos θ =
      (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) * (2 * Real.pi * r) ^ 2 := by ring
  rw [hrad, Real.sqrt_mul hnonneg, Real.sqrt_sq_eq_abs]
  rcases abs_cases (2 * Real.pi * r) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]
  · rw [habs, mul_neg, Real.even_besselJ_zero]

end

end Papers.arxiv_2105_02997
