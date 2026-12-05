module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08119.DetInvSqrt

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian Quadratic-Penalty Identity and Inhomogeneous Fourier Solvability Criterion

This module formalizes the shifted Gaussian characteristic-function identity, the Gaussian
quadratic-penalty Fourier representation, and the inhomogeneous Fourier-analytic solvability
criterion under standard Lean axioms from Alexander Barvinok and Mark Rudelson, *When a system of
real quadratic equations has a solution*, `arXiv:2106.08119v2`
(`main.tex`).

## Main declarations

1. **Shifted characteristic integral and Gaussian quadratic-penalty identity**:
   `Papers.arxiv_2106_08119.shifted_charIntegral_eq_detInvSqrt`,
   `Papers.arxiv_2106_08119.gaussian_quad_penalty_eq_fourier_integral`,
   `Papers.arxiv_2106_08119.gaussian_quad_penalty_eq_re_fourier_integral`,
   `Papers.arxiv_2106_08119.quadPenaltyIntegral`,
   `Papers.arxiv_2106_08119.not_tendsto_zero_scaled_penalty`.
2. **Inhomogeneous Fourier solvability criterion**:
   `Papers.arxiv_2106_08119.integrable_norm_detInvSqrt_matrixCombo_iff`,
   `Papers.arxiv_2106_08119.exists_half_quadEval_eq_of_fourier_integral_ne_zero`,
   `Papers.arxiv_2106_08119.hasQuadSolution_of_fourier_integral_ne_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` (``, ``, ``):
  `shifted_charIntegral_eq_detInvSqrt`, `gaussian_quad_penalty_eq_fourier_integral`,
  `gaussian_quad_penalty_eq_re_fourier_integral`.
- `` & `` (``, ``, ``):
  `integrable_norm_detInvSqrt_matrixCombo_iff`,
  `exists_half_quadEval_eq_of_fourier_integral_ne_zero`,
  `hasQuadSolution_of_fourier_integral_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory
open scoped InnerProductSpace Topology

/-! ### 1. Shifted characteristic integral and Gaussian quadratic-penalty identity -/

section GaussianPenalty


/-- For `c > 0`, `x ↦ exp (-c * ‖x‖ ^ 2)` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2)) volume := by
  have hb : 0 < (c : ℂ).re := by rw [Complex.ofReal_re]; exact hc
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin d) hb 0 0).norm.congr (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

private lemma norm_cexp_neg_I_sum {m : ℕ} (α : Fin m → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    ‖Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ))‖ = 1 := by
  rw [show -Complex.I * ∑ i : Fin m, (α i * t i : ℝ) =
    ((-(∑ i : Fin m, α i * t i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Shifted Gaussian characteristic-function identity for symmetric `n × n` real matrices `Q i`:
$$(2\pi)^{-n/2} \int_{\mathbb{R}^n}
  \exp\left(i \sum_{j=1}^m t_j \left(\frac{\langle Q_j x, x\rangle}{2} - \alpha_j\right)\right)
  e^{-\lVert x\rVert^2 / 2}\,dx
  = \det^{-1/2}\left(I - i \sum_{j=1}^m t_j Q_j\right)
    \exp\left(-i \sum_{j=1}^m \alpha_j t_j\right).$$ -/
theorem shifted_charIntegral_eq_detInvSqrt {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I *
          ∑ i : Fin m, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ)) *
          ((Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) =
      detInvSqrt (matrixCombo Q t) *
        Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) := by
  have hint (x : EuclideanSpace ℝ (Fin n)) :
      Complex.exp (Complex.I * ∑ i, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ)) *
        ((Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) =
      Complex.exp ((Complex.I / 2) * (quadEval (matrixCombo Q t) x : ℂ) - ((‖x‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ∑ i, (α i * t i : ℝ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, quadEval_matrixCombo]
    congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hs : ∑ i, Complex.I * ((t i : ℂ) * ((quadEval (Q i) x : ℂ) / 2 - (α i : ℂ))) =
        ∑ i, Complex.I / 2 * ((t i : ℂ) * (quadEval (Q i) x : ℂ)) +
          ∑ i, -Complex.I * ((α i : ℂ) * (t i : ℂ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  simp_rw [hint]
  rw [integral_mul_const, ← mul_assoc, ← detInvSqrt_eq_gaussian_integral (isSymm_matrixCombo hQ t)]

private lemma fourier_gaussian_euclidean {m : ℕ} (u : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * ∑ i : Fin m, (t i : ℂ) * (u i : ℂ)) *
        ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) =
      ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, u i ^ 2) : ℝ) : ℂ) := by
  let b : ℂ := ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by rw [Complex.ofReal_re]; positivity
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  have heq (t : EuclideanSpace ℝ (Fin m)) :
      Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (u i : ℂ)) *
        ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) =
      Complex.exp (-b * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪w, t⟫_ℝ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    simp only [b, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; push_cast; ring
  simp_rw [heq]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I w,
    Fintype.card_fin]
  congr 1
  · rw [show (Real.pi : ℂ) / b = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) by
        simp only [b]; push_cast; field_simp [hσ.ne'],
      show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi * σ ^ 2)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast σ 2,
      ← Real.rpow_mul hσ.le, show (2 : ℕ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]; ring
  · rw [Complex.ofReal_exp]; congr 1; rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp only [b, w, Complex.I_sq, Real.norm_eq_abs, sq_abs]; push_cast; field_simp [hσ.ne']; ring

/-- Gaussian quadratic-penalty Fourier representation: for symmetric `n × n` real matrices `Q i`,
shifts `α i`, and `σ > 0`,
$$(2\pi)^{-n/2} \int_{\mathbb{R}^n}
  \exp\left(-\frac{\sigma^2}{2} \sum_{i=1}^m \left(\frac{\langle Q_i x, x\rangle}{2} -
    \alpha_i\right)^2\right) e^{-\lVert x\rVert^2 / 2}\,dx$$
equals
$$\frac{1}{\sigma^m (2\pi)^{m/2}} \int_{\mathbb{R}^m}
  \det^{-1/2}\left(I - i \sum_{i=1}^m t_i Q_i\right)
  \exp\left(-i \sum_{i=1}^m \alpha_i t_i\right) e^{-\lVert t\rVert^2 / (2\sigma^2)}\,dt.$$ -/
theorem gaussian_quad_penalty_eq_fourier_integral {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) =
      ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ t : EuclideanSpace ℝ (Fin m),
          detInvSqrt (matrixCombo Q t) *
            Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) *
            ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
  let G (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin m)) : ℂ :=
    Complex.exp (Complex.I * ∑ i, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ)) *
      ((Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ G p.1 p.2
    dsimp only [G]; fun_prop
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_norm_sq (c := 1 / 2) (by positivity)).mul_prod
      (integrable_exp_neg_mul_norm_sq (c := 1 / (2 * σ ^ 2)) (by positivity))).mono'
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
    have hu : ‖Complex.exp (Complex.I *
        ∑ i, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ∑ i, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ) =
        ((∑ i, t i * (quadEval (Q i) x / 2 - α i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [Function.uncurry_apply_pair, G, norm_mul, hu, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_of_eq (congrArg₂ _ (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring)))
  have hLHS (x : EuclideanSpace ℝ (Fin n)) : ∫ t, G x t =
      ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        (((Real.exp (-(σ ^ 2 / 2) * ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [show (fun t ↦ G x t) = fun t ↦
      (Complex.exp (Complex.I * ∑ i, (t i : ℂ) * ((quadEval (Q i) x / 2 - α i : ℝ) : ℂ)) *
        ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) * ((Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ)
      from funext fun _ ↦ by dsimp [G]; ring,
      integral_mul_const, fourier_gaussian_euclidean _ hσ, mul_assoc, ← Complex.ofReal_mul]
  have hRHS (t : EuclideanSpace ℝ (Fin m)) :
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) * ∫ x, G x t =
        detInvSqrt (matrixCombo Q t) * Complex.exp (-Complex.I * ∑ i, (α i * t i : ℝ)) *
          ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    dsimp only [G]; rw [integral_mul_const, ← mul_assoc, shifted_charIntegral_eq_detInvSqrt hQ α t]
  have hc_ne : ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h2pi : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) := by
    rw [Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi)]; congr 1; push_cast; ring
  have hLHS_int : ∫ x, ∫ t, G x t = ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
      ((∫ x, Real.exp (-(σ ^ 2 / 2) * ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
    simp_rw [hLHS]; rw [integral_const_mul, integral_complex_ofReal]
  calc _ = ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) * ∫ x, ∫ t, G x t) := by
        rw [Complex.ofReal_mul, h2pi, hLHS_int]; field_simp [hc_ne]
    _ = _ := by rw [integral_integral_swap hG_int, ← integral_const_mul]; simp_rw [hRHS]

/-- Real-valued corollary of `gaussian_quad_penalty_eq_fourier_integral` expressing the Gaussian
quadratic-penalty integral as the real part of the damped `detInvSqrt` Fourier integral. -/
theorem gaussian_quad_penalty_eq_re_fourier_integral {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) =
      (σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2))⁻¹ *
        (∫ t : EuclideanSpace ℝ (Fin m),
          detInvSqrt (matrixCombo Q t) *
            Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) *
            ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)).re := by
  have h := congrArg Complex.re (gaussian_quad_penalty_eq_fourier_integral hQ α hσ)
  rwa [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h

/-- Unnormalized Gaussian quadratic-penalty integral at penalty scale `σ`. -/
noncomputable def quadPenaltyIntegral {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (σ : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n),
    Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
      Real.exp (-‖x‖ ^ 2 / 2)

/-- Definitional unfolding of `quadPenaltyIntegral`. -/
theorem quadPenaltyIntegral_def {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (σ : ℝ) :
    quadPenaltyIntegral Q α σ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) := by rfl

private lemma scaled_gaussian_quad_penalty_eq {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ m * quadPenaltyIntegral Q α σ : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) *
        ∫ t : EuclideanSpace ℝ (Fin m),
          detInvSqrt (matrixCombo Q t) *
            Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) *
            ((Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
  have hlem := congrArg (fun z : ℂ ↦ (((σ ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) * z)
    (gaussian_quad_penalty_eq_fourier_integral hQ α hσ)
  dsimp only at hlem; rw [← quadPenaltyIntegral_def, ← Complex.ofReal_mul] at hlem
  have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; ring_nf; exact Real.rpow_zero _
  have hL : (σ ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * quadPenaltyIntegral Q α σ) =
      σ ^ m * quadPenaltyIntegral Q α σ := by
    linear_combination σ ^ m * quadPenaltyIntegral Q α σ * hpi
  have hR : ((σ ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      ((σ ^ m * (2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ =
      (((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    have hm' : (σ ^ m * (2 * Real.pi) ^ ((n : ℝ) / 2)) *
        ((σ ^ m)⁻¹ * (2 * Real.pi) ^ (-((m : ℝ) / 2))) =
        (σ ^ m * (σ ^ m)⁻¹) *
          ((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-((m : ℝ) / 2))) := by ring
    rw [mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi), hm',
      mul_inv_cancel₀ (pow_ne_zero m hσ.ne'), one_mul,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; congr 1; ring
  rwa [hL, ← mul_assoc, hR] at hlem

/-- If `‖detInvSqrt (matrixCombo Q t)‖` is integrable and the undamped Fourier integral is nonzero,
then `(k + 1) ^ m * quadPenaltyIntegral Q α (k + 1)` does not tend to `0` as `k → ∞`. -/
theorem not_tendsto_zero_scaled_penalty {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    (hNe : ∫ t : EuclideanSpace ℝ (Fin m),
      detInvSqrt (matrixCombo Q t) *
        Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) ≠ 0) :
    ¬ Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * quadPenaltyIntegral Q α ((k : ℝ) + 1))
      atTop (𝓝 0) := by
  let F (k : ℕ) (t : EuclideanSpace ℝ (Fin m)) : ℂ :=
    detInvSqrt (matrixCombo Q t) * Complex.exp (-Complex.I * ∑ i, (α i * t i : ℝ)) *
      ((Real.exp (-‖t‖ ^ 2 / (2 * ((k : ℝ) + 1) ^ 2)) : ℝ) : ℂ)
  let f (t : EuclideanSpace ℝ (Fin m)) : ℂ :=
    detInvSqrt (matrixCombo Q t) * Complex.exp (-Complex.I * ∑ i, (α i * t i : ℝ))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume := by
    have hdet := continuous_detInvSqrt_matrixCombo hQ
    refine Continuous.aestronglyMeasurable ?_; dsimp only [F]; fun_prop
  have hF_bound (k : ℕ) : ∀ᵐ t ∂volume, ‖F k t‖ ≤ ‖detInvSqrt (matrixCombo Q t)‖ :=
    Eventually.of_forall fun t ↦ by
      simp only [F, norm_mul, norm_cexp_neg_I_sum α t, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖t‖)) (by positivity))
  have hσ : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun k : ℕ ↦ F k t) atTop (𝓝 (f t)) :=
    Eventually.of_forall fun t ↦ by
      have h1 : Tendsto (fun k : ℕ ↦ ((Real.exp (-‖t‖ ^ 2 / (2 * ((k : ℝ) + 1) ^ 2)) : ℝ) : ℂ))
          atTop (𝓝 ((Real.exp 0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop hσ)
      rw [Real.exp_zero, Complex.ofReal_one] at h1
      simpa only [F, f, mul_one] using tendsto_const_nhds.mul h1
  have hlim1 := ((tendsto_const_nhds
    (x := (((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ))).mul
      (tendsto_integral_of_dominated_convergence _ hF_meas hInt hF_bound hF_lim)).norm
  have heq : (fun k : ℕ ↦ ‖(((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) : ℝ) : ℂ) * ∫ t, F k t‖) =
      fun k : ℕ ↦ |((k : ℝ) + 1) ^ m * quadPenaltyIntegral Q α ((k : ℝ) + 1)| := funext fun k ↦ by
    rw [← scaled_gaussian_quad_penalty_eq hQ α (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      Complex.norm_real, Real.norm_eq_abs]
  rw [heq] at hlim1
  intro h0
  have hzero := tendsto_nhds_unique hlim1 (by simpa using h0.abs)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _).le] at hzero
  exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' (norm_ne_zero_iff.mpr hNe) hzero

end GaussianPenalty

/-! ### 2. Inhomogeneous Fourier solvability criterion -/

section Inhomogeneous

/-- Because `t ↦ detInvSqrt (matrixCombo Q t)` is continuous for symmetric matrices `Q i`, Bochner
integrability of `detInvSqrt (matrixCombo Q t)` is equivalent to integrability of its norm. -/
theorem integrable_norm_detInvSqrt_matrixCombo_iff {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) :
    Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume ↔
      Integrable (fun t : EuclideanSpace ℝ (Fin m) ↦ detInvSqrt (matrixCombo Q t)) volume :=
  integrable_norm_iff (continuous_detInvSqrt_matrixCombo hQ).aestronglyMeasurable

/-- Integrability of the Gaussian quadratic-penalty integrand against `exp (-‖x‖ ^ 2 / a)` for any
`a > 0`. -/
theorem gaussian_quad_penalty_integrable {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
        Real.exp (-‖x‖ ^ 2 / a)) volume := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
        Real.exp (-‖x‖ ^ 2 / a) := by fun_prop
  refine (integrable_exp_neg_mul_norm_sq (inv_pos.mpr ha)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), show -‖x‖ ^ 2 / a = -a⁻¹ * ‖x‖ ^ 2 by ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma tail_quad_penalty_le {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 < σ) :
    σ ^ m * ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)ᶜ,
      Real.exp (-(σ ^ 2 / 2) * ∑ i : Fin m, (quadEval (Q i) x / 2 - α i) ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2) ≤
      Real.exp (-ρ ^ 2 / 4) * (Real.sqrt 2 ^ n * (2 : ℝ)⁻¹ ^ m *
        ((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) *
          ∫ t : EuclideanSpace ℝ (Fin m), ‖detInvSqrt (matrixCombo Q t)‖)) := by
  let c_pi : ℝ := (2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2)
  have hc_nn : 0 ≤ c_pi := (Real.rpow_pos_of_pos (by positivity) _).le
  have h2σ : (2 * σ) ^ m * quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ) ≤
      c_pi * ∫ t, ‖detInvSqrt (matrixCombo Q t)‖ := by
    have hnn : 0 ≤ (2 * σ) ^ m * quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ) :=
      mul_nonneg (by positivity)
        (by rw [quadPenaltyIntegral_def]; exact integral_nonneg fun _ ↦ by positivity)
    have hnorm := congrArg Norm.norm
      (scaled_gaussian_quad_penalty_eq hQ (fun i ↦ α i / 2) (by positivity : 0 < 2 * σ))
    rw [Complex.norm_real, Real.norm_of_nonneg hnn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_nn] at hnorm
    rw [hnorm]; refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hInt
        (Eventually.of_forall fun t ↦ ?_)) hc_nn
    simp only [norm_mul, norm_cexp_neg_I_sum _ t, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖t‖)) (by positivity))
  let g (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    Real.exp (-(σ ^ 2 / 2) * ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2) * Real.exp (-‖x‖ ^ 2 / 4)
  have hg_int : Integrable g volume :=
    gaussian_quad_penalty_integrable Q α σ (by norm_num : (0 : ℝ) < 4)
  have hf_int := gaussian_quad_penalty_integrable Q α σ (by norm_num : (0 : ℝ) < 2)
  have hpt : ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)ᶜ,
      Real.exp (-(σ ^ 2 / 2) * ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-ρ ^ 2 / 4) * g x := fun x hx ↦ by
    have hgt : ρ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hsq : ρ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hρ, abs_norm]; exact hgt.le)
    have hexp : Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-ρ ^ 2 / 4) * Real.exp (-‖x‖ ^ 2 / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [g]; nlinarith [Real.exp_pos (-(σ ^ 2 / 2) * ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2)]
  have hset_le := (setIntegral_mono_on hf_int.integrableOn (hg_int.const_mul _).integrableOn
    measurableSet_closedBall.compl hpt).trans <|
    (setIntegral_le_integral (hg_int.const_mul _)
      (Eventually.of_forall fun x ↦ by dsimp [g]; positivity)).trans_eq (integral_const_mul _ _)
  have hsmul := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
    g (Real.sqrt 2) (hR := by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, show (fun y ↦ g (Real.sqrt 2 • y)) = fun y ↦
    Real.exp (-((2 * σ) ^ 2 / 2) * ∑ i, (quadEval (Q i) y / 2 - α i / 2) ^ 2) *
      Real.exp (-‖y‖ ^ 2 / 2) from funext fun y ↦ by
    dsimp only [g]; rw [show -‖Real.sqrt 2 • y‖ ^ 2 / 4 = -‖y‖ ^ 2 / 2 by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, hsq2]; ring]
    congr 2; rw [show ∑ i, (quadEval (Q i) (Real.sqrt 2 • y) / 2 - α i) ^ 2 =
      4 * ∑ i, (quadEval (Q i) y / 2 - α i / 2) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [quadEval_smul_right, hsq2]; ring]; ring, ← quadPenaltyIntegral_def] at hsmul
  have hg_eq : ∫ x, g x = Real.sqrt 2 ^ n * quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ) := by
    rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h2m : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  refine (mul_le_mul_of_nonneg_left hset_le (by positivity)).trans ?_
  rw [hg_eq, show σ ^ m * (Real.exp (-ρ ^ 2 / 4) *
      (Real.sqrt 2 ^ n * quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ))) =
      Real.exp (-ρ ^ 2 / 4) * (Real.sqrt 2 ^ n * (2 : ℝ)⁻¹ ^ m *
        ((2 * σ) ^ m * quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ))) by
    rw [mul_pow]; linear_combination -Real.exp (-ρ ^ 2 / 4) * Real.sqrt 2 ^ n * σ ^ m *
      quadPenaltyIntegral Q (fun i ↦ α i / 2) (2 * σ) * h2m]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2σ (by positivity)) (Real.exp_pos _).le

/-- Inhomogeneous Fourier solvability criterion (`1 / 2`-scaled form): if `Q` is an `m`-tuple of
symmetric `n × n` real matrices such that `t ↦ ‖detInvSqrt (matrixCombo Q t)‖` is integrable on
`EuclideanSpace ℝ (Fin m)` and the Fourier integral
$$\int_{\mathbb{R}^m} \det^{-1/2}\left(I - i \sum_{j=1}^m t_j Q_j\right)
  \exp\left(-i \sum_{j=1}^m \alpha_j t_j\right) dt$$
is nonzero, then there exists `x : EuclideanSpace ℝ (Fin n)` satisfying
`∀ i, quadEval (Q i) x / 2 = α i`. -/
theorem exists_half_quadEval_eq_of_fourier_integral_ne_zero {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (α : Fin m → ℝ)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    (hNe : ∫ t : EuclideanSpace ℝ (Fin m),
      detInvSqrt (matrixCombo Q t) *
        Complex.exp (-Complex.I * ∑ i : Fin m, (α i * t i : ℝ)) ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin n), ∀ i, quadEval (Q i) x / 2 = α i := by
  by_contra hNoSol
  refine not_tendsto_zero_scaled_penalty hQ α hInt hNe (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  let C_tail : ℝ := Real.sqrt 2 ^ n * (2 : ℝ)⁻¹ ^ m *
    ((2 * Real.pi) ^ (((n : ℝ) - (m : ℝ)) / 2) * ∫ t, ‖detInvSqrt (matrixCombo Q t)‖)
  have htail_lim : Tendsto (fun r : ℝ ↦ Real.exp (-r / 4) * C_tail) atTop (𝓝 0) := by
    have hneg : Tendsto (fun r : ℝ ↦ -r / 4) atTop atBot := by
      rw [show (fun r : ℝ ↦ -r / 4) = fun r ↦ -(r * (1 / 4)) from funext fun _ ↦ by ring]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const C_tail
  obtain ⟨r₀, hr₀_ge, hr₀_lt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htail_lim.eventually (gt_mem_nhds (half_pos hε)))).exists
  let ρ : ℝ := Real.sqrt r₀
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg r₀
  have hρ_tail : Real.exp (-ρ ^ 2 / 4) * C_tail < ε / 2 := by
    simpa [ρ, Real.sq_sqrt hr₀_ge] using hr₀_lt
  let Φ (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, (quadEval (Q i) x / 2 - α i) ^ 2
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hρ_nn) hΦ_cont.continuousOn
  let δ : ℝ := Φ x₀
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦
      hNoSol ⟨x₀, fun i ↦ ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i
      (Finset.mem_univ i)
    linarith only [sq_eq_zero_iff.mp hi]
  have hball_lim : Tendsto (fun k : ℕ ↦
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) * (δ / 2)⁻¹ ^ m *
        ((δ / 2 * ((k : ℝ) + 1)) ^ m * Real.exp (-(δ / 2 * ((k : ℝ) + 1))))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (Filter.Tendsto.const_mul_atTop (by positivity)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hball_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun k hk ↦ ?_⟩
  let σk : ℝ := (k : ℝ) + 1
  have hσk1 : 1 ≤ σk := by dsimp [σk]; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hσk_sq : σk ≤ σk ^ 2 := by nlinarith only [hσk1]
  have hf_int := gaussian_quad_penalty_integrable Q α σk (by norm_num : (0 : ℝ) < 2)
  have hpt : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      Real.exp (-(σk ^ 2 / 2) * Φ x) * Real.exp (-‖x‖ ^ 2 / 2) ≤
        Real.exp (-(δ / 2 * σk)) := fun x hx ↦ by
    have hδx : δ ≤ Φ x := hx₀_min hx
    have h1 : Real.exp (-(σk ^ 2 / 2) * Φ x) ≤ Real.exp (-(δ / 2 * σk)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hδx, hσk_sq, hδ_pos, hσk1])
    have h2 : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) zero_le_two)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h2).trans h1
  have hint_le := setIntegral_mono_on hf_int.integrableOn
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hpt
  rw [setIntegral_const, smul_eq_mul] at hint_le
  have hδ_pow : (δ / 2)⁻¹ ^ m * (δ / 2) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hball_k : σk ^ m * ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      Real.exp (-(σk ^ 2 / 2) * Φ x) * Real.exp (-‖x‖ ^ 2 / 2) < ε / 2 := by
    refine ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_).trans_lt (hN k hk)
    rw [mul_pow]; linear_combination
      -volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) * σk ^ m *
        Real.exp (-(δ / 2 * σk)) * hδ_pow
  have hnn : 0 ≤ σk ^ m * quadPenaltyIntegral Q α σk :=
    mul_nonneg (by positivity)
      (by rw [quadPenaltyIntegral_def]; exact integral_nonneg fun _ ↦ by positivity)
  have hsplit := (integral_add_compl (μ := volume)
    (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
    measurableSet_closedBall hf_int).symm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, quadPenaltyIntegral_def, hsplit, mul_add]
  have htail_k :=
    (tail_quad_penalty_le hQ α hInt hρ_nn (by positivity : 0 < σk)).trans_lt hρ_tail
  linarith only [hball_k, htail_k]

/-- Inhomogeneous Fourier solvability criterion in unscaled `HasQuadSolution` form: if `Q` is an
`m`-tuple of symmetric `n × n` real matrices such that `t ↦ ‖detInvSqrt (matrixCombo Q t)‖` is
integrable on `EuclideanSpace ℝ (Fin m)` and
$$\int_{\mathbb{R}^m} \det^{-1/2}\left(I - i \sum_{j=1}^m t_j Q_j\right)
  \exp\left(-\frac{i}{2} \sum_{j=1}^m \beta_j t_j\right) dt \ne 0,$$
then `HasQuadSolution Q β` holds (`∃ x, ∀ i, quadEval (Q i) x = β i`). -/
theorem hasQuadSolution_of_fourier_integral_ne_zero {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (β : Fin m → ℝ)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    (hNe : ∫ t : EuclideanSpace ℝ (Fin m),
      detInvSqrt (matrixCombo Q t) *
        Complex.exp (-Complex.I * ∑ i : Fin m, (β i / 2 * t i : ℝ)) ≠ 0) :
    HasQuadSolution Q β := by
  obtain ⟨x, hx⟩ :=
    exists_half_quadEval_eq_of_fourier_integral_ne_zero hQ (fun i ↦ β i / 2) hInt hNe
  exact hasQuadSolution_iff.mpr ⟨x, fun i ↦ by linarith [hx i]⟩

end Inhomogeneous

end Papers.arxiv_2106_08119
