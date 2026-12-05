module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Effect of nonlocal
   transformations on the linearizability and exact solvability of the nonlinear generalized
   modified Emden type equations", arXiv:2109.12059 (v1), https://arxiv.org/abs/2109.12059, DOI:
   https://doi.org/10.1142/S0219887822501584. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12059.Defs
public import Papers.arxiv_2109_12059.GMEESolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Closed-Form Solutions for MEE1 and DHO (Section 3)

Proves under standard Lean axioms that the closed-form functions in Section 3 of Mustafa
(`arXiv:2109.12059v1`) satisfy the modified Emden equation (`MEE1`) and damped harmonic
oscillator equation (`DHO-eq`), verifies trigonometric-to-hyperbolic parameter reparameterizations,
proves global real-valuedness across under-damped (`η < 1`), critical (`η = 1`), and over-damped
(`η > 1`) regimes, establishes the nonlocal exponential-integral transformation (`U-MEE`) mapping
`meeHypSol` to `dhoMinusSol`, and derives the Chandrasekar et al. (2012) special case.

## Main declarations

- `meeSolComplex_solves_meeComplex`: complex two-parameter general solution of `MEE1` (eq. 28).
- `meeSolComplex_spec_eq_meeTrigSolComplex`, `meeTrigSolComplex_eq_meeHypSolComplex`:
  reparameterization (`B = 1 / C₁`, `A = βtilde C₂ / C₁`) and trigonometric-to-hyperbolic
  equivalence (eq. 29).
- `meeHypSolComplex_im_eq_zero`, `dhoMinusSolComplex_im_eq_zero`:
  global real-valuedness across all damping regimes.
- `meeHypSol_solves_mee`: real exact general solution of `MEE1` across damping regimes (eq. 29).
- `hasDerivAt_meeAntideriv`, `nonlocalTransform_meeHypSol_eq_dhoMinusSol`,
  `dhoMinusSol_solves_dhoPlus`: nonlocal transformation `U-MEE` and induced DHO solution (eq. 30).
- `meeTrigSol_chandrasekar2012_special_case`: recovery of the Chandrasekar et al. (2012) MEE
  solution at `A = 0`.

## Source correspondence

- `MEE-sol`, `MEE-Gsol`, `DHO-Gsol`, Chandrasekar et al. specialization (`GMEE-PDM.tex:335-365`)
-/

public section

namespace Papers.arxiv_2109_12059

open scoped ComplexOrder

/-! ### Private Calculus and Complex-Symmetry Helpers -/

private lemma hasDerivAt_ofReal_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c

private lemma hasDerivAt_cexp_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm] using (hasDerivAt_ofReal_mul c t).cexp

private lemma hasDerivAt_ccosh_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.cosh (c * (τ : ℂ)))
      (c * Complex.sinh (c * (t : ℂ))) t := by
  have h1 : (fun τ : ℝ ↦ Complex.cosh (c * (τ : ℂ))) =
      fun τ : ℝ ↦ (Complex.exp (c * (τ : ℂ)) + Complex.exp (-c * (τ : ℂ))) / 2 := by
    funext τ; simp only [Complex.cosh, neg_mul]
  rw [h1]
  refine (((hasDerivAt_cexp_linear c t).add
    (hasDerivAt_cexp_linear (-c) t)).div_const 2).congr_deriv ?_
  simp only [Complex.sinh, neg_mul]; ring

private lemma hasDerivAt_csinh_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.sinh (c * (τ : ℂ)))
      (c * Complex.cosh (c * (t : ℂ))) t := by
  have h1 : (fun τ : ℝ ↦ Complex.sinh (c * (τ : ℂ))) =
      fun τ : ℝ ↦ (Complex.exp (c * (τ : ℂ)) - Complex.exp (-c * (τ : ℂ))) / 2 := by
    funext τ; simp only [Complex.sinh, neg_mul]
  rw [h1]
  refine (((hasDerivAt_cexp_linear c t).sub
    (hasDerivAt_cexp_linear (-c) t)).div_const 2).congr_deriv ?_
  simp only [Complex.cosh, neg_mul]; ring

private lemma hasDerivAt_ccos_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.cos (c * (τ : ℂ)))
      (-c * Complex.sin (c * (t : ℂ))) t := by
  refine ((Complex.hasDerivAt_cos (c * (t : ℂ))).comp t (hasDerivAt_ofReal_mul c t)).congr_deriv ?_
  ring

private lemma hasDerivAt_csin_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.sin (c * (τ : ℂ)))
      (c * Complex.cos (c * (t : ℂ))) t := by
  refine ((Complex.hasDerivAt_sin (c * (t : ℂ))).comp t (hasDerivAt_ofReal_mul c t)).congr_deriv ?_
  ring

private lemma hasDerivAt_real_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma hasDerivAt_reCLM_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ : ℝ ↦ (f τ).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ : ℝ ↦ f τ ^ 2) (2 * f t * f') t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ f τ * f τ) (f' * f t + f t * f') t := hf.mul hf
  have hfun : (fun τ : ℝ ↦ f τ * f τ) = fun τ : ℝ ↦ f τ ^ 2 := by funext τ; ring
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

/-- Cole–Hopf logarithmic-derivative bridge: if `u : ℝ → ℂ` is three times differentiable
with `u'''(t) + a₁ u''(t) + a₂ u'(t) = 0`, `α ≠ 0`, and `u(t) ≠ 0`, then
`q(t) = (1 / α) * (u'(t) / u(t))` satisfies `gmeeComplexResidual α a₁ a₂ q t = 0`. -/
private theorem logDeriv_solves_gmeeComplex {α a₁ a₂ : ℂ} {u u₁ u₂ u₃ : ℝ → ℂ} {t : ℝ}
    (hα : α ≠ 0) (hu0 : u t ≠ 0)
    (hu : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ)
    (hu₁ : ∀ τ : ℝ, HasDerivAt u₁ (u₂ τ) τ)
    (hu₂ : ∀ τ : ℝ, HasDerivAt u₂ (u₃ τ) τ)
    (hode : u₃ t + a₁ * u₂ t + a₂ * u₁ t = 0) :
    gmeeComplexResidual α a₁ a₂ (fun τ : ℝ ↦ (1 / α) * (u₁ τ / u τ)) t = 0 := by
  let q : ℝ → ℂ := fun τ ↦ (1 / α) * (u₁ τ / u τ)
  let q₁ : ℝ → ℂ := fun τ ↦ (1 / α) * ((u₂ τ * u τ - u₁ τ ^ 2) / u τ ^ 2)
  have hq_deriv : ∀ {τ : ℝ}, u τ ≠ 0 → HasDerivAt q (q₁ τ) τ := fun {τ} hτ ↦ by
    refine (((hu₁ τ).div (hu τ) hτ).const_mul (1 / α)).congr_deriv ?_
    simp only [q₁, sq]
  have hq_t : deriv q t = q₁ t := (hq_deriv hu0).deriv
  have hev : ∀ᶠ τ in nhds t, deriv q τ = q₁ τ :=
    ((hu t).continuousAt.eventually_ne hu0).mono fun τ hτ ↦ (hq_deriv hτ).deriv
  have hnum_deriv : HasDerivAt (fun τ : ℝ ↦ u₂ τ * u τ - u₁ τ ^ 2)
      (u₃ t * u t + u₂ t * u₁ t - 2 * u₁ t * u₂ t) t :=
    ((hu₂ t).mul (hu t)).sub (hasDerivAt_sq (hu₁ t))
  have hden_deriv : HasDerivAt (fun τ : ℝ ↦ u τ ^ 2) (2 * u t * u₁ t) t := hasDerivAt_sq (hu t)
  have hq₁_deriv : HasDerivAt q₁
      ((1 / α) * (((u₃ t * u t + u₂ t * u₁ t - 2 * u₁ t * u₂ t) * u t ^ 2 -
        (u₂ t * u t - u₁ t ^ 2) * (2 * u t * u₁ t)) / (u t ^ 2) ^ 2)) t :=
    (hnum_deriv.div hden_deriv (pow_ne_zero 2 hu0)).const_mul (1 / α)
  have hq₂_t : deriv (deriv q) t =
      (1 / α) * (((u₃ t * u t + u₂ t * u₁ t - 2 * u₁ t * u₂ t) * u t ^ 2 -
        (u₂ t * u t - u₁ t ^ 2) * (2 * u t * u₁ t)) / (u t ^ 2) ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact hq₁_deriv.deriv
  simp only [gmeeComplexResidual_apply]
  rw [hq_t, hq₂_t]
  simp only [q₁]
  have hcalc : (1 / α) * (((u₃ t * u t + u₂ t * u₁ t - 2 * u₁ t * u₂ t) * u t ^ 2 -
      (u₂ t * u t - u₁ t ^ 2) * (2 * u t * u₁ t)) / (u t ^ 2) ^ 2) +
      (3 * α * ((1 / α) * (u₁ t / u t)) + a₁) *
        ((1 / α) * ((u₂ t * u t - u₁ t ^ 2) / u t ^ 2)) +
      a₂ * ((1 / α) * (u₁ t / u t)) +
      a₁ * α * ((1 / α) * (u₁ t / u t)) ^ 2 +
      α ^ 2 * ((1 / α) * (u₁ t / u t)) ^ 3 =
      (u₃ t + a₁ * u₂ t + a₂ * u₁ t) / (α * u t) := by
    field_simp [hα, hu0]; ring
  rw [hcalc, hode, zero_div]

/-- Extracting the real part of a complex rational solution `num / den` yields a real GMEE
solution whenever `den t ≠ 0` and `(q τ : ℂ) = num τ / den τ`. -/
private theorem real_quotient_solves_gmeeComplex {α a₁ a₂ : ℝ} {q : ℝ → ℝ}
    {num num₁ num₂ den den₁ den₂ : ℝ → ℂ} {t : ℝ}
    (hq_eq : ∀ τ : ℝ, (q τ : ℂ) = num τ / den τ)
    (hden0 : den t ≠ 0)
    (hnum : ∀ τ : ℝ, HasDerivAt num (num₁ τ) τ)
    (hnum₁ : ∀ τ : ℝ, HasDerivAt num₁ (num₂ τ) τ)
    (hden : ∀ τ : ℝ, HasDerivAt den (den₁ τ) τ)
    (hden₁ : ∀ τ : ℝ, HasDerivAt den₁ (den₂ τ) τ)
    (hres : gmeeComplexResidual (α : ℂ) (a₁ : ℂ) (a₂ : ℂ)
      (fun τ : ℝ ↦ num τ / den τ) t = 0) :
    gmeeResidual α a₁ a₂ q t = 0 := by
  let qC : ℝ → ℂ := fun τ ↦ num τ / den τ
  let qC₁ : ℝ → ℂ := fun τ ↦ (num₁ τ * den τ - num τ * den₁ τ) / den τ ^ 2
  have hq_re : q = fun τ : ℝ ↦ (qC τ).re := by
    funext τ; change q τ = (num τ / den τ).re; rw [← hq_eq τ, Complex.ofReal_re]
  have hqC_deriv : ∀ {τ : ℝ}, den τ ≠ 0 → HasDerivAt qC (qC₁ τ) τ := fun {τ} hτ ↦
    (hnum τ).div (hden τ) hτ
  have hq_deriv_ev : ∀ᶠ τ in nhds t, deriv q τ = (qC₁ τ).re := by
    refine ((hden t).continuousAt.eventually_ne hden0).mono fun τ hτ ↦ ?_
    rw [hq_re]; exact (hasDerivAt_reCLM_comp (hqC_deriv hτ)).deriv
  have hq_deriv_t : deriv q t = (qC₁ t).re := hq_deriv_ev.self_of_nhds
  have hnum'_d : HasDerivAt (fun τ : ℝ ↦ num₁ τ * den τ - num τ * den₁ τ)
      (num₂ t * den t + num₁ t * den₁ t - (num₁ t * den₁ t + num t * den₂ t)) t :=
    ((hnum₁ t).mul (hden t)).sub ((hnum t).mul (hden₁ t))
  have hden'_d : HasDerivAt (fun τ : ℝ ↦ den τ ^ 2) (2 * den t * den₁ t) t :=
    hasDerivAt_sq (hden t)
  have hqC₁_d : HasDerivAt qC₁
      (((num₂ t * den t + num₁ t * den₁ t - (num₁ t * den₁ t + num t * den₂ t)) * den t ^ 2 -
        (num₁ t * den t - num t * den₁ t) * (2 * den t * den₁ t)) / (den t ^ 2) ^ 2) t :=
    hnum'_d.div hden'_d (pow_ne_zero 2 hden0)
  have hqC_deriv_ev : ∀ᶠ τ in nhds t, deriv qC τ = qC₁ τ :=
    ((hden t).continuousAt.eventually_ne hden0).mono fun τ hτ ↦ (hqC_deriv hτ).deriv
  have hqC2_t : deriv (deriv qC) t =
      (((num₂ t * den t + num₁ t * den₁ t - (num₁ t * den₁ t + num t * den₂ t)) * den t ^ 2 -
        (num₁ t * den t - num t * den₁ t) * (2 * den t * den₁ t)) / (den t ^ 2) ^ 2) := by
    rw [Filter.EventuallyEq.deriv_eq hqC_deriv_ev]
    exact hqC₁_d.deriv
  have hq2_t : deriv (deriv q) t = (deriv (deriv qC) t).re := by
    rw [Filter.EventuallyEq.deriv_eq hq_deriv_ev, hqC2_t]
    exact (hasDerivAt_reCLM_comp hqC₁_d).deriv
  have hre : (gmeeComplexResidual (α : ℂ) (a₁ : ℂ) (a₂ : ℂ) qC t).re = 0 := by
    rw [hres, Complex.zero_re]
  have hqC_t : qC t = (q t : ℂ) := (hq_eq t).symm
  have hqC1_t : deriv qC t = qC₁ t := (hqC_deriv hden0).deriv
  simp only [gmeeComplexResidual_apply, hqC_t, hqC1_t] at hre
  have hcast_re : (deriv (deriv qC) t + (3 * (α : ℂ) * (q t : ℂ) + (a₁ : ℂ)) * qC₁ t +
      (a₂ : ℂ) * (q t : ℂ) + (a₁ : ℂ) * (α : ℂ) * (q t : ℂ) ^ 2 +
      (α : ℂ) ^ 2 * (q t : ℂ) ^ 3) =
      deriv (deriv qC) t + ((3 * α * q t + a₁ : ℝ) : ℂ) * qC₁ t +
      ((a₂ * q t + a₁ * α * q t ^ 2 + α ^ 2 * q t ^ 3 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast_re] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  simp only [gmeeResidual_apply, hq_deriv_t, hq2_t]
  linarith

/-- Cole–Hopf real-part specialization of `real_quotient_solves_gmeeComplex` for
`(q τ : ℂ) = (1 / (α : ℂ)) * (u₁ τ / u τ)`. -/
private theorem real_logDeriv_solves_gmeeComplex {α a₁ a₂ : ℝ} {q : ℝ → ℝ}
    {u u₁ u₂ u₃ : ℝ → ℂ} {t : ℝ}
    (hq_eq : ∀ τ : ℝ, (q τ : ℂ) = (1 / (α : ℂ)) * (u₁ τ / u τ))
    (hu0 : u t ≠ 0)
    (hu : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ)
    (hu₁ : ∀ τ : ℝ, HasDerivAt u₁ (u₂ τ) τ)
    (hu₂ : ∀ τ : ℝ, HasDerivAt u₂ (u₃ τ) τ)
    (hres : gmeeComplexResidual (α : ℂ) (a₁ : ℂ) (a₂ : ℂ)
      (fun τ : ℝ ↦ (1 / (α : ℂ)) * (u₁ τ / u τ)) t = 0) :
    gmeeResidual α a₁ a₂ q t = 0 := by
  have hq_quot : ∀ τ : ℝ, (q τ : ℂ) = ((1 / (α : ℂ)) * u₁ τ) / u τ := fun τ ↦ by
    rw [hq_eq τ]; ring
  have hres_quot : gmeeComplexResidual (α : ℂ) (a₁ : ℂ) (a₂ : ℂ)
      (fun τ : ℝ ↦ ((1 / (α : ℂ)) * u₁ τ) / u τ) t = 0 := by
    have hfun : (fun τ : ℝ ↦ ((1 / (α : ℂ)) * u₁ τ) / u τ) =
        fun τ : ℝ ↦ (1 / (α : ℂ)) * (u₁ τ / u τ) := by funext τ; ring
    rw [hfun]; exact hres
  exact real_quotient_solves_gmeeComplex hq_quot hu0
    (fun τ ↦ (hu₁ τ).const_mul (1 / (α : ℂ)))
    (fun τ ↦ (hu₂ τ).const_mul (1 / (α : ℂ)))
    hu hu₁ hres_quot

private lemma star_cexp (z : ℂ) : starRingEnd ℂ (Complex.exp z) = Complex.exp (starRingEnd ℂ z) :=
  (Complex.exp_conj z).symm

private lemma star_ccosh (z : ℂ) :
    starRingEnd ℂ (Complex.cosh z) = Complex.cosh (starRingEnd ℂ z) := by
  simp only [Complex.cosh, map_div₀, map_add, map_neg, map_ofNat, star_cexp]

private lemma star_csinh (z : ℂ) :
    starRingEnd ℂ (Complex.sinh z) = Complex.sinh (starRingEnd ℂ z) := by
  simp only [Complex.sinh, map_div₀, map_sub, map_neg, map_ofNat, star_cexp]

private lemma dhoCharRoot_conj_cases (ω η : ℝ) :
    starRingEnd ℂ (dhoCharRoot ω η) = dhoCharRoot ω η ∨
      starRingEnd ℂ (dhoCharRoot ω η) = -dhoCharRoot ω η := by
  simp only [dhoCharRoot_apply, map_mul, Complex.conj_ofReal]
  by_cases h : 1 ≤ η ^ 2
  · left
    have h0 : 0 ≤ (η : ℂ) ^ 2 - 1 := by
      have : (0 : ℝ) ≤ η ^ 2 - 1 := sub_nonneg.mpr h
      exact_mod_cast this
    rw [Complex.sqrt_of_nonneg h0, Complex.conj_ofReal]
  · right
    push Not at h
    have h1 : (0 : ℂ) ≤ ((1 - η ^ 2 : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr h.le
    have heq : (η : ℂ) ^ 2 - 1 = -((1 - η ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.sqrt_neg_of_nonneg h1, Complex.sqrt_of_nonneg h1]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_re]
    ring

private lemma star_ccosh_dhoCharRoot (ω η t : ℝ) :
    starRingEnd ℂ (Complex.cosh (dhoCharRoot ω η * (t : ℂ))) =
      Complex.cosh (dhoCharRoot ω η * (t : ℂ)) := by
  rw [star_ccosh, map_mul, Complex.conj_ofReal]
  rcases dhoCharRoot_conj_cases ω η with h | h
  · rw [h]
  · rw [h, neg_mul, Complex.cosh_neg]

private lemma star_mul_csinh_dhoCharRoot (ω η t : ℝ) :
    starRingEnd ℂ (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) := by
  rw [map_mul, star_csinh, map_mul, Complex.conj_ofReal]
  rcases dhoCharRoot_conj_cases ω η with h | h
  · rw [h]
  · have hneg : -dhoCharRoot ω η * (t : ℂ) = -(dhoCharRoot ω η * (t : ℂ)) := by ring
    rw [h, hneg, Complex.sinh_neg, neg_mul_neg]

private lemma star_div_csinh_dhoCharRoot (A ω η t : ℝ) :
    starRingEnd ℂ (((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) := by
  rw [map_mul, map_div₀, Complex.conj_ofReal, star_csinh, map_mul, Complex.conj_ofReal]
  rcases dhoCharRoot_conj_cases ω η with h | h
  · rw [h]
  · have hneg : -dhoCharRoot ω η * (t : ℂ) = -(dhoCharRoot ω η * (t : ℂ)) := by ring
    rw [h, hneg, Complex.sinh_neg, div_neg, neg_mul_neg]

private lemma star_real_mul_csinh_dhoCharRoot (B ω η t : ℝ) :
    starRingEnd ℂ ((B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) := by
  have heq : (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) =
      (B : ℂ) * (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by ring
  rw [heq, map_mul, Complex.conj_ofReal, star_mul_csinh_dhoCharRoot]

private lemma complex_eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

private lemma dhoCharRoot_ne_zero {ω η : ℝ} (hω : ω ≠ 0) (hη : η ^ 2 ≠ 1) :
    dhoCharRoot ω η ≠ 0 := by
  intro h0
  have hsq : (dhoCharRoot ω η) ^ 2 = 0 := sq_eq_zero_iff.mpr h0
  rw [dhoCharRoot_sq] at hsq
  rcases mul_eq_zero.mp hsq with hω0 | hη0
  · exact hω (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hω0))
  · have : ((η ^ 2 - 1 : ℝ) : ℂ) = 0 := by push_cast; exact hη0
    exact hη (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp this))

/-! ### Exact Solutions of `MEE1` and `DHO-eq` (`GMEE-PDM.tex:335-365`) -/

/-- Complex two-parameter function `meeSolComplex` solves `MEE1` whenever
`βtilde^2 = ω^2 - ζ^2`, `α ≠ 0`, and its denominator is nonzero at `t`. -/
theorem meeSolComplex_solves_meeComplex {α ω ζ βtilde C₁ C₂ : ℂ} {t : ℝ}
    (hβ : βtilde ^ 2 = ω ^ 2 - ζ ^ 2) (hα : α ≠ 0)
    (hden : C₁ + C₂ * Complex.sin (βtilde * (t : ℂ)) + Complex.cos (βtilde * (t : ℂ)) ≠ 0) :
    meeComplexResidual α ω ζ (meeSolComplex α βtilde C₁ C₂) t = 0 := by
  let u : ℝ → ℂ := fun τ ↦
    C₁ + C₂ * Complex.sin (βtilde * (τ : ℂ)) + Complex.cos (βtilde * (τ : ℂ))
  let u₁ : ℝ → ℂ := fun τ ↦
    βtilde * (C₂ * Complex.cos (βtilde * (τ : ℂ)) - Complex.sin (βtilde * (τ : ℂ)))
  let u₂ : ℝ → ℂ := fun τ ↦
    -(βtilde ^ 2) * (C₂ * Complex.sin (βtilde * (τ : ℂ)) + Complex.cos (βtilde * (τ : ℂ)))
  let u₃ : ℝ → ℂ := fun τ ↦
    -(βtilde ^ 3) * (C₂ * Complex.cos (βtilde * (τ : ℂ)) - Complex.sin (βtilde * (τ : ℂ)))
  have hu : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ := fun τ ↦
    ((((hasDerivAt_csin_linear βtilde τ).const_mul C₂).const_add C₁).add
      (hasDerivAt_ccos_linear βtilde τ)).congr_deriv (by dsimp [u₁]; ring)
  have hu₁ : ∀ τ : ℝ, HasDerivAt u₁ (u₂ τ) τ := fun τ ↦
    ((((hasDerivAt_ccos_linear βtilde τ).const_mul C₂).sub
      (hasDerivAt_csin_linear βtilde τ)).const_mul βtilde).congr_deriv (by dsimp [u₂]; ring)
  have hu₂ : ∀ τ : ℝ, HasDerivAt u₂ (u₃ τ) τ := fun τ ↦
    ((((hasDerivAt_csin_linear βtilde τ).const_mul C₂).add
      (hasDerivAt_ccos_linear βtilde τ)).const_mul (-(βtilde ^ 2))).congr_deriv
      (by dsimp [u₃]; ring)
  have hode : u₃ t + 0 * u₂ t + (ω ^ 2 - ζ ^ 2) * u₁ t = 0 := by
    dsimp [u₁, u₂, u₃]
    calc -(βtilde ^ 3) * (C₂ * Complex.cos (βtilde * (t : ℂ)) - Complex.sin (βtilde * (t : ℂ))) +
          0 * (-(βtilde ^ 2) * (C₂ * Complex.sin (βtilde * (t : ℂ)) +
            Complex.cos (βtilde * (t : ℂ)))) +
          (ω ^ 2 - ζ ^ 2) * (βtilde * (C₂ * Complex.cos (βtilde * (t : ℂ)) -
            Complex.sin (βtilde * (t : ℂ))))
        = -(βtilde ^ 2 - (ω ^ 2 - ζ ^ 2)) * βtilde *
            (C₂ * Complex.cos (βtilde * (t : ℂ)) - Complex.sin (βtilde * (t : ℂ))) := by ring
      _ = 0 := by rw [hβ]; ring
  have hq_eq : meeSolComplex α βtilde C₁ C₂ = fun τ : ℝ ↦ (1 / α) * (u₁ τ / u τ) := by
    funext τ; simp only [meeSolComplex_apply, u, u₁]; ring
  have hres := logDeriv_solves_gmeeComplex (u := u) hα hden hu hu₁ hu₂ hode
  rw [hq_eq]; convert hres using 1
  simp only [meeComplexResidual_apply, gmeeComplexResidual_apply]; ring

/-- Reparameterization `B = 1 / C₁`, `A = βtilde C₂ / C₁` (`GMEE-PDM.tex:342-348`) identifying
`meeSolComplex` with the trigonometric form `meeTrigSolComplex`. -/
theorem meeSolComplex_spec_eq_meeTrigSolComplex {α βtilde C₁ C₂ : ℂ}
    (hC₁ : C₁ ≠ 0) (hβ : βtilde ≠ 0) (t : ℝ) :
    meeSolComplex α βtilde C₁ C₂ t =
      meeTrigSolComplex α (βtilde * C₂ / C₁) (1 / C₁) βtilde t := by
  simp only [meeSolComplex_apply, meeTrigSolComplex_apply]
  field_simp [hC₁, hβ]

/-- Trigonometric-to-hyperbolic identity relating `meeTrigSolComplex` at
`βtilde = i dhoCharRoot ω η` to `meeHypSolComplex` across all damping regimes. -/
theorem meeTrigSolComplex_eq_meeHypSolComplex (α A B ω η t : ℝ) :
    meeTrigSolComplex (α : ℂ) (A : ℂ) (B : ℂ) (Complex.I * dhoCharRoot ω η) t =
      meeHypSolComplex α A B ω η t := by
  set β : ℂ := dhoCharRoot ω η
  have harg : Complex.I * β * (t : ℂ) = (β * (t : ℂ)) * Complex.I := by ring
  simp only [meeTrigSolComplex_apply, meeHypSolComplex_apply]
  rw [harg, Complex.cos_mul_I, Complex.sin_mul_I]
  have hnum : (A : ℂ) * Complex.cosh (β * (t : ℂ)) -
      (B : ℂ) * (Complex.I * β) * (Complex.sinh (β * (t : ℂ)) * Complex.I) =
      (A : ℂ) * Complex.cosh (β * (t : ℂ)) + (B : ℂ) * β * Complex.sinh (β * (t : ℂ)) := by
    calc (A : ℂ) * Complex.cosh (β * (t : ℂ)) -
          (B : ℂ) * (Complex.I * β) * (Complex.sinh (β * (t : ℂ)) * Complex.I)
        = (A : ℂ) * Complex.cosh (β * (t : ℂ)) -
            Complex.I ^ 2 * (B : ℂ) * β * Complex.sinh (β * (t : ℂ)) := by ring
      _ = (A : ℂ) * Complex.cosh (β * (t : ℂ)) +
            (B : ℂ) * β * Complex.sinh (β * (t : ℂ)) := by rw [Complex.I_sq]; ring
  have hdiv : ((A : ℂ) / (Complex.I * β)) * (Complex.sinh (β * (t : ℂ)) * Complex.I) =
      ((A : ℂ) / β) * Complex.sinh (β * (t : ℂ)) := by
    calc ((A : ℂ) / (Complex.I * β)) * (Complex.sinh (β * (t : ℂ)) * Complex.I)
        = ((Complex.I * ((A : ℂ) * Complex.sinh (β * (t : ℂ)))) / (Complex.I * β)) := by ring
      _ = ((A : ℂ) * Complex.sinh (β * (t : ℂ))) / β := mul_div_mul_left _ _ Complex.I_ne_zero
      _ = ((A : ℂ) / β) * Complex.sinh (β * (t : ℂ)) := by ring
  rw [hnum, hdiv]

/-- `meeHypSolComplex` is purely real (`im = 0`) for all real `α, A, B, ω, η, t`, uniformly
covering under-damped (`η < 1`), critical (`η = 1`), and over-damped (`η > 1`) regimes. -/
theorem meeHypSolComplex_im_eq_zero (α A B ω η t : ℝ) :
    (meeHypSolComplex α A B ω η t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [meeHypSolComplex_apply, map_mul, map_div₀, map_add, map_one,
    Complex.conj_ofReal, star_ccosh_dhoCharRoot]
  have h1 : (B : ℂ) * starRingEnd ℂ (dhoCharRoot ω η) *
      starRingEnd ℂ (Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      starRingEnd ℂ ((B : ℂ) * dhoCharRoot ω η *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by simp only [map_mul, Complex.conj_ofReal]
  have h2 : ((A : ℂ) / starRingEnd ℂ (dhoCharRoot ω η)) *
      starRingEnd ℂ (Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      starRingEnd ℂ (((A : ℂ) / dhoCharRoot ω η) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
  rw [h1, h2, star_real_mul_csinh_dhoCharRoot, star_div_csinh_dhoCharRoot]

/-- `dhoMinusSolComplex` is purely real (`im = 0`) for all real `α, A, B, ω, η, t`, uniformly
covering under-damped (`η < 1`), critical (`η = 1`), and over-damped (`η > 1`) regimes. -/
theorem dhoMinusSolComplex_im_eq_zero (α A B ω η t : ℝ) :
    (dhoMinusSolComplex α A B ω η t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [dhoMinusSolComplex_apply, map_mul, map_div₀, map_add, map_one, map_neg,
    Complex.conj_ofReal, star_cexp, star_ccosh_dhoCharRoot]
  have h1 : (B : ℂ) * starRingEnd ℂ (dhoCharRoot ω η) *
      starRingEnd ℂ (Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      starRingEnd ℂ ((B : ℂ) * dhoCharRoot ω η *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by simp only [map_mul, Complex.conj_ofReal]
  rw [h1, star_real_mul_csinh_dhoCharRoot]

/-- Real exact general solution `meeHypSol` solves `MEE1` whenever `α ≠ 0`, `ω ≠ 0`,
`η^2 ≠ 1` (covering both under-damped `η < 1` and over-damped `η > 1`), and its denominator is
nonzero at `t`. -/
theorem meeHypSol_solves_mee {α A B ω η t : ℝ}
    (hα : α ≠ 0) (hω : ω ≠ 0) (hη : η ^ 2 ≠ 1)
    (hden : 1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
      (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) ≠ 0) :
    meeResidual α ω (ω * η) (meeHypSol α A B ω η) t = 0 := by
  let β : ℂ := dhoCharRoot ω η
  have hβ_sq : β ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := dhoCharRoot_sq ω η
  have hβ_ne : β ≠ 0 := dhoCharRoot_ne_zero hω hη
  let u : ℝ → ℂ := fun τ ↦
    1 + ((A : ℂ) / β) * Complex.sinh (β * (τ : ℂ)) + (B : ℂ) * Complex.cosh (β * (τ : ℂ))
  let u₁ : ℝ → ℂ := fun τ ↦
    (A : ℂ) * Complex.cosh (β * (τ : ℂ)) + (B : ℂ) * β * Complex.sinh (β * (τ : ℂ))
  let u₂ : ℝ → ℂ := fun τ ↦
    (A : ℂ) * β * Complex.sinh (β * (τ : ℂ)) + (B : ℂ) * β ^ 2 * Complex.cosh (β * (τ : ℂ))
  let u₃ : ℝ → ℂ := fun τ ↦
    (A : ℂ) * β ^ 2 * Complex.cosh (β * (τ : ℂ)) + (B : ℂ) * β ^ 3 * Complex.sinh (β * (τ : ℂ))
  have hu : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ := fun τ ↦
    ((((hasDerivAt_csinh_linear β τ).const_mul ((A : ℂ) / β)).const_add 1).add
      ((hasDerivAt_ccosh_linear β τ).const_mul (B : ℂ))).congr_deriv
      (by dsimp [u₁]; field_simp [hβ_ne])
  have hu₁ : ∀ τ : ℝ, HasDerivAt u₁ (u₂ τ) τ := fun τ ↦
    (((hasDerivAt_ccosh_linear β τ).const_mul (A : ℂ)).add
      ((hasDerivAt_csinh_linear β τ).const_mul ((B : ℂ) * β))).congr_deriv (by dsimp [u₂]; ring)
  have hu₂ : ∀ τ : ℝ, HasDerivAt u₂ (u₃ τ) τ := fun τ ↦
    (((hasDerivAt_csinh_linear β τ).const_mul ((A : ℂ) * β)).add
      ((hasDerivAt_ccosh_linear β τ).const_mul ((B : ℂ) * β ^ 2))).congr_deriv (by dsimp [u₃]; ring)
  have hode : u₃ t + 0 * u₂ t + ((ω : ℂ) ^ 2 - ((ω : ℂ) * (η : ℂ)) ^ 2) * u₁ t = 0 := by
    dsimp [u₁, u₂, u₃]
    calc (A : ℂ) * β ^ 2 * Complex.cosh (β * (t : ℂ)) +
          (B : ℂ) * β ^ 3 * Complex.sinh (β * (t : ℂ)) +
          0 * ((A : ℂ) * β * Complex.sinh (β * (t : ℂ)) +
            (B : ℂ) * β ^ 2 * Complex.cosh (β * (t : ℂ))) +
          ((ω : ℂ) ^ 2 - ((ω : ℂ) * (η : ℂ)) ^ 2) *
            ((A : ℂ) * Complex.cosh (β * (t : ℂ)) + (B : ℂ) * β * Complex.sinh (β * (t : ℂ)))
        = (β ^ 2 + (ω : ℂ) ^ 2 - ((ω : ℂ) * (η : ℂ)) ^ 2) *
            ((A : ℂ) * Complex.cosh (β * (t : ℂ)) +
              (B : ℂ) * β * Complex.sinh (β * (t : ℂ))) := by ring
      _ = 0 := by rw [hβ_sq]; ring
  have hu0 : u t ≠ 0 := hden
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hq_eq : ∀ τ : ℝ, (meeHypSol α A B ω η τ : ℂ) = (1 / (α : ℂ)) * (u₁ τ / u τ) := fun τ ↦ by
    rw [meeHypSol_apply, ← complex_eq_ofReal_re (meeHypSolComplex_im_eq_zero α A B ω η τ)]
    simp only [meeHypSolComplex_apply, u, u₁, β]
  have hresC := logDeriv_solves_gmeeComplex (u := u) hαC hu0 hu hu₁ hu₂ hode
  have hres : gmeeComplexResidual (α : ℂ) ((0 : ℝ) : ℂ)
      (((ω ^ 2 - (ω * η) ^ 2 : ℝ) : ℂ))
      (fun τ : ℝ ↦ (1 / (α : ℂ)) * (u₁ τ / u τ)) t = 0 := by
    convert hresC using 1; simp only [gmeeComplexResidual_apply]; push_cast; ring
  have hreal := real_logDeriv_solves_gmeeComplex hq_eq hu0 hu hu₁ hu₂ hres
  simpa [meeResidual_apply, gmeeResidual_apply] using hreal

private lemma meeHyp_num_im_eq_zero (A B ω η t : ℝ) :
    ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
      (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).im = 0 := by
  have hmul_im := Complex.conj_eq_iff_im.mp (star_real_mul_csinh_dhoCharRoot B ω η t)
  have hc_im := Complex.conj_eq_iff_im.mp (star_ccosh_dhoCharRoot ω η t)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hc_im, hmul_im]
  ring

private lemma meeHypSol_eq_re_ratio (α A B ω η t : ℝ) :
    meeHypSol α A B ω η t =
      (1 / α) * (((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re /
        (1 + (((A : ℂ) / dhoCharRoot ω η) *
            Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re +
          B * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re)) := by
  have hs_eq :=
    complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_div_csinh_dhoCharRoot A ω η t))
  have hc_eq := complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_ccosh_dhoCharRoot ω η t))
  have hN_eq := complex_eq_ofReal_re (meeHyp_num_im_eq_zero A B ω η t)
  set N : ℂ := (A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
    (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))
  simp only [meeHypSol_apply, meeHypSolComplex_apply]
  have hinner : (1 / (α : ℂ)) * (N /
      (1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)))) =
      (((1 / α) * (N.re /
        (1 + (((A : ℂ) / dhoCharRoot ω η) *
            Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re +
          B * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re)) : ℝ) : ℂ) := by
    rw [hN_eq, hs_eq, hc_eq]; norm_cast
  change ((1 / (α : ℂ)) * (N /
      (1 + ((A : ℂ) / dhoCharRoot ω η) * Complex.sinh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ))))).re = _
  rw [hinner, Complex.ofReal_re]

/-- The logarithmic primitive
`F(t) = log(1 + Re((A / β) sinh(β t)) + B Re(cosh(β t))) - ω η t + c` has derivative
`α meeHypSol(t) - ω η` as required by the nonlocal transformation `U-MEE`. -/
theorem hasDerivAt_meeAntideriv {α A B ω η c t : ℝ}
    (hα : α ≠ 0) (hω : ω ≠ 0) (hη : η ^ 2 ≠ 1)
    (hpos : 0 < 1 + (((A : ℂ) / dhoCharRoot ω η) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re +
      B * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (1 + (((A : ℂ) / dhoCharRoot ω η) *
          Complex.sinh (dhoCharRoot ω η * (τ : ℂ))).re +
        B * (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) - ω * η * τ + c)
      (α * meeHypSol α A B ω η t - ω * η) t := by
  have hβ_ne : dhoCharRoot ω η ≠ 0 := dhoCharRoot_ne_zero hω hη
  have hsinh_d : ∀ τ : ℝ, HasDerivAt
      (fun r : ℝ ↦ (((A : ℂ) / dhoCharRoot ω η) *
        Complex.sinh (dhoCharRoot ω η * (r : ℂ))).re)
      ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re τ := fun τ ↦ by
    have h := (hasDerivAt_csinh_linear (dhoCharRoot ω η) τ).const_mul ((A : ℂ) / dhoCharRoot ω η)
    have hsimp : ((A : ℂ) / dhoCharRoot ω η) *
        (dhoCharRoot ω η * Complex.cosh (dhoCharRoot ω η * (τ : ℂ))) =
        (A : ℂ) * Complex.cosh (dhoCharRoot ω η * (τ : ℂ)) := by field_simp [hβ_ne]
    rw [hsimp] at h; exact hasDerivAt_reCLM_comp h
  have hcosh_d : ∀ τ : ℝ, HasDerivAt
      (fun r : ℝ ↦ B * (Complex.cosh (dhoCharRoot ω η * (r : ℂ))).re)
      ((B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (τ : ℂ))).re τ := fun τ ↦ by
    refine ((hasDerivAt_reCLM_comp (hasDerivAt_ccosh_linear (dhoCharRoot ω η) τ)).const_mul
      B).congr_deriv ?_
    rw [mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdenom_d : HasDerivAt
      (fun τ : ℝ ↦ 1 + (((A : ℂ) / dhoCharRoot ω η) *
          Complex.sinh (dhoCharRoot ω η * (τ : ℂ))).re +
        B * (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re)
      (((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re) t :=
    (((hsinh_d t).const_add 1).add (hcosh_d t)).congr_deriv (by simp)
  refine (((hdenom_d.log hpos.ne').sub (hasDerivAt_real_mul (ω * η) t)).add_const c).congr_deriv ?_
  rw [meeHypSol_eq_re_ratio]; field_simp [hα, hpos.ne']

/-- Nonlocal transformation `U-MEE` maps the exact `MEE1` general solution `meeHypSol` to
the damped harmonic oscillator solution `dhoMinusSol` with parameters
`(A exp(c), B exp(c))`. -/
theorem nonlocalTransform_meeHypSol_eq_dhoMinusSol {α A B ω η c t : ℝ}
    (hpos : 0 < 1 + (((A : ℂ) / dhoCharRoot ω η) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re +
      B * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re) :
    nonlocalTransform (meeHypSol α A B ω η)
      (fun τ : ℝ ↦ Real.log (1 + (((A : ℂ) / dhoCharRoot ω η) *
          Complex.sinh (dhoCharRoot ω η * (τ : ℂ))).re +
        B * (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) - ω * η * τ + c) t =
      dhoMinusSol α (A * Real.exp c) (B * Real.exp c) ω η t := by
  have hN_eq := complex_eq_ofReal_re (meeHyp_num_im_eq_zero A B ω η t)
  set N : ℂ := (A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
    (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))
  have hexp1 : Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) =
      (Real.exp (-ω * η * t) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hdho_re : dhoMinusSol α (A * Real.exp c) (B * Real.exp c) ω η t =
      (1 / α) * (N.re * Real.exp c) * Real.exp (-ω * η * t) := by
    simp only [dhoMinusSol_apply, dhoMinusSolComplex_apply]
    have hnum_scale : ((A * Real.exp c : ℝ) : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        ((B * Real.exp c : ℝ) : ℂ) * dhoCharRoot ω η *
          Complex.sinh (dhoCharRoot ω η * (t : ℂ)) =
        N * (Real.exp c : ℂ) := by dsimp [N]; push_cast; ring
    rw [hnum_scale, hN_eq, hexp1]; norm_cast
  have hexp_neg : Real.exp (-(ω * η * t)) = Real.exp (-ω * η * t) := by congr 1; ring
  simp only [nonlocalTransform_apply, sub_eq_add_neg]
  rw [Real.exp_add, Real.exp_add, Real.exp_log hpos, hexp_neg, meeHypSol_eq_re_ratio, hdho_re]
  set D : ℝ := 1 + (((A : ℂ) / dhoCharRoot ω η) *
      Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re +
    B * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re
  calc (1 / α) * (N.re / D) * (D * Real.exp (-ω * η * t) * Real.exp c)
      = (1 / α) * (N.re * Real.exp c) * Real.exp (-ω * η * t) * (D / D) := by ring
    _ = (1 / α) * (N.re * Real.exp c) * Real.exp (-ω * η * t) := by
        rw [div_self hpos.ne', mul_one]

/-- Exact solution `dhoMinusSol` satisfies the damped harmonic oscillator `DHO-eq`
across all damping regimes. -/
theorem dhoMinusSol_solves_dhoPlus (α A B ω η t : ℝ) :
    dhoPlusResidual (ω * η) ω (dhoMinusSol α A B ω η) t = 0 := by
  let β : ℂ := dhoCharRoot ω η
  let ζ : ℂ := (ω : ℂ) * (η : ℂ)
  let c₁ : ℂ := (1 / (α : ℂ)) * (A : ℂ)
  let c₂ : ℂ := (1 / (α : ℂ)) * (B : ℂ) * β
  let w : ℝ → ℂ := fun τ ↦
    (c₁ * Complex.cosh (β * (τ : ℂ)) + c₂ * Complex.sinh (β * (τ : ℂ))) *
      Complex.exp (-ζ * (τ : ℂ))
  let w₁ : ℝ → ℂ := fun τ ↦
    ((-ζ * c₁ + β * c₂) * Complex.cosh (β * (τ : ℂ)) +
      (β * c₁ - ζ * c₂) * Complex.sinh (β * (τ : ℂ))) * Complex.exp (-ζ * (τ : ℂ))
  let w₂ : ℝ → ℂ := fun τ ↦
    (((ζ ^ 2 + β ^ 2) * c₁ - 2 * ζ * β * c₂) * Complex.cosh (β * (τ : ℂ)) +
      (-2 * ζ * β * c₁ + (ζ ^ 2 + β ^ 2) * c₂) * Complex.sinh (β * (τ : ℂ))) *
      Complex.exp (-ζ * (τ : ℂ))
  have hw1 : ∀ τ : ℝ, HasDerivAt w (w₁ τ) τ := fun τ ↦ by
    have hcosh := (hasDerivAt_ccosh_linear β τ).const_mul c₁
    have hsinh := (hasDerivAt_csinh_linear β τ).const_mul c₂
    refine ((hcosh.add hsinh).mul (hasDerivAt_cexp_linear (-ζ) τ)).congr_deriv ?_
    dsimp [w₁]; ring
  have hw2 : ∀ τ : ℝ, HasDerivAt w₁ (w₂ τ) τ := fun τ ↦ by
    have hcosh := (hasDerivAt_ccosh_linear β τ).const_mul (-ζ * c₁ + β * c₂)
    have hsinh := (hasDerivAt_csinh_linear β τ).const_mul (β * c₁ - ζ * c₂)
    refine ((hcosh.add hsinh).mul (hasDerivAt_cexp_linear (-ζ) τ)).congr_deriv ?_
    dsimp [w₂]; ring
  have h1 : ∀ τ : ℝ, HasDerivAt (fun r : ℝ ↦ (w r).re) (w₁ τ).re τ := fun τ ↦
    hasDerivAt_reCLM_comp (hw1 τ)
  have hderiv_eq : deriv (fun r : ℝ ↦ (w r).re) = fun τ : ℝ ↦ (w₁ τ).re :=
    funext fun τ ↦ (h1 τ).deriv
  have h2 : deriv (deriv (fun r : ℝ ↦ (w r).re)) t = (w₂ t).re := by
    rw [hderiv_eq]
    exact (hasDerivAt_reCLM_comp (hw2 t)).deriv
  have hβ_sq : β ^ 2 = ζ ^ 2 - (ω : ℂ) ^ 2 := by
    have hsq := dhoCharRoot_sq ω η
    change β ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) at hsq
    rw [hsq]; dsimp [ζ]; ring
  have hodeC : w₂ t + 2 * ζ * w₁ t + (ω : ℂ) ^ 2 * w t = 0 := by
    dsimp [w, w₁, w₂]
    calc (((ζ ^ 2 + β ^ 2) * c₁ - 2 * ζ * β * c₂) * Complex.cosh (β * (t : ℂ)) +
          (-2 * ζ * β * c₁ + (ζ ^ 2 + β ^ 2) * c₂) * Complex.sinh (β * (t : ℂ))) *
          Complex.exp (-ζ * (t : ℂ)) +
        2 * ζ * (((-ζ * c₁ + β * c₂) * Complex.cosh (β * (t : ℂ)) +
          (β * c₁ - ζ * c₂) * Complex.sinh (β * (t : ℂ))) * Complex.exp (-ζ * (t : ℂ))) +
        (ω : ℂ) ^ 2 * ((c₁ * Complex.cosh (β * (t : ℂ)) +
          c₂ * Complex.sinh (β * (t : ℂ))) * Complex.exp (-ζ * (t : ℂ)))
        = (β ^ 2 - (ζ ^ 2 - (ω : ℂ) ^ 2)) *
            ((c₁ * Complex.cosh (β * (t : ℂ)) + c₂ * Complex.sinh (β * (t : ℂ))) *
              Complex.exp (-ζ * (t : ℂ))) := by ring
      _ = 0 := by rw [hβ_sq]; ring
  have hre : (w₂ t + 2 * ζ * w₁ t + (ω : ℂ) ^ 2 * w t).re = 0 := by rw [hodeC, Complex.zero_re]
  have hw_fun : (fun r : ℝ ↦ (w r).re) = dhoMinusSol α A B ω η := by
    funext τ; simp only [dhoMinusSol_apply, dhoMinusSolComplex_apply, w, c₁, c₂]
    congr 1; dsimp [β, ζ]; ring
  have h2ζ : (2 * ζ : ℂ) = ((2 * (ω * η) : ℝ) : ℂ) := by dsimp [ζ]; push_cast; ring
  have hω2 : ((ω : ℂ) ^ 2) = ((ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hre_expand : (w₂ t + 2 * ζ * w₁ t + (ω : ℂ) ^ 2 * w t).re =
      (w₂ t).re + 2 * (ω * η) * (w₁ t).re + ω ^ 2 * (w t).re := by
    rw [h2ζ, hω2]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [hre_expand] at hre
  simp only [dhoPlusResidual_apply]
  rw [← hw_fun, h2, hderiv_eq]
  exact hre

/-- Chandrasekar et al. (2012) special case (`A = 0`): in the under-damped oscillatory regime
`η^2 ≤ 1` with `βtilde = ω √(1 - η^2)`, `meeHypSol α 0 B ω η` reduces to
`-(B βtilde / α) sin(βtilde t) / (1 + B cos(βtilde t))`. -/
theorem meeTrigSol_chandrasekar2012_special_case {α B ω η : ℝ} (hη : η ^ 2 ≤ 1) (t : ℝ) :
    meeHypSol α 0 B ω η t =
      -(B * (ω * Real.sqrt (1 - η ^ 2)) / α) *
        (Real.sin (ω * Real.sqrt (1 - η ^ 2) * t) /
          (1 + B * Real.cos (ω * Real.sqrt (1 - η ^ 2) * t))) := by
  let βtilde : ℝ := ω * Real.sqrt (1 - η ^ 2)
  have h1 : (0 : ℂ) ≤ ((1 - η ^ 2 : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hη
  have heq : (η : ℂ) ^ 2 - 1 = -((1 - η ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hroot : dhoCharRoot ω η = Complex.I * (βtilde : ℂ) := by
    simp only [dhoCharRoot_apply, βtilde]
    rw [heq, Complex.sqrt_neg_of_nonneg h1, Complex.sqrt_of_nonneg h1]
    simp only [Complex.ofReal_re, Complex.ofReal_mul]; ring
  have harg : dhoCharRoot ω η * (t : ℂ) = Complex.I * ((βtilde * t : ℝ) : ℂ) := by
    rw [hroot]; push_cast; ring
  have hmulI : Complex.I * ((βtilde * t : ℝ) : ℂ) = ((βtilde * t : ℝ) : ℂ) * Complex.I := by ring
  have hcosh_eq : Complex.cosh (Complex.I * ((βtilde * t : ℝ) : ℂ)) =
      (Real.cos (βtilde * t) : ℂ) := by
    rw [hmulI, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsinh_eq : Complex.sinh (Complex.I * ((βtilde * t : ℝ) : ℂ)) =
      (Real.sin (βtilde * t) : ℂ) * Complex.I := by
    rw [hmulI, Complex.sinh_mul_I, Complex.ofReal_sin]
  simp only [meeHypSol_apply, meeHypSolComplex_apply, Complex.ofReal_zero, zero_mul, zero_add,
    add_zero, zero_div]
  rw [harg, hcosh_eq, hsinh_eq, hroot]
  have hcast : (1 / (α : ℂ)) * ((B : ℂ) * (Complex.I * (βtilde : ℂ)) *
      ((Real.sin (βtilde * t) : ℂ) * Complex.I) /
      (1 + (B : ℂ) * (Real.cos (βtilde * t) : ℂ))) =
      ((-(B * βtilde / α) *
        (Real.sin (βtilde * t) / (1 + B * Real.cos (βtilde * t))) : ℝ) : ℂ) := by
    calc (1 / (α : ℂ)) * ((B : ℂ) * (Complex.I * (βtilde : ℂ)) *
          ((Real.sin (βtilde * t) : ℂ) * Complex.I) /
          (1 + (B : ℂ) * (Real.cos (βtilde * t) : ℂ)))
        = (1 / (α : ℂ)) * (Complex.I ^ 2 * (B : ℂ) * (βtilde : ℂ) *
            (Real.sin (βtilde * t) : ℂ) /
            (1 + (B : ℂ) * (Real.cos (βtilde * t) : ℂ))) := by ring
      _ = -((B : ℂ) * (βtilde : ℂ) / (α : ℂ)) *
            ((Real.sin (βtilde * t) : ℂ) / (1 + (B : ℂ) * (Real.cos (βtilde * t) : ℂ))) := by
            rw [Complex.I_sq]; ring
      _ = ((-(B * βtilde / α) *
            (Real.sin (βtilde * t) / (1 + B * Real.cos (βtilde * t))) : ℝ) : ℂ) := by
            symm; push_cast; rfl
  rw [hcast, Complex.ofReal_re]

end Papers.arxiv_2109_12059
