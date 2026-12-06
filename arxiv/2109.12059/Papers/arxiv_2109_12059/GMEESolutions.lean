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
# Exact Closed-Form Solutions for GMEE1, GMEE2, HO, and DHO (Section 2)

Proves under standard Lean axioms that the closed-form functions in Section 2 of Mustafa
(`arXiv:2109.12059v1`) satisfy the nonlinear generalized modified Emden equations (`GMEE1`,
`GMEE2`) and linear oscillator equations (`HO-eq`, `DHO-eq`), verifies their parameter
specializations, proves global real-valuedness across under-damped (`η < 1`), critical
(`η = 1`), and over-damped (`η > 1`) regimes, and establishes the nonlocal
exponential-integral transformations (`NL1`, `U-DHO`) mapping the nonlinear solutions to linear
oscillator solutions.

## Main declarations

- Section 2.1 (`GMEE1` and `HO-eq`):
  `gmeeHOSolComplex_solves_gmeeHOComplex`, `gmeeHOSolComplex_spec_eq_gmeeHOSol`,
  `gmeeHOSol_solves_gmeeHO`, `hasDerivAt_gmeeHOAntideriv`,
  `nonlocalTransform_gmeeHOSol_eq_hoSol`, `hoSol_solves_ho`.
- Section 2.2 (`GMEE2` and `DHO-eq`):
  `dhoCharRoot_sq`, `gmeeDHOSolComplex_solves_gmeeDHOComplex`,
  `gmeeDHOSolComplex_spec_eq_gmeeDHOSolComplexMod`, `gmeeDHOSolComplexMod_im_eq_zero`,
  `dhoPlusSolComplex_im_eq_zero`, `gmeeDHOSol_solves_gmeeDHO`,
  `hasDerivAt_gmeeDHOAntideriv`, `nonlocalTransform_gmeeDHOSol_eq_dhoPlusSol`,
  `dhoPlusSol_solves_dhoPlus`.

## Source correspondence

- `GMEE1-sol-0`, `GMEE1-sol`, `HO-sol` (`GMEE-PDM.tex:191-213`)
- `GMEE2-sol-0`, `GMEE2-sol`, `DHO-sol` (`GMEE-PDM.tex:270-291`)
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

private lemma hasDerivAt_real_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma hasDerivAt_rexp_linear (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using (hasDerivAt_real_mul c t).exp

private lemma hasDerivAt_rcos_linear (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-c * Real.sin (c * t)) t := by
  refine ((hasDerivAt_real_mul c t).cos).congr_deriv ?_
  ring

private lemma hasDerivAt_rsin_linear (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (c * τ)) (c * Real.cos (c * t)) t := by
  refine ((hasDerivAt_real_mul c t).sin).congr_deriv ?_
  ring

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

/-- Two-exponential Cole–Hopf specialization for `u(τ) = C₁ + C₂ exp(a τ) + exp(b τ)`. -/
private theorem exp_pair_logDeriv_solves_gmeeComplex {α a₁ a₂ a b C₁ C₂ : ℂ} {t : ℝ}
    (hα : α ≠ 0)
    (hu0 : C₁ + C₂ * Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0)
    (ha : a ^ 3 + a₁ * a ^ 2 + a₂ * a = 0)
    (hb : b ^ 3 + a₁ * b ^ 2 + a₂ * b = 0) :
    gmeeComplexResidual α a₁ a₂ (fun τ : ℝ ↦
      (1 / α) * ((C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
        (C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))) t = 0 := by
  let u : ℝ → ℂ := fun τ ↦ C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))
  let u₁ : ℝ → ℂ := fun τ ↦ C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))
  let u₂ : ℝ → ℂ := fun τ ↦
    C₂ * a ^ 2 * Complex.exp (a * (τ : ℂ)) + b ^ 2 * Complex.exp (b * (τ : ℂ))
  let u₃ : ℝ → ℂ := fun τ ↦
    C₂ * a ^ 3 * Complex.exp (a * (τ : ℂ)) + b ^ 3 * Complex.exp (b * (τ : ℂ))
  have hu : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ := fun τ ↦
    ((((hasDerivAt_cexp_linear a τ).const_mul C₂).const_add C₁).add
      (hasDerivAt_cexp_linear b τ)).congr_deriv (by dsimp [u₁]; ring)
  have hu₁ : ∀ τ : ℝ, HasDerivAt u₁ (u₂ τ) τ := fun τ ↦
    (((hasDerivAt_cexp_linear a τ).const_mul (C₂ * a)).add
      ((hasDerivAt_cexp_linear b τ).const_mul b)).congr_deriv (by dsimp [u₂]; ring)
  have hu₂ : ∀ τ : ℝ, HasDerivAt u₂ (u₃ τ) τ := fun τ ↦
    (((hasDerivAt_cexp_linear a τ).const_mul (C₂ * a ^ 2)).add
      ((hasDerivAt_cexp_linear b τ).const_mul (b ^ 2))).congr_deriv (by dsimp [u₃]; ring)
  have hode : u₃ t + a₁ * u₂ t + a₂ * u₁ t = 0 := by
    dsimp [u₁, u₂, u₃]
    calc C₂ * a ^ 3 * Complex.exp (a * (t : ℂ)) + b ^ 3 * Complex.exp (b * (t : ℂ)) +
          a₁ * (C₂ * a ^ 2 * Complex.exp (a * (t : ℂ)) + b ^ 2 * Complex.exp (b * (t : ℂ))) +
          a₂ * (C₂ * a * Complex.exp (a * (t : ℂ)) + b * Complex.exp (b * (t : ℂ)))
        = C₂ * Complex.exp (a * (t : ℂ)) * (a ^ 3 + a₁ * a ^ 2 + a₂ * a) +
          Complex.exp (b * (t : ℂ)) * (b ^ 3 + a₁ * b ^ 2 + a₂ * b) := by ring
      _ = 0 := by rw [ha, hb]; ring
  exact logDeriv_solves_gmeeComplex (u := u) hα hu0 hu hu₁ hu₂ hode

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

/-- Two-exponential real-part specialization `u(τ) = C₁ + exp(a τ) + exp(b τ)` for real GMEE. -/
private theorem real_exp_pair_logDeriv_solves_gmee {α a₁ a₂ : ℝ} {q : ℝ → ℝ}
    {C₁ a b : ℂ} {t : ℝ}
    (hq_eq : ∀ τ : ℝ, (q τ : ℂ) = (1 / (α : ℂ)) *
      ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
        (C₁ + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ)))))
    (hu0 : C₁ + Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0)
    (hres : gmeeComplexResidual (α : ℂ) (a₁ : ℂ) (a₂ : ℂ)
      (fun τ : ℝ ↦ (1 / (α : ℂ)) *
        ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
          (C₁ + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))) t = 0) :
    gmeeResidual α a₁ a₂ q t = 0 := by
  have hu : ∀ τ : ℝ, HasDerivAt
      (fun r : ℝ ↦ C₁ + Complex.exp (a * (r : ℂ)) + Complex.exp (b * (r : ℂ)))
      (a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) τ := fun τ ↦ by
    refine (((hasDerivAt_cexp_linear a τ).const_add C₁).add
      (hasDerivAt_cexp_linear b τ)).congr_deriv ?_
    ring
  have hu₁ : ∀ τ : ℝ, HasDerivAt
      (fun r : ℝ ↦ a * Complex.exp (a * (r : ℂ)) + b * Complex.exp (b * (r : ℂ)))
      (a ^ 2 * Complex.exp (a * (τ : ℂ)) + b ^ 2 * Complex.exp (b * (τ : ℂ))) τ := fun τ ↦ by
    refine (((hasDerivAt_cexp_linear a τ).const_mul a).add
      ((hasDerivAt_cexp_linear b τ).const_mul b)).congr_deriv ?_
    ring
  have hu₂ : ∀ τ : ℝ, HasDerivAt
      (fun r : ℝ ↦ a ^ 2 * Complex.exp (a * (r : ℂ)) + b ^ 2 * Complex.exp (b * (r : ℂ)))
      (a ^ 3 * Complex.exp (a * (τ : ℂ)) + b ^ 3 * Complex.exp (b * (τ : ℂ))) τ := fun τ ↦ by
    refine (((hasDerivAt_cexp_linear a τ).const_mul (a ^ 2)).add
      ((hasDerivAt_cexp_linear b τ).const_mul (b ^ 2))).congr_deriv ?_
    ring
  exact real_logDeriv_solves_gmeeComplex hq_eq hu0 hu hu₁ hu₂ hres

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

private lemma complex_eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

/-! ### Section 2.1: Exact Solutions of `GMEE1` and `HO-eq` (`GMEE-PDM.tex:191-213`) -/

private lemma gmeeHOSolComplex_eq_exp_pair {s α ω ζ C₁ C₂ : ℂ} (hs : s ^ 2 = 1) (τ : ℝ) :
    gmeeHOSolComplex s α ω ζ C₁ C₂ τ =
      (1 / α) *
        ((C₂ * (Complex.I * ω - s * ζ) * Complex.exp ((Complex.I * ω - s * ζ) * (τ : ℂ)) +
            (-Complex.I * ω - s * ζ) * Complex.exp ((-Complex.I * ω - s * ζ) * (τ : ℂ))) /
          (C₁ + C₂ * Complex.exp ((Complex.I * ω - s * ζ) * (τ : ℂ)) +
            Complex.exp ((-Complex.I * ω - s * ζ) * (τ : ℂ)))) := by
  let a : ℂ := Complex.I * ω - s * ζ
  let b : ℂ := -Complex.I * ω - s * ζ
  have he1 : Complex.exp (Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ)) =
      Complex.exp (a * (τ : ℂ)) := by dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ)) =
      Complex.exp (b * (τ : ℂ)) := by dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
  simp only [gmeeHOSolComplex_apply]
  change _ = (1 / α) * ((C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
    (C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))
  rw [← he1, ← he2]
  have hden_eq : C₁ + C₂ * (Complex.exp (Complex.I * ω * (τ : ℂ)) *
        Complex.exp (-s * ζ * (τ : ℂ))) +
      Complex.exp (-Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ)) =
      C₁ + (C₂ * Complex.exp (Complex.I * ω * (τ : ℂ)) +
        Complex.exp (-Complex.I * ω * (τ : ℂ))) * Complex.exp (-s * ζ * (τ : ℂ)) := by ring
  have hnum_eq : -s * (C₂ * (ζ - s * Complex.I * ω) * Complex.exp (Complex.I * ω * (τ : ℂ)) +
        (ζ + s * Complex.I * ω) * Complex.exp (-Complex.I * ω * (τ : ℂ))) *
        Complex.exp (-s * ζ * (τ : ℂ)) =
      C₂ * a * (Complex.exp (Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) +
        b * (Complex.exp (-Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) := by
    dsimp [a, b]
    calc -s * (C₂ * (ζ - s * Complex.I * ω) * Complex.exp (Complex.I * ω * (τ : ℂ)) +
          (ζ + s * Complex.I * ω) * Complex.exp (-Complex.I * ω * (τ : ℂ))) *
          Complex.exp (-s * ζ * (τ : ℂ))
        = C₂ * (s ^ 2 * Complex.I * ω - s * ζ) *
            (Complex.exp (Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) +
          (-s ^ 2 * Complex.I * ω - s * ζ) *
            (Complex.exp (-Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) := by ring
      _ = C₂ * (Complex.I * ω - s * ζ) *
            (Complex.exp (Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) +
          (-Complex.I * ω - s * ζ) *
            (Complex.exp (-Complex.I * ω * (τ : ℂ)) * Complex.exp (-s * ζ * (τ : ℂ))) := by
          rw [hs]; ring
  rw [hden_eq, ← hnum_eq]; ring

/-- Complex two-parameter function `gmeeHOSolComplex` solves `GMEE1` whenever `s^2 = 1`, `α ≠ 0`,
and its denominator is nonzero at `t`. -/
theorem gmeeHOSolComplex_solves_gmeeHOComplex {s α ω ζ C₁ C₂ : ℂ} {t : ℝ}
    (hs : s ^ 2 = 1) (hα : α ≠ 0)
    (hden : C₁ + (C₂ * Complex.exp (Complex.I * ω * (t : ℂ)) +
      Complex.exp (-Complex.I * ω * (t : ℂ))) * Complex.exp (-s * ζ * (t : ℂ)) ≠ 0) :
    gmeeHOComplexResidual s α ω ζ (gmeeHOSolComplex s α ω ζ C₁ C₂) t = 0 := by
  let a : ℂ := Complex.I * ω - s * ζ
  let b : ℂ := -Complex.I * ω - s * ζ
  have he1 : Complex.exp (Complex.I * ω * (t : ℂ)) * Complex.exp (-s * ζ * (t : ℂ)) =
      Complex.exp (a * (t : ℂ)) := by dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-Complex.I * ω * (t : ℂ)) * Complex.exp (-s * ζ * (t : ℂ)) =
      Complex.exp (b * (t : ℂ)) := by dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
  have hu0 : C₁ + C₂ * Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0 := by
    rw [← he1, ← he2]; convert hden using 1; ring
  have ha : a ^ 3 + (2 * s * ζ) * a ^ 2 + (ζ ^ 2 + ω ^ 2) * a = 0 := by
    dsimp [a]
    calc (Complex.I * ω - s * ζ) ^ 3 + 2 * s * ζ * (Complex.I * ω - s * ζ) ^ 2 +
          (ζ ^ 2 + ω ^ 2) * (Complex.I * ω - s * ζ)
        = (Complex.I * ω - s * ζ) * ((Complex.I ^ 2 + 1) * ω ^ 2 + (1 - s ^ 2) * ζ ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq, hs]; ring
  have hb : b ^ 3 + (2 * s * ζ) * b ^ 2 + (ζ ^ 2 + ω ^ 2) * b = 0 := by
    dsimp [b]
    calc (-Complex.I * ω - s * ζ) ^ 3 + 2 * s * ζ * (-Complex.I * ω - s * ζ) ^ 2 +
          (ζ ^ 2 + ω ^ 2) * (-Complex.I * ω - s * ζ)
        = (-Complex.I * ω - s * ζ) * ((Complex.I ^ 2 + 1) * ω ^ 2 + (1 - s ^ 2) * ζ ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq, hs]; ring
  have hq : gmeeHOSolComplex s α ω ζ C₁ C₂ = fun τ : ℝ ↦
      (1 / α) * ((C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
        (C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ)))) :=
    funext (gmeeHOSolComplex_eq_exp_pair hs)
  rw [hq, gmeeHOComplexResidual_apply]
  have hres := exp_pair_logDeriv_solves_gmeeComplex hα hu0 ha hb
  rw [gmeeComplexResidual_apply] at hres
  exact hres

/-- Parameter specialization `C₂ = 1`, `α = 2 ω`, `ζ = ω η`, `C₁ = -s / A` reduces
`gmeeHOSolComplex` to the real closed-form solution `gmeeHOSol`. -/
theorem gmeeHOSolComplex_spec_eq_gmeeHOSol {s A ω η : ℝ}
    (hs : s ^ 2 = 1) (hω : ω ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    gmeeHOSolComplex (s : ℂ) (2 * (ω : ℂ)) (ω : ℂ) ((ω : ℂ) * (η : ℂ))
      (-(s : ℂ) / (A : ℂ)) 1 t = (gmeeHOSol s A ω η t : ℂ) := by
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hs_ne : (s : ℂ) ≠ 0 := by intro h0; rw [h0] at hsC; norm_num at hsC
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hcos : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) = 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) := by
    simp only [Complex.cos]
    have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = (ω : ℂ) * (t : ℂ) * Complex.I := by ring
    have h2 : -Complex.I * (ω : ℂ) * (t : ℂ) = -((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
    rw [h1, h2]; ring
  have hsin : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
      2 * Complex.I * Complex.sin ((ω : ℂ) * (t : ℂ)) := by
    simp only [Complex.sin]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = (ω : ℂ) * (t : ℂ) * Complex.I := by ring
    have h2 : -Complex.I * (ω : ℂ) * (t : ℂ) = -((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
    rw [h1, h2]
    calc Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) -
          Complex.exp (-((ω : ℂ) * (t : ℂ)) * Complex.I)
        = -Complex.I ^ 2 * (Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) -
            Complex.exp (-((ω : ℂ) * (t : ℂ)) * Complex.I)) := by rw [hI2]; ring
      _ = 2 * Complex.I * ((Complex.exp (-((ω : ℂ) * (t : ℂ)) * Complex.I) -
            Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) * Complex.I / 2) := by ring
  have hexp : Complex.exp (-(s : ℂ) * ((ω : ℂ) * (η : ℂ)) * (t : ℂ)) =
      Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by congr 1; ring
  simp only [gmeeHOSolComplex_apply, gmeeHOSol_apply, one_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_exp]
  have hnum : ((ω : ℂ) * (η : ℂ) - (s : ℂ) * Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
      ((ω : ℂ) * (η : ℂ) + (s : ℂ) * Complex.I * (ω : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) =
      2 * (ω : ℂ) * ((η : ℂ) * Complex.cos ((ω : ℂ) * (t : ℂ)) +
        (s : ℂ) * Complex.sin ((ω : ℂ) * (t : ℂ))) := by
    calc ((ω : ℂ) * (η : ℂ) - (s : ℂ) * Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
        ((ω : ℂ) * (η : ℂ) + (s : ℂ) * Complex.I * (ω : ℂ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
        = (ω : ℂ) * (η : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) -
          (s : ℂ) * Complex.I * (ω : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by ring
      _ = (ω : ℂ) * (η : ℂ) * (2 * Complex.cos ((ω : ℂ) * (t : ℂ))) -
          (s : ℂ) * Complex.I * (ω : ℂ) * (2 * Complex.I * Complex.sin ((ω : ℂ) * (t : ℂ))) := by
          rw [hcos, hsin]
      _ = 2 * (ω : ℂ) * ((η : ℂ) * Complex.cos ((ω : ℂ) * (t : ℂ)) -
            Complex.I ^ 2 * (s : ℂ) * Complex.sin ((ω : ℂ) * (t : ℂ))) := by ring
      _ = 2 * (ω : ℂ) * ((η : ℂ) * Complex.cos ((ω : ℂ) * (t : ℂ)) +
            (s : ℂ) * Complex.sin ((ω : ℂ) * (t : ℂ))) := by rw [Complex.I_sq]; ring
  rw [hnum, hcos, hexp]
  have hden_eq : -(s : ℂ) / (A : ℂ) +
      2 * Complex.cos ((ω : ℂ) * (t : ℂ)) * Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) =
      (-(s : ℂ) / (A : ℂ)) * (1 - 2 * (s : ℂ) * (A : ℂ) *
        Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
        Complex.cos ((ω : ℂ) * (t : ℂ))) := by
    calc -(s : ℂ) / (A : ℂ) +
          2 * Complex.cos ((ω : ℂ) * (t : ℂ)) * Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ))
        = -(s : ℂ) / (A : ℂ) +
          2 * (s : ℂ) ^ 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) *
            Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by rw [hsC]; ring
      _ = (-(s : ℂ) / (A : ℂ)) * (1 - 2 * (s : ℂ) * (A : ℂ) *
            Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
            Complex.cos ((ω : ℂ) * (t : ℂ))) := by field_simp [hAC]; ring
  rw [hden_eq]
  field_simp [hs_ne, hωC, hAC]

/-- Real exact solution `gmeeHOSol` solves `GMEE1` whenever `s^2 = 1`, `ω ≠ 0`, and its
denominator `1 - 2 s A exp(-s ω η t) cos(ω t)` is nonzero at `t`. -/
theorem gmeeHOSol_solves_gmeeHO {s A ω η t : ℝ}
    (hs : s ^ 2 = 1) (hω : ω ≠ 0)
    (hden : 1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t) ≠ 0) :
    gmeeHOResidual s (2 * ω) ω (ω * η) (gmeeHOSol s A ω η) t = 0 := by
  by_cases hA : A = 0
  · subst hA
    have hzero : gmeeHOSol s 0 ω η = fun _ : ℝ ↦ 0 := by funext τ; simp [gmeeHOSol_apply]
    rw [hzero]; simp [gmeeHOResidual_apply]
  · let a : ℂ := Complex.I * (ω : ℂ) - (s : ℂ) * ((ω : ℂ) * (η : ℂ))
    let b : ℂ := -Complex.I * (ω : ℂ) - (s : ℂ) * ((ω : ℂ) * (η : ℂ))
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    have hs_ne : (s : ℂ) ≠ 0 := by intro h0; rw [h0] at hsC; norm_num at hsC
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
    have hden0 : 1 - 2 * (s : ℂ) * (A : ℂ) *
        Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
        Complex.cos ((ω : ℂ) * (t : ℂ)) ≠ 0 := by
      have hcast : 1 - 2 * (s : ℂ) * (A : ℂ) *
          Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
          Complex.cos ((ω : ℂ) * (t : ℂ)) =
          ((1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr hden
    have hdenC : -(s : ℂ) / (A : ℂ) +
        (1 * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) *
        Complex.exp (-(s : ℂ) * ((ω : ℂ) * (η : ℂ)) * (t : ℂ)) ≠ 0 := by
      have hcos : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) = 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) := by
        simp only [Complex.cos]
        have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = (ω : ℂ) * (t : ℂ) * Complex.I := by ring
        have h2 : -Complex.I * (ω : ℂ) * (t : ℂ) = -((ω : ℂ) * (t : ℂ)) * Complex.I := by ring
        rw [h1, h2]; ring
      have hexp : Complex.exp (-(s : ℂ) * ((ω : ℂ) * (η : ℂ)) * (t : ℂ)) =
          Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by congr 1; ring
      rw [one_mul, hcos, hexp]
      have hfac : -(s : ℂ) / (A : ℂ) +
          2 * Complex.cos ((ω : ℂ) * (t : ℂ)) *
            Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) =
          (-(s : ℂ) / (A : ℂ)) * (1 - 2 * (s : ℂ) * (A : ℂ) *
            Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
            Complex.cos ((ω : ℂ) * (t : ℂ))) := by
        calc -(s : ℂ) / (A : ℂ) + 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) *
              Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ))
            = -(s : ℂ) / (A : ℂ) + 2 * (s : ℂ) ^ 2 * Complex.cos ((ω : ℂ) * (t : ℂ)) *
              Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by rw [hsC]; ring
          _ = (-(s : ℂ) / (A : ℂ)) * (1 - 2 * (s : ℂ) * (A : ℂ) *
              Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
              Complex.cos ((ω : ℂ) * (t : ℂ))) := by field_simp [hAC]; ring
      rw [hfac]; exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hs_ne) hAC) hden0
    have hu0 : -(s : ℂ) / (A : ℂ) + Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0 := by
      have h1 : Complex.exp (a * (t : ℂ)) = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (-(s : ℂ) * ((ω : ℂ) * (η : ℂ)) * (t : ℂ)) := by
        dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (b * (t : ℂ)) = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (-(s : ℂ) * ((ω : ℂ) * (η : ℂ)) * (t : ℂ)) := by
        dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
      rw [h1, h2]; convert hdenC using 1; ring
    have hfun : (fun τ : ℝ ↦ (1 / ((2 * ω : ℝ) : ℂ)) *
        ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
          (-(s : ℂ) / (A : ℂ) + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))) =
        gmeeHOSolComplex (s : ℂ) (2 * (ω : ℂ)) (ω : ℂ) ((ω : ℂ) * (η : ℂ))
          (-(s : ℂ) / (A : ℂ)) 1 := by
      funext τ; rw [gmeeHOSolComplex_eq_exp_pair hsC τ]; dsimp [a, b]; push_cast; ring
    have hq_eq : ∀ τ : ℝ, (gmeeHOSol s A ω η τ : ℂ) =
        (1 / ((2 * ω : ℝ) : ℂ)) *
          ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
            (-(s : ℂ) / (A : ℂ) + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ)))) :=
      fun τ ↦ by rw [congrFun hfun τ, gmeeHOSolComplex_spec_eq_gmeeHOSol hs hω hA τ]
    have hresC := gmeeHOSolComplex_solves_gmeeHOComplex hsC
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hω)) hdenC
    have hres : gmeeComplexResidual ((2 * ω : ℝ) : ℂ) ((2 * s * (ω * η) : ℝ) : ℂ)
        (((ω * η) ^ 2 + ω ^ 2 : ℝ) : ℂ)
        (fun τ : ℝ ↦ (1 / ((2 * ω : ℝ) : ℂ)) *
          ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
            (-(s : ℂ) / (A : ℂ) + Complex.exp (a * (τ : ℂ)) +
              Complex.exp (b * (τ : ℂ))))) t = 0 := by
      rw [hfun]; convert hresC using 1
      simp only [gmeeComplexResidual_apply, gmeeHOComplexResidual_apply]; push_cast; ring
    simpa [gmeeHOResidual_apply, gmeeResidual_apply] using
      real_exp_pair_logDeriv_solves_gmee hq_eq hu0 hres

/-- The logarithmic primitive `F(t) = log(1 - 2 s A exp(-s ω η t) cos(ω t)) + s ω η t + c`
has derivative `2 ω gmeeHOSol(t) + s ω η` as required by the nonlocal transformation `NL1`. -/
theorem hasDerivAt_gmeeHOAntideriv {s A ω η c t : ℝ} (hs : s ^ 2 = 1)
    (hpos : 0 < 1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t)) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (1 - 2 * s * A * Real.exp (-s * ω * η * τ) * Real.cos (ω * τ)) +
        s * ω * η * τ + c)
      (2 * ω * gmeeHOSol s A ω η t + s * ω * η) t := by
  have hprod : HasDerivAt (fun τ : ℝ ↦ Real.exp (-s * ω * η * τ) * Real.cos (ω * τ))
      (-s * ω * η * Real.exp (-s * ω * η * t) * Real.cos (ω * t) +
        Real.exp (-s * ω * η * t) * (-ω * Real.sin (ω * t))) t :=
    (hasDerivAt_rexp_linear (-s * ω * η) t).mul (hasDerivAt_rcos_linear ω t)
  have hdenom_d : HasDerivAt
      (fun τ : ℝ ↦ 1 - 2 * s * A * Real.exp (-s * ω * η * τ) * Real.cos (ω * τ))
      (2 * ω * A * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) *
        Real.exp (-s * ω * η * t)) t := by
    have hfun : (fun τ : ℝ ↦ 1 - 2 * s * A * Real.exp (-s * ω * η * τ) * Real.cos (ω * τ)) =
        fun τ : ℝ ↦ 1 - (2 * s * A) * (Real.exp (-s * ω * η * τ) * Real.cos (ω * τ)) := by
      funext τ; ring
    rw [hfun]
    refine ((hprod.const_mul (2 * s * A)).const_sub 1).congr_deriv ?_
    calc -(2 * s * A * (-s * ω * η * Real.exp (-s * ω * η * t) * Real.cos (ω * t) +
          Real.exp (-s * ω * η * t) * (-ω * Real.sin (ω * t))))
        = 2 * s ^ 2 * ω * A * η * Real.cos (ω * t) * Real.exp (-s * ω * η * t) +
            2 * ω * A * s * Real.sin (ω * t) * Real.exp (-s * ω * η * t) := by ring
      _ = 2 * ω * A * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) *
            Real.exp (-s * ω * η * t) := by rw [hs]; ring
  refine (((hdenom_d.log hpos.ne').add
    (hasDerivAt_real_mul (s * ω * η) t)).add_const c).congr_deriv ?_
  simp only [gmeeHOSol_apply]
  field_simp [hpos.ne']

/-- Nonlocal transformation `NL1` maps the exact `GMEE1` solution `gmeeHOSol` to the
harmonic oscillator solution `hoSol` with amplitude `C = A exp(c)`. -/
theorem nonlocalTransform_gmeeHOSol_eq_hoSol {s A ω η c t : ℝ}
    (hpos : 0 < 1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t)) :
    nonlocalTransform (gmeeHOSol s A ω η)
      (fun τ : ℝ ↦ Real.log (1 - 2 * s * A * Real.exp (-s * ω * η * τ) * Real.cos (ω * τ)) +
        s * ω * η * τ + c) t =
      hoSol s (A * Real.exp c) ω η t := by
  simp only [nonlocalTransform_apply, gmeeHOSol_apply, hoSol_apply]
  rw [Real.exp_add, Real.exp_add, Real.exp_log hpos]
  have hexp_cancel : Real.exp (-s * ω * η * t) * Real.exp (s * ω * η * t) = 1 := by
    rw [← Real.exp_add]
    have : -s * ω * η * t + s * ω * η * t = 0 := by ring
    rw [this, Real.exp_zero]
  calc A * ((η * Real.cos (ω * t) + s * Real.sin (ω * t)) /
        (1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t))) *
        Real.exp (-s * ω * η * t) *
        ((1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t)) *
          Real.exp (s * ω * η * t) * Real.exp c)
      = (A * Real.exp c) * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) *
          ((1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t)) /
            (1 - 2 * s * A * Real.exp (-s * ω * η * t) * Real.cos (ω * t))) *
          (Real.exp (-s * ω * η * t) * Real.exp (s * ω * η * t)) := by ring
    _ = (A * Real.exp c) * (η * Real.cos (ω * t) + s * Real.sin (ω * t)) := by
        rw [div_self hpos.ne', hexp_cancel, mul_one, mul_one]

/-- Exact solution `hoSol` satisfies the simple harmonic oscillator `HO-eq`. -/
theorem hoSol_solves_ho (s C ω η t : ℝ) :
    hoResidual ω (hoSol s C ω η) t = 0 := by
  have h1 : ∀ τ : ℝ, HasDerivAt (hoSol s C ω η)
      (C * (-ω * η * Real.sin (ω * τ) + s * ω * Real.cos (ω * τ))) τ := fun τ ↦ by
    rw [hoSol_def]
    refine ((((hasDerivAt_rcos_linear ω τ).const_mul η).add
      ((hasDerivAt_rsin_linear ω τ).const_mul s)).const_mul C).congr_deriv ?_
    ring
  have hderiv_eq : deriv (hoSol s C ω η) = fun τ : ℝ ↦
      C * (-ω * η * Real.sin (ω * τ) + s * ω * Real.cos (ω * τ)) :=
    funext fun τ ↦ (h1 τ).deriv
  have h2 : HasDerivAt (deriv (hoSol s C ω η))
      (-ω ^ 2 * C * (η * Real.cos (ω * t) + s * Real.sin (ω * t))) t := by
    rw [hderiv_eq]
    refine ((((hasDerivAt_rsin_linear ω t).const_mul (-ω * η)).add
      ((hasDerivAt_rcos_linear ω t).const_mul (s * ω))).const_mul C).congr_deriv ?_
    ring
  simp only [hoResidual_apply, hoSol_apply, h2.deriv]
  ring

/-! ### Section 2.2: Exact Solutions of `GMEE2` and `DHO-eq` (`GMEE-PDM.tex:270-291`) -/

/-- Characteristic root `β = ω √(η^2 - 1)` satisfies `β^2 = ω^2 (η^2 - 1)` across all damping
regimes (`η < 1`, `η = 1`, `η > 1`). -/
theorem dhoCharRoot_sq (ω η : ℝ) :
    (dhoCharRoot ω η) ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := by
  simp only [dhoCharRoot_apply]
  rw [mul_pow]
  congr 1
  set z : ℂ := (η : ℂ) ^ 2 - 1
  by_cases hz : z = 0
  · simp [hz]
  · simp only [Complex.sqrt]
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log z * (2⁻¹ : ℂ)) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

private lemma gmeeDHOSolComplex_eq_exp_pair (α ζ β C₁ C₂ : ℂ) (τ : ℝ) :
    gmeeDHOSolComplex α ζ β C₁ C₂ τ =
      (1 / α) *
        ((C₂ * (-2 * ζ + β) * Complex.exp ((-2 * ζ + β) * (τ : ℂ)) +
            (-2 * ζ - β) * Complex.exp ((-2 * ζ - β) * (τ : ℂ))) /
          (C₁ + C₂ * Complex.exp ((-2 * ζ + β) * (τ : ℂ)) +
            Complex.exp ((-2 * ζ - β) * (τ : ℂ)))) := by
  let a : ℂ := -2 * ζ + β
  let b : ℂ := -2 * ζ - β
  have he1 : Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (β * (τ : ℂ)) =
      Complex.exp (a * (τ : ℂ)) := by dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (-β * (τ : ℂ)) =
      Complex.exp (b * (τ : ℂ)) := by dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
  simp only [gmeeDHOSolComplex_apply]
  change _ = (1 / α) * ((C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
    (C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))
  rw [← he1, ← he2]
  have hden_eq : C₁ + C₂ * (Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (β * (τ : ℂ))) +
      Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (-β * (τ : ℂ)) =
      C₁ + Complex.exp (-2 * ζ * (τ : ℂ)) *
        (C₂ * Complex.exp (β * (τ : ℂ)) + Complex.exp (-β * (τ : ℂ))) := by ring
  have hnum_eq : -Complex.exp (-2 * ζ * (τ : ℂ)) *
        ((2 * ζ + β) * Complex.exp (-β * (τ : ℂ)) +
          C₂ * (2 * ζ - β) * Complex.exp (β * (τ : ℂ))) =
      C₂ * a * (Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (β * (τ : ℂ))) +
        b * (Complex.exp (-2 * ζ * (τ : ℂ)) * Complex.exp (-β * (τ : ℂ))) := by
    dsimp [a, b]; ring
  rw [hden_eq, ← hnum_eq]; ring

/-- Complex two-parameter function `gmeeDHOSolComplex` solves `GMEE2` whenever
`β^2 = ζ^2 - ω^2`, `α ≠ 0`, and its denominator is nonzero at `t`. -/
theorem gmeeDHOSolComplex_solves_gmeeDHOComplex {α ω ζ β C₁ C₂ : ℂ} {t : ℝ}
    (hβ : β ^ 2 = ζ ^ 2 - ω ^ 2) (hα : α ≠ 0)
    (hden : C₁ + Complex.exp (-2 * ζ * (t : ℂ)) *
      (C₂ * Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))) ≠ 0) :
    gmeeDHOComplexResidual α ω ζ (gmeeDHOSolComplex α ζ β C₁ C₂) t = 0 := by
  let a : ℂ := -2 * ζ + β
  let b : ℂ := -2 * ζ - β
  have he1 : Complex.exp (-2 * ζ * (t : ℂ)) * Complex.exp (β * (t : ℂ)) =
      Complex.exp (a * (t : ℂ)) := by dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-2 * ζ * (t : ℂ)) * Complex.exp (-β * (t : ℂ)) =
      Complex.exp (b * (t : ℂ)) := by dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
  have hu0 : C₁ + C₂ * Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0 := by
    rw [← he1, ← he2]; convert hden using 1; ring
  have ha : a ^ 3 + (4 * ζ) * a ^ 2 + (3 * ζ ^ 2 + ω ^ 2) * a = 0 := by
    dsimp [a]
    calc (-2 * ζ + β) ^ 3 + 4 * ζ * (-2 * ζ + β) ^ 2 + (3 * ζ ^ 2 + ω ^ 2) * (-2 * ζ + β)
        = (-2 * ζ + β) * (β ^ 2 - (ζ ^ 2 - ω ^ 2)) := by ring
      _ = 0 := by rw [hβ]; ring
  have hb : b ^ 3 + (4 * ζ) * b ^ 2 + (3 * ζ ^ 2 + ω ^ 2) * b = 0 := by
    dsimp [b]
    calc (-2 * ζ - β) ^ 3 + 4 * ζ * (-2 * ζ - β) ^ 2 + (3 * ζ ^ 2 + ω ^ 2) * (-2 * ζ - β)
        = (-2 * ζ - β) * (β ^ 2 - (ζ ^ 2 - ω ^ 2)) := by ring
      _ = 0 := by rw [hβ]; ring
  have hq : gmeeDHOSolComplex α ζ β C₁ C₂ = fun τ : ℝ ↦
      (1 / α) * ((C₂ * a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
        (C₁ + C₂ * Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ)))) :=
    funext (gmeeDHOSolComplex_eq_exp_pair α ζ β C₁ C₂)
  rw [hq, gmeeDHOComplexResidual_apply]
  have hres := exp_pair_logDeriv_solves_gmeeComplex hα hu0 ha hb
  rw [gmeeComplexResidual_apply] at hres
  exact hres

/-- Parameter specialization `C₂ = 1`, `α = ζ = ω η`, `β = dhoCharRoot ω η`, `C₁ = -2 / A`
reduces `gmeeDHOSolComplex` to `gmeeDHOSolComplexMod`. -/
theorem gmeeDHOSolComplex_spec_eq_gmeeDHOSolComplexMod {A ω η : ℝ}
    (hω : ω ≠ 0) (hη : η ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    gmeeDHOSolComplex ((ω : ℂ) * (η : ℂ)) ((ω : ℂ) * (η : ℂ))
      (dhoCharRoot ω η) (-2 / (A : ℂ)) 1 t =
      gmeeDHOSolComplexMod A ω η t := by
  have hζC : (ω : ℂ) * (η : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) (Complex.ofReal_ne_zero.mpr hη)
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  set β : ℂ := dhoCharRoot ω η
  set ζ : ℂ := (ω : ℂ) * (η : ℂ)
  have hcosh : Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ)) =
      2 * Complex.cosh (β * (t : ℂ)) := by simp only [Complex.cosh, neg_mul]; ring
  have hsinh : Complex.exp (β * (t : ℂ)) - Complex.exp (-β * (t : ℂ)) =
      2 * Complex.sinh (β * (t : ℂ)) := by simp only [Complex.sinh, neg_mul]; ring
  have hexp : Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) =
      Complex.exp (-2 * ζ * (t : ℂ)) := by dsimp [ζ]; congr 1; ring
  simp only [gmeeDHOSolComplex_apply, gmeeDHOSolComplexMod_apply, one_mul]
  have hnum : (2 * ζ + β) * Complex.exp (-β * (t : ℂ)) +
      (2 * ζ - β) * Complex.exp (β * (t : ℂ)) =
      2 * ζ * (2 * Complex.cosh (β * (t : ℂ)) - (β / ζ) * Complex.sinh (β * (t : ℂ))) := by
    calc (2 * ζ + β) * Complex.exp (-β * (t : ℂ)) + (2 * ζ - β) * Complex.exp (β * (t : ℂ))
        = 2 * ζ * (Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))) -
          β * (Complex.exp (β * (t : ℂ)) - Complex.exp (-β * (t : ℂ))) := by ring
      _ = 2 * ζ * (2 * Complex.cosh (β * (t : ℂ))) -
          β * (2 * Complex.sinh (β * (t : ℂ))) := by rw [hcosh, hsinh]
      _ = 2 * ζ * (2 * Complex.cosh (β * (t : ℂ)) - (β / ζ) * Complex.sinh (β * (t : ℂ))) := by
          field_simp [hζC]
  have hden : -2 / (A : ℂ) + Complex.exp (-2 * ζ * (t : ℂ)) *
      (Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))) =
      (-2 / (A : ℂ)) * (1 - (A : ℂ) * Complex.exp (-2 * ζ * (t : ℂ)) *
        Complex.cosh (β * (t : ℂ))) := by
    rw [hcosh]; field_simp [hAC]; ring
  rw [hnum, hden, hexp]
  field_simp [hζC, hAC]
  dsimp [β, ζ]; ring

private lemma star_dhoRatio_csinh (ω η t : ℝ) :
    starRingEnd ℂ ((dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
      Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ)) := by
  have heq : (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
      Complex.sinh (dhoCharRoot ω η * (t : ℂ)) =
      (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) /
        ((ω : ℂ) * (η : ℂ)) := by ring
  rw [heq, map_div₀, star_mul_csinh_dhoCharRoot, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

/-- `gmeeDHOSolComplexMod` is purely real (`im = 0`) for all real `A, ω, η, t`, uniformly
covering under-damped (`η < 1`), critical (`η = 1`), and over-damped (`η > 1`) regimes. -/
theorem gmeeDHOSolComplexMod_im_eq_zero (A ω η t : ℝ) :
    (gmeeDHOSolComplexMod A ω η t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hsinh := star_dhoRatio_csinh ω η t
  simp only [gmeeDHOSolComplexMod_apply, map_mul, map_div₀, map_sub, map_ofNat, map_one, map_neg,
    Complex.conj_ofReal, star_cexp, star_ccosh_dhoCharRoot]
  have hdiv : (starRingEnd ℂ (dhoCharRoot ω η) / ((ω : ℂ) * (η : ℂ))) *
      starRingEnd ℂ (Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      starRingEnd ℂ ((dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
  rw [hdiv, hsinh]

/-- `dhoPlusSolComplex` is purely real (`im = 0`) for all real `A, ω, η, t`, uniformly
covering under-damped (`η < 1`), critical (`η = 1`), and over-damped (`η > 1`) regimes. -/
theorem dhoPlusSolComplex_im_eq_zero (A ω η t : ℝ) :
    (dhoPlusSolComplex A ω η t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have hsinh := star_dhoRatio_csinh ω η t
  simp only [dhoPlusSolComplex_apply, map_mul, map_div₀, map_sub, map_ofNat, map_neg,
    Complex.conj_ofReal, star_cexp, star_ccosh_dhoCharRoot]
  have hdiv : (starRingEnd ℂ (dhoCharRoot ω η) / ((ω : ℂ) * (η : ℂ))) *
      starRingEnd ℂ (Complex.sinh (dhoCharRoot ω η * (t : ℂ))) =
      starRingEnd ℂ ((dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
        Complex.sinh (dhoCharRoot ω η * (t : ℂ))) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
  rw [hdiv, hsinh]

/-- Real exact solution `gmeeDHOSol` solves `GMEE2` whenever `ω ≠ 0`, `η ≠ 0`, and its
denominator is nonzero at `t`. -/
theorem gmeeDHOSol_solves_gmeeDHO {A ω η t : ℝ}
    (hω : ω ≠ 0) (hη : η ≠ 0)
    (hden : 1 - (A : ℂ) * Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
      Complex.cosh (dhoCharRoot ω η * (t : ℂ)) ≠ 0) :
    gmeeDHOResidual (ω * η) ω (ω * η) (gmeeDHOSol A ω η) t = 0 := by
  by_cases hA : A = 0
  · subst hA
    have hzero : gmeeDHOSol 0 ω η = fun _ : ℝ ↦ 0 := by
      funext τ; simp [gmeeDHOSol_apply, gmeeDHOSolComplexMod_apply]
    rw [hzero]; simp [gmeeDHOResidual_apply]
  · let β : ℂ := dhoCharRoot ω η
    let ζ : ℂ := (ω : ℂ) * (η : ℂ)
    let a : ℂ := -2 * ζ + β
    let b : ℂ := -2 * ζ - β
    have hβ_sq : β ^ 2 = ζ ^ 2 - (ω : ℂ) ^ 2 := by
      have hsq := dhoCharRoot_sq ω η
      change β ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) at hsq
      rw [hsq]; dsimp [ζ]; ring
    have hζ_ne : ζ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) (Complex.ofReal_ne_zero.mpr hη)
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
    have hdenC2 : -2 / (A : ℂ) + Complex.exp (-2 * ζ * (t : ℂ)) *
        (1 * Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ))) ≠ 0 := by
      have hcosh : Complex.exp (β * (t : ℂ)) + Complex.exp (-β * (t : ℂ)) =
          2 * Complex.cosh (β * (t : ℂ)) := by simp only [Complex.cosh, neg_mul]; ring
      have hexp : Complex.exp (-2 * ζ * (t : ℂ)) =
          Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) := by dsimp [ζ]; congr 1; ring
      rw [one_mul, hcosh, hexp]
      have hfac : -2 / (A : ℂ) +
          Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) * (2 * Complex.cosh (β * (t : ℂ))) =
          (-2 / (A : ℂ)) * (1 - (A : ℂ) * Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
            Complex.cosh (dhoCharRoot ω η * (t : ℂ))) := by
        dsimp [β]; field_simp [hAC]; ring
      rw [hfac]; exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hAC) hden
    have hu0 : -2 / (A : ℂ) + Complex.exp (a * (t : ℂ)) + Complex.exp (b * (t : ℂ)) ≠ 0 := by
      have he1 : Complex.exp (a * (t : ℂ)) =
          Complex.exp (-2 * ζ * (t : ℂ)) * Complex.exp (β * (t : ℂ)) := by
        dsimp [a]; rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (b * (t : ℂ)) =
          Complex.exp (-2 * ζ * (t : ℂ)) * Complex.exp (-β * (t : ℂ)) := by
        dsimp [b]; rw [← Complex.exp_add]; congr 1; ring
      rw [he1, he2]; convert hdenC2 using 1; ring
    have hfun : (fun τ : ℝ ↦ (1 / ((ω * η : ℝ) : ℂ)) *
        ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
          (-2 / (A : ℂ) + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))) =
        gmeeDHOSolComplex ζ ζ β (-2 / (A : ℂ)) 1 := by
      funext τ
      rw [gmeeDHOSolComplex_eq_exp_pair ζ ζ β (-2 / (A : ℂ)) 1 τ]
      dsimp [a, b, ζ]; push_cast; ring
    have hq_eq : ∀ τ : ℝ, (gmeeDHOSol A ω η τ : ℂ) =
        (1 / ((ω * η : ℝ) : ℂ)) *
          ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
            (-2 / (A : ℂ) + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ)))) :=
      fun τ ↦ by
        rw [congrFun hfun τ, gmeeDHOSol_apply,
          ← complex_eq_ofReal_re (gmeeDHOSolComplexMod_im_eq_zero A ω η τ),
          gmeeDHOSolComplex_spec_eq_gmeeDHOSolComplexMod hω hη hA τ]
    have hresC := gmeeDHOSolComplex_solves_gmeeDHOComplex hβ_sq hζ_ne hdenC2
    have hres : gmeeComplexResidual ((ω * η : ℝ) : ℂ) ((4 * (ω * η) : ℝ) : ℂ)
        ((3 * (ω * η) ^ 2 + ω ^ 2 : ℝ) : ℂ)
        (fun τ : ℝ ↦ (1 / ((ω * η : ℝ) : ℂ)) *
          ((a * Complex.exp (a * (τ : ℂ)) + b * Complex.exp (b * (τ : ℂ))) /
            (-2 / (A : ℂ) + Complex.exp (a * (τ : ℂ)) + Complex.exp (b * (τ : ℂ))))) t = 0 := by
      rw [hfun]
      convert hresC using 1
      simp only [gmeeComplexResidual_apply, gmeeDHOComplexResidual_apply, ζ]
      push_cast; ring
    simpa [gmeeDHOResidual_apply, gmeeResidual_apply] using
      real_exp_pair_logDeriv_solves_gmee hq_eq hu0 hres

private lemma gmeeDHOSol_eq_re_ratio (A ω η t : ℝ) :
    gmeeDHOSol A ω η t =
      A * ((2 * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re -
        (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re / (ω * η)) /
        (1 - A * Real.exp (-2 * ω * η * t) *
          (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re)) *
        Real.exp (-2 * ω * η * t) := by
  have hc_eq := complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_ccosh_dhoCharRoot ω η t))
  have hs_eq := complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_mul_csinh_dhoCharRoot ω η t))
  have hsub : (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
      Complex.sinh (dhoCharRoot ω η * (t : ℂ)) =
      (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) / ((ω * η : ℝ) : ℂ) := by
    push_cast; ring
  have hexp : Complex.exp (-2 * (ω : ℂ) * (η : ℂ) * (t : ℂ)) =
      (Real.exp (-2 * ω * η * t) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  simp only [gmeeDHOSol_apply, gmeeDHOSolComplexMod_apply]
  rw [hsub, hc_eq, hs_eq, hexp]
  norm_cast

/-- The logarithmic primitive `F(t) = log(1 - A exp(-2 ω η t) Re(cosh(β t))) + ω η t + c`
has derivative `ω η gmeeDHOSol(t) + ω η` as required by the nonlocal transformation `U-DHO`. -/
theorem hasDerivAt_gmeeDHOAntideriv {A ω η c t : ℝ} (hω : ω ≠ 0) (hη : η ≠ 0)
    (hpos : 0 < 1 - A * Real.exp (-2 * ω * η * t) *
      (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re) :
    HasDerivAt
      (fun τ : ℝ ↦ Real.log (1 - A * Real.exp (-2 * ω * η * τ) *
        (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) + ω * η * τ + c)
      (ω * η * gmeeDHOSol A ω η t + ω * η) t := by
  have hcosh_d : HasDerivAt
      (fun r : ℝ ↦ (Complex.cosh (dhoCharRoot ω η * (r : ℂ))).re)
      (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re t :=
    hasDerivAt_reCLM_comp (hasDerivAt_ccosh_linear (dhoCharRoot ω η) t)
  have hprod : HasDerivAt
      (fun τ : ℝ ↦ Real.exp (-2 * ω * η * τ) * (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re)
      (-2 * ω * η * Real.exp (-2 * ω * η * t) * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re +
        Real.exp (-2 * ω * η * t) *
          (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re) t :=
    (hasDerivAt_rexp_linear (-2 * ω * η) t).mul hcosh_d
  have hdenom_d : HasDerivAt
      (fun τ : ℝ ↦ 1 - A * Real.exp (-2 * ω * η * τ) *
        (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re)
      (-A * (-2 * ω * η * Real.exp (-2 * ω * η * t) *
        (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re +
        Real.exp (-2 * ω * η * t) *
          (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re)) t := by
    have hfun : (fun τ : ℝ ↦ 1 - A * Real.exp (-2 * ω * η * τ) *
        (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) =
        fun τ : ℝ ↦ 1 - A * (Real.exp (-2 * ω * η * τ) *
          (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) := by funext τ; ring
    rw [hfun]
    refine ((hprod.const_mul A).const_sub 1).congr_deriv ?_
    ring
  refine (((hdenom_d.log hpos.ne').add (hasDerivAt_real_mul (ω * η) t)).add_const c).congr_deriv ?_
  rw [gmeeDHOSol_eq_re_ratio]
  have hωη : ω * η ≠ 0 := mul_ne_zero hω hη
  field_simp [hpos.ne', hωη]
  ring

/-- Nonlocal transformation `U-DHO` maps the exact `GMEE2` solution `gmeeDHOSol` to
the damped harmonic oscillator solution `dhoPlusSol` with amplitude `A exp(c)`. -/
theorem nonlocalTransform_gmeeDHOSol_eq_dhoPlusSol {A ω η c t : ℝ}
    (hpos : 0 < 1 - A * Real.exp (-2 * ω * η * t) *
      (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re) :
    nonlocalTransform (gmeeDHOSol A ω η)
      (fun τ : ℝ ↦ Real.log (1 - A * Real.exp (-2 * ω * η * τ) *
        (Complex.cosh (dhoCharRoot ω η * (τ : ℂ))).re) + ω * η * τ + c) t =
      dhoPlusSol (A * Real.exp c) ω η t := by
  have hc_eq := complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_ccosh_dhoCharRoot ω η t))
  have hs_eq := complex_eq_ofReal_re (Complex.conj_eq_iff_im.mp (star_mul_csinh_dhoCharRoot ω η t))
  have hsub : (dhoCharRoot ω η / ((ω : ℂ) * (η : ℂ))) *
      Complex.sinh (dhoCharRoot ω η * (t : ℂ)) =
      (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) / ((ω * η : ℝ) : ℂ) := by
    push_cast; ring
  have hexp1 : Complex.exp (-(ω : ℂ) * (η : ℂ) * (t : ℂ)) =
      (Real.exp (-ω * η * t) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hdho_re : dhoPlusSol (A * Real.exp c) ω η t =
      (A * Real.exp c) * (2 * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re -
        (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re / (ω * η)) *
        Real.exp (-ω * η * t) := by
    simp only [dhoPlusSol_apply, dhoPlusSolComplex_apply]
    rw [hsub, hc_eq, hs_eq, hexp1]
    norm_cast
  simp only [nonlocalTransform_apply]
  rw [Real.exp_add, Real.exp_add, Real.exp_log hpos, gmeeDHOSol_eq_re_ratio, hdho_re]
  have hexp_cancel : Real.exp (-2 * ω * η * t) * Real.exp (ω * η * t) =
      Real.exp (-ω * η * t) := by
    rw [← Real.exp_add]; congr 1; ring
  set W : ℝ := 2 * (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re -
    (dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))).re / (ω * η)
  set D : ℝ := 1 - A * Real.exp (-2 * ω * η * t) *
    (Complex.cosh (dhoCharRoot ω η * (t : ℂ))).re
  calc A * (W / D) * Real.exp (-2 * ω * η * t) * (D * Real.exp (ω * η * t) * Real.exp c)
      = (A * Real.exp c) * W * (D / D) *
          (Real.exp (-2 * ω * η * t) * Real.exp (ω * η * t)) := by ring
    _ = (A * Real.exp c) * W * Real.exp (-ω * η * t) := by
        rw [div_self hpos.ne', hexp_cancel, mul_one]

/-- Exact solution `dhoPlusSol` satisfies the damped harmonic oscillator `DHO-eq`
across all damping regimes. -/
theorem dhoPlusSol_solves_dhoPlus (A ω η t : ℝ) :
    dhoPlusResidual (ω * η) ω (dhoPlusSol A ω η) t = 0 := by
  let β : ℂ := dhoCharRoot ω η
  let ζ : ℂ := (ω : ℂ) * (η : ℂ)
  let c₁ : ℂ := 2 * (A : ℂ)
  let c₂ : ℂ := -(A : ℂ) * (β / ζ)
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
  have hw_fun : (fun r : ℝ ↦ (w r).re) = dhoPlusSol A ω η := by
    funext τ; simp only [dhoPlusSol_apply, dhoPlusSolComplex_apply, w, c₁, c₂]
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

end Papers.arxiv_2109_12059
