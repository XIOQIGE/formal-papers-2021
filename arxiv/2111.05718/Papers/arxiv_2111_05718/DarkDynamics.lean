module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.DarkReduction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dark Soliton Profiles, Sign Classification, and Hyperbolic Tangent Form

This module formalizes the first half of Section 4.2 of Chen and Feng (`arXiv:2111.05718v1`):
1. One-dark and anti-dark soliton reparameterization, tau functions, `|u|^2` and `|v|^2` profiles,
   and sign classification (`\label{dark-reparemeterrize01}`--`\label{dark-reparemeterrize02}`,
   `MTDarkBright20211108.tex:1029-1064`).
2. Hyperbolic tangent representation and asymptotic phase shifts `2 φ₁` and `4 φ₀ + 2 φ₂`
   (`MTDarkBright20211108.tex:1066-1084`).

The remaining Section 4.2 results (grayness repair, amplitude-velocity relations and `α`-factor
repairs, black solitons, algebraic dark soliton limit, and two-dark solitons) are formalized in
`DarkDynamicsAdvanced.lean` and `DarkAlgebraicAndTwoSoliton.lean`.

## Main declarations

* `Papers.arxiv_2111_05718.darkVelocity`, `Papers.arxiv_2111_05718.darkEta`,
  `Papers.arxiv_2111_05718.darkTheta`, `Papers.arxiv_2111_05718.darkDeltaPrime`
* `Papers.arxiv_2111_05718.multiDarkXi_reparametrize`, `Papers.arxiv_2111_05718.darkOneF_eq`,
  `Papers.arxiv_2111_05718.darkOneG_eq`, `Papers.arxiv_2111_05718.darkOneH_eq`,
  `Papers.arxiv_2111_05718.darkOneF_ne_zero`
* `Papers.arxiv_2111_05718.darkOne_normSq_u`, `Papers.arxiv_2111_05718.darkOne_normSq_v`,
  `Papers.arxiv_2111_05718.darkOne_sign_classification`
* `Papers.arxiv_2111_05718.darkTanhParams_spec`, `Papers.arxiv_2111_05718.darkOne_tanh_u`,
  `Papers.arxiv_2111_05718.darkOne_tanh_v`, `Papers.arxiv_2111_05718.darkOne_asymptotics`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Lines 1029--1053 -> `multiDarkXi_reparametrize`, `darkOneF_eq`, `darkOneG_eq`, `darkOneH_eq`
  - Lines 1054--1064 -> `darkOne_normSq_u`, `darkOne_normSq_v`, `darkOne_sign_classification`
  - Lines 1066--1082 -> `darkTanhParams_spec`, `darkOne_tanh_u`, `darkOne_tanh_v`,
    `darkOne_asymptotics`

## Formalization notes

* Line 1063: minor prose typo writing "background `ρ₁`" instead of "`ρ₂`" for the `v` component.
  See `Papers/arxiv_2111_05718/README.md` and `DarkDynamicsAdvanced.lean` for Section 4.2 notes.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix Filter
open scoped Asymptotics Topology

/-! ### 1. One-dark/anti-dark soliton profiles and sign classification -/

/-- Dark-soliton velocity `κ = α^2 ρ₁^2 (1 + σ ρ₁ ρ₂) / (ρ₂^2 (a^2 + b^2))`. -/
@[expose] noncomputable def darkVelocity (σ ρ₁ ρ₂ α a b : ℝ) : ℝ :=
  α ^ 2 * ρ₁ ^ 2 * (1 + σ * ρ₁ * ρ₂) / (ρ₂ ^ 2 * (a ^ 2 + b ^ 2))

@[simp]
theorem darkVelocity_apply (σ ρ₁ ρ₂ α a b : ℝ) :
    darkVelocity σ ρ₁ ρ₂ α a b =
      α ^ 2 * ρ₁ ^ 2 * (1 + σ * ρ₁ * ρ₂) / (ρ₂ ^ 2 * (a ^ 2 + b ^ 2)) := rfl

/-- Real envelope phase `η = (ρ₂ / (α ρ₁)) a (x - κ t) + η₀`. -/
@[expose] noncomputable def darkEta (σ ρ₁ ρ₂ α a b η₀ x t : ℝ) : ℝ :=
  (ρ₂ / (α * ρ₁)) * a * (x - darkVelocity σ ρ₁ ρ₂ α a b * t) + η₀

@[simp]
theorem darkEta_apply (σ ρ₁ ρ₂ α a b η₀ x t : ℝ) :
    darkEta σ ρ₁ ρ₂ α a b η₀ x t =
      (ρ₂ / (α * ρ₁)) * a * (x - darkVelocity σ ρ₁ ρ₂ α a b * t) + η₀ := rfl

/-- Imaginary phase `θ = (ρ₂ / (α ρ₁)) b (x + κ t) + θ₀`. -/
@[expose] noncomputable def darkTheta (σ ρ₁ ρ₂ α a b θ₀ x t : ℝ) : ℝ :=
  (ρ₂ / (α * ρ₁)) * b * (x + darkVelocity σ ρ₁ ρ₂ α a b * t) + θ₀

@[simp]
theorem darkTheta_apply (σ ρ₁ ρ₂ α a b θ₀ x t : ℝ) :
    darkTheta σ ρ₁ ρ₂ α a b θ₀ x t =
      (ρ₂ / (α * ρ₁)) * b * (x + darkVelocity σ ρ₁ ρ₂ α a b * t) + θ₀ := rfl

/-- Shift constant `δ' = (1 / 4) log ((a₁^2 + b₁^2) / (4 a₁^2))`. -/
@[expose] noncomputable def darkDeltaPrime (a₁ b₁ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2))

@[simp]
theorem darkDeltaPrime_apply (a₁ b₁ : ℝ) :
    darkDeltaPrime a₁ b₁ = (1 / 4 : ℝ) * Real.log ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) := rfl

/-- Real/imaginary decomposition `ξ = η + i θ` of `multiDarkXi`
(`MTDarkBright20211108.tex:1035-1042`). -/
theorem multiDarkXi_reparametrize {σ ρ₁ ρ₂ α a b : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (η₀ θ₀ x t : ℝ) :
    multiDarkXi σ ρ₁ ρ₂ α ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t =
      (darkEta σ ρ₁ ρ₂ α a b η₀ x t : ℂ) + I * (darkTheta σ ρ₁ ρ₂ α a b θ₀ x t : ℂ) := by
  have hp : (a : ℂ) + I * (b : ℂ) ≠ 0 := by
    intro h
    have hre : a = 0 := by simpa using congrArg Complex.re h
    have him : b = 0 := by simpa using congrArg Complex.im h
    exact hab (by rw [hre, him]; norm_num)
  have hinv : 1 / ((a : ℂ) + I * (b : ℂ)) =
      ((a : ℂ) - I * (b : ℂ)) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    have habc : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hab
    field_simp
    push_cast
    rw [show ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ)) =
        (a : ℂ) ^ 2 - I ^ 2 * (b : ℂ) ^ 2 by ring, I_sq]
    ring
  simp only [multiDarkXi_apply, darkEta_apply, darkTheta_apply, darkVelocity_apply]
  have hp' : (t : ℂ) / ((a : ℂ) + I * (b : ℂ)) =
      (t : ℂ) * ((a : ℂ) - I * (b : ℂ)) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_mul_one_div, hinv]; ring
  rw [hp']
  have habc : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hab
  have hρ₁c : (ρ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₁
  have hρ₂c : (ρ₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ₂
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα
  push_cast
  field_simp
  ring

/-- `ξ + ξ^* = 2 η` for `p = a + i b` and `ξ₀ = η₀ + i θ₀`. -/
theorem multiDarkXi_add_star {σ ρ₁ ρ₂ α a b : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (η₀ θ₀ x t : ℝ) :
    multiDarkXi σ ρ₁ ρ₂ α ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t +
      star (multiDarkXi σ ρ₁ ρ₂ α ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t) =
      ((2 * darkEta σ ρ₁ ρ₂ α a b η₀ x t : ℝ) : ℂ) := by
  rw [multiDarkXi_reparametrize hρ₁ hρ₂ hα hab]
  change _ + (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  push_cast; ring

/-- `N = 1` tau function `f` expansion (`MTDarkBright20211108.tex:1047`). -/
theorem darkOneF_eq (σ ρ₁ ρ₂ α : ℝ) (p₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + (I * p₁ / (p₁ + star p₁)) *
        Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t +
          star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t)) := by
  rw [multiDarkF_def, Matrix.det_unique]
  simp [Matrix.of_apply]

/-- `N = 1` tau function `g` expansion (`MTDarkBright20211108.tex:1049`). -/
theorem darkOneG_eq (σ ρ₁ ρ₂ α : ℝ) (p₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiDarkG 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + (I * star p₁ / (p₁ + star p₁)) * ((p₁ - I * (α : ℂ)) / (star p₁ + I * (α : ℂ))) *
        Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t +
          star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t)) := by
  rw [multiDarkG_def, Matrix.det_unique]
  simp only [Matrix.of_apply, Fin.default_eq_zero, ↓reduceIte]
  ring

/-- `N = 1` tau function `h` expansion (`MTDarkBright20211108.tex:1052`). -/
theorem darkOneH_eq (σ ρ₁ ρ₂ α : ℝ) (p₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiDarkH 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + (I * star p₁ / (p₁ + star p₁)) *
        ((p₁ - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
          (star p₁ + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) *
        Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t +
          star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t)) := by
  rw [multiDarkH_def, Matrix.det_unique]
  simp only [Matrix.of_apply, Fin.default_eq_zero, ↓reduceIte]
  ring

private lemma real_add_star_of_im (a b : ℝ) :
    ((a : ℂ) + I * (b : ℂ)) + star ((a : ℂ) + I * (b : ℂ)) = 2 * (a : ℂ) := by
  change _ + (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

private lemma star_of_re_im (a b : ℝ) :
    star ((a : ℂ) + I * (b : ℂ)) = (a : ℂ) - I * (b : ℂ) := by
  change (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

private lemma normSq_multiDarkPhase (σ ρ₁ ρ₂ x t : ℝ) :
    Complex.normSq (multiDarkPhase σ ρ₁ ρ₂ x t) = 1 := by
  have hnorm : ‖Complex.exp (I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
      (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)))‖ = 1 := by
    rw [show I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
        (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)) =
        (((1 + σ * ρ₁ * ρ₂) * ((ρ₂ / ρ₁) * x + (ρ₁ / ρ₂) * t) : ℝ) : ℂ) * I by
          push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [multiDarkPhase_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]

/-- For `a₁ ≠ 0`, the `1`-dark tau function `f` never vanishes on `ℝ × ℝ`. -/
theorem darkOneF_ne_zero (σ ρ₁ ρ₂ α : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ)
    (ξ₁₀ : ℂ) (x t : ℝ) :
    multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)) (fun _ ↦ ξ₁₀) x t ≠ 0 := by
  rw [darkOneF_eq, real_add_star_of_im]
  let ξ := multiDarkXi σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ)) ξ₁₀ x t
  have hexp : Complex.exp (ξ + star ξ) = ((Real.exp (2 * ξ.re) : ℝ) : ℂ) := by
    change Complex.exp (ξ + (starRingEnd ℂ) ξ) = _
    rw [Complex.add_conj, Complex.ofReal_exp]
  intro h
  rw [hexp] at h
  have him := congrArg Complex.im h
  have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
  have hcoef : I * ((a₁ : ℂ) + I * (b₁ : ℂ)) / (2 * (a₁ : ℂ)) =
      ((-b₁ / (2 * a₁) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [hcoef] at him
  simp only [add_im, one_im, zero_add, zero_im, mul_im, ofReal_im, mul_zero, add_zero,
    ofReal_re, I_im, mul_one, I_re] at him
  linarith [Real.exp_pos (2 * ξ.re)]

private lemma darkOne_normSq_num (a₁ b₁ γ E : ℝ) (ha₁ : a₁ ≠ 0) :
    Complex.normSq (1 + (I * star ((a₁ : ℂ) + I * (b₁ : ℂ)) / (2 * (a₁ : ℂ))) *
      ((((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (γ : ℂ)) /
        (star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (γ : ℂ))) * (E : ℂ)) =
      1 + (-b₁ / a₁ + 2 * γ * a₁ / (a₁ ^ 2 + (b₁ - γ) ^ 2)) * E +
        ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) * E ^ 2 := by
  have hDpos : 0 < a₁ ^ 2 + (b₁ - γ) ^ 2 := by positivity
  have hsp : star ((a₁ : ℂ) + I * (b₁ : ℂ)) = (a₁ : ℂ) - I * (b₁ : ℂ) := star_of_re_im a₁ b₁
  let z₁ : ℂ := ((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (γ : ℂ)
  let z₂ : ℂ := star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (γ : ℂ)
  have hz₁_eq : z₁ = (a₁ : ℂ) + I * ((b₁ - γ : ℝ) : ℂ) := by dsimp [z₁]; push_cast; ring
  have hz₂_eq : z₂ = star z₁ := by
    dsimp only [z₁, z₂]
    simp only [Complex.star_def, map_sub, map_add, map_mul, conj_ofReal, conj_I]
    ring
  have hz₁_ne : z₁ ≠ 0 := fun h ↦
    ha₁ (by simpa [hz₁_eq] using congrArg Complex.re h)
  let C : ℂ := (I * star ((a₁ : ℂ) + I * (b₁ : ℂ)) / (2 * (a₁ : ℂ))) * (z₁ / z₂)
  have hC_eq : C =
    ((b₁ + I * (a₁ : ℂ)) * z₁ ^ 2) / ((2 * a₁ * (a₁ ^ 2 + (b₁ - γ) ^ 2) : ℝ) : ℂ) := by
    dsimp only [C]
    have hmul : z₁ * z₂ = ((a₁ ^ 2 + (b₁ - γ) ^ 2 : ℝ) : ℂ) := by
      rw [hz₂_eq, mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp [hz₁_eq, Complex.normSq_apply, sq]
    have hnum1 : I * star ((a₁ : ℂ) + I * (b₁ : ℂ)) = (b₁ : ℂ) + I * (a₁ : ℂ) := by
      rw [hsp]
      calc I * ((a₁ : ℂ) - I * (b₁ : ℂ)) = -(I ^ 2) * (b₁ : ℂ) + I * (a₁ : ℂ) := by ring
        _ = _ := by rw [I_sq]; ring
    have hz₂_ne : z₂ ≠ 0 := by rw [hz₂_eq]; exact star_ne_zero.mpr hz₁_ne
    have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
    have hden_c : ((2 * a₁ * (a₁ ^ 2 + (b₁ - γ) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by positivity)
    rw [hnum1, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha₁c) hz₂_ne) hden_c]
    calc ((b₁ : ℂ) + I * (a₁ : ℂ)) * z₁ * ((2 * a₁ * (a₁ ^ 2 + (b₁ - γ) ^ 2) : ℝ) : ℂ)
        = ((b₁ : ℂ) + I * (a₁ : ℂ)) * z₁ * (2 * (a₁ : ℂ) * (z₁ * z₂)) := by
            rw [hmul]; push_cast; ring
      _ = ((b₁ : ℂ) + I * (a₁ : ℂ)) * z₁ ^ 2 * (2 * (a₁ : ℂ) * z₂) := by ring
  have hCre : C.re = (-b₁ / a₁ + 2 * γ * a₁ / (a₁ ^ 2 + (b₁ - γ) ^ 2)) / 2 := by
    rw [hC_eq, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero,
      Complex.normSq_ofReal]
    have hden_ne : (2 * a₁ * (a₁ ^ 2 + (b₁ - γ) ^ 2) : ℝ) ≠ 0 := by positivity
    have hre : ((b₁ + I * (a₁ : ℂ)) * z₁ ^ 2).re =
        b₁ * (a₁ ^ 2 - (b₁ - γ) ^ 2) - 2 * a₁ ^ 2 * (b₁ - γ) := by
      rw [hz₁_eq]
      have hzsq : ((a₁ : ℂ) + I * ((b₁ - γ : ℝ) : ℂ)) ^ 2 =
          ((a₁ ^ 2 - (b₁ - γ) ^ 2 : ℝ) : ℂ) + I * ((2 * a₁ * (b₁ - γ) : ℝ) : ℂ) := by
        push_cast; linear_combination (b₁ - γ : ℂ) ^ 2 * I_sq
      have hprod : ((b₁ : ℂ) + I * (a₁ : ℂ)) *
          (((a₁ ^ 2 - (b₁ - γ) ^ 2 : ℝ) : ℂ) + I * ((2 * a₁ * (b₁ - γ) : ℝ) : ℂ)) =
          ((b₁ * (a₁ ^ 2 - (b₁ - γ) ^ 2) - 2 * a₁ ^ 2 * (b₁ - γ) : ℝ) : ℂ) +
          I * ((a₁ * (a₁ ^ 2 - (b₁ - γ) ^ 2) + 2 * a₁ * b₁ * (b₁ - γ) : ℝ) : ℂ) := by
        push_cast; linear_combination (2 * a₁ ^ 2 * (b₁ - γ) : ℂ) * I_sq
      rw [hzsq, hprod, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [hre]
    field_simp
    ring
  have hCns : Complex.normSq C = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) := by
    dsimp only [C]
    rw [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_div,
      Complex.normSq_I, one_mul, hsp, hz₂_eq, Complex.star_def, Complex.normSq_conj,
      div_self (Complex.normSq_pos.mpr hz₁_ne).ne', mul_one]
    simp [Complex.normSq_apply, sq]
    ring
  change Complex.normSq (1 + C * (E : ℂ)) = _
  rw [Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
    show (1 * (starRingEnd ℂ) (C * (E : ℂ))).re = C.re * E by
      simp [Complex.mul_re, conj_ofReal],
    hCre, hCns]
  ring

private lemma darkOne_den_factor (a₁ b₁ η₁ δ' : ℝ) (ha₁ : a₁ ≠ 0)
    (hδ' : Real.exp (4 * δ') = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) :
    let E := Real.exp (2 * η₁)
    1 - (b₁ / a₁) * E + ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) * E ^ 2 =
      2 * E * Real.exp (2 * δ') *
        (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ∧
    0 < 2 * E * Real.exp (2 * δ') ∧
    0 < Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ∧
    Real.exp (2 * δ') = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|) := by
  intro E
  have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hsq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt hpos.le
  have hrt_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr hpos
  have hexp2 : Real.exp (2 * δ') = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|) := by
    have h1 : Real.exp (2 * δ') ^ 2 = (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (2 * δ') = 4 * δ' by ring, hδ', div_pow, mul_pow,
        hsq, sq_abs]
      ring
    exact (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp h1
  have hE_pos : 0 < E := Real.exp_pos _
  have hcosh : Real.cosh (2 * η₁ + 2 * δ') =
      (E * Real.exp (2 * δ') + (E * Real.exp (2 * δ'))⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_neg, Real.exp_add, mul_inv]
  have hsign_a : Real.sign a₁ * a₁ = |a₁| := by
    rcases lt_or_gt_of_ne ha₁ with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]
  have hiden : 1 - (b₁ / a₁) * E + ((a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) * E ^ 2 =
      2 * E * Real.exp (2 * δ') *
        (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) := by
    rw [hcosh, ← hδ', show Real.exp (4 * δ') = Real.exp (2 * δ') ^ 2 by
      rw [← Real.exp_nat_mul]; ring_nf]
    have hmul_den : 2 * E * Real.exp (2 * δ') * (Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) =
        (b₁ / a₁) * E := by
      rw [hexp2]
      have habs_ne : |a₁| ≠ 0 := abs_ne_zero.mpr ha₁
      field_simp
      linear_combination b₁ * hsign_a
    have hexp_ne : Real.exp (2 * δ') ≠ 0 := (Real.exp_pos _).ne'
    calc 1 - (b₁ / a₁) * E + Real.exp (2 * δ') ^ 2 * E ^ 2
        = 2 * E * Real.exp (2 * δ') * ((E * Real.exp (2 * δ') + (E * Real.exp (2 * δ'))⁻¹) / 2) -
            (b₁ / a₁) * E := by field_simp; ring
      _ = _ := by rw [← hmul_den]; ring
  have hden_pos : 0 < Real.cosh (2 * η₁ + 2 * δ') -
      Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
    have hlt : |Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos hrt_pos]
      have hs1 : |Real.sign a₁| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero a₁ ha₁ with hs | hs <;> simp [hs]
      rw [hs1, one_mul, div_lt_one hrt_pos]
      have hsq_lt : b₁ ^ 2 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by
        rw [hsq]; linarith [sq_pos_iff.mpr ha₁]
      nlinarith [abs_nonneg b₁, sq_abs b₁]
    linarith [Real.one_le_cosh (2 * η₁ + 2 * δ'), (abs_lt.mp hlt).2]
  exact ⟨hiden, by positivity, hden_pos, hexp2⟩

private lemma darkOne_normSq_ratio {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ δ' : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (hδ' : Real.exp (4 * δ') = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) (γ x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
    let num := 1 + (I * star p₁ / (p₁ + star p₁)) *
      ((p₁ - I * (γ : ℂ)) / (star p₁ + I * (γ : ℂ))) *
      Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t +
        star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t))
    Complex.normSq (num / multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t) =
      1 + (2 * Real.sign a₁ * γ * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - γ) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) := by
  intro p₁ ξ₁₀ η₁ num
  have hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hxi : multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t + star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t) =
      ((2 * η₁ : ℝ) : ℂ) := multiDarkXi_add_star hρ₁ hρ₂ hα hab η₁₀ θ₁₀ x t
  have hexp : Complex.exp (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t +
      star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t)) = ((Real.exp (2 * η₁) : ℝ) : ℂ) := by
    rw [hxi, Complex.ofReal_exp]
  have hp_star : star p₁ = (a₁ : ℂ) - I * (b₁ : ℂ) := star_of_re_im a₁ b₁
  have hp_add : p₁ + star p₁ = 2 * (a₁ : ℂ) := real_add_star_of_im a₁ b₁
  have hsp : star p₁ ≠ 0 := by
    rw [hp_star]
    intro h
    have hre : a₁ = 0 := by simpa using congrArg Complex.re h
    exact ha₁ hre
  have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
  have hf_eq : multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + (I * star p₁ / (2 * (a₁ : ℂ))) * ((p₁ - I * ((0 : ℝ) : ℂ)) /
        (star p₁ + I * ((0 : ℝ) : ℂ))) * ((Real.exp (2 * η₁) : ℝ) : ℂ) := by
    rw [darkOneF_eq, hexp, hp_add]
    simp only [ofReal_zero, mul_zero, sub_zero, add_zero]
    field_simp [hsp]
  have hnum_eq : num = 1 + (I * star p₁ / (2 * (a₁ : ℂ))) *
      ((p₁ - I * (γ : ℂ)) / (star p₁ + I * (γ : ℂ))) * ((Real.exp (2 * η₁) : ℝ) : ℂ) := by
    dsimp only [num]; rw [hexp, hp_add]
  rw [Complex.normSq_div, hnum_eq, hf_eq, darkOne_normSq_num a₁ b₁ γ _ ha₁,
    darkOne_normSq_num a₁ b₁ 0 _ ha₁]
  simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero]
  obtain ⟨hden_eq, hpre_pos, hcosh_pos, hexp2⟩ := darkOne_den_factor a₁ b₁ η₁ δ' ha₁ hδ'
  have hden_ne : (1 + (-b₁ / a₁) * Real.exp (2 * η₁) +
      (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2) ≠ 0 := by
    rw [show 1 + (-b₁ / a₁) * Real.exp (2 * η₁) +
        (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2 =
        1 - b₁ / a₁ * Real.exp (2 * η₁) +
        (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2 by ring, hden_eq]
    exact mul_ne_zero hpre_pos.ne' hcosh_pos.ne'
  have hD_ne : a₁ ^ 2 + (b₁ - γ) ^ 2 ≠ 0 := by positivity
  have hrt_ne : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsplit : 1 + (-b₁ / a₁ + 2 * γ * a₁ / (a₁ ^ 2 + (b₁ - γ) ^ 2)) * Real.exp (2 * η₁) +
      (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2 =
      (1 + (-b₁ / a₁) * Real.exp (2 * η₁) +
        (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2) +
        (2 * γ * a₁ / (a₁ ^ 2 + (b₁ - γ) ^ 2)) * Real.exp (2 * η₁) := by ring
  rw [hsplit, add_div, div_self hden_ne,
    show 1 + (-b₁ / a₁) * Real.exp (2 * η₁) +
      (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2 =
      1 - b₁ / a₁ * Real.exp (2 * η₁) +
      (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) * Real.exp (2 * η₁) ^ 2 by ring,
    hden_eq, hexp2]
  congr 1
  have hsign_abs' : |a₁| = Real.sign a₁ * a₁ := by
    rcases lt_or_gt_of_ne ha₁ with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]
  have hexpE_ne : Real.exp (2 * η₁) ≠ 0 := (Real.exp_pos _).ne'
  have habs_ne : |a₁| ≠ 0 := abs_ne_zero.mpr ha₁
  have hcosh_ne : Real.cosh (2 * η₁ + 2 * δ') -
      Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 := hcosh_pos.ne'
  field_simp
  rw [hsign_abs']
  ring

/-- Squared modulus `|u(x, t)|^2` of the 1-dark/anti-dark soliton
(`MTDarkBright20211108.tex:1057`). -/
theorem darkOne_normSq_u {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ δ' : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (hδ' : Real.exp (4 * δ') = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
    Complex.normSq (multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t) =
      ρ₁ ^ 2 * (1 + (2 * Real.sign a₁ * α * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)))) := by
  intro p₁ ξ₁₀ η₁
  rw [multiDarkU_apply, Complex.normSq_mul, Complex.normSq_mul, normSq_multiDarkPhase, mul_one,
    Complex.normSq_ofReal, ← sq, multiDarkFStar_eq_star_multiDarkF, Complex.normSq_div,
    Complex.star_def, Complex.normSq_conj, ← Complex.normSq_div, darkOneG_eq]
  exact congrArg (ρ₁ ^ 2 * ·) (darkOne_normSq_ratio hρ₁ hρ₂ hα ha₁ hδ' α x t)

/-- Squared modulus `|v(x, t)|^2` of the 1-dark/anti-dark soliton
(`MTDarkBright20211108.tex:1060`). -/
theorem darkOne_normSq_v {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ δ' : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (hδ' : Real.exp (4 * δ') = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
    Complex.normSq (multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t) =
      ρ₂ ^ 2 * (1 + (2 * Real.sign a₁ * (α + σ * α * ρ₁ * ρ₂) * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α - σ * α * ρ₁ * ρ₂) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)))) := by
  intro p₁ ξ₁₀ η₁
  rw [multiDarkV_apply, Complex.normSq_mul, Complex.normSq_mul, normSq_multiDarkPhase, mul_one,
    Complex.normSq_ofReal, ← sq, darkOneH_eq]
  have hr := darkOne_normSq_ratio (σ := σ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α)
    (a₁ := a₁) (b₁ := b₁) (η₁₀ := η₁₀) (θ₁₀ := θ₁₀) (δ' := δ')
    hρ₁ hρ₂ hα ha₁ hδ' (α + σ * α * ρ₁ * ρ₂) x t
  have hcast : I * ((α + σ * α * ρ₁ * ρ₂ : ℝ) : ℂ) =
      I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by push_cast; ring
  have hsub : b₁ - (α + σ * α * ρ₁ * ρ₂) = b₁ - α - σ * α * ρ₁ * ρ₂ := by ring
  dsimp only at hr
  rw [hcast, hsub] at hr
  exact congrArg (ρ₂ ^ 2 * ·) hr

/-- Dark vs. anti-dark soliton sign classification (`MTDarkBright20211108.tex:1063`, where the
source has the minor prose typo "`ρ₁`" for "`ρ₂`" on the `v` background). -/
theorem darkOne_sign_classification {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0) (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let u := multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀)
    let v := multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀)
    (α * a₁ < 0 → Complex.normSq (u x t) < ρ₁ ^ 2) ∧
    (0 < α * a₁ → ρ₁ ^ 2 < Complex.normSq (u x t)) ∧
    ((α + σ * α * ρ₁ * ρ₂) * a₁ < 0 → Complex.normSq (v x t) < ρ₂ ^ 2) ∧
    (0 < (α + σ * α * ρ₁ * ρ₂) * a₁ → ρ₂ ^ 2 < Complex.normSq (v x t)) := by
  intro p₁ ξ₁₀ u v
  let δ' := darkDeltaPrime a₁ b₁
  have hpos_r : 0 < (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) := by positivity
  have hδ' : Real.exp (4 * δ') = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) := by
    dsimp only [δ']
    rw [darkDeltaPrime_apply, show 4 * (1 / 4 * Real.log _) = Real.log _ by ring,
      Real.exp_log hpos_r]
  let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
  obtain ⟨_, _, hcosh_pos, _⟩ := darkOne_den_factor a₁ b₁ η₁ δ' ha₁ hδ'
  have hu := darkOne_normSq_u (σ := σ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α)
    (a₁ := a₁) (b₁ := b₁) (η₁₀ := η₁₀) (θ₁₀ := θ₁₀) hρ₁ hρ₂ hα ha₁ hδ' x t
  have hv := darkOne_normSq_v (σ := σ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α)
    (a₁ := a₁) (b₁ := b₁) (η₁₀ := η₁₀) (θ₁₀ := θ₁₀) hρ₁ hρ₂ hα ha₁ hδ' x t
  have hρ₁_sq : 0 < ρ₁ ^ 2 := sq_pos_iff.mpr hρ₁
  have hρ₂_sq : 0 < ρ₂ ^ 2 := sq_pos_iff.mpr hρ₂
  have ha₁_sq : 0 < a₁ ^ 2 := sq_pos_iff.mpr ha₁
  have hrt : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsign_lt : ∀ {c : ℝ}, c * a₁ < 0 → Real.sign a₁ * c < 0 := fun {c} hc ↦ by
    rcases lt_or_gt_of_ne ha₁ with ha | ha
    · rw [Real.sign_of_neg ha]; nlinarith
    · rw [Real.sign_of_pos ha]; nlinarith
  have hsign_gt : ∀ {c : ℝ}, 0 < c * a₁ → 0 < Real.sign a₁ * c := fun {c} hc ↦ by
    rcases lt_or_gt_of_ne ha₁ with ha | ha
    · rw [Real.sign_of_neg ha]; nlinarith
    · rw [Real.sign_of_pos ha]; nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hnum : 2 * Real.sign a₁ * α * a₁ ^ 2 < 0 := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (hsign_lt h)) ha₁_sq
    have hden : 0 < (a₁ ^ 2 + (b₁ - α) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by positivity
    have ht : (2 * Real.sign a₁ * α * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) <
        0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) (one_div_pos.mpr hcosh_pos)
    dsimp [u]; rw [hu]; exact (mul_lt_iff_lt_one_right hρ₁_sq).mpr (by linarith)
  · have hnum : 0 < 2 * Real.sign a₁ * α * a₁ ^ 2 := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_pos (mul_pos zero_lt_two (hsign_gt h)) ha₁_sq
    have hden : 0 < (a₁ ^ 2 + (b₁ - α) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by positivity
    have ht : 0 < (2 * Real.sign a₁ * α * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) :=
      mul_pos (div_pos hnum hden) (one_div_pos.mpr hcosh_pos)
    dsimp [u]; rw [hu]; exact (lt_mul_iff_one_lt_right hρ₁_sq).mpr (by linarith)
  · have hnum : 2 * Real.sign a₁ * (α + σ * α * ρ₁ * ρ₂) * a₁ ^ 2 < 0 := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two (hsign_lt h)) ha₁_sq
    have hden : 0 < (a₁ ^ 2 + (b₁ - α - σ * α * ρ₁ * ρ₂) ^ 2) *
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by positivity
    have ht : (2 * Real.sign a₁ * (α + σ * α * ρ₁ * ρ₂) * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α - σ * α * ρ₁ * ρ₂) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) <
        0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum hden) (one_div_pos.mpr hcosh_pos)
    dsimp [v]; rw [hv]; exact (mul_lt_iff_lt_one_right hρ₂_sq).mpr (by linarith)
  · have hnum : 0 < 2 * Real.sign a₁ * (α + σ * α * ρ₁ * ρ₂) * a₁ ^ 2 := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_pos (mul_pos zero_lt_two (hsign_gt h)) ha₁_sq
    have hden : 0 < (a₁ ^ 2 + (b₁ - α - σ * α * ρ₁ * ρ₂) ^ 2) *
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by positivity
    have ht : 0 < (2 * Real.sign a₁ * (α + σ * α * ρ₁ * ρ₂) * a₁ ^ 2) /
        ((a₁ ^ 2 + (b₁ - α - σ * α * ρ₁ * ρ₂) ^ 2) * Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ') - Real.sign a₁ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) :=
      mul_pos (div_pos hnum hden) (one_div_pos.mpr hcosh_pos)
    dsimp [v]; rw [hv]; exact (lt_mul_iff_one_lt_right hρ₂_sq).mpr (by linarith)

/-! ### 2. Hyperbolic tangent form and phase shifts -/

/-- Canonical real shift `η₀` from `e^{2 η₀ + 2 i φ₀} = (-i p₁^*) / (p₁ + p₁^*)`. -/
@[expose] noncomputable def darkEta₀ (a₁ b₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|))

@[simp]
theorem darkEta₀_apply (a₁ b₁ : ℝ) :
    darkEta₀ a₁ b₁ = (1 / 2 : ℝ) * Real.log (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|)) := rfl

/-- Canonical phase parameter `φ₀` from `e^{2 η₀ + 2 i φ₀} = (-i p₁^*) / (p₁ + p₁^*)`. -/
@[expose] noncomputable def darkPhi₀ (a₁ b₁ : ℝ) : ℝ :=
  Complex.arg ((-I * ((a₁ : ℂ) - I * (b₁ : ℂ))) / (2 * (a₁ : ℂ))) / 2

@[simp]
theorem darkPhi₀_apply (a₁ b₁ : ℝ) :
    darkPhi₀ a₁ b₁ =
      Complex.arg ((-I * ((a₁ : ℂ) - I * (b₁ : ℂ))) / (2 * (a₁ : ℂ))) / 2 := rfl

/-- Canonical phase parameter `φ₁` from `e^{2 i φ₁} = -(p₁ - i α) / (p₁^* + i α)`. -/
@[expose] noncomputable def darkPhi₁ (α a₁ b₁ : ℝ) : ℝ :=
  Complex.arg (-(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ)) /
    (((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (α : ℂ))) / 2

@[simp]
theorem darkPhi₁_apply (α a₁ b₁ : ℝ) :
    darkPhi₁ α a₁ b₁ = Complex.arg (-(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ)) /
      (((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (α : ℂ))) / 2 := rfl

/-- Canonical phase parameter `φ₂` from
`e^{2 i φ₂} = -(p₁ - i α (1 + σ ρ₁ ρ₂)) / (p₁^* + i α (1 + σ ρ₁ ρ₂))`. -/
@[expose] noncomputable def darkPhi₂ (σ ρ₁ ρ₂ α a₁ b₁ : ℝ) : ℝ :=
  Complex.arg (-(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
    (((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) / 2

@[simp]
theorem darkPhi₂_apply (σ ρ₁ ρ₂ α a₁ b₁ : ℝ) :
    darkPhi₂ σ ρ₁ ρ₂ α a₁ b₁ =
      Complex.arg (-(((a₁ : ℂ) + I * (b₁ : ℂ)) -
        I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
        (((a₁ : ℂ) - I * (b₁ : ℂ)) +
          I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)))) / 2 := rfl

private lemma exp_arg_unit_sub (a₁ b₁ γ : ℝ) (ha₁ : a₁ ≠ 0) :
    let w : ℂ := -(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (γ : ℂ)) /
      (((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (γ : ℂ))
    Complex.exp (2 * I * ((Complex.arg w / 2 : ℝ) : ℂ)) = w := by
  intro w
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    have hconj : ((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (γ : ℂ) =
        star (((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (γ : ℂ)) := by
      change _ = (starRingEnd ℂ) _
      simp only [map_sub, map_add, map_mul, conj_ofReal, conj_I]
      ring
    have hne : ((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (γ : ℂ) ≠ 0 := fun h ↦
      ha₁ (by simpa using congrArg Complex.re h)
    rw [norm_div, norm_neg, hconj, norm_star, div_self (norm_ne_zero_iff.mpr hne)]
  rw [show 2 * I * ((Complex.arg w / 2 : ℝ) : ℂ) = (Complex.arg w : ℂ) * I by
    push_cast; ring]
  simpa [hw_norm] using Complex.norm_mul_exp_arg_mul_I w

/-- The canonical parameters `(darkEta₀, darkPhi₀, darkPhi₁, darkPhi₂)` satisfy the
exponential relations of `MTDarkBright20211108.tex:1078-1080`. -/
theorem darkTanhParams_spec (σ ρ₁ ρ₂ α : ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let η₀ := darkEta₀ a₁ b₁
    let φ₀ := darkPhi₀ a₁ b₁
    let φ₁ := darkPhi₁ α a₁ b₁
    let φ₂ := darkPhi₂ σ ρ₁ ρ₂ α a₁ b₁
    Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) = (-I * star p₁) / (p₁ + star p₁) ∧
    Complex.exp (2 * I * (φ₁ : ℂ)) = -(p₁ - I * (α : ℂ)) / (star p₁ + I * (α : ℂ)) ∧
    Complex.exp (2 * I * (φ₂ : ℂ)) =
      -(p₁ - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
        (star p₁ + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) := by
  intro p₁ η₀ φ₀ φ₁ φ₂
  have hp_star : star p₁ = (a₁ : ℂ) - I * (b₁ : ℂ) := star_of_re_im a₁ b₁
  have hp_add : p₁ + star p₁ = 2 * (a₁ : ℂ) := real_add_star_of_im a₁ b₁
  refine ⟨?_, ?_, ?_⟩
  · let z₀ : ℂ := (-I * star p₁) / (p₁ + star p₁)
    have hz₀_eq : z₀ = (-I * ((a₁ : ℂ) - I * (b₁ : ℂ))) / (2 * (a₁ : ℂ)) := by
      dsimp only [z₀]; rw [hp_add, hp_star]
    have hz₀_norm : ‖z₀‖ = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (2 * |a₁|) := by
      rw [hz₀_eq, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        show ‖(2 : ℂ) * (a₁ : ℂ)‖ = 2 * |a₁| by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]]
      congr 1
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [Complex.sub_re, Complex.sub_im]
    have hexp_r : Complex.exp (2 * (η₀ : ℂ)) = (‖z₀‖ : ℂ) := by
      rw [hz₀_norm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 1
      dsimp only [η₀]; rw [darkEta₀_apply, show 2 * (1 / 2 * Real.log _) = Real.log _ by ring]
      exact Real.exp_log (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))
    rw [Complex.exp_add, hexp_r, show 2 * I * (φ₀ : ℂ) = (Complex.arg z₀ : ℂ) * I by
      dsimp only [φ₀]; rw [darkPhi₀_apply, ← hz₀_eq]; push_cast; ring]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  · have h := exp_arg_unit_sub a₁ b₁ α ha₁
    dsimp only at h
    dsimp only [φ₁, p₁]; rw [darkPhi₁_apply, hp_star]; exact h
  · have h := exp_arg_unit_sub a₁ b₁ (α * (1 + σ * ρ₁ * ρ₂)) ha₁
    dsimp only at h
    have hc : I * ((α * (1 + σ * ρ₁ * ρ₂) : ℝ) : ℂ) =
        I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) := by push_cast; ring
    dsimp only [φ₂, p₁]; rw [darkPhi₂_apply, hp_star]; simpa only [hc] using h

private lemma tanh_eq_exp2 (w : ℂ) (hden : Complex.exp (2 * w) + 1 ≠ 0) :
    Complex.tanh w = (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1) := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  have h2s : 2 * Complex.sinh w = Complex.exp w - Complex.exp (-w) := Complex.two_sinh w
  have h2c : 2 * Complex.cosh w = Complex.exp w + Complex.exp (-w) := Complex.two_cosh w
  have hmul_p : Complex.exp w * (Complex.exp w + Complex.exp (-w)) = Complex.exp (2 * w) + 1 := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      show w + w = 2 * w by ring]
  have hmul_m : (Complex.exp w - Complex.exp (-w)) * Complex.exp w = Complex.exp (2 * w) - 1 := by
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      show w + w = 2 * w by ring]
  have hcosh : Complex.cosh w ≠ 0 := by
    intro h
    apply hden
    rw [← hmul_p, show Complex.exp w + Complex.exp (-w) = 0 by rw [← h2c, h, mul_zero], mul_zero]
  field_simp
  calc Complex.sinh w * (Complex.exp (2 * w) + 1)
      = Complex.sinh w * (Complex.exp w * (Complex.exp w + Complex.exp (-w))) := by rw [hmul_p]
    _ = Complex.sinh w * (Complex.exp w * (2 * Complex.cosh w)) := by rw [h2c]
    _ = (2 * Complex.sinh w * Complex.exp w) * Complex.cosh w := by ring
    _ = ((Complex.exp w - Complex.exp (-w)) * Complex.exp w) * Complex.cosh w := by rw [h2s]
    _ = (Complex.exp (2 * w) - 1) * Complex.cosh w := by rw [hmul_m]
    _ = Complex.cosh w * (Complex.exp (2 * w) - 1) := by ring

private lemma tanh_blend_eq (Z w : ℂ) (hden : Complex.exp (2 * w) + 1 ≠ 0) :
    (1 / 2 : ℂ) * (1 + Z + (Z - 1) * Complex.tanh w) =
      (1 + Z * Complex.exp (2 * w)) / (1 + Complex.exp (2 * w)) := by
  rw [tanh_eq_exp2 w hden]
  have hden' : 1 + Complex.exp (2 * w) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- Hyperbolic tangent representation of `u` (`MTDarkBright20211108.tex:1069-1070`). -/
theorem darkOne_tanh_u {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ η₀ φ₀ φ₁ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (h0 : Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) =
      (-I * star ((a₁ : ℂ) + I * (b₁ : ℂ))) / (((a₁ : ℂ) + I * (b₁ : ℂ)) +
        star ((a₁ : ℂ) + I * (b₁ : ℂ))))
    (h1 : Complex.exp (2 * I * (φ₁ : ℂ)) =
      -(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ)) /
        (star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (α : ℂ)))
    (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
    multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      ((ρ₁ : ℂ) / 2) * multiDarkPhase σ ρ₁ ρ₂ x t *
        (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
          (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) *
            Complex.tanh ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))) := by
  intro p₁ ξ₁₀ η₁
  have hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hxi := multiDarkXi_add_star (σ := σ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α) hρ₁ hρ₂ hα hab
    η₁₀ θ₁₀ x t
  have hfstar : multiDarkFStar 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))) := by
    rw [multiDarkFStar_def, Matrix.det_unique]
    simp only [Matrix.of_apply, Fin.default_eq_zero, ↓reduceIte]
    rw [show multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t + star (multiDarkXi σ ρ₁ ρ₂ α p₁ ξ₁₀ x t) =
        ((2 * η₁ : ℝ) : ℂ) from hxi]
    rw [show 2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ)) =
        ((2 * η₁ : ℝ) : ℂ) + (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) by push_cast; ring,
      Complex.exp_add, h0]
    ring
  have hg : multiDarkG 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + Complex.exp (2 * I * (φ₁ : ℂ)) *
        Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))) := by
    rw [darkOneG_eq, hxi, h1]
    rw [show 2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ)) =
        ((2 * η₁ : ℝ) : ℂ) + (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) by push_cast; ring,
      Complex.exp_add, h0]
    push_cast; ring
  have hden : Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))) + 1 ≠ 0 := by
    rw [add_comm, ← hfstar, multiDarkFStar_eq_star_multiDarkF]
    exact star_ne_zero.mpr (darkOneF_ne_zero σ ρ₁ ρ₂ α ha₁ b₁ ξ₁₀ x t)
  have hblend := tanh_blend_eq (Complex.exp (2 * I * (φ₁ : ℂ)))
    ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ)) hden
  rw [multiDarkU_apply, hg, hfstar]
  calc (ρ₁ : ℂ) * ((1 + Complex.exp (2 * I * (φ₁ : ℂ)) *
          Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ)))) /
        (1 + Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))))) *
        multiDarkPhase σ ρ₁ ρ₂ x t
      = (ρ₁ : ℂ) * ((1 / 2 : ℂ) * (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
          (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) *
            Complex.tanh ((η₁ : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ)))) *
          multiDarkPhase σ ρ₁ ρ₂ x t := by rw [← hblend]
    _ = _ := by ring

/-- Hyperbolic tangent representation of `v` (`MTDarkBright20211108.tex:1073-1074`). -/
theorem darkOne_tanh_v {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ η₀ φ₀ φ₂ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (h0 : Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) =
      (-I * star ((a₁ : ℂ) + I * (b₁ : ℂ))) / (((a₁ : ℂ) + I * (b₁ : ℂ)) +
        star ((a₁ : ℂ) + I * (b₁ : ℂ))))
    (h2 : Complex.exp (2 * I * (φ₂ : ℂ)) =
      -(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
        (star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))))
    (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t
    multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      ((ρ₂ : ℂ) / 2) * multiDarkPhase σ ρ₁ ρ₂ x t *
        (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
          (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
            Complex.tanh ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))) := by
  intro p₁ ξ₁₀ η₁
  have hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hxi := multiDarkXi_add_star (σ := σ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α) hρ₁ hρ₂ hα hab
    η₁₀ θ₁₀ x t
  have h0star : Complex.exp (2 * (η₀ : ℂ) - 2 * I * (φ₀ : ℂ)) =
      (I * p₁) / (p₁ + star p₁) := by
    have hs := congrArg (starRingEnd ℂ) h0
    rw [← Complex.exp_conj] at hs
    simp only [map_add, map_mul, map_div₀, map_neg, map_ofNat, conj_ofReal, conj_I,
      ← Complex.star_def, star_star] at hs
    have hpa : p₁ + star p₁ = 2 * (a₁ : ℂ) := real_add_star_of_im a₁ b₁
    rw [show 2 * (η₀ : ℂ) + 2 * (-I) * (φ₀ : ℂ) = 2 * (η₀ : ℂ) - 2 * I * (φ₀ : ℂ) by ring] at hs
    rw [hs, hpa]
    dsimp only [p₁]
    ring
  have hf : multiDarkF 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))) := by
    rw [darkOneF_eq, hxi]
    rw [show 2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ)) =
        ((2 * η₁ : ℝ) : ℂ) + (2 * (η₀ : ℂ) - 2 * I * (φ₀ : ℂ)) by push_cast; ring,
      Complex.exp_add, h0star]
    push_cast; ring
  have hh : multiDarkH 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t =
      1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) *
        Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))) := by
    rw [darkOneH_eq, hxi]
    have hsplit : Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) *
        Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))) =
        Complex.exp (2 * I * (φ₂ : ℂ)) * Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) *
          Complex.exp ((2 * η₁ : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hsplit, h0, h2]
    ring
  have hden : Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))) + 1 ≠ 0 := by
    rw [add_comm, ← hf]
    exact darkOneF_ne_zero σ ρ₁ ρ₂ α ha₁ b₁ ξ₁₀ x t
  have hblend := tanh_blend_eq (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)))
    ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ)) hden
  rw [multiDarkV_apply, hh, hf]
  calc (ρ₂ : ℂ) * ((1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) *
          Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ)))) /
        (1 + Complex.exp (2 * ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))))) *
        multiDarkPhase σ ρ₁ ρ₂ x t
      = (ρ₂ : ℂ) * ((1 / 2 : ℂ) * (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
          (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
            Complex.tanh ((η₁ : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ)))) *
          multiDarkPhase σ ρ₁ ρ₂ x t := by rw [← hblend]
    _ = _ := by ring

private lemma tendsto_tanh_atBot (η₀ sφ : ℝ) :
    Tendsto (fun η : ℝ ↦ Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) atBot (𝓝 (-1)) := by
  have hexp0 : Tendsto (fun η : ℝ ↦ Complex.exp (2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))))
      atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun η : ℝ ↦ ‖Complex.exp (2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ)))‖) =
        fun η : ℝ ↦ Real.exp (2 * η + 2 * η₀) := funext fun η ↦ by
      rw [show 2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ)) =
          ((2 * η + 2 * η₀ : ℝ) : ℂ) + ((2 * sφ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm]
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2)).atBot_add tendsto_const_nhds
  have hev : ∀ᶠ η : ℝ in atBot,
      Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ)) =
        (Complex.exp (2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) - 1) /
          (Complex.exp (2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) + 1) := by
    filter_upwards [hexp0.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with η hη
    apply tanh_eq_exp2
    intro h0
    have h1 : Complex.exp (2 * ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) = -1 :=
      eq_neg_of_add_eq_zero_left h0
    rw [dist_zero_right, h1, norm_neg, norm_one] at hη
    linarith
  rw [tendsto_congr' hev]
  have hdiv := (hexp0.sub_const (1 : ℂ)).div (hexp0.add_const (1 : ℂ)) (by norm_num)
  simp only [zero_sub, zero_add, div_one] at hdiv
  exact hdiv

private lemma tendsto_tanh_atTop (η₀ sφ : ℝ) :
    Tendsto (fun η : ℝ ↦ Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) atTop (𝓝 1) := by
  have hneg : (fun η : ℝ ↦ Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))) =
      fun η : ℝ ↦ -Complex.tanh (((-η : ℝ) : ℂ) + (-η₀ : ℂ) + I * (-sφ : ℂ)) := funext fun η ↦ by
    rw [← Complex.tanh_neg]; congr 1; push_cast; ring
  rw [hneg]
  simpa using ((tendsto_tanh_atBot (-η₀) (-sφ)).comp tendsto_neg_atTop_atBot).neg

private lemma tendsto_tanh_blend_bot (Z : ℂ) (η₀ sφ : ℝ) :
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Z +
      (Z - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ)))) atBot (𝓝 1) := by
  have hlim : (1 / 2 : ℂ) * (1 + Z + (Z - 1) * (-1)) = 1 := by ring
  suffices Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Z +
      (Z - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))))
      atBot (𝓝 ((1 / 2 : ℂ) * (1 + Z + (Z - 1) * (-1)))) by
    rwa [hlim] at this
  exact tendsto_const_nhds.mul (tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_tanh_atBot η₀ sφ)))

private lemma tendsto_tanh_blend_top (Z : ℂ) (η₀ sφ : ℝ) :
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Z +
      (Z - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ)))) atTop (𝓝 Z) := by
  have hlim : (1 / 2 : ℂ) * (1 + Z + (Z - 1) * 1) = Z := by ring
  suffices Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Z +
      (Z - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (sφ : ℂ))))
      atTop (𝓝 ((1 / 2 : ℂ) * (1 + Z + (Z - 1) * 1))) by
    rwa [hlim] at this
  exact tendsto_const_nhds.mul (tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_tanh_atTop η₀ sφ)))

/-- Asymptotic limits of the 1-dark soliton tanh factors as `η₁ → -∞` and `η₁ → +∞`, showing
total phase shifts `2 φ₁` (for `u`) and `4 φ₀ + 2 φ₂` (for `v`)
(`MTDarkBright20211108.tex:1082`). -/
theorem darkOne_asymptotics (η₀ φ₀ φ₁ φ₂ : ℝ) :
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
      (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))))
      atBot (𝓝 1) ∧
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
      (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) * Complex.tanh ((η : ℂ) + (η₀ : ℂ) + I * (φ₀ : ℂ))))
      atTop (𝓝 (Complex.exp (2 * I * (φ₁ : ℂ)))) ∧
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
      (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
        Complex.tanh ((η : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))))
      atBot (𝓝 1) ∧
    Tendsto (fun η : ℝ ↦ (1 / 2 : ℂ) * (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
      (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
        Complex.tanh ((η : ℂ) + (η₀ : ℂ) - I * (φ₀ : ℂ))))
      atTop (𝓝 (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)))) := by
  refine ⟨tendsto_tanh_blend_bot _ η₀ φ₀, tendsto_tanh_blend_top _ η₀ φ₀, ?_, ?_⟩
  · simpa [sub_eq_add_neg, mul_neg] using
      tendsto_tanh_blend_bot (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ))) η₀ (-φ₀)
  · simpa [sub_eq_add_neg, mul_neg] using
      tendsto_tanh_blend_top (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ))) η₀ (-φ₀)

end Papers.arxiv_2111_05718
