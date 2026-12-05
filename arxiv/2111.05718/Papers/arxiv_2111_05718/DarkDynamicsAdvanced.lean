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
public import Papers.arxiv_2111_05718.DarkDynamics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grayness Repair and Amplitude-Velocity Relations for Dark One-Solitons

This module formalizes the first part of Section 4.2.1–4.2.2 of Chen and Feng (`arXiv:2111.05718v1`,
`MTDarkBright20211108.tex:1082-1130`):
1. Center-grayness counterexample and repair at the soliton center
   (`MTDarkBright20211108.tex:1083`).
2. Velocity parameterization, `α`-scaling counterexample and repairs
   (`MTDarkBright20211108.tex:1086-1130`), Case 1 (anti-dark) and Case 2 (dark)
   amplitude-velocity relations, monotonicity, and black solitons at `k₀^u` and `k₀^v`.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Filter
open scoped Topology

/-! ### 1. Center grayness counterexample and repair -/

private lemma norm_one_add_exp_two_mul_I (θ : ℝ) :
    ‖1 + Complex.exp (2 * I * (θ : ℂ))‖ = 2 * |Real.cos θ| := by
  have hexp : Complex.exp (2 * I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
    rw [show 2 * I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, show (1 : ℂ) + ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I) =
      ((1 + Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I by push_cast; ring]
  have hns : Complex.normSq (((1 + Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I) =
      (2 * Real.cos θ) ^ 2 := by
    rw [Complex.normSq_add_mul_I]
    linear_combination Real.cos_sq_add_sin_sq (2 * θ) + 2 * Real.cos_two_mul θ
  have hsq : ‖((1 + Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I‖ ^ 2 =
      (2 * |Real.cos θ|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hns, mul_pow, mul_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_multiDarkPhase (σ ρ₁ ρ₂ x t : ℝ) :
    ‖multiDarkPhase σ ρ₁ ρ₂ x t‖ = 1 := by
  rw [multiDarkPhase_apply, show I * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ)) *
      (((ρ₂ : ℂ) / (ρ₁ : ℂ)) * (x : ℂ) + ((ρ₁ : ℂ) / (ρ₂ : ℂ)) * (t : ℂ)) =
      (((1 + σ * ρ₁ * ρ₂) * ((ρ₂ / ρ₁) * x + (ρ₁ / ρ₂) * t) : ℝ) : ℂ) * I by
        push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma tanh_blend_at_pure_imag (Z : ℂ) (θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    (1 / 2 : ℂ) * (1 + Z + (Z - 1) * Complex.tanh (I * (θ : ℂ))) =
      (1 + Z * Complex.exp (2 * I * (θ : ℂ))) / (1 + Complex.exp (2 * I * (θ : ℂ))) := by
  have hinv : Complex.exp (I * (θ : ℂ)) * Complex.exp (-(I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp2 : Complex.exp (2 * I * (θ : ℂ)) =
      Complex.exp (I * (θ : ℂ)) * Complex.exp (I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; ring_nf
  have hden1 : 1 + Complex.exp (2 * I * (θ : ℂ)) ≠ 0 := by
    intro h
    have hn := congrArg norm h
    rw [norm_one_add_exp_two_mul_I, norm_zero, mul_eq_zero, abs_eq_zero] at hn
    exact hcos (hn.resolve_left two_ne_zero)
  have hden2 : Complex.exp (I * (θ : ℂ)) + Complex.exp (-(I * (θ : ℂ))) ≠ 0 := by
    intro h
    apply hden1
    rw [hexp2]
    linear_combination -hinv + Complex.exp (I * (θ : ℂ)) * h
  have hsin : Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ))) =
      2 * I * Complex.sin (θ : ℂ) := by
    rw [Complex.sin]
    have h1 : -(θ : ℂ) * I = -(I * (θ : ℂ)) := by ring
    have h2 : (θ : ℂ) * I = I * (θ : ℂ) := by ring
    rw [h1, h2]
    calc Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ)))
        = -(I ^ 2) * (Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ)))) := by
          rw [I_sq]; ring
      _ = 2 * I * ((Complex.exp (-(I * (θ : ℂ))) - Complex.exp (I * (θ : ℂ))) * I / 2) := by
          ring
  have hcos_eq : Complex.exp (I * (θ : ℂ)) + Complex.exp (-(I * (θ : ℂ))) =
      2 * Complex.cos (θ : ℂ) := by
    rw [Complex.cos, show -(I * (θ : ℂ)) = -((θ : ℂ) * I) by ring,
      show I * (θ : ℂ) = (θ : ℂ) * I by ring]
    field_simp
  have htanh : Complex.tanh (I * (θ : ℂ)) =
      (Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ)))) /
        (Complex.exp (I * (θ : ℂ)) + Complex.exp (-(I * (θ : ℂ)))) := by
    rw [Complex.tanh_eq_sinh_div_cosh, show I * (θ : ℂ) = (θ : ℂ) * I by ring,
      Complex.sinh_mul_I, Complex.cosh_mul_I,
      show (θ : ℂ) * I = I * (θ : ℂ) by ring,
      show Complex.sin (θ : ℂ) =
        (Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ)))) / (2 * I) by
        rw [hsin]; field_simp,
      show Complex.cos (θ : ℂ) = (Complex.exp (I * (θ : ℂ)) + Complex.exp (-(I * (θ : ℂ)))) / 2 by
        rw [hcos_eq]; field_simp]
    field_simp
  rw [htanh]
  field_simp
  rw [hexp2]
  linear_combination (2 - 2 * Z) * Complex.exp (I * (θ : ℂ)) * hinv

/-- Repaired center grayness formulas (`MTDarkBright20211108.tex:1083`):
at `η₁ + η₀ = 0`, `‖u‖ = |ρ₁ cos(φ₁ + φ₀) / cos φ₀|` and
`‖v‖ = |ρ₂ cos(φ₀ + φ₂) / cos φ₀|`. -/
theorem darkGrayness_repaired {σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ η₀ φ₀ φ₁ φ₂ : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (h0 : Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) =
      (-I * star ((a₁ : ℂ) + I * (b₁ : ℂ))) / (((a₁ : ℂ) + I * (b₁ : ℂ)) +
        star ((a₁ : ℂ) + I * (b₁ : ℂ))))
    (h1 : Complex.exp (2 * I * (φ₁ : ℂ)) =
      -(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ)) /
        (star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (α : ℂ)))
    (h2 : Complex.exp (2 * I * (φ₂ : ℂ)) =
      -(((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) /
        (star ((a₁ : ℂ) + I * (b₁ : ℂ)) + I * (α : ℂ) * (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))))
    (hcos : Real.cos φ₀ ≠ 0)
    {x t : ℝ} (hcenter : darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + η₀ = 0) :
    ‖multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      |ρ₁ * Real.cos (φ₁ + φ₀) / Real.cos φ₀| ∧
    ‖multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      |ρ₂ * Real.cos (φ₀ + φ₂) / Real.cos φ₀| := by
  have hc_zero : (darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t : ℂ) + (η₀ : ℂ) = 0 := by
    exact_mod_cast hcenter
  have hcos_abs : |Real.cos φ₀| ≠ 0 := abs_ne_zero.mpr hcos
  constructor
  · rw [darkOne_tanh_u hρ₁ hρ₂ hα ha₁ h0 h1 x t, hc_zero, zero_add,
      show ((ρ₁ : ℂ) / 2) * multiDarkPhase σ ρ₁ ρ₂ x t *
          (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
            (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) * Complex.tanh (I * (φ₀ : ℂ))) =
        (ρ₁ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
          ((1 / 2 : ℂ) * (1 + Complex.exp (2 * I * (φ₁ : ℂ)) +
            (Complex.exp (2 * I * (φ₁ : ℂ)) - 1) * Complex.tanh (I * (φ₀ : ℂ)))) by ring,
      tanh_blend_at_pure_imag _ φ₀ hcos,
      show Complex.exp (2 * I * (φ₁ : ℂ)) * Complex.exp (2 * I * (φ₀ : ℂ)) =
        Complex.exp (2 * I * ((φ₁ + φ₀ : ℝ) : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
    rw [norm_mul, norm_mul, norm_div, norm_multiDarkPhase, mul_one,
      norm_one_add_exp_two_mul_I (φ₁ + φ₀), norm_one_add_exp_two_mul_I φ₀]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    field_simp
  · have hcos_neg : Real.cos (-φ₀) ≠ 0 := by simpa [Real.cos_neg] using hcos
    rw [darkOne_tanh_v hρ₁ hρ₂ hα ha₁ h0 h2 x t, hc_zero, zero_sub,
      show -(I * (φ₀ : ℂ)) = I * ((-φ₀ : ℝ) : ℂ) by push_cast; ring,
      show ((ρ₂ : ℂ) / 2) * multiDarkPhase σ ρ₁ ρ₂ x t *
          (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
            (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
              Complex.tanh (I * ((-φ₀ : ℝ) : ℂ))) =
        (ρ₂ : ℂ) * multiDarkPhase σ ρ₁ ρ₂ x t *
          ((1 / 2 : ℂ) * (1 + Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) +
            (Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) - 1) *
              Complex.tanh (I * ((-φ₀ : ℝ) : ℂ)))) by ring,
      tanh_blend_at_pure_imag _ (-φ₀) hcos_neg,
      show Complex.exp (4 * I * (φ₀ : ℂ) + 2 * I * (φ₂ : ℂ)) *
          Complex.exp (2 * I * ((-φ₀ : ℝ) : ℂ)) =
        Complex.exp (2 * I * ((φ₀ + φ₂ : ℝ) : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
    rw [norm_mul, norm_mul, norm_div, norm_multiDarkPhase, mul_one,
      norm_one_add_exp_two_mul_I (φ₀ + φ₂), norm_one_add_exp_two_mul_I (-φ₀), Real.cos_neg]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    field_simp

/-- Concrete counterexample refuting the literal printed grayness formulas
`|ρ₁ cos φ₁|` and `|ρ₂ cos(2 φ₀ + φ₂)|` at `MTDarkBright20211108.tex:1083`. -/
theorem darkGrayness_literal_counterexample :
    ∃ σ ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ x t : ℝ,
      let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
      let η₀ := darkEta₀ a₁ b₁
      let φ₀ := darkPhi₀ a₁ b₁
      let φ₁ := darkPhi₁ α a₁ b₁
      let φ₂ := darkPhi₂ σ ρ₁ ρ₂ α a₁ b₁
      (σ = 1 ∨ σ = -1) ∧ ρ₁ ≠ 0 ∧ ρ₂ ≠ 0 ∧ α ≠ 0 ∧ a₁ ≠ 0 ∧
      DarkConstraint σ ρ₁ ρ₂ α p₁ ∧
      Real.cos φ₀ ≠ 0 ∧
      darkEta σ ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + η₀ = 0 ∧
      ‖multiDarkU 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ ≠
        |ρ₁ * Real.cos φ₁| ∧
      ‖multiDarkV 1 σ ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ ≠
        |ρ₂ * Real.cos (2 * φ₀ + φ₂)| := by
  refine ⟨1, 1, 1, 1, Real.sqrt 2, 2, -darkEta₀ (Real.sqrt 2) 2, 0, 0, 0, ?_⟩
  set a₁ : ℝ := Real.sqrt 2
  set b₁ : ℝ := 2
  set p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
  set η₀ := darkEta₀ a₁ b₁
  set φ₀ := darkPhi₀ a₁ b₁
  set φ₁ := darkPhi₁ 1 a₁ b₁
  set φ₂ := darkPhi₂ 1 1 1 1 a₁ b₁
  have ha₁_sq : a₁ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha₁_ne : a₁ ≠ 0 := by intro h; rw [h] at ha₁_sq; norm_num at ha₁_sq
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr (by norm_num)
  have hsp : star p₁ = (a₁ : ℂ) - I * (b₁ : ℂ) := by
    change (starRingEnd ℂ) _ = _; simp [p₁, conj_ofReal, conj_I]; ring
  have hdc : DarkConstraint 1 1 1 1 p₁ := by
    rw [DarkConstraint_iff, hsp]
    simp only [p₁, b₁, ofReal_one, ofReal_ofNat]
    have hsqc : (a₁ : ℂ) ^ 2 = 2 := by exact_mod_cast ha₁_sq
    linear_combination hsqc
  obtain ⟨h0, h1, h2⟩ := darkTanhParams_spec 1 1 1 1 ha₁_ne b₁
  change Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) =
    (-I * star p₁) / (p₁ + star p₁) at h0
  change Complex.exp (2 * I * (φ₁ : ℂ)) =
    -(p₁ - I * ((1 : ℝ) : ℂ)) / (star p₁ + I * ((1 : ℝ) : ℂ)) at h1
  change Complex.exp (2 * I * (φ₂ : ℂ)) =
    -(p₁ - I * ((1 : ℝ) : ℂ) * (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) /
      (star p₁ + I * ((1 : ℝ) : ℂ) *
        (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) at h2
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hexp_eta : Real.exp (2 * η₀) = Real.sqrt 6 / (2 * a₁) := by
    dsimp only [η₀]
    rw [darkEta₀_apply, show 2 * (1 / 2 * Real.log _) = Real.log _ by ring,
      Real.exp_log (by positivity), show a₁ ^ 2 + b₁ ^ 2 = 6 by rw [ha₁_sq]; norm_num [b₁],
      abs_of_pos ha₁_pos]
  have hexp0_split : Complex.exp (2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ)) =
      ((Real.exp (2 * η₀) * Real.cos (2 * φ₀) : ℝ) : ℂ) +
        ((Real.exp (2 * η₀) * Real.sin (2 * φ₀) : ℝ) : ℂ) * I := by
    have harg : 2 * (η₀ : ℂ) + 2 * I * (φ₀ : ℂ) =
        ((2 * η₀ : ℝ) : ℂ) + ((2 * φ₀ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁_ne
  have h0_val : (-I * star p₁) / (p₁ + star p₁) =
      ((-1 / a₁ : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I := by
    have hden : p₁ + star p₁ = 2 * (a₁ : ℂ) := by rw [hsp]; dsimp [p₁]; ring
    rw [hden, div_eq_iff (mul_ne_zero two_ne_zero ha₁c), hsp]
    dsimp [p₁, b₁]; push_cast
    calc -I * ((a₁ : ℂ) - I * 2)
        = (I ^ 2) * 2 - I * (a₁ : ℂ) := by ring
      _ = -2 - I * (a₁ : ℂ) := by rw [I_sq]; ring
      _ = (-1 / (a₁ : ℂ) + -1 / 2 * I) * (2 * (a₁ : ℂ)) := by field_simp [ha₁c]; ring
  have hcos2_0 : Real.cos (2 * φ₀) = -2 / Real.sqrt 6 := by
    have h := congrArg Complex.re (h0.trans h0_val)
    rw [hexp0_split] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] at h
    rw [hexp_eta] at h
    have h6_ne : Real.sqrt 6 ≠ 0 := h6.ne'
    have hmul : Real.sqrt 6 * Real.cos (2 * φ₀) = -2 := by
      have h' : (Real.sqrt 6 / (2 * a₁) * Real.cos (2 * φ₀)) * (2 * a₁) = (-1 / a₁) * (2 * a₁) :=
        congrArg (· * (2 * a₁)) h
      field_simp at h'
      linarith
    rw [eq_div_iff h6_ne]
    linarith
  have hsin2_0 : Real.sin (2 * φ₀) = -a₁ / Real.sqrt 6 := by
    have h := congrArg Complex.im (h0.trans h0_val)
    rw [hexp0_split] at h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h
    rw [hexp_eta] at h
    have h6_ne : Real.sqrt 6 ≠ 0 := h6.ne'
    have hmul : Real.sqrt 6 * Real.sin (2 * φ₀) = -a₁ := by
      have h' : (Real.sqrt 6 / (2 * a₁) * Real.sin (2 * φ₀)) * (2 * a₁) = (-1 / 2) * (2 * a₁) :=
        congrArg (· * (2 * a₁)) h
      field_simp at h'
      linarith
    rw [eq_div_iff h6_ne]
    linarith
  have hrt6_gt2 : 2 < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos0_sq : Real.cos φ₀ ^ 2 = (1 + Real.cos (2 * φ₀)) / 2 := by
    linarith [Real.cos_two_mul φ₀]
  have hcos0_ne : Real.cos φ₀ ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, hcos2_0] at hcos0_sq
    have h6_ne : Real.sqrt 6 ≠ 0 := h6.ne'
    field_simp at hcos0_sq; linarith
  have hcenter : darkEta 1 1 1 1 a₁ b₁ (-η₀) 0 0 + η₀ = 0 := by
    simp only [darkEta_apply, darkVelocity_apply]; ring
  obtain ⟨hu_rep, hv_rep⟩ := darkGrayness_repaired one_ne_zero one_ne_zero one_ne_zero ha₁_ne
    h0 h1 h2 hcos0_ne hcenter
  have h1_val : -(p₁ - I * ((1 : ℝ) : ℂ)) / (star p₁ + I * ((1 : ℝ) : ℂ)) =
      ((-1 / 3 : ℝ) : ℂ) + ((-2 * a₁ / 3 : ℝ) : ℂ) * I := by
    have hden_eq : star p₁ + I * ((1 : ℝ) : ℂ) = (a₁ : ℂ) - I := by
      rw [hsp]; dsimp [p₁, b₁]; ring
    have hden : (a₁ : ℂ) - I ≠ 0 := fun h ↦ ha₁_ne (by simpa using congrArg Complex.re h)
    rw [hden_eq, div_eq_iff hden]
    dsimp [p₁, b₁]; push_cast
    have hsqc : (a₁ : ℂ) ^ 2 = 2 := by exact_mod_cast ha₁_sq
    calc -((a₁ : ℂ) + I * 2 - I * 1)
        = -(a₁ : ℂ) - I := by ring
      _ = (-1 / 3 + -2 * (a₁ : ℂ) / 3 * I) * ((a₁ : ℂ) - I) := by
          ring_nf; rw [I_sq]; linear_combination (2 / 3) * I * hsqc
  have hcos2_1 : Real.cos (2 * φ₁) = -1 / 3 := by
    have h := congrArg Complex.re (h1.trans h1_val)
    rw [show 2 * I * (φ₁ : ℂ) = ((2 * φ₁ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] at h
    linarith
  have hsin2_1 : Real.sin (2 * φ₁) = -2 * a₁ / 3 := by
    have h := congrArg Complex.im (h1.trans h1_val)
    rw [show 2 * I * (φ₁ : ℂ) = ((2 * φ₁ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h
    linarith
  have h2_val : -(p₁ - I * ((1 : ℝ) : ℂ) *
      (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) /
      (star p₁ + I * ((1 : ℝ) : ℂ) *
        (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) = -1 := by
    have hnum : -(p₁ - I * ((1 : ℝ) : ℂ) *
        (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) = -(a₁ : ℂ) := by
      dsimp [p₁, b₁]; ring
    have hden : star p₁ + I * ((1 : ℝ) : ℂ) *
        (1 + ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = (a₁ : ℂ) := by
      rw [hsp]; dsimp [p₁, b₁]; ring
    rw [hnum, hden, neg_div, div_self ha₁c]
  have hcos2_2 : Real.cos (2 * φ₂) = -1 := by
    have h := congrArg Complex.re (h2.trans h2_val)
    rw [show 2 * I * (φ₂ : ℂ) = ((2 * φ₂ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, neg_re, one_re] at h
    exact h
  have hsin2_2 : Real.sin (2 * φ₂) = 0 := by
    have h := congrArg Complex.im (h2.trans h2_val)
    rw [show 2 * I * (φ₂ : ℂ) = ((2 * φ₂ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, neg_im, one_im, neg_zero] at h
    exact h
  have h6_ne : Real.sqrt 6 ≠ 0 := h6.ne'
  refine ⟨Or.inl rfl, one_ne_zero, one_ne_zero, one_ne_zero, ha₁_ne, hdc, hcos0_ne, hcenter,
    ?_, ?_⟩
  · intro hu_eq
    have hsq := congrArg (· ^ 2) hu_eq
    rw [hu_rep, sq_abs, sq_abs, one_mul, one_mul, div_pow] at hsq
    have hcos_add : Real.cos (2 * (φ₁ + φ₀)) = -2 / (3 * Real.sqrt 6) := by
      rw [show 2 * (φ₁ + φ₀) = 2 * φ₁ + 2 * φ₀ by ring, Real.cos_add,
        hcos2_1, hcos2_0, hsin2_1, hsin2_0]
      field_simp; rw [ha₁_sq]; norm_num
    rw [show Real.cos (φ₁ + φ₀) ^ 2 = (1 + Real.cos (2 * (φ₁ + φ₀))) / 2 by
        linarith [Real.cos_two_mul (φ₁ + φ₀)],
      show Real.cos φ₁ ^ 2 = (1 + Real.cos (2 * φ₁)) / 2 by linarith [Real.cos_two_mul φ₁],
      hcos0_sq, hcos_add, hcos2_1, hcos2_0] at hsq
    have hden_ne : (1 + -2 / Real.sqrt 6) / 2 ≠ 0 := by
      rw [show (1 + -2 / Real.sqrt 6) / 2 = (Real.sqrt 6 - 2) / (2 * Real.sqrt 6) by
        field_simp; ring]
      exact div_ne_zero (by linarith) (by positivity)
    field_simp at hsq
    rw [div_eq_iff (by linarith)] at hsq
    linarith
  · intro hv_eq
    have hsq := congrArg (· ^ 2) hv_eq
    rw [hv_rep, sq_abs, sq_abs, one_mul, one_mul, div_pow] at hsq
    change Real.cos (φ₀ + φ₂) ^ 2 / Real.cos φ₀ ^ 2 = Real.cos (2 * φ₀ + φ₂) ^ 2 at hsq
    have hcos_add : Real.cos (2 * (φ₀ + φ₂)) = 2 / Real.sqrt 6 := by
      rw [show 2 * (φ₀ + φ₂) = 2 * φ₀ + 2 * φ₂ by ring, Real.cos_add,
        hcos2_0, hcos2_2, hsin2_0, hsin2_2]; ring
    have hlit_sq : Real.cos (2 * φ₀ + φ₂) ^ 2 = 1 / 3 := by
      have h1' : Real.cos (2 * φ₀ + φ₂) ^ 2 = (1 + Real.cos (2 * (2 * φ₀ + φ₂))) / 2 := by
        linarith [Real.cos_two_mul (2 * φ₀ + φ₂)]
      have h2' : Real.cos (2 * (2 * φ₀ + φ₂)) = -Real.cos (2 * (2 * φ₀)) := by
        rw [show 2 * (2 * φ₀ + φ₂) = 2 * (2 * φ₀) + 2 * φ₂ by ring, Real.cos_add,
          hcos2_2, hsin2_2]; ring
      have h3' : Real.cos (2 * (2 * φ₀)) = 1 - 2 * Real.sin (2 * φ₀) ^ 2 := by
        linarith [Real.cos_two_mul' (2 * φ₀), Real.cos_sq_add_sin_sq (2 * φ₀)]
      have h4' : Real.sin (2 * φ₀) ^ 2 = 1 / 3 := by
        rw [hsin2_0, div_pow, neg_sq, ha₁_sq, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    rw [show Real.cos (φ₀ + φ₂) ^ 2 = (1 + Real.cos (2 * (φ₀ + φ₂))) / 2 by
        linarith [Real.cos_two_mul (φ₀ + φ₂)],
      hcos0_sq, hlit_sq, hcos_add, hcos2_0] at hsq
    have hden_ne : (1 + -2 / Real.sqrt 6) / 2 ≠ 0 := by
      rw [show (1 + -2 / Real.sqrt 6) / 2 = (Real.sqrt 6 - 2) / (2 * Real.sqrt 6) by
        field_simp; ring]
      exact div_ne_zero (by linarith) (by positivity)
    field_simp at hsq
    rw [div_eq_iff (by linarith)] at hsq
    linarith

/-! ### 2. Velocity parameterization, `α`-factor repairs, amplitudes, and black solitons -/

/-- Real/imaginary coordinate form of `DarkConstraint` (`MTDarkBright20211108.tex:1088`). -/
theorem darkConstraint_re_im {σ ρ₁ ρ₂ α a₁ b₁ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ)) ↔
      a₁ ^ 2 + (b₁ - α * (1 + σ * ρ₁ * ρ₂)) ^ 2 =
        σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) * α ^ 2 := by
  have hsp : star ((a₁ : ℂ) + I * (b₁ : ℂ)) = (a₁ : ℂ) - I * (b₁ : ℂ) := by
    change (starRingEnd ℂ) _ = _; simp [conj_ofReal, conj_I]; ring
  rw [DarkConstraint_iff, hsp]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : (((a₁ : ℂ) + I * (b₁ : ℂ)) - I * (α : ℂ) *
        (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) *
      (((a₁ : ℂ) - I * (b₁ : ℂ)) + I * (α : ℂ) *
        (1 + (σ : ℂ) * (ρ₁ : ℂ) * (ρ₂ : ℂ))) =
      ((a₁ ^ 2 + (b₁ - α * (1 + σ * ρ₁ * ρ₂)) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have h2 : (α : ℂ) ^ 2 * (ρ₁ : ℂ) * (ρ₂ : ℂ) * ((σ : ℂ) + (ρ₁ : ℂ) * (ρ₂ : ℂ)) =
      ((σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) * α ^ 2 : ℝ) : ℂ) := by
    have hσ2c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    push_cast
    linear_combination -(α : ℂ) ^ 2 * (ρ₁ : ℂ) ^ 2 * (ρ₂ : ℂ) ^ 2 * hσ2c
  rw [h1, h2, Complex.ofReal_inj]

/-- Positivity of `σ ρ₁ ρ₂ (1 + σ ρ₁ ρ₂)` implied by `DarkConstraint` for `a₁ ≠ 0, α ≠ 0`
(`MTDarkBright20211108.tex:1090`). -/
theorem darkConstraint_disc_pos {σ ρ₁ ρ₂ α a₁ b₁ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha₁ : a₁ ≠ 0) (hα : α ≠ 0)
    (hdc : DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))) :
    0 < σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) := by
  have hre := (darkConstraint_re_im hσ).mp hdc
  have ha₁_pos : 0 < a₁ ^ 2 := sq_pos_iff.mpr ha₁
  have hα_pos : 0 < α ^ 2 := sq_pos_iff.mpr hα
  have hprod : 0 < σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) * α ^ 2 := by
    linarith [sq_nonneg (b₁ - α * (1 + σ * ρ₁ * ρ₂))]
  exact pos_of_mul_pos_left hprod hα_pos.le

/-- Repaired upper velocity bound `k̂₁^+` (without the spurious `1/α` factor at
`MTDarkBright20211108.tex:1097`). -/
@[expose] noncomputable def darkKappaHatPlus (σ ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ₁ ^ 2 / ρ₂ ^ 2) *
    (1 + 2 * σ * ρ₁ * ρ₂ + 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)))

@[simp]
theorem darkKappaHatPlus_apply (σ ρ₁ ρ₂ : ℝ) :
    darkKappaHatPlus σ ρ₁ ρ₂ =
      (ρ₁ ^ 2 / ρ₂ ^ 2) *
        (1 + 2 * σ * ρ₁ * ρ₂ + 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) := rfl

/-- Repaired lower velocity bound `k̂₁^-` (without the spurious `1/α` factor at
`MTDarkBright20211108.tex:1097`). -/
@[expose] noncomputable def darkKappaHatMinus (σ ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ₁ ^ 2 / ρ₂ ^ 2) *
    (1 + 2 * σ * ρ₁ * ρ₂ - 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)))

@[simp]
theorem darkKappaHatMinus_apply (σ ρ₁ ρ₂ : ℝ) :
    darkKappaHatMinus σ ρ₁ ρ₂ =
      (ρ₁ ^ 2 / ρ₂ ^ 2) *
        (1 + 2 * σ * ρ₁ * ρ₂ - 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) := rfl

/-- Repaired Case-1 amplitude discriminant `Δ₁^+` (without the spurious `α` factor on `κ₁` at
`MTDarkBright20211108.tex:1113`). -/
@[expose] noncomputable def darkDeltaPlus (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) / (ρ₁ * ρ₂)

@[simp]
theorem darkDeltaPlus_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkDeltaPlus ρ₁ ρ₂ κ₁ =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) /
        (ρ₁ * ρ₂) := rfl

/-- Repaired Case-2 amplitude discriminant `Δ₁^-` (without the spurious `α` factor on `κ₁` at
`MTDarkBright20211108.tex:1127`). -/
@[expose] noncomputable def darkDeltaMinus (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) / (ρ₁ * ρ₂)

@[simp]
theorem darkDeltaMinus_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkDeltaMinus ρ₁ ρ₂ κ₁ =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) /
        (ρ₁ * ρ₂) := rfl

/-- Repaired black-soliton critical velocity `k₀^u` for `u` (without the spurious `1/α` factor
at `MTDarkBright20211108.tex:1128`). -/
@[expose] noncomputable def darkKappaZeroU (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 / ρ₂ ^ 2

@[simp]
theorem darkKappaZeroU_apply (ρ₁ ρ₂ : ℝ) :
    darkKappaZeroU ρ₁ ρ₂ = (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 / ρ₂ ^ 2 := rfl

/-- Repaired black-soliton critical velocity `k₀^v` for `v` (without the spurious `1/α` factor
at `MTDarkBright20211108.tex:1128`). -/
@[expose] noncomputable def darkKappaZeroV (ρ₁ ρ₂ : ℝ) : ℝ :=
  ρ₁ ^ 2 / (ρ₂ ^ 2 * (1 + ρ₁ * ρ₂))

@[simp]
theorem darkKappaZeroV_apply (ρ₁ ρ₂ : ℝ) :
    darkKappaZeroV ρ₁ ρ₂ = ρ₁ ^ 2 / (ρ₂ ^ 2 * (1 + ρ₁ * ρ₂)) := rfl

/-- Repaired Case-1 peak amplitude `A_u(κ₁)` (`MTDarkBright20211108.tex:1107`). -/
@[expose] noncomputable def darkAmpUCase1 (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  Real.sqrt (ρ₁ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁) - ρ₁

@[simp]
theorem darkAmpUCase1_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkAmpUCase1 ρ₁ ρ₂ κ₁ = Real.sqrt (ρ₁ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁) - ρ₁ := rfl

/-- Repaired Case-1 peak amplitude `A_v(κ₁)` (`MTDarkBright20211108.tex:1111`, without `1/α`). -/
@[expose] noncomputable def darkAmpVCase1 (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  Real.sqrt (ρ₂ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁ / κ₁) - ρ₂

@[simp]
theorem darkAmpVCase1_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkAmpVCase1 ρ₁ ρ₂ κ₁ = Real.sqrt (ρ₂ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁ / κ₁) - ρ₂ := rfl

/-- Repaired Case-2 dip amplitude `A_u(κ₁)` (`MTDarkBright20211108.tex:1121`). -/
@[expose] noncomputable def darkAmpUCase2 (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  ρ₁ - Real.sqrt (ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁)

@[simp]
theorem darkAmpUCase2_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkAmpUCase2 ρ₁ ρ₂ κ₁ = ρ₁ - Real.sqrt (ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁) := rfl

/-- Repaired Case-2 dip amplitude `A_v(κ₁)` (`MTDarkBright20211108.tex:1125`, without `1/α`). -/
@[expose] noncomputable def darkAmpVCase2 (ρ₁ ρ₂ κ₁ : ℝ) : ℝ :=
  ρ₂ - Real.sqrt (ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁)

@[simp]
theorem darkAmpVCase2_apply (ρ₁ ρ₂ κ₁ : ℝ) :
    darkAmpVCase2 ρ₁ ρ₂ κ₁ = ρ₂ - Real.sqrt (ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁) := rfl

/-- Repaired velocity parameterization of `(a₁, b₁)` and velocity bounds
(`MTDarkBright20211108.tex:1093-1097`). -/
theorem darkVelocity_repaired_params {σ ρ₁ ρ₂ α a₁ b₁ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hα : α ≠ 0) (ha₁ : a₁ ≠ 0)
    (hdc : DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))) :
    let κ₁ := darkVelocity σ ρ₁ ρ₂ α a₁ b₁
    b₁ = (α / 2) * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2)) ∧
    a₁ ^ 2 = (α ^ 2 / (4 * κ₁ ^ 2)) * (darkKappaHatPlus σ ρ₁ ρ₂ - κ₁) *
      (κ₁ - darkKappaHatMinus σ ρ₁ ρ₂) ∧
    darkKappaHatMinus σ ρ₁ ρ₂ < κ₁ ∧ κ₁ < darkKappaHatPlus σ ρ₁ ρ₂ := by
  intro κ₁
  have hre := (darkConstraint_re_im hσ).mp hdc
  have hdisc : 0 < σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) :=
    darkConstraint_disc_pos hσ ha₁ hα hdc
  have hr_ne : 1 + σ * ρ₁ * ρ₂ ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hdisc; exact lt_irrefl 0 hdisc
  have hsum_pos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hκ₁_ne : κ₁ ≠ 0 := by
    simp only [κ₁, darkVelocity_apply]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hρ₁)) hr_ne)
      (mul_ne_zero (pow_ne_zero 2 hρ₂) hsum_pos.ne')
  have hab_sq : a₁ ^ 2 + b₁ ^ 2 = α * (1 + σ * ρ₁ * ρ₂) * (2 * b₁ - α) := by
    linear_combination hre
  have hb₁_eq : b₁ = (α / 2) * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2)) := by
    have hκdef : κ₁ * (ρ₂ ^ 2 * (a₁ ^ 2 + b₁ ^ 2)) = α ^ 2 * ρ₁ ^ 2 * (1 + σ * ρ₁ * ρ₂) := by
      simp only [κ₁, darkVelocity_apply]; field_simp
    rw [hab_sq] at hκdef
    have hden_ne : κ₁ * ρ₂ ^ 2 ≠ 0 := mul_ne_zero hκ₁_ne (pow_ne_zero 2 hρ₂)
    have h2b : 2 * b₁ - α = α * ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2) := by
      rw [eq_div_iff hden_ne]
      have hmul : (2 * b₁ - α) * (κ₁ * ρ₂ ^ 2) * (α * (1 + σ * ρ₁ * ρ₂)) =
          (α * ρ₁ ^ 2) * (α * (1 + σ * ρ₁ * ρ₂)) := by
        linear_combination hκdef
      exact mul_right_cancel₀ (mul_ne_zero hα hr_ne) hmul
    have h2b' : 2 * b₁ = α + α * ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2) := by linarith
    linarith [show (α / 2) * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2)) =
        (α + α * ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2)) / 2 by ring]
  have hrt_sq : Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)) ^ 2 =
      σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂) := Real.sq_sqrt hdisc.le
  have ha₁_eq : a₁ ^ 2 = (α ^ 2 / (4 * κ₁ ^ 2)) * (darkKappaHatPlus σ ρ₁ ρ₂ - κ₁) *
      (κ₁ - darkKappaHatMinus σ ρ₁ ρ₂) := by
    have ha₁_step : a₁ ^ 2 = α * (1 + σ * ρ₁ * ρ₂) * (2 * b₁ - α) - b₁ ^ 2 := by
      linarith [hab_sq]
    rw [ha₁_step, hb₁_eq]
    simp only [darkKappaHatPlus_apply, darkKappaHatMinus_apply]
    field_simp
    linear_combination -16 * ρ₁ ^ 4 * hrt_sq
  have hk_ord : darkKappaHatMinus σ ρ₁ ρ₂ ≤ darkKappaHatPlus σ ρ₁ ρ₂ := by
    simp only [darkKappaHatMinus_apply, darkKappaHatPlus_apply]
    have hrt_nonneg : 0 ≤ Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)) := Real.sqrt_nonneg _
    have hratio : 0 ≤ ρ₁ ^ 2 / ρ₂ ^ 2 := by positivity
    nlinarith
  have ha₁_pos : 0 < a₁ ^ 2 := sq_pos_iff.mpr ha₁
  have hprod_pos : 0 < (darkKappaHatPlus σ ρ₁ ρ₂ - κ₁) * (κ₁ - darkKappaHatMinus σ ρ₁ ρ₂) := by
    have hpre : 0 < α ^ 2 / (4 * κ₁ ^ 2) := by positivity
    rw [ha₁_eq, mul_assoc] at ha₁_pos
    exact pos_of_mul_pos_right ha₁_pos hpre.le
  rcases mul_pos_iff.mp hprod_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hb₁_eq, ha₁_eq, by linarith, by linarith⟩
  · linarith

/-- Concrete counterexample refuting the literal printed `α`-scaling expressions at
`MTDarkBright20211108.tex:1093, 1097, 1111, 1113, 1125, 1127, 1128`. -/
theorem darkAlphaScaling_literal_counterexamples :
    let σ : ℝ := 1
    let ρ₁ : ℝ := 2
    let ρ₂ : ℝ := 3
    let α : ℝ := 5
    let b₁ : ℝ := 45
    let a₁ : ℝ := Real.sqrt 950
    let κ₁ := darkVelocity σ ρ₁ ρ₂ α a₁ b₁
    let Δ₁PlusLit := (ρ₁ ^ 2 + α * κ₁ * ρ₂ ^ 2 +
      2 * Real.sqrt (α * κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) / (ρ₁ * ρ₂)
    let Δ₁MinusLit := (ρ₁ ^ 2 + α * κ₁ * ρ₂ ^ 2 -
      2 * Real.sqrt (α * κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2)) / (ρ₁ * ρ₂)
    DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ)) ∧
    DarkConstraint σ ρ₁ ρ₂ α (((-a₁ : ℝ) : ℂ) + I * (b₁ : ℂ)) ∧
    ((1 / 2 : ℝ) * (α + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2)) ≠ b₁) ∧
    ((ρ₁ ^ 2 / (α * ρ₂ ^ 2)) *
      (1 + 2 * σ * ρ₁ * ρ₂ + 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) ≠
      darkKappaHatPlus σ ρ₁ ρ₂) ∧
    ((ρ₁ ^ 2 / (α * ρ₂ ^ 2)) *
      (1 + 2 * σ * ρ₁ * ρ₂ - 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) ≠
      darkKappaHatMinus σ ρ₁ ρ₂) ∧
    (Δ₁PlusLit ≠ darkDeltaPlus ρ₁ ρ₂ κ₁) ∧
    (Δ₁PlusLit / (α * κ₁) ≠ darkDeltaPlus ρ₁ ρ₂ κ₁ / κ₁) ∧
    (Δ₁MinusLit ≠ darkDeltaMinus ρ₁ ρ₂ κ₁) ∧
    (Δ₁MinusLit / (α * κ₁) ≠ darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁) ∧
    ((1 + ρ₁ * ρ₂) * ρ₁ ^ 2 / (α * ρ₂ ^ 2) ≠ darkKappaZeroU ρ₁ ρ₂) ∧
    (ρ₁ ^ 2 / (α * ρ₂ ^ 2 * (1 + ρ₁ * ρ₂)) ≠ darkKappaZeroV ρ₁ ρ₂) := by
  intro σ ρ₁ ρ₂ α b₁ a₁ κ₁ Δ₁PlusLit Δ₁MinusLit
  have ha₁_sq : a₁ ^ 2 = 950 := Real.sq_sqrt (by norm_num)
  have hdc1 : DarkConstraint σ ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ)) := by
    rw [darkConstraint_re_im (Or.inl rfl)]
    dsimp [σ, ρ₁, ρ₂, α, b₁]; rw [ha₁_sq]; norm_num
  have hdc2 : DarkConstraint σ ρ₁ ρ₂ α (((-a₁ : ℝ) : ℂ) + I * (b₁ : ℂ)) := by
    rw [darkConstraint_re_im (Or.inl rfl)]
    dsimp [σ, ρ₁, ρ₂, α, b₁]; rw [neg_sq, ha₁_sq]; norm_num
  have hκ₁_val : κ₁ = 4 / 153 := by
    simp only [κ₁, darkVelocity_apply, σ, ρ₁, ρ₂, α, b₁]; rw [ha₁_sq]; norm_num
  have hdisc_pos : 0 < 1 + 2 * σ * ρ₁ * ρ₂ +
      2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)) := by
    dsimp [σ, ρ₁, ρ₂]; positivity
  have hdisc_neg : 0 < 1 + 2 * σ * ρ₁ * ρ₂ -
      2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂)) := by
    have hsq : (2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) ^ 2 <
        (1 + 2 * σ * ρ₁ * ρ₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num [σ, ρ₁, ρ₂])]
      dsimp [σ, ρ₁, ρ₂]; norm_num
    nlinarith [Real.sqrt_nonneg (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))]
  have hrt7 : 0 < Real.sqrt (7 / 17) := Real.sqrt_pos.mpr (by norm_num)
  have hrt5 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt7_gt : 1 / 2 < Real.sqrt (7 / 17) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt7_lt : Real.sqrt (7 / 17) < 2 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad_lit : Real.sqrt (α * κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2) =
      4 * Real.sqrt 5 * Real.sqrt (7 / 17) := by
    rw [hκ₁_val]
    have hfac : α * (4 / 153) * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2 =
        4 ^ 2 * (5 * (7 / 17)) := by dsimp [σ, ρ₁, ρ₂, α]; norm_num
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have hrad_true : Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2) =
      4 * Real.sqrt (7 / 17) := by
    rw [hκ₁_val]
    have hfac : (4 / 153) * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2 = 4 ^ 2 * (7 / 17) := by
      dsimp [σ, ρ₁, ρ₂]; norm_num
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨hdc1, hdc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hκ₁_val]; dsimp [ρ₁, ρ₂, α, b₁]; norm_num
  · simp only [darkKappaHatPlus_apply]
    intro h
    have h1 : (ρ₁ ^ 2 / (α * ρ₂ ^ 2)) *
        (1 + 2 * σ * ρ₁ * ρ₂ + 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) <
        (ρ₁ ^ 2 / ρ₂ ^ 2) *
        (1 + 2 * σ * ρ₁ * ρ₂ + 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) := by
      gcongr; dsimp [ρ₁, ρ₂, α]; norm_num
    linarith
  · simp only [darkKappaHatMinus_apply]
    intro h
    have h1 : (ρ₁ ^ 2 / (α * ρ₂ ^ 2)) *
        (1 + 2 * σ * ρ₁ * ρ₂ - 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) <
        (ρ₁ ^ 2 / ρ₂ ^ 2) *
        (1 + 2 * σ * ρ₁ * ρ₂ - 2 * Real.sqrt (σ * ρ₁ * ρ₂ * (1 + σ * ρ₁ * ρ₂))) := by
      gcongr; dsimp [ρ₁, ρ₂, α]; norm_num
    linarith
  · dsimp only [Δ₁PlusLit]; rw [darkDeltaPlus_apply, hrad_lit, hrad_true, hκ₁_val]
    dsimp [ρ₁, ρ₂, α]; intro h
    have hlt : 4 * Real.sqrt (7 / 17) < 4 * Real.sqrt 5 * Real.sqrt (7 / 17) := by nlinarith
    linarith
  · dsimp only [Δ₁PlusLit]; rw [darkDeltaPlus_apply, hrad_lit, hrad_true, hκ₁_val]
    dsimp [ρ₁, ρ₂, α]; intro h
    ring_nf at h
    have hrt5_lt : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  · dsimp only [Δ₁MinusLit]; rw [darkDeltaMinus_apply, hrad_lit, hrad_true, hκ₁_val]
    dsimp [ρ₁, ρ₂, α]; intro h
    nlinarith
  · dsimp only [Δ₁MinusLit]; rw [darkDeltaMinus_apply, hrad_lit, hrad_true, hκ₁_val]
    dsimp [ρ₁, ρ₂, α]; intro h
    ring_nf at h
    nlinarith
  · rw [darkKappaZeroU_apply]; dsimp [ρ₁, ρ₂, α]; norm_num
  · rw [darkKappaZeroV_apply]; dsimp [ρ₁, ρ₂, α]; norm_num

private lemma darkCenter_normSq_eval {ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α) (ha₁ : a₁ ≠ 0)
    (x t : ℝ) (hc : 2 * darkEta 1 ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + 2 * darkDeltaPrime a₁ b₁ = 0) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let R := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    Complex.normSq (multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t) =
      ρ₁ ^ 2 + 2 * Real.sign a₁ * α * ρ₁ ^ 2 * (R + Real.sign a₁ * b₁) /
        (a₁ ^ 2 + (b₁ - α) ^ 2) ∧
    Complex.normSq (multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ ξ₁₀) x t) =
      ρ₂ ^ 2 + 2 * Real.sign a₁ * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 * (R + Real.sign a₁ * b₁) /
        (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2) := by
  intro p₁ ξ₁₀ R
  have hδ' : Real.exp (4 * darkDeltaPrime a₁ b₁) = (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) := by
    rw [darkDeltaPrime_apply, show 4 * (1 / 4 * Real.log _) = Real.log _ by ring,
      Real.exp_log (by positivity)]
  have hu := darkOne_normSq_u (σ := 1) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α)
    (a₁ := a₁) (b₁ := b₁) (η₁₀ := η₁₀) (θ₁₀ := θ₁₀)
    hρ₁.ne' hρ₂.ne' hα.ne' ha₁ hδ' x t
  have hv := darkOne_normSq_v (σ := 1) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (α := α)
    (a₁ := a₁) (b₁ := b₁) (η₁₀ := η₁₀) (θ₁₀ := θ₁₀)
    hρ₁.ne' hρ₂.ne' hα.ne' ha₁ hδ' x t
  dsimp only at hu hv
  rw [hc, Real.cosh_zero] at hu hv
  have hR_sq : R ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sign a₁ ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero a₁ ha₁ with hs | hs <;> simp [hs]
  have hdiff : (R - Real.sign a₁ * b₁) * (R + Real.sign a₁ * b₁) = a₁ ^ 2 := by
    calc (R - Real.sign a₁ * b₁) * (R + Real.sign a₁ * b₁)
        = R ^ 2 - Real.sign a₁ ^ 2 * b₁ ^ 2 := by ring
      _ = (a₁ ^ 2 + b₁ ^ 2) - 1 * b₁ ^ 2 := by rw [hR_sq, hs_sq]
      _ = a₁ ^ 2 := by ring
  have ha₁_sq_ne : a₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁
  have hR_sub_ne : R - Real.sign a₁ * b₁ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hdiff; exact ha₁_sq_ne hdiff.symm
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hsub_div_ne : 1 - Real.sign a₁ * b₁ / R ≠ 0 := by
    rw [one_sub_div hR_ne]; exact div_ne_zero hR_sub_ne hR_ne
  have hinv_eq : 1 / (1 - Real.sign a₁ * b₁ / R) = R * (R + Real.sign a₁ * b₁) / a₁ ^ 2 := by
    rw [div_eq_div_iff hsub_div_ne ha₁_sq_ne, one_mul, one_sub_div hR_ne]
    field_simp [hR_ne]
    linear_combination -hdiff
  rw [hinv_eq] at hu hv
  have hD1_ne : a₁ ^ 2 + (b₁ - α) ^ 2 ≠ 0 := by positivity
  have hD2_ne : a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2 ≠ 0 := by positivity
  constructor
  · rw [hu]; field_simp; ring
  · rw [hv]; simp only [one_mul]; field_simp; ring

private lemma darkDelta_from_params {ρ₁ ρ₂ α a₁ b₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α) (ha₁ : a₁ ≠ 0)
    (hdc : DarkConstraint 1 ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))) :
    let κ₁ := darkVelocity 1 ρ₁ ρ₂ α a₁ b₁
    let R := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    2 * α * ρ₁ ^ 2 * (R + b₁) / (a₁ ^ 2 + (b₁ - α) ^ 2) = darkDeltaPlus ρ₁ ρ₂ κ₁ ∧
    2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 * (R + b₁) / (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2) =
      darkDeltaPlus ρ₁ ρ₂ κ₁ / κ₁ ∧
    -(2 * α * ρ₁ ^ 2 * (R - b₁) / (a₁ ^ 2 + (b₁ - α) ^ 2)) = darkDeltaMinus ρ₁ ρ₂ κ₁ ∧
    -(2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 * (R - b₁) / (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2)) =
      darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁ := by
  intro κ₁ R
  obtain ⟨hb₁_eq, _⟩ := darkVelocity_repaired_params (Or.inl rfl) hρ₁.ne' hρ₂.ne' hα.ne' ha₁ hdc
  have hre := (darkConstraint_re_im (Or.inl rfl)).mp hdc
  simp only [one_mul] at hb₁_eq hre
  have hκ₁_pos : 0 < κ₁ := by simp only [κ₁, darkVelocity_apply]; positivity
  have hκ₁_ne : κ₁ ≠ 0 := hκ₁_pos.ne'
  have hab_eq : a₁ ^ 2 + b₁ ^ 2 = α ^ 2 * ρ₁ ^ 2 * (1 + ρ₁ * ρ₂) / (κ₁ * ρ₂ ^ 2) := by
    simp only [κ₁, darkVelocity_apply]
    have hsum_ne : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
    field_simp
  have hR_eq : R = α * ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) / (ρ₂ * Real.sqrt κ₁) := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), hab_eq, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hκ₁_pos.le]
    ring
  have hD1_eq : a₁ ^ 2 + (b₁ - α) ^ 2 = α ^ 2 * ρ₁ ^ 3 / (κ₁ * ρ₂) := by
    have hab1 : a₁ ^ 2 + (b₁ - α) ^ 2 = α * ρ₁ * ρ₂ * (2 * b₁ - α) := by linear_combination hre
    rw [hab1, hb₁_eq]; field_simp; ring
  have hD2_eq : a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2 = ρ₁ * ρ₂ * (1 + ρ₁ * ρ₂) * α ^ 2 := by
    linear_combination hre
  have hrad_eq : Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2) =
      ρ₁ * ρ₂ * Real.sqrt κ₁ * Real.sqrt (1 + ρ₁ * ρ₂) := by
    rw [show κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2 =
        (ρ₁ * ρ₂) ^ 2 * (κ₁ * (1 + ρ₁ * ρ₂)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul hκ₁_pos.le]
    ring
  have hrt_κ : Real.sqrt κ₁ ≠ 0 := (Real.sqrt_pos.mpr hκ₁_pos).ne'
  have hsq_κ : Real.sqrt κ₁ ^ 2 = κ₁ := Real.sq_sqrt hκ₁_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD1_eq, hR_eq, hb₁_eq, darkDeltaPlus_apply, hrad_eq]
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    have h1 : κ₁ = rk ^ 2 := (Real.sq_sqrt hκ₁_pos.le).symm
    change 2 * α * ρ₁ ^ 2 * (α * ρ₁ * r1 / (ρ₂ * rk) + α / 2 * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2))) /
        (α ^ 2 * ρ₁ ^ 3 / (κ₁ * ρ₂)) =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂)
    rw [h1]
    field_simp
    ring
  · rw [hD2_eq, hR_eq, hb₁_eq, darkDeltaPlus_apply, hrad_eq]
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    have h1 : κ₁ = rk ^ 2 := (Real.sq_sqrt hκ₁_pos.le).symm
    change 2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 *
        (α * ρ₁ * r1 / (ρ₂ * rk) + α / 2 * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2))) /
        (ρ₁ * ρ₂ * (1 + ρ₁ * ρ₂) * α ^ 2) =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) / κ₁
    rw [h1]
    field_simp
    ring
  · rw [hD1_eq, hR_eq, hb₁_eq, darkDeltaMinus_apply, hrad_eq]
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    have h1 : κ₁ = rk ^ 2 := (Real.sq_sqrt hκ₁_pos.le).symm
    change -(2 * α * ρ₁ ^ 2 * (α * ρ₁ * r1 / (ρ₂ * rk) - α / 2 * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2))) /
        (α ^ 2 * ρ₁ ^ 3 / (κ₁ * ρ₂))) =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂)
    rw [h1]
    field_simp
    ring
  · rw [hD2_eq, hR_eq, hb₁_eq, darkDeltaMinus_apply, hrad_eq]
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    have h1 : κ₁ = rk ^ 2 := (Real.sq_sqrt hκ₁_pos.le).symm
    change -(2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 *
        (α * ρ₁ * r1 / (ρ₂ * rk) - α / 2 * (1 + ρ₁ ^ 2 / (κ₁ * ρ₂ ^ 2))) /
        (ρ₁ * ρ₂ * (1 + ρ₁ * ρ₂) * α ^ 2)) =
      (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) / κ₁
    rw [h1]
    field_simp
    ring

private lemma darkDeltaMinus_sq_identities {ρ₁ ρ₂ κ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ₁ : 0 < κ₁) :
    ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ =
      (ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) - ρ₂ * Real.sqrt κ₁) ^ 2 / (ρ₁ * ρ₂) ∧
    ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁ =
      (ρ₁ / Real.sqrt κ₁ - ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂)) ^ 2 / (ρ₁ * ρ₂) := by
  have hrad_eq : Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2) =
      ρ₁ * ρ₂ * Real.sqrt κ₁ * Real.sqrt (1 + ρ₁ * ρ₂) := by
    rw [show κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2 =
        (ρ₁ * ρ₂) ^ 2 * (κ₁ * (1 + ρ₁ * ρ₂)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul hκ₁.le]
    ring
  have hrt_κ : Real.sqrt κ₁ ≠ 0 := (Real.sqrt_pos.mpr hκ₁).ne'
  rw [darkDeltaMinus_apply, hrad_eq]
  set rk := Real.sqrt κ₁
  set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
  have hsq1 : r1 ^ 2 = 1 + ρ₁ * ρ₂ := Real.sq_sqrt (by positivity)
  have hsq2 : rk ^ 2 = κ₁ := Real.sq_sqrt hκ₁.le
  change ρ₁ ^ 2 + (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) =
      (ρ₁ * r1 - ρ₂ * rk) ^ 2 / (ρ₁ * ρ₂) ∧
    ρ₂ ^ 2 + (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) / κ₁ =
      (ρ₁ / rk - ρ₂ * r1) ^ 2 / (ρ₁ * ρ₂)
  constructor
  · field_simp
    linear_combination -ρ₁ ^ 2 * hsq1 - ρ₂ ^ 2 * hsq2
  · rw [← hsq2]
    field_simp
    linear_combination -ρ₂ ^ 2 * rk ^ 2 * hsq1


/-- Case 1 (`a₁ > 0`, anti-dark soliton): peak amplitude-velocity formulas and center amplitudes
(`MTDarkBright20211108.tex:1106-1113`). -/
theorem darkAmplitude_case1 {ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α) (ha₁ : 0 < a₁)
    (hdc : DarkConstraint 1 ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))) :
    let κ₁ := darkVelocity 1 ρ₁ ρ₂ α a₁ b₁
    (Real.sqrt (ρ₁ ^ 2 + 2 * α * ρ₁ ^ 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + b₁) /
        (a₁ ^ 2 + (b₁ - α) ^ 2)) - ρ₁ = darkAmpUCase1 ρ₁ ρ₂ κ₁) ∧
    (Real.sqrt (ρ₂ ^ 2 + 2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + b₁) /
        (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2)) - ρ₂ = darkAmpVCase1 ρ₁ ρ₂ κ₁) ∧
    (∀ x t : ℝ, 2 * darkEta 1 ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + 2 * darkDeltaPrime a₁ b₁ = 0 →
      ‖multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
          (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ - ρ₁ = darkAmpUCase1 ρ₁ ρ₂ κ₁ ∧
      ‖multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
          (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ - ρ₂ = darkAmpVCase1 ρ₁ ρ₂ κ₁) := by
  intro κ₁
  obtain ⟨hdu, hdv, _, _⟩ := darkDelta_from_params hρ₁ hρ₂ hα (ne_of_gt ha₁) hdc
  refine ⟨by rw [darkAmpUCase1_apply, hdu], by rw [darkAmpVCase1_apply, hdv], fun x t hc ↦ ?_⟩
  obtain ⟨hnsu, hnsv⟩ := darkCenter_normSq_eval hρ₁ hρ₂ hα (ne_of_gt ha₁) x t hc
  rw [Real.sign_of_pos ha₁, one_mul] at hnsu hnsv
  have hκ₁_pos : 0 < κ₁ := div_pos
    (mul_pos (mul_pos (sq_pos_of_ne_zero hα.ne') (sq_pos_of_ne_zero hρ₁.ne')) (by positivity))
    (mul_pos (sq_pos_of_ne_zero hρ₂.ne') (by positivity))
  have hd_pos : 0 < darkDeltaPlus ρ₁ ρ₂ κ₁ := by
    rw [darkDeltaPlus_apply]
    exact div_pos (add_pos (add_pos (sq_pos_of_ne_zero hρ₁.ne')
      (mul_pos hκ₁_pos (sq_pos_of_ne_zero hρ₂.ne')))
      (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))) (mul_pos hρ₁ hρ₂)
  have hu_n : ‖multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      Real.sqrt (ρ₁ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, hnsu, Real.sq_sqrt (by positivity), ← hdu]
    ring
  have hv_n : ‖multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      Real.sqrt (ρ₂ ^ 2 + darkDeltaPlus ρ₁ ρ₂ κ₁ / κ₁) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, hnsv, Real.sq_sqrt (by positivity), ← hdv]
    ring
  rw [hu_n, hv_n, darkAmpUCase1_apply, darkAmpVCase1_apply]
  exact ⟨rfl, rfl⟩

/-- Case 2 (`a₁ < 0`, dark soliton): dip amplitude-velocity formulas and center amplitudes
(`MTDarkBright20211108.tex:1120-1127`). -/
theorem darkAmplitude_case2 {ρ₁ ρ₂ α a₁ b₁ η₁₀ θ₁₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α) (ha₁ : a₁ < 0)
    (hdc : DarkConstraint 1 ρ₁ ρ₂ α ((a₁ : ℂ) + I * (b₁ : ℂ))) :
    let κ₁ := darkVelocity 1 ρ₁ ρ₂ α a₁ b₁
    (ρ₁ - Real.sqrt (ρ₁ ^ 2 - 2 * α * ρ₁ ^ 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - b₁) /
        (a₁ ^ 2 + (b₁ - α) ^ 2)) = darkAmpUCase2 ρ₁ ρ₂ κ₁) ∧
    (ρ₂ - Real.sqrt (ρ₂ ^ 2 - 2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - b₁) /
        (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2)) = darkAmpVCase2 ρ₁ ρ₂ κ₁) ∧
    (∀ x t : ℝ, 2 * darkEta 1 ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + 2 * darkDeltaPrime a₁ b₁ = 0 →
      ρ₁ - ‖multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
          (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ = darkAmpUCase2 ρ₁ ρ₂ κ₁ ∧
      ρ₂ - ‖multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
          (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ = darkAmpVCase2 ρ₁ ρ₂ κ₁) := by
  intro κ₁
  obtain ⟨_, _, hdu, hdv⟩ := darkDelta_from_params hρ₁ hρ₂ hα (ne_of_lt ha₁) hdc
  have hu_eq : ρ₁ - Real.sqrt (ρ₁ ^ 2 - 2 * α * ρ₁ ^ 2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - b₁) /
      (a₁ ^ 2 + (b₁ - α) ^ 2)) = darkAmpUCase2 ρ₁ ρ₂ κ₁ := by
    rw [darkAmpUCase2_apply, ← hdu]; ring_nf
  have hv_eq : ρ₂ - Real.sqrt (ρ₂ ^ 2 - 2 * α * (1 + ρ₁ * ρ₂) * ρ₂ ^ 2 *
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - b₁) / (a₁ ^ 2 + (b₁ - α - α * ρ₁ * ρ₂) ^ 2)) =
      darkAmpVCase2 ρ₁ ρ₂ κ₁ := by
    rw [darkAmpVCase2_apply, ← hdv]; ring_nf
  refine ⟨hu_eq, hv_eq, fun x t hc ↦ ?_⟩
  obtain ⟨hnsu, hnsv⟩ := darkCenter_normSq_eval hρ₁ hρ₂ hα (ne_of_lt ha₁) x t hc
  rw [Real.sign_of_neg ha₁] at hnsu hnsv
  have hκ₁_pos : 0 < κ₁ := div_pos
    (mul_pos (mul_pos (sq_pos_of_ne_zero hα.ne') (sq_pos_of_ne_zero hρ₁.ne')) (by positivity))
    (mul_pos (sq_pos_of_ne_zero hρ₂.ne')
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_lt ha₁)) (sq_nonneg b₁)))
  obtain ⟨hsq_u, hsq_v⟩ := darkDeltaMinus_sq_identities hρ₁ hρ₂ hκ₁_pos
  have hnsu' : Complex.normSq (multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t) = ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ := by
    rw [hnsu, ← hdu]; ring
  have hnsv' : Complex.normSq (multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t) = ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁ := by
    rw [hnsv, ← hdv]; ring
  have hu_n : ‖multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      Real.sqrt (ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, hnsu', Real.sq_sqrt (by rw [hsq_u]; positivity)]
  have hv_n : ‖multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ))
      (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t‖ =
      Real.sqrt (ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ κ₁ / κ₁) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, hnsv', Real.sq_sqrt (by rw [hsq_v]; positivity)]
  rw [hu_n, hv_n, darkAmpUCase2_apply, darkAmpVCase2_apply]
  exact ⟨rfl, rfl⟩

/-- Ordering of critical and extremal dark-soliton velocities
`0 < k̂₁^- < k₀^v < k₀^u < k̂₁^+` (`MTDarkBright20211108.tex:1097, 1128`). -/
theorem darkKappa_ordering {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 < darkKappaHatMinus 1 ρ₁ ρ₂ ∧
    darkKappaHatMinus 1 ρ₁ ρ₂ < darkKappaZeroV ρ₁ ρ₂ ∧
    darkKappaZeroV ρ₁ ρ₂ < darkKappaZeroU ρ₁ ρ₂ ∧
    darkKappaZeroU ρ₁ ρ₂ < darkKappaHatPlus 1 ρ₁ ρ₂ := by
  set s := ρ₁ * ρ₂
  have hs : 0 < s := mul_pos hρ₁ hρ₂
  set R := Real.sqrt (s * (1 + s))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = s * (1 + s) := Real.sq_sqrt (by positivity)
  have hpre : 0 < ρ₁ ^ 2 / ρ₂ ^ 2 := by positivity
  have h1 : 0 < 1 + 2 * s - 2 * R := by
    have hlt : (2 * R) ^ 2 < (1 + 2 * s) ^ 2 := by rw [mul_pow, hR_sq]; nlinarith
    nlinarith
  have h2 : (1 + s) * (1 + 2 * s - 2 * R) < 1 := by
    have hlt : (3 * s + 2 * s ^ 2) ^ 2 < (2 * (1 + s) * R) ^ 2 := by
      rw [mul_pow, mul_pow, hR_sq]; nlinarith [sq_nonneg s]
    have hlt' : 3 * s + 2 * s ^ 2 < 2 * (1 + s) * R := by nlinarith
    nlinarith
  have h3 : 1 / (1 + s) < 1 + s := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  rw [darkKappaHatMinus_apply, darkKappaZeroV_apply, darkKappaZeroU_apply, darkKappaHatPlus_apply]
  have hkm : (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 + 2 * 1 * ρ₁ * ρ₂ -
      2 * Real.sqrt (1 * ρ₁ * ρ₂ * (1 + 1 * ρ₁ * ρ₂))) =
      (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 + 2 * s - 2 * R) := by
    simp only [s, R, one_mul, mul_assoc]
  have hkp : (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 + 2 * 1 * ρ₁ * ρ₂ +
      2 * Real.sqrt (1 * ρ₁ * ρ₂ * (1 + 1 * ρ₁ * ρ₂))) =
      (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 + 2 * s + 2 * R) := by
    simp only [s, R, one_mul, mul_assoc]
  have hkv : ρ₁ ^ 2 / (ρ₂ ^ 2 * (1 + ρ₁ * ρ₂)) = (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 / (1 + s)) := by
    dsimp [s]; field_simp
  have hku : (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 / ρ₂ ^ 2 = (ρ₁ ^ 2 / ρ₂ ^ 2) * (1 + s) := by
    dsimp [s]; field_simp
  rw [hkm, hkp, hkv, hku]
  refine ⟨mul_pos hpre h1,
    mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mpr (by linarith)) hpre,
    mul_lt_mul_of_pos_left h3 hpre, mul_lt_mul_of_pos_left (by linarith) hpre⟩

private lemma darkAmpCase1_closed {ρ₁ ρ₂ κ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ₁ : 0 < κ₁) :
    darkAmpUCase1 ρ₁ ρ₂ κ₁ =
      (ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) + ρ₂ * Real.sqrt κ₁) / Real.sqrt (ρ₁ * ρ₂) - ρ₁ ∧
    darkAmpVCase1 ρ₁ ρ₂ κ₁ =
      (ρ₁ / Real.sqrt κ₁ + ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂)) / Real.sqrt (ρ₁ * ρ₂) - ρ₂ := by
  have hrad_eq : Real.sqrt (κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2) =
      ρ₁ * ρ₂ * Real.sqrt κ₁ * Real.sqrt (1 + ρ₁ * ρ₂) := by
    rw [show κ₁ * (1 + ρ₁ * ρ₂) * ρ₁ ^ 2 * ρ₂ ^ 2 =
        (ρ₁ * ρ₂) ^ 2 * (κ₁ * (1 + ρ₁ * ρ₂)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hκ₁.le]
    ring
  have hrt_κ : Real.sqrt κ₁ ≠ 0 := (Real.sqrt_pos.mpr hκ₁).ne'
  have hrt_p : Real.sqrt (ρ₁ * ρ₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · rw [darkAmpUCase1_apply, darkDeltaPlus_apply, hrad_eq]
    congr 1
    rw [← Real.sqrt_sq (by positivity :
        0 ≤ (ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) + ρ₂ * Real.sqrt κ₁) / Real.sqrt (ρ₁ * ρ₂))]
    congr 1
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    set rp := Real.sqrt (ρ₁ * ρ₂)
    have hsq1 : r1 ^ 2 = 1 + ρ₁ * ρ₂ := Real.sq_sqrt (by positivity)
    have hsq2 : rk ^ 2 = κ₁ := Real.sq_sqrt hκ₁.le
    have hsq3 : rp ^ 2 = ρ₁ * ρ₂ := Real.sq_sqrt (by positivity)
    change ρ₁ ^ 2 + (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) =
      ((ρ₁ * r1 + ρ₂ * rk) / rp) ^ 2
    rw [← hsq2, div_pow, hsq3]
    field_simp
    linear_combination -ρ₁ ^ 2 * hsq1
  · rw [darkAmpVCase1_apply, darkDeltaPlus_apply, hrad_eq]
    congr 1
    rw [← Real.sqrt_sq (by positivity :
        0 ≤ (ρ₁ / Real.sqrt κ₁ + ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂)) / Real.sqrt (ρ₁ * ρ₂))]
    congr 1
    set rk := Real.sqrt κ₁
    set r1 := Real.sqrt (1 + ρ₁ * ρ₂)
    set rp := Real.sqrt (ρ₁ * ρ₂)
    have hsq1 : r1 ^ 2 = 1 + ρ₁ * ρ₂ := Real.sq_sqrt (by positivity)
    have hsq2 : rk ^ 2 = κ₁ := Real.sq_sqrt hκ₁.le
    have hsq3 : rp ^ 2 = ρ₁ * ρ₂ := Real.sq_sqrt (by positivity)
    change ρ₂ ^ 2 + (ρ₁ ^ 2 + κ₁ * ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂ * rk * r1)) / (ρ₁ * ρ₂) / κ₁ =
      ((ρ₁ / rk + ρ₂ * r1) / rp) ^ 2
    rw [← hsq2, div_pow, hsq3]
    field_simp
    linear_combination -ρ₂ ^ 2 * rk ^ 2 * hsq1

private lemma darkAmpCase2_closed {ρ₁ ρ₂ κ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hκ₁ : 0 < κ₁) :
    darkAmpUCase2 ρ₁ ρ₂ κ₁ =
      ρ₁ - |ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) - ρ₂ * Real.sqrt κ₁| / Real.sqrt (ρ₁ * ρ₂) ∧
    darkAmpVCase2 ρ₁ ρ₂ κ₁ =
      ρ₂ - |ρ₁ / Real.sqrt κ₁ - ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂)| / Real.sqrt (ρ₁ * ρ₂) := by
  obtain ⟨hu, hv⟩ := darkDeltaMinus_sq_identities hρ₁ hρ₂ hκ₁
  constructor
  · rw [darkAmpUCase2_apply, hu, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  · rw [darkAmpVCase2_apply, hv, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]

/-- Case 1 monotonicity (`MTDarkBright20211108.tex:1114`, Figure 4(a)):
on `(k̂₁^-, k̂₁^+)`, `A_u` is strictly increasing and `A_v` is strictly decreasing. -/
theorem darkAmplitude_case1_mono {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    StrictMonoOn (darkAmpUCase1 ρ₁ ρ₂)
      (Set.Ioo (darkKappaHatMinus 1 ρ₁ ρ₂) (darkKappaHatPlus 1 ρ₁ ρ₂)) ∧
    StrictAntiOn (darkAmpVCase1 ρ₁ ρ₂)
      (Set.Ioo (darkKappaHatMinus 1 ρ₁ ρ₂) (darkKappaHatPlus 1 ρ₁ ρ₂)) := by
  have hk_min : 0 < darkKappaHatMinus 1 ρ₁ ρ₂ := (darkKappa_ordering hρ₁ hρ₂).1
  have hrt_p : 0 < Real.sqrt (ρ₁ * ρ₂) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_trans hk_min hx.1
    have hy_pos : 0 < y := lt_trans hk_min hy.1
    rw [(darkAmpCase1_closed hρ₁ hρ₂ hx_pos).1, (darkAmpCase1_closed hρ₁ hρ₂ hy_pos).1]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_trans hk_min hx.1
    have hy_pos : 0 < y := lt_trans hk_min hy.1
    rw [(darkAmpCase1_closed hρ₁ hρ₂ hx_pos).2, (darkAmpCase1_closed hρ₁ hρ₂ hy_pos).2]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr

/-- Case 2 piecewise monotonicity (`MTDarkBright20211108.tex:1128`, Figure 4(b)):
`A_u` increases on `(k̂₁^-, k₀^u]` and decreases on `[k₀^u, k̂₁^+)`, while
`A_v` increases on `(k̂₁^-, k₀^v]` and decreases on `[k₀^v, k̂₁^+)`. -/
theorem darkAmplitude_case2_mono {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    StrictMonoOn (darkAmpUCase2 ρ₁ ρ₂)
      (Set.Ioc (darkKappaHatMinus 1 ρ₁ ρ₂) (darkKappaZeroU ρ₁ ρ₂)) ∧
    StrictAntiOn (darkAmpUCase2 ρ₁ ρ₂)
      (Set.Ico (darkKappaZeroU ρ₁ ρ₂) (darkKappaHatPlus 1 ρ₁ ρ₂)) ∧
    StrictMonoOn (darkAmpVCase2 ρ₁ ρ₂)
      (Set.Ioc (darkKappaHatMinus 1 ρ₁ ρ₂) (darkKappaZeroV ρ₁ ρ₂)) ∧
    StrictAntiOn (darkAmpVCase2 ρ₁ ρ₂)
      (Set.Ico (darkKappaZeroV ρ₁ ρ₂) (darkKappaHatPlus 1 ρ₁ ρ₂)) := by
  obtain ⟨hk_min, _, _, _⟩ := darkKappa_ordering hρ₁ hρ₂
  have hku_pos : 0 < darkKappaZeroU ρ₁ ρ₂ := by rw [darkKappaZeroU_apply]; positivity
  have hkv_pos : 0 < darkKappaZeroV ρ₁ ρ₂ := by rw [darkKappaZeroV_apply]; positivity
  have hrt_p : 0 < Real.sqrt (ρ₁ * ρ₂) := Real.sqrt_pos.mpr (by positivity)
  have hu_cmp : ∀ {κ : ℝ}, 0 < κ →
      (κ ≤ darkKappaZeroU ρ₁ ρ₂ → ρ₂ * Real.sqrt κ ≤ ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂)) ∧
      (darkKappaZeroU ρ₁ ρ₂ ≤ κ → ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) ≤ ρ₂ * Real.sqrt κ) := by
    intro κ hκ
    rw [darkKappaZeroU_apply]
    constructor <;> intro hk
    · have hm := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ρ₂ ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at hm
      have hsq_le : (ρ₂ * Real.sqrt κ) ^ 2 ≤ (ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (by positivity)]; linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
    · have hm := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ρ₂ ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at hm
      have hsq_le : (ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂)) ^ 2 ≤ (ρ₂ * Real.sqrt κ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (by positivity)]; linarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  have hv_cmp : ∀ {κ : ℝ}, 0 < κ →
      (κ ≤ darkKappaZeroV ρ₁ ρ₂ → ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂) ≤ ρ₁ / Real.sqrt κ) ∧
      (darkKappaZeroV ρ₁ ρ₂ ≤ κ → ρ₁ / Real.sqrt κ ≤ ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂)) := by
    intro κ hκ
    have hrt_κ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    rw [le_div_iff₀ hrt_κ, div_le_iff₀ hrt_κ, darkKappaZeroV_apply]
    constructor <;> intro hk
    · have hm := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ρ₂ ^ 2 * (1 + ρ₁ * ρ₂))
      rw [div_mul_cancel₀ _ (by positivity)] at hm
      have hsq_le : (ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂) * Real.sqrt κ) ^ 2 ≤ ρ₁ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (by positivity)]; linarith
      exact (sq_le_sq₀ (by positivity) hρ₁.le).mp hsq_le
    · have hm := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ρ₂ ^ 2 * (1 + ρ₁ * ρ₂))
      rw [div_mul_cancel₀ _ (by positivity)] at hm
      have hsq_le : ρ₁ ^ 2 ≤ (ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂) * Real.sqrt κ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt (by positivity)]; linarith
      exact (sq_le_sq₀ hρ₁.le (by positivity)).mp hsq_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_trans hk_min hx.1
    have hy_pos : 0 < y := lt_trans hk_min hy.1
    rw [(darkAmpCase2_closed hρ₁ hρ₂ hx_pos).1, (darkAmpCase2_closed hρ₁ hρ₂ hy_pos).1,
      abs_of_nonneg (sub_nonneg.mpr ((hu_cmp hx_pos).1 hx.2)),
      abs_of_nonneg (sub_nonneg.mpr ((hu_cmp hy_pos).1 hy.2))]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hku_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le hku_pos hy.1
    rw [(darkAmpCase2_closed hρ₁ hρ₂ hx_pos).1, (darkAmpCase2_closed hρ₁ hρ₂ hy_pos).1,
      abs_of_nonpos (sub_nonpos.mpr ((hu_cmp hx_pos).2 hx.1)),
      abs_of_nonpos (sub_nonpos.mpr ((hu_cmp hy_pos).2 hy.1))]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_trans hk_min hx.1
    have hy_pos : 0 < y := lt_trans hk_min hy.1
    rw [(darkAmpCase2_closed hρ₁ hρ₂ hx_pos).2, (darkAmpCase2_closed hρ₁ hρ₂ hy_pos).2,
      abs_of_nonneg (sub_nonneg.mpr ((hv_cmp hx_pos).1 hx.2)),
      abs_of_nonneg (sub_nonneg.mpr ((hv_cmp hy_pos).1 hy.2))]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hkv_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le hkv_pos hy.1
    rw [(darkAmpCase2_closed hρ₁ hρ₂ hx_pos).2, (darkAmpCase2_closed hρ₁ hρ₂ hy_pos).2,
      abs_of_nonpos (sub_nonpos.mpr ((hv_cmp hx_pos).2 hx.1)),
      abs_of_nonpos (sub_nonpos.mpr ((hv_cmp hy_pos).2 hy.1))]
    have hrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    gcongr

/-- Black soliton in component `u` at critical velocity `k₀^u` (`MTDarkBright20211108.tex:1129`). -/
theorem darkBlackSoliton_u {ρ₁ ρ₂ α : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α)
    (η₁₀ θ₁₀ : ℝ) :
    let a₁ := -α * Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) / (2 * (1 + ρ₁ * ρ₂))
    let b₁ := (2 + ρ₁ * ρ₂) * α / (2 * (1 + ρ₁ * ρ₂))
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    a₁ < 0 ∧
    DarkConstraint 1 ρ₁ ρ₂ α p₁ ∧
    darkVelocity 1 ρ₁ ρ₂ α a₁ b₁ = darkKappaZeroU ρ₁ ρ₂ ∧
    ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ (darkKappaZeroU ρ₁ ρ₂) = 0 ∧
    darkAmpUCase2 ρ₁ ρ₂ (darkKappaZeroU ρ₁ ρ₂) = ρ₁ ∧
    (∀ x t : ℝ, 2 * darkEta 1 ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + 2 * darkDeltaPrime a₁ b₁ = 0 →
      multiDarkU 1 1 ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t = 0) := by
  intro a₁ b₁ p₁
  have hs : 0 < ρ₁ * ρ₂ := mul_pos hρ₁ hρ₂
  have hrt_pos : 0 < Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) :=
    Real.sqrt_pos.mpr (by positivity)
  have hrt_sq : Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) ^ 2 = (4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂ :=
    Real.sq_sqrt (by positivity)
  have ha₁_neg : a₁ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hrt_pos) (by positivity)
  have hab_sq : a₁ ^ 2 + b₁ ^ 2 = α ^ 2 := by
    dsimp [a₁, b₁]
    rw [div_pow, div_pow, mul_pow, neg_sq, hrt_sq, ← add_div, div_eq_iff (by positivity)]
    ring
  have hdc : DarkConstraint 1 ρ₁ ρ₂ α p₁ := by
    rw [darkConstraint_re_im (Or.inl rfl)]
    dsimp [a₁, b₁]
    have hsub : (2 + ρ₁ * ρ₂) * α / (2 * (1 + ρ₁ * ρ₂)) - α * (1 + 1 * ρ₁ * ρ₂) =
        -(α * ρ₁ * ρ₂ * (3 + 2 * ρ₁ * ρ₂)) / (2 * (1 + ρ₁ * ρ₂)) := by
      field_simp; ring
    rw [hsub, div_pow, div_pow, mul_pow, neg_sq, hrt_sq, neg_sq, ← add_div,
      div_eq_iff (by positivity)]
    ring
  have hvel : darkVelocity 1 ρ₁ ρ₂ α a₁ b₁ = darkKappaZeroU ρ₁ ρ₂ := by
    rw [darkVelocity_apply, darkKappaZeroU_apply, hab_sq]
    field_simp
  have hku_pos : 0 < darkKappaZeroU ρ₁ ρ₂ := by rw [darkKappaZeroU_apply]; positivity
  have hzero : ρ₁ ^ 2 + darkDeltaMinus ρ₁ ρ₂ (darkKappaZeroU ρ₁ ρ₂) = 0 := by
    rw [(darkDeltaMinus_sq_identities hρ₁ hρ₂ hku_pos).1, darkKappaZeroU_apply]
    have hrt : ρ₂ * Real.sqrt ((1 + ρ₁ * ρ₂) * ρ₁ ^ 2 / ρ₂ ^ 2) =
        ρ₁ * Real.sqrt (1 + ρ₁ * ρ₂) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hρ₁.le, Real.sqrt_sq hρ₂.le]
      field_simp
    rw [hrt, sub_self, zero_pow two_ne_zero, zero_div]
  have hamp : darkAmpUCase2 ρ₁ ρ₂ (darkKappaZeroU ρ₁ ρ₂) = ρ₁ := by
    rw [darkAmpUCase2_apply, hzero, Real.sqrt_zero, sub_zero]
  refine ⟨ha₁_neg, hdc, hvel, hzero, hamp, fun x t hc ↦ ?_⟩
  have hca := (darkAmplitude_case2 hρ₁ hρ₂ hα ha₁_neg hdc (η₁₀ := η₁₀) (θ₁₀ := θ₁₀)).2.2 x t hc
  rw [hvel, hamp] at hca
  exact norm_eq_zero.mp (by linarith [hca.1])

/-- Black soliton in component `v` at critical velocity `k₀^v` (`MTDarkBright20211108.tex:1129`). -/
theorem darkBlackSoliton_v {ρ₁ ρ₂ α : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα : 0 < α)
    (η₁₀ θ₁₀ : ℝ) :
    let a₁ := (α / 2) * (-Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂))
    let b₁ := (α / 2) * (2 + ρ₁ * ρ₂)
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    a₁ < 0 ∧
    DarkConstraint 1 ρ₁ ρ₂ α p₁ ∧
    darkVelocity 1 ρ₁ ρ₂ α a₁ b₁ = darkKappaZeroV ρ₁ ρ₂ ∧
    ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ (darkKappaZeroV ρ₁ ρ₂) / darkKappaZeroV ρ₁ ρ₂ = 0 ∧
    darkAmpVCase2 ρ₁ ρ₂ (darkKappaZeroV ρ₁ ρ₂) = ρ₂ ∧
    (∀ x t : ℝ, 2 * darkEta 1 ρ₁ ρ₂ α a₁ b₁ η₁₀ x t + 2 * darkDeltaPrime a₁ b₁ = 0 →
      multiDarkV 1 1 ρ₁ ρ₂ α (fun _ ↦ p₁) (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t = 0) := by
  intro a₁ b₁ p₁
  have hs : 0 < ρ₁ * ρ₂ := mul_pos hρ₁ hρ₂
  have hrt_pos : 0 < Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) :=
    Real.sqrt_pos.mpr (by positivity)
  have hrt_sq : Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) ^ 2 = (4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂ :=
    Real.sq_sqrt (by positivity)
  have ha₁_neg : a₁ < 0 := mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hrt_pos)
  have hab_sq : a₁ ^ 2 + b₁ ^ 2 = α ^ 2 * (1 + ρ₁ * ρ₂) ^ 2 := by
    dsimp [a₁, b₁]
    calc (α / 2 * -Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂)) ^ 2 + (α / 2 * (2 + ρ₁ * ρ₂)) ^ 2
        = (α ^ 2 / 4) * (Real.sqrt ((4 + 3 * ρ₁ * ρ₂) * ρ₁ * ρ₂) ^ 2 + (2 + ρ₁ * ρ₂) ^ 2) := by
          ring
      _ = α ^ 2 * (1 + ρ₁ * ρ₂) ^ 2 := by rw [hrt_sq]; ring
  have hdc : DarkConstraint 1 ρ₁ ρ₂ α p₁ := by
    rw [darkConstraint_re_im (Or.inl rfl)]
    dsimp [a₁, b₁]
    rw [mul_pow, neg_sq, hrt_sq]
    ring
  have hvel : darkVelocity 1 ρ₁ ρ₂ α a₁ b₁ = darkKappaZeroV ρ₁ ρ₂ := by
    rw [darkVelocity_apply, darkKappaZeroV_apply, hab_sq]
    field_simp
  have hkv_pos : 0 < darkKappaZeroV ρ₁ ρ₂ := by rw [darkKappaZeroV_apply]; positivity
  have hzero : ρ₂ ^ 2 + darkDeltaMinus ρ₁ ρ₂ (darkKappaZeroV ρ₁ ρ₂) / darkKappaZeroV ρ₁ ρ₂ = 0 := by
    rw [(darkDeltaMinus_sq_identities hρ₁ hρ₂ hkv_pos).2, darkKappaZeroV_apply]
    have hrt : ρ₁ / Real.sqrt (ρ₁ ^ 2 / (ρ₂ ^ 2 * (1 + ρ₁ * ρ₂))) =
        ρ₂ * Real.sqrt (1 + ρ₁ * ρ₂) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hρ₁.le, Real.sqrt_sq hρ₂.le]
      have h1 : Real.sqrt (1 + ρ₁ * ρ₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    rw [hrt, sub_self, zero_pow two_ne_zero, zero_div]
  have hamp : darkAmpVCase2 ρ₁ ρ₂ (darkKappaZeroV ρ₁ ρ₂) = ρ₂ := by
    rw [darkAmpVCase2_apply, hzero, Real.sqrt_zero, sub_zero]
  refine ⟨ha₁_neg, hdc, hvel, hzero, hamp, fun x t hc ↦ ?_⟩
  have hca := (darkAmplitude_case2 hρ₁ hρ₂ hα ha₁_neg hdc (η₁₀ := η₁₀) (θ₁₀ := θ₁₀)).2.2 x t hc
  rw [hvel, hamp] at hca
  exact norm_eq_zero.mp (by linarith [hca.2])

end Papers.arxiv_2111_05718
