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
public import Papers.arxiv_2111_05718.BrightDynamics
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.BrightReduction
import Papers.arxiv_2111_05718.DeterminantCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Bright Soliton Limit and Two-Bright Soliton Solutions

This module formalizes the second part of Section 4.1 of Chen and Feng (`arXiv:2111.05718v1`,
`MTDarkBright20211108.tex:925-1025`):
1. The rational algebraic bright soliton limit `a₁ → 0` (`brightAlgebraicU`, `brightAlgebraicV`),
   verification of `IsMTSolution σ` for the repaired denominator `- i / b₁`, and a concrete
   counterexample (`brightAlgebraic_v_literal_counterexample`) refuting the printed `+ i / b₁`
   denominator in Eq. (`\ref{algebraic-soliton1}`) (`MTDarkBright20211108.tex:931`).
2. Explicit two-bright soliton (`N = 2`) tau functions `f, g, h` and an equal-velocity bound-state
   witness (Fig. 3(c)).

## Main declarations

* `Papers.arxiv_2111_05718.brightAlgebraicU`, `Papers.arxiv_2111_05718.brightAlgebraicV`
* `Papers.arxiv_2111_05718.brightAlgebraic_tendsto_of_exp`,
  `Papers.arxiv_2111_05718.brightAlgebraic_tendsto`,
  `Papers.arxiv_2111_05718.brightAlgebraic_isMTSolution`,
  `Papers.arxiv_2111_05718.brightAlgebraic_v_literal_counterexample`
* `Papers.arxiv_2111_05718.brightTwoC`, `Papers.arxiv_2111_05718.brightTwoC12`,
  `Papers.arxiv_2111_05718.brightTwoC1212`
* `Papers.arxiv_2111_05718.brightTwoSoliton_f_eq`,
  `Papers.arxiv_2111_05718.brightTwoSoliton_g_eq`,
  `Papers.arxiv_2111_05718.brightTwoSoliton_h_eq`,
  `Papers.arxiv_2111_05718.brightTwoSoliton_bound_state_witness`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Lines 925--941 -> `brightAlgebraicU`, `brightAlgebraicV`, `brightAlgebraic_tendsto`,
    `brightAlgebraic_isMTSolution`, `brightAlgebraic_v_literal_counterexample`
  - Lines 943--1025 -> `brightTwoSoliton_f_eq`, `brightTwoSoliton_g_eq`, `brightTwoSoliton_h_eq`,
    `brightTwoSoliton_bound_state_witness`

## Formalization notes

* Line 931: the printed denominator of `v` has `+ i / b₁` instead of
  `- i / b₁`; proved false at `(x, t) = (0, 0)` in `brightAlgebraic_v_literal_counterexample` and
  repaired in `brightAlgebraicV` / `brightAlgebraic_isMTSolution`.
* Line 1022 (Fig. 3(c) caption): minor parameter typo `\sigma_1 = -1` for `\sigma = -1`.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix Filter
open scoped Topology

private lemma star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) :=
  (Complex.exp_conj z).symm

private lemma star_ofReal (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

private lemma real_add_star_of_im (a b : ℝ) :
    ((a : ℂ) + I * (b : ℂ)) + star ((a : ℂ) + I * (b : ℂ)) = 2 * (a : ℂ) := by
  change _ + (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-! ### 4. Algebraic bright soliton (`a₁ → 0`) and Eq. (931) denominator sign repair -/

/-- Algebraic bright soliton component `u` (`\label{algebraic-soliton1}`,
`MTDarkBright20211108.tex:929`). -/
@[expose] noncomputable def brightAlgebraicU (σ b₁ x₀ θ'₁₀ sgn : ℝ) (x t : ℝ) : ℂ :=
  (sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ) *
    Complex.exp (I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ)))) /
    ((b₁ : ℂ) * (2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ)))

@[simp]
theorem brightAlgebraicU_apply (σ b₁ x₀ θ'₁₀ sgn : ℝ) (x t : ℝ) :
    brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t =
      (sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ) *
        Complex.exp (I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ)))) /
        ((b₁ : ℂ) * (2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ))) := rfl

/-- Repaired algebraic bright soliton component `v` (`\label{algebraic-soliton1}`,
`MTDarkBright20211108.tex:931`), repairing the printed denominator `+ i / b₁` to `- i / b₁`. -/
@[expose] noncomputable def brightAlgebraicV (σ b₁ x₀ θ'₁₀ sgn : ℝ) (x t : ℝ) : ℂ :=
  (sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ) *
    Complex.exp (I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ)))) /
    (2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ))

@[simp]
theorem brightAlgebraicV_apply (σ b₁ x₀ θ'₁₀ sgn : ℝ) (x t : ℝ) :
    brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t =
      (sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ) *
        Complex.exp (I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ)))) /
        (2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)) := rfl

/-- General algebraic limit `a → 0` (`a ≠ 0`) for any phase family `ξ₁₀ : ℝ → ℂ` satisfying
`exp(ξ₁₀ a) = -sgn * 2 * a * √(σ / b₁) * exp(a x₀ + i θ'₁₀)`
(`MTDarkBright20211108.tex:925-933`). -/
theorem brightAlgebraic_tendsto_of_exp {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {b₁ : ℝ} (hb₁ : 0 < σ / b₁) (x₀ θ'₁₀ : ℝ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ξ₁₀ : ℝ → ℂ)
    (hξ : ∀ a : ℝ, a ≠ 0 →
      Complex.exp (ξ₁₀ a) =
        -(sgn : ℂ) * 2 * (a : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
          Complex.exp ((a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ)))
    (x t : ℝ) :
    Tendsto (fun a : ℝ ↦ multiBrightU 1 σ (fun _ ↦ (a : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t)
      (𝓝[≠] 0) (𝓝 (brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t)) ∧
    Tendsto (fun a : ℝ ↦ multiBrightV 1 σ (fun _ ↦ (a : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t)
      (𝓝[≠] 0) (𝓝 (brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t)) := by
  have hb₁_ne : b₁ ≠ 0 := fun h ↦ by simp [h] at hb₁
  have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁_ne
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrt_sq : Real.sqrt (σ / b₁) ^ 2 = σ / b₁ := Real.sq_sqrt hb₁.le
  let p : ℝ → ℂ := fun a ↦ (a : ℂ) + I * (b₁ : ℂ)
  have hp_ne : ∀ a : ℝ, p a ≠ 0 := fun a h ↦
    hb₁_ne (by simpa [p] using congrArg Complex.im h)
  have hp_cont : Continuous p := Complex.continuous_ofReal.add continuous_const
  let E : ℝ → ℂ := fun a ↦ p a * (x : ℂ) - (1 / p a) * (t : ℂ) + (a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ)
  have hE_cont : Continuous E :=
    (((hp_cont.mul continuous_const).sub
      ((continuous_const.div hp_cont hp_ne).mul continuous_const)).add
      (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
  have hE0 : E 0 = I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ)) := by
    dsimp only [E, p]
    simp only [ofReal_zero, zero_add, zero_mul, add_zero]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  let W : ℝ → ℂ := fun a ↦ -2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) * Complex.exp (E a)
  have hW_lim : Tendsto W (𝓝[≠] 0) (𝓝 (W 0)) :=
    (continuous_const.mul (Complex.continuous_exp.comp hE_cont)).continuousWithinAt.tendsto
  have hW0_eq : W 0 = -2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
      Complex.exp (I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ))) := by
    dsimp only [W]; rw [hE0]
  let X : ℝ → ℝ := fun a ↦ x - t / (a ^ 2 + b₁ ^ 2) + x₀
  have hX_deriv : HasDerivAt X (0 : ℝ) 0 := by
    have hden : HasDerivAt (fun a : ℝ ↦ a ^ 2 + b₁ ^ 2) (0 : ℝ) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (b₁ ^ 2))
    have hdiv : HasDerivAt (fun a : ℝ ↦ t / (a ^ 2 + b₁ ^ 2)) (0 : ℝ) 0 := by
      simpa [div_eq_mul_inv] using (hden.inv (by positivity : (0 : ℝ) ^ 2 + b₁ ^ 2 ≠ 0)).const_mul t
    simpa [X] using ((hasDerivAt_const (0 : ℝ) x).sub hdiv).add_const x₀
  have h2aX_deriv : HasDerivAt (fun a : ℝ ↦ 2 * (a : ℂ) * (X a : ℂ)) (2 * (X 0 : ℂ)) 0 := by
    have ha : HasDerivAt (fun a : ℝ ↦ (a : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hXc : HasDerivAt (fun a : ℝ ↦ (X a : ℂ)) (0 : ℂ) 0 := hX_deriv.ofReal_comp
    have hmul := ha.mul hXc
    simp only [one_mul, ofReal_zero, zero_mul, add_zero] at hmul
    simpa [mul_assoc] using hmul.const_mul (2 : ℂ)
  have hexp_slope : Tendsto (fun a : ℝ ↦
      (a : ℂ)⁻¹ * (Complex.exp (2 * (a : ℂ) * (X a : ℂ)) - 1))
      (𝓝[≠] 0) (𝓝 (2 * (X 0 : ℂ))) := by
    have hs := h2aX_deriv.cexp.tendsto_slope_zero
    simpa [slope_def_module, Complex.real_smul] using hs
  let fDiv : ℝ → ℂ := fun a ↦
    -((a : ℂ)⁻¹ * (Complex.exp (2 * (a : ℂ) * (X a : ℂ)) - 1)) +
      (I / (b₁ : ℂ)) * Complex.exp (2 * (a : ℂ) * (X a : ℂ))
  have hexp_lim : Tendsto (fun a : ℝ ↦ Complex.exp (2 * (a : ℂ) * (X a : ℂ)))
      (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun a : ℝ ↦ Complex.exp (2 * (a : ℂ) * (X a : ℂ)))
        (𝓝[≠] 0) (𝓝 (Complex.exp (2 * ((0 : ℝ) : ℂ) * (X 0 : ℂ)))) :=
      h2aX_deriv.cexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hfDiv_lim : Tendsto fDiv (𝓝[≠] 0)
      (𝓝 (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)))) := by
    have hlim : Tendsto fDiv (𝓝[≠] 0) (𝓝 (-(2 * (X 0 : ℂ)) + (I / (b₁ : ℂ)) * 1)) :=
      hexp_slope.neg.add (tendsto_const_nhds.mul hexp_lim)
    have hX0 : (X 0 : ℂ) = (x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ) := by
      dsimp only [X]; push_cast; ring
    have heq : -(2 * (X 0 : ℂ)) + (I / (b₁ : ℂ)) * 1 =
        -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)) := by
      rw [hX0]; ring
    rwa [heq] at hlim
  have hfStarDiv_lim : Tendsto (fun a ↦ star (fDiv a)) (𝓝[≠] 0)
      (𝓝 (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ)))) := by
    have hlim : Tendsto (fun a ↦ star (fDiv a)) (𝓝[≠] 0)
        (𝓝 (star (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ))))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp hfDiv_lim
    have hstar_lim : star (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ))) =
        -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ)) := by
      change (starRingEnd ℂ) _ = _
      simp only [map_neg, map_sub, map_add, map_mul, map_div₀, map_pow, map_ofNat, conj_ofReal,
        conj_I]
      ring
    rwa [hstar_lim] at hlim
  have hfDiv_ev : ∀ᶠ a : ℝ in 𝓝[≠] 0,
      multiBrightF 1 σ (fun _ ↦ p a) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t = (a : ℂ) * fDiv a := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    have ha_c : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
    have hxi_exp : Complex.exp (multiBrightXi (p a) (ξ₁₀ a) x t) = (a : ℂ) * W a := by
      rw [multiBrightXi_apply, show p a * (x : ℂ) - (1 / p a) * (t : ℂ) + ξ₁₀ a =
        (p a * (x : ℂ) - (1 / p a) * (t : ℂ)) + ξ₁₀ a by ring, Complex.exp_add, hξ a ha]
      dsimp only [W, E]
      rw [show -(2 : ℂ) * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
          Complex.exp (p a * (x : ℂ) - 1 / p a * (t : ℂ) + (a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ)) =
        -(2 : ℂ) * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
          (Complex.exp (p a * (x : ℂ) - 1 / p a * (t : ℂ)) *
            Complex.exp ((a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ))) by
          rw [← Complex.exp_add]; ring_nf]
      ring
    have hE_sum : E a + star (E a) = 2 * (a : ℂ) * (X a : ℂ) := by
      have hab_ne : a ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
      have habc : ((a ^ 2 + b₁ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hab_ne
      have hinv : 1 / p a = ((a : ℂ) - I * (b₁ : ℂ)) / ((a ^ 2 + b₁ ^ 2 : ℝ) : ℂ) := by
        have hpa : (a : ℂ) + I * (b₁ : ℂ) ≠ 0 := hp_ne a
        dsimp only [p]
        field_simp
        push_cast
        rw [show ((a : ℂ) + I * (b₁ : ℂ)) * ((a : ℂ) - I * (b₁ : ℂ)) =
            (a : ℂ) ^ 2 - I ^ 2 * (b₁ : ℂ) ^ 2 by ring, I_sq]
        ring
      dsimp only [E, p, X]
      rw [hinv]
      change _ + (starRingEnd ℂ) _ = _
      simp only [map_add, map_sub, map_mul, map_div₀, conj_ofReal, conj_I]
      push_cast
      field_simp
      ring
    have hxi_star : Complex.exp (multiBrightXi (p a) (ξ₁₀ a) x t +
        star (multiBrightXi (p a) (ξ₁₀ a) x t)) =
        4 * (a : ℂ) ^ 2 * ((σ / b₁ : ℝ) : ℂ) * Complex.exp (2 * (a : ℂ) * (X a : ℂ)) := by
      rw [Complex.exp_add, hxi_exp, ← star_exp, hxi_exp]
      dsimp only [W]
      have hsc : star ((a : ℂ) * (-2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) * Complex.exp (E a))) =
          (a : ℂ) * (-2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) * Complex.exp (star (E a))) := by
        change (starRingEnd ℂ) _ = _
        simp only [map_mul, map_neg, conj_ofReal, ← Complex.star_def, star_exp]
        norm_num
      rw [hsc]
      have hexpE : Complex.exp (E a) * Complex.exp (star (E a)) =
        Complex.exp (2 * (a : ℂ) * (X a : ℂ)) := by
        rw [← Complex.exp_add, hE_sum]
      calc ((a : ℂ) * (-2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) * Complex.exp (E a))) *
            ((a : ℂ) * (-2 * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) * Complex.exp (star (E a))))
          = 4 * (a : ℂ) ^ 2 * ((sgn ^ 2 : ℝ) : ℂ) * ((Real.sqrt (σ / b₁) ^ 2 : ℝ) : ℂ) *
              (Complex.exp (E a) * Complex.exp (star (E a))) := by push_cast; ring
        _ = 4 * (a : ℂ) ^ 2 * ((σ / b₁ : ℝ) : ℂ) * Complex.exp (2 * (a : ℂ) * (X a : ℂ)) := by
            rw [hsgn_sq, hrt_sq, hexpE]; push_cast; ring
    rw [brightOneF_eq, hxi_star]
    simp only [Complex.normSq_one, ofReal_one, mul_one]
    have hp_add : p a + star (p a) = 2 * (a : ℂ) := real_add_star_of_im a b₁
    rw [hp_add]
    dsimp only [fDiv, p]
    push_cast
    field_simp
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ_sq
    rw [hσc]
    have hexp_comm : Complex.exp ((a : ℂ) * 2 * (X a : ℂ)) =
        Complex.exp (2 * (a : ℂ) * (X a : ℂ)) := by ring_nf
    rw [hexp_comm]
    linear_combination 4 * (b₁ : ℂ) * Complex.exp (2 * (a : ℂ) * (X a : ℂ)) * I_sq
  have hxi_ev : ∀ a : ℝ, a ≠ 0 → Complex.exp (multiBrightXi (p a) (ξ₁₀ a) x t) = (a : ℂ) * W a := by
    intro a ha
    rw [multiBrightXi_apply, show p a * (x : ℂ) - (1 / p a) * (t : ℂ) + ξ₁₀ a =
      (p a * (x : ℂ) - (1 / p a) * (t : ℂ)) + ξ₁₀ a by ring, Complex.exp_add, hξ a ha]
    dsimp only [W, E]
    rw [show -(2 : ℂ) * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
        Complex.exp (p a * (x : ℂ) - 1 / p a * (t : ℂ) + (a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ)) =
      -(2 : ℂ) * (sgn : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
        (Complex.exp (p a * (x : ℂ) - 1 / p a * (t : ℂ)) *
          Complex.exp ((a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ))) by
        rw [← Complex.exp_add]; ring_nf]
    ring
  have hgDiv_ev : ∀ᶠ a : ℝ in 𝓝[≠] 0,
      multiBrightG 1 σ (fun _ ↦ p a) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t =
        (a : ℂ) * ((I / p a) * W a) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    rw [brightOneG_eq, hxi_ev a ha]; simp only [star_one, mul_one]; ring
  have hhDiv_ev : ∀ᶠ a : ℝ in 𝓝[≠] 0,
      multiBrightH 1 σ (fun _ ↦ p a) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t = (a : ℂ) * W a := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    rw [brightOneH_eq, hxi_ev a ha]; simp only [star_one, one_mul]
  have hu_ev : ∀ᶠ a : ℝ in 𝓝[≠] 0,
      multiBrightU 1 σ (fun _ ↦ p a) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t =
        ((I / p a) * W a) / star (fDiv a) := by
    filter_upwards [self_mem_nhdsWithin, hgDiv_ev, hfDiv_ev] with a (ha : a ≠ 0) hg hf
    have ha_c : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
    rw [multiBrightU_apply, multiBrightFStar_eq_star_multiBrightF, hg, hf]
    change ((a : ℂ) * ((I / p a) * W a)) / (starRingEnd ℂ) ((a : ℂ) * fDiv a) = _
    rw [map_mul, conj_ofReal]
    exact mul_div_mul_left _ _ ha_c
  have hv_ev : ∀ᶠ a : ℝ in 𝓝[≠] 0,
      multiBrightV 1 σ (fun _ ↦ p a) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ a) x t = W a / fDiv a := by
    filter_upwards [self_mem_nhdsWithin, hhDiv_ev, hfDiv_ev] with a (ha : a ≠ 0) hh hf
    have ha_c : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
    rw [multiBrightV_apply, hh, hf]
    exact mul_div_mul_left _ _ ha_c
  refine ⟨?_, ?_⟩
  · rw [tendsto_congr' hu_ev]
    have hnum : Tendsto (fun a : ℝ ↦ (I / p a) * W a) (𝓝[≠] 0) (𝓝 ((I / p 0) * W 0)) :=
      ((tendsto_const_nhds.div hp_cont.continuousWithinAt.tendsto (hp_ne 0))).mul hW_lim
    have hden_ne : -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ)) ≠ 0 := by
      intro h
      have heq : -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ)) =
          ((-2 * (x - t / b₁ ^ 2 + x₀) : ℝ) : ℂ) + ((-1 / b₁ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq] at h
      have him := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, zero_im, neg_div, one_div, neg_eq_zero, inv_eq_zero] at him
      exact hb₁_ne him
    have hdiv := hnum.div hfStarDiv_lim hden_ne
    have hlim_eq : ((I / p 0) * W 0) /
        (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ))) =
        brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t := by
      rw [hW0_eq, brightAlgebraicU_apply]
      dsimp only [p]
      simp only [ofReal_zero, zero_add]
      field_simp
    rwa [hlim_eq] at hdiv
  · rw [tendsto_congr' hv_ev]
    have hden_ne : -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)) ≠ 0 := by
      intro h
      have heq : -(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)) =
          ((-2 * (x - t / b₁ ^ 2 + x₀) : ℝ) : ℂ) + ((1 / b₁ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq] at h
      have him := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, zero_im, one_div, inv_eq_zero] at him
      exact hb₁_ne him
    have hdiv := hW_lim.div hfDiv_lim hden_ne
    have hlim_eq : W 0 /
        (-(2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ))) =
        brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t := by
      rw [hW0_eq, brightAlgebraicV_apply]
      field_simp
    rwa [hlim_eq] at hdiv

/-- Convergence of the one-bright soliton `(multiBrightU 1, multiBrightV 1)` to the algebraic
bright soliton `(brightAlgebraicU, brightAlgebraicV)` as `a → 0` (`a ≠ 0`) with
`exp(ξ₁₀(a)) = -sgn * 2 * a * √(σ / b₁) * exp(a x₀ + i θ'₁₀)`
(`MTDarkBright20211108.tex:925-933`). -/
theorem brightAlgebraic_tendsto {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {b₁ : ℝ} (hb₁ : 0 < σ / b₁) (x₀ θ'₁₀ : ℝ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x t : ℝ) :
    let ξ₀ : ℝ → Fin 1 → ℂ := fun a _ ↦
      Complex.log (-(sgn : ℂ) * 2 * (a : ℂ) * (Real.sqrt (σ / b₁) : ℂ) *
        Complex.exp ((a : ℂ) * (x₀ : ℂ) + I * (θ'₁₀ : ℂ)))
    Tendsto (fun a : ℝ ↦ multiBrightU 1 σ (fun _ ↦ (a : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ 1) (ξ₀ a) x t)
      (𝓝[≠] 0) (𝓝 (brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t)) ∧
    Tendsto (fun a : ℝ ↦ multiBrightV 1 σ (fun _ ↦ (a : ℂ) + I * (b₁ : ℂ))
        (fun _ ↦ 1) (ξ₀ a) x t)
      (𝓝[≠] 0) (𝓝 (brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t)) := by
  intro ξ₀
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hrt_ne : (Real.sqrt (σ / b₁) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb₁).ne'
  refine brightAlgebraic_tendsto_of_exp hσ hb₁ x₀ θ'₁₀ hsgn (fun a ↦ ξ₀ a 0) (fun a ha ↦ ?_) x t
  dsimp only [ξ₀]
  refine Complex.exp_log ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsgn_ne)
    two_ne_zero) (ofReal_ne_zero.mpr ha)) hrt_ne) (Complex.exp_ne_zero _)

/-- The repaired algebraic bright soliton `(brightAlgebraicU, brightAlgebraicV)` solves the
massive Thirring model `IsMTSolution σ` (`\label{algebraic-soliton1}`,
`MTDarkBright20211108.tex:928-931`). -/
theorem brightAlgebraic_isMTSolution {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {b₁ : ℝ} (hb₁ : 0 < σ / b₁) (x₀ θ'₁₀ : ℝ) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    IsMTSolution σ (brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn) (brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn) := by
  have hb₁_ne : b₁ ≠ 0 := fun h ↦ by simp [h] at hb₁
  have hb₁c : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₁_ne
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrt_sq : Real.sqrt (σ / b₁) ^ 2 = σ / b₁ := Real.sq_sqrt hb₁.le
  let K : ℂ := (sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ))
  have hK_sq : K ^ 2 = 4 * ((σ : ℂ) / (b₁ : ℂ)) := by
    dsimp only [K]
    calc ((sgn : ℂ) * (2 * (Real.sqrt (σ / b₁) : ℂ))) ^ 2
        = 4 * ((sgn ^ 2 : ℝ) : ℂ) * ((Real.sqrt (σ / b₁) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 4 * ((σ : ℂ) / (b₁ : ℂ)) := by rw [hsgn_sq, hrt_sq]; push_cast; ring
  let Φ : ℝ → ℝ → ℂ := fun x t ↦
    I * ((b₁ : ℂ) * ((x : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ))
  let Du : ℝ → ℝ → ℂ := fun x t ↦
    (b₁ : ℂ) * (2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) + I / (b₁ : ℂ))
  let Dv : ℝ → ℝ → ℂ := fun x t ↦
    2 * ((x : ℂ) - (t : ℂ) / (b₁ : ℂ) ^ 2 + (x₀ : ℂ)) - I / (b₁ : ℂ)
  have hDu_ne : ∀ x t : ℝ, Du x t ≠ 0 := fun x t h ↦ by
    have hDu_eq : Du x t = ((2 * b₁ * (x - t / b₁ ^ 2 + x₀) : ℝ) : ℂ) + I := by
      dsimp only [Du]; push_cast; field_simp
    rw [hDu_eq] at h
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, I_im, zero_add, zero_im, one_ne_zero] at him
  have hDv_ne : ∀ x t : ℝ, Dv x t ≠ 0 := fun x t h ↦ by
    have hDv_eq : Dv x t = ((2 * (x - t / b₁ ^ 2 + x₀) : ℝ) : ℂ) + ((-1 / b₁ : ℝ) : ℂ) * I := by
      dsimp only [Dv]; push_cast; ring
    rw [hDv_eq] at h
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, zero_im, neg_div, one_div, neg_eq_zero, inv_eq_zero] at him
    exact hb₁_ne him
  have hstar_Du : ∀ x t : ℝ, star (Du x t) = (b₁ : ℂ) * Dv x t := fun x t ↦ by
    dsimp only [Du, Dv]
    change (starRingEnd ℂ) _ = _
    simp only [map_mul, map_add, map_sub, map_div₀, map_pow, map_ofNat, conj_ofReal, conj_I]
    field_simp
    ring
  have hstar_Dv : ∀ x t : ℝ, star (Dv x t) = Du x t / (b₁ : ℂ) := fun x t ↦ by
    have h := congrArg (starRingEnd ℂ) (hstar_Du x t)
    change star (star (Du x t)) = star ((b₁ : ℂ) * Dv x t) at h
    rw [star_star, star_mul, star_ofReal] at h
    field_simp
    exact h.symm
  have hPhi_ns : ∀ x t : ℝ, (normSq (Complex.exp (Φ x t)) : ℂ) = 1 := fun x t ↦ by
    have h1 : ‖Complex.exp (Φ x t)‖ = 1 := by
      rw [show Φ x t = (((b₁ * (x + t / b₁ ^ 2) + θ'₁₀ : ℝ) : ℂ)) * I by
        dsimp only [Φ]; push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [Complex.normSq_eq_norm_sq, h1, one_pow, ofReal_one]
  intro x t
  have hΦx : HasDerivAt (fun s : ℝ ↦ Φ s t) (I * (b₁ : ℂ)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (b₁ : ℂ) * ((s : ℂ) + (t : ℂ) / (b₁ : ℂ) ^ 2) + (θ'₁₀ : ℂ))
        (b₁ : ℂ) x := by
      simpa using ((((hasDerivAt_id x).ofReal_comp).add_const
        ((t : ℂ) / (b₁ : ℂ) ^ 2)).const_mul (b₁ : ℂ)).add_const (θ'₁₀ : ℂ)
    simpa [Φ] using h1.const_mul I
  have hΦt : HasDerivAt (fun s : ℝ ↦ Φ x s) (I / (b₁ : ℂ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / (b₁ : ℂ) ^ 2) (1 / (b₁ : ℂ) ^ 2) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).div_const ((b₁ : ℂ) ^ 2)
    have hm := (((hs.const_add (x : ℂ)).const_mul (b₁ : ℂ)).add_const (θ'₁₀ : ℂ)).const_mul I
    have heq : I * ((b₁ : ℂ) * (1 / (b₁ : ℂ) ^ 2)) = I / (b₁ : ℂ) := by field_simp
    rwa [heq] at hm
  have hDux : HasDerivAt (fun s : ℝ ↦ Du s t) (2 * (b₁ : ℂ)) x := by
    have h1 := (((((hasDerivAt_id x).ofReal_comp).sub_const
      ((t : ℂ) / (b₁ : ℂ) ^ 2)).add_const (x₀ : ℂ)).const_mul (2 : ℂ)).add_const
      (I / (b₁ : ℂ)) |>.const_mul (b₁ : ℂ)
    simpa [Du, mul_comm] using h1
  have hDvt : HasDerivAt (fun s : ℝ ↦ Dv x s) (-2 / (b₁ : ℂ) ^ 2) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / (b₁ : ℂ) ^ 2) (1 / (b₁ : ℂ) ^ 2) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).div_const ((b₁ : ℂ) ^ 2)
    have h1 := (((hs.const_sub (x : ℂ)).add_const (x₀ : ℂ)).const_mul (2 : ℂ)).sub_const
      (I / (b₁ : ℂ))
    have heq : (2 : ℂ) * -(1 / (b₁ : ℂ) ^ 2) = -2 / (b₁ : ℂ) ^ 2 := by ring
    rwa [heq] at h1
  have hux_deriv : deriv (fun s ↦ brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn s t) x =
      ((I * (b₁ : ℂ) * (K * Complex.exp (Φ x t))) * Du x t -
        (K * Complex.exp (Φ x t)) * (2 * (b₁ : ℂ))) / Du x t ^ 2 := by
    have hfn : (fun s ↦ brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn s t) =
        (fun s ↦ K * Complex.exp (Φ s t)) / (fun s ↦ Du s t) :=
      funext fun s ↦ by simp only [brightAlgebraicU_apply, K, Φ, Du, mul_assoc, Pi.div_apply]
    rw [hfn, ((hΦx.cexp.const_mul K).div hDux (hDu_ne x t)).deriv]
    ring
  have hvt_deriv : deriv (fun s ↦ brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x s) t =
      (((I / (b₁ : ℂ)) * (K * Complex.exp (Φ x t))) * Dv x t -
        (K * Complex.exp (Φ x t)) * (-2 / (b₁ : ℂ) ^ 2)) / Dv x t ^ 2 := by
    have hfn : (fun s ↦ brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x s) =
        (fun s ↦ K * Complex.exp (Φ x s)) / (fun s ↦ Dv x s) :=
      funext fun s ↦ by simp only [brightAlgebraicV_apply, K, Φ, Dv, mul_assoc, Pi.div_apply]
    rw [hfn, ((hΦt.cexp.const_mul K).div hDvt (hDv_ne x t)).deriv]
    ring
  have hu_eq : brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t = K * Complex.exp (Φ x t) / Du x t := by
    simp only [brightAlgebraicU_apply, K, Φ, Du, mul_assoc]
  have hv_eq : brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t = K * Complex.exp (Φ x t) / Dv x t := by
    simp only [brightAlgebraicV_apply, K, Φ, Dv, mul_assoc]
  have hstar_K : (starRingEnd ℂ) K = K := by
    dsimp only [K]
    simp only [map_mul, map_ofNat, conj_ofReal]
  have hK_prod : (starRingEnd ℂ) K * K = 4 * ((σ : ℂ) / (b₁ : ℂ)) := by
    rw [hstar_K, ← sq, hK_sq]
  have hexp_prod : (starRingEnd ℂ) (Complex.exp (Φ x t)) * Complex.exp (Φ x t) = 1 := by
    rw [← normSq_eq_conj_mul_self, hPhi_ns]
  have hns_v : (normSq (brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x t) : ℂ) =
      4 * (σ : ℂ) / (Du x t * Dv x t) := by
    rw [hv_eq, normSq_eq_conj_mul_self, map_div₀, map_mul]
    change ((starRingEnd ℂ) K * (starRingEnd ℂ) (Complex.exp (Φ x t)) / star (Dv x t)) *
      (K * Complex.exp (Φ x t) / Dv x t) = _
    rw [hstar_Dv]
    calc ((starRingEnd ℂ) K * (starRingEnd ℂ) (Complex.exp (Φ x t)) / (Du x t / (b₁ : ℂ))) *
          (K * Complex.exp (Φ x t) / Dv x t)
        = ((starRingEnd ℂ) K * K) *
            ((starRingEnd ℂ) (Complex.exp (Φ x t)) * Complex.exp (Φ x t)) /
            ((Du x t / (b₁ : ℂ)) * Dv x t) := by rw [div_mul_div_comm]; ring
      _ = (4 * ((σ : ℂ) / (b₁ : ℂ))) * 1 / ((Du x t / (b₁ : ℂ)) * Dv x t) := by
          rw [hK_prod, hexp_prod]
      _ = 4 * (σ : ℂ) / (Du x t * Dv x t) := by field_simp
  have hns_u : (normSq (brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn x t) : ℂ) =
      4 * (σ : ℂ) / ((b₁ : ℂ) ^ 2 * Du x t * Dv x t) := by
    rw [hu_eq, normSq_eq_conj_mul_self, map_div₀, map_mul]
    change ((starRingEnd ℂ) K * (starRingEnd ℂ) (Complex.exp (Φ x t)) / star (Du x t)) *
      (K * Complex.exp (Φ x t) / Du x t) = _
    rw [hstar_Du]
    calc ((starRingEnd ℂ) K * (starRingEnd ℂ) (Complex.exp (Φ x t)) / ((b₁ : ℂ) * Dv x t)) *
          (K * Complex.exp (Φ x t) / Du x t)
        = ((starRingEnd ℂ) K * K) *
            ((starRingEnd ℂ) (Complex.exp (Φ x t)) * Complex.exp (Φ x t)) /
            (((b₁ : ℂ) * Dv x t) * Du x t) := by rw [div_mul_div_comm]; ring
      _ = (4 * ((σ : ℂ) / (b₁ : ℂ))) * 1 / (((b₁ : ℂ) * Dv x t) * Du x t) := by
          rw [hK_prod, hexp_prod]
      _ = 4 * (σ : ℂ) / ((b₁ : ℂ) ^ 2 * Du x t * Dv x t) := by field_simp
  have hDu_ne' : Du x t ≠ 0 := hDu_ne x t
  have hDv_ne' : Dv x t ≠ 0 := hDv_ne x t
  have hDu_sub_Dv : Du x t - (b₁ : ℂ) * Dv x t = 2 * I := by
    dsimp only [Du, Dv]; field_simp; ring
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ_sq
  have hux_diff : DifferentiableAt ℝ (fun s ↦ brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn s t) x := by
    have hfn : (fun s ↦ brightAlgebraicU σ b₁ x₀ θ'₁₀ sgn s t) =
        (fun s ↦ K * Complex.exp (Φ s t)) / (fun s ↦ Du s t) :=
      funext fun s ↦ by simp only [brightAlgebraicU_apply, K, Φ, Du, mul_assoc, Pi.div_apply]
    rw [hfn]
    exact ((hΦx.cexp.const_mul K).div hDux (hDu_ne x t)).differentiableAt
  have hvt_diff : DifferentiableAt ℝ (fun s ↦ brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x s) t := by
    have hfn : (fun s ↦ brightAlgebraicV σ b₁ x₀ θ'₁₀ sgn x s) =
        (fun s ↦ K * Complex.exp (Φ x s)) / (fun s ↦ Dv x s) :=
      funext fun s ↦ by simp only [brightAlgebraicV_apply, K, Φ, Dv, mul_assoc, Pi.div_apply]
    rw [hfn]
    exact ((hΦt.cexp.const_mul K).div hDvt (hDv_ne x t)).differentiableAt
  refine ⟨hux_diff, hvt_diff, ?_, ?_⟩
  · rw [hux_deriv, hns_v, hu_eq, hv_eq]
    field_simp
    rw [hσc]
    have h1 : K * Complex.exp (Φ x t) *
          (I * (b₁ : ℂ) * (I * Du x t - 2) * Dv x t + Du x t ^ 2 + 1 * 4) =
        K * Complex.exp (Φ x t) * (Du x t * (I ^ 2 * (b₁ : ℂ) * Dv x t + Du x t) -
          2 * I * (b₁ : ℂ) * Dv x t + 4) := by ring
    rw [h1, I_sq]
    have h2 : Du x t * ((-1 : ℂ) * (b₁ : ℂ) * Dv x t + Du x t) - 2 * I * (b₁ : ℂ) * Dv x t + 4 =
        Du x t * (Du x t - (b₁ : ℂ) * Dv x t) - 2 * I * (b₁ : ℂ) * Dv x t + 4 := by ring
    rw [h2, hDu_sub_Dv]
    have h3 : K * Complex.exp (Φ x t) * (Du x t * (2 * I) - 2 * I * (b₁ : ℂ) * Dv x t + 4) =
        K * Complex.exp (Φ x t) * (2 * I * (Du x t - (b₁ : ℂ) * Dv x t) + 4) := by ring
    rw [h3, hDu_sub_Dv]
    linear_combination 4 * K * Complex.exp (Φ x t) * I_sq
  · rw [hvt_deriv, hns_u, hu_eq, hv_eq]
    field_simp
    rw [hσc]
    have h1 : K * Complex.exp (Φ x t) *
          (I * (I * (b₁ : ℂ) * Dv x t - -2) * Du x t + (b₁ : ℂ) ^ 2 * Dv x t ^ 2 + 1 * 4) =
        K * Complex.exp (Φ x t) * ((b₁ : ℂ) * Dv x t * (I ^ 2 * Du x t + (b₁ : ℂ) * Dv x t) +
          2 * I * Du x t + 4) := by ring
    rw [h1, I_sq]
    have h2 : (b₁ : ℂ) * Dv x t * ((-1 : ℂ) * Du x t + (b₁ : ℂ) * Dv x t) + 2 * I * Du x t + 4 =
        (b₁ : ℂ) * Dv x t * (-(Du x t - (b₁ : ℂ) * Dv x t)) + 2 * I * Du x t + 4 := by ring
    rw [h2, hDu_sub_Dv]
    have h3 : K * Complex.exp (Φ x t) *
          ((b₁ : ℂ) * Dv x t * (-(2 * I)) + 2 * I * Du x t + 4) =
        K * Complex.exp (Φ x t) * (2 * I * (Du x t - (b₁ : ℂ) * Dv x t) + 4) := by ring
    rw [h3, hDu_sub_Dv]
    linear_combination 4 * K * Complex.exp (Φ x t) * I_sq

/-- Counterexample showing that the literal `+ i / b₁` denominator printed in Eq.
`(\ref{algebraic-soliton1})` (`MTDarkBright20211108.tex:931`) fails `IsMTSolution` for
`σ = 1, b₁ = 1, x₀ = 0, θ'₁₀ = 0, sgn = 1` at `(x, t) = (0, 0)` (despite smooth
differentiability). -/
theorem brightAlgebraic_v_literal_counterexample :
    let v_literal : ℝ → ℝ → ℂ := fun x t ↦
      (1 : ℂ) * (2 * (Real.sqrt (1 / 1) : ℂ) *
        Complex.exp (I * ((1 : ℂ) * ((x : ℂ) + (t : ℂ) / (1 : ℂ) ^ 2) + (0 : ℂ)))) /
        (2 * ((x : ℂ) - (t : ℂ) / (1 : ℂ) ^ 2 + (0 : ℂ)) + I / (1 : ℂ))
    DifferentiableAt ℝ (fun s ↦ brightAlgebraicU 1 1 0 0 1 s 0) 0 ∧
    I * deriv (fun s ↦ brightAlgebraicU 1 1 0 0 1 s 0) 0 + v_literal 0 0 +
      ((1 : ℝ) : ℂ) * brightAlgebraicU 1 1 0 0 1 0 0 * (normSq (v_literal 0 0) : ℂ) ≠ 0 ∧
    ¬ IsMTSolution 1 (brightAlgebraicU 1 1 0 0 1) v_literal := by
  intro v_literal
  have hu_fn : (fun s : ℝ ↦ brightAlgebraicU 1 1 0 0 1 s 0) =
      (fun s : ℝ ↦ 2 * Complex.exp (I * (s : ℂ))) / (fun s : ℝ ↦ 2 * (s : ℂ) + I) := by
    ext s
    simp only [brightAlgebraicU_apply, ofReal_one, div_one, Real.sqrt_one, one_mul, mul_one,
      ofReal_zero, add_zero, one_pow, sub_zero, Pi.div_apply]
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * Complex.exp (I * (s : ℂ))) (2 * I) 0 := by
    have h1' : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul I
    simpa using (h1'.cexp.const_mul (2 : ℂ))
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ) + I) 2 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 : ℂ)).add_const I
  have hhd := hnum.div hden (by simp : (2 : ℂ) * ((0 : ℝ) : ℂ) + I ≠ 0)
  have hdiff : DifferentiableAt ℝ (fun s ↦ brightAlgebraicU 1 1 0 0 1 s 0) 0 := by
    rw [hu_fn]; exact hhd.differentiableAt
  have hderiv : deriv (fun s ↦ brightAlgebraicU 1 1 0 0 1 s 0) 0 = 6 := by
    rw [hu_fn, hhd.deriv]
    simp only [ofReal_zero, mul_zero, zero_add, Complex.exp_zero, mul_one]
    field_simp
    rw [I_sq]
    norm_num
  have hu0 : brightAlgebraicU 1 1 0 0 1 0 0 = -2 * I := by
    simp only [brightAlgebraicU_apply, ofReal_one, div_one, Real.sqrt_one, one_mul, mul_one,
      ofReal_zero, add_zero, one_pow, sub_zero, mul_zero, Complex.exp_zero, zero_add]
    rw [div_eq_iff I_ne_zero, show (-2 * I) * I = -2 * I ^ 2 by ring, I_sq]
    norm_num
  have hv0 : v_literal 0 0 = -2 * I := by
    dsimp only [v_literal]
    simp only [ofReal_one, div_one, Real.sqrt_one, one_mul, mul_one, ofReal_zero, add_zero,
      one_pow, sub_zero, mul_zero, Complex.exp_zero, zero_add]
    rw [div_eq_iff I_ne_zero, show (-2 * I) * I = -2 * I ^ 2 by ring, I_sq]
    norm_num
  have hns : (normSq (v_literal 0 0) : ℂ) = 4 := by
    rw [hv0, normSq_eq_conj_mul_self]
    simp only [map_mul, map_neg, map_ofNat, conj_I]
    rw [show (-2 * -I) * (-2 * I) = -4 * I ^ 2 by ring, I_sq]
    norm_num
  have hne : I * deriv (fun s ↦ brightAlgebraicU 1 1 0 0 1 s 0) 0 + v_literal 0 0 +
      ((1 : ℝ) : ℂ) * brightAlgebraicU 1 1 0 0 1 0 0 * (normSq (v_literal 0 0) : ℂ) ≠ 0 := by
    intro h1
    rw [hderiv, hns, hu0, hv0] at h1
    have him := congrArg Complex.im h1
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_im] at him
    norm_num at him
  refine ⟨hdiff, hne, fun hmt ↦ ?_⟩
  obtain ⟨_, _, h1, _⟩ := hmt 0 0
  exact hne h1

/-! ### 5. Two-bright soliton (`N = 2`) expansion and bound state -/

/-- Pairwise two-bright soliton interaction coefficient `c_{ij^*}`
(`MTDarkBright20211108.tex:1006`). -/
@[expose] noncomputable def brightTwoC (σ : ℝ) (p α : Fin 2 → ℂ) (i j : Fin 2) : ℂ :=
  (I * (σ : ℂ) * p i * star (α i) * α j) / (p i + star (p j)) ^ 2

@[simp]
theorem brightTwoC_apply (σ : ℝ) (p α : Fin 2 → ℂ) (i j : Fin 2) :
    brightTwoC σ p α i j =
      (I * (σ : ℂ) * p i * star (α i) * α j) / (p i + star (p j)) ^ 2 := rfl

/-- Three-wave two-bright soliton coefficient `c_{12i^*}`
(`MTDarkBright20211108.tex:1008`). -/
@[expose] noncomputable def brightTwoC12 (σ : ℝ) (p α : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  (p 0 - p 1) * star (p i) *
    (star (α 1) * brightTwoC σ p α 0 i / (p 0 * (p 1 + star (p i))) -
      star (α 0) * brightTwoC σ p α 1 i / (p 1 * (p 0 + star (p i))))

@[simp]
theorem brightTwoC12_apply (σ : ℝ) (p α : Fin 2 → ℂ) (i : Fin 2) :
    brightTwoC12 σ p α i =
      (p 0 - p 1) * star (p i) *
        (star (α 1) * brightTwoC σ p α 0 i / (p 0 * (p 1 + star (p i))) -
          star (α 0) * brightTwoC σ p α 1 i / (p 1 * (p 0 + star (p i)))) := rfl

/-- Four-wave two-bright soliton coefficient `c_{121^*2^*}`
(`MTDarkBright20211108.tex:1011-1013`). -/
@[expose] noncomputable def brightTwoC1212 (σ : ℝ) (p α : Fin 2 → ℂ) : ℂ :=
  ((Complex.normSq (p 0 - p 1) : ℝ) : ℂ) *
    (brightTwoC σ p α 0 0 * brightTwoC σ p α 1 1 / ((p 0 + star (p 1)) * (p 1 + star (p 0))) -
      brightTwoC σ p α 0 1 * brightTwoC σ p α 1 0 / ((p 0 + star (p 0)) * (p 1 + star (p 1))))

@[simp]
theorem brightTwoC1212_apply (σ : ℝ) (p α : Fin 2 → ℂ) :
    brightTwoC1212 σ p α =
      ((Complex.normSq (p 0 - p 1) : ℝ) : ℂ) *
        (brightTwoC σ p α 0 0 * brightTwoC σ p α 1 1 /
          ((p 0 + star (p 1)) * (p 1 + star (p 0))) -
          brightTwoC σ p α 0 1 * brightTwoC σ p α 1 0 /
            ((p 0 + star (p 0)) * (p 1 + star (p 1)))) := rfl

private lemma det_fromBlocks_zero_neg_one_one_zero (N : ℕ) :
    (fromBlocks (0 : Matrix (Fin N) (Fin N) ℂ) (-1) (1 : Matrix (Fin N) (Fin N) ℂ) 0).det = 1 := by
  rw [det_fromBlocks_neg_eye]
  let E₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 1 1 0 1
  let E₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 1 0 (-1) 1
  have hE₁ : E₁.det = 1 := by simp [E₁, det_fromBlocks_zero₂₁, det_one]
  have hE₂ : E₂.det = 1 := by simp [E₂, det_fromBlocks_zero₁₂, det_one]
  have hmul : E₁ * E₂ * E₁ =
      fromBlocks (0 : Matrix (Fin N) (Fin N) ℂ) 1 (-1) 0 := by
    ext (i | i) (j | j) <;>
      simp [E₁, E₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [← hmul, det_mul, det_mul, hE₁, hE₂, mul_one, mul_one]

private lemma det_fromBlocks_one_neg_one {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    (fromBlocks A (1 : Matrix (Fin N) (Fin N) ℂ) (-1) B).det = (1 + B * A).det := by
  let U : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 1 0 (-A) 1
  let P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 0 (-1) 1 0
  have hU : U.det = 1 := by simp [U, det_fromBlocks_zero₁₂, det_one]
  have hP : P.det = 1 := det_fromBlocks_zero_neg_one_one_zero N
  have hmul : fromBlocks A 1 (-1) B * U * P = fromBlocks 1 0 B (1 + B * A) := by
    ext (i | i) (j | j) <;>
      simp [U, P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, add_comm]
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_mul, hU, hP, mul_one, mul_one, det_fromBlocks_zero₁₂, det_one, one_mul] at hdet
  exact hdet

private lemma det_fromBlocks_one_neg_one_border {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (u v : Fin N → ℂ) :
    (fromBlocks (fromBlocks A (1 : Matrix (Fin N) (Fin N) ℂ) (-1) B)
      (of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ Sum.elim u 0 r)
      (of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ Sum.elim 0 v c)
      (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      -(fromBlocks (1 + B * A)
        (of fun r (_ : Fin 1) ↦ (B *ᵥ u) r)
        (of fun (_ : Fin 1) c ↦ (v ᵥ* A) c)
        (of fun (_ _ : Fin 1) ↦ v ⬝ᵥ u)).det := by
  have hfin1 : ∀ x : Fin 1, x = 0 := fun ⟨x, hx⟩ ↦ Fin.ext (Nat.lt_one_iff.mp hx)
  let U : Matrix ((Fin N ⊕ Fin N) ⊕ Fin 1) ((Fin N ⊕ Fin N) ⊕ Fin 1) ℂ :=
    fromBlocks (fromBlocks 1 0 (-A) 1) (of fun r (_ : Fin 1) ↦ Sum.elim 0 (-u) r) 0 1
  let P : Matrix ((Fin N ⊕ Fin N) ⊕ Fin 1) ((Fin N ⊕ Fin N) ⊕ Fin 1) ℂ :=
    fromBlocks (fromBlocks 0 (-1) 1 0) 0 0 1
  have hU : U.det = 1 := by
    simp [U, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one]
  have hP : P.det = 1 := by
    simp [P, det_fromBlocks_zero₂₁, det_fromBlocks_zero_neg_one_one_zero N]
  let R : Matrix ((Fin N ⊕ Fin N) ⊕ Fin 1) ((Fin N ⊕ Fin N) ⊕ Fin 1) ℂ :=
    fromBlocks (fromBlocks 1 0 B (1 + B * A))
      (of fun r (_ : Fin 1) ↦ Sum.elim 0 (-(B *ᵥ u)) r)
      (of fun (_ : Fin 1) c ↦ Sum.elim v (v ᵥ* A) c)
      (of fun (_ _ : Fin 1) ↦ -(v ⬝ᵥ u))
  have hmul :
      fromBlocks (fromBlocks A (1 : Matrix (Fin N) (Fin N) ℂ) (-1) B)
        (of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦ Sum.elim u 0 r)
        (of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦ Sum.elim 0 v c)
        (0 : Matrix (Fin 1) (Fin 1) ℂ) * U * P = R := by
    ext ((r | r) | r) ((c | c) | c) <;>
      simp [hfin1, U, P, R, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mulVec,
        vecMul, dotProduct, add_comm]
  have hdet1 := congrArg Matrix.det hmul
  rw [det_mul, det_mul, hU, hP, mul_one, mul_one] at hdet1
  let e : (Fin N ⊕ Fin N) ⊕ Fin 1 ≃ Fin N ⊕ (Fin N ⊕ Fin 1) :=
    Equiv.sumAssoc (Fin N) (Fin N) (Fin 1)
  let M_neg : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ :=
    fromBlocks (1 + B * A) (of fun r (_ : Fin 1) ↦ -(B *ᵥ u) r)
      (of fun (_ : Fin 1) c ↦ (v ᵥ* A) c) (of fun (_ _ : Fin 1) ↦ -(v ⬝ᵥ u))
  have hsub : R = (fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0
      (of fun (r : Fin N ⊕ Fin 1) (c : Fin N) ↦ Sum.elim (fun i ↦ B i c) (fun _ ↦ v c) r)
      M_neg).submatrix e e := by
    ext ((r | r) | r) ((c | c) | c) <;> rfl
  have hdet2 : R.det = M_neg.det := by
    rw [hsub, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul]
  let S : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ :=
    fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hS : S.det = -1 := by
    simp [S, det_fromBlocks_zero₂₁, det_one]
  have hmul2 : M_neg * S =
      fromBlocks (1 + B * A) (of fun r (_ : Fin 1) ↦ (B *ᵥ u) r)
        (of fun (_ : Fin 1) c ↦ (v ᵥ* A) c) (of fun (_ _ : Fin 1) ↦ v ⬝ᵥ u) := by
    ext (r | r) (c | c) <;>
      simp [hfin1, M_neg, S, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hdet3 := congrArg Matrix.det hmul2
  rw [det_mul, hS, mul_neg_one] at hdet3
  rw [hdet1, hdet2, ← hdet3, neg_neg]

private def equivTwoBorder : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inr _ => 2
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr 0
  left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Explicit two-bright soliton (`N = 2`) tau function `f` (`MTDarkBright20211108.tex:960-963`). -/
theorem brightTwoSoliton_f_eq (σ : ℝ) {p : Fin 2 → ℂ} (α ξ₀ : Fin 2 → ℂ)
    (hpp : ∀ i j, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ : Fin 2 → ℂ := fun i ↦ multiBrightXi (p i) (ξ₀ i) x t
    multiBrightF 2 σ p α ξ₀ x t =
      1 + brightTwoC σ p α 0 0 * Complex.exp (ξ 0 + star (ξ 0)) +
        brightTwoC σ p α 1 0 * Complex.exp (ξ 1 + star (ξ 0)) +
        brightTwoC σ p α 0 1 * Complex.exp (ξ 0 + star (ξ 1)) +
        brightTwoC σ p α 1 1 * Complex.exp (ξ 1 + star (ξ 1)) +
        brightTwoC1212 σ p α * Complex.exp (ξ 0 + ξ 1 + star (ξ 0) + star (ξ 1)) := by
  intro ξ
  have h00 : p 0 + star (p 0) ≠ 0 := hpp 0 0
  have h01 : p 0 + star (p 1) ≠ 0 := hpp 0 1
  have h10 : p 1 + star (p 0) ≠ 0 := hpp 1 0
  have h11 : p 1 + star (p 1) ≠ 0 := hpp 1 1
  have hns : (Complex.normSq (p 0 - p 1) : ℂ) = (p 0 - p 1) * (star (p 0) - star (p 1)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    rw [map_sub]
    exact mul_comm _ _
  have he4 : Complex.exp (ξ 0 + ξ 1 + star (ξ 0) + star (ξ 1)) =
      Complex.exp (ξ 0 + star (ξ 0)) * Complex.exp (ξ 1 + star (ξ 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he4' : Complex.exp (ξ 1 + star (ξ 0)) * Complex.exp (ξ 0 + star (ξ 1)) =
      Complex.exp (ξ 0 + star (ξ 0)) * Complex.exp (ξ 1 + star (ξ 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hdet_split : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      (1 + M).det = 1 + M 0 0 + M 1 1 + M.det := fun M ↦ by
    rw [det_fin_two, det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_add]
    ring
  rw [multiBrightF_def, det_fromBlocks_one_neg_one, hdet_split, Matrix.det_mul, det_fin_two,
    det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, multiBrightMatB_apply, multiBrightMatA_apply,
    brightTwoC_apply, brightTwoC1212_apply, Fin.isValue]
  have htr0 : (σ : ℂ) * α 0 * star (α 0) / (star (p 0) + p 0) *
      (I * p 0 / (p 0 + star (p 0)) * Complex.exp (ξ 0 + star (ξ 0))) =
      I * (σ : ℂ) * p 0 * star (α 0) * α 0 / (p 0 + star (p 0)) ^ 2 *
        Complex.exp (ξ 0 + star (ξ 0)) := by
    rw [show star (p 0) + p 0 = p 0 + star (p 0) by ring]; field_simp
  have htr1 : (σ : ℂ) * α 0 * star (α 1) / (star (p 0) + p 1) *
      (I * p 1 / (p 1 + star (p 0)) * Complex.exp (ξ 1 + star (ξ 0))) =
      I * (σ : ℂ) * p 1 * star (α 1) * α 0 / (p 1 + star (p 0)) ^ 2 *
        Complex.exp (ξ 1 + star (ξ 0)) := by
    rw [show star (p 0) + p 1 = p 1 + star (p 0) by ring]; field_simp
  have htr2 : (σ : ℂ) * α 1 * star (α 0) / (star (p 1) + p 0) *
      (I * p 0 / (p 0 + star (p 1)) * Complex.exp (ξ 0 + star (ξ 1))) =
      I * (σ : ℂ) * p 0 * star (α 0) * α 1 / (p 0 + star (p 1)) ^ 2 *
        Complex.exp (ξ 0 + star (ξ 1)) := by
    rw [show star (p 1) + p 0 = p 0 + star (p 1) by ring]; field_simp
  have htr3 : (σ : ℂ) * α 1 * star (α 1) / (star (p 1) + p 1) *
      (I * p 1 / (p 1 + star (p 1)) * Complex.exp (ξ 1 + star (ξ 1))) =
      I * (σ : ℂ) * p 1 * star (α 1) * α 1 / (p 1 + star (p 1)) ^ 2 *
        Complex.exp (ξ 1 + star (ξ 1)) := by
    rw [show star (p 1) + p 1 = p 1 + star (p 1) by ring]; field_simp
  have hdetB :
      (σ : ℂ) * α 0 * star (α 0) / (star (p 0) + p 0) *
          ((σ : ℂ) * α 1 * star (α 1) / (star (p 1) + p 1)) -
        (σ : ℂ) * α 0 * star (α 1) / (star (p 0) + p 1) *
          ((σ : ℂ) * α 1 * star (α 0) / (star (p 1) + p 0)) =
      (σ : ℂ) ^ 2 * α 0 * α 1 * star (α 0) * star (α 1) *
        (p 0 - p 1) * (star (p 0) - star (p 1)) /
        ((p 0 + star (p 0)) * (p 1 + star (p 1)) * (p 0 + star (p 1)) * (p 1 + star (p 0))) := by
    rw [show star (p 0) + p 0 = p 0 + star (p 0) by ring,
      show star (p 0) + p 1 = p 1 + star (p 0) by ring,
      show star (p 1) + p 0 = p 0 + star (p 1) by ring,
      show star (p 1) + p 1 = p 1 + star (p 1) by ring]
    field_simp
    ring
  have hdetA :
      I * p 0 / (p 0 + star (p 0)) * Complex.exp (ξ 0 + star (ξ 0)) *
          (I * p 1 / (p 1 + star (p 1)) * Complex.exp (ξ 1 + star (ξ 1))) -
        I * p 0 / (p 0 + star (p 1)) * Complex.exp (ξ 0 + star (ξ 1)) *
          (I * p 1 / (p 1 + star (p 0)) * Complex.exp (ξ 1 + star (ξ 0))) =
      I ^ 2 * p 0 * p 1 *
        (1 / ((p 0 + star (p 0)) * (p 1 + star (p 1))) -
          1 / ((p 0 + star (p 1)) * (p 1 + star (p 0)))) *
        Complex.exp (ξ 0 + ξ 1 + star (ξ 0) + star (ξ 1)) := by
    rw [he4]
    calc _ = (I * p 0 / (p 0 + star (p 0)) * (I * p 1 / (p 1 + star (p 1)))) *
              (Complex.exp (ξ 0 + star (ξ 0)) * Complex.exp (ξ 1 + star (ξ 1))) -
            (I * p 0 / (p 0 + star (p 1)) * (I * p 1 / (p 1 + star (p 0)))) *
              (Complex.exp (ξ 1 + star (ξ 0)) * Complex.exp (ξ 0 + star (ξ 1))) := by ring
      _ = (I * p 0 / (p 0 + star (p 0)) * (I * p 1 / (p 1 + star (p 1))) -
            I * p 0 / (p 0 + star (p 1)) * (I * p 1 / (p 1 + star (p 0)))) *
            (Complex.exp (ξ 0 + star (ξ 0)) * Complex.exp (ξ 1 + star (ξ 1))) := by
          rw [he4']; ring
      _ = _ := by field_simp
  have hquad :
      ((σ : ℂ) ^ 2 * α 0 * α 1 * star (α 0) * star (α 1) *
        (p 0 - p 1) * (star (p 0) - star (p 1)) /
        ((p 0 + star (p 0)) * (p 1 + star (p 1)) * (p 0 + star (p 1)) * (p 1 + star (p 0)))) *
        (I ^ 2 * p 0 * p 1 *
          (1 / ((p 0 + star (p 0)) * (p 1 + star (p 1))) -
            1 / ((p 0 + star (p 1)) * (p 1 + star (p 0))))) =
      (Complex.normSq (p 0 - p 1) : ℂ) *
        (I * (σ : ℂ) * p 0 * star (α 0) * α 0 / (p 0 + star (p 0)) ^ 2 *
            (I * (σ : ℂ) * p 1 * star (α 1) * α 1 / (p 1 + star (p 1)) ^ 2) /
            ((p 0 + star (p 1)) * (p 1 + star (p 0))) -
          I * (σ : ℂ) * p 0 * star (α 0) * α 1 / (p 0 + star (p 1)) ^ 2 *
            (I * (σ : ℂ) * p 1 * star (α 1) * α 0 / (p 1 + star (p 0)) ^ 2) /
            ((p 0 + star (p 0)) * (p 1 + star (p 1)))) := by
    rw [hns]
    field_simp
  rw [htr0, htr1, htr2, htr3, hdetB, hdetA]
  linear_combination hquad * Complex.exp (ξ 0 + ξ 1 + star (ξ 0) + star (ξ 1))

/-- Explicit two-bright soliton (`N = 2`) tau function `g` (`MTDarkBright20211108.tex:981`). -/
theorem brightTwoSoliton_g_eq (σ : ℝ) {p : Fin 2 → ℂ} (α ξ₀ : Fin 2 → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ : Fin 2 → ℂ := fun i ↦ multiBrightXi (p i) (ξ₀ i) x t
    multiBrightG 2 σ p α ξ₀ x t =
      (I * star (α 0) / p 0) * Complex.exp (ξ 0) +
        (I * star (α 1) / p 1) * Complex.exp (ξ 1) -
        (I * star (p 0) / (p 0 * p 1)) * brightTwoC12 σ p α 0 *
          Complex.exp (ξ 0 + ξ 1 + star (ξ 0)) -
        (I * star (p 1) / (p 0 * p 1)) * brightTwoC12 σ p α 1 *
          Complex.exp (ξ 0 + ξ 1 + star (ξ 1)) := by
  intro ξ
  have hborder := det_fromBlocks_one_neg_one_border (multiBrightMatAPrime 2 p ξ₀ x t)
    (multiBrightMatB 2 σ p α) (fun i ↦ Complex.exp (ξ i)) (fun j ↦ star (α j) / p j)
  have hG_eq : multiBrightG 2 σ p α ξ₀ x t =
      -I * (fromBlocks
        (fromBlocks (multiBrightMatAPrime 2 p ξ₀ x t) 1 (-1) (multiBrightMatB 2 σ p α))
        (of fun (r : Fin 2 ⊕ Fin 2) (_ : Fin 1) ↦ Sum.elim (fun i ↦ Complex.exp (ξ i)) 0 r)
        (of fun (_ : Fin 1) (c : Fin 2 ⊕ Fin 2) ↦ Sum.elim 0 (fun j ↦ star (α j) / p j) c)
        0).det := by
    rw [multiBrightG_def]
    congr 2
    ext ((r | r) | r) ((c | c) | c) <;> rfl
  rw [hG_eq, hborder, ← det_submatrix_equiv_self equivTwoBorder.symm _, det_fin_three]
  simp only [submatrix_apply, equivTwoBorder, Equiv.coe_fn_symm_mk, Fin.isValue,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
    mulVec, dotProduct, vecMul, multiBrightMatB_apply, multiBrightMatAPrime_apply,
    brightTwoC12_apply, brightTwoC_apply, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_add]
  have hp0 : p 0 ≠ 0 := hp 0
  have hp1 : p 1 ≠ 0 := hp 1
  have h00 : p 0 + star (p 0) ≠ 0 := hpp 0 0
  have h01 : p 0 + star (p 1) ≠ 0 := hpp 0 1
  have h10 : p 1 + star (p 0) ≠ 0 := hpp 1 0
  have h11 : p 1 + star (p 1) ≠ 0 := hpp 1 1
  have he00 : Complex.exp (ξ 0 + star (ξ 0)) = Complex.exp (ξ 0) * Complex.exp (star (ξ 0)) :=
    Complex.exp_add _ _
  have he10 : Complex.exp (ξ 1 + star (ξ 0)) = Complex.exp (ξ 1) * Complex.exp (star (ξ 0)) :=
    Complex.exp_add _ _
  have he01 : Complex.exp (ξ 0 + star (ξ 1)) = Complex.exp (ξ 0) * Complex.exp (star (ξ 1)) :=
    Complex.exp_add _ _
  have he11 : Complex.exp (ξ 1 + star (ξ 1)) = Complex.exp (ξ 1) * Complex.exp (star (ξ 1)) :=
    Complex.exp_add _ _
  have he30 : Complex.exp (ξ 0 + ξ 1 + star (ξ 0)) =
      Complex.exp (ξ 0) * Complex.exp (ξ 1) * Complex.exp (star (ξ 0)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
  have he31 : Complex.exp (ξ 0 + ξ 1 + star (ξ 1)) =
      Complex.exp (ξ 0) * Complex.exp (ξ 1) * Complex.exp (star (ξ 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [he00, he10, he01, he11, he30, he31,
    show star (p 0) + p 0 = p 0 + star (p 0) by ring,
    show star (p 0) + p 1 = p 1 + star (p 0) by ring,
    show star (p 1) + p 0 = p 0 + star (p 1) by ring,
    show star (p 1) + p 1 = p 1 + star (p 1) by ring]
  generalize Complex.exp (ξ 0) = E0
  generalize Complex.exp (ξ 1) = E1
  generalize Complex.exp (star (ξ 0)) = Es0
  generalize Complex.exp (star (ξ 1)) = Es1
  field_simp [hp0, hp1, h00, h01, h10, h11]
  ring

/-- Explicit two-bright soliton (`N = 2`) tau function `h` (`MTDarkBright20211108.tex:1000`). -/
theorem brightTwoSoliton_h_eq (σ : ℝ) {p : Fin 2 → ℂ} (α ξ₀ : Fin 2 → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0) (x t : ℝ) :
    let ξ : Fin 2 → ℂ := fun i ↦ multiBrightXi (p i) (ξ₀ i) x t
    multiBrightH 2 σ p α ξ₀ x t =
      star (α 0) * Complex.exp (ξ 0) + star (α 1) * Complex.exp (ξ 1) +
        brightTwoC12 σ p α 0 * Complex.exp (ξ 0 + ξ 1 + star (ξ 0)) +
        brightTwoC12 σ p α 1 * Complex.exp (ξ 0 + ξ 1 + star (ξ 1)) := by
  intro ξ
  have hborder := det_fromBlocks_one_neg_one_border (multiBrightMatAPrime 2 p ξ₀ x t)
    (multiBrightMatB 2 σ p α) (fun i ↦ Complex.exp (ξ i)) (fun j ↦ -star (α j))
  have hH_eq : multiBrightH 2 σ p α ξ₀ x t =
      (fromBlocks
        (fromBlocks (multiBrightMatAPrime 2 p ξ₀ x t) 1 (-1) (multiBrightMatB 2 σ p α))
        (of fun (r : Fin 2 ⊕ Fin 2) (_ : Fin 1) ↦ Sum.elim (fun i ↦ Complex.exp (ξ i)) 0 r)
        (of fun (_ : Fin 1) (c : Fin 2 ⊕ Fin 2) ↦ Sum.elim 0 (fun j ↦ -star (α j)) c)
        0).det := by
    rw [multiBrightH_def]
    congr 1
    ext ((r | r) | r) ((c | c) | c) <;> rfl
  rw [hH_eq, hborder, ← det_submatrix_equiv_self equivTwoBorder.symm _, det_fin_three]
  simp only [submatrix_apply, equivTwoBorder, Equiv.coe_fn_symm_mk, Fin.isValue,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
    mulVec, dotProduct, vecMul, multiBrightMatB_apply, multiBrightMatAPrime_apply,
    brightTwoC12_apply, brightTwoC_apply, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_add]
  have hp0 : p 0 ≠ 0 := hp 0
  have hp1 : p 1 ≠ 0 := hp 1
  have h00 : p 0 + star (p 0) ≠ 0 := hpp 0 0
  have h01 : p 0 + star (p 1) ≠ 0 := hpp 0 1
  have h10 : p 1 + star (p 0) ≠ 0 := hpp 1 0
  have h11 : p 1 + star (p 1) ≠ 0 := hpp 1 1
  have he00 : Complex.exp (ξ 0 + star (ξ 0)) = Complex.exp (ξ 0) * Complex.exp (star (ξ 0)) :=
    Complex.exp_add _ _
  have he10 : Complex.exp (ξ 1 + star (ξ 0)) = Complex.exp (ξ 1) * Complex.exp (star (ξ 0)) :=
    Complex.exp_add _ _
  have he01 : Complex.exp (ξ 0 + star (ξ 1)) = Complex.exp (ξ 0) * Complex.exp (star (ξ 1)) :=
    Complex.exp_add _ _
  have he11 : Complex.exp (ξ 1 + star (ξ 1)) = Complex.exp (ξ 1) * Complex.exp (star (ξ 1)) :=
    Complex.exp_add _ _
  have he30 : Complex.exp (ξ 0 + ξ 1 + star (ξ 0)) =
      Complex.exp (ξ 0) * Complex.exp (ξ 1) * Complex.exp (star (ξ 0)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
  have he31 : Complex.exp (ξ 0 + ξ 1 + star (ξ 1)) =
      Complex.exp (ξ 0) * Complex.exp (ξ 1) * Complex.exp (star (ξ 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
  rw [he00, he10, he01, he11, he30, he31,
    show star (p 0) + p 0 = p 0 + star (p 0) by ring,
    show star (p 0) + p 1 = p 1 + star (p 0) by ring,
    show star (p 1) + p 0 = p 0 + star (p 1) by ring,
    show star (p 1) + p 1 = p 1 + star (p 1) by ring]
  generalize Complex.exp (ξ 0) = E0
  generalize Complex.exp (ξ 1) = E1
  generalize Complex.exp (star (ξ 0)) = Es0
  generalize Complex.exp (star (ξ 1)) = Es1
  field_simp [hp0, hp1, h00, h01, h10, h11]
  ring

/-- Non-vacuous equal-velocity bound-state witness for the two-bright soliton solution with
`p₁ = 1 + (2/5) i` and `p₂ = 4/5 + (√13 / 5) i` (`MTDarkBright20211108.tex:1017-1023`,
Fig. 3(c)). -/
theorem brightTwoSoliton_bound_state_witness :
    let p₁ : ℂ := 1 + (2 / 5 : ℂ) * I
    let p₂ : ℂ := (4 / 5 : ℂ) + ((Real.sqrt 13 / 5 : ℝ) : ℂ) * I
    let p : Fin 2 → ℂ := ![p₁, p₂]
    p₁ ≠ p₂ ∧ (∀ i, p i ≠ 0) ∧ (∀ i j, p i + star (p j) ≠ 0) ∧
      brightVelocity 1 (2 / 5) = brightVelocity (4 / 5) (Real.sqrt 13 / 5) := by
  intro p₁ p₂ p
  have hp_re : ∀ i : Fin 2, 0 < (p i).re := fun i ↦ by
    fin_cases i
    · simp [p, p₁]
    · simp [p, p₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp [p₁, p₂] at hre
    norm_num at hre
  · intro i hi
    have hpos := hp_re i
    rw [hi, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · intro i j hij
    have hre := congrArg Complex.re hij
    have himp : (p i + star (p j)).re = (p i).re + (p j).re := by
      change (p i + (starRingEnd ℂ) (p j)).re = _
      simp
    rw [Complex.zero_re, himp] at hre
    linarith [hp_re i, hp_re j]
  · rw [brightVelocity_apply, brightVelocity_apply]
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    congr 1
    calc (1 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 = 29 / 25 := by norm_num
      _ = (16 + Real.sqrt 13 ^ 2) / 25 := by rw [h13]; norm_num
      _ = (4 / 5 : ℝ) ^ 2 + (Real.sqrt 13 / 5) ^ 2 := by ring

end Papers.arxiv_2111_05718
