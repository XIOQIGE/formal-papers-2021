/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2107_10101.Accommodation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Case Example: The Bouc–Wen Hysteresis Model

This module formalizes Section III.C (`Case Example: the Bouc-Wen model`, lines 674–779) of
M. A. Vasquez-Beltran, B. Jayawardhana, and R. Peletier, *Modeling and analysis of Duhem
hysteresis operators with butterfly loops* (`arXiv:2107.10101v1`), under standard Lean axioms:

1. **Bouc–Wen vector fields, ODE equivalence, continuity, and anhysteresis (`boucWenF₁`,
   `boucWenF₁_def`, `boucWenF₁_one`, `boucWenF₂`, `boucWenF₂_def`, `boucWenF₂_one`,
   `boucWen_isDuhemSolution_iff`, `boucWenF₁_eq_sign`, `boucWenF₂_eq_sign`,
   `continuous_boucWenF₁`, `continuous_boucWenF₂`, `boucWenAnhysteresis`,
   `boucWenAnhysteresis_def`)**:
   equivalence between the Bouc–Wen differential equation and the switched Duhem representation,
   the `n = 1` linear-in-`|γ|` forms, sign-normal-form identities, global continuity on `ℝ × ℝ`
   for `1 ≤ n`, and the zero anhysteresis curve.
2. **Bouc–Wen convergence criterion (`boucWen_ineq₁`, `boucWen_ineq₂`,
   `boucWen_isBabuskaMonotone`, `boucWen_isBabuskaStrictMonotone`,
   `boucWen_sequences_convergent`, `boucWen_accommodation_periodic_attractor`,
   `boucWen_sequences_convergent_unique`, `boucWen_convergent_example`)**:
   verification of Babuška monotonicity under `1 ≤ n`, `0 ≤ β + ζ`, `β - ζ ≤ 0` and strict
   Babuška monotonicity under strict parameter inequalities, convergence to a periodic orbit
   from every initial state, uniqueness of the attracting periodic orbit, and the numerical
   example `α = 1, β = 1, ζ = 2`.
3. **Bouc–Wen divergence criterion (`boucWen_isBabuskaDivergent`,
   `boucWen_linear_isDuhemOneSidedLipschitz`, `boucWen_sequences_divergent`,
   `boucWen_divergent_example`)**:
   reversed strict Babuška monotonicity under `1 ≤ n`, `β + ζ < 0`, `0 < β - ζ`; global
   one-sided Lipschitz regularity for `n = 1`; strict monotonicity of `returnMap ... γ - γ`,
   at most one fixed point, and divergence for every non-equilibrium initial state; and the
   numerical divergence example `α = 1 / 10, β = 1 / 10, ζ = -1 / 5, n = 1` on `[-1, 1]` with
   explicit closed-form ODE branch solutions showing `0 < returnMap ... 0` and divergence to `+∞`
   from `γ₀ = 0`.

## Source correspondence

* `main.tex`: Subsection III-C (lines 674–779, Eqs. (21)–(26),
  ``, ``,
  ``,
  ``,
  ``,
  ``).

## Formalization notes

* Subsection III-C inherits Corollary III.7 (``): divergence
  requires non-equilibrium initial states `returnMap ... γ₀ ≠ γ₀`, and global one-sided Lipschitz
  well-posedness holds for `n = 1` (whereas superlinear parameters such as
  `n = 2, α = 0, β = 0, ζ = -1` violate global one-sided Lipschitzness).
* In Figure 3's caption (`main.tex` line 760), the parameter values are printed as
  `β = 2, ζ = 1`, whereas the main text (`main.tex` line 771) uses `α = 1, β = 1, ζ = 2`, which
  satisfy `β + ζ = 3 > 0` and `β - ζ = -1 < 0`.
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section BoucWenModel

/-- Ascending Bouc–Wen vector field
`f₁ v γ = α - β * |γ| ^ n - ζ * γ * |γ| ^ (n - 1)` (`main.tex` lines 685–687). -/
noncomputable def boucWenF₁ (α β ζ n _v γ : ℝ) : ℝ :=
  α - β * |γ| ^ n - ζ * γ * |γ| ^ (n - 1)

/-- Definitional unfolding of `boucWenF₁`. -/
theorem boucWenF₁_def (α β ζ n : ℝ) :
    boucWenF₁ α β ζ n = fun _ γ ↦ α - β * |γ| ^ n - ζ * γ * |γ| ^ (n - 1) := rfl

@[simp, grind =]
theorem boucWenF₁_apply (α β ζ n v γ : ℝ) :
    boucWenF₁ α β ζ n v γ = α - β * |γ| ^ n - ζ * γ * |γ| ^ (n - 1) := rfl

/-- Descending Bouc–Wen vector field
`f₂ v γ = α - β * |γ| ^ n + ζ * γ * |γ| ^ (n - 1)` (`main.tex` lines 688–690). -/
noncomputable def boucWenF₂ (α β ζ n _v γ : ℝ) : ℝ :=
  α - β * |γ| ^ n + ζ * γ * |γ| ^ (n - 1)

/-- Definitional unfolding of `boucWenF₂`. -/
theorem boucWenF₂_def (α β ζ n : ℝ) :
    boucWenF₂ α β ζ n = fun _ γ ↦ α - β * |γ| ^ n + ζ * γ * |γ| ^ (n - 1) := rfl

@[simp, grind =]
theorem boucWenF₂_apply (α β ζ n v γ : ℝ) :
    boucWenF₂ α β ζ n v γ = α - β * |γ| ^ n + ζ * γ * |γ| ^ (n - 1) := rfl

theorem boucWenF₁_one (α β ζ v γ : ℝ) :
    boucWenF₁ α β ζ 1 v γ = α - β * |γ| - ζ * γ := by
  simp only [boucWenF₁_apply, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]

theorem boucWenF₂_one (α β ζ v γ : ℝ) :
    boucWenF₂ α β ζ 1 v γ = α - β * |γ| + ζ * γ := by
  simp only [boucWenF₂_apply, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]

/-- Pointwise equality between the switched Duhem vector field for `(boucWenF₁, boucWenF₂)` and
the Bouc–Wen differential equation right-hand side. -/
theorem duhemField_boucWen_eq (α β ζ n : ℝ) (u : ℝ → ℝ) (t γ : ℝ) :
    duhemField (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u t γ =
      (α - β * |γ| ^ n) * deriv u t - ζ * γ * |γ| ^ (n - 1) * |deriv u t| := by
  rw [duhemField_apply]
  split_ifs with h
  · rw [boucWenF₁_apply, abs_of_nonneg h]
    ring
  · rw [boucWenF₂_apply, abs_of_neg (not_le.mp h)]
    ring

/-- Equivalence between the Bouc–Wen differential equation (`main.tex` lines 678–681) and the
switched Duhem hysteresis solution predicate. -/
theorem boucWen_isDuhemSolution_iff (α β ζ n : ℝ) (u : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsDuhemSolution (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u y₀ y ↔
      y 0 = y₀ ∧ LocallyACOnNonneg y ∧
        ∀ᵐ t ∂volume.restrict (Ici 0),
          HasDerivAt y
            ((α - β * |y t| ^ n) * deriv u t -
              ζ * y t * |y t| ^ (n - 1) * |deriv u t|) t := by
  simp only [isDuhemSolution_iff, duhemField_boucWen_eq]

private lemma mul_abs_rpow_sub_one_eq_sign (n γ : ℝ) :
    γ * |γ| ^ (n - 1) = Real.sign γ * |γ| ^ n := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · have habs : 0 < |γ| := abs_pos.mpr hneg.ne
    have hpow : |γ| * |γ| ^ (n - 1) = |γ| ^ n := by
      calc |γ| * |γ| ^ (n - 1) = |γ| ^ (1 : ℝ) * |γ| ^ (n - 1) := by rw [Real.rpow_one]
        _ = |γ| ^ (1 + (n - 1)) := (Real.rpow_add habs 1 (n - 1)).symm
        _ = |γ| ^ n := by ring_nf
    have hγ_eq : γ = -|γ| := by rw [abs_of_neg hneg, neg_neg]
    rw [Real.sign_of_neg hneg]
    calc γ * |γ| ^ (n - 1) = -(|γ| * |γ| ^ (n - 1)) := by nth_rw 1 [hγ_eq]; ring
      _ = -(|γ| ^ n) := by rw [hpow]
      _ = -1 * |γ| ^ n := by ring
  · simp only [zero_mul, Real.sign_zero]
  · have habs : 0 < |γ| := abs_pos.mpr hpos.ne'
    have hpow : |γ| * |γ| ^ (n - 1) = |γ| ^ n := by
      calc |γ| * |γ| ^ (n - 1) = |γ| ^ (1 : ℝ) * |γ| ^ (n - 1) := by rw [Real.rpow_one]
        _ = |γ| ^ (1 + (n - 1)) := (Real.rpow_add habs 1 (n - 1)).symm
        _ = |γ| ^ n := by ring_nf
    have hγ_eq : γ = |γ| := (abs_of_pos hpos).symm
    rw [Real.sign_of_pos hpos, one_mul]
    calc γ * |γ| ^ (n - 1) = |γ| * |γ| ^ (n - 1) := by nth_rw 1 [hγ_eq]
      _ = |γ| ^ n := hpow

/-- Sign-normal form of `boucWenF₁` (`main.tex` lines 694–709). -/
theorem boucWenF₁_eq_sign (α β ζ n v γ : ℝ) :
    boucWenF₁ α β ζ n v γ = α - (β + ζ * Real.sign γ) * |γ| ^ n := by
  rw [boucWenF₁_apply, show ζ * γ * |γ| ^ (n - 1) = ζ * (γ * |γ| ^ (n - 1)) by ring,
    mul_abs_rpow_sub_one_eq_sign]
  ring

/-- Sign-normal form of `boucWenF₂` (`main.tex` lines 694–709). -/
theorem boucWenF₂_eq_sign (α β ζ n v γ : ℝ) :
    boucWenF₂ α β ζ n v γ = α - (β - ζ * Real.sign γ) * |γ| ^ n := by
  rw [boucWenF₂_apply, show ζ * γ * |γ| ^ (n - 1) = ζ * (γ * |γ| ^ (n - 1)) by ring,
    mul_abs_rpow_sub_one_eq_sign]
  ring

/-- Global continuity of `Function.uncurry (boucWenF₁ α β ζ n)` on `ℝ × ℝ` for `1 ≤ n`. -/
theorem continuous_boucWenF₁ (α β ζ n : ℝ) (hn : 1 ≤ n) :
    Continuous (Function.uncurry (boucWenF₁ α β ζ n)) := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  change Continuous (fun p : ℝ × ℝ ↦ α - β * |p.2| ^ n - ζ * p.2 * |p.2| ^ (n - 1))
  have hpow1 : Continuous (fun p : ℝ × ℝ ↦ |p.2| ^ n) :=
    (Real.continuous_rpow_const hn0).comp (continuous_abs.comp continuous_snd)
  have hpow2 : Continuous (fun p : ℝ × ℝ ↦ |p.2| ^ (n - 1)) :=
    (Real.continuous_rpow_const hn1).comp (continuous_abs.comp continuous_snd)
  exact (continuous_const.sub (continuous_const.mul hpow1)).sub
    ((continuous_const.mul continuous_snd).mul hpow2)

/-- Global continuity of `Function.uncurry (boucWenF₂ α β ζ n)` on `ℝ × ℝ` for `1 ≤ n`. -/
theorem continuous_boucWenF₂ (α β ζ n : ℝ) (hn : 1 ≤ n) :
    Continuous (Function.uncurry (boucWenF₂ α β ζ n)) := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  change Continuous (fun p : ℝ × ℝ ↦ α - β * |p.2| ^ n + ζ * p.2 * |p.2| ^ (n - 1))
  have hpow1 : Continuous (fun p : ℝ × ℝ ↦ |p.2| ^ n) :=
    (Real.continuous_rpow_const hn0).comp (continuous_abs.comp continuous_snd)
  have hpow2 : Continuous (fun p : ℝ × ℝ ↦ |p.2| ^ (n - 1)) :=
    (Real.continuous_rpow_const hn1).comp (continuous_abs.comp continuous_snd)
  exact (continuous_const.sub (continuous_const.mul hpow1)).add
    ((continuous_const.mul continuous_snd).mul hpow2)

/-- Constant zero anhysteresis curve `α(v) = 0` for the Bouc–Wen model. -/
def boucWenAnhysteresis (_v : ℝ) : ℝ := 0

/-- Definitional unfolding of `boucWenAnhysteresis`. -/
theorem boucWenAnhysteresis_def :
    boucWenAnhysteresis = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem boucWenAnhysteresis_apply (v : ℝ) :
    boucWenAnhysteresis v = 0 := rfl

/-- `boucWenAnhysteresis` is an anhysteresis function for `(boucWenF₁, boucWenF₂)`. -/
theorem boucWen_isAnhysteresisFunction (α β ζ n : ℝ) :
    IsAnhysteresisFunction (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) boucWenAnhysteresis := by
  refine (isAnhysteresisFunction_iff _ _ _).mpr ⟨continuous_const, fun v ↦ ?_⟩
  simp only [boucWenAnhysteresis_apply, boucWenF₁_apply, boucWenF₂_apply, mul_zero, zero_mul,
    sub_zero, add_zero]

/-- Uniqueness of the zero anhysteresis curve whenever `ζ ≠ 0`:
`boucWenF₁ α β ζ n v γ = boucWenF₂ α β ζ n v γ ↔ γ = 0`. -/
theorem boucWenF₁_eq_boucWenF₂_iff (α β : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (n v γ : ℝ) :
    boucWenF₁ α β ζ n v γ = boucWenF₂ α β ζ n v γ ↔ γ = 0 := by
  constructor
  · intro heq
    simp only [boucWenF₁_apply, boucWenF₂_apply] at heq
    have hmul : 2 * ζ * (γ * |γ| ^ (n - 1)) = 0 := by linarith
    have h0 : γ * |γ| ^ (n - 1) = 0 := by
      rcases mul_eq_zero.mp hmul with h2ζ | h0
      · exact False.elim (hζ ((mul_eq_zero.mp h2ζ).resolve_left two_ne_zero))
      · exact h0
    rcases mul_eq_zero.mp h0 with rfl | hpow
    · rfl
    · by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) (n - 1)).ne' hpow
  · rintro rfl
    simp only [boucWenF₁_apply, boucWenF₂_apply, mul_zero, zero_mul, sub_zero, add_zero]

end BoucWenModel

section BoucWenConvergence

private lemma boucWen_term₁_nonpos_of_nonpos {β ζ n γ : ℝ} (hn : 1 ≤ n) (h₂ : β - ζ ≤ 0)
    (hγ : γ ≤ 0) :
    (β + ζ * Real.sign γ) * |γ| ^ n ≤ 0 := by
  rcases hγ.eq_or_lt with rfl | hlt
  · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow (by linarith : n ≠ 0),
      le_refl]
  · rw [Real.sign_of_neg hlt]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma boucWen_term₁_nonneg_of_nonneg {β ζ n γ : ℝ} (hn : 1 ≤ n) (h₁ : 0 ≤ β + ζ)
    (hγ : 0 ≤ γ) :
    0 ≤ (β + ζ * Real.sign γ) * |γ| ^ n := by
  rcases hγ.eq_or_lt with rfl | hlt
  · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow (by linarith : n ≠ 0),
      le_refl]
  · rw [Real.sign_of_pos hlt, mul_one]
    exact mul_nonneg h₁ (Real.rpow_nonneg (abs_nonneg _) _)

private lemma boucWen_term₂_nonpos_of_nonneg {β ζ n γ : ℝ} (hn : 1 ≤ n) (h₂ : β - ζ ≤ 0)
    (hγ : 0 ≤ γ) :
    (β - ζ * Real.sign γ) * |γ| ^ n ≤ 0 := by
  rcases hγ.eq_or_lt with rfl | hlt
  · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero, Real.zero_rpow (by linarith : n ≠ 0),
      le_refl]
  · rw [Real.sign_of_pos hlt]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma boucWen_term₂_nonneg_of_nonpos {β ζ n γ : ℝ} (hn : 1 ≤ n) (h₁ : 0 ≤ β + ζ)
    (hγ : γ ≤ 0) :
    0 ≤ (β - ζ * Real.sign γ) * |γ| ^ n := by
  rcases hγ.eq_or_lt with rfl | hlt
  · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero, Real.zero_rpow (by linarith : n ≠ 0),
      le_refl]
  · rw [Real.sign_of_neg hlt]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)

/-- First Bouc–Wen convergence inequality (``,
`main.tex` lines 711–742). -/
theorem boucWen_ineq₁ (β ζ n : ℝ) (hn : 1 ≤ n) (h₁ : 0 ≤ β + ζ) (h₂ : β - ζ ≤ 0)
    {γ₁ γ₂ : ℝ} (hγ : γ₂ ≤ γ₁) :
    (β + ζ * Real.sign γ₂) * |γ₂| ^ n ≤ (β + ζ * Real.sign γ₁) * |γ₁| ^ n := by
  have hn0 : 0 ≤ n := by linarith
  rcases le_or_gt 0 γ₂ with h2pos | h2neg
  · have h1pos : 0 ≤ γ₁ := h2pos.trans hγ
    rcases h2pos.eq_or_lt with rfl | h2gt
    · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero,
        Real.zero_rpow (by linarith : n ≠ 0)]
      exact boucWen_term₁_nonneg_of_nonneg hn h₁ h1pos
    · have h1gt : 0 < γ₁ := h2gt.trans_le hγ
      rw [Real.sign_of_pos h2gt, Real.sign_of_pos h1gt, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ h₁
      exact Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_pos h2gt, abs_of_pos h1gt]; exact hγ)
        hn0
  · rcases le_or_gt γ₁ 0 with h1nonpos | h1pos
    · rcases h1nonpos.eq_or_lt with rfl | h1lt
      · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero,
          Real.zero_rpow (by linarith : n ≠ 0)]
        exact boucWen_term₁_nonpos_of_nonpos hn h₂ h2neg.le
      · rw [Real.sign_of_neg h2neg, Real.sign_of_neg h1lt]
        have hpow : |γ₁| ^ n ≤ |γ₂| ^ n :=
          Real.rpow_le_rpow (abs_nonneg _)
            (by rw [abs_of_neg h1lt, abs_of_neg h2neg]; linarith) hn0
        nlinarith [show β + ζ * (-1) ≤ 0 by linarith]
    · exact (boucWen_term₁_nonpos_of_nonpos hn h₂ h2neg.le).trans
        (boucWen_term₁_nonneg_of_nonneg hn h₁ h1pos.le)

/-- Second Bouc–Wen convergence inequality (``,
`main.tex` lines 718–742). -/
theorem boucWen_ineq₂ (β ζ n : ℝ) (hn : 1 ≤ n) (h₁ : 0 ≤ β + ζ) (h₂ : β - ζ ≤ 0)
    {γ₁ γ₂ : ℝ} (hγ : γ₂ ≤ γ₁) :
    (β - ζ * Real.sign γ₁) * |γ₁| ^ n ≤ (β - ζ * Real.sign γ₂) * |γ₂| ^ n := by
  have hn0 : 0 ≤ n := by linarith
  rcases le_or_gt 0 γ₂ with h2pos | h2neg
  · have h1pos : 0 ≤ γ₁ := h2pos.trans hγ
    rcases h2pos.eq_or_lt with rfl | h2gt
    · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero,
        Real.zero_rpow (by linarith : n ≠ 0)]
      exact boucWen_term₂_nonpos_of_nonneg hn h₂ h1pos
    · have h1gt : 0 < γ₁ := h2gt.trans_le hγ
      rw [Real.sign_of_pos h2gt, Real.sign_of_pos h1gt, mul_one]
      have hpow : |γ₂| ^ n ≤ |γ₁| ^ n :=
        Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_pos h2gt, abs_of_pos h1gt]; exact hγ) hn0
      nlinarith
  · rcases le_or_gt γ₁ 0 with h1nonpos | h1pos
    · rcases h1nonpos.eq_or_lt with rfl | h1lt
      · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero,
          Real.zero_rpow (by linarith : n ≠ 0)]
        exact boucWen_term₂_nonneg_of_nonpos hn h₁ h2neg.le
      · rw [Real.sign_of_neg h2neg, Real.sign_of_neg h1lt]
        have hpow : |γ₁| ^ n ≤ |γ₂| ^ n :=
          Real.rpow_le_rpow (abs_nonneg _)
            (by rw [abs_of_neg h1lt, abs_of_neg h2neg]; linarith) hn0
        nlinarith [show 0 ≤ β - ζ * (-1) by linarith]
    · exact (boucWen_term₂_nonpos_of_nonneg hn h₂ h1pos.le).trans
        (boucWen_term₂_nonneg_of_nonpos hn h₁ h2neg.le)

/-- Strict first Bouc–Wen convergence inequality under `0 < β + ζ` and `β - ζ < 0`. -/
theorem boucWen_strict_ineq₁ (β ζ n : ℝ) (hn : 1 ≤ n) (h₁ : 0 < β + ζ) (h₂ : β - ζ < 0)
    {γ₁ γ₂ : ℝ} (hγ : γ₂ < γ₁) :
    (β + ζ * Real.sign γ₂) * |γ₂| ^ n < (β + ζ * Real.sign γ₁) * |γ₁| ^ n := by
  have hn_pos : 0 < n := by linarith
  rcases le_or_gt 0 γ₂ with h2pos | h2neg
  · have h1gt : 0 < γ₁ := h2pos.trans_lt hγ
    have hpow : |γ₂| ^ n < |γ₁| ^ n :=
      Real.rpow_lt_rpow (abs_nonneg _) (by rw [abs_of_nonneg h2pos, abs_of_pos h1gt]; exact hγ)
        hn_pos
    rcases h2pos.eq_or_lt with rfl | h2gt
    · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow hn_pos.ne']
      rw [Real.sign_of_pos h1gt, mul_one]
      exact mul_pos h₁ (Real.rpow_pos_of_pos (abs_pos.mpr h1gt.ne') n)
    · rw [Real.sign_of_pos h2gt, Real.sign_of_pos h1gt, mul_one]
      exact mul_lt_mul_of_pos_left hpow h₁
  · rcases le_or_gt γ₁ 0 with h1nonpos | h1pos
    · rcases h1nonpos.eq_or_lt with rfl | h1lt
      · simp only [Real.sign_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow hn_pos.ne']
        rw [Real.sign_of_neg h2neg]
        have hpow_pos : 0 < |γ₂| ^ n := Real.rpow_pos_of_pos (abs_pos.mpr h2neg.ne) n
        nlinarith
      · rw [Real.sign_of_neg h2neg, Real.sign_of_neg h1lt]
        have hpow : |γ₁| ^ n < |γ₂| ^ n :=
          Real.rpow_lt_rpow (abs_nonneg _)
            (by rw [abs_of_neg h1lt, abs_of_neg h2neg]; linarith) hn_pos
        nlinarith [show β + ζ * (-1) < 0 by linarith]
    · have ht2 : (β + ζ * Real.sign γ₂) * |γ₂| ^ n < 0 := by
        rw [Real.sign_of_neg h2neg]
        have hpow_pos : 0 < |γ₂| ^ n := Real.rpow_pos_of_pos (abs_pos.mpr h2neg.ne) n
        nlinarith
      have ht1 : 0 < (β + ζ * Real.sign γ₁) * |γ₁| ^ n := by
        rw [Real.sign_of_pos h1pos, mul_one]
        exact mul_pos h₁ (Real.rpow_pos_of_pos (abs_pos.mpr h1pos.ne') n)
      exact ht2.trans ht1

/-- Strict second Bouc–Wen convergence inequality under `0 < β + ζ` and `β - ζ < 0`. -/
theorem boucWen_strict_ineq₂ (β ζ n : ℝ) (hn : 1 ≤ n) (h₁ : 0 < β + ζ) (h₂ : β - ζ < 0)
    {γ₁ γ₂ : ℝ} (hγ : γ₂ < γ₁) :
    (β - ζ * Real.sign γ₁) * |γ₁| ^ n < (β - ζ * Real.sign γ₂) * |γ₂| ^ n := by
  have hn_pos : 0 < n := by linarith
  rcases le_or_gt 0 γ₂ with h2pos | h2neg
  · have h1gt : 0 < γ₁ := h2pos.trans_lt hγ
    have hpow : |γ₂| ^ n < |γ₁| ^ n :=
      Real.rpow_lt_rpow (abs_nonneg _) (by rw [abs_of_nonneg h2pos, abs_of_pos h1gt]; exact hγ)
        hn_pos
    rcases h2pos.eq_or_lt with rfl | h2gt
    · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero, Real.zero_rpow hn_pos.ne']
      rw [Real.sign_of_pos h1gt, mul_one]
      exact mul_neg_of_neg_of_pos h₂ (Real.rpow_pos_of_pos (abs_pos.mpr h1gt.ne') n)
    · rw [Real.sign_of_pos h2gt, Real.sign_of_pos h1gt, mul_one]
      nlinarith
  · rcases le_or_gt γ₁ 0 with h1nonpos | h1pos
    · rcases h1nonpos.eq_or_lt with rfl | h1lt
      · simp only [Real.sign_zero, mul_zero, sub_zero, abs_zero, Real.zero_rpow hn_pos.ne']
        rw [Real.sign_of_neg h2neg]
        have hpow_pos : 0 < |γ₂| ^ n := Real.rpow_pos_of_pos (abs_pos.mpr h2neg.ne) n
        nlinarith
      · rw [Real.sign_of_neg h2neg, Real.sign_of_neg h1lt]
        have hpow : |γ₁| ^ n < |γ₂| ^ n :=
          Real.rpow_lt_rpow (abs_nonneg _)
            (by rw [abs_of_neg h1lt, abs_of_neg h2neg]; linarith) hn_pos
        nlinarith [show 0 < β - ζ * (-1) by linarith]
    · have ht1 : (β - ζ * Real.sign γ₁) * |γ₁| ^ n < 0 := by
        rw [Real.sign_of_pos h1pos, mul_one]
        exact mul_neg_of_neg_of_pos h₂ (Real.rpow_pos_of_pos (abs_pos.mpr h1pos.ne') n)
      have ht2 : 0 < (β - ζ * Real.sign γ₂) * |γ₂| ^ n := by
        rw [Real.sign_of_neg h2neg]
        have hpow_pos : 0 < |γ₂| ^ n := Real.rpow_pos_of_pos (abs_pos.mpr h2neg.ne) n
        nlinarith
      exact ht1.trans ht2

/-- Babuška monotonicity of `(boucWenF₁ α β ζ n, boucWenF₂ α β ζ n)` when `1 ≤ n`,
`0 ≤ β + ζ`, and `β - ζ ≤ 0`. -/
theorem boucWen_isBabuskaMonotone (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : 0 ≤ β + ζ) (h₂ : β - ζ ≤ 0) :
    IsBabuskaMonotone (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) := by
  refine (isBabuskaMonotone_iff _ _).mpr ⟨fun v γ₂ γ₁ hγ ↦ ?_, fun v γ₂ γ₁ hγ ↦ ?_⟩
  · rw [boucWenF₁_eq_sign, boucWenF₁_eq_sign]
    linarith [boucWen_ineq₁ β ζ n hn h₁ h₂ hγ]
  · rw [boucWenF₂_eq_sign, boucWenF₂_eq_sign]
    linarith [boucWen_ineq₂ β ζ n hn h₁ h₂ hγ]

/-- Strict Babuška monotonicity of `(boucWenF₁ α β ζ n, boucWenF₂ α β ζ n)` when `1 ≤ n`,
`0 < β + ζ`, and `β - ζ < 0`. -/
theorem boucWen_isBabuskaStrictMonotone (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : 0 < β + ζ) (h₂ : β - ζ < 0) :
    IsBabuskaStrictMonotone (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) := by
  refine (isBabuskaStrictMonotone_iff _ _).mpr ⟨fun v γ₂ γ₁ hγ ↦ ?_, fun v γ₂ γ₁ hγ ↦ ?_⟩
  · rw [boucWenF₁_eq_sign, boucWenF₁_eq_sign]
    linarith [boucWen_strict_ineq₁ β ζ n hn h₁ h₂ hγ]
  · rw [boucWenF₂_eq_sign, boucWenF₂_eq_sign]
    linarith [boucWen_strict_ineq₂ β ζ n hn h₁ h₂ hγ]

/-- **Bouc–Wen discrete sequence convergence** (`main.tex` lines 771): when `1 ≤ n`, `0 ≤ β + ζ`,
and `β - ζ ≤ 0`, every initial state `γ₀ ∈ ℝ` generates convergent sequences `(γ_n)` and `(ζ_n)`
towards a fixed-point pair `(γ_*, ζ_*)`. -/
theorem boucWen_sequences_convergent (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : 0 ≤ β + ζ) (h₂ : β - ζ ≤ 0)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) :
    ∃ γ_star ζ_star : ℝ,
      Tendsto (gammaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
        (𝓝 γ_star) ∧
      Tendsto (zetaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
        (𝓝 ζ_star) ∧
      upParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uPlusPer u_p t₁) (u_p t₁) γ_star =
        ζ_star ∧
      downParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uMinusPer u_p T t₁) (u_p 0) ζ_star =
        γ_star :=
  sequences_bounded_convergent (continuous_boucWenF₁ α β ζ n hn)
    (continuous_boucWenF₂ α β ζ n hn) (boucWen_isBabuskaMonotone α β ζ n hn h₁ h₂)
    (boucWen_isAnhysteresisFunction α β ζ n) ht₁ ht₁T hv γ₀

/-- **Bouc–Wen periodic orbit attractor** (`main.tex` line 771): when `1 ≤ n`, `0 ≤ β + ζ`, and
`β - ζ ≤ 0`, for every simple periodic input `u_p` and initial state `γ₀`, the Bouc–Wen model
converges to a `T`-periodic orbit both discretely and uniformly in continuous time on `[0, T]`. -/
theorem boucWen_accommodation_periodic_attractor (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : 0 ≤ β + ζ) (h₂ : β - ζ ≤ 0)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) (γ₀ : ℝ) :
    ∃ γ_star ζ_star : ℝ,
      Tendsto (gammaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
        (𝓝 γ_star) ∧
      Tendsto (zetaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
        (𝓝 ζ_star) ∧
      upParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uPlusPer u_p t₁) (u_p t₁) γ_star =
        ζ_star ∧
      downParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uMinusPer u_p T t₁) (u_p 0) ζ_star =
        γ_star ∧
      (∀ t : ℝ, 0 ≤ t →
        outputMap (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p (t + T) γ_star =
          outputMap (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p t γ_star) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n_cyc ≥ N, ∀ t ∈ Icc 0 T,
        |outputMap (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p (t + (n_cyc : ℝ) * T) γ₀ -
          outputMap (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p t γ_star| ≤ ε :=
  accommodation_periodic_attractor (continuous_boucWenF₁ α β ζ n hn)
    (continuous_boucWenF₂ α β ζ n hn) (boucWen_isBabuskaMonotone α β ζ n hn h₁ h₂)
    (boucWen_isAnhysteresisFunction α β ζ n) hu γ₀

/-- **Uniqueness of the attracting Bouc–Wen periodic orbit**: under strict parameter inequalities
`1 ≤ n`, `0 < β + ζ`, `β - ζ < 0`, and `u_p 0 < u_p t₁`, there is a unique periodic-orbit
pair `(γ_*, ζ_*)` attracting all initial states `γ₀ : ℝ`. -/
theorem boucWen_sequences_convergent_unique (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : 0 < β + ζ) (h₂ : β - ζ < 0)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁) :
    ∃! p : ℝ × ℝ,
      upParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uPlusPer u_p t₁) (u_p t₁) p.1 = p.2 ∧
      downParam (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) (uMinusPer u_p T t₁) (u_p 0) p.2 =
        p.1 ∧
      ∀ γ₀ : ℝ,
        Tendsto (gammaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
          (𝓝 p.1) ∧
        Tendsto (zetaSeq (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) u_p T t₁ γ₀) atTop
          (𝓝 p.2) :=
  sequences_convergent_unique (continuous_boucWenF₁ α β ζ n hn)
    (continuous_boucWenF₂ α β ζ n hn) (boucWen_isBabuskaStrictMonotone α β ζ n hn h₁ h₂)
    (boucWen_isAnhysteresisFunction α β ζ n) ht₁ ht₁T hv

/-- **Concrete numerical convergence example (`main.tex` line 771)**:
for `α = 1, β = 1, ζ = 2` and any `n ≥ 1`, under every simple periodic input `u_p` there is a
unique `T`-periodic orbit attracting every initial state `γ₀ ∈ ℝ`. -/
theorem boucWen_convergent_example (n : ℝ) (hn : 1 ≤ n)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) :
    ∃! p : ℝ × ℝ,
      upParam (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) (uPlusPer u_p t₁) (u_p t₁) p.1 = p.2 ∧
      downParam (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) (uMinusPer u_p T t₁) (u_p 0) p.2 =
        p.1 ∧
      (∀ t : ℝ, 0 ≤ t →
        outputMap (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p (t + T) p.1 =
          outputMap (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p t p.1) ∧
      ∀ γ₀ : ℝ,
        Tendsto (gammaSeq (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p T t₁ γ₀) atTop
          (𝓝 p.1) ∧
        Tendsto (zetaSeq (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p T t₁ γ₀) atTop
          (𝓝 p.2) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n_cyc ≥ N, ∀ t ∈ Icc 0 T,
          |outputMap (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p
              (t + (n_cyc : ℝ) * T) γ₀ -
            outputMap (boucWenF₁ 1 1 2 n) (boucWenF₂ 1 1 2 n) u_p t p.1| ≤ ε := by
  have h₁ : (0 : ℝ) < 1 + 2 := by norm_num
  have h₂ : (1 : ℝ) - 2 < 0 := by norm_num
  have h₁' : (0 : ℝ) ≤ 1 + 2 := h₁.le
  have h₂' : (1 : ℝ) - 2 ≤ 0 := h₂.le
  obtain ⟨p, ⟨hup, hdown, hconv⟩, huniq⟩ :=
    boucWen_sequences_convergent_unique 1 1 2 n hn h₁ h₂ hu.2.1.le hu.2.2.1.le hu.2.2.2.2.2.2.1
  obtain ⟨γ₀_star, ζ₀_star, htγ₀, htζ₀, _, _, hper₀, _⟩ :=
    boucWen_accommodation_periodic_attractor 1 1 2 n hn h₁' h₂' hu 0
  have hp1 : γ₀_star = p.1 := tendsto_nhds_unique htγ₀ (hconv 0).1
  have hp2 : ζ₀_star = p.2 := tendsto_nhds_unique htζ₀ (hconv 0).2
  refine ⟨p, ⟨hup, hdown, fun t ht ↦ by simpa only [hp1] using hper₀ t ht, fun γ₀ ↦ ?_⟩,
    fun q hq ↦ huniq q ⟨hq.1, hq.2.1, fun γ₀ ↦ ⟨(hq.2.2.2 γ₀).1, (hq.2.2.2 γ₀).2.1⟩⟩⟩
  obtain ⟨γ_lim, ζ_lim, htγ, htζ, _, _, _, hunif⟩ :=
    boucWen_accommodation_periodic_attractor 1 1 2 n hn h₁' h₂' hu γ₀
  have hγ_eq : γ_lim = p.1 := tendsto_nhds_unique htγ (hconv γ₀).1
  have hζ_eq : ζ_lim = p.2 := tendsto_nhds_unique htζ (hconv γ₀).2
  refine ⟨hγ_eq ▸ htγ, hζ_eq ▸ htζ, fun ε hε ↦ ?_⟩
  simpa only [hγ_eq] using hunif ε hε

/-- Specialization of `boucWen_convergent_example` to `n = 1`. -/
theorem boucWen_convergent_example_n1 {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    ∃! p : ℝ × ℝ,
      upParam (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) (uPlusPer u_p t₁) (u_p t₁) p.1 = p.2 ∧
      downParam (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) (uMinusPer u_p T t₁) (u_p 0) p.2 =
        p.1 ∧
      (∀ t : ℝ, 0 ≤ t →
        outputMap (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p (t + T) p.1 =
          outputMap (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p t p.1) ∧
      ∀ γ₀ : ℝ,
        Tendsto (gammaSeq (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p T t₁ γ₀) atTop
          (𝓝 p.1) ∧
        Tendsto (zetaSeq (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p T t₁ γ₀) atTop
          (𝓝 p.2) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n_cyc ≥ N, ∀ t ∈ Icc 0 T,
          |outputMap (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p
              (t + (n_cyc : ℝ) * T) γ₀ -
            outputMap (boucWenF₁ 1 1 2 1) (boucWenF₂ 1 1 2 1) u_p t p.1| ≤ ε :=
  boucWen_convergent_example 1 le_rfl hu

/-- Specialization of `boucWen_convergent_example` to `n = 2`. -/
theorem boucWen_convergent_example_n2 {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    ∃! p : ℝ × ℝ,
      upParam (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) (uPlusPer u_p t₁) (u_p t₁) p.1 = p.2 ∧
      downParam (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) (uMinusPer u_p T t₁) (u_p 0) p.2 =
        p.1 ∧
      (∀ t : ℝ, 0 ≤ t →
        outputMap (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p (t + T) p.1 =
          outputMap (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p t p.1) ∧
      ∀ γ₀ : ℝ,
        Tendsto (gammaSeq (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p T t₁ γ₀) atTop
          (𝓝 p.1) ∧
        Tendsto (zetaSeq (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p T t₁ γ₀) atTop
          (𝓝 p.2) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n_cyc ≥ N, ∀ t ∈ Icc 0 T,
          |outputMap (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p
              (t + (n_cyc : ℝ) * T) γ₀ -
            outputMap (boucWenF₁ 1 1 2 2) (boucWenF₂ 1 1 2 2) u_p t p.1| ≤ ε :=
  boucWen_convergent_example 2 (by norm_num) hu

end BoucWenConvergence

section BoucWenDivergence

/-- Reversed strict Babuška monotonicity (`IsBabuskaDivergent`) for `(boucWenF₁, boucWenF₂)`
under `1 ≤ n`, `β + ζ < 0` (``), and
`0 < β - ζ` (``). -/
theorem boucWen_isBabuskaDivergent (α β ζ n : ℝ) (hn : 1 ≤ n)
    (h₁ : β + ζ < 0) (h₂ : 0 < β - ζ) :
    IsBabuskaDivergent (boucWenF₁ α β ζ n) (boucWenF₂ α β ζ n) := by
  have hStrict := boucWen_isBabuskaStrictMonotone 0 (-β) (-ζ) n hn (by linarith) (by linarith)
  have hf1_eq : ∀ v γ : ℝ, boucWenF₁ α β ζ n v γ = α - boucWenF₁ 0 (-β) (-ζ) n v γ :=
    fun v γ ↦ by simp only [boucWenF₁_apply]; ring
  have hf2_eq : ∀ v γ : ℝ, boucWenF₂ α β ζ n v γ = α - boucWenF₂ 0 (-β) (-ζ) n v γ :=
    fun v γ ↦ by simp only [boucWenF₂_apply]; ring
  refine (isBabuskaDivergent_iff _ _).mpr ⟨fun v γ₁ γ₂ hγ ↦ ?_, fun v γ₁ γ₂ hγ ↦ ?_⟩
  · rw [hf1_eq v γ₁, hf1_eq v γ₂]
    exact sub_lt_sub_left (hStrict.1 v hγ) α
  · rw [hf2_eq v γ₁, hf2_eq v γ₂]
    exact sub_lt_sub_left (hStrict.2 v hγ) α

/-- Global one-sided Lipschitz regularity of the linear-in-`|γ|` Bouc–Wen model (`n = 1`) with
uniform bound `|β| + |ζ|`. -/
theorem boucWen_linear_isDuhemOneSidedLipschitz (α β ζ : ℝ) :
    IsDuhemOneSidedLipschitz (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1)
      (fun _ ↦ |β| + |ζ|) (fun _ ↦ |β| + |ζ|) := by
  refine (isDuhemOneSidedLipschitz_iff _ _ _ _).mpr ⟨fun v γ₁ γ₂ ↦ ?_, fun v γ₁ γ₂ ↦ ?_⟩
  · have hdiff : boucWenF₁ α β ζ 1 v γ₁ - boucWenF₁ α β ζ 1 v γ₂ =
        -β * (|γ₁| - |γ₂|) - ζ * (γ₁ - γ₂) := by
      rw [boucWenF₁_one, boucWenF₁_one]
      ring
    have habs : |(boucWenF₁ α β ζ 1 v γ₁ - boucWenF₁ α β ζ 1 v γ₂) * (γ₁ - γ₂)| ≤
        (|β| + |ζ|) * (γ₁ - γ₂) ^ 2 := by
      rw [hdiff, abs_mul]
      calc |-β * (|γ₁| - |γ₂|) - ζ * (γ₁ - γ₂)| * |γ₁ - γ₂|
        _ ≤ (|-β * (|γ₁| - |γ₂|)| + |ζ * (γ₁ - γ₂)|) * |γ₁ - γ₂| := by
            gcongr; exact abs_sub _ _
        _ = (|β| * abs (|γ₁| - |γ₂|) + |ζ| * |γ₁ - γ₂|) * |γ₁ - γ₂| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (|β| * |γ₁ - γ₂| + |ζ| * |γ₁ - γ₂|) * |γ₁ - γ₂| :=
            mul_le_mul_of_nonneg_right
              (add_le_add_left
                (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub γ₁ γ₂) (abs_nonneg β)) _)
              (abs_nonneg _)
        _ = (|β| + |ζ|) * |γ₁ - γ₂| ^ 2 := by ring
        _ = (|β| + |ζ|) * (γ₁ - γ₂) ^ 2 := by rw [sq_abs]
    exact (abs_le.mp habs).2
  · have hdiff : boucWenF₂ α β ζ 1 v γ₁ - boucWenF₂ α β ζ 1 v γ₂ =
        -β * (|γ₁| - |γ₂|) + ζ * (γ₁ - γ₂) := by
      rw [boucWenF₂_one, boucWenF₂_one]
      ring
    have habs : |(boucWenF₂ α β ζ 1 v γ₁ - boucWenF₂ α β ζ 1 v γ₂) * (γ₁ - γ₂)| ≤
        (|β| + |ζ|) * (γ₁ - γ₂) ^ 2 := by
      rw [hdiff, abs_mul]
      calc |-β * (|γ₁| - |γ₂|) + ζ * (γ₁ - γ₂)| * |γ₁ - γ₂|
        _ ≤ (|-β * (|γ₁| - |γ₂|)| + |ζ * (γ₁ - γ₂)|) * |γ₁ - γ₂| := by
            gcongr; exact abs_add_le _ _
        _ = (|β| * abs (|γ₁| - |γ₂|) + |ζ| * |γ₁ - γ₂|) * |γ₁ - γ₂| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (|β| * |γ₁ - γ₂| + |ζ| * |γ₁ - γ₂|) * |γ₁ - γ₂| :=
            mul_le_mul_of_nonneg_right
              (add_le_add_left
                (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub γ₁ γ₂) (abs_nonneg β)) _)
              (abs_nonneg _)
        _ = (|β| + |ζ|) * |γ₁ - γ₂| ^ 2 := by ring
        _ = (|β| + |ζ|) * (γ₁ - γ₂) ^ 2 := by rw [sq_abs]
    linarith [(abs_le.mp habs).1]

/-- **Bouc–Wen divergence criterion** (`main.tex` lines 773–778): for `n = 1`, `β + ζ < 0`,
`0 < β - ζ`, and `u_p 0 < u_p t₁`, the displacement `γ ↦ returnMap ... γ - γ` is strictly
increasing, `returnMap` has at most one fixed point, and every non-equilibrium initial state
`γ₀` (`returnMap ... γ₀ ≠ γ₀`) diverges (`(γ_n, ζ_n) → (+∞, +∞)` or `(-∞, -∞)`). -/
theorem boucWen_sequences_divergent (α β ζ : ℝ) (h₁ : β + ζ < 0) (h₂ : 0 < β - ζ)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁) :
    StrictMono (fun γ : ℝ ↦
      returnMap (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ - γ) ∧
    (∀ {γ₁ γ₂ : ℝ},
      returnMap (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₁ = γ₁ →
      returnMap (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₂ = γ₂ →
      γ₁ = γ₂) ∧
    (∀ {γ₀ : ℝ},
      returnMap (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₀ ≠ γ₀ →
      (Tendsto (gammaSeq (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₀) atTop atTop ∧
        Tendsto (zetaSeq (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₀) atTop atTop) ∨
      (Tendsto (gammaSeq (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₀) atTop atBot ∧
        Tendsto (zetaSeq (boucWenF₁ α β ζ 1) (boucWenF₂ α β ζ 1) u_p T t₁ γ₀) atTop atBot)) := by
  have hf₁ := continuous_boucWenF₁ α β ζ 1 le_rfl
  have hf₂ := continuous_boucWenF₂ α β ζ 1 le_rfl
  have hLip := boucWen_linear_isDuhemOneSidedLipschitz α β ζ
  have hDiv := boucWen_isBabuskaDivergent α β ζ 1 le_rfl h₁ h₂
  refine ⟨returnMap_sub_strictMono hf₁ hf₂ hLip continuous_const continuous_const hDiv
      ht₁ ht₁T hv,
    fun hfix₁ hfix₂ ↦ returnMap_fixedPoint_unique_of_divergent hf₁ hf₂ hLip continuous_const
      continuous_const hDiv ht₁ ht₁T hv hfix₁ hfix₂,
    fun hne ↦ sequences_divergent hf₁ hf₂ hLip continuous_const continuous_const hDiv ht₁ ht₁T hv
      hne⟩

private lemma boucWen_divEx_exp_one_fifth_lower : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
  linarith [Real.add_one_le_exp (1 / 5 : ℝ)]

private lemma boucWen_divEx_exp_one_fifth_upper : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h := Real.add_one_le_exp (-1 / 5 : ℝ)
  have hpos : (0 : ℝ) < Real.exp (-1 / 5) := Real.exp_pos _
  rw [show (-1 / 5 : ℝ) = -(1 / 5) by ring, Real.exp_neg] at h
  rw [← inv_inv (Real.exp (1 / 5))]
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)

private lemma boucWen_divEx_exp_three_fifths_upper : Real.exp (3 / 5) ≤ 125 / 64 := by
  rw [show (3 / 5 : ℝ) = (3 : ℕ) * (1 / 5) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le boucWen_divEx_exp_one_fifth_upper 3).trans_eq
    (by norm_num)

private lemma boucWen_divEx_downSol_bounds {v : ℝ} (hv : v ∈ Icc (-1) 1) :
    0 ≤ 1 / 3 - (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * (1 - v) / 10) := by
  have hcoeff_pos : 0 < 4 / 3 - Real.exp (1 / 5) := by
    linarith [boucWen_divEx_exp_one_fifth_upper]
  have hcoeff_le : 4 / 3 - Real.exp (1 / 5) ≤ 2 / 15 := by
    linarith [boucWen_divEx_exp_one_fifth_lower]
  have hexp_le : Real.exp (3 * (1 - v) / 10) ≤ 125 / 64 := by
    have harg : 3 * (1 - v) / 10 ≤ 3 / 5 := by linarith [hv.1]
    exact (Real.exp_le_exp.mpr harg).trans boucWen_divEx_exp_three_fifths_upper
  have hprod : (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * (1 - v) / 10) ≤ 25 / 96 := by
    calc (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * (1 - v) / 10)
      _ ≤ (2 / 15) * (125 / 64) :=
          mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le (by norm_num)
      _ = 25 / 96 := by norm_num
  linarith

/-- Closed-form ascending branch on `[-1, ∞)` starting at `(-1, 0)` for the numerical divergence
example `α = 1 / 10, β = 1 / 10, ζ = -1 / 5, n = 1` (`main.tex` line 778). -/
theorem boucWen_divergent_example_upBranch {v : ℝ} (hv : -1 ≤ v) :
    duhemUpBranch (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) (-1) 0 v =
      Real.exp ((v + 1) / 10) - 1 := by
  let f₁ := boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1
  let f₂ := boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1
  let y₁ : ℝ → ℝ := fun w ↦ Real.exp ((w + 1) / 10) - 1
  have hcont : ContinuousOn y₁ (Ici (-1)) :=
    (Real.continuous_exp.comp ((continuous_id.add continuous_const).div_const 10)).sub
      continuous_const |>.continuousOn
  have hinit : y₁ (-1) = 0 := by
    simp only [y₁]
    norm_num
  have hderiv : ∀ w ∈ Ioi (-1), HasDerivAt y₁ (f₁ w (y₁ w)) w := by
    intro w hw
    have hw_nn : 0 ≤ y₁ w := by
      have harg : 0 ≤ (w + 1) / 10 := by linarith [mem_Ioi.mp hw]
      simpa only [y₁, sub_nonneg] using Real.one_le_exp harg
    have hd_arg : HasDerivAt (fun x : ℝ ↦ (x + 1) / 10) (1 / 10) w := by
      simpa only [one_div] using ((hasDerivAt_id' w).add_const (1 : ℝ)).div_const (10 : ℝ)
    have hd_exp : HasDerivAt y₁ (Real.exp ((w + 1) / 10) * (1 / 10)) w :=
      (hd_arg.exp).sub_const 1
    have hf1_eq : f₁ w (y₁ w) = Real.exp ((w + 1) / 10) * (1 / 10) := by
      simp only [f₁, boucWenF₁_one, abs_of_nonneg hw_nn, y₁]
      ring
    rwa [hf1_eq]
  have heq := eqOn_Ici_duhemUpBranch_of_hasDerivAt
    (continuous_boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl)
    (continuous_boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl)
    (boucWen_linear_isDuhemOneSidedLipschitz (1 / 10) (1 / 10) (-1 / 5))
    continuous_const continuous_const hcont hinit hderiv hv
  exact heq.symm

/-- Closed-form descending branch on `[-1, 1]` starting at `(1, Real.exp (1 / 5) - 1)` for the
numerical divergence example `α = 1 / 10, β = 1 / 10, ζ = -1 / 5, n = 1` (`main.tex` line 778). -/
theorem boucWen_divergent_example_downBranch {v : ℝ} (hv : v ∈ Icc (-1) 1) :
    duhemDownBranch (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) 1 (Real.exp (1 / 5) - 1) v =
      1 / 3 - (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * (1 - v) / 10) := by
  let f₁ := boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1
  let f₂ := boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1
  let ζ₀ : ℝ := Real.exp (1 / 5) - 1
  let u_down : ℝ → ℝ := fun t ↦ 1 - t
  let z : ℝ → ℝ := fun t ↦ 1 / 3 - (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * t / 10)
  let z' : ℝ → ℝ := fun t ↦ -(3 / 10) * (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * t / 10)
  have hu_ac : LocallyACOnNonneg u_down := (locallyACOn_const_sub 1).locallyACOnNonneg
  have hf₁ := continuous_boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl
  have hf₂ := continuous_boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl
  have hLip := boucWen_linear_isDuhemOneSidedLipschitz (1 / 10) (1 / 10) (-1 / 5)
  have hw := isDuhemSolution_duhemOp hf₁ hf₂ hLip continuous_const continuous_const hu_ac ζ₀
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (z' t) t := fun t ↦ by
    have hd_arg : HasDerivAt (fun s : ℝ ↦ 3 * s / 10) (3 / 10) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (3 : ℝ)).div_const (10 : ℝ)
    have hd_mul : HasDerivAt
        (fun s : ℝ ↦ (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 * s / 10))
        ((4 / 3 - Real.exp (1 / 5)) * (Real.exp (3 * t / 10) * (3 / 10))) t :=
      (hd_arg.exp).const_mul (4 / 3 - Real.exp (1 / 5))
    exact ((hasDerivAt_const t (1 / 3 : ℝ)).sub hd_mul).congr_deriv (by simp only [z']; ring)
  have hz'_cont : Continuous z' := by
    dsimp only [z']
    fun_prop
  have hz'_int : IntervalIntegrable z' volume 0 2 := hz'_cont.intervalIntegrable 0 2
  have hz_ac : AbsolutelyContinuousOnInterval z 0 2 := by
    have heq : z = fun t ↦ z 0 + ∫ s in 0..t, z' s := by
      ext t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hz_deriv s) (hz'_cont.intervalIntegrable 0 t)
      linarith
    rw [heq]
    refine (LipschitzWith.const (z 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add ?_
    exact hz'_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hdu_deriv : ∀ t : ℝ, deriv u_down t = -1 := fun t ↦
    ((hasDerivAt_id' t).const_sub (1 : ℝ)).deriv
  have hz_duhem : ∀ᵐ t ∂volume.restrict (Icc 0 2),
      HasDerivAt z (duhemField f₁ f₂ u_down t (z t) + 0) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    have hv_mem : 1 - t ∈ Icc (-1) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hz_nn : 0 ≤ z t := by
      simpa only [z, sub_sub_cancel] using boucWen_divEx_downSol_bounds hv_mem
    have hfield : duhemField f₁ f₂ u_down t (z t) = z' t := by
      rw [duhemField_of_nonpos f₁ f₂ (z t) (by rw [hdu_deriv]; norm_num), hdu_deriv]
      change boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1 (1 - t) (z t) * (-1) = z' t
      rw [boucWenF₂_one, abs_of_nonneg hz_nn]
      simp only [z, z']
      ring
    rw [add_zero, hfield]
    exact hz_deriv t
  have hΛ₀ : (0 : ℝ) ≤ |1 / 10| + |-1 / 5| := by positivity
  have hsq := sq_sub_le_of_duhem_perturbation hLip (by norm_num : (0 : ℝ) ≤ 2)
    (hu_ac 0 2 le_rfl (by norm_num)) hΛ₀ (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (δ₁ := 0) (δ₂ := 0) (E_err := 0) le_rfl le_rfl
    (hw.locallyACOnNonneg 0 2 le_rfl (by norm_num)) hz_ac (r₁ := 0) (r₂ := 0)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (by simpa only [Pi.zero_apply, add_zero] using hw.ae_hasDerivAt))
    hz_duhem (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h0_eq : duhemOp f₁ f₂ u_down ζ₀ 0 = z 0 := by
    rw [hw.initial]
    simp only [z, ζ₀, mul_zero, zero_div, Real.exp_zero, mul_one]
    ring
  rw [h0_eq, sub_self, zero_pow (by norm_num), mul_zero, zero_mul, add_zero, zero_mul] at hsq
  have heq_branch := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  change duhemDownBranch f₁ f₂ 1 ζ₀ v = z (1 - v) at heq_branch
  exact heq_branch

/-- Explicit return-map formula and strict positivity `0 < returnMap ... 0` for the numerical
divergence example `α = 1 / 10, β = 1 / 10, ζ = -1 / 5, n = 1` on `[u_p 0, u_p t₁] = [-1, 1]`.
-/
theorem boucWen_divergent_example_returnMap_zero {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hu0 : u_p 0 = -1) (hu1 : u_p t₁ = 1) :
    returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0 =
      1 / 3 - (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 / 5) ∧
    0 < returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0 := by
  have hret : returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0 =
      1 / 3 - (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 / 5) := by
    rw [returnMap_eq_poincareMap _ _ ht₁ ht₁T, poincareMap_def, hu0, hu1,
      boucWen_divergent_example_upBranch (by norm_num : (-1 : ℝ) ≤ 1),
      show ((1 : ℝ) + 1) / 10 = 1 / 5 by norm_num,
      boucWen_divergent_example_downBranch (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1),
      show 3 * (1 - (-1 : ℝ)) / 10 = 3 / 5 by norm_num]
  refine ⟨hret, ?_⟩
  rw [hret]
  have hcoeff_pos : 0 < 4 / 3 - Real.exp (1 / 5) := by
    linarith [boucWen_divEx_exp_one_fifth_upper]
  have hcoeff_le : 4 / 3 - Real.exp (1 / 5) ≤ 2 / 15 := by
    linarith [boucWen_divEx_exp_one_fifth_lower]
  have hprod : (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 / 5) ≤ 25 / 96 := by
    calc (4 / 3 - Real.exp (1 / 5)) * Real.exp (3 / 5)
      _ ≤ (2 / 15) * (125 / 64) :=
          mul_le_mul hcoeff_le boucWen_divEx_exp_three_fifths_upper (Real.exp_pos _).le
            (by norm_num)
      _ = 25 / 96 := by norm_num
  linarith

/-- **Concrete numerical divergence example (`main.tex` line 778)**:
for `α = 1 / 10, β = 1 / 10, ζ = -1 / 5, n = 1` on `[u_p 0, u_p t₁] = [-1, 1]`,
`returnMap ... γ - γ` is strictly increasing, `returnMap` has at most one fixed point, both
`(γ_n)` and `(ζ_n)` diverge for every non-equilibrium initial state `γ₀`, and at `γ₀ = 0` we
have `0 < returnMap ... 0` and `(γ_n, ζ_n) → (+∞, +∞)`. -/
theorem boucWen_divergent_example {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hu0 : u_p 0 = -1) (hu1 : u_p t₁ = 1) :
    StrictMono (fun γ : ℝ ↦
      returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ - γ) ∧
    (∀ {γ₁ γ₂ : ℝ},
      returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₁ = γ₁ →
      returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₂ = γ₂ →
      γ₁ = γ₂) ∧
    (∀ {γ₀ : ℝ},
      returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
        (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₀ ≠ γ₀ →
      (Tendsto (gammaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
          (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₀) atTop atTop ∧
        Tendsto (zetaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
          (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₀) atTop atTop) ∨
      (Tendsto (gammaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
          (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₀) atTop atBot ∧
        Tendsto (zetaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
          (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ γ₀) atTop atBot)) ∧
    0 < returnMap (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0 ∧
    Tendsto (gammaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0) atTop atTop ∧
    Tendsto (zetaSeq (boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1)
      (boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1) u_p T t₁ 0) atTop atTop := by
  have hv : u_p 0 < u_p t₁ := by linarith
  have h₁ : (1 / 10 : ℝ) + (-1 / 5) < 0 := by norm_num
  have h₂ : (0 : ℝ) < (1 / 10) - (-1 / 5) := by norm_num
  obtain ⟨hsm, huniq, hdiv⟩ := boucWen_sequences_divergent (1 / 10) (1 / 10) (-1 / 5) h₁ h₂
    ht₁ ht₁T hv
  obtain ⟨_, hpos⟩ := boucWen_divergent_example_returnMap_zero ht₁ ht₁T hu0 hu1
  have hpos_div := sequences_divergent_pos
    (continuous_boucWenF₁ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl)
    (continuous_boucWenF₂ (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl)
    (boucWen_linear_isDuhemOneSidedLipschitz (1 / 10) (1 / 10) (-1 / 5))
    continuous_const continuous_const
    (boucWen_isBabuskaDivergent (1 / 10) (1 / 10) (-1 / 5) 1 le_rfl h₁ h₂)
    ht₁ ht₁T hv hpos
  exact ⟨hsm, huniq, hdiv, hpos, hpos_div.1, hpos_div.2⟩

end BoucWenDivergence

end Papers.arxiv_2107_10101
