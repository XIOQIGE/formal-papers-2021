module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Examples
public import Papers.arxiv_2107_10530.FirstOrderSolvability
public import Papers.arxiv_2107_10530.Equivalence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Admissible Speed Interval for Separated Roots (`α = 1/3 < γ = 2/3`)

This module formalizes part 2 (`α = 1/3 < γ = 2/3`) of Example 6.1 (``) from
Section 6 of Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction
equations with sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`),
verified under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Data and repaired/printed fluxes**:
  `ex2ThirdD`, `ex2Thirdg`, `ex2Thirdh0`, `ex2ThirdhPrinted`, `ex2ThirdfPrinted`,
  `ex2Thirdh`, `ex2Thirdf`, `ex2Thirdz`.
* **Source erratum counterexample**:
  `ex2ThirdPrinted_isSignChangingBistableSystem`, `ex2Third_printed_erratum`.
* **Standing assumptions, steepness, symmetries, and first-order reduction**:
  `ex2Third_isSignChangingBistableSystem`, `ex2Third_isIntegrableSteepAtGamma`,
  `ex2Third_q_symm`, `ex2Third_h_symm`, `ex2Third_z_symm`, `ex2Third_isFirstOrderRedSolPrime`.
* **Critical speed collapse and wavefront uniqueness**:
  `ex2Third_thresholds_symm`, `ex2Third_thresholds_eq_zero`,
  `ex2Third_exists_wavefront`, `ex2Third_admissibleSpeedSet_eq_singleton_zero`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 6 (``, L1774–1794, equations `(6.3)`–`(6.4)`):
    `ex2ThirdD`..`ex2Third_admissibleSpeedSet_eq_singleton_zero`.

## Formalization Notes

In `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`), Example `\ref{ex:Jeqzero}` part 2 contains two
verified typos (`ex2Third_printed_erratum`, documented in `README.md#formalization-notes`):
1. On line 1781, `h(φ) = -h(2/3 - φ)` on `(1/3, 2/3]` has the opposite sign from what is required
   for `z` in `(6.4)` to solve `(3.7)` and for `(6.3)` (`c_{1.1}^* = c_{3.1}^* = -c_{3.2}^*`); the
   repaired rule is `h(φ) = +h(2/3 - φ)` on `(1/3, 2/3]`.
2. On line 1792, "unique up to shifts and stretchings at level `1/3`" is a typo for level
   `2/3 = γ` (`g(1/3) < 0` forbids constant traveling-wave plateaus at level `1/3`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Piecewise Diffusivity, Reaction, Convection, and Flux Profile -/

section Definitions

/-- Piecewise `C¹` diffusivity `D` with sign change at `α = 1/3` for the separated-root
single-speed example. -/
def ex2ThirdD (φ : ℝ) : ℝ :=
  if φ ≤ 1 / 3 then (φ - 1 / 3) ^ 4
  else if φ ≤ 2 / 3 then -((φ - 1 / 3) ^ 4)
  else (4 / 27) * (2 / 3 - φ) - 1 / 81

theorem ex2ThirdD_def :
    ex2ThirdD = fun φ ↦
      if φ ≤ 1 / 3 then (φ - 1 / 3) ^ 4
      else if φ ≤ 2 / 3 then -((φ - 1 / 3) ^ 4)
      else (4 / 27) * (2 / 3 - φ) - 1 / 81 := by rfl

@[simp, grind =]
theorem ex2ThirdD_apply (φ : ℝ) :
    ex2ThirdD φ =
      if φ ≤ 1 / 3 then (φ - 1 / 3) ^ 4
      else if φ ≤ 2 / 3 then -((φ - 1 / 3) ^ 4)
      else (4 / 27) * (2 / 3 - φ) - 1 / 81 := by rfl

/-- Bistable reaction `g` with interior zero at `γ = 2/3` and steepness exponent `1 - τ` for the
separated-root single-speed example. -/
def ex2Thirdg (τ φ : ℝ) : ℝ :=
  if φ ≤ 1 / 3 then -(1 - τ / 2) * max φ 0 ^ (1 - τ)
  else if φ ≤ 2 / 3 then -(1 - τ / 2) * (2 / 3 - φ) ^ (1 - τ)
  else (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4 /
    ((4 / 27) * (φ - 2 / 3) + 1 / 81)

theorem ex2Thirdg_def (τ : ℝ) :
    ex2Thirdg τ = fun φ ↦
      if φ ≤ 1 / 3 then -(1 - τ / 2) * max φ 0 ^ (1 - τ)
      else if φ ≤ 2 / 3 then -(1 - τ / 2) * (2 / 3 - φ) ^ (1 - τ)
      else (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4 /
        ((4 / 27) * (φ - 2 / 3) + 1 / 81) := by rfl

@[simp, grind =]
theorem ex2Thirdg_apply (τ φ : ℝ) :
    ex2Thirdg τ φ =
      if φ ≤ 1 / 3 then -(1 - τ / 2) * max φ 0 ^ (1 - τ)
      else if φ ≤ 2 / 3 then -(1 - τ / 2) * (2 / 3 - φ) ^ (1 - τ)
      else (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4 /
        ((4 / 27) * (φ - 2 / 3) + 1 / 81) := by rfl

/-- Base convection derivative piece `h₀(x) = 2 max(x, 0)^(1 - τ/2) (1/3 - x)` on `[0, 1/3]`. -/
def ex2Thirdh0 (τ x : ℝ) : ℝ :=
  2 * max x 0 ^ (1 - τ / 2) * (1 / 3 - x)

theorem ex2Thirdh0_def (τ : ℝ) :
    ex2Thirdh0 τ = fun x ↦ 2 * max x 0 ^ (1 - τ / 2) * (1 / 3 - x) := by rfl

@[simp, grind =]
theorem ex2Thirdh0_apply (τ x : ℝ) :
    ex2Thirdh0 τ x = 2 * max x 0 ^ (1 - τ / 2) * (1 / 3 - x) := by rfl

/-- Literal printed convection derivative using `h(φ) = -h₀(2/3 - φ)` on `(1/3, 2/3]`. -/
def ex2ThirdhPrinted (τ φ : ℝ) : ℝ :=
  if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
  else if φ ≤ 2 / 3 then -ex2Thirdh0 τ (2 / 3 - φ)
  else -ex2Thirdh0 τ (φ - 2 / 3)

theorem ex2ThirdhPrinted_def (τ : ℝ) :
    ex2ThirdhPrinted τ = fun φ ↦
      if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
      else if φ ≤ 2 / 3 then -ex2Thirdh0 τ (2 / 3 - φ)
      else -ex2Thirdh0 τ (φ - 2 / 3) := by rfl

@[simp, grind =]
theorem ex2ThirdhPrinted_apply (τ φ : ℝ) :
    ex2ThirdhPrinted τ φ =
      if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
      else if φ ≤ 2 / 3 then -ex2Thirdh0 τ (2 / 3 - φ)
      else -ex2Thirdh0 τ (φ - 2 / 3) := by rfl

/-- Convection flux primitive `∫₀^φ ex2ThirdhPrinted τ` for the literal printed sign on
`(1/3, 2/3]`. -/
def ex2ThirdfPrinted (τ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, ex2ThirdhPrinted τ s

theorem ex2ThirdfPrinted_def (τ : ℝ) :
    ex2ThirdfPrinted τ = fun φ ↦ ∫ s in (0 : ℝ)..φ, ex2ThirdhPrinted τ s := by rfl

@[simp, grind =]
theorem ex2ThirdfPrinted_apply (τ φ : ℝ) :
    ex2ThirdfPrinted τ φ = ∫ s in (0 : ℝ)..φ, ex2ThirdhPrinted τ s := by rfl

/-- Repaired continuous convection derivative `h` with `h(φ) = +h₀(2/3 - φ)` on `(1/3, 2/3]` and
`h(φ) = -h₀(φ - 2/3)` on `(2/3, 1]`. -/
def ex2Thirdh (τ φ : ℝ) : ℝ :=
  if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
  else if φ ≤ 2 / 3 then ex2Thirdh0 τ (2 / 3 - φ)
  else -ex2Thirdh0 τ (φ - 2 / 3)

theorem ex2Thirdh_def (τ : ℝ) :
    ex2Thirdh τ = fun φ ↦
      if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
      else if φ ≤ 2 / 3 then ex2Thirdh0 τ (2 / 3 - φ)
      else -ex2Thirdh0 τ (φ - 2 / 3) := by rfl

@[simp, grind =]
theorem ex2Thirdh_apply (τ φ : ℝ) :
    ex2Thirdh τ φ =
      if φ ≤ 1 / 3 then ex2Thirdh0 τ φ
      else if φ ≤ 2 / 3 then ex2Thirdh0 τ (2 / 3 - φ)
      else -ex2Thirdh0 τ (φ - 2 / 3) := by rfl

/-- Repaired convection flux `f(φ) = ∫₀^φ ex2Thirdh τ s ds`. -/
def ex2Thirdf (τ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, ex2Thirdh τ s

theorem ex2Thirdf_def (τ : ℝ) :
    ex2Thirdf τ = fun φ ↦ ∫ s in (0 : ℝ)..φ, ex2Thirdh τ s := by rfl

@[simp, grind =]
theorem ex2Thirdf_apply (τ φ : ℝ) :
    ex2Thirdf τ φ = ∫ s in (0 : ℝ)..φ, ex2Thirdh τ s := by rfl

/-- Explicit continuous reduced flux profile `z` vanishing at `0, 1/3, 2/3, 1`. -/
def ex2Thirdz (τ φ : ℝ) : ℝ :=
  if φ ≤ 1 / 3 then -(max φ 0 ^ (1 - τ / 2) * (1 / 3 - φ) ^ 2)
  else if φ ≤ 2 / 3 then (2 / 3 - φ) ^ (1 - τ / 2) * (φ - 1 / 3) ^ 2
  else (φ - 2 / 3) ^ (1 - τ / 2) * (1 - φ) ^ 2

theorem ex2Thirdz_def (τ : ℝ) :
    ex2Thirdz τ = fun φ ↦
      if φ ≤ 1 / 3 then -(max φ 0 ^ (1 - τ / 2) * (1 / 3 - φ) ^ 2)
      else if φ ≤ 2 / 3 then (2 / 3 - φ) ^ (1 - τ / 2) * (φ - 1 / 3) ^ 2
      else (φ - 2 / 3) ^ (1 - τ / 2) * (1 - φ) ^ 2 := by rfl

@[simp, grind =]
theorem ex2Thirdz_apply (τ φ : ℝ) :
    ex2Thirdz τ φ =
      if φ ≤ 1 / 3 then -(max φ 0 ^ (1 - τ / 2) * (1 / 3 - φ) ^ 2)
      else if φ ≤ 2 / 3 then (2 / 3 - φ) ^ (1 - τ / 2) * (φ - 1 / 3) ^ 2
      else (φ - 2 / 3) ^ (1 - τ / 2) * (1 - φ) ^ 2 := by rfl

end Definitions

/-! ### 2. Regularity, Standing Hypotheses, Steepness, and Symmetries -/

section RegularityAndSymmetry

private lemma beta_pos {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : 0 < 1 - τ / 2 := by linarith [hτ.2]

private lemma ex2ThirdD_contDiff : ContDiff ℝ 1 ex2ThirdD := by
  let d12 : ℝ → ℝ := fun φ ↦ if φ ≤ 1 / 3 then (φ - 1 / 3) ^ 4 else -((φ - 1 / 3) ^ 4)
  let d12' : ℝ → ℝ := fun φ ↦
    if φ ≤ 1 / 3 then 4 * (φ - 1 / 3) ^ 3 else -(4 * (φ - 1 / 3) ^ 3)
  have hd12 : ∀ φ, HasDerivAt d12 (d12' φ) φ :=
    hasDerivAt_if_le
      (fun x ↦ (((hasDerivAt_id' x).sub_const (1 / 3 : ℝ)).pow 4).congr_deriv (by ring))
      (fun x ↦ (((hasDerivAt_id' x).sub_const (1 / 3 : ℝ)).pow 4).neg.congr_deriv (by ring))
      (by norm_num) (by norm_num)
  have heq : ex2ThirdD = fun φ ↦
      if φ ≤ 2 / 3 then d12 φ else (4 / 27) * (2 / 3 - φ) - 1 / 81 := by
    ext φ; dsimp only [ex2ThirdD, d12]
    by_cases h1 : φ ≤ 1 / 3
    · simp only [h1, show φ ≤ 2 / 3 by linarith, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  let d' : ℝ → ℝ := fun φ ↦ if φ ≤ 2 / 3 then d12' φ else -(4 / 27)
  have hd : ∀ φ, HasDerivAt ex2ThirdD (d' φ) φ := by
    rw [heq]
    exact hasDerivAt_if_le hd12
      (fun x ↦ (((((hasDerivAt_id' x).const_sub (2 / 3 : ℝ)).const_mul (4 / 27 : ℝ)).sub_const
        (1 / 81 : ℝ))).congr_deriv (by ring))
      (by dsimp [d12]; norm_num) (by dsimp [d12']; norm_num)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun φ ↦ (hd φ).differentiableAt, ?_⟩
  rw [show deriv ex2ThirdD = d' from funext fun φ ↦ (hd φ).deriv]
  have hc12 : Continuous d12' :=
    Continuous.if_le (continuous_const.mul ((continuous_id.sub continuous_const).pow 3))
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).neg)
      continuous_id continuous_const fun x hx ↦ by subst hx; norm_num
  exact Continuous.if_le hc12 continuous_const continuous_id continuous_const
    fun x hx ↦ by subst hx; dsimp [d12']; norm_num

private lemma ex2Thirdg_continuousOn {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (ex2Thirdg τ) (Icc 0 1) := by
  have hp : 0 ≤ 1 - τ := by linarith [hτ.2]
  have hp0 : 1 - τ ≠ 0 := by linarith [hτ.2]
  have hc1 : ContinuousOn (ex2Thirdg τ) (Icc 0 (1 / 3)) := by
    have h1 : Continuous (fun φ : ℝ ↦ -(1 - τ / 2) * max φ 0 ^ (1 - τ)) :=
      continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp)
    exact h1.continuousOn.congr fun φ hφ ↦ by simp only [ex2Thirdg_apply, hφ.2, ↓reduceIte]
  have hc2 : ContinuousOn (ex2Thirdg τ) (Icc (1 / 3) (2 / 3)) := by
    have h2 : Continuous (fun φ : ℝ ↦ -(1 - τ / 2) * (2 / 3 - φ) ^ (1 - τ)) :=
      continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp)
    exact h2.continuousOn.congr fun φ hφ ↦ by
      rcases eq_or_lt_of_le hφ.1 with rfl | hgt
      · norm_num [ex2Thirdg_apply]
      · simp only [ex2Thirdg_apply, not_le.mpr hgt, hφ.2, ↓reduceIte]
  have hc3 : ContinuousOn (ex2Thirdg τ) (Icc (2 / 3) 1) := by
    have hnum : ContinuousOn (fun φ : ℝ ↦
        (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4) (Icc (2 / 3) 1) :=
      ((continuous_const.mul (((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr hp))).mul ((continuous_id.sub continuous_const).pow 4)).continuousOn
    have hden : ContinuousOn (fun φ : ℝ ↦ (4 / 27) * (φ - 2 / 3) + 1 / 81) (Icc (2 / 3) 1) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).add
        continuous_const).continuousOn
    refine (hnum.div hden fun φ hφ ↦ by linarith [hφ.1]).congr fun φ hφ ↦ ?_
    rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2Thirdg_apply, Real.zero_rpow hp0]
    · simp only [ex2Thirdg_apply, not_le.mpr (by linarith : 1 / 3 < φ), not_le.mpr hgt,
        ↓reduceIte, Pi.div_apply]
  exact continuousOn_Icc_three hc1 hc2 hc3

private lemma ex2Thirdh0_continuous {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex2Thirdh0 τ) := by
  rw [ex2Thirdh0_def]
  exact (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (beta_pos hτ).le)).mul (continuous_const.sub continuous_id)

private lemma ex2Thirdh0_zero {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : ex2Thirdh0 τ 0 = 0 := by
  norm_num [ex2Thirdh0_apply, Real.zero_rpow (beta_pos hτ).ne']

private lemma ex2Thirdh0_third (τ : ℝ) : ex2Thirdh0 τ (1 / 3) = 0 := by
  norm_num [ex2Thirdh0_apply]

private lemma ex2Thirdh_continuous {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex2Thirdh τ) := by
  have hc0 := ex2Thirdh0_continuous hτ
  let h12 : ℝ → ℝ := fun φ ↦ if φ ≤ 1 / 3 then ex2Thirdh0 τ φ else ex2Thirdh0 τ (2 / 3 - φ)
  have hc12 : Continuous h12 := Continuous.if_le hc0 (hc0.comp (continuous_const.sub continuous_id))
    continuous_id continuous_const fun x hx ↦ by subst hx; norm_num
  have heq : ex2Thirdh τ = fun φ ↦ if φ ≤ 2 / 3 then h12 φ else -ex2Thirdh0 τ (φ - 2 / 3) := by
    ext φ; dsimp only [ex2Thirdh, h12]
    by_cases h1 : φ ≤ 1 / 3
    · simp only [h1, show φ ≤ 2 / 3 by linarith, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  rw [heq]
  exact Continuous.if_le hc12 ((hc0.comp (continuous_id.sub continuous_const)).neg)
    continuous_id continuous_const fun x hx ↦ by
      subst hx; dsimp only [h12]; norm_num [Real.zero_rpow (beta_pos hτ).ne']

private lemma ex2ThirdhPrinted_continuous {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex2ThirdhPrinted τ) := by
  have hc0 := ex2Thirdh0_continuous hτ
  let h12 : ℝ → ℝ := fun φ ↦ if φ ≤ 1 / 3 then ex2Thirdh0 τ φ else -ex2Thirdh0 τ (2 / 3 - φ)
  have hc12 : Continuous h12 := Continuous.if_le hc0
    ((hc0.comp (continuous_const.sub continuous_id)).neg)
    continuous_id continuous_const fun x hx ↦ by
      subst hx; norm_num [ex2Thirdh0_third]
  have heq : ex2ThirdhPrinted τ = fun φ ↦
      if φ ≤ 2 / 3 then h12 φ else -ex2Thirdh0 τ (φ - 2 / 3) := by
    ext φ; dsimp only [ex2ThirdhPrinted, h12]
    by_cases h1 : φ ≤ 1 / 3
    · simp only [h1, show φ ≤ 2 / 3 by linarith, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  rw [heq]
  exact Continuous.if_le hc12 ((hc0.comp (continuous_id.sub continuous_const)).neg)
    continuous_id continuous_const fun x hx ↦ by
      subst hx; dsimp only [h12]; norm_num [ex2Thirdh0_zero hτ]

private lemma ex2Third_isSignChangingDiffusivity :
    IsSignChangingDiffusivity ex2ThirdD (1 / 3) :=
  isSignChangingDiffusivity_iff.mpr ⟨by norm_num, ex2ThirdD_contDiff.contDiffOn,
    fun ρ hρ ↦ by
      simp only [ex2ThirdD_apply, hρ.2.le, ↓reduceIte]
      rw [show (ρ - 1 / 3) ^ 4 = (1 / 3 - ρ) ^ 4 by ring]
      exact pow_pos (sub_pos.mpr hρ.2) 4,
    fun ρ hρ ↦ by
      simp only [ex2ThirdD_apply, not_le.mpr hρ.1, ↓reduceIte]
      split_ifs with h2
      · exact neg_lt_zero.mpr (pow_pos (sub_pos.mpr hρ.1) 4)
      · linarith⟩

private lemma ex2Third_isBistableReaction {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsBistableReaction (ex2Thirdg τ) (2 / 3) := by
  have hβ : 0 < 1 - τ / 2 := beta_pos hτ
  have hp0 : 1 - τ ≠ 0 := by linarith [hτ.2]
  refine isBistableReaction_iff.mpr ⟨by norm_num, ex2Thirdg_continuousOn hτ,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_,
    by norm_num [ex2Thirdg_apply, Real.zero_rpow hp0],
    by norm_num [ex2Thirdg_apply, Real.zero_rpow hp0],
    by norm_num [ex2Thirdg_apply]⟩
  · by_cases h1 : ρ ≤ 1 / 3
    · simp only [ex2Thirdg_apply, h1, ↓reduceIte, max_eq_left hρ.1.le]
      exact mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hρ.1 _)
    · simp only [ex2Thirdg_apply, h1, ↓reduceIte, hρ.2.le]
      exact mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos (sub_pos.mpr hρ.2) _)
  · simp only [ex2Thirdg_apply, not_le.mpr (by linarith [hρ.1] : 1 / 3 < ρ),
      not_le.mpr hρ.1, ↓reduceIte]
    have hp4 : 0 < (ρ - 1) ^ 4 := by
      rw [show (ρ - 1) ^ 4 = (1 - ρ) ^ 4 by ring]
      exact pow_pos (sub_pos.mpr hρ.2) 4
    exact div_pos (mul_pos (mul_pos hβ (Real.rpow_pos_of_pos (sub_pos.mpr hρ.1) _)) hp4)
      (by linarith [hρ.1])

/-- Standing hypotheses `(f)`, `(D)`, `(g)` hold for the repaired separated-root example with
`α = 1/3 < γ = 2/3` and every `τ ∈ (0, 1)`. -/
theorem ex2Third_isSignChangingBistableSystem {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingBistableSystem (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) :=
  isSignChangingBistableSystem_iff.mpr
    ⟨(isConvectionFlux_of_integral (ex2Thirdh_continuous hτ).continuousOn).1,
      ex2Third_isSignChangingDiffusivity, ex2Third_isBistableReaction hτ⟩

/-- Standing hypotheses `(f)`, `(D)`, `(g)` also hold for the literal printed convection flux
`ex2ThirdfPrinted τ` with `α = 1/3 < γ = 2/3` and every `τ ∈ (0, 1)`. -/
theorem ex2ThirdPrinted_isSignChangingBistableSystem {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingBistableSystem (ex2ThirdfPrinted τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) :=
  isSignChangingBistableSystem_iff.mpr
    ⟨(isConvectionFlux_of_integral (ex2ThirdhPrinted_continuous hτ).continuousOn).1,
      ex2Third_isSignChangingDiffusivity, ex2Third_isBistableReaction hτ⟩

/-- The reaction `ex2Thirdg τ` satisfies the integrable steepness condition at `γ = 2/3` with
exponent `1 - τ ∈ (0, 1)`. -/
theorem ex2Third_isIntegrableSteepAtGamma {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsIntegrableSteepAtGamma (ex2Thirdg τ) (2 / 3) := by
  have hβ : 0 < 1 - τ / 2 := beta_pos hτ
  refine isIntegrableSteepAtGamma_iff.mpr
    ⟨(1 - τ / 2) / 48, by positivity, 1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
      1 / 6, by norm_num, fun φ hφ ↦ ?_⟩
  have hgt13 : ¬ φ ≤ 1 / 3 := by linarith [hφ.1]
  by_cases hle : φ ≤ 2 / 3
  · simp only [ex2Thirdg_apply, hgt13, hle, ↓reduceIte]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
      abs_mul, abs_neg, abs_of_pos hβ,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hle) _)]
    have hnn : 0 ≤ (2 / 3 - φ) ^ (1 - τ) := Real.rpow_nonneg (sub_nonneg.mpr hle) _
    nlinarith
  · have hgt : 2 / 3 < φ := not_le.mp hle
    simp only [ex2Thirdg_apply, hgt13, hle, ↓reduceIte]
    have hpos_pow : 0 < (φ - 2 / 3) ^ (1 - τ) := Real.rpow_pos_of_pos (sub_pos.mpr hgt) _
    have h1φ : 1 / 6 < 1 - φ := by linarith [hφ.2]
    have hp4 : (1 / 1296 : ℝ) ≤ (φ - 1) ^ 4 := by
      have hsq : (1 / 36 : ℝ) ≤ (1 - φ) ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < (4 / 27) * (φ - 2 / 3) + 1 / 81 := by linarith
    have hden_ub : (4 / 27) * (φ - 2 / 3) + 1 / 81 ≤ 1 / 27 := by linarith [hφ.2]
    have hdiv_ge : (1 / 48 : ℝ) ≤ (φ - 1) ^ 4 / ((4 / 27) * (φ - 2 / 3) + 1 / 81) := by
      rw [le_div_iff₀ hden_pos]; linarith
    rw [abs_of_pos (sub_pos.mpr hgt), abs_of_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg hβ.le hpos_pow.le) (by positivity)) hden_pos.le),
      mul_div_assoc]
    calc (1 - τ / 2) / 48 * (φ - 2 / 3) ^ (1 - τ)
        = (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (1 / 48) := by ring
      _ ≤ (1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) *
          ((φ - 1) ^ 4 / ((4 / 27) * (φ - 2 / 3) + 1 / 81)) :=
        mul_le_mul_of_nonneg_left hdiv_ge (mul_nonneg hβ.le hpos_pow.le)

/-- Symmetry identities for `q = D * g`: `q(φ) = -q(2/3 - φ)` on `[1/3, 2/3]` and
`q(φ) = q(φ - 2/3)` on `[2/3, 1]`. -/
theorem ex2Third_q_symm {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (∀ φ ∈ Icc (1 / 3 : ℝ) (2 / 3),
      ex2ThirdD φ * ex2Thirdg τ φ = -(ex2ThirdD (2 / 3 - φ) * ex2Thirdg τ (2 / 3 - φ))) ∧
    (∀ φ ∈ Icc (2 / 3 : ℝ) 1,
      ex2ThirdD φ * ex2Thirdg τ φ = ex2ThirdD (φ - 2 / 3) * ex2Thirdg τ (φ - 2 / 3)) := by
  have hp0 : 1 - τ ≠ 0 := by linarith [hτ.2]
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2ThirdD_apply]
    · have hu_le : 2 / 3 - φ ≤ 1 / 3 := by linarith
      have hu_nn : 0 ≤ 2 / 3 - φ := by linarith [hφ.2]
      simp only [ex2ThirdD_apply, ex2Thirdg_apply, not_le.mpr hgt, hφ.2, hu_le, ↓reduceIte,
        max_eq_left hu_nn]
      rw [show (2 / 3 - φ - 1 / 3) ^ 4 = (φ - 1 / 3) ^ 4 by ring]; ring
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2ThirdD_apply, ex2Thirdg_apply, Real.zero_rpow hp0]
    · have hu_le : φ - 2 / 3 ≤ 1 / 3 := by linarith [hφ.2]
      have hu_nn : 0 ≤ φ - 2 / 3 := by linarith
      have hden : (4 / 27) * (φ - 2 / 3) + 1 / 81 ≠ 0 := by linarith
      simp only [ex2ThirdD_apply, ex2Thirdg_apply, not_le.mpr (by linarith : 1 / 3 < φ),
        not_le.mpr hgt, hu_le, ↓reduceIte, max_eq_left hu_nn]
      rw [show (4 / 27) * (2 / 3 - φ) - 1 / 81 = -((4 / 27) * (φ - 2 / 3) + 1 / 81) by ring,
        show (φ - 2 / 3 - 1 / 3) ^ 4 = (φ - 1) ^ 4 by ring]
      calc -((4 / 27) * (φ - 2 / 3) + 1 / 81) *
            ((1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4 /
              ((4 / 27) * (φ - 2 / 3) + 1 / 81))
          = -(((4 / 27) * (φ - 2 / 3) + 1 / 81) *
              ((1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4 /
                ((4 / 27) * (φ - 2 / 3) + 1 / 81))) := by ring
        _ = -((1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ) * (φ - 1) ^ 4) := by
            rw [mul_div_cancel₀ _ hden]
        _ = (φ - 1) ^ 4 * (-(1 - τ / 2) * (φ - 2 / 3) ^ (1 - τ)) := by ring

/-- Symmetry identities for the repaired convection derivative `ex2Thirdh τ` across `[1/3, 2/3]`
and `[2/3, 1]`. -/
theorem ex2Third_h_symm {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (∀ φ ∈ Icc (1 / 3 : ℝ) (2 / 3), ex2Thirdh τ φ = ex2Thirdh τ (2 / 3 - φ)) ∧
    (∀ φ ∈ Icc (2 / 3 : ℝ) 1, ex2Thirdh τ φ = -ex2Thirdh τ (φ - 2 / 3)) := by
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2Thirdh_apply]
    · simp only [ex2Thirdh_apply, not_le.mpr hgt, hφ.2, show 2 / 3 - φ ≤ 1 / 3 by linarith,
        ↓reduceIte]
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2Thirdh_apply, Real.zero_rpow (beta_pos hτ).ne']
    · simp only [ex2Thirdh_apply, not_le.mpr (by linarith : 1 / 3 < φ), not_le.mpr hgt,
        show φ - 2 / 3 ≤ 1 / 3 by linarith [hφ.2], ↓reduceIte]

/-- Symmetry identities for `ex2Thirdz τ` across `[1/3, 2/3]` and `[2/3, 1]`. -/
theorem ex2Third_z_symm {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (∀ φ ∈ Icc (1 / 3 : ℝ) (2 / 3), ex2Thirdz τ φ = -ex2Thirdz τ (2 / 3 - φ)) ∧
    (∀ φ ∈ Icc (2 / 3 : ℝ) 1, ex2Thirdz τ φ = -ex2Thirdz τ (φ - 2 / 3)) := by
  have hβ0 : 1 - τ / 2 ≠ 0 := (beta_pos hτ).ne'
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2Thirdz_apply]
    · simp only [ex2Thirdz_apply, not_le.mpr hgt, hφ.2, show 2 / 3 - φ ≤ 1 / 3 by linarith,
        ↓reduceIte, max_eq_left (by linarith [hφ.2] : 0 ≤ 2 / 3 - φ), neg_neg]
      ring
  · rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · norm_num [ex2Thirdz_apply, Real.zero_rpow hβ0]
    · simp only [ex2Thirdz_apply, not_le.mpr (by linarith : 1 / 3 < φ), not_le.mpr hgt,
        show φ - 2 / 3 ≤ 1 / 3 by linarith [hφ.2], ↓reduceIte,
        max_eq_left (by linarith : 0 ≤ φ - 2 / 3), neg_neg]
      ring

end RegularityAndSymmetry

/-! ### 3. Reduced ODE Verification, Non-`C¹` Singularities, and Printed-Rule Erratum -/

section ReducedSolutionAndErratum

private lemma ex2Thirdz_continuous {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex2Thirdz τ) := by
  have hβ : 0 ≤ 1 - τ / 2 := (beta_pos hτ).le
  have hβ0 : 1 - τ / 2 ≠ 0 := (beta_pos hτ).ne'
  let z12 : ℝ → ℝ := fun φ ↦
    if φ ≤ 1 / 3 then -(max φ 0 ^ (1 - τ / 2) * (1 / 3 - φ) ^ 2)
    else (2 / 3 - φ) ^ (1 - τ / 2) * (φ - 1 / 3) ^ 2
  have hc12 : Continuous z12 := Continuous.if_le
    (((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hβ).mul
      ((continuous_const.sub continuous_id).pow 2)).neg
    (((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hβ).mul ((continuous_id.sub continuous_const).pow 2))
    continuous_id continuous_const fun x hx ↦ by subst hx; norm_num
  have heq : ex2Thirdz τ = fun φ ↦
      if φ ≤ 2 / 3 then z12 φ else (φ - 2 / 3) ^ (1 - τ / 2) * (1 - φ) ^ 2 := by
    ext φ; dsimp [ex2Thirdz, z12]
    by_cases h1 : φ ≤ 1 / 3
    · simp only [h1, show φ ≤ 2 / 3 by linarith, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  rw [heq]
  exact Continuous.if_le hc12
    (((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hβ).mul
      ((continuous_const.sub continuous_id).pow 2))
    continuous_id continuous_const fun x hx ↦ by
      subst hx; dsimp [z12]; norm_num [Real.zero_rpow hβ0]

private lemma ex2Thirdz_hasDerivAt_left {τ φ : ℝ} (_hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hφ : φ ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt (ex2Thirdz τ)
      (ex2Thirdh τ φ - 0 - ex2ThirdD φ * ex2Thirdg τ φ / ex2Thirdz τ φ) φ := by
  let β := 1 - τ / 2
  have hev : ex2Thirdz τ =ᶠ[𝓝 φ] fun x ↦ -(x ^ β * (1 / 3 - x) ^ 2) :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun x hx ↦ by
      simp only [ex2Thirdz_apply, hx.2.le, ↓reduceIte, max_eq_left hx.1.le, β]
  have hd1 := Real.hasDerivAt_rpow_const (x := φ) (p := β) (Or.inl hφ.1.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 3 - x) ^ 2) (-2 * (1 / 3 - φ)) φ :=
    (((hasDerivAt_id' φ).const_sub (1 / 3 : ℝ)).pow 2).congr_deriv (by ring)
  have h13 : 1 / 3 - φ ≠ 0 := by linarith [hφ.2]
  have hrpow : φ ^ (1 - τ) / φ ^ β = φ ^ (β - 1) := by
    rw [← Real.rpow_sub hφ.1]; congr 1; dsimp [β]; ring
  have hdiv : ex2ThirdD φ * ex2Thirdg τ φ / ex2Thirdz τ φ =
      β * φ ^ (β - 1) * (1 / 3 - φ) ^ 2 := by
    simp only [ex2ThirdD_apply, ex2Thirdg_apply, ex2Thirdz_apply, hφ.2.le, ↓reduceIte,
      max_eq_left hφ.1.le]
    rw [show (φ - 1 / 3) ^ 4 = (1 / 3 - φ) ^ 2 * (1 / 3 - φ) ^ 2 by ring]
    have hp_ne : φ ^ β ≠ 0 := (Real.rpow_pos_of_pos hφ.1 β).ne'
    dsimp [β] at hp_ne hrpow ⊢
    rw [show -(1 - τ / 2) * φ ^ (1 - τ) = -((1 - τ / 2) * φ ^ (1 - τ)) by ring, ← hrpow]
    field_simp [hp_ne, h13]
  refine (((hd1.mul hd2).neg).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sub_zero, hdiv]
  simp only [ex2Thirdh_apply, hφ.2.le, ↓reduceIte, ex2Thirdh0_apply, max_eq_left hφ.1.le, β]
  ring

private lemma ex2Thirdz_hasDerivAt_mid {τ φ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hφ : φ ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    HasDerivAt (ex2Thirdz τ)
      (ex2Thirdh τ φ - 0 - ex2ThirdD φ * ex2Thirdg τ φ / ex2Thirdz τ φ) φ := by
  have hu : 2 / 3 - φ ∈ Ioo (0 : ℝ) (1 / 3) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hev : ex2Thirdz τ =ᶠ[𝓝 φ] fun x ↦ -ex2Thirdz τ (2 / 3 - x) :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun x hx ↦
      (ex2Third_z_symm hτ).1 x (Ioo_subset_Icc_self hx)
  have hd := (((ex2Thirdz_hasDerivAt_left hτ hu).comp φ
    ((hasDerivAt_id' φ).const_sub (2 / 3 : ℝ))).neg).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hq := (ex2Third_q_symm hτ).1 φ (Ioo_subset_Icc_self hφ)
  have hh := (ex2Third_h_symm hτ).1 φ (Ioo_subset_Icc_self hφ)
  have hz := (ex2Third_z_symm hτ).1 φ (Ioo_subset_Icc_self hφ)
  rw [hh, hq, hz]; ring

private lemma ex2Thirdz_hasDerivAt_right {τ φ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hφ : φ ∈ Ioo (2 / 3 : ℝ) 1) :
    HasDerivAt (ex2Thirdz τ)
      (ex2Thirdh τ φ - 0 - ex2ThirdD φ * ex2Thirdg τ φ / ex2Thirdz τ φ) φ := by
  have hu : φ - 2 / 3 ∈ Ioo (0 : ℝ) (1 / 3) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hev : ex2Thirdz τ =ᶠ[𝓝 φ] fun x ↦ -ex2Thirdz τ (x - 2 / 3) :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun x hx ↦
      (ex2Third_z_symm hτ).2 x (Ioo_subset_Icc_self hx)
  have hd := (((ex2Thirdz_hasDerivAt_left hτ hu).comp φ
    ((hasDerivAt_id' φ).sub_const (2 / 3 : ℝ))).neg).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hq := (ex2Third_q_symm hτ).2 φ (Ioo_subset_Icc_self hφ)
  have hh := (ex2Third_h_symm hτ).2 φ (Ioo_subset_Icc_self hφ)
  have hz := (ex2Third_z_symm hτ).2 φ (Ioo_subset_Icc_self hφ)
  rw [hh, hq, hz]; ring

private lemma ex2Thirdz_not_differentiableAt_two_thirds {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (ex2Thirdz τ) (2 / 3) := by
  let β := 1 - τ / 2
  have hβ0 : β ≠ 0 := (beta_pos hτ).ne'
  have hz0 : ex2Thirdz τ (2 / 3) = 0 := by norm_num [ex2Thirdz_apply, Real.zero_rpow hβ0, β]
  have hsl : Tendsto (slope (ex2Thirdz τ) (2 / 3)) (𝓝[>] (2 / 3)) atTop := by
    have hev : ∀ᶠ x in 𝓝[>] (2 / 3 : ℝ),
        (1 / 16 : ℝ) * (x - 2 / 3) ^ (β - 1) ≤ slope (ex2Thirdz τ) (2 / 3) x := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 / 3 : ℝ) < 3 / 4)] with x hx
      have hpos : 0 < x - 2 / 3 := sub_pos.mpr hx.1
      rw [slope_def_field, hz0, sub_zero]
      simp only [ex2Thirdz_apply, not_le.mpr (by linarith [hx.1] : 1 / 3 < x),
        not_le.mpr hx.1, ↓reduceIte]
      change (1 / 16 : ℝ) * (x - 2 / 3) ^ (β - 1) ≤ (x - 2 / 3) ^ β * (1 - x) ^ 2 / (x - 2 / 3)
      have hrp : (x - 2 / 3) ^ β / (x - 2 / 3) = (x - 2 / 3) ^ (β - 1) := by
        rw [Real.rpow_sub hpos β 1, Real.rpow_one]
      rw [mul_div_right_comm, hrp]
      have hsq : (1 / 16 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith [hx.2]
      exact (mul_comm (1 / 16 : ℝ) _).trans_le
        (mul_le_mul_of_nonneg_left hsq (Real.rpow_pos_of_pos hpos _).le)
    have htop : Tendsto (fun x : ℝ ↦ (1 / 16 : ℝ) * (x - 2 / 3) ^ (β - 1))
        (𝓝[>] (2 / 3)) atTop := by
      have hc_tend : Tendsto (fun x : ℝ ↦ x - 2 / 3) (𝓝 (2 / 3)) (𝓝 (2 / 3 - 2 / 3)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at hc_tend
      have hsub : Tendsto (fun x : ℝ ↦ x - 2 / 3) (𝓝[>] (2 / 3)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hc_tend.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun x hx ↦ sub_pos.mpr hx⟩
      exact Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_neg_nhdsGT_zero (by dsimp [β]; linarith [hτ.1] : β - 1 < 0)).comp hsub)
    exact tendsto_atTop_mono' _ hev htop
  intro hdiff
  have hfin : Tendsto (slope (ex2Thirdz τ) (2 / 3)) (𝓝[>] (2 / 3))
      (𝓝 (deriv (ex2Thirdz τ) (2 / 3))) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
  have : (𝓝[>] (2 / 3 : ℝ)).NeBot := nhdsGT_neBot _
  exact not_tendsto_nhds_of_tendsto_atTop hsl _ hfin

private lemma ex2Thirdz_not_differentiableWithinAt_zero {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ (ex2Thirdz τ) (Ici 0) 0 := by
  let β := 1 - τ / 2
  have hβ0 : β ≠ 0 := (beta_pos hτ).ne'
  have hz0 : ex2Thirdz τ 0 = 0 := by norm_num [ex2Thirdz_apply, Real.zero_rpow hβ0, β]
  have hsl : Tendsto (slope (ex2Thirdz τ) 0) (𝓝[>] 0) atBot := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        slope (ex2Thirdz τ) 0 x ≤ -((1 / 36 : ℝ) * x ^ (β - 1)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)] with x hx
      rw [slope_def_field, hz0, sub_zero, sub_zero]
      simp only [ex2Thirdz_apply, show x ≤ 1 / 3 by linarith [hx.2], ↓reduceIte,
        max_eq_left hx.1.le]
      change -(x ^ β * (1 / 3 - x) ^ 2) / x ≤ -((1 / 36 : ℝ) * x ^ (β - 1))
      have hrp : x ^ β / x = x ^ (β - 1) := by rw [Real.rpow_sub hx.1 β 1, Real.rpow_one]
      rw [neg_div, mul_div_right_comm, hrp]
      have hsq : (1 / 36 : ℝ) ≤ (1 / 3 - x) ^ 2 := by nlinarith [hx.2]
      have hp : 0 ≤ x ^ (β - 1) := (Real.rpow_pos_of_pos hx.1 _).le
      nlinarith
    have hbot : Tendsto (fun x : ℝ ↦ -((1 / 36 : ℝ) * x ^ (β - 1))) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp <| Tendsto.const_mul_atTop (by norm_num)
        (tendsto_rpow_neg_nhdsGT_zero (by dsimp [β]; linarith [hτ.1] : β - 1 < 0))
    exact tendsto_atBot_mono' _ hev hbot
  intro hdiff
  have hfin : Tendsto (slope (ex2Thirdz τ) 0) (𝓝[>] 0)
      (𝓝 (derivWithin (ex2Thirdz τ) (Ici 0) 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt).mono_left
      (nhdsWithin_mono _ fun _ (hx : 0 < _) ↦ ⟨hx.le, hx.ne'⟩)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot _
  exact not_tendsto_nhds_of_tendsto_atBot hsl _ hfin

/-- The repaired reduced profile `ex2Thirdz τ` solves `(3.7)` at speed `c = 0` with
`z(2/3) = 0`, while failing differentiability at `2/3` and from the right at `0`. -/
theorem ex2Third_isFirstOrderRedSolPrime {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsFirstOrderRedSolPrime (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) 0
        (ex2Thirdz τ) ∧
      ex2Thirdz τ (2 / 3) = 0 ∧
      ¬ DifferentiableAt ℝ (ex2Thirdz τ) (2 / 3) ∧
      ¬ DifferentiableWithinAt ℝ (ex2Thirdz τ) (Ici 0) 0 := by
  have hβ0 : 1 - τ / 2 ≠ 0 := (beta_pos hτ).ne'
  have hdw := (isConvectionFlux_of_integral (ex2Thirdh_continuous hτ).continuousOn).2
  have hz_sol : IsFirstOrderRedSolPrime (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ)
      (1 / 3) (2 / 3) 0 (ex2Thirdz τ) := by
    refine isFirstOrderRedSolPrime_iff.mpr ⟨(ex2Thirdz_continuous hτ).continuousOn,
      fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
      by norm_num [ex2Thirdz_apply, Real.zero_rpow hβ0],
      by norm_num [ex2Thirdz_apply],
      by norm_num [ex2Thirdz_apply],
      fun φ ⟨hφ, hne⟩ ↦ ?_⟩
    · simp only [ex2Thirdz_apply, hφ.2.le, ↓reduceIte, max_eq_left hφ.1.le]
      exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos hφ.1 _)
        (pow_pos (sub_pos.mpr hφ.2) 2))
    · rcases hφ with hφ | hφ
      · simp only [ex2Thirdz_apply, not_le.mpr hφ.1, hφ.2.le, ↓reduceIte]
        exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _)
          (pow_pos (sub_pos.mpr hφ.1) 2)
      · simp only [ex2Thirdz_apply, not_le.mpr (by linarith [hφ.1] : 1 / 3 < φ),
          not_le.mpr hφ.1, ↓reduceIte]
        exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hφ.1) _)
          (pow_pos (sub_pos.mpr hφ.2) 2)
    · rw [ex2Thirdf_def, hdw φ (Ioo_subset_Icc_self hφ)]
      have hne1 : φ ≠ 1 / 3 := fun h ↦ hne (Or.inl h)
      have hne2 : φ ≠ 2 / 3 := fun h ↦ hne (Or.inr h)
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact ex2Thirdz_hasDerivAt_left hτ ⟨hφ.1, hlt1⟩
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact ex2Thirdz_hasDerivAt_mid hτ ⟨hgt1, hlt2⟩
        · exact ex2Thirdz_hasDerivAt_right hτ ⟨hgt2, hφ.2⟩
  exact ⟨hz_sol, by norm_num [ex2Thirdz_apply, Real.zero_rpow hβ0],
    ex2Thirdz_not_differentiableAt_two_thirds hτ,
    ex2Thirdz_not_differentiableWithinAt_zero hτ⟩

/-- **Verified source erratum counterexample**:
1. With the literal printed sign `h(φ) = -h(2/3 - φ)` on `(1/3, 2/3]`, `ex2Thirdz τ` fails the
   ODE derivative identity at `φ = 1/2 ∈ (1/3, 2/3)` and is not a solution of `(3.7)` for
   `ex2ThirdfPrinted τ` at `c = 0`.
2. Because `ex2Thirdg τ (1/3) < 0`, the constant `1/3` fails `IsTravelingWave` on every nonempty
   open set `J`, refuting constant plateau stretchings at level `1/3`. -/
theorem ex2Third_printed_erratum {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ¬ HasDerivAt (ex2Thirdz τ)
        (ex2ThirdhPrinted τ (1 / 2) - 0 -
          ex2ThirdD (1 / 2) * ex2Thirdg τ (1 / 2) / ex2Thirdz τ (1 / 2)) (1 / 2) ∧
      ¬ IsFirstOrderRedSolPrime (ex2ThirdfPrinted τ) ex2ThirdD (ex2Thirdg τ)
        (1 / 3) (2 / 3) 0 (ex2Thirdz τ) ∧
      ∀ (f : ℝ → ℝ) (J : Set ℝ) (c : ℝ), IsOpen J → J.Nonempty →
        ¬ IsTravelingWave f ex2ThirdD (ex2Thirdg τ) J c (fun _ ↦ 1 / 3) := by
  have hd_true := ex2Thirdz_hasDerivAt_mid hτ (φ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hh_ne : ex2ThirdhPrinted τ (1 / 2) ≠ ex2Thirdh τ (1 / 2) := by
    simp only [ex2ThirdhPrinted_apply, ex2Thirdh_apply,
      show ¬ (1 / 2 : ℝ) ≤ 1 / 3 by norm_num, show (1 / 2 : ℝ) ≤ 2 / 3 by norm_num,
      ↓reduceIte, show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num, ex2Thirdh0_apply,
      show max (1 / 6 : ℝ) 0 = 1 / 6 by norm_num]
    have hp : 0 < (1 / 6 : ℝ) ^ (1 - τ / 2) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hnot_deriv : ¬ HasDerivAt (ex2Thirdz τ)
      (ex2ThirdhPrinted τ (1 / 2) - 0 -
        ex2ThirdD (1 / 2) * ex2Thirdg τ (1 / 2) / ex2Thirdz τ (1 / 2)) (1 / 2) := fun hd_false ↦ by
    have heq := hd_false.unique hd_true
    exact hh_ne (by linarith)
  have hnot_sol : ¬ IsFirstOrderRedSolPrime (ex2ThirdfPrinted τ) ex2ThirdD (ex2Thirdg τ)
      (1 / 3) (2 / 3) 0 (ex2Thirdz τ) := fun hsol ↦ by
    have hdw := (isConvectionFlux_of_integral (ex2ThirdhPrinted_continuous hτ).continuousOn).2
    have hd := (isFirstOrderRedSolPrime_iff.mp hsol).2.2.2.2.2.2 (1 / 2)
      ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    rw [ex2ThirdfPrinted_def, hdw (1 / 2) ⟨by norm_num, by norm_num⟩] at hd
    exact hnot_deriv hd
  refine ⟨hnot_deriv, hnot_sol, fun f J c hJ ⟨x₀, hx₀⟩ htw ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hJ x₀ hx₀
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let B : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hsupp : tsupport B ⊆ J := by
    rw [B.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
  have hweak := htw.weak_eq (B.contDiff (n := ⊤)) B.hasCompactSupport hsupp
  have hd_cs : HasCompactSupport (deriv B) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ B.rOut) fun _ hx ↦
      B.tsupport_eq ▸ tsupport_deriv_subset (subset_tsupport (deriv B) hx)
  have hB_zero : ∀ x, x ∉ Ioo (x₀ - δ) (x₀ + δ) → B x = 0 ∧ deriv B x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport B := fun hm ↦ hx <| by
      rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hm
      have hr_eq : B.rOut = δ / 2 := rfl
      exact ⟨by linarith [hm.1, hr_eq], by linarith [hm.2, hr_eq]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_deriv_subset hm)⟩
  have hderiv_int : ∫ ξ, deriv B ξ = 0 := by
    rw [show ∫ ξ, deriv B ξ = ∫ ξ in (x₀ - δ)..(x₀ + δ), deriv B ξ by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        exact fun x hx ↦ (hB_zero x fun hm ↦ hx (mem_Ioc.mpr ⟨hm.1, hm.2.le⟩)).2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((B.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt)
        (((B.contDiff (n := ⊤)).continuous_deriv (by simp)).intervalIntegrable _ _),
      (hB_zero (x₀ + δ) fun h ↦ h.2.ne rfl).1,
      (hB_zero (x₀ - δ) fun h ↦ h.1.ne rfl).1, sub_self]
  simp only [deriv_const, mul_zero, zero_sub] at hweak
  have hint1 : Integrable (fun ξ ↦ (-f (1 / 3) + c * (1 / 3)) * deriv B ξ) volume :=
    (((B.contDiff (n := ⊤)).continuous_deriv (by simp)).integrable_of_hasCompactSupport
      hd_cs).const_mul _
  rw [integral_sub hint1 ((B.integrable (μ := volume)).const_mul _),
    integral_const_mul, integral_const_mul, hderiv_int, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero] at hweak
  have hg_neg : ex2Thirdg τ (1 / 3) < 0 :=
    (ex2Third_isBistableReaction hτ).neg_left ⟨by norm_num, by norm_num⟩
  exact hg_neg.ne (hweak.resolve_right B.integral_pos.ne')

end ReducedSolutionAndErratum

/-! ### 4. Critical Speed Threshold Collapse and Wavefront Uniqueness -/

section ThresholdsAndWavefront

/-- Symmetry relations `c_{1.1}^* = c_{3.1}^* = -c_{3.2}^*` for the repaired separated-root
example. -/
theorem ex2Third_thresholds_symm {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    critSpeedC11 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) =
        critSpeedC31 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) ∧
      critSpeedC31 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) =
        -critSpeedC32 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) := by
  have hs := ex2Third_isSignChangingBistableSystem hτ
  have hh : ContinuousOn (ex2Thirdh τ) (Icc 0 1) := (ex2Thirdh_continuous hτ).continuousOn
  have hdw := (isConvectionFlux_of_integral hh).2
  let q : ℝ → ℝ := fun φ ↦ ex2ThirdD φ * ex2Thirdg τ φ
  have hq : ContinuousOn q (Icc 0 1) := continuousOn_mul_Dg hs
  have hmax : max (reflPt (1 / 3 : ℝ)) (reflPt (2 / 3 : ℝ)) = 2 / 3 := by
    rw [max_reflPt_of_le (by norm_num)]; norm_num
  have hmin : min (reflPt (1 / 3 : ℝ)) (reflPt (2 / 3 : ℝ)) = 1 / 3 := by
    rw [min_reflPt_of_le (by norm_num)]; norm_num
  obtain ⟨_, hh11_dw, hq11, hq11p⟩ := leftBranchData hs (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hh11_dw hq11 hq11p
  obtain ⟨_, hh32_dw, hq32, hq32p⟩ := rightGammaData hs (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hh32_dw hq32 hq32p
  have hsub_mid : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hh31_dw : ContinuousOn (-derivWithin (ex2Thirdf τ) (Icc 0 1)) (Icc (1 / 3) (2 / 3)) :=
    (hs.convection.continuousOn_derivWithin.mono hsub_mid).neg
  have hq31 : ContinuousOn q (Icc (1 / 3) (2 / 3)) := hq.mono hsub_mid
  have hq31p : ∀ φ ∈ Ioo (1 / 3 : ℝ) (2 / 3), 0 < q φ := Dg_pos_mid_lt hs
  have h11_eq_31 :
      ODE.shootingThreshold (negReflFun q) (negReflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)))
          (2 / 3) 1 =
        ODE.shootingThreshold q (-derivWithin (ex2Thirdf τ) (Icc 0 1)) (1 / 3) (2 / 3) := by
    have hsh := shootingThreshold_eq_of_shift (d := 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3)
      (by convert hh11_dw using 2 <;> norm_num) hh31_dw
      (by convert hq11 using 2 <;> norm_num) hq31
      (fun ψ hψ ↦ hq11p ψ ⟨by linarith [hψ.1], by linarith [hψ.2]⟩) hq31p
      (fun φ hφ ↦ by
        change negReflFun q (φ + 1 / 3) = q φ
        rw [negReflFun_apply, show 1 - (φ + 1 / 3) = 2 / 3 - φ by ring]
        dsimp [q]
        linarith [(ex2Third_q_symm hτ).1 φ (Ioo_subset_Icc_self hφ)])
      (fun φ hφ ↦ by
        change negReflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)) (φ + 1 / 3) =
          -derivWithin (ex2Thirdf τ) (Icc 0 1) φ
        rw [negReflFun_apply, show 1 - (φ + 1 / 3) = 2 / 3 - φ by ring, ex2Thirdf_def,
          hdw (2 / 3 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩,
          hdw φ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
          (ex2Third_h_symm hτ).1 φ (Ioo_subset_Icc_self hφ)])
    rwa [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num] at hsh
  have h11_eq_32 :
      ODE.shootingThreshold (negReflFun q) (negReflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)))
          (2 / 3) 1 =
        ODE.shootingThreshold (negReflFun q) (reflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)))
          0 (1 / 3) := by
    have hsh := shootingThreshold_eq_of_shift (d := 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      (by convert hh11_dw using 2 <;> norm_num) hh32_dw
      (by convert hq11 using 2 <;> norm_num) hq32
      (fun ψ hψ ↦ hq11p ψ ⟨by linarith [hψ.1], by linarith [hψ.2]⟩) hq32p
      (fun ψ hψ ↦ by
        change negReflFun q (ψ + 2 / 3) = negReflFun q ψ
        rw [negReflFun_apply, negReflFun_apply, show 1 - (ψ + 2 / 3) = 1 / 3 - ψ by ring]
        dsimp [q]
        have hq2 := (ex2Third_q_symm hτ).2 (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
        rw [show 1 - ψ - 2 / 3 = 1 / 3 - ψ by ring] at hq2
        linarith)
      (fun ψ hψ ↦ by
        change negReflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)) (ψ + 2 / 3) =
          reflFun (derivWithin (ex2Thirdf τ) (Icc 0 1)) ψ
        rw [negReflFun_apply, reflFun_apply, show 1 - (ψ + 2 / 3) = 1 / 3 - ψ by ring,
          ex2Thirdf_def, hdw (1 / 3 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩,
          hdw (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩]
        have hh2 := (ex2Third_h_symm hτ).2 (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
        rw [show 1 - ψ - 2 / 3 = 1 / 3 - ψ by ring] at hh2
        linarith)
    rwa [show (0 : ℝ) + 2 / 3 = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num] at hsh
  rw [critSpeedC11_apply, critSpeedC31_apply, critSpeedC32_apply, hmax, hmin]
  exact ⟨congrArg Neg.neg h11_eq_31, congrArg Neg.neg (h11_eq_31.symm.trans h11_eq_32)⟩

/-- All three critical speed thresholds collapse to `0`:
`c_{1.1}^* = c_{3.1}^* = c_{3.2}^* = 0`. -/
theorem ex2Third_thresholds_eq_zero {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    critSpeedC11 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) = 0 ∧
      critSpeedC31 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) = 0 ∧
      critSpeedC32 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) = 0 := by
  have hs := ex2Third_isSignChangingBistableSystem hτ
  obtain ⟨hz, _, _, _⟩ := ex2Third_isFirstOrderRedSolPrime hτ
  obtain ⟨hsym1, hsym2⟩ := ex2Third_thresholds_symm hτ
  obtain ⟨hc32_le, _⟩ := ((rem_problem0prime hs (by norm_num)).1 0).mp ⟨ex2Thirdz τ, hz⟩
  obtain ⟨h1γ, hhR, hqR, hqRp⟩ := rightGammaData hs (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
  have hdw := (isConvectionFlux_of_integral (ex2Thirdh_continuous hτ).continuousOn).2
  have hh1 : derivWithin (ex2Thirdf τ) (Icc 0 1) 1 = 0 := by
    rw [ex2Thirdf_def, hdw 1 ⟨by norm_num, le_rfl⟩]; norm_num [ex2Thirdh_apply]
  have h0_le_c32 : (0 : EReal) ≤
      critSpeedC32 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) := by
    rw [critSpeedC32_apply, min_reflPt_of_le (by norm_num)]
    have hge := ODE.coe_apply_left_le_shootingThreshold h1γ hhR hqR hqRp
    rwa [reflFun_apply, sub_zero, hh1, EReal.coe_zero] at hge
  have hc32_zero : critSpeedC32 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) = 0 :=
    le_antisymm hc32_le h0_le_c32
  have hc31_zero : critSpeedC31 (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) = 0 := by
    rw [hsym2, hc32_zero, neg_zero]
  exact ⟨hsym1.trans hc31_zero, hc31_zero, hc32_zero⟩

private lemma ex2Thirdz_unique_of_zero_gamma {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {z : ℝ → ℝ}
    (hz : IsFirstOrderRedSolPrime (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) (1 / 3) (2 / 3) 0 z)
    (hzγ : z (2 / 3) = 0) :
    EqOn z (ex2Thirdz τ) (Icc 0 1) := by
  have hs := ex2Third_isSignChangingBistableSystem hτ
  obtain ⟨hz₀, hz₀γ, _, _⟩ := ex2Third_isFirstOrderRedSolPrime hτ
  obtain ⟨hz_c, hz_neg, hz_pos, hz0, hzα, hz1, hz_ode⟩ := isFirstOrderRedSolPrime_iff.mp hz
  obtain ⟨hz₀_c, hz₀_neg, hz₀_pos, hz₀0, hz₀α, hz₀1, hz₀_ode⟩ :=
    isFirstOrderRedSolPrime_iff.mp hz₀
  have heqL : EqOn z (ex2Thirdz τ) (Icc 0 (1 / 3)) :=
    leftBranch_eqOn_of_le hs (by norm_num)
      ⟨hz_c.mono (Icc_subset_Icc_right (by norm_num)), hz_neg, hz0, hzα,
        fun φ hφ ↦ hz_ode φ ⟨⟨hφ.1, by linarith [hφ.2]⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.2]⟩⟩
      ⟨hz₀_c.mono (Icc_subset_Icc_right (by norm_num)), hz₀_neg, hz₀0, hz₀α,
        fun φ hφ ↦ hz₀_ode φ ⟨⟨hφ.1, by linarith [hφ.2]⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.2]⟩⟩
  have heqM : EqOn z (ex2Thirdz τ) (Icc (1 / 3) (2 / 3)) := by
    have hw := (neg_negSol_iff (by norm_num : (1 / 3 : ℝ) < 2 / 3)).mpr
      ⟨hz_c.mono (Icc_subset_Icc (by norm_num) (by norm_num)),
        fun φ hφ ↦ hz_pos φ (Or.inl hφ),
        fun φ hφ ↦ hz_ode φ ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.1, hφ.2]⟩⟩
    have hw₀ := (neg_negSol_iff (by norm_num : (1 / 3 : ℝ) < 2 / 3)).mpr
      ⟨hz₀_c.mono (Icc_subset_Icc (by norm_num) (by norm_num)),
        fun φ hφ ↦ hz₀_pos φ (Or.inl hφ),
        fun φ hφ ↦ hz₀_ode φ ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.1, hφ.2]⟩⟩
    have hneg_eq := ODE.eqOn_Icc_of_right_zero hw hw₀
      (fun φ hφ ↦ (Dg_pos_mid_lt hs φ hφ).le) (by rw [hzγ, neg_zero]) (by rw [hz₀γ, neg_zero])
    intro φ hφ; have hpt := hneg_eq hφ; dsimp at hpt; linarith
  have heqR : EqOn z (ex2Thirdz τ) (Icc (2 / 3) 1) := by
    obtain ⟨_, _, _, hqRp⟩ := rightGammaData hs (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hqRp
    have hw := (negReflFun_negSol_iff (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1)).mpr
      ⟨hz_c.mono (Icc_subset_Icc_left (by norm_num)),
        fun φ hφ ↦ hz_pos φ (Or.inr hφ),
        fun φ hφ ↦ hz_ode φ ⟨⟨by linarith [hφ.1], hφ.2⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.1]⟩⟩
    have hw₀ := (negReflFun_negSol_iff (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1)).mpr
      ⟨hz₀_c.mono (Icc_subset_Icc_left (by norm_num)),
        fun φ hφ ↦ hz₀_pos φ (Or.inr hφ),
        fun φ hφ ↦ hz₀_ode φ ⟨⟨by linarith [hφ.1], hφ.2⟩,
          fun h ↦ by rcases h with rfl | rfl <;> linarith [hφ.1]⟩⟩
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hw hw₀
    have hneg_eq := ODE.eqOn_Icc_of_right_zero hw hw₀
      (fun ψ hψ ↦ (hqRp ψ hψ).le)
      (by rw [negReflFun_apply, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hzγ, neg_zero])
      (by rw [negReflFun_apply, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hz₀γ, neg_zero])
    intro φ hφ
    have hpt := hneg_eq (x := 1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    simp only [negReflFun_apply, sub_sub_cancel] at hpt; linarith
  intro φ hφ
  by_cases h1 : φ ≤ 1 / 3
  · exact heqL ⟨hφ.1, h1⟩
  · by_cases h2 : φ ≤ 2 / 3
    · exact heqM ⟨(not_le.mp h1).le, h2⟩
    · exact heqR ⟨(not_le.mp h2).le, hφ.2⟩

/-- Existence of a zero-slope-at-`2/3` wavefront `φ₀` at speed `c = 0`, unique up to spatial
shifts and plateau stretchings at level `2/3 = γ`. -/
theorem ex2Third_exists_wavefront {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ φ₀ : ℝ → ℝ,
      IsWavefront (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) 0 φ₀ ∧
      IsZeroSlopeAtGamma (2 / 3) φ₀ ∧
      (∃ ξ_γ : ℝ, φ₀ ξ_γ = 2 / 3) ∧
      ∀ φ : ℝ → ℝ,
        IsWavefront (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) 0 φ →
        IsZeroSlopeAtGamma (2 / 3) φ →
        IsUniqueUpToShiftAndStretch (2 / 3) φ₀ φ := by
  have hs := ex2Third_isSignChangingBistableSystem hτ
  have hsteep := ex2Third_isIntegrableSteepAtGamma hτ
  obtain ⟨hz₀, hz₀γ, _, _⟩ := ex2Third_isFirstOrderRedSolPrime hτ
  obtain ⟨φ₀, hwf₀, hflux₀, hξγ, hd₀⟩ :=
    wavefront_of_firstOrderRedSolPrime_zero hs (by norm_num) hsteep hz₀ hz₀γ
  have hzero₀ : IsZeroSlopeAtGamma (2 / 3) φ₀ :=
    isZeroSlopeAtGamma_iff.mpr fun ξ hξ ↦ (hd₀ ξ hξ).deriv
  refine ⟨φ₀, hwf₀, hzero₀, hξγ, fun φ hwf hzero ↦ ?_⟩
  obtain ⟨z, hz, hflux, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs (by norm_num) hwf
  have hzγ : z (2 / 3) = 0 :=
    (isZeroSlopeAtGamma_iff_redSol_apply_gamma_eq_zero hs (by norm_num) hwf hflux).mp hzero
  have heq := ex2Thirdz_unique_of_zero_gamma hτ hz hzγ
  exact isUniqueUpToShiftAndStretch_of_firstOrderRedSolPrime_zero hs (by norm_num) hz₀ hz₀γ
    hwf₀ hwf hflux₀ fun ξ hD ↦ (heq (hwf.range_subset_Icc ξ)).symm.trans (hflux ξ hD)

/-- The set of admissible wavefront speeds for the repaired separated-root example (`α = 1/3 <
γ = 2/3`) degenerates to the singleton `{0}`. -/
theorem ex2Third_admissibleSpeedSet_eq_singleton_zero {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    admissibleSpeedSet (ex2Thirdf τ) ex2ThirdD (ex2Thirdg τ) = {0} := by
  ext c; rw [mem_admissibleSpeedSet, mem_singleton_iff]; constructor
  · rintro ⟨φ, hwf⟩
    have hs := ex2Third_isSignChangingBistableSystem hτ
    obtain ⟨hc32, hc11, _, _⟩ := nec_bounds hs (by norm_num) hwf
    obtain ⟨h11_0, _, h32_0⟩ := ex2Third_thresholds_eq_zero hτ
    rw [h32_0] at hc32; rw [h11_0] at hc11
    norm_cast at hc32 hc11; linarith
  · rintro rfl
    obtain ⟨φ₀, hwf₀, _⟩ := ex2Third_exists_wavefront hτ
    exact ⟨φ₀, hwf₀⟩

end ThresholdsAndWavefront

end Papers.arxiv_2107_10530

end
