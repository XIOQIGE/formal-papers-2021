module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.WaveDomain

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Constant Stretched Motions

The explicit two-parameter family of piecewise-constant stretched shock solutions parameterized by
`(σ₀, σ₁) ∈ (0, ∞) × (1, ∞)` on `[0, T(ζ))`, verification of its initial data, shock-front
speed and Rankine–Hugoniot tension identities, maximal existence up to `T(ζ)`, and uniqueness
among classical shock solutions with `χ_s(s, t) = ζ t + τ` on the extensible region `ℰ_σ`,
`σ(0) = σ₀`, and `σ'(0) = σ₁`.

## Main declarations

- `Papers.arxiv_2102_07600.piecewiseConstσ`,
  `Papers.arxiv_2102_07600.piecewiseConstChi`,
  `Papers.arxiv_2102_07600.piecewiseConstN`,
  `Papers.arxiv_2102_07600.piecewiseConstChi0`,
  `Papers.arxiv_2102_07600.piecewiseConstChi1`,
  `Papers.arxiv_2102_07600.piecewiseConstN0`: explicit two-parameter family and initial data
  traces.
- `Papers.arxiv_2102_07600.piecewiseConstσ_hasDerivAt`,
  `Papers.arxiv_2102_07600.piecewiseConstσ_deriv_eq`,
  `Papers.arxiv_2102_07600.piecewiseConstChi_partialS`,
  `Papers.arxiv_2102_07600.piecewiseConstChi_partialT`,
  `Papers.arxiv_2102_07600.piecewiseConstN_inext_eq`: derivative and state-variable formulas on
  the extensible and inextensible regions.
- `Papers.arxiv_2102_07600.piecewiseConst_isShockFrontInitialData`,
  `Papers.arxiv_2102_07600.piecewiseConst_isShockSolutionOn`,
  `Papers.arxiv_2102_07600.piecewiseConst_isShockSolutionOnIco`,
  `Papers.arxiv_2102_07600.piecewiseConst_isMaximalShockSolution`: verification that the
  explicit family is a maximal classical shock solution on `[0, T(ζ))`.
- `Papers.arxiv_2102_07600.piecewiseConst_unique`,
  `Papers.arxiv_2102_07600.piecewiseConst_unique_ico`,
  `Papers.arxiv_2102_07600.piecewiseConst_unique_maximal`: uniqueness of the piecewise-constant
  stretched family under `χ_s = ζ t + τ` on `ℰ_σ`, `σ(0) = σ₀`, and `σ'(0) = σ₁`.

## Source correspondence

- Explicit two-parameter family, Proposition 4.1 (`p:solutions_g0`), and state-variable
  formulas: `LongMotionSLStrings2.tex`, Section 4.1
  (`eq:const_str`, `p:solutions_g0`, `eq:solutions_g0`).

## Formalization notes

- Consistent with Definition 3.2 (`d:diss_solution`), the inextensible-segment tension formula
  holds on `[0, σ(t))`, while on `[σ(t), ∞)` (including the shock front `s = σ(t)`) the tension
  takes its extensible-side value `ζ t + τ < N₁`.
-/

open Filter Set Topology

namespace Papers.arxiv_2102_07600

public section

/-! ### 1. Explicit Two-Parameter Family and Initial Data Traces -/

/-- Explicit shock front `σ(t)` of the piecewise-constant stretched motion with parameters
`(σ₀, σ₁)`. -/
noncomputable def piecewiseConstσ (p : StringParams) (σ₀ σ₁ t : ℝ) : ℝ :=
  σ₀ + σ₁ * (p.N₁ - p.τ) * t / (p.N₁ - (p.ζ * t + p.τ))

/-- Unfolding lemma for `piecewiseConstσ`. -/
theorem piecewiseConstσ_def (p : StringParams) (σ₀ σ₁ t : ℝ) :
    piecewiseConstσ p σ₀ σ₁ t =
      σ₀ + σ₁ * (p.N₁ - p.τ) * t / (p.N₁ - (p.ζ * t + p.τ)) := (rfl)

@[simp]
theorem piecewiseConstσ_zero (p : StringParams) (σ₀ σ₁ : ℝ) :
    piecewiseConstσ p σ₀ σ₁ 0 = σ₀ := by
  simp [piecewiseConstσ_def]

/-- Displacement `σ(t) - σ₀` for `piecewiseConstσ`. -/
theorem piecewiseConstσ_sub_front (p : StringParams) (σ₀ σ₁ t : ℝ) :
    piecewiseConstσ p σ₀ σ₁ t - σ₀ =
      σ₁ * (p.N₁ - p.τ) * t / (p.N₁ - (p.ζ * t + p.τ)) := by
  rw [piecewiseConstσ_def]
  ring

/-- Positivity of the denominator `N₁ - (ζ t + τ)` on `[0, p.finalTime)`. -/
theorem piecewiseConstσ_denom_pos (p : StringParams) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (t : WithTop ℝ) < p.finalTime) :
    0 < p.N₁ - (p.ζ * t + p.τ) :=
  sub_pos.mpr (p.sub_ζ_mul_add_τ_pos ht0 ht).1

/-- Monotone lower bound `σ₀ ≤ σ(t)` for `piecewiseConstσ` when `0 ≤ σ₁` and
`0 ≤ t < p.finalTime`. -/
theorem piecewiseConstσ_ge (p : StringParams) {σ₀ σ₁ t : ℝ} (hσ₁ : 0 ≤ σ₁)
    (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < p.finalTime) :
    σ₀ ≤ piecewiseConstσ p σ₀ σ₁ t := by
  rw [piecewiseConstσ_def]
  have hden := piecewiseConstσ_denom_pos p ht0 ht
  have hnum : 0 ≤ σ₁ * (p.N₁ - p.τ) * t :=
    mul_nonneg (mul_nonneg hσ₁ (sub_nonneg.mpr p.hτ_lt_N₁.le)) ht0
  linarith [div_nonneg hnum hden.le]

/-- Positivity of `piecewiseConstσ` when `0 < σ₀`, `0 ≤ σ₁`, and `0 ≤ t < p.finalTime`. -/
theorem piecewiseConstσ_pos (p : StringParams) {σ₀ σ₁ t : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 ≤ σ₁)
    (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < p.finalTime) :
    0 < piecewiseConstσ p σ₀ σ₁ t :=
  lt_of_lt_of_le hσ₀ (piecewiseConstσ_ge p hσ₁ ht0 ht)

/-- Algebraic identity `ζ (σ(t) - σ₀) + σ₁ (N₁ - τ) = σ₁ (N₁ - τ)² / (N₁ - (ζ t + τ))`. -/
theorem piecewiseConstσ_vel_num (p : StringParams) (σ₀ σ₁ t : ℝ)
    (hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0) :
    p.ζ * (piecewiseConstσ p σ₀ σ₁ t - σ₀) + σ₁ * (p.N₁ - p.τ) =
      σ₁ * (p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) := by
  rw [piecewiseConstσ_sub_front]
  field_simp [hden]
  ring

/-- Explicit configuration `χ(s, t)` of the piecewise-constant stretched motion with parameters
`(σ₀, σ₁)`. -/
noncomputable def piecewiseConstChi (p : StringParams) (σ₀ σ₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 < piecewiseConstσ p σ₀ σ₁ q.2 then p.N₁ * q.1
  else p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2

/-- Unfolding lemma for `piecewiseConstChi`. -/
theorem piecewiseConstChi_def (p : StringParams) (σ₀ σ₁ : ℝ) (q : ℝ × ℝ) :
    piecewiseConstChi p σ₀ σ₁ q =
      if q.1 < piecewiseConstσ p σ₀ σ₁ q.2 then p.N₁ * q.1
      else p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2 := (rfl)

@[simp]
theorem piecewiseConstChi_of_lt {p : StringParams} {σ₀ σ₁ : ℝ} {q : ℝ × ℝ}
    (hq : q.1 < piecewiseConstσ p σ₀ σ₁ q.2) :
    piecewiseConstChi p σ₀ σ₁ q = p.N₁ * q.1 := by
  simp [piecewiseConstChi_def, hq]

@[simp]
theorem piecewiseConstChi_of_ge {p : StringParams} {σ₀ σ₁ : ℝ} {q : ℝ × ℝ}
    (hq : piecewiseConstσ p σ₀ σ₁ q.2 ≤ q.1) :
    piecewiseConstChi p σ₀ σ₁ q =
      p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2 := by
  simp [piecewiseConstChi_def, not_lt.mpr hq]

private theorem piecewiseConstChi_ext_at_front (p : StringParams) (σ₀ σ₁ t : ℝ)
    (hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0) :
    p.N₁ * σ₀ + (p.ζ * t + p.τ) * (piecewiseConstσ p σ₀ σ₁ t - σ₀) +
        σ₁ * (p.N₁ - p.τ) * t =
      p.N₁ * piecewiseConstσ p σ₀ σ₁ t := by
  rw [piecewiseConstσ_def]
  field_simp [hden]
  ring

/-- Consistency of `piecewiseConstChi` along the shock front `s = σ(t)`:
`χ(σ(t), t) = N₁ σ(t)`. -/
theorem piecewiseConstChi_at_front (p : StringParams) (σ₀ σ₁ t : ℝ)
    (hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0) :
    piecewiseConstChi p σ₀ σ₁ (piecewiseConstσ p σ₀ σ₁ t, t) =
      p.N₁ * piecewiseConstσ p σ₀ σ₁ t := by
  rw [piecewiseConstChi_of_ge le_rfl]
  exact piecewiseConstChi_ext_at_front p σ₀ σ₁ t hden

/-- Explicit tension `N(s, t)` of the piecewise-constant stretched motion with parameters
`(σ₀, σ₁)`. -/
noncomputable def piecewiseConstN (p : StringParams) (σ₀ σ₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 < piecewiseConstσ p σ₀ σ₁ q.2 then
    (p.ζ * q.2 + p.τ) +
      (p.ζ * (piecewiseConstσ p σ₀ σ₁ q.2 - σ₀) + σ₁ * (p.N₁ - p.τ)) ^ 2 /
        (p.N₁ - (p.ζ * q.2 + p.τ))
  else p.ζ * q.2 + p.τ

/-- Unfolding lemma for `piecewiseConstN`. -/
theorem piecewiseConstN_def (p : StringParams) (σ₀ σ₁ : ℝ) (q : ℝ × ℝ) :
    piecewiseConstN p σ₀ σ₁ q =
      if q.1 < piecewiseConstσ p σ₀ σ₁ q.2 then
        (p.ζ * q.2 + p.τ) +
          (p.ζ * (piecewiseConstσ p σ₀ σ₁ q.2 - σ₀) + σ₁ * (p.N₁ - p.τ)) ^ 2 /
            (p.N₁ - (p.ζ * q.2 + p.τ))
      else p.ζ * q.2 + p.τ := (rfl)

@[simp]
theorem piecewiseConstN_of_lt {p : StringParams} {σ₀ σ₁ : ℝ} {q : ℝ × ℝ}
    (hq : q.1 < piecewiseConstσ p σ₀ σ₁ q.2) :
    piecewiseConstN p σ₀ σ₁ q =
      (p.ζ * q.2 + p.τ) +
        (p.ζ * (piecewiseConstσ p σ₀ σ₁ q.2 - σ₀) + σ₁ * (p.N₁ - p.τ)) ^ 2 /
          (p.N₁ - (p.ζ * q.2 + p.τ)) := by
  simp [piecewiseConstN_def, hq]

@[simp]
theorem piecewiseConstN_of_ge {p : StringParams} {σ₀ σ₁ : ℝ} {q : ℝ × ℝ}
    (hq : piecewiseConstσ p σ₀ σ₁ q.2 ≤ q.1) :
    piecewiseConstN p σ₀ σ₁ q = p.ζ * q.2 + p.τ := by
  simp [piecewiseConstN_def, not_lt.mpr hq]

/-- Value of `piecewiseConstN` on the extensible side at the shock front `s = σ(t)`. -/
theorem piecewiseConstN_at_front (p : StringParams) (σ₀ σ₁ t : ℝ) :
    piecewiseConstN p σ₀ σ₁ (piecewiseConstσ p σ₀ σ₁ t, t) = p.ζ * t + p.τ :=
  piecewiseConstN_of_ge le_rfl

/-- Initial configuration `χ₀` of the piecewise-constant stretched motion. -/
noncomputable def piecewiseConstChi0 (p : StringParams) (σ₀ s : ℝ) : ℝ :=
  simpleInitialChi0 p σ₀ s

/-- Unfolding lemma for `piecewiseConstChi0`. -/
theorem piecewiseConstChi0_def (p : StringParams) (σ₀ s : ℝ) :
    piecewiseConstChi0 p σ₀ s = simpleInitialChi0 p σ₀ s := (rfl)

/-- Initial velocity `χ₁` of the piecewise-constant stretched motion. -/
noncomputable def piecewiseConstChi1 (p : StringParams) (σ₀ σ₁ s : ℝ) : ℝ :=
  simpleInitialChi1 σ₀ (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)) s

/-- Unfolding lemma for `piecewiseConstChi1`. -/
theorem piecewiseConstChi1_def (p : StringParams) (σ₀ σ₁ s : ℝ) :
    piecewiseConstChi1 p σ₀ σ₁ s =
      simpleInitialChi1 σ₀ (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)) s := (rfl)

/-- Initial tension `N₀` of the piecewise-constant stretched motion. -/
noncomputable def piecewiseConstN0 (p : StringParams) (σ₀ σ₁ s : ℝ) : ℝ :=
  simpleInitialN0 p σ₀ (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)) s

/-- Unfolding lemma for `piecewiseConstN0`. -/
theorem piecewiseConstN0_def (p : StringParams) (σ₀ σ₁ s : ℝ) :
    piecewiseConstN0 p σ₀ σ₁ s =
      simpleInitialN0 p σ₀ (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)) s := (rfl)

@[simp]
theorem piecewiseConstChi_at_zero (p : StringParams) (σ₀ σ₁ s : ℝ) :
    piecewiseConstChi p σ₀ σ₁ (s, 0) = piecewiseConstChi0 p σ₀ s := by
  rw [piecewiseConstChi_def, piecewiseConstChi0_def, simpleInitialChi0_def, piecewiseConstσ_zero]
  rcases lt_trichotomy s σ₀ with hlt | rfl | hgt
  · simp [hlt, hlt.le]
  · simp
  · simp [not_lt.mpr hgt.le, not_le.mpr hgt]

@[simp]
theorem piecewiseConstN_at_zero (p : StringParams) (σ₀ σ₁ s : ℝ) :
    piecewiseConstN p σ₀ σ₁ (s, 0) = piecewiseConstN0 p σ₀ σ₁ s := by
  rw [piecewiseConstN_def, piecewiseConstN0_def, simpleInitialN0_def, piecewiseConstσ_zero]
  split_ifs with hlt
  · have hne : p.N₁ - p.τ ≠ 0 := (sub_pos.mpr p.hτ_lt_N₁).ne'
    simp only [mul_zero, zero_add, sub_self]
    field_simp [hne]
  · simp

/-! ### 2. Derivative and State-Variable Identities -/

/-- Exact derivative of `piecewiseConstσ` at any time `t` with `0 ≤ t < p.finalTime`. -/
theorem piecewiseConstσ_hasDerivAt (p : StringParams) (σ₀ σ₁ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < p.finalTime) :
    HasDerivAt (piecewiseConstσ p σ₀ σ₁)
      (σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2)) t := by
  have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := (piecewiseConstσ_denom_pos p ht0 ht).ne'
  have hnum : HasDerivAt (fun r : ℝ ↦ σ₁ * (p.N₁ - p.τ) * r) (σ₁ * (p.N₁ - p.τ)) t := by
    simpa using (hasDerivAt_id t).const_mul (σ₁ * (p.N₁ - p.τ))
  have hden_d : HasDerivAt (fun r : ℝ ↦ p.N₁ - (p.ζ * r + p.τ)) (-p.ζ) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ p.ζ * r + p.τ) p.ζ t := by
      simpa using ((hasDerivAt_id t).const_mul p.ζ).add_const p.τ
    simpa using h1.const_sub p.N₁
  have hquot := ((hnum.div hden_d hden).const_add σ₀).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ (piecewiseConstσ_def p σ₀ σ₁ r).symm)
  refine hquot.congr_deriv ?_
  field_simp [hden]
  ring

/-- Equivalence of the two expressions for the shock front velocity `σ'(t)`. -/
theorem piecewiseConstσ_deriv_eq (p : StringParams) (σ₀ σ₁ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < p.finalTime) :
    σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2) =
      (p.ζ * (piecewiseConstσ p σ₀ σ₁ t - σ₀) + σ₁ * (p.N₁ - p.τ)) /
        (p.N₁ - (p.ζ * t + p.τ)) := by
  have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := (piecewiseConstσ_denom_pos p ht0 ht).ne'
  rw [piecewiseConstσ_vel_num p σ₀ σ₁ t hden]
  field_simp [hden]

/-- Generalized Lax entropy condition `1 < σ'(t)` for `1 < σ₁` and `0 ≤ t < p.finalTime`. -/
theorem piecewiseConstσ_deriv_gt_one (p : StringParams) {σ₁ t : ℝ} (hσ₁ : 1 < σ₁)
    (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < p.finalTime) :
    1 < σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2) := by
  have hden := piecewiseConstσ_denom_pos p ht0 ht
  have hle : p.N₁ - (p.ζ * t + p.τ) ≤ p.N₁ - p.τ := by
    linarith [mul_nonneg p.hζ_nonneg ht0]
  have hsq : (p.N₁ - (p.ζ * t + p.τ)) ^ 2 ≤ (p.N₁ - p.τ) ^ 2 := by nlinarith
  have hratio : 1 ≤ (p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2 :=
    (one_le_div (sq_pos_of_pos hden)).mpr hsq
  nlinarith

/-- Smoothness `σ ∈ C^2([0, T])` of `piecewiseConstσ` for `0 < T < p.finalTime`. -/
theorem piecewiseConstσ_contDiffOn (p : StringParams) (σ₀ σ₁ : ℝ) {T : ℝ}
    (hT : (T : WithTop ℝ) < p.finalTime) :
    ContDiffOn ℝ 2 (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) := by
  have hnum : ContDiffOn ℝ 2 (fun t : ℝ ↦ σ₁ * (p.N₁ - p.τ) * t) (Set.Icc 0 T) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hden : ContDiffOn ℝ 2 (fun t : ℝ ↦ p.N₁ - (p.ζ * t + p.τ)) (Set.Icc 0 T) :=
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
  have hne : ∀ t ∈ Set.Icc 0 T, p.N₁ - (p.ζ * t + p.τ) ≠ 0 := fun t ht ↦
    (piecewiseConstσ_denom_pos p ht.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)).ne'
  exact (contDiffOn_const.add (hnum.div hden hne)).congr fun t _ ↦
    (piecewiseConstσ_def p σ₀ σ₁ t).symm

private theorem hasFDerivAt_piecewiseConstChi_ext (p : StringParams) (σ₀ σ₁ : ℝ)
    (q : ℝ × ℝ) :
    HasFDerivAt
      (fun r : ℝ × ℝ ↦ p.N₁ * σ₀ + (p.ζ * r.2 + p.τ) * (r.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * r.2)
      ((p.ζ * q.2 + p.τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.ζ * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 : HasFDerivAt (fun r : ℝ × ℝ ↦ p.ζ * r.2 + p.τ)
      (p.ζ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_mul p.ζ).add_const p.τ
  have h2 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 - σ₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub_const σ₀
  have hmul : HasFDerivAt (fun r : ℝ × ℝ ↦ (p.ζ * r.2 + p.τ) * (r.1 - σ₀))
      ((p.ζ * q.2 + p.τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.1 - σ₀) • (p.ζ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    h1.mul h2
  have hlin : HasFDerivAt (fun r : ℝ × ℝ ↦ σ₁ * (p.N₁ - p.τ) * r.2)
      ((σ₁ * (p.N₁ - p.τ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd.const_mul (σ₁ * (p.N₁ - p.τ))
  have hcomb := (hmul.const_add (p.N₁ * σ₀)).add hlin
  refine hcomb.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨ds, dt⟩
  simp
  ring

private theorem uniqueDiffOn_piecewiseConst_extensible (p : StringParams) (σ₀ σ₁ : ℝ)
    {T : ℝ} (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime) :
    UniqueDiffOn ℝ (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) :=
  uniqueDiffOn_extensibleRegion hT0
    ((piecewiseConstσ_contDiffOn p σ₀ σ₁ hT).of_le (by norm_num))

private theorem piecewiseConstChi_fderivWithin (p : StringParams) (σ₀ σ₁ : ℝ) {T : ℝ}
    (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) :
    fderivWithin ℝ (piecewiseConstChi p σ₀ σ₁)
        (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) q =
      (p.ζ * q.2 + p.τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.ζ * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have huniq := uniqueDiffOn_piecewiseConst_extensible p σ₀ σ₁ hT0 hT q hq
  have heq : Set.EqOn (piecewiseConstChi p σ₀ σ₁)
      (fun r : ℝ × ℝ ↦ p.N₁ * σ₀ + (p.ζ * r.2 + p.τ) * (r.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * r.2)
      (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) := fun _ hr ↦
    piecewiseConstChi_of_ge (mem_extensibleRegion.mp hr).2
  exact ((hasFDerivAt_piecewiseConstChi_ext p σ₀ σ₁ q).hasFDerivWithinAt.congr heq
    (heq hq)).fderivWithin huniq

/-- Spatial partial derivative `∂_s χ(s, t) = ζ t + τ` of `piecewiseConstChi` on `ℰ_σ`. -/
theorem piecewiseConstChi_partialS (p : StringParams) (σ₀ σ₁ : ℝ) {T : ℝ}
    (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) :
    partialS (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T))
      (piecewiseConstChi p σ₀ σ₁) q = p.ζ * q.2 + p.τ := by
  rw [partialS_def, piecewiseConstChi_fderivWithin p σ₀ σ₁ hT0 hT hq]
  simp

/-- Temporal partial derivative `∂_t χ(s, t) = ζ (s - σ₀) + σ₁ (N₁ - τ)` of `piecewiseConstChi`
on `ℰ_σ`. -/
theorem piecewiseConstChi_partialT (p : StringParams) (σ₀ σ₁ : ℝ) {T : ℝ}
    (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)) :
    partialT (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T))
      (piecewiseConstChi p σ₀ σ₁) q = p.ζ * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) := by
  rw [partialT_def, piecewiseConstChi_fderivWithin p σ₀ σ₁ hT0 hT hq]
  simp

/-- Rankine–Hugoniot consistency of `piecewiseConstN` on the inextensible region `s < σ(t)`. -/
theorem piecewiseConstN_inext_eq (p : StringParams) (σ₀ σ₁ : ℝ) {T s t : ℝ}
    (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime) (ht : t ∈ Set.Icc 0 T)
    (hs : s < piecewiseConstσ p σ₀ σ₁ t) :
    piecewiseConstN p σ₀ σ₁ (s, t) =
      piecewiseConstN p σ₀ σ₁ (piecewiseConstσ p σ₀ σ₁ t, t) +
        (derivWithin (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) t) ^ 2 *
          (p.N₁ - piecewiseConstN p σ₀ σ₁ (piecewiseConstσ p σ₀ σ₁ t, t)) := by
  have ht_lt : (t : WithTop ℝ) < p.finalTime :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT
  have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := (piecewiseConstσ_denom_pos p ht.1 ht_lt).ne'
  have hd : derivWithin (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) t =
      σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2) :=
    (piecewiseConstσ_hasDerivAt p σ₀ σ₁ ht.1 ht_lt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hT0 t ht)
  rw [piecewiseConstN_of_lt hs, piecewiseConstN_at_front, hd,
    piecewiseConstσ_vel_num p σ₀ σ₁ t hden]
  field_simp [hden]

/-! ### 3. Proposition 4.1: Initial Data, Maximal Existence, and Uniqueness -/

/-- The initial data traces `(piecewiseConstChi0, piecewiseConstChi1, piecewiseConstN0)` satisfy
`IsShockFrontInitialData` whenever `0 < σ₀` and `1 < σ₁`. -/
theorem piecewiseConst_isShockFrontInitialData (p : StringParams) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) :
    IsShockFrontInitialData p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) σ₀ := by
  let χ₁_ext : ℝ → ℝ := fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)
  change IsShockFrontInitialData p (simpleInitialChi0 p σ₀) (simpleInitialChi1 σ₀ χ₁_ext)
    (simpleInitialN0 p σ₀ χ₁_ext) σ₀
  apply simpleInitialData_isShockFrontInitialData p hσ₀
  · exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffOn
  · have hd : ∀ s ∈ Set.Ici σ₀, derivWithin χ₁_ext (Set.Ici σ₀) s = p.ζ := fun s hs ↦ by
      have h1 : HasDerivWithinAt χ₁_ext p.ζ (Set.Ici σ₀) s := by
        simpa [χ₁_ext] using
          (((hasDerivWithinAt_id s (Set.Ici σ₀)).sub_const σ₀).const_mul p.ζ).add_const
            (σ₁ * (p.N₁ - p.τ))
      exact h1.derivWithin (uniqueDiffOn_Ici σ₀ s hs)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
    exact (hd s hs).symm
  · dsimp only [χ₁_ext]
    rw [sub_self, mul_zero, zero_add]
    exact lt_mul_of_one_lt_left (sub_pos.mpr p.hτ_lt_N₁) hσ₁

private theorem piecewiseConstChi_continuousOn (p : StringParams) (σ₀ σ₁ : ℝ) {T : ℝ}
    (hT : (T : WithTop ℝ) < p.finalTime) :
    ContinuousOn (piecewiseConstChi p σ₀ σ₁) (Set.Ici 0 ×ˢ Set.Icc 0 T) := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Icc 0 T
  let f : ℝ × ℝ → ℝ := fun q ↦ p.N₁ * q.1
  let g : ℝ × ℝ → ℝ := fun q ↦
    p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2
  have hf_cont : Continuous f := continuous_const.mul continuous_fst
  have hg_cont : Continuous g :=
    (continuous_const.add ((continuous_const.mul continuous_snd |>.add continuous_const).mul
      (continuous_fst.sub continuous_const))).add (continuous_const.mul continuous_snd)
  have hσ_cont : ContinuousOn (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) :=
    (piecewiseConstσ_contDiffOn p σ₀ σ₁ hT).continuousOn
  intro ⟨s, t⟩ ⟨_, ht⟩
  have hσ_cwa : ContinuousWithinAt (fun q : ℝ × ℝ ↦ piecewiseConstσ p σ₀ σ₁ q.2) S (s, t) :=
    ContinuousWithinAt.comp (f := Prod.snd) (g := piecewiseConstσ p σ₀ σ₁) (hσ_cont t ht)
      continuous_snd.continuousWithinAt (fun _ hq ↦ hq.2)
  rcases lt_trichotomy s (piecewiseConstσ p σ₀ σ₁ t) with hlt | heq | hgt
  · have hev : piecewiseConstChi p σ₀ σ₁ =ᶠ[𝓝[S] (s, t)] f := by
      have hopen : {q : ℝ × ℝ | q.1 - piecewiseConstσ p σ₀ σ₁ q.2 < 0} ∈ 𝓝[S] (s, t) :=
        (continuous_fst.continuousWithinAt.sub hσ_cwa).tendsto (Iio_mem_nhds (sub_neg.mpr hlt))
      filter_upwards [hopen] with q hq
      exact piecewiseConstChi_of_lt (sub_neg.mp hq)
    exact (hf_cont.continuousWithinAt.congr_of_eventuallyEq hev (piecewiseConstChi_of_lt hlt))
  · have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 :=
      (piecewiseConstσ_denom_pos p ht.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)).ne'
    have hfg : f (s, t) = g (s, t) := by
      dsimp only [f, g]
      rw [heq]
      exact (piecewiseConstChi_ext_at_front p σ₀ σ₁ t hden).symm
    have hval : piecewiseConstChi p σ₀ σ₁ (s, t) = g (s, t) :=
      piecewiseConstChi_of_ge heq.ge
    rw [ContinuousWithinAt, hval]
    intro U hU
    rw [Filter.mem_map]
    have hUf : f ⁻¹' U ∈ 𝓝 (s, t) := hf_cont.continuousAt.preimage_mem_nhds (hfg ▸ hU)
    have hUg : g ⁻¹' U ∈ 𝓝 (s, t) := hg_cont.continuousAt.preimage_mem_nhds hU
    have hmem : f ⁻¹' U ∩ g ⁻¹' U ∈ 𝓝[S] (s, t) :=
      mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hUf hUg)
    refine Filter.mem_of_superset hmem ?_
    rintro q ⟨hqf, hqg⟩
    rw [Set.mem_preimage, piecewiseConstChi_def]
    split_ifs
    · exact hqf
    · exact hqg
  · have hev : piecewiseConstChi p σ₀ σ₁ =ᶠ[𝓝[S] (s, t)] g := by
      have hopen : {q : ℝ × ℝ | 0 < q.1 - piecewiseConstσ p σ₀ σ₁ q.2} ∈ 𝓝[S] (s, t) :=
        (continuous_fst.continuousWithinAt.sub hσ_cwa).tendsto (Ioi_mem_nhds (sub_pos.mpr hgt))
      filter_upwards [hopen] with q hq
      exact piecewiseConstChi_of_ge (sub_pos.mp hq).le
    exact (hg_cont.continuousWithinAt.congr_of_eventuallyEq hev
      (piecewiseConstChi_of_ge hgt.le))

/-- On every closed interval `[0, T]` with `0 < T < p.finalTime`, the explicit family
`(piecewiseConstChi, piecewiseConstN, piecewiseConstσ)` is a classical shock solution. -/
theorem piecewiseConst_isShockSolutionOn (p : StringParams) {σ₀ σ₁ T : ℝ}
    (hσ₁ : 1 < σ₁) (hT0 : 0 < T) (hT : (T : WithTop ℝ) < p.finalTime) :
    IsShockSolutionOn p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) σ₀ T
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁)
      (piecewiseConstσ p σ₀ σ₁) := by
  let E := extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T)
  have hσ_c2 : ContDiffOn ℝ 2 (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) :=
    piecewiseConstσ_contDiffOn p σ₀ σ₁ hT
  have hE_uniq : UniqueDiffOn ℝ E := uniqueDiffOn_piecewiseConst_extensible p σ₀ σ₁ hT0 hT
  have hχ_ext_eq : Set.EqOn (piecewiseConstChi p σ₀ σ₁)
      (fun q : ℝ × ℝ ↦ p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2)
      E := fun _ hq ↦ piecewiseConstChi_of_ge (mem_extensibleRegion.mp hq).2
  have hN_ext_eq : Set.EqOn (piecewiseConstN p σ₀ σ₁) (fun q : ℝ × ℝ ↦ p.ζ * q.2 + p.τ) E :=
    fun _ hq ↦ piecewiseConstN_of_ge (mem_extensibleRegion.mp hq).2
  have hσ₁_nonneg : 0 ≤ σ₁ := by linarith
  refine
    { hT_pos := hT0
      hχ_cont := piecewiseConstChi_continuousOn p σ₀ σ₁ hT
      hσ_smooth := hσ_c2
      hσ_zero := piecewiseConstσ_zero p σ₀ σ₁
      hσ_ge := fun t ht ↦ piecewiseConstσ_ge p hσ₁_nonneg ht.1
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)
      hχ_smooth := by
        have hsm : ContDiff ℝ 2
            (fun q : ℝ × ℝ ↦ p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) +
              σ₁ * (p.N₁ - p.τ) * q.2) :=
          (contDiff_const.add ((contDiff_const.mul contDiff_snd |>.add contDiff_const).mul
            (contDiff_fst.sub contDiff_const))).add (contDiff_const.mul contDiff_snd)
        exact hsm.contDiffOn.congr hχ_ext_eq
      hN_smooth :=
        ((contDiff_const.mul contDiff_snd).add contDiff_const).contDiffOn.congr hN_ext_eq
      hN_eq := fun q hq ↦ by
        rw [hN_ext_eq hq, piecewiseConstChi_partialS p σ₀ σ₁ hT0 hT hq]
      hN_bounds := fun q hq ↦ by
        have ht := (mem_extensibleRegion.mp hq).1
        rw [hN_ext_eq hq]
        have hb := p.sub_ζ_mul_add_τ_pos ht.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)
        exact ⟨hb.2, hb.1⟩
      hχ_front := fun t ht ↦ by
        have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 :=
          (piecewiseConstσ_denom_pos p ht.1
            (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)).ne'
        exact piecewiseConstChi_at_front p σ₀ σ₁ t hden
      hσ_deriv := fun t ht ↦ by
        have hq : (piecewiseConstσ p σ₀ σ₁ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
        have ht_lt : (t : WithTop ℝ) < p.finalTime :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT
        have hd : derivWithin (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) t =
            σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2) :=
          (piecewiseConstσ_hasDerivAt p σ₀ σ₁ ht.1 ht_lt).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hT0 t ht)
        rw [hd, piecewiseConstChi_partialT p σ₀ σ₁ hT0 hT hq, hN_ext_eq hq]
        exact piecewiseConstσ_deriv_eq p σ₀ σ₁ ht.1 ht_lt
      hσ_deriv_gt_one := fun t ht ↦ by
        have ht_lt : (t : WithTop ℝ) < p.finalTime :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT
        have hd : derivWithin (piecewiseConstσ p σ₀ σ₁) (Set.Icc 0 T) t =
            σ₁ * ((p.N₁ - p.τ) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)) ^ 2) :=
          (piecewiseConstσ_hasDerivAt p σ₀ σ₁ ht.1 ht_lt).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hT0 t ht)
        rw [hd]
        exact piecewiseConstσ_deriv_gt_one p hσ₁ ht.1 ht_lt
      hχ_inext := fun t ht s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hden : p.N₁ - (p.ζ * t + p.τ) ≠ 0 :=
            (piecewiseConstσ_denom_pos p ht.1
              (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hT)).ne'
          exact piecewiseConstChi_at_front p σ₀ σ₁ t hden
        · exact piecewiseConstChi_of_lt hlt
      hN_inext := fun t ht _ hs ↦ piecewiseConstN_inext_eq p σ₀ σ₁ hT0 hT ht hs.2
      hwave := fun q hq ↦ by
        have hT_eq : Set.EqOn (partialT E (piecewiseConstChi p σ₀ σ₁))
            (fun r : ℝ × ℝ ↦ p.ζ * (r.1 - σ₀) + σ₁ * (p.N₁ - p.τ)) E := fun _ hr ↦
          piecewiseConstChi_partialT p σ₀ σ₁ hT0 hT hr
        have hS_eq : Set.EqOn (partialS E (piecewiseConstChi p σ₀ σ₁))
            (fun r : ℝ × ℝ ↦ p.ζ * r.2 + p.τ) E := fun _ hr ↦
          piecewiseConstChi_partialS p σ₀ σ₁ hT0 hT hr
        have hfdT : HasFDerivAt (fun r : ℝ × ℝ ↦ p.ζ * (r.1 - σ₀) + σ₁ * (p.N₁ - p.τ))
            (p.ζ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          ((hasFDerivAt_fst.sub_const σ₀).const_mul p.ζ).add_const (σ₁ * (p.N₁ - p.τ))
        have hfdS : HasFDerivAt (fun r : ℝ × ℝ ↦ p.ζ * r.2 + p.τ)
            (p.ζ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
          (hasFDerivAt_snd.const_mul p.ζ).add_const p.τ
        have hTT : partialT E (partialT E (piecewiseConstChi p σ₀ σ₁)) q = 0 := by
          have hd := ((hfdT.hasFDerivWithinAt.congr hT_eq (hT_eq hq)).fderivWithin (hE_uniq q hq))
          rw [partialT_def, hd]
          simp
        have hSS : partialS E (partialS E (piecewiseConstChi p σ₀ σ₁)) q = 0 := by
          have hd := ((hfdS.hasFDerivWithinAt.congr hS_eq (hS_eq hq)).fderivWithin (hE_uniq q hq))
          rw [partialS_def, hd]
          simp
        rw [hTT, hSS]
      hbc_inf := fun t ht ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (piecewiseConstσ p σ₀ σ₁ t)] with s hs
        have hq : (s, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, hs⟩
        exact (piecewiseConstChi_partialS p σ₀ σ₁ hT0 hT hq).symm
      hinit_χ := fun s _ ↦ by rw [piecewiseConstChi_at_zero]
      hinit_χt := fun s hs ↦ by
        have hq : (s, (0 : ℝ)) ∈ E := by
          rw [mem_extensibleRegion]
          exact ⟨⟨le_rfl, hT0.le⟩, by simpa [piecewiseConstσ_zero] using hs⟩
        rw [piecewiseConstChi_partialT p σ₀ σ₁ hT0 hT hq, piecewiseConstChi1_def,
          simpleInitialChi1_def]
        simp [not_lt.mpr hs] }

/-- On `[0, p.finalTime)`, the explicit family `(piecewiseConstChi, piecewiseConstN,
piecewiseConstσ)` is a classical shock solution on the half-open time interval. -/
theorem piecewiseConst_isShockSolutionOnIco (p : StringParams) {σ₀ σ₁ : ℝ} (hσ₁ : 1 < σ₁) :
    IsShockSolutionOnIco p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) σ₀ p.finalTime
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁)
      (piecewiseConstσ p σ₀ σ₁) :=
  isShockSolutionOnIco_mk p.finalTime_pos fun _ ht0 ht ↦
    piecewiseConst_isShockSolutionOn p hσ₁ ht0 ht

/-- Proposition 4.1 (`p:solutions_g0`, `LongMotionSLStrings2.tex:1196-1207`), existence and
maximality for the two-parameter piecewise-constant family: for any `σ₀ ∈ ℝ` and `σ₁ > 1`, the
explicit family is a maximal classical shock solution with maximal existence time
`T_+ = p.finalTime`. -/
theorem piecewiseConst_isMaximalShockSolution (p : StringParams) {σ₀ σ₁ : ℝ} (hσ₁ : 1 < σ₁) :
    IsMaximalShockSolution p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) σ₀ p.finalTime
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁)
      (piecewiseConstσ p σ₀ σ₁) :=
  isMaximalShockSolution_mk (piecewiseConst_isShockSolutionOnIco p hσ₁)
    fun _ _ _ _ h' ↦ h'.le_finalTime

private theorem eq_at_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  by_contra hne
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab hcont hd
  have h0 : (f b - f a) / (b - a) = 0 := hslope.symm
  rw [div_eq_zero_iff] at h0
  rcases h0 with hsub | hdiff0
  · exact hne (sub_eq_zero.mp hsub)
  · exact (sub_pos.mpr hab).ne' hdiff0

private theorem eq_affine_of_derivWithin_Ici {f : ℝ → ℝ} {σ₀ c : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ici σ₀))
    (hd : ∀ x ∈ Set.Ioi σ₀, derivWithin f (Set.Ici σ₀) x = c)
    {s : ℝ} (hs : s ∈ Set.Ici σ₀) :
    f s = f σ₀ + c * (s - σ₀) := by
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · ring
  · let g : ℝ → ℝ := fun x ↦ f x - (f σ₀ + c * (x - σ₀))
    have hg_cont : ContinuousOn g (Set.Icc σ₀ s) :=
      (hf.continuousOn.mono Set.Icc_subset_Ici_self).sub
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hg_deriv : ∀ x ∈ Set.Ioo σ₀ s, HasDerivAt g 0 x := by
      intro x hx
      have hx_nhds : Set.Ici σ₀ ∈ 𝓝 x := Ici_mem_nhds hx.1
      have hdiff_at : DifferentiableAt ℝ f x :=
        (hf.differentiableOn one_ne_zero x hx.1.le).differentiableAt hx_nhds
      have hd_eq : deriv f x = c := by
        rw [← derivWithin_of_mem_nhds hx_nhds]
        exact hd x hx.1
      have hd_lin : HasDerivAt (fun y : ℝ ↦ f σ₀ + c * (y - σ₀)) c x := by
        simpa using (((hasDerivAt_id x).sub_const σ₀).const_mul c).const_add (f σ₀)
      exact ((hd_eq ▸ hdiff_at.hasDerivAt).fun_sub hd_lin).congr_deriv (sub_self c)
    have hg_end := eq_at_of_hasDerivAt_zero hs_gt hg_cont hg_deriv
    have hg0 : g σ₀ = 0 := by simp [g]
    exact sub_eq_zero.mp (hg_end.trans hg0)

private theorem piecewiseConst_initial_traces_of_unique {p : StringParams}
    {χ₀' χ₁' N₀' : ℝ → ℝ} {σ₀' T : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {σ₀ σ₁ : ℝ}
    (h : IsShockSolutionOn p χ₀' χ₁' N₀' σ₀' T χ N σ)
    (hσ_at_zero : σ 0 = σ₀)
    (hσ_deriv_at_zero : derivWithin σ (Set.Icc 0 T) 0 = σ₁)
    (hconst_stretch : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T),
      partialS (extensibleRegion σ (Set.Icc 0 T)) χ q = p.ζ * q.2 + p.τ) :
    σ₀' = σ₀ ∧ 1 < σ₁ ∧
      (∀ s ∈ Set.Ici σ₀, χ₀' s = piecewiseConstChi0 p σ₀ s) ∧
      (∀ s ∈ Set.Ici σ₀, χ₁' s = piecewiseConstChi1 p σ₀ σ₁ s) := by
  let E := extensibleRegion σ (Set.Icc 0 T)
  have hσ₀_eq : σ₀' = σ₀ := h.hσ_zero.symm.trans hσ_at_zero
  have hσ₁_gt_one : 1 < σ₁ := by
    rw [← hσ_deriv_at_zero]
    exact h.hσ_deriv_gt_one 0 ⟨le_rfl, h.hT_pos.le⟩
  have hχ₀_c1 : ContDiffOn ℝ 1 χ₀' (Set.Ici σ₀) :=
    (hσ₀_eq ▸ h.contDiffOn_χ₀).of_le (by norm_num)
  have hχ₁_c1 : ContDiffOn ℝ 1 χ₁' (Set.Ici σ₀) := hσ₀_eq ▸ h.contDiffOn_χ₁
  have hχ₀_deriv : ∀ s ∈ Set.Ici σ₀, derivWithin χ₀' (Set.Ici σ₀) s = p.τ := by
    intro s hs
    have hq : (s, (0 : ℝ)) ∈ E := by
      rw [mem_extensibleRegion]
      exact ⟨⟨le_rfl, h.hT_pos.le⟩, by simpa [hσ_at_zero] using hs⟩
    have hS_eq := partialS_eq_derivWithin_Ici hq
      (h.hχ_smooth.differentiableOn two_ne_zero (s, 0) hq)
    rw [hconst_stretch (s, 0) hq, mul_zero, zero_add, hσ_at_zero] at hS_eq
    have hcongr : Set.EqOn (fun x ↦ χ (x, 0)) χ₀' (Set.Ici σ₀) := fun x hx ↦
      h.hinit_χ x (by rwa [hσ₀_eq])
    rw [derivWithin_congr hcongr (hcongr hs)] at hS_eq
    exact hS_eq.symm
  have hχ₀_at_σ₀ : χ₀' σ₀ = p.N₁ * σ₀ := by
    have h1 : χ₀' σ₀ = χ (σ₀, 0) := (h.hinit_χ σ₀ (hσ₀_eq ▸ Set.self_mem_Ici)).symm
    rw [h1, ← hσ_at_zero]
    exact h.hχ_front 0 ⟨le_rfl, h.hT_pos.le⟩
  have hχ₀_eq : ∀ s ∈ Set.Ici σ₀, χ₀' s = piecewiseConstChi0 p σ₀ s := by
    intro s hs
    rw [piecewiseConstChi0_def, simpleInitialChi0_def]
    have haff := eq_affine_of_derivWithin_Ici hχ₀_c1 (fun x hx ↦ hχ₀_deriv x hx.le) hs
    rw [hχ₀_at_σ₀] at haff
    rcases eq_or_lt_of_le hs with rfl | hs_gt
    · simp [haff]
    · simpa [not_le.mpr hs_gt] using haff
  have hχ₁_deriv : ∀ s ∈ Set.Ioi σ₀, derivWithin χ₁' (Set.Ici σ₀) s = p.ζ := by
    intro s hs
    have hcont0 : ContinuousWithinAt σ (Set.Icc 0 T) 0 :=
      h.hσ_smooth.continuousOn 0 ⟨le_rfl, h.hT_pos.le⟩
    have hnhds : {t : ℝ | σ t < s} ∈ 𝓝[Set.Icc 0 T] 0 :=
      hcont0.tendsto (Iio_mem_nhds (by rwa [hσ_at_zero]))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    set δ : ℝ := min T (ε / 2)
    have hδ_pos : 0 < δ := lt_min h.hT_pos (half_pos hε_pos)
    have hδ_le_T : δ ≤ T := min_le_left T (ε / 2)
    have hmem_E : ∀ t ∈ Set.Icc 0 δ, (s, t) ∈ E := fun t ht ↦ by
      rw [mem_extensibleRegion]
      have ht_T : t ∈ Set.Icc 0 T := ⟨ht.1, le_trans ht.2 hδ_le_T⟩
      have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (le_trans ht.2 (min_le_right T (ε / 2))) (half_lt_self hε_pos)
      exact ⟨ht_T, (hε ⟨ht_ball, ht_T⟩).le⟩
    let F : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (barChi χ₀' χ₁' σ₀') q (1, 0)
    have hbar2 : ContDiff ℝ 2 (barChi χ₀' χ₁' σ₀') :=
      contDiff_barChi h.contDiffOn_χ₀ h.contDiffOn_χ₁
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀' χ₁' σ₀')) :=
      hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
    have hF_diff : DifferentiableAt ℝ F (s, 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1).differentiable
        one_ne_zero (s, 0)
    have hline : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    have hF_deriv : HasDerivWithinAt (fun t ↦ F (s, t)) (fderiv ℝ F (s, 0) (0, 1))
        (Set.Icc 0 δ) 0 := by
      have hc := hF_diff.hasFDerivAt.comp_hasDerivAt 0 hline
      exact (by simpa [Function.comp_def] using hc : HasDerivAt (fun t ↦ F (s, t)) _ 0)
        |>.hasDerivWithinAt
    have hlin_deriv : HasDerivWithinAt (fun t ↦ p.ζ * t + p.τ) p.ζ (Set.Icc 0 δ) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 δ)).const_mul p.ζ).add_const p.τ
    have hFeq : Set.EqOn (fun t ↦ F (s, t)) (fun t ↦ p.ζ * t + p.τ) (Set.Icc 0 δ) := by
      intro t ht
      dsimp only [F]
      rw [← h.partialS_eq_barChi (hmem_E t ht)]
      exact hconst_stretch (s, t) (hmem_E t ht)
    have huniq0 := uniqueDiffOn_Icc hδ_pos 0 ⟨le_rfl, hδ_pos.le⟩
    have hderiv_val : fderiv ℝ F (s, 0) (0, 1) = p.ζ := by
      have h1 := hF_deriv.derivWithin huniq0
      have h2 := (hlin_deriv.congr (fun t ht ↦ hFeq ht)
        (hFeq ⟨le_rfl, hδ_pos.le⟩)).derivWithin huniq0
      exact h1.symm.trans h2
    have hmixed := fderiv_fderiv_barChi_one_zero_zero_one h.contDiffOn_χ₀ h.contDiffOn_χ₁
      (s := s) (t := 0) le_rfl (by rw [sub_zero, hσ₀_eq]; exact hs.le)
    have hmixed' : fderiv ℝ F (s, 0) (0, 1) =
        (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀' (Set.Ici σ₀')) (Set.Ici σ₀') s +
          derivWithin χ₁' (Set.Ici σ₀') s) -
        (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀' (Set.Ici σ₀')) (Set.Ici σ₀') s -
          derivWithin χ₁' (Set.Ici σ₀') s) := by
      simpa [F] using hmixed
    rw [hmixed'] at hderiv_val
    have hcancel : derivWithin χ₁' (Set.Ici σ₀') s = p.ζ := by linarith
    simpa [hσ₀_eq] using hcancel
  have hχ₁_at_σ₀ : χ₁' σ₀ = σ₁ * (p.N₁ - p.τ) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.hT_pos.le⟩
    have hq0 : (σ 0, (0 : ℝ)) ∈ E := mem_extensibleRegion.mpr ⟨h0_mem, le_rfl⟩
    have hderiv0 := h.hσ_deriv 0 h0_mem
    rw [hσ_deriv_at_zero, h.hN_eq (σ 0, 0) hq0, hconst_stretch (σ 0, 0) hq0,
      mul_zero, zero_add, hσ_at_zero, ← hσ₀_eq, h.hinit_χt σ₀' Set.self_mem_Ici,
      hσ₀_eq] at hderiv0
    exact (div_eq_iff (sub_pos.mpr p.hτ_lt_N₁).ne').mp hderiv0.symm
  have hχ₁_eq : ∀ s ∈ Set.Ici σ₀, χ₁' s = piecewiseConstChi1 p σ₀ σ₁ s := by
    intro s hs
    rw [piecewiseConstChi1_def, simpleInitialChi1_def]
    simp only [not_lt.mpr hs, ite_false]
    have haff := eq_affine_of_derivWithin_Ici hχ₁_c1 hχ₁_deriv hs
    rw [hχ₁_at_σ₀] at haff
    linarith
  exact ⟨hσ₀_eq, hσ₁_gt_one, hχ₀_eq, hχ₁_eq⟩

/-- Uniqueness of the piecewise-constant stretched solution on `[0, T]`: any classical shock
solution satisfying `χ_s = ζ t + τ` on `ℰ_σ`, `σ(0) = σ₀`, and `σ'(0) = σ₁` coincides with
`(piecewiseConstChi, piecewiseConstN, piecewiseConstσ)` on `[0, ∞) × [0, T]`. -/
theorem piecewiseConst_unique {p : StringParams} {χ₀' χ₁' N₀' : ℝ → ℝ} {σ₀' T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {σ₀ σ₁ : ℝ}
    (h : IsShockSolutionOn p χ₀' χ₁' N₀' σ₀' T χ N σ)
    (hσ_at_zero : σ 0 = σ₀)
    (hσ_deriv_at_zero : derivWithin σ (Set.Icc 0 T) 0 = σ₁)
    (hconst_stretch : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T),
      partialS (extensibleRegion σ (Set.Icc 0 T)) χ q = p.ζ * q.2 + p.τ) :
    (∀ t ∈ Set.Icc 0 T, σ t = piecewiseConstσ p σ₀ σ₁ t) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Ici 0,
        χ (s, t) = piecewiseConstChi p σ₀ σ₁ (s, t) ∧
          N (s, t) = piecewiseConstN p σ₀ σ₁ (s, t) := by
  let E := extensibleRegion σ (Set.Icc 0 T)
  obtain ⟨hσ₀_eq, _, hχ₀_eq, hχ₁_eq⟩ :=
    piecewiseConst_initial_traces_of_unique h hσ_at_zero hσ_deriv_at_zero hconst_stretch
  have hχ₀_val : ∀ x ∈ Set.Ici σ₀, χ₀' x = p.N₁ * σ₀ + p.τ * (x - σ₀) := by
    intro x hx
    rw [hχ₀_eq x hx, piecewiseConstChi0_def, simpleInitialChi0_def]
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp
    · simp [not_le.mpr hgt]
  have hχ₁_val : ∀ x ∈ Set.Ici σ₀, χ₁' x = p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ) := by
    intro x hx
    rw [hχ₁_eq x hx, piecewiseConstChi1_def, simpleInitialChi1_def]
    simp [not_lt.mpr hx]
  have hχ_ext_val : ∀ q ∈ E,
      χ q = p.N₁ * σ₀ + (p.ζ * q.2 + p.τ) * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) * q.2 := by
    rintro ⟨s, t⟩ hq
    have hcd := h.extensibleRegion_subset_charDomain hq
    rw [mem_charDomain] at hcd
    have ht0 : 0 ≤ t := hcd.1.1
    have hst : σ₀ ≤ s - t := by dsimp only at hcd; linarith [hσ₀_eq]
    rw [h.eqOn_barChi hq, barChi_eq_on_charDomain χ₀' χ₁' ht0 (by rwa [hσ₀_eq])]
    have hplus : σ₀ ≤ s + t := by linarith
    rw [hχ₀_val (s + t) hplus, hχ₀_val (s - t) hst]
    have hcongr : Set.EqOn χ₁' (fun y ↦ p.ζ * (y - σ₀) + σ₁ * (p.N₁ - p.τ))
        (Set.uIcc (s - t) (s + t)) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact hχ₁_val y (le_trans hst hy.1)
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun y ↦ (p.ζ / 2) * (y - σ₀) ^ 2 + σ₁ * (p.N₁ - p.τ) * y
    have hF : ∀ y ∈ Set.uIcc (s - t) (s + t),
        HasDerivAt F (p.ζ * (y - σ₀) + σ₁ * (p.N₁ - p.τ)) y := by
      intro y _
      have hsq : HasDerivAt (fun r : ℝ ↦ (r - σ₀) ^ 2) (2 * (y - σ₀) ^ 1 * 1) y :=
        ((hasDerivAt_id y).sub_const σ₀).pow 2
      have h1 : HasDerivAt (fun r : ℝ ↦ (p.ζ / 2) * (r - σ₀) ^ 2) (p.ζ * (y - σ₀)) y := by
        convert hsq.const_mul (p.ζ / 2) using 1
        ring
      have h2 : HasDerivAt (fun r : ℝ ↦ σ₁ * (p.N₁ - p.τ) * r) (σ₁ * (p.N₁ - p.τ)) y := by
        simpa using (hasDerivAt_id y).const_mul (σ₁ * (p.N₁ - p.τ))
      exact h1.add h2
    have hcont : Continuous (fun y : ℝ ↦ p.ζ * (y - σ₀) + σ₁ * (p.N₁ - p.τ)) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hcont.intervalIntegrable (s - t) (s + t))]
    dsimp only [F]
    ring
  have hχt_ext_val : ∀ q ∈ E, partialT E χ q = p.ζ * (q.1 - σ₀) + σ₁ * (p.N₁ - p.τ) := by
    rintro ⟨s, t⟩ hq
    have hcd := h.extensibleRegion_subset_charDomain hq
    rw [mem_charDomain] at hcd
    have ht0 : 0 ≤ t := hcd.1.1
    have hst : σ₀ ≤ s - t := by dsimp only at hcd; linarith [hσ₀_eq]
    have hplus : σ₀ ≤ s + t := by linarith
    rw [h.partialT_eq_barChi hq, fderiv_barChi_zero_one h.contDiffOn_χ₀ h.contDiffOn_χ₁ ht0
      (by rwa [hσ₀_eq])]
    have hd_val : ∀ x ∈ Set.Ici σ₀, derivWithin χ₀' (Set.Ici σ₀') x = p.τ := fun x hx ↦ by
      have hd_g : HasDerivWithinAt (fun y : ℝ ↦ p.N₁ * σ₀ + p.τ * (y - σ₀)) p.τ
          (Set.Ici σ₀) x := by
        simpa using (((hasDerivWithinAt_id x (Set.Ici σ₀)).sub_const σ₀).const_mul p.τ)
          |>.const_add (p.N₁ * σ₀)
      rw [hσ₀_eq, derivWithin_congr hχ₀_val (hχ₀_val x hx)]
      exact hd_g.derivWithin (uniqueDiffOn_Ici σ₀ x hx)
    rw [hd_val (s + t) hplus, hd_val (s - t) hst, hχ₁_val (s + t) hplus, hχ₁_val (s - t) hst]
    ring
  have hden_pos : ∀ t ∈ Set.Icc 0 T, 0 < p.N₁ - (p.ζ * t + p.τ) := fun t ht ↦ by
    have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
    have hlt := (h.hN_bounds (σ t, t) hq).2
    rw [h.hN_eq (σ t, t) hq, hconst_stretch (σ t, t) hq] at hlt
    exact sub_pos.mpr hlt
  have hσ_ode : ∀ t ∈ Set.Icc 0 T,
      derivWithin σ (Set.Icc 0 T) t =
        (p.ζ * (σ t - σ₀) + σ₁ * (p.N₁ - p.τ)) / (p.N₁ - (p.ζ * t + p.τ)) := fun t ht ↦ by
    have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
    rw [h.hσ_deriv t ht, h.hN_eq (σ t, t) hq, hconst_stretch (σ t, t) hq, hχt_ext_val (σ t, t) hq]
  have hσ_eq : ∀ t ∈ Set.Icc 0 T, σ t = piecewiseConstσ p σ₀ σ₁ t := by
    intro t ht
    let ψ : ℝ → ℝ := fun r ↦
      (p.N₁ - (p.ζ * r + p.τ)) * (σ r - σ₀) - σ₁ * (p.N₁ - p.τ) * r
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
      ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).add
        continuousOn_const)).mul (h.hσ_smooth.continuousOn.sub continuousOn_const)).sub
        (continuousOn_const.mul continuousOn_id)
    have hψ_deriv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt ψ 0 r := by
      intro r hr
      have hr_mem : r ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hr
      have hr_nhds : Set.Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hdiff_at : DifferentiableAt ℝ σ r :=
        (h.hσ_smooth.differentiableOn two_ne_zero r hr_mem).differentiableAt hr_nhds
      have hd_eq : deriv σ r =
          (p.ζ * (σ r - σ₀) + σ₁ * (p.N₁ - p.τ)) / (p.N₁ - (p.ζ * r + p.τ)) := by
        rw [← derivWithin_of_mem_nhds hr_nhds]
        exact hσ_ode r hr_mem
      have h1 : HasDerivAt (fun x : ℝ ↦ p.N₁ - (p.ζ * x + p.τ)) (-p.ζ) r := by
        have hlin : HasDerivAt (fun x : ℝ ↦ p.ζ * x + p.τ) p.ζ r := by
          simpa using ((hasDerivAt_id r).const_mul p.ζ).add_const p.τ
        simpa using hlin.const_sub p.N₁
      have h2 : HasDerivAt (fun x : ℝ ↦ σ x - σ₀) (deriv σ r) r :=
        hdiff_at.hasDerivAt.sub_const σ₀
      rw [hd_eq] at h2
      have h3 : HasDerivAt (fun x : ℝ ↦ σ₁ * (p.N₁ - p.τ) * x) (σ₁ * (p.N₁ - p.τ)) r := by
        simpa using (hasDerivAt_id r).const_mul (σ₁ * (p.N₁ - p.τ))
      have hcomb := (h1.mul h2).fun_sub h3
      refine hcomb.congr_deriv ?_
      have hne : p.N₁ - (p.ζ * r + p.τ) ≠ 0 := (hden_pos r hr_mem).ne'
      field_simp [hne]
      ring
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hσ_at_zero]
    · have ht_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
      have hψ_eq := eq_at_of_hasDerivAt_zero ht_pos (hψ_cont.mono ht_sub)
        (fun r hr ↦ hψ_deriv r ⟨hr.1, lt_of_lt_of_le hr.2 ht.2⟩)
      have hψ0 : ψ 0 = 0 := by simp [ψ, hσ_at_zero]
      have hlin : (p.N₁ - (p.ζ * t + p.τ)) * (σ t - σ₀) = σ₁ * (p.N₁ - p.τ) * t :=
        sub_eq_zero.mp (hψ_eq.trans hψ0)
      have hne : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := (hden_pos t ht).ne'
      rw [piecewiseConstσ_def]
      have hdiv : σ t - σ₀ = σ₁ * (p.N₁ - p.τ) * t / (p.N₁ - (p.ζ * t + p.τ)) :=
        eq_div_of_mul_eq hne (by rw [mul_comm]; exact hlin)
      linarith
  refine ⟨hσ_eq, fun t ht s hs ↦ ?_⟩
  have hσ_t := hσ_eq t ht
  rcases lt_or_ge s (σ t) with hlt | hge
  · have hlt' : s < piecewiseConstσ p σ₀ σ₁ t := hσ_t ▸ hlt
    constructor
    · rw [h.hχ_inext t ht s ⟨hs, hlt.le⟩, piecewiseConstChi_of_lt hlt']
    · have hq : (σ t, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
      rw [h.hN_inext t ht s ⟨hs, hlt⟩, h.hN_eq (σ t, t) hq, hconst_stretch (σ t, t) hq,
        hσ_ode t ht, hσ_t, piecewiseConstN_of_lt hlt']
      have hne : p.N₁ - (p.ζ * t + p.τ) ≠ 0 := (hden_pos t ht).ne'
      field_simp [hne]
  · have hge' : piecewiseConstσ p σ₀ σ₁ t ≤ s := hσ_t ▸ hge
    have hq : (s, t) ∈ E := mem_extensibleRegion.mpr ⟨ht, hge⟩
    constructor
    · rw [hχ_ext_val (s, t) hq, piecewiseConstChi_of_ge hge']
    · rw [h.hN_eq (s, t) hq, hconst_stretch (s, t) hq, piecewiseConstN_of_ge hge']

private theorem piecewiseConst_ico_reduce {p : StringParams} {χ₀' χ₁' N₀' : ℝ → ℝ} {σ₀' : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {σ₁ : ℝ}
    (h : IsShockSolutionOnIco p χ₀' χ₁' N₀' σ₀' T χ N σ)
    (hσ_deriv_at_zero : derivWithin σ (Set.Ici 0) 0 = σ₁)
    (hconst_stretch : ∀ q ∈ extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T},
      partialS (extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}) χ q =
        p.ζ * q.2 + p.τ)
    {T' : ℝ} (hT'0 : 0 < T') (hT' : (T' : WithTop ℝ) < T) :
    derivWithin σ (Set.Icc 0 T') 0 = σ₁ ∧
      ∀ q ∈ extensibleRegion σ (Set.Icc 0 T'),
        partialS (extensibleRegion σ (Set.Icc 0 T')) χ q = p.ζ * q.2 + p.τ := by
  have hd0 : derivWithin σ (Set.Icc 0 T') 0 = σ₁ := by
    have hset : Set.Ici (0 : ℝ) ∩ Set.Iic T' = Set.Icc (0 : ℝ) T' := by
      ext x
      simp [Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
    rw [← hset, derivWithin_inter (Iic_mem_nhds hT'0), hσ_deriv_at_zero]
  refine ⟨hd0, fun q hq ↦ ?_⟩
  obtain ⟨T'', hT''_gt, hT''_lt⟩ : ∃ T'' : ℝ, T' < T'' ∧ (T'' : WithTop ℝ) < T := by
    cases T with
    | top => exact ⟨T' + 1, by linarith, WithTop.coe_lt_top _⟩
    | coe T_real =>
      have hlt := WithTop.coe_lt_coe.mp hT'
      exact ⟨(T' + T_real) / 2, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
  have hT''0 : 0 < T'' := lt_trans hT'0 hT''_gt
  let hsol' := h.on_Icc hT'0 hT'
  let hsol'' := h.on_Icc hT''0 hT''_lt
  let E' := extensibleRegion σ (Set.Icc 0 T')
  let E'' := extensibleRegion σ (Set.Icc 0 T'')
  let E_ico := extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}
  have hsub : E' ⊆ E'' := fun r hr ↦ by
    rw [mem_extensibleRegion] at hr ⊢
    exact ⟨⟨hr.1.1, le_trans hr.1.2 hT''_gt.le⟩, hr.2⟩
  have hmono : partialS E' χ q = partialS E'' χ q :=
    partialS_mono hsub (hsol'.uniqueDiffOn_extensible q hq)
      (hsol''.hχ_smooth.differentiableOn two_ne_zero q (hsub hq))
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio T''
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Iio
  have hqU : q ∈ U := ⟨trivial, lt_of_le_of_lt (mem_extensibleRegion.mp hq).1.2 hT''_gt⟩
  have hU_nhds : U ∈ 𝓝 q := hU_open.mem_nhds hqU
  have hloc : E'' ∩ U = E_ico ∩ U := by
    ext ⟨x, τ⟩
    simp only [Set.mem_inter_iff, mem_extensibleRegion, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and, U, E'', E_ico]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, lt_trans (WithTop.coe_lt_coe.mpr h4) hT''_lt⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h4.le⟩, h3⟩, h4⟩
  have hfd_eq : fderivWithin ℝ χ E'' q = fderivWithin ℝ χ E_ico q := by
    rw [← fderivWithin_inter hU_nhds, hloc, fderivWithin_inter hU_nhds]
  have hS_eq : partialS E'' χ q = partialS E_ico χ q := by
    rw [partialS_def, partialS_def, hfd_eq]
  have hq_ico : q ∈ E_ico := by
    rw [mem_extensibleRegion] at hq ⊢
    exact ⟨⟨hq.1.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hq.1.2) hT'⟩, hq.2⟩
  rw [hmono, hS_eq]
  exact hconst_stretch q hq_ico

/-- Uniqueness of the piecewise-constant stretched solution on `[0, T)` for
`IsShockSolutionOnIco`. -/
theorem piecewiseConst_unique_ico {p : StringParams} {χ₀' χ₁' N₀' : ℝ → ℝ} {σ₀' : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {σ₀ σ₁ : ℝ}
    (h : IsShockSolutionOnIco p χ₀' χ₁' N₀' σ₀' T χ N σ)
    (hσ_at_zero : σ 0 = σ₀)
    (hσ_deriv_at_zero : derivWithin σ (Set.Ici 0) 0 = σ₁)
    (hconst_stretch : ∀ q ∈ extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T},
      partialS (extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}) χ q =
        p.ζ * q.2 + p.τ) :
    (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → σ t = piecewiseConstσ p σ₀ σ₁ t) ∧
      ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ s ∈ Set.Ici 0,
        χ (s, t) = piecewiseConstChi p σ₀ σ₁ (s, t) ∧
          N (s, t) = piecewiseConstN p σ₀ σ₁ (s, t) := by
  refine ⟨fun t ht0 ht ↦ ?_, fun t ht0 ht s hs ↦ ?_⟩
  · obtain ⟨T', hT'0, htT', hT'lt, hsol'⟩ := h.exists_restrict ht0 ht
    obtain ⟨hd0, hcs⟩ := piecewiseConst_ico_reduce h hσ_deriv_at_zero hconst_stretch hT'0 hT'lt
    exact (piecewiseConst_unique hsol' hσ_at_zero hd0 hcs).1 t ⟨ht0, htT'⟩
  · obtain ⟨T', hT'0, htT', hT'lt, hsol'⟩ := h.exists_restrict ht0 ht
    obtain ⟨hd0, hcs⟩ := piecewiseConst_ico_reduce h hσ_deriv_at_zero hconst_stretch hT'0 hT'lt
    exact (piecewiseConst_unique hsol' hσ_at_zero hd0 hcs).2 t ⟨ht0, htT'⟩ s hs

/-- Proposition 4.1 (`p:solutions_g0`, `LongMotionSLStrings2.tex:1196-1207`), uniqueness and
maximal existence time for the piecewise-constant family: any maximal classical shock solution
satisfying `χ_s = ζ t + τ` on `ℰ_σ`, `σ(0) = σ₀`, and `σ'(0) = σ₁` has `T_+ = p.finalTime` and
coincides with `(piecewiseConstChi, piecewiseConstN, piecewiseConstσ)` on `[0, ∞) × [0, T(ζ))`. -/
theorem piecewiseConst_unique_maximal {p : StringParams} {χ₀' χ₁' N₀' : ℝ → ℝ} {σ₀' : ℝ}
    {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {σ₀ σ₁ : ℝ}
    (h : IsMaximalShockSolution p χ₀' χ₁' N₀' σ₀' T_plus χ N σ)
    (hσ_at_zero : σ 0 = σ₀)
    (hσ_deriv_at_zero : derivWithin σ (Set.Ici 0) 0 = σ₁)
    (hconst_stretch : ∀ q ∈ extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T_plus},
      partialS (extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T_plus}) χ q =
        p.ζ * q.2 + p.τ) :
    T_plus = p.finalTime ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < p.finalTime → σ t = piecewiseConstσ p σ₀ σ₁ t) ∧
      ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < p.finalTime → ∀ s ∈ Set.Ici 0,
        χ (s, t) = piecewiseConstChi p σ₀ σ₁ (s, t) ∧
          N (s, t) = piecewiseConstN p σ₀ σ₁ (s, t) := by
  have hico := h.isShockSolutionOnIco
  obtain ⟨T', hT'0, _, hT'lt, hsol'⟩ := hico.exists_restrict le_rfl hico.pos
  obtain ⟨hd0, hcs⟩ := piecewiseConst_ico_reduce hico hσ_deriv_at_zero hconst_stretch hT'0 hT'lt
  obtain ⟨hσ₀_eq, hσ₁_gt_one, hχ₀_eq, hχ₁_eq⟩ :=
    piecewiseConst_initial_traces_of_unique hsol' hσ_at_zero hd0 hcs
  have hpc_ico : IsShockSolutionOnIco p χ₀' χ₁' N₀' σ₀' p.finalTime
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁)
      (piecewiseConstσ p σ₀ σ₁) := by
    refine isShockSolutionOnIco_mk p.finalTime_pos fun t ht0 ht ↦ ?_
    have hbase := piecewiseConst_isShockSolutionOn p hσ₁_gt_one ht0 ht (σ₀ := σ₀)
    exact
      { hT_pos := hbase.hT_pos
        hχ_cont := hbase.hχ_cont
        hσ_smooth := hbase.hσ_smooth
        hσ_zero := hbase.hσ_zero.trans hσ₀_eq.symm
        hσ_ge := fun τ hτ ↦ hσ₀_eq.symm ▸ hbase.hσ_ge τ hτ
        hχ_smooth := hbase.hχ_smooth
        hN_smooth := hbase.hN_smooth
        hN_eq := hbase.hN_eq
        hN_bounds := hbase.hN_bounds
        hχ_front := hbase.hχ_front
        hσ_deriv := hbase.hσ_deriv
        hσ_deriv_gt_one := hbase.hσ_deriv_gt_one
        hχ_inext := hbase.hχ_inext
        hN_inext := hbase.hN_inext
        hwave := hbase.hwave
        hbc_inf := hbase.hbc_inf
        hinit_χ := fun s hs ↦ (hbase.hinit_χ s (hσ₀_eq ▸ hs)).trans
          (hχ₀_eq s (hσ₀_eq ▸ hs)).symm
        hinit_χt := fun s hs ↦ (hbase.hinit_χt s (hσ₀_eq ▸ hs)).trans
          (hχ₁_eq s (hσ₀_eq ▸ hs)).symm }
  have hT_eq : T_plus = p.finalTime :=
    le_antisymm h.le_finalTime (h.le_of_isShockSolutionOnIco hpc_ico)
  have huniq := piecewiseConst_unique_ico hico hσ_at_zero hσ_deriv_at_zero hconst_stretch
  refine ⟨hT_eq, fun t ht0 ht ↦ huniq.1 t ht0 (hT_eq ▸ ht),
    fun t ht0 ht s hs ↦ huniq.2 t ht0 (hT_eq ▸ ht) s hs⟩

end

end Papers.arxiv_2102_07600
