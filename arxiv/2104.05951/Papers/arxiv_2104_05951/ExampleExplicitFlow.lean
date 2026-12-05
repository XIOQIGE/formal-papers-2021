module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.ExampleIntegrals

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit Closed-Form Solution and Local IVP Flow for the 3D Benchmark ODE

Formalization under standard Lean axioms of the closed-form solution formulas (Eqs. 21–23),
pure algebraic recovery from the Darboux ratios (Eqs. 15–17), local integral-curve existence off
the four Darboux hyperplanes, and initial-value problem uniqueness from G. R. W. Quispel, D. I.
McLaren, and C. Evripidou, *Deducing properties of ODEs from their discretization*
(`arXiv:2104.05951v1`).

## Main declarations

- **Closed-form rational-exponential solution formulas**: `explicitSolDenom`, `explicitSol`,
  `explicitSol_zero`, `explicitSol_one`, `explicitSol_two`, `darbouxP1_explicitSol`–
  `darbouxP4_explicitSol`, `darboux_ne_zero_explicitSol`, `darbouxP1_div_darbouxP2_explicitSol`–
  `darbouxP1_div_darbouxP4_explicitSol`, `eq_explicitSol_of_darboux_ratios`,
  `hasDerivAt_explicitSolDenom`, and `hasDerivAt_explicitSol`.
- **Initial-value problem parameterization, local flow, and uniqueness**: `ivpParamK2`,
  `ivpParamK3`, `ivpParamK4`, `exampleFlow`, `explicitSolDenom_ivp_zero`, `exampleFlow_zero`,
  `exists_pos_isIntegralCurveOn_exampleFlow`, `explicitSolDenom_ne_zero_of_isIntegralCurveOn`,
  and `ivp_uniqueness_exampleOde`.

## Source correspondence

- `main.tex` (`arXiv:2104.05951v1`):
  - Section 4, Eqs. (15)–(17) & Eqs. (21)–(23) (lines 189–209): `explicitSolDenom`,
    `explicitSol`, `darbouxP1_explicitSol`–`darbouxP4_explicitSol`,
    `darbouxP1_div_darbouxP2_explicitSol`–`darbouxP1_div_darbouxP4_explicitSol`,
    `eq_explicitSol_of_darboux_ratios`, `hasDerivAt_explicitSol`, `ivpParamK2`–`ivpParamK4`,
    `exampleFlow`, `exampleFlow_zero`, `exists_pos_isIntegralCurveOn_exampleFlow`,
    `explicitSolDenom_ne_zero_of_isIntegralCurveOn`, and `ivp_uniqueness_exampleOde`.

## Formalization notes

None.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Closed-Form Rational-Exponential Solution Formulas -/

section ClosedFormSolution

/-- Common exponential denominator `2 e^{3t} k₂ k₃ + 3 e^{2t} k₂ - k₃` in the closed-form
solution (Eqs. 21–23) of `exampleOde`. -/
def explicitSolDenom (k₂ k₃ t : ℝ) : ℝ :=
  2 * Real.exp (3 * t) * k₂ * k₃ + 3 * Real.exp (2 * t) * k₂ - k₃

lemma explicitSolDenom_def (k₂ k₃ t : ℝ) :
    explicitSolDenom k₂ k₃ t =
      2 * Real.exp (3 * t) * k₂ * k₃ + 3 * Real.exp (2 * t) * k₂ - k₃ := by rfl

@[simp, grind =] lemma explicitSolDenom_apply (k₂ k₃ t : ℝ) :
    explicitSolDenom k₂ k₃ t =
      2 * Real.exp (3 * t) * k₂ * k₃ + 3 * Real.exp (2 * t) * k₂ - k₃ := by rfl

/-- Closed-form solution curve `t ↦ (x(t), y(t), z(t))` of `exampleOde` parameterized by the
three Darboux ratio constants `(k₂, k₃, k₄)` (Eqs. 21–23). -/
def explicitSol (k₂ k₃ k₄ t : ℝ) : Fin 3 → ℝ :=
  let D := explicitSolDenom k₂ k₃ t
  ![(6 * Real.exp (2 * t) * k₄ * k₂ +
        2 * (-3 * Real.exp t * k₂ + (1 + k₂ * Real.exp (3 * t)) * k₄) * k₃) / (k₄ * D),
    (6 * k₂ * Real.exp (2 * t)) /
      (-2 * Real.exp (3 * t) * k₂ * k₃ - 3 * Real.exp (2 * t) * k₂ + k₃),
    (-3 * k₃ + 3 * Real.exp (2 * t) * k₂) / D]

lemma explicitSol_def (k₂ k₃ k₄ t : ℝ) :
    explicitSol k₂ k₃ k₄ t =
      let D := explicitSolDenom k₂ k₃ t
      ![(6 * Real.exp (2 * t) * k₄ * k₂ +
            2 * (-3 * Real.exp t * k₂ + (1 + k₂ * Real.exp (3 * t)) * k₄) * k₃) / (k₄ * D),
        (6 * k₂ * Real.exp (2 * t)) /
          (-2 * Real.exp (3 * t) * k₂ * k₃ - 3 * Real.exp (2 * t) * k₂ + k₃),
        (-3 * k₃ + 3 * Real.exp (2 * t) * k₂) / D] := by rfl

/-- First coordinate `x(t)` of `explicitSol` (Eq. 21). -/
@[simp, grind =] theorem explicitSol_zero (k₂ k₃ k₄ t : ℝ) :
    explicitSol k₂ k₃ k₄ t 0 =
      (6 * Real.exp (2 * t) * k₄ * k₂ +
          2 * (-3 * Real.exp t * k₂ + (1 + k₂ * Real.exp (3 * t)) * k₄) * k₃) /
        (k₄ * explicitSolDenom k₂ k₃ t) := by rfl

/-- Second coordinate `y(t)` of `explicitSol` (Eq. 22), written with `explicitSolDenom`. -/
@[simp, grind =] theorem explicitSol_one (k₂ k₃ k₄ t : ℝ) :
    explicitSol k₂ k₃ k₄ t 1 = (-6 * Real.exp (2 * t) * k₂) / explicitSolDenom k₂ k₃ t := by
  change (6 * k₂ * Real.exp (2 * t)) /
    (-2 * Real.exp (3 * t) * k₂ * k₃ - 3 * Real.exp (2 * t) * k₂ + k₃) = _
  rw [show -2 * Real.exp (3 * t) * k₂ * k₃ - 3 * Real.exp (2 * t) * k₂ + k₃ =
      -explicitSolDenom k₂ k₃ t by simp only [explicitSolDenom_apply]; ring, div_neg]
  ring

/-- Third coordinate `z(t)` of `explicitSol` (Eq. 23). -/
@[simp, grind =] theorem explicitSol_two (k₂ k₃ k₄ t : ℝ) :
    explicitSol k₂ k₃ k₄ t 2 =
      (-3 * k₃ + 3 * Real.exp (2 * t) * k₂) / explicitSolDenom k₂ k₃ t := by rfl

/-- Evaluation of `darbouxP1` along `explicitSol k₂ k₃ k₄ t`. -/
theorem darbouxP1_explicitSol {k₂ k₃ t : ℝ} (k₄ : ℝ) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP1 (explicitSol k₂ k₃ k₄ t) =
      (-6 * Real.exp (3 * t) * k₂ * k₃) / explicitSolDenom k₂ k₃ t := by
  simp only [darbouxP1_apply, explicitSol_one, explicitSol_two]
  field_simp [hD]
  simp only [explicitSolDenom_apply]; ring

/-- Evaluation of `darbouxP2` along `explicitSol k₂ k₃ k₄ t`. -/
theorem darbouxP2_explicitSol {k₂ k₃ t : ℝ} (k₄ : ℝ) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP2 (explicitSol k₂ k₃ k₄ t) = (-6 * k₃) / explicitSolDenom k₂ k₃ t := by
  simp only [darbouxP2_apply, explicitSol_one, explicitSol_two]
  field_simp [hD]; ring

/-- Evaluation of `darbouxP3` along `explicitSol k₂ k₃ k₄ t`. -/
theorem darbouxP3_explicitSol (k₂ k₃ k₄ t : ℝ) :
    darbouxP3 (explicitSol k₂ k₃ k₄ t) =
      (-6 * Real.exp (2 * t) * k₂) / explicitSolDenom k₂ k₃ t := by
  simp only [darbouxP3_apply, explicitSol_one]

/-- Evaluation of `darbouxP4` along `explicitSol k₂ k₃ k₄ t`. -/
theorem darbouxP4_explicitSol {k₂ k₃ k₄ t : ℝ} (hk₄ : k₄ ≠ 0)
    (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP4 (explicitSol k₂ k₃ k₄ t) =
      (-6 * Real.exp t * k₂ * k₃) / (k₄ * explicitSolDenom k₂ k₃ t) := by
  simp only [darbouxP4_apply, explicitSol_zero, explicitSol_one, explicitSol_two]
  field_simp [hk₄, hD]
  set E : ℝ := Real.exp t
  have he2 : Real.exp (2 * t) = E ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add]; ring
  have he3 : Real.exp (3 * t) = E ^ 3 := by
    rw [show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; ring
  have he3' : Real.exp (t * 3) = E ^ 3 := by rw [mul_comm]; exact he3
  simp only [explicitSolDenom_apply, he2, he3, he3']; ring

/-- Nonvanishing of all four affine Darboux polynomials along `explicitSol k₂ k₃ k₄ t` whenever
`k₂ ≠ 0`, `k₃ ≠ 0`, `k₄ ≠ 0`, and `explicitSolDenom k₂ k₃ t ≠ 0`. -/
theorem darboux_ne_zero_explicitSol {k₂ k₃ k₄ t : ℝ}
    (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP1 (explicitSol k₂ k₃ k₄ t) ≠ 0 ∧
      darbouxP2 (explicitSol k₂ k₃ k₄ t) ≠ 0 ∧
      darbouxP3 (explicitSol k₂ k₃ k₄ t) ≠ 0 ∧
      darbouxP4 (explicitSol k₂ k₃ k₄ t) ≠ 0 := by
  rw [darbouxP1_explicitSol k₄ hD, darbouxP2_explicitSol k₄ hD,
    darbouxP3_explicitSol, darbouxP4_explicitSol hk₄ hD]
  refine ⟨div_ne_zero ?_ hD, div_ne_zero ?_ hD, div_ne_zero ?_ hD,
    div_ne_zero ?_ (mul_ne_zero hk₄ hD)⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) hk₂) hk₃
  · exact mul_ne_zero (by norm_num) hk₃
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) hk₂
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) hk₂) hk₃

/-- Recovery of Eq. (15) `P₁ / P₂ = k₂ e^{3t}` from the explicit solution (Eqs. 21–23). -/
theorem darbouxP1_div_darbouxP2_explicitSol {k₂ k₃ t : ℝ} (k₄ : ℝ)
    (hk₃ : k₃ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP1 (explicitSol k₂ k₃ k₄ t) / darbouxP2 (explicitSol k₂ k₃ k₄ t) =
      k₂ * Real.exp (3 * t) := by
  rw [darbouxP1_explicitSol k₄ hD, darbouxP2_explicitSol k₄ hD]
  field_simp [hk₃, hD]

/-- Recovery of Eq. (16) `P₁ / P₃ = k₃ e^{t}` from the explicit solution (Eqs. 21–23). -/
theorem darbouxP1_div_darbouxP3_explicitSol {k₂ k₃ t : ℝ} (k₄ : ℝ)
    (hk₂ : k₂ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP1 (explicitSol k₂ k₃ k₄ t) / darbouxP3 (explicitSol k₂ k₃ k₄ t) =
      k₃ * Real.exp t := by
  rw [darbouxP1_explicitSol k₄ hD, darbouxP3_explicitSol]
  have hexp : Real.exp (3 * t) = Real.exp (2 * t) * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  field_simp [hk₂, Real.exp_ne_zero (2 * t), hD]

/-- Recovery of Eq. (17) `P₁ / P₄ = k₄ e^{2t}` from the explicit solution (Eqs. 21–23). -/
theorem darbouxP1_div_darbouxP4_explicitSol {k₂ k₃ k₄ t : ℝ}
    (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    darbouxP1 (explicitSol k₂ k₃ k₄ t) / darbouxP4 (explicitSol k₂ k₃ k₄ t) =
      k₄ * Real.exp (2 * t) := by
  rw [darbouxP1_explicitSol k₄ hD, darbouxP4_explicitSol hk₄ hD]
  have hexp : Real.exp (3 * t) = Real.exp (2 * t) * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  field_simp [hk₂, hk₃, hk₄, Real.exp_ne_zero t, hD]

/-- Algebraic derivation of the closed-form solution Eqs. (21)–(23) (`w = explicitSol k₂ k₃ k₄ t`)
from the three Darboux ratio identities Eqs. (15)–(17). -/
theorem eq_explicitSol_of_darboux_ratios {w : Fin 3 → ℝ} {k₂ k₃ k₄ t : ℝ}
    (hP2 : darbouxP2 w ≠ 0) (hP3 : darbouxP3 w ≠ 0) (hP4 : darbouxP4 w ≠ 0)
    (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0)
    (hr12 : darbouxP1 w / darbouxP2 w = k₂ * Real.exp (3 * t))
    (hr13 : darbouxP1 w / darbouxP3 w = k₃ * Real.exp t)
    (hr14 : darbouxP1 w / darbouxP4 w = k₄ * Real.exp (2 * t)) :
    w = explicitSol k₂ k₃ k₄ t := by
  have hk2e : k₂ * Real.exp (3 * t) ≠ 0 := mul_ne_zero hk₂ (Real.exp_ne_zero _)
  have hk3e : k₃ * Real.exp t ≠ 0 := mul_ne_zero hk₃ (Real.exp_ne_zero _)
  have hk4e : k₄ * Real.exp (2 * t) ≠ 0 := mul_ne_zero hk₄ (Real.exp_ne_zero _)
  have hP2_eq : darbouxP2 w = darbouxP1 w / (k₂ * Real.exp (3 * t)) := by
    rw [div_eq_iff hP2] at hr12
    rw [eq_div_iff hk2e]; linarith
  have hP3_eq : darbouxP3 w = darbouxP1 w / (k₃ * Real.exp t) := by
    rw [div_eq_iff hP3] at hr13
    rw [eq_div_iff hk3e]; linarith
  have hP4_eq : darbouxP4 w = darbouxP1 w / (k₄ * Real.exp (2 * t)) := by
    rw [div_eq_iff hP4] at hr14
    rw [eq_div_iff hk4e]; linarith
  have hid : 2 * darbouxP1 w + 3 * darbouxP3 w - darbouxP2 w = -6 := by
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply]; ring
  have hexp3 : Real.exp (3 * t) = Real.exp (2 * t) * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have hP1_val : darbouxP1 w =
      (-6 * Real.exp (3 * t) * k₂ * k₃) / explicitSolDenom k₂ k₃ t := by
    rw [hP2_eq, hP3_eq] at hid
    have halg_e :
        (darbouxP1 w * explicitSolDenom k₂ k₃ t) * Real.exp t =
          (-6 * Real.exp (3 * t) * k₂ * k₃) * Real.exp t := by
      field_simp [hk2e, hk3e] at hid
      simp only [explicitSolDenom_apply]
      rw [hexp3] at hid ⊢
      linarith
    exact eq_div_of_mul_eq hD (mul_right_cancel₀ (Real.exp_ne_zero t) halg_e)
  have hP2_val : darbouxP2 w = darbouxP2 (explicitSol k₂ k₃ k₄ t) := by
    rw [darbouxP2_explicitSol k₄ hD, hP2_eq, hP1_val]
    field_simp [hk2e, hD]
  have hP3_val : darbouxP3 w = darbouxP3 (explicitSol k₂ k₃ k₄ t) := by
    rw [darbouxP3_explicitSol, hP3_eq, hP1_val, hexp3]
    field_simp [hk3e, Real.exp_ne_zero t, hD]
  have hP4_val : darbouxP4 w = darbouxP4 (explicitSol k₂ k₃ k₄ t) := by
    rw [darbouxP4_explicitSol hk₄ hD, hP4_eq, hP1_val, hexp3]
    field_simp [hk4e, Real.exp_ne_zero (2 * t), hD]
  simp only [darbouxP2_apply, darbouxP3_apply, darbouxP4_apply] at hP2_val hP3_val hP4_val
  have h1 : w 1 = explicitSol k₂ k₃ k₄ t 1 := hP3_val
  have h2 : w 2 = explicitSol k₂ k₃ k₄ t 2 := by linarith
  have h0 : w 0 = explicitSol k₂ k₃ k₄ t 0 := by linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasDerivAt_exp_three_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s)) (3 * Real.exp (3 * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (3 * t)).comp t ((hasDerivAt_id t).const_mul 3)

private lemma hasDerivAt_exp_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)

/-- Time derivative of `explicitSolDenom k₂ k₃ t`. -/
theorem hasDerivAt_explicitSolDenom (k₂ k₃ t : ℝ) :
    HasDerivAt (explicitSolDenom k₂ k₃)
      (6 * Real.exp (3 * t) * k₂ * k₃ + 6 * Real.exp (2 * t) * k₂) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (3 * s) * k₂ * k₃)
      (6 * Real.exp (3 * t) * k₂ * k₃) t := by
    convert (((hasDerivAt_exp_three_mul t).const_mul 2).mul_const k₂).mul_const k₃ using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * Real.exp (2 * s) * k₂)
      (6 * Real.exp (2 * t) * k₂) t := by
    convert ((hasDerivAt_exp_two_mul t).const_mul 3).mul_const k₂ using 1
    ring
  convert (h1.add h2).sub (hasDerivAt_const t k₃) using 1
  · ext s; simp [explicitSolDenom_apply]
  · ring

/-- **Explicit closed-form solution theorem for `exampleOde` (Eqs. 21–23).** At every time `t`
where `k₄ ≠ 0` and `explicitSolDenom k₂ k₃ t ≠ 0`, `explicitSol k₂ k₃ k₄` satisfies
`d/dt (explicitSol k₂ k₃ k₄ t) = exampleOde (explicitSol k₂ k₃ k₄ t)`. -/
theorem hasDerivAt_explicitSol {k₂ k₃ k₄ t : ℝ}
    (hk₄ : k₄ ≠ 0) (hD : explicitSolDenom k₂ k₃ t ≠ 0) :
    HasDerivAt (explicitSol k₂ k₃ k₄) (exampleOde (explicitSol k₂ k₃ k₄ t)) t := by
  have hD' := hasDerivAt_explicitSolDenom k₂ k₃ t
  have he3 := hasDerivAt_exp_three_mul t
  have he2 := hasDerivAt_exp_two_mul t
  have he1 := Real.hasDerivAt_exp t
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ explicitSol k₂ k₃ k₄ s i)
        (exampleOde (explicitSol k₂ k₃ k₄ t) i) t := by
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ explicitSol k₂ k₃ k₄ s 0)
        (exampleOde (explicitSol k₂ k₃ k₄ t) 0) t
      let N₀ : ℝ → ℝ := fun s ↦ 6 * Real.exp (2 * s) * k₄ * k₂ +
        2 * (-3 * Real.exp s * k₂ + (1 + k₂ * Real.exp (3 * s)) * k₄) * k₃
      have hN₀ : HasDerivAt N₀
          (12 * Real.exp (2 * t) * k₄ * k₂ +
            2 * (-3 * Real.exp t * k₂ + 3 * k₂ * Real.exp (3 * t) * k₄) * k₃) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 6 * Real.exp (2 * s) * k₄ * k₂)
            (12 * Real.exp (2 * t) * k₄ * k₂) t := by
          convert (((he2.const_mul 6).mul_const k₄).mul_const k₂) using 1; ring
        have hb1 : HasDerivAt (fun s : ℝ ↦ -3 * Real.exp s * k₂) (-3 * Real.exp t * k₂) t := by
          convert (he1.const_mul (-3)).mul_const k₂ using 1
        have hb2 : HasDerivAt (fun s : ℝ ↦ (1 + k₂ * Real.exp (3 * s)) * k₄)
            (3 * k₂ * Real.exp (3 * t) * k₄) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).add (he3.const_mul k₂)).mul_const k₄ using 1
          ring
        have hb : HasDerivAt
            (fun s : ℝ ↦ 2 * (-3 * Real.exp s * k₂ + (1 + k₂ * Real.exp (3 * s)) * k₄) * k₃)
            (2 * (-3 * Real.exp t * k₂ + 3 * k₂ * Real.exp (3 * t) * k₄) * k₃) t := by
          convert ((hb1.add hb2).const_mul 2).mul_const k₃ using 1
        convert ha.add hb using 1
      have hq₀ := hN₀.div (hD'.const_mul k₄) (mul_ne_zero hk₄ hD)
      refine hq₀.congr_deriv ?_
      simp only [exampleOde_zero, explicitSol_zero, explicitSol_two, N₀]
      field_simp [hk₄, hD]
      set E : ℝ := Real.exp t
      have he2_E : Real.exp (2 * t) = E ^ 2 := by
        rw [show 2 * t = t + t by ring, Real.exp_add]; ring
      have he3_E : Real.exp (3 * t) = E ^ 3 := by
        rw [show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; ring
      have he3_E' : Real.exp (t * 3) = E ^ 3 := by rw [mul_comm]; exact he3_E
      simp only [explicitSolDenom_apply, he2_E, he3_E, he3_E']; ring
    · change HasDerivAt (fun s ↦ explicitSol k₂ k₃ k₄ s 1)
        (exampleOde (explicitSol k₂ k₃ k₄ t) 1) t
      have hN₁ : HasDerivAt (fun s : ℝ ↦ -6 * Real.exp (2 * s) * k₂)
          (-12 * Real.exp (2 * t) * k₂) t := by
        convert (he2.const_mul (-6)).mul_const k₂ using 1; ring
      have hq₁ : HasDerivAt (fun s : ℝ ↦ explicitSol k₂ k₃ k₄ s 1)
          ((-12 * Real.exp (2 * t) * k₂ * explicitSolDenom k₂ k₃ t -
            (-6 * Real.exp (2 * t) * k₂) *
              (6 * Real.exp (3 * t) * k₂ * k₃ + 6 * Real.exp (2 * t) * k₂)) /
            explicitSolDenom k₂ k₃ t ^ 2) t := by
        convert hN₁.div hD' hD using 1
        ext s; exact explicitSol_one k₂ k₃ k₄ s
      refine hq₁.congr_deriv ?_
      set E : ℝ := Real.exp t
      have he2_E : Real.exp (2 * t) = E ^ 2 := by
        rw [show 2 * t = t + t by ring, Real.exp_add]; ring
      have he3_E : Real.exp (3 * t) = E ^ 3 := by
        rw [show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; ring
      simp only [exampleOde_one, explicitSol_one, explicitSol_two, explicitSolDenom_apply,
        he2_E, he3_E]
      have hD'₁ := hD
      simp only [explicitSolDenom_apply, he2_E, he3_E] at hD'₁
      field_simp [hD'₁]; ring
    · change HasDerivAt (fun s ↦ explicitSol k₂ k₃ k₄ s 2)
        (exampleOde (explicitSol k₂ k₃ k₄ t) 2) t
      have hN₂ : HasDerivAt (fun s : ℝ ↦ -3 * k₃ + 3 * Real.exp (2 * s) * k₂)
          (6 * Real.exp (2 * t) * k₂) t := by
        convert (hasDerivAt_const t (-3 * k₃)).add ((he2.const_mul 3).mul_const k₂) using 1; ring
      have hq₂ := hN₂.div hD' hD
      refine hq₂.congr_deriv ?_
      set E : ℝ := Real.exp t
      have he2_E : Real.exp (2 * t) = E ^ 2 := by
        rw [show 2 * t = t + t by ring, Real.exp_add]; ring
      have he3_E : Real.exp (3 * t) = E ^ 3 := by
        rw [show 3 * t = t + t + t by ring, Real.exp_add, Real.exp_add]; ring
      simp only [exampleOde_two, explicitSol_one, explicitSol_two, explicitSolDenom_apply,
        he2_E, he3_E]
      have hD'₂ := hD
      simp only [explicitSolDenom_apply, he2_E, he3_E] at hD'₂
      field_simp [hD'₂]; ring
  exact (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt.congr_deriv
    (by ext i; simp)

end ClosedFormSolution

/-! ### 2. Initial-Value Problem Parameterization and Uniqueness -/

section InitialValueProblem

/-- First integration constant `k₂(u) = P₁(u) / P₂(u)` determined by initial state `u`. -/
def ivpParamK2 (u : Fin 3 → ℝ) : ℝ := darbouxP1 u / darbouxP2 u
lemma ivpParamK2_def (u : Fin 3 → ℝ) : ivpParamK2 u = darbouxP1 u / darbouxP2 u := by rfl
@[simp, grind =] lemma ivpParamK2_apply (u : Fin 3 → ℝ) :
    ivpParamK2 u = darbouxP1 u / darbouxP2 u := by rfl

/-- Second integration constant `k₃(u) = P₁(u) / P₃(u)` determined by initial state `u`. -/
def ivpParamK3 (u : Fin 3 → ℝ) : ℝ := darbouxP1 u / darbouxP3 u
lemma ivpParamK3_def (u : Fin 3 → ℝ) : ivpParamK3 u = darbouxP1 u / darbouxP3 u := by rfl
@[simp, grind =] lemma ivpParamK3_apply (u : Fin 3 → ℝ) :
    ivpParamK3 u = darbouxP1 u / darbouxP3 u := by rfl

/-- Third integration constant `k₄(u) = P₁(u) / P₄(u)` determined by initial state `u`. -/
def ivpParamK4 (u : Fin 3 → ℝ) : ℝ := darbouxP1 u / darbouxP4 u
lemma ivpParamK4_def (u : Fin 3 → ℝ) : ivpParamK4 u = darbouxP1 u / darbouxP4 u := by rfl
@[simp, grind =] lemma ivpParamK4_apply (u : Fin 3 → ℝ) :
    ivpParamK4 u = darbouxP1 u / darbouxP4 u := by rfl

/-- Closed-form flow map `(t, u) ↦ explicitSol (k₂(u)) (k₃(u)) (k₄(u)) t` solving the initial
value problem for `exampleOde` off the four Darboux hyperplanes. -/
def exampleFlow (t : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) t

lemma exampleFlow_def (t : ℝ) (u : Fin 3 → ℝ) :
    exampleFlow t u = explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) t := by rfl

@[simp, grind =] lemma exampleFlow_apply (t : ℝ) (u : Fin 3 → ℝ) :
    exampleFlow t u = explicitSol (ivpParamK2 u) (ivpParamK3 u) (ivpParamK4 u) t := by rfl

/-- Exact algebraic identity `explicitSolDenom (k₂(u)) (k₃(u)) 0 = -6 P₁(u) / (P₂(u) P₃(u))`
and nonvanishing at `t = 0` whenever `P₁(u), P₂(u), P₃(u) ≠ 0`. -/
theorem explicitSolDenom_ivp_zero {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0) (hP3 : darbouxP3 u ≠ 0) :
    explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 =
      (-6 * darbouxP1 u) / (darbouxP2 u * darbouxP3 u) ∧
    explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 ≠ 0 := by
  have heq : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 =
      (-6 * darbouxP1 u) / (darbouxP2 u * darbouxP3 u) := by
    simp only [explicitSolDenom_apply, ivpParamK2_apply, ivpParamK3_apply,
      mul_zero, Real.exp_zero]
    field_simp [hP2, hP3]
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_ne_zero (mul_ne_zero (by norm_num) hP1) (mul_ne_zero hP2 hP3)

/-- Initial condition `exampleFlow 0 u = u` whenever all four Darboux polynomials are nonzero at
`u`. -/
theorem exampleFlow_zero {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0)
    (hP3 : darbouxP3 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) :
    exampleFlow 0 u = u := by
  have hk4 : ivpParamK4 u ≠ 0 := div_ne_zero hP1 hP4
  have hD0 : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 ≠ 0 :=
    (explicitSolDenom_ivp_zero hP1 hP2 hP3).2
  ext i
  fin_cases i
  · change exampleFlow 0 u 0 = u 0
    simp only [exampleFlow_apply, explicitSol_zero, ivpParamK2_apply, ivpParamK3_apply,
      ivpParamK4_apply, explicitSolDenom_apply, mul_zero, Real.exp_zero]
    field_simp [hP1, hP2, hP3, hP4, hk4, hD0]
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply, darbouxP4_apply]; ring
  · change exampleFlow 0 u 1 = u 1
    simp only [exampleFlow_apply, explicitSol_one, ivpParamK2_apply, ivpParamK3_apply,
      explicitSolDenom_apply, mul_zero, Real.exp_zero]
    field_simp [hP2, hP3, hD0]
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply]; ring
  · change exampleFlow 0 u 2 = u 2
    simp only [exampleFlow_apply, explicitSol_two, ivpParamK2_apply, ivpParamK3_apply,
      explicitSolDenom_apply, mul_zero, Real.exp_zero]
    field_simp [hP2, hP3, hD0]
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply]; ring

/-- Local integral-curve existence for `exampleFlow` off all four Darboux hyperplanes: for every
`u` with `P₁(u), P₂(u), P₃(u), P₄(u) ≠ 0`, there is `r > 0` such that `explicitSolDenom` is
nonvanishing on `Metric.ball 0 r` and `t ↦ exampleFlow t u` is an integral curve of `exampleOde`
with initial value `exampleFlow 0 u = u`. -/
theorem exists_pos_isIntegralCurveOn_exampleFlow {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0)
    (hP3 : darbouxP3 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) :
    ∃ r > 0,
      (∀ t ∈ Metric.ball (0 : ℝ) r,
        explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0) ∧
      IsIntegralCurveOn (fun t ↦ exampleFlow t u) (fun _ ↦ exampleOde)
        (Metric.ball (0 : ℝ) r) ∧
      exampleFlow 0 u = u := by
  have hD0 : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0 ≠ 0 :=
    (explicitSolDenom_ivp_zero hP1 hP2 hP3).2
  have hk4 : ivpParamK4 u ≠ 0 := div_ne_zero hP1 hP4
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) 0).continuousAt.eventually_ne
      hD0)
  refine ⟨r, hr, fun t ht ↦ hball ht, fun t ht ↦ ?_, exampleFlow_zero hP1 hP2 hP3 hP4⟩
  simpa only [exampleFlow_def] using (hasDerivAt_explicitSol hk4 (hball ht)).hasDerivWithinAt

/-- Along any integral curve `γ` of `exampleOde` on an order-connected interval `J` (`0 ∈ J`)
starting at `γ 0 = u` with `darbouxP1 u ≠ 0`, `darbouxP2 u ≠ 0`, and `darbouxP3 u ≠ 0`, the
closed-form denominator `explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t` is nonvanishing for every
`t ∈ J`. -/
theorem explicitSolDenom_ne_zero_of_isIntegralCurveOn {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J)
    (h0 : (0 : ℝ) ∈ J) {u : Fin 3 → ℝ} (hγ0 : γ 0 = u)
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0) (hP3 : darbouxP3 u ≠ 0)
    {t : ℝ} (ht : t ∈ J) :
    explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0 := by
  have hP1₀ : darbouxP1 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP2₀ : darbouxP2 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP3₀ : darbouxP3 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP2t : darbouxP2 (γ t) ≠ 0 := (darbouxP2_ne_zero_iff_zero hJ hγ h0 ht).mpr hP2₀
  have hP3t : darbouxP3 (γ t) ≠ 0 := (darbouxP3_ne_zero_iff_zero hJ hγ h0 ht).mpr hP3₀
  have hr12 := darbouxP1_div_darbouxP2_trajectory hJ hγ h0 ht hP2₀
  have hr13 := darbouxP1_div_darbouxP3_trajectory hJ hγ h0 ht hP3₀
  rw [hγ0] at hr12 hr13
  change darbouxP1 (γ t) / darbouxP2 (γ t) = ivpParamK2 u * Real.exp (3 * t) at hr12
  change darbouxP1 (γ t) / darbouxP3 (γ t) = ivpParamK3 u * Real.exp t at hr13
  have hk2 : ivpParamK2 u ≠ 0 := div_ne_zero hP1 hP2
  have hk3 : ivpParamK3 u ≠ 0 := div_ne_zero hP1 hP3
  have hk2e : ivpParamK2 u * Real.exp (3 * t) ≠ 0 := mul_ne_zero hk2 (Real.exp_ne_zero _)
  have hk3e : ivpParamK3 u * Real.exp t ≠ 0 := mul_ne_zero hk3 (Real.exp_ne_zero _)
  have hP2_eq : darbouxP2 (γ t) = darbouxP1 (γ t) / (ivpParamK2 u * Real.exp (3 * t)) := by
    rw [div_eq_iff hP2t] at hr12; rw [eq_div_iff hk2e]; linarith
  have hP3_eq : darbouxP3 (γ t) = darbouxP1 (γ t) / (ivpParamK3 u * Real.exp t) := by
    rw [div_eq_iff hP3t] at hr13; rw [eq_div_iff hk3e]; linarith
  have hid : 2 * darbouxP1 (γ t) + 3 * darbouxP3 (γ t) - darbouxP2 (γ t) = -6 := by
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply]; ring
  have hexp3 : Real.exp (3 * t) = Real.exp (2 * t) * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  rw [hP2_eq, hP3_eq] at hid
  have halg_e :
      (darbouxP1 (γ t) * explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t) * Real.exp t =
        (-6 * Real.exp (3 * t) * ivpParamK2 u * ivpParamK3 u) * Real.exp t := by
    field_simp [hk2e, hk3e] at hid
    simp only [explicitSolDenom_apply]
    rw [hexp3] at hid ⊢
    linarith
  have hprod :
      darbouxP1 (γ t) * explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t =
        -6 * Real.exp (3 * t) * ivpParamK2 u * ivpParamK3 u :=
    mul_right_cancel₀ (Real.exp_ne_zero t) halg_e
  intro hD0
  rw [hD0, mul_zero] at hprod
  have hne : -6 * Real.exp (3 * t) * ivpParamK2 u * ivpParamK3 u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) hk2) hk3
  exact hne hprod.symm

/-- **Uniqueness of the closed-form solution for the initial-value problem.** Any integral curve
`γ : ℝ → Fin 3 → ℝ` of `exampleOde` on an order-connected interval `J` (`0 ∈ J`) starting at
`γ 0 = u` (with `P₁(u), P₂(u), P₃(u), P₄(u) ≠ 0`) coincides with `exampleFlow t u` for every
`t ∈ J`. -/
theorem ivp_uniqueness_exampleOde {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J)
    (h0 : (0 : ℝ) ∈ J) {u : Fin 3 → ℝ} (hγ0 : γ 0 = u)
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0)
    (hP3 : darbouxP3 u ≠ 0) (hP4 : darbouxP4 u ≠ 0)
    {t : ℝ} (ht : t ∈ J) :
    γ t = exampleFlow t u := by
  have hDt : explicitSolDenom (ivpParamK2 u) (ivpParamK3 u) t ≠ 0 :=
    explicitSolDenom_ne_zero_of_isIntegralCurveOn hJ hγ h0 hγ0 hP1 hP2 hP3 ht
  have hP2₀ : darbouxP2 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP3₀ : darbouxP3 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP4₀ : darbouxP4 (γ 0) ≠ 0 := by rwa [hγ0]
  have hP2t : darbouxP2 (γ t) ≠ 0 := (darbouxP2_ne_zero_iff_zero hJ hγ h0 ht).mpr hP2₀
  have hP3t : darbouxP3 (γ t) ≠ 0 := (darbouxP3_ne_zero_iff_zero hJ hγ h0 ht).mpr hP3₀
  have hP4t : darbouxP4 (γ t) ≠ 0 := (darbouxP4_ne_zero_iff_zero hJ hγ h0 ht).mpr hP4₀
  have hr12 := darbouxP1_div_darbouxP2_trajectory hJ hγ h0 ht hP2₀
  have hr13 := darbouxP1_div_darbouxP3_trajectory hJ hγ h0 ht hP3₀
  have hr14 := darbouxP1_div_darbouxP4_trajectory hJ hγ h0 ht hP4₀
  rw [hγ0] at hr12 hr13 hr14
  have hk2 : ivpParamK2 u ≠ 0 := div_ne_zero hP1 hP2
  have hk3 : ivpParamK3 u ≠ 0 := div_ne_zero hP1 hP3
  have hk4 : ivpParamK4 u ≠ 0 := div_ne_zero hP1 hP4
  rw [exampleFlow_apply]
  exact eq_explicitSol_of_darboux_ratios hP2t hP3t hP4t hk2 hk3 hk4 hDt hr12 hr13 hr14

end InitialValueProblem

end

end Papers.arxiv_2104_05951
