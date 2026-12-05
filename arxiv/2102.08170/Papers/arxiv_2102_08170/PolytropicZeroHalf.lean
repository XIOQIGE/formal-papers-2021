module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08170.MatterIntegrals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `(k = 0, l = 1/2)` Polytropic Matter Formulas, Regularity, and TOV Conservation

Formalizes the closed-form matter formulas `\eqref{rho1}`–`\eqref{p1}` and tangential pressure for
the massless polytropic ansatz `\Phi(E, L) = (E_0 - E)_+^0 (L - L_0)_+^{1/2}`, proves under
standard Lean axioms that `energyDensity`, `radialPressure`, and `tangentialPressure` agree
identically with these closed-form expressions, establishes global `C¹` differentiability and
derivative continuity of all three matter components across the shell boundary `t = 1`, and proves
the Tolman–Oppenheimer–Volkoff hydrostatic conservation identity `tovConservation`.

## Main declarations

- `polytropicRhoZeroHalf`, `polytropicPressZeroHalf`, `polytropicTangPressZeroHalf`:
  closed-form matter functions `\rho`, `p`, `p_T` for `(k = 0, l = 1 / 2)`.
- `polytropicRhoZeroHalf_nonneg`, `polytropicPressZeroHalf_nonneg`,
  `polytropicTangPressZeroHalf_nonneg`, `polytropicPressZeroHalf_add_two_mul_tang`:
  nonnegativity and algebraic massless trace identity `p + 2 p_T = \rho`.
- `energyDensity_polytropic_zero_half`, `radialPressure_polytropic_zero_half`,
  `tangentialPressure_polytropic_zero_half`: exact evaluation of the phase-space integrals.
- `polytropicRhoZeroHalf_eq_separable`, `polytropicPressZeroHalf_eq_separable`,
  `polytropicTangPressZeroHalf_eq_separable`: separable `(r, t)` representations.
- `differentiableAt_polytropicRhoZeroHalf`, `differentiableAt_polytropicPressZeroHalf`,
  `differentiableAt_polytropicTangPressZeroHalf`, `hasDerivAt_polytropicPressZeroHalf`,
  `deriv_polytropicPressZeroHalf`, `continuousOn_deriv_polytropicZeroHalf`,
  `tov_polytropicZeroHalf`: global `C¹` regularity across `t = 1` and TOV conservation.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2 & 3):
equations `\eqref{rho1}` and `\eqref{p1}`, the remark on continuous differentiability of the
matter components for `(k = 0, l = 1 / 2)`, and TOV hydrostatic conservation.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section PolytropicZeroHalfDefs

/-- Closed-form energy density `ρ(r)` for the massless polytropic ansatz with `k = 0, l = 1 / 2`,
vanishing when `r E₀ e^{-μ(r)} ≤ √L₀`. -/
noncomputable def polytropicRhoZeroHalf (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
  else
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
      ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15)

theorem polytropicRhoZeroHalf_def (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    polytropicRhoZeroHalf E₀ L₀ μ r =
      if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
      else
        let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
        Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
          ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15) := by rfl

/-- Closed-form radial pressure `p(r)` for the massless polytropic ansatz with `k = 0, l = 1 / 2`,
vanishing when `r E₀ e^{-μ(r)} ≤ √L₀`. -/
noncomputable def polytropicPressZeroHalf (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
  else
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 3 *
      ((3 * t ^ 2 + 9 * t + 8) / 60)

theorem polytropicPressZeroHalf_def (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    polytropicPressZeroHalf E₀ L₀ μ r =
      if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
      else
        let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
        Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 3 *
          ((3 * t ^ 2 + 9 * t + 8) / 60) := by rfl

/-- Closed-form tangential pressure `p_T(r)` for the massless polytropic ansatz with
`k = 0, l = 1 / 2`, vanishing when `r E₀ e^{-μ(r)} ≤ √L₀`. -/
noncomputable def polytropicTangPressZeroHalf (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
  else
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
      ((9 * t ^ 3 + 18 * t ^ 2 + 17 * t + 16) / 120)

theorem polytropicTangPressZeroHalf_def (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    polytropicTangPressZeroHalf E₀ L₀ μ r =
      if r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀ then 0
      else
        let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
        Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ 2 *
          ((9 * t ^ 3 + 18 * t ^ 2 + 17 * t + 16) / 120) := by rfl

/-- Vanishing of `polytropicRhoZeroHalf` in the vacuum regime `r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem polytropicRhoZeroHalf_eq_zero_of_le {E₀ L₀ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (h : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    polytropicRhoZeroHalf E₀ L₀ μ r = 0 := by
  rw [polytropicRhoZeroHalf_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Vanishing of `polytropicPressZeroHalf` in the vacuum regime `r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem polytropicPressZeroHalf_eq_zero_of_le {E₀ L₀ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (h : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    polytropicPressZeroHalf E₀ L₀ μ r = 0 := by
  rw [polytropicPressZeroHalf_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Vanishing of `polytropicTangPressZeroHalf` in the vacuum regime `r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem polytropicTangPressZeroHalf_eq_zero_of_le {E₀ L₀ : ℝ} {μ : ℝ → ℝ} {r : ℝ}
    (h : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    polytropicTangPressZeroHalf E₀ L₀ μ r = 0 := by
  rw [polytropicTangPressZeroHalf_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

private theorem ite_polytropic_nonneg {E₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (u : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (m : ℕ) (P : ℝ → ℝ) (hP : ∀ t : ℝ, 1 < t → 0 ≤ P t) :
    0 ≤ if r * E₀ * Real.exp (-u) ≤ Real.sqrt L₀ then (0 : ℝ)
      else
        let t := r * E₀ * Real.exp (-u) / Real.sqrt L₀
        Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ m * P t := by
  split_ifs with h
  · exact le_rfl
  · rcases eq_or_lt_of_le hL₀ with rfl | hL₀_pos
    · rw [zero_div, Real.zero_rpow (by norm_num)]
      simp
    · have ht : 1 < r * E₀ * Real.exp (-u) / Real.sqrt L₀ :=
        (one_lt_div (Real.sqrt_pos.mpr hL₀_pos)).mpr (lt_of_not_ge h)
      have hsub : 0 ≤ r * E₀ * Real.exp (-u) / Real.sqrt L₀ - 1 := sub_nonneg.mpr ht.le
      have hPt : 0 ≤ P (r * E₀ * Real.exp (-u) / Real.sqrt L₀) := hP _ ht
      positivity

/-- Nonnegativity of `polytropicRhoZeroHalf` for `L₀ ≥ 0` and `r ≥ 0`. -/
theorem polytropicRhoZeroHalf_nonneg (E₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ polytropicRhoZeroHalf E₀ L₀ μ r := by
  rw [polytropicRhoZeroHalf_def]
  exact ite_polytropic_nonneg hL₀ (μ r) hr 2 (fun t ↦ (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / 15)
    fun _ _ ↦ by positivity

/-- Nonnegativity of `polytropicPressZeroHalf` for `L₀ ≥ 0` and `r ≥ 0`. -/
theorem polytropicPressZeroHalf_nonneg (E₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ polytropicPressZeroHalf E₀ L₀ μ r := by
  rw [polytropicPressZeroHalf_def]
  exact ite_polytropic_nonneg hL₀ (μ r) hr 3 (fun t ↦ (3 * t ^ 2 + 9 * t + 8) / 60)
    fun _ _ ↦ by positivity

/-- Nonnegativity of `polytropicTangPressZeroHalf` for `L₀ ≥ 0` and `r ≥ 0`. -/
theorem polytropicTangPressZeroHalf_nonneg (E₀ : ℝ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    0 ≤ polytropicTangPressZeroHalf E₀ L₀ μ r := by
  rw [polytropicTangPressZeroHalf_def]
  exact ite_polytropic_nonneg hL₀ (μ r) hr 2
    (fun t ↦ (9 * t ^ 3 + 18 * t ^ 2 + 17 * t + 16) / 120) fun _ _ ↦ by positivity

/-- Algebraic massless trace identity `p + 2 p_T = ρ` for the closed-form `(k = 0, l = 1 / 2)`
matter functions. -/
theorem polytropicPressZeroHalf_add_two_mul_tang (E₀ L₀ : ℝ) (μ : ℝ → ℝ) (r : ℝ) :
    polytropicPressZeroHalf E₀ L₀ μ r + 2 * polytropicTangPressZeroHalf E₀ L₀ μ r =
      polytropicRhoZeroHalf E₀ L₀ μ r := by
  rw [polytropicPressZeroHalf_def, polytropicTangPressZeroHalf_def, polytropicRhoZeroHalf_def]
  split_ifs
  · ring
  · ring

end PolytropicZeroHalfDefs

section PolytropicZeroHalfEval

private theorem rpow_five_div_two_eq {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) :
    (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 / r ^ 5 := by
  have h1 : L₀ ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L₀ ^ ((1 : ℝ) / 2)) 5, ← Real.rpow_mul hL₀.le]
    norm_num
  have h2 : (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 5]
    norm_num
  rw [Real.div_rpow hL₀.le (sq_nonneg r), h1, h2]

private theorem hasDerivAt_poly_rho (s₀ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5 - s₀ ^ 2 * x ^ 3 / 3) (s ^ 4 - s₀ ^ 2 * s ^ 2) s := by
  refine (((hasDerivAt_pow 5 s).div_const 5).sub
    (((hasDerivAt_pow 3 s).const_mul (s₀ ^ 2)).div_const 3)).congr_deriv ?_
  norm_num
  ring

private theorem hasDerivAt_poly_press (s₀ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5 - 2 * s₀ ^ 2 * x ^ 3 / 3 + s₀ ^ 4 * x)
      (s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 + s₀ ^ 4) s := by
  refine ((((hasDerivAt_pow 5 s).div_const 5).sub
    (((hasDerivAt_pow 3 s).const_mul (2 * s₀ ^ 2)).div_const 3)).add
    ((hasDerivAt_id s).const_mul (s₀ ^ 4))).congr_deriv ?_
  norm_num
  ring

private theorem hasDerivAt_poly_tang (s₀ s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 * x ^ 5 / 5 - 2 * s₀ ^ 2 * x ^ 3 / 3 - s₀ ^ 4 * x)
      (3 * s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 - s₀ ^ 4) s := by
  refine (((((hasDerivAt_pow 5 s).const_mul 3).div_const 5).sub
    (((hasDerivAt_pow 3 s).const_mul (2 * s₀ ^ 2)).div_const 3)).sub
    ((hasDerivAt_id s).const_mul (s₀ ^ 4))).congr_deriv ?_
  norm_num
  ring

private theorem phaseSpaceIntegral_zero_half_eval {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r))
    (M W : ℝ → ℝ → ℝ)
    (hM_meas : Measurable (Function.uncurry M))
    (hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
      M (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) = W s (Real.cos θ))
    (hW_cont : Continuous (Function.uncurry W))
    (c : ℝ) (P Q : ℝ → ℝ) (hP_cont : Continuous P)
    (hQP : ∀ s : ℝ, HasDerivAt Q (P s) s)
    (hv : ∀ s : ℝ, 0 < s →
      L₀ = r ^ 2 * (Real.sqrt L₀ / r) ^ 2 →
      0 ≤ 1 - L₀ / (r ^ 2 * s ^ 2) →
      s ^ 2 * (r * s * (1 - L₀ / (r ^ 2 * s ^ 2)) *
        ∫ v in (-1 : ℝ)..1,
          W s (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) * Real.sqrt (1 - v ^ 2)) =
        c * P s) :
    (∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ r w L) L) =
      2 * r ^ 2 * (c * (Q ((Real.sqrt L₀ / r) * (r * E₀ * Real.exp (-μ r) / Real.sqrt L₀)) -
        Q (Real.sqrt L₀ / r))) := by
  have heval := phaseSpaceIntegral_general_eval hL₀ 0 0 μ hr hgt M W hM_meas hMW hW_cont
  norm_num at heval
  rw [heval]
  set s₀ := Real.sqrt L₀ / r
  set B := E₀ * Real.exp (-μ r)
  set t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hs₀_pos : 0 < s₀ := div_pos hsqrtL_pos hr
  have hs₀_lt_B : s₀ < B := by
    rw [div_lt_iff₀ hr]
    calc Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := hgt
      _ = E₀ * Real.exp (-μ r) * r := by ring
  have hB_eq : B = s₀ * t := by
    simp only [s₀, B, t]
    field_simp [hr.ne', hsqrtL_pos.ne']
  have hs02 : L₀ = r ^ 2 * s₀ ^ 2 := by
    simp only [s₀, div_pow, Real.sq_sqrt hL₀.le]
    field_simp [hr.ne']
  have hint_id : ∫ s in s₀..B,
      s ^ 2 * (r * s * (1 - L₀ / (r ^ 2 * s ^ 2)) *
        ∫ v in (-1 : ℝ)..1,
          W s (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) * Real.sqrt (1 - v ^ 2)) =
      c * ∫ s in s₀..B, P s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hs₀_lt_B.le] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
    have ha_nonneg : 0 ≤ 1 - L₀ / (r ^ 2 * s ^ 2) := by
      rw [hs02]
      have hle_s : s₀ ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs.1
      have hrs_pos : 0 < r ^ 2 * s ^ 2 := mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hs_pos)
      rw [sub_nonneg, div_le_one hrs_pos]
      exact mul_le_mul_of_nonneg_left hle_s (sq_nonneg r)
    exact hv s hs_pos hs02 ha_nonneg
  rw [hint_id, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hQP s)
    (hP_cont.intervalIntegrable s₀ B), hB_eq]

/-- Exact energy density evaluation `energyDensity f r = polytropicRhoZeroHalf E₀ L₀ μ r`
for the `(k = 0, l = 1 / 2)` massless polytropic ansatz when `L₀ > 0, r > 0`. -/
theorem energyDensity_polytropic_zero_half {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    energyDensity (fun s w L ↦
      polytropicAnsatz E₀ L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ s w L) L) r =
      polytropicRhoZeroHalf E₀ L₀ μ r := by
  rw [polytropicRhoZeroHalf_def]
  split_ifs with hle
  · exact energyDensity_polytropic_eq_zero (by norm_num) μ hr hle
  · have hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := lt_of_not_ge hle
    set s₀ := Real.sqrt L₀ / r
    have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
    rw [energyDensity_def,
      phaseSpaceIntegral_zero_half_eval hL₀ μ hr hgt
        (fun w L ↦ particleEnergy r w L) (fun s _ ↦ s)
        (measurable_particleEnergy r)
        (fun s θ hs _ ↦ particleEnergy_polar hr.ne' hs.le θ) continuous_fst
        ((Real.pi / 2) * r) (fun s ↦ s ^ 4 - s₀ ^ 2 * s ^ 2)
        (fun x ↦ x ^ 5 / 5 - s₀ ^ 2 * x ^ 3 / 3) (by fun_prop) (hasDerivAt_poly_rho s₀) ?_,
      rpow_five_div_two_eq hL₀ hr]
    · simp only [s₀, div_pow]
      field_simp [hr.ne', hsqrtL_pos.ne']
      ring
    · intro s hs_pos hs02 _
      rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, hs02]
      change s ^ 2 * (r * s * (1 - r ^ 2 * s₀ ^ 2 / (r ^ 2 * s ^ 2)) * (s * (Real.pi / 2))) =
        Real.pi / 2 * r * (s ^ 4 - s₀ ^ 2 * s ^ 2)
      field_simp [hr.ne', hs_pos.ne']

/-- Exact radial pressure evaluation `radialPressure f r = polytropicPressZeroHalf E₀ L₀ μ r`
for the `(k = 0, l = 1 / 2)` massless polytropic ansatz when `L₀ > 0, r > 0`. -/
theorem radialPressure_polytropic_zero_half {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialPressure (fun s w L ↦
      polytropicAnsatz E₀ L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ s w L) L) r =
      polytropicPressZeroHalf E₀ L₀ μ r := by
  rw [polytropicPressZeroHalf_def]
  split_ifs with hle
  · exact radialPressure_polytropic_eq_zero (by norm_num) μ hr hle
  · have hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := lt_of_not_ge hle
    set s₀ := Real.sqrt L₀ / r
    have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
    have hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
        (s * Real.cos θ) ^ 2 / particleEnergy r (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) =
          s * Real.cos θ ^ 2 := by
      intro s θ hs _
      rw [particleEnergy_polar hr.ne' hs.le θ]
      field_simp [hs.ne']
    rw [radialPressure_def,
      phaseSpaceIntegral_zero_half_eval hL₀ μ hr hgt
        (fun w L ↦ w ^ 2 / particleEnergy r w L) (fun s u ↦ s * u ^ 2)
        (measurable_w_sq_div_particleEnergy r) hMW (by fun_prop)
        ((Real.pi / 8) * r) (fun s ↦ s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 + s₀ ^ 4)
        (fun x ↦ x ^ 5 / 5 - 2 * s₀ ^ 2 * x ^ 3 / 3 + s₀ ^ 4 * x)
        (by fun_prop) (hasDerivAt_poly_press s₀) ?_,
      rpow_five_div_two_eq hL₀ hr]
    · simp only [s₀, div_pow]
      field_simp [hr.ne', hsqrtL_pos.ne']
      ring
    · intro s hs_pos hs02 ha_nonneg
      have hsub_v : ∫ v in (-1 : ℝ)..1,
          s * (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) ^ 2 * Real.sqrt (1 - v ^ 2) =
          s * (1 - L₀ / (r ^ 2 * s ^ 2)) * halfIntBetaWeighted 0 := by
        rw [halfIntBetaWeighted_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [pow_zero, mul_one, mul_pow, Real.sq_sqrt ha_nonneg]
        ring
      rw [hsub_v, halfIntBetaWeighted_zero_eq, hs02]
      change s ^ 2 * (r * s * (1 - r ^ 2 * s₀ ^ 2 / (r ^ 2 * s ^ 2)) *
          (s * (1 - r ^ 2 * s₀ ^ 2 / (r ^ 2 * s ^ 2)) * (Real.pi / 8))) =
        Real.pi / 8 * r * (s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 + s₀ ^ 4)
      field_simp [hr.ne', hs_pos.ne']
      ring

/-- Exact tangential pressure evaluation
`tangentialPressure f r = polytropicTangPressZeroHalf E₀ L₀ μ r` for the `(k = 0, l = 1 / 2)`
massless polytropic ansatz when `L₀ > 0, r > 0`. -/
theorem tangentialPressure_polytropic_zero_half {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    tangentialPressure (fun s w L ↦
      polytropicAnsatz E₀ L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ s w L) L) r =
      polytropicTangPressZeroHalf E₀ L₀ μ r := by
  rw [polytropicTangPressZeroHalf_def]
  split_ifs with hle
  · exact tangentialPressure_polytropic_eq_zero (by norm_num) μ hr hle
  · have hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r) := lt_of_not_ge hle
    set s₀ := Real.sqrt L₀ / r
    have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
    have hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
        (r ^ 2 * (s * Real.sin θ) ^ 2) /
          particleEnergy r (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) =
          r ^ 2 * s * (1 - Real.cos θ ^ 2) := by
      intro s θ hs _
      rw [particleEnergy_polar hr.ne' hs.le θ, mul_pow, Real.sin_sq]
      field_simp [hs.ne']
    rw [tangentialPressure_def,
      phaseSpaceIntegral_zero_half_eval hL₀ μ hr hgt
        (fun w L ↦ L / particleEnergy r w L) (fun s u ↦ r ^ 2 * s * (1 - u ^ 2))
        (measurable_snd.div (measurable_particleEnergy r)) hMW (by fun_prop)
        ((Real.pi / 8) * r ^ 3) (fun s ↦ 3 * s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 - s₀ ^ 4)
        (fun x ↦ 3 * x ^ 5 / 5 - 2 * s₀ ^ 2 * x ^ 3 / 3 - s₀ ^ 4 * x)
        (by fun_prop) (hasDerivAt_poly_tang s₀) ?_,
      rpow_five_div_two_eq hL₀ hr]
    · simp only [s₀, div_pow]
      field_simp [hr.ne', hsqrtL_pos.ne']
      ring
    · intro s hs_pos hs02 ha_nonneg
      have hint1 : IntervalIntegrable
          (fun v : ℝ ↦ r ^ 2 * s * Real.sqrt (1 - v ^ 2)) volume (-1) 1 :=
        (by fun_prop :
          Continuous fun v : ℝ ↦ r ^ 2 * s * Real.sqrt (1 - v ^ 2)).intervalIntegrable (-1) 1
      have hint2 : IntervalIntegrable
          (fun v : ℝ ↦ r ^ 2 * s * (1 - L₀ / (r ^ 2 * s ^ 2)) *
            (v ^ 2 * Real.sqrt (1 - v ^ 2))) volume (-1) 1 :=
        (by fun_prop : Continuous fun v : ℝ ↦ r ^ 2 * s * (1 - L₀ / (r ^ 2 * s ^ 2)) *
          (v ^ 2 * Real.sqrt (1 - v ^ 2))).intervalIntegrable (-1) 1
      have hsub_v : ∫ v in (-1 : ℝ)..1,
          r ^ 2 * s * (1 - (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) ^ 2) *
            Real.sqrt (1 - v ^ 2) =
          r ^ 2 * s * (halfIntBeta 0 - (1 - L₀ / (r ^ 2 * s ^ 2)) * halfIntBetaWeighted 0) := by
        have hcongr : ∫ v in (-1 : ℝ)..1,
            r ^ 2 * s * (1 - (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) ^ 2) *
              Real.sqrt (1 - v ^ 2) =
            ∫ v in (-1 : ℝ)..1,
              (r ^ 2 * s * Real.sqrt (1 - v ^ 2) -
                r ^ 2 * s * (1 - L₀ / (r ^ 2 * s ^ 2)) * (v ^ 2 * Real.sqrt (1 - v ^ 2))) := by
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt ha_nonneg]
          ring
        rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          halfIntBeta_def, halfIntBetaWeighted_def]
        simp only [pow_zero, one_mul, mul_one]
        ring
      rw [hsub_v, halfIntBeta_zero_eq, halfIntBetaWeighted_zero_eq, hs02]
      change s ^ 2 * (r * s * (1 - r ^ 2 * s₀ ^ 2 / (r ^ 2 * s ^ 2)) *
          (r ^ 2 * s * (Real.pi / 2 -
            (1 - r ^ 2 * s₀ ^ 2 / (r ^ 2 * s ^ 2)) * (Real.pi / 8)))) =
        Real.pi / 8 * r ^ 3 * (3 * s ^ 4 - 2 * s₀ ^ 2 * s ^ 2 - s₀ ^ 4)
      field_simp [hr.ne', hs_pos.ne']
      ring

end PolytropicZeroHalfEval

section RegularityAndTOV

private theorem hasDerivAt_max_sub_one_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max (y - 1) 0) ^ 2) (2 * max (x - 1) 0) x := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hval : 2 * max (x - 1) 0 = 0 := by simp [max_eq_right (by linarith : x - 1 ≤ 0)]
    rw [hval]
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [max_eq_right (by linarith : y - 1 ≤ 0)]
  · rw [hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun y : ℝ ↦ ‖y - 1‖) (𝓝 1) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := (1 : ℝ)))).norm).tendsto (1 : ℝ)
    refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_) hlim
    simp only [sub_self, max_self, zero_pow (by positivity : 2 ≠ 0), mul_zero, smul_zero,
      sub_zero, Real.norm_eq_abs, abs_pow]
    by_cases hy : y - 1 ≤ 0
    · rw [max_eq_right hy, abs_zero, zero_pow (by positivity : 2 ≠ 0), mul_zero]
      exact abs_nonneg _
    · replace hy : 0 < y - 1 := not_le.mp hy
      rw [max_eq_left hy.le, sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr hy.ne')]
  · have hd : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      convert h1.mul h1 using 1
      · ext y
        simp only [Pi.mul_apply]
        ring
      · ring
    rw [max_eq_left (by linarith : 0 ≤ x - 1)]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [max_eq_left (by linarith : 0 ≤ y - 1)]

private theorem max_sub_one_cube_eq (y : ℝ) :
    (max (y - 1) 0) ^ 3 = (max (y - 1) 0) ^ 2 * (y - 1) := by
  rcases le_or_gt y 1 with hy | hy
  · simp [max_eq_right (sub_nonpos.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hy.le)]
    ring

private theorem hasDerivAt_max_sub_one_cube (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max (y - 1) 0) ^ 3) (3 * (max (x - 1) 0) ^ 2) x := by
  simp_rw [max_sub_one_cube_eq]
  have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  refine ((hasDerivAt_max_sub_one_sq x).mul h1).congr_deriv ?_
  rcases le_or_gt x 1 with hx | hx
  · simp [max_eq_right (sub_nonpos.mpr hx)]
  · rw [max_eq_left (sub_nonneg.mpr hx.le)]
    ring

private theorem separable_prefactor {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    (u : ℝ) {r : ℝ} (hr : 0 < r) :
    let t := r * E₀ * Real.exp (-u) / Real.sqrt L₀
    r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = r * E₀ ^ 5 * Real.exp (-5 * u) / t ^ 5 := by
  intro t
  rw [rpow_five_div_two_eq hL₀ hr]
  have hexp5 : Real.exp (-u) ^ 5 = Real.exp (-5 * u) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  simp only [t, div_pow, mul_pow, hexp5]
  field_simp [hr.ne', hE₀.ne', hsqrtL_pos.ne']

private theorem ite_eq_separable {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    (u : ℝ) {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : m ≠ 0) (P : ℝ → ℝ) :
    let t := r * E₀ * Real.exp (-u) / Real.sqrt L₀
    (if r * E₀ * Real.exp (-u) ≤ Real.sqrt L₀ then (0 : ℝ)
     else Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (t - 1) ^ m * P t) =
      Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * u) *
        ((max (t - 1) 0) ^ m * (P t / t ^ 5)) := by
  intro t
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have ht_le : r * E₀ * Real.exp (-u) ≤ Real.sqrt L₀ ↔ t ≤ 1 := (div_le_one hsqrtL_pos).symm
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr (ht_le.mp h)), zero_pow hm, zero_mul, mul_zero]
  · have ht1 : 1 < t := lt_of_not_ge (mt ht_le.mpr h)
    rw [max_eq_left (sub_nonneg.mpr ht1.le), mul_assoc (Real.pi ^ 2) r,
      separable_prefactor hE₀ hL₀ u hr]
    ring

/-- Separable `(r, t)` expression for `polytropicRhoZeroHalf` valid everywhere for
`E₀ > 0, L₀ > 0, r > 0`. -/
theorem polytropicRhoZeroHalf_eq_separable {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    polytropicRhoZeroHalf E₀ L₀ μ r =
      Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * μ r) *
        ((max (t - 1) 0) ^ 2 * ((3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) / (15 * t ^ 5))) := by
  intro t
  rw [polytropicRhoZeroHalf_def,
    ite_eq_separable hE₀ hL₀ (μ r) hr 2 (by positivity)
      (fun y ↦ (3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2) / 15)]
  ring

/-- Separable `(r, t)` expression for `polytropicPressZeroHalf` valid everywhere for
`E₀ > 0, L₀ > 0, r > 0`. -/
theorem polytropicPressZeroHalf_eq_separable {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    polytropicPressZeroHalf E₀ L₀ μ r =
      Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * μ r) *
        ((max (t - 1) 0) ^ 3 * ((3 * t ^ 2 + 9 * t + 8) / (60 * t ^ 5))) := by
  intro t
  rw [polytropicPressZeroHalf_def,
    ite_eq_separable hE₀ hL₀ (μ r) hr 3 (by positivity)
      (fun y ↦ (3 * y ^ 2 + 9 * y + 8) / 60)]
  ring

/-- Separable `(r, t)` expression for `polytropicTangPressZeroHalf` valid everywhere for
`E₀ > 0, L₀ > 0, r > 0`. -/
theorem polytropicTangPressZeroHalf_eq_separable {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    polytropicTangPressZeroHalf E₀ L₀ μ r =
      Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * μ r) *
        ((max (t - 1) 0) ^ 2 * ((9 * t ^ 3 + 18 * t ^ 2 + 17 * t + 16) / (120 * t ^ 5))) := by
  intro t
  rw [polytropicTangPressZeroHalf_def,
    ite_eq_separable hE₀ hL₀ (μ r) hr 2 (by positivity)
      (fun y ↦ (9 * y ^ 3 + 18 * y ^ 2 + 17 * y + 16) / 120)]
  ring

private theorem hasDerivAt_separable_matter {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ M g : ℝ → ℝ} {g' : ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r)
    (hM : ∀ {s : ℝ}, 0 < s →
      M s = Real.pi ^ 2 * E₀ ^ 5 * s * Real.exp (-5 * μ s) *
        g (s * E₀ * Real.exp (-μ s) / Real.sqrt L₀))
    (hg : HasDerivAt g g' (r * E₀ * Real.exp (-μ r) / Real.sqrt L₀)) :
    let t := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
    HasDerivAt M
      ((Real.pi ^ 2 * E₀ ^ 5 * Real.exp (-5 * μ r) +
          Real.pi ^ 2 * E₀ ^ 5 * r * (Real.exp (-5 * μ r) * (-5 * deriv μ r))) * g t +
        Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * μ r) *
          (g' * (t * (1 / r - deriv μ r)))) r := by
  intro t
  let τ : ℝ → ℝ := fun s ↦ s * E₀ * Real.exp (-μ s) / Real.sqrt L₀
  let F : ℝ → ℝ := fun s ↦ Real.pi ^ 2 * E₀ ^ 5 * s * Real.exp (-5 * μ s) * g (τ s)
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hτ_deriv : HasDerivAt τ (t * (1 / r - deriv μ r)) r := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-μ s)) (Real.exp (-μ r) * (-deriv μ r)) r := by
      simpa [Function.comp_def, mul_comm] using hμ.hasDerivAt.neg.exp
    have hmul : HasDerivAt (fun s ↦ s * E₀ * Real.exp (-μ s))
        (E₀ * Real.exp (-μ r) + r * E₀ * (Real.exp (-μ r) * (-deriv μ r))) r :=
      (((hasDerivAt_id r).mul_const E₀).congr_deriv (by simp)).mul hexp
    refine (hmul.div_const (Real.sqrt L₀)).congr_deriv ?_
    simp only [t]
    field_simp [hr.ne', hsqrtL_pos.ne']
    ring
  have hg_comp : HasDerivAt (fun s ↦ g (τ s)) (g' * (t * (1 / r - deriv μ r))) r :=
    hg.comp r hτ_deriv
  have hexp5 : HasDerivAt (fun s ↦ Real.exp (-5 * μ s))
      (Real.exp (-5 * μ r) * (-5 * deriv μ r)) r := by
    simpa [Function.comp_def, mul_comm] using (hμ.hasDerivAt.const_mul (-5)).exp
  have hpre : HasDerivAt (fun s ↦ Real.pi ^ 2 * E₀ ^ 5 * s * Real.exp (-5 * μ s))
      (Real.pi ^ 2 * E₀ ^ 5 * Real.exp (-5 * μ r) +
        Real.pi ^ 2 * E₀ ^ 5 * r * (Real.exp (-5 * μ r) * (-5 * deriv μ r))) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi ^ 2 * E₀ ^ 5 * s) (Real.pi ^ 2 * E₀ ^ 5) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi ^ 2 * E₀ ^ 5)
    exact h1.mul hexp5
  have hF_eq : M =ᶠ[𝓝 r] F := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact hM hs
  exact (hpre.mul hg_comp).congr_of_eventuallyEq hF_eq

private theorem hasDerivAt_max_sq_mul_cubic_div_pow5 (a b c d : ℝ) {k t : ℝ} (hk : 0 < k)
    (ht : 0 < t) :
    HasDerivAt
      (fun y : ℝ ↦ (max (y - 1) 0) ^ 2 * ((a * y ^ 3 + b * y ^ 2 + c * y + d) / (k * y ^ 5)))
      (2 * max (t - 1) 0 * ((a * t ^ 3 + b * t ^ 2 + c * t + d) / (k * t ^ 5)) +
        (max (t - 1) 0) ^ 2 *
          ((-2 * a * t ^ 3 - 3 * b * t ^ 2 - 4 * c * t - 5 * d) / (k * t ^ 6))) t := by
  have hnum : HasDerivAt (fun y : ℝ ↦ a * y ^ 3 + b * y ^ 2 + c * y + d)
      (3 * a * t ^ 2 + 2 * b * t + c) t := by
    refine (((((hasDerivAt_pow 3 t).const_mul a).add
      ((hasDerivAt_pow 2 t).const_mul b)).add
      ((hasDerivAt_id t).const_mul c)).add_const d).congr_deriv ?_
    norm_num
    ring
  have hden : HasDerivAt (fun y : ℝ ↦ k * y ^ 5) (5 * k * t ^ 4) t := by
    refine ((hasDerivAt_pow 5 t).const_mul k).congr_deriv ?_
    norm_num
    ring
  have hrat : HasDerivAt (fun y : ℝ ↦ (a * y ^ 3 + b * y ^ 2 + c * y + d) / (k * y ^ 5))
      ((-2 * a * t ^ 3 - 3 * b * t ^ 2 - 4 * c * t - 5 * d) / (k * t ^ 6)) t := by
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hk.ne', ht.ne']
    ring
  exact (hasDerivAt_max_sub_one_sq t).mul hrat

private theorem hasDerivAt_gp {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun y : ℝ ↦ (max (y - 1) 0) ^ 3 * ((3 * y ^ 2 + 9 * y + 8) / (60 * y ^ 5)))
      ((max (t - 1) 0) ^ 2 * ((t + 2) / (3 * t ^ 6))) t := by
  let q : ℝ → ℝ := fun y ↦ (3 * y ^ 2 + 9 * y + 8) / (60 * y ^ 5)
  let q' : ℝ → ℝ := fun y ↦ (-9 * y ^ 2 - 36 * y - 40) / (60 * y ^ 6)
  have hq : HasDerivAt q (q' t) t := by
    have hnum : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 + 9 * y + 8) (6 * t + 9) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul 3).add ((hasDerivAt_id t).const_mul 9)).add_const
        8).congr_deriv ?_
      norm_num
      ring
    have hden : HasDerivAt (fun y : ℝ ↦ 60 * y ^ 5) (300 * t ^ 4) t := by
      refine ((hasDerivAt_pow 5 t).const_mul 60).congr_deriv ?_
      norm_num
      ring
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    simp only [q']
    field_simp [ht.ne']
    ring
  refine ((hasDerivAt_max_sub_one_cube t).mul hq).congr_deriv ?_
  have hmax : (max (t - 1) 0) ^ 3 = (max (t - 1) 0) ^ 2 * max (t - 1) 0 := by ring
  rw [hmax]
  rcases le_or_gt t 1 with ht1 | ht1
  · simp [max_eq_right (sub_nonpos.mpr ht1)]
  · rw [max_eq_left (sub_nonneg.mpr ht1.le)]
    simp only [q, q']
    field_simp [ht.ne']
    ring

/-- Differentiability of the `(k = 0, l = 1 / 2)` energy density `polytropicRhoZeroHalf` across
all `r > 0` (including the shell boundary `t = 1`) wherever `μ` is differentiable. -/
theorem differentiableAt_polytropicRhoZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    DifferentiableAt ℝ (polytropicRhoZeroHalf E₀ L₀ μ) r := by
  have ht_pos : 0 < r * E₀ * Real.exp (-μ r) / Real.sqrt L₀ := by positivity
  exact (hasDerivAt_separable_matter hL₀ hr hμ
    (fun hs ↦ polytropicRhoZeroHalf_eq_separable hE₀ hL₀ μ hs)
    (hasDerivAt_max_sq_mul_cubic_div_pow5 3 6 4 2 (by norm_num : (0 : ℝ) < 15)
      ht_pos)).differentiableAt

/-- Differentiability of the `(k = 0, l = 1 / 2)` tangential pressure
`polytropicTangPressZeroHalf` across all `r > 0` (including the shell boundary `t = 1`)
wherever `μ` is differentiable. -/
theorem differentiableAt_polytropicTangPressZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    DifferentiableAt ℝ (polytropicTangPressZeroHalf E₀ L₀ μ) r := by
  have ht_pos : 0 < r * E₀ * Real.exp (-μ r) / Real.sqrt L₀ := by positivity
  exact (hasDerivAt_separable_matter hL₀ hr hμ
    (fun hs ↦ polytropicTangPressZeroHalf_eq_separable hE₀ hL₀ μ hs)
    (hasDerivAt_max_sq_mul_cubic_div_pow5 9 18 17 16 (by norm_num : (0 : ℝ) < 120)
      ht_pos)).differentiableAt

/-- Global derivative and Tolman–Oppenheimer–Volkoff conservation law for `(k = 0, l = 1 / 2)`:
at any radius `r > 0` where `μ` is differentiable, `r ↦ polytropicPressZeroHalf E₀ L₀ μ r` is
differentiable across `t = 1` and satisfies
`p'(r) + (2 / r)(p(r) - p_T(r)) + μ'(r)(ρ(r) + p(r)) = 0`. -/
theorem hasDerivAt_and_tov_polytropicZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    ∃ p' : ℝ,
      HasDerivAt (polytropicPressZeroHalf E₀ L₀ μ) p' r ∧
        p' + (2 / r) * (polytropicPressZeroHalf E₀ L₀ μ r -
          polytropicTangPressZeroHalf E₀ L₀ μ r) +
          deriv μ r * (polytropicRhoZeroHalf E₀ L₀ μ r +
            polytropicPressZeroHalf E₀ L₀ μ r) = 0 := by
  have ht_pos : 0 < r * E₀ * Real.exp (-μ r) / Real.sqrt L₀ := by positivity
  have hp_deriv := hasDerivAt_separable_matter hL₀ hr hμ
    (fun hs ↦ polytropicPressZeroHalf_eq_separable hE₀ hL₀ μ hs) (hasDerivAt_gp ht_pos)
  refine ⟨_, hp_deriv, ?_⟩
  rw [polytropicPressZeroHalf_eq_separable hE₀ hL₀ μ hr,
    polytropicTangPressZeroHalf_eq_separable hE₀ hL₀ μ hr,
    polytropicRhoZeroHalf_eq_separable hE₀ hL₀ μ hr]
  set τ := r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
  have hτ_ne : τ ≠ 0 := ht_pos.ne'
  rw [max_sub_one_cube_eq τ]
  field_simp [hr.ne', hτ_ne]
  ring

/-- Explicit radial derivative of `polytropicPressZeroHalf` expressed via the TOV hydrostatic
identity across all `r > 0` (including the shell boundary `t = 1`). -/
theorem hasDerivAt_polytropicPressZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    HasDerivAt (polytropicPressZeroHalf E₀ L₀ μ)
      (-(2 / r) * (polytropicPressZeroHalf E₀ L₀ μ r - polytropicTangPressZeroHalf E₀ L₀ μ r) -
        deriv μ r * (polytropicRhoZeroHalf E₀ L₀ μ r + polytropicPressZeroHalf E₀ L₀ μ r)) r := by
  obtain ⟨p', hp', htov⟩ := hasDerivAt_and_tov_polytropicZeroHalf hE₀ hL₀ hr hμ
  exact hp'.congr_deriv (by linarith)

/-- Explicit formula for `deriv (polytropicPressZeroHalf E₀ L₀ μ) r` when
`E₀ > 0, L₀ > 0, r > 0`. -/
theorem deriv_polytropicPressZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    deriv (polytropicPressZeroHalf E₀ L₀ μ) r =
      -(2 / r) * (polytropicPressZeroHalf E₀ L₀ μ r - polytropicTangPressZeroHalf E₀ L₀ μ r) -
        deriv μ r * (polytropicRhoZeroHalf E₀ L₀ μ r + polytropicPressZeroHalf E₀ L₀ μ r) :=
  (hasDerivAt_polytropicPressZeroHalf hE₀ hL₀ hr hμ).deriv

/-- Differentiability of `polytropicPressZeroHalf` across all `r > 0` (including `t = 1`)
wherever `μ` is differentiable. -/
theorem differentiableAt_polytropicPressZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    DifferentiableAt ℝ (polytropicPressZeroHalf E₀ L₀ μ) r :=
  (hasDerivAt_polytropicPressZeroHalf hE₀ hL₀ hr hμ).differentiableAt

/-- Tolman–Oppenheimer–Volkoff hydrostatic conservation identity `tovConservation` for the
closed-form `(k = 0, l = 1 / 2)` matter functions across all `r > 0`. -/
theorem tov_polytropicZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hμ : DifferentiableAt ℝ μ r) :
    tovConservation μ (polytropicRhoZeroHalf E₀ L₀ μ)
      (polytropicPressZeroHalf E₀ L₀ μ) (polytropicTangPressZeroHalf E₀ L₀ μ) r := by
  obtain ⟨p', hp', htov⟩ := hasDerivAt_and_tov_polytropicZeroHalf hE₀ hL₀ hr hμ
  rw [tovConservation_iff, hp'.deriv]
  exact htov

private theorem continuousOn_deriv_separable_matter {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ M g g' : ℝ → ℝ} {U : Set ℝ} (hU : U ⊆ Set.Ioi 0)
    (hμ_diff : ∀ r ∈ U, DifferentiableAt ℝ μ r) (hμ'_cont : ContinuousOn (deriv μ) U)
    (hM : ∀ {s : ℝ}, 0 < s →
      M s = Real.pi ^ 2 * E₀ ^ 5 * s * Real.exp (-5 * μ s) *
        g (s * E₀ * Real.exp (-μ s) / Real.sqrt L₀))
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg'_cont : ContinuousOn g' (Set.Ioi 0))
    (hg_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt g (g' t) t) :
    ContinuousOn (deriv M) U := by
  have hμ_cont : ContinuousOn μ U := fun r hr ↦ (hμ_diff r hr).continuousAt.continuousWithinAt
  have hr_ne : ∀ r ∈ U, r ≠ 0 := fun r hr ↦ (hU hr).ne'
  let τ : ℝ → ℝ := fun r ↦ r * E₀ * Real.exp (-μ r) / Real.sqrt L₀
  have hτ_cont : ContinuousOn τ U :=
    (((continuousOn_id.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hμ_cont.neg)).div_const _)
  have hτ_maps : Set.MapsTo τ U (Set.Ioi 0) := fun r hr ↦ by
    have hr_pos : 0 < r := hU hr
    exact div_pos (mul_pos (mul_pos hr_pos hE₀) (Real.exp_pos _)) (Real.sqrt_pos.mpr hL₀)
  have hexp5_cont : ContinuousOn (fun r ↦ Real.exp (-5 * μ r)) U :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hμ_cont)
  have hinv_cont : ContinuousOn (fun r : ℝ ↦ 1 / r) U :=
    continuousOn_const.div continuousOn_id hr_ne
  have hformula_cont : ContinuousOn
      (fun r ↦
        (Real.pi ^ 2 * E₀ ^ 5 * Real.exp (-5 * μ r) +
            Real.pi ^ 2 * E₀ ^ 5 * r * (Real.exp (-5 * μ r) * (-5 * deriv μ r))) * g (τ r) +
          Real.pi ^ 2 * E₀ ^ 5 * r * Real.exp (-5 * μ r) *
            (g' (τ r) * (τ r * (1 / r - deriv μ r)))) U :=
    (((continuousOn_const.mul hexp5_cont).add
        ((continuousOn_const.mul continuousOn_id).mul
          (hexp5_cont.mul (continuousOn_const.mul hμ'_cont)))).mul
      (hg_cont.comp hτ_cont hτ_maps)).add
      (((continuousOn_const.mul continuousOn_id).mul hexp5_cont).mul
        ((hg'_cont.comp hτ_cont hτ_maps).mul (hτ_cont.mul (hinv_cont.sub hμ'_cont))))
  refine hformula_cont.congr fun r hr ↦ ?_
  have hr_pos : 0 < r := hU hr
  have hτ_pos : 0 < τ r := hτ_maps hr
  exact (hasDerivAt_separable_matter hL₀ hr_pos (hμ_diff r hr) hM (hg_deriv hτ_pos)).deriv

/-- Continuous differentiability (`C¹` derivative continuity) of `polytropicRhoZeroHalf`,
`polytropicPressZeroHalf`, and `polytropicTangPressZeroHalf` on any subset `U ⊆ (0, ∞)` where `μ`
is differentiable with continuous derivative `deriv μ`. -/
theorem continuousOn_deriv_polytropicZeroHalf {E₀ L₀ : ℝ} (hE₀ : 0 < E₀) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {U : Set ℝ} (hU : U ⊆ Set.Ioi 0)
    (hμ_diff : ∀ r ∈ U, DifferentiableAt ℝ μ r) (hμ'_cont : ContinuousOn (deriv μ) U) :
    ContinuousOn (deriv (polytropicRhoZeroHalf E₀ L₀ μ)) U ∧
      ContinuousOn (deriv (polytropicPressZeroHalf E₀ L₀ μ)) U ∧
      ContinuousOn (deriv (polytropicTangPressZeroHalf E₀ L₀ μ)) U := by
  have hrat_cont : ∀ (a b c d k : ℝ), 0 < k →
      ContinuousOn
        (fun y : ℝ ↦ (max (y - 1) 0) ^ 2 * ((a * y ^ 3 + b * y ^ 2 + c * y + d) / (k * y ^ 5)))
        (Set.Ioi 0) ∧
      ContinuousOn
        (fun y : ℝ ↦
          2 * max (y - 1) 0 * ((a * y ^ 3 + b * y ^ 2 + c * y + d) / (k * y ^ 5)) +
            (max (y - 1) 0) ^ 2 *
              ((-2 * a * y ^ 3 - 3 * b * y ^ 2 - 4 * c * y - 5 * d) / (k * y ^ 6)))
        (Set.Ioi 0) := by
    intro a b c d k hk
    have hmax1 : Continuous (fun y : ℝ ↦ max (y - 1) 0) := by fun_prop
    have hmax2 : Continuous (fun y : ℝ ↦ (max (y - 1) 0) ^ 2) := by fun_prop
    have hp1 : Continuous (fun y : ℝ ↦ a * y ^ 3 + b * y ^ 2 + c * y + d) := by fun_prop
    have hp2 : Continuous (fun y : ℝ ↦ -2 * a * y ^ 3 - 3 * b * y ^ 2 - 4 * c * y - 5 * d) := by
      fun_prop
    have hd5 : Continuous (fun y : ℝ ↦ k * y ^ 5) := by fun_prop
    have hd6 : Continuous (fun y : ℝ ↦ k * y ^ 6) := by fun_prop
    refine ⟨(hmax2.continuousOn).mul (hp1.continuousOn.div hd5.continuousOn fun y hy ↦ ?_),
      ((continuous_const.mul hmax1).continuousOn.mul
        (hp1.continuousOn.div hd5.continuousOn fun y hy ↦ ?_)).add
        (hmax2.continuousOn.mul (hp2.continuousOn.div hd6.continuousOn fun y hy ↦ ?_))⟩
    · exact mul_ne_zero hk.ne' (pow_ne_zero 5 hy.out.ne')
    · exact mul_ne_zero hk.ne' (pow_ne_zero 5 hy.out.ne')
    · exact mul_ne_zero hk.ne' (pow_ne_zero 6 hy.out.ne')
  obtain ⟨hg_rho, hg'_rho⟩ := hrat_cont 3 6 4 2 15 (by norm_num)
  obtain ⟨hg_tang, hg'_tang⟩ := hrat_cont 9 18 17 16 120 (by norm_num)
  have hrho := continuousOn_deriv_separable_matter hE₀ hL₀ hU hμ_diff hμ'_cont
    (fun hs ↦ polytropicRhoZeroHalf_eq_separable hE₀ hL₀ μ hs) hg_rho hg'_rho
    (fun ht ↦ hasDerivAt_max_sq_mul_cubic_div_pow5 3 6 4 2 (by norm_num) ht)
  have htang := continuousOn_deriv_separable_matter hE₀ hL₀ hU hμ_diff hμ'_cont
    (fun hs ↦ polytropicTangPressZeroHalf_eq_separable hE₀ hL₀ μ hs) hg_tang hg'_tang
    (fun ht ↦ hasDerivAt_max_sq_mul_cubic_div_pow5 9 18 17 16 (by norm_num) ht)
  have hpress : ContinuousOn (deriv (polytropicPressZeroHalf E₀ L₀ μ)) U := by
    have hp_cont : ContinuousOn (polytropicPressZeroHalf E₀ L₀ μ) U := fun r hr ↦
      (differentiableAt_polytropicPressZeroHalf hE₀ hL₀ (hU hr)
        (hμ_diff r hr)).continuousAt.continuousWithinAt
    have hρ_cont : ContinuousOn (polytropicRhoZeroHalf E₀ L₀ μ) U := fun r hr ↦
      (differentiableAt_polytropicRhoZeroHalf hE₀ hL₀ (hU hr)
        (hμ_diff r hr)).continuousAt.continuousWithinAt
    have hpT_cont : ContinuousOn (polytropicTangPressZeroHalf E₀ L₀ μ) U := fun r hr ↦
      (differentiableAt_polytropicTangPressZeroHalf hE₀ hL₀ (hU hr)
        (hμ_diff r hr)).continuousAt.continuousWithinAt
    have h2r : ContinuousOn (fun r : ℝ ↦ -(2 / r)) U :=
      (continuousOn_const.div continuousOn_id fun r hr ↦ (hU hr).ne').neg
    refine ((h2r.mul (hp_cont.sub hpT_cont)).sub
      (hμ'_cont.mul (hρ_cont.add hp_cont))).congr fun r hr ↦ ?_
    exact deriv_polytropicPressZeroHalf hE₀ hL₀ (hU hr) (hμ_diff r hr)
  exact ⟨hrho, hpress, htang⟩

end RegularityAndTOV

end Papers.arxiv_2102_08170
