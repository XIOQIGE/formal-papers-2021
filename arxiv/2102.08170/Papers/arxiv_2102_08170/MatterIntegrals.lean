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

public import Papers.arxiv_2102_08170.System

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semicircular Beta Integrals, Polar Reduction, and Vacuum Vanishing of Matter Integrals

Evaluates semicircular and half-integer beta integrals, performs the polar-coordinate reduction of
two-dimensional `(w, L)` massless Vlasov moment integrals for the polytropic ansatz
`\Phi(E, L) = (E_0 - E)_+^k (L - L_0)_+^l`, and proves the vanishing of `\rho(r)`, `p(r)`, and
`p_T(r)` in the vacuum regime `r E_0 e^{-\mu(r)} \le \sqrt{L_0}` under standard Lean axioms.

## Main declarations

- `integral_sqrt_one_sub_sq`, `halfIntBeta`, `halfIntBetaWeighted`, `halfIntBeta_pos`,
  `halfIntBeta_zero_eq`, `halfIntBetaWeighted_zero_eq`: semicircular and half-integer beta
  integrals.
- `phaseSpaceIntegral_eq_polar`, `phaseSpaceIntegral_general_eval`: polar-coordinate reduction of
  massless Vlasov phase-space moment integrals.
- `energyDensity_polytropic_eq_zero`, `radialPressure_polytropic_eq_zero`,
  `tangentialPressure_polytropic_eq_zero`: vanishing of macroscopic matter quantities for
  `r E₀ e^{-μ(r)} ≤ √L₀`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 3):
polar-coordinate change of variables `(w, L) ↦ (s, θ)` and vacuum-region support cutoff
`r E₀ e^{-μ(r)} ≤ √L₀` preceding Eqs. (14)–(17).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section PolarReduction

/-- Exact semicircular integral `∫_{-1}^1 √(1 - v²) dv = π / 2`. -/
theorem integral_sqrt_one_sub_sq :
    ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun v ↦ (v * Real.sqrt (1 - v ^ 2) + Real.arcsin v) / 2
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) := by fun_prop
  have hderiv : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (Real.sqrt (1 - v ^ 2)) v := by
    intro v hv
    have hv1 : v ≠ -1 := hv.1.ne'
    have hv2 : v ≠ 1 := hv.2.ne
    have hrad : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hrad
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        ((0 - 2 * v) / (2 * Real.sqrt (1 - v ^ 2))) v := by
      simpa [pow_one] using ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)).sqrt hrad.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - v ^ 2) + v * ((0 - 2 * v) / (2 * Real.sqrt (1 - v ^ 2)))) v :=
      (hasDerivAt_id v).mul h1
    have h3 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - v ^ 2)) v :=
      Real.hasDerivAt_arcsin hv1 hv2
    refine ((h2.add h3).div_const 2).congr_deriv ?_
    have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hrad.le
    field_simp [hsqrt_pos.ne']
    linarith
  have hint : IntervalIntegrable (fun v : ℝ ↦ Real.sqrt (1 - v ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦ Real.sqrt (1 - v ^ 2)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  simp only [F, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_add, Real.arcsin_one,
    neg_sq, Real.arcsin_neg]
  ring

/-- Semicircular half-integer beta integral `∫_{-1}^1 (1 - v²)^j √(1 - v²) dv`. -/
noncomputable def halfIntBeta (j : ℕ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)

theorem halfIntBeta_def (j : ℕ) :
    halfIntBeta j = ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by rfl

/-- Weighted semicircular half-integer beta integral `∫_{-1}^1 v² (1 - v²)^j √(1 - v²) dv`. -/
noncomputable def halfIntBetaWeighted (j : ℕ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)

theorem halfIntBetaWeighted_def (j : ℕ) :
    halfIntBetaWeighted j =
      ∫ v in (-1 : ℝ)..1, v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by rfl

private theorem halfIntBeta_recurrence (j : ℕ) :
    halfIntBeta (j + 1) = (2 * (j : ℝ) + 3) * halfIntBetaWeighted j := by
  let G : ℝ → ℝ := fun v ↦ v * (1 - v ^ 2) ^ (j + 1) * Real.sqrt (1 - v ^ 2)
  have hcont : ContinuousOn G (Icc (-1 : ℝ) 1) := by fun_prop
  have hderiv : ∀ v ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt G ((1 - v ^ 2) ^ (j + 1) * Real.sqrt (1 - v ^ 2) -
        (2 * (j : ℝ) + 3) * (v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2))) v := by
    intro v hv
    have hrad : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hrad
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (1 - v ^ 2) ^ j * (0 - 2 * v)) v := by
      refine (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)).pow (j + 1)).congr_deriv ?_
      norm_num
    have hprod1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2) ^ (j + 1))
        (1 * (1 - v ^ 2) ^ (j + 1) +
          v * (((j + 1 : ℕ) : ℝ) * (1 - v ^ 2) ^ j * (0 - 2 * v))) v :=
      (hasDerivAt_id v).mul hpow
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        ((0 - 2 * v) / (2 * Real.sqrt (1 - v ^ 2))) v := by
      simpa [pow_one] using ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)).sqrt hrad.ne'
    refine (hprod1.mul hsqrt).congr_deriv ?_
    have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hrad.le
    push_cast
    field_simp [hsqrt_pos.ne']
    rw [hsq]
    ring
  have hint1 : IntervalIntegrable
      (fun v : ℝ ↦ (1 - v ^ 2) ^ (j + 1) * Real.sqrt (1 - v ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦
      (1 - v ^ 2) ^ (j + 1) * Real.sqrt (1 - v ^ 2)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun v : ℝ ↦ (2 * (j : ℝ) + 3) * (v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)))
      volume (-1) 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦
      (2 * (j : ℝ) + 3) * (v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2))).intervalIntegrable
      (-1) 1
  have hzero : ∫ v in (-1 : ℝ)..1, ((1 - v ^ 2) ^ (j + 1) * Real.sqrt (1 - v ^ 2) -
      (2 * (j : ℝ) + 3) * (v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
      (hint1.sub hint2)]
    simp [G]
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hzero
  exact sub_eq_zero.mp hzero

private theorem halfIntBeta_step (j : ℕ) :
    halfIntBetaWeighted j = halfIntBeta j / (2 * (j : ℝ) + 4) ∧
      halfIntBeta (j + 1) = ((2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 4)) * halfIntBeta j := by
  have hintA : IntervalIntegrable
      (fun v : ℝ ↦ (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦
      (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)).intervalIntegrable (-1) 1
  have hintB : IntervalIntegrable
      (fun v : ℝ ↦ v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦
      v ^ 2 * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)).intervalIntegrable (-1) 1
  have hsplit : halfIntBeta (j + 1) = halfIntBeta j - halfIntBetaWeighted j := by
    simp only [halfIntBeta_def, halfIntBetaWeighted_def,
      ← intervalIntegral.integral_sub hintA hintB]
    congr 1
    ext v
    ring
  have hrec := halfIntBeta_recurrence j
  have hden : (2 * (j : ℝ) + 4) ≠ 0 := by positivity
  have hw : halfIntBetaWeighted j = halfIntBeta j / (2 * (j : ℝ) + 4) := by
    rw [eq_div_iff hden]
    linarith
  refine ⟨hw, ?_⟩
  rw [hrec, hw]
  ring

/-- Strict positivity of both `halfIntBeta j` and `halfIntBetaWeighted j` for all `j : ℕ`. -/
theorem halfIntBeta_pos (j : ℕ) :
    0 < halfIntBeta j ∧ 0 < halfIntBetaWeighted j := by
  induction j with
  | zero =>
    have h0 : halfIntBeta 0 = Real.pi / 2 := by
      simpa [halfIntBeta_def] using integral_sqrt_one_sub_sq
    have hw0 := (halfIntBeta_step 0).1
    have hpi : 0 < Real.pi / 2 := by positivity
    refine ⟨h0 ▸ hpi, ?_⟩
    rw [hw0, h0]
    positivity
  | succ j ih =>
    obtain ⟨hw_succ, _⟩ := halfIntBeta_step (j + 1)
    have hb_step := (halfIntBeta_step j).2
    have hb_pos : 0 < halfIntBeta (j + 1) := by
      rw [hb_step]
      exact mul_pos (by positivity) ih.1
    refine ⟨hb_pos, ?_⟩
    rw [hw_succ]
    exact div_pos hb_pos (by positivity)

/-- Evaluation `halfIntBeta 0 = π / 2`. -/
theorem halfIntBeta_zero_eq : halfIntBeta 0 = Real.pi / 2 := by
  simpa [halfIntBeta_def] using integral_sqrt_one_sub_sq

/-- Evaluation `halfIntBetaWeighted 0 = π / 8`. -/
theorem halfIntBetaWeighted_zero_eq : halfIntBetaWeighted 0 = Real.pi / 8 := by
  rw [(halfIntBeta_step 0).1, halfIntBeta_zero_eq]
  ring

private theorem angularIntegral_polytropic {A L₀ : ℝ} (hL₀ : 0 < L₀) (hA : L₀ ≤ A) (j : ℕ)
    (W : ℝ → ℝ) (hW : Continuous W) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * W (Real.cos θ) *
        (max (A * (1 - Real.cos θ ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2) =
      A ^ ((j : ℝ) + 1 / 2) * (1 - L₀ / A) ^ (j + 1) *
        ∫ v in (-1 : ℝ)..1,
          W (Real.sqrt (1 - L₀ / A) * v) * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by
  have hA_pos : 0 < A := lt_of_lt_of_le hL₀ hA
  set g : ℝ → ℝ := fun u ↦ W u * (max (A * (1 - u ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2)
  have hg_cont : Continuous g := by
    refine hW.mul ((continuous_max.comp ((continuous_const.mul
      (continuous_const.sub (continuous_pow 2))).sub continuous_const |>.prodMk
      continuous_const)).rpow_const fun _ ↦ Or.inr (by positivity))
  have hcos : (∫ θ in (0 : ℝ)..Real.pi, (g ∘ Real.cos) θ * (-Real.sin θ)) =
      ∫ u in Real.cos 0..Real.cos Real.pi, g u :=
    intervalIntegral.integral_comp_mul_deriv (fun θ _ ↦ Real.hasDerivAt_cos θ)
      (by fun_prop) hg_cont
  have hflip : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * W (Real.cos θ) *
      (max (A * (1 - Real.cos θ ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2) =
      ∫ u in (-1 : ℝ)..1, g u := by
    have hneg : -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * W (Real.cos θ) *
          (max (A * (1 - Real.cos θ ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2)) =
        ∫ θ in (0 : ℝ)..Real.pi, (g ∘ Real.cos) θ * (-Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      ext θ
      simp only [Function.comp_def, g]
      ring
    rw [← hneg, Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hcos
    linarith
  rw [hflip]
  set a := Real.sqrt (1 - L₀ / A)
  have ha_sq : a ^ 2 = 1 - L₀ / A := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hA_pos).mpr hA))
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have ha_le_one : a ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (sub_le_self 1 (by positivity))
  have hmax_eq : ∀ u : ℝ,
      A * (1 - u ^ 2) - L₀ = A * (a ^ 2 - u ^ 2) := fun u ↦ by
    rw [ha_sq]
    field_simp [hA_pos.ne']
    ring
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have ha2_zero : a ^ 2 = 0 := by
      rw [← ha0]
      norm_num
    have hL₀A : 1 - L₀ / A = 0 := by linarith [ha_sq, ha2_zero]
    have hpow0 : (1 - L₀ / A) ^ (j + 1) = 0 := by rw [hL₀A, zero_pow (Nat.succ_ne_zero j)]
    rw [hpow0, mul_zero, zero_mul]
    have hcongr0 : ∫ u in (-1 : ℝ)..1, g u = ∫ _ in (-1 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g, hmax_eq, ha2_zero, zero_sub]
      have hle0 : A * (-u ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA_pos.le (neg_nonpos.mpr (sq_nonneg u))
      rw [max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
    rw [hcongr0, intervalIntegral.integral_zero]
  · have hg_int : ∀ x y : ℝ, IntervalIntegrable g volume x y :=
      fun x y ↦ hg_cont.intervalIntegrable x y
    have hsplit1 : ∫ u in (-1 : ℝ)..1, g u =
        (∫ u in (-1 : ℝ)..(-a), g u) + ∫ u in (-a)..1, g u :=
      (intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) (-a)) (hg_int (-a) 1)).symm
    have hsplit2 : ∫ u in (-a)..1, g u =
        (∫ u in (-a)..a, g u) + ∫ u in a..1, g u :=
      (intervalIntegral.integral_add_adjacent_intervals (hg_int (-a) a) (hg_int a 1)).symm
    have hleft_zero : ∫ u in (-1 : ℝ)..(-a), g u = 0 := by
      have hcongr0 : ∫ u in (-1 : ℝ)..(-a), g u = ∫ _ in (-1 : ℝ)..(-a), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (by linarith)] at hu
        have hu2 : a ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2, ha_pos]
        have hle0 : A * (a ^ 2 - u ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by linarith)
        rw [show g u = W u * (max (A * (1 - u ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2) from rfl,
          hmax_eq, max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
      rw [hcongr0, intervalIntegral.integral_zero]
    have hright_zero : ∫ u in a..1, g u = 0 := by
      have hcongr0 : ∫ u in a..1, g u = ∫ _ in a..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ha_le_one] at hu
        have hu2 : a ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2, ha_pos]
        have hle0 : A * (a ^ 2 - u ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA_pos.le (by linarith)
        rw [show g u = W u * (max (A * (1 - u ^ 2) - L₀) 0) ^ ((j : ℝ) + 1 / 2) from rfl,
          hmax_eq, max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
      rw [hcongr0, intervalIntegral.integral_zero]
    rw [hsplit1, hleft_zero, zero_add, hsplit2, hright_zero, add_zero]
    have hcomp : ∫ u in (-a)..a, g u = a * ∫ v in (-1 : ℝ)..1, g (a * v) := by
      have h := intervalIntegral.smul_integral_comp_mul_left (f := g) (a := (-1 : ℝ)) (b := 1) a
      simpa [smul_eq_mul] using h.symm
    rw [hcomp]
    have hcongr : ∫ v in (-1 : ℝ)..1, g (a * v) =
        A ^ ((j : ℝ) + 1 / 2) * a ^ (2 * j + 1) *
          ∫ v in (-1 : ℝ)..1, W (a * v) * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      have hv2 : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hdiff_eq : A * (a ^ 2 - (a * v) ^ 2) = (A * a ^ 2) * (1 - v ^ 2) := by ring
      have hmax : max (A * (1 - (a * v) ^ 2) - L₀) 0 = (A * a ^ 2) * (1 - v ^ 2) := by
        rw [hmax_eq, hdiff_eq, max_eq_left (by positivity)]
      simp only [g, hmax]
      rw [Real.mul_rpow (by positivity) hv2, Real.mul_rpow hA_pos.le (sq_nonneg a)]
      have harpow : (a ^ 2) ^ ((j : ℝ) + 1 / 2) = a ^ (2 * j + 1) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le,
          ← Real.rpow_natCast a (2 * j + 1)]
        congr 1
        push_cast
        ring
      have hvrpow :
          (1 - v ^ 2) ^ ((j : ℝ) + 1 / 2) = (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by
        rw [Real.rpow_add' hv2 (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [harpow, hvrpow]
      ring
    rw [hcongr, ← ha_sq]
    have hapow : a * (a ^ (2 * j + 1)) = (a ^ 2) ^ (j + 1) := by ring
    calc a * (A ^ ((j : ℝ) + 1 / 2) * a ^ (2 * j + 1) *
          ∫ v in (-1 : ℝ)..1, W (a * v) * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2))
        = A ^ ((j : ℝ) + 1 / 2) * (a * a ^ (2 * j + 1)) *
            ∫ v in (-1 : ℝ)..1, W (a * v) * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by ring
      _ = A ^ ((j : ℝ) + 1 / 2) * (a ^ 2) ^ (j + 1) *
            ∫ v in (-1 : ℝ)..1, W (a * v) * (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2) := by
          rw [hapow]

private theorem phaseSpaceIntegral_eq_zero_of_le {E₀ L₀ k l : ℝ} (hl : l ≠ 0)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hle : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀)
    (M : ℝ → ℝ → ℝ) :
    (∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) = 0 := by
  have hvanish : ∀ w : ℝ, ∀ L ∈ Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L = 0 := by
    intro w L hL
    rcases le_or_gt L L₀ with hLL₀ | hLL₀
    · rw [polytropicAnsatz_eq_zero_of_le hl hLL₀, mul_zero]
    · have hE_gt : E₀ < conservedEnergy μ r w L := by
        rw [conservedEnergy_def, particleEnergy_def]
        have hsqrt_gt : Real.sqrt L₀ / r < Real.sqrt (w ^ 2 + L / r ^ 2) := by
          rcases le_or_gt 0 L₀ with hL₀_nn | hL₀_neg
          · have h1 : L₀ / r ^ 2 < w ^ 2 + L / r ^ 2 := by
              have h2 : L₀ / r ^ 2 < L / r ^ 2 :=
                div_lt_div_of_pos_right hLL₀ (sq_pos_of_ne_zero hr.ne')
              linarith [sq_nonneg w]
            have hsq : (Real.sqrt L₀ / r) ^ 2 = L₀ / r ^ 2 := by
              rw [div_pow, Real.sq_sqrt hL₀_nn]
            exact Real.lt_sqrt_of_sq_lt (hsq.symm ▸ h1)
          · rw [Real.sqrt_eq_zero_of_nonpos hL₀_neg.le, zero_div]
            exact Real.sqrt_pos.mpr
              (add_pos_of_nonneg_of_pos (sq_nonneg w) (div_pos hL.out (sq_pos_of_pos hr)))
        have hexp_pos : 0 < Real.exp (μ r) := Real.exp_pos _
        have hle' : E₀ ≤ Real.exp (μ r) * (Real.sqrt L₀ / r) := by
          have hmul : Real.exp (μ r) * Real.exp (-μ r) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hE₀_eq : E₀ = Real.exp (μ r) * (r * E₀ * Real.exp (-μ r) / r) := by
            field_simp [hr.ne']
            rw [mul_assoc E₀, hmul, mul_one]
          rw [hE₀_eq]
          gcongr
        exact lt_of_le_of_lt hle' (mul_lt_mul_of_pos_left hsqrt_gt hexp_pos)
      rw [polytropicAnsatz_eq_zero_of_lt hE_gt, mul_zero]
  have hzero_L : ∀ w : ℝ, (∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) = 0 :=
    fun w ↦ setIntegral_eq_zero_of_forall_eq_zero fun L hL ↦ hvanish w L hL
  simp_rw [hzero_L, integral_zero]

/-- Polar-coordinate identity `ε(r, s cos θ, r² (s sin θ)²) = s` for `r ≠ 0` and `s ≥ 0`. -/
theorem particleEnergy_polar {r s : ℝ} (hr : r ≠ 0) (hs : 0 ≤ s) (θ : ℝ) :
    particleEnergy r (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) = s := by
  rw [particleEnergy_def]
  have hdiv : r ^ 2 * (s * Real.sin θ) ^ 2 / r ^ 2 = s ^ 2 * Real.sin θ ^ 2 := by
    field_simp [hr]
  have hsq : (s * Real.cos θ) ^ 2 + r ^ 2 * (s * Real.sin θ) ^ 2 / r ^ 2 = s ^ 2 := by
    rw [hdiv]
    calc (s * Real.cos θ) ^ 2 + s ^ 2 * Real.sin θ ^ 2
        = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hs]

/-- Factorization `E₀ = e^u (E₀ e^{-u})` for canceling redshift factors. -/
theorem exp_mul_exp_neg_mul (E₀ u : ℝ) :
    E₀ = Real.exp u * (E₀ * Real.exp (-u)) := by
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc E₀ = E₀ * (Real.exp u * Real.exp (-u)) := by rw [hmul, mul_one]
    _ = Real.exp u * (E₀ * Real.exp (-u)) := by ring

/-- Lower bound `L₀ ≤ r² s²` whenever `L₀ ≥ 0`, `r > 0`, and `√L₀ / r ≤ s`. -/
theorem le_sq_mul_sq_of_div_le {L₀ r s : ℝ} (hL₀ : 0 ≤ L₀) (hr : 0 < r)
    (hs : Real.sqrt L₀ / r ≤ s) :
    L₀ ≤ r ^ 2 * s ^ 2 := by
  have h1 : Real.sqrt L₀ ≤ r * s := by linarith [(div_le_iff₀ hr).mp hs]
  have h2 : (Real.sqrt L₀) ^ 2 ≤ (r * s) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg L₀]) h1
  rw [Real.sq_sqrt hL₀] at h2
  linarith

/-- Upper energy bound `e^u s ≤ E₀` whenever `s ≤ E₀ e^{-u}`. -/
theorem exp_mul_le_of_le_mul_exp_neg {E₀ s : ℝ} (u : ℝ)
    (hs : s ≤ E₀ * Real.exp (-u)) :
    Real.exp u * s ≤ E₀ := by
  calc Real.exp u * s ≤ Real.exp u * (E₀ * Real.exp (-u)) := by gcongr
    _ = E₀ := (exp_mul_exp_neg_mul E₀ u).symm

private lemma div_sqrt_lt_mul_exp_neg {E₀ L₀ r : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀) (u : ℝ)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-u)) :
    0 < Real.sqrt L₀ / r ∧ Real.sqrt L₀ / r < E₀ * Real.exp (-u) := by
  refine ⟨div_pos (Real.sqrt_pos.mpr hL₀) hr, (div_lt_iff₀ hr).mpr ?_⟩
  linarith

/-- Joint measurability of `(w, L) ↦ particleEnergy r w L`. -/
theorem measurable_particleEnergy (r : ℝ) :
    Measurable (Function.uncurry fun w L ↦ particleEnergy r w L) := by
  simp only [Function.uncurry_def, particleEnergy_def]
  exact Real.continuous_sqrt.measurable.comp
    ((measurable_fst.pow_const 2).add (measurable_snd.div_const _))

/-- Joint measurability of `(w, L) ↦ w² / particleEnergy r w L`. -/
theorem measurable_w_sq_div_particleEnergy (r : ℝ) :
    Measurable (Function.uncurry fun w L ↦ w ^ 2 / particleEnergy r w L) := by
  simp only [Function.uncurry_def, particleEnergy_def]
  exact (measurable_fst.pow_const 2).div
    (Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 2).add (measurable_snd.div_const _)))

/-- Polar-coordinate change of variables reducing the 2D `(w, L)` Vlasov moment integral
to an iterated `(s, θ)` integral on `[√L₀ / r, E₀ e^{-μ(r)}] × [0, π]` whenever
`√L₀ < r E₀ e^{-μ(r)}`, `k ≥ 0`, and `l > 0`. -/
theorem phaseSpaceIntegral_eq_polar {E₀ L₀ k l : ℝ} (hk : 0 ≤ k) (hl : 0 < l)
    (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r))
    (M : ℝ → ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hM_meas : Measurable (Function.uncurry M))
    (hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
      M (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) = W s (Real.cos θ))
    (hW_cont : Continuous (Function.uncurry W)) :
    (∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) =
      2 * r ^ 2 * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        s ^ 2 * (E₀ - Real.exp (μ r) * s) ^ k *
          ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * W s (Real.cos θ) *
            (max (r ^ 2 * s ^ 2 * (1 - Real.cos θ ^ 2) - L₀) 0) ^ l := by
  obtain ⟨hs₀_pos, hs₀_lt_B⟩ := div_sqrt_lt_mul_exp_neg hr hL₀ (μ r) hgt
  set B := E₀ * Real.exp (-μ r)
  set s₀ := Real.sqrt L₀ / r
  have hB_pos : 0 < B := lt_trans hs₀_pos hs₀_lt_B
  have hE₀_pos : 0 < E₀ := by
    by_contra! hle
    have hB_le : B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    linarith
  have hL_subst : ∀ w : ℝ,
      (∫ L in Set.Ioi (0 : ℝ),
        M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) =
        ∫ v : ℝ, Set.indicator (Set.Ioi (0 : ℝ))
          (fun v ↦ (2 * r ^ 2 * v) * M w (r ^ 2 * v ^ 2) *
            polytropicAnsatz E₀ L₀ k l
              (conservedEnergy μ r w (r ^ 2 * v ^ 2)) (r ^ 2 * v ^ 2)) v := by
    intro w
    let φ : ℝ → ℝ := fun v ↦ r ^ 2 * v ^ 2
    have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext L
      simp only [φ, Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hv)
      · intro hL
        refine ⟨Real.sqrt L / r, div_pos (Real.sqrt_pos.mpr hL) hr, ?_⟩
        rw [div_pow, Real.sq_sqrt hL.le]
        field_simp [hr.ne']
    have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hsq : v₁ ^ 2 = v₂ ^ 2 := mul_left_cancel₀ (sq_pos_of_pos hr).ne' heq
      nlinarith [hv₁.out, hv₂.out]
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
        HasFDerivWithinAt φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r ^ 2 * v))
          (Set.Ioi (0 : ℝ)) v := by
      intro v _
      have hd : HasDerivAt φ (2 * r ^ 2 * v) v := by
        convert (hasDerivAt_pow 2 v).const_mul (r ^ 2) using 1
        ring
      exact hd.hasDerivWithinAt.hasFDerivWithinAt
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun L ↦ M w L * polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L)
    rw [himg] at hch
    rw [hch, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext v
    by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · have hv_pos : 0 < v := hv
      simp only [Set.indicator_of_mem hv, smul_eq_mul,
        abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hr)) hv_pos)]
      ring
    · simp [Set.indicator_of_notMem hv]
  simp_rw [hL_subst]
  let F : ℝ × ℝ → ℝ := fun z ↦
    Set.indicator (Set.Ioi (0 : ℝ))
      (fun v ↦ (2 * r ^ 2 * v) * M z.1 (r ^ 2 * v ^ 2) *
        polytropicAnsatz E₀ L₀ k l
          (conservedEnergy μ r z.1 (r ^ 2 * v ^ 2)) (r ^ 2 * v ^ 2)) z.2
  have hF_meas : Measurable F := by
    have hm_ind : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    have hm_en : Measurable (fun z : ℝ × ℝ ↦
        conservedEnergy μ r z.1 (r ^ 2 * z.2 ^ 2)) := by
      simp only [conservedEnergy_def, particleEnergy_def]
      exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add
          ((measurable_const.mul (measurable_snd.pow_const 2)).div_const _)))
    have hm_ans : Measurable (fun z : ℝ × ℝ ↦
        polytropicAnsatz E₀ L₀ k l
          (conservedEnergy μ r z.1 (r ^ 2 * z.2 ^ 2)) (r ^ 2 * z.2 ^ 2)) := by
      simp only [polytropicAnsatz_def]
      refine Measurable.ite (measurableSet_le hm_en measurable_const) ?_ measurable_const
      exact ((measurable_const.sub hm_en).pow_const k).mul
        ((continuous_max.measurable.comp (((measurable_const.mul (measurable_snd.pow_const 2)).sub
          measurable_const).prodMk measurable_const)).pow_const l)
    have hm_M : Measurable (fun z : ℝ × ℝ ↦ M z.1 (r ^ 2 * z.2 ^ 2)) :=
      hM_meas.comp (measurable_fst.prodMk (measurable_const.mul (measurable_snd.pow_const 2)))
    have hm_prod : Measurable (fun z : ℝ × ℝ ↦
        (2 * r ^ 2 * z.2) * M z.1 (r ^ 2 * z.2 ^ 2) *
          polytropicAnsatz E₀ L₀ k l
            (conservedEnergy μ r z.1 (r ^ 2 * z.2 ^ 2)) (r ^ 2 * z.2 ^ 2)) :=
      ((measurable_const.mul measurable_snd).mul hm_M).mul hm_ans
    have hF_eq : F = Set.indicator (univ ×ˢ Set.Ioi (0 : ℝ)) (fun z : ℝ × ℝ ↦
        (2 * r ^ 2 * z.2) * M z.1 (r ^ 2 * z.2 ^ 2) *
          polytropicAnsatz E₀ L₀ k l
            (conservedEnergy μ r z.1 (r ^ 2 * z.2 ^ 2)) (r ^ 2 * z.2 ^ 2)) := by
      ext ⟨w, v⟩
      by_cases hv : 0 < v
      · simp [F, hv]
      · simp [F, hv]
    rw [hF_eq]
    exact hm_prod.indicator (MeasurableSet.univ.prod hm_ind)
  let K : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc 0 B
  have hF_supp : ∀ z ∉ K, F z = 0 := by
    rintro ⟨w, v⟩ hz
    by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · have hv_pos : 0 < v := hv
      have hwv : B ^ 2 < w ^ 2 + v ^ 2 := by
        by_contra! hle
        have hw_mem : w ∈ Icc (-B) B := ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
        have hv_mem : v ∈ Icc 0 B := ⟨hv_pos.le, by nlinarith [sq_nonneg w]⟩
        exact hz ⟨hw_mem, hv_mem⟩
      have hE_gt : E₀ < conservedEnergy μ r w (r ^ 2 * v ^ 2) := by
        rw [conservedEnergy_def, particleEnergy_def]
        have hdiv : r ^ 2 * v ^ 2 / r ^ 2 = v ^ 2 := by field_simp [hr.ne']
        rw [hdiv, exp_mul_exp_neg_mul E₀ (μ r)]
        exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt hwv) (Real.exp_pos _)
      simp only [F, Set.indicator_of_mem hv, polytropicAnsatz_eq_zero_of_lt hE_gt, mul_zero]
    · simp only [F, Set.indicator_of_notMem hv]
  have hW_bdd : ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ s ∈ Icc (0 : ℝ) (Real.sqrt 2 * B), ∀ u ∈ Icc (-1 : ℝ) 1, |W s u| ≤ Cw := by
    have hcomp : IsCompact (Icc (0 : ℝ) (Real.sqrt 2 * B) ×ˢ Icc (-1 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn
      (⟨(0, 0), ⟨le_rfl, by positivity⟩, ⟨by norm_num, by norm_num⟩⟩)
      hW_cont.abs.continuousOn
    refine ⟨|W p₀.1 p₀.2|, abs_nonneg _, fun s hs u hu ↦ ?_⟩
    exact hp₀ (show (s, u) ∈ Icc (0 : ℝ) (Real.sqrt 2 * B) ×ˢ Icc (-1 : ℝ) 1 from ⟨hs, hu⟩)
  obtain ⟨Cw, hCw_nn, hCw⟩ := hW_bdd
  have hF_bdd : ∀ z ∈ K,
      ‖F z‖ ≤ (2 * r ^ 2 * B) * Cw * (E₀ ^ k * (r ^ 2 * B ^ 2) ^ l) := by
    rintro ⟨w, v⟩ ⟨hw, hv⟩
    by_cases hv_pos : v ∈ Set.Ioi (0 : ℝ)
    · have hv_lt : 0 < v := hv_pos
      rw [Real.norm_eq_abs]
      simp only [F, Set.indicator_of_mem hv_pos]
      have hwv2 : w ^ 2 + v ^ 2 ≤ (Real.sqrt 2 * B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        nlinarith [hw.1, hw.2, hv.1, hv.2]
      set s := Real.sqrt (w ^ 2 + v ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_le : s ≤ Real.sqrt 2 * B := Real.sqrt_le_iff.mpr ⟨by positivity, hwv2⟩
      have hcos_le : |w / s| ≤ 1 := by
        rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
        exact Real.abs_le_sqrt (by linarith [sq_nonneg v])
      have hM_eq : M w (r ^ 2 * v ^ 2) = W s (w / s) := by
        have hpair : (w, v) ∈ polarCoord.source := Or.inr hv_lt.ne'
        have htarg := polarCoord.map_source hpair
        simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at htarg
        have hsin_eq := polarCoord.left_inv hpair
        set θ := Complex.arg (Complex.equivRealProd.symm (w, v))
        have h1 : s * Real.cos θ = w := by
          simpa [polarCoord, s, θ] using congrArg Prod.fst hsin_eq
        have h2 : s * Real.sin θ = v := by
          simpa [polarCoord, s, θ] using congrArg Prod.snd hsin_eq
        have hsin_pos : 0 < Real.sin θ := by
          by_contra! hle
          have hle' : s * Real.sin θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle
          linarith
        have harg_pos : 0 < θ := by
          rcases lt_trichotomy θ 0 with hlt | heq0 | hgt_arg
          · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hlt htarg.2.1)
              (not_lt.mpr hsin_pos.le)
          · have hsin0 : Real.sin θ = 0 := by rw [heq0, Real.sin_zero]
            linarith
          · exact hgt_arg
        have hθ_mem : θ ∈ Ioo 0 Real.pi := ⟨harg_pos, htarg.2.2⟩
        have hcos_val : Real.cos θ = w / s := eq_div_of_mul_eq hs_pos.ne' (by linarith)
        have hMW' := hMW s θ hs_pos hθ_mem
        rwa [h1, h2, hcos_val] at hMW'
      have hM_abs : |M w (r ^ 2 * v ^ 2)| ≤ Cw := by
        rw [hM_eq]
        exact hCw s ⟨hs_pos.le, hs_le⟩ (w / s) (abs_le.mp hcos_le)
      have hans_abs : |polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w (r ^ 2 * v ^ 2))
          (r ^ 2 * v ^ 2)| ≤ E₀ ^ k * (r ^ 2 * B ^ 2) ^ l := by
        rw [abs_of_nonneg (polytropicAnsatz_nonneg _ _ _ _ _ _), polytropicAnsatz_def]
        split_ifs with hE
        · have h1 : (E₀ - conservedEnergy μ r w (r ^ 2 * v ^ 2)) ^ k ≤ E₀ ^ k :=
            Real.rpow_le_rpow (sub_nonneg.mpr hE)
              (sub_le_self E₀ (conservedEnergy_nonneg _ _ _ _)) hk
          have h2 : (max (r ^ 2 * v ^ 2 - L₀) 0) ^ l ≤ (r ^ 2 * B ^ 2) ^ l := by
            refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (by positivity)) hl.le
            have hv2 : v ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [hv.1, hB_pos]) hv.2
            nlinarith [hL₀]
          exact mul_le_mul h1 h2
            (Real.rpow_nonneg (le_max_right _ _) l) (Real.rpow_nonneg hE₀_pos.le k)
        · positivity
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hr)) hv_lt)]
      have hv2_mul : 2 * r ^ 2 * v ≤ 2 * r ^ 2 * B :=
        mul_le_mul_of_nonneg_left hv.2 (by positivity)
      exact mul_le_mul (mul_le_mul hv2_mul hM_abs (abs_nonneg _) (by positivity))
        hans_abs (abs_nonneg _) (by positivity)
    · simp only [F, Set.indicator_of_notMem hv_pos, norm_zero]
      positivity
  have hF_int : Integrable F volume := by
    have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
    have hK_fin : volume K < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hOn : IntegrableOn F K volume := by
      refine IntegrableOn.of_bound hK_fin hF_meas.aestronglyMeasurable
        ((2 * r ^ 2 * B) * Cw * (E₀ ^ k * (r ^ 2 * B ^ 2) ^ l))
        (ae_restrict_of_forall_mem hK_meas hF_bdd)
    have hSupp : Function.support F ⊆ K := fun z hz ↦ by_contra fun hzK ↦ hz (hF_supp z hzK)
    exact (integrableOn_iff_integrable_of_support_subset hSupp).mp hOn
  have hprod : (∫ w : ℝ, ∫ v : ℝ, F (w, v)) = ∫ z : ℝ × ℝ, F z :=
    (integral_prod F hF_int).symm
  rw [hprod, ← integral_comp_polarCoord_symm F]
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (polarCoord.symm p))
      polarCoord.target volume := by
    have himg_int : IntegrableOn F (polarCoord.symm '' polarCoord.target) volume := by
      rw [polarCoord.symm_image_target_eq_source]
      exact hF_int.integrableOn
    have hch := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := volume) polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn F).mp himg_int
    refine hch.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
    simp only [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  have hpol_sub : ∫ p in polarCoord.target, p.1 • F (polarCoord.symm p) =
      ∫ p in Ioc s₀ B ×ˢ Ioo 0 Real.pi, p.1 • F (polarCoord.symm p) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      polarCoord.open_target.measurableSet.nullMeasurableSet ?_ ?_
    · rintro ⟨s, θ⟩ ⟨hs, hθ⟩
      exact ⟨lt_of_lt_of_le hs₀_pos hs.1.le, ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩⟩
    · refine Filter.Eventually.of_forall fun ⟨s, θ⟩ ⟨hp_targ, hp_not⟩ ↦ ?_
      have hs_pos : 0 < s := hp_targ.1
      have hθ_negpi : -Real.pi < θ := hp_targ.2.1
      have hθ_pi : θ < Real.pi := hp_targ.2.2
      simp only [polarCoord_symm_apply, F, smul_eq_mul]
      by_cases hsin : 0 < Real.sin θ
      · have hθ_pos : 0 < θ := by
          rcases lt_trichotomy θ 0 with hlt | rfl | hgt_θ
          · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ_negpi) (not_lt.mpr hsin.le)
          · simp at hsin
          · exact hgt_θ
        have hθ_mem : θ ∈ Ioo 0 Real.pi := ⟨hθ_pos, hθ_pi⟩
        have hsin_s : s * Real.sin θ ∈ Set.Ioi (0 : ℝ) := mul_pos hs_pos hsin
        simp only [Set.indicator_of_mem hsin_s]
        have hs_not : s ∉ Ioc s₀ B := fun hs_mem ↦ hp_not ⟨hs_mem, hθ_mem⟩
        rcases le_or_gt s s₀ with hs_le | hs_gt
        · have hL_le : r ^ 2 * (s * Real.sin θ) ^ 2 ≤ L₀ := by
            have hs_sin : (s * Real.sin θ) ^ 2 ≤ s₀ ^ 2 := by
              rw [mul_pow]
              exact (mul_le_of_le_one_right (sq_nonneg s) (Real.sin_sq_le_one θ)).trans
                (sq_le_sq' (by linarith) hs_le)
            calc r ^ 2 * (s * Real.sin θ) ^ 2
                ≤ r ^ 2 * s₀ ^ 2 := mul_le_mul_of_nonneg_left hs_sin (sq_nonneg r)
              _ = L₀ := by
                  simp only [s₀, div_pow, Real.sq_sqrt hL₀.le]
                  field_simp [hr.ne']
          rw [polytropicAnsatz_eq_zero_of_le hl.ne' hL_le, mul_zero, mul_zero]
        · have hB_lt : B < s := lt_of_not_ge fun hle ↦ hs_not ⟨hs_gt, hle⟩
          have hE_gt :
              E₀ < conservedEnergy μ r (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) := by
            rw [conservedEnergy_def, particleEnergy_polar hr.ne' hs_pos.le,
              exp_mul_exp_neg_mul E₀ (μ r)]
            exact mul_lt_mul_of_pos_left hB_lt (Real.exp_pos _)
          rw [polytropicAnsatz_eq_zero_of_lt hE_gt, mul_zero, mul_zero]
      · have hsin_s : s * Real.sin θ ∉ Set.Ioi (0 : ℝ) := by
          intro hpos
          have h1 : 0 < Real.sin θ := (mul_pos_iff_of_pos_left hs_pos).mp hpos
          exact hsin h1
        simp only [Set.indicator_of_notMem hsin_s, mul_zero]
  have hsub_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (polarCoord.symm p))
      (Ioc s₀ B ×ˢ Ioo 0 Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hpol_int.mono_set fun ⟨s, θ⟩ ⟨hs, hθ⟩ ↦
      ⟨lt_of_lt_of_le hs₀_pos hs.1.le, ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩⟩
  rw [hpol_sub, Measure.volume_eq_prod, setIntegral_prod _ hsub_int]
  simp_rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [← intervalIntegral.integral_of_le hs₀_lt_B.le, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hs₀_lt_B.le] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  simp only [polarCoord_symm_apply, F, smul_eq_mul]
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
    · simp
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hsin_s : s * Real.sin θ ∈ Set.Ioi (0 : ℝ) := mul_pos hs_pos hsin_pos
      simp only [Set.indicator_of_mem hsin_s]
      have hM_val := hMW s θ hs_pos ⟨hθ_pos, hθ_lt⟩
      have hE_eq : conservedEnergy μ r (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) =
          Real.exp (μ r) * s := by
        rw [conservedEnergy_def, particleEnergy_polar hr.ne' hs_pos.le]
      have hE_le : Real.exp (μ r) * s ≤ E₀ := exp_mul_le_of_le_mul_exp_neg (μ r) hs.2
      have hL_eq : r ^ 2 * (s * Real.sin θ) ^ 2 = r ^ 2 * s ^ 2 * (1 - Real.cos θ ^ 2) := by
        rw [mul_pow, Real.sin_sq]
        ring
      rw [hM_val, hE_eq, polytropicAnsatz_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hE_le h), hL_eq]
      ring

/-- Evaluation of the 2D `(w, L)` Vlasov moment integral for half-integer angular exponent
`l = j + 1 / 2`, reducing the angular integral to `[-1, 1]` via `angularIntegral_polytropic`. -/
theorem phaseSpaceIntegral_general_eval {E₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (k j : ℕ) (μ : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hgt : Real.sqrt L₀ < r * E₀ * Real.exp (-μ r))
    (M : ℝ → ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hM_meas : Measurable (Function.uncurry M))
    (hMW : ∀ s θ : ℝ, 0 < s → θ ∈ Ioo 0 Real.pi →
      M (s * Real.cos θ) (r ^ 2 * (s * Real.sin θ) ^ 2) = W s (Real.cos θ))
    (hW_cont : Continuous (Function.uncurry W)) :
    (∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      M w L * polytropicAnsatz E₀ L₀ k ((j : ℝ) + 1 / 2) (conservedEnergy μ r w L) L) =
      2 * r ^ 2 * ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        s ^ 2 * (E₀ - Real.exp (μ r) * s) ^ k *
          ((r * s) ^ (2 * j + 1) * (1 - L₀ / (r ^ 2 * s ^ 2)) ^ (j + 1) *
            ∫ v in (-1 : ℝ)..1,
              W s (Real.sqrt (1 - L₀ / (r ^ 2 * s ^ 2)) * v) *
                (1 - v ^ 2) ^ j * Real.sqrt (1 - v ^ 2)) := by
  have hpol := phaseSpaceIntegral_eq_polar (Nat.cast_nonneg k)
    (by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2) μ hr hL₀ hgt M W hM_meas hMW hW_cont
  rw [hpol]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  obtain ⟨hs₀_pos, hs₀_lt_B⟩ := div_sqrt_lt_mul_exp_neg hr hL₀ (μ r) hgt
  rw [uIcc_of_le hs₀_lt_B.le] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
  have hA_ge : L₀ ≤ r ^ 2 * s ^ 2 := le_sq_mul_sq_of_div_le hL₀.le hr hs.1
  have hang := angularIntegral_polytropic hL₀ hA_ge j (W s)
    (hW_cont.comp (continuous_const.prodMk continuous_id))
  have hrpow : (r ^ 2 * s ^ 2) ^ ((j : ℝ) + 1 / 2) = (r * s) ^ (2 * j + 1) := by
    have hrs : r ^ 2 * s ^ 2 = (r * s) ^ 2 := by ring
    rw [hrs, ← Real.rpow_natCast (r * s) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (r * s) (2 * j + 1)]
    congr 1
    push_cast
    ring
  rw [hang, hrpow]
  norm_cast

/-- Vanishing of `energyDensity` for the polytropic ansatz whenever
`r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem energyDensity_polytropic_eq_zero {E₀ L₀ k l : ℝ} (hl : l ≠ 0) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) (hle : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    energyDensity (fun s w L ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s w L) L) r = 0 := by
  rw [energyDensity_def, phaseSpaceIntegral_eq_zero_of_le hl μ hr hle, mul_zero]

/-- Vanishing of `radialPressure` for the polytropic ansatz whenever
`r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem radialPressure_polytropic_eq_zero {E₀ L₀ k l : ℝ} (hl : l ≠ 0) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) (hle : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    radialPressure (fun s w L ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s w L) L) r = 0 := by
  rw [radialPressure_def, phaseSpaceIntegral_eq_zero_of_le hl μ hr hle, mul_zero]

/-- Vanishing of `tangentialPressure` for the polytropic ansatz whenever
`r E₀ e^{-μ(r)} ≤ √L₀`. -/
theorem tangentialPressure_polytropic_eq_zero {E₀ L₀ k l : ℝ} (hl : l ≠ 0) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) (hle : r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) :
    tangentialPressure
        (fun s w L ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s w L) L) r = 0 := by
  rw [tangentialPressure_def, phaseSpaceIntegral_eq_zero_of_le hl μ hr hle, mul_zero]

end PolarReduction

end Papers.arxiv_2102_08170
