module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Gamma Bounds (Theorem C)

This file formalizes Theorem C (Section 1) and supporting Stirling-offset lower bounds on
`log Γ(x)` from Addea Gupta, *Diophantus Equations and Partially Ordered Sets*
(`arXiv:2105.10710`).

## Main declarations

* `Papers.arxiv_2105_10710.log_Gamma_nat_ge_stirling`,
  `Papers.arxiv_2105_10710.log_Gamma_gt_stirling_offset`: Stirling lower bounds for `log Γ(x)`.
* `Papers.arxiv_2105_10710.log_Gamma_gt`, `Papers.arxiv_2105_10710.logDeriv_Gamma_lt_log`:
  Theorem C (`(x - 1/2) log x - x < log Γ(x)` for `x > 1`, `Γ'(x)/Γ(x) < log x` for `x > 0`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_10710

open scoped Nat Real Topology
open Set Filter MeasureTheory

/-! ### Theorem C: Logarithmic Stirling Lower Bound and Digamma Upper Bound -/

private theorem differentiableAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem differentiableAt_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
  (differentiableAt_real_Gamma_of_pos hx).log (Real.Gamma_pos_of_pos hx).ne'

private theorem deriv_log_Gamma_two :
    deriv (Real.log ∘ Real.Gamma) 2 = 1 - Real.eulerMascheroniConstant := by
  have hd : deriv Real.Gamma 2 = 1 - Real.eulerMascheroniConstant := by
    have h := Real.deriv_Gamma_nat 1; norm_num at h; linarith
  rw [Function.comp_def, deriv.log (differentiableAt_real_Gamma_of_pos zero_lt_two)
    (by rw [Real.Gamma_two]; exact one_ne_zero), Real.Gamma_two, hd, div_one]

private theorem log_Gamma_ge_tangent_two {x : ℝ} (hx : 0 < x) :
    (1 - Real.eulerMascheroniConstant) * (x - 2) ≤ Real.log (Real.Gamma x) := by
  have hconv := Real.convexOn_log_Gamma
  have hd2 := differentiableAt_log_Gamma_of_pos zero_lt_two
  have heval2 : (Real.log ∘ Real.Gamma) 2 = 0 := by simp
  have h2_mem : (2 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_two
  rcases lt_trichotomy x 2 with hlt | rfl | hgt
  · have hsl := hconv.slope_le_deriv (mem_Ioi.mpr hx) h2_mem hlt hd2
    rw [slope_def_field, deriv_log_Gamma_two, heval2, Function.comp_apply,
      div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    nlinarith
  · simp
  · have hsl := hconv.deriv_le_slope h2_mem (mem_Ioi.mpr hx) hgt hd2
    rw [slope_def_field, deriv_log_Gamma_two, heval2, Function.comp_apply,
      le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    nlinarith

private theorem convexOn_stirlingModel :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ (x - 1 / 2) * Real.log x - x) := by
  let g : ℝ → ℝ := fun x ↦ (x - 1 / 2) * Real.log x - x
  let g' : ℝ → ℝ := fun x ↦ Real.log x - 1 / (2 * x)
  have hg_hasDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt g (g' x) x := by
    refine (((hasDerivAt_id' x).sub_const _).mul (Real.hasDerivAt_log hx.ne')
      |>.sub (hasDerivAt_id' x)).congr_deriv ?_
    dsimp [g']; field_simp [hx.ne']; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (hg_hasDeriv hx).differentiableAt.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg_hasDeriv (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx y hy hxy ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx hy
  rw [(hg_hasDeriv hx).deriv, (hg_hasDeriv hy).deriv]; dsimp [g']
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hinv : 1 / (2 * y) ≤ 1 / (2 * x) :=
    one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * x) (by linarith)
  linarith

private theorem log_Gamma_gt_of_le_three {x : ℝ} (hx1 : 1 < x) (hx3 : x ≤ 3) :
    (x - 1 / 2) * Real.log x - x < Real.log (Real.Gamma x) := by
  let g : ℝ → ℝ := fun t ↦ (t - 1 / 2) * Real.log t - t
  have ha : 0 ≤ (3 - x) / 2 := by linarith
  have hb : 0 < (x - 1) / 2 := by linarith
  have hcomb : (3 - x) / 2 * (1 : ℝ) + (x - 1) / 2 * 3 = x := by ring
  have hconv : g x ≤ (3 - x) / 2 * g 1 + (x - 1) / 2 * g 3 := by
    simpa only [g, smul_eq_mul, hcomb] using convexOn_stirlingModel.2
      (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3)) ha hb.le (by ring)
  have hg1 : g 1 = -1 := by simp [g]
  have hg3 : g 3 < -1 / 4 := by dsimp [g]; linarith [Real.log_three_lt_d9]
  have hg_ub : g x < (3 - x) / 2 * (-1) + (x - 1) / 2 * (-1 / 4) := by
    have h3 : (x - 1) / 2 * g 3 < (x - 1) / 2 * (-1 / 4) := mul_lt_mul_of_pos_left hg3 hb
    rw [hg1] at hconv; linarith
  have hγ_lo := Real.one_half_lt_eulerMascheroniConstant
  have hγ_hi := Real.eulerMascheroniConstant_lt_two_thirds
  have hlin_lb : (3 - x) / 2 * (-1) + (x - 1) / 2 * (-1 / 4) <
      (1 - Real.eulerMascheroniConstant) * (x - 2) := by nlinarith
  exact (hg_ub.trans hlin_lb).trans_le (log_Gamma_ge_tangent_two (zero_lt_one.trans hx1))

/-- Stirling lower bound for `log Γ(n)` at integers `n ≥ 2`. -/
theorem log_Gamma_nat_ge_stirling {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2 ≤ Real.log (Real.Gamma n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrec : Real.Gamma ((n : ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hn_pos.ne'
  have hfac : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hlog_eq : Real.log (n ! : ℝ) = Real.log n + Real.log (Real.Gamma n) := by
    rw [← hfac, hrec, Real.log_mul hn_pos.ne' (Real.Gamma_pos_of_pos hn_pos).ne']
  have hst := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  linarith

private theorem two_thirds_lt_half_log_two_pi : (2 : ℝ) / 3 < Real.log (2 * Real.pi) / 2 := by
  have hlog4 : (4 : ℝ) / 3 < Real.log 4 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4)
    (by linarith [Real.pi_gt_d2] : (4 : ℝ) < 2 * Real.pi)]

/-- Stirling-offset lower bound for `log Γ(x)` on `x ≥ c ≥ 3`. -/
theorem log_Gamma_gt_stirling_offset {c : ℕ} {b x : ℝ} (hc : 3 ≤ c) (hx : (c : ℝ) ≤ x)
    (hgap : 1 / (2 * (c : ℝ)) + 1 / ((c : ℝ) - 1) < Real.log (2 * Real.pi) / 2 - b) :
    (x - 1 / 2) * Real.log x - x + b < Real.log (Real.Gamma x) := by
  set n : ℕ := ⌊x⌋₊
  have hn_ge_c : c ≤ n := Nat.le_floor hx
  have hcR : (3 : ℝ) ≤ c := Nat.cast_le.mpr hc
  have hnR : (c : ℝ) ≤ n := Nat.cast_le.mpr hn_ge_c
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set t : ℝ := x - n
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have ht1 : t < 1 := by have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x; dsimp [t]; linarith
  have hxn : x = (n : ℝ) + t := by dsimp [t]; ring
  have hst := log_Gamma_nat_ge_stirling (by omega : 2 ≤ n)
  have hb_lt : b < Real.log (2 * Real.pi) / 2 := by
    have : 0 < 1 / (2 * (c : ℝ)) + 1 / ((c : ℝ) - 1) := by
      have : 0 < (c : ℝ) - 1 := by linarith
      positivity
    linarith
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · rw [show x = n by linarith]; linarith
  · have hbm := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
      (fun {y} hy ↦ by
        simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
          Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm])
      (by omega : 2 ≤ n) ht_pos
    simp only [Function.comp_apply, ← hxn] at hbm
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog_nt : Real.log x - Real.log n ≤ t / n := by
      rw [← Real.log_div hx_pos.ne' hn_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)
      have hsub : x / (n : ℝ) - 1 = t / n := by dsimp [t]; field_simp [hn_pos.ne']
      linarith
    have hlog_n1 : Real.log n - Real.log ((n : ℝ) - 1) ≤ 1 / ((n : ℝ) - 1) := by
      rw [← Real.log_div hn_pos.ne' hn1_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      have hsub : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
        field_simp [hn1_pos.ne']; ring
      linarith
    have hmul1 := mul_le_mul_of_nonneg_left hlog_nt (by linarith : 0 ≤ x - 1 / 2)
    have hmul2 := mul_le_mul_of_nonneg_left hlog_n1 ht_pos.le
    have herr1 : (x - 1 / 2) * (t / n) < t * (1 + 1 / (2 * (n : ℝ))) := by
      rw [show (x - 1 / 2) * (t / n) = t * ((x - 1 / 2) / n) by ring]
      refine mul_lt_mul_of_pos_left ?_ ht_pos
      rw [div_lt_iff₀ hn_pos, show (1 + 1 / (2 * (n : ℝ))) * n = n + 1 / 2 by
        field_simp [hn_pos.ne']]
      linarith
    have herr_sum : t * (1 + 1 / (2 * (n : ℝ))) + t * (1 / ((n : ℝ) - 1)) <
        t + (Real.log (2 * Real.pi) / 2 - b) := by
      have hinv1 : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * (c : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hinv2 : 1 / ((n : ℝ) - 1) ≤ 1 / ((c : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [show t * (1 + 1 / (2 * (n : ℝ))) + t * (1 / ((n : ℝ) - 1)) =
        t + t * (1 / (2 * (n : ℝ)) + 1 / ((n : ℝ) - 1)) by ring]
      nlinarith
    have hexpand : (x - 1 / 2) * Real.log x - x =
        ((n : ℝ) - 1 / 2) * Real.log n - n + t * Real.log ((n : ℝ) - 1) - t +
          (x - 1 / 2) * (Real.log x - Real.log n) +
          t * (Real.log n - Real.log ((n : ℝ) - 1)) := by rw [hxn]; ring
    linarith

private theorem log_Gamma_gt_of_three_lt {x : ℝ} (hx : 3 < x) :
    (x - 1 / 2) * Real.log x - x < Real.log (Real.Gamma x) := by
  have h := log_Gamma_gt_stirling_offset (c := 3) (b := 0) le_rfl
    (by norm_num; linarith) (by linarith [two_thirds_lt_half_log_two_pi])
  linarith

/-- **Theorem C (part 1)**: for every `x > 1`, `(x - 1/2) log x - x < log Γ(x)`. -/
theorem log_Gamma_gt {x : ℝ} (hx : 1 < x) :
    (x - 1 / 2) * Real.log x - x < Real.log (Real.Gamma x) := by
  by_cases hx3 : x ≤ 3
  · exact log_Gamma_gt_of_le_three hx hx3
  · exact log_Gamma_gt_of_three_lt (not_le.mp hx3)

private theorem sq_Gamma_add_half_lt {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ^ 2 < Real.Gamma x * Real.Gamma (x + 1) := by
  have hx_half : 0 < x + 1 / 2 := by linarith
  have hx_one : 0 < x + 1 := by linarith
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxh : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos hx_half
  set c : ℝ := Real.Gamma (x + 1 / 2) / Real.Gamma x
  have hc_pos : 0 < c := div_pos hGxh hGx
  let f0 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ (x - 1)
  let f1 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((x + 1 / 2) - 1)
  let f2 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((x + 1) - 1)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ (x - 1) * (t ^ (1 / 2 : ℝ) - c) ^ 2
  have hint0 : IntegrableOn f0 (Ioi 0) := Real.GammaIntegral_convergent hx
  have hint1 : IntegrableOn f1 (Ioi 0) := Real.GammaIntegral_convergent hx_half
  have hint2 : IntegrableOn f2 (Ioi 0) := Real.GammaIntegral_convergent hx_one
  have hg_eq : EqOn g (fun t ↦ f2 t - 2 * c * f1 t + c ^ 2 * f0 t) (Ioi 0) := by
    intro t ht; have ht_pos : 0 < t := mem_Ioi.mp ht
    have hr1 : t ^ (x - 1) * t ^ (1 / 2 : ℝ) = t ^ ((x + 1 / 2) - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hr2 : t ^ (x - 1) * (t ^ (1 / 2 : ℝ)) ^ 2 = t ^ ((x + 1) - 1) := by
      rw [sq, ← mul_assoc, hr1, ← Real.rpow_add ht_pos]; congr 1; ring
    dsimp [g, f0, f1, f2]; linear_combination Real.exp (-t) * hr2 - 2 * c * Real.exp (-t) * hr1
  have hint_g : IntegrableOn g (Ioi 0) :=
    ((hint2.sub (hint1.const_mul (2 * c))).add (hint0.const_mul (c ^ 2))).congr_fun
      hg_eq.symm measurableSet_Ioi
  have hsupp : Function.support g ∩ Ioi 0 = Ioi 0 \ {c ^ 2} := by
    ext t; simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hg0, ht⟩ ↦ ⟨ht, fun htc ↦ hg0 ?_⟩, fun ⟨ht, htc⟩ ↦ ⟨fun hg0 ↦ htc ?_, ht⟩⟩
    · dsimp [g]; rw [← Real.sqrt_eq_rpow, htc, Real.sqrt_sq hc_pos.le, sub_self]; ring
    · dsimp [g] at hg0
      have hsq0 : (t ^ (1 / 2 : ℝ) - c) ^ 2 = 0 :=
        (mul_eq_zero.mp hg0).resolve_left
          (mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos ht _).ne')
      rw [← Real.sq_sqrt ht.le, Real.sqrt_eq_rpow, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
  have hpos_int : 0 < ∫ t in Ioi 0, g t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [hsupp, measure_sdiff_null (measure_singleton (c ^ 2)), Real.volume_Ioi,
        ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_lt_top
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ ?_
      dsimp [g]; have := (Real.exp_pos (-t)).le; have := (Real.rpow_pos_of_pos ht (x - 1)).le
      have := sq_nonneg (t ^ (1 / 2 : ℝ) - c); positivity
    · exact hint_g
  have hval_int : ∫ t in Ioi 0, g t =
      Real.Gamma (x + 1) - 2 * c * Real.Gamma (x + 1 / 2) + c ^ 2 * Real.Gamma x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_eq,
      integral_add (f := fun t ↦ f2 t - 2 * c * f1 t) (g := fun t ↦ c ^ 2 * f0 t)
        (hint2.sub (hint1.const_mul (2 * c))) (hint0.const_mul (c ^ 2)),
      integral_sub (f := f2) (g := fun t ↦ 2 * c * f1 t) hint2 (hint1.const_mul (2 * c)),
      integral_const_mul, integral_const_mul]
    dsimp only [f0, f1, f2]
    rw [← Real.Gamma_eq_integral hx_one, ← Real.Gamma_eq_integral hx_half,
      ← Real.Gamma_eq_integral hx]
  rw [hval_int] at hpos_int
  have hclear :
      (Real.Gamma (x + 1) - 2 * c * Real.Gamma (x + 1 / 2) + c ^ 2 * Real.Gamma x) * Real.Gamma x =
        Real.Gamma x * Real.Gamma (x + 1) - Real.Gamma (x + 1 / 2) ^ 2 := by
    dsimp [c]; field_simp [hGx.ne']; ring
  nlinarith

/-- **Theorem C (part 2)**: for every `x > 0`, `Γ'(x) / Γ(x) < log x`. -/
theorem logDeriv_Gamma_lt_log {x : ℝ} (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x < Real.log x := by
  have hx_half : 0 < x + 1 / 2 := by linarith
  have hsl := Real.convexOn_log_Gamma.deriv_le_slope (mem_Ioi.mpr hx) (mem_Ioi.mpr hx_half)
    (by linarith) (differentiableAt_log_Gamma_of_pos hx)
  rw [slope_def_field, Function.comp_def,
    deriv.log (differentiableAt_real_Gamma_of_pos hx) (Real.Gamma_pos_of_pos hx).ne',
    show x + 1 / 2 - x = (1 / 2 : ℝ) by ring, div_div_eq_mul_div, div_one] at hsl
  have hsq := sq_Gamma_add_half_lt hx
  rw [Real.Gamma_add_one hx.ne'] at hsq
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxh : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos hx_half
  have hlog_sq :
      2 * Real.log (Real.Gamma (x + 1 / 2)) < Real.log x + 2 * Real.log (Real.Gamma x) := by
    have h1 := Real.log_lt_log (by positivity : 0 < Real.Gamma (x + 1 / 2) ^ 2) hsq
    rw [Real.log_pow, Real.log_mul hGx.ne' (mul_pos hx hGx).ne',
      Real.log_mul hx.ne' hGx.ne'] at h1
    push_cast at h1; linarith
  linarith

end Papers.arxiv_2105_10710
