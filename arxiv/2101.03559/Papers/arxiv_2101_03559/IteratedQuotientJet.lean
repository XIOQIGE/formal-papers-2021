/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2101_03559.HyperbolicQuotient

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Taylor-Jet Evaluations of Iterated Hyperbolic Difference Quotients

Formalizes the origin-fixing specializations, first and second derivatives, hyperbolic derivatives,
sharp second-derivative correction with counterexample for `(\Delta_0 f)''(0)`, order-`k`
origin-vanishing evaluations, and multiplicity-`k` interior fixed-point jet evaluations of
`hypDiffQuot`, `iterHypDiffQuot`, and `iterHypDiffQuotTuple`, proved under standard Lean axioms.

## Main declarations

* `hypDiffQuot_zero_of_map_zero`,
  `hypDiffQuot_zero_zero_of_map_zero`,
  `hypDiffQuot_ne_zero_zero_of_map_zero`,
  `iterHypDiffQuot_two_zero_of_map_zero`,
  `iterHypDiffQuot_two_zero_denominators_ne_zero`: origin-fixing quotients.
* `deriv_hypDiffQuot_of_ne`, `deriv_hypDiffQuot_zero_of_ne`,
  `hypDeriv_hypDiffQuot_zero_of_ne`,
  `one_sub_norm_hypDiffQuot_sq_pos`, `deriv_hypDiffQuot_zero_zero`,
  `deriv_hypDiffQuot_zero_zero_eq_deriv`,
  `hypDeriv_hypDiffQuot_zero_zero`,
  `hypDeriv_hypDiffQuot_zero_zero_eq_deriv`: derivatives and hyperbolic
  derivatives of `hypDiffQuot`.
* `iteratedDeriv_two_hypDiffQuot_zero_zero`,
  `hypDeriv_iterHypDiffQuot_two_zero_zero`,
  `one_sub_norm_hypDeriv_hypDiffQuot_zero_sq_pos`,
  `iteratedDeriv_two_hypDiffQuot_zero_counterexample`: sharp second derivative
  `(\Delta_0 f)''(0)`, `(\Delta_{0,0} f)^h(0)`, and counterexample for `(\Delta_0 f)''(0)`.
* `iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero`,
  `iterHypDiffQuotTuple_zero_const_of_iteratedDeriv_eq_zero`,
  `not_isBlaschkeOfDegree_lt_of_iteratedDeriv_eq_zero`,
  `mapsTo_iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero`:
  order-`k` origin-vanishing formulas and Blaschke-degree bounds.
* `exists_analyticOnNhd_iterHypDiffQuot_replicate_eq`,
  `iterHypDiffQuot_replicate_apply_self_eq_zero`,
  `iterHypDiffQuot_replicate_apply_self`,
  `iterHypDiffQuotTuple_const_apply_self_eq_zero`,
  `iterHypDiffQuotTuple_const_apply_self`,
  `not_isBlaschkeOfDegree_lt_of_fixedPt_iteratedDeriv_eq_zero`,
  `norm_iterHypDiffQuot_replicate_apply_self_lt_one`:
  multiplicity-`k` interior fixed-point jet evaluations and Blaschke-degree bounds.

## Source correspondence

Corresponds to Sections 3 and 4 of Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`):
* `\label{eq:1.recall}`: `hypDiffQuot_zero_of_map_zero`, `hypDiffQuot_zero_zero_of_map_zero`,
  `hypDiffQuot_ne_zero_zero_of_map_zero`.
* `\label{eq:2.dzh}` & off-diagonal derivatives: `deriv_hypDiffQuot_of_ne`,
  `deriv_hypDiffQuot_zero_of_ne`, `hypDeriv_hypDiffQuot_zero_of_ne`,
  `deriv_hypDiffQuot_zero_zero`, `hypDeriv_hypDiffQuot_zero_zero`.
* Second-order evaluation at `0`: `iteratedDeriv_two_hypDiffQuot_zero_zero`,
  `hypDeriv_iterHypDiffQuot_two_zero_zero`, `iteratedDeriv_two_hypDiffQuot_zero_counterexample`,
  `iterHypDiffQuot_two_zero_of_map_zero`.
* `\label{eq:2.Ok}`: `iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero`,
  `iterHypDiffQuotTuple_zero_const_of_iteratedDeriv_eq_zero`.
* `\label{eq:2.CPzuno}`: `exists_analyticOnNhd_iterHypDiffQuot_replicate_eq`,
  `iterHypDiffQuot_replicate_apply_self_eq_zero`, `iterHypDiffQuot_replicate_apply_self`,
  `iterHypDiffQuotTuple_const_apply_self_eq_zero`, `iterHypDiffQuotTuple_const_apply_self`.

## Formalization notes

* Section 4 (`arXiv:2101.03559`, line 1290): the text prints
  `(\Delta_0 f)''(0) = \frac{1}{1-|f(0)|^2}[\frac{1}{3}f'''(0) + 2\overline{f(0)}f^h(0)f''(0) +
  \overline{f(0)}^2 f^h(0)^2 f'(0)]`, omitting a factor of `2` in the third bracketed term.
  The sharp identity with `2\overline{f(0)}^2 f^h(0)^2 f'(0)` is proved in
  `iteratedDeriv_two_hypDiffQuot_zero_zero`, and `iteratedDeriv_two_hypDiffQuot_zero_counterexample`
  shows that `f(z) = (1 + z)/2` satisfies all hypotheses with `(\Delta_0 f)''(0) = 4/27` while
  the printed un-doubled expression evaluates to `2/27`.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Analytic Slope Iteration and Power-Factor Derivatives -/

section SlopeTools

private lemma iteratedDeriv_dslope_div_factorial {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) (n : ℕ) :
    iteratedDeriv n (dslope g z₀) z₀ / (n.factorial : ℂ) =
      iteratedDeriv (n + 1) g z₀ / ((n + 1).factorial : ℂ) := by
  have heq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n)
    ((hg.dslope z₀).hasFPowerSeriesAt.eq_formalMultilinearSeries hg.hasFPowerSeriesAt.dslope_fslope)
  simpa [FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars] using heq

private lemma iteratedDeriv_iterate_dslope_div_factorial {g : ℂ → ℂ} {z₀ : ℂ}
    (hg : AnalyticAt ℂ g z₀) :
    ∀ m n : ℕ, iteratedDeriv n ((Function.swap dslope z₀)^[m] g) z₀ / (n.factorial : ℂ) =
      iteratedDeriv (n + m) g z₀ / ((n + m).factorial : ℂ)
  | 0, _ => by simp
  | m + 1, n => by
    have hprev : AnalyticAt ℂ ((Function.swap dslope z₀)^[m] g) z₀ := by
      clear n; induction m with
      | zero => exact hg
      | succ _ ih => simpa only [Function.iterate_succ_apply'] using ih.dslope z₀
    have hswap : Function.swap dslope z₀ ((Function.swap dslope z₀)^[m] g) =
        dslope ((Function.swap dslope z₀)^[m] g) z₀ := rfl
    rw [Function.iterate_succ_apply', hswap, iteratedDeriv_dslope_div_factorial hprev n,
      iteratedDeriv_iterate_dslope_div_factorial hg m (n + 1),
      show n + 1 + m = n + (m + 1) by omega]

private lemma iterate_dslope_apply_self {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) (m : ℕ) :
    (Function.swap dslope z₀)^[m] g z₀ = iteratedDeriv m g z₀ / (m.factorial : ℂ) := by
  simpa using iteratedDeriv_iterate_dslope_div_factorial hg m 0

private lemma analyticOnNhd_iterate_dslope {g : ℂ → ℂ} {s : Set ℂ} (hg : AnalyticOnNhd ℂ g s)
    (z₀ : ℂ) : ∀ m : ℕ, AnalyticOnNhd ℂ ((Function.swap dslope z₀)^[m] g) s
  | 0 => hg
  | m + 1 => by
    simpa only [Function.iterate_succ_apply'] using (analyticOnNhd_iterate_dslope hg z₀ m).dslope z₀

private lemma deriv_pow_sub_mul_of_analyticAt {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀) :
    ∀ t : ℕ, 1 ≤ t → deriv (fun z ↦ (z - z₀) ^ t * F z) z₀ = if t = 1 then F z₀ else 0
  | 0, ht => absurd ht (by omega)
  | 1, _ => by
    have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ 1) 1 z₀ := by
      simpa using (hasDerivAt_id z₀).sub_const z₀
    rw [(h1.fun_mul hF.differentiableAt.hasDerivAt).deriv]; simp
  | m + 2, _ => by
    have h1 : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ (m + 2))
        (((m + 2 : ℕ) : ℂ) * (z₀ - z₀) ^ (m + 1) * 1) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).pow (m + 2)
    rw [(h1.fun_mul hF.differentiableAt.hasDerivAt).deriv]; simp

private lemma not_isBlaschkeOfDegree_of_replicate_apply_eq_zero {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {d : ℕ} (hzero : 1 ≤ d → iterHypDiffQuot f (List.replicate d z₀) z₀ = 0) :
    ¬ IsBlaschkeOfDegree f d := by
  intro hfB; cases d with
  | zero => exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps hfB
  | succ d' =>
    have hstep : ∀ m ≤ d' + 1,
        IsBlaschkeOfDegree (iterHypDiffQuot f (List.replicate m z₀)) (d' + 1 - m) := by
      intro m hm; induction m with
      | zero => simpa using hfB
      | succ m ih =>
        have hBm := ih (Nat.le_of_succ_le hm); have hd_pos : 1 ≤ d' + 1 - m := by omega
        rw [List.replicate_succ, iterHypDiffQuot_cons]
        simpa [show d' + 1 - (m + 1) = d' + 1 - m - 1 by omega] using
          (isBlaschkeOfDegree_iff_forall_hypDiffQuot hBm.differentiableOn_ball
            (hBm.mapsTo_ball hd_pos) hd_pos).mp hBm z₀ hz₀
    have hB0 : IsBlaschkeOfDegree (iterHypDiffQuot f (List.replicate (d' + 1) z₀)) 0 := by
      simpa using hstep (d' + 1) le_rfl
    obtain ⟨c, hc_norm, hceq⟩ := isBlaschkeOfDegree_zero_iff.mp hB0
    have hval := hceq hz₀; dsimp only at hval
    rw [hzero (Nat.succ_pos d')] at hval; rw [← hval, norm_zero] at hc_norm; norm_num at hc_norm

end SlopeTools

/-! ### Section 2: Origin-Fixing First and Second Difference Quotients -/

section OriginFixing

/-- When `f 0 = 0`, `hypDiffQuot f z 0` equals `deriv f 0` at `z = 0` and `f z / z` for `z ≠ 0`. -/
theorem hypDiffQuot_zero_of_map_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) (z : ℂ) :
    hypDiffQuot f z 0 = if z = 0 then deriv f 0 else f z / z := by
  by_cases hz : z = 0
  · subst hz; simp [hypDiffQuot_self, hypDeriv_def, hf0]
  · simp [hypDiffQuot_of_ne f hz, hf0, hz]

/-- Specialized origin value of `hypDiffQuot_zero_of_map_zero` at `z = 0`. -/
theorem hypDiffQuot_zero_zero_of_map_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    hypDiffQuot f 0 0 = deriv f 0 := by simpa using hypDiffQuot_zero_of_map_zero hf0 0

/-- Specialized off-origin value of `hypDiffQuot_zero_of_map_zero` for `z ≠ 0`. -/
theorem hypDiffQuot_ne_zero_zero_of_map_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    hypDiffQuot f z 0 = f z / z := by simp [hypDiffQuot_zero_of_map_zero hf0, hz]

private lemma hypDiffQuot_zero_eq_dslope_of_map_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    (fun z ↦ hypDiffQuot f z 0) = dslope f 0 := by
  ext z; rw [hypDiffQuot_zero_of_map_zero hf0 z]; by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right (fun h ↦ absurd h hz), dslope_of_ne _ hz, slope_def_field, sub_zero, hf0,
      sub_zero]

/-- Off-origin specialization of `iterHypDiffQuot f [0, 0] z` when `f 0 = 0`. -/
theorem iterHypDiffQuot_two_zero_ne_of_map_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    iterHypDiffQuot f [0, 0] z =
      ((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z)) := by
  rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]; dsimp only
  rw [hypDiffQuot_of_ne _ hz, hypDiffQuot_zero_zero_of_map_zero hf0,
    hypDiffQuot_ne_zero_zero_of_map_zero hf0 hz]
  simp only [map_zero, zero_mul, sub_zero, div_one]; ring

/-- Origin specialization of `iterHypDiffQuot f [0, 0] 0` when `f` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and `f 0 = 0`. -/
theorem iterHypDiffQuot_two_zero_zero_of_map_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    iterHypDiffQuot f [0, 0] 0 = iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ)) := by
  have hfan : AnalyticAt ℂ f 0 := (hf.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
  have hd : deriv (fun w ↦ hypDiffQuot f w 0) 0 = iteratedDeriv 2 f 0 / 2 := by
    rw [hypDiffQuot_zero_eq_dslope_of_map_zero hf0]
    simpa [Nat.factorial] using iteratedDeriv_dslope_div_factorial hfan 1
  rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]; dsimp only
  rw [hypDiffQuot_self, hypDeriv_def, hypDiffQuot_zero_zero_of_map_zero hf0, hd]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_div]
  push_cast; rw [← div_eq_mul_inv, div_div]

/-- Combined formula for `iterHypDiffQuot f [0, 0] z` when `f` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and `f 0 = 0`. -/
theorem iterHypDiffQuot_two_zero_of_map_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (z : ℂ) :
    iterHypDiffQuot f [0, 0] z =
      if z = 0 then iteratedDeriv 2 f 0 / (2 * ((1 - ‖deriv f 0‖ ^ 2 : ℝ) : ℂ))
      else ((f z / z - deriv f 0) / z) / (1 - starRingEnd ℂ (deriv f 0) * (f z / z)) := by
  by_cases hz : z = 0
  · subst hz; simpa using iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0
  · simp [hz, iterHypDiffQuot_two_zero_ne_of_map_zero hf0 hz]

/-- Nonvanishing of both denominators in `iterHypDiffQuot_two_zero_of_map_zero` for a
non-automorphism holomorphic self-map of `Metric.ball (0 : ℂ) 1` fixing `0`. -/
theorem iterHypDiffQuot_two_zero_denominators_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖deriv f 0‖ ^ 2 ∧ (z ≠ 0 → 1 - starRingEnd ℂ (deriv f 0) * (f z / z) ≠ 0) := by
  have hd_ball : deriv f 0 ∈ ball (0 : ℂ) 1 := by
    rw [← hypDiffQuot_zero_zero_of_map_zero hf0]
    exact mem_ball_zero_iff.mpr (norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut
      (mem_ball_self one_pos) (mem_ball_self one_pos))
  refine ⟨TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hd_ball), fun hzne ↦ ?_⟩
  have hfz_ball : f z / z ∈ ball (0 : ℂ) 1 := by
    rw [← hypDiffQuot_ne_zero_zero_of_map_zero hf0 hzne]
    exact mem_ball_zero_iff.mpr
      (norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut hz (mem_ball_self one_pos))
  exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hfz_ball hd_ball

end OriginFixing

/-! ### Section 3: Derivatives, Hyperbolic Derivatives, and Second-Derivative Repair -/

section DerivativesAndRepair

/-- Off-diagonal derivative of `ζ ↦ hypDiffQuot f ζ w₀` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_hypDiffQuot_of_ne {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z w₀ : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hne : z ≠ w₀) :
    deriv (fun ζ ↦ hypDiffQuot f ζ w₀) z =
      ((deriv f z * (z - w₀) - (f z - f w₀)) / (z - w₀) ^ 2) *
          ((1 - starRingEnd ℂ w₀ * z) / (1 - starRingEnd ℂ (f w₀) * f z)) +
        ((f z - f w₀) / (z - w₀)) *
          ((-starRingEnd ℂ w₀ * (1 - starRingEnd ℂ (f w₀) * f z) +
            (1 - starRingEnd ℂ w₀ * z) * starRingEnd ℂ (f w₀) * deriv f z) /
              (1 - starRingEnd ℂ (f w₀) * f z) ^ 2) := by
  let A : ℂ → ℂ := fun ζ ↦ (f ζ - f w₀) / (ζ - w₀)
  let B : ℂ → ℂ := fun ζ ↦ (1 - starRingEnd ℂ w₀ * ζ) / (1 - starRingEnd ℂ (f w₀) * f ζ)
  have hev : (fun ζ ↦ hypDiffQuot f ζ w₀) =ᶠ[𝓝 z] (A * B) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with ζ hζne
    change hypDiffQuot f ζ w₀ = A ζ * B ζ; rw [hypDiffQuot_of_ne f hζne]; dsimp only [A, B]
    rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hf_at := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hA : HasDerivAt A ((deriv f z * (z - w₀) - (f z - f w₀) * 1) / (z - w₀) ^ 2) z :=
    (hf_at.sub_const (f w₀)).div ((hasDerivAt_id z).sub_const w₀) (sub_ne_zero.mpr hne)
  have hnumB : HasDerivAt (fun ζ : ℂ ↦ 1 - starRingEnd ℂ w₀ * ζ) (-(starRingEnd ℂ w₀)) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ w₀)).const_sub 1
  have hdenB : HasDerivAt (fun ζ : ℂ ↦ 1 - starRingEnd ℂ (f w₀) * f ζ)
      (-(starRingEnd ℂ (f w₀) * deriv f z)) z := by
    simpa using (hf_at.const_mul (starRingEnd ℂ (f w₀))).const_sub 1
  have hB : HasDerivAt B ((-(starRingEnd ℂ w₀) * (1 - starRingEnd ℂ (f w₀) * f z) -
      (1 - starRingEnd ℂ w₀ * z) * (-(starRingEnd ℂ (f w₀) * deriv f z))) /
        (1 - starRingEnd ℂ (f w₀) * f z) ^ 2) z :=
    hnumB.div hdenB (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hmaps hz) (hmaps hw₀))
  rw [hev.deriv_eq, (hA.mul hB).deriv]; dsimp only [A, B]; ring

/-- Derivative of `ζ ↦ hypDiffQuot f ζ w₀` at `0` for `w₀ ∈ Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem deriv_hypDiffQuot_zero_of_ne {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hne : w₀ ≠ 0) :
    deriv (fun ζ ↦ hypDiffQuot f ζ w₀) 0 =
      ((f w₀ - f 0 - deriv f 0 * w₀) / w₀ ^ 2) * (1 / (1 - starRingEnd ℂ (f w₀) * f 0)) +
        ((f w₀ - f 0) / w₀) *
          ((starRingEnd ℂ (f w₀) * deriv f 0 -
            starRingEnd ℂ w₀ * (1 - starRingEnd ℂ (f w₀) * f 0)) /
              (1 - starRingEnd ℂ (f w₀) * f 0) ^ 2) := by
  rw [deriv_hypDiffQuot_of_ne hf hmaps (mem_ball_self one_pos) hw₀ hne.symm]; ring

/-- Hyperbolic derivative of `ζ ↦ hypDiffQuot f ζ w₀` at `0` for
`w₀ ∈ Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem hypDeriv_hypDiffQuot_zero_of_ne {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hne : w₀ ≠ 0) :
    hypDeriv (fun ζ ↦ hypDiffQuot f ζ w₀) 0 =
      (((1 - ‖hypDiffQuot f 0 w₀‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (((f w₀ - f 0 - deriv f 0 * w₀) / w₀ ^ 2) * (1 / (1 - starRingEnd ℂ (f w₀) * f 0)) +
          ((f w₀ - f 0) / w₀) *
            ((starRingEnd ℂ (f w₀) * deriv f 0 -
              starRingEnd ℂ w₀ * (1 - starRingEnd ℂ (f w₀) * f 0)) /
                (1 - starRingEnd ℂ (f w₀) * f 0) ^ 2)) := by
  rw [hypDeriv_def, deriv_hypDiffQuot_zero_of_ne hf hmaps hw₀ hne]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_div, Complex.ofReal_inv,
    mul_comm]

/-- For a non-automorphism holomorphic self-map of `Metric.ball (0 : ℂ) 1`, the defect
`1 - ‖hypDiffQuot f z w‖ ^ 2` is strictly positive on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_norm_hypDiffQuot_sq_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖hypDiffQuot f z w‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
    (norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut hz hw)

private lemma one_sub_conj_self_eq_ofReal (w : ℂ) :
    (1 : ℂ) - starRingEnd ℂ w * w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

private lemma one_sub_norm_sq_f0_ne_zero {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) : ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
    (mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos)))).ne'

private lemma one_sub_norm_sq_f0_mul_hypDeriv {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * hypDeriv f 0 = deriv f 0 := by
  have hd_ne := one_sub_norm_sq_f0_ne_zero hmaps
  rw [hypDeriv_def]; simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_div]
  push_cast at hd_ne ⊢; field_simp [hd_ne]

private lemma iteratedDeriv_one_sub_conj_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {c : ℂ} {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (fun z ↦ 1 - c * f z) 0 = -c * iteratedDeriv m f 0 := by
  have hfan : ContDiffAt ℂ m f 0 :=
    ((hf.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [iteratedDeriv_const_sub (Nat.succ_pos k), iteratedDeriv_neg, iteratedDeriv_const_mul c hfan]
  ring

private lemma iteratedDeriv_id_mul_hypDiffQuot {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (m : ℕ) :
    iteratedDeriv (m + 1) (fun z ↦ z * hypDiffQuot f z 0) 0 =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (fun z ↦ hypDiffQuot f z 0) 0 := by
  let g : ℂ → ℂ := fun z ↦ hypDiffQuot f z 0
  have hg_an : AnalyticAt ℂ g 0 :=
    analyticOnNhd_hypDiffQuot hf hmaps (mem_ball_self one_pos) 0 (mem_ball_self one_pos)
  have hid_cd : ContDiffAt ℂ (m + 1) (id : ℂ → ℂ) 0 := contDiffAt_id
  have hmul := iteratedDeriv_mul hid_cd hg_an.contDiffAt
  change iteratedDeriv (m + 1) (id * g) 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m g 0
  rw [hmul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, id_eq, zero_mul,
    add_zero]
  rw [Finset.sum_eq_single 0]
  · simp [iteratedDeriv_id]
  · intro i _ hine; simp [iteratedDeriv_id, hine]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

private lemma leibniz_hypDiffQuot_zero_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℂ) * iteratedDeriv i (fun z ↦ 1 - starRingEnd ℂ (f 0) * f z) 0 *
        iteratedDeriv (n - i) (fun z ↦ z * hypDiffQuot f z 0) 0 = iteratedDeriv n f 0 := by
  let A : ℂ → ℂ := fun z ↦ 1 - starRingEnd ℂ (f 0) * f z
  let B : ℂ → ℂ := fun z ↦ z * hypDiffQuot f z 0
  have hf_cd : ContDiffAt ℂ n f 0 :=
    ((hf.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
  have hA_cd : ContDiffAt ℂ n A 0 := contDiffAt_const.sub (contDiffAt_const.mul hf_cd)
  have hg_an := analyticOnNhd_hypDiffQuot hf hmaps (mem_ball_self one_pos) 0 (mem_ball_self one_pos)
  have hB_cd : ContDiffAt ℂ n B 0 := contDiffAt_id.mul hg_an.contDiffAt
  have hev : (A * B) =ᶠ[𝓝 0] (fun z ↦ f z - f 0) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hfac := blaschkeFactor_mul_hypDiffQuot f hz (mem_ball_self one_pos)
    rw [Complex.blaschkeFactor_zero, Complex.blaschkeFactor_def] at hfac
    have hden := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hmaps hz)
      (hmaps (mem_ball_self one_pos))
    change A z * B z = f z - f 0; dsimp only [A, B]; rw [hfac, mul_div_cancel₀ _ hden]
  have heq := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hA_cd hB_cd, iteratedDeriv_fun_sub hf_cd contDiffAt_const,
    iteratedDeriv_const, ite_eq_right (fun h ↦ absurd h (by omega)), sub_zero] at heq
  exact heq

private lemma iteratedDeriv_id_mul_hypDiffQuot_zero_three {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    iteratedDeriv 1 (fun z ↦ z * hypDiffQuot f z 0) 0 = hypDeriv f 0 ∧
      iteratedDeriv 2 (fun z ↦ z * hypDiffQuot f z 0) 0 =
        2 * deriv (fun z ↦ hypDiffQuot f z 0) 0 ∧
      iteratedDeriv 3 (fun z ↦ z * hypDiffQuot f z 0) 0 =
        3 * iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 :=
  ⟨by simpa [hypDiffQuot_self] using iteratedDeriv_id_mul_hypDiffQuot hf hmaps 0,
    by simpa using iteratedDeriv_id_mul_hypDiffQuot hf hmaps 1,
    by simpa using iteratedDeriv_id_mul_hypDiffQuot hf hmaps 2⟩

/-- Derivative of `z ↦ hypDiffQuot f z 0` at `0` in terms of `hypDeriv f 0`. -/
theorem deriv_hypDiffQuot_zero_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    deriv (fun z ↦ hypDiffQuot f z 0) 0 =
      iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
        starRingEnd ℂ (f 0) * hypDeriv f 0 ^ 2 := by
  have heq2 := leibniz_hypDiffQuot_zero_eq hf hmaps (by decide : 1 ≤ 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heq2
  have hd_ne := one_sub_norm_sq_f0_ne_zero hmaps
  have hf'_eq := one_sub_norm_sq_f0_mul_hypDeriv hmaps
  obtain ⟨hB1, hB2, _⟩ := iteratedDeriv_id_mul_hypDiffQuot_zero_three hf hmaps
  simp only [Nat.sub_self, iteratedDeriv_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, Nat.cast_one, Nat.cast_ofNat] at heq2
  rw [hB1, hB2, one_sub_conj_self_eq_ofReal (f 0),
    iteratedDeriv_one_sub_conj_mul hf (c := starRingEnd ℂ (f 0)) (le_refl 1),
    iteratedDeriv_one, ← hf'_eq] at heq2
  simp only [zero_mul, mul_zero, add_zero] at heq2
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd_ne)
  calc 2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * deriv (fun z ↦ hypDiffQuot f z 0) 0
      = iteratedDeriv 2 f 0 + 2 * starRingEnd ℂ (f 0) * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) *
          hypDeriv f 0 ^ 2 := by linear_combination heq2
    _ = 2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (f 0) * hypDeriv f 0 ^ 2) := by field_simp [hd_ne]

/-- Derivative of `z ↦ hypDiffQuot f z 0` at `0` in terms of `deriv f 0`. -/
theorem deriv_hypDiffQuot_zero_zero_eq_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    deriv (fun z ↦ hypDiffQuot f z 0) 0 =
      iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
        starRingEnd ℂ (f 0) * deriv f 0 ^ 2 / (((1 - ‖f 0‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [deriv_hypDiffQuot_zero_zero hf hmaps, hypDeriv_def]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_div]
  rw [mul_pow, Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow]; ring

/-- Hyperbolic derivative of `z ↦ hypDiffQuot f z 0` at `0` in terms of `hypDeriv f 0`. -/
theorem hypDeriv_hypDiffQuot_zero_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    hypDeriv (fun z ↦ hypDiffQuot f z 0) 0 =
      (((1 - ‖hypDeriv f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (f 0) * hypDeriv f 0 ^ 2) := by
  rw [hypDeriv_def, deriv_hypDiffQuot_zero_zero hf hmaps, hypDiffQuot_self]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_div, Complex.ofReal_inv,
    mul_comm]

/-- Hyperbolic derivative of `z ↦ hypDiffQuot f z 0` at `0` in terms of `deriv f 0`. -/
theorem hypDeriv_hypDiffQuot_zero_zero_eq_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    hypDeriv (fun z ↦ hypDiffQuot f z 0) 0 =
      (((1 - ‖hypDeriv f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (f 0) * deriv f 0 ^ 2 / (((1 - ‖f 0‖ ^ 2) ^ 2 : ℝ) : ℂ)) := by
  rw [hypDeriv_hypDiffQuot_zero_zero hf hmaps, ← deriv_hypDiffQuot_zero_zero hf hmaps,
    deriv_hypDiffQuot_zero_zero_eq_deriv hf hmaps]

/-- Repaired second derivative `(\Delta_0 f)''(0)` for a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` (supplying the factor of `2` missing in the third term on line 1290 of
`arXiv:2101.03559`). -/
theorem iteratedDeriv_two_hypDiffQuot_zero_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 =
      (((1 - ‖f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (iteratedDeriv 3 f 0 / 3 +
          2 * starRingEnd ℂ (f 0) * hypDeriv f 0 * iteratedDeriv 2 f 0 +
          2 * starRingEnd ℂ (f 0) ^ 2 * hypDeriv f 0 ^ 2 * deriv f 0) := by
  have heq3 := leibniz_hypDiffQuot_zero_eq hf hmaps (by decide : 1 ≤ 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at heq3
  have hd_ne := one_sub_norm_sq_f0_ne_zero hmaps
  have hf'_eq := one_sub_norm_sq_f0_mul_hypDeriv hmaps
  obtain ⟨hB1, hB2, hB3⟩ := iteratedDeriv_id_mul_hypDiffQuot_zero_three hf hmaps
  simp only [Nat.sub_self, iteratedDeriv_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat] at heq3
  rw [hB1, hB2, hB3, one_sub_conj_self_eq_ofReal (f 0),
    iteratedDeriv_one_sub_conj_mul hf (c := starRingEnd ℂ (f 0)) (le_refl 1),
    iteratedDeriv_one_sub_conj_mul hf (c := starRingEnd ℂ (f 0)) (by decide : 1 ≤ 2),
    iteratedDeriv_one, deriv_hypDiffQuot_zero_zero hf hmaps] at heq3
  simp only [zero_mul, mul_zero, add_zero] at heq3
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) hd_ne)
  calc 3 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0
      = iteratedDeriv 3 f 0 + 6 * starRingEnd ℂ (f 0) * (((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) *
          hypDeriv f 0) * (iteratedDeriv 2 f 0 / (2 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ)) +
            starRingEnd ℂ (f 0) * hypDeriv f 0 ^ 2) +
          3 * starRingEnd ℂ (f 0) * iteratedDeriv 2 f 0 * hypDeriv f 0 := by
        rw [hf'_eq]; linear_combination heq3
    _ = 3 * ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) * ((((1 - ‖f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          (iteratedDeriv 3 f 0 / 3 + 2 * starRingEnd ℂ (f 0) * hypDeriv f 0 *
            iteratedDeriv 2 f 0 + 2 * starRingEnd ℂ (f 0) ^ 2 * hypDeriv f 0 ^ 2 * deriv f 0)) := by
        rw [← hf'_eq]; push_cast at hd_ne ⊢; field_simp [hd_ne]; ring

/-- Third-step hyperbolic derivative `(\Delta_{0,0} f)^h(0)` for a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` not of Blaschke degree `≤ 2`. -/
theorem hypDeriv_iterHypDiffQuot_two_zero_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnotB : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d) :
    hypDeriv (iterHypDiffQuot f [0, 0]) 0 =
      (((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 /
            (2 * ((1 - ‖hypDeriv f 0‖ ^ 2 : ℝ) : ℂ)) +
          starRingEnd ℂ (hypDeriv f 0) * hypDeriv (fun z ↦ hypDiffQuot f z 0) 0 ^ 2) := by
  have hnotAut : ¬ IsDiscAut f := by
    rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 (by decide)
  rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]
  simpa [hypDiffQuot_self] using hypDeriv_hypDiffQuot_zero_zero
    (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut (mem_ball_self one_pos))

/-- Positivity of `1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ^ 2` when `f` has no Blaschke
degree `≤ 2`. -/
theorem one_sub_norm_hypDeriv_hypDiffQuot_zero_sq_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnotB : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d) :
    0 < 1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ^ 2 := by
  have hnotAut1 : ¬ IsDiscAut f := by
    rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 (by decide)
  have hnotAut_g : ¬ IsDiscAut (fun z ↦ hypDiffQuot f z 0) := fun hg ↦
    hnotB 2 (le_refl 2) ((isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps
      (by decide : 1 ≤ 2)).mpr
      ⟨0, mem_ball_self one_pos, isBlaschkeOfDegree_one_iff_isDiscAut.mpr hg⟩)
  simpa [hypDiffQuot_self] using one_sub_norm_hypDiffQuot_sq_pos
    (differentiableOn_hypDiffQuot hf hmaps (mem_ball_self one_pos))
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut1 (mem_ball_self one_pos))
    hnotAut_g (mem_ball_self one_pos) (mem_ball_self one_pos)

/-- Explicit counterexample showing the missing factor of `2` in the printed formula for
`(\Delta_0 f)''(0)` on line 1290 of `arXiv:2101.03559`: for `f z = (1 + z) / 2`, `f` is a
holomorphic self-map of `Metric.ball (0 : ℂ) 1` and not a finite Blaschke product, yet
`iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 = 4 / 27` while the printed expression evaluates
to `2 / 27`. -/
theorem iteratedDeriv_two_hypDiffQuot_zero_counterexample :
    let f : ℂ → ℂ := fun z ↦ (1 + z) / 2
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ ¬ IsFiniteBlaschke f ∧
      iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 = 4 / 27 ∧
      (((1 - ‖f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * (iteratedDeriv 3 f 0 / 3 +
          2 * starRingEnd ℂ (f 0) * hypDeriv f 0 * iteratedDeriv 2 f 0 +
          starRingEnd ℂ (f 0) ^ 2 * hypDeriv f 0 ^ 2 * deriv f 0) = 2 / 27 ∧
      iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 ≠ (((1 - ‖f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          (iteratedDeriv 3 f 0 / 3 +
            2 * starRingEnd ℂ (f 0) * hypDeriv f 0 * iteratedDeriv 2 f 0 +
            starRingEnd ℂ (f 0) ^ 2 * hypDeriv f 0 ^ 2 * deriv f 0) := by
  dsimp only
  let f : ℂ → ℂ := fun z ↦ (1 + z) / 2
  have hf_diff : Differentiable ℂ f := ((differentiable_const 1).add differentiable_id).div_const 2
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hle : ‖1 + z‖ ≤ 1 + ‖z‖ := by simpa using norm_add_le (1 : ℂ) z
    rw [show f z = (1 + z) / 2 from rfl, norm_div, Complex.norm_ofNat]; linarith
  have hnotB : ¬ IsFiniteBlaschke f := fun hB ↦ by
    obtain ⟨η, ⟨hη_lim, hη_sph⟩, _⟩ :=
      hB.existsUnique_hasNontangentialLimit (by simp : (-1 : ℂ) ∈ sphere 0 1)
    have hfm1 : f (-1 : ℂ) = 0 := by norm_num [f]
    have hcont : Complex.HasNontangentialLimit f (-1) 0 := Complex.hasNontangentialLimit_iff.mpr
      fun M _ ↦ hfm1 ▸ (hf_diff.continuous.tendsto (-1 : ℂ)).mono_left nhdsWithin_le_nhds
    have h0_eq : (0 : ℂ) = η := hcont.unique (by simp) hη_lim
    rw [← h0_eq, mem_sphere_zero_iff_norm, norm_zero] at hη_sph; norm_num at hη_sph
  have hf0 : f 0 = 1 / 2 := by norm_num [f]
  have hdf : deriv f = fun _ : ℂ ↦ (1 / 2 : ℂ) := by
    ext z; exact (((hasDerivAt_id z).const_add 1).div_const 2).deriv
  have hdf0 : deriv f 0 = 1 / 2 := by rw [hdf]
  have hd2 : iteratedDeriv 2 f 0 = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hdf]; simp
  have hd3 : iteratedDeriv 3 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdf]; simp
  have hhyp : hypDeriv f 0 = 2 / 3 := by rw [hypDeriv_def, hdf0, hf0]; norm_num
  have h3z_ne : ∀ z ∈ ball (0 : ℂ) 1, 3 - z ≠ 0 := fun z hz h0 ↦ by
    have h : z = 3 := (sub_eq_zero.mp h0).symm; rw [mem_ball_zero_iff, h] at hz; norm_num at hz
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have hg_ev : (fun z ↦ hypDiffQuot f z 0) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ 2 / (3 - z)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [hypDiffQuot_self, hhyp]; norm_num
    · rw [hypDiffQuot_of_ne f hz0, hf0]; simp only [map_zero, zero_mul, sub_zero, div_one, f]
      rw [hconj, show 1 - (1 / 2 : ℂ) * ((1 + z) / 2) = (3 - z) / 4 by ring]
      field_simp [hz0, h3z_ne z hz]; ring
  have hg2 : iteratedDeriv 2 (fun z ↦ hypDiffQuot f z 0) 0 = 4 / 27 := by
    rw [hg_ev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv1 : deriv (fun z : ℂ ↦ 2 / (3 - z)) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ 2 / (3 - z) ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      have hd := ((hasDerivAt_const z (2 : ℂ)).fun_div
        ((hasDerivAt_const z (3 : ℂ)).fun_sub (hasDerivAt_id z)) (h3z_ne z hz)).deriv
      dsimp only [id_eq] at hd; rw [hd]; ring
    rw [hderiv1.deriv_eq]
    have hd2' := ((hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_div
      (((hasDerivAt_const (0 : ℂ) (3 : ℂ)).fun_sub (hasDerivAt_id 0)).fun_pow 2)
      (by norm_num)).deriv
    dsimp only [id_eq] at hd2'; rw [hd2']; norm_num
  have hprinted : (((1 - ‖f 0‖ ^ 2)⁻¹ : ℝ) : ℂ) * (iteratedDeriv 3 f 0 / 3 +
      2 * starRingEnd ℂ (f 0) * hypDeriv f 0 * iteratedDeriv 2 f 0 +
      starRingEnd ℂ (f 0) ^ 2 * hypDeriv f 0 ^ 2 * deriv f 0) = 2 / 27 := by
    rw [hf0, hdf0, hd2, hd3, hhyp, hconj]; norm_num
  refine ⟨hf_diff.differentiableOn, hmaps, hnotB, hg2, hprinted, ?_⟩
  rw [hg2, hprinted]; norm_num

end DerivativesAndRepair

/-! ### Section 4: Order-`k` Origin-Vanishing Evaluations -/

section OrderKOrigin

/-- Order-`k` origin-vanishing evaluation: if `f` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and `iteratedDeriv j f 0 = 0` for all `j < k`, then
`iterHypDiffQuot f (List.replicate k 0) z` equals `iteratedDeriv k f 0 / k!` at `z = 0` and
`f z / z ^ k` for `z ≠ 0`. -/
theorem iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hzero : ∀ j < k, iteratedDeriv j f 0 = 0) (z : ℂ) :
    iterHypDiffQuot f (List.replicate k 0) z =
      if z = 0 then iteratedDeriv k f 0 / (k.factorial : ℂ) else f z / z ^ k := by
  have hfan : AnalyticAt ℂ f 0 := (hf.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
  have hiter_eq : ∀ m ≤ k,
      iterHypDiffQuot f (List.replicate m 0) = (Function.swap dslope 0)^[m] f := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hm_eq := ih (Nat.le_of_succ_le hm)
      have h0 : iterHypDiffQuot f (List.replicate m 0) 0 = 0 := by
        rw [hm_eq, iterate_dslope_apply_self hfan m, hzero m hm, zero_div]
      ext w; rw [List.replicate_succ, iterHypDiffQuot_cons]; dsimp only
      rw [hypDiffQuot_zero_of_map_zero h0 w, Function.iterate_succ_apply']
      change (if w = 0 then deriv (iterHypDiffQuot f (List.replicate m 0)) 0
        else iterHypDiffQuot f (List.replicate m 0) w / w) =
          dslope ((Function.swap dslope 0)^[m] f) 0 w
      rw [hm_eq]; by_cases hw : w = 0
      · subst hw; simp
      · rw [ite_eq_right (fun h ↦ absurd h hw), dslope_of_ne _ hw, slope_def_field, sub_zero,
          show (Function.swap dslope 0)^[m] f 0 = 0 by simpa [hm_eq] using h0, sub_zero]
  rw [hiter_eq k le_rfl]; by_cases hz : z = 0
  · subst hz; simp [iterate_dslope_apply_self hfan k]
  · rw [ite_eq_right (fun h ↦ absurd h hz)]
    have hpow := pow_sub_smul_iterate_dslope_of_zero (f := f) (a := (0 : ℂ)) k
      (fun j hj ↦ by rw [iterate_dslope_apply_self hfan j, hzero j hj, zero_div]) z
    simp only [sub_zero, smul_eq_mul] at hpow
    rw [← hpow, mul_div_cancel_left₀ _ (pow_ne_zero k hz)]

/-- Tuple-indexed order-`k` origin-vanishing evaluation of `iterHypDiffQuotTuple`. -/
theorem iterHypDiffQuotTuple_zero_const_of_iteratedDeriv_eq_zero (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hzero : ∀ j < k, iteratedDeriv j f 0 = 0)
    (z : ℂ) : iterHypDiffQuotTuple f (fun _ : Fin k ↦ 0) z =
      if z = 0 then iteratedDeriv k f 0 / (k.factorial : ℂ) else f z / z ^ k := by
  rw [iterHypDiffQuotTuple_const]
  exact iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero k hf hzero z

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` vanishing to order at least `k` at `0`
cannot be a finite Blaschke product of degree strictly less than `k`. -/
theorem not_isBlaschkeOfDegree_lt_of_iteratedDeriv_eq_zero (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hzero : ∀ j < k, iteratedDeriv j f 0 = 0) : ∀ d < k, ¬ IsBlaschkeOfDegree f d := fun d hd ↦
  not_isBlaschkeOfDegree_of_replicate_apply_eq_zero hmaps (mem_ball_self one_pos) fun _ ↦ by
    rw [iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero d hf
      (fun j hj ↦ hzero j (hj.trans hd)) 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      hzero d hd, zero_div]

/-- When `f` vanishes to order at least `k` at `0` and is not a Blaschke product of degree `k`,
`iterHypDiffQuot f (List.replicate k 0)` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_iterHypDiffQuot_replicate_zero_of_iteratedDeriv_eq_zero (k : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotBk : ¬ IsBlaschkeOfDegree f k)
    (hzero : ∀ j < k, iteratedDeriv j f 0 = 0) :
    MapsTo (iterHypDiffQuot f (List.replicate k 0)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ hd.lt_or_eq.elim
    (not_isBlaschkeOfDegree_lt_of_iteratedDeriv_eq_zero k hf hmaps hzero d) (· ▸ hnotBk)
  exact mapsTo_iterHypDiffQuot_ball hf hmaps hnotB
    (fun _ hw ↦ by simp only [List.mem_replicate] at hw; rw [hw.2]; exact mem_ball_self one_pos)
    (by simp)

end OrderKOrigin

/-! ### Section 5: Multiplicity-`k` Interior Fixed-Point Jet Evaluations -/

section FixedPointJet

private lemma fixedPt_jet_step {g F : ℂ → ℂ} {z₀ : ℂ} {t : ℕ} (ht : 1 ≤ t)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1))
    (hg : ∀ z ∈ ball (0 : ℂ) 1, g z = (z - z₀) ^ t * F z) :
    ∀ z ∈ ball (0 : ℂ) 1,
      hypDiffQuot g z z₀ = (z - z₀) ^ (t - 1) * ((1 - starRingEnd ℂ z₀ * z) * F z) := by
  intro z hz
  have hg_z₀ : g z₀ = 0 := by rw [hg z₀ hz₀, sub_self, zero_pow (by omega), zero_mul]
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    have hd_eq : deriv g z = deriv (fun w ↦ (w - z) ^ t * F w) z :=
      Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_ball.mem_nhds hz₀) hg)
    rw [hypDiffQuot_self, hypDeriv_def, hg_z₀, norm_zero, zero_pow (by norm_num), sub_zero,
      div_one, hd_eq, deriv_pow_sub_mul_of_analyticAt (hF z hz₀) t ht]
    by_cases ht1 : t = 1
    · rw [ht1, Nat.sub_self, pow_zero, one_mul, ← one_sub_conj_self_eq_ofReal z]; simp [mul_comm]
    · rw [ite_eq_right (fun h ↦ absurd h ht1), zero_mul, sub_self, zero_pow (by omega), zero_mul]
  · rw [hypDiffQuot_of_ne g hzz₀, hg_z₀, hg z hz]; simp only [sub_zero, map_zero, zero_mul, div_one]
    have hpow : (z - z₀) ^ t = (z - z₀) * (z - z₀) ^ (t - 1) := by
      conv_lhs => rw [show t = 1 + (t - 1) by omega, pow_add, pow_one]
    rw [hpow]
    field_simp [sub_ne_zero.mpr hzz₀, TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hz₀]

/-- Local Taylor-jet expansion of `iterHypDiffQuot f (List.replicate h z₀)` around a
multiplicity-`k` interior fixed point `z₀ ∈ Metric.ball (0 : ℂ) 1` for `1 ≤ h ≤ k`. -/
theorem exists_analyticOnNhd_iterHypDiffQuot_replicate_eq {k h : ℕ} (hk : 1 ≤ k)
    (hh₁ : 1 ≤ h) (hh₂ : h ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀)
    (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) ∧
      F z₀ = (iteratedDeriv k f z₀ / (k.factorial : ℂ)) *
        (((1 - ‖z₀‖ ^ 2) ^ (h - 1) : ℝ) : ℂ) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        iterHypDiffQuot f (List.replicate h z₀) z = (z - z₀) ^ (k - h) * F z := by
  let f₀ : ℂ → ℂ := fun z ↦ f z - z₀
  have hf₀_an : AnalyticOnNhd ℂ f₀ (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).sub analyticOnNhd_const
  have hiter_f₀ : ∀ j : ℕ, 1 ≤ j → iteratedDeriv j f₀ z₀ = iteratedDeriv j f z₀ := fun j hj ↦ by
    rw [iteratedDeriv_fun_sub ((hf.analyticOnNhd isOpen_ball z₀ hz₀).contDiffAt) contDiffAt_const,
      iteratedDeriv_const, ite_eq_right (fun h ↦ absurd h (by omega)), sub_zero]
  have hf₀_zero : ∀ j < k, iteratedDeriv j f₀ z₀ = 0 := fun j hj ↦ by
    cases j with
    | zero => simp [f₀, hfix]
    | succ m => rw [hiter_f₀ (m + 1) (Nat.succ_pos m), hzero (m + 1) (Nat.succ_pos m) hj]
  let F₀ : ℂ → ℂ := (Function.swap dslope z₀)^[k] f₀
  have hF₀_z₀ : F₀ z₀ = iteratedDeriv k f z₀ / (k.factorial : ℂ) := by
    rw [← hiter_f₀ k hk]; exact iterate_dslope_apply_self (hf₀_an z₀ hz₀) k
  have hf₀_eq : ∀ z : ℂ, f z - z₀ = (z - z₀) ^ k * F₀ z := fun z ↦ by
    have hpow := pow_sub_smul_iterate_dslope_of_zero (f := f₀) (a := z₀) k
      (fun j hj ↦ by rw [iterate_dslope_apply_self (hf₀_an z₀ hz₀) j, hf₀_zero j hj, zero_div]) z
    simpa [smul_eq_mul, f₀] using hpow.symm
  let ψ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ z₀ * z) / (1 - starRingEnd ℂ z₀ * f z)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ z₀ * f z ≠ 0 := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hmaps hz) hz₀
  have hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) := fun z hz ↦
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
      (analyticAt_const.sub (analyticAt_const.mul (hf.analyticOnNhd isOpen_ball z hz)))
      (hden_ne z hz)
  let F₁ : ℂ → ℂ := fun z ↦ F₀ z * ψ z
  have hF₁_z₀ : F₁ z₀ = iteratedDeriv k f z₀ / (k.factorial : ℂ) := by
    dsimp only [F₁, ψ]
    rw [hF₀_z₀, hfix, div_self (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₀ hz₀), mul_one]
  have hbase : ∀ z ∈ ball (0 : ℂ) 1,
      iterHypDiffQuot f (List.replicate 1 z₀) z = (z - z₀) ^ (k - 1) * F₁ z := fun z hz ↦ by
    rw [List.replicate_one, iterHypDiffQuot_singleton]; dsimp only
    by_cases hzz₀ : z = z₀
    · subst hzz₀
      have hh_eq : hypDeriv f z = deriv f z := by
        rw [hypDeriv_def, hfix, div_self (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
          (mem_ball_zero_iff.mp hz₀)).ne', Complex.ofReal_one, mul_one]
      rw [hypDiffQuot_self, hh_eq]
      rcases hk.lt_or_eq with hk_gt | rfl
      · have h0 := hzero 1 (le_refl 1) hk_gt
        rw [iteratedDeriv_one] at h0; rw [h0, sub_self, zero_pow (by omega), zero_mul]
      · simp [hF₁_z₀]
    · rw [hypDiffQuot_of_ne f hzz₀, hfix, hf₀_eq z]; dsimp only [F₁, ψ]
      have hsub_pow : (z - z₀) ^ k = (z - z₀) * (z - z₀) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [hsub_pow]; field_simp [sub_ne_zero.mpr hzz₀, hden_ne z hz,
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hz₀]
  induction h, hh₁ using Nat.le_induction with
  | base => exact ⟨F₁, (analyticOnNhd_iterate_dslope hf₀_an z₀ k).mul hψ_an, by simpa using hF₁_z₀,
      hbase⟩
  | succ m hm ih =>
    obtain ⟨F_m, hFm_an, hFm_z₀, hFm_eq⟩ := ih (Nat.le_of_succ_le hh₂)
    refine ⟨fun z ↦ (1 - starRingEnd ℂ z₀ * z) * F_m z,
      (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul hFm_an, ?_, ?_⟩
    · dsimp only
      rw [one_sub_conj_self_eq_ofReal z₀, hFm_z₀, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      push_cast; ring
    · intro z hz; rw [List.replicate_succ, iterHypDiffQuot_cons]
      simpa [show k - (m + 1) = k - m - 1 by omega] using
        fixedPt_jet_step (by omega : 1 ≤ k - m) hz₀ hFm_an hFm_eq z hz

/-- Vanishing of intermediate `iterHypDiffQuot f (List.replicate h z₀) z₀ = 0` for `1 ≤ h < k`
at a multiplicity-`k` interior fixed point `z₀`. -/
theorem iterHypDiffQuot_replicate_apply_self_eq_zero {k h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < k)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hfix : f z₀ = z₀) (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    iterHypDiffQuot f (List.replicate h z₀) z₀ = 0 := by
  obtain ⟨F, _, _, hF_eq⟩ := exists_analyticOnNhd_iterHypDiffQuot_replicate_eq
    (by omega : 1 ≤ k) hh₁ hh₂.le hf hmaps hz₀ hfix hzero
  rw [hF_eq z₀ hz₀, sub_self, zero_pow (by omega), zero_mul]

/-- Jet evaluation at a multiplicity-`k` interior fixed point `z₀ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem iterHypDiffQuot_replicate_apply_self {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hfix : f z₀ = z₀) (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    iterHypDiffQuot f (List.replicate k z₀) z₀ =
      (iteratedDeriv k f z₀ / (k.factorial : ℂ)) * (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ) := by
  obtain ⟨F, _, hF_z₀, hF_eq⟩ := exists_analyticOnNhd_iterHypDiffQuot_replicate_eq
    hk hk le_rfl hf hmaps hz₀ hfix hzero
  simpa [hF_z₀] using hF_eq z₀ hz₀

/-- Tuple-indexed vanishing of `iterHypDiffQuotTuple f (fun _ : Fin h ↦ z₀) z₀` for `1 ≤ h < k`.
-/
theorem iterHypDiffQuotTuple_const_apply_self_eq_zero {k h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < k)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hfix : f z₀ = z₀) (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    iterHypDiffQuotTuple f (fun _ : Fin h ↦ z₀) z₀ = 0 := by
  rw [iterHypDiffQuotTuple_const]
  exact iterHypDiffQuot_replicate_apply_self_eq_zero hh₁ hh₂ hf hmaps hz₀ hfix hzero

/-- Tuple-indexed jet evaluation at a multiplicity-`k` interior fixed point `z₀`. -/
theorem iterHypDiffQuotTuple_const_apply_self {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hfix : f z₀ = z₀) (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    iterHypDiffQuotTuple f (fun _ : Fin k ↦ z₀) z₀ =
      (iteratedDeriv k f z₀ / (k.factorial : ℂ)) * (((1 - ‖z₀‖ ^ 2) ^ (k - 1) : ℝ) : ℂ) := by
  rw [iterHypDiffQuotTuple_const]
  exact iterHypDiffQuot_replicate_apply_self hk hf hmaps hz₀ hfix hzero

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` with an interior fixed point `z₀` of
multiplicity at least `k` cannot be a finite Blaschke product of degree strictly less than `k`. -/
theorem not_isBlaschkeOfDegree_lt_of_fixedPt_iteratedDeriv_eq_zero {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hfix : f z₀ = z₀) (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    ∀ d < k, ¬ IsBlaschkeOfDegree f d := fun _ hd ↦
  not_isBlaschkeOfDegree_of_replicate_apply_eq_zero hmaps hz₀ fun hd1 ↦
    iterHypDiffQuot_replicate_apply_self_eq_zero hd1 hd hf hmaps hz₀ hfix hzero

/-- When `f` is not a Blaschke product of degree `k` and has an interior fixed point `z₀` of
multiplicity at least `k`, `‖iterHypDiffQuot f (List.replicate k z₀) z₀‖ < 1`. -/
theorem norm_iterHypDiffQuot_replicate_apply_self_lt_one {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotBk : ¬ IsBlaschkeOfDegree f k)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfix : f z₀ = z₀)
    (hzero : ∀ j, 1 ≤ j → j < k → iteratedDeriv j f z₀ = 0) :
    ‖iterHypDiffQuot f (List.replicate k z₀) z₀‖ < 1 := by
  have hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ hd.lt_or_eq.elim
    (not_isBlaschkeOfDegree_lt_of_fixedPt_iteratedDeriv_eq_zero hf hmaps hz₀ hfix hzero d)
    (· ▸ hnotBk)
  rcases Nat.eq_zero_or_pos (k - 1) with hk1 | _
  · have hkeq : k = 1 := by omega
    subst hkeq
    have hnotAut : ¬ IsDiscAut f := by rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotBk
    simpa [List.replicate_one, iterHypDiffQuot_singleton] using
      norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut hz₀ hz₀
  · have hmem : ∀ u ∈ List.replicate (k - 1) z₀, u ∈ ball (0 : ℂ) 1 := fun _ hw ↦ by
      simp only [List.mem_replicate] at hw; rw [hw.2]; exact hz₀
    have hlen : (List.replicate (k - 1) z₀).length ≤ k := by simp
    have hrep : List.replicate k z₀ = z₀ :: List.replicate (k - 1) z₀ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ]
    rw [hrep, iterHypDiffQuot_cons]
    exact norm_hypDiffQuot_lt_one_of_not_isDiscAut
      (differentiableOn_iterHypDiffQuot hf hmaps hnotB hmem hlen)
      (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hmem hlen)
      (not_isDiscAut_iterHypDiffQuot hf hmaps hnotB hmem (by simp; omega)) hz₀ hz₀

end FixedPointJet

end Papers.arxiv_2101_03559
