module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2103_00756.AsymptoticSpectra
public import TauCeti.Analysis.Contour.Argument.Cycle
public import TauCeti.Analysis.Contour.Argument.Principle

import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

/-!
# Spectral Contours `C₁, C₂` and Argument Principle Zero-Counting Bridge

This module formalizes under standard Lean axioms the spectral contours $C_1$ (`Fig. 8(A)`)
and $C_2$ (`Fig. 8(B)`), their containment inside `evansDomain`, their
winding numbers about $0$ (including benchmark evaluations from Section 5.3), and the Argument
Principle zero-counting bridge for analytic functions on open subsets of `evansDomain` from
Nizhum Rahman, Robert Marangell, and Dietmar Oelz, *Classification and stability analysis of
polarising and depolarising travelling wave solutions for a model of collective cell migration*
(`arXiv:2103.00756v1`).

## Main declarations

- **Half-disc contour $C_1$ (`Fig. 8(A)`)**:
  `contourC1`, `contourC1_def`,
  `contourC1_of_le`, `contourC1_of_gt`,
  `contourC1_closed`, `continuous_contourC1`,
  `isPiecewiseC1On_contourC1`, `closedHalfDiscC1`,
  `convex_closedHalfDiscC1`, `contourC1_mem_closedHalfDiscC1`,
  `closedHalfDiscC1_subset_evansDomain`,
  `contourC1_mem_evansDomain`,
  `windingNumber_contourC1_zero`,
  `contourC1_benchmark_mem_evansDomain`.
- **Half-annulus contour $C_2$ (`Fig. 8(B)`)**:
  `contourC2`, `contourC2_def`,
  `contourC2_closed`, `closedHalfAnnulusC2`,
  `contourC2_mem_closedHalfAnnulusC2`,
  `closedHalfAnnulusC2_subset_evansDomain`,
  `contourC2_mem_evansDomain`,
  `isPiecewiseC1On_contourC2`,
  `windingNumber_contourC2_zero`,
  `contourC2_benchmark_mem_evansDomain`.
- **Argument Principle zero-counting bridge (`Section 5.3`)**:
  `argumentPrinciple_zeroCount_nullHomologous`,
  `argumentPrinciple_zeroCount_starConvex`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 5.3 (`lines 613–649`, `Fig. 8`): contours $C_1$ and $C_2$ enclosing the origin (and
  avoiding the origin for $C_2$) inside the Evans analyticity domain, and the Argument Principle
  zero-counting formula.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2103_00756

/-- Counterclockwise half-disc contour $C_1(d_l, r)$ (`Fig. 8(A)`): vertical segment
$d_l + i y$ from $y = r$ down to $y = -r$ on $[0, 2 r]$, concatenated with the right semicircle
$d_l + r e^{i \theta}$ from $\theta = -\pi/2$ to $\theta = \pi/2$ on $[2 r, 2 r + \pi]$. -/
noncomputable def contourC1 (d_l r : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 2 * r then (d_l : ℂ) + Complex.I * ((r - t : ℝ) : ℂ)
  else circleMap (d_l : ℂ) r (t - 2 * r - Real.pi / 2)

theorem contourC1_def (d_l r t : ℝ) :
    contourC1 d_l r t =
      if t ≤ 2 * r then (d_l : ℂ) + Complex.I * ((r - t : ℝ) : ℂ)
      else circleMap (d_l : ℂ) r (t - 2 * r - Real.pi / 2) := by rfl

theorem contourC1_of_le {d_l r t : ℝ} (ht : t ≤ 2 * r) :
    contourC1 d_l r t = (d_l : ℂ) + Complex.I * ((r - t : ℝ) : ℂ) :=
  ite_eq_left ht

theorem contourC1_of_gt {d_l r t : ℝ} (ht : 2 * r < t) :
    contourC1 d_l r t = circleMap (d_l : ℂ) r (t - 2 * r - Real.pi / 2) :=
  ite_eq_right (not_le.mpr ht)

/-- Closedness of `contourC1 d_l r` on `[0, 2 * r + Real.pi]` for `0 ≤ r`. -/
theorem contourC1_closed {d_l r : ℝ} (hr : 0 ≤ r) :
    contourC1 d_l r 0 = contourC1 d_l r (2 * r + Real.pi) := by
  rw [contourC1_of_le (by linarith), contourC1_of_gt (by linarith [Real.pi_pos])]
  have hθ : (2 * r + Real.pi) - 2 * r - Real.pi / 2 = Real.pi / 2 := by ring
  rw [hθ, circleMap, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  simp only [sub_zero]
  ring

private lemma circleMap_neg_pi_div_two_eq (c : ℂ) (r : ℝ) :
    circleMap c r (-(Real.pi / 2)) = c - (r : ℂ) * Complex.I := by
  rw [circleMap,
    show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) by
      push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  have hdivI : (Complex.I)⁻¹ = -Complex.I := by
    rw [inv_eq_one_div, div_eq_iff Complex.I_ne_zero]; simp
  rw [hdivI]
  ring

/-- Continuity of `contourC1 d_l r` on `ℝ`. -/
theorem continuous_contourC1 (d_l r : ℝ) : Continuous (contourC1 d_l r) := by
  refine Continuous.if_le (by fun_prop)
    ((continuous_circleMap (d_l : ℂ) r).comp ((continuous_id.sub continuous_const).sub
      continuous_const))
    continuous_id continuous_const fun t ht ↦ ?_
  rw [ht, sub_self, zero_sub, circleMap_neg_pi_div_two_eq]
  push_cast; ring

/-- `contourC1 d_l r` is piecewise-$C^1$ on `[0, 2 * r + Real.pi]` whenever `0 ≤ r`. -/
theorem isPiecewiseC1On_contourC1 {d_l r : ℝ} (hr : 0 ≤ r) :
    TauCeti.IsPiecewiseC1On (contourC1 d_l r) 0 (2 * r + Real.pi) := by
  have hseg : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ (d_l : ℂ) + Complex.I * ((r - t : ℝ) : ℂ))
      0 (2 * r) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_const.add (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)))).contDiffOn
  have harc : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ circleMap (d_l : ℂ) r (t - 2 * r - Real.pi / 2)) (2 * r) (2 * r + Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_circleMap (d_l : ℂ) r).comp
        ((contDiff_id.sub contDiff_const).sub contDiff_const)).contDiffOn
  refine TauCeti.IsPiecewiseC1On.if_le hseg harc (by linarith) (by linarith [Real.pi_pos]) ?_
  rw [sub_self, zero_sub, circleMap_neg_pi_div_two_eq]
  push_cast; ring

/-- Closed convex half-disc enclosed by `contourC1 d_l r`. -/
def closedHalfDiscC1 (d_l r : ℝ) : Set ℂ :=
  {ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r}

theorem convex_closedHalfDiscC1 (d_l r : ℝ) : Convex ℝ (closedHalfDiscC1 d_l r) := by
  have h1 : Convex ℝ {ζ : ℂ | d_l ≤ ζ.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    calc
      d_l = (a + b) * d_l := by rw [hab, one_mul]
      _ = a * d_l + b * d_l := by ring
      _ ≤ a * x.re + b * y.re :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have h2 : Convex ℝ (Metric.closedBall (d_l : ℂ) r) := convex_closedBall _ _
  convert h1.inter h2 using 1
  ext ζ
  simp [closedHalfDiscC1, Metric.mem_closedBall, dist_eq_norm]

/-- Every point of `contourC1 d_l r` on `[0, 2 * r + Real.pi]` lies in `closedHalfDiscC1 d_l r`.
-/
theorem contourC1_mem_closedHalfDiscC1 {d_l r : ℝ} (hr : 0 ≤ r) {t : ℝ}
    (ht : t ∈ Set.uIcc 0 (2 * r + Real.pi)) :
    contourC1 d_l r t ∈ closedHalfDiscC1 d_l r := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
  rcases le_or_gt t (2 * r) with hle | hgt
  · rw [contourC1_of_le hle, closedHalfDiscC1, Set.mem_ofPred_eq]
    refine ⟨by simp, ?_⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    exact ⟨by linarith, by linarith [ht.1]⟩
  · rw [contourC1_of_gt hgt, closedHalfDiscC1, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [circleMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      have hcos : 0 ≤ Real.cos (t - 2 * r - Real.pi / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
      linarith [mul_nonneg hr hcos]
    · rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- When `-s ^ 2 / (4 * κ) < d_l`, every point of `closedHalfDiscC1 d_l r` (and hence every point of
`contourC1 d_l r`) lies strictly inside `evansDomain s κ`. -/
theorem closedHalfDiscC1_subset_evansDomain {s κ d_l r : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (hdl : -s ^ 2 / (4 * κ) < d_l) :
    closedHalfDiscC1 d_l r ⊆ evansDomain s κ := fun _ hζ ↦
  halfPlane_subset_evansDomain hs hκ (hdl.trans_le hζ.1)

/-- Every point of `contourC1 d_l r` lies in `evansDomain s κ` when `-s ^ 2 / (4 * κ) < d_l` and
`0 ≤ r`. -/
theorem contourC1_mem_evansDomain {s κ d_l r : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (hdl : -s ^ 2 / (4 * κ) < d_l) (hr : 0 ≤ r) {t : ℝ}
    (ht : t ∈ Set.uIcc 0 (2 * r + Real.pi)) :
    contourC1 d_l r t ∈ evansDomain s κ :=
  closedHalfDiscC1_subset_evansDomain hs hκ hdl (contourC1_mem_closedHalfDiscC1 hr ht)

private lemma deriv_contourC1_of_gt {d_l r t : ℝ} (ht : 2 * r < t) :
    deriv (contourC1 d_l r) t = deriv (circleMap (d_l : ℂ) r) (t - 2 * r - Real.pi / 2) := by
  have hev : contourC1 d_l r =ᶠ[𝓝 t]
      (circleMap (d_l : ℂ) r ∘ fun u : ℝ ↦ u - 2 * r - Real.pi / 2) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact contourC1_of_gt hu
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun u : ℝ ↦ u - 2 * r - Real.pi / 2) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const (2 * r)).sub_const (Real.pi / 2)
  have hc := (hasDerivAt_circleMap (d_l : ℂ) r (t - 2 * r - Real.pi / 2)).scomp t hlin
  simpa [deriv_circleMap] using hc.deriv

/-- When `-r < d_l < 0`, the origin `0 : ℂ` lies in the interior of `closedHalfDiscC1 d_l r` and
its winding number along `contourC1 d_l r` is `1`. -/
theorem windingNumber_contourC1_zero {d_l r : ℝ} (hdl : d_l < 0) (hr : -d_l < r) :
    TauCeti.Contour.windingNumber (contourC1 d_l r) 0 (2 * r + Real.pi) 0 = 1 := by
  have hr_pos : 0 < r := by linarith
  have hcont : ContinuousOn (contourC1 d_l r) (Set.uIcc 0 (2 * r + Real.pi)) :=
    (continuous_contourC1 d_l r).continuousOn
  have havoid : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ≠ 0 := by
    intro t ht h0
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rcases le_or_gt t (2 * r) with hle | hgt
    · rw [contourC1_of_le hle] at h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
      linarith
    · have hnorm : ‖contourC1 d_l r t - (d_l : ℂ)‖ = r := by
        rw [contourC1_of_gt hgt, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hdl] at hnorm
      linarith
  have hint : IntervalIntegrable (fun t ↦ (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t)
      volume 0 (2 * r + Real.pi) :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
      (isPiecewiseC1On_contourC1 hr_pos.le).intervalIntegrable_deriv
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hint]
  have hsub1 : Set.uIcc 0 (2 * r) ⊆ Set.uIcc 0 (2 * r + Real.pi) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_pos])
  have hsub2 : Set.uIcc (2 * r) (2 * r + Real.pi) ⊆ Set.uIcc 0 (2 * r + Real.pi) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsplit :
      (∫ t in (0 : ℝ)..(2 * r), (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t) +
          (∫ t in (2 * r)..(2 * r + Real.pi),
            (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t) =
        ∫ t in (0 : ℝ)..(2 * r + Real.pi),
          (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t :=
    intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1) (hint.mono_set hsub2)
  have hseg_eq :
      ∫ t in (0 : ℝ)..(2 * r), (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t =
        Complex.log (-((d_l : ℂ) - (r : ℂ) * Complex.I)) -
          Complex.log (-((d_l : ℂ) + (r : ℂ) * Complex.I)) := by
    let hseg : ℝ → ℂ := fun t ↦ -((d_l : ℂ) + Complex.I * ((r - t : ℝ) : ℂ))
    have hh_diff : ∀ t : ℝ, HasDerivAt hseg Complex.I t := fun t ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ ((r - u : ℝ) : ℂ)) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_const t r).sub (hasDerivAt_id t)).ofReal_comp
      convert ((hasDerivAt_const t (d_l : ℂ)).add (hsub.const_mul Complex.I)).neg using 1
      ring
    have hh_deriv : (deriv hseg) = fun _ ↦ Complex.I := funext fun t ↦ (hh_diff t).deriv
    have hlog := TauCeti.Contour.integral_index_eq_log_sub_log (γ := fun t ↦ -contourC1 d_l r t)
      (h := hseg) (a := 0) (b := 2 * r) (s := 0) (by linarith)
      (by fun_prop) (fun t _ ↦ (hh_diff t).differentiableAt)
      (by rw [hh_deriv]; exact continuousOn_const)
      (fun t _ ↦ by
        rw [sub_zero, Complex.mem_slitPlane_iff]
        left
        simp only [hseg, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        linarith)
      (fun t ht ↦ by simp only [contourC1_of_le ht.2.le, hseg])
      (by simp only [contourC1_of_le (by linarith : (0 : ℝ) ≤ 2 * r), hseg])
      (by simp only [contourC1_of_le le_rfl, hseg])
    have hneg_eq :
        ∫ t in (0 : ℝ)..(2 * r),
            ((-contourC1 d_l r t) - 0)⁻¹ * deriv (fun t ↦ -contourC1 d_l r t) t =
          ∫ t in (0 : ℝ)..(2 * r), (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (fun t ↦ -contourC1 d_l r t) = -(contourC1 d_l r) by rfl, deriv.neg, sub_zero,
        sub_zero, inv_neg, neg_mul_neg]
    rw [← hneg_eq, hlog, contourC1_of_le le_rfl, contourC1_of_le (by linarith)]
    push_cast; simp only [sub_zero]
    congr 2 <;> ring
  have harc_shift :
      ∫ t in (2 * r)..(2 * r + Real.pi),
          (contourC1 d_l r t - 0)⁻¹ * deriv (contourC1 d_l r) t =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun θ ↦ (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ)
      (a := 2 * r) (b := 2 * r + Real.pi) (2 * r + Real.pi / 2)
    have ha_eq : 2 * r - (2 * r + Real.pi / 2) = -Real.pi / 2 := by ring
    have hb_eq : (2 * r + Real.pi) - (2 * r + Real.pi / 2) = Real.pi / 2 := by ring
    rw [ha_eq, hb_eq] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae' ?_ ?_
    · filter_upwards with t ht
      rw [contourC1_of_gt ht.1, deriv_contourC1_of_gt ht.1]
      have harg : t - 2 * r - Real.pi / 2 = t - (2 * r + Real.pi / 2) := by ring
      rw [harg]
    · filter_upwards with t ht
      exfalso
      linarith [ht.1, ht.2, Real.pi_pos]
  have hleft_arc :
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ =
        Complex.log (-((d_l : ℂ) - (r : ℂ) * Complex.I)) -
          Complex.log (-((d_l : ℂ) + (r : ℂ) * Complex.I)) := by
    let g_left : ℝ → ℂ := fun θ ↦ -circleMap (d_l : ℂ) r θ
    have hg_diff : ∀ θ : ℝ, DifferentiableAt ℝ g_left θ := fun θ ↦
      ((differentiable_circleMap (d_l : ℂ) r) θ).neg
    have hg_deriv : deriv g_left = fun θ ↦ -deriv (circleMap (d_l : ℂ) r) θ :=
      funext fun θ ↦ by rw [show g_left = -(circleMap (d_l : ℂ) r) by rfl, deriv.neg]
    have hlog := TauCeti.Contour.integral_index_eq_log_sub_log (γ := g_left) (h := g_left)
      (a := Real.pi / 2) (b := 3 * Real.pi / 2) (s := 0)
      (by linarith [Real.pi_pos]) (continuous_circleMap (d_l : ℂ) r).neg.continuousOn
      (fun θ _ ↦ hg_diff θ)
      (by rw [hg_deriv]; exact (Complex.continuous_deriv_circleMap (d_l : ℂ) r).neg.continuousOn)
      (fun θ hθ ↦ by
        rw [sub_zero, Complex.mem_slitPlane_iff]
        left
        simp only [g_left, circleMap, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
        have hmul : r * Real.cos θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le hcos
        linarith)
      (fun _ _ ↦ rfl) rfl rfl
    have hneg_eq :
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (g_left θ - 0)⁻¹ * deriv g_left θ =
          ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show g_left = -(circleMap (d_l : ℂ) r) by rfl, Pi.neg_apply, deriv.neg, sub_zero,
        sub_zero, inv_neg, neg_mul_neg]
    rw [← hneg_eq, hlog]
    have h1 : g_left (Real.pi / 2) = -((d_l : ℂ) + (r : ℂ) * Complex.I) := by
      simp only [g_left, circleMap]
      rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
          push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have h2 : g_left (3 * Real.pi / 2) = -((d_l : ℂ) - (r : ℂ) * Complex.I) := by
      simp only [g_left, circleMap]
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        show (Real.pi : ℂ) / 2 * Complex.I = ((Real.pi : ℂ) / 2) * Complex.I by rfl,
        Complex.exp_pi_div_two_mul_I]
      ring
    rw [h1, h2, sub_zero, sub_zero]
  have hfull_circle :
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ) =
        2 * (Real.pi : ℂ) * Complex.I := by
    have hball : (0 : ℂ) ∈ Metric.ball (d_l : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg hdl]
      exact hr
    have hc_int : IntervalIntegrable
        (fun θ ↦ (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ) volume
        (-Real.pi / 2) (3 * Real.pi / 2) := by
      have havoid_c : ∀ θ, circleMap (d_l : ℂ) r θ ≠ 0 := fun θ ↦
        circleMap_ne_mem_ball hball θ
      exact ((continuous_circleMap (d_l : ℂ) r).continuousOn.sub continuousOn_const |>.inv₀
        (fun θ _ ↦ sub_ne_zero.mpr (havoid_c θ)) |>.mul
        (Complex.continuous_deriv_circleMap (d_l : ℂ) r).continuousOn).intervalIntegrable
    have hc1 : IntervalIntegrable
        (fun θ ↦ (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ) volume
        (-Real.pi / 2) (Real.pi / 2) :=
      hc_int.mono_set (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
    have hc2 : IntervalIntegrable
        (fun θ ↦ (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ) volume
        (Real.pi / 2) (3 * Real.pi / 2) :=
      hc_int.mono_set (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
    rw [intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
    have hper : Function.Periodic
        (fun θ ↦ (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ)
        (2 * Real.pi) := fun θ ↦ by
      dsimp only
      rw [periodic_circleMap (d_l : ℂ) r θ, deriv_circleMap, deriv_circleMap,
        periodic_circleMap 0 r θ]
    have hlen : 3 * Real.pi / 2 = (-Real.pi / 2) + 2 * Real.pi := by ring
    rw [hlen, hper.intervalIntegral_add_eq (-Real.pi / 2) 0, zero_add]
    have hcirc := circleIntegral.integral_sub_inv_of_mem_ball hball
    simpa [circleIntegral, smul_eq_mul, mul_comm] using hcirc
  rw [← hsplit, hseg_eq, harc_shift]
  have harc_val :
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (circleMap (d_l : ℂ) r θ - 0)⁻¹ * deriv (circleMap (d_l : ℂ) r) θ =
        2 * (Real.pi : ℂ) * Complex.I -
          (Complex.log (-((d_l : ℂ) - (r : ℂ) * Complex.I)) -
            Complex.log (-((d_l : ℂ) + (r : ℂ) * Complex.I))) := by
    rw [← hleft_arc, ← hfull_circle]; ring
  rw [harc_val]
  have hsum_2pi : Complex.log (-((d_l : ℂ) - (r : ℂ) * Complex.I)) -
        Complex.log (-((d_l : ℂ) + (r : ℂ) * Complex.I)) +
      (2 * (Real.pi : ℂ) * Complex.I -
        (Complex.log (-((d_l : ℂ) - (r : ℂ) * Complex.I)) -
          Complex.log (-((d_l : ℂ) + (r : ℂ) * Complex.I)))) =
      2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [hsum_2pi]
  exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero

/-- Benchmark Theorem for $C_1$: at the paper's benchmark $(s, \kappa) = (-2, 1)$ (from
$\alpha = 1/5$) and $(d_l, r) = (-1/20, 1/10)$ (`main.tex` line 638), every point of
`contourC1 (-1/20) (1/10)` lies in `evansDomain (-2) 1`, and `0` lies inside its convex
enclosed half-disc `closedHalfDiscC1 (-1/20) (1/10)` while `-s^2/(4κ) = -1` lies outside. -/
theorem contourC1_benchmark_mem_evansDomain :
    (∀ t ∈ Set.uIcc 0 (2 * (1 / 10 : ℝ) + Real.pi),
      contourC1 (-1 / 20) (1 / 10) t ∈ evansDomain (-2) 1) ∧
    ((0 : ℂ) ∈ closedHalfDiscC1 (-1 / 20) (1 / 10)) ∧
    ((-1 : ℂ) ∉ closedHalfDiscC1 (-1 / 20) (1 / 10)) := by
  refine ⟨fun t ht ↦ contourC1_mem_evansDomain (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht, ?_, ?_⟩
  · simp [closedHalfDiscC1]; norm_num
  · simp [closedHalfDiscC1]; norm_num

/-- Counterclockwise half-annulus contour $C_2(r_i, r_o)$ (`Fig. 8(B)`):
1. Outer right semicircle $r_o e^{i \theta}$ from $\theta = -\pi/2$ to $\pi/2$ on $[0, \pi]$;
2. Top imaginary-axis segment $i (r_o - (t - \pi))$ from $i r_o$ to $i r_i$ on
   $[\pi, \pi + (r_o - r_i)]$;
3. Inner right semicircle $r_i e^{i (\pi/2 - (t - \pi - (r_o - r_i)))}$ from $\pi/2$ down to
   $-\pi/2$ on $[\pi + (r_o - r_i), 2\pi + (r_o - r_i)]$;
4. Bottom imaginary-axis segment $-i (r_i + (t - (2\pi + (r_o - r_i))))$ from $-i r_i$ down to
   $-i r_o$ on $[2\pi + (r_o - r_i), 2\pi + 2 (r_o - r_i)]$. -/
noncomputable def contourC2 (r_i r_o : ℝ) (t : ℝ) : ℂ :=
  if t ≤ Real.pi then
    circleMap 0 r_o (t - Real.pi / 2)
  else if t ≤ Real.pi + (r_o - r_i) then
    Complex.I * ((r_o - (t - Real.pi) : ℝ) : ℂ)
  else if t ≤ 2 * Real.pi + (r_o - r_i) then
    circleMap 0 r_i (Real.pi / 2 - (t - (Real.pi + (r_o - r_i))))
  else
    -Complex.I * ((r_i + (t - (2 * Real.pi + (r_o - r_i))) : ℝ) : ℂ)

theorem contourC2_def (r_i r_o t : ℝ) :
    contourC2 r_i r_o t =
      if t ≤ Real.pi then
        circleMap 0 r_o (t - Real.pi / 2)
      else if t ≤ Real.pi + (r_o - r_i) then
        Complex.I * ((r_o - (t - Real.pi) : ℝ) : ℂ)
      else if t ≤ 2 * Real.pi + (r_o - r_i) then
        circleMap 0 r_i (Real.pi / 2 - (t - (Real.pi + (r_o - r_i))))
      else
        -Complex.I * ((r_i + (t - (2 * Real.pi + (r_o - r_i))) : ℝ) : ℂ) := by rfl

/-- Closedness of `contourC2 r_i r_o` on `[0, 2 * Real.pi + 2 * (r_o - r_i)]` for `r_i ≤ r_o`.
-/
theorem contourC2_closed {r_i r_o : ℝ} (hio : r_i ≤ r_o) :
    contourC2 r_i r_o 0 = contourC2 r_i r_o (2 * Real.pi + 2 * (r_o - r_i)) := by
  have hpi := Real.pi_pos
  rw [contourC2_def, ite_eq_left hpi.le]
  rcases eq_or_lt_of_le hio with rfl | hlt
  · have h4 : ¬ (2 * Real.pi + 2 * (r_i - r_i) ≤ Real.pi) := by linarith
    have h4' : ¬ (2 * Real.pi + 2 * (r_i - r_i) ≤ Real.pi + (r_i - r_i)) := by linarith
    have h4'' : 2 * Real.pi + 2 * (r_i - r_i) ≤ 2 * Real.pi + (r_i - r_i) := by linarith
    rw [contourC2_def, ite_eq_right h4, ite_eq_right h4', ite_eq_left h4'']
    have h0 : 0 - Real.pi / 2 = -(Real.pi / 2) := by ring
    have hθ : Real.pi / 2 - (2 * Real.pi + 2 * (r_i - r_i) - (Real.pi + (r_i - r_i))) =
        -(Real.pi / 2) := by ring
    rw [h0, hθ]
  · have h1 : ¬ (2 * Real.pi + 2 * (r_o - r_i) ≤ Real.pi) := by linarith
    have h2 : ¬ (2 * Real.pi + 2 * (r_o - r_i) ≤ Real.pi + (r_o - r_i)) := by linarith
    have h3 : ¬ (2 * Real.pi + 2 * (r_o - r_i) ≤ 2 * Real.pi + (r_o - r_i)) := by linarith
    rw [contourC2_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [zero_sub, circleMap_neg_pi_div_two_eq]
    push_cast; ring

/-- Enclosed closed right half-annulus `{ζ | 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o}` of
`contourC2 r_i r_o`. -/
def closedHalfAnnulusC2 (r_i r_o : ℝ) : Set ℂ :=
  {ζ : ℂ | 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o}

/-- Every point of `contourC2 r_i r_o` on `[0, 2 * Real.pi + 2 * (r_o - r_i)]` lies in
`closedHalfAnnulusC2 r_i r_o` when `0 ≤ r_i ≤ r_o`. -/
theorem contourC2_mem_closedHalfAnnulusC2 {r_i r_o : ℝ} (hri : 0 ≤ r_i) (hio : r_i ≤ r_o)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i))) :
    contourC2 r_i r_o t ∈ closedHalfAnnulusC2 r_i r_o := by
  have hpi := Real.pi_pos
  have hro : 0 ≤ r_o := hri.trans hio
  rw [Set.uIcc_of_le (by linarith)] at ht
  rw [contourC2_def, closedHalfAnnulusC2, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, ?_⟩
    · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hro (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith⟩)
    · rw [norm_circleMap_zero, abs_of_nonneg hro]; exact hio
    · rw [norm_circleMap_zero, abs_of_nonneg hro]
  · have hpos : 0 ≤ r_o - (t - Real.pi) := by linarith
    refine ⟨by simp, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos]
      linarith
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos]
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hri (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    · rw [norm_circleMap_zero, abs_of_nonneg hri]
    · rw [norm_circleMap_zero, abs_of_nonneg hri]; exact hio
  · have hpos : 0 ≤ r_i + (t - (2 * Real.pi + (r_o - r_i))) := by linarith
    refine ⟨by simp, ?_, ?_⟩
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos]
      linarith
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hpos]
      linarith [ht.2]

/-- Whenever `0 ≤ r_i ≤ r_o` and `s < 0, 0 < κ`, every point of `closedHalfAnnulusC2 r_i r_o`
(and hence every point of `contourC2 r_i r_o`) lies strictly inside `evansDomain s κ`. -/
theorem closedHalfAnnulusC2_subset_evansDomain {s κ r_i r_o : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    closedHalfAnnulusC2 r_i r_o ⊆ evansDomain s κ := fun _ hζ ↦
  halfPlane_subset_evansDomain hs hκ ((branchPoint_neg hs.ne hκ).trans_le hζ.1)

/-- Every point of `contourC2 r_i r_o` lies in `evansDomain s κ` for `s < 0, 0 < κ` and
`0 ≤ r_i ≤ r_o`. -/
theorem contourC2_mem_evansDomain {s κ r_i r_o : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (hri : 0 ≤ r_i) (hio : r_i ≤ r_o) {t : ℝ}
    (ht : t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i))) :
    contourC2 r_i r_o t ∈ evansDomain s κ :=
  closedHalfAnnulusC2_subset_evansDomain hs hκ (contourC2_mem_closedHalfAnnulusC2 hri hio ht)

/-- `contourC2 r_i r_o` is piecewise-$C^1$ on `[0, 2 * Real.pi + 2 * (r_o - r_i)]` whenever
`r_i ≤ r_o`. -/
theorem isPiecewiseC1On_contourC2 {r_i r_o : ℝ} (hio : r_i ≤ r_o) :
    TauCeti.IsPiecewiseC1On (contourC2 r_i r_o) 0 (2 * Real.pi + 2 * (r_o - r_i)) := by
  have hpi := Real.pi_pos
  let t₁ := Real.pi
  let t₂ := Real.pi + (r_o - r_i)
  let t₃ := 2 * Real.pi + (r_o - r_i)
  let t₄ := 2 * Real.pi + 2 * (r_o - r_i)
  have ht1 : 0 ≤ t₁ := hpi.le
  have ht2 : t₁ ≤ t₂ := by simp only [t₁, t₂]; linarith
  have ht3 : t₂ ≤ t₃ := by simp only [t₂, t₃]; linarith
  have ht4 : t₃ ≤ t₄ := by simp only [t₃, t₄]; linarith
  let f₁ : ℝ → ℂ := fun t ↦ circleMap 0 r_o (t - Real.pi / 2)
  let f₂ : ℝ → ℂ := fun t ↦ Complex.I * ((r_o - (t - Real.pi) : ℝ) : ℂ)
  let f₃ : ℝ → ℂ := fun t ↦ circleMap 0 r_i (Real.pi / 2 - (t - (Real.pi + (r_o - r_i))))
  let f₄ : ℝ → ℂ := fun t ↦ -Complex.I * ((r_i + (t - (2 * Real.pi + (r_o - r_i))) : ℝ) : ℂ)
  have hf1 : TauCeti.IsPiecewiseC1On f₁ 0 t₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_circleMap 0 r_o).comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hf2 : TauCeti.IsPiecewiseC1On f₂ t₁ t₂ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub (contDiff_id.sub contDiff_const)))).contDiffOn
  have hf3 : TauCeti.IsPiecewiseC1On f₃ t₂ t₃ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      ((contDiff_circleMap 0 r_i).comp
        (contDiff_const.sub (contDiff_id.sub contDiff_const))).contDiffOn
  have hf4 : TauCeti.IsPiecewiseC1On f₄ t₃ t₄ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_id.sub contDiff_const)))).contDiffOn
  have hj12 : f₁ t₁ = f₂ t₁ := by
    simp only [f₁, f₂, t₁, sub_self, sub_zero, circleMap, zero_add]
    have harg : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [harg, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    ring
  have hj23 : f₂ t₂ = f₃ t₂ := by
    simp only [f₂, f₃, t₂, sub_self, sub_zero, circleMap, zero_add]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    push_cast; ring
  have hj34 : f₃ t₃ = f₄ t₃ := by
    simp only [f₃, f₄, t₃, sub_self, add_zero]
    have harg : Real.pi / 2 - (2 * Real.pi + (r_o - r_i) - (Real.pi + (r_o - r_i))) =
        -(Real.pi / 2) := by ring
    rw [harg, circleMap_neg_pi_div_two_eq]
    ring
  have hp34 : TauCeti.IsPiecewiseC1On (fun t ↦ if t ≤ t₃ then f₃ t else f₄ t) t₂ t₄ :=
    hf3.if_le hf4 ht3 ht4 hj34
  have hp24 : TauCeti.IsPiecewiseC1On
      (fun t ↦ if t ≤ t₂ then f₂ t else if t ≤ t₃ then f₃ t else f₄ t) t₁ t₄ :=
    hf2.if_le hp34 ht2 (ht3.trans ht4) (by rw [ite_eq_left ht3, hj23])
  have hp14 : TauCeti.IsPiecewiseC1On
      (fun t ↦ if t ≤ t₁ then f₁ t else if t ≤ t₂ then f₂ t else if t ≤ t₃ then f₃ t else f₄ t)
      0 t₄ :=
    hf1.if_le hp24 ht1 (ht2.trans (ht3.trans ht4)) (by rw [ite_eq_left ht2, hj12])
  exact hp14

/-- The contour `contourC2 r_i r_o` has winding number `0` about `0 : ℂ` when `0 < r_i ≤ r_o`,
since `0` escapes to infinity along the negative real ray without meeting the contour. -/
theorem windingNumber_contourC2_zero {r_i r_o : ℝ} (hri : 0 < r_i) (hio : r_i ≤ r_o) :
    TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0 (2 * Real.pi + 2 * (r_o - r_i)) 0 = 0 := by
  refine (isPiecewiseC1On_contourC2 hio).windingNumber_eq_zero_of_ray (contourC2_closed hio)
    (v := (-1 : ℂ)) (by norm_num) ?_
  rintro c hc ⟨t, ht, hteq⟩
  have hmem := contourC2_mem_closedHalfAnnulusC2 hri.le hio ht
  rw [hteq, closedHalfAnnulusC2, Set.mem_ofPred_eq] at hmem
  rcases eq_or_lt_of_le hc with rfl | _
  · simp only [Complex.ofReal_zero, zero_mul, add_zero, norm_zero] at hmem
    linarith [hmem.2.1]
  · simp only [zero_add, Complex.mul_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re,
      Complex.ofReal_im, Complex.neg_im, Complex.one_im] at hmem
    linarith [hmem.1]

/-- Benchmark Theorem for $C_2$: at the paper's benchmark $(s, \kappa) = (-2, 1)$ and
$(r_i, r_o) = (1/10, 5)$ (`main.tex` line 648), every point of `contourC2 (1/10) 5` lies in
`evansDomain (-2) 1`, and `0` lies outside `closedHalfAnnulusC2 (1/10) 5` with winding number `0`.
-/
theorem contourC2_benchmark_mem_evansDomain :
    (∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * ((5 : ℝ) - 1 / 10)),
      contourC2 (1 / 10) 5 t ∈ evansDomain (-2) 1) ∧
    ((0 : ℂ) ∉ closedHalfAnnulusC2 (1 / 10) 5) ∧
    TauCeti.Contour.windingNumber (contourC2 (1 / 10) 5) 0 (2 * Real.pi + 2 * ((5 : ℝ) - 1 / 10))
      0 = 0 := by
  refine ⟨fun t ht ↦ contourC2_mem_evansDomain (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht, ?_, windingNumber_contourC2_zero (by norm_num) (by norm_num)⟩
  simp [closedHalfAnnulusC2]

/-- Argument Principle zero-counting bridge on any open subset `U ⊆ evansDomain s κ`: for any
function `D : ℂ → ℂ` analytic on `U` whose zeros in `U` are contained in a finite set `S`, and any
closed null-homologous piecewise-$C^1$ contour `γ` in `U` avoiding zeros of `D`,
$$
  (2\pi i)^{-1} \int_a^b \gamma'(t) \frac{D'(\gamma(t))}{D(\gamma(t))} \, dt
  = \sum_{z \in S} n_z(\gamma) \, \mathrm{ord}_z(D).
$$
-/
theorem argumentPrinciple_zeroCount_nullHomologous {D : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hD : AnalyticOnNhd ℂ D U) (hzeros : ∀ z ∈ U, D z = 0 → z ∈ S)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ Set.uIcc a b, D (γ t) ≠ 0)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, deriv γ t • logDeriv D (γ t) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt D z : ℂ) := by
  rw [TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd hU hD hzeros hγ hγU hclosed
      hγoff hnull,
    ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- Star-convex specialization of the Argument Principle zero-counting bridge (applicable to open
half-planes `Re(ζ) > -s^2/(4κ)` and convex neighborhoods of `C₁`, as well as star-shaped
neighborhoods of `C₂` inside `evansDomain s κ`). -/
theorem argumentPrinciple_zeroCount_starConvex {D : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {x : ℂ}
    (hstar : StarConvex ℝ x U) (hU : IsOpen U) (hD : AnalyticOnNhd ℂ D U)
    (hzeros : ∀ z ∈ U, D z = 0 → z ∈ S) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ Set.uIcc a b, D (γ t) ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, deriv γ t • logDeriv D (γ t) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt D z : ℂ) :=
  argumentPrinciple_zeroCount_nullHomologous hU hD hzeros hγ hγU hclosed hγoff
    (TauCeti.Contour.isNullHomologous_of_starConvex hstar hγ hclosed hγU)

end Papers.arxiv_2103_00756
