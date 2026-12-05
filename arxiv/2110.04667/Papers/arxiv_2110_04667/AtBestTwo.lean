module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Bajaj, Eric Torng, Shaunak D.
   Bopardikar, Alexander Von Moll, Isaac Weintraub, Eloy Garcia, David W. Casbeer, "Competitive
   Perimeter Defense of Conical Environments", arXiv:2110.04667,
   https://arxiv.org/abs/2110.04667. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04667.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessary Condition for Competitive Ratio Below 2 (Theorem `thm:At_best_2`)

This module formalizes Theorem `thm:At_best_2` (`main.tex:282-315`) of Bajaj et al.,
*Competitive Perimeter Defense of Conical Environments* (`arXiv:2110.04667`), proving
unconditionally for all `θ ∈ (0, π]` that `c(P) ≥ 2` whenever
`(1 - ρ) / v ≤ √(1 + ρ² - 2ρ cos(2θ)) - 2r` (for `θ ≤ π / 2`) or
`(1 - ρ) / v ≤ 1 + ρ - 2r` (for `θ > π / 2`).

## Main results

* `atBestTwoThresh`: the parameter threshold of Theorem `thm:At_best_2`.
* `at_best_two_competitive`: every `c`-competitive online algorithm satisfies `2 ≤ c`.
* `problemCompetitiveRatio_ge_two`: `2 ≤ problemCompetitiveRatio P`.
* `at_best_two_nonvacuity`: joint non-vacuity witness covering both `θ ≤ π / 2` and `θ > π / 2`.
-/

public section

namespace Papers.arxiv_2110_04667

open scoped ENNReal

/-- Threshold in Theorem `thm:At_best_2` (`main.tex:285-286`):
`√(1 + ρ² - 2ρ cos(2θ)) - 2r` if `θ ≤ π / 2` and `1 + ρ - 2r` if `θ > π / 2`. -/
noncomputable def atBestTwoThresh (P : ProblemInstance) : ℝ :=
  if P.theta ≤ Real.pi / 2 then
    Real.sqrt (1 + P.rho ^ 2 - 2 * P.rho * Real.cos (2 * P.theta)) - 2 * P.r
  else
    1 + P.rho - 2 * P.r

private noncomputable def twoBoundAngle (P : ProblemInstance) : ℝ :=
  min P.theta (Real.pi / 2)

private theorem dist_one_rho_twoBound (P : ProblemInstance) :
    dist (polarPt 1 (twoBoundAngle P)) (polarPt P.rho (-twoBoundAngle P)) =
      atBestTwoThresh P + 2 * P.r := by
  unfold atBestTwoThresh twoBoundAngle
  split_ifs with hθ
  · rw [min_eq_left hθ]
    have hsq : dist (polarPt 1 P.theta) (polarPt P.rho (-P.theta)) ^ 2 =
        1 + P.rho ^ 2 - 2 * P.rho * Real.cos (2 * P.theta) := by
      rw [dist_polarPt_sq]
      ring_nf
    have hsqrt : dist (polarPt 1 P.theta) (polarPt P.rho (-P.theta)) =
        Real.sqrt (1 + P.rho ^ 2 - 2 * P.rho * Real.cos (2 * P.theta)) := by
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    linarith
  · rw [min_eq_right (le_of_lt (not_le.mp hθ)), polarPt_pi_div_two, polarPt_neg_pi_div_two]
    have hsq : dist (pt 0 1) (pt 0 (-P.rho)) ^ 2 = (1 + P.rho) ^ 2 := by
      rw [dist_pt_sq]; ring
    have heq : dist (pt 0 1) (pt 0 (-P.rho)) = 1 + P.rho := by
      nlinarith [dist_nonneg (x := pt 0 1) (y := pt 0 (-P.rho)), P.rho_pos]
    linarith

/-- Strict Euclidean triangle-inequality equality in `ℝ²`: if `dist a p ≤ d₁`, `dist p b ≤ d₂`,
and `dist a b = d₁ + d₂ > 0`, then `p = a + (d₁ / (d₁ + d₂)) • (b - a)`. -/
private theorem eq_line_point_of_dist_add {a p b : EuclideanSpace ℝ (Fin 2)} {d₁ d₂ : ℝ}
    (hsum : 0 < d₁ + d₂)
    (h1 : dist a p ≤ d₁) (h2 : dist p b ≤ d₂) (h3 : dist a b = d₁ + d₂) :
    p = a + (d₁ / (d₁ + d₂)) • (b - a) := by
  have htri : dist a b ≤ dist a p + dist p b := dist_triangle a p b
  have heq1 : dist a p = d₁ := by linarith
  have heq2 : dist p b = d₂ := by linarith
  set u : EuclideanSpace ℝ (Fin 2) := p - a
  set v : EuclideanSpace ℝ (Fin 2) := b - p
  have hu : ‖u‖ = d₁ := by rwa [norm_sub_rev, ← dist_eq_norm]
  have hv : ‖v‖ = d₂ := by rwa [norm_sub_rev, ← dist_eq_norm]
  have huv : ‖u + v‖ = d₁ + d₂ := by
    have hadd : u + v = b - a := by simp only [u, v]; abel
    rw [hadd, norm_sub_rev, ← dist_eq_norm, h3]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = d₁ ^ 2 := by rw [← norm_sq_eq_coords, hu]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = d₂ ^ 2 := by rw [← norm_sq_eq_coords, hv]
  have huv_sq : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = (d₁ + d₂) ^ 2 := by
    have h := norm_sq_eq_coords (u + v)
    simp only [PiLp.add_apply] at h
    linarith [congrArg (· ^ 2) huv]
  have hdot : u 0 * v 0 + u 1 * v 1 = d₁ * d₂ := by linarith
  have hcomb : (d₂ * u 0 - d₁ * v 0) ^ 2 + (d₂ * u 1 - d₁ * v 1) ^ 2 = 0 := by
    calc
      (d₂ * u 0 - d₁ * v 0) ^ 2 + (d₂ * u 1 - d₁ * v 1) ^ 2
          = d₂ ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + d₁ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) -
              2 * d₁ * d₂ * (u 0 * v 0 + u 1 * v 1) := by ring
      _ = d₂ ^ 2 * d₁ ^ 2 + d₁ ^ 2 * d₂ ^ 2 - 2 * d₁ * d₂ * (d₁ * d₂) := by
          rw [hu_sq, hv_sq, hdot]
      _ = 0 := by ring
  have hc0 : d₂ * u 0 = d₁ * v 0 := by
    nlinarith [sq_nonneg (d₂ * u 0 - d₁ * v 0), sq_nonneg (d₂ * u 1 - d₁ * v 1)]
  have hc1 : d₂ * u 1 = d₁ * v 1 := by
    nlinarith [sq_nonneg (d₂ * u 0 - d₁ * v 0), sq_nonneg (d₂ * u 1 - d₁ * v 1)]
  ext i
  fin_cases i
  · change p 0 = a 0 + (d₁ / (d₁ + d₂)) * (b 0 - a 0)
    have hu0 : u 0 = p 0 - a 0 := rfl
    have hv0 : v 0 = b 0 - p 0 := rfl
    rw [hu0, hv0] at hc0
    field_simp [ne_of_gt hsum]
    linarith
  · change p 1 = a 1 + (d₁ / (d₁ + d₂)) * (b 1 - a 1)
    have hu1 : u 1 = p 1 - a 1 := rfl
    have hv1 : v 1 = b 1 - p 1 := rfl
    rw [hu1, hv1] at hc1
    field_simp [ne_of_gt hsum]
    linarith

/-- Core triangle-inequality lower bound for capturing two intruders on opposite rays `±φ` in
order `u₁` then `u₂`. -/
private theorem capture_order_bound (P : ProblemInstance) (γ : Trajectory P)
    {u₁ u₂ : Intruder P} {φ : ℝ} (hφ : u₁.angle = φ ∧ u₂.angle = -φ)
    {τ₁ τ₂ : ℝ} (hτ₁l : u₁.arrivalTime ≤ τ₁) (hτ₁u : τ₁ ≤ u₁.arrivalTime + P.travelTime)
    (hτ₂l : u₂.arrivalTime ≤ τ₂) (hτ₂u : τ₂ ≤ u₂.arrivalTime + P.travelTime)
    (hord : τ₁ ≤ τ₂)
    (hc₁ : dist (γ.pos τ₁) (intruderPos P u₁ τ₁) ≤ P.r)
    (hc₂ : dist (γ.pos τ₂) (intruderPos P u₂ τ₂) ≤ P.r) :
    dist (polarPt 1 φ) (polarPt P.rho (-φ)) - P.travelTime +
        (1 / P.v - 1) * ((1 - intruderRadius P u₁ τ₁) + (intruderRadius P u₂ τ₂ - P.rho)) ≤
      (u₂.arrivalTime - u₁.arrivalTime) + 2 * P.r := by
  set x₁ : ℝ := intruderRadius P u₁ τ₁
  set x₂ : ℝ := intruderRadius P u₂ τ₂
  have hx₁ := intruderRadius_mem_Icc P u₁ hτ₁l hτ₁u
  have hx₂ := intruderRadius_mem_Icc P u₂ hτ₂l hτ₂u
  have hτ₁_eq : τ₁ - u₁.arrivalTime = (1 - x₁) / P.v := by
    have h := intruderRadius_eq P u₁ τ₁
    field_simp [ne_of_gt P.v_pos]
    linarith
  have hτ₂_eq : τ₂ - u₂.arrivalTime = (1 - x₂) / P.v := by
    have h := intruderRadius_eq P u₂ τ₂
    field_simp [ne_of_gt P.v_pos]
    linarith
  have htri_pts : dist (polarPt 1 φ) (polarPt P.rho (-φ)) ≤
      (1 - x₁) + dist (polarPt x₁ φ) (polarPt x₂ (-φ)) + (x₂ - P.rho) := by
    have hd1 : dist (polarPt 1 φ) (polarPt x₁ φ) = 1 - x₁ := by
      rw [dist_polarPt_same_angle, abs_of_nonneg (sub_nonneg.mpr hx₁.2)]
    have hd2 : dist (polarPt x₂ (-φ)) (polarPt P.rho (-φ)) = x₂ - P.rho := by
      rw [dist_polarPt_same_angle, abs_of_nonneg (sub_nonneg.mpr hx₂.1)]
    calc
      dist (polarPt 1 φ) (polarPt P.rho (-φ))
          ≤ dist (polarPt 1 φ) (polarPt x₂ (-φ)) +
              dist (polarPt x₂ (-φ)) (polarPt P.rho (-φ)) := dist_triangle _ _ _
      _ ≤ (dist (polarPt 1 φ) (polarPt x₁ φ) + dist (polarPt x₁ φ) (polarPt x₂ (-φ))) +
            dist (polarPt x₂ (-φ)) (polarPt P.rho (-φ)) := by
          gcongr
          exact dist_triangle _ _ _
      _ = (1 - x₁) + dist (polarPt x₁ φ) (polarPt x₂ (-φ)) + (x₂ - P.rho) := by
          rw [hd1, hd2]
  have hspeed : dist (polarPt x₁ φ) (polarPt x₂ (-φ)) - 2 * P.r ≤ τ₂ - τ₁ := by
    have htri : dist (polarPt x₁ φ) (polarPt x₂ (-φ)) ≤
        dist (polarPt x₁ φ) (γ.pos τ₁) + dist (γ.pos τ₁) (γ.pos τ₂) +
          dist (γ.pos τ₂) (polarPt x₂ (-φ)) := by
      calc
        dist (polarPt x₁ φ) (polarPt x₂ (-φ))
            ≤ dist (polarPt x₁ φ) (γ.pos τ₂) +
                dist (γ.pos τ₂) (polarPt x₂ (-φ)) := dist_triangle _ _ _
        _ ≤ (dist (polarPt x₁ φ) (γ.pos τ₁) + dist (γ.pos τ₁) (γ.pos τ₂)) +
              dist (γ.pos τ₂) (polarPt x₂ (-φ)) := by
            gcongr
            exact dist_triangle _ _ _
    have hlip : dist (γ.pos τ₁) (γ.pos τ₂) ≤ τ₂ - τ₁ := by
      have h := γ.dist_le τ₁ τ₂
      rwa [abs_of_nonpos (sub_nonpos.mpr hord), neg_sub] at h
    rw [intruderPos_eq, hφ.1] at hc₁
    rw [intruderPos_eq, hφ.2] at hc₂
    rw [dist_comm (polarPt x₁ φ) (γ.pos τ₁)] at htri
    linarith
  have hdiff : τ₂ - τ₁ = (u₂.arrivalTime - u₁.arrivalTime) - (x₂ - x₁) / P.v := by
    have : τ₂ - τ₁ = (u₂.arrivalTime - u₁.arrivalTime) +
        ((τ₂ - u₂.arrivalTime) - (τ₁ - u₁.arrivalTime)) := by ring
    rw [this, hτ₁_eq, hτ₂_eq]
    ring
  have halg : (1 / P.v - 1) * ((1 - x₁) + (x₂ - P.rho)) - P.travelTime =
      (x₂ - x₁) / P.v - (1 - x₁) - (x₂ - P.rho) := by
    rw [ProblemInstance.travelTime_eq]
    field_simp [ne_of_gt P.v_pos]
    ring
  linarith

/-- If `γ` captures `u₁` (arriving at `1` on ray `φ`) and `u₂` (arriving at `1 + ε` on ray `-φ`)
with `ε = D - 2r - travelTime` and `τ₁ ≤ τ₂`, then `γ.pos 1` is uniquely forced to lie on the
segment `[polarPt 1 φ, polarPt ρ (-φ)]` at distance `r` from `polarPt 1 φ`. -/
private theorem force_intercept_point (P : ProblemInstance) (γ : Trajectory P)
    {φ ε : ℝ} (hD_gt_2r : 2 * P.r < dist (polarPt 1 φ) (polarPt P.rho (-φ)))
    (hε : ε = dist (polarPt 1 φ) (polarPt P.rho (-φ)) - 2 * P.r - P.travelTime)
    {u₁ u₂ : Intruder P}
    (hu₁t : u₁.arrivalTime = 1) (hu₁a : u₁.angle = φ)
    (hu₂t : u₂.arrivalTime = 1 + ε) (hu₂a : u₂.angle = -φ)
    {τ₁ τ₂ : ℝ} (hτ₁l : u₁.arrivalTime ≤ τ₁) (hτ₁u : τ₁ ≤ u₁.arrivalTime + P.travelTime)
    (hτ₂l : u₂.arrivalTime ≤ τ₂) (hτ₂u : τ₂ ≤ u₂.arrivalTime + P.travelTime)
    (hord : τ₁ ≤ τ₂)
    (hc₁ : dist (γ.pos τ₁) (intruderPos P u₁ τ₁) ≤ P.r)
    (hc₂ : dist (γ.pos τ₂) (intruderPos P u₂ τ₂) ≤ P.r) :
    γ.pos 1 = polarPt 1 φ +
      (P.r / dist (polarPt 1 φ) (polarPt P.rho (-φ))) •
        (polarPt P.rho (-φ) - polarPt 1 φ) := by
  set a : EuclideanSpace ℝ (Fin 2) := polarPt 1 φ
  set b : EuclideanSpace ℝ (Fin 2) := polarPt P.rho (-φ)
  set D : ℝ := dist a b
  have hD_pos : 0 < D := by linarith [P.r_pos]
  have hinv_pos : 0 < 1 / P.v - 1 := by
    rw [sub_pos, one_lt_div P.v_pos]
    exact P.v_lt_one
  have hbd := capture_order_bound P γ ⟨hu₁a, hu₂a⟩ hτ₁l hτ₁u hτ₂l hτ₂u hord hc₁ hc₂
  have hx₁ := intruderRadius_mem_Icc P u₁ hτ₁l hτ₁u
  have hx₂ := intruderRadius_mem_Icc P u₂ hτ₂l hτ₂u
  have hsum_nn : 0 ≤ (1 - intruderRadius P u₁ τ₁) + (intruderRadius P u₂ τ₂ - P.rho) := by linarith
  have hsum_zero : (1 - intruderRadius P u₁ τ₁) + (intruderRadius P u₂ τ₂ - P.rho) = 0 := by
    have h1 : u₂.arrivalTime - u₁.arrivalTime + 2 * P.r = D - P.travelTime := by
      rw [hu₁t, hu₂t, hε]; ring
    have h2 : (1 / P.v - 1) * ((1 - intruderRadius P u₁ τ₁) +
        (intruderRadius P u₂ τ₂ - P.rho)) ≤ 0 := by
      dsimp only [D, a, b] at h1
      linarith
    have h3 : 0 ≤ (1 / P.v - 1) * ((1 - intruderRadius P u₁ τ₁) +
        (intruderRadius P u₂ τ₂ - P.rho)) := mul_nonneg (le_of_lt hinv_pos) hsum_nn
    nlinarith
  have hx₁_eq : intruderRadius P u₁ τ₁ = 1 := by linarith
  have hx₂_eq : intruderRadius P u₂ τ₂ = P.rho := by linarith
  have hτ₁_eq : τ₁ = 1 := by
    have h := intruderRadius_eq P u₁ τ₁
    have : P.v * (τ₁ - 1) = 0 := by rw [hu₁t] at h; linarith
    rcases mul_eq_zero.mp this with hv0 | h0
    · exact absurd hv0 (ne_of_gt P.v_pos)
    · linarith
  have hτ₂_eq : τ₂ = 1 + (D - 2 * P.r) := by
    have h := intruderRadius_eq P u₂ τ₂
    have h1 : P.v * (τ₂ - (1 + ε)) = 1 - P.rho := by rw [hu₂t] at h; linarith
    have h2 : τ₂ - (1 + ε) = P.travelTime := by
      rw [ProblemInstance.travelTime_eq, eq_div_iff (ne_of_gt P.v_pos)]
      linarith
    linarith
  have hdist1 : dist a (γ.pos 1) ≤ P.r := by
    rw [intruderPos_eq, hx₁_eq, hτ₁_eq, hu₁a] at hc₁
    rwa [dist_comm]
  have hdist2 : dist (γ.pos 1) b ≤ D - P.r := by
    have hl : dist (γ.pos 1) (γ.pos τ₂) ≤ D - 2 * P.r := by
      have h := γ.dist_le 1 τ₂
      rw [hτ₂_eq, show (1 : ℝ) - (1 + (D - 2 * P.r)) = -(D - 2 * P.r) by ring,
        abs_neg, abs_of_pos (by linarith)] at h
      rwa [hτ₂_eq]
    have hc2' : dist (γ.pos τ₂) b ≤ P.r := by
      rwa [intruderPos_eq, hx₂_eq, hu₂a] at hc₂
    exact le_trans (dist_triangle _ _ _) (by linarith)
  have hline := eq_line_point_of_dist_add (a := a) (p := γ.pos 1) (b := b)
    (d₁ := P.r) (d₂ := D - P.r) (by linarith) hdist1 hdist2 (by ring_nf; rfl)
  simpa [a, b, D, add_sub_cancel] using hline

/-- In the equality regime `travelTime = D - 2r`, if a trajectory is at a point `q` at time `1`
with `dist q (polarPt 1 φ) > r`, then it cannot capture both `u₁` (arriving at `(1, φ)`) and
`u₂` (arriving at `(1 + δ, -φ)`) for `0 < δ < ((1 - v) / (1 + v)) * (dist q (polarPt 1 φ) - r)`. -/
private theorem cannot_capture_pair_from_far_point (P : ProblemInstance) (γ : Trajectory P)
    {φ δ : ℝ} (hEq : P.travelTime = dist (polarPt 1 φ) (polarPt P.rho (-φ)) - 2 * P.r)
    (hδ0 : 0 < δ)
    (hδ_lt : δ < ((1 - P.v) / (1 + P.v)) * (dist (γ.pos 1) (polarPt 1 φ) - P.r))
    {u₁ u₂ : Intruder P}
    (hu₁t : u₁.arrivalTime = 1) (hu₁a : u₁.angle = φ)
    (hu₂t : u₂.arrivalTime = 1 + δ) (hu₂a : u₂.angle = -φ) :
    ¬ (capturedBy P γ u₁ ∧ capturedBy P γ u₂) := by
  set D : ℝ := dist (polarPt 1 φ) (polarPt P.rho (-φ))
  have hD_sym : dist (polarPt 1 (-φ)) (polarPt P.rho (- -φ)) = D := by
    have hsq : dist (polarPt 1 (-φ)) (polarPt P.rho (- -φ)) ^ 2 = D ^ 2 := by
      simp only [D]
      rw [dist_polarPt_sq, dist_polarPt_sq, neg_neg,
        show -φ - φ = -(φ - -φ) by ring, Real.cos_neg]
    nlinarith [dist_nonneg (x := polarPt 1 (-φ)) (y := polarPt P.rho (- -φ)),
      dist_nonneg (x := polarPt 1 φ) (y := polarPt P.rho (-φ))]
  have hinv_pos : 0 < 1 / P.v - 1 := by
    rw [sub_pos, one_lt_div P.v_pos]
    exact P.v_lt_one
  rintro ⟨h1, h2⟩
  rw [capturedBy_iff] at h1 h2
  rcases h1 with ⟨τ₁, hτ₁l, hτ₁u, hc₁⟩
  rcases h2 with ⟨τ₂, hτ₂l, hτ₂u, hc₂⟩
  rcases le_total τ₁ τ₂ with hord | hord
  · have hlip : dist (γ.pos 1) (γ.pos τ₁) ≤ τ₁ - 1 := by
      have h := γ.dist_le 1 τ₁
      rwa [abs_of_nonpos (by linarith), neg_sub] at h
    have htri : dist (γ.pos 1) (polarPt 1 φ) ≤
        dist (γ.pos 1) (γ.pos τ₁) + dist (γ.pos τ₁) (intruderPos P u₁ τ₁) +
          dist (intruderPos P u₁ τ₁) (polarPt 1 φ) := by
      calc
        dist (γ.pos 1) (polarPt 1 φ)
            ≤ dist (γ.pos 1) (intruderPos P u₁ τ₁) +
                dist (intruderPos P u₁ τ₁) (polarPt 1 φ) := dist_triangle _ _ _
        _ ≤ (dist (γ.pos 1) (γ.pos τ₁) + dist (γ.pos τ₁) (intruderPos P u₁ τ₁)) +
              dist (intruderPos P u₁ τ₁) (polarPt 1 φ) := by
            gcongr; exact dist_triangle _ _ _
    have hr_dist : dist (intruderPos P u₁ τ₁) (polarPt 1 φ) = P.v * (τ₁ - 1) := by
      rw [intruderPos_eq, hu₁a, dist_polarPt_same_angle, intruderRadius_eq, hu₁t]
      rw [show (1 - P.v * (τ₁ - 1)) - 1 = -(P.v * (τ₁ - 1)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (le_of_lt P.v_pos) (by linarith))]
    have hτ₁_ge : (dist (γ.pos 1) (polarPt 1 φ) - P.r) / (1 + P.v) ≤ τ₁ - 1 := by
      rw [div_le_iff₀ (by linarith [P.v_pos])]
      linarith
    have hbd := capture_order_bound P γ ⟨hu₁a, hu₂a⟩ hτ₁l hτ₁u hτ₂l hτ₂u hord hc₁ hc₂
    have hx₂ := intruderRadius_mem_Icc P u₂ hτ₂l hτ₂u
    have h1x₁ : 1 - intruderRadius P u₁ τ₁ = P.v * (τ₁ - 1) := by
      rw [intruderRadius_eq, hu₁t]; ring
    have hprod_ge : ((1 - P.v) / (1 + P.v)) * (dist (γ.pos 1) (polarPt 1 φ) - P.r) ≤
        (1 / P.v - 1) * (1 - intruderRadius P u₁ τ₁) := by
      rw [h1x₁]
      have hsimp : (1 / P.v - 1) * (P.v * (τ₁ - 1)) = (1 - P.v) * (τ₁ - 1) := by
        field_simp [ne_of_gt P.v_pos]
      rw [hsimp]
      have h1m : (1 - P.v) * ((dist (γ.pos 1) (polarPt 1 φ) - P.r) / (1 + P.v)) ≤
          (1 - P.v) * (τ₁ - 1) :=
        mul_le_mul_of_nonneg_left hτ₁_ge (by linarith [P.v_lt_one])
      linarith [show ((1 - P.v) / (1 + P.v)) * (dist (γ.pos 1) (polarPt 1 φ) - P.r) =
        (1 - P.v) * ((dist (γ.pos 1) (polarPt 1 φ) - P.r) / (1 + P.v)) by ring]
    have hx₂_nn : 0 ≤ (1 / P.v - 1) * (intruderRadius P u₂ τ₂ - P.rho) :=
      mul_nonneg (le_of_lt hinv_pos) (sub_nonneg.mpr hx₂.1)
    rw [hu₁t, hu₂t] at hbd
    nlinarith
  · have hbd := capture_order_bound P γ (φ := -φ) ⟨hu₂a, by simp [hu₁a]⟩
      hτ₂l hτ₂u hτ₁l hτ₁u hord hc₂ hc₁
    rw [hD_sym] at hbd
    have hx₂ := intruderRadius_mem_Icc P u₂ hτ₂l hτ₂u
    have hx₁ := intruderRadius_mem_Icc P u₁ hτ₁l hτ₁u
    have hnn : 0 ≤ (1 / P.v - 1) * ((1 - intruderRadius P u₂ τ₂) +
        (intruderRadius P u₁ τ₁ - P.rho)) :=
      mul_nonneg (le_of_lt hinv_pos) (by linarith)
    rw [hu₁t, hu₂t] at hbd
    linarith

/-- Offline trajectory capturing two intruders `u₁` at `(t₁, φ)` and `u₂` at `(t₁ + δ, -φ)` when
`1 ≤ t₁` and `dist (polarPt 1 φ) (polarPt ρ (-φ)) - 2r ≤ δ + travelTime`. -/
private theorem offline_captures_pair (P : ProblemInstance) {φ t₁ δ : ℝ}
    (hφ0 : 0 < φ) (hφθ : φ ≤ P.theta) (hφ2 : φ ≤ Real.pi / 2)
    (ht₁ : 1 ≤ t₁)
    (hD_pos : 2 * P.r < dist (polarPt 1 φ) (polarPt P.rho (-φ)))
    (hreach : dist (polarPt 1 φ) (polarPt P.rho (-φ)) - 2 * P.r ≤ δ + P.travelTime)
    (u₁ u₂ : Intruder P)
    (hu₁t : u₁.arrivalTime = t₁) (hu₁a : u₁.angle = φ)
    (hu₂t : u₂.arrivalTime = t₁ + δ) (hu₂a : u₂.angle = -φ) :
    optReward P [u₁, u₂] = 2 := by
  set D : ℝ := dist (polarPt 1 φ) (polarPt P.rho (-φ))
  have hD0 : 0 < D := by linarith [P.r_pos]
  set a : EuclideanSpace ℝ (Fin 2) := polarPt 1 φ
  set b : EuclideanSpace ℝ (Fin 2) := polarPt P.rho (-φ)
  set s₁ : ℝ := P.r / D
  set s₂ : ℝ := 1 - s₁
  have hs₁0 : 0 ≤ s₁ := div_nonneg (le_of_lt P.r_pos) (le_of_lt hD0)
  have hs₁_lt_half : s₁ < 1 / 2 := by
    rw [div_lt_div_iff₀ hD0 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs₁1 : s₁ ≤ 1 := by linarith
  have hs₂0 : 0 ≤ s₂ := by linarith
  have hs₂1 : s₂ ≤ 1 := by linarith
  set q₁ : EuclideanSpace ℝ (Fin 2) := (1 - s₁) • a + s₁ • b
  set q₂ : EuclideanSpace ℝ (Fin 2) := (1 - s₂) • a + s₂ • b
  have ha_cone : inCone φ a := inCone_polarPt zero_le_one le_rfl (by linarith) le_rfl
  have hb_cone : inCone φ b :=
    inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one) le_rfl (by linarith)
  have hsub_cone : ∀ p, inCone φ p → inCone P.theta p := by
    intro p hp
    rw [inCone_iff] at hp
    rcases hp with ⟨y, α, hy0, hy1, hαl, hαu, rfl⟩
    exact inCone_polarPt hy0 hy1 (by linarith) (by linarith)
  have hq₁_cone : inCone φ q₁ := inCone_segment_of_le_pi_div_two hφ2 ha_cone hb_cone hs₁0 hs₁1
  have hq₂_cone : inCone φ q₂ := inCone_segment_of_le_pi_div_two hφ2 ha_cone hb_cone hs₂0 hs₂1
  have hq₁_norm : dist 0 q₁ ≤ 1 := by
    rw [dist_zero_left]
    exact norm_le_one_of_inCone hq₁_cone
  have hq₁₂ : dist q₁ q₂ = D - 2 * P.r := by
    have hdiff : q₁ - q₂ = (1 - 2 * s₁) • (a - b) := by simp only [q₁, q₂, s₂]; module
    have h12 : 0 ≤ 1 - 2 * s₁ := by linarith
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h12, ← dist_eq_norm]
    have hD_eq : dist a b = D := rfl
    rw [hD_eq]
    simp only [s₁]
    have hmul : (1 - 2 * (P.r / D)) * D = D - 2 * P.r := by
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hD0)]
    exact hmul
  have hT_pos : 0 < D - 2 * P.r := by linarith
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t ≤ t₁ then linearMove 0 q₁ 0 t₁ t else linearMove q₁ q₂ t₁ (t₁ + (D - 2 * P.r)) t
  have hft₁ : f t₁ = q₁ := by
    simp [f, linearMove_ge_right 0 q₁ (by linarith : 0 < t₁) le_rfl]
  have hlip : LipschitzWith 1 f := by
    refine lipschitzWith_one_of_dist_le (dist_le_of_split (c := t₁) ?_ ?_)
    · intro x y hx hy
      simp only [f, hx, hy, ↓reduceIte]
      exact dist_linearMove_le 0 q₁ (by linarith) (by linarith) x y
    · intro x y hx hy
      have hf_eq : ∀ t, t₁ ≤ t → f t = linearMove q₁ q₂ t₁ (t₁ + (D - 2 * P.r)) t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [hft₁, linearMove_le_left q₁ q₂ (by linarith) le_rfl]
        · simp [f, not_le.mpr hlt]
      rw [hf_eq x hx, hf_eq y hy]
      exact dist_linearMove_le q₁ q₂ (by linarith) (by linarith [hq₁₂]) x y
  have hcone : ∀ t, 0 ≤ t → inCone P.theta (f t) := by
    intro t _
    apply hsub_cone
    by_cases ht : t ≤ t₁
    · simp only [f, ht, ↓reduceIte]
      exact linearMove_inCone_from_zero hq₁_cone
    · simp only [f, ht, ↓reduceIte]
      exact linearMove_inCone_of_le_pi_div_two hφ2 hq₁_cone hq₂_cone
  let γ : Trajectory P := ⟨f, hlip, hcone⟩
  have hcap1 : capturedBy P γ u₁ := by
    rw [capturedBy_iff]
    refine ⟨t₁, by linarith, by linarith [P.travelTime_pos], ?_⟩
    change dist (f t₁) (intruderPos P u₁ t₁) ≤ P.r
    rw [hft₁, intruderPos_eq, ← hu₁t, intruderRadius_arrival, hu₁a]
    have hdiff : q₁ - a = s₁ • (b - a) := by simp only [q₁]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs₁0, ← dist_eq_norm, dist_comm]
    simp only [s₁, D, a, b]
    rw [div_mul_cancel₀ _ (ne_of_gt hD0)]
  have hcap2 : capturedBy P γ u₂ := by
    rw [capturedBy_iff]
    refine ⟨t₁ + δ + P.travelTime, by linarith [P.travelTime_pos], by linarith, ?_⟩
    have hge : t₁ + (D - 2 * P.r) ≤ t₁ + δ + P.travelTime := by linarith
    have hf2 : f (t₁ + δ + P.travelTime) = q₂ := by
      simp [f, not_le.mpr (by linarith : t₁ < t₁ + δ + P.travelTime),
        linearMove_ge_right q₁ q₂ (by linarith : t₁ < t₁ + (D - 2 * P.r)) hge]
    change dist (f (t₁ + δ + P.travelTime)) (intruderPos P u₂ (t₁ + δ + P.travelTime)) ≤ P.r
    rw [hf2, intruderPos_eq, ← hu₂t, intruderRadius_perim, hu₂a]
    have hdiff : q₂ - b = s₁ • (a - b) := by simp only [q₂, s₂]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs₁0, ← dist_eq_norm]
    simp only [s₁, D, a, b]
    rw [div_mul_cancel₀ _ (ne_of_gt hD0)]
  apply le_antisymm (optReward_le_length P [u₁, u₂])
  have hcnt : captureCount P γ [u₁, u₂] = 2 := by
    simpa using captureCount_eq_length_of_forall P γ [u₁, u₂] (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption)
  exact le_trans (le_of_eq hcnt.symm) (captureCount_le_optReward P γ [u₁, u₂])

/-- Theorem `thm:At_best_2` (`main.tex:282-315`): if `(1 - ρ) / v ≤ atBestTwoThresh P`, then every
`c`-competitive online algorithm satisfies `c ≥ 2`. -/
theorem at_best_two_competitive (P : ProblemInstance) (hcond : P.travelTime ≤ atBestTwoThresh P)
    (A : OnlineAlgorithm P) (c : ℝ) (hcomp : IsCompetitive P A c) : 2 ≤ c := by
  rw [isCompetitive_iff] at hcomp
  set φ : ℝ := twoBoundAngle P
  have hφ0 : 0 < φ := lt_min P.theta_pos (by positivity)
  have hφθ : φ ≤ P.theta := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have hφl : -P.theta ≤ φ := by linarith [P.theta_pos]
  set a : EuclideanSpace ℝ (Fin 2) := polarPt 1 φ
  set b : EuclideanSpace ℝ (Fin 2) := polarPt P.rho (-φ)
  set D : ℝ := dist a b
  have hD_eq : D = atBestTwoThresh P + 2 * P.r := dist_one_rho_twoBound P
  have hD_gt_2r : 2 * P.r < D := by linarith [P.travelTime_pos]
  have hD_pos : 0 < D := by linarith [P.r_pos]
  have hD_sym : dist (polarPt 1 (-φ)) (polarPt P.rho (- -φ)) = D := by
    have hsq : dist (polarPt 1 (-φ)) (polarPt P.rho (- -φ)) ^ 2 = D ^ 2 := by
      simp only [D, a, b]
      rw [dist_polarPt_sq, dist_polarPt_sq, neg_neg,
        show -φ - φ = -(φ - -φ) by ring, Real.cos_neg]
    nlinarith [dist_nonneg (x := polarPt 1 (-φ)) (y := polarPt P.rho (- -φ)), hD_pos]
  set q₁ : EuclideanSpace ℝ (Fin 2) := a + (P.r / D) • (b - a)
  set q₁' : EuclideanSpace ℝ (Fin 2) :=
    polarPt 1 (-φ) + (P.r / D) • (polarPt P.rho (- -φ) - polarPt 1 (-φ))
  have hsinφ_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hD_gt_r1ρ : P.r * (1 + P.rho) < D := by
    have h1 := P.one_sub_rho_lt_travelTime
    have h2 : 1 - P.rho + 2 * P.r < D := by linarith
    nlinarith [P.rho_lt_one, P.r_pos]
  have hq₁_y_pos : 0 < q₁ 1 := by
    have hval : q₁ 1 = Real.sin φ * (1 - P.r * (1 + P.rho) / D) := by
      simp only [q₁, a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        polarPt_apply_one, Real.sin_neg]
      ring
    rw [hval]
    refine mul_pos hsinφ_pos ?_
    rw [sub_pos, div_lt_one hD_pos]
    exact hD_gt_r1ρ
  have hq₁'_y_eq : q₁' 1 = -q₁ 1 := by
    simp only [q₁, q₁', a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      polarPt_apply_one, neg_neg, Real.sin_neg]
    ring
  have hq₁'_x_eq : q₁' 0 = q₁ 0 := by
    simp only [q₁, q₁', a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      polarPt_apply_zero, neg_neg, Real.cos_neg]
  have hgoal_of_le_one : ∀ I : InputInstance P,
      optReward P I = 2 → algReward P A I ≤ 1 → 2 ≤ c := by
    intro I hopt halg
    have h := hcomp.2 I
    rw [hopt] at h
    have h1 : (algReward P A I : ℝ) ≤ 1 := by exact_mod_cast halg
    have h2 : c * (algReward P A I : ℝ) ≤ c * 1 := by nlinarith [hcomp.1]
    push_cast at h
    linarith
  have hpre_nil : ∀ (u₁ u₂ : Intruder P), 1 ≤ u₁.arrivalTime → 1 ≤ u₂.arrivalTime →
      prefixBefore [u₁, u₂] 1 = [] := by
    intro u₁ u₂ h1 h2
    refine prefixBefore_nil_of_ge ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  have hopt_reflected : ∀ (δ : ℝ), 0 ≤ δ → D - 2 * P.r ≤ δ + P.travelTime →
      ∀ (ub ua : Intruder P),
        ub.arrivalTime = 1 → ub.angle = -φ → ua.arrivalTime = 1 + δ → ua.angle = φ →
        optReward P [ub, ua] = 2 := by
    intro δ hδ0 hreach ub ua hubt huba huat huaa
    let va : Intruder P := ⟨1, zero_le_one, φ, hφl, hφθ⟩
    let vb : Intruder P := ⟨1 + δ, by linarith, -φ, by linarith, by linarith⟩
    have hmap : [va, vb].map Intruder.reflect = [ub, ua] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      constructor
      · ext <;> simp [va, hubt, huba]
      · ext <;> simp [vb, huat, huaa]
    rw [← hmap, optReward_reflect]
    exact offline_captures_pair P hφ0 hφθ hφ2 le_rfl hD_gt_2r hreach va vb rfl rfl rfl rfl
  set ε : ℝ := D - 2 * P.r - P.travelTime
  have hε_eq : ε = D - 2 * P.r - P.travelTime := rfl
  have hε_nn : 0 ≤ ε := by linarith
  rcases eq_or_lt_of_le hε_nn with hε_zero | hε_pos
  · -- Equality case `travelTime = D - 2r`: test `I₁`, `I₂`, `I₃`.
    let u₁a : Intruder P := ⟨1, zero_le_one, φ, hφl, hφθ⟩
    let u₁b : Intruder P := ⟨1, zero_le_one, -φ, by linarith, by linarith⟩
    let I₁ : InputInstance P := [u₁a, u₁b]
    have hopt1 : optReward P I₁ = 2 :=
      offline_captures_pair P (δ := 0) hφ0 hφθ hφ2 le_rfl hD_gt_2r (by linarith) u₁a u₁b
        rfl rfl (by simp [u₁b]) rfl
    by_cases hcap1 : capturedBy P (A.run I₁) u₁a ∧ capturedBy P (A.run I₁) u₁b
    · rcases hcap1 with ⟨hca_ex, hcb_ex⟩
      rw [capturedBy_iff] at hca_ex hcb_ex
      rcases hca_ex with ⟨τa, hτal, hτau, hca⟩
      rcases hcb_ex with ⟨τb, hτbl, hτbu, hcb⟩
      have hpos_cases : (A.run I₁).pos 1 = q₁ ∨ (A.run I₁).pos 1 = q₁' := by
        rcases le_total τa τb with hord | hord
        · exact Or.inl (force_intercept_point P (A.run I₁) (ε := 0) hD_gt_2r (by linarith)
            rfl rfl (by simp [u₁b]) rfl hτal hτau hτbl hτbu hord hca hcb)
        · have h := force_intercept_point P (A.run I₁) (φ := -φ) (ε := 0)
            (by linarith [hD_sym]) (by linarith [hD_sym])
            rfl rfl (by simp [u₁a]) (by simp [u₁a]) hτbl hτbu hτal hτau hord hcb hca
          rw [hD_sym] at h
          exact Or.inr h
      have hdist_q₁_a : dist q₁ a = P.r := by
        have hdiff : q₁ - a = (P.r / D) • (b - a) := by simp only [q₁]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt P.r_pos)
          (le_of_lt hD_pos)), ← dist_eq_norm, dist_comm]
        exact div_mul_cancel₀ _ (ne_of_gt hD_pos)
      have hgap : P.r < dist q₁' a := by
        refine lt_dist_of_sq_lt ?_
        have hsq : dist q₁' a ^ 2 = dist q₁ a ^ 2 + 4 * q₁ 1 * Real.sin φ := by
          rw [dist_sq_eq_coords, dist_sq_eq_coords, hq₁'_x_eq, hq₁'_y_eq]
          simp only [a, polarPt_apply_one, one_mul]
          ring
        rw [hsq, hdist_q₁_a]
        nlinarith
      have hdist_q₁_neg : dist q₁ (polarPt 1 (-φ)) = dist q₁' a := by
        have hsq : dist q₁ (polarPt 1 (-φ)) ^ 2 = dist q₁' a ^ 2 := by
          rw [dist_sq_eq_coords, dist_sq_eq_coords, hq₁'_x_eq, hq₁'_y_eq]
          simp only [a, polarPt_apply_zero, polarPt_apply_one, Real.cos_neg, Real.sin_neg]
          ring
        nlinarith [dist_nonneg (x := q₁) (y := polarPt 1 (-φ)), dist_nonneg (x := q₁') (y := a)]
      set δ : ℝ := ((1 - P.v) / (1 + P.v)) * (dist q₁' a - P.r) / 2
      have hδ_pos : 0 < δ := by
        have h1 : 0 < 1 - P.v := sub_pos.mpr P.v_lt_one
        have h2 : 0 < 1 + P.v := by linarith [P.v_pos]
        have h3 : 0 < dist q₁' a - P.r := sub_pos.mpr hgap
        positivity
      rcases hpos_cases with hAt_q₁ | hAt_q₁'
      · let u₃b : Intruder P := ⟨1, zero_le_one, -φ, by linarith, by linarith⟩
        let u₃a : Intruder P := ⟨1 + δ, by linarith, φ, hφl, hφθ⟩
        let I₃ : InputInstance P := [u₃b, u₃a]
        have hopt3 : optReward P I₃ = 2 :=
          hopt_reflected δ (le_of_lt hδ_pos) (by linarith) u₃b u₃a rfl rfl rfl rfl
        apply hgoal_of_le_one I₃ hopt3
        rw [algReward_eq]
        apply captureCount_pair_le_one
        have hpos1 : (A.run I₃).pos 1 = q₁ :=
          (A.causal I₃ I₁ 1 zero_le_one
            (by rw [hpre_nil u₃b u₃a le_rfl (by linarith), hpre_nil u₁a u₁b le_rfl le_rfl])).trans
            hAt_q₁
        exact cannot_capture_pair_from_far_point P (A.run I₃) (φ := -φ)
          (by linarith [hD_sym]) hδ_pos
          (by rw [hpos1, hdist_q₁_neg]; linarith [show δ = ((1 - P.v) / (1 + P.v)) *
            (dist q₁' a - P.r) / 2 from rfl])
          rfl rfl rfl (by simp [u₃a])
      · let u₂a : Intruder P := ⟨1, zero_le_one, φ, hφl, hφθ⟩
        let u₂b : Intruder P := ⟨1 + δ, by linarith, -φ, by linarith, by linarith⟩
        let I₂ : InputInstance P := [u₂a, u₂b]
        have hopt2 : optReward P I₂ = 2 :=
          offline_captures_pair P hφ0 hφθ hφ2 le_rfl hD_gt_2r
            (by linarith) u₂a u₂b rfl rfl rfl rfl
        apply hgoal_of_le_one I₂ hopt2
        rw [algReward_eq]
        apply captureCount_pair_le_one
        have hpos1 : (A.run I₂).pos 1 = q₁' :=
          (A.causal I₂ I₁ 1 zero_le_one
            (by rw [hpre_nil u₂a u₂b le_rfl (by linarith), hpre_nil u₁a u₁b le_rfl le_rfl])).trans
            hAt_q₁'
        exact cannot_capture_pair_from_far_point P (A.run I₂) (φ := φ)
          (by linarith) hδ_pos
          (by rw [hpos1]; linarith [show δ = ((1 - P.v) / (1 + P.v)) *
            (dist q₁' a - P.r) / 2 from rfl])
          rfl rfl rfl rfl
    · exact hgoal_of_le_one I₁ hopt1
        (by rw [algReward_eq]; exact captureCount_pair_le_one _ _ _ _ hcap1)
  · -- Strict case `ε = D - 2r - travelTime > 0`: test `I₄` and `I₅`.
    let u₄a : Intruder P := ⟨1, zero_le_one, φ, hφl, hφθ⟩
    let u₄b : Intruder P := ⟨1 + ε, by linarith, -φ, by linarith, by linarith⟩
    let I₄ : InputInstance P := [u₄a, u₄b]
    let u₅b : Intruder P := ⟨1, zero_le_one, -φ, by linarith, by linarith⟩
    let u₅a : Intruder P := ⟨1 + ε, by linarith, φ, hφl, hφθ⟩
    let I₅ : InputInstance P := [u₅b, u₅a]
    have hopt4 : optReward P I₄ = 2 :=
      offline_captures_pair P hφ0 hφθ hφ2 le_rfl hD_gt_2r
        (by linarith) u₄a u₄b rfl rfl rfl rfl
    have hopt5 : optReward P I₅ = 2 :=
      hopt_reflected ε (le_of_lt hε_pos) (by linarith) u₅b u₅a rfl rfl rfl rfl
    have hinv_pos : 0 < 1 / P.v - 1 := by
      rw [sub_pos, one_lt_div P.v_pos]
      exact P.v_lt_one
    by_cases hcap4 : capturedBy P (A.run I₄) u₄a ∧ capturedBy P (A.run I₄) u₄b
    · by_cases hcap5 : capturedBy P (A.run I₅) u₅b ∧ capturedBy P (A.run I₅) u₅a
      · exfalso
        rcases hcap4 with ⟨hca4, hcb4⟩
        rw [capturedBy_iff] at hca4 hcb4
        rcases hca4 with ⟨τa, hτal, hτau, hca⟩
        rcases hcb4 with ⟨τb, hτbl, hτbu, hcb⟩
        have hord4 : τa ≤ τb := by
          by_contra hlt
          push Not at hlt
          have hbd := capture_order_bound P (A.run I₄) (φ := -φ)
            (by simp [u₄b, u₄a]) hτbl hτbu hτal hτau (le_of_lt hlt) hcb hca
          rw [hD_sym] at hbd
          have hxb := intruderRadius_mem_Icc P u₄b hτbl hτbu
          have hxa := intruderRadius_mem_Icc P u₄a hτal hτau
          have hnn : 0 ≤ (1 / P.v - 1) * ((1 - intruderRadius P u₄b τb) +
              (intruderRadius P u₄a τa - P.rho)) :=
            mul_nonneg (le_of_lt hinv_pos) (by linarith)
          dsimp [u₄a, u₄b] at hbd
          linarith
        have hpos4 : (A.run I₄).pos 1 = q₁ :=
          force_intercept_point P (A.run I₄) hD_gt_2r hε_eq rfl rfl rfl rfl
            hτal hτau hτbl hτbu hord4 hca hcb
        rcases hcap5 with ⟨hcb5_ex, hca5_ex⟩
        rw [capturedBy_iff] at hcb5_ex hca5_ex
        rcases hcb5_ex with ⟨σb, hσbl, hσbu, hcb5⟩
        rcases hca5_ex with ⟨σa, hσal, hσau, hca5⟩
        have hord5 : σb ≤ σa := by
          by_contra hlt
          push Not at hlt
          have hbd := capture_order_bound P (A.run I₅) ⟨rfl, rfl⟩ hσal hσau hσbl hσbu
            (le_of_lt hlt) hca5 hcb5
          have hxa := intruderRadius_mem_Icc P u₅a hσal hσau
          have hxb := intruderRadius_mem_Icc P u₅b hσbl hσbu
          have hnn : 0 ≤ (1 / P.v - 1) * ((1 - intruderRadius P u₅a σa) +
              (intruderRadius P u₅b σb - P.rho)) :=
            mul_nonneg (le_of_lt hinv_pos) (by linarith)
          dsimp [u₅a, u₅b, D, a, b] at hbd
          linarith
        have hpos5 : (A.run I₅).pos 1 = q₁' := by
          have h := force_intercept_point P (A.run I₅) (φ := -φ) (ε := ε)
            (by linarith [hD_sym]) (by linarith [hD_sym])
            rfl rfl rfl (by simp [u₅a]) hσbl hσbu hσal hσau hord5 hcb5 hca5
          rwa [hD_sym] at h
        have hsame : (A.run I₄).pos 1 = (A.run I₅).pos 1 :=
          A.causal I₄ I₅ 1 zero_le_one
            (by rw [hpre_nil u₄a u₄b le_rfl (by linarith), hpre_nil u₅b u₅a le_rfl (by linarith)])
        have hqq : q₁ = q₁' := by rw [← hpos4, hsame, hpos5]
        have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hqq
        linarith
      · exact hgoal_of_le_one I₅ hopt5
          (by rw [algReward_eq]; exact captureCount_pair_le_one _ _ _ _ hcap5)
    · exact hgoal_of_le_one I₄ hopt4
        (by rw [algReward_eq]; exact captureCount_pair_le_one _ _ _ _ hcap4)

/-- Corollary of Theorem `thm:At_best_2` (`main.tex:283`): `2 ≤ c(P)` in `ℝ≥0∞`. -/
theorem problemCompetitiveRatio_ge_two (P : ProblemInstance)
    (hcond : P.travelTime ≤ atBestTwoThresh P) :
    (2 : ℝ≥0∞) ≤ problemCompetitiveRatio P := by
  simpa using le_problemCompetitiveRatio_of_isCompetitive_ge P (b := 2)
    (at_best_two_competitive P hcond)

/-- Non-vacuity witness for Theorem `thm:At_best_2`: concrete instances in both `θ ≤ π / 2` and
`θ > π / 2` regimes satisfy `P.travelTime ≤ atBestTwoThresh P`. -/
theorem at_best_two_nonvacuity :
    (∃ P : ProblemInstance, P.theta ≤ Real.pi / 2 ∧ P.travelTime ≤ atBestTwoThresh P) ∧
    (∃ P : ProblemInstance, Real.pi / 2 < P.theta ∧ P.travelTime ≤ atBestTwoThresh P) := by
  constructor
  · let P : ProblemInstance :=
      { theta := Real.pi / 2
        rho := 3 / 5
        v := 1 / 2
        r := 1 / 10
        theta_pos := by positivity
        theta_le_pi := by linarith [Real.pi_pos]
        rho_pos := by norm_num
        rho_lt_one := by norm_num
        v_pos := by norm_num
        v_lt_one := by norm_num
        r_pos := by norm_num
        r_lt_rho := by norm_num }
    have hθ : P.theta ≤ Real.pi / 2 := le_rfl
    refine ⟨P, hθ, ?_⟩
    simp only [atBestTwoThresh, hθ, ↓reduceIte, ProblemInstance.travelTime_eq]
    dsimp [P]
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    have hsq : Real.sqrt (1 + (3 / 5 : ℝ) ^ 2 - 2 * (3 / 5) * -1) = 8 / 5 := by
      rw [show (1 + (3 / 5 : ℝ) ^ 2 - 2 * (3 / 5) * -1) = (8 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  · let P : ProblemInstance :=
      { theta := 2 * Real.pi / 3
        rho := 3 / 5
        v := 1 / 2
        r := 1 / 10
        theta_pos := by positivity
        theta_le_pi := by linarith [Real.pi_pos]
        rho_pos := by norm_num
        rho_lt_one := by norm_num
        v_pos := by norm_num
        v_lt_one := by norm_num
        r_pos := by norm_num
        r_lt_rho := by norm_num }
    have hθ : Real.pi / 2 < P.theta := by dsimp [P]; linarith [Real.pi_pos]
    refine ⟨P, hθ, ?_⟩
    simp only [atBestTwoThresh, not_le.mpr hθ, ↓reduceIte, ProblemInstance.travelTime_eq]
    dsimp [P]
    norm_num

end Papers.arxiv_2110_04667
