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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Limits for Conical Perimeter Defense

This module formalizes Section 3 (`sec:Fundamental_limits`, `main.tex:192-315`) of Bajaj et al.,
*Competitive Perimeter Defense of Conical Environments* (`arXiv:2110.04667`).

## Main results

* `capture_rad_lim_dist`, `capture_rad_lim_inCone`, `capture_rad_lim_clamped`,
  `capture_rad_lim_outside_cone_counterexample`: Lemma `lem:capture_rad_lim` (`main.tex:194-205`).
* `min_time_lt_pi_div_two`, `min_time_ge_pi_div_two`, `min_time_counterexample_small_theta`,
  `min_time_counterexample_pi`, `min_time_counterexample_obtuse`: Lemma `lem:min_time`
  (`main.tex:214-240`), including sharp repaired bounds and boundary counterexamples.
* `no_c_competitive`, `no_c_problemCompetitiveRatio_eq_top`, `no_algorithm_captures_all`,
  `no_c_nonvacuity`: Theorem `thm:no_c` (`main.tex:243-273`), proved unconditionally for all
  `θ ∈ (0, π]`. (Theorem `thm:At_best_2` is formalized in `Papers.arxiv_2110_04667.AtBestTwo`.)
-/

public section

namespace Papers.arxiv_2110_04667

open scoped ENNReal

/-! ### Lemma `lem:capture_rad_lim` (`main.tex:194-205`) -/

/-- Geometric core of Lemma `lem:capture_rad_lim`: for any `0 < θ < π / 2` and `0 < ρ`, every
perimeter point `(ρ, α)` with `|α| ≤ θ` lies within distance `ρ * tan θ` of `(ρ / cos θ, 0)`. -/
theorem capture_rad_lim_dist {θ ρ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hρ : 0 < ρ)
    (hαl : -θ ≤ α) (hαu : α ≤ θ) :
    dist (polarPt (ρ / Real.cos θ) 0) (polarPt ρ α) ≤ ρ * Real.tan θ := by
  have hcosθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hcos_ge : Real.cos θ ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos])
      (abs_le.mpr ⟨hαl, hαu⟩)
  have htan_nn : 0 ≤ ρ * Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ0) (by linarith [Real.pi_pos])
    positivity
  refine dist_le_of_sq_le htan_nn ?_
  rw [dist_polarPt_sq, zero_sub, Real.cos_neg, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcosθ
  have hstep :
      (ρ / Real.cos θ) ^ 2 + ρ ^ 2 - 2 * (ρ / Real.cos θ) * ρ * Real.cos α ≤
        (ρ / Real.cos θ) ^ 2 + ρ ^ 2 - 2 * (ρ / Real.cos θ) * ρ * Real.cos θ := by
    have hcoeff : 0 ≤ 2 * (ρ / Real.cos θ) * ρ := by positivity
    nlinarith
  refine le_trans hstep ?_
  have heq :
      (ρ / Real.cos θ) ^ 2 + ρ ^ 2 - 2 * (ρ / Real.cos θ) * ρ * Real.cos θ =
        (ρ * (Real.sin θ / Real.cos θ)) ^ 2 := by
    field_simp [hcos_ne]
    nlinarith [hsc]
  exact le_of_eq heq

/-- Lemma `lem:capture_rad_lim` (`main.tex:194-205`) inside `E(θ)` when `ρ ≤ cos θ`: positioning
the vehicle at `(ρ / cos θ, 0) ∈ E(θ)` captures all intruders and yields a `1`-competitive
algorithm. -/
theorem capture_rad_lim_inCone (P : ProblemInstance) (hθ : P.theta < Real.pi / 4)
    (hr : P.rho * Real.tan P.theta ≤ P.r) (hρ : P.rho ≤ Real.cos P.theta) :
    inCone P.theta (polarPt (P.rho / Real.cos P.theta) 0) ∧
      ∃ A : OnlineAlgorithm P,
        (∀ I t, (A.run I).pos t = polarPt (P.rho / Real.cos P.theta) 0) ∧
        (∀ I, ∀ u ∈ I, capturedBy P (A.run I) u) ∧
        IsCompetitive P A 1 := by
  have hθ2 : P.theta < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcosθ : 0 < Real.cos P.theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.theta_pos], hθ2⟩
  have hcone : inCone P.theta (polarPt (P.rho / Real.cos P.theta) 0) :=
    inCone_polarPt (div_nonneg (le_of_lt P.rho_pos) (le_of_lt hcosθ))
      ((div_le_one hcosθ).mpr hρ) (by linarith [P.theta_pos]) (le_of_lt P.theta_pos)
  let A : OnlineAlgorithm P :=
    { run := fun _ ↦ Trajectory.const _ hcone
      causal := fun _ _ _ _ _ ↦ rfl }
  have hcap : ∀ I, ∀ u ∈ I, capturedBy P (A.run I) u := by
    intro I u _
    rw [capturedBy_iff]
    refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
    rw [Trajectory.const_pos, intruderPos_eq, intruderRadius_perim]
    exact le_trans (capture_rad_lim_dist P.theta_pos hθ2 P.rho_pos u.angle_ge u.angle_le) hr
  exact ⟨hcone, A, fun I t ↦ Trajectory.const_pos _ hcone t, hcap,
    isCompetitive_of_forall_captured P A hcap⟩

/-- Clamped variant of Lemma `lem:capture_rad_lim` requiring no `ρ ≤ cos θ` condition: positioning
the vehicle at `(min 1 (ρ / cos θ), 0) ∈ E(θ)` always captures all intruders whenever `θ < π / 4`
and `r ≥ ρ * tan θ`. -/
theorem capture_rad_lim_clamped (P : ProblemInstance) (hθ : P.theta < Real.pi / 4)
    (hr : P.rho * Real.tan P.theta ≤ P.r) :
    ∃ A : OnlineAlgorithm P,
      (∀ I t, (A.run I).pos t = polarPt (min 1 (P.rho / Real.cos P.theta)) 0) ∧
      (∀ I, ∀ u ∈ I, capturedBy P (A.run I) u) ∧
      IsCompetitive P A 1 := by
  have hθ2 : P.theta < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcosθ : 0 < Real.cos P.theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.theta_pos], hθ2⟩
  set x : ℝ := min 1 (P.rho / Real.cos P.theta)
  have hx0 : 0 ≤ x := le_min zero_le_one (div_nonneg (le_of_lt P.rho_pos) (le_of_lt hcosθ))
  have hx1 : x ≤ 1 := min_le_left _ _
  have hcone : inCone P.theta (polarPt x 0) :=
    inCone_polarPt hx0 hx1 (by linarith [P.theta_pos]) (le_of_lt P.theta_pos)
  let A : OnlineAlgorithm P :=
    { run := fun _ ↦ Trajectory.const _ hcone
      causal := fun _ _ _ _ _ ↦ rfl }
  have hcap : ∀ I, ∀ u ∈ I, capturedBy P (A.run I) u := by
    intro I u _
    rw [capturedBy_iff]
    refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
    rw [Trajectory.const_pos, intruderPos_eq, intruderRadius_perim]
    rcases le_or_gt (P.rho / Real.cos P.theta) 1 with hle | hgt
    · have hx_eq : x = P.rho / Real.cos P.theta := min_eq_right hle
      rw [hx_eq]
      exact le_trans (capture_rad_lim_dist P.theta_pos hθ2 P.rho_pos u.angle_ge u.angle_le) hr
    · have hx_eq : x = 1 := min_eq_left (le_of_lt hgt)
      rw [hx_eq]
      have htan_nn : 0 ≤ P.rho * Real.tan P.theta := by
        rw [Real.tan_eq_sin_div_cos]
        have hsin : 0 ≤ Real.sin P.theta :=
          Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt P.theta_pos) (by linarith [Real.pi_pos])
        exact mul_nonneg (le_of_lt P.rho_pos) (div_nonneg hsin (le_of_lt hcosθ))
      refine le_trans (dist_le_of_sq_le htan_nn ?_) hr
      rw [dist_polarPt_sq, zero_sub, Real.cos_neg, Real.tan_eq_sin_div_cos]
      have hcos_ge : Real.cos P.theta ≤ Real.cos u.angle := by
        rw [← Real.cos_abs u.angle]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (abs_le.mpr ⟨u.angle_ge, u.angle_le⟩)
      have hcos_ne : Real.cos P.theta ≠ 0 := ne_of_gt hcosθ
      have hsc : Real.sin P.theta ^ 2 = 1 - Real.cos P.theta ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq P.theta]
      have hrho_gt : Real.cos P.theta < P.rho := (one_lt_div hcosθ).mp hgt
      have h1 : 1 ^ 2 + P.rho ^ 2 - 2 * 1 * P.rho * Real.cos u.angle ≤
          1 + P.rho ^ 2 - 2 * P.rho * Real.cos P.theta := by
        nlinarith [P.rho_pos]
      refine le_trans h1 ?_
      have hdiff : 0 ≤ (P.rho * (Real.sin P.theta / Real.cos P.theta)) ^ 2 -
          (1 + P.rho ^ 2 - 2 * P.rho * Real.cos P.theta) := by
        have hfactor :
            (P.rho * (Real.sin P.theta / Real.cos P.theta)) ^ 2 -
              (1 + P.rho ^ 2 - 2 * P.rho * Real.cos P.theta) =
              ((P.rho - Real.cos P.theta) *
                (P.rho + Real.cos P.theta - 2 * P.rho * Real.cos P.theta ^ 2)) /
                Real.cos P.theta ^ 2 := by
          field_simp [hcos_ne]
          nlinarith [hsc]
        rw [hfactor]
        have hcos_lt1 : Real.cos P.theta < 1 := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) P.theta_pos
          simpa using this
        have hpos2 : 0 < P.rho + Real.cos P.theta - 2 * P.rho * Real.cos P.theta ^ 2 := by
          have h1 : P.rho * Real.cos P.theta ^ 2 < P.rho * 1 := by
            have hsq : Real.cos P.theta ^ 2 < 1 := by nlinarith [hcosθ, hcos_lt1]
            nlinarith [P.rho_pos]
          have h2 : P.rho * Real.cos P.theta ^ 2 < Real.cos P.theta := by
            have : P.rho * Real.cos P.theta < 1 := by nlinarith [P.rho_lt_one, hcos_lt1, hcosθ]
            nlinarith [hcosθ]
          linarith
        exact div_nonneg (mul_nonneg (by linarith) (le_of_lt hpos2)) (sq_nonneg _)
      linarith
  exact ⟨A, fun I t ↦ Trajectory.const_pos _ hcone t, hcap,
    isCompetitive_of_forall_captured P A hcap⟩

private abbrev mkLimInst (θ ρ v r : ℝ)
    (hθ0 : 0 < θ := by positivity) (hθ1 : θ ≤ Real.pi := by linarith [Real.pi_pos])
    (hρ0 : 0 < ρ := by norm_num) (hρ1 : ρ < 1 := by norm_num)
    (hv0 : 0 < v := by norm_num) (hv1 : v < 1 := by norm_num)
    (hr0 : 0 < r := by norm_num) (hr1 : r < ρ := by norm_num) : ProblemInstance :=
  ⟨θ, ρ, v, r, hθ0, hθ1, hρ0, hρ1, hv0, hv1, hr0, hr1⟩

/-- Counterexample witnessing that `(ρ / cos θ, 0)` need not lie in `E(θ)` under the literal
hypotheses of Lemma `lem:capture_rad_lim` (`θ < π / 4` and `r ≥ ρ * tan θ`) when `ρ > cos θ`. -/
theorem capture_rad_lim_outside_cone_counterexample :
    ∃ P : ProblemInstance,
      P.theta < Real.pi / 4 ∧ P.rho * Real.tan P.theta ≤ P.r ∧
      ¬ inCone P.theta (polarPt (P.rho / Real.cos P.theta) 0) := by
  let P : ProblemInstance := mkLimInst (Real.pi / 6) (9 / 10) (1 / 2) (3 / 5)
  refine ⟨P, by dsimp [P]; linarith [Real.pi_pos], ?_, ?_⟩
  · dsimp [P]
    rw [Real.tan_pi_div_six]
    have hsq2 : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hpos : 0 < Real.sqrt 3 := by positivity
    rw [show (9 / 10 : ℝ) * (1 / Real.sqrt 3) = (9 / 10) / Real.sqrt 3 by ring,
      div_le_iff₀ hpos]
    linarith
  · intro hcone
    have hnorm := norm_le_one_of_inCone hcone
    dsimp [P] at hnorm
    rw [Real.cos_pi_div_six] at hnorm
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    rw [norm_polarPt _ 0 (div_nonneg (by norm_num) (le_of_lt hpos))] at hnorm
    rw [div_le_one hpos] at hnorm
    have hsq : Real.sqrt 3 < 9 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-! ### Lemma `lem:min_time` (`main.tex:214-240`) -/

/-- Expression claimed by Lemma `lem:min_time` (`main.tex:215`): `2(ρ sin θ - r)` if `θ < π / 2`
and `2(ρ - r)` otherwise. -/
noncomputable def minSwitchTime (P : ProblemInstance) : ℝ :=
  if P.theta < Real.pi / 2 then 2 * (P.rho * Real.sin P.theta - P.r) else 2 * (P.rho - P.r)

/-- A time `T ≥ 0` is achievable for switching between capturing `(ρ, θ)` and capturing `(ρ, -θ)`
iff there exists a valid trajectory `γ` in `E(θ)` with `dist (γ 0) (ρ, θ) ≤ r` and
`dist (γ T) (ρ, -θ) ≤ r`. -/
def CanSwitchBetweenEnds (P : ProblemInstance) (T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ γ : Trajectory P,
    dist (γ.pos 0) (polarPt P.rho P.theta) ≤ P.r ∧
    dist (γ.pos T) (polarPt P.rho (-P.theta)) ≤ P.r

/-- Sharp repaired Lemma `lem:min_time`, case (i) (`θ < π / 2` and `r ≤ ρ sin θ`): the exact
minimum switching time between capturing `(ρ, θ)` and `(ρ, -θ)` is `2(ρ sin θ - r)`. -/
theorem min_time_lt_pi_div_two (P : ProblemInstance) (hθ : P.theta < Real.pi / 2)
    (hr : P.r ≤ P.rho * Real.sin P.theta) :
    IsLeast { T : ℝ | CanSwitchBetweenEnds P T } (2 * (P.rho * Real.sin P.theta - P.r)) := by
  have hT0 : 0 ≤ 2 * (P.rho * Real.sin P.theta - P.r) := by linarith
  have hsin_pos : 0 < Real.sin P.theta :=
    Real.sin_pos_of_pos_of_lt_pi P.theta_pos (by linarith [Real.pi_pos])
  constructor
  · set T : ℝ := 2 * (P.rho * Real.sin P.theta - P.r)
    have hdist_ends : dist (polarPt P.rho P.theta) (polarPt P.rho (-P.theta)) =
        2 * P.rho * Real.sin P.theta := by
      rw [dist_polarPt_same_radius P.rho P.theta (-P.theta) (le_of_lt P.rho_pos)]
      have hsub : (P.theta - -P.theta) / 2 = P.theta := by ring
      rw [hsub, abs_of_pos hsin_pos]
    set p₁ : EuclideanSpace ℝ (Fin 2) := polarPt P.rho P.theta
    set p₂ : EuclideanSpace ℝ (Fin 2) := polarPt P.rho (-P.theta)
    have hp₁ : inCone P.theta p₁ :=
      inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one)
        (by linarith [P.theta_pos]) le_rfl
    have hp₂ : inCone P.theta p₂ :=
      inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one)
        le_rfl (by linarith [P.theta_pos])
    have hD_pos : 0 < 2 * P.rho * Real.sin P.theta :=
      mul_pos (mul_pos two_pos P.rho_pos) hsin_pos
    set s₁ : ℝ := P.r / (2 * P.rho * Real.sin P.theta)
    set s₂ : ℝ := 1 - s₁
    have hs₁0 : 0 ≤ s₁ := div_nonneg (le_of_lt P.r_pos) (le_of_lt hD_pos)
    have hs₁_le_half : s₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hs₁1 : s₁ ≤ 1 := by linarith
    have hs₂0 : 0 ≤ s₂ := by linarith
    have hs₂1 : s₂ ≤ 1 := by linarith
    set q₁ : EuclideanSpace ℝ (Fin 2) := (1 - s₁) • p₁ + s₁ • p₂
    set q₂ : EuclideanSpace ℝ (Fin 2) := (1 - s₂) • p₁ + s₂ • p₂
    have hq₁_cone : inCone P.theta q₁ :=
      inCone_segment_of_le_pi_div_two (le_of_lt hθ) hp₁ hp₂ hs₁0 hs₁1
    have hq₂_cone : inCone P.theta q₂ :=
      inCone_segment_of_le_pi_div_two (le_of_lt hθ) hp₁ hp₂ hs₂0 hs₂1
    have hq₁_dist : dist q₁ p₁ ≤ P.r := by
      have hdiff : q₁ - p₁ = s₁ • (p₂ - p₁) := by simp only [q₁]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs₁0, ← dist_eq_norm, dist_comm,
        hdist_ends]
      simp only [s₁]
      rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)]
    have hq₂_dist : dist q₂ p₂ ≤ P.r := by
      have hdiff : q₂ - p₂ = s₁ • (p₁ - p₂) := by simp only [q₂, s₂]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs₁0, ← dist_eq_norm, hdist_ends]
      simp only [s₁]
      rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)]
    have hq₁₂_dist : dist q₁ q₂ = T := by
      have hdiff : q₁ - q₂ = (1 - 2 * s₁) • (p₁ - p₂) := by simp only [q₁, q₂, s₂]; module
      have h12s : 0 ≤ 1 - 2 * s₁ := by linarith
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg h12s, ← dist_eq_norm, hdist_ends]
      simp only [s₁, T]
      field_simp [ne_of_gt P.rho_pos, ne_of_gt hsin_pos]
    rcases eq_or_lt_of_le hT0 with hT_eq | hT_pos
    · have hqeq : q₁ = q₂ := by
        rw [← dist_eq_zero, hq₁₂_dist, ← hT_eq]
      refine ⟨hT0, Trajectory.const q₁ hq₁_cone, ?_, ?_⟩
      · simpa using hq₁_dist
      · simpa [hqeq] using hq₂_dist
    · let γ : Trajectory P :=
        { pos := linearMove q₁ q₂ 0 T
          lipschitz := lipschitzWith_one_of_dist_le
            (dist_linearMove_le q₁ q₂ hT_pos (by linarith [hq₁₂_dist]))
          in_cone := fun t _ ↦
            linearMove_inCone_of_le_pi_div_two (le_of_lt hθ) hq₁_cone hq₂_cone }
      refine ⟨hT0, γ, ?_, ?_⟩
      · simpa [γ, linearMove_le_left q₁ q₂ hT_pos le_rfl] using hq₁_dist
      · simpa [γ, linearMove_ge_right q₁ q₂ hT_pos le_rfl] using hq₂_dist
  · rintro T ⟨hT_nn, γ, h0, hT⟩
    have hdist_ends : dist (polarPt P.rho P.theta) (polarPt P.rho (-P.theta)) =
        2 * P.rho * Real.sin P.theta := by
      rw [dist_polarPt_same_radius P.rho P.theta (-P.theta) (le_of_lt P.rho_pos)]
      have hsub : (P.theta - -P.theta) / 2 = P.theta := by ring
      rw [hsub, abs_of_pos hsin_pos]
    have htri : dist (polarPt P.rho P.theta) (polarPt P.rho (-P.theta)) ≤
        dist (polarPt P.rho P.theta) (γ.pos 0) + dist (γ.pos 0) (γ.pos T) +
          dist (γ.pos T) (polarPt P.rho (-P.theta)) := by
      calc
        dist (polarPt P.rho P.theta) (polarPt P.rho (-P.theta))
            ≤ dist (polarPt P.rho P.theta) (γ.pos T) +
                dist (γ.pos T) (polarPt P.rho (-P.theta)) := dist_triangle _ _ _
        _ ≤ (dist (polarPt P.rho P.theta) (γ.pos 0) + dist (γ.pos 0) (γ.pos T)) +
              dist (γ.pos T) (polarPt P.rho (-P.theta)) := by
            gcongr
            exact dist_triangle _ _ _
    have hlip : dist (γ.pos 0) (γ.pos T) ≤ T := by
      have h := γ.dist_le 0 T
      rwa [zero_sub, abs_neg, abs_of_nonneg hT_nn] at h
    rw [dist_comm (polarPt P.rho P.theta) (γ.pos 0)] at htri
    linarith

private theorem dist_gt_r_of_y_nonpos (P : ProblemInstance) (hθl : Real.pi / 2 ≤ P.theta)
    (hθu : P.theta < Real.pi)
    (hguard : P.theta ≤ 3 * Real.pi / 4 ∨ P.r < -(P.rho * Real.sin (2 * P.theta)))
    {q : EuclideanSpace ℝ (Fin 2)} (hq : inCone P.theta q) (hy : q 1 ≤ 0) :
    P.r < dist q (polarPt P.rho P.theta) := by
  rw [inCone_iff] at hq
  rcases hq with ⟨s, α, hs0, _, hαl, hαu, rfl⟩
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [polarPt_zero, dist_zero_left, norm_polarPt P.rho P.theta (le_of_lt P.rho_pos)]
    exact P.r_lt_rho
  · have hsinα_le : Real.sin α ≤ 0 := by
      have h1 : s * Real.sin α ≤ 0 := by simpa using hy
      exact nonpos_of_mul_nonpos_right h1 hs_pos
    have hα_le0 : α ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
      linarith
    refine lt_dist_of_sq_lt ?_
    rw [dist_polarPt_sq, show α - P.theta = -(P.theta - α) by ring, Real.cos_neg]
    rcases le_or_gt (P.theta - α) (3 * Real.pi / 2) with hle | hgt
    · have hcos_le : Real.cos (P.theta - α) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have hterm : 0 ≤ -(2 * s * P.rho * Real.cos (P.theta - α)) := by
        have hpos_sr : 0 ≤ 2 * s * P.rho :=
          mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hs_pos)) (le_of_lt P.rho_pos)
        have : 2 * s * P.rho * Real.cos (P.theta - α) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos_sr hcos_le
        linarith
      nlinarith [P.r_pos, P.r_lt_rho, P.rho_pos, sq_nonneg s]
    · have hθ_gt : 3 * Real.pi / 4 < P.theta := by linarith
      have hr_lt : P.r < -(P.rho * Real.sin (2 * P.theta)) := by
        rcases hguard with hle | hlt
        · linarith
        · exact hlt
      have hcos_le : Real.cos (P.theta - α) ≤ Real.cos (2 * P.theta) := by
        rw [← Real.cos_two_pi_sub (P.theta - α), ← Real.cos_two_pi_sub (2 * P.theta)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have h1 : s ^ 2 + P.rho ^ 2 - 2 * s * P.rho * Real.cos (2 * P.theta) ≤
          s ^ 2 + P.rho ^ 2 - 2 * s * P.rho * Real.cos (P.theta - α) := by
        nlinarith [mul_pos hs_pos P.rho_pos]
      have h2 : (-(P.rho * Real.sin (2 * P.theta))) ^ 2 ≤
          s ^ 2 + P.rho ^ 2 - 2 * s * P.rho * Real.cos (2 * P.theta) := by
        have hsc := Real.cos_sq_add_sin_sq (2 * P.theta)
        nlinarith [sq_nonneg (s - P.rho * Real.cos (2 * P.theta))]
      nlinarith [P.r_pos]

/-- Sharp repaired Lemma `lem:min_time`, case (ii) (`π / 2 ≤ θ < π` and non-overlapping circles
across the missing wedge): the exact minimum switching time is `2(ρ - r)`. -/
theorem min_time_ge_pi_div_two (P : ProblemInstance) (hθl : Real.pi / 2 ≤ P.theta)
    (hθu : P.theta < Real.pi)
    (hguard : P.theta ≤ 3 * Real.pi / 4 ∨ P.r < -(P.rho * Real.sin (2 * P.theta))) :
    IsLeast { T : ℝ | CanSwitchBetweenEnds P T } (2 * (P.rho - P.r)) := by
  have hρr : 0 < P.rho - P.r := sub_pos.mpr P.r_lt_rho
  have hT_pos : 0 < 2 * (P.rho - P.r) := by linarith
  constructor
  · set a : ℝ := P.rho - P.r
    set q₁ : EuclideanSpace ℝ (Fin 2) := polarPt a P.theta
    set q₂ : EuclideanSpace ℝ (Fin 2) := polarPt a (-P.theta)
    have hq₁_cone : inCone P.theta q₁ :=
      inCone_polarPt (le_of_lt hρr) (by linarith [P.rho_lt_one, P.r_pos])
        (by linarith [P.theta_pos]) le_rfl
    have hq₂_cone : inCone P.theta q₂ :=
      inCone_polarPt (le_of_lt hρr) (by linarith [P.rho_lt_one, P.r_pos])
        le_rfl (by linarith [P.theta_pos])
    have hd1 : dist q₁ 0 = a := by
      rw [dist_zero_right, norm_polarPt a P.theta (le_of_lt hρr)]
    have hd2 : dist (0 : EuclideanSpace ℝ (Fin 2)) q₂ = a := by
      rw [dist_zero_left, norm_polarPt a (-P.theta) (le_of_lt hρr)]
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ a then linearMove q₁ 0 0 a t else linearMove 0 q₂ a (2 * a) t
    have hfa : f a = 0 := by
      simp [f, linearMove_ge_right q₁ 0 hρr le_rfl]
    have hlip : LipschitzWith 1 f := by
      refine lipschitzWith_one_of_dist_le (dist_le_of_split (c := a) ?_ ?_)
      · intro t₁ t₂ h1 h2
        simp only [f, h1, h2, ↓reduceIte]
        exact dist_linearMove_le q₁ 0 hρr (by linarith [hd1]) t₁ t₂
      · intro t₁ t₂ h1 h2
        have hf_eq : ∀ t, a ≤ t → f t = linearMove 0 q₂ a (2 * a) t := by
          intro t ht
          rcases eq_or_lt_of_le ht with rfl | hlt
          · rw [hfa, linearMove_le_left 0 q₂ (by linarith) le_rfl]
          · simp [f, not_le.mpr hlt]
        rw [hf_eq t₁ h1, hf_eq t₂ h2]
        exact dist_linearMove_le 0 q₂ (by linarith) (by linarith [hd2]) t₁ t₂
    have hcone : ∀ t, 0 ≤ t → inCone P.theta (f t) := by
      intro t _
      by_cases ht : t ≤ a
      · simp only [f, ht, ↓reduceIte]
        exact linearMove_inCone_to_zero hq₁_cone
      · simp only [f, ht, ↓reduceIte]
        exact linearMove_inCone_from_zero hq₂_cone
    refine ⟨le_of_lt hT_pos, ⟨f, hlip, hcone⟩, ?_, ?_⟩
    · change dist (f 0) (polarPt P.rho P.theta) ≤ P.r
      have hf0 : f 0 = q₁ := by
        simp [f, le_of_lt hρr, linearMove_le_left q₁ 0 hρr le_rfl]
      rw [hf0, dist_polarPt_same_angle]
      simp [a, abs_of_pos P.r_pos]
    · change dist (f (2 * a)) (polarPt P.rho (-P.theta)) ≤ P.r
      have hf2 : f (2 * a) = q₂ := by
        simp [f, not_le.mpr (by linarith : a < 2 * a),
          linearMove_ge_right 0 q₂ (by linarith : a < 2 * a) le_rfl]
      rw [hf2, dist_polarPt_same_angle]
      simp [a, abs_of_pos P.r_pos]
  · rintro T ⟨hT_nn, γ, h0, hT⟩
    have hy0_pos : 0 < (γ.pos 0) 1 := by
      by_contra hle
      push Not at hle
      have hgt := dist_gt_r_of_y_nonpos P hθl hθu hguard (γ.in_cone 0 le_rfl) hle
      linarith
    have hyT_neg : (γ.pos T) 1 < 0 := by
      by_contra hge
      push Not at hge
      have hqT := γ.in_cone T hT_nn
      rw [inCone_iff] at hqT
      rcases hqT with ⟨s, α, hs0, hs1, hαl, hαu, hqT⟩
      have hrefl_cone : inCone P.theta (polarPt s (-α)) :=
        inCone_polarPt hs0 hs1 (by linarith) (by linarith)
      have hrefl_y : (polarPt s (-α)) 1 ≤ 0 := by
        have h1 : 0 ≤ s * Real.sin α := by simpa [hqT] using hge
        simp only [polarPt_apply_one, Real.sin_neg]
        linarith
      have hgt := dist_gt_r_of_y_nonpos P hθl hθu hguard hrefl_cone hrefl_y
      have hdist_eq : dist (polarPt s (-α)) (polarPt P.rho P.theta) =
          dist (γ.pos T) (polarPt P.rho (-P.theta)) := by
        rw [hqT]
        have hsq : dist (polarPt s (-α)) (polarPt P.rho P.theta) ^ 2 =
            dist (polarPt s α) (polarPt P.rho (-P.theta)) ^ 2 := by
          rw [dist_polarPt_sq, dist_polarPt_sq,
            show -α - P.theta = -(α - -P.theta) by ring, Real.cos_neg]
        nlinarith [dist_nonneg (x := polarPt s (-α)) (y := polarPt P.rho P.theta),
          dist_nonneg (x := polarPt s α) (y := polarPt P.rho (-P.theta))]
      linarith
    have hcont : ContinuousOn (fun t ↦ (γ.pos t) 1) (Set.Icc 0 T) := by
      have h1 : Continuous (fun t ↦ (γ.pos t) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp γ.lipschitz.continuous
      exact h1.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc ((γ.pos T) 1) ((γ.pos 0) 1) :=
      ⟨le_of_lt hyT_neg, le_of_lt hy0_pos⟩
    obtain ⟨t₀, ⟨ht₀0, ht₀T⟩, ht₀_zero⟩ := intermediate_value_Icc' hT_nn hcont hmem
    dsimp only at ht₀_zero
    have hx₀_nn : 0 ≤ (γ.pos t₀) 0 := by
      have hqt := γ.in_cone t₀ ht₀0
      rw [inCone_iff] at hqt
      rcases hqt with ⟨s, α, hs0, _, hαl, hαu, hqt⟩
      have hsy : s * Real.sin α = 0 := by simpa [hqt] using ht₀_zero
      rw [hqt, polarPt_apply_zero]
      rcases mul_eq_zero.mp hsy with rfl | hsin0
      · simp
      · have hα0 : α = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 0 < Real.sin (-α) :=
              Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith)
            rw [Real.sin_neg] at this
            linarith
          · have : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith)
            linarith
        rw [hα0, Real.cos_zero, mul_one]
        exact hs0
    have hcosθ_le : Real.cos P.theta ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθl (by linarith [Real.pi_pos])
    have hd_pos : P.rho ≤ dist (γ.pos t₀) (polarPt P.rho P.theta) := by
      have hsq : P.rho ^ 2 ≤ dist (γ.pos t₀) (polarPt P.rho P.theta) ^ 2 := by
        rw [dist_sq_eq_coords, ht₀_zero, polarPt_apply_zero, polarPt_apply_one]
        have hsc := Real.cos_sq_add_sin_sq P.theta
        have hprod : 0 ≤ -((γ.pos t₀) 0 * (P.rho * Real.cos P.theta)) := by
          have : (γ.pos t₀) 0 * (P.rho * Real.cos P.theta) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hx₀_nn
              (mul_nonpos_of_nonneg_of_nonpos (le_of_lt P.rho_pos) hcosθ_le)
          linarith
        have hexp :
            ((γ.pos t₀) 0 - P.rho * Real.cos P.theta) ^ 2 + (0 - P.rho * Real.sin P.theta) ^ 2 =
              (γ.pos t₀) 0 ^ 2 + P.rho ^ 2 * (Real.cos P.theta ^ 2 + Real.sin P.theta ^ 2) +
                2 * -((γ.pos t₀) 0 * (P.rho * Real.cos P.theta)) := by ring
        rw [hexp, hsc, mul_one]
        nlinarith [sq_nonneg ((γ.pos t₀) 0)]
      nlinarith [P.rho_pos, dist_nonneg (x := γ.pos t₀) (y := polarPt P.rho P.theta)]
    have hd_neg : P.rho ≤ dist (γ.pos t₀) (polarPt P.rho (-P.theta)) := by
      have hsq : P.rho ^ 2 ≤ dist (γ.pos t₀) (polarPt P.rho (-P.theta)) ^ 2 := by
        rw [dist_sq_eq_coords, ht₀_zero, polarPt_apply_zero, polarPt_apply_one,
          Real.cos_neg, Real.sin_neg]
        have hsc := Real.cos_sq_add_sin_sq P.theta
        have hprod : 0 ≤ -((γ.pos t₀) 0 * (P.rho * Real.cos P.theta)) := by
          have : (γ.pos t₀) 0 * (P.rho * Real.cos P.theta) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hx₀_nn
              (mul_nonpos_of_nonneg_of_nonpos (le_of_lt P.rho_pos) hcosθ_le)
          linarith
        have hexp :
            ((γ.pos t₀) 0 - P.rho * Real.cos P.theta) ^ 2 + (0 - P.rho * -Real.sin P.theta) ^ 2 =
              (γ.pos t₀) 0 ^ 2 + P.rho ^ 2 * (Real.cos P.theta ^ 2 + Real.sin P.theta ^ 2) +
                2 * -((γ.pos t₀) 0 * (P.rho * Real.cos P.theta)) := by ring
        rw [hexp, hsc, mul_one]
        nlinarith [sq_nonneg ((γ.pos t₀) 0)]
      nlinarith [P.rho_pos, dist_nonneg (x := γ.pos t₀) (y := polarPt P.rho (-P.theta))]
    have hl1 : dist (γ.pos 0) (γ.pos t₀) ≤ t₀ := by
      simpa [abs_of_nonneg ht₀0] using γ.dist_le 0 t₀
    have hl2 : dist (γ.pos t₀) (γ.pos T) ≤ T - t₀ := by
      have h := γ.dist_le t₀ T
      rwa [show |t₀ - T| = T - t₀ by rw [abs_of_nonpos (by linarith)]; ring] at h
    have ht1 : dist (γ.pos t₀) (polarPt P.rho P.theta) ≤
        dist (γ.pos t₀) (γ.pos 0) + dist (γ.pos 0) (polarPt P.rho P.theta) :=
      dist_triangle _ _ _
    have ht2 : dist (γ.pos t₀) (polarPt P.rho (-P.theta)) ≤
        dist (γ.pos t₀) (γ.pos T) + dist (γ.pos T) (polarPt P.rho (-P.theta)) :=
      dist_triangle _ _ _
    rw [dist_comm (γ.pos t₀) (γ.pos 0)] at ht1
    linarith

/-- Counterexample 1 to the unguarded literal statement of Lemma `lem:min_time`: for `θ < π / 2`
with `r > ρ sin θ`, the claimed formula `2(ρ sin θ - r)` is negative while time `0` suffices. -/
theorem min_time_counterexample_small_theta :
    ∃ P : ProblemInstance,
      P.theta < Real.pi / 2 ∧ CanSwitchBetweenEnds P 0 ∧ minSwitchTime P < 0 := by
  let P : ProblemInstance := mkLimInst (Real.pi / 6) (4 / 5) (1 / 2) (1 / 2)
  have hθ : P.theta < Real.pi / 2 := by dsimp [P]; linarith [Real.pi_pos]
  refine ⟨P, hθ, ⟨le_rfl, ?_⟩, ?_⟩
  · have hcone : inCone P.theta (polarPt (P.rho * Real.cos P.theta) 0) := by
      dsimp [P]
      rw [Real.cos_pi_div_six]
      refine inCone_polarPt (by positivity) ?_ (by linarith [Real.pi_pos]) (by positivity)
      have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    refine ⟨Trajectory.const _ hcone, ?_, ?_⟩
    · rw [Trajectory.const_pos]
      refine dist_le_of_sq_le (le_of_lt P.r_pos) ?_
      dsimp [P]
      rw [dist_polarPt_sq, zero_sub, Real.cos_neg, Real.cos_pi_div_six]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    · rw [Trajectory.const_pos]
      refine dist_le_of_sq_le (le_of_lt P.r_pos) ?_
      dsimp [P]
      rw [dist_polarPt_sq, zero_sub, neg_neg, Real.cos_pi_div_six]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
  · simp only [minSwitchTime, hθ, ↓reduceIte]
    dsimp [P]
    rw [Real.sin_pi_div_six]
    norm_num

/-- Counterexample 2 to the unguarded literal statement of Lemma `lem:min_time`: at `θ = π`, the
two perimeter ends `(ρ, π)` and `(ρ, -π)` coincide, so switching time is `0 < 2(ρ - r)`. -/
theorem min_time_counterexample_pi :
    ∃ P : ProblemInstance,
      P.theta = Real.pi ∧ CanSwitchBetweenEnds P 0 ∧ 0 < minSwitchTime P := by
  let P : ProblemInstance := mkLimInst Real.pi (4 / 5) (1 / 2) (1 / 2)
  have hcone : inCone P.theta (polarPt P.rho P.theta) :=
    inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one) (by linarith [P.theta_pos]) le_rfl
  refine ⟨P, rfl, ⟨le_rfl, Trajectory.const _ hcone, ?_, ?_⟩, ?_⟩
  · simp [le_of_lt P.r_pos]
  · rw [Trajectory.const_pos]
    dsimp [P]
    rw [polarPt_pi, polarPt_neg_pi, dist_self]
    norm_num
  · have hnot : ¬ P.theta < Real.pi / 2 := by dsimp [P]; linarith [Real.pi_pos]
    simp only [minSwitchTime, hnot, ↓reduceIte]
    dsimp [P]
    norm_num

/-- Counterexample 3 to the unguarded literal statement of Lemma `lem:min_time`: for
`3π / 4 < θ < π` and `r ≥ -ρ sin(2θ)`, the two capture circles overlap inside `E(θ)`, so switching
time is `0 < 2(ρ - r)`. -/
theorem min_time_counterexample_obtuse :
    ∃ P : ProblemInstance,
      Real.pi / 2 < P.theta ∧ P.theta < Real.pi ∧
      CanSwitchBetweenEnds P 0 ∧ 0 < minSwitchTime P := by
  let P : ProblemInstance := mkLimInst (7 * Real.pi / 8) (4 / 5) (1 / 2) (3 / 5)
  set s : ℝ := (4 / 5 : ℝ) * (Real.sqrt 2 / 2)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [s]; linarith
  have hcone : inCone P.theta (polarPt s (-P.theta)) :=
    inCone_polarPt hs0 hs1 le_rfl (by linarith [P.theta_pos])
  have hcos2 : Real.cos (-(2 * P.theta)) = Real.sqrt 2 / 2 := by
    dsimp [P]
    rw [Real.cos_neg, show 2 * (7 * Real.pi / 8) = 2 * Real.pi - Real.pi / 4 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_four]
  refine ⟨P, by dsimp [P]; linarith [Real.pi_pos], by dsimp [P]; linarith [Real.pi_pos],
    ⟨le_rfl, Trajectory.const _ hcone, ?_, ?_⟩, ?_⟩
  · rw [Trajectory.const_pos]
    refine dist_le_of_sq_le (le_of_lt P.r_pos) ?_
    rw [dist_polarPt_sq, show -P.theta - P.theta = -(2 * P.theta) by ring, hcos2]
    dsimp [P, s]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  · rw [Trajectory.const_pos, dist_polarPt_same_angle]
    dsimp [P, s]
    have hsq1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hnot : ¬ P.theta < Real.pi / 2 := by dsimp [P]; linarith [Real.pi_pos]
    simp only [minSwitchTime, hnot, ↓reduceIte]
    dsimp [P]
    norm_num

/-! ### Theorem `thm:no_c` (`main.tex:243-273`) -/

/-- Threshold in Theorem `thm:no_c` (`main.tex:246-249`): `2(ρ sin θ - r)` if `θ < π / 2` and
`2(ρ - r)` if `θ ≥ π / 2`. -/
noncomputable def noCThresh (P : ProblemInstance) : ℝ :=
  if P.theta < Real.pi / 2 then 2 * (P.rho * Real.sin P.theta - P.r) else 2 * (P.rho - P.r)

private noncomputable def canonAngle (P : ProblemInstance) : ℝ :=
  min P.theta (Real.pi / 2)

private theorem canonAngle_pos (P : ProblemInstance) : 0 < canonAngle P :=
  lt_min P.theta_pos (by positivity)

private theorem canonAngle_le_theta (P : ProblemInstance) : canonAngle P ≤ P.theta :=
  min_le_left _ _

private theorem canonAngle_le_pi_div_two (P : ProblemInstance) : canonAngle P ≤ Real.pi / 2 :=
  min_le_right _ _

private theorem noCThresh_eq_canon (P : ProblemInstance) :
    noCThresh P = 2 * (P.rho * Real.sin (canonAngle P) - P.r) := by
  unfold noCThresh canonAngle
  split_ifs with hθ
  · rw [min_eq_left (le_of_lt hθ)]
  · rw [min_eq_right (not_lt.mp hθ), Real.sin_pi_div_two, mul_one]

/-- Any two points at radii `≥ ρ` on opposite rays `±φ` (`0 < φ ≤ π / 2`) are separated by at
least `2 ρ sin φ`. -/
private theorem dist_opposite_rays_ge {y₁ y₂ ρ φ : ℝ} (hρ : 0 ≤ ρ) (hy₁ : ρ ≤ y₁) (hy₂ : ρ ≤ y₂)
    (hφ0 : 0 < φ) (hφ : φ ≤ Real.pi / 2) :
    2 * ρ * Real.sin φ ≤ dist (polarPt y₁ φ) (polarPt y₂ (-φ)) := by
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hφ0) (by linarith [Real.pi_pos])
  have hsq : (2 * ρ * Real.sin φ) ^ 2 ≤ dist (polarPt y₁ φ) (polarPt y₂ (-φ)) ^ 2 := by
    rw [dist_sq_eq_coords, polarPt_apply_zero, polarPt_apply_one, polarPt_apply_zero,
      polarPt_apply_one, Real.cos_neg, Real.sin_neg]
    have h1 : (y₁ * Real.sin φ - y₂ * -Real.sin φ) ^ 2 = ((y₁ + y₂) * Real.sin φ) ^ 2 := by ring
    rw [h1]
    have h2 : 2 * ρ * Real.sin φ ≤ (y₁ + y₂) * Real.sin φ := by nlinarith
    nlinarith [sq_nonneg (y₁ * Real.cos φ - y₂ * Real.cos φ),
      mul_nonneg (by linarith : 0 ≤ 2 * ρ) hsin_nn]
  nlinarith [dist_nonneg (x := polarPt y₁ φ) (y := polarPt y₂ (-φ)),
    mul_nonneg (by linarith : 0 ≤ 2 * ρ) hsin_nn]

/-- If a valid trajectory captures one intruder on ray `φ` at time `t₁` and another on ray `-φ`
at time `t₂`, then `noCThresh P ≤ |t₁ - t₂|`. -/
private theorem noCThresh_le_abs_sub_capture_times (P : ProblemInstance) (γ : Trajectory P)
    {u₁ u₂ : Intruder P} (hα₁ : u₁.angle = canonAngle P) (hα₂ : u₂.angle = -canonAngle P)
    {t₁ t₂ : ℝ} (ht₁l : u₁.arrivalTime ≤ t₁) (ht₁u : t₁ ≤ u₁.arrivalTime + P.travelTime)
    (ht₂l : u₂.arrivalTime ≤ t₂) (ht₂u : t₂ ≤ u₂.arrivalTime + P.travelTime)
    (hc₁ : dist (γ.pos t₁) (intruderPos P u₁ t₁) ≤ P.r)
    (hc₂ : dist (γ.pos t₂) (intruderPos P u₂ t₂) ≤ P.r) :
    noCThresh P ≤ |t₁ - t₂| := by
  have hr₁ := (intruderRadius_mem_Icc P u₁ ht₁l ht₁u).1
  have hr₂ := (intruderRadius_mem_Icc P u₂ ht₂l ht₂u).1
  have hsep : 2 * P.rho * Real.sin (canonAngle P) ≤
      dist (intruderPos P u₁ t₁) (intruderPos P u₂ t₂) := by
    rw [intruderPos_eq, intruderPos_eq, hα₁, hα₂]
    exact dist_opposite_rays_ge (le_of_lt P.rho_pos) hr₁ hr₂ (canonAngle_pos P)
      (canonAngle_le_pi_div_two P)
  have htri : dist (intruderPos P u₁ t₁) (intruderPos P u₂ t₂) ≤
      dist (intruderPos P u₁ t₁) (γ.pos t₁) + dist (γ.pos t₁) (γ.pos t₂) +
        dist (γ.pos t₂) (intruderPos P u₂ t₂) := by
    calc
      dist (intruderPos P u₁ t₁) (intruderPos P u₂ t₂)
          ≤ dist (intruderPos P u₁ t₁) (γ.pos t₂) +
              dist (γ.pos t₂) (intruderPos P u₂ t₂) := dist_triangle _ _ _
      _ ≤ (dist (intruderPos P u₁ t₁) (γ.pos t₁) + dist (γ.pos t₁) (γ.pos t₂)) +
            dist (γ.pos t₂) (intruderPos P u₂ t₂) := by
          gcongr
          exact dist_triangle _ _ _
  have hlip : dist (γ.pos t₁) (γ.pos t₂) ≤ |t₁ - t₂| := γ.dist_le t₁ t₂
  rw [dist_comm (intruderPos P u₁ t₁) (γ.pos t₁)] at htri
  rw [noCThresh_eq_canon]
  linarith

/-- Theorem `thm:no_c`, Part 2 (`main.tex:250`): when `noCThresh P > (1 - ρ) / v`, no algorithm
(online or offline) can capture all intruders on every input instance. -/
theorem no_algorithm_captures_all (P : ProblemInstance) (hcond : P.travelTime < noCThresh P) :
    ∃ I : InputInstance P, optReward P I < I.length := by
  set φ : ℝ := canonAngle P
  have hφl : -P.theta ≤ φ := by linarith [canonAngle_pos P, P.theta_pos]
  have hφu : φ ≤ P.theta := canonAngle_le_theta P
  let u₁ : Intruder P := ⟨0, le_rfl, φ, hφl, hφu⟩
  let u₂ : Intruder P := ⟨0, le_rfl, -φ, by linarith, by linarith⟩
  let I : InputInstance P := [u₁, u₂]
  refine ⟨I, ?_⟩
  obtain ⟨γ, hγ⟩ := exists_opt_trajectory P I
  rw [← hγ]
  have hnot_both : ¬ (capturedBy P γ u₁ ∧ capturedBy P γ u₂) := by
    rintro ⟨h1, h2⟩
    rw [capturedBy_iff] at h1 h2
    rcases h1 with ⟨t₁, ht₁l, ht₁u, hc₁⟩
    rcases h2 with ⟨t₂, ht₂l, ht₂u, hc₂⟩
    have hsep := noCThresh_le_abs_sub_capture_times P γ rfl rfl ht₁l ht₁u ht₂l ht₂u hc₁ hc₂
    have habs : |t₁ - t₂| ≤ P.travelTime := by
      rw [abs_le]
      dsimp [u₁, u₂] at ht₁l ht₁u ht₂l ht₂u
      constructor <;> linarith
    linarith
  have hle : captureCount P γ I ≤ 1 := captureCount_pair_le_one P γ u₁ u₂ hnot_both
  simpa [I] using Nat.lt_succ_of_le hle

/-- Helper: trajectory moving linearly from `0` to `polarPt P.rho α` on `[0, 1]` and waiting
there forever; captures every intruder arriving at `t ≥ 1` on ray `α`. -/
private noncomputable def waitAtPerimTrajectory (P : ProblemInstance) (α : ℝ)
    (hαl : -P.theta ≤ α) (hαu : α ≤ P.theta) : Trajectory P :=
  let q := polarPt P.rho α
  { pos := linearMove 0 q 0 1
    lipschitz := lipschitzWith_one_of_dist_le
      (dist_linearMove_le 0 q zero_lt_one (by
        rw [dist_zero_left, norm_polarPt P.rho α (le_of_lt P.rho_pos)]
        linarith [P.rho_lt_one]))
    in_cone := fun _ _ ↦
      linearMove_inCone_from_zero
        (inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one) hαl hαu) }

private theorem waitAtPerimTrajectory_captures (P : ProblemInstance) {α : ℝ}
    (hαl : -P.theta ≤ α) (hαu : α ≤ P.theta) (u : Intruder P)
    (ht : 1 ≤ u.arrivalTime) (hangle : u.angle = α) :
    capturedBy P (waitAtPerimTrajectory P α hαl hαu) u := by
  rw [capturedBy_iff]
  refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
  have hge1 : 1 ≤ u.arrivalTime + P.travelTime := by linarith [P.travelTime_pos]
  change dist (linearMove 0 (polarPt P.rho α) 0 1 (u.arrivalTime + P.travelTime))
    (intruderPos P u (u.arrivalTime + P.travelTime)) ≤ P.r
  rw [linearMove_ge_right _ _ zero_lt_one hge1, intruderPos_eq, intruderRadius_perim, hangle,
    dist_self]
  exact le_of_lt P.r_pos

/-- Theorem `thm:no_c`, Part 1 (`main.tex:243-273`): when `noCThresh P > (1 - ρ) / v`, no online
algorithm is `c`-competitive for any constant `c`. -/
theorem no_c_competitive (P : ProblemInstance) (hcond : P.travelTime < noCThresh P)
    (A : OnlineAlgorithm P) (c : ℝ) : ¬ IsCompetitive P A c := by
  rw [isCompetitive_iff]
  rintro ⟨hc1, hcomp⟩
  classical
  set φ : ℝ := canonAngle P
  have hφl : -P.theta ≤ φ := by linarith [canonAngle_pos P, P.theta_pos]
  have hφu : φ ≤ P.theta := canonAngle_le_theta P
  set Δ : ℝ := P.travelTime + 1
  have hΔ_pos : 0 < Δ := by linarith [P.travelTime_pos]
  let streamU : ℕ → Intruder P := fun m ↦
    ⟨1 + (m : ℝ) * Δ, by positivity, φ, hφl, hφu⟩
  let stream : ℕ → InputInstance P := fun k ↦ (List.range k).map streamU
  have hprefix_stream : ∀ {m k : ℕ} {t : ℝ}, m ≤ k → t ≤ 1 + (m : ℝ) * Δ →
      prefixBefore (stream m) t = prefixBefore (stream k) t := by
    intro m k t hmk ht
    have hsplit : stream k = stream m ++ ((List.range (k - m)).map (m + ·)).map streamU := by
      simp only [stream, ← List.map_append, ← List.range_add, Nat.add_sub_of_le hmk]
    rw [hsplit, prefixBefore_append_right_eq]
    intro u hu
    simp only [List.mem_map, List.mem_range] at hu
    rcases hu with ⟨_, ⟨j, _, rfl⟩, rfl⟩
    dsimp [streamU]
    have : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m j
    nlinarith
  by_cases hex : ∃ m : ℕ, capturedBy P (A.run (stream (m + 1))) (streamU m)
  · let m₀ : ℕ := Nat.find hex
    have hm₀_cap : capturedBy P (A.run (stream (m₀ + 1))) (streamU m₀) := Nat.find_spec hex
    rw [capturedBy_iff] at hm₀_cap
    rcases hm₀_cap with ⟨tStar, htStar_l, htStar_u, htStar_c⟩
    have htStar_nn : 0 ≤ tStar := le_trans (streamU m₀).arrivalTime_nonneg htStar_l
    set ε : ℝ := (noCThresh P - P.travelTime) / 2
    have hε_eq : ε = (noCThresh P - P.travelTime) / 2 := rfl
    have hε_pos : 0 < ε := by linarith
    set N : ℕ := Nat.floor c + 1
    let burstU : Intruder P := ⟨tStar + ε, by linarith, -φ, by linarith, by linarith⟩
    let Iburst : InputInstance P := stream (m₀ + 1) ++ List.replicate N burstU
    have hprefix_burst : ∀ t, t ≤ tStar →
        prefixBefore Iburst t = prefixBefore (stream (m₀ + 1)) t := by
      intro t ht
      refine prefixBefore_append_right_eq fun u hu ↦ ?_
      rw [List.mem_replicate] at hu
      rw [hu.2]
      dsimp [burstU]
      linarith
    have hmiss_prev : ∀ m < m₀, ¬ capturedBy P (A.run Iburst) (streamU m) := by
      intro m hm hcap
      have hnot : ¬ capturedBy P (A.run (stream (m + 1))) (streamU m) := Nat.find_min hex hm
      apply hnot
      rw [capturedBy_iff] at hcap ⊢
      rcases hcap with ⟨t, htl, htu, htc⟩
      have ht_nn : 0 ≤ t := le_trans (streamU m).arrivalTime_nonneg htl
      have ht_le_next : t ≤ 1 + ((m + 1 : ℕ) : ℝ) * Δ := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        dsimp [streamU, Δ] at htu ⊢
        linarith
      have ht_le_tStar : t ≤ tStar := by
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm
        dsimp [streamU] at htStar_l
        nlinarith
      have hpos_eq : (A.run (stream (m + 1))).pos t = (A.run Iburst).pos t := by
        have h1 := A.causal (stream (m + 1)) (stream (m₀ + 1)) t ht_nn
          (hprefix_stream (Nat.succ_le_succ (le_of_lt hm)) ht_le_next)
        have h2 := A.causal Iburst (stream (m₀ + 1)) t ht_nn (hprefix_burst t ht_le_tStar)
        exact h1.trans h2.symm
      exact ⟨t, htl, htu, by rwa [hpos_eq]⟩
    have hmiss_burst : ¬ capturedBy P (A.run Iburst) burstU := by
      rw [capturedBy_iff]
      rintro ⟨t', ht'l, ht'u, ht'c⟩
      have hpos_tStar : (A.run Iburst).pos tStar = (A.run (stream (m₀ + 1))).pos tStar :=
        A.causal Iburst (stream (m₀ + 1)) tStar htStar_nn (hprefix_burst tStar le_rfl)
      have hcStar : dist ((A.run Iburst).pos tStar) (intruderPos P (streamU m₀) tStar) ≤ P.r := by
        rwa [hpos_tStar]
      have hsep := noCThresh_le_abs_sub_capture_times P (A.run Iburst) rfl rfl
        htStar_l htStar_u ht'l ht'u hcStar ht'c
      have habs : |tStar - t'| ≤ ε + P.travelTime := by
        dsimp [burstU] at ht'l ht'u
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    have halg_le : algReward P A Iburst ≤ 1 := by
      rw [algReward_eq]
      refine le_trans (captureCount_le_of_subset P (A.run Iburst) Iburst
        ({⟨m₀, by simp [Iburst, stream]; omega⟩} : Finset (Fin Iburst.length)) ?_) (by simp)
      intro k hk
      simp only [Finset.mem_singleton]
      ext
      by_contra hne
      change k.val ≠ m₀ at hne
      have hlen : (stream (m₀ + 1)).length = m₀ + 1 := by simp [stream]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_lt : k.val < (stream (m₀ + 1)).length := by omega
        have hget : Iburst.get k = streamU k.val := by
          simp only [Iburst, List.get_eq_getElem, List.getElem_append_left hk_lt, stream,
            List.getElem_map, List.getElem_range]
        rw [hget] at hk
        exact hmiss_prev k.val hlt hk
      · have hk_ge : (stream (m₀ + 1)).length ≤ k.val := by omega
        have hget : Iburst.get k = burstU := by
          simp only [Iburst, List.get_eq_getElem, List.getElem_append_right hk_ge,
            List.getElem_replicate]
        rw [hget] at hk
        exact hmiss_burst hk
    have hopt_ge : N ≤ optReward P Iburst := by
      let γ := waitAtPerimTrajectory P (-φ) (by linarith) (by linarith)
      let S : Finset (Fin Iburst.length) :=
        Finset.univ.filter (fun k : Fin Iburst.length ↦ m₀ + 1 ≤ k.val)
      have hS_cap : ∀ k ∈ S, capturedBy P γ (Iburst.get k) := by
        intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hlen : (stream (m₀ + 1)).length ≤ k.val := by
          simp only [stream, List.length_map, List.length_range]
          exact hk
        have hget : Iburst.get k = burstU := by
          simp only [Iburst, List.get_eq_getElem, List.getElem_append_right hlen,
            List.getElem_replicate]
        rw [hget]
        have h1 : 1 ≤ burstU.arrivalTime := by
          dsimp [burstU, streamU] at htStar_l ⊢
          have : (0 : ℝ) ≤ (m₀ : ℝ) * Δ := by positivity
          linarith
        exact waitAtPerimTrajectory_captures P (by linarith) (by linarith) burstU h1 rfl
      have hcard : N = S.card := by
        have hlen_eq : Iburst.length = m₀ + 1 + N := by simp [Iburst, stream]
        have hbij : S.card = (Finset.univ : Finset (Fin N)).card := by
          refine Finset.card_bij (fun k hk ↦ ⟨k.val - (m₀ + 1), by omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            have hv : k₁.val - (m₀ + 1) = k₂.val - (m₀ + 1) := Fin.mk.inj h
            ext; omega
          · intro j _
            refine ⟨⟨m₀ + 1 + j.val, by omega⟩, ?_, ?_⟩
            · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · ext; simp
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      exact le_trans (le_of_eq hcard)
        (le_trans (card_le_captureCount_of_subset P γ Iburst S hS_cap)
          (captureCount_le_optReward P γ Iburst))
    have hcompI := hcomp Iburst
    have hc_lt_N : c < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one c
    have h1 : (N : ℝ) ≤ (optReward P Iburst : ℝ) := by exact_mod_cast hopt_ge
    have h2 : (algReward P A Iburst : ℝ) ≤ 1 := by exact_mod_cast halg_le
    nlinarith
  · push Not at hex
    have hzero : algReward P A (stream 1) = 0 := by
      rw [algReward_eq]
      apply captureCount_zero_of_forall_not
      intro u hu
      simp only [stream, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hu
      rw [hu]
      exact hex 0
    have hone : 1 ≤ optReward P (stream 1) := by
      let γ := waitAtPerimTrajectory P φ hφl hφu
      have hcap : captureCount P γ (stream 1) = 1 := by
        have := captureCount_eq_length_of_forall P γ (stream 1) (by
          intro u hu
          simp only [stream, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hu
          rw [hu]
          exact waitAtPerimTrajectory_captures P hφl hφu (streamU 0) (by simp [streamU]) rfl)
        simpa [stream] using this
      exact le_trans (le_of_eq hcap.symm) (captureCount_le_optReward P γ (stream 1))
    have hcompI := hcomp (stream 1)
    rw [hzero, Nat.cast_zero, mul_zero] at hcompI
    have : (1 : ℝ) ≤ (optReward P (stream 1) : ℝ) := by exact_mod_cast hone
    linarith

/-- Corollary of Theorem `thm:no_c`: when `noCThresh P > (1 - ρ) / v`, `c(P) = ∞`. -/
theorem no_c_problemCompetitiveRatio_eq_top (P : ProblemInstance)
    (hcond : P.travelTime < noCThresh P) :
    problemCompetitiveRatio P = ⊤ :=
  problemCompetitiveRatio_eq_top_of_not_isCompetitive P (no_c_competitive P hcond)

/-! ### Joint non-vacuity witness for Theorem `thm:no_c` -/

/-- Non-vacuity witness for Theorem `thm:no_c`: concrete instances in both `θ < π / 2` and
`θ ≥ π / 2` regimes satisfy `P.travelTime < noCThresh P`. -/
theorem no_c_nonvacuity :
    (∃ P : ProblemInstance, P.theta < Real.pi / 2 ∧ P.travelTime < noCThresh P) ∧
    (∃ P : ProblemInstance, Real.pi / 2 ≤ P.theta ∧ P.travelTime < noCThresh P) := by
  constructor
  · let P : ProblemInstance := mkLimInst (Real.pi / 3) (4 / 5) (1 / 2) (1 / 10)
    have hθ : P.theta < Real.pi / 2 := by dsimp [P]; linarith [Real.pi_pos]
    refine ⟨P, hθ, ?_⟩
    simp only [noCThresh, hθ, ↓reduceIte, ProblemInstance.travelTime_eq]
    dsimp [P]
    rw [Real.sin_pi_div_three]
    have hsq : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · let P : ProblemInstance := mkLimInst (2 * Real.pi / 3) (4 / 5) (1 / 2) (1 / 10)
    have hθ : Real.pi / 2 ≤ P.theta := by dsimp [P]; linarith [Real.pi_pos]
    refine ⟨P, hθ, ?_⟩
    simp only [noCThresh, not_lt.mpr hθ, ↓reduceIte, ProblemInstance.travelTime_eq]
    dsimp [P]
    norm_num

end Papers.arxiv_2110_04667
