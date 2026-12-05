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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular Sweep Algorithm (Section 4.1)

This module formalizes Section 4.1 (`thm:sweep`, `main.tex:324-364`) of *Competitive Perimeter
Defense of Conical Environments* (`arXiv:2110.04667`).

## Main definitions

* `Papers.arxiv_2110_04667.sweepParamA`, `Papers.arxiv_2110_04667.sweepMaxSpeed`,
  `Papers.arxiv_2110_04667.sweepMinRadius`, `Papers.arxiv_2110_04667.sweepMaxRadius`:
  the Angular Sweep speed threshold and feasible radius interval from eq. (1) (`main.tex:340-346`).
* `Papers.arxiv_2110_04667.angularSweepTrajectory`, `Papers.arxiv_2110_04667.angularSweepAlg`:
  the open-loop Angular Sweep trajectory and online algorithm (`main.tex:325-336`).
* `Papers.arxiv_2110_04667.sameAngleCapturedBy`,
  `Papers.arxiv_2110_04667.sameAngleCaptureCount`: the stricter same-angle (radial-coincidence)
  capture criterion used in the proof of Theorem `thm:sweep` (`main.tex:363`).

## Main results

* `Papers.arxiv_2110_04667.sweep_interval_nonempty_iff`: equivalence between eq. (1) and
  non-emptiness of `[sweepMinRadius P, sweepMaxRadius P]` with `1 - a θ v > 0`.
* `Papers.arxiv_2110_04667.angularSweep_one_competitive` (Theorem `thm:sweep`, Part 1):
  Angular Sweep is `1`-competitive whenever `v ≤ sweepMaxSpeed P` and `x_S` lies in the interval.
* `Papers.arxiv_2110_04667.angularSweep_converse_counterexample` (Theorem `thm:sweep`, Part 2
  disproof): under the paper's 2D Euclidean capture disk, Angular Sweep can remain `1`-competitive
  even when eq. (1) fails (e.g., `θ = π / 12`, `ρ = 1 / 2`, `r = 3 / 10`, `v = 9 / 10`,
  `x_S = 1 / 2`).
* `Papers.arxiv_2110_04667.angularSweep_sameAngle_not_competitive_of_gt_maxSpeed`:
  under the stricter same-angle capture criterion of `main.tex:363`, eq. (1) is necessary for
  existence of any `c`-competitive radius `x_S ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2110_04667

open scoped ENNReal

/-! ### Angular Sweep parameters and interval characterization -/

/-- Angular sweep factor `a`: `2` if `θ = π` (circular sweep) and `4` if `θ < π`
(back-and-forth angular sweep). -/
noncomputable def sweepParamA (P : ProblemInstance) : ℝ :=
  if P.theta = Real.pi then 2 else 4

theorem sweepParamA_pos (P : ProblemInstance) : 0 < sweepParamA P := by
  unfold sweepParamA
  split_ifs <;> norm_num

/-- Speed threshold `min (2r / ((ρ + r) a θ)) ((1 - ρ) / ((1 - r) a θ))` from Theorem `thm:sweep`,
eq. (1) (`main.tex:340-341`). -/
noncomputable def sweepMaxSpeed (P : ProblemInstance) : ℝ :=
  min (2 * P.r / ((P.rho + P.r) * sweepParamA P * P.theta))
    ((1 - P.rho) / ((1 - P.r) * sweepParamA P * P.theta))

/-- Lower endpoint `(ρ - r) / (1 - a θ v)` of the feasible Angular Sweep radius interval. -/
noncomputable def sweepMinRadius (P : ProblemInstance) : ℝ :=
  (P.rho - P.r) / (1 - sweepParamA P * P.theta * P.v)

/-- Upper endpoint `min (1 - r) (ρ + r)` of the feasible Angular Sweep radius interval. -/
noncomputable def sweepMaxRadius (P : ProblemInstance) : ℝ :=
  min (1 - P.r) (P.rho + P.r)

/-- Eq. (1) holds iff `1 - a θ v > 0` and `[sweepMinRadius P, sweepMaxRadius P]` is non-empty. -/
theorem sweep_interval_nonempty_iff (P : ProblemInstance) :
    P.v ≤ sweepMaxSpeed P ↔
      0 < 1 - sweepParamA P * P.theta * P.v ∧ sweepMinRadius P ≤ sweepMaxRadius P := by
  have ha : 0 < sweepParamA P := sweepParamA_pos P
  have hθ : 0 < P.theta := P.theta_pos
  have hρr : 0 < P.rho + P.r := by linarith [P.rho_pos, P.r_pos]
  have h1r : 0 < 1 - P.r := by linarith [P.r_lt_rho, P.rho_lt_one]
  have hd1 : 0 < (P.rho + P.r) * sweepParamA P * P.theta := by positivity
  have hd2 : 0 < (1 - P.r) * sweepParamA P * P.theta := by positivity
  constructor
  · intro hv
    simp only [sweepMaxSpeed, le_min_iff] at hv
    rcases hv with ⟨hv1, hv2⟩
    have hm1 : P.v * ((P.rho + P.r) * sweepParamA P * P.theta) ≤ 2 * P.r :=
      (le_div_iff₀ hd1).mp hv1
    have hm2 : P.v * ((1 - P.r) * sweepParamA P * P.theta) ≤ 1 - P.rho :=
      (le_div_iff₀ hd2).mp hv2
    have hden : 0 < 1 - sweepParamA P * P.theta * P.v := by
      have hlt : 2 * P.r < P.rho + P.r := by linarith [P.r_lt_rho]
      have hprod : (P.rho + P.r) * (sweepParamA P * P.theta * P.v) < P.rho + P.r := by
        linarith
      nlinarith
    refine ⟨hden, ?_⟩
    simp only [sweepMaxRadius, le_min_iff, sweepMinRadius]
    constructor
    · rw [div_le_iff₀ hden]
      nlinarith
    · rw [div_le_iff₀ hden]
      nlinarith
  · rintro ⟨hden, hle⟩
    simp only [sweepMaxRadius, le_min_iff, sweepMinRadius] at hle
    rcases hle with ⟨hle1, hle2⟩
    rw [div_le_iff₀ hden] at hle1 hle2
    simp only [sweepMaxSpeed, le_min_iff]
    constructor
    · rw [le_div_iff₀ hd1]
      nlinarith
    · rw [le_div_iff₀ hd2]
      nlinarith

/-- Every radius `xS` in `[sweepMinRadius P, sweepMaxRadius P]` under `v ≤ sweepMaxSpeed P`
satisfies `0 < xS`, `xS ≤ 1`, and `a θ xS ≤ (xS + r - ρ) / v`. -/
theorem sweep_radius_props (P : ProblemInstance) (hv : P.v ≤ sweepMaxSpeed P) {xS : ℝ}
    (hxL : sweepMinRadius P ≤ xS) (hxU : xS ≤ sweepMaxRadius P) :
    0 < xS ∧ xS ≤ 1 ∧ sweepParamA P * P.theta * xS ≤ (xS + P.r - P.rho) / P.v := by
  have hden : 0 < 1 - sweepParamA P * P.theta * P.v :=
    ((sweep_interval_nonempty_iff P).mp hv).1
  have hmin_pos : 0 < sweepMinRadius P :=
    div_pos (sub_pos.mpr P.r_lt_rho) hden
  have hx0 : 0 < xS := lt_of_lt_of_le hmin_pos hxL
  have hx_le_1r : xS ≤ 1 - P.r := le_trans hxU (min_le_left _ _)
  have hx1 : xS ≤ 1 := by linarith [P.r_pos]
  have hper : sweepParamA P * P.theta * xS ≤ (xS + P.r - P.rho) / P.v := by
    rw [le_div_iff₀ P.v_pos]
    have hmul : P.rho - P.r ≤ xS * (1 - sweepParamA P * P.theta * P.v) :=
      (div_le_iff₀ hden).mp hxL
    nlinarith
  exact ⟨hx0, hx1, hper⟩

/-! ### Triangle wave and Angular Sweep trajectory -/

/-- Periodic `1`-Lipschitz triangle wave bouncing between `-θ` and `θ` with period `4θ`,
starting at `0` at `s = 0` and increasing toward `+θ` on `[0, θ]`. -/
private noncomputable def triWave (θ s : ℝ) : ℝ :=
  θ - |(s + θ) - 4 * θ * (⌊(s + θ) / (4 * θ)⌋ : ℝ) - 2 * θ|

private theorem triWave_mem_Icc {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    -θ ≤ triWave θ s ∧ triWave θ s ≤ θ := by
  set q : ℝ := (s + θ) / (4 * θ)
  set m : ℤ := ⌊q⌋
  have hml : (m : ℝ) ≤ q := Int.floor_le q
  have hmu : q < (m : ℝ) + 1 := Int.lt_floor_add_one q
  have h4 : 0 < 4 * θ := by positivity
  have hr0 : 0 ≤ (s + θ) - 4 * θ * m := by
    have : 4 * θ * m ≤ s + θ := by
      have := (le_div_iff₀ h4).mp hml
      linarith
    linarith
  have hr4 : (s + θ) - 4 * θ * m < 4 * θ := by
    have : s + θ < 4 * θ * ((m : ℝ) + 1) := by
      have := (div_lt_iff₀ h4).mp hmu
      linarith
    linarith
  have habs : |(s + θ) - 4 * θ * m - 2 * θ| ≤ 2 * θ := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs0 : 0 ≤ |(s + θ) - 4 * θ * m - 2 * θ| := abs_nonneg _
  dsimp only [triWave]
  constructor <;> linarith

private theorem triWave_zero {θ : ℝ} (hθ : 0 < θ) : triWave θ 0 = 0 := by
  have hfl : ⌊θ / (4 * θ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith
  simp only [triWave, zero_add, hfl, Int.cast_zero, mul_zero, sub_zero]
  rw [show θ - 2 * θ = -θ by ring, abs_neg, abs_of_pos hθ, sub_self]

private theorem abs_triWave_sub_le {θ : ℝ} (hθ : 0 < θ) (s₁ s₂ : ℝ) :
    |triWave θ s₁ - triWave θ s₂| ≤ |s₁ - s₂| := by
  suffices h : ∀ a b : ℝ, a ≤ b → |triWave θ a - triWave θ b| ≤ b - a by
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h s₁ s₂ hle
    · rw [abs_sub_comm (triWave θ s₁), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h s₂ s₁ hle
  intro a b hab
  by_cases hgap : 2 * θ ≤ b - a
  · have ha := triWave_mem_Icc hθ a
    have hb := triWave_mem_Icc hθ b
    exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hgap
  · push Not at hgap
    set qa : ℝ := (a + θ) / (4 * θ)
    set qb : ℝ := (b + θ) / (4 * θ)
    set ma : ℤ := ⌊qa⌋
    set mb : ℤ := ⌊qb⌋
    set ra : ℝ := (a + θ) - 4 * θ * ma
    set rb : ℝ := (b + θ) - 4 * θ * mb
    have h4 : 0 < 4 * θ := by positivity
    have hra0 : 0 ≤ ra := by
      have := (le_div_iff₀ h4).mp (Int.floor_le qa)
      dsimp only [ra]
      linarith
    have hra4 : ra < 4 * θ := by
      have := (div_lt_iff₀ h4).mp (Int.lt_floor_add_one qa)
      dsimp only [ra]
      linarith
    have hrb0 : 0 ≤ rb := by
      have := (le_div_iff₀ h4).mp (Int.floor_le qb)
      dsimp only [rb]
      linarith
    have hrb4 : rb < 4 * θ := by
      have := (div_lt_iff₀ h4).mp (Int.lt_floor_add_one qb)
      dsimp only [rb]
      linarith
    by_cases hm : ma = mb
    · have hsub : triWave θ a - triWave θ b = |rb - 2 * θ| - |ra - 2 * θ| := by
        simp only [triWave, ra, rb, ma, mb, qa, qb]
        ring
      rw [hsub]
      have hrr : rb - ra = b - a := by
        dsimp only [ra, rb]
        rw [hm]
        ring
      calc
        |(|rb - 2 * θ| - |ra - 2 * θ|)| ≤ |(rb - 2 * θ) - (ra - 2 * θ)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = |b - a| := by congr 1; linarith
        _ = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
    · have hle_q : qa ≤ qb := div_le_div_of_nonneg_right (by linarith) (le_of_lt h4)
      have hle_m : ma ≤ mb := Int.floor_mono hle_q
      have hlt_m : ma < mb := lt_of_le_of_ne hle_m hm
      have hqb_lt : qb < (ma : ℝ) + 2 := by
        have hqa_lt : qa < (ma : ℝ) + 1 := Int.lt_floor_add_one qa
        have hdiff : qb - qa = (b - a) / (4 * θ) := by
          dsimp only [qa, qb]; ring
        have hhalf : (b - a) / (4 * θ) < 1 := by
          rw [div_lt_one h4]
          linarith
        linarith
      have hmb_lt : mb < ma + 2 := by
        rw [Int.floor_lt]
        push_cast
        exact hqb_lt
      have hmb_eq : mb = ma + 1 := by omega
      have hsum : (4 * θ - ra) + rb = b - a := by
        dsimp only [ra, rb]
        rw [hmb_eq]
        push_cast
        ring
      have hra_gt : 2 * θ < ra := by linarith
      have hrb_lt : rb < 2 * θ := by linarith
      have hwa : triWave θ a = 3 * θ - ra := by
        dsimp only [triWave]
        change θ - |ra - 2 * θ| = 3 * θ - ra
        rw [abs_of_pos (by linarith)]
        ring
      have hwb : triWave θ b = rb - θ := by
        dsimp only [triWave]
        change θ - |rb - 2 * θ| = rb - θ
        rw [abs_of_neg (by linarith)]
        ring
      rw [hwa, hwb]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_triWave_eq_in_Icc {θ α : ℝ} (hθ : 0 < θ) (hαl : -θ ≤ α) (hαu : α ≤ θ)
    (s₀ : ℝ) : ∃ s, s₀ ≤ s ∧ s ≤ s₀ + 4 * θ ∧ triWave θ s = α := by
  have h4 : 0 < 4 * θ := by positivity
  set m : ℤ := ⌈(s₀ - α) / (4 * θ)⌉
  refine ⟨α + 4 * θ * m, ?_, ?_, ?_⟩
  · have h1 := (div_le_iff₀ h4).mp (Int.le_ceil ((s₀ - α) / (4 * θ)))
    linarith
  · have h2 :=
      (lt_div_iff₀ h4).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one ((s₀ - α) / (4 * θ))))
    linarith
  · have hfl : ⌊(α + 4 * θ * m + θ) / (4 * θ)⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ h4]
        linarith
      · rw [div_lt_iff₀ h4]
        linarith
    simp only [triWave, hfl]
    rw [show α + 4 * θ * m + θ - 4 * θ * m - 2 * θ = α - θ by ring,
      abs_of_nonpos (by linarith)]
    ring

private theorem triWave_eq_theta_iff {θ s : ℝ} (hθ : 0 < θ) :
    triWave θ s = θ ↔ ∃ m : ℤ, s = θ + 4 * θ * m := by
  have h4 : 0 < 4 * θ := by positivity
  constructor
  · intro h
    simp only [triWave] at h
    have habs : |(s + θ) - 4 * θ * (⌊(s + θ) / (4 * θ)⌋ : ℝ) - 2 * θ| = 0 := by linarith
    have h0 := abs_eq_zero.mp habs
    exact ⟨⌊(s + θ) / (4 * θ)⌋, by linarith⟩
  · rintro ⟨m, rfl⟩
    have hfl : ⌊(θ + 4 * θ * m + θ) / (4 * θ)⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ h4]
        linarith
      · rw [div_lt_iff₀ h4]
        linarith
    simp only [triWave, hfl]
    rw [show θ + 4 * θ * m + θ - 4 * θ * m - 2 * θ = 0 by ring, abs_zero, sub_zero]

private theorem polarPt_add_int_mul_two_pi (r α : ℝ) (k : ℤ) :
    polarPt r (α + k * (2 * Real.pi)) = polarPt r α := by
  ext i
  fin_cases i
  · simp [polarPt_apply_zero, Real.cos_add_int_mul_two_pi]
  · simp [polarPt_apply_one, Real.sin_add_int_mul_two_pi]

private theorem polarPt_sub_int_mul_two_pi (r α : ℝ) (k : ℤ) :
    polarPt r (α - k * (2 * Real.pi)) = polarPt r α := by
  ext i
  fin_cases i
  · simp [polarPt_apply_zero, Real.cos_sub_int_mul_two_pi]
  · simp [polarPt_apply_one, Real.sin_sub_int_mul_two_pi]

private theorem inCone_pi_polarPt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (α : ℝ) :
    inCone Real.pi (polarPt r α) := by
  have h2π : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(α + Real.pi) / (2 * Real.pi)⌋
  have hkl : (k : ℝ) ≤ (α + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hku : (α + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : -Real.pi ≤ α - k * (2 * Real.pi) := by
    have := (le_div_iff₀ h2π).mp hkl
    linarith
  have hhi : α - k * (2 * Real.pi) ≤ Real.pi := by
    have := (div_lt_iff₀ h2π).mp hku
    linarith
  rw [← polarPt_sub_int_mul_two_pi r α k]
  exact inCone_polarPt hr0 hr1 hlo hhi

/-- Position of the Angular Sweep vehicle at radius `xS` and time `t`. -/
noncomputable def angularSweepPos (P : ProblemInstance) (xS t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if P.theta = Real.pi then polarPt xS (t / xS) else polarPt xS (triWave P.theta (t / xS))

theorem angularSweepPos_zero (P : ProblemInstance) (xS : ℝ) :
    angularSweepPos P xS 0 = polarPt xS 0 := by
  unfold angularSweepPos
  split_ifs
  · simp
  · simp [triWave_zero P.theta_pos]

/-- The Angular Sweep trajectory at radius `xS ∈ (0, 1]` (`main.tex:325-336`). -/
noncomputable def angularSweepTrajectory (P : ProblemInstance) (xS : ℝ)
    (hx0 : 0 < xS) (hx1 : xS ≤ 1) : Trajectory P where
  pos := angularSweepPos P xS
  lipschitz := lipschitzWith_one_of_dist_le fun t₁ t₂ ↦ by
    unfold angularSweepPos
    split_ifs
    · calc
        dist (polarPt xS (t₁ / xS)) (polarPt xS (t₂ / xS))
            ≤ xS * |t₁ / xS - t₂ / xS| := dist_polarPt_same_radius_le xS _ _ (le_of_lt hx0)
        _ = xS * (|t₁ - t₂| / xS) := by rw [← sub_div, abs_div, abs_of_pos hx0]
        _ = |t₁ - t₂| := mul_div_cancel₀ _ (ne_of_gt hx0)
    · calc
        dist (polarPt xS (triWave P.theta (t₁ / xS))) (polarPt xS (triWave P.theta (t₂ / xS)))
            ≤ xS * |triWave P.theta (t₁ / xS) - triWave P.theta (t₂ / xS)| :=
          dist_polarPt_same_radius_le xS _ _ (le_of_lt hx0)
        _ ≤ xS * |t₁ / xS - t₂ / xS| :=
          mul_le_mul_of_nonneg_left (abs_triWave_sub_le P.theta_pos _ _) (le_of_lt hx0)
        _ = xS * (|t₁ - t₂| / xS) := by rw [← sub_div, abs_div, abs_of_pos hx0]
        _ = |t₁ - t₂| := mul_div_cancel₀ _ (ne_of_gt hx0)
  in_cone := fun t _ ↦ by
    unfold angularSweepPos
    split_ifs with hπ
    · rw [hπ]
      exact inCone_pi_polarPt (le_of_lt hx0) hx1 (t / xS)
    · have hmem := triWave_mem_Icc P.theta_pos (t / xS)
      exact inCone_polarPt (le_of_lt hx0) hx1 hmem.1 hmem.2

/-- The open-loop Angular Sweep online algorithm at radius `xS ∈ (0, 1]`. -/
noncomputable def angularSweepAlg (P : ProblemInstance) (xS : ℝ)
    (hx0 : 0 < xS) (hx1 : xS ≤ 1) : OnlineAlgorithm P where
  run := fun _ ↦ angularSweepTrajectory P xS hx0 hx1
  causal := fun _ _ _ _ _ ↦ rfl

/-- Within any time window of length `a θ xS`, the Angular Sweep trajectory visits every polar
point `(xS, α)` with `α ∈ [-θ, θ]`. -/
theorem exists_angularSweepPos_eq_in_Icc (P : ProblemInstance) {xS α : ℝ}
    (hx0 : 0 < xS) (hαl : -P.theta ≤ α) (hαu : α ≤ P.theta) (t₀ : ℝ) :
    ∃ t, t₀ ≤ t ∧ t ≤ t₀ + sweepParamA P * P.theta * xS ∧
      angularSweepPos P xS t = polarPt xS α := by
  unfold angularSweepPos sweepParamA
  split_ifs with hπ
  · have h2π : 0 < 2 * Real.pi := by positivity
    set m : ℤ := ⌈(t₀ / xS - α) / (2 * Real.pi)⌉
    refine ⟨xS * (α + m * (2 * Real.pi)), ?_, ?_, ?_⟩
    · have h1 := (div_le_iff₀ h2π).mp (Int.le_ceil ((t₀ / xS - α) / (2 * Real.pi)))
      have h2 : t₀ / xS ≤ α + m * (2 * Real.pi) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hx0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hx0)] at h3
    · have h1 : (m : ℝ) - 1 < (t₀ / xS - α) / (2 * Real.pi) :=
        sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
      have h2 := (lt_div_iff₀ h2π).mp h1
      have h3 : α + m * (2 * Real.pi) ≤ t₀ / xS + 2 * Real.pi := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hx0)
      rw [mul_add xS (t₀ / xS), mul_div_cancel₀ _ (ne_of_gt hx0)] at h4
      rw [hπ]
      linarith
    · rw [mul_div_cancel_left₀ _ (ne_of_gt hx0), polarPt_add_int_mul_two_pi]
  · obtain ⟨s, hsl, hsu, hsw⟩ := exists_triWave_eq_in_Icc P.theta_pos hαl hαu (t₀ / xS)
    refine ⟨xS * s, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hsl (le_of_lt hx0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hx0)] at this
    · have := mul_le_mul_of_nonneg_left hsu (le_of_lt hx0)
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hx0)] at this
      linarith
    · rw [mul_div_cancel_left₀ _ (ne_of_gt hx0), hsw]

/-! ### Theorem `thm:sweep`, Part 1: 1-competitiveness -/

/-- Theorem `thm:sweep`, Part 1 (`main.tex:338-347`): whenever eq. (1) holds and `xS` lies in
`[sweepMinRadius P, sweepMaxRadius P]`, Angular Sweep captures every intruder. -/
theorem angularSweep_captures_every_intruder (P : ProblemInstance) (hv : P.v ≤ sweepMaxSpeed P)
    {xS : ℝ} (hxL : sweepMinRadius P ≤ xS) (hxU : xS ≤ sweepMaxRadius P) (u : Intruder P) :
    capturedBy P (angularSweepTrajectory P xS
      (sweep_radius_props P hv hxL hxU).1 (sweep_radius_props P hv hxL hxU).2.1) u := by
  have hprops := sweep_radius_props P hv hxL hxU
  have hx0 : 0 < xS := hprops.1
  have hper : sweepParamA P * P.theta * xS ≤ (xS + P.r - P.rho) / P.v := hprops.2.2
  have hx_le_1r : xS ≤ 1 - P.r := le_trans hxU (min_le_left _ _)
  have hx_le_ρr : xS ≤ P.rho + P.r := le_trans hxU (min_le_right _ _)
  set t₀ : ℝ := u.arrivalTime + (1 - (xS + P.r)) / P.v
  obtain ⟨t, htl, htu, hpos⟩ :=
    exists_angularSweepPos_eq_in_Icc P hx0 u.angle_ge u.angle_le t₀
  rw [capturedBy_iff]
  have ht_ge_arr : u.arrivalTime ≤ t := by
    have : 0 ≤ (1 - (xS + P.r)) / P.v := div_nonneg (by linarith) (le_of_lt P.v_pos)
    linarith
  have ht_le_end : t ≤ u.arrivalTime + P.travelTime := by
    rw [ProblemInstance.travelTime_eq]
    have hadd : (1 - (xS + P.r)) / P.v + (xS + P.r - P.rho) / P.v = (1 - P.rho) / P.v := by
      rw [← add_div]; ring_nf
    linarith
  refine ⟨t, ht_ge_arr, ht_le_end, ?_⟩
  change dist (angularSweepPos P xS t) (intruderPos P u t) ≤ P.r
  rw [hpos, intruderPos_eq, dist_polarPt_same_angle]
  have hrad_ge : P.rho ≤ intruderRadius P u t := (intruderRadius_mem_Icc P u ht_ge_arr ht_le_end).1
  have hrad_le : intruderRadius P u t ≤ xS + P.r := by
    rw [intruderRadius_eq]
    have hdt : (1 - (xS + P.r)) / P.v ≤ t - u.arrivalTime := by linarith
    have hmul : 1 - (xS + P.r) ≤ P.v * (t - u.arrivalTime) := by
      calc
        1 - (xS + P.r) = P.v * ((1 - (xS + P.r)) / P.v) :=
          (mul_div_cancel₀ _ (ne_of_gt P.v_pos)).symm
        _ ≤ P.v * (t - u.arrivalTime) := mul_le_mul_of_nonneg_left hdt (le_of_lt P.v_pos)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem `thm:sweep`, Part 1 (`main.tex:338-347`): Angular Sweep is `1`-competitive. -/
theorem angularSweep_one_competitive (P : ProblemInstance) (hv : P.v ≤ sweepMaxSpeed P)
    {xS : ℝ} (hxL : sweepMinRadius P ≤ xS) (hxU : xS ≤ sweepMaxRadius P) :
    IsCompetitive P (angularSweepAlg P xS
      (sweep_radius_props P hv hxL hxU).1 (sweep_radius_props P hv hxL hxU).2.1) 1 := by
  rw [isCompetitive_iff]
  refine ⟨le_rfl, fun I ↦ ?_⟩
  have hcap : algReward P (angularSweepAlg P xS
      (sweep_radius_props P hv hxL hxU).1 (sweep_radius_props P hv hxL hxU).2.1) I = I.length := by
    rw [algReward_eq]
    exact captureCount_eq_length_of_forall P _ I fun u _ ↦
      angularSweep_captures_every_intruder P hv hxL hxU u
  have hopt : optReward P I ≤ I.length := optReward_le_length P I
  rw [one_mul, hcap]
  exact_mod_cast hopt

/-- Corollary of Theorem `thm:sweep`, Part 1: the competitive ratio of Angular Sweep equals `1`. -/
theorem angularSweep_competitiveRatio_eq_one (P : ProblemInstance) (hv : P.v ≤ sweepMaxSpeed P)
    {xS : ℝ} (hxL : sweepMinRadius P ≤ xS) (hxU : xS ≤ sweepMaxRadius P) :
    algCompetitiveRatio P (angularSweepAlg P xS
      (sweep_radius_props P hv hxL hxU).1 (sweep_radius_props P hv hxL hxU).2.1) = 1 :=
  algCompetitiveRatio_eq_one_of_isCompetitive_one P _ (angularSweep_one_competitive P hv hxL hxU)

/-- Corollary of Theorem `thm:sweep`, Part 1: the problem competitive ratio `c(P) = 1` whenever
eq. (1) holds. -/
theorem angularSweep_problemCompetitiveRatio_eq_one (P : ProblemInstance)
    (hv : P.v ≤ sweepMaxSpeed P) : problemCompetitiveRatio P = 1 := by
  have hne := (sweep_interval_nonempty_iff P).mp hv
  apply le_antisymm
  · rw [← angularSweep_competitiveRatio_eq_one P hv le_rfl hne.2]
    exact problemCompetitiveRatio_le_alg P _
  · exact one_le_problemCompetitiveRatio P

/-! ### Theorem `thm:sweep`, Part 2: 2D Euclidean counterexample and same-angle converse -/

private abbrev mkSweepInst (θ ρ v r : ℝ)
    (hθ0 : 0 < θ := by positivity) (hθ1 : θ ≤ Real.pi := by linarith [Real.pi_pos])
    (hρ0 : 0 < ρ := by norm_num) (hρ1 : ρ < 1 := by norm_num)
    (hv0 : 0 < v := by norm_num) (hv1 : v < 1 := by norm_num)
    (hr0 : 0 < r := by norm_num) (hr1 : r < ρ := by norm_num) : ProblemInstance :=
  ⟨θ, ρ, v, r, hθ0, hθ1, hρ0, hρ1, hv0, hv1, hr0, hr1⟩

/-- Refutation of the literal converse of Theorem `thm:sweep` (`main.tex:347`) under the paper's
2D Euclidean capture-disk model: for `θ = π / 12`, `ρ = 1 / 2`, `r = 3 / 10`, `v = 9 / 10`, eq. (1)
fails (`sweepMaxSpeed P < P.v`), yet Angular Sweep at `x_S = 1 / 2` still captures every intruder
and is `1`-competitive because the angular arc of radius `1 / 2` has diameter `< r`. -/
theorem angularSweep_converse_counterexample :
    ∃ (P : ProblemInstance) (xS : ℝ) (hx0 : 0 < xS) (hx1 : xS ≤ 1),
      sweepMaxSpeed P < P.v ∧ IsCompetitive P (angularSweepAlg P xS hx0 hx1) 1 := by
  let P : ProblemInstance := mkSweepInst (Real.pi / 12) (1 / 2) (9 / 10) (3 / 10)
  refine ⟨P, 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
  · have hne : P.theta ≠ Real.pi := by dsimp [P]; linarith [Real.pi_pos]
    have ha : sweepParamA P = 4 := by simp [sweepParamA, hne]
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [ha]
    dsimp [P]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [isCompetitive_iff]
    refine ⟨le_rfl, fun I ↦ ?_⟩
    have hcap :
        algReward P (angularSweepAlg P (1 / 2) (by norm_num) (by norm_num)) I = I.length := by
      rw [algReward_eq]
      refine captureCount_eq_length_of_forall P _ I fun u _ ↦ ?_
      rw [capturedBy_iff]
      refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
      have hne : P.theta ≠ Real.pi := by dsimp [P]; linarith [Real.pi_pos]
      change dist (angularSweepPos P (1 / 2) (u.arrivalTime + P.travelTime))
        (intruderPos P u (u.arrivalTime + P.travelTime)) ≤ P.r
      unfold angularSweepPos
      simp only [hne, ↓reduceIte]
      rw [intruderPos_eq, intruderRadius_perim]
      have hρ : P.rho = 1 / 2 := rfl
      rw [hρ]
      set β : ℝ := triWave P.theta ((u.arrivalTime + P.travelTime) / (1 / 2))
      have hβ_eq : β = triWave P.theta ((u.arrivalTime + P.travelTime) / (1 / 2)) := rfl
      have hβ := triWave_mem_Icc P.theta_pos ((u.arrivalTime + P.travelTime) / (1 / 2))
      have hdiff : |β - u.angle| ≤ 2 * P.theta :=
        abs_le.mpr ⟨by linarith [u.angle_le, hβ.1, hβ_eq],
          by linarith [u.angle_ge, hβ.2, hβ_eq]⟩
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      calc
        dist (polarPt (1 / 2) β) (polarPt (1 / 2) u.angle)
            ≤ (1 / 2 : ℝ) * |β - u.angle| :=
          dist_polarPt_same_radius_le (1 / 2) β u.angle (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (2 * P.theta) := by gcongr
        _ = Real.pi / 12 := by dsimp [P]; ring
        _ ≤ 3 / 10 := by linarith
    rw [one_mul, hcap]
    exact_mod_cast optReward_le_length P I

/-- Same-angle (radial-coincidence) capture predicate for Angular Sweep: capture occurs only when
the vehicle visits the intruder's exact polar angle `u.angle` while the radial distance satisfies
`|xS - y(t)| ≤ r`. This matches the worst-case construction in the proof of Theorem `thm:sweep`
(`main.tex:363`). -/
def sameAngleCapturedBy (P : ProblemInstance) (xS : ℝ) (u : Intruder P) : Prop :=
  ∃ t, u.arrivalTime ≤ t ∧ t ≤ u.arrivalTime + P.travelTime ∧
    angularSweepPos P xS t = polarPt xS u.angle ∧
    |xS - intruderRadius P u t| ≤ P.r

/-- Count of intruders captured by Angular Sweep under the same-angle criterion. -/
noncomputable def sameAngleCaptureCount (P : ProblemInstance) (xS : ℝ)
    (I : InputInstance P) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin I.length ↦ sameAngleCapturedBy P xS (I.get k))).card

private theorem angularSweepPos_eq_polarPt_theta_iff (P : ProblemInstance) {xS : ℝ}
    (hx0 : 0 < xS) (t : ℝ) :
    angularSweepPos P xS t = polarPt xS P.theta ↔
      ∃ m : ℤ, t = xS * (P.theta + sweepParamA P * P.theta * m) := by
  unfold angularSweepPos sweepParamA
  split_ifs with hπ
  · constructor
    · intro h
      have hdist : dist (polarPt xS (t / xS)) (polarPt xS P.theta) = 0 := by rw [h, dist_self]
      rw [dist_polarPt_same_radius xS _ _ (le_of_lt hx0)] at hdist
      have hsin : Real.sin ((t / xS - P.theta) / 2) = 0 := by
        have hmul : 2 * xS ≠ 0 := by positivity
        rcases mul_eq_zero.mp hdist with h1 | h2
        · exact absurd h1 hmul
        · exact abs_eq_zero.mp h2
      rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : t / xS = P.theta + 2 * P.theta * m := by rw [hπ] at *; linarith
      have h2 := congrArg (xS * ·) h1
      rwa [mul_div_cancel₀ _ (ne_of_gt hx0)] at h2
    · rintro ⟨m, rfl⟩
      rw [mul_div_cancel_left₀ _ (ne_of_gt hx0), hπ,
        show Real.pi + 2 * Real.pi * m = Real.pi + m * (2 * Real.pi) by ring,
        polarPt_add_int_mul_two_pi]
  · constructor
    · intro h
      have hdist : dist (polarPt xS (triWave P.theta (t / xS))) (polarPt xS P.theta) = 0 := by
        rw [h, dist_self]
      rw [dist_polarPt_same_radius xS _ _ (le_of_lt hx0)] at hdist
      have hsin : Real.sin ((triWave P.theta (t / xS) - P.theta) / 2) = 0 := by
        have hmul : 2 * xS ≠ 0 := by positivity
        rcases mul_eq_zero.mp hdist with h1 | h2
        · exact absurd h1 hmul
        · exact abs_eq_zero.mp h2
      have hmem := triWave_mem_Icc P.theta_pos (t / xS)
      have hθlt : P.theta < Real.pi := lt_of_le_of_ne P.theta_le_pi hπ
      have hdiff_le : (triWave P.theta (t / xS) - P.theta) / 2 ≤ 0 := by linarith [hmem.2]
      have hdiff_gt : -Real.pi < (triWave P.theta (t / xS) - P.theta) / 2 := by linarith [hmem.1]
      have hw : triWave P.theta (t / xS) = P.theta := by
        by_contra hne
        have hlt0 : (triWave P.theta (t / xS) - P.theta) / 2 < 0 := by
          have : triWave P.theta (t / xS) < P.theta := lt_of_le_of_ne hmem.2 hne
          linarith
        have hpos : 0 < Real.sin (-((triWave P.theta (t / xS) - P.theta) / 2)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
      rcases (triWave_eq_theta_iff P.theta_pos).mp hw with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 := congrArg (xS * ·) hm
      rwa [mul_div_cancel₀ _ (ne_of_gt hx0)] at h2
    · rintro ⟨m, rfl⟩
      rw [mul_div_cancel_left₀ _ (ne_of_gt hx0)]
      have hw : triWave P.theta (P.theta + 4 * P.theta * m) = P.theta :=
        (triWave_eq_theta_iff P.theta_pos).mpr ⟨m, rfl⟩
      rw [hw]

private theorem sweep_window_lt_period_of_gt_maxSpeed (P : ProblemInstance)
    (hv : sweepMaxSpeed P < P.v) {xS : ℝ} (hx0 : 0 < xS) :
    min 1 (xS + P.r) - max P.rho (xS - P.r) < sweepParamA P * P.theta * xS * P.v := by
  have ha : 0 < sweepParamA P := sweepParamA_pos P
  have hθ : 0 < P.theta := P.theta_pos
  have hρr : 0 < P.rho + P.r := by linarith [P.rho_pos, P.r_pos]
  have h1r : 0 < 1 - P.r := by linarith [P.r_lt_rho, P.rho_lt_one]
  have hd1 : 0 < (P.rho + P.r) * sweepParamA P * P.theta := by positivity
  have hd2 : 0 < (1 - P.r) * sweepParamA P * P.theta := by positivity
  simp only [sweepMaxSpeed, min_lt_iff] at hv
  have hcase3 : xS + P.r - P.rho < sweepParamA P * P.theta * xS * P.v →
      min 1 (xS + P.r) - max P.rho (xS - P.r) < sweepParamA P * P.theta * xS * P.v := by
    intro h
    have h1 : min 1 (xS + P.r) ≤ xS + P.r := min_le_right _ _
    have h2 : P.rho ≤ max P.rho (xS - P.r) := le_max_left _ _
    linarith
  rcases hv with hv1 | hv2
  · have hm1 : 2 * P.r < (P.rho + P.r) * sweepParamA P * P.theta * P.v := by
      have := (div_lt_iff₀ hd1).mp hv1
      linarith
    by_cases hge : P.rho + P.r ≤ xS
    · have h1 : min 1 (xS + P.r) - max P.rho (xS - P.r) ≤ 2 * P.r := by
        have := min_le_right 1 (xS + P.r)
        have := le_max_right P.rho (xS - P.r)
        linarith
      have h2 : (P.rho + P.r) * (sweepParamA P * P.theta * P.v) ≤
          xS * (sweepParamA P * P.theta * P.v) :=
        mul_le_mul_of_nonneg_right hge
          (mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hθ)) (le_of_lt P.v_pos))
      linarith
    · push Not at hge
      apply hcase3
      by_cases h1 : 1 ≤ sweepParamA P * P.theta * P.v
      · nlinarith [P.r_lt_rho]
      · push Not at h1
        have hlt1 : (P.rho + P.r) * (1 - sweepParamA P * P.theta * P.v) < P.rho - P.r := by
          linarith
        have hlt2 : xS * (1 - sweepParamA P * P.theta * P.v) <
            (P.rho + P.r) * (1 - sweepParamA P * P.theta * P.v) :=
          mul_lt_mul_of_pos_right hge (by linarith)
        linarith
  · have hm2 : 1 - P.rho < (1 - P.r) * sweepParamA P * P.theta * P.v := by
      have := (div_lt_iff₀ hd2).mp hv2
      linarith
    by_cases hge : 1 - P.r ≤ xS
    · have h1 : min 1 (xS + P.r) - max P.rho (xS - P.r) ≤ 1 - P.rho := by
        have := min_le_left 1 (xS + P.r)
        have := le_max_left P.rho (xS - P.r)
        linarith
      have h2 : (1 - P.r) * (sweepParamA P * P.theta * P.v) ≤
          xS * (sweepParamA P * P.theta * P.v) :=
        mul_le_mul_of_nonneg_right hge
          (mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hθ)) (le_of_lt P.v_pos))
      linarith
    · push Not at hge
      apply hcase3
      by_cases h1 : 1 ≤ sweepParamA P * P.theta * P.v
      · nlinarith [P.r_lt_rho]
      · push Not at h1
        have hlt1 : (1 - P.r) * (1 - sweepParamA P * P.theta * P.v) < P.rho - P.r := by
          linarith
        have hlt2 : xS * (1 - sweepParamA P * P.theta * P.v) <
            (1 - P.r) * (1 - sweepParamA P * P.theta * P.v) :=
          mul_lt_mul_of_pos_right hge (by linarith)
        linarith

/-- Same-angle converse of Theorem `thm:sweep` (`main.tex:347, 363`): if eq. (1) fails
(`sweepMaxSpeed P < P.v`), then for every radius `xS ∈ (0, 1]` and every `c ≥ 1`, there exists an
input instance on which offline captures every intruder (`optReward ≥ 1`) while Angular Sweep
captures `0` intruders under the same-angle criterion. -/
theorem angularSweep_sameAngle_not_competitive_of_gt_maxSpeed (P : ProblemInstance)
    (hv : sweepMaxSpeed P < P.v) {xS : ℝ} (hx0 : 0 < xS) (c : ℝ) :
    ∃ I : InputInstance P,
      c * (sameAngleCaptureCount P xS I : ℝ) < (optReward P I : ℝ) := by
  set T : ℝ := sweepParamA P * P.theta * xS
  have hT_pos : 0 < T := mul_pos (mul_pos (sweepParamA_pos P) P.theta_pos) hx0
  have hwin := sweep_window_lt_period_of_gt_maxSpeed P hv hx0
  have hex_u : ∃ u : Intruder P, 1 ≤ u.arrivalTime ∧ ¬ sameAngleCapturedBy P xS u := by
    by_cases hempty : min 1 (xS + P.r) < max P.rho (xS - P.r)
    · refine ⟨⟨1, zero_le_one, P.theta, by linarith [P.theta_pos], le_rfl⟩, le_rfl, ?_⟩
      rintro ⟨t, htl, htu, _, hrad⟩
      have hmem := intruderRadius_mem_Icc P _ htl htu
      have h1 : intruderRadius P _ t ≤ min 1 (xS + P.r) :=
        le_min hmem.2 (by linarith [(abs_le.mp hrad).1])
      have h2 : max P.rho (xS - P.r) ≤ intruderRadius P _ t :=
        max_le hmem.1 (by linarith [(abs_le.mp hrad).2])
      linarith
    · push Not at hempty
      set dur : ℝ := (min 1 (xS + P.r) - max P.rho (xS - P.r)) / P.v
      have hdur_nn : 0 ≤ dur := div_nonneg (by linarith) (le_of_lt P.v_pos)
      have hdur_lt : dur < T := (div_lt_iff₀ P.v_pos).mpr (by linarith)
      set ε : ℝ := (T - dur) / 2
      have hε_eq : ε = (T - dur) / 2 := rfl
      have hε_pos : 0 < ε := by linarith
      set shift : ℝ := (1 - min 1 (xS + P.r)) / P.v
      set m : ℤ := ⌈(1 + shift - xS * P.theta) / T⌉
      set tm : ℝ := xS * (P.theta + sweepParamA P * P.theta * m)
      have htm_ge : 1 + shift ≤ tm := by
        have h1 := (div_le_iff₀ hT_pos).mp (Int.le_ceil ((1 + shift - xS * P.theta) / T))
        have htm_eq : tm = xS * P.theta + T * m := by dsimp only [tm, T]; ring
        linarith
      set tArr : ℝ := tm + ε - shift
      have htArr_eq : tArr = tm + ε - shift := rfl
      have htArr_ge : 1 ≤ tArr := by linarith
      let u : Intruder P := ⟨tArr, by linarith, P.theta, by linarith [P.theta_pos], le_rfl⟩
      refine ⟨u, htArr_ge, ?_⟩
      rintro ⟨t, htl, htu, hpos, hrad⟩
      rcases (angularSweepPos_eq_polarPt_theta_iff P hx0 t).mp hpos with ⟨k, rfl⟩
      have hmem := intruderRadius_mem_Icc P u htl htu
      have hy_le : intruderRadius P u (xS * (P.theta + sweepParamA P * P.theta * k)) ≤
          min 1 (xS + P.r) := le_min hmem.2 (by linarith [(abs_le.mp hrad).1])
      have hy_ge : max P.rho (xS - P.r) ≤
          intruderRadius P u (xS * (P.theta + sweepParamA P * P.theta * k)) :=
        max_le hmem.1 (by linarith [(abs_le.mp hrad).2])
      rw [intruderRadius_eq] at hy_le hy_ge
      have hdt_ge : shift ≤ xS * (P.theta + sweepParamA P * P.theta * k) - tArr := by
        rw [div_le_iff₀ P.v_pos]
        change 1 - min 1 (xS + P.r) ≤ _
        linarith
      have hdt_le : xS * (P.theta + sweepParamA P * P.theta * k) - tArr ≤ shift + dur := by
        have hsd : shift + dur = (1 - max P.rho (xS - P.r)) / P.v := by
          dsimp only [shift, dur]; rw [← add_div]; ring_nf
        rw [hsd, le_div_iff₀ P.v_pos]
        linarith
      have htk_eq : xS * (P.theta + sweepParamA P * P.theta * k) =
          tm + T * ((k : ℝ) - (m : ℝ)) := by
        dsimp only [tm, T]; ring
      have hkm_gt : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
        have h1 : 0 < T * ((k : ℝ) - (m : ℝ)) := by linarith
        nlinarith
      have hkm_lt : (k : ℝ) - (m : ℝ) < 1 := by
        have h1 : T * ((k : ℝ) - (m : ℝ)) < T := by linarith
        nlinarith
      have hkm_gt_int : m < k := by exact_mod_cast (sub_pos.mp hkm_gt)
      have hkm_lt_int : k < m + 1 := by
        have : (k : ℝ) < (m : ℝ) + 1 := by linarith
        exact_mod_cast this
      omega
  rcases hex_u with ⟨u, hu1, hmiss⟩
  refine ⟨[u], ?_⟩
  have hcnt : sameAngleCaptureCount P xS [u] = 0 := by
    classical
    unfold sameAngleCaptureCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    fin_cases k
    exact hmiss
  have hopt : optReward P [u] = 1 := by
    apply le_antisymm (optReward_le_length P [u])
    let p : EuclideanSpace ℝ (Fin 2) := polarPt P.rho u.angle
    have hp_cone : inCone P.theta p :=
      inCone_polarPt (le_of_lt P.rho_pos) (le_of_lt P.rho_lt_one) u.angle_ge u.angle_le
    have hp_norm : dist 0 p ≤ 1 := by
      rw [dist_zero_left, norm_polarPt P.rho u.angle (le_of_lt P.rho_pos)]
      exact le_of_lt P.rho_lt_one
    let γ : Trajectory P :=
      { pos := linearMove 0 p 0 1
        lipschitz := lipschitzWith_one_of_dist_le
          (dist_linearMove_le 0 p zero_lt_one (by linarith))
        in_cone := fun _ _ ↦ linearMove_inCone_from_zero hp_cone }
    have hcap : capturedBy P γ u := by
      rw [capturedBy_iff]
      refine ⟨u.arrivalTime + P.travelTime, by linarith [P.travelTime_pos], le_rfl, ?_⟩
      change dist (linearMove 0 p 0 1 (u.arrivalTime + P.travelTime))
        (intruderPos P u (u.arrivalTime + P.travelTime)) ≤ P.r
      rw [linearMove_ge_right 0 p zero_lt_one (by linarith [P.travelTime_pos]),
        intruderPos_eq, intruderRadius_perim]
      simp [p, le_of_lt P.r_pos]
    have hc : captureCount P γ [u] = 1 := by
      simpa using captureCount_eq_length_of_forall P γ [u] (by
        intro w hw; simp only [List.mem_singleton] at hw; rwa [hw])
    exact le_trans (le_of_eq hc.symm) (captureCount_le_optReward P γ [u])
  rw [hcnt, hopt]
  simp

/-- Proof-level note on `main.tex:363`: even under same-angle capture, choosing `xS > 1 - r`
(outside `[sweepMinRadius P, sweepMaxRadius P]`) can still capture every intruder when
`xS ≤ ρ + r` and `a θ xS ≤ (1 - ρ) / v`. -/
theorem angularSweep_sameAngle_outside_interval_counterexample :
    ∃ (P : ProblemInstance) (xS : ℝ),
      sweepMaxRadius P < xS ∧ xS ≤ 1 ∧ ∀ u : Intruder P, sameAngleCapturedBy P xS u := by
  let P : ProblemInstance := mkSweepInst (Real.pi / 4) (1 / 2) (1 / 10) (1 / 3)
  refine ⟨P, 3 / 4, ?_, by norm_num, ?_⟩
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    dsimp [P]
    norm_num
  · intro u
    obtain ⟨t, htl, htu, hpos⟩ :=
      exists_angularSweepPos_eq_in_Icc P (by norm_num : (0 : ℝ) < 3 / 4)
        u.angle_ge u.angle_le u.arrivalTime
    have hne : P.theta ≠ Real.pi := by dsimp [P]; linarith [Real.pi_pos]
    have ha : sweepParamA P = 4 := by simp [sweepParamA, hne]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hper : sweepParamA P * P.theta * (3 / 4) ≤ P.travelTime := by
      rw [ha, ProblemInstance.travelTime_eq]
      dsimp [P]
      linarith
    have ht_le : t ≤ u.arrivalTime + P.travelTime := by linarith
    refine ⟨t, htl, ht_le, hpos, ?_⟩
    have hmem := intruderRadius_mem_Icc P u htl ht_le
    dsimp [P] at hmem ⊢
    exact abs_le.mpr ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩

/-- Non-vacuity witness for Theorem `thm:sweep`: concrete instances in both the `θ < π` (`a = 4`)
and `θ = π` (`a = 2`) regimes satisfy eq. (1) and have non-empty feasible `x_S` intervals. -/
theorem angularSweep_nonvacuity :
    (∃ P : ProblemInstance, P.theta < Real.pi ∧ P.v ≤ sweepMaxSpeed P ∧
      ∃ xS, sweepMinRadius P ≤ xS ∧ xS ≤ sweepMaxRadius P) ∧
    (∃ P : ProblemInstance, P.theta = Real.pi ∧ P.v ≤ sweepMaxSpeed P ∧
      ∃ xS, sweepMinRadius P ≤ xS ∧ xS ≤ sweepMaxRadius P) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  constructor
  · let P : ProblemInstance := mkSweepInst (Real.pi / 4) (1 / 2) (1 / 20) (1 / 4)
    have hlt : P.theta < Real.pi := by dsimp [P]; linarith [Real.pi_pos]
    have hv : P.v ≤ sweepMaxSpeed P := by
      have ha : sweepParamA P = 4 := by simp [sweepParamA, ne_of_lt hlt]
      simp only [sweepMaxSpeed, ha, le_min_iff]
      dsimp [P]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · rw [le_div_iff₀ (by positivity)]
        linarith
    exact ⟨P, hlt, hv, sweepMinRadius P, le_rfl, ((sweep_interval_nonempty_iff P).mp hv).2⟩
  · let P : ProblemInstance := mkSweepInst Real.pi (1 / 2) (1 / 20) (1 / 4)
    have hv : P.v ≤ sweepMaxSpeed P := by
      have ha : sweepParamA P = 2 := by simp [sweepParamA, P]
      simp only [sweepMaxSpeed, ha, le_min_iff]
      dsimp [P]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · rw [le_div_iff₀ (by positivity)]
        linarith
    exact ⟨P, rfl, hv, sweepMinRadius P, le_rfl, ((sweep_interval_nonempty_iff P).mp hv).2⟩

end Papers.arxiv_2110_04667
