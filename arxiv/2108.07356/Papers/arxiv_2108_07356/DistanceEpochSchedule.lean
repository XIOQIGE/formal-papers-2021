module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.DistanceTracking
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Step-Decay Distance Tracking Schedule in Expectation (`arxiv-2108.07356`)

Geometrically decaying epoch step-size schedule, horizon bounds, and time-to-track bound in
expectation (`Theorem 28` / `thm:time_to_track`) for Joshua Cutler, Dmitriy Drusvyatskiy, and
Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `epochCountDist`, `epochStepDist`, `epochLenDist`, `epochStartDist`, `totalHorizonDist`,
  `epochScheduleDist`: geometrically decaying step-size epoch schedule and horizon.
* `IsEpochPSGRunDist`, `epochTrackBoundDist`, `totalHorizonDist_le`,
  `integral_sub_eqPoint_epochStartDist_sq_le`, `time_to_track_exp` (Theorem 28 /
  `thm:time_to_track`): horizon estimates and expected time-to-track guarantee.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 6.1 (`thm:time_to_track`): `epochCountDist`, `epochStepDist`, `epochLenDist`,
  `epochStartDist`, `totalHorizonDist`, `epochScheduleDist`, `IsEpochPSGRunDist`,
  `epochTrackBoundDist`, `totalHorizonDist_le`, `integral_sub_eqPoint_epochStartDist_sq_le`,
  and `time_to_track_exp`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Step-Decay Schedule and Time to Track in Expectation (`thm:time_to_track`) -/

section StepDecaySchedule

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

/-- Number of epochs `K = 1 + ⌈log₂((1 / L) * (σ^2 * μBar / ΔBar^2)^(1/3))⌉`. -/
def epochCountDist (μBar L ΔBar σ : ℝ) : ℕ :=
  1 + Nat.ceil (Real.logb 2 ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)))

/-- Unfolding identity for `epochCountDist`. -/
theorem epochCountDist_def (μBar L ΔBar σ : ℝ) :
    epochCountDist μBar L ΔBar σ =
      1 + Nat.ceil (Real.logb 2 ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) := rfl

/-- Step size `η_k` in epoch `k`: `η_0 = 1 / (2 * L)` and `η_{k+1} = (η_k + ηStar) / 2`. -/
def epochStepDist (μBar L ΔBar σ : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 * L)
  | k + 1 => (epochStepDist μBar L ΔBar σ k + (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) / 2

/-- Initial epoch step size `epochStepDist ... 0 = 1 / (2 * L)`. -/
@[simp, grind =]
theorem epochStepDist_zero (μBar L ΔBar σ : ℝ) :
    epochStepDist μBar L ΔBar σ 0 = 1 / (2 * L) := rfl

/-- Recurrence for `epochStepDist`. -/
theorem epochStepDist_succ (μBar L ΔBar σ : ℝ) (k : ℕ) :
    epochStepDist μBar L ΔBar σ (k + 1) =
      (epochStepDist μBar L ΔBar σ k + (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) / 2 := rfl

/-- Exact geometric decay `η_k - ηStar = (1 / (2 * L) - ηStar) / 2^k`. -/
theorem epochStepDist_sub_eq (μBar L ΔBar σ : ℝ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
    epochStepDist μBar L ΔBar σ k - ηStar = (1 / (2 * L) - ηStar) / 2 ^ k := by
  intro ηStar
  induction k with
  | zero => simp
  | succ k ih =>
      rw [epochStepDist_succ, pow_succ]
      change (epochStepDist μBar L ΔBar σ k + ηStar) / 2 - ηStar =
        (1 / (2 * L) - ηStar) / (2 ^ k * 2)
      have heq : epochStepDist μBar L ΔBar σ k =
          ηStar + (1 / (2 * L) - ηStar) / 2 ^ k := by linarith [ih]
      rw [heq]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
      ring

/-- Length `T_k` of epoch `k`: `T_0 = ⌈(2L/μBar) max(log(μBar L D / σ^2), 0)⌉`,
`T_{k+1} = ⌈log 4 / (μBar * η_{k+1})⌉`. -/
def epochLenDist (μBar L ΔBar σ D : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil ((2 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0)
  | k + 1 => Nat.ceil (Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (k + 1)))

/-- Unfolding identity for `epochLenDist` at `k = 0`. -/
theorem epochLenDist_zero (μBar L ΔBar σ D : ℝ) :
    epochLenDist μBar L ΔBar σ D 0 =
      Nat.ceil ((2 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0) := rfl

/-- Unfolding identity for `epochLenDist` at `k + 1`. -/
theorem epochLenDist_succ (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochLenDist μBar L ΔBar σ D (k + 1) =
      Nat.ceil (Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (k + 1))) := rfl

/-- Starting iteration index `t_k = ∑ j ∈ Finset.range k, T_j`. -/
def epochStartDist (μBar L ΔBar σ D : ℝ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, epochLenDist μBar L ΔBar σ D j

/-- Unfolding identity for `epochStartDist`. -/
theorem epochStartDist_def (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochStartDist μBar L ΔBar σ D k =
      ∑ j ∈ Finset.range k, epochLenDist μBar L ΔBar σ D j := rfl

/-- At `k = 0`, `epochStartDist μBar L ΔBar σ D 0 = 0`. -/
@[simp, grind =]
theorem epochStartDist_zero (μBar L ΔBar σ D : ℝ) :
    epochStartDist μBar L ΔBar σ D 0 = 0 := by simp [epochStartDist_def]

/-- Inductive recurrence
`epochStartDist μBar L ΔBar σ D (k + 1) = epochStartDist ... k + epochLenDist ... k`. -/
theorem epochStartDist_succ (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochStartDist μBar L ΔBar σ D (k + 1) =
      epochStartDist μBar L ΔBar σ D k + epochLenDist μBar L ΔBar σ D k := by
  simp [epochStartDist_def, Finset.sum_range_succ]

/-- Monotonicity of `epochStartDist` in `k`. -/
theorem epochStartDist_mono (μBar L ΔBar σ D : ℝ) :
    Monotone (epochStartDist μBar L ΔBar σ D) := by
  intro a b hab
  simp only [epochStartDist_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Total horizon `T = epochStartDist μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ)`. -/
def totalHorizonDist (μBar L ΔBar σ D : ℝ) : ℕ :=
  epochStartDist μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ)

/-- Unfolding identity for `totalHorizonDist`. -/
theorem totalHorizonDist_def (μBar L ΔBar σ D : ℝ) :
    totalHorizonDist μBar L ΔBar σ D =
      epochStartDist μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ) := rfl

/-- Concrete piecewise-constant step-size schedule equal to `epochStepDist ... k` on
`[epochStartDist ... k, epochStartDist ... (k + 1))` for `k < epochCountDist`. -/
def epochScheduleDist (μBar L ΔBar σ D : ℝ) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ k < epochCountDist μBar L ΔBar σ,
      epochStartDist μBar L ΔBar σ D k ≤ t ∧ t < epochStartDist μBar L ΔBar σ D (k + 1)
    then epochStepDist μBar L ΔBar σ h.choose
    else 1 / (2 * L)

/-- On every epoch interval `[epochStartDist ... k, epochStartDist ... (k + 1))` with
`k < epochCountDist`, `epochScheduleDist` equals `epochStepDist ... k`. -/
theorem epochScheduleDist_eq (μBar L ΔBar σ D : ℝ) {k t : ℕ}
    (hk : k < epochCountDist μBar L ΔBar σ)
    (ht_lo : epochStartDist μBar L ΔBar σ D k ≤ t)
    (ht_hi : t < epochStartDist μBar L ΔBar σ D (k + 1)) :
    epochScheduleDist μBar L ΔBar σ D t = epochStepDist μBar L ΔBar σ k := by
  classical
  have hex : ∃ j < epochCountDist μBar L ΔBar σ,
      epochStartDist μBar L ΔBar σ D j ≤ t ∧ t < epochStartDist μBar L ΔBar σ D (j + 1) :=
    ⟨k, hk, ht_lo, ht_hi⟩
  simp only [epochScheduleDist, hex, ↓reduceDIte]
  obtain ⟨_, hj_lo, hj_hi⟩ := hex.choose_spec
  have hEq : hex.choose = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : epochStartDist μBar L ΔBar σ D (hex.choose + 1) ≤
          epochStartDist μBar L ΔBar σ D k :=
        epochStartDist_mono μBar L ΔBar σ D hlt
      omega
    · have hle : epochStartDist μBar L ΔBar σ D (k + 1) ≤
          epochStartDist μBar L ΔBar σ D hex.choose :=
        epochStartDist_mono μBar L ΔBar σ D hgt
      omega
  rw [hEq]

/-- A PSG trajectory `(r, η, g, x)` using the step-decay schedule `(η_k)` on each epoch
`[epochStartDist k, epochStartDist (k + 1))` for `k < epochCountDist`. -/
def IsEpochPSGRunDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μBar L ΔBar σ D : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) : Prop :=
  IsPSGRun r η g x ∧
    ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
      epochStartDist μBar L ΔBar σ D k ≤ t →
        t < epochStartDist μBar L ΔBar σ D (k + 1) →
        η t = epochStepDist μBar L ΔBar σ k

/-- Unfolding identity for `IsEpochPSGRunDist`. -/
theorem isEpochPSGRunDist_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μBar L ΔBar σ D : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) :
    IsEpochPSGRunDist μBar L ΔBar σ D r η g x =
      (IsPSGRun r η g x ∧
        ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
          epochStartDist μBar L ΔBar σ D k ≤ t →
            t < epochStartDist μBar L ΔBar σ D (k + 1) →
            η t = epochStepDist μBar L ΔBar σ k) := rfl

/-- Logical characterization of `IsEpochPSGRunDist`. -/
@[simp, grind =]
theorem isEpochPSGRunDist_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H} :
    IsEpochPSGRunDist μBar L ΔBar σ D r η g x ↔
      IsPSGRun r η g x ∧
        ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
          epochStartDist μBar L ΔBar σ D k ≤ t →
            t < epochStartDist μBar L ΔBar σ D (k + 1) →
            η t = epochStepDist μBar L ΔBar σ k := Iff.rfl

/-- Underlying `IsPSGRun` property of an epoch PSG trajectory. -/
theorem IsEpochPSGRunDist.isPSGRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (h : IsEpochPSGRunDist μBar L ΔBar σ D r η g x) : IsPSGRun r η g x := h.1

/-- Constant epoch step size on `[epochStartDist k, epochStartDist (k + 1))`. -/
theorem IsEpochPSGRunDist.step_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (h : IsEpochPSGRunDist μBar L ΔBar σ D r η g x) {k t : ℕ}
    (hk : k < epochCountDist μBar L ΔBar σ)
    (ht_lo : epochStartDist μBar L ΔBar σ D k ≤ t)
    (ht_hi : t < epochStartDist μBar L ΔBar σ D (k + 1)) :
    η t = epochStepDist μBar L ΔBar σ k := h.2 k hk t ht_lo ht_hi

/-- Per-epoch tracking-error ceiling
`E_k = (2 / μBar) * (η_k * σ^2 + ΔBar^2 / (μBar * ηStar^2))`. -/
def epochTrackBoundDist (μBar L ΔBar σ : ℝ) (k : ℕ) : ℝ :=
  (2 / μBar) *
    (epochStepDist μBar L ΔBar σ k * σ ^ 2 +
      ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2))

/-- Unfolding identity for `epochTrackBoundDist`. -/
theorem epochTrackBoundDist_def (μBar L ΔBar σ : ℝ) (k : ℕ) :
    epochTrackBoundDist μBar L ΔBar σ k =
      (2 / μBar) *
        (epochStepDist μBar L ΔBar σ k * σ ^ 2 +
          ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2)) := rfl

private lemma epochStepDist_bounds {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
    ηStar < epochStepDist μBar L ΔBar σ k ∧
      epochStepDist μBar L ΔBar σ k ≤ 1 / (2 * L) ∧
      (1 / (2 * L)) / 2 ^ k ≤ epochStepDist μBar L ΔBar σ k := by
  intro ηStar
  have hηStar_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hηStar_lt : ηStar < 1 / (2 * L) :=
    (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  induction k with
  | zero =>
      simp only [epochStepDist_zero, pow_zero, div_one]
      exact ⟨hηStar_lt, le_rfl, le_rfl⟩
  | succ k ih =>
      rw [epochStepDist_succ, pow_succ]
      change ηStar < (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ∧
        (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ≤ 1 / (2 * L) ∧
        1 / (2 * L) / (2 ^ k * 2) ≤ (epochStepDist μBar L ΔBar σ k + ηStar) / 2
      refine ⟨by linarith [ih.1], by linarith [ih.2.1, hηStar_lt], ?_⟩
      have hdiv : 1 / (2 * L) / (2 ^ k * 2) = (1 / (2 * L) / 2 ^ k) / 2 := by ring
      linarith [ih.2.2, hdiv]

/-- Positivity of `epochScheduleDist μBar L ΔBar σ D t` in the low drift-to-noise regime. -/
theorem epochScheduleDist_pos {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (t : ℕ) :
    0 < epochScheduleDist μBar L ΔBar σ D t := by
  classical
  dsimp only [epochScheduleDist]
  split_ifs with h
  · exact (Real.rpow_pos_of_pos (by positivity) _).trans
      (epochStepDist_bounds hμBar hL hΔ hσ hlow h.choose).1
  · positivity

private lemma ratio_gt_two_of_isLowDrift {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    2 < (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
  have hlt := (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  have h2cube : 1 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]
    norm_num
  have hprod : (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) *
      (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, rpow_one_third_cube (by positivity), rpow_one_third_cube (by positivity),
      rpow_one_third_cube (by norm_num)]
    field_simp [hμBar.ne', hΔ.ne', hσ.ne']
  have hpos_r : 0 < (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_lt_mul_of_pos_right hlt hpos_r
  rw [hprod] at hm
  have h2mul := mul_lt_mul_of_pos_left hm two_pos
  have hrhs : 2 * ((1 / (2 * L)) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by ring
  linarith [h2cube, h2mul, hrhs]

/-- In the low drift-to-noise regime, at least `3` epochs are used (`3 ≤ epochCountDist`). -/
theorem three_le_epochCountDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    3 ≤ epochCountDist μBar L ΔBar σ := by
  rw [epochCountDist_def]
  set r : ℝ := (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
  have hgt : 2 < r := ratio_gt_two_of_isLowDrift hμBar hL hΔ hσ hlow
  have hlog : 1 < Real.logb 2 r := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 r := Real.logb_lt_logb (by norm_num) (by norm_num) hgt
  have hceil : 2 ≤ Nat.ceil (Real.logb 2 r) := by
    by_contra! hlt
    have hle1 : Nat.ceil (Real.logb 2 r) ≤ 1 := by omega
    have hce := Nat.le_ceil (Real.logb 2 r)
    have hcast : (Nat.ceil (Real.logb 2 r) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hle1
    linarith
  omega

/-- Upper bound `μBar * L * D / σ^2 ≤ D / EBar` in the low drift-to-noise regime. -/
theorem mul_mul_div_le_div_asymp {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD : 0 ≤ D) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    μBar * L * D / σ ^ 2 ≤ D / EBar := by
  intro EBar
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlt := (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  have hlt3 : 2 * ΔBar ^ 2 / (μBar * σ ^ 2) < 1 / (8 * L ^ 3) := by
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
    rw [rpow_one_third_cube (by positivity)] at hp
    have hEq : (1 / (2 * L)) ^ 3 = 1 / (8 * L ^ 3) := by ring
    rwa [hEq] at hp
  have hprod_lt : μBar * L * EBar < σ ^ 2 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1
    rw [mul_pow, mul_pow, hE_cube]
    have hmul : (μBar * L) ^ 3 * (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 =
        μBar ^ 3 * L ^ 3 * ΔBar ^ 2 * σ ^ 4 / μBar ^ 4 := by ring
    have hdiv : 2 * ΔBar ^ 2 < μBar * σ ^ 2 / (8 * L ^ 3) := by
      rwa [div_lt_iff₀ (mul_pos hμBar (sq_pos_of_pos hσ)), div_mul_eq_mul_div, one_mul] at hlt3
    have h8 : 16 * L ^ 3 * ΔBar ^ 2 < σ ^ 2 * μBar := by
      have hm := mul_lt_mul_of_pos_right hdiv (by positivity : 0 < 8 * L ^ 3)
      have heq1 : μBar * σ ^ 2 / (8 * L ^ 3) * (8 * L ^ 3) = σ ^ 2 * μBar := by
        field_simp [hL.ne']
      linarith [hm, heq1]
    have hcube_bound : μBar ^ 3 * L ^ 3 * ΔBar ^ 2 * σ ^ 4 / μBar ^ 4 < (σ ^ 2) ^ 3 := by
      rw [div_lt_iff₀ (pow_pos hμBar 4)]
      have hpos : 0 < σ ^ 4 * μBar ^ 3 := by positivity
      have hm := mul_lt_mul_of_pos_right h8 hpos
      calc μBar ^ 3 * L ^ 3 * ΔBar ^ 2 * σ ^ 4
          ≤ 16 * L ^ 3 * ΔBar ^ 2 * (σ ^ 4 * μBar ^ 3) := by
            have hnn : 0 ≤ μBar ^ 3 * L ^ 3 * ΔBar ^ 2 * σ ^ 4 := by positivity
            linarith
        _ < σ ^ 2 * μBar * (σ ^ 4 * μBar ^ 3) := hm
        _ = (σ ^ 2) ^ 3 * μBar ^ 4 := by ring
    linarith [hmul, hcube_bound]
  have hinv : μBar * L / σ ^ 2 ≤ 1 / EBar := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hσ) hE_pos, one_mul]
    exact hprod_lt.le
  have hm := mul_le_mul_of_nonneg_right hinv hD
  simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using hm

private lemma ceil_pow_two_bounds {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let K := epochCountDist μBar L ΔBar σ
    let r := (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
    r ≤ (2 : ℝ) ^ (K - 1) ∧ (2 : ℝ) ^ (K - 2) < r := by
  intro K r
  have hr_gt2 : 2 < r := ratio_gt_two_of_isLowDrift hμBar hL hΔ hσ hlow
  have hr_pos : 0 < r := by linarith
  have hK_ge3 : 3 ≤ K := three_le_epochCountDist hμBar hL hΔ hσ hlow
  have hceil_eq : K - 1 = Nat.ceil (Real.logb 2 r) := by
    dsimp only [K, r, epochCountDist_def]
    omega
  have hlo : r ≤ (2 : ℝ) ^ (K - 1) := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hr_pos, hceil_eq]
    exact Nat.le_ceil _
  have hhi : (2 : ℝ) ^ (K - 2) < r := by
    have hlog_pos : 0 < Real.logb 2 r := Real.logb_pos (by norm_num) (by linarith)
    have hlt_ceil := Nat.ceil_lt_add_one hlog_pos.le
    rw [← hceil_eq] at hlt_ceil
    have hcast : ((K - 2 : ℕ) : ℝ) < Real.logb 2 r := by
      have : K - 1 = (K - 2) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one] at hlt_ceil
      linarith
    rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt (by norm_num) hr_pos]
    exact hcast
  exact ⟨hlo, hhi⟩

private lemma sigma_sq_div_muBar_sq_EBar_eq {μBar ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    σ ^ 2 / (μBar ^ 2 * EBar) = (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μBar := by
  intro EBar
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
  rw [div_pow, div_pow, mul_pow, hE_cube, rpow_one_third_cube (by positivity)]
  field_simp [hμBar.ne', hΔ.ne', hσ.ne']

/-- Horizon upper bounds for the step-decay schedule in the low drift-to-noise regime
(`thm:time_to_track`). -/
theorem totalHorizonDist_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD : 0 < D) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    (totalHorizonDist μBar L ΔBar σ D : ℝ) ≤
        33 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar)) ∧
      (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ≤
        (L / μBar) * max (Real.log (D / EBar)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) := by
  intro EBar
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hratio_eq := sigma_sq_div_muBar_sq_EBar_eq hμBar hΔ hσ
  dsimp only at hratio_eq
  have hratio_gt : 2 < σ ^ 2 / (μBar ^ 2 * EBar) := by
    have hr := ratio_gt_two_of_isLowDrift hμBar hL hΔ hσ hlow
    have hLμ : 1 ≤ L / μBar := (one_le_div hμBar).2 hμL
    rw [hratio_eq]
    have h1 : 2 * (L / μBar) < (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μBar := by
      have : (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) > 2 := hr
      rw [div_mul_eq_mul_div, one_mul, gt_iff_lt, lt_div_iff₀ hL] at this
      rw [lt_div_iff₀ hμBar]
      have hm : 2 * (L / μBar) * μBar = 2 * L := by field_simp [hμBar.ne']
      linarith
    linarith
  set K := epochCountDist μBar L ΔBar σ
  have hK_ge3 : 3 ≤ K := three_le_epochCountDist hμBar hL hΔ hσ hlow
  have hT0_le : (epochLenDist μBar L ΔBar σ D 0 : ℝ) ≤
      (2 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 +
        (1 / 2) * (σ ^ 2 / (μBar ^ 2 * EBar)) := by
    rw [epochLenDist_zero]
    set x₀ := (2 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0
    have hx₀_nn : 0 ≤ x₀ := mul_nonneg (by positivity) (le_max_right _ _)
    rcases le_or_gt x₀ 0 with hx₀_le | hx₀_gt
    · have h0 : Nat.ceil x₀ = 0 := Nat.ceil_eq_zero.2 hx₀_le
      rw [h0, Nat.cast_zero]
      linarith [show (0 : ℝ) ≤ x₀ from hx₀_nn,
        show (0 : ℝ) ≤ (1 / 2) * (σ ^ 2 / (μBar ^ 2 * EBar)) by positivity]
    · have hceil := Nat.ceil_lt_add_one hx₀_nn
      linarith [hceil, hratio_gt]
  have hlog4_gt1 : 1 < Real.log 4 := by
    have h4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).2 h4
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul h2e h2e.le (by norm_num) (Real.exp_pos 1).le
        _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
        _ = Real.exp 2 := by norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 h4
  have hTk_le : ∀ k, 1 ≤ k → (epochLenDist μBar L ΔBar σ D k : ℝ) ≤
      4 / (μBar * epochStepDist μBar L ΔBar σ k) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [epochLenDist_succ]
    have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow (j + 1)
    have hη_pos : 0 < epochStepDist μBar L ΔBar σ (j + 1) :=
      (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
    have hμη_le : μBar * epochStepDist μBar L ΔBar σ (j + 1) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbd.2.1 hμBar.le
      have h2 : μBar * (1 / (2 * L)) ≤ L * (1 / (2 * L)) :=
        mul_le_mul_of_nonneg_right hμL (by positivity)
      have h3 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
      linarith
    have hval_gt2 : 2 < Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) := by
      rw [lt_div_iff₀ (mul_pos hμBar hη_pos)]
      nlinarith
    have hceil := Nat.ceil_lt_add_one (by positivity :
      0 ≤ Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)))
    have hdiv_lt : Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) <
        2 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) :=
      div_lt_div_of_pos_right hlog4_lt2 (mul_pos hμBar hη_pos)
    have h1_lt : (1 : ℝ) < 2 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) := by
      rw [lt_div_iff₀ (mul_pos hμBar hη_pos)]
      linarith
    have h4eq : 2 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) +
        2 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) =
        4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) := by ring
    linarith [hceil, hdiv_lt, h1_lt, h4eq]
  have hsum_inv : ∑ k ∈ Finset.Ico 1 K, (1 / epochStepDist μBar L ΔBar σ k) ≤
      8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
    have hterm : ∀ k ∈ Finset.Ico 1 K,
        1 / epochStepDist μBar L ΔBar σ k ≤ 2 * L * (2 : ℝ) ^ k := by
      intro k _
      have hbd := (epochStepDist_bounds hμBar hL hΔ hσ hlow k).2.2
      have hk_pos : 0 < epochStepDist μBar L ΔBar σ k :=
        (Real.rpow_pos_of_pos (by positivity) _).trans
          (epochStepDist_bounds hμBar hL hΔ hσ hlow k).1
      rw [div_le_iff₀ hk_pos]
      have hm := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ 2 * L * (2 : ℝ) ^ k)
      have hlhs : (1 / (2 * L)) / 2 ^ k * (2 * L * (2 : ℝ) ^ k) = 1 := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hL.ne', h2k]
      linarith [hm, hlhs]
    have hsum1 : ∑ k ∈ Finset.Ico 1 K, 1 / epochStepDist μBar L ΔBar σ k ≤
        2 * L * ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      simpa only [mul_assoc] using hterm k hk
    have hgeo : ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := by
      have hsub : ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range K, (2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) (fun _ _ _ ↦ by positivity)
      have h2sum : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k + 1 = (2 : ℝ) ^ K := by
        induction K with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
      linarith
    have hpowK : (2 : ℝ) ^ K = 4 * (2 : ℝ) ^ (K - 2) := by
      have hKe : K = (K - 2) + 2 := by omega
      conv_lhs => rw [hKe, pow_add]
      ring
    have hK2 := (ceil_pow_two_bounds hμBar hL hΔ hσ hlow).2
    have h8 : 2 * L * (2 : ℝ) ^ K ≤ 8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [hpowK]
      have hL8 : 2 * L * (4 * ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
          8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
        field_simp [hL.ne']
        norm_num
      have hm := mul_lt_mul_of_pos_left hK2 (by positivity : 0 < 8 * L)
      linarith [hm, hL8]
    have hgeo_mul := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 2 * L)
    linarith [hsum1, hgeo_mul, h8]
  have hsum_tail : ∑ k ∈ Finset.Ico 1 K, (epochLenDist μBar L ΔBar σ D k : ℝ) ≤
      32 * (σ ^ 2 / (μBar ^ 2 * EBar)) := by
    have h1 : ∑ k ∈ Finset.Ico 1 K, (epochLenDist μBar L ΔBar σ D k : ℝ) ≤
        (4 / μBar) * ∑ k ∈ Finset.Ico 1 K, 1 / epochStepDist μBar L ΔBar σ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
      calc (epochLenDist μBar L ΔBar σ D k : ℝ)
          ≤ 4 / (μBar * epochStepDist μBar L ΔBar σ k) := hTk_le k hk1
        _ = (4 / μBar) * (1 / epochStepDist μBar L ΔBar σ k) := by ring
    calc ∑ k ∈ Finset.Ico 1 K, (epochLenDist μBar L ΔBar σ D k : ℝ)
        ≤ (4 / μBar) * (8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_inv (div_nonneg (by norm_num) hμBar.le))
      _ = 32 * ((σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μBar) := by ring
      _ = 32 * (σ ^ 2 / (μBar ^ 2 * EBar)) := by rw [hratio_eq]
  have hT_split : (totalHorizonDist μBar L ΔBar σ D : ℝ) =
      (epochLenDist μBar L ΔBar σ D 0 : ℝ) +
        ∑ k ∈ Finset.Ico 1 K, (epochLenDist μBar L ΔBar σ D k : ℝ) := by
    rw [totalHorizonDist_def, epochStartDist_def,
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < K)]
    push_cast
    rfl
  have hbound1 : (totalHorizonDist μBar L ΔBar σ D : ℝ) ≤
      33 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar)) := by
    have hlog_nn : 0 ≤ (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    have hE_nn : 0 ≤ σ ^ 2 / (μBar ^ 2 * EBar) := by positivity
    have h2L : (2 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 =
        2 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0) := by ring
    linarith [hT_split, hT0_le, hsum_tail, h2L]
  have hbound2 : (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ≤
      (L / μBar) * max (Real.log (D / EBar)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) := by
    have harg := mul_mul_div_le_div_asymp hμBar hL hΔ hσ hD.le hlow
    have hlog_le : Real.log (μBar * L * D / σ ^ 2) ≤ Real.log (D / EBar) :=
      Real.log_le_log (by positivity) harg
    have hmax : max (Real.log (μBar * L * D / σ ^ 2)) 0 ≤ max (Real.log (D / EBar)) 0 :=
      max_le_max hlog_le le_rfl
    have hm := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ L / μBar)
    linarith
  exact ⟨hbound1, hbound2⟩

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ Real.exp (-u * (n : ℝ)) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u) h1 n
  rwa [← Real.exp_nat_mul, mul_comm (n : ℝ) (-u)] at hpow

private lemma epoch_zero_init_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD : 0 < D) :
    (1 - μBar * epochStepDist μBar L ΔBar σ 0) ^ (epochLenDist μBar L ΔBar σ D 0) * D ≤
      epochTrackBoundDist μBar L ΔBar σ 0 := by
  have hη₀ : epochStepDist μBar L ΔBar σ 0 = 1 / (2 * L) := rfl
  have hμ_η : μBar * epochStepDist μBar L ΔBar σ 0 ≤ 1 / 2 := by
    rw [hη₀]
    have h1 : μBar * (1 / (2 * L)) ≤ L * (1 / (2 * L)) :=
      mul_le_mul_of_nonneg_right hμL (by positivity)
    have h2 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hE₀_ge : σ ^ 2 / (μBar * L) ≤ epochTrackBoundDist μBar L ΔBar σ 0 := by
    rw [epochTrackBoundDist_def, hη₀]
    have h1 : (2 / μBar) * ((1 / (2 * L)) * σ ^ 2) = σ ^ 2 / (μBar * L) := by
      field_simp [hμBar.ne', hL.ne']
    have hnn : 0 ≤ ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by
      positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 / μBar) hnn]
  have hT₀_decay :
      (1 - μBar * epochStepDist μBar L ΔBar σ 0) ^ (epochLenDist μBar L ΔBar σ D 0) * D ≤
        σ ^ 2 / (μBar * L) := by
    by_cases hD_le : D ≤ σ ^ 2 / (μBar * L)
    · have harg_le : μBar * L * D / σ ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hσ)]
        have hm := mul_le_mul_of_nonneg_left hD_le (mul_pos hμBar hL).le
        have heq : μBar * L * (σ ^ 2 / (μBar * L)) = σ ^ 2 := by
          field_simp [hμBar.ne', hL.ne']
        linarith
      have hlog_le : Real.log (μBar * L * D / σ ^ 2) ≤ 0 :=
        Real.log_nonpos (by positivity) harg_le
      have hmax0 : max (Real.log (μBar * L * D / σ ^ 2)) 0 = 0 := max_eq_right hlog_le
      have hT0 : epochLenDist μBar L ΔBar σ D 0 = 0 := by
        rw [epochLenDist_zero, hmax0, mul_zero, Nat.ceil_zero]
      rw [hT0, pow_zero, one_mul]
      exact hD_le
    · have hD_gt : σ ^ 2 / (μBar * L) < D := not_le.1 hD_le
      have harg_gt : 1 < μBar * L * D / σ ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hσ)]
        have hm := mul_lt_mul_of_pos_left hD_gt (mul_pos hμBar hL)
        have heq : μBar * L * (σ ^ 2 / (μBar * L)) = σ ^ 2 := by
          field_simp [hμBar.ne', hL.ne']
        linarith
      have hlog_pos : 0 < Real.log (μBar * L * D / σ ^ 2) := Real.log_pos harg_gt
      have hceil : (2 * L / μBar) * Real.log (μBar * L * D / σ ^ 2) ≤
          (epochLenDist μBar L ΔBar σ D 0 : ℝ) := by
        rw [epochLenDist_zero, max_eq_left hlog_pos.le]
        exact Nat.le_ceil _
      have hexp_pow := one_sub_pow_le_exp_neg
        (by linarith : μBar * epochStepDist μBar L ΔBar σ 0 ≤ 1)
        (epochLenDist μBar L ΔBar σ D 0)
      have hmul_le : Real.log (μBar * L * D / σ ^ 2) ≤
          μBar * epochStepDist μBar L ΔBar σ 0 * (epochLenDist μBar L ΔBar σ D 0 : ℝ) := by
        rw [hη₀]
        have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ μBar * (1 / (2 * L)))
        have heq : μBar * (1 / (2 * L)) * ((2 * L / μBar) * Real.log (μBar * L * D / σ ^ 2)) =
            Real.log (μBar * L * D / σ ^ 2) := by field_simp [hμBar.ne', hL.ne']
        linarith
      have hexp_le : Real.exp (-(μBar * epochStepDist μBar L ΔBar σ 0) *
          (epochLenDist μBar L ΔBar σ D 0 : ℝ)) ≤ σ ^ 2 / (μBar * L * D) := by
        have hneg : -(μBar * epochStepDist μBar L ΔBar σ 0) *
            (epochLenDist μBar L ΔBar σ D 0 : ℝ) ≤ -Real.log (μBar * L * D / σ ^ 2) := by
          linarith
        calc Real.exp (-(μBar * epochStepDist μBar L ΔBar σ 0) *
              (epochLenDist μBar L ΔBar σ D 0 : ℝ))
            ≤ Real.exp (-Real.log (μBar * L * D / σ ^ 2)) := Real.exp_le_exp.2 hneg
          _ = (Real.exp (Real.log (μBar * L * D / σ ^ 2)))⁻¹ := Real.exp_neg _
          _ = (μBar * L * D / σ ^ 2)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = σ ^ 2 / (μBar * L * D) := by rw [inv_div]
      calc (1 - μBar * epochStepDist μBar L ΔBar σ 0) ^ (epochLenDist μBar L ΔBar σ D 0) * D
          ≤ (σ ^ 2 / (μBar * L * D)) * D :=
            mul_le_mul_of_nonneg_right (hexp_pow.trans hexp_le) hD.le
        _ = σ ^ 2 / (μBar * L) := by field_simp [hD.ne']
  exact hT₀_decay.trans hE₀_ge

private lemma epoch_succ_decay_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) (hk : 1 ≤ k) :
    (1 - μBar * epochStepDist μBar L ΔBar σ k) ^ (epochLenDist μBar L ΔBar σ D k) ≤ 1 / 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow (j + 1)
  have hη_pos : 0 < epochStepDist μBar L ΔBar σ (j + 1) :=
    (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
  have hμη_le : μBar * epochStepDist μBar L ΔBar σ (j + 1) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbd.2.1 hμBar.le
    have h2 : μBar * (1 / (2 * L)) ≤ L * (1 / (2 * L)) :=
      mul_le_mul_of_nonneg_right hμL (by positivity)
    have h3 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    linarith
  have hexp_pow := one_sub_pow_le_exp_neg
    (by linarith : μBar * epochStepDist μBar L ΔBar σ (j + 1) ≤ 1)
    (epochLenDist μBar L ΔBar σ D (j + 1))
  have hceil : Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) ≤
      (epochLenDist μBar L ΔBar σ D (j + 1) : ℝ) := by
    rw [epochLenDist_succ]
    exact Nat.le_ceil _
  have hmul_ge : Real.log 4 ≤
      μBar * epochStepDist μBar L ΔBar σ (j + 1) *
        (epochLenDist μBar L ΔBar σ D (j + 1) : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hceil (mul_pos hμBar hη_pos).le
    have heq : μBar * epochStepDist μBar L ΔBar σ (j + 1) *
        (Real.log 4 / (μBar * epochStepDist μBar L ΔBar σ (j + 1))) = Real.log 4 := by
      field_simp [hμBar.ne', hη_pos.ne']
    linarith
  have hexp_le : Real.exp (-(μBar * epochStepDist μBar L ΔBar σ (j + 1)) *
      (epochLenDist μBar L ΔBar σ D (j + 1) : ℝ)) ≤ 1 / 4 := by
    have hneg : -(μBar * epochStepDist μBar L ΔBar σ (j + 1)) *
        (epochLenDist μBar L ΔBar σ D (j + 1) : ℝ) ≤ -Real.log 4 := by linarith
    calc Real.exp (-(μBar * epochStepDist μBar L ΔBar σ (j + 1)) *
          (epochLenDist μBar L ΔBar σ D (j + 1) : ℝ))
        ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 hneg
      _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
      _ = 1 / 4 := by rw [Real.exp_log (by norm_num), one_div]
  exact hexp_pow.trans hexp_le

private lemma epochTrackBoundDist_prev_le {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) :
    epochTrackBoundDist μBar L ΔBar σ k ≤ 2 * epochTrackBoundDist μBar L ΔBar σ (k + 1) := by
  have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow k
  have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hη_le : epochStepDist μBar L ΔBar σ k ≤ 2 * epochStepDist μBar L ΔBar σ (k + 1) := by
    rw [epochStepDist_succ]
    linarith
  simp only [epochTrackBoundDist_def]
  have hnn : 0 ≤ ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by
    positivity
  have h1 : epochStepDist μBar L ΔBar σ k * σ ^ 2 ≤
      2 * (epochStepDist μBar L ΔBar σ (k + 1) * σ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hη_le (sq_nonneg σ)]
  have h2 : epochStepDist μBar L ΔBar σ k * σ ^ 2 +
        ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) ≤
      2 * (epochStepDist μBar L ΔBar σ (k + 1) * σ ^ 2 +
        ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2)) := by
    linarith
  have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / μBar)
  linarith

/-- Inductive per-epoch expected distance bound: for all `1 ≤ k ≤ epochCountDist`,
`𝔼[‖x (epochStartDist k) - xBar (epochStartDist k)‖^2] ≤ 2 * epochTrackBoundDist (k - 1)`. -/
theorem integral_sub_eqPoint_epochStartDist_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hD_pos : 0 < D) (hD0 : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDist (μ - γ) L ΔBar σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ epochCountDist (μ - γ) L ΔBar σ) :
    ∫ ω, ‖x (epochStartDist (μ - γ) L ΔBar σ D k) ω -
        xBar (epochStartDist (μ - γ) L ΔBar σ D k) ω‖ ^ 2 ∂P ≤
      2 * epochTrackBoundDist (μ - γ) L ΔBar σ (k - 1) := by
  set μBar := μ - γ
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ := hmom.pos_drift
  have hσ := hmom.pos_noise
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at hu
    exact zero_ne_one hu
  obtain ⟨ω₀⟩ := hΩ_ne
  have hL_pos : 0 < L := (hf ω₀ 0 0).pos_L
  have hμL : μBar ≤ L := by
    have := (hf ω₀ 0 0).mu_le_L
    simp only [μBar]
    linarith
  have hrun_psg : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω) := fun ω ↦ (hrun ω).isPSGRun
  have hepoch_step : ∀ j < epochCountDist μBar L ΔBar σ,
      ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D (j + 1)) ω -
          xBar (epochStartDist μBar L ΔBar σ D (j + 1)) ω‖ ^ 2 ∂P ≤
        (1 - μBar * epochStepDist μBar L ΔBar σ j) ^ (epochLenDist μBar L ΔBar σ D j) *
          ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D j) ω -
            xBar (epochStartDist μBar L ΔBar σ D j) ω‖ ^ 2 ∂P +
          epochTrackBoundDist μBar L ΔBar σ j := by
    intro j hj
    have hbd := epochStepDist_bounds hμBar_pos hL_pos hΔ hσ hlow j
    have hη_pos : 0 < epochStepDist μBar L ΔBar σ j :=
      (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
    have hshift := expected_distance_shift
      (t₀ := epochStartDist μBar L ΔBar σ D j) (m := epochLenDist μBar L ΔBar σ D j)
      hf hr hγ0 hγμ hγ hxBar hrun_psg hsf hz_eq hmom hη_pos hbd.2.1
      (fun s hs ↦ (hrun ω₀).step_eq hj (Nat.le_add_right _ s) (by
        rw [epochStartDist_succ]; exact Nat.add_lt_add_left hs _))
    rw [← epochStartDist_succ] at hshift
    have hobj_le :
        2 * (epochStepDist μBar L ΔBar σ j * σ ^ 2 / μBar +
            (ΔBar / (μBar * epochStepDist μBar L ΔBar σ j)) ^ 2) ≤
          epochTrackBoundDist μBar L ΔBar σ j := by
      rw [epochTrackBoundDist_def]
      have hdiv_le : ΔBar ^ 2 / (μBar * epochStepDist μBar L ΔBar σ j ^ 2) ≤
          ΔBar ^ 2 / (μBar * ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by
        refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        have hsq : ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2 ≤
            epochStepDist μBar L ΔBar σ j ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbd.1.le 2
        exact mul_le_mul_of_nonneg_left hsq hμBar_pos.le
      have heq1 : 2 * (epochStepDist μBar L ΔBar σ j * σ ^ 2 / μBar +
            (ΔBar / (μBar * epochStepDist μBar L ΔBar σ j)) ^ 2) =
          (2 / μBar) * (epochStepDist μBar L ΔBar σ j * σ ^ 2 +
            ΔBar ^ 2 / (μBar * epochStepDist μBar L ΔBar σ j ^ 2)) := by
        field_simp [hμBar_pos.ne', hη_pos.ne']
      rw [heq1]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv_le) (by positivity)
    linarith
  induction k, hk1 using Nat.le_induction with
  | base =>
      have hK_pos : 0 < epochCountDist μBar L ΔBar σ :=
        Nat.lt_of_lt_of_le (by norm_num) (three_le_epochCountDist hμBar_pos hL_pos hΔ hσ hlow)
      have hs0 := hepoch_step 0 hK_pos
      simp only [Nat.zero_add, epochStartDist_zero, Nat.sub_self] at hs0 ⊢
      have hE0_int : ∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P ≤ D := by
        have hmono := integral_mono
          (integrable_sub_eqPoint_sq hf hr hγ0 hγμ hγ hxBar hrun_psg hsf hz_eq hmom 0)
          (integrable_const D) hD0
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
        exact hmono
      have h1_nn : 0 ≤ 1 - μBar * epochStepDist μBar L ΔBar σ 0 := by
        have hbd := (epochStepDist_bounds hμBar_pos hL_pos hΔ hσ hlow 0).2.1
        have h1 : μBar * epochStepDist μBar L ΔBar σ 0 ≤ L * (1 / (2 * L)) :=
          mul_le_mul hμL hbd (by rw [epochStepDist_zero]; positivity) hL_pos.le
        have h2 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL_pos.ne']
        linarith
      have hpow_le := mul_le_mul_of_nonneg_left hE0_int
        (pow_nonneg h1_nn (epochLenDist μBar L ΔBar σ D 0))
      have hinit := epoch_zero_init_le hμBar_pos hL_pos hμL hΔ hσ hD_pos
      linarith
  | succ k hk ih =>
      have hkK' : k ≤ epochCountDist μBar L ΔBar σ := Nat.le_of_succ_le hkK
      have ihk := ih hkK'
      have hs := hepoch_step k hkK
      have hdec := epoch_succ_decay_le (D := D) hμBar_pos hL_pos hμL hΔ hσ hlow k hk
      have hint_nn : 0 ≤ ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D k) ω -
          xBar (epochStartDist μBar L ΔBar σ D k) ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hmul1 : (1 - μBar * epochStepDist μBar L ΔBar σ k) ^ (epochLenDist μBar L ΔBar σ D k) *
          ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D k) ω -
            xBar (epochStartDist μBar L ΔBar σ D k) ω‖ ^ 2 ∂P ≤
          (1 / 4) * (2 * epochTrackBoundDist μBar L ΔBar σ (k - 1)) := by
        calc (1 - μBar * epochStepDist μBar L ΔBar σ k) ^ (epochLenDist μBar L ΔBar σ D k) *
              ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D k) ω -
                xBar (epochStartDist μBar L ΔBar σ D k) ω‖ ^ 2 ∂P
            ≤ (1 / 4) * ∫ ω, ‖x (epochStartDist μBar L ΔBar σ D k) ω -
                xBar (epochStartDist μBar L ΔBar σ D k) ω‖ ^ 2 ∂P :=
              mul_le_mul_of_nonneg_right hdec hint_nn
          _ ≤ (1 / 4) * (2 * epochTrackBoundDist μBar L ΔBar σ (k - 1)) :=
              mul_le_mul_of_nonneg_left ihk (by norm_num)
      have hprev := epochTrackBoundDist_prev_le hμBar_pos hL_pos hΔ hσ hlow (k - 1)
      rw [show (k - 1) + 1 = k by omega] at hprev
      simp only [Nat.add_sub_cancel]
      linarith

private lemma epochTrackBoundDist_last_le {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    epochTrackBoundDist μBar L ΔBar σ (epochCountDist μBar L ΔBar σ - 1) ≤
      (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3) := by
  set K := epochCountDist μBar L ΔBar σ
  set ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  have hηStar_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have h54 := (asympDistObj_at_opt_eq hμBar hΔ hσ).2
  have hobj_eq : 2 * asympDistObj μBar ΔBar σ ηStar =
      (2 / μBar) * (ηStar * σ ^ 2 + ΔBar ^ 2 / (μBar * ηStar ^ 2)) := by
    rw [asympDistObj_def]
    field_simp [hμBar.ne', hηStar_pos.ne']
  have hsplit : epochTrackBoundDist μBar L ΔBar σ (K - 1) =
      (2 * σ ^ 2 / μBar) * (epochStepDist μBar L ΔBar σ (K - 1) - ηStar) +
        (54 : ℝ) ^ ((1 : ℝ) / 3) * EBar := by
    rw [← h54, hobj_eq, epochTrackBoundDist_def]
    ring
  have hdecay := epochStepDist_sub_eq μBar L ΔBar σ (K - 1)
  dsimp only at hdecay
  have hrem_le : (2 * σ ^ 2 / μBar) * (epochStepDist μBar L ΔBar σ (K - 1) - ηStar) ≤ EBar := by
    rw [hdecay]
    have h1 : 1 / (2 * L) - ηStar ≤ 1 / (2 * L) := sub_le_self _ hηStar_pos.le
    have h2 : (1 / (2 * L) - ηStar) / 2 ^ (K - 1) ≤ (1 / (2 * L)) / 2 ^ (K - 1) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hK1 := (ceil_pow_two_bounds hμBar hL hΔ hσ hlow).1
    have hK1' : (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) ≤ 2 ^ (K - 1) := hK1
    have h3 : (1 / (2 * L)) / 2 ^ (K - 1) ≤
        (1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hK1'
    have h4 : (2 * σ ^ 2 / μBar) *
        ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) = EBar := by
      have h_eq : (2 * σ ^ 2 / μBar) *
          ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
          σ ^ 2 / (μBar * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) := by
        field_simp [hμBar.ne', hL.ne']
      rw [h_eq]
      have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
        simp only [EBar]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
      rw [div_pow, mul_pow, rpow_one_third_cube (by positivity), hE_cube]
      field_simp [hμBar.ne', hΔ.ne', hσ.ne']
    have hm := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 2 * σ ^ 2 / μBar)
    linarith
  linarith [hsplit, hrem_le]

/-- **Time to track in expectation (`thm:time_to_track`)**: in the low drift-to-noise regime
`ΔBar / σ < √(μBar / (16 * L^3))` with positive initial squared-distance bound
`D ≥ ‖x 0 - xBar 0‖^2`, running PSG along the geometric step-decay epoch schedule achieves
`𝔼[‖x T - xBar T‖^2] ≤ 2 * (1 + 54^(1/3)) * EBar` at horizon `T = totalHorizonDist` bounded by
`33 * ((L / μBar) * max(log(μBar * L * D / σ^2), 0) + σ^2 / (μBar^2 * EBar))`.
-/
theorem time_to_track_exp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hD_pos : 0 < D) (hD0 : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDist (μ - γ) L ΔBar σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω)) :
    let μBar := μ - γ
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    let T := totalHorizonDist μBar L ΔBar σ D
    (T : ℝ) ≤
        33 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar)) ∧
      (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ≤
        (L / μBar) * max (Real.log (D / EBar)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ∧
      ∫ ω, ‖x T ω - xBar T ω‖ ^ 2 ∂P ≤ 2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * EBar := by
  intro μBar EBar T
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ := hmom.pos_drift
  have hσ := hmom.pos_noise
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at hu
    exact zero_ne_one hu
  obtain ⟨ω₀⟩ := hΩ_ne
  have hL_pos : 0 < L := (hf ω₀ 0 0).pos_L
  have hμL : μBar ≤ L := by
    have := (hf ω₀ 0 0).mu_le_L
    simp only [μBar]
    linarith
  obtain ⟨hT1, hT2⟩ := totalHorizonDist_le hμBar_pos hL_pos hμL hΔ hσ hD_pos hlow
  have hK1 : 1 ≤ epochCountDist μBar L ΔBar σ :=
    le_trans (by norm_num) (three_le_epochCountDist hμBar_pos hL_pos hΔ hσ hlow)
  have htrack := integral_sub_eqPoint_epochStartDist_sq_le hf hr hγ0 hγμ hγ hxBar hsf hz_eq hmom
    hlow hD_pos hD0 hrun hK1 le_rfl
  have hlast := epochTrackBoundDist_last_le hμBar_pos hL_pos hΔ hσ hlow
  refine ⟨hT1, hT2, ?_⟩
  dsimp only [T]
  rw [totalHorizonDist_def]
  linarith [htrack, hlast]

end StepDecaySchedule

end Papers.arxiv_2108_07356
