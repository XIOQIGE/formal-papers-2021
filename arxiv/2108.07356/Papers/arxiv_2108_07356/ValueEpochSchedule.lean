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

public import Papers.arxiv_2108_07356.ValueTracking
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Step-Decay Value Tracking Schedule in Expectation (`arxiv-2108.07356`)

Geometrically decaying epoch step-size schedule, horizon bounds, and time-to-track bound in
expectation for the equilibrium value (`thm:time_to_track_gap_exp` & Appendix B.2) for
Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under
Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `epochCountGap`, `epochStepGap`, `epochLenGap`, `epochStartGap`, `totalHorizonGap`,
  `epochScheduleGap`: geometrically decaying step-size epoch schedule and horizon for averaged PSG.
* `IsEpochAvgPSGRunGap`, `epochTrackBoundGap`, `totalHorizonGap_le`,
  `integral_gap_epochStartGap_le`, `time_to_track_gap_exp` (`thm:time_to_track_gap_exp`):
  horizon estimates and expected equilibrium-value time-to-track guarantee.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 6.3 (`thm:time_to_track_gap_exp`) and Appendix B.2 (`pf:gap_schedul`):
  `epochCountGap`, `epochStepGap`, `epochLenGap`, `epochStartGap`, `totalHorizonGap`,
  `epochScheduleGap`, `IsEpochAvgPSGRunGap`, `epochTrackBoundGap`, `totalHorizonGap_le`,
  `integral_gap_epochStartGap_le`, and `time_to_track_gap_exp`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Step-Decay Schedule and Time to Track in Expectation (`thm:time_to_track_gap_exp`) -/

section StepDecayScheduleGap

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

private lemma gHat_cube {μHat ΔBar σ : ℝ} (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    (μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 =
      μHat ^ 3 * (ΔBar * σ ^ 2 / μHat ^ 2) ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast ((ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_mul (by positivity)]; norm_num

/-- Number of epochs `K = 1 + ⌈log₂((1 / L) * (σ^2 * μHat / ΔBar^2)^(1/3))⌉` for the
step-decay value-tracking schedule. -/
def epochCountGap (μHat L ΔBar σ : ℝ) : ℕ :=
  1 + Nat.ceil (Real.logb 2 ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)))

/-- Unfolding identity for `epochCountGap`. -/
theorem epochCountGap_def (μHat L ΔBar σ : ℝ) : epochCountGap μHat L ΔBar σ =
    1 + Nat.ceil (Real.logb 2 ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) := rfl

/-- Step size `η_k` in epoch `k`: `η_0 = 1 / (2 * L)` and `η_{k+1} = (η_k + ηHatStar) / 2`. -/
def epochStepGap (μHat L ΔBar σ : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 * L)
  | k + 1 => (epochStepGap μHat L ΔBar σ k + (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) / 2

/-- Initial epoch step size `epochStepGap ... 0 = 1 / (2 * L)`. -/
@[simp, grind =] theorem epochStepGap_zero (μHat L ΔBar σ : ℝ) :
    epochStepGap μHat L ΔBar σ 0 = 1 / (2 * L) := rfl

/-- Recurrence for `epochStepGap`. -/
theorem epochStepGap_succ (μHat L ΔBar σ : ℝ) (k : ℕ) : epochStepGap μHat L ΔBar σ (k + 1) =
    (epochStepGap μHat L ΔBar σ k + (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) / 2 := rfl

/-- Exact geometric decay `η_k - ηHatStar = (1 / (2 * L) - ηHatStar) / 2^k`. -/
theorem epochStepGap_sub_eq (μHat L ΔBar σ : ℝ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
    epochStepGap μHat L ΔBar σ k - ηStar = (1 / (2 * L) - ηStar) / 2 ^ k := by
  intro ηStar; induction k with
  | zero => simp
  | succ k ih =>
      rw [epochStepGap_succ, pow_succ, show epochStepGap μHat L ΔBar σ k =
        ηStar + (1 / (2 * L) - ηStar) / 2 ^ k by linarith]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      dsimp only [ηStar] at *; field_simp [h2k]; ring

/-- Length `T_k` of epoch `k`: `T_0 = ⌈(4L/μHat) max(log(L D / σ^2), 0)⌉`,
`T_{k+1} = ⌈2 log 12 / (μHat * η_{k+1})⌉`. -/
def epochLenGap (μHat L ΔBar σ D : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil ((4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0)
  | k + 1 => Nat.ceil (2 * Real.log 12 / (μHat * epochStepGap μHat L ΔBar σ (k + 1)))

/-- Unfolding identity for `epochLenGap` at `k = 0`. -/
theorem epochLenGap_zero (μHat L ΔBar σ D : ℝ) : epochLenGap μHat L ΔBar σ D 0 =
    Nat.ceil ((4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0) := rfl

/-- Unfolding identity for `epochLenGap` at `k + 1`. -/
theorem epochLenGap_succ (μHat L ΔBar σ D : ℝ) (k : ℕ) : epochLenGap μHat L ΔBar σ D (k + 1) =
    Nat.ceil (2 * Real.log 12 / (μHat * epochStepGap μHat L ΔBar σ (k + 1))) := rfl

/-- Starting iteration index `t_k = ∑ j ∈ Finset.range k, T_j`. -/
def epochStartGap (μHat L ΔBar σ D : ℝ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, epochLenGap μHat L ΔBar σ D j

/-- Unfolding identity for `epochStartGap`. -/
theorem epochStartGap_def (μHat L ΔBar σ D : ℝ) (k : ℕ) :
    epochStartGap μHat L ΔBar σ D k = ∑ j ∈ Finset.range k, epochLenGap μHat L ΔBar σ D j := rfl

/-- At `k = 0`, `epochStartGap μHat L ΔBar σ D 0 = 0`. -/
@[simp, grind =] theorem epochStartGap_zero (μHat L ΔBar σ D : ℝ) :
    epochStartGap μHat L ΔBar σ D 0 = 0 := by simp [epochStartGap_def]

/-- Inductive recurrence `epochStartGap ... (k + 1) = epochStartGap ... k + epochLenGap ... k`. -/
theorem epochStartGap_succ (μHat L ΔBar σ D : ℝ) (k : ℕ) : epochStartGap μHat L ΔBar σ D (k + 1) =
    epochStartGap μHat L ΔBar σ D k + epochLenGap μHat L ΔBar σ D k := by
  simp [epochStartGap_def, Finset.sum_range_succ]

/-- Monotonicity of `epochStartGap` in `k`. -/
theorem epochStartGap_mono (μHat L ΔBar σ D : ℝ) : Monotone (epochStartGap μHat L ΔBar σ D) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Total horizon `T = epochStartGap μHat L ΔBar σ D (epochCountGap μHat L ΔBar σ)`. -/
def totalHorizonGap (μHat L ΔBar σ D : ℝ) : ℕ :=
  epochStartGap μHat L ΔBar σ D (epochCountGap μHat L ΔBar σ)

/-- Unfolding identity for `totalHorizonGap`. -/
theorem totalHorizonGap_def (μHat L ΔBar σ D : ℝ) : totalHorizonGap μHat L ΔBar σ D =
    epochStartGap μHat L ΔBar σ D (epochCountGap μHat L ΔBar σ) := rfl

/-- Piecewise-constant epoch step-size schedule equal to `epochStepGap ... k` on
`[epochStartGap ... k, epochStartGap ... (k + 1))` for `k < epochCountGap`. -/
def epochScheduleGap (μHat L ΔBar σ D : ℝ) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ k < epochCountGap μHat L ΔBar σ,
      epochStartGap μHat L ΔBar σ D k ≤ t ∧ t < epochStartGap μHat L ΔBar σ D (k + 1)
    then epochStepGap μHat L ΔBar σ h.choose else 1 / (2 * L)

/-- On every epoch interval `[epochStartGap ... k, epochStartGap ... (k + 1))` with
`k < epochCountGap`, `epochScheduleGap` equals `epochStepGap ... k`. -/
theorem epochScheduleGap_eq (μHat L ΔBar σ D : ℝ) {k t : ℕ}
    (hk : k < epochCountGap μHat L ΔBar σ) (ht_lo : epochStartGap μHat L ΔBar σ D k ≤ t)
    (ht_hi : t < epochStartGap μHat L ΔBar σ D (k + 1)) :
    epochScheduleGap μHat L ΔBar σ D t = epochStepGap μHat L ΔBar σ k := by
  classical
  have hex : ∃ j < epochCountGap μHat L ΔBar σ,
      epochStartGap μHat L ΔBar σ D j ≤ t ∧ t < epochStartGap μHat L ΔBar σ D (j + 1) :=
    ⟨k, hk, ht_lo, ht_hi⟩
  simp only [epochScheduleGap, hex, ↓reduceDIte]
  obtain ⟨_, hj_lo, hj_hi⟩ := hex.choose_spec
  suffices hEq : hex.choose = k by rw [hEq]
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := epochStartGap_mono μHat L ΔBar σ D (Nat.add_one_le_of_lt hlt); omega
  · have := epochStartGap_mono μHat L ΔBar σ D (Nat.add_one_le_of_lt hgt); omega

private lemma epochStepGap_bounds {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
    ηStar < epochStepGap μHat L ΔBar σ k ∧ epochStepGap μHat L ΔBar σ k ≤ 1 / (2 * L) ∧
      (1 / (2 * L)) / 2 ^ k ≤ epochStepGap μHat L ΔBar σ k := by
  intro ηStar
  have hηStar_lt : ηStar < 1 / (2 * L) := (isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow
  induction k with
  | zero => simp only [epochStepGap_zero, pow_zero, div_one]; exact ⟨hηStar_lt, le_rfl, le_rfl⟩
  | succ k ih =>
      rw [epochStepGap_succ, pow_succ 2 k]
      have hdiv : 1 / (2 * L) / (2 ^ k * 2) = (1 / (2 * L) / 2 ^ k) / 2 := by ring
      have hηStar_nn : 0 ≤ ηStar := by positivity
      dsimp only [ηStar] at *
      exact ⟨by linarith [ih.1], by linarith [ih.2.1, hηStar_lt], by linarith [ih.2.2, hdiv]⟩

/-- Positivity of `epochScheduleGap` in the low drift-to-noise regime. -/
theorem epochScheduleGap_pos {μHat L ΔBar σ D : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (t : ℕ) :
    0 < epochScheduleGap μHat L ΔBar σ D t := by
  classical
  dsimp only [epochScheduleGap]; split_ifs with h
  · exact (Real.rpow_pos_of_pos (by positivity) _).trans
      (epochStepGap_bounds hμHat hL hΔ hσ hlow h.choose).1
  · positivity

/-- Epoch-wise restarted averaged PSG (`IsAvgPSGRun`) trajectory: for each epoch
`k < epochCountGap`, `(gEpoch k, xEpoch k, xhatEpoch k)` satisfies `IsAvgPSGRun` with constant
epoch step size `epochStepGap ... k`, starting from `X k` and outputting `X (k + 1)`. -/
def IsEpochAvgPSGRunGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μHat μ L ΔBar σ D : ℝ) (r₀ : H → EReal) (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H) (X : ℕ → H) :
    Prop := ∀ k < epochCountGap μHat L ΔBar σ,
  IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ epochStepGap μHat L ΔBar σ k)
    (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
  xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (epochLenGap μHat L ΔBar σ D k)

/-- Unfolding identity for `IsEpochAvgPSGRunGap`. -/
theorem isEpochAvgPSGRunGap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μHat μ L ΔBar σ D : ℝ) (r₀ : H → EReal) (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H) (X : ℕ → H) :
    IsEpochAvgPSGRunGap μHat μ L ΔBar σ D r₀ gEpoch xEpoch xhatEpoch X =
      (∀ k < epochCountGap μHat L ΔBar σ,
        IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ epochStepGap μHat L ΔBar σ k)
          (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
        xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (epochLenGap μHat L ΔBar σ D k)) := rfl

/-- Logical characterization of `IsEpochAvgPSGRunGap`. -/
@[simp, grind =] theorem isEpochAvgPSGRunGap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μHat μ L ΔBar σ D : ℝ} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H} :
    IsEpochAvgPSGRunGap μHat μ L ΔBar σ D r₀ gEpoch xEpoch xhatEpoch X ↔
      ∀ k < epochCountGap μHat L ΔBar σ,
        IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ epochStepGap μHat L ΔBar σ k)
          (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
        xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (epochLenGap μHat L ΔBar σ D k) := Iff.rfl

/-- Underlying `IsAvgPSGRun` on epoch `k`. -/
theorem IsEpochAvgPSGRunGap.isAvgPSGRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μHat μ L ΔBar σ D : ℝ} {r₀ : H → EReal} {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGap μHat μ L ΔBar σ D r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) : IsAvgPSGRun μHat μ (fun _ ↦ r₀)
      (fun _ ↦ epochStepGap μHat L ΔBar σ k) (gEpoch k) (xEpoch k) (xhatEpoch k) := (h k hk).1

/-- Epoch initial condition `xEpoch k 0 = X k`. -/
theorem IsEpochAvgPSGRunGap.xEpoch_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μHat μ L ΔBar σ D : ℝ} {r₀ : H → EReal} {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGap μHat μ L ΔBar σ D r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) : xEpoch k 0 = X k := (h k hk).2.1

/-- Epoch output transition `X (k + 1) = xhatEpoch k (epochLenGap ... k)`. -/
theorem IsEpochAvgPSGRunGap.X_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μHat μ L ΔBar σ D : ℝ} {r₀ : H → EReal} {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGap μHat μ L ΔBar σ D r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) :
    X (k + 1) = xhatEpoch k (epochLenGap μHat L ΔBar σ D k) := (h k hk).2.2

/-- Per-epoch tracking-error ceiling `Ĝ_k = η_k * σ^2 + 8 * ΔBar^2 / (μHat * ηHatStar^2)`. -/
def epochTrackBoundGap (μHat L ΔBar σ : ℝ) (k : ℕ) : ℝ := epochStepGap μHat L ΔBar σ k * σ ^ 2 +
  8 * ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2)

/-- Unfolding identity for `epochTrackBoundGap`. -/
theorem epochTrackBoundGap_def (μHat L ΔBar σ : ℝ) (k : ℕ) : epochTrackBoundGap μHat L ΔBar σ k =
    epochStepGap μHat L ΔBar σ k * σ ^ 2 +
      8 * ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := rfl

private lemma ratio_gt_two_gap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    2 < (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
  have h2c : 1 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]; norm_num
  have hprod : (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) *
      (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, rpow_one_third_cube (by positivity), rpow_one_third_cube (by positivity),
      rpow_one_third_cube (by norm_num)]; field_simp [hμHat.ne', hΔ.ne', hσ.ne']
  have hm := mul_lt_mul_of_pos_right ((isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow)
    (Real.rpow_pos_of_pos (by positivity : 0 < σ ^ 2 * μHat / ΔBar ^ 2) ((1 : ℝ) / 3))
  rw [hprod] at hm
  linarith [h2c, mul_lt_mul_of_pos_left hm two_pos,
    show 2 * ((1 / (2 * L)) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) by ring]

/-- In the low drift-to-noise regime, at least `3` epochs are used (`3 ≤ epochCountGap`). -/
theorem three_le_epochCountGap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    3 ≤ epochCountGap μHat L ΔBar σ := by
  rw [epochCountGap_def]; set r : ℝ := (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
  have hlog : 1 < Real.logb 2 r := (Real.logb_self_eq_one (by norm_num)).symm.trans_lt
    (Real.logb_lt_logb (by norm_num) (by norm_num) (ratio_gt_two_gap hμHat hL hΔ hσ hlow))
  have hceil : 2 ≤ Nat.ceil (Real.logb 2 r) := by
    by_contra! hlt
    have : (Nat.ceil (Real.logb 2 r) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith [Nat.le_ceil (Real.logb 2 r)]
  omega

private lemma ceil_pow_two_bounds_gap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let K := epochCountGap μHat L ΔBar σ
    let r := (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
    r ≤ (2 : ℝ) ^ (K - 1) ∧ (2 : ℝ) ^ (K - 2) < r := by
  intro K r; have hr_gt2 := ratio_gt_two_gap hμHat hL hΔ hσ hlow
  have hr_pos : 0 < r := by linarith
  have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
  have hceil_eq : K - 1 = Nat.ceil (Real.logb 2 r) := by dsimp only [K, r, epochCountGap_def]; omega
  refine ⟨by
      rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hr_pos, hceil_eq]
      exact Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (Real.logb_pos (b := 2) (x := r) (by norm_num) (by linarith)).le
  rw [← hceil_eq, show K - 1 = (K - 2) + 1 by omega, Nat.cast_add, Nat.cast_one] at hlt
  rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt (by norm_num) hr_pos]; linarith

private lemma mul_div_le_div_gap {μHat L ΔBar σ D : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hD : 0 ≤ D) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    L * D / σ ^ 2 ≤ D / GHat := by
  intro GHat; have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  have hlt3 : 2 * ΔBar ^ 2 / (μHat * σ ^ 2) < 1 / (8 * L ^ 3) := by
    have hp := pow_lt_pow_left₀ ((isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow)
      (by positivity) (by norm_num : 3 ≠ 0)
    rw [rpow_one_third_cube (by positivity)] at hp; exact hp.trans_eq (by ring)
  have hprod_lt : L * GHat < σ ^ 2 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1
    rw [mul_pow, gHat_cube hμHat hΔ hσ]
    have hdiv : 2 * ΔBar ^ 2 < μHat * σ ^ 2 / (8 * L ^ 3) := by
      rwa [div_lt_iff₀ (mul_pos hμHat (sq_pos_of_pos hσ)), div_mul_eq_mul_div, one_mul] at hlt3
    have hm := mul_lt_mul_of_pos_right hdiv (by positivity : 0 < 8 * L ^ 3)
    rw [show μHat * σ ^ 2 / (8 * L ^ 3) * (8 * L ^ 3) = σ ^ 2 * μHat by
      field_simp [hL.ne']] at hm
    have h3 : L ^ 3 * ΔBar ^ 2 < σ ^ 2 * μHat := by
      have hnn : 0 ≤ L ^ 3 * ΔBar ^ 2 := by positivity
      linarith
    exact ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h3 (by positivity : 0 < σ ^ 4))
      hμHat).trans_eq' (by field_simp [hμHat.ne'])).trans_eq (by field_simp [hμHat.ne'])
  have hinv : L / σ ^ 2 ≤ 1 / GHat := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hσ) hG_pos, one_mul]; exact hprod_lt.le
  simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hinv hD

private lemma sigma_sq_div_muHat_GHat_eq {μHat ΔBar σ : ℝ}
    (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    σ ^ 2 / (μHat * GHat) = (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μHat := by
  intro GHat; have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
  rw [div_pow, div_pow, mul_pow, gHat_cube hμHat hΔ hσ, rpow_one_third_cube (by positivity)]
  field_simp [hμHat.ne', hΔ.ne', hσ.ne']

/-- Horizon upper bounds for the step-decay schedule in the low drift-to-noise regime. -/
theorem totalHorizonGap_le {μHat L ΔBar σ D : ℝ}
    (hμHat : 0 < μHat) (hL : 0 < L) (hμL : μHat ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD : 0 < D) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    (totalHorizonGap μHat L ΔBar σ D : ℝ) ≤
        49 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μHat * GHat)) ∧
      (L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μHat * GHat) ≤
        (L / μHat) * max (Real.log (D / GHat)) 0 + σ ^ 2 / (μHat * GHat) := by
  intro GHat; have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  have hratio_eq := sigma_sq_div_muHat_GHat_eq hμHat hΔ hσ; dsimp only at hratio_eq
  have hratio_gt : 2 < σ ^ 2 / (μHat * GHat) := by
    have hr := ratio_gt_two_gap hμHat hL hΔ hσ hlow
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hL] at hr
    rw [hratio_eq, lt_div_iff₀ hμHat]; linarith
  set K := epochCountGap μHat L ΔBar σ
  have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
  have hT0_le : (epochLenGap μHat L ΔBar σ D 0 : ℝ) ≤
      (4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μHat * GHat) := by
    rw [epochLenGap_zero]; linarith [Nat.ceil_lt_add_one (mul_nonneg (by positivity :
      0 ≤ 4 * L / μHat) (le_max_right (Real.log (L * D / σ ^ 2)) 0)), hratio_gt]
  have hlog12 : 2 * Real.log 12 < 5 := by
    have h144 : (144 : ℝ) < Real.exp 5 := by
      have h := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9 :
        (2.71 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      linarith [show (144 : ℝ) < (2.71 : ℝ) ^ 5 by norm_num, show ((5 : ℕ) : ℝ) * 1 = 5 by norm_num]
    rw [show (2 : ℝ) * Real.log 12 = Real.log ((12 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_exp 5]
    exact Real.log_lt_log (by norm_num) (by linarith [show ((12 : ℝ) ^ 2) = 144 by norm_num])
  have hTk_le : ∀ k, 1 ≤ k → (epochLenGap μHat L ΔBar σ D k : ℝ) ≤
      6 / (μHat * epochStepGap μHat L ΔBar σ k) := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [epochLenGap_succ]
    have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow (j + 1)
    have hη_pos : 0 < epochStepGap μHat L ΔBar σ (j + 1) :=
      (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
    have hμη : μHat * epochStepGap μHat L ΔBar σ (j + 1) ≤ 1 / 2 := by
      have := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
      rwa [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at this
    have hceil := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * Real.log 12 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)))
    have h1_lt : (1 : ℝ) < 1 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) :=
      (lt_div_iff₀ (mul_pos hμHat hη_pos)).2 (by linarith)
    linarith [hceil, div_lt_div_of_pos_right hlog12 (mul_pos hμHat hη_pos), h1_lt,
      show 5 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) +
        1 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) =
        6 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) by ring]
  have hsum_inv : ∑ k ∈ Finset.Ico 1 K, (1 / epochStepGap μHat L ΔBar σ k) ≤
      8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
    have hsum1 : ∑ k ∈ Finset.Ico 1 K, 1 / epochStepGap μHat L ΔBar σ k ≤
        2 * L * ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow k
      have hk_pos : 0 < epochStepGap μHat L ΔBar σ k :=
        (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
      rw [div_le_iff₀ hk_pos]
      have hm := mul_le_mul_of_nonneg_right hbd.2.2 (by positivity : 0 ≤ 2 * L * (2 : ℝ) ^ k)
      rwa [show (1 / (2 * L)) / 2 ^ k * (2 * L * (2 : ℝ) ^ k) = 1 by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hL.ne', h2k], mul_comm (epochStepGap μHat L ΔBar σ k)] at hm
    have h2s : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k + 1 = (2 : ℝ) ^ K := by
      induction K with | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hgeo : ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2
        (Finset.mem_Ico.1 hk).2) (fun _ _ _ ↦ by positivity)).trans (by linarith)
    have hpowK : (2 : ℝ) ^ K = 4 * (2 : ℝ) ^ (K - 2) := by
      nth_rw 1 [show K = (K - 2) + 2 by omega]; rw [pow_add]; ring
    have h8 : 2 * L * (2 : ℝ) ^ K ≤ 8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [hpowK]; have hK2 := (ceil_pow_two_bounds_gap hμHat hL hΔ hσ hlow).2
      have hL8 : 2 * L * (4 * ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
          8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by field_simp [hL.ne']; norm_num
      linarith [mul_lt_mul_of_pos_left hK2 (by positivity : 0 < 8 * L), hL8]
    linarith [hsum1, mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 2 * L), h8]
  have hsum_tail : ∑ k ∈ Finset.Ico 1 K, (epochLenGap μHat L ΔBar σ D k : ℝ) ≤
      48 * (σ ^ 2 / (μHat * GHat)) := by
    have h1 : ∑ k ∈ Finset.Ico 1 K, (epochLenGap μHat L ΔBar σ D k : ℝ) ≤
        (6 / μHat) * ∑ k ∈ Finset.Ico 1 K, 1 / epochStepGap μHat L ΔBar σ k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
        (hTk_le k (Finset.mem_Ico.1 hk).1).trans_eq (by ring)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
    rwa [show (6 / μHat) * (8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      48 * ((σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μHat) by ring, ← hratio_eq] at h2
  have hT_split : (totalHorizonGap μHat L ΔBar σ D : ℝ) = (epochLenGap μHat L ΔBar σ D 0 : ℝ) +
      ∑ k ∈ Finset.Ico 1 K, (epochLenGap μHat L ΔBar σ D k : ℝ) := by
    rw [totalHorizonGap_def, epochStartGap_def, Finset.sum_range_eq_add_Ico _ (by omega : 0 < K)]
    push_cast; rfl
  have hlog_nn : 0 ≤ (L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  have h4coef : (4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 =
      4 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0) := by ring
  refine ⟨by linarith [hT_split, hT0_le, hsum_tail, h4coef], ?_⟩
  have hmax := max_le_max (Real.log_le_log (by positivity)
    (mul_div_le_div_gap hμHat hL hΔ hσ hD.le hlow)) (le_refl (0 : ℝ))
  linarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ L / μHat)]

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (t₀ : ℕ) : Filtration ℕ mΩ where
  seq s := ℱ (t₀ + s); mono' _ _ h := ℱ.mono (Nat.add_le_add_left h t₀); le' s := ℱ.le (t₀ + s)

private lemma isMartingaleDifference_shift {H Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {z : ℕ → Ω → H} {t₀ T : ℕ}
    (hz_meas : ∀ s < T, StronglyMeasurable[ℱ (t₀ + s + 1)] (z s))
    (hz_cond : ∀ s < T, P[z s | ℱ (t₀ + s)] =ᵐ[P] 0)
    (hnoise : ∀ s < T, Integrable (fun ω ↦ ‖z s ω‖ ^ 2) P) :
    IsMartingaleDifference (fun s ω ↦ if s < T then z s ω else 0) (shiftFiltration ℱ t₀) P := by
  have hpos : ∀ {s}, s < T → (fun ω ↦ if s < T then z s ω else 0) = z s := fun hs ↦
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  have hneg : ∀ {s}, ¬ s < T → (fun ω ↦ if s < T then z s ω else 0) = 0 := fun hs ↦
    funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hs h).elim
  rw [isMartingaleDifference_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩ <;>
    by_cases hs : s < T
  · rw [hpos hs]; change StronglyMeasurable[ℱ (t₀ + (s + 1))] (z s)
    rw [← Nat.add_assoc]; exact hz_meas s hs
  · rw [hneg hs]; exact stronglyMeasurable_zero
  · rw [hpos hs]; exact ((memLp_two_iff_integrable_sq_norm
      (((hz_meas s hs).mono (ℱ.le _)).aestronglyMeasurable)).2 (hnoise s hs)).integrable
      one_le_two
  · rw [hneg hs]; exact integrable_zero _ _ _
  · rw [hpos hs]; change P[z s | ℱ (t₀ + s)] =ᵐ[P] 0; exact hz_cond s hs
  · rw [hneg hs]; change P[(0 : Ω → H) | ℱ (t₀ + s)] =ᵐ[P] 0; rw [condExp_zero]

private lemma hasFuncGapSecondMoments_shift {H Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    {gradf : Ω → ℕ → H → H → H} {z xBar : ℕ → Ω → H} {μHat ΔBar σ : ℝ} {t₀ T : ℕ}
    (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hbdd : ∀ ω i t, i < t → IsGradDriftBdd (gradf ω) i t)
    (hnoise : ∀ s < T, Integrable (fun ω ↦ ‖z s ω‖ ^ 2) P ∧ ∫ ω, ‖z s ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hdrift : ∀ i t, i < t → Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
      ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)
    (horth : ∀ i < T, ∀ s, i < s → Integrable (fun ω ↦ ⟪z i ω, xBar (t₀ + s) ω⟫_ℝ) P ∧
      ∫ ω, ⟪z i ω, xBar (t₀ + s) ω⟫_ℝ ∂P = 0) :
    HasFuncGapSecondMoments P (fun ω s ↦ gradf ω (t₀ + s))
      (fun s ω ↦ if s < T then z s ω else 0) (fun s ↦ xBar (t₀ + s)) μHat ΔBar σ := by
  refine ⟨hμHat, hΔ, hσ, fun ω i s his ↦ hbdd ω (t₀ + i) (t₀ + s) (Nat.add_lt_add_left his t₀),
    fun s ↦ ?_, fun i s his ↦ ?_⟩
  · by_cases hs : s < T
    · simp only [hs, ↓reduceIte]; exact hnoise s hs
    · simp only [hs, ↓reduceIte, norm_zero, sq, mul_zero]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
  · refine ⟨(hdrift (t₀ + i) (t₀ + s) (Nat.add_lt_add_left his t₀)).1, ?_, ?_⟩
    · have hbd := (hdrift (t₀ + i) (t₀ + s) (Nat.add_lt_add_left his t₀)).2
      rwa [show (((t₀ + s : ℕ) : ℝ) - ((t₀ + i : ℕ) : ℝ)) = (s : ℝ) - (i : ℝ) by
        push_cast; ring] at hbd
    · by_cases hi : i < T
      · simp only [hi, ↓reduceIte]; exact horth i hi s his
      · simp only [hi, ↓reduceIte, inner_zero_left]
        exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ Real.exp (-u * (n : ℝ)) := by
  simpa only [← Real.exp_nat_mul, mul_comm (n : ℝ) (-u)] using pow_le_pow_left₀
    (by linarith : 0 ≤ 1 - u) (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) n

private lemma epoch_zero_gap_decay_le {μHat L ΔBar σ D : ℝ}
    (hμHat : 0 < μHat) (hL : 0 < L) (hμL : μHat ≤ L) (hσ : 0 < σ) (hD : 0 < D) :
    (1 - μHat * epochStepGap μHat L ΔBar σ 0 / 2) ^ (epochLenGap μHat L ΔBar σ D 0) * D ≤
      2 * epochStepGap μHat L ΔBar σ 0 * σ ^ 2 := by
  have hη₀ : epochStepGap μHat L ΔBar σ 0 = 1 / (2 * L) := rfl
  rw [show 2 * epochStepGap μHat L ΔBar σ 0 * σ ^ 2 = σ ^ 2 / L by rw [hη₀]; field_simp [hL.ne']]
  by_cases hD_le : D ≤ σ ^ 2 / L
  · have hle : L * D / σ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hσ)).2 <| by
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_left hD_le hL.le
    rw [epochLenGap_zero, max_eq_right (Real.log_nonpos (by positivity) hle), mul_zero,
      Nat.ceil_zero, pow_zero, one_mul]; exact hD_le
  · have harg : 1 < L * D / σ ^ 2 := (one_lt_div (sq_pos_of_pos hσ)).2 <| by
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left (not_le.1 hD_le) hL
    have hceil : (4 * L / μHat) * Real.log (L * D / σ ^ 2) ≤
        (epochLenGap μHat L ΔBar σ D 0 : ℝ) := by
      rw [epochLenGap_zero, max_eq_left (Real.log_pos harg).le]; exact Nat.le_ceil _
    have hμη : μHat * epochStepGap μHat L ΔBar σ 0 / 2 ≤ 1 := by
      rw [hη₀]; have := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
      rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at this; linarith
    have hmul_le : Real.log (L * D / σ ^ 2) ≤
        μHat * epochStepGap μHat L ΔBar σ 0 / 2 * (epochLenGap μHat L ΔBar σ D 0 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ μHat * (1 / (2 * L)) / 2)
      rwa [← hη₀, show μHat * epochStepGap μHat L ΔBar σ 0 / 2 *
        ((4 * L / μHat) * Real.log (L * D / σ ^ 2)) = Real.log (L * D / σ ^ 2) by
        rw [hη₀]; field_simp [hμHat.ne', hL.ne']; ring] at hm
    have hexp : Real.exp (-(μHat * epochStepGap μHat L ΔBar σ 0 / 2) *
        (epochLenGap μHat L ΔBar σ D 0 : ℝ)) ≤ σ ^ 2 / (L * D) :=
      (Real.exp_le_exp.2 (by linarith :
        -(μHat * epochStepGap μHat L ΔBar σ 0 / 2) * (epochLenGap μHat L ΔBar σ D 0 : ℝ) ≤
          -Real.log (L * D / σ ^ 2))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (mul_le_mul_of_nonneg_right ((one_sub_pow_le_exp_neg hμη _).trans hexp) hD.le).trans_eq
      (by field_simp [hD.ne'])

private lemma epoch_succ_gap_decay_le {μHat L ΔBar σ D : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hμL : μHat ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ)
    (k : ℕ) (hk : 1 ≤ k) :
    (1 - μHat * epochStepGap μHat L ΔBar σ k / 2) ^ (epochLenGap μHat L ΔBar σ D k) ≤
      Real.exp (-μHat * epochStepGap μHat L ΔBar σ k * (epochLenGap μHat L ΔBar σ D k : ℝ) / 2) ∧
    Real.exp (-μHat * epochStepGap μHat L ΔBar σ k * (epochLenGap μHat L ΔBar σ D k : ℝ) / 2) ≤
      1 / 12 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow (j + 1)
  have hη_pos : 0 < epochStepGap μHat L ΔBar σ (j + 1) :=
    (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
  have hμη : μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2 ≤ 1 := by
    have h1 := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
    rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1; linarith
  have hpow := one_sub_pow_le_exp_neg hμη (epochLenGap μHat L ΔBar σ D (j + 1))
  rw [show -(μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2) *
      (epochLenGap μHat L ΔBar σ D (j + 1) : ℝ) = -μHat * epochStepGap μHat L ΔBar σ (j + 1) *
      (epochLenGap μHat L ΔBar σ D (j + 1) : ℝ) / 2 by ring] at hpow
  have hceil : 2 * Real.log 12 / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) ≤
      (epochLenGap μHat L ΔBar σ D (j + 1) : ℝ) := by
    rw [epochLenGap_succ]; exact Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_left hceil
    (by positivity : 0 ≤ μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2)
  rw [show μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2 *
      (2 * Real.log 12 / (μHat * epochStepGap μHat L ΔBar σ (j + 1))) = Real.log 12 by
      field_simp [hμHat.ne', hη_pos.ne']] at hm
  exact ⟨hpow, (Real.exp_le_exp.2 (by linarith :
    -μHat * epochStepGap μHat L ΔBar σ (j + 1) * (epochLenGap μHat L ΔBar σ D (j + 1) : ℝ) / 2 ≤
      -Real.log 12)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])⟩

private lemma epochTrackBoundGap_prev_le {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hΔ : 0 < ΔBar)
    (hσ : 0 < σ) (k : ℕ) :
    epochTrackBoundGap μHat L ΔBar σ k ≤ 2 * epochTrackBoundGap μHat L ΔBar σ (k + 1) := by
  have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hη_le : epochStepGap μHat L ΔBar σ k ≤ 2 * epochStepGap μHat L ΔBar σ (k + 1) := by
    rw [epochStepGap_succ]; linarith
  simp only [epochTrackBoundGap_def]
  have hnn : 0 ≤ 8 * ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) :=
    by positivity
  nlinarith [mul_le_mul_of_nonneg_right hη_le (sq_nonneg σ)]

/-- Inductive per-epoch expected function-gap bound: for all `1 ≤ k ≤ epochCountGap`,
`𝔼[ψ_{t_k}(X_k) - ψ_{t_k}⋆] ≤ 11 * Ĝ_{k-1}`. -/
theorem integral_gap_epochStartGap_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch zEpoch : ℕ → ℕ → Ω → H} {X xBar : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) (hD_pos : 0 < D) (hD0 : ∀ ω,
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D)
    (hrun : ∀ ω, IsEpochAvgPSGRunGap (μ - 2 * γ) μ L ΔBar σ D r₀ (fun k s ↦ gEpoch k s ω)
      (fun k s ↦ xEpoch k s ω) (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hx_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s ≤ epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      StronglyMeasurable[ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)] (xEpoch k s))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      StronglyMeasurable[ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s + 1)] (zEpoch k s))
    (hz_cond : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      P[zEpoch k s | ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)] =ᵐ[P] 0)
    (hx0_L2 : MemLp (X 0) 2 P) (hxBar0_L2 : MemLp (xBar 0) 2 P)
    (hz_eq : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      ∀ ω, zEpoch k s ω = gradf ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)
        (xEpoch k s ω) (xEpoch k s ω) - gEpoch k s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i t, i < t → IsGradDriftBdd (gradf ω) i t)
    (hnoise : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      Integrable (fun ω ↦ ‖zEpoch k s ω‖ ^ 2) P ∧ ∫ ω, ‖zEpoch k s ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hdrift : ∀ i t, i < t → Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
      ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)
    (horth : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ i < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      ∀ s, i < s → Integrable (fun ω ↦
        ⟪zEpoch k i ω, xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s) ω⟫_ℝ) P ∧
      ∫ ω, ⟪zEpoch k i ω, xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s) ω⟫_ℝ ∂P = 0)
    (hMeas_curr : ∀ k ≤ epochCountGap (μ - 2 * γ) L ΔBar σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k) (xBar (epochStartGap
        (μ - 2 * γ) L ΔBar σ D k) ω)) r₀ (X k ω) - compMinVal (f ω (epochStartGap (μ - 2 * γ) L
        ΔBar σ D k) (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k) ω)) r₀) P)
    (hMeas_prev : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D (k + 1)) (xBar (epochStartGap
        (μ - 2 * γ) L ΔBar σ D (k + 1)) ω)) r₀ (X k ω) - compMinVal (f ω (epochStartGap (μ - 2 * γ)
        L ΔBar σ D (k + 1)) (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D (k + 1)) ω)) r₀) P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ epochCountGap (μ - 2 * γ) L ΔBar σ) :
    ∫ ω, (TauCeti.compositeObj (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k)
          (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k) ω)) r₀ (X k ω) -
        compMinVal (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k)
          (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k) ω)) r₀) ∂P ≤
      11 * epochTrackBoundGap (μ - 2 * γ) L ΔBar σ (k - 1) := by
  set μHat := μ - 2 * γ
  obtain ⟨ω₀⟩ := not_isEmpty_iff.1 fun (h : IsEmpty Ω) ↦ (zero_ne_one : (0 : ENNReal) ≠ 1) <| by
    simpa [Set.univ_eq_empty_iff.2 h] using measure_univ (μ := P)
  have hμ := (hf ω₀ 0 0).pos_mu; have hL := (hf ω₀ 0 0).pos_L; have hμL_full := (hf ω₀ 0 0).mu_le_L
  have hγμ : γ < μ := by linarith
  have hμHat_pos : 0 < μHat := sub_pos.2 (by linarith)
  have hμL : μHat ≤ L := by dsimp only [μHat]; linarith
  have hxBar_drift := integrable_xBar_drift_sq hf hr hγ0 hγμ hγlip hμHat_pos
    (by dsimp only [μHat]; linarith) hxBar hxBar_meas hbdd hdrift
  have hxBar_L2 := memLp_two_xBar_of_meas hxBar_meas (fun t ↦ (hxBar_drift t).1) hxBar0_L2
  let gap : ℕ → Ω → ℝ := fun j ω ↦ TauCeti.compositeObj (f ω (epochStartGap μHat L ΔBar σ D j)
      (xBar (epochStartGap μHat L ΔBar σ D j) ω)) r₀ (X j ω) -
    compMinVal (f ω (epochStartGap μHat L ΔBar σ D j) (xBar (epochStartGap μHat L ΔBar σ D j) ω)) r₀
  have hind : ∀ j ≤ epochCountGap μHat L ΔBar σ, (∀ ω, r₀ (X j ω) ≠ ⊤) ∧ MemLp (X j) 2 P ∧
      Integrable (gap j) P ∧
      (1 ≤ j → ∫ ω, gap j ω ∂P ≤ 11 * epochTrackBoundGap μHat L ΔBar σ (j - 1)) := by
    intro j hjK; induction j with
    | zero =>
        have hgap0_int : Integrable (gap 0) P := (integrable_const D).mono'
          (hMeas_curr 0 (Nat.zero_le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
            have hnn : 0 ≤ gap 0 ω := by
              simp only [gap, epochStartGap_zero, sub_nonneg]
              exact compMinVal_le_compositeObj (hf ω 0 (xBar 0 ω)) hr (hx0_dom ω)
            rw [Real.norm_of_nonneg hnn]; simpa only [gap, epochStartGap_zero] using hD0 ω)
        exact ⟨hx0_dom, hx0_L2, hgap0_int, fun h ↦ absurd h (by omega)⟩
    | succ j ih =>
        have hj : j < epochCountGap μHat L ΔBar σ := hjK
        rcases ih hj.le with ⟨hXj_dom, hXj_L2, hgapj_int, hj_bd⟩
        set t_j := epochStartGap μHat L ΔBar σ D j; set T_j := epochLenGap μHat L ΔBar σ D j
        set η_j := epochStepGap μHat L ΔBar σ j
        have hbd_η := epochStepGap_bounds hμHat_pos hL hΔ hσ hlow j
        have hη_pos : 0 < η_j := (Real.rpow_pos_of_pos (by positivity) _).trans hbd_η.1
        have hX_succ_dom : ∀ ω, r₀ (X (j + 1) ω) ≠ ⊤ := fun ω ↦ (hrun ω).X_succ hj ▸
          ((hrun ω).isAvgPSGRun hj).r_xhat_ne_top (hf ω (t_j + T_j) (xBar (t_j + T_j) ω)) hr
            hγ0 hγ hbd_η.2.1 ((hrun ω).xEpoch_zero hj ▸ hXj_dom ω) T_j
        have hx0_eq : xEpoch j 0 = X j := funext fun ω ↦ (hrun ω).xEpoch_zero hj
        have hxh_eq : xhatEpoch j T_j = X (j + 1) := funext fun ω ↦ ((hrun ω).X_succ hj).symm
        have hall := expected_func_gap_memLp_at (ℱ := shiftFiltration ℱ t_j)
          (f := fun ω s ↦ f ω (t_j + s)) (gradf := fun ω s ↦ gradf ω (t_j + s))
          (fun ω s y ↦ hf ω (t_j + s) y) hr hγ0 hγ (fun ω s x' y u ↦ hγlip ω (t_j + s) x' y u)
          (fun s ω ↦ hxBar (t_j + s) ω) (fun ω ↦ (hrun ω).isAvgPSGRun hj)
          (fun ω ↦ (hrun ω).xEpoch_zero hj ▸ hXj_dom ω) T_j (hx_meas j hj)
          (fun s ↦ hxBar_meas (t_j + s)) (isMartingaleDifference_shift (hz_meas j hj)
            (hz_cond j hj) (fun s hs ↦ (hnoise j hj s hs).1)) (hx0_eq ▸ hXj_L2) (hxBar_L2 t_j)
          (fun s hs ω ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hz_eq j hj s hs ω)
          (hasFuncGapSecondMoments_shift hμHat_pos hΔ hσ hbdd (hnoise j hj) hdrift (horth j hj))
          hη_pos hbd_η.2.1 (by simpa only [Nat.add_zero, hx0_eq] using hgapj_int)
          (by simpa only [t_j, T_j, ← epochStartGap_succ, hx0_eq] using hMeas_prev j hj)
          (by simpa only [t_j, T_j, ← epochStartGap_succ, hxh_eq] using hMeas_curr (j + 1) hjK)
        have h_eq_gap : (fun ω ↦ TauCeti.compositeObj (f ω (t_j + T_j) (xBar (t_j + T_j) ω)) r₀
            (xhatEpoch j T_j ω) - compMinVal (f ω (t_j + T_j) (xBar (t_j + T_j) ω)) r₀) =
            gap (j + 1) := by
          ext ω; dsimp only [gap, t_j, T_j]; rw [epochStartGap_succ, (hrun ω).X_succ hj]
        have hgap_succ_int : Integrable (gap (j + 1)) P := h_eq_gap ▸ hall.1
        have hxhat_meas : ∀ s ≤ T_j, StronglyMeasurable[ℱ (t_j + s)] (xhatEpoch j s) := fun s hs ↦
          by induction s with
          | zero => rw [show xhatEpoch j 0 = xEpoch j 0 from funext fun ω ↦
              ((hrun ω).isAvgPSGRun hj).xhat_zero]; exact hx_meas j hj 0 (Nat.zero_le _)
          | succ s ihs =>
              let ρ := μHat * η_j / (2 - μ * η_j)
              rw [show xhatEpoch j (s + 1) = fun ω ↦ (1 - ρ) • xhatEpoch j s ω +
                ρ • xEpoch j (s + 1) ω from funext fun ω ↦ ((hrun ω).isAvgPSGRun hj).xhat_succ s]
              exact (((ihs (Nat.le_of_succ_le hs)).mono (ℱ.mono (by omega))).const_smul
                (1 - ρ)).add ((hx_meas j hj (s + 1) hs).const_smul ρ)
        have hX_succ_meas : AEStronglyMeasurable
            (fun ω ↦ X (j + 1) ω - xBar (t_j + T_j) ω) P := ((((hxh_eq ▸ hxhat_meas T_j
            le_rfl).mono (ℱ.le _))).sub ((hxBar_meas _).mono (ℱ.le _))).aestronglyMeasurable
        have hX_succ_L2 : MemLp (X (j + 1)) 2 P := by
          have hsq : Integrable (fun ω ↦ ‖X (j + 1) ω - xBar (t_j + T_j) ω‖ ^ 2) P := by
            refine (hgap_succ_int.const_mul (2 / μ)).mono' (hX_succ_meas.norm.pow 2)
              (Eventually.of_forall fun ω ↦ ?_)
            have hxBar_eq : xBar (t_j + T_j) ω =
                compMinimizer (f ω (t_j + T_j) (xBar (t_j + T_j) ω)) r₀ := by
              simpa only [hxBar (t_j + T_j) ω] using
                eqPoint_eq_compMinimizer (hf ω (t_j + T_j)) hr hγ0 hγμ (hγlip ω (t_j + T_j))
            have hg := half_mul_norm_sub_compMinimizer_sq_le
              (hf ω (t_j + T_j) (xBar (t_j + T_j) ω)) hr (hX_succ_dom ω)
            rw [← hxBar_eq] at hg; rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hm := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 / μ)
            rw [show (2 / μ) * ((μ / 2) * ‖X (j + 1) ω - xBar (t_j + T_j) ω‖ ^ 2) =
              ‖X (j + 1) ω - xBar (t_j + T_j) ω‖ ^ 2 by field_simp [hμ.ne']] at hm
            simpa only [gap, t_j, T_j, epochStartGap_succ] using hm
          rw [show X (j + 1) = fun ω ↦ (X (j + 1) ω - xBar (t_j + T_j) ω) +
            xBar (t_j + T_j) ω by ext ω; abel]
          exact ((memLp_two_iff_integrable_sq_norm hX_succ_meas).2 hsq).add (hxBar_L2 _)
        obtain ⟨_, _, _, h1ρ_nn, hρ_ge⟩ :=
          rhoHat_props hμ hL hμL_full hμHat_pos (by dsimp only [μHat]; linarith) hη_pos hbd_η.2.1
        set ρHat := μHat * η_j / (2 - μ * η_j)
        have h1ρ_le : (1 - ρHat) ^ T_j ≤ (1 - μHat * η_j / 2) ^ T_j :=
          pow_le_pow_left₀ h1ρ_nn (sub_le_sub_left hρ_ge 1) T_j
        set ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
        have hηStar_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
        have hdiv_star : ΔBar ^ 2 / (μHat * η_j ^ 2) ≤ ΔBar ^ 2 / (μHat * ηStar ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hηStar_pos.le hbd_η.1.le 2) hμHat_pos.le)
        have hbd_succ : ∫ ω, gap (j + 1) ω ∂P ≤ 11 * epochTrackBoundGap μHat L ΔBar σ j := by
          cases j with
          | zero =>
              have h0_int : ∫ ω, gap 0 ω ∂P ≤ D := by
                simpa only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
                  one_smul] using integral_mono hgapj_int (integrable_const D) fun ω ↦ by
                  simpa only [gap, epochStartGap_zero] using hD0 ω
              have h0_nn : 0 ≤ ∫ ω, gap 0 ω ∂P := integral_nonneg fun ω ↦ by
                simp only [Pi.zero_apply, gap, epochStartGap_zero, sub_nonneg]
                exact compMinVal_le_compositeObj (hf ω 0 (xBar 0 ω)) hr (hx0_dom ω)
              have hbdc := hall.2.2.2.2
              rw [h_eq_gap, show (fun ω ↦ TauCeti.compositeObj (f ω (t_j + 0) (xBar (t_j + 0) ω))
                r₀ (xEpoch 0 0 ω) - compMinVal (f ω (t_j + 0) (xBar (t_j + 0) ω)) r₀) = gap 0 by
                ext ω; simp only [gap, t_j, epochStartGap_zero, Nat.add_zero,
                  (hrun ω).xEpoch_zero hj]] at hbdc
              have hterm1 : 3 * (1 - ρHat) ^ T_j * ∫ ω, gap 0 ω ∂P ≤ 6 * η_j * σ ^ 2 := by
                have hstep1 : 3 * (1 - ρHat) ^ T_j * ∫ ω, gap 0 ω ∂P ≤
                    3 * ((1 - μHat * η_j / 2) ^ T_j * D) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul h1ρ_le h0_int h0_nn
                    ((pow_nonneg h1ρ_nn _).trans h1ρ_le)) (by norm_num)
                have hstep2 : 3 * ((1 - μHat * η_j / 2) ^ T_j * D) ≤ 3 * (2 * η_j * σ ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    (epoch_zero_gap_decay_le (ΔBar := ΔBar) hμHat_pos hL hμL hσ hD_pos)
                    (by norm_num)
                linarith
              rw [epochTrackBoundGap_def]; linarith [hbdc, hterm1, hdiv_star,
                show (11 : ℝ) * (η_j * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * ηStar ^ 2)) =
                  11 * η_j * σ ^ 2 + 88 * (ΔBar ^ 2 / (μHat * ηStar ^ 2)) by ring,
                show 88 * ΔBar ^ 2 / (μHat * η_j ^ 2) = 88 * (ΔBar ^ 2 / (μHat * η_j ^ 2)) by ring,
                mul_nonneg hη_pos.le (sq_nonneg σ)]
          | succ m =>
              have hm_bd := hj_bd (Nat.succ_pos m); simp only [Nat.add_sub_cancel] at hm_bd
              have hm_le : ∫ ω, gap (m + 1) ω ∂P ≤ 22 * epochTrackBoundGap μHat L ΔBar σ (m + 1) :=
                hm_bd.trans (by linarith [epochTrackBoundGap_prev_le (L := L) hμHat_pos hΔ hσ m])
              obtain ⟨hdec1, hdec2⟩ := epoch_succ_gap_decay_le (D := D) hμHat_pos hL hμL hΔ hσ
                hlow (m + 1) (Nat.succ_pos m)
              have h1ρ_exp := h1ρ_le.trans hdec1
              have hbda := hall.2.2.1; have hbdb := hall.2.2.2.1; rw [h_eq_gap] at hbda
              rw [show (fun ω ↦ TauCeti.compositeObj (f ω (t_j + 0) (xBar (t_j + 0) ω)) r₀
                (xEpoch (m + 1) 0 ω) - compMinVal (f ω (t_j + 0) (xBar (t_j + 0) ω)) r₀) =
                gap (m + 1) by ext ω; simp only [gap, t_j, Nat.add_zero,
                  (hrun ω).xEpoch_zero hj]] at hbdb
              have hcomb : ∫ ω, gap (m + 1 + 1) ω ∂P ≤ (1 - ρHat) ^ T_j *
                  (3 * ∫ ω, gap (m + 1) ω ∂P) + (1 - ρHat) ^ T_j * (5 * μHat * ΔBar ^ 2 *
                  (T_j : ℝ) ^ 2) + η_j * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * η_j ^ 2) := by
                have h := hbda.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbdb
                  (pow_nonneg h1ρ_nn _)) le_rfl) le_rfl); rwa [mul_add] at h
              have h0_nn : 0 ≤ ∫ ω, gap (m + 1) ω ∂P := integral_nonneg fun ω ↦
                sub_nonneg.2 (compMinVal_le_compositeObj (hf ω _ _) hr (hXj_dom ω))
              have hlead : (1 - ρHat) ^ T_j * (3 * ∫ ω, gap (m + 1) ω ∂P) ≤
                  (11 / 2 : ℝ) * epochTrackBoundGap μHat L ΔBar σ (m + 1) :=
                (mul_le_mul (h1ρ_exp.trans hdec2) (mul_le_mul_of_nonneg_left hm_le (by norm_num))
                  (mul_nonneg (by norm_num) h0_nn) (by norm_num)).trans_eq (by ring)
              have hquad : (1 - ρHat) ^ T_j * (5 * μHat * ΔBar ^ 2 * (T_j : ℝ) ^ 2) ≤
                  13 * ΔBar ^ 2 / (μHat * η_j ^ 2) :=
                ((mul_le_mul_of_nonneg_right h1ρ_exp (by positivity)).trans_eq (by ring)).trans
                  ((mul_le_mul_of_nonneg_right (five_mul_exp_neg_mul_sq_le hμHat_pos hη_pos
                    (Nat.cast_nonneg T_j)) (sq_nonneg ΔBar)).trans_eq (by ring))
              have hbound_fin : ∫ ω, gap (m + 1 + 1) ω ∂P ≤ (11 / 2 : ℝ) * epochTrackBoundGap
                  μHat L ΔBar σ (m + 1) + η_j * σ ^ 2 + 21 * (ΔBar ^ 2 / (μHat * ηStar ^ 2)) := by
                linarith [hcomb, hlead, hquad, hdiv_star,
                  show 13 * ΔBar ^ 2 / (μHat * η_j ^ 2) + 8 * ΔBar ^ 2 / (μHat * η_j ^ 2) =
                    21 * (ΔBar ^ 2 / (μHat * η_j ^ 2)) by ring]
              rw [epochTrackBoundGap_def] at hbound_fin ⊢
              simp only [η_j, ηStar, mul_div_assoc (8 : ℝ)] at hbound_fin ⊢
              have hdiv_nn' : 0 ≤ ΔBar ^ 2 /
                  (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by positivity
              linarith [hbound_fin, mul_nonneg hη_pos.le (sq_nonneg σ), hdiv_nn']
        exact ⟨hX_succ_dom, hX_succ_L2, hgap_succ_int, fun _ ↦ by
          simpa only [Nat.add_sub_cancel] using hbd_succ⟩
  exact (hind k hkK).2.2.2 hk1

private lemma epochTrackBoundGap_last_le {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    epochTrackBoundGap μHat L ΔBar σ (epochCountGap μHat L ΔBar σ - 1) ≤
      (1 / 2 + (250 : ℝ) ^ ((1 : ℝ) / 3)) * GHat := by
  intro GHat; set K := epochCountGap μHat L ΔBar σ
  set ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
  have hη_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hη_cube : ηStar ^ 3 = 2 * ΔBar ^ 2 / (μHat * σ ^ 2) := rpow_one_third_cube (by positivity)
  have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  have hG_cube := gHat_cube hμHat hΔ hσ
  have h250 : ηStar * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * ηStar ^ 2) =
      (250 : ℝ) ^ ((1 : ℝ) / 3) * GHat := by
    rw [show ηStar * σ ^ 2 + 8 * ΔBar ^ 2 / (μHat * ηStar ^ 2) = 5 * ηStar * σ ^ 2 by
      rw [show ΔBar ^ 2 = μHat * σ ^ 2 * ηStar ^ 3 / 2 by rw [hη_cube]; field_simp [hμHat.ne',
        hσ.ne']]; field_simp [hμHat.ne', hη_pos.ne']; ring]
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, hη_cube, hG_cube, rpow_one_third_cube (by norm_num)]
    field_simp [hμHat.ne', hσ.ne']; ring
  have hdecay := epochStepGap_sub_eq μHat L ΔBar σ (K - 1); dsimp only at hdecay
  have hrem : σ ^ 2 * (epochStepGap μHat L ΔBar σ (K - 1) - ηStar) ≤ (1 / 2 : ℝ) * GHat := by
    rw [hdecay]
    have h12 := (div_le_div_of_nonneg_right (sub_le_self (1 / (2 * L)) hη_pos.le)
      (by positivity : 0 ≤ (2 : ℝ) ^ (K - 1))).trans (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 1 / (2 * L)) (by positivity)
      (ceil_pow_two_bounds_gap hμHat hL hΔ hσ hlow).1)
    have h3 : σ ^ 2 * ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
        (1 / 2 : ℝ) * GHat := by
      rw [show σ ^ 2 * ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
        σ ^ 2 / (2 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) by field_simp [hL.ne']]
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
      rw [div_pow, mul_pow, mul_pow, rpow_one_third_cube (by positivity), hG_cube]
      field_simp [hμHat.ne', hΔ.ne', hσ.ne']
    linarith [mul_le_mul_of_nonneg_left h12 (sq_nonneg σ), h3]
  linarith [show epochTrackBoundGap μHat L ΔBar σ (K - 1) = σ ^ 2 *
    (epochStepGap μHat L ΔBar σ (K - 1) - ηStar) + (250 : ℝ) ^ ((1 : ℝ) / 3) * GHat by
    rw [← h250, epochTrackBoundGap_def]; ring, hrem]

/-- **Time to track in expectation for the equilibrium value**: in the low drift-to-noise regime
`ΔBar / σ < √(μHat / (16 * L^3))` with positive initial gap bound `D ≥ ψ_0(X_0) - ψ_0⋆`, running
averaged PSG in `K = epochCountGap` epochs with geometric step-decay achieves
`𝔼[ψ_T(X_K) - ψ_T⋆] ≤ 11 * (1 / 2 + 250^(1/3)) * GHat` at horizon `T = totalHorizonGap` bounded by
`49 * ((L / μHat) * max(log(L * D / σ^2), 0) + σ^2 / (μHat * GHat))`. -/
theorem time_to_track_gap_exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch zEpoch : ℕ → ℕ → Ω → H} {X xBar : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) (hD_pos : 0 < D) (hD0 : ∀ ω,
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D)
    (hrun : ∀ ω, IsEpochAvgPSGRunGap (μ - 2 * γ) μ L ΔBar σ D r₀ (fun k s ↦ gEpoch k s ω)
      (fun k s ↦ xEpoch k s ω) (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hℱ0 : ℱ 0 = ⊥)
    (hx_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s ≤ epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      StronglyMeasurable[ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)] (xEpoch k s))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      StronglyMeasurable[ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s + 1)] (zEpoch k s))
    (hz_cond : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      P[zEpoch k s | ℱ (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)] =ᵐ[P] 0)
    (hz_eq : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      ∀ ω, zEpoch k s ω = gradf ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s)
        (xEpoch k s ω) (xEpoch k s ω) - gEpoch k s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i t, i < t → IsGradDriftBdd (gradf ω) i t)
    (hnoise : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ s < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      Integrable (fun ω ↦ ‖zEpoch k s ω‖ ^ 2) P ∧ ∫ ω, ‖zEpoch k s ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hdrift : ∀ i t, i < t → Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
      ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)
    (horth : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, ∀ i < epochLenGap (μ - 2 * γ) L ΔBar σ D k,
      ∀ s, i < s → Integrable (fun ω ↦
        ⟪zEpoch k i ω, xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s) ω⟫_ℝ) P ∧
      ∫ ω, ⟪zEpoch k i ω, xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k + s) ω⟫_ℝ ∂P = 0)
    (hMeas_curr : ∀ k ≤ epochCountGap (μ - 2 * γ) L ΔBar σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D k) (xBar (epochStartGap
        (μ - 2 * γ) L ΔBar σ D k) ω)) r₀ (X k ω) - compMinVal (f ω (epochStartGap (μ - 2 * γ) L
        ΔBar σ D k) (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D k) ω)) r₀) P)
    (hMeas_prev : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap (μ - 2 * γ) L ΔBar σ D (k + 1)) (xBar (epochStartGap
        (μ - 2 * γ) L ΔBar σ D (k + 1)) ω)) r₀ (X k ω) - compMinVal (f ω (epochStartGap (μ - 2 * γ)
        L ΔBar σ D (k + 1)) (xBar (epochStartGap (μ - 2 * γ) L ΔBar σ D (k + 1)) ω)) r₀) P) :
    let μHat := μ - 2 * γ; let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    let K := epochCountGap μHat L ΔBar σ; let T := totalHorizonGap μHat L ΔBar σ D
    (T : ℝ) ≤ 49 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μHat * GHat)) ∧
      (L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μHat * GHat) ≤
        (L / μHat) * max (Real.log (D / GHat)) 0 + σ ^ 2 / (μHat * GHat) ∧
      ∫ ω, (TauCeti.compositeObj (f ω T (xBar T ω)) r₀ (X K ω) -
        compMinVal (f ω T (xBar T ω)) r₀) ∂P ≤ 11 * (1 / 2 + (250 : ℝ) ^ ((1 : ℝ) / 3)) * GHat := by
  intro μHat GHat K T; have hμHat_pos : 0 < μHat := sub_pos.2 (by linarith)
  obtain ⟨ω₀⟩ := not_isEmpty_iff.1 fun (h : IsEmpty Ω) ↦ (zero_ne_one : (0 : ENNReal) ≠ 1) <| by
    simpa [Set.univ_eq_empty_iff.2 h] using measure_univ (μ := P)
  have hL := (hf ω₀ 0 0).pos_L
  have hμL : μHat ≤ L := by have := (hf ω₀ 0 0).mu_le_L; dsimp only [μHat]; linarith
  obtain ⟨hT1, hT2⟩ := totalHorizonGap_le hμHat_pos hL hμL hΔ hσ hD_pos hlow
  have hK_pos : 0 < K := by have := three_le_epochCountGap hμHat_pos hL hΔ hσ hlow; omega
  have hx0_bot : StronglyMeasurable[⊥] (X 0) := by
    have h0 := hx_meas 0 hK_pos 0 (Nat.zero_le _)
    rwa [epochStartGap_zero, Nat.add_zero, hℱ0,
      show xEpoch 0 0 = X 0 from funext fun ω ↦ (hrun ω).xEpoch_zero hK_pos] at h0
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 hx0_bot
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 (by have h0 := hxBar_meas 0; rwa [hℱ0] at h0)
  have htrack := integral_gap_epochStartGap_le hf hr hγ0 hγ hγlip hxBar hx0_dom hlow hD_pos hD0
    hrun hx_meas hxBar_meas hz_meas hz_cond (by rw [hc₁]; exact memLp_const c₁)
    (by rw [hc₂]; exact memLp_const c₂) hz_eq hΔ hσ hbdd hnoise hdrift horth hMeas_curr hMeas_prev
    (by omega : 1 ≤ K) le_rfl
  have hlast := epochTrackBoundGap_last_le hμHat_pos hL hΔ hσ hlow
  refine ⟨hT1, hT2, ?_⟩; simpa only [T, totalHorizonGap_def] using htrack.trans (by linarith)

end StepDecayScheduleGap

end Papers.arxiv_2108_07356
