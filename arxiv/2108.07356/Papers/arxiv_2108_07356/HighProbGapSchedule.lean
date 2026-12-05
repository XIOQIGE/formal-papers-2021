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

public import Papers.arxiv_2108_07356.HighProbGap
public import Papers.arxiv_2108_07356.ValueEpochSchedule
public import Papers.arxiv_2108_07356.ExpectationSpecializations

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Step-Decay High-Probability Value Tracking Schedule (`arxiv-2108.07356`)

Geometrically decaying epoch step-size schedule, double-logarithmic horizon bounds, inductive
high-probability per-epoch equilibrium value tracking recursion, and high-probability
time-to-track guarantees for averaged decision-dependent proximal stochastic gradient under
sub-exponential gradient drift and conditional norm-sub-Gaussian noise, formalizing Joshua Cutler,
Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023) under standard Lean axioms.

## Main declarations

* `epochLenGapHP`, `epochStartGapHP`, `totalHorizonGapHP`, `IsEpochAvgPSGRunGapHP`,
  `epochTrackBoundGapHP`: high-probability step-decay epoch lengths `T_0` and
  `T_k = ⌈2 * max(log(4 * c * log(e / δ)), 0) / (μHat * η_k)⌉`, epoch start indices, total
  horizon, restarted averaged PSG run predicate, and per-epoch error scale `Ĝ_k`.
* `totalHorizonGapHP_le`, `prob_gap_epochStartGapHP_le`, `time_to_track_gap_hp2` (Theorem 23 /
  `thm:time_to_track_gap_hp2` & Appendix B.4 / `pf:time_to_track_gap_hp2`): explicit horizon bounds,
  inductive bad-event union bound at confidence `1 - k * δ`, and high-probability time-to-track
  guarantee with explicit constants `217`, `27552`, and `82656 * (1 / 2 + (27 / 4)^(1/3))`.
* `gap_schedule_high_prob_dec`, `gap_schedule_high_prob_dec_of_const_init` (Theorem 16 /
  `thm:gap_schedulhp2dec`): schedule-existence high-probability time-to-track guarantee expressed
  in terms of `asympGapError` and `max (log (D₀ / G_asymp)) 0` (respectively literal
  `ψ_0(X_0) - ψ_0⋆` under constant initialization).

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 5.3 (`thm:gap_schedulhp2dec` / Theorem 16): `gap_schedule_high_prob_dec`,
  `gap_schedule_high_prob_dec_of_const_init`.
* Section 6.4 (`thm:time_to_track_gap_hp2` / Theorem 23): `epochLenGapHP`, `epochStartGapHP`,
  `totalHorizonGapHP`, `IsEpochAvgPSGRunGapHP`, `time_to_track_gap_hp2`.
* Appendix B.4 (`pf:time_to_track_gap_hp2`): `epochTrackBoundGapHP`, `totalHorizonGapHP_le`,
  `prob_gap_epochStartGapHP_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### High-Probability Value-Tracking Step-Decay Schedule API -/

section ScheduleDefs

/-- High-probability epoch length `T_k` for averaged decision-dependent PSG:
`T_0 = ⌈(4 * L / μHat) * max(log(L * D / σ^2), 0)⌉` and
`T_{k+1} = ⌈2 * max(log(4 * c * log(e / δ)), 0) / (μHat * epochStepGap ... (k + 1))⌉`. -/
def epochLenGapHP (c μHat L ΔBar σ D δ : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil ((4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0)
  | k + 1 => Nat.ceil (2 * max (Real.log (4 * c * Real.log (Real.exp 1 / δ))) 0 /
      (μHat * epochStepGap μHat L ΔBar σ (k + 1)))

@[simp, grind =]
theorem epochLenGapHP_zero (c μHat L ΔBar σ D δ : ℝ) :
    epochLenGapHP c μHat L ΔBar σ D δ 0 =
      Nat.ceil ((4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0) := by rfl

@[simp, grind =]
theorem epochLenGapHP_succ (c μHat L ΔBar σ D δ : ℝ) (k : ℕ) :
    epochLenGapHP c μHat L ΔBar σ D δ (k + 1) =
      Nat.ceil (2 * max (Real.log (4 * c * Real.log (Real.exp 1 / δ))) 0 /
        (μHat * epochStepGap μHat L ΔBar σ (k + 1))) := by rfl

/-- Starting global iteration index `t_k = ∑ j ∈ Finset.range k, T_j` of epoch `k` under the
high-probability value-tracking step-decay schedule. -/
def epochStartGapHP (c μHat L ΔBar σ D δ : ℝ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, epochLenGapHP c μHat L ΔBar σ D δ j

/-- Unfolding identity for `epochStartGapHP`. -/
theorem epochStartGapHP_def (c μHat L ΔBar σ D δ : ℝ) (k : ℕ) :
    epochStartGapHP c μHat L ΔBar σ D δ k =
      ∑ j ∈ Finset.range k, epochLenGapHP c μHat L ΔBar σ D δ j := by rfl

/-- Exact equality `epochStartGapHP c ... k = restartedEpochStart (epochLenGapHP c ...) k`. -/
theorem epochStartGapHP_eq_restartedEpochStart (c μHat L ΔBar σ D δ : ℝ) (k : ℕ) :
    epochStartGapHP c μHat L ΔBar σ D δ k =
      restartedEpochStart (epochLenGapHP c μHat L ΔBar σ D δ) k := by
  rw [epochStartGapHP_def, restartedEpochStart_def]

@[simp, grind =]
theorem epochStartGapHP_zero (c μHat L ΔBar σ D δ : ℝ) :
    epochStartGapHP c μHat L ΔBar σ D δ 0 = 0 := by
  simp [epochStartGapHP_def]

/-- Recurrence `epochStartGapHP ... (k + 1) = epochStartGapHP ... k + epochLenGapHP ... k`. -/
theorem epochStartGapHP_succ (c μHat L ΔBar σ D δ : ℝ) (k : ℕ) :
    epochStartGapHP c μHat L ΔBar σ D δ (k + 1) =
      epochStartGapHP c μHat L ΔBar σ D δ k + epochLenGapHP c μHat L ΔBar σ D δ k := by
  simp [epochStartGapHP_def, Finset.sum_range_succ]

/-- Monotonicity of `epochStartGapHP` with respect to the epoch index `k`. -/
theorem epochStartGapHP_mono (c μHat L ΔBar σ D δ : ℝ) :
    Monotone (epochStartGapHP c μHat L ΔBar σ D δ) := by
  intro _ _ hab
  simp only [epochStartGapHP_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Total iteration horizon `T = epochStartGapHP c ... (epochCountGap μHat L ΔBar σ)` of the
high-probability value-tracking step-decay schedule. -/
def totalHorizonGapHP (c μHat L ΔBar σ D δ : ℝ) : ℕ :=
  epochStartGapHP c μHat L ΔBar σ D δ (epochCountGap μHat L ΔBar σ)

/-- Unfolding identity for `totalHorizonGapHP`. -/
theorem totalHorizonGapHP_def (c μHat L ΔBar σ D δ : ℝ) :
    totalHorizonGapHP c μHat L ΔBar σ D δ =
      epochStartGapHP c μHat L ΔBar σ D δ (epochCountGap μHat L ΔBar σ) := by rfl

/-- Restarted multi-epoch averaged PSG trajectory under the high-probability step-decay value
schedule `(epochCountGap, epochStepGap, epochLenGapHP)`. -/
def IsEpochAvgPSGRunGapHP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c μHat μ L ΔBar σ D δ : ℝ) (r₀ : H → EReal) (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H)
    (X : ℕ → H) : Prop :=
  IsRestartedAvgPSGRun μHat μ (epochCountGap μHat L ΔBar σ) (epochStepGap μHat L ΔBar σ)
    (epochLenGapHP c μHat L ΔBar σ D δ) r₀ gEpoch xEpoch xhatEpoch X

/-- Unfolding identity for `IsEpochAvgPSGRunGapHP`. -/
theorem isEpochAvgPSGRunGapHP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c μHat μ L ΔBar σ D δ : ℝ) (r₀ : H → EReal) (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H)
    (X : ℕ → H) :
    IsEpochAvgPSGRunGapHP c μHat μ L ΔBar σ D δ r₀ gEpoch xEpoch xhatEpoch X =
      IsRestartedAvgPSGRun μHat μ (epochCountGap μHat L ΔBar σ) (epochStepGap μHat L ΔBar σ)
        (epochLenGapHP c μHat L ΔBar σ D δ) r₀ gEpoch xEpoch xhatEpoch X := by rfl

/-- Logical characterization of `IsEpochAvgPSGRunGapHP`. -/
@[simp, grind =]
theorem isEpochAvgPSGRunGapHP_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c μHat μ L ΔBar σ D δ : ℝ} {r₀ : H → EReal} {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H}
    {X : ℕ → H} :
    IsEpochAvgPSGRunGapHP c μHat μ L ΔBar σ D δ r₀ gEpoch xEpoch xhatEpoch X ↔
      ∀ k < epochCountGap μHat L ΔBar σ,
        IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ epochStepGap μHat L ΔBar σ k)
          (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
        xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (epochLenGapHP c μHat L ΔBar σ D δ k) := by
  rw [isEpochAvgPSGRunGapHP_def, isRestartedAvgPSGRun_iff]

/-- Underlying `IsAvgPSGRun` property on epoch `k`. -/
theorem IsEpochAvgPSGRunGapHP.isAvgPSGRun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c μHat μ L ΔBar σ D δ : ℝ} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGapHP c μHat μ L ΔBar σ D δ r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) :
    IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ epochStepGap μHat L ΔBar σ k)
      (gEpoch k) (xEpoch k) (xhatEpoch k) :=
  ((isEpochAvgPSGRunGapHP_iff.1 h) k hk).1

/-- Epoch initial state `xEpoch k 0 = X k`. -/
theorem IsEpochAvgPSGRunGapHP.xEpoch_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c μHat μ L ΔBar σ D δ : ℝ} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGapHP c μHat μ L ΔBar σ D δ r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) :
    xEpoch k 0 = X k :=
  ((isEpochAvgPSGRunGapHP_iff.1 h) k hk).2.1

/-- Epoch output transition `X (k + 1) = xhatEpoch k (epochLenGapHP ... k)`. -/
theorem IsEpochAvgPSGRunGapHP.X_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c μHat μ L ΔBar σ D δ : ℝ} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H}
    (h : IsEpochAvgPSGRunGapHP c μHat μ L ΔBar σ D δ r₀ gEpoch xEpoch xhatEpoch X)
    {k : ℕ} (hk : k < epochCountGap μHat L ΔBar σ) :
    X (k + 1) = xhatEpoch k (epochLenGapHP c μHat L ΔBar σ D δ k) :=
  ((isEpochAvgPSGRunGapHP_iff.1 h) k hk).2.2

/-- High-probability per-epoch tracking-error ceiling
`Ĝ_k = η_k * σ^2 + ΔBar^2 / (μHat * ηHatStar^2)`. -/
def epochTrackBoundGapHP (μHat L ΔBar σ : ℝ) (k : ℕ) : ℝ :=
  epochStepGap μHat L ΔBar σ k * σ ^ 2 +
    ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2)

/-- Unfolding identity for `epochTrackBoundGapHP`. -/
theorem epochTrackBoundGapHP_def (μHat L ΔBar σ : ℝ) (k : ℕ) :
    epochTrackBoundGapHP μHat L ΔBar σ k =
      epochStepGap μHat L ΔBar σ k * σ ^ 2 +
        ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by
  rfl

end ScheduleDefs

/-! ### Step-Size, Decay, and Double-Logarithmic Horizon Bounds (`pf:time_to_track_gap_hp2`) -/

section HorizonAndDecayBounds

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

private lemma gHat_cube {μHat ΔBar σ : ℝ} (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    (μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 =
      μHat ^ 3 * (ΔBar * σ ^ 2 / μHat ^ 2) ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast ((ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_mul (by positivity)]
  norm_num

private lemma ratio_gt_two_gap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    2 < (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
  have h2c : 1 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]
    norm_num
  have hprod : (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) *
      (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, rpow_one_third_cube (by positivity), rpow_one_third_cube (by positivity),
      rpow_one_third_cube (by norm_num)]
    field_simp [hμHat.ne', hΔ.ne', hσ.ne']
  have hm := mul_lt_mul_of_pos_right ((isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow)
    (Real.rpow_pos_of_pos (by positivity : 0 < σ ^ 2 * μHat / ΔBar ^ 2) ((1 : ℝ) / 3))
  rw [hprod] at hm
  linarith [h2c, mul_lt_mul_of_pos_left hm two_pos,
    show 2 * ((1 / (2 * L)) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) by ring]

private lemma ceil_pow_two_bounds_gap {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let K := epochCountGap μHat L ΔBar σ
    let r := (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
    r ≤ (2 : ℝ) ^ (K - 1) ∧ (2 : ℝ) ^ (K - 2) < r := by
  intro K r
  have hr_gt2 := ratio_gt_two_gap hμHat hL hΔ hσ hlow
  have hr_pos : 0 < r := by linarith
  have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
  have hceil_eq : K - 1 = Nat.ceil (Real.logb 2 r) := by
    dsimp only [K, r, epochCountGap_def]; omega
  refine ⟨by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hr_pos, hceil_eq]
    exact Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (Real.logb_pos (b := 2) (x := r) (by norm_num) (by linarith)).le
  rw [← hceil_eq, show K - 1 = (K - 2) + 1 by omega, Nat.cast_add, Nat.cast_one] at hlt
  rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt (by norm_num) hr_pos]
  linarith

private lemma epochCountGap_le_three_mul_logb {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    (epochCountGap μHat L ΔBar σ : ℝ) ≤
      3 * Real.logb 2 ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) := by
  set r := (1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
  have hr_gt2 := ratio_gt_two_gap hμHat hL hΔ hσ hlow
  have hlog : 1 < Real.logb 2 r := (Real.logb_self_eq_one (by norm_num)).symm.trans_lt
    (Real.logb_lt_logb (by norm_num) (by norm_num) hr_gt2)
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 r)
  rw [epochCountGap_def, Nat.cast_add, Nat.cast_one]
  linarith

private lemma epochStepGap_bounds {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
    ηStar < epochStepGap μHat L ΔBar σ k ∧ epochStepGap μHat L ΔBar σ k ≤ 1 / (2 * L) ∧
      (1 / (2 * L)) / 2 ^ k ≤ epochStepGap μHat L ΔBar σ k := by
  intro ηStar
  have hηStar_lt : ηStar < 1 / (2 * L) := (isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow
  induction k with
  | zero =>
      simp only [epochStepGap_zero, pow_zero, div_one]
      exact ⟨hηStar_lt, le_rfl, le_rfl⟩
  | succ k ih =>
      rw [epochStepGap_succ, pow_succ 2 k]
      have hdiv : 1 / (2 * L) / (2 ^ k * 2) = (1 / (2 * L) / 2 ^ k) / 2 := by ring
      have hηStar_nn : 0 ≤ ηStar := by positivity
      dsimp only [ηStar] at *
      exact ⟨by linarith [ih.1], by linarith [ih.2.1, hηStar_lt], by linarith [ih.2.2, hdiv]⟩

private lemma l_mul_gHat_lt_sigma_sq {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    L * GHat < σ ^ 2 := by
  intro GHat
  have hlt3 : 2 * ΔBar ^ 2 / (μHat * σ ^ 2) < 1 / (8 * L ^ 3) := by
    have hp := pow_lt_pow_left₀ ((isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow)
      (by positivity) (by norm_num : 3 ≠ 0)
    rw [rpow_one_third_cube (by positivity)] at hp
    exact hp.trans_eq (by ring)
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

private lemma l_mul_asympGapError_lt_sigma_sq {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    L * asympGapError μHat L ΔBar σ < σ ^ 2 := by
  have hlt : L * ((27 / 4 : ℝ) ^ ((1 : ℝ) / 3) *
      (μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3))) < σ ^ 2 := by
    have hlt3 : 2 * ΔBar ^ 2 / (μHat * σ ^ 2) < 1 / (8 * L ^ 3) := by
      have hp := pow_lt_pow_left₀ ((isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow)
        (by positivity) (by norm_num : 3 ≠ 0)
      rw [rpow_one_third_cube (by positivity)] at hp
      exact hp.trans_eq (by ring)
    have h16 : 16 * L ^ 3 * ΔBar ^ 2 < μHat * σ ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt3
      linarith
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1
    rw [mul_pow, mul_pow, rpow_one_third_cube (by norm_num), gHat_cube hμHat hΔ hσ,
      show L ^ 3 * ((27 / 4 : ℝ) * (μHat ^ 3 * (ΔBar * σ ^ 2 / μHat ^ 2) ^ 2)) =
        ((27 / 4 : ℝ) * L ^ 3 * ΔBar ^ 2 * σ ^ 4) / μHat by field_simp [hμHat.ne'],
      div_lt_iff₀ hμHat]
    have h27 : (27 / 4 : ℝ) * L ^ 3 * ΔBar ^ 2 ≤ 16 * L ^ 3 * ΔBar ^ 2 := by
      have hnn : 0 ≤ L ^ 3 * ΔBar ^ 2 := by positivity
      linarith
    linarith [mul_lt_mul_of_pos_right (h27.trans_lt h16) (by positivity : 0 < σ ^ 4),
      show (σ ^ 2) ^ 3 * μHat = μHat * σ ^ 2 * σ ^ 4 by ring]
  rwa [← asympGapError_of_isLowDriftToNoiseGap hμHat hL hΔ hσ hlow] at hlt

private lemma sigma_sq_div_muHat_GHat_eq {μHat ΔBar σ : ℝ}
    (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    σ ^ 2 / (μHat * GHat) = (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μHat := by
  intro GHat
  have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
  rw [div_pow, div_pow, mul_pow, gHat_cube hμHat hΔ hσ, rpow_one_third_cube (by positivity)]
  field_simp [hμHat.ne', hΔ.ne', hσ.ne']

private lemma one_lt_log_exp_one_div {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 < Real.log (Real.exp 1 / δ) := by
  have hlt : Real.exp 1 < Real.exp 1 / δ := by
    simpa only [div_one] using div_lt_div_of_pos_left (Real.exp_pos 1) hδ.1 hδ.2
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt

private lemma max_log_four_mul_27552_le {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    max (Real.log (4 * 27552 * Real.log (Real.exp 1 / δ))) 0 ≤
      13 * max 1 (Real.log (Real.log (Real.exp 1 / δ))) := by
  have hlog_gt1 := one_lt_log_exp_one_div hδ
  have hlog_pos : 0 < Real.log (Real.exp 1 / δ) := zero_lt_one.trans hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (Real.exp 1 / δ)) := Real.log_pos hlog_gt1
  have hc_lt_exp : (110208 : ℝ) < Real.exp 12 := by
    have h := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9 :
      (2.71 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 12 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    have hnum : (110208 : ℝ) < (2.71 : ℝ) ^ 12 := by norm_num
    linarith [hnum, show ((12 : ℕ) : ℝ) * 1 = 12 by norm_num]
  have hlog_c : Real.log 110208 < 12 := by
    rw [← Real.log_exp 12]
    exact Real.log_lt_log (by norm_num) hc_lt_exp
  have harg_eq : 4 * 27552 * Real.log (Real.exp 1 / δ) = 110208 * Real.log (Real.exp 1 / δ) := by
    ring
  rw [harg_eq, max_eq_left (Real.log_nonneg (by nlinarith)),
    Real.log_mul (by norm_num) hlog_pos.ne']
  set M := max (1 : ℝ) (Real.log (Real.log (Real.exp 1 / δ)))
  have h1M : 1 ≤ M := le_max_left _ _
  have h2M : Real.log (Real.log (Real.exp 1 / δ)) ≤ M := le_max_right _ _
  exact (add_le_add hlog_c.le h2M).trans (by linarith only [h1M])

/-- Horizon upper bounds for the high-probability value-tracking step-decay schedule in the low
drift-to-noise regime (`c = 27552`, `δ ∈ (0, 1)`). -/
theorem totalHorizonGapHP_le {μHat L ΔBar σ D δ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hμL : μHat ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hD : 0 < D)
    (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (hδ : δ ∈ Set.Ioo 0 1) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    let M := max (1 : ℝ) (Real.log (Real.log (Real.exp 1 / δ)))
    (totalHorizonGapHP 27552 μHat L ΔBar σ D δ : ℝ) ≤
        217 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + (σ ^ 2 / (μHat * GHat)) * M) ∧
      (L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + (σ ^ 2 / (μHat * GHat)) * M ≤
        (L / μHat) * max (Real.log (D / GHat)) 0 + (σ ^ 2 / (μHat * GHat)) * M := by
  intro GHat M
  have hG_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hratio_eq := sigma_sq_div_muHat_GHat_eq hμHat hΔ hσ
  dsimp only at hratio_eq
  have hratio_gt : 2 < σ ^ 2 / (μHat * GHat) := by
    have hr := ratio_gt_two_gap hμHat hL hΔ hσ hlow
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hL] at hr
    rw [hratio_eq, lt_div_iff₀ hμHat]
    linarith
  set K := epochCountGap μHat L ΔBar σ
  have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
  have hT0_le : (epochLenGapHP 27552 μHat L ΔBar σ D δ 0 : ℝ) ≤
      (4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 + (σ ^ 2 / (μHat * GHat)) * M := by
    rw [epochLenGapHP_zero]
    have hnn : 0 ≤ (4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    have h1_lt_prod : 1 < (σ ^ 2 / (μHat * GHat)) * M :=
      one_lt_mul_of_lt_of_le (by linarith) hM_ge1
    linarith [Nat.ceil_lt_add_one hnn, h1_lt_prod]
  have hlog_bd := max_log_four_mul_27552_le hδ
  have hTk_le : ∀ k, 1 ≤ k → (epochLenGapHP 27552 μHat L ΔBar σ D δ k : ℝ) ≤
      27 * M / (μHat * epochStepGap μHat L ΔBar σ k) := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [epochLenGapHP_succ]
    have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow (j + 1)
    have hη_pos : 0 < epochStepGap μHat L ΔBar σ (j + 1) :=
      (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
    have hμη : μHat * epochStepGap μHat L ΔBar σ (j + 1) ≤ 1 / 2 := by
      have := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
      rwa [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at this
    have hden_pos : 0 < μHat * epochStepGap μHat L ΔBar σ (j + 1) := mul_pos hμHat hη_pos
    have hceil := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * max (Real.log (4 * 27552 * Real.log (Real.exp 1 / δ))) 0 /
        (μHat * epochStepGap μHat L ΔBar σ (j + 1)))
    have h1_lt : 1 < M / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) :=
      (lt_div_iff₀ hden_pos).2 (by linarith)
    have hnum_le := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_bd zero_le_two) hden_pos.le
    linarith [hceil, hnum_le, h1_lt,
      show 2 * (13 * M) / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) +
          M / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) =
        27 * M / (μHat * epochStepGap μHat L ΔBar σ (j + 1)) by ring]
  have hsum_inv : ∑ k ∈ Finset.Ico 1 K, (1 / epochStepGap μHat L ΔBar σ k) ≤
      8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
    have hsum1 : ∑ k ∈ Finset.Ico 1 K, 1 / epochStepGap μHat L ΔBar σ k ≤
        2 * L * ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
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
  have hsum_tail : ∑ k ∈ Finset.Ico 1 K, (epochLenGapHP 27552 μHat L ΔBar σ D δ k : ℝ) ≤
      216 * ((σ ^ 2 / (μHat * GHat)) * M) := by
    have h1 : ∑ k ∈ Finset.Ico 1 K, (epochLenGapHP 27552 μHat L ΔBar σ D δ k : ℝ) ≤
        (27 * M / μHat) * ∑ k ∈ Finset.Ico 1 K, 1 / epochStepGap μHat L ΔBar σ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        (hTk_le k (Finset.mem_Ico.1 hk).1).trans_eq (by ring)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
    rwa [show (27 * M / μHat) * (8 * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      216 * (((σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μHat) * M) by ring,
      ← hratio_eq] at h2
  have hT_split : (totalHorizonGapHP 27552 μHat L ΔBar σ D δ : ℝ) =
      (epochLenGapHP 27552 μHat L ΔBar σ D δ 0 : ℝ) +
        ∑ k ∈ Finset.Ico 1 K, (epochLenGapHP 27552 μHat L ΔBar σ D δ k : ℝ) := by
    rw [totalHorizonGapHP_def, epochStartGapHP_def,
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < K)]
    push_cast; rfl
  have hlog_nn : 0 ≤ (L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  have h4coef : (4 * L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 =
      4 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0) := by ring
  refine ⟨by linarith [hT_split, hT0_le, hsum_tail, h4coef], ?_⟩
  have hlt_sig := l_mul_gHat_lt_sigma_sq hμHat hL hΔ hσ hlow
  dsimp only at hlt_sig
  have hdiv_le : L * D / σ ^ 2 ≤ D / GHat := by
    have hinv : L / σ ^ 2 ≤ 1 / GHat :=
      (div_le_div_iff₀ (sq_pos_of_pos hσ) hG_pos).2 (by linarith [hlt_sig])
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hinv hD.le
  have hmax := max_le_max (Real.log_le_log (by positivity) hdiv_le) (le_refl (0 : ℝ))
  linarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ L / μHat)]

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ Real.exp (-u * (n : ℝ)) := by
  simpa only [← Real.exp_nat_mul, mul_comm (n : ℝ) (-u)] using pow_le_pow_left₀
    (by linarith : 0 ≤ 1 - u) (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) n

private lemma epoch_zero_hp_gap_decay_le {μHat L ΔBar σ D : ℝ}
    (hμHat : 0 < μHat) (hL : 0 < L) (hμL : μHat ≤ L) (hσ : 0 < σ) (hD : 0 < D) :
    (1 - μHat * epochStepGap μHat L ΔBar σ 0 / 2) ^
        (epochLenGapHP 27552 μHat L ΔBar σ D 1 0) * D ≤
      2 * epochStepGap μHat L ΔBar σ 0 * σ ^ 2 := by
  have hη₀ : epochStepGap μHat L ΔBar σ 0 = 1 / (2 * L) := rfl
  rw [show 2 * epochStepGap μHat L ΔBar σ 0 * σ ^ 2 = σ ^ 2 / L by
    rw [hη₀]; field_simp [hL.ne']]
  by_cases hD_le : D ≤ σ ^ 2 / L
  · have hle : L * D / σ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hσ)).2 <| by
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_le_mul_of_nonneg_left hD_le hL.le
    rw [epochLenGapHP_zero, max_eq_right (Real.log_nonpos (by positivity) hle), mul_zero,
      Nat.ceil_zero, pow_zero, one_mul]
    exact hD_le
  · have harg : 1 < L * D / σ ^ 2 := (one_lt_div (sq_pos_of_pos hσ)).2 <| by
      simpa only [mul_div_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left (not_le.1 hD_le) hL
    have hceil : (4 * L / μHat) * Real.log (L * D / σ ^ 2) ≤
        (epochLenGapHP 27552 μHat L ΔBar σ D 1 0 : ℝ) := by
      rw [epochLenGapHP_zero, max_eq_left (Real.log_pos harg).le]; exact Nat.le_ceil _
    have hμη : μHat * epochStepGap μHat L ΔBar σ 0 / 2 ≤ 1 := by
      rw [hη₀]; have := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
      rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at this; linarith
    have hmul_le : Real.log (L * D / σ ^ 2) ≤
        μHat * epochStepGap μHat L ΔBar σ 0 / 2 *
          (epochLenGapHP 27552 μHat L ΔBar σ D 1 0 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ μHat * (1 / (2 * L)) / 2)
      rwa [← hη₀, show μHat * epochStepGap μHat L ΔBar σ 0 / 2 *
        ((4 * L / μHat) * Real.log (L * D / σ ^ 2)) = Real.log (L * D / σ ^ 2) by
        rw [hη₀]; field_simp [hμHat.ne', hL.ne']; ring] at hm
    have hexp : Real.exp (-(μHat * epochStepGap μHat L ΔBar σ 0 / 2) *
        (epochLenGapHP 27552 μHat L ΔBar σ D 1 0 : ℝ)) ≤ σ ^ 2 / (L * D) :=
      (Real.exp_le_exp.2 (by linarith :
        -(μHat * epochStepGap μHat L ΔBar σ 0 / 2) *
          (epochLenGapHP 27552 μHat L ΔBar σ D 1 0 : ℝ) ≤ -Real.log (L * D / σ ^ 2))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (mul_le_mul_of_nonneg_right ((one_sub_pow_le_exp_neg hμη _).trans hexp) hD.le).trans_eq
      (by field_simp [hD.ne'])

private lemma epochLenGapHP_zero_indep_delta (c μHat L ΔBar σ D δ₁ δ₂ : ℝ) :
    epochLenGapHP c μHat L ΔBar σ D δ₁ 0 = epochLenGapHP c μHat L ΔBar σ D δ₂ 0 := by
  simp only [epochLenGapHP_zero]

private lemma epoch_succ_hp_gap_decay_le {c μHat L ΔBar σ D δ : ℝ} (hc : 1 ≤ c)
    (hμHat : 0 < μHat) (hL : 0 < L) (hμL : μHat ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (hδ : δ ∈ Set.Ioo 0 1) (k : ℕ) (hk : 1 ≤ k) :
    (1 - μHat * epochStepGap μHat L ΔBar σ k / 2) ^ (epochLenGapHP c μHat L ΔBar σ D δ k) ≤
      1 / (4 * c * Real.log (Real.exp 1 / δ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow (j + 1)
  have hη_pos : 0 < epochStepGap μHat L ΔBar σ (j + 1) :=
    (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
  have hμη : μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2 ≤ 1 := by
    have h1 := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
    rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1; linarith
  have hpow := one_sub_pow_le_exp_neg hμη (epochLenGapHP c μHat L ΔBar σ D δ (j + 1))
  have hlog_gt1 := one_lt_log_exp_one_div hδ
  have harg_pos : 0 < 4 * c * Real.log (Real.exp 1 / δ) := by positivity
  have harg_ge1 : 1 ≤ 4 * c * Real.log (Real.exp 1 / δ) := by nlinarith
  have hmax_eq : max (Real.log (4 * c * Real.log (Real.exp 1 / δ))) 0 =
      Real.log (4 * c * Real.log (Real.exp 1 / δ)) :=
    max_eq_left (Real.log_nonneg harg_ge1)
  have hceil : 2 * Real.log (4 * c * Real.log (Real.exp 1 / δ)) /
      (μHat * epochStepGap μHat L ΔBar σ (j + 1)) ≤
      (epochLenGapHP c μHat L ΔBar σ D δ (j + 1) : ℝ) := by
    rw [epochLenGapHP_succ, hmax_eq]; exact Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_left hceil
    (by positivity : 0 ≤ μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2)
  rw [show μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2 *
      (2 * Real.log (4 * c * Real.log (Real.exp 1 / δ)) /
        (μHat * epochStepGap μHat L ΔBar σ (j + 1))) =
      Real.log (4 * c * Real.log (Real.exp 1 / δ)) by
      field_simp [hμHat.ne', hη_pos.ne']] at hm
  exact hpow.trans ((Real.exp_le_exp.2 (by linarith :
    -(μHat * epochStepGap μHat L ΔBar σ (j + 1) / 2) *
        (epochLenGapHP c μHat L ΔBar σ D δ (j + 1) : ℝ) ≤
      -Real.log (4 * c * Real.log (Real.exp 1 / δ)))).trans_eq
    (by rw [Real.exp_neg, Real.exp_log harg_pos, one_div]))

private lemma epochTrackBoundGapHP_prev_le {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hΔ : 0 < ΔBar)
    (hσ : 0 < σ) (k : ℕ) :
    epochTrackBoundGapHP μHat L ΔBar σ k ≤ 2 * epochTrackBoundGapHP μHat L ΔBar σ (k + 1) := by
  have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hη_le : epochStepGap μHat L ΔBar σ k ≤ 2 * epochStepGap μHat L ΔBar σ (k + 1) := by
    rw [epochStepGap_succ]; linarith
  simp only [epochTrackBoundGapHP_def]
  have hnn : 0 ≤ ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hη_le (sq_nonneg σ)]

private lemma epochTrackBoundGapHP_last_le {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    epochTrackBoundGapHP μHat L ΔBar σ (epochCountGap μHat L ΔBar σ - 1) ≤
      (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * GHat := by
  intro GHat
  set K := epochCountGap μHat L ΔBar σ
  set ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
  have hη_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hG_cube := gHat_cube hμHat hΔ hσ
  have hopt := asympGapObj_at_opt_eq hμHat hΔ hσ
  dsimp only at hopt
  rw [asympGapObj_def] at hopt
  have hdecay := epochStepGap_sub_eq μHat L ΔBar σ (K - 1)
  dsimp only at hdecay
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
  have hsplit : epochTrackBoundGapHP μHat L ΔBar σ (K - 1) =
      σ ^ 2 * (epochStepGap μHat L ΔBar σ (K - 1) - ηStar) +
        (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * GHat := by
    rw [← hopt, epochTrackBoundGapHP_def]; ring
  linarith

end HorizonAndDecayBounds

/-! ### Step-Decay High-Probability Time-to-Track (`thm:time_to_track_gap_hp2`, Thm 16) -/

section HighProbTimeToTrackGap

private lemma nonempty_of_isProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω :=
  not_isEmpty_iff.1 fun (h : IsEmpty Ω) ↦ (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) <| by
    simpa [Set.univ_eq_empty_iff.2 h] using measure_univ (μ := P)

private lemma one_sub_le_prob_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {ε : ℝ} (h : P.real Eᶜ ≤ ε) : 1 - ε ≤ P.real E := by
  have hu : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [Set.union_compl_self, probReal_univ]
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le _ _
  linarith

/-- Inductive per-epoch high-probability bad-event bound for the step-decay value schedule:
for all `1 ≤ k ≤ epochCountGap`,
`P.real {ω | 3 * 27552 * Ĝ_{k-1} * log(e / δ) < ψ_{t_k}(X_k) - ψ_{t_k}⋆} ≤ k * δ`. -/
theorem prob_gap_epochStartGapHP_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D δ : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) (hD_pos : 0 < D) (hD0 : ∀ ω,
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D)
    (hδ : δ ∈ Set.Ioo 0 1)
    (hrun : ∀ ω, IsEpochAvgPSGRunGapHP 27552 (μ - 2 * γ) μ L ΔBar σ D δ r₀
      (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
      (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hx_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ,
      ∀ s ≤ epochLenGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k,
      StronglyMeasurable[ℱ (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s)] (xEpoch k s))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (z t))
    (hz_eq : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ,
      ∀ s < epochLenGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k, ∀ ω,
      z (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s) ω =
        gradf ω (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s)
          (xEpoch k s ω) (xEpoch k s ω) - gEpoch k s ω)
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ epochCountGap (μ - 2 * γ) L ΔBar σ) :
    let μHat := μ - 2 * γ
    P.real {ω | 3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (k - 1) *
        Real.log (Real.exp 1 / δ) <
      TauCeti.compositeObj (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ k)
          (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ k) ω)) r₀ (X k ω) -
        compMinVal (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ k)
          (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ k) ω)) r₀} ≤
      (k : ℝ) * δ := by
  set μHat := μ - 2 * γ
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have hL := (hf ω₀ 0 0).pos_L
  have hμL : μHat ≤ L := by have := (hf ω₀ 0 0).mu_le_L; dsimp only [μHat]; linarith
  have hμHat_pos : 0 < μHat := hgap.1
  have hΔ : 0 < ΔBar := hgap.2.1
  have hσ : 0 < σ := hgap.2.2.1
  have hr_X : ∀ j ≤ epochCountGap μHat L ΔBar σ, ∀ ω, r₀ (X j ω) ≠ ⊤ := by
    intro j hj
    induction j with
    | zero => exact hx0_dom
    | succ j ih =>
        intro ω
        have hjlt : j < epochCountGap μHat L ΔBar σ := hj
        have hbd := epochStepGap_bounds hμHat_pos hL hΔ hσ hlow j
        rw [(hrun ω).X_succ hjlt]
        exact ((hrun ω).isAvgPSGRun hjlt).r_xhat_ne_top (hf ω 0 0) hr hγ0 hγ hbd.2.1
          ((hrun ω).xEpoch_zero hjlt ▸ ih hjlt.le ω) _
  have hlog_pos : 0 < Real.log (Real.exp 1 / δ) := zero_lt_one.trans (one_lt_log_exp_one_div hδ)
  have hstep_prob : ∀ j (hj : j < epochCountGap μHat L ΔBar σ),
      let tj := epochStartGapHP 27552 μHat L ΔBar σ D δ j
      let Tj := epochLenGapHP 27552 μHat L ΔBar σ D δ j
      let ηj := epochStepGap μHat L ΔBar σ j
      let rhs : Ω → ℝ := fun ω ↦ 27552 * ((1 - μHat * ηj / 2) ^ Tj *
        (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
          compMinVal (f ω tj (xBar tj ω)) r₀) +
        epochTrackBoundGapHP μHat L ΔBar σ j) * Real.log (Real.exp 1 / δ)
      P.real {ω | rhs ω < TauCeti.compositeObj (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ
          (j + 1)) (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀ (X (j + 1) ω) -
        compMinVal (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1))
          (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀} ≤ δ := by
    intro j hj tj Tj ηj rhs
    have hbd := epochStepGap_bounds hμHat_pos hL hΔ hσ hlow j
    have hshift := (high_prob_func_gap_dec_shift (t₀ := tj) (m := Tj) (η₀ := ηj)
      (f := f) (gradf := gradf) (r₀ := r₀) (g := gEpoch j) (x := xEpoch j)
      (xhat := xhatEpoch j) (xBar := xBar) (z := fun s ↦ z (tj + s))
      hf hr hγ0 hγ hγlip hxBar (fun ω ↦ (hrun ω).isAvgPSGRun hj)
      (fun ω ↦ (hrun ω).xEpoch_zero hj ▸ hr_X j hj.le ω) hbd.2.1 (hx_meas j hj)
      (fun s _ ↦ hxBar_meas (tj + s)) (fun s _ ↦ hz_meas (tj + s))
      (hz_eq j hj) hΔ hσ hgap.2.2.2.1 hgap.2.2.2.2.1
      (fun s hs ↦ (hgap.2.2.2.2.2 (tj + s) (tj + Tj) (Nat.add_lt_add_left hs tj)).2.1)
      (fun s hs ↦ (hgap.2.2.2.2.2 (tj + s) (tj + Tj) (Nat.add_lt_add_left hs tj)).2.2)
      ⟨hδ.1, hδ.2.le⟩).1
    dsimp only at hshift
    refine (measureReal_mono fun ω hω ↦ ?_).trans hshift
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [epochStartGapHP_succ, (hrun ω).X_succ hj] at hω
    rw [(hrun ω).xEpoch_zero hj]
    have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hdrift_le : ΔBar ^ 2 / (μHat * ηj ^ 2) ≤
        ΔBar ^ 2 / (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hηStar_pos.le hbd.1.le 2) hμHat_pos.le)
    have hrhs_le : 27552 * ((1 - μHat * ηj / 2) ^ Tj *
          (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
            compMinVal (f ω tj (xBar tj ω)) r₀) + ηj * σ ^ 2 + ΔBar ^ 2 / (μHat * ηj ^ 2)) *
          Real.log (Real.exp 1 / δ) ≤ rhs ω := by
      have h1 : (1 - μHat * ηj / 2) ^ Tj * (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
            compMinVal (f ω tj (xBar tj ω)) r₀) + ηj * σ ^ 2 + ΔBar ^ 2 / (μHat * ηj ^ 2) ≤
          (1 - μHat * ηj / 2) ^ Tj * (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
            compMinVal (f ω tj (xBar tj ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ j := by
        rw [epochTrackBoundGapHP_def]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hlog_pos.le
    exact hrhs_le.trans_lt hω
  induction k, hk1 using Nat.le_induction with
  | base =>
      have hK_pos : 0 < epochCountGap μHat L ΔBar σ :=
        Nat.lt_of_lt_of_le (by norm_num) (three_le_epochCountGap hμHat_pos hL hΔ hσ hlow)
      have hs0 := hstep_prob 0 hK_pos
      dsimp only at hs0
      simp only [Nat.cast_one, one_mul, Nat.sub_self, epochStartGapHP_zero] at hs0 ⊢
      refine (measureReal_mono fun ω hω ↦ ?_).trans hs0
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hη0_bd := epochStepGap_bounds hμHat_pos hL hΔ hσ hlow 0
      have hη0_pos : 0 < epochStepGap μHat L ΔBar σ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).trans hη0_bd.1
      have hμη0 : 0 ≤ 1 - μHat * epochStepGap μHat L ΔBar σ 0 / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
        rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1
        rw [show epochStepGap μHat L ΔBar σ 0 = 1 / (2 * L) by rfl]
        linarith
      have hpow0 := mul_le_mul_of_nonneg_left (hD0 ω)
        (pow_nonneg hμη0 (epochLenGapHP 27552 μHat L ΔBar σ D δ 0))
      have hdec0 := epoch_zero_hp_gap_decay_le (μHat := μHat) (L := L) (ΔBar := ΔBar)
        hμHat_pos hL hμL hσ hD_pos
      rw [epochLenGapHP_zero_indep_delta 27552 μHat L ΔBar σ D 1 δ] at hdec0
      have hG0_nn : 0 ≤ epochTrackBoundGapHP μHat L ΔBar σ 0 := by
        rw [epochTrackBoundGapHP_def]; positivity
      have h2G0 : 2 * epochStepGap μHat L ΔBar σ 0 * σ ^ 2 ≤
          2 * epochTrackBoundGapHP μHat L ΔBar σ 0 := by
        rw [epochTrackBoundGapHP_def]
        have hnn : 0 ≤ ΔBar ^ 2 /
            (μHat * ((2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)) ^ 2) := by positivity
        linarith
      have hrhs_le : 27552 * ((1 - μHat * epochStepGap μHat L ΔBar σ 0 / 2) ^
            (epochLenGapHP 27552 μHat L ΔBar σ D δ 0) *
          (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ 0) *
            Real.log (Real.exp 1 / δ) ≤
          3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ 0 * Real.log (Real.exp 1 / δ) := by
        have h1 : (1 - μHat * epochStepGap μHat L ΔBar σ 0 / 2) ^
              (epochLenGapHP 27552 μHat L ΔBar σ D δ 0) *
            (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ 0 ≤
            3 * epochTrackBoundGapHP μHat L ΔBar σ 0 := by linarith [hpow0, hdec0, h2G0]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
          hlog_pos.le).trans_eq (by ring)
      exact hrhs_le.trans_lt hω
  | succ j hj ih =>
      have hj_lt : j < epochCountGap μHat L ΔBar σ := hkK
      have hP1 := ih hj_lt.le
      have hP2 := hstep_prob j hj_lt
      dsimp only at hP2
      let tj := epochStartGapHP 27552 μHat L ΔBar σ D δ j
      let Tj := epochLenGapHP 27552 μHat L ΔBar σ D δ j
      let ηj := epochStepGap μHat L ΔBar σ j
      let B₁ : Set Ω := {ω | 3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (j - 1) *
          Real.log (Real.exp 1 / δ) <
        TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
          compMinVal (f ω tj (xBar tj ω)) r₀}
      let B₂ : Set Ω := {ω | 27552 * ((1 - μHat * ηj / 2) ^ Tj *
          (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
            compMinVal (f ω tj (xBar tj ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ j) *
          Real.log (Real.exp 1 / δ) <
        TauCeti.compositeObj (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1))
            (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀ (X (j + 1) ω) -
          compMinVal (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1))
            (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀}
      have hsub : {ω | 3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (j + 1 - 1) *
            Real.log (Real.exp 1 / δ) <
          TauCeti.compositeObj (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1))
              (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀ (X (j + 1) ω) -
            compMinVal (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1))
              (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ (j + 1)) ω)) r₀} ⊆ B₁ ∪ B₂ := by
        intro ω hω
        by_contra hnot
        dsimp only [B₁, B₂] at hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        rcases hnot with ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel] at hω
        have hdec := epoch_succ_hp_gap_decay_le (c := 27552) (D := D) (by norm_num)
          hμHat_pos hL hμL hΔ hσ hlow hδ j hj
        have hηj_bd := epochStepGap_bounds hμHat_pos hL hΔ hσ hlow j
        have hηj_pos : 0 < ηj := (Real.rpow_pos_of_pos (by positivity) _).trans hηj_bd.1
        have hGj_nn : 0 ≤ epochTrackBoundGapHP μHat L ΔBar σ j := by
          rw [epochTrackBoundGapHP_def]; positivity
        have hprev := epochTrackBoundGapHP_prev_le (L := L) hμHat_pos hΔ hσ (j - 1)
        rw [show (j - 1) + 1 = j by omega] at hprev
        have hgapj_nn : 0 ≤ TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
            compMinVal (f ω tj (xBar tj ω)) r₀ :=
          sub_nonneg.2 (compMinVal_le_compositeObj (hf ω tj (xBar tj ω)) hr (hr_X j hj_lt.le ω))
        have hprod1 : (1 - μHat * ηj / 2) ^ Tj *
            (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
              compMinVal (f ω tj (xBar tj ω)) r₀) ≤
            (1 / (4 * 27552 * Real.log (Real.exp 1 / δ))) *
              (3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (j - 1) *
                Real.log (Real.exp 1 / δ)) :=
          mul_le_mul hdec h1 hgapj_nn (by positivity)
        have hprod2 : (1 / (4 * 27552 * Real.log (Real.exp 1 / δ))) *
            (3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (j - 1) *
              Real.log (Real.exp 1 / δ)) ≤
            (3 / 2 : ℝ) * epochTrackBoundGapHP μHat L ΔBar σ j := by
          have heq : (1 / (4 * 27552 * Real.log (Real.exp 1 / δ))) *
              (3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (j - 1) *
                Real.log (Real.exp 1 / δ)) =
              (3 / 4 : ℝ) * epochTrackBoundGapHP μHat L ΔBar σ (j - 1) := by
            field_simp [hlog_pos.ne']
          rw [heq]; linarith
        have hbound : 27552 * ((1 - μHat * ηj / 2) ^ Tj *
              (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
                compMinVal (f ω tj (xBar tj ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ j) *
              Real.log (Real.exp 1 / δ) ≤
            3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ j * Real.log (Real.exp 1 / δ) := by
          have hinner : (1 - μHat * ηj / 2) ^ Tj *
                (TauCeti.compositeObj (f ω tj (xBar tj ω)) r₀ (X j ω) -
                  compMinVal (f ω tj (xBar tj ω)) r₀) + epochTrackBoundGapHP μHat L ΔBar σ j ≤
              3 * epochTrackBoundGapHP μHat L ΔBar σ j := by linarith [hprod1, hprod2, hGj_nn]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by norm_num))
            hlog_pos.le).trans_eq (by ring)
        exact absurd (h2.trans hbound) (not_le.2 hω)
      have hunion := (measureReal_mono hsub (measure_ne_top P (B₁ ∪ B₂))).trans
        (measureReal_union_le B₁ B₂)
      have hP1' : P.real B₁ ≤ (j : ℝ) * δ := hP1
      have hP2' : P.real B₂ ≤ δ := hP2
      have hfin : P.real B₁ + P.real B₂ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
        rw [Nat.cast_add, Nat.cast_one]; linarith [hP1', hP2']
      exact hunion.trans hfin

/-- **Theorem 23 (Time to track with high probability, `thm:time_to_track_gap_hp2`)**:
in the low drift-to-noise regime `ΔBar / σ < √(μHat / (16 * L^3))` under `HasFuncGapSubgaussian`
with positive initial gap bound `D ≥ ψ_0(X_0) - ψ_0⋆`, running restarted averaged
decision-dependent PSG along the geometric step-decay epoch schedule achieves horizon
`T = totalHorizonGapHP 27552 μHat L ΔBar σ D δ ≤ 217 * ((L / μHat) * max(log(L * D / σ^2), 0) +
(σ^2 / (μHat * GHat)) * max 1 (log(log(e / δ))))` and ensures that
`ψ_T(X_K) - ψ_T⋆ ≤ 82656 * (1 / 2 + (27 / 4)^(1/3)) * GHat * log(e / δ)` holds with
probability at least `1 - K * δ`. -/
theorem time_to_track_gap_hp2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D δ : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) (hD_pos : 0 < D) (hD0 : ∀ ω,
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D)
    (hδ : δ ∈ Set.Ioo 0 1)
    (hrun : ∀ ω, IsEpochAvgPSGRunGapHP 27552 (μ - 2 * γ) μ L ΔBar σ D δ r₀
      (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
      (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hx_meas : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ,
      ∀ s ≤ epochLenGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k,
      StronglyMeasurable[ℱ (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s)] (xEpoch k s))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (z t))
    (hz_eq : ∀ k < epochCountGap (μ - 2 * γ) L ΔBar σ,
      ∀ s < epochLenGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k, ∀ ω,
      z (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s) ω =
        gradf ω (epochStartGapHP 27552 (μ - 2 * γ) L ΔBar σ D δ k + s)
          (xEpoch k s ω) (xEpoch k s ω) - gEpoch k s ω)
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ) :
    let μHat := μ - 2 * γ
    let GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
    let K := epochCountGap μHat L ΔBar σ
    let T := totalHorizonGapHP 27552 μHat L ΔBar σ D δ
    (T : ℝ) ≤ 217 * ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 +
        (σ ^ 2 / (μHat * GHat)) * max 1 (Real.log (Real.log (Real.exp 1 / δ)))) ∧
      ((L / μHat) * max (Real.log (L * D / σ ^ 2)) 0 +
          (σ ^ 2 / (μHat * GHat)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))) ≤
        (L / μHat) * max (Real.log (D / GHat)) 0 +
          (σ ^ 2 / (μHat * GHat)) * max 1 (Real.log (Real.log (Real.exp 1 / δ)))) ∧
      1 - (K : ℝ) * δ ≤ P.real {ω |
        TauCeti.compositeObj (f ω T (xBar T ω)) r₀ (X K ω) -
          compMinVal (f ω T (xBar T ω)) r₀ ≤
        82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * GHat * Real.log (Real.exp 1 / δ)} := by
  intro μHat GHat K T
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  have hL := (hf ω₀ 0 0).pos_L
  have hμL : μHat ≤ L := by have := (hf ω₀ 0 0).mu_le_L; dsimp only [μHat]; linarith
  have hμHat_pos : 0 < μHat := hgap.1
  have hΔ : 0 < ΔBar := hgap.2.1
  have hσ : 0 < σ := hgap.2.2.1
  obtain ⟨hT1, hT2⟩ := totalHorizonGapHP_le hμHat_pos hL hμL hΔ hσ hD_pos hlow hδ
  have hK1 : 1 ≤ K := le_trans (by norm_num) (three_le_epochCountGap hμHat_pos hL hΔ hσ hlow)
  have hbad := prob_gap_epochStartGapHP_le hf hr hγ0 hγ hγlip hxBar hx0_dom hlow hD_pos hD0 hδ
    hrun hx_meas hxBar_meas hz_meas hz_eq hgap hK1 le_rfl
  have hlast := epochTrackBoundGapHP_last_le hμHat_pos hL hΔ hσ hlow
  have hlog_pos : 0 < Real.log (Real.exp 1 / δ) := zero_lt_one.trans (one_lt_log_exp_one_div hδ)
  have hcompl :
      {ω | TauCeti.compositeObj (f ω T (xBar T ω)) r₀ (X K ω) -
          compMinVal (f ω T (xBar T ω)) r₀ ≤
        82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * GHat * Real.log (Real.exp 1 / δ)}ᶜ ⊆
      {ω | 3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (K - 1) *
          Real.log (Real.exp 1 / δ) <
        TauCeti.compositeObj (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ K)
            (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ K) ω)) r₀ (X K ω) -
          compMinVal (f ω (epochStartGapHP 27552 μHat L ΔBar σ D δ K)
            (xBar (epochStartGapHP 27552 μHat L ΔBar σ D δ K) ω)) r₀} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    dsimp only [T] at hω
    rw [totalHorizonGapHP_def] at hω
    have hcoef : 3 * 27552 * epochTrackBoundGapHP μHat L ΔBar σ (K - 1) *
          Real.log (Real.exp 1 / δ) ≤
        82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * GHat * Real.log (Real.exp 1 / δ) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlast (by norm_num : (0 : ℝ) ≤ 3 * 27552)) hlog_pos.le
      linarith only [hm, show (3 : ℝ) * 27552 = 82656 by norm_num]
    exact hcoef.trans_lt hω
  exact ⟨hT1, hT2, one_sub_le_prob_of_compl_le ((measureReal_mono hcompl).trans hbad)⟩

/-- **Theorem 16 (High-probability time to track for averaged decision-dependent PSG,
`thm:gap_schedulhp2dec`)**: in the low drift-to-noise regime `ΔBar / σ < √(μHat / (16 * L^3))`,
for any threshold `D₀ : ℝ` and confidence `δ ∈ (0, 1)`, there exist deterministic epoch count
`1 ≤ K ≤ 3 * log₂((1 / L) * (σ^2 * μHat / ΔBar^2)^(1/3))`, epoch step sizes `ηEp : ℕ → ℝ`
(`0 < ηEp k ≤ 1 / (2 * L)`), and epoch lengths `TEp : ℕ → ℕ` with total horizon
`T = restartedEpochStart TEp K ≤ 434 * ((L / μHat) * max(log(D₀ / G_asymp), 0) +
(σ^2 / (μHat * G_asymp)) * max 1 (log(log(e / δ))))` such that every restarted averaged PSG run
with `HasFuncGapSubgaussian` and initial gap `≤ D₀` satisfies
`ψ_T(X_K) - ψ_T⋆ ≤ 82656 * (1 / 2 + (27 / 4)^(1/3)) * G_asymp * log(e / δ)` with probability
at least `1 - K * δ`. -/
theorem gap_schedule_high_prob_dec {μ L γ ΔBar σ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hL : 0 < L) (hμL : μ - 2 * γ ≤ L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) (D₀ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μHat := μ - 2 * γ
    let G_asymp := asympGapError μHat L ΔBar σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (K : ℝ) ≤ 3 * Real.logb 2 ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) ∧
      (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ((restartedEpochStart TEp K : ℝ) ≤ 434 * ((L / μHat) * max (Real.log (D₀ / G_asymp)) 0 +
        (σ ^ 2 / (μHat * G_asymp)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))))) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        InGamma0 r₀ →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D₀) →
        (∀ ω, IsRestartedAvgPSGRun μHat μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xBar t)) →
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (z t)) →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) (xEpoch k s ω) -
              gEpoch k s ω) →
        HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ →
        1 - (K : ℝ) * δ ≤ P.real {ω |
          TauCeti.compositeObj (f ω (restartedEpochStart TEp K)
              (xBar (restartedEpochStart TEp K) ω)) r₀ (X K ω) -
            compMinVal (f ω (restartedEpochStart TEp K)
              (xBar (restartedEpochStart TEp K) ω)) r₀ ≤
          82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_asymp *
            Real.log (Real.exp 1 / δ)} := by
  intro μHat G_asymp
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  set GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
  have hGHat_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  set D := max D₀ GHat
  have hD_pos : 0 < D := lt_of_lt_of_le hGHat_pos (le_max_right _ _)
  let K := epochCountGap μHat L ΔBar σ
  let ηEp := epochStepGap μHat L ΔBar σ
  let TEp := epochLenGapHP 27552 μHat L ΔBar σ D δ
  have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
  have hK_le := epochCountGap_le_three_mul_logb hμHat hL hΔ hσ hlow
  have hη_bds : ∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L) := fun k ↦
    have hbd := epochStepGap_bounds hμHat hL hΔ hσ hlow k
    ⟨(Real.rpow_pos_of_pos (by positivity) _).trans hbd.1, hbd.2.1⟩
  have hstart_eq : ∀ k, restartedEpochStart TEp k = epochStartGapHP 27552 μHat L ΔBar σ D δ k :=
    fun k ↦ by rw [restartedEpochStart_def, epochStartGapHP_def]
  have hbds_G := asympGapError_bounds_of_isLowDriftToNoiseGap hμHat hL hΔ hσ hlow
  dsimp only at hbds_G
  have hG_pos : 0 < G_asymp := hGHat_pos.trans_le hbds_G.1
  have hT_le : (restartedEpochStart TEp K : ℝ) ≤
      434 * ((L / μHat) * max (Real.log (D₀ / G_asymp)) 0 +
        (σ ^ 2 / (μHat * G_asymp)) * max 1 (Real.log (Real.log (Real.exp 1 / δ)))) := by
    rw [hstart_eq K, ← totalHorizonGapHP_def]
    obtain ⟨hT1, _⟩ := totalHorizonGapHP_le hμHat hL hμL hΔ hσ hD_pos hlow hδ
    have hlog_le : max (Real.log (L * D / σ ^ 2)) 0 ≤ max (Real.log (D₀ / G_asymp)) 0 := by
      rcases le_or_gt D₀ GHat with hle | hgt
      · have hD_eq : D = GHat := max_eq_right hle
        have h1 : L * D / σ ^ 2 ≤ 1 := by
          rw [hD_eq, div_le_one (sq_pos_of_pos hσ)]
          exact (l_mul_gHat_lt_sigma_sq hμHat hL hΔ hσ hlow).le
        rw [max_eq_right (Real.log_nonpos (by positivity) h1)]
        exact le_max_right _ _
      · have hD_eq : D = D₀ := max_eq_left hgt.le
        have hD₀_pos : 0 < D₀ := hGHat_pos.trans hgt
        have hlt_sig := l_mul_asympGapError_lt_sigma_sq hμHat hL hΔ hσ hlow
        have hinv : L / σ ^ 2 ≤ 1 / G_asymp :=
          (div_le_div_iff₀ (sq_pos_of_pos hσ) hG_pos).2 (by linarith [hlt_sig])
        have hratio : L * D / σ ^ 2 ≤ D₀ / G_asymp := by
          rw [hD_eq]
          simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
            mul_le_mul_of_nonneg_right hinv hD₀_pos.le
        exact max_le_max (Real.log_le_log (by positivity) hratio) le_rfl
    have hdiv : 1 / GHat ≤ 2 / G_asymp :=
      (div_le_div_iff₀ hGHat_pos hG_pos).2 (by linarith [hbds_G.2])
    have hsig_le : σ ^ 2 / (μHat * GHat) ≤ 2 * (σ ^ 2 / (μHat * G_asymp)) := by
      linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ σ ^ 2 / μHat),
        show σ ^ 2 / μHat * (1 / GHat) = σ ^ 2 / (μHat * GHat) by ring,
        show σ ^ 2 / μHat * (2 / G_asymp) = 2 * (σ ^ 2 / (μHat * G_asymp)) by ring]
    have hM_nn : 0 ≤ max (1 : ℝ) (Real.log (Real.log (Real.exp 1 / δ))) :=
      zero_le_one.trans (le_max_left _ _)
    have hlm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ L / μHat)
    have hsm := mul_le_mul_of_nonneg_right hsig_le hM_nn
    have hL_nn : 0 ≤ (L / μHat) * max (Real.log (D₀ / G_asymp)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    linarith [hT1, hlm, hsm]
  refine ⟨K, ηEp, TEp, by omega, hK_le, hη_bds, hT_le, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xBar z
    hf hr hγlip hxBar hx0_dom hD0_pt hrun hx_meas hxBar_meas hz_meas hz_eq hgap
  have hD_pt : ∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
      compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D := fun ω ↦ (hD0_pt ω).trans (le_max_left _ _)
  have hx_meas' : ∀ k < epochCountGap μHat L ΔBar σ,
      ∀ s ≤ epochLenGapHP 27552 μHat L ΔBar σ D δ k,
      StronglyMeasurable[ℱ (epochStartGapHP 27552 μHat L ΔBar σ D δ k + s)] (xEpoch k s) := by
    intro k hk s hs; have h := hx_meas k hk s hs; rwa [hstart_eq k] at h
  have hz_eq' : ∀ k < epochCountGap μHat L ΔBar σ,
      ∀ s < epochLenGapHP 27552 μHat L ΔBar σ D δ k, ∀ ω,
      z (epochStartGapHP 27552 μHat L ΔBar σ D δ k + s) ω =
        gradf ω (epochStartGapHP 27552 μHat L ΔBar σ D δ k + s)
          (xEpoch k s ω) (xEpoch k s ω) - gEpoch k s ω := by
    intro k hk s hs ω; have h := hz_eq k hk s hs ω; rwa [hstart_eq k] at h
  rw [hstart_eq K, ← totalHorizonGapHP_def]
  have hprob := (time_to_track_gap_hp2 hf hr hγ0 hγ hγlip hxBar hx0_dom hlow hD_pos hD_pt hδ
    hrun hx_meas' hxBar_meas hz_meas hz_eq' hgap).2.2
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / δ) :=
    zero_le_one.trans (one_lt_log_exp_one_div hδ).le
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcoef : 82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * GHat ≤
      82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_asymp :=
    mul_le_mul_of_nonneg_left hbds_G.1 (by positivity)
  exact hω.trans (mul_le_mul_of_nonneg_right hcoef hlog_nn)

/-- Constant-initialization corollary of `gap_schedule_high_prob_dec`: when the initial objective
gap `ψ_0(X_0) - ψ_0⋆` is constant across `ω : Ω` (`∀ ω, gap₀ ω = D₀`), the horizon bound carries
the literal `(ψ_0(X_0) - ψ_0⋆) / G_asymp` ratio inside `Real.log` for every `ω`. -/
theorem gap_schedule_high_prob_dec_of_const_init {μ L γ ΔBar σ D₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hL : 0 < L) (hμL : μ - 2 * γ ≤ L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseGap (μ - 2 * γ) L ΔBar σ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μHat := μ - 2 * γ
    let G_asymp := asympGapError μHat L ΔBar σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (K : ℝ) ≤ 3 * Real.logb 2 ((1 / L) * (σ ^ 2 * μHat / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) ∧
      (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        InGamma0 r₀ →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀ = D₀) →
        (∀ ω, IsRestartedAvgPSGRun μHat μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xBar t)) →
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (z t)) →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) (xEpoch k s ω) -
              gEpoch k s ω) →
        HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ →
        (∀ ω, (restartedEpochStart TEp K : ℝ) ≤ 434 * ((L / μHat) * max (Real.log
            ((TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀) / G_asymp)) 0 +
          (σ ^ 2 / (μHat * G_asymp)) * max 1 (Real.log (Real.log (Real.exp 1 / δ))))) ∧
        1 - (K : ℝ) * δ ≤ P.real {ω |
          TauCeti.compositeObj (f ω (restartedEpochStart TEp K)
              (xBar (restartedEpochStart TEp K) ω)) r₀ (X K ω) -
            compMinVal (f ω (restartedEpochStart TEp K)
              (xBar (restartedEpochStart TEp K) ω)) r₀ ≤
          82656 * (1 / 2 + (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * G_asymp *
            Real.log (Real.exp 1 / δ)} := by
  intro μHat G_asymp
  obtain ⟨K, ηEp, TEp, hK1, hK_le, hη, hT, hrun_all⟩ :=
    gap_schedule_high_prob_dec hγ0 hγ hL hμL hΔ hσ hlow D₀ hδ
  refine ⟨K, ηEp, TEp, hK1, hK_le, hη, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xBar z
    hf hr hγlip hxBar hx0_dom hD0_eq hrun hx_meas hxBar_meas hz_meas hz_eq hgap
  refine ⟨fun ω ↦ ?_, hrun_all hf hr hγlip hxBar hx0_dom (fun ω ↦ (hD0_eq ω).le)
    hrun hx_meas hxBar_meas hz_meas hz_eq hgap⟩
  simpa only [hD0_eq ω] using hT

end HighProbTimeToTrackGap

end Papers.arxiv_2108_07356

end
